module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Janna, Andrea Franceschini,
   Jacob B. Schroder, and Luke Olson, "Parallel Energy-Minimization Prolongation for Algebraic
   Multigrid", arXiv:2208.02995v1, https://arxiv.org/abs/2208.02995v1 (SIAM J. Sci. Comput.,
   2023-09-26, DOI: https://doi.org/10.1137/22m1513794). Original paper copyright (c) 2022-2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Energy-Minimization Prolongation: Sparsity Expansion, Saddle-Point KKT, and Matrix-Free SpMM

This module formalizes the constrained energy-minimization prolongation framework of Section 3.0
and the matrix-free sparse matrix-matrix (SpMM) product equivalence of Section 4 in Janna,
Franceschini, Schroder, and Olson (`arXiv:2208.02995v1`).

## Main declarations

- **Sparsity pattern and strength-of-connection expansion**: `Papers.«arxiv-2208.02995».PatternIdx`,
  `Papers.«arxiv-2208.02995».rowSupport`, `Papers.«arxiv-2208.02995».colSupport`,
  `Papers.«arxiv-2208.02995».rowFiber`, `Papers.«arxiv-2208.02995».colFiber`,
  `Papers.«arxiv-2208.02995».patternUnitMatrix`, `Papers.«arxiv-2208.02995».StrongReach`,
  `Papers.«arxiv-2208.02995».expandedPattern`,
  `Papers.«arxiv-2208.02995».pow_mul_patternUnitMatrix_pos_iff`,
  `Papers.«arxiv-2208.02995».expandedPattern_mono`.
- **Vectorization and block partitions**: `Papers.«arxiv-2208.02995».vecOfWeight`,
  `Papers.«arxiv-2208.02995».weightOfVec`, `Papers.«arxiv-2208.02995».weightSubmoduleEquiv`,
  `Papers.«arxiv-2208.02995».colPartitionEquiv`, `Papers.«arxiv-2208.02995».rowPartitionEquiv`,
  `Papers.«arxiv-2208.02995».energyMatrix`, `Papers.«arxiv-2208.02995».energyRhs`,
  `Papers.«arxiv-2208.02995».constraintMatrix`, `Papers.«arxiv-2208.02995».constraintRhs`,
  `Papers.«arxiv-2208.02995».localEnergyBlock`, `Papers.«arxiv-2208.02995».localConstraintBlock`,
  `Papers.«arxiv-2208.02995».energyMatrix_submatrix_colPartitionEquiv`,
  `Papers.«arxiv-2208.02995».constraintMatrix_transpose_submatrix_rowPartitionEquiv`.
- **Near-kernel constraint equivalence**: `Papers.«arxiv-2208.02995».prolongationMat`,
  `Papers.«arxiv-2208.02995».nearKernelMat`,
  `Papers.«arxiv-2208.02995».prolongationMat_mul_eq_nearKernelMat_iff`,
  `Papers.«arxiv-2208.02995».range_nearKernelMat_le_range_prolongationMat_iff`,
  `Papers.«arxiv-2208.02995».nearKernel_constraints_tfae`.
- **Energy minimization, matrix-free SpMM, and KKT optimality**:
  `Papers.«arxiv-2208.02995».posDef_energyMatrix`, `Papers.«arxiv-2208.02995».energy_trace_eq`,
  `Papers.«arxiv-2208.02995».energyMatrix_mulVec_eq_energyRhs_iff`,
  `Papers.«arxiv-2208.02995».energyMatrix_mulVec_sub_energyRhs_eq_fromBlocks_mul_prolongationMat`,
  `Papers.«arxiv-2208.02995».energyMatrix_mulVec_eq_fromBlocks_mul_fromRows_zero`,
  `Papers.«arxiv-2208.02995».constraintMatrix_mulVec_injective_iff`,
  `Papers.«arxiv-2208.02995».posDef_schurConstraint`,
  `Papers.«arxiv-2208.02995».isUnit_schurConstraint`,
  `Papers.«arxiv-2208.02995».isUnit_saddlePointMatrix`,
  `Papers.«arxiv-2208.02995».saddlePoint_mulVec_iff`,
  `Papers.«arxiv-2208.02995».existsUnique_saddlePoint_mulVec`,
  `Papers.«arxiv-2208.02995».isLeast_energyTrace_of_saddlePoint`,
  `Papers.«arxiv-2208.02995».existsUnique_energyTrace_minimizer`.
- **Concrete witness**: `Papers.«arxiv-2208.02995».laplacian_fin_two_witness`.

## Source correspondence

- `EMIN.tex`, Section 3.0:
  - Eq. (3.1): `prolongationMat_mul_eq_nearKernelMat_iff`,
    `range_nearKernelMat_le_range_prolongationMat_iff`.
  - Eq. (3.3): `patternUnitMatrix`, `StrongReach`, `expandedPattern`,
    `pow_mul_patternUnitMatrix_pos_iff`, `expandedPattern_mono`.
  - Eqs. (3.5), (3.6), (3.7), (3.8):
    `rowSupport`, `constraintMatrix`, `constraintRhs`, `localConstraintBlock`,
    `rowPartitionEquiv`, `constraintMatrix_transpose_submatrix_rowPartitionEquiv`,
    `nearKernel_constraints_tfae`.
  - Eqs. (3.9), (3.10), (3.11): `colSupport`, `energyMatrix`,
    `energyRhs`, `localEnergyBlock`, `colPartitionEquiv`,
    `energyMatrix_submatrix_colPartitionEquiv`, `posDef_energyMatrix`, `energy_trace_eq`,
    `energyMatrix_mulVec_eq_energyRhs_iff`.
  - Eq. (3.12): `constraintMatrix_mulVec_injective_iff`, `isUnit_schurConstraint`,
    `isUnit_saddlePointMatrix`, `saddlePoint_mulVec_iff`, `existsUnique_saddlePoint_mulVec`,
    `isLeast_energyTrace_of_saddlePoint`, `existsUnique_energyTrace_minimizer`.
- `Implement.tex`, Section 4 (`Implement.tex:45-48`):
  - `energyMatrix_mulVec_sub_energyRhs_eq_fromBlocks_mul_prolongationMat`,
    `energyMatrix_mulVec_eq_fromBlocks_mul_fromRows_zero`.
-/

public section

namespace Papers.arxiv_2208_02995

open Matrix

/-! ### 1. Sparsity patterns, row/column supports, and SoC pattern expansion -/

section PatternSupports

variable {F C : Type*}

/-- Subtype of allowed coordinate positions `e ∈ pat` in a finite sparsity pattern `pat`. -/
abbrev PatternIdx (pat : Finset (F × C)) : Type _ := {e : F × C // e ∈ pat}

/-- Column indices allowed in the `i`-th row of a matrix with pattern `pat` ($\mathcal{J}_i$). -/
def rowSupport [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) (i : F) : Finset C :=
  (pat.filter (·.1 = i)).image Prod.snd

theorem rowSupport_def [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) (i : F) :
    rowSupport pat i = (pat.filter (·.1 = i)).image Prod.snd := by rfl

@[simp, grind =] theorem mem_rowSupport_iff [DecidableEq F] [DecidableEq C]
    {pat : Finset (F × C)} {i : F} {c : C} :
    c ∈ rowSupport pat i ↔ (i, c) ∈ pat := by
  simp only [rowSupport, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, ha⟩, hb⟩ ↦ ha ▸ hb ▸ hab, fun h ↦ ⟨i, c, ⟨h, rfl⟩, rfl⟩⟩

/-- Row indices allowed in the `c`-th column of a matrix with pattern `pat` ($\mathcal{I}_c$). -/
def colSupport [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) (c : C) : Finset F :=
  (pat.filter (·.2 = c)).image Prod.fst

theorem colSupport_def [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) (c : C) :
    colSupport pat c = (pat.filter (·.2 = c)).image Prod.fst := by rfl

@[simp, grind =] theorem mem_colSupport_iff [DecidableEq F] [DecidableEq C]
    {pat : Finset (F × C)} {c : C} {i : F} :
    i ∈ colSupport pat c ↔ (i, c) ∈ pat := by
  simp only [colSupport, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, hb⟩, ha⟩ ↦ ha ▸ hb ▸ hab, fun h ↦ ⟨i, c, ⟨h, rfl⟩, rfl⟩⟩

/-- Equivalence between `colSupport` and `Matrix.colSparsity` on `(pat : Set (F × C))`. -/
theorem mem_colSupport_iff_mem_colSparsity [DecidableEq F] [DecidableEq C]
    {pat : Finset (F × C)} {c : C} {i : F} :
    i ∈ colSupport pat c ↔ i ∈ Matrix.colSparsity (pat : Set (F × C)) c := by
  rw [mem_colSupport_iff, Matrix.mem_colSparsity_iff, Finset.mem_coe]

/-- Vectorized indices in `PatternIdx pat` lying in row `i`. -/
def rowFiber [DecidableEq F] (pat : Finset (F × C)) (i : F) : Finset (PatternIdx pat) :=
  Finset.univ.filter fun e : PatternIdx pat ↦ e.1.1 = i

theorem rowFiber_def [DecidableEq F] (pat : Finset (F × C)) (i : F) :
    rowFiber pat i = Finset.univ.filter fun e : PatternIdx pat ↦ e.1.1 = i := by rfl

@[simp, grind =] theorem mem_rowFiber_iff [DecidableEq F] {pat : Finset (F × C)} {i : F}
    {e : PatternIdx pat} : e ∈ rowFiber pat i ↔ e.1.1 = i := by simp [rowFiber]

/-- Vectorized indices in `PatternIdx pat` lying in column `c`. -/
def colFiber [DecidableEq C] (pat : Finset (F × C)) (c : C) : Finset (PatternIdx pat) :=
  Finset.univ.filter fun e : PatternIdx pat ↦ e.1.2 = c

theorem colFiber_def [DecidableEq C] (pat : Finset (F × C)) (c : C) :
    colFiber pat c = Finset.univ.filter fun e : PatternIdx pat ↦ e.1.2 = c := by rfl

@[simp, grind =] theorem mem_colFiber_iff [DecidableEq C] {pat : Finset (F × C)} {c : C}
    {e : PatternIdx pat} : e ∈ colFiber pat c ↔ e.1.2 = c := by simp [colFiber]

/-- The row fiber at `i` has the same cardinality as `rowSupport pat i`. -/
theorem card_rowFiber_eq_card_rowSupport [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (i : F) :
    (rowFiber pat i).card = (rowSupport pat i).card := by
  refine Finset.card_bij (fun e _ ↦ e.1.2) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
    (fun c hc ↦ ?_)
  · rw [mem_rowFiber_iff] at he; rw [mem_rowSupport_iff, ← he]; exact e.2
  · rw [mem_rowFiber_iff] at he₁ he₂
    exact Subtype.ext (Prod.ext (he₁.trans he₂.symm) h)
  · rw [mem_rowSupport_iff] at hc
    exact ⟨⟨(i, c), hc⟩, mem_rowFiber_iff.mpr rfl, rfl⟩

/-- The column fiber at `c` has the same cardinality as `colSupport pat c`. -/
theorem card_colFiber_eq_card_colSupport [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (c : C) :
    (colFiber pat c).card = (colSupport pat c).card := by
  refine Finset.card_bij (fun e _ ↦ e.1.1) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
    (fun i hi ↦ ?_)
  · rw [mem_colFiber_iff] at he; rw [mem_colSupport_iff, ← he]; exact e.2
  · rw [mem_colFiber_iff] at he₁ he₂
    exact Subtype.ext (Prod.ext h (he₁.trans he₂.symm))
  · rw [mem_colSupport_iff] at hi
    exact ⟨⟨(i, c), hi⟩, mem_colFiber_iff.mpr rfl, rfl⟩

/-- Indicator matrix $\overline{P}_0$ of a sparsity pattern `pat`, having `1` on `pat` and `0`
elsewhere. -/
@[expose]
def patternUnitMatrix [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) : Matrix F C ℝ :=
  Matrix.of fun i c ↦ if (i, c) ∈ pat then 1 else 0

theorem patternUnitMatrix_def [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) :
    patternUnitMatrix pat = Matrix.of fun i c ↦ if (i, c) ∈ pat then 1 else 0 := by rfl

@[simp, grind =] theorem patternUnitMatrix_apply [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (i : F) (c : C) :
    patternUnitMatrix pat i c = if (i, c) ∈ pat then 1 else 0 := by rfl

/-- `patternUnitMatrix pat` lies in `Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`. -/
theorem patternUnitMatrix_mem_sparsitySubmodule [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) :
    patternUnitMatrix pat ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) := by
  intro i c hic; rw [Finset.mem_coe] at hic; simp [hic]

/-- Entrywise positivity characterization for `patternUnitMatrix pat`. -/
theorem patternUnitMatrix_pos_iff [DecidableEq F] [DecidableEq C] (pat : Finset (F × C))
    (i : F) (c : C) :
    0 < patternUnitMatrix pat i c ↔ (i, c) ∈ pat := by
  by_cases h : (i, c) ∈ pat <;> simp [h]

end PatternSupports

section SoCExpansion

variable {F C : Type*}

/-- Directed reachability in exactly `k` nonzero steps of a square matrix `S : Matrix F F ℝ`. -/
@[expose] def StrongReach (S : Matrix F F ℝ) : ℕ → F → F → Prop
  | 0, i, j => i = j
  | k + 1, i, j => ∃ l : F, S i l ≠ 0 ∧ StrongReach S k l j

@[simp, grind =] theorem strongReach_zero_iff {S : Matrix F F ℝ} {i j : F} :
    StrongReach S 0 i j ↔ i = j := Iff.rfl

theorem strongReach_succ_iff {S : Matrix F F ℝ} {k : ℕ} {i j : F} :
    StrongReach S (k + 1) i j ↔ ∃ l : F, S i l ≠ 0 ∧ StrongReach S k l j := Iff.rfl

/-- Concatenation of exact-step `StrongReach` walks. -/
theorem StrongReach.trans {S : Matrix F F ℝ} {m n : ℕ} {i l j : F}
    (hm : StrongReach S m i l) (hn : StrongReach S n l j) :
    StrongReach S (m + n) i j := by
  induction m generalizing i with
  | zero => exact hm ▸ by simpa using hn
  | succ m ih =>
    obtain ⟨u, hSu, hru⟩ := hm
    rw [Nat.succ_add]
    exact ⟨u, hSu, ih hru⟩

/-- If every diagonal entry of `S` is nonzero, reachability in `m ≤ k` steps extends to `k`
steps by prepending self-loops. -/
theorem StrongReach.mono_of_diag_ne_zero {S : Matrix F F ℝ} (hdiag : ∀ u : F, S u u ≠ 0)
    {m k : ℕ} (hmk : m ≤ k) {i j : F} (hm : StrongReach S m i j) :
    StrongReach S k i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => simpa using hm
  | succ d ih => rw [← Nat.add_assoc]; exact ⟨i, hdiag i, ih⟩

private lemma pow_nonneg_of_entry_nonneg [Fintype F] [DecidableEq F] {S : Matrix F F ℝ}
    (hS : ∀ i j : F, 0 ≤ S i j) (k : ℕ) (i j : F) :
    0 ≤ (S ^ k) i j := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hS i l) (ih l j)

private lemma pow_pos_iff_strongReach [Fintype F] [DecidableEq F] {S : Matrix F F ℝ}
    (hS : ∀ i j : F, 0 ≤ S i j) (k : ℕ) (i j : F) :
    0 < (S ^ k) i j ↔ StrongReach S k i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, strongReach_zero_iff]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, strongReach_succ_iff]
    have hterm_nonneg : ∀ l ∈ (Finset.univ : Finset F), 0 ≤ S i l * (S ^ k) l j :=
      fun l _ ↦ mul_nonneg (hS i l) (pow_nonneg_of_entry_nonneg hS k l j)
    rw [Finset.sum_pos_iff_of_nonneg hterm_nonneg]
    constructor
    · rintro ⟨l, _, hl⟩
      obtain ⟨ha, hb⟩ := mul_pos_split (hS i l) (pow_nonneg_of_entry_nonneg hS k l j) hl
      exact ⟨l, ha.ne', (ih l j).mp hb⟩
    · rintro ⟨l, hlne, hreach⟩
      refine ⟨l, Finset.mem_univ l, mul_pos ?_ ((ih l j).mpr hreach)⟩
      exact lt_of_le_of_ne (hS i l) hlne.symm
where
  mul_pos_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a * b) : 0 < a ∧ 0 < b := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp at hab
    rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp at hab
    exact ⟨ha_pos, hb_pos⟩

/-- Every entry of `S ^ k * patternUnitMatrix pat` is nonnegative whenever `S` has nonnegative
entries. -/
theorem pow_mul_patternUnitMatrix_nonneg [Fintype F] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) {S : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S i j)
    (k : ℕ) (i : F) (c : C) :
    0 ≤ (S ^ k * patternUnitMatrix pat) i c := by
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg_of_entry_nonneg hS k i j) ?_
  by_cases hjc : (j, c) ∈ pat <;> simp [hjc]

/-- Exact-step characterization of positivity in `S ^ k * patternUnitMatrix pat` for entrywise
nonnegative `S`. -/
theorem pow_mul_patternUnitMatrix_pos_iff_exact [Fintype F] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) {S : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S i j)
    (k : ℕ) (i : F) (c : C) :
    0 < (S ^ k * patternUnitMatrix pat) i c ↔
      ∃ j : F, (j, c) ∈ pat ∧ StrongReach S k i j := by
  rw [Matrix.mul_apply]
  have hterm : ∀ j ∈ (Finset.univ : Finset F),
      0 ≤ (S ^ k) i j * patternUnitMatrix pat j c := fun j _ ↦ by
    refine mul_nonneg (pow_nonneg_of_entry_nonneg hS k i j) ?_
    by_cases hjc : (j, c) ∈ pat <;> simp [hjc]
  rw [Finset.sum_pos_iff_of_nonneg hterm]
  constructor
  · rintro ⟨j, _, hj⟩
    by_cases hjc : (j, c) ∈ pat
    · simp only [patternUnitMatrix_apply, hjc, ↓reduceIte, mul_one] at hj
      exact ⟨j, hjc, (pow_pos_iff_strongReach hS k i j).mp hj⟩
    · simp [hjc] at hj
  · rintro ⟨j, hjc, hreach⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    simp only [patternUnitMatrix_apply, hjc, ↓reduceIte, mul_one]
    exact (pow_pos_iff_strongReach hS k i j).mpr hreach

/-- **Strength-of-connection pattern expansion**: when `S` is entrywise nonnegative with strictly
positive diagonal (`0 < S i i`), `(S ^ k * patternUnitMatrix pat) i c > 0` if and only if there
exists `j : F` with `(j, c) ∈ pat` reachable from `i` in `≤ k` nonzero steps in `S`. -/
theorem pow_mul_patternUnitMatrix_pos_iff [Fintype F] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) {S : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S i j)
    (hdiag : ∀ i : F, 0 < S i i) (k : ℕ) (i : F) (c : C) :
    0 < (S ^ k * patternUnitMatrix pat) i c ↔
      ∃ j : F, (j, c) ∈ pat ∧ ∃ m ≤ k, StrongReach S m i j := by
  rw [pow_mul_patternUnitMatrix_pos_iff_exact pat hS k i c]
  constructor
  · rintro ⟨j, hjc, hreach⟩; exact ⟨j, hjc, k, le_rfl, hreach⟩
  · rintro ⟨j, hjc, m, hmk, hreach⟩
    exact ⟨j, hjc, hreach.mono_of_diag_ne_zero (fun u ↦ (hdiag u).ne') hmk⟩

/-- Entrywise positivity in `S ^ k * patternUnitMatrix pat` is monotone in the expansion distance
`k` whenever `S` has nonnegative entries and strictly positive diagonal. -/
theorem pow_mul_patternUnitMatrix_pos_mono [Fintype F] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) {S : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S i j)
    (hdiag : ∀ i : F, 0 < S i i) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {i : F} {c : C}
    (hpos : 0 < (S ^ k₁ * patternUnitMatrix pat) i c) :
    0 < (S ^ k₂ * patternUnitMatrix pat) i c := by
  rw [pow_mul_patternUnitMatrix_pos_iff pat hS hdiag] at hpos ⊢
  obtain ⟨j, hjc, m, hmk, hreach⟩ := hpos
  exact ⟨j, hjc, m, hmk.trans hk, hreach⟩

/-- Enlarged sparsity pattern $\mathcal{P}_k$ consisting of positions `(i, c)` with
`0 < (S ^ k * patternUnitMatrix pat) i c`. -/
noncomputable def expandedPattern [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (S : Matrix F F ℝ) (k : ℕ) : Finset (F × C) := by
  classical
  exact Finset.univ.filter fun e : F × C ↦ 0 < (S ^ k * patternUnitMatrix pat) e.1 e.2

theorem expandedPattern_def [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (S : Matrix F F ℝ) (k : ℕ) :
    expandedPattern pat S k = by
      classical
      exact Finset.univ.filter fun e : F × C ↦ 0 < (S ^ k * patternUnitMatrix pat) e.1 e.2 := by rfl

@[simp, grind =] theorem mem_expandedPattern_iff [Fintype F] [Fintype C] [DecidableEq F]
    [DecidableEq C] {pat : Finset (F × C)} {S : Matrix F F ℝ} {k : ℕ} {e : F × C} :
    e ∈ expandedPattern pat S k ↔ 0 < (S ^ k * patternUnitMatrix pat) e.1 e.2 := by
  classical
  simp [expandedPattern]

/-- At expansion distance `0`, `expandedPattern pat S 0` recovers `pat`. -/
@[simp, grind =] theorem expandedPattern_zero [Fintype F] [Fintype C] [DecidableEq F]
    [DecidableEq C] (pat : Finset (F × C)) (S : Matrix F F ℝ) :
    expandedPattern pat S 0 = pat := by
  ext ⟨i, c⟩
  rw [mem_expandedPattern_iff, pow_zero, Matrix.one_mul, patternUnitMatrix_pos_iff]

/-- Monotonicity of `expandedPattern pat S k` in `k` under `0 ≤ S i j` and `0 < S i i`. -/
theorem expandedPattern_mono [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) {S : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S i j)
    (hdiag : ∀ i : F, 0 < S i i) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    expandedPattern pat S k₁ ⊆ expandedPattern pat S k₂ := fun _ he ↦
  mem_expandedPattern_iff.mpr <|
    pow_mul_patternUnitMatrix_pos_mono pat hS hdiag hk (mem_expandedPattern_iff.mp he)

/-- Every expanded pattern `expandedPattern pat S k` contains the initial pattern `pat`. -/
theorem subset_expandedPattern [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) {S : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S i j)
    (hdiag : ∀ i : F, 0 < S i i) (k : ℕ) :
    pat ⊆ expandedPattern pat S k := by
  intro ⟨i, c⟩ hic
  rw [mem_expandedPattern_iff]
  exact (pow_mul_patternUnitMatrix_pos_iff pat hS hdiag k i c).mpr
    ⟨i, hic, 0, Nat.zero_le k, rfl⟩

end SoCExpansion

/-! ### 2. Vectorization, block partitions, and global/local operator blocks -/

section VectorizationAndBlocks

variable {F C K : Type*}

/-- Extracts the coordinate vector `PatternIdx pat → ℝ` of entries of `W : Matrix F C ℝ` on
`pat`. -/
@[expose] def vecOfWeight (pat : Finset (F × C)) (W : Matrix F C ℝ) : PatternIdx pat → ℝ :=
  fun e ↦ W e.1.1 e.1.2

theorem vecOfWeight_def (pat : Finset (F × C)) (W : Matrix F C ℝ) :
    vecOfWeight pat W = fun e : PatternIdx pat ↦ W e.1.1 e.1.2 := by rfl

@[simp, grind =] theorem vecOfWeight_apply (pat : Finset (F × C)) (W : Matrix F C ℝ)
    (e : PatternIdx pat) : vecOfWeight pat W e = W e.1.1 e.1.2 := by rfl

@[simp, grind =] theorem vecOfWeight_zero (pat : Finset (F × C)) :
    vecOfWeight pat (0 : Matrix F C ℝ) = 0 := by rfl

@[simp, grind =] theorem vecOfWeight_add (pat : Finset (F × C)) (W₁ W₂ : Matrix F C ℝ) :
    vecOfWeight pat (W₁ + W₂) = vecOfWeight pat W₁ + vecOfWeight pat W₂ := by rfl

@[simp, grind =] theorem vecOfWeight_sub (pat : Finset (F × C)) (W₁ W₂ : Matrix F C ℝ) :
    vecOfWeight pat (W₁ - W₂) = vecOfWeight pat W₁ - vecOfWeight pat W₂ := by rfl

@[simp, grind =] theorem vecOfWeight_neg (pat : Finset (F × C)) (W : Matrix F C ℝ) :
    vecOfWeight pat (-W) = -vecOfWeight pat W := by rfl

@[simp, grind =] theorem vecOfWeight_smul (pat : Finset (F × C)) (a : ℝ) (W : Matrix F C ℝ) :
    vecOfWeight pat (a • W) = a • vecOfWeight pat W := by rfl

/-- Embeds a weight vector `w : PatternIdx pat → ℝ` into `Matrix F C ℝ` by zero-extension
outside `pat`. -/
def weightOfVec [DecidableEq F] [DecidableEq C] (pat : Finset (F × C))
    (w : PatternIdx pat → ℝ) : Matrix F C ℝ :=
  Matrix.of fun i c ↦ if h : (i, c) ∈ pat then w ⟨(i, c), h⟩ else 0

theorem weightOfVec_def [DecidableEq F] [DecidableEq C] (pat : Finset (F × C))
    (w : PatternIdx pat → ℝ) :
    weightOfVec pat w = Matrix.of fun i c ↦ if h : (i, c) ∈ pat then w ⟨(i, c), h⟩ else 0 := by rfl

@[simp, grind =] theorem weightOfVec_apply [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (w : PatternIdx pat → ℝ) (i : F) (c : C) :
    weightOfVec pat w i c = if h : (i, c) ∈ pat then w ⟨(i, c), h⟩ else 0 := by rfl

/-- Every `weightOfVec pat w` belongs to `Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`. -/
theorem weightOfVec_mem_sparsitySubmodule [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (w : PatternIdx pat → ℝ) :
    weightOfVec pat w ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) := by
  intro i c hic; rw [Finset.mem_coe] at hic; simp [hic]

@[simp, grind =] theorem vecOfWeight_weightOfVec [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (w : PatternIdx pat → ℝ) :
    vecOfWeight pat (weightOfVec pat w) = w := by
  ext ⟨⟨i, c⟩, h⟩; simp [h]

/-- For `W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`, `weightOfVec pat (vecOfWeight pat W)`
recovers `W`. -/
theorem weightOfVec_vecOfWeight_of_mem [DecidableEq F] [DecidableEq C]
    {pat : Finset (F × C)} {W : Matrix F C ℝ}
    (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    weightOfVec pat (vecOfWeight pat W) = W := by
  ext i c
  by_cases h : (i, c) ∈ pat
  · simp [h]
  · simp [h, (Matrix.mem_sparsitySubmodule_iff.mp hW) i c (by simpa using h)]

/-- Canonical linear equivalence between `Matrix.sparsitySubmodule ℝ (pat : Set (F × C))` and
weight vectors `PatternIdx pat → ℝ`. -/
def weightSubmoduleEquiv [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) :
    Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) ≃ₗ[ℝ] (PatternIdx pat → ℝ) where
  toFun W := vecOfWeight pat W.1
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun w := ⟨weightOfVec pat w, weightOfVec_mem_sparsitySubmodule pat w⟩
  left_inv W := Subtype.ext (weightOfVec_vecOfWeight_of_mem W.2)
  right_inv w := vecOfWeight_weightOfVec pat w

@[simp, grind =] theorem weightSubmoduleEquiv_apply [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (W : Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    weightSubmoduleEquiv pat W = vecOfWeight pat W.1 := by rfl

@[simp, grind =] theorem weightSubmoduleEquiv_symm_apply [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (w : PatternIdx pat → ℝ) :
    ((weightSubmoduleEquiv pat).symm w).1 = weightOfVec pat w := by rfl

/-- Columnwise partition equivalence `PatternIdx pat ≃ Σ c : C, {i : F // (i, c) ∈ pat}`. -/
@[expose] def colPartitionEquiv (pat : Finset (F × C)) :
    PatternIdx pat ≃ Σ c : C, {i : F // (i, c) ∈ pat} where
  toFun e := ⟨e.1.2, ⟨e.1.1, e.2⟩⟩
  invFun x := ⟨(x.2.1, x.1), x.2.2⟩
  left_inv e := by rcases e with ⟨⟨i, c⟩, h⟩; rfl
  right_inv x := by rcases x with ⟨c, ⟨i, h⟩⟩; rfl

@[simp, grind =] theorem colPartitionEquiv_apply (pat : Finset (F × C)) (e : PatternIdx pat) :
    colPartitionEquiv pat e = ⟨e.1.2, ⟨e.1.1, e.2⟩⟩ := by rfl

@[simp, grind =] theorem colPartitionEquiv_symm_apply (pat : Finset (F × C))
    (x : Σ c : C, {i : F // (i, c) ∈ pat}) :
    (colPartitionEquiv pat).symm x = ⟨(x.2.1, x.1), x.2.2⟩ := by rfl

/-- Rowwise partition equivalence `PatternIdx pat ≃ Σ i : F, {c : C // (i, c) ∈ pat}`. -/
@[expose] def rowPartitionEquiv (pat : Finset (F × C)) :
    PatternIdx pat ≃ Σ i : F, {c : C // (i, c) ∈ pat} where
  toFun e := ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
  invFun x := ⟨(x.1, x.2.1), x.2.2⟩
  left_inv e := by rcases e with ⟨⟨i, c⟩, h⟩; rfl
  right_inv x := by rcases x with ⟨i, ⟨c, h⟩⟩; rfl

@[simp, grind =] theorem rowPartitionEquiv_apply (pat : Finset (F × C)) (e : PatternIdx pat) :
    rowPartitionEquiv pat e = ⟨e.1.1, ⟨e.1.2, e.2⟩⟩ := by rfl

@[simp, grind =] theorem rowPartitionEquiv_symm_apply (pat : Finset (F × C))
    (x : Σ i : F, {c : C // (i, c) ∈ pat}) :
    (rowPartitionEquiv pat).symm x = ⟨(x.1, x.2.1), x.2.2⟩ := by rfl

/-- Reduced energy Hessian matrix `K` indexed by `PatternIdx pat`, coupling entries in the same
coarse column `c`. -/
def energyMatrix [DecidableEq C] (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    Matrix (PatternIdx pat) (PatternIdx pat) ℝ :=
  Matrix.of fun e₁ e₂ ↦ if e₁.1.2 = e₂.1.2 then A_ff e₁.1.1 e₂.1.1 else 0

theorem energyMatrix_def [DecidableEq C] (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    energyMatrix A_ff pat =
      Matrix.of fun e₁ e₂ ↦ if e₁.1.2 = e₂.1.2 then A_ff e₁.1.1 e₂.1.1 else 0 := by rfl

@[simp, grind =] theorem energyMatrix_apply [DecidableEq C] (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) (e₁ e₂ : PatternIdx pat) :
    energyMatrix A_ff pat e₁ e₂ = if e₁.1.2 = e₂.1.2 then A_ff e₁.1.1 e₂.1.1 else 0 := by rfl

/-- Reduced energy right-hand-side vector `f`, collecting `-A_fc e.1.1 e.1.2`. -/
@[expose] def energyRhs (A_fc : Matrix F C ℝ) (pat : Finset (F × C)) : PatternIdx pat → ℝ :=
  fun e ↦ -A_fc e.1.1 e.1.2

theorem energyRhs_def (A_fc : Matrix F C ℝ) (pat : Finset (F × C)) :
    energyRhs A_fc pat = fun e : PatternIdx pat ↦ -A_fc e.1.1 e.1.2 := by rfl

@[simp, grind =] theorem energyRhs_apply (A_fc : Matrix F C ℝ) (pat : Finset (F × C))
    (e : PatternIdx pat) : energyRhs A_fc pat e = -A_fc e.1.1 e.1.2 := by rfl

/-- Near-kernel constraint matrix `B` indexed by `PatternIdx pat` and `F × K`, so `Bᵀ *ᵥ w = g`
enforces `W * V_c = V_f`. -/
def constraintMatrix [DecidableEq F] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    Matrix (PatternIdx pat) (F × K) ℝ :=
  Matrix.of fun e jk ↦ if e.1.1 = jk.1 then V_c e.1.2 jk.2 else 0

theorem constraintMatrix_def [DecidableEq F] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    constraintMatrix V_c pat =
      Matrix.of fun e jk ↦ if e.1.1 = jk.1 then V_c e.1.2 jk.2 else 0 := by rfl

@[simp, grind =] theorem constraintMatrix_apply [DecidableEq F] (V_c : Matrix C K ℝ)
    (pat : Finset (F × C)) (e : PatternIdx pat) (jk : F × K) :
    constraintMatrix V_c pat e jk = if e.1.1 = jk.1 then V_c e.1.2 jk.2 else 0 := by rfl

/-- Flattened near-kernel right-hand-side vector `g : (F × K) → ℝ` collecting `V_f`. -/
def constraintRhs (V_f : Matrix F K ℝ) : (F × K) → ℝ := fun ik ↦ V_f ik.1 ik.2

theorem constraintRhs_def (V_f : Matrix F K ℝ) :
    constraintRhs V_f = fun ik : F × K ↦ V_f ik.1 ik.2 := by rfl

@[simp, grind =] theorem constraintRhs_apply (V_f : Matrix F K ℝ) (ik : F × K) :
    constraintRhs V_f ik = V_f ik.1 ik.2 := by rfl

/-- Coarse-column principal submatrix $A(\mathcal{I}_c, \mathcal{I}_c)$ of `A_ff`. -/
@[expose] def localEnergyBlock (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) (c : C) :
    Matrix {i : F // (i, c) ∈ pat} {i : F // (i, c) ∈ pat} ℝ :=
  A_ff.submatrix Subtype.val Subtype.val

theorem localEnergyBlock_def (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) (c : C) :
    localEnergyBlock A_ff pat c = A_ff.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem localEnergyBlock_apply (A_ff : Matrix F F ℝ) (pat : Finset (F × C))
    (c : C) (i j : {i : F // (i, c) ∈ pat}) :
    localEnergyBlock A_ff pat c i j = A_ff i.1 j.1 := by rfl

/-- Fine-row submatrix $V_c(\mathcal{J}_i, :)$ of `V_c`. -/
@[expose] def localConstraintBlock (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) :
    Matrix {c : C // (i, c) ∈ pat} K ℝ :=
  V_c.submatrix Subtype.val id

theorem localConstraintBlock_def (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) :
    localConstraintBlock V_c pat i = V_c.submatrix Subtype.val id := by rfl

@[simp, grind =] theorem localConstraintBlock_apply (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    (i : F) (c : {c : C // (i, c) ∈ pat}) (k : K) :
    localConstraintBlock V_c pat i c k = V_c c.1 k := by rfl

/-- Under `colPartitionEquiv pat`, `energyMatrix A_ff pat` is block-diagonal with diagonal blocks
`localEnergyBlock A_ff pat c`. -/
theorem energyMatrix_submatrix_colPartitionEquiv [DecidableEq C]
    (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    (energyMatrix A_ff pat).submatrix (colPartitionEquiv pat).symm (colPartitionEquiv pat).symm =
      Matrix.blockDiagonal' (localEnergyBlock A_ff pat) := by
  ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
  simp only [Matrix.submatrix_apply, colPartitionEquiv_symm_apply, energyMatrix_apply,
    Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Under `rowPartitionEquiv pat`, `(constraintMatrix V_c pat)ᵀ` is block-diagonal with diagonal
blocks `(localConstraintBlock V_c pat i)ᵀ`. -/
theorem constraintMatrix_transpose_submatrix_rowPartitionEquiv [DecidableEq F]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    (constraintMatrix V_c pat)ᵀ.submatrix (Equiv.sigmaEquivProd F K)
        (rowPartitionEquiv pat).symm =
      Matrix.blockDiagonal' (fun i ↦ (localConstraintBlock V_c pat i)ᵀ) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, c₂⟩
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.sigmaEquivProd_apply,
    rowPartitionEquiv_symm_apply, constraintMatrix_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h₁ h₂ h₂
  · subst h₁; rfl
  · subst h₁; exact absurd rfl h₂
  · subst h₂; exact absurd rfl h₁
  · rfl

end VectorizationAndBlocks

/-! ### 3. Near-kernel constraint equivalence -/

section NearKernelConstraints

variable {F C K : Type*}

/-- Classical AMG prolongation matrix $P = [W;\; I]$ on `F ⊕ C`. -/
def prolongationMat [DecidableEq C] (W : Matrix F C ℝ) : Matrix (F ⊕ C) C ℝ :=
  Matrix.fromRows W (1 : Matrix C C ℝ)

theorem prolongationMat_def [DecidableEq C] (W : Matrix F C ℝ) :
    prolongationMat W = Matrix.fromRows W (1 : Matrix C C ℝ) := by rfl

@[simp, grind =] theorem prolongationMat_apply_inl [DecidableEq C] (W : Matrix F C ℝ)
    (i : F) (c : C) : prolongationMat W (Sum.inl i) c = W i c := by rfl

@[simp, grind =] theorem prolongationMat_apply_inr [DecidableEq C] (W : Matrix F C ℝ)
    (c c' : C) : prolongationMat W (Sum.inr c) c' = (1 : Matrix C C ℝ) c c' := by rfl

/-- Near-kernel matrix $V = [V_f;\; V_c]$ partitioned along `F ⊕ C`. -/
def nearKernelMat (V_f : Matrix F K ℝ) (V_c : Matrix C K ℝ) : Matrix (F ⊕ C) K ℝ :=
  Matrix.fromRows V_f V_c

theorem nearKernelMat_def (V_f : Matrix F K ℝ) (V_c : Matrix C K ℝ) :
    nearKernelMat V_f V_c = Matrix.fromRows V_f V_c := by rfl

@[simp, grind =] theorem nearKernelMat_apply_inl (V_f : Matrix F K ℝ) (V_c : Matrix C K ℝ)
    (i : F) (k : K) : nearKernelMat V_f V_c (Sum.inl i) k = V_f i k := by rfl

@[simp, grind =] theorem nearKernelMat_apply_inr (V_f : Matrix F K ℝ) (V_c : Matrix C K ℝ)
    (c : C) (k : K) : nearKernelMat V_f V_c (Sum.inr c) k = V_c c k := by rfl

/-- `prolongationMat W` always has injective `mulVec`. -/
theorem prolongationMat_mulVec_injective [Fintype C] [DecidableEq C] (W : Matrix F C ℝ) :
    Function.Injective (prolongationMat W).mulVec := by
  intro x y hxy
  ext c
  simpa [prolongationMat_def, Matrix.fromRows_mulVec] using congr_fun hxy (Sum.inr c)

/-- `prolongationMat W * V_c = nearKernelMat V_f V_c` holds if and only if `W * V_c = V_f`. -/
theorem prolongationMat_mul_eq_nearKernelMat_iff [Fintype C] [DecidableEq C]
    (W : Matrix F C ℝ) (V_f : Matrix F K ℝ) (V_c : Matrix C K ℝ) :
    prolongationMat W * V_c = nearKernelMat V_f V_c ↔ W * V_c = V_f := by
  rw [prolongationMat_def, nearKernelMat_def, Matrix.fromRows_mul, Matrix.one_mul,
    Matrix.fromRows_ext_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩

/-- Range inclusion $V \subseteq \mathrm{range}(P)$ holds if and only if $W V_c = V_f$. -/
theorem range_nearKernelMat_le_range_prolongationMat_iff [Fintype C] [Fintype K] [DecidableEq C]
    (W : Matrix F C ℝ) (V_f : Matrix F K ℝ) (V_c : Matrix C K ℝ) :
    LinearMap.range (nearKernelMat V_f V_c).mulVecLin ≤
      LinearMap.range (prolongationMat W).mulVecLin ↔ W * V_c = V_f := by
  classical
  constructor
  · intro hrange
    ext i k
    let e_k : K → ℝ := fun j ↦ if j = k then 1 else 0
    obtain ⟨u, hu⟩ := hrange (LinearMap.mem_range_self _ e_k)
    have h_col : ∀ x : F ⊕ C, (prolongationMat W *ᵥ u) x = nearKernelMat V_f V_c x k := by
      intro x
      simpa [Matrix.mulVec, dotProduct, e_k] using congr_fun hu x
    have hu_eq : u = V_c.col k := by
      ext c
      simpa [prolongationMat_def, Matrix.fromRows_mulVec] using h_col (Sum.inr c)
    have hi := h_col (Sum.inl i)
    rw [hu_eq] at hi
    simpa [prolongationMat_def, Matrix.fromRows_mulVec, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using hi
  · rintro hmul _ ⟨y, rfl⟩
    refine ⟨V_c *ᵥ y, ?_⟩
    change prolongationMat W *ᵥ (V_c *ᵥ y) = nearKernelMat V_f V_c *ᵥ y
    rw [Matrix.mulVec_mulVec, (prolongationMat_mul_eq_nearKernelMat_iff W V_f V_c).mpr hmul]

/-- Range inclusion $V \subseteq \mathrm{range}(P)$ whenever $W V_c = V_f$. -/
theorem range_nearKernelMat_le_range_prolongationMat_of_mul_eq [Fintype C] [Fintype K]
    [DecidableEq C] {W : Matrix F C ℝ} {V_f : Matrix F K ℝ} {V_c : Matrix C K ℝ}
    (hmul : W * V_c = V_f) :
    LinearMap.range (nearKernelMat V_f V_c).mulVecLin ≤
      LinearMap.range (prolongationMat W).mulVecLin :=
  (range_nearKernelMat_le_range_prolongationMat_iff W V_f V_c).mpr hmul

private lemma sum_subtype_eq_sum_univ {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p]
    (f : α → ℝ) (hf : ∀ a : α, ¬ p a → f a = 0) :
    (∑ a : {a : α // p a}, f a.1) = ∑ a : α, f a := by
  have h := Fintype.sum_subtype_add_sum_subtype p f
  have hzero : (∑ a : {a : α // ¬ p a}, f a.1) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hf a.1 a.2
  linarith

private lemma sum_rowPartition_of_mem [Fintype F] [Fintype C] {pat : Finset (F × C)}
    (g : F → C → ℝ) (hg : ∀ i c, (i, c) ∉ pat → g i c = 0) :
    (∑ e : PatternIdx pat, g e.1.1 e.1.2) = ∑ i : F, ∑ c : C, g i c := by
  classical
  rw [Fintype.sum_equiv (rowPartitionEquiv pat) (fun e : PatternIdx pat ↦ g e.1.1 e.1.2)
    (fun x ↦ g x.1 x.2.1) (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_subtype_eq_sum_univ (fun c ↦ g i c) (fun c hc ↦ hg i c hc)

/-- Explicit rowwise action of `(constraintMatrix V_c pat)ᵀ` on `vecOfWeight pat W`. -/
theorem transpose_constraintMatrix_mulVec_apply [Fintype C] [DecidableEq F] [DecidableEq C]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (W : Matrix F C ℝ) (i : F) (k : K) :
    ((constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W) (i, k) =
      ((localConstraintBlock V_c pat i)ᵀ *ᵥ fun c : {c : C // (i, c) ∈ pat} ↦ W i c.1) k := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, constraintMatrix_apply, vecOfWeight_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e he ↦ ⟨e.1.2, (Finset.mem_filter.mp he).2 ▸ e.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun c _ ↦ ?_) (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact Subtype.ext (Prod.ext (he₁.trans he₂.symm) (congrArg Subtype.val h))
  · exact ⟨⟨(i, c.1), c.2⟩, by simp, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [he]

/-- For `W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`,
`(constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W` computes `W * V_c` entrywise. -/
theorem transpose_constraintMatrix_mulVec_of_mem [Fintype C] [DecidableEq F]
    (V_c : Matrix C K ℝ) {pat : Finset (F × C)} {W : Matrix F C ℝ}
    (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) (i : F) (k : K) :
    ((constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W) (i, k) = (W * V_c) i k := by
  classical
  rw [transpose_constraintMatrix_mulVec_apply]
  have hsub : (∑ c : {c : C // (i, c) ∈ pat}, V_c c.1 k * W i c.1) =
      ∑ c : C, W i c * V_c c k := by
    calc
      (∑ c : {c : C // (i, c) ∈ pat}, V_c c.1 k * W i c.1)
          = ∑ c : {c : C // (i, c) ∈ pat}, W i c.1 * V_c c.1 k :=
              Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      _ = ∑ c : C, W i c * V_c c k :=
            sum_subtype_eq_sum_univ (fun c ↦ W i c * V_c c k) fun c hc ↦ by
              rw [(Matrix.mem_sparsitySubmodule_iff.mp hW) i c (by simpa using hc), zero_mul]
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hsub

/-- For `W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`, the global constraint
`(constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W = constraintRhs V_f` holds if and only if
`W * V_c = V_f`. -/
theorem transpose_constraintMatrix_mulVec_eq_iff [Fintype C] [DecidableEq F]
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) {pat : Finset (F × C)} {W : Matrix F C ℝ}
    (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W = constraintRhs V_f ↔ W * V_c = V_f := by
  rw [funext_iff, Prod.forall, ← Matrix.ext_iff]
  refine forall₂_congr fun i k ↦ ?_
  rw [transpose_constraintMatrix_mulVec_of_mem V_c hW i k, constraintRhs_apply]

/-- Rowwise characterization of `W * V_c = V_f`:
`∀ i : F, V_cᵀ *ᵥ (fun c ↦ W i c) = fun k ↦ V_f i k`. -/
theorem mul_eq_iff_forall_row [Fintype C] (W : Matrix F C ℝ) (V_f : Matrix F K ℝ)
    (V_c : Matrix C K ℝ) :
    W * V_c = V_f ↔ ∀ i : F, V_cᵀ *ᵥ (fun c ↦ W i c) = fun k ↦ V_f i k := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun k ↦ ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- For `W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`, the full-row near-kernel condition
`∀ i, V_cᵀ *ᵥ (fun c ↦ W i c) = fun k ↦ V_f i k` is equivalent to the compressed local block
condition `∀ i, (localConstraintBlock V_c pat i)ᵀ *ᵥ (fun c ↦ W i c.1) = fun k ↦ V_f i k`. -/
theorem forall_row_iff_forall_localConstraintBlock [Fintype C] [DecidableEq F] [DecidableEq C]
    {pat : Finset (F × C)} (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) {W : Matrix F C ℝ}
    (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    (∀ i : F, V_cᵀ *ᵥ (fun c ↦ W i c) = fun k ↦ V_f i k) ↔
      ∀ i : F, (localConstraintBlock V_c pat i)ᵀ *ᵥ
          (fun c : {c : C // (i, c) ∈ pat} ↦ W i c.1) =
        fun k ↦ V_f i k := by
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  have hsum : (∑ c : {c : C // (i, c) ∈ pat}, V_c c.1 k * W i c.1) =
      ∑ c : C, V_c c k * W i c :=
    sum_subtype_eq_sum_univ (fun c ↦ V_c c k * W i c) fun c hc ↦ by
      rw [(Matrix.mem_sparsitySubmodule_iff.mp hW) i c (by simpa using hc), mul_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, localConstraintBlock_apply]
  rw [hsum]

/-- Four-way equivalence (`List.TFAE`) between the global matrix constraint `Bᵀ *ᵥ w = g`,
full matrix identity `W * V_c = V_f`, rowwise constraint `V_cᵀ *ᵥ w_i = v_i`, and compressed
row-support constraint `(localConstraintBlock V_c pat i)ᵀ *ᵥ w̄_i = v_i` when
`W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`. -/
theorem nearKernel_constraints_tfae [Fintype C] [DecidableEq F] [DecidableEq C]
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) {pat : Finset (F × C)} {W : Matrix F C ℝ}
    (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    List.TFAE [
      (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W = constraintRhs V_f,
      W * V_c = V_f,
      ∀ i : F, V_cᵀ *ᵥ (fun c ↦ W i c) = fun k ↦ V_f i k,
      ∀ i : F, (localConstraintBlock V_c pat i)ᵀ *ᵥ
          (fun c : {c : C // (i, c) ∈ pat} ↦ W i c.1) =
        fun k ↦ V_f i k
    ] := by
  tfae_have 1 ↔ 2 := transpose_constraintMatrix_mulVec_eq_iff V_c V_f hW
  tfae_have 2 ↔ 3 := mul_eq_iff_forall_row W V_f V_c
  tfae_have 3 ↔ 4 := forall_row_iff_forall_localConstraintBlock V_c V_f hW
  tfae_finish

end NearKernelConstraints

/-! ### 4. Energy matrix positivity, trace identity, matrix-free SpMM, and KKT optimality -/

section EnergyAndKKT

variable {F C K : Type*}

private lemma posDef_submatrix_equiv {m n : Type*} {M : Matrix n n ℝ} (e : m ≃ n) :
    (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

private lemma posDef_blockDiagonal' [DecidableEq C] [Finite C] {m : C → Type*}
    [∀ c, Finite (m c)] {M : ∀ c : C, Matrix (m c) (m c) ℝ}
    (hM : ∀ c : C, (M c).PosDef) :
    (Matrix.blockDiagonal' M).PosDef := by
  have _ : Fintype C := Fintype.ofFinite C
  have _ : ∀ c, Fintype (m c) := fun c ↦ Fintype.ofFinite (m c)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_blockDiagonal'_iff]
    exact fun c ↦ (hM c).isHermitian
  · have hquad : star x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
        ∑ c : C, star (fun i : m c ↦ x ⟨c, i⟩) ⬝ᵥ (M c *ᵥ fun i : m c ↦ x ⟨c, i⟩) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Fintype.sum_sigma, Fintype.sum_eq_single c]
      · simp
      · intro c' hc'
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne M i j hc'.symm, zero_mul]
    rw [hquad]
    have hxc : ∃ c₀ : C, (fun i : m c₀ ↦ x ⟨c₀, i⟩) ≠ 0 := by
      by_contra hnone
      apply hx
      ext ⟨c, i⟩
      exact congr_fun (not_ne_iff.mp (not_exists.mp hnone c)) i
    obtain ⟨c₀, hc₀⟩ := hxc
    exact Finset.sum_pos' (fun c _ ↦ (hM c).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨c₀, Finset.mem_univ c₀, (hM c₀).dotProduct_mulVec_pos hc₀⟩

/-- Whenever `A_ff : Matrix F F ℝ` is symmetric positive definite, `energyMatrix A_ff pat` is
symmetric positive definite on `PatternIdx pat`. -/
theorem posDef_energyMatrix [Finite C] [DecidableEq C]
    {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef) (pat : Finset (F × C)) :
    (energyMatrix A_ff pat).PosDef := by
  have _ : ∀ c : C, Finite {i : F // (i, c) ∈ pat} := fun c ↦
    Finite.of_injective (fun i : {i : F // (i, c) ∈ pat} ↦ (⟨(i.1, c), i.2⟩ : PatternIdx pat))
      fun _ _ h ↦ Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1
  rw [← posDef_submatrix_equiv (colPartitionEquiv pat).symm,
    energyMatrix_submatrix_colPartitionEquiv]
  exact posDef_blockDiagonal' fun c ↦ hA_ff.submatrix Subtype.val_injective

/-- Action of `energyMatrix A_ff pat` on `vecOfWeight pat W` in terms of `localEnergyBlock`. -/
theorem energyMatrix_mulVec_apply [Fintype F] [DecidableEq F] [DecidableEq C]
    (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) (W : Matrix F C ℝ) (e : PatternIdx pat) :
    (energyMatrix A_ff pat *ᵥ vecOfWeight pat W) e =
      (localEnergyBlock A_ff pat e.1.2 *ᵥ fun j : {j : F // (j, e.1.2) ∈ pat} ↦ W j.1 e.1.2)
        ⟨e.1.1, e.2⟩ := by
  rw [Matrix.mulVec, dotProduct]
  simp only [energyMatrix_apply, vecOfWeight_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e' he' ↦ ⟨e'.1.1, (Finset.mem_filter.mp he').2 ▸ e'.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun j _ ↦ ?_) (fun e' he' ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h) (he₁.symm.trans he₂))
  · exact ⟨⟨(j.1, e.1.2), j.2⟩, by simp, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    simp [he']

/-- For `W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`,
`(energyMatrix A_ff pat *ᵥ vecOfWeight pat W) e = (A_ff * W) e.1.1 e.1.2`. -/
theorem energyMatrix_mulVec_of_mem [Fintype F] [DecidableEq C]
    (A_ff : Matrix F F ℝ) {pat : Finset (F × C)} {W : Matrix F C ℝ}
    (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) (e : PatternIdx pat) :
    (energyMatrix A_ff pat *ᵥ vecOfWeight pat W) e = (A_ff * W) e.1.1 e.1.2 := by
  classical
  rw [energyMatrix_mulVec_apply]
  have hsum : (∑ j : {j : F // (j, e.1.2) ∈ pat}, A_ff e.1.1 j.1 * W j.1 e.1.2) =
      ∑ j : F, A_ff e.1.1 j * W j e.1.2 :=
    sum_subtype_eq_sum_univ (fun j ↦ A_ff e.1.1 j * W j e.1.2) fun j hj ↦ by
      rw [(Matrix.mem_sparsitySubmodule_iff.mp hW) j e.1.2 (by simpa using hj), mul_zero]
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hsum

/-- Block-column optimality equivalence: `energyMatrix A_ff pat *ᵥ vecOfWeight pat W =
energyRhs A_fc pat` holds if and only if every coarse column `c : C` satisfies
`localEnergyBlock A_ff pat c *ᵥ w_c = -A_fc(·, c)`. -/
theorem energyMatrix_mulVec_eq_energyRhs_iff [Fintype F] [DecidableEq F]
    [DecidableEq C] (A_ff : Matrix F F ℝ) (A_fc : Matrix F C ℝ) (pat : Finset (F × C))
    (W : Matrix F C ℝ) :
    energyMatrix A_ff pat *ᵥ vecOfWeight pat W = energyRhs A_fc pat ↔
      ∀ c : C, localEnergyBlock A_ff pat c *ᵥ (fun i : {i : F // (i, c) ∈ pat} ↦ W i.1 c) =
        -fun i : {i : F // (i, c) ∈ pat} ↦ A_fc i.1 c := by
  rw [funext_iff]
  constructor
  · intro h c; ext ⟨i, hic⟩
    have hi := h ⟨(i, c), hic⟩
    rw [energyMatrix_mulVec_apply, energyRhs_apply] at hi
    simpa using hi
  · intro hc ⟨⟨i, c⟩, hic⟩
    rw [energyMatrix_mulVec_apply, energyRhs_apply]
    simpa using congr_fun (hc c) ⟨i, hic⟩

/-- **Trace-energy quadratic identity**: for any
`W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))` and symmetric block matrix
`A = fromBlocks A_ff A_fc A_fcᵀ A_cc`,
`((prolongationMat W)ᵀ * A * prolongationMat W).trace = w ⬝ᵥ (K *ᵥ w) - 2 * (f ⬝ᵥ w) + A_cc.trace`,
where `w = vecOfWeight pat W`, `K = energyMatrix A_ff pat`, and `f = energyRhs A_fc pat`. -/
theorem energy_trace_eq [Fintype F] [Fintype C] [DecidableEq C]
    (A_ff : Matrix F F ℝ) (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ) {pat : Finset (F × C)}
    {W : Matrix F C ℝ} (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    ((prolongationMat W)ᵀ * Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *
        prolongationMat W).trace =
      vecOfWeight pat W ⬝ᵥ (energyMatrix A_ff pat *ᵥ vecOfWeight pat W) -
        2 * (energyRhs A_fc pat ⬝ᵥ vecOfWeight pat W) + A_cc.trace := by
  have hprod : (prolongationMat W)ᵀ * Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *
        prolongationMat W =
      Wᵀ * A_ff * W + Wᵀ * A_fc + A_fcᵀ * W + A_cc := by
    rw [prolongationMat_def, Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one,
      Matrix.fromCols_mul_fromRows, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.mul_assoc, add_assoc]
  have htr_cross : (A_fcᵀ * W).trace = (Wᵀ * A_fc).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hquad : vecOfWeight pat W ⬝ᵥ (energyMatrix A_ff pat *ᵥ vecOfWeight pat W) =
      (Wᵀ * A_ff * W).trace := by
    rw [dotProduct]
    have hterm : (∑ e : PatternIdx pat,
          vecOfWeight pat W e * (energyMatrix A_ff pat *ᵥ vecOfWeight pat W) e) =
        ∑ i : F, ∑ c : C, W i c * (A_ff * W) i c := by
      calc
        (∑ e : PatternIdx pat,
            vecOfWeight pat W e * (energyMatrix A_ff pat *ᵥ vecOfWeight pat W) e)
            = ∑ e : PatternIdx pat, W e.1.1 e.1.2 * (A_ff * W) e.1.1 e.1.2 :=
                Finset.sum_congr rfl fun e _ ↦ by
                  rw [vecOfWeight_apply, energyMatrix_mulVec_of_mem A_ff hW e]
        _ = ∑ i : F, ∑ c : C, W i c * (A_ff * W) i c :=
              sum_rowPartition_of_mem (fun i c ↦ W i c * (A_ff * W) i c) fun i c hc ↦ by
                rw [(Matrix.mem_sparsitySubmodule_iff.mp hW) i c (by simpa using hc), zero_mul]
    rw [hterm, Finset.sum_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
  have hlin : -(energyRhs A_fc pat ⬝ᵥ vecOfWeight pat W) = (Wᵀ * A_fc).trace := by
    rw [dotProduct]
    have hterm : (∑ e : PatternIdx pat, -(energyRhs A_fc pat e * vecOfWeight pat W e)) =
        ∑ i : F, ∑ c : C, W i c * A_fc i c := by
      calc
        (∑ e : PatternIdx pat, -(energyRhs A_fc pat e * vecOfWeight pat W e))
            = ∑ e : PatternIdx pat, W e.1.1 e.1.2 * A_fc e.1.1 e.1.2 :=
                Finset.sum_congr rfl fun e _ ↦ by
                  simp [energyRhs_apply, vecOfWeight_apply, mul_comm]
        _ = ∑ i : F, ∑ c : C, W i c * A_fc i c :=
              sum_rowPartition_of_mem (fun i c ↦ W i c * A_fc i c) fun i c hc ↦ by
                rw [(Matrix.mem_sparsitySubmodule_iff.mp hW) i c (by simpa using hc), zero_mul]
    rw [← Finset.sum_neg_distrib, hterm, Finset.sum_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.mul_apply]
  rw [hprod, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr_cross, hquad, ← hlin]
  ring

/-- **Matrix-free SpMM gradient equivalence**: for
`W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`, the reduced gradient `K *ᵥ w - f` at `e ∈ pat`
equals entry `(Sum.inl e.1.1, e.1.2)` of the sparse matrix-matrix product `A * prolongationMat W`.
-/
theorem energyMatrix_mulVec_sub_energyRhs_eq_fromBlocks_mul_prolongationMat
    [Fintype F] [Fintype C] [DecidableEq C]
    (A_ff : Matrix F F ℝ) (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ) {pat : Finset (F × C)}
    {W : Matrix F C ℝ} (hW : W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)))
    (e : PatternIdx pat) :
    (energyMatrix A_ff pat *ᵥ vecOfWeight pat W - energyRhs A_fc pat) e =
      (Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc * prolongationMat W) (Sum.inl e.1.1) e.1.2 := by
  rw [Pi.sub_apply, energyMatrix_mulVec_of_mem A_ff hW e, energyRhs_apply, sub_neg_eq_add,
    prolongationMat_def, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_apply_inl,
    Matrix.mul_one, Matrix.add_apply]

/-- **Matrix-free SpMM search-direction equivalence**: for
`ΔW ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`, the reduced Hessian action `K *ᵥ δw` at
`e ∈ pat` equals entry `(Sum.inl e.1.1, e.1.2)` of `A * Matrix.fromRows ΔW 0`. -/
theorem energyMatrix_mulVec_eq_fromBlocks_mul_fromRows_zero
    [Fintype F] [Fintype C] [DecidableEq C]
    (A_ff : Matrix F F ℝ) (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ) {pat : Finset (F × C)}
    {ΔW : Matrix F C ℝ} (hΔW : ΔW ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)))
    (e : PatternIdx pat) :
    (energyMatrix A_ff pat *ᵥ vecOfWeight pat ΔW) e =
      (Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc * Matrix.fromRows ΔW (0 : Matrix C C ℝ))
        (Sum.inl e.1.1) e.1.2 := by
  rw [energyMatrix_mulVec_of_mem A_ff hΔW e, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero,
    add_zero, Matrix.fromRows_apply_inl]

private lemma constraintMatrix_mulVec_apply [Fintype F] [Fintype K] [DecidableEq F]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (x : F × K → ℝ) (e : PatternIdx pat) :
    (constraintMatrix V_c pat *ᵥ x) e =
      (localConstraintBlock V_c pat e.1.1 *ᵥ fun k : K ↦ x (e.1.1, k)) ⟨e.1.2, e.2⟩ := by
  rw [Matrix.mulVec, dotProduct]
  simp only [constraintMatrix_apply]
  rw [Fintype.sum_equiv (Equiv.sigmaEquivProd F K).symm
    (fun jk : F × K ↦ (if e.1.1 = jk.1 then V_c e.1.2 jk.2 else 0) * x jk)
    (fun jk : Σ i : F, K ↦ (if e.1.1 = jk.1 then V_c e.1.2 jk.2 else 0) * x (jk.1, jk.2))
    (fun _ ↦ rfl), Fintype.sum_sigma, Fintype.sum_eq_single e.1.1]
  · simp [Matrix.mulVec, dotProduct]
  · intro i hi; exact Finset.sum_eq_zero fun k _ ↦ by simp [hi.symm]

private lemma injective_mulVec_iff_map_eq_zero {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    Function.Injective M.mulVec ↔ ∀ x : n → ℝ, M *ᵥ x = 0 → x = 0 :=
  ⟨fun h x hx ↦ h (by simpa [Matrix.mulVec_zero] using hx),
   fun h x y hxy ↦ sub_eq_zero.mp (h (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))⟩

/-- Full column rank equivalence: `constraintMatrix V_c pat` has injective `mulVec` if and only if
every local row-constraint block `localConstraintBlock V_c pat i` ($V_c(\mathcal{J}_i, :)$) has
injective `mulVec`. -/
theorem constraintMatrix_mulVec_injective_iff [Fintype F] [Fintype K] [DecidableEq F]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    Function.Injective (constraintMatrix V_c pat).mulVec ↔
      ∀ i : F, Function.Injective (localConstraintBlock V_c pat i).mulVec := by
  simp_rw [injective_mulVec_iff_map_eq_zero]
  constructor
  · intro hker i x hx
    let y : F × K → ℝ := fun jk ↦ if jk.1 = i then x jk.2 else 0
    have hy0 : constraintMatrix V_c pat *ᵥ y = 0 := by
      ext e
      rw [Pi.zero_apply, constraintMatrix_mulVec_apply]
      by_cases he : e.1.1 = i
      · subst he; simpa [y] using congr_fun hx ⟨e.1.2, e.2⟩
      · have hzero : (fun k : K ↦ y (e.1.1, k)) = 0 := by ext k; simp [y, he]
        simp [hzero]
    ext k
    simpa [y] using congr_fun (hker y hy0) (i, k)
  · intro hker x hx
    have hx_loc : ∀ i : F, localConstraintBlock V_c pat i *ᵥ (fun k ↦ x (i, k)) = 0 := by
      intro i; ext ⟨c, hic⟩
      have hxe := congr_fun hx ⟨(i, c), hic⟩
      rw [Pi.zero_apply, constraintMatrix_mulVec_apply] at hxe
      exact hxe
    ext ⟨i, k⟩
    exact congr_fun (hker i (fun k' ↦ x (i, k')) (hx_loc i)) k

/-- Positive definiteness of the constraint Schur matrix `Bᵀ * K⁻¹ * B` when `A_ff.PosDef` and
`Function.Injective B.mulVec`. -/
theorem posDef_schurConstraint [Fintype F] [Finite C] [Fintype K] [DecidableEq F] [DecidableEq C]
    {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef) (V_c : Matrix C K ℝ)
    (pat : Finset (F × C)) (hB : Function.Injective (constraintMatrix V_c pat).mulVec) :
    ((constraintMatrix V_c pat)ᵀ * (energyMatrix A_ff pat)⁻¹ * constraintMatrix V_c pat).PosDef :=
  by
  have hKinv : (energyMatrix A_ff pat)⁻¹.PosDef := (posDef_energyMatrix hA_ff pat).inv
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hKinv.conjTranspose_mul_mul_same hB

/-- Invertibility of the constraint Schur matrix `Bᵀ * K⁻¹ * B` when `A_ff.PosDef` and
`Function.Injective B.mulVec`. -/
theorem isUnit_schurConstraint [Fintype F] [Finite C] [Fintype K] [DecidableEq F] [DecidableEq C]
    [DecidableEq K] {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef) (V_c : Matrix C K ℝ)
    (pat : Finset (F × C)) (hB : Function.Injective (constraintMatrix V_c pat).mulVec) :
    IsUnit ((constraintMatrix V_c pat)ᵀ * (energyMatrix A_ff pat)⁻¹ * constraintMatrix V_c pat) :=
  (posDef_schurConstraint hA_ff V_c pat hB).isUnit

private lemma kkt_bridge_aux [Finite C] [DecidableEq F] [DecidableEq C]
    {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef) (pat : Finset (F × C)) :
    let Kmat := energyMatrix A_ff pat
    Kmat⁻¹.PosDef ∧ (Kmat⁻¹)⁻¹ = Kmat := by
  intro Kmat
  have hK : Kmat.PosDef := posDef_energyMatrix hA_ff pat
  have hdet : IsUnit Kmat.det := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
  exact ⟨hK.inv, Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hdet)⟩

/-- Invertibility of the `2 × 2` saddle-point KKT matrix:
`IsUnit (Matrix.fromBlocks (energyMatrix A_ff pat) (constraintMatrix V_c pat)
(constraintMatrix V_c pat)ᵀ 0)` whenever `A_ff.PosDef` and `Function.Injective B.mulVec`. -/
theorem isUnit_saddlePointMatrix [Fintype F] [Finite C] [Fintype K] [DecidableEq F]
    [DecidableEq C] [DecidableEq K] {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef)
    (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    (hB : Function.Injective (constraintMatrix V_c pat).mulVec) :
    IsUnit (Matrix.fromBlocks (energyMatrix A_ff pat) (constraintMatrix V_c pat)
      (constraintMatrix V_c pat)ᵀ (0 : Matrix (F × K) (F × K) ℝ)) := by
  obtain ⟨hKinv, hinv_inv⟩ := kkt_bridge_aux hA_ff pat
  have hGram : IsUnit ((constraintMatrix V_c pat)ᵀ * (energyMatrix A_ff pat)⁻¹ *
      (constraintMatrix V_c pat)ᵀᵀ) := by
    simpa only [Matrix.transpose_transpose] using isUnit_schurConstraint hA_ff V_c pat hB
  simpa only [hinv_inv, Matrix.transpose_transpose] using
    Matrix.isUnit_kktMatrix (C := (constraintMatrix V_c pat)ᵀ) hKinv hGram

/-- Closed-form primal-dual solution equivalence for the saddle-point KKT system via
`Matrix.kkt_mulVec_iff`. -/
theorem saddlePoint_mulVec_iff [Fintype F] [Finite C] [Fintype K] [DecidableEq F]
    [DecidableEq C] [DecidableEq K] {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef)
    (A_fc : Matrix F C ℝ) (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (pat : Finset (F × C))
    (hB : Function.Injective (constraintMatrix V_c pat).mulVec)
    (w : PatternIdx pat → ℝ) (lam : (F × K) → ℝ) :
    let Kmat := energyMatrix A_ff pat
    let Bmat := constraintMatrix V_c pat
    let fvec := energyRhs A_fc pat
    let gvec := constraintRhs V_f
    Matrix.fromBlocks Kmat Bmat Bmatᵀ (0 : Matrix (F × K) (F × K) ℝ) *ᵥ Sum.elim w lam =
        Sum.elim fvec gvec ↔
      w = Matrix.weightedMinNormSol Kmat⁻¹ Bmatᵀ gvec + Kmat⁻¹ *ᵥ fvec -
          (Kmat⁻¹ * Bmat * (Bmatᵀ * Kmat⁻¹ * Bmat)⁻¹) *ᵥ (Bmatᵀ *ᵥ (Kmat⁻¹ *ᵥ fvec)) ∧
        lam = (Bmatᵀ * Kmat⁻¹ * Bmat)⁻¹ *ᵥ (Bmatᵀ *ᵥ (Kmat⁻¹ *ᵥ fvec) - gvec) := by
  intro Kmat Bmat fvec gvec
  obtain ⟨hKinv, hinv_inv⟩ := kkt_bridge_aux hA_ff pat
  have hGram : IsUnit (Bmatᵀ * Kmat⁻¹ * Bmatᵀᵀ) := by
    simpa only [Matrix.transpose_transpose] using isUnit_schurConstraint hA_ff V_c pat hB
  simpa only [hinv_inv, Matrix.transpose_transpose] using
    Matrix.kkt_mulVec_iff (C := Bmatᵀ) hKinv hGram fvec gvec w lam

/-- Existence and uniqueness of the saddle-point KKT solution whenever `A_ff.PosDef` and
`Function.Injective (constraintMatrix V_c pat).mulVec`. -/
theorem existsUnique_saddlePoint_mulVec [Fintype F] [Finite C] [Fintype K] [DecidableEq F]
    [DecidableEq C] {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef)
    (A_fc : Matrix F C ℝ) (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (pat : Finset (F × C))
    (hB : Function.Injective (constraintMatrix V_c pat).mulVec) :
    ∃! z : PatternIdx pat ⊕ (F × K) → ℝ,
      Matrix.fromBlocks (energyMatrix A_ff pat) (constraintMatrix V_c pat)
          (constraintMatrix V_c pat)ᵀ (0 : Matrix (F × K) (F × K) ℝ) *ᵥ z =
        Sum.elim (energyRhs A_fc pat) (constraintRhs V_f) := by
  classical
  obtain ⟨hKinv, hinv_inv⟩ := kkt_bridge_aux hA_ff pat
  have hGram : IsUnit ((constraintMatrix V_c pat)ᵀ * (energyMatrix A_ff pat)⁻¹ *
      (constraintMatrix V_c pat)ᵀᵀ) := by
    simpa only [Matrix.transpose_transpose] using isUnit_schurConstraint hA_ff V_c pat hB
  simpa only [hinv_inv, Matrix.transpose_transpose] using
    Matrix.existsUnique_kkt_mulVec (C := (constraintMatrix V_c pat)ᵀ)
      hKinv hGram (energyRhs A_fc pat) (constraintRhs V_f)

private lemma energyQuad_pythagorean_of_saddlePoint [Fintype F] [Finite C] [Fintype K]
    [DecidableEq F] [DecidableEq C] {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef)
    {A_fc : Matrix F C ℝ} {V_c : Matrix C K ℝ} {V_f : Matrix F K ℝ} {pat : Finset (F × C)}
    {wStar w : PatternIdx pat → ℝ} {lamStar : (F × K) → ℝ}
    (hkkt_primal : energyMatrix A_ff pat *ᵥ wStar + constraintMatrix V_c pat *ᵥ lamStar =
      energyRhs A_fc pat)
    (hkkt_dual : (constraintMatrix V_c pat)ᵀ *ᵥ wStar = constraintRhs V_f)
    (hw : (constraintMatrix V_c pat)ᵀ *ᵥ w = constraintRhs V_f) :
    let Kmat := energyMatrix A_ff pat
    let fvec := energyRhs A_fc pat
    w ⬝ᵥ (Kmat *ᵥ w) - 2 * (fvec ⬝ᵥ w) =
      (wStar ⬝ᵥ (Kmat *ᵥ wStar) - 2 * (fvec ⬝ᵥ wStar)) +
        (w - wStar) ⬝ᵥ (Kmat *ᵥ (w - wStar)) := by
  intro Kmat fvec
  have hK : Kmat.PosDef := posDef_energyMatrix hA_ff pat
  have hK_symm : Kmatᵀ = Kmat := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  let d : PatternIdx pat → ℝ := w - wStar
  have hd_dual : (constraintMatrix V_c pat)ᵀ *ᵥ d = 0 := by
    dsimp [d]; rw [Matrix.mulVec_sub, hw, hkkt_dual, sub_self]
  have hcross : d ⬝ᵥ (Kmat *ᵥ wStar - fvec) = 0 := by
    have hres : Kmat *ᵥ wStar - fvec = -(constraintMatrix V_c pat *ᵥ lamStar) := by
      dsimp only [Kmat, fvec]; rw [← hkkt_primal]; abel
    rw [hres, dotProduct_neg, dotProduct_mulVec, ← Matrix.mulVec_transpose, hd_dual,
      zero_dotProduct, neg_zero]
  have hsymm_dot : wStar ⬝ᵥ (Kmat *ᵥ d) = d ⬝ᵥ (Kmat *ᵥ wStar) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hK_symm, dotProduct_comm]
  have hw_eq : w = wStar + d := (add_sub_cancel wStar w).symm
  conv_lhs => rw [hw_eq]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    hsymm_dot]
  have hlin : d ⬝ᵥ (Kmat *ᵥ wStar) - fvec ⬝ᵥ d = 0 := by
    simpa [dotProduct_sub, dotProduct_comm] using hcross
  linarith

/-- **Variational KKT optimality**: if `(wStar, lamStar)` solves the saddle-point KKT system
`K *ᵥ wStar + B *ᵥ lamStar = f` and `Bᵀ *ᵥ wStar = g` with `A_ff.PosDef`, then
`WStar := weightOfVec pat wStar` is feasible (`WStar ∈ sparsitySubmodule ℝ pat` and
`WStar * V_c = V_f`) and uniquely minimizes
`W ↦ ((prolongationMat W)ᵀ * Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc * prolongationMat W).trace`
over all `W ∈ {W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) | W * V_c = V_f}`. -/
theorem isLeast_energyTrace_of_saddlePoint [Fintype F] [Fintype C] [Fintype K] [DecidableEq F]
    [DecidableEq C] {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef) (A_fc : Matrix F C ℝ)
    (A_cc : Matrix C C ℝ) (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (pat : Finset (F × C))
    {wStar : PatternIdx pat → ℝ} {lamStar : (F × K) → ℝ}
    (hkkt_primal : energyMatrix A_ff pat *ᵥ wStar + constraintMatrix V_c pat *ᵥ lamStar =
      energyRhs A_fc pat)
    (hkkt_dual : (constraintMatrix V_c pat)ᵀ *ᵥ wStar = constraintRhs V_f) :
    let A := Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc
    let energyTrace : Matrix F C ℝ → ℝ :=
      fun W ↦ ((prolongationMat W)ᵀ * A * prolongationMat W).trace
    let feasible : Set (Matrix F C ℝ) :=
      {W | W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) ∧ W * V_c = V_f}
    let WStar := weightOfVec pat wStar
    WStar ∈ feasible ∧
      IsLeast (energyTrace '' feasible) (energyTrace WStar) ∧
      ∀ W ∈ feasible, energyTrace W = energyTrace WStar ↔ W = WStar := by
  intro A energyTrace feasible WStar
  have hK : (energyMatrix A_ff pat).PosDef := posDef_energyMatrix hA_ff pat
  have hWStar_mem : WStar ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) :=
    weightOfVec_mem_sparsitySubmodule pat wStar
  have hWStar_vec : vecOfWeight pat WStar = wStar := vecOfWeight_weightOfVec pat wStar
  have hWStar_mul : WStar * V_c = V_f := by
    rw [← transpose_constraintMatrix_mulVec_eq_iff V_c V_f hWStar_mem, hWStar_vec]
    exact hkkt_dual
  have hWStar_feas : WStar ∈ feasible := ⟨hWStar_mem, hWStar_mul⟩
  have hpyth : ∀ W ∈ feasible,
      energyTrace W = energyTrace WStar +
        (vecOfWeight pat W - wStar) ⬝ᵥ (energyMatrix A_ff pat *ᵥ (vecOfWeight pat W - wStar)) := by
    intro W ⟨hW_mem, hW_mul⟩
    dsimp [energyTrace, A]
    rw [energy_trace_eq A_ff A_fc A_cc hW_mem, energy_trace_eq A_ff A_fc A_cc hWStar_mem,
      hWStar_vec]
    have hw_dual : (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W = constraintRhs V_f :=
      (transpose_constraintMatrix_mulVec_eq_iff V_c V_f hW_mem).mpr hW_mul
    rw [energyQuad_pythagorean_of_saddlePoint hA_ff hkkt_primal hkkt_dual hw_dual]
    ring
  refine ⟨hWStar_feas, ⟨⟨WStar, hWStar_feas, rfl⟩, ?_⟩, fun W hW_feas ↦ ?_⟩
  · rintro _ ⟨W, hW_feas, rfl⟩
    rw [hpyth W hW_feas]
    have hnonneg : 0 ≤ (vecOfWeight pat W - wStar) ⬝ᵥ
        (energyMatrix A_ff pat *ᵥ (vecOfWeight pat W - wStar)) := by
      simpa using hK.posSemidef.dotProduct_mulVec_nonneg (vecOfWeight pat W - wStar)
    linarith
  · rw [hpyth W hW_feas]
    refine ⟨fun heq ↦ ?_, fun h ↦ by
      rw [h, hWStar_vec, sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero]⟩
    have hzero : (vecOfWeight pat W - wStar) ⬝ᵥ
        (energyMatrix A_ff pat *ᵥ (vecOfWeight pat W - wStar)) = 0 := by linarith
    have hvec_eq : vecOfWeight pat W = wStar := by
      by_contra hne
      have hpos : 0 < (vecOfWeight pat W - wStar) ⬝ᵥ
          (energyMatrix A_ff pat *ᵥ (vecOfWeight pat W - wStar)) := by
        simpa using hK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      exact hpos.ne' hzero
    calc
      W = weightOfVec pat (vecOfWeight pat W) := (weightOfVec_vecOfWeight_of_mem hW_feas.1).symm
      _ = WStar := by rw [hvec_eq]

/-- **Existence and uniqueness of the constrained energy-minimizing prolongation**: whenever
`A_ff.PosDef` and every local constraint block `localConstraintBlock V_c pat i` has injective
`mulVec`, there exists a unique matrix `WStar ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`
satisfying `WStar * V_c = V_f` that minimizes
`((prolongationMat W)ᵀ * Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc * prolongationMat W).trace`, and
its vectorization is the unique primal component of the saddle-point KKT system. -/
theorem existsUnique_energyTrace_minimizer [Fintype F] [Fintype C] [Fintype K] [DecidableEq C]
    {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef) (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ)
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (pat : Finset (F × C))
    (hloc : ∀ i : F, Function.Injective (localConstraintBlock V_c pat i).mulVec) :
    let A := Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc
    let energyTrace : Matrix F C ℝ → ℝ :=
      fun W ↦ ((prolongationMat W)ᵀ * A * prolongationMat W).trace
    let feasible : Set (Matrix F C ℝ) :=
      {W | W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) ∧ W * V_c = V_f}
    ∃! WStar : Matrix F C ℝ, WStar ∈ feasible ∧
      IsLeast (energyTrace '' feasible) (energyTrace WStar) := by
  classical
  intro A energyTrace feasible
  have hB : Function.Injective (constraintMatrix V_c pat).mulVec :=
    (constraintMatrix_mulVec_injective_iff V_c pat).mpr hloc
  obtain ⟨z, hz, _⟩ := existsUnique_saddlePoint_mulVec hA_ff A_fc V_c V_f pat hB
  let wStar : PatternIdx pat → ℝ := z ∘ Sum.inl
  let lamStar : (F × K) → ℝ := z ∘ Sum.inr
  have hz_elim : Sum.elim wStar lamStar = z := Sum.elim_comp_inl_inr z
  rw [← hz_elim, Matrix.fromBlocks_mulVec] at hz
  have hkkt_primal : energyMatrix A_ff pat *ᵥ wStar + constraintMatrix V_c pat *ᵥ lamStar =
      energyRhs A_fc pat := by simpa using congr_arg (fun fn ↦ fn ∘ Sum.inl) hz
  have hkkt_dual : (constraintMatrix V_c pat)ᵀ *ᵥ wStar = constraintRhs V_f := by
    simpa using congr_arg (fun fn ↦ fn ∘ Sum.inr) hz
  obtain ⟨hWStar_feas, hWStar_least, hWStar_uniq⟩ :=
    isLeast_energyTrace_of_saddlePoint hA_ff A_fc A_cc V_c V_f pat hkkt_primal hkkt_dual
  refine ⟨weightOfVec pat wStar, ⟨hWStar_feas, hWStar_least⟩, fun W ⟨hW_feas, hW_least⟩ ↦ ?_⟩
  have htr_eq : energyTrace W = energyTrace (weightOfVec pat wStar) :=
    le_antisymm (hW_least.2 hWStar_least.1) (hWStar_least.2 hW_least.1)
  exact (hWStar_uniq W hW_feas).mp htr_eq

end EnergyAndKKT

/-! ### 5. Concrete `Fin 2 ⊕ Fin 2` 1D-Laplacian witness -/

section ConcreteWitness

private lemma finTwo_screenedLaplacian_posDef :
    (Matrix.of ![![(3 : ℝ), -1], ![-1, 3]]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · have hq : star x ⬝ᵥ (Matrix.of ![![(3 : ℝ), -1], ![-1, 3]] *ᵥ x) =
        2 * (x 0) ^ 2 + 2 * (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hx; ext i; fin_cases i <;> simp [hboth]
    rcases hne with h0 | h1
    · have hp : 0 < 2 * (x 0) ^ 2 := by positivity
      linarith [sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
    · have hp : 0 < 2 * (x 1) ^ 2 := by positivity
      linarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]

private lemma finTwoFour_screenedLaplacian_posDef :
    (Matrix.fromBlocks (Matrix.of ![![(3 : ℝ), -1], ![-1, 3]])
      (Matrix.of ![![(-1 : ℝ), 0], ![0, -1]])
      (Matrix.of ![![(-1 : ℝ), 0], ![0, -1]])ᵀ
      (Matrix.of ![![(3 : ℝ), 0], ![0, 3]])).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      Matrix.transpose_transpose]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, rfl, rfl, ?_⟩ <;>
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · have hq : star x ⬝ᵥ (Matrix.fromBlocks (Matrix.of ![![(3 : ℝ), -1], ![-1, 3]])
          (Matrix.of ![![(-1 : ℝ), 0], ![0, -1]])
          (Matrix.of ![![(-1 : ℝ), 0], ![0, -1]])ᵀ
          (Matrix.of ![![(3 : ℝ), 0], ![0, 3]]) *ᵥ x) =
        (x (Sum.inl 0)) ^ 2 + (x (Sum.inl 1)) ^ 2 +
          2 * (x (Sum.inr 0)) ^ 2 + 2 * (x (Sum.inr 1)) ^ 2 +
          (x (Sum.inl 0) - x (Sum.inl 1)) ^ 2 +
          (x (Sum.inl 0) - x (Sum.inr 0)) ^ 2 +
          (x (Sum.inl 1) - x (Sum.inr 1)) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fintype.sum_sum_type]; ring
    rw [hq]
    have hne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inl 1) ≠ 0 ∨
        x (Sum.inr 0) ≠ 0 ∨ x (Sum.inr 1) ≠ 0 := by
      by_contra hall; push Not at hall; apply hx
      ext (i | i) <;> fin_cases i <;> simp [hall]
    have hnn : 0 ≤ (x (Sum.inl 0) - x (Sum.inl 1)) ^ 2 +
        (x (Sum.inl 0) - x (Sum.inr 0)) ^ 2 +
        (x (Sum.inl 1) - x (Sum.inr 1)) ^ 2 := by positivity
    rcases hne with h0 | h1 | h2 | h3
    · have hp : 0 < (x (Sum.inl 0)) ^ 2 := by positivity
      linarith [sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0)), sq_nonneg (x (Sum.inr 1))]
    · have hp : 0 < (x (Sum.inl 1)) ^ 2 := by positivity
      linarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 0)), sq_nonneg (x (Sum.inr 1))]
    · have hp : 0 < 2 * (x (Sum.inr 0)) ^ 2 := by positivity
      linarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 1))]
    · have hp : 0 < 2 * (x (Sum.inr 1)) ^ 2 := by positivity
      linarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0))]

/-- **Concrete `Fin 2 ⊕ Fin 2` 1D-Laplacian witness**: for the screened 1D-Laplacian
`A = fromBlocks A_ff A_fc A_fcᵀ A_cc` on `Fin 2 ⊕ Fin 2`, tentative diagonal pattern
`pat₀ = {(0, 0), (1, 1)}`, SoC matrix `S = ![![1, 1 / 2], ![1 / 2, 1]]`, expanded distance-1
pattern `pat = expandedPattern pat₀ S 1 = Finset.univ`, constant near-kernel mode
`V_c = V_f = ![1, 1]`, and optimal interpolation weights `W* = ![![5 / 8, 3 / 8], ![3 / 8, 5 / 8]]`:
1. Both `A` and `A_ff` are symmetric positive definite;
2. Pattern expansion strictly grows `pat₀` to `pat = Finset.univ`;
3. Each local constraint block `localConstraintBlock V_c pat i` has injective `mulVec`;
4. The saddle-point KKT matrix is invertible and `(w*, λ*)` with `λ* = ![-(1 / 2), -(1 / 2)] ≠ 0`
   is the unique KKT solution (`K *ᵥ w* ≠ f`, `K *ᵥ w* + B *ᵥ λ* = f`, `Bᵀ *ᵥ w* = g`);
5. `W*` satisfies `V ⊆ range(P*)`, uniquely minimizes the prolongation energy trace at `23 / 4`,
   and strictly improves upon tentative prolongation `W₀ = 1` (trace `8`). -/
theorem laplacian_fin_two_witness :
    let A_ff : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, -1], ![-1, 3]]
    let A_fc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, -1]]
    let A_cc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 3]]
    let A := Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc
    let pat₀ : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
    let pat := expandedPattern pat₀ S 1
    let V_c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let V_f : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let WStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5 / 8, 3 / 8], ![3 / 8, 5 / 8]]
    let lamStar : (Fin 2 × Fin 1) → ℝ := fun _ ↦ -(1 / 2)
    A.PosDef ∧ A_ff.PosDef ∧ pat₀ ⊂ pat ∧ pat = Finset.univ ∧
      (∀ i : Fin 2, Function.Injective (localConstraintBlock V_c pat i).mulVec) ∧
      IsUnit (Matrix.fromBlocks (energyMatrix A_ff pat) (constraintMatrix V_c pat)
        (constraintMatrix V_c pat)ᵀ (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)) ∧
      lamStar ≠ 0 ∧
      energyMatrix A_ff pat *ᵥ vecOfWeight pat WStar ≠ energyRhs A_fc pat ∧
      energyMatrix A_ff pat *ᵥ vecOfWeight pat WStar +
          constraintMatrix V_c pat *ᵥ lamStar = energyRhs A_fc pat ∧
      (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat WStar = constraintRhs V_f ∧
      LinearMap.range (nearKernelMat V_f V_c).mulVecLin ≤
        LinearMap.range (prolongationMat WStar).mulVecLin ∧
      IsLeast
        ((fun W ↦ ((prolongationMat W)ᵀ * A * prolongationMat W).trace) ''
          {W | W ∈ Matrix.sparsitySubmodule ℝ (pat : Set (Fin 2 × Fin 2)) ∧ W * V_c = V_f})
        (((prolongationMat WStar)ᵀ * A * prolongationMat WStar).trace) ∧
      ((prolongationMat WStar)ᵀ * A * prolongationMat WStar).trace = 23 / 4 ∧
      ((prolongationMat WStar)ᵀ * A * prolongationMat WStar).trace <
        ((prolongationMat W₀)ᵀ * A * prolongationMat W₀).trace ∧
      (∀ e : PatternIdx pat,
        (energyMatrix A_ff pat *ᵥ vecOfWeight pat WStar - energyRhs A_fc pat) e =
          (A * prolongationMat WStar) (Sum.inl e.1.1) e.1.2) := by
  intro A_ff A_fc A_cc A pat₀ S pat V_c V_f W₀ WStar lamStar
  have hA : A.PosDef := finTwoFour_screenedLaplacian_posDef
  have hAff : A_ff.PosDef := finTwo_screenedLaplacian_posDef
  have hpat_univ : pat = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    rintro ⟨i, c⟩
    rw [mem_expandedPattern_iff, pow_one]
    fin_cases i <;> fin_cases c <;>
      simp [S, pat₀, Matrix.mul_apply]
  have hpat_ssub : pat₀ ⊂ pat := by
    rw [hpat_univ, Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨(0, 1), Finset.mem_univ _, by decide⟩
  have hloc : ∀ i : Fin 2, Function.Injective (localConstraintBlock V_c pat i).mulVec := by
    intro i x y hxy
    have h01 : (i, (0 : Fin 2)) ∈ pat := by rw [hpat_univ]; exact Finset.mem_univ _
    ext k; fin_cases k
    simpa [Matrix.mulVec, dotProduct, V_c] using congr_fun hxy ⟨0, h01⟩
  have hB : Function.Injective (constraintMatrix V_c pat).mulVec :=
    (constraintMatrix_mulVec_injective_iff V_c pat).mpr hloc
  have hunit := isUnit_saddlePointMatrix hAff V_c pat hB
  have hlam_ne : lamStar ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (0, 0)
    norm_num [lamStar] at h0
  have hWStar_mem : WStar ∈ Matrix.sparsitySubmodule ℝ (pat : Set (Fin 2 × Fin 2)) := by
    intro i c hc; exfalso; apply hc; rw [Finset.mem_coe, hpat_univ]; exact Finset.mem_univ _
  have hkkt_primal : energyMatrix A_ff pat *ᵥ vecOfWeight pat WStar +
      constraintMatrix V_c pat *ᵥ lamStar = energyRhs A_fc pat := by
    ext e
    rw [Pi.add_apply, energyMatrix_mulVec_of_mem A_ff hWStar_mem e, energyRhs_apply]
    rcases e with ⟨⟨i, c⟩, _⟩
    have hB_e : (constraintMatrix V_c pat *ᵥ lamStar) ⟨(i, c), by assumption⟩ =
        lamStar (i, 0) := by
      rw [constraintMatrix_mulVec_apply, Matrix.mulVec, dotProduct]
      fin_cases c <;> simp [V_c]
    rw [hB_e]
    fin_cases i <;> fin_cases c <;>
      simp [A_ff, A_fc, WStar, lamStar, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hnot_unc : energyMatrix A_ff pat *ᵥ vecOfWeight pat WStar ≠ energyRhs A_fc pat := by
    intro heq
    have h00 : (0, (0 : Fin 2)) ∈ pat := by rw [hpat_univ]; exact Finset.mem_univ _
    have h1 := congr_fun heq ⟨(0, 0), h00⟩
    rw [energyMatrix_mulVec_of_mem A_ff hWStar_mem, energyRhs_apply] at h1
    simp [A_ff, A_fc, WStar, Matrix.mul_apply, Fin.sum_univ_two] at h1
    norm_num at h1
  have hkkt_dual : (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat WStar = constraintRhs V_f := by
    rw [transpose_constraintMatrix_mulVec_eq_iff V_c V_f hWStar_mem]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [WStar, V_c, V_f, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hWStar_mul : WStar * V_c = V_f :=
    (transpose_constraintMatrix_mulVec_eq_iff V_c V_f hWStar_mem).mp hkkt_dual
  have hrange := range_nearKernelMat_le_range_prolongationMat_of_mul_eq hWStar_mul
  have hleast :=
    isLeast_energyTrace_of_saddlePoint hAff A_fc A_cc V_c V_f pat hkkt_primal hkkt_dual
  rw [weightOfVec_vecOfWeight_of_mem hWStar_mem] at hleast
  have htr_opt : ((prolongationMat WStar)ᵀ * A * prolongationMat WStar).trace = 23 / 4 := by
    rw [energy_trace_eq A_ff A_fc A_cc hWStar_mem]
    have h1 : vecOfWeight pat WStar ⬝ᵥ (energyMatrix A_ff pat *ᵥ vecOfWeight pat WStar) =
        ∑ e : PatternIdx pat, WStar e.1.1 e.1.2 * (A_ff * WStar) e.1.1 e.1.2 := by
      rw [dotProduct]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [vecOfWeight_apply, energyMatrix_mulVec_of_mem A_ff hWStar_mem e]
    have h1' : vecOfWeight pat WStar ⬝ᵥ
        (energyMatrix A_ff pat *ᵥ vecOfWeight pat WStar) = 9 / 4 := by
      rw [h1, sum_rowPartition_of_mem (fun i c ↦ WStar i c * (A_ff * WStar) i c) fun i c hc ↦ by
        exfalso; apply hc; rw [hpat_univ]; exact Finset.mem_univ _]
      simp [WStar, A_ff, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have h2' : energyRhs A_fc pat ⬝ᵥ vecOfWeight pat WStar = 5 / 4 := by
      have h2 : energyRhs A_fc pat ⬝ᵥ vecOfWeight pat WStar =
          ∑ e : PatternIdx pat, (-A_fc e.1.1 e.1.2) * WStar e.1.1 e.1.2 := by rfl
      rw [h2, sum_rowPartition_of_mem (fun i c ↦ (-A_fc i c) * WStar i c) fun i c hc ↦ by
        exfalso; apply hc; rw [hpat_univ]; exact Finset.mem_univ _]
      simp [A_fc, WStar, Fin.sum_univ_two]; norm_num
    have h3' : A_cc.trace = 6 := by simp [A_cc, Matrix.trace, Fin.sum_univ_two]; norm_num
    rw [h1', h2', h3']; norm_num
  have htr_init : ((prolongationMat W₀)ᵀ * A * prolongationMat W₀).trace = 8 := by
    have hprod : (prolongationMat W₀)ᵀ * A * prolongationMat W₀ =
        W₀ᵀ * A_ff * W₀ + W₀ᵀ * A_fc + A_fcᵀ * W₀ + A_cc := by
      rw [prolongationMat_def, Matrix.transpose_fromRows, Matrix.transpose_one,
        Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one,
        Matrix.fromCols_mul_fromRows, Matrix.one_mul]
      dsimp only [W₀]
      simp only [Matrix.one_mul, Matrix.mul_one, add_assoc]
    rw [hprod, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    simp [W₀, A_ff, A_fc, A_cc, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hspmm : ∀ e : PatternIdx pat,
      (energyMatrix A_ff pat *ᵥ vecOfWeight pat WStar - energyRhs A_fc pat) e =
        (A * prolongationMat WStar) (Sum.inl e.1.1) e.1.2 :=
    fun e ↦ energyMatrix_mulVec_sub_energyRhs_eq_fromBlocks_mul_prolongationMat
      A_ff A_fc A_cc hWStar_mem e
  exact ⟨hA, hAff, hpat_ssub, hpat_univ, hloc, hunit, hlam_ne, hnot_unc, hkkt_primal, hkkt_dual,
    hrange, hleast.2.1, htr_opt, by rw [htr_opt, htr_init]; norm_num, hspmm⟩

end ConcreteWitness

end Papers.arxiv_2208_02995
