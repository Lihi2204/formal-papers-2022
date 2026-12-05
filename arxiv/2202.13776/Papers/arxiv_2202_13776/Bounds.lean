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

public import Papers.arxiv_2202_13776.Preservation

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Radius Bounds via Row and Column Sum Contractions

Formalization of Section 3 of Joseph P. Stover,
*Bounds via spectral radius-preserving row sum expansions* (`arXiv:2202.13776`):

1. **Single-step contraction bounds**: downward and upward row/column sum contractions bound the
   spectral radius from below and above via equitable component adjustments
   (`Papers.arxiv_2202_13776.perronRoot_downwardRowContraction_le`,
   `Papers.arxiv_2202_13776.perronRoot_le_upwardRowContraction`,
   `Papers.arxiv_2202_13776.perronRoot_downwardColContraction_le`,
   `Papers.arxiv_2202_13776.perronRoot_le_upwardColContraction`).
2. **Multi-step contraction and reachability monotonicity**: preservation of entrywise nonnegativity
   and spectral-radius ordering along arbitrary finite sequences of permutations, transposes,
   expansions, and contractions (`Papers.arxiv_2202_13776.perronRoot_le_of_isDownwardReachable`,
   `Papers.arxiv_2202_13776.le_perronRoot_of_isUpwardReachable`,
   `Papers.arxiv_2202_13776.perronRoot_le_of_mem_downwardContractionSetAt`,
   `Papers.arxiv_2202_13776.le_perronRoot_of_mem_upwardContractionSetAt`).
3. **Contraction-set extrema (Theorem 3.2)**: for every `n × n` nonnegative matrix
   `M` (`2 ≤ n`), the finite nonempty sets `C^↓(M)` and `C^↑(M)` satisfy
   `max_{M^↓ ∈ C^↓(M)} ρ(M^↓) ≤ ρ(M) ≤ min_{M^↑ ∈ C^↑(M)} ρ(M^↑)`
   (`Papers.arxiv_2202_13776.exists_isGreatest_perronRoot_downwardContractionSet`,
   `Papers.arxiv_2202_13776.exists_isLeast_perronRoot_upwardContractionSet`,
   `Papers.arxiv_2202_13776.perronRoot_bounds_of_contractionSets`).
4. **Standard row/column sum and `2 × 2` contraction corollaries**:
   - Corollary 3.3: `Papers.arxiv_2202_13776.minRowSum_mem_downwardContractionSet`,
     `Papers.arxiv_2202_13776.maxRowSum_mem_upwardContractionSet`,
     `Papers.arxiv_2202_13776.rowSum_bounds_perronRoot`,
     `Papers.arxiv_2202_13776.colSum_bounds_perronRoot`.
   - Corollary 3.4: `Papers.arxiv_2202_13776.perronRoot_bounds_of_two_by_two_contractionSetAt`,
     `Papers.arxiv_2202_13776.perronRoot_bounds_of_two_by_two_rowContraction`.
   - Sharpness witness for non-square diagonal blocks:
     `Papers.arxiv_2202_13776.exists_nonSquare_downwardRowContraction_gt_perronRoot`.
5. **Two-matrix spectral radius comparison (Corollary 3.5)**: comparing spectral radii of two
   nonnegative square matrices of arbitrary and possibly distinct dimensions via upward/downward
   contractions and expansions
   (`Papers.arxiv_2202_13776.perronRoot_le_of_isUpwardReachable_isDownwardReachable`,
   `Papers.arxiv_2202_13776.perronRoot_le_of_isUpwardReachable_le_isDownwardReachable`,
   `Papers.arxiv_2202_13776.perronRoot_le_of_two_by_two_rowContraction_le`).

## Main declarations

* `Papers.arxiv_2202_13776.perronRoot_downwardRowContraction_le`,
  `Papers.arxiv_2202_13776.perronRoot_le_upwardRowContraction`,
  `Papers.arxiv_2202_13776.perronRoot_downwardColContraction_le`,
  `Papers.arxiv_2202_13776.perronRoot_le_upwardColContraction`.
* `Papers.arxiv_2202_13776.perronRoot_le_of_isDownwardReachable`,
  `Papers.arxiv_2202_13776.le_perronRoot_of_isUpwardReachable`,
  `Papers.arxiv_2202_13776.perronRoot_le_of_mem_downwardContractionSetAt`,
  `Papers.arxiv_2202_13776.le_perronRoot_of_mem_upwardContractionSetAt`.
* `Papers.arxiv_2202_13776.exists_isGreatest_perronRoot_downwardContractionSet`,
  `Papers.arxiv_2202_13776.exists_isLeast_perronRoot_upwardContractionSet`,
  `Papers.arxiv_2202_13776.perronRoot_bounds_of_contractionSets`.
* `Papers.arxiv_2202_13776.rowSum_bounds_perronRoot`,
  `Papers.arxiv_2202_13776.colSum_bounds_perronRoot`,
  `Papers.arxiv_2202_13776.perronRoot_bounds_of_two_by_two_contractionSetAt`,
  `Papers.arxiv_2202_13776.perronRoot_bounds_of_two_by_two_rowContraction`,
  `Papers.arxiv_2202_13776.exists_nonSquare_downwardRowContraction_gt_perronRoot`.
* `Papers.arxiv_2202_13776.perronRoot_le_of_isUpwardReachable_isDownwardReachable`,
  `Papers.arxiv_2202_13776.perronRoot_le_of_isUpwardReachable_le_isDownwardReachable`,
  `Papers.arxiv_2202_13776.perronRoot_le_of_two_by_two_rowContraction_le`.

## Source correspondence

Corresponds to `main.tex`, Section 3:
- Lines 396–411: `Papers.arxiv_2202_13776.perronRoot_downwardRowContraction_le`,
  `Papers.arxiv_2202_13776.perronRoot_le_upwardRowContraction`,
  `Papers.arxiv_2202_13776.perronRoot_downwardColContraction_le`,
  `Papers.arxiv_2202_13776.perronRoot_le_upwardColContraction`,
  `Papers.arxiv_2202_13776.perronRoot_le_of_isDownwardReachable`,
  `Papers.arxiv_2202_13776.le_perronRoot_of_isUpwardReachable`.
- Theorem 3.2 (lines 413–420):
  `Papers.arxiv_2202_13776.exists_isGreatest_perronRoot_downwardContractionSet`,
  `Papers.arxiv_2202_13776.exists_isLeast_perronRoot_upwardContractionSet`,
  `Papers.arxiv_2202_13776.perronRoot_bounds_of_contractionSets`.
- Corollary 3.3 (lines 422–425):
  `Papers.arxiv_2202_13776.minRowSum_mem_downwardContractionSet`,
  `Papers.arxiv_2202_13776.maxRowSum_mem_upwardContractionSet`,
  `Papers.arxiv_2202_13776.rowSum_bounds_perronRoot`,
  `Papers.arxiv_2202_13776.colSum_bounds_perronRoot`.
- Corollary 3.4 (lines 428–435):
  `Papers.arxiv_2202_13776.perronRoot_bounds_of_two_by_two_contractionSetAt`,
  `Papers.arxiv_2202_13776.perronRoot_bounds_of_two_by_two_rowContraction`,
  `Papers.arxiv_2202_13776.exists_nonSquare_downwardRowContraction_gt_perronRoot`.
- Corollary 3.5 and `2 × 2` criterion (lines 496–503):
  `Papers.arxiv_2202_13776.perronRoot_le_of_isUpwardReachable_isDownwardReachable`,
  `Papers.arxiv_2202_13776.perronRoot_le_of_isUpwardReachable_le_isDownwardReachable`,
  `Papers.arxiv_2202_13776.perronRoot_le_of_two_by_two_rowContraction_le`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2202_13776

/-! ### 1. Single-Step Contraction Bounds -/

section SingleStepBounds

/-- A downward row sum contraction of an entrywise nonnegative matrix has spectral radius at most
`perronRoot M`. -/
theorem perronRoot_downwardRowContraction_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ}
    (hM : M.IsEntrywiseNonneg) :
    perronRoot (downwardRowContraction π hπ M) ≤ perronRoot M := by
  obtain ⟨hnn, hle⟩ := downwardRowAdjust_nonneg_and_le hπ hM
  have heq := perronRoot_eq_of_isEquitablePartition hπ hnn
    (isEquitablePartition_downwardRowAdjust hπ hM)
  rw [← heq]
  exact perronRoot_le_of_entrywise_le hnn hle

/-- An upward row sum contraction of an entrywise nonnegative matrix has spectral radius at least
`perronRoot M`. -/
theorem perronRoot_le_upwardRowContraction {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ}
    (hM : M.IsEntrywiseNonneg) :
    perronRoot M ≤ perronRoot (upwardRowContraction π hπ M) := by
  classical
  obtain ⟨hnn, hle⟩ := le_upwardRowAdjust hπ hM
  have heq := perronRoot_eq_of_isEquitablePartition hπ hnn
    (isEquitablePartition_upwardRowAdjust hπ M)
  rw [← heq]
  exact perronRoot_le_of_entrywise_le hM hle

/-- A downward column sum contraction of an entrywise nonnegative matrix has spectral radius at
most `perronRoot M`. -/
theorem perronRoot_downwardColContraction_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ}
    (hM : M.IsEntrywiseNonneg) :
    perronRoot (downwardColContraction π hπ M) ≤ perronRoot M := by
  rw [downwardColContraction_def, perronRoot_transpose, ← perronRoot_transpose M]
  exact perronRoot_downwardRowContraction_le hπ hM.transpose

/-- An upward column sum contraction of an entrywise nonnegative matrix has spectral radius at
least `perronRoot M`. -/
theorem perronRoot_le_upwardColContraction {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {π : ι → κ} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ}
    (hM : M.IsEntrywiseNonneg) :
    perronRoot M ≤ perronRoot (upwardColContraction π hπ M) := by
  rw [upwardColContraction_def, perronRoot_transpose, ← perronRoot_transpose M]
  exact perronRoot_le_upwardRowContraction hπ hM.transpose

end SingleStepBounds

/-! ### 2. Nonnegativity Preservation and Multi-Step Monotonicity -/

section MultiStepBounds

/-- An elementary downward contraction step preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.of_isDownwardContractionStep
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hp : p.2.IsEntrywiseNonneg) (h : IsDownwardContractionStep p q) :
    q.2.IsEntrywiseNonneg := by
  cases h with
  | perm _ _ => exact IsEntrywiseNonneg.reindex hp
  | transpose _ => exact hp.transpose
  | row _ π hπ => exact IsEntrywiseNonneg.downwardRowContraction hπ hp
  | col _ π hπ => exact IsEntrywiseNonneg.downwardColContraction hπ hp

/-- An elementary upward contraction step preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.of_isUpwardContractionStep
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hp : p.2.IsEntrywiseNonneg) (h : IsUpwardContractionStep p q) :
    q.2.IsEntrywiseNonneg := by
  cases h with
  | perm _ _ => exact IsEntrywiseNonneg.reindex hp
  | transpose _ => exact hp.transpose
  | row _ π hπ => exact IsEntrywiseNonneg.upwardRowContraction hπ hp
  | col _ π hπ => exact IsEntrywiseNonneg.upwardColContraction hπ hp

/-- A single downward reachability step preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.of_isDownwardStep
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hp : p.2.IsEntrywiseNonneg) (h : IsDownwardStep p q) :
    q.2.IsEntrywiseNonneg := by
  cases h with
  | ofExpansion hexp => exact IsEntrywiseNonneg.of_isExpansionStep hp hexp
  | rowDown _ π hπ => exact IsEntrywiseNonneg.downwardRowContraction hπ hp
  | colDown _ π hπ => exact IsEntrywiseNonneg.downwardColContraction hπ hp

/-- A single upward reachability step preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.of_isUpwardStep
    {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hp : p.2.IsEntrywiseNonneg) (h : IsUpwardStep p q) :
    q.2.IsEntrywiseNonneg := by
  cases h with
  | ofExpansion hexp => exact IsEntrywiseNonneg.of_isExpansionStep hp hexp
  | rowUp _ π hπ => exact IsEntrywiseNonneg.upwardRowContraction hπ hp
  | colUp _ π hπ => exact IsEntrywiseNonneg.upwardColContraction hπ hp

/-- Every matrix downward-reachable from an entrywise nonnegative matrix is entrywise
nonnegative. -/
theorem IsEntrywiseNonneg.of_isDownwardReachable {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsEntrywiseNonneg) (h : IsDownwardReachable M N) : N.IsEntrywiseNonneg := by
  rw [isDownwardReachable_def] at h
  suffices H : ∀ {p q : Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ},
      Relation.ReflTransGen IsDownwardStep p q → p.2.IsEntrywiseNonneg → q.2.IsEntrywiseNonneg from
    H h hM
  intro p q hgen hp
  induction hgen with
  | refl => exact hp
  | tail _ hstep ih => exact IsEntrywiseNonneg.of_isDownwardStep ih hstep

/-- Every matrix upward-reachable from an entrywise nonnegative matrix is entrywise nonnegative. -/
theorem IsEntrywiseNonneg.of_isUpwardReachable {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsEntrywiseNonneg) (h : IsUpwardReachable M N) : N.IsEntrywiseNonneg := by
  rw [isUpwardReachable_def] at h
  suffices H : ∀ {p q : Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ},
      Relation.ReflTransGen IsUpwardStep p q → p.2.IsEntrywiseNonneg → q.2.IsEntrywiseNonneg from
    H h hM
  intro p q hgen hp
  induction hgen with
  | refl => exact hp
  | tail _ hstep ih => exact IsEntrywiseNonneg.of_isUpwardStep ih hstep

/-- Every matrix in `C_s^↓(M)` is entrywise nonnegative whenever `M` is. -/
theorem IsEntrywiseNonneg.of_mem_downwardContractionSetAt {n s : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg) {N : Matrix (Fin s) (Fin s) ℝ}
    (hN : N ∈ downwardContractionSetAt M s) : N.IsEntrywiseNonneg :=
  IsEntrywiseNonneg.of_isDownwardReachable hM
    (isDownwardReachable_of_mem_downwardContractionSetAt hN)

/-- Every matrix in `C_s^↑(M)` is entrywise nonnegative whenever `M` is. -/
theorem IsEntrywiseNonneg.of_mem_upwardContractionSetAt {n s : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg) {N : Matrix (Fin s) (Fin s) ℝ}
    (hN : N ∈ upwardContractionSetAt M s) : N.IsEntrywiseNonneg :=
  IsEntrywiseNonneg.of_isUpwardReachable hM
    (isUpwardReachable_of_mem_upwardContractionSetAt hN)

private lemma perronRoot_le_of_isDownwardStep
    {p q : Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ}
    (hp : p.2.IsEntrywiseNonneg) (h : IsDownwardStep p q) :
    perronRoot q.2 ≤ perronRoot p.2 := by
  cases h with
  | ofExpansion hexp => exact (perronRoot_eq_of_isExpansionStep hexp).le
  | rowDown A π hπ => exact perronRoot_downwardRowContraction_le hπ hp
  | colDown A π hπ => exact perronRoot_downwardColContraction_le hπ hp

private lemma le_perronRoot_of_isUpwardStep
    {p q : Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ}
    (hp : p.2.IsEntrywiseNonneg) (h : IsUpwardStep p q) :
    perronRoot p.2 ≤ perronRoot q.2 := by
  cases h with
  | ofExpansion hexp => exact (perronRoot_eq_of_isExpansionStep hexp).ge
  | rowUp A π hπ => exact perronRoot_le_upwardRowContraction hπ hp
  | colUp A π hπ => exact perronRoot_le_upwardColContraction hπ hp

/-- Any matrix obtained from an entrywise nonnegative matrix `M` by permutations, transposes,
expansions, and downward row/column sum contractions satisfies `perronRoot N ≤ perronRoot M`. -/
theorem perronRoot_le_of_isDownwardReachable {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsEntrywiseNonneg) (h : IsDownwardReachable M N) :
    perronRoot N ≤ perronRoot M := by
  rw [isDownwardReachable_def] at h
  suffices H : ∀ {p q : Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ},
      Relation.ReflTransGen IsDownwardStep p q →
        p.2.IsEntrywiseNonneg → q.2.IsEntrywiseNonneg ∧ perronRoot q.2 ≤ perronRoot p.2 from
    (H h hM).2
  intro p q hgen hp
  induction hgen with
  | refl => exact ⟨hp, le_rfl⟩
  | @tail b c _ hstep ih =>
    exact ⟨IsEntrywiseNonneg.of_isDownwardStep ih.1 hstep,
      (perronRoot_le_of_isDownwardStep ih.1 hstep).trans ih.2⟩

/-- Any matrix obtained from an entrywise nonnegative matrix `M` by permutations, transposes,
expansions, and upward row/column sum contractions satisfies `perronRoot M ≤ perronRoot N`. -/
theorem le_perronRoot_of_isUpwardReachable {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsEntrywiseNonneg) (h : IsUpwardReachable M N) :
    perronRoot M ≤ perronRoot N := by
  rw [isUpwardReachable_def] at h
  suffices H : ∀ {p q : Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ},
      Relation.ReflTransGen IsUpwardStep p q →
        p.2.IsEntrywiseNonneg → q.2.IsEntrywiseNonneg ∧ perronRoot p.2 ≤ perronRoot q.2 from
    (H h hM).2
  intro p q hgen hp
  induction hgen with
  | refl => exact ⟨hp, le_rfl⟩
  | @tail b c _ hstep ih =>
    exact ⟨IsEntrywiseNonneg.of_isUpwardStep ih.1 hstep,
      ih.2.trans (le_perronRoot_of_isUpwardStep ih.1 hstep)⟩

/-- Every matrix `N ∈ C_s^↓(M)` satisfies `perronRoot N ≤ perronRoot M`. -/
theorem perronRoot_le_of_mem_downwardContractionSetAt {n s : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg) {N : Matrix (Fin s) (Fin s) ℝ}
    (hN : N ∈ downwardContractionSetAt M s) : perronRoot N ≤ perronRoot M :=
  perronRoot_le_of_isDownwardReachable hM (isDownwardReachable_of_mem_downwardContractionSetAt hN)

/-- Every matrix `N ∈ C_s^↑(M)` satisfies `perronRoot M ≤ perronRoot N`. -/
theorem le_perronRoot_of_mem_upwardContractionSetAt {n s : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg) {N : Matrix (Fin s) (Fin s) ℝ}
    (hN : N ∈ upwardContractionSetAt M s) : perronRoot M ≤ perronRoot N :=
  le_perronRoot_of_isUpwardReachable hM (isUpwardReachable_of_mem_upwardContractionSetAt hN)

/-- Every pair `p ∈ C^↓(M)` satisfies `perronRoot p.2 ≤ perronRoot M`. -/
theorem perronRoot_le_of_mem_downwardContractionSet {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg)
    {p : Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ} (hp : p ∈ downwardContractionSet M) :
    perronRoot p.2 ≤ perronRoot M :=
  perronRoot_le_of_mem_downwardContractionSetAt hM hp.2.2

/-- Every pair `p ∈ C^↑(M)` satisfies `perronRoot M ≤ perronRoot p.2`. -/
theorem le_perronRoot_of_mem_upwardContractionSet {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg)
    {p : Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ} (hp : p ∈ upwardContractionSet M) :
    perronRoot M ≤ perronRoot p.2 :=
  le_perronRoot_of_mem_upwardContractionSetAt hM hp.2.2

end MultiStepBounds

/-! ### 3. Contraction-Set Bounds and Standard / 2 × 2 Corollaries -/

section ContractionSetTheorems

/-- For `2 ≤ n`, the `1 × 1` minimum-row-sum matrix lies in `C^↓(M)`. -/
theorem minRowSum_mem_downwardContractionSet {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (⟨1, Matrix.of (fun _ _ : Fin 1 ↦
      @Finset.inf' ℝ (Fin n) _ Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ∑ j : Fin n, M i j))⟩ :
      Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) ∈ downwardContractionSet M :=
  ⟨le_rfl, Nat.lt_of_lt_of_le Nat.one_lt_two hn,
    minRowSum_mem_downwardContractionSetAt_one (by omega) M⟩

/-- For `2 ≤ n`, the `1 × 1` maximum-row-sum matrix lies in `C^↑(M)`. -/
theorem maxRowSum_mem_upwardContractionSet {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (⟨1, Matrix.of (fun _ _ : Fin 1 ↦
      @Finset.sup' ℝ (Fin n) _ Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ∑ j : Fin n, M i j))⟩ :
      Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) ∈ upwardContractionSet M :=
  ⟨le_rfl, Nat.lt_of_lt_of_le Nat.one_lt_two hn,
    maxRowSum_mem_upwardContractionSetAt_one (by omega) M⟩

/-- For `2 ≤ n`, `C^↓(M)` is nonempty. -/
theorem downwardContractionSet_nonempty {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (downwardContractionSet M).Nonempty :=
  ⟨_, minRowSum_mem_downwardContractionSet hn M⟩

/-- For `2 ≤ n`, `C^↑(M)` is nonempty. -/
theorem upwardContractionSet_nonempty {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (upwardContractionSet M).Nonempty :=
  ⟨_, maxRowSum_mem_upwardContractionSet hn M⟩

/-- For `2 ≤ n` and an entrywise nonnegative matrix `M`, the spectral radius attains a maximum on
`C^↓(M)` which is at most `perronRoot M`. -/
theorem exists_isGreatest_perronRoot_downwardContractionSet {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg) :
    ∃ p ∈ downwardContractionSet M,
      IsGreatest ((fun q : Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ ↦ perronRoot q.2) ''
        downwardContractionSet M) (perronRoot p.2) ∧
      perronRoot p.2 ≤ perronRoot M := by
  classical
  let f : (Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) → ℝ := fun q ↦ perronRoot q.2
  let S : Finset (Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) :=
    (finite_downwardContractionSet M).toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := downwardContractionSet_nonempty hn M
    exact ⟨p₀, (finite_downwardContractionSet M).mem_toFinset.mpr hp₀⟩
  obtain ⟨p, hpS, hp_max⟩ := S.exists_max_image f hS_ne
  have hp_mem : p ∈ downwardContractionSet M :=
    (finite_downwardContractionSet M).mem_toFinset.mp hpS
  refine ⟨p, hp_mem, ⟨⟨p, hp_mem, rfl⟩, ?_⟩, perronRoot_le_of_mem_downwardContractionSet hM hp_mem⟩
  rintro r ⟨q, hq, rfl⟩
  exact hp_max q ((finite_downwardContractionSet M).mem_toFinset.mpr hq)

/-- For `2 ≤ n` and an entrywise nonnegative matrix `M`, the spectral radius attains a minimum on
`C^↑(M)` which is at least `perronRoot M`. -/
theorem exists_isLeast_perronRoot_upwardContractionSet {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg) :
    ∃ p ∈ upwardContractionSet M,
      IsLeast ((fun q : Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ ↦ perronRoot q.2) ''
        upwardContractionSet M) (perronRoot p.2) ∧
      perronRoot M ≤ perronRoot p.2 := by
  classical
  let f : (Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) → ℝ := fun q ↦ perronRoot q.2
  let S : Finset (Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ) :=
    (finite_upwardContractionSet M).toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := upwardContractionSet_nonempty hn M
    exact ⟨p₀, (finite_upwardContractionSet M).mem_toFinset.mpr hp₀⟩
  obtain ⟨p, hpS, hp_min⟩ := S.exists_min_image f hS_ne
  have hp_mem : p ∈ upwardContractionSet M :=
    (finite_upwardContractionSet M).mem_toFinset.mp hpS
  refine ⟨p, hp_mem, ⟨⟨p, hp_mem, rfl⟩, ?_⟩, le_perronRoot_of_mem_upwardContractionSet hM hp_mem⟩
  rintro r ⟨q, hq, rfl⟩
  exact hp_min q ((finite_upwardContractionSet M).mem_toFinset.mpr hq)

/-- **Contraction-set bounds on the spectral radius**: for `2 ≤ n` and an entrywise nonnegative
`n × n` matrix `M`, the maximum spectral radius over `C^↓(M)` bounds `perronRoot M` from below
and the minimum spectral radius over `C^↑(M)` bounds `perronRoot M` from above, with both extrema
attained. -/
theorem perronRoot_bounds_of_contractionSets {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg) :
    sSup ((fun p : Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ ↦ perronRoot p.2) ''
      downwardContractionSet M) ≤ perronRoot M ∧
    perronRoot M ≤
      sInf ((fun p : Σ s : ℕ, Matrix (Fin s) (Fin s) ℝ ↦ perronRoot p.2) ''
        upwardContractionSet M) := by
  obtain ⟨p, -, hp_max, hp_le⟩ := exists_isGreatest_perronRoot_downwardContractionSet hn hM
  obtain ⟨q, -, hq_min, hq_le⟩ := exists_isLeast_perronRoot_upwardContractionSet hn hM
  exact ⟨hp_max.csSup_eq.symm ▸ hp_le, hq_min.csInf_eq.symm ▸ hq_le⟩

/-- **Standard row sum bounds on the spectral radius** (on `Fin n`, `1 ≤ n`), obtained directly
from the `1 × 1` contractions in `C_1^↓(M)` and `C_1^↑(M)`. -/
theorem rowSum_bounds_perronRoot_fin {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg) :
    @Finset.inf' ℝ (Fin n) _ Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ∑ j : Fin n, M i j) ≤ perronRoot M ∧
      perronRoot M ≤
        @Finset.sup' ℝ (Fin n) _ Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i : Fin n ↦ ∑ j : Fin n, M i j) := by
  let d : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦
    @Finset.inf' ℝ (Fin n) _ Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i : Fin n ↦ ∑ j : Fin n, M i j)
  let u : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦
    @Finset.sup' ℝ (Fin n) _ Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i : Fin n ↦ ∑ j : Fin n, M i j)
  have hd_mem : d ∈ downwardContractionSetAt M 1 := minRowSum_mem_downwardContractionSetAt_one hn M
  have hu_mem : u ∈ upwardContractionSetAt M 1 := maxRowSum_mem_upwardContractionSetAt_one hn M
  have hd_nn : d.IsEntrywiseNonneg := IsEntrywiseNonneg.of_mem_downwardContractionSetAt hM hd_mem
  have hu_nn : u.IsEntrywiseNonneg := IsEntrywiseNonneg.of_mem_upwardContractionSetAt hM hu_mem
  have hd_le := perronRoot_le_of_mem_downwardContractionSetAt hM hd_mem
  have hu_le := le_perronRoot_of_mem_upwardContractionSetAt hM hu_mem
  rw [perronRoot_unique hd_nn] at hd_le
  rw [perronRoot_unique hu_nn] at hu_le
  exact ⟨hd_le, hu_le⟩

/-- **Standard row sum bounds on the spectral radius** for any nonempty finite index type `ι`. -/
theorem rowSum_bounds_perronRoot {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ ∑ j : ι, M i j) ≤ perronRoot M ∧
      perronRoot M ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ∑ j : ι, M i j) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := M.reindex e e
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hM' := rowSum_bounds_perronRoot_fin hcard (M := M') (IsEntrywiseNonneg.reindex (e := e) hM)
  rw [perronRoot_reindex] at hM'
  have hsum : ∀ a : Fin (Fintype.card ι), ∑ b, M' a b = ∑ j, M (e.symm a) j := fun a ↦
    Equiv.sum_comp e.symm (fun j ↦ M (e.symm a) j)
  have hinf_le :
      Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ ∑ j : ι, M i j) ≤
        @Finset.inf' ℝ (Fin (Fintype.card ι)) _ Finset.univ ⟨⟨0, hcard⟩, Finset.mem_univ _⟩
          (fun a ↦ ∑ b, M' a b) := by
    refine Finset.le_inf' _ _ fun a _ ↦ ?_
    rw [hsum a]
    exact Finset.inf'_le (fun i : ι ↦ ∑ j : ι, M i j) (Finset.mem_univ (e.symm a))
  have hsup_le :
      @Finset.sup' ℝ (Fin (Fintype.card ι)) _ Finset.univ ⟨⟨0, hcard⟩, Finset.mem_univ _⟩
        (fun a ↦ ∑ b, M' a b) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ∑ j : ι, M i j) := by
    refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [hsum a]
    exact Finset.le_sup' (fun i : ι ↦ ∑ j : ι, M i j) (Finset.mem_univ (e.symm a))
  exact ⟨hinf_le.trans hM'.1, hM'.2.trans hsup_le⟩

/-- **Standard column sum bounds on the spectral radius** for any nonempty finite index type `ι`. -/
theorem colSum_bounds_perronRoot {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg) :
    Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ∑ i : ι, M i j) ≤ perronRoot M ∧
      perronRoot M ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ∑ i : ι, M i j) := by
  simpa [perronRoot_transpose] using rowSum_bounds_perronRoot hM.transpose

/-- **`2 × 2` contraction spectral-radius bounds**: if `A ∈ C_2^↓(M)` and `B ∈ C_2^↑(M)` for an
entrywise nonnegative matrix `M`, then `perronRoot M` lies between the explicit quadratic Perron
formulas of `A` and `B`. -/
theorem perronRoot_bounds_of_two_by_two_contractionSetAt {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsEntrywiseNonneg)
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ downwardContractionSetAt M 2) (hB : B ∈ upwardContractionSetAt M 2) :
    A.trace / 2 + Real.sqrt ((A.trace / 2) ^ 2 - A.det) ≤ perronRoot M ∧
      perronRoot M ≤ B.trace / 2 + Real.sqrt ((B.trace / 2) ^ 2 - B.det) := by
  have hA_nn := IsEntrywiseNonneg.of_mem_downwardContractionSetAt hM hA
  have hB_nn := IsEntrywiseNonneg.of_mem_upwardContractionSetAt hM hB
  rw [← perronRoot_fin_two hA_nn, ← perronRoot_fin_two hB_nn]
  exact ⟨perronRoot_le_of_mem_downwardContractionSetAt hM hA,
    le_perronRoot_of_mem_upwardContractionSetAt hM hB⟩

/-- **`2 × 2` single-step row-contraction spectral-radius bounds**: for any surjective partitions
`π₁, π₂ : ι → Fin 2`, the `2 × 2` downward and upward row contractions give explicit quadratic
lower and upper bounds on `perronRoot M`. -/
theorem perronRoot_bounds_of_two_by_two_rowContraction {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsEntrywiseNonneg)
    {π₁ π₂ : ι → Fin 2} (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂) :
    let A := downwardRowContraction π₁ hπ₁ M
    let B := upwardRowContraction π₂ hπ₂ M
    A.trace / 2 + Real.sqrt ((A.trace / 2) ^ 2 - A.det) ≤ perronRoot M ∧
      perronRoot M ≤ B.trace / 2 + Real.sqrt ((B.trace / 2) ^ 2 - B.det) := by
  dsimp only
  rw [← perronRoot_fin_two (IsEntrywiseNonneg.downwardRowContraction hπ₁ hM),
    ← perronRoot_fin_two (IsEntrywiseNonneg.upwardRowContraction hπ₂ hM)]
  exact ⟨perronRoot_downwardRowContraction_le hπ₁ hM, perronRoot_le_upwardRowContraction hπ₂ hM⟩

/-- Sharpness witness for requiring square diagonal blocks in contractions: partitioning the
`3 × 3` matrix `N = [[1, 1, 4], [1, 2, 1], [2, 1, 1]]` along rows `(1 + 2)` and columns `(2 + 1)`
produces the non-square minimum-row-sum matrix `M = [[2, 4], [3, 1]]` with
`perronRoot N < 5 = perronRoot M`. -/
theorem exists_nonSquare_downwardRowContraction_gt_perronRoot :
    ∃ (N : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      N.IsEntrywiseNonneg ∧ M.IsEntrywiseNonneg ∧
      M 0 0 = N 0 0 + N 0 1 ∧
      M 0 1 = N 0 2 ∧
      M 1 0 = min (N 1 0 + N 1 1) (N 2 0 + N 2 1) ∧
      M 1 1 = min (N 1 2) (N 2 2) ∧
      perronRoot N < perronRoot M := by
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of (![![1, 1, 4], ![1, 2, 1], ![2, 1, 1]] : Fin 3 → Fin 3 → ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (![![2, 4], ![3, 1]] : Fin 2 → Fin 2 → ℝ)
  have hN_nn : N.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [N]
  have hM_nn : M.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_rho : perronRoot M = 5 := by
    rw [perronRoot_fin_two hM_nn]
    have htr : M.trace = 3 := by simp [M, trace_fin_two]; norm_num
    have hdt : M.det = -10 := by simp [M, det_fin_two]; norm_num
    rw [htr, hdt]
    have hsqrt : Real.sqrt ((3 / 2 : ℝ) ^ 2 - -10) = 7 / 2 := by
      rw [show (3 / 2 : ℝ) ^ 2 - -10 = (7 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    norm_num
  have hN_lt : perronRoot N < 5 := by
    let v : Fin 3 → ℝ := ![4, 3, 3]
    have hv_pos : ∀ i : Fin 3, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
    have hNv : ∀ i : Fin 3, (N *ᵥ v) i < (24 / 5 : ℝ) * v i := fun i ↦ by
      fin_cases i <;> simp [N, v, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    have hlt := perronRoot_lt_of_exists_pos_mulVec_lt hN_nn (by norm_num : (0 : ℝ) < 24 / 5)
      hv_pos hNv
    linarith
  refine ⟨N, M, hN_nn, hM_nn, ?_, ?_, ?_, ?_, ?_⟩
  · simp [M, N]; norm_num
  · simp [M, N]
  · simp [M, N]; norm_num
  · simp [M, N]
  · linarith

end ContractionSetTheorems

/-! ### 4. Spectral Radius Comparison of Two Matrices -/

section ComparisonCorollaries

/-- **Two-matrix spectral radius comparison (general form)**: if `Aup` is upward-reachable from
entrywise nonnegative `A`, `Bdown` is downward-reachable from entrywise nonnegative `B` (of
arbitrary, possibly distinct dimensions), and `perronRoot Aup ≤ perronRoot Bdown`, then
`perronRoot A ≤ perronRoot B`. -/
theorem perronRoot_le_of_isUpwardReachable_isDownwardReachable {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg)
    {Aup : Matrix (Fin p) (Fin p) ℝ} {Bdown : Matrix (Fin q) (Fin q) ℝ}
    (hAup : IsUpwardReachable A Aup) (hBdown : IsDownwardReachable B Bdown)
    (hρ : perronRoot Aup ≤ perronRoot Bdown) :
    perronRoot A ≤ perronRoot B :=
  (le_perronRoot_of_isUpwardReachable hA hAup).trans
    (hρ.trans (perronRoot_le_of_isDownwardReachable hB hBdown))

/-- **Two-matrix spectral radius comparison (entrywise form)**: if `Aup` (upward-reachable from
`A`) and `Bdown` (downward-reachable from `B`) have the same dimension `s` and satisfy `Aup ≤ Bdown`
entrywise, then `perronRoot A ≤ perronRoot B`. -/
theorem perronRoot_le_of_isUpwardReachable_le_isDownwardReachable {m n s : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg)
    {Aup Bdown : Matrix (Fin s) (Fin s) ℝ}
    (hAup : IsUpwardReachable A Aup) (hBdown : IsDownwardReachable B Bdown)
    (hle : ∀ i j : Fin s, Aup i j ≤ Bdown i j) :
    perronRoot A ≤ perronRoot B :=
  perronRoot_le_of_isUpwardReachable_isDownwardReachable hA hB hAup hBdown
    (perronRoot_le_of_entrywise_le (IsEntrywiseNonneg.of_isUpwardReachable hA hAup) hle)

/-- **Two-matrix `2 × 2` contraction comparison**: if the `2 × 2` upward row contraction `Aup` of
`A` and `2 × 2` downward row contraction `Bdown` of `B` satisfy the explicit quadratic spectral
radius inequality, then `perronRoot A ≤ perronRoot B`. -/
theorem perronRoot_le_of_two_by_two_rowContraction_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg)
    {πA : ι → Fin 2} (hπA : Function.Surjective πA)
    {πB : κ → Fin 2} (hπB : Function.Surjective πB)
    (hle :
      let Aup := upwardRowContraction πA hπA A
      let Bdown := downwardRowContraction πB hπB B
      Aup.trace / 2 + Real.sqrt ((Aup.trace / 2) ^ 2 - Aup.det) ≤
        Bdown.trace / 2 + Real.sqrt ((Bdown.trace / 2) ^ 2 - Bdown.det)) :
    perronRoot A ≤ perronRoot B := by
  let Aup := upwardRowContraction πA hπA A
  let Bdown := downwardRowContraction πB hπB B
  have h1 := perronRoot_le_upwardRowContraction hπA hA
  have h2 := perronRoot_downwardRowContraction_le hπB hB
  rw [perronRoot_fin_two (IsEntrywiseNonneg.upwardRowContraction hπA hA)] at h1
  rw [perronRoot_fin_two (IsEntrywiseNonneg.downwardRowContraction hπB hB)] at h2
  exact h1.trans (hle.trans h2)

end ComparisonCorollaries

end Papers.arxiv_2202_13776
