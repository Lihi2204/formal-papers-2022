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

public import Papers.arxiv_2208_02995.TentativeSetup
public import Papers.arxiv_2208_02995.EminPcgConvergence

/-!
# Full SoC Pattern Expansion, `PTENT_SetUp` from `S`, Krylov Span, and Matrix-Free Block-SGS

Companion module to `Papers.arxiv_2208_02995.TentativeSetup` and
`Papers.arxiv_2208_02995.EminPcgConvergence` covering Sections 3.0–3.4 and Section 4 of
`arXiv:2208.02995v1`:

1. **Full `(F ⊕ C)` SoC pattern expansion (Eq. (3.3), `EMIN.tex:49-56`)**: defines
   `fullPatternUnitMatrix pat`, `fullExpandedPattern pat S k`, and `fullExpandedFinePattern pat S k`
   for a general `(F ⊕ C) × (F ⊕ C)` SoC matrix `S` (allowing `F ↔ C` coupling), characterizes
   positivity of `(S^k * fullPatternUnitMatrix pat)` via `StrongReach S`
   (`pow_mul_fullPatternUnitMatrix_pos_iff`), and proves the block-diagonal and upper-block
   specializations (`pow_mul_fullPatternUnitMatrix_fromBlocks_zero_pos_iff`,
   `fullExpandedFinePattern_empty_fromBlocks`).
2. **Algorithm 1 `PTENT_SetUp(S, V, l_max)` from `S` alone (`EMIN.tex:333-381`)**: extracts
   distance-1 coarse neighbors `socCoarseNeighbors S_fc` (matching `fullExpandedFinePattern ∅ S 1`),
   runs the expansion loop from `l = 1` to `l_max` with in-loop `maxvol` selection
   (`ptentSetupStepRow`, `ptentSetupSoCLoop`, `ptentSetupFromFullSoCWeights`,
   `ptentSetupFromSoCWeights`), proves `W₀ * V_c = V_f` and the `Fintype.card K` row-sparsity
   bound, and provides `fullSoC_and_ptentSetup_witness`.
3. **Multi-node SVD-branch witness (`EMIN.tex:455-515`)**: `eminSetup_svd_branch_witness` witnesses
   both `n_l < m_l` and wide rank-deficient (`FAIL_QR`) fine rows.
4. **Exact finite-set Krylov subspace (`EMIN.tex:282-283`)**:
   `krylovSubspace_projEnergyOp_eq_span_insert`.
5. **Matrix-free block-SGS sweeps (`EMIN.tex:880-903`, `Implement.tex:64-73`)**:
   `localSGSPrecond_mulVec_iff_triangular_sweeps`.
6. **Algorithm 3 quadratic drop & Jacobi invariance (`EMIN.tex:806-807, 875-878`)**:
   `eminPcg_quadObj_step_diff` and `eminPcgSeq_eq_unprojected_of_comm`.
-/

public section

namespace Papers.arxiv_2208_02995

open Matrix
open scoped InnerProductSpace

/-! ### 1. Full `(F ⊕ C)` Block SoC Pattern Expansion (Eq. (3.3)) -/

section FullSoCPattern

variable {F C : Type*}

/-- Full `(F ⊕ C) × C` binary sparsity indicator matrix
`Pbar₀ = fromRows (patternUnitMatrix pat) 1` having `patternUnitMatrix pat` in the F-block and
identity `1` in the C-block (Eq. (3.3), `EMIN.tex:49-56`). -/
def fullPatternUnitMatrix [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) :
    Matrix (F ⊕ C) C ℝ :=
  Matrix.fromRows (patternUnitMatrix pat) (1 : Matrix C C ℝ)

theorem fullPatternUnitMatrix_def [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) :
    fullPatternUnitMatrix pat =
      Matrix.fromRows (patternUnitMatrix pat) (1 : Matrix C C ℝ) := by rfl

@[simp, grind =] theorem fullPatternUnitMatrix_apply_inl [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (i : F) (c : C) :
    fullPatternUnitMatrix pat (Sum.inl i) c = if (i, c) ∈ pat then 1 else 0 := by rfl

@[simp, grind =] theorem fullPatternUnitMatrix_apply_inr [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (c c' : C) :
    fullPatternUnitMatrix pat (Sum.inr c) c' = (1 : Matrix C C ℝ) c c' := by rfl

private lemma pow_nonneg_of_entry_nonneg' {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (hS : ∀ x y : α, 0 ≤ S x y) (k : ℕ) (x y : α) :
    0 ≤ (S ^ k) x y := by
  induction k generalizing x y with
  | zero => by_cases hxy : x = y <;> simp [hxy]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hS x z) (ih z y)

private lemma mul_pos_split' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a * b) :
    0 < a ∧ 0 < b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp at hab
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp at hab
  exact ⟨ha_pos, hb_pos⟩

private lemma pow_pos_iff_strongReach' {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (hS : ∀ x y : α, 0 ≤ S x y) (k : ℕ) (x y : α) :
    0 < (S ^ k) x y ↔ StrongReach S k x y := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, strongReach_zero_iff]
    by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, strongReach_succ_iff]
    have hterm_nonneg : ∀ z ∈ (Finset.univ : Finset α), 0 ≤ S x z * (S ^ k) z y :=
      fun z _ ↦ mul_nonneg (hS x z) (pow_nonneg_of_entry_nonneg' hS k z y)
    rw [Finset.sum_pos_iff_of_nonneg hterm_nonneg]
    constructor
    · rintro ⟨z, _, hz⟩
      obtain ⟨ha, hb⟩ := mul_pos_split' (hS x z) (pow_nonneg_of_entry_nonneg' hS k z y) hz
      exact ⟨z, ha.ne', (ih z y).mp hb⟩
    · rintro ⟨z, hzne, hreach⟩
      refine ⟨z, Finset.mem_univ z, mul_pos ?_ ((ih z y).mpr hreach)⟩
      exact lt_of_le_of_ne (hS x z) hzne.symm

/-- Every entry of `S ^ k * fullPatternUnitMatrix pat` is nonnegative whenever the full
`(F ⊕ C) × (F ⊕ C)` SoC matrix `S` has nonnegative entries. -/
theorem pow_mul_fullPatternUnitMatrix_nonneg [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] (pat : Finset (F × C))
    {S : Matrix (F ⊕ C) (F ⊕ C) ℝ} (hS : ∀ x y : F ⊕ C, 0 ≤ S x y)
    (k : ℕ) (x : F ⊕ C) (c : C) :
    0 ≤ (S ^ k * fullPatternUnitMatrix pat) x c := by
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun z _ ↦ mul_nonneg (pow_nonneg_of_entry_nonneg' hS k x z) ?_
  rcases z with j | c'
  · by_cases hjc : (j, c) ∈ pat <;> simp [hjc]
  · by_cases hc : c' = c <;> simp [hc]

/-- Exact-step characterization of positivity in `S ^ k * fullPatternUnitMatrix pat` for any
entrywise nonnegative `(F ⊕ C) × (F ⊕ C)` SoC matrix `S` (allowing `F ↔ C` coupling). -/
theorem pow_mul_fullPatternUnitMatrix_pos_iff_exact [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] (pat : Finset (F × C))
    {S : Matrix (F ⊕ C) (F ⊕ C) ℝ} (hS : ∀ x y : F ⊕ C, 0 ≤ S x y)
    (k : ℕ) (x : F ⊕ C) (c : C) :
    0 < (S ^ k * fullPatternUnitMatrix pat) x c ↔
      (∃ j : F, (j, c) ∈ pat ∧ StrongReach S k x (Sum.inl j)) ∨
        StrongReach S k x (Sum.inr c) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z ∈ (Finset.univ : Finset (F ⊕ C)),
      0 ≤ (S ^ k) x z * fullPatternUnitMatrix pat z c := fun z _ ↦ by
    refine mul_nonneg (pow_nonneg_of_entry_nonneg' hS k x z) ?_
    rcases z with j | c'
    · by_cases hjc : (j, c) ∈ pat <;> simp [hjc]
    · by_cases hc : c' = c <;> simp [hc]
  rw [Finset.sum_pos_iff_of_nonneg hterm]
  constructor
  · rintro ⟨z, _, hz⟩
    rcases z with j | c'
    · by_cases hjc : (j, c) ∈ pat
      · simp only [fullPatternUnitMatrix_apply_inl, hjc, ↓reduceIte, mul_one] at hz
        exact Or.inl ⟨j, hjc, (pow_pos_iff_strongReach' hS k x (Sum.inl j)).mp hz⟩
      · simp [hjc] at hz
    · by_cases hc : c' = c
      · subst hc
        simp only [fullPatternUnitMatrix_apply_inr, Matrix.one_apply_eq, mul_one] at hz
        exact Or.inr ((pow_pos_iff_strongReach' hS k x (Sum.inr c')).mp hz)
      · simp [hc] at hz
  · rintro (⟨j, hjc, hreach⟩ | hreach)
    · refine ⟨Sum.inl j, Finset.mem_univ _, ?_⟩
      simp only [fullPatternUnitMatrix_apply_inl, hjc, ↓reduceIte, mul_one]
      exact (pow_pos_iff_strongReach' hS k x (Sum.inl j)).mpr hreach
    · refine ⟨Sum.inr c, Finset.mem_univ _, ?_⟩
      simp only [fullPatternUnitMatrix_apply_inr, Matrix.one_apply_eq, mul_one]
      exact (pow_pos_iff_strongReach' hS k x (Sum.inr c)).mpr hreach

/-- **Full `(F ⊕ C)` pattern expansion (Eq. (3.3), `EMIN.tex:49-56`)**:
for any entrywise nonnegative `(F ⊕ C) × (F ⊕ C)` SoC matrix `S` with strictly positive diagonal
`0 < S x x`, the `(Sum.inl i, c)` entry of `S ^ k * fullPatternUnitMatrix pat` is strictly positive
iff `Sum.inl i` reaches either some `(j, c) ∈ pat` (`Sum.inl j`) or the coarse node `Sum.inr c`
in at most `k` nonzero steps of `S`. -/
theorem pow_mul_fullPatternUnitMatrix_pos_iff [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] (pat : Finset (F × C))
    {S : Matrix (F ⊕ C) (F ⊕ C) ℝ} (hS : ∀ x y : F ⊕ C, 0 ≤ S x y)
    (hdiag : ∀ x : F ⊕ C, 0 < S x x) (k : ℕ) (i : F) (c : C) :
    0 < (S ^ k * fullPatternUnitMatrix pat) (Sum.inl i) c ↔
      (∃ j : F, (j, c) ∈ pat ∧ ∃ m ≤ k, StrongReach S m (Sum.inl i) (Sum.inl j)) ∨
        (∃ m ≤ k, StrongReach S m (Sum.inl i) (Sum.inr c)) := by
  rw [pow_mul_fullPatternUnitMatrix_pos_iff_exact pat hS k (Sum.inl i) c]
  constructor
  · rintro (⟨j, hjc, hreach⟩ | hreach)
    · exact Or.inl ⟨j, hjc, k, le_rfl, hreach⟩
    · exact Or.inr ⟨k, le_rfl, hreach⟩
  · rintro (⟨j, hjc, m, hmk, hreach⟩ | ⟨m, hmk, hreach⟩)
    · exact Or.inl ⟨j, hjc, hreach.mono_of_diag_ne_zero (fun u ↦ (hdiag u).ne') hmk⟩
    · exact Or.inr (hreach.mono_of_diag_ne_zero (fun u ↦ (hdiag u).ne') hmk)

/-- Block-diagonal specialization of `pow_mul_fullPatternUnitMatrix_pos_iff` when
`S = Matrix.fromBlocks S_ff 0 0 S_cc`. -/
theorem pow_mul_fullPatternUnitMatrix_fromBlocks_zero_pos_iff [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] (pat : Finset (F × C))
    {S_ff : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S_ff i j) (hdiag : ∀ i : F, 0 < S_ff i i)
    (S_cc : Matrix C C ℝ) (k : ℕ) (i : F) (c : C) :
    0 < (Matrix.fromBlocks S_ff (0 : Matrix F C ℝ) (0 : Matrix C F ℝ) S_cc ^ k *
        fullPatternUnitMatrix pat) (Sum.inl i) c ↔
      ∃ j : F, (j, c) ∈ pat ∧ ∃ m ≤ k, StrongReach S_ff m i j := by
  have hpow : Matrix.fromBlocks S_ff (0 : Matrix F C ℝ) (0 : Matrix C F ℝ) S_cc ^ k =
      Matrix.fromBlocks (S_ff ^ k) (0 : Matrix F C ℝ) (0 : Matrix C F ℝ) (S_cc ^ k) := by
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_zero, Matrix.fromBlocks_one]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.fromBlocks_multiply, pow_succ, pow_succ]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hpow, fullPatternUnitMatrix_def, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero,
    Matrix.fromRows_apply_inl]
  exact pow_mul_patternUnitMatrix_pos_iff pat hS hdiag k i c

/-- Enlarged full `(F ⊕ C) × C` pattern induced by `S ^ k * fullPatternUnitMatrix pat`. -/
noncomputable def fullExpandedPattern [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (S : Matrix (F ⊕ C) (F ⊕ C) ℝ) (k : ℕ) : Finset ((F ⊕ C) × C) := by
  classical
  exact Finset.univ.filter fun e : (F ⊕ C) × C ↦ 0 < (S ^ k * fullPatternUnitMatrix pat) e.1 e.2

theorem fullExpandedPattern_def [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (S : Matrix (F ⊕ C) (F ⊕ C) ℝ) (k : ℕ) :
    fullExpandedPattern pat S k = by
      classical
      exact Finset.univ.filter fun e : (F ⊕ C) × C ↦
        0 < (S ^ k * fullPatternUnitMatrix pat) e.1 e.2 := by rfl

@[simp, grind =] theorem mem_fullExpandedPattern_iff [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {pat : Finset (F × C)}
    {S : Matrix (F ⊕ C) (F ⊕ C) ℝ} {k : ℕ} {e : (F ⊕ C) × C} :
    e ∈ fullExpandedPattern pat S k ↔ 0 < (S ^ k * fullPatternUnitMatrix pat) e.1 e.2 := by
  classical simp [fullExpandedPattern]

/-- Fine-block (`F × C`) sparsity pattern extracted from `S ^ k * fullPatternUnitMatrix pat`. -/
noncomputable def fullExpandedFinePattern [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (S : Matrix (F ⊕ C) (F ⊕ C) ℝ) (k : ℕ) : Finset (F × C) := by
  classical
  exact Finset.univ.filter fun e : F × C ↦
    0 < (S ^ k * fullPatternUnitMatrix pat) (Sum.inl e.1) e.2

theorem fullExpandedFinePattern_def [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (S : Matrix (F ⊕ C) (F ⊕ C) ℝ) (k : ℕ) :
    fullExpandedFinePattern pat S k = by
      classical
      exact Finset.univ.filter fun e : F × C ↦
        0 < (S ^ k * fullPatternUnitMatrix pat) (Sum.inl e.1) e.2 := by rfl

@[simp, grind =] theorem mem_fullExpandedFinePattern_iff [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {pat : Finset (F × C)}
    {S : Matrix (F ⊕ C) (F ⊕ C) ℝ} {k : ℕ} {e : F × C} :
    e ∈ fullExpandedFinePattern pat S k ↔
      0 < (S ^ k * fullPatternUnitMatrix pat) (Sum.inl e.1) e.2 := by
  classical simp [fullExpandedFinePattern]

/-- Monotonicity of `fullExpandedFinePattern pat S k` in `k` under `0 ≤ S x y` and `0 < S x x`. -/
theorem fullExpandedFinePattern_mono [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) {S : Matrix (F ⊕ C) (F ⊕ C) ℝ}
    (hS : ∀ x y : F ⊕ C, 0 ≤ S x y) (hdiag : ∀ x : F ⊕ C, 0 < S x x)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    fullExpandedFinePattern pat S k₁ ⊆ fullExpandedFinePattern pat S k₂ := by
  intro ⟨i, c⟩ hic
  rw [mem_fullExpandedFinePattern_iff, pow_mul_fullPatternUnitMatrix_pos_iff pat hS hdiag] at hic ⊢
  rcases hic with ⟨j, hjc, m, hmk, hreach⟩ | ⟨m, hmk, hreach⟩
  · exact Or.inl ⟨j, hjc, m, hmk.trans hk, hreach⟩
  · exact Or.inr ⟨m, hmk.trans hk, hreach⟩

/-- At `k = 1` with empty initial fine pattern `∅`, `(i, c) ∈ fullExpandedFinePattern ∅ S 1`
iff `0 < S (Sum.inl i) (Sum.inr c)` (distance-1 strong coarse neighbors of `i`). -/
theorem mem_fullExpandedFinePattern_empty_one [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] {S : Matrix (F ⊕ C) (F ⊕ C) ℝ}
    (hS : ∀ x y : F ⊕ C, 0 ≤ S x y) (i : F) (c : C) :
    (i, c) ∈ fullExpandedFinePattern ∅ S 1 ↔ 0 < S (Sum.inl i) (Sum.inr c) := by
  rw [mem_fullExpandedFinePattern_iff, pow_mul_fullPatternUnitMatrix_pos_iff_exact ∅ hS 1]
  simp only [Finset.notMem_empty, false_and, exists_false, false_or, strongReach_succ_iff,
    strongReach_zero_iff]
  exact ⟨fun ⟨_, hne, heq⟩ ↦ heq ▸ lt_of_le_of_ne (hS _ _) hne.symm,
    fun hpos ↦ ⟨Sum.inr c, hpos.ne', rfl⟩⟩

end FullSoCPattern

/-! ### 2. Algorithm 1 `PTENT_SetUp(S, V, l_max)` from `S` Alone & Row-Sparsity Bound -/

section AlgorithmOneFromSoC

section SocNeighbors

variable {F C : Type*}

private lemma strongReach_fromBlocks_inr_iff [DecidableEq C] (S_ff : Matrix F F ℝ)
    (S_fc : Matrix F C ℝ) (m : ℕ) (c' c : C) :
    StrongReach (Matrix.fromBlocks S_ff S_fc (0 : Matrix C F ℝ) (1 : Matrix C C ℝ)) m
      (Sum.inr c') (Sum.inr c) ↔ c' = c := by
  induction m generalizing c' with
  | zero => simp [strongReach_zero_iff]
  | succ m ih =>
    rw [strongReach_succ_iff]
    constructor
    · rintro ⟨z, hz, hreach⟩
      rcases z with j | c''
      · simp at hz
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply] at hz
        split_ifs at hz with hc
        · exact hc.trans ((ih c'').mp hreach)
        · exact False.elim (hz rfl)
    · rintro rfl; refine ⟨Sum.inr c', ?_, (ih c').mpr rfl⟩; simp

private lemma strongReach_fromBlocks_inl_inr_iff [DecidableEq C] (S_ff : Matrix F F ℝ)
    (S_fc : Matrix F C ℝ) (m : ℕ) (i : F) (c : C) :
    StrongReach (Matrix.fromBlocks S_ff S_fc (0 : Matrix C F ℝ) (1 : Matrix C C ℝ)) m
      (Sum.inl i) (Sum.inr c) ↔
      ∃ j : F, S_fc j c ≠ 0 ∧ ∃ r : ℕ, r + 1 ≤ m ∧ StrongReach S_ff r i j := by
  induction m generalizing i with
  | zero => simp [strongReach_zero_iff]
  | succ m ih =>
    rw [strongReach_succ_iff]
    constructor
    · rintro ⟨z, hz, hreach⟩
      rcases z with i' | c'
      · obtain ⟨j, hjc, r, hr, hff⟩ := (ih i').mp hreach
        exact ⟨j, hjc, r + 1, Nat.succ_le_succ hr, ⟨i', by simpa using hz, hff⟩⟩
      · rcases (strongReach_fromBlocks_inr_iff S_ff S_fc m c' c).mp hreach with rfl
        exact ⟨i, by simpa using hz, 0, Nat.succ_le_succ (Nat.zero_le m), rfl⟩
    · rintro ⟨j, hjc, r, hr, hff⟩
      rcases r with _ | r
      · rw [strongReach_zero_iff] at hff; subst hff
        exact ⟨Sum.inr c, by simpa using hjc,
          (strongReach_fromBlocks_inr_iff S_ff S_fc m c c).mpr rfl⟩
      · obtain ⟨u, hSu, hru⟩ := hff
        exact ⟨Sum.inl u, by simpa using hSu, (ih u).mpr ⟨j, hjc, r, by omega, hru⟩⟩

variable [Fintype F] [Fintype C]

/-- Distance-1 coarse neighborhood pattern `{(i, c) | S_fc i c ≠ 0}` extracted from `S_fc`. -/
noncomputable def socCoarseNeighbors (S_fc : Matrix F C ℝ) : Finset (F × C) :=
  @Finset.filter (F × C) (fun e : F × C ↦ S_fc e.1 e.2 ≠ 0) (Classical.decPred _) Finset.univ

theorem socCoarseNeighbors_def (S_fc : Matrix F C ℝ) :
    socCoarseNeighbors S_fc = @Finset.filter (F × C)
      (fun e : F × C ↦ S_fc e.1 e.2 ≠ 0) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_socCoarseNeighbors (S_fc : Matrix F C ℝ) (i : F) (c : C) :
    (i, c) ∈ socCoarseNeighbors S_fc ↔ S_fc i c ≠ 0 := by simp [socCoarseNeighbors]

/-- For `S = Matrix.fromBlocks S_ff S_fc 0 1` with `0 ≤ S_ff`, `0 < S_ff i i`, `0 ≤ S_fc`,
and `1 ≤ l`, the fine pattern `fullExpandedFinePattern ∅ S l` coincides exactly with
`expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1)` (distance-`l` coarse neighbors of
each fine node). -/
theorem fullExpandedFinePattern_empty_fromBlocks [DecidableEq F] [DecidableEq C]
    {S_ff : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S_ff i j) (hdiag : ∀ i : F, 0 < S_ff i i)
    {S_fc : Matrix F C ℝ} (hS_fc : ∀ i : F, ∀ c : C, 0 ≤ S_fc i c) {l : ℕ} (hl : 1 ≤ l) :
    fullExpandedFinePattern ∅
        (Matrix.fromBlocks S_ff S_fc (0 : Matrix C F ℝ) (1 : Matrix C C ℝ)) l =
      expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1) := by
  let S_full := Matrix.fromBlocks S_ff S_fc (0 : Matrix C F ℝ) (1 : Matrix C C ℝ)
  have hS_full : ∀ x y : F ⊕ C, 0 ≤ S_full x y := by
    rintro (i | c) (j | c')
    · exact hS i j
    · exact hS_fc i c'
    · simp [S_full]
    · simp only [S_full, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs <;> norm_num
  have hdiag_full : ∀ x : F ⊕ C, 0 < S_full x x := by
    rintro (i | c)
    · exact hdiag i
    · simp [S_full]
  ext ⟨i, c⟩
  rw [mem_fullExpandedFinePattern_iff, pow_mul_fullPatternUnitMatrix_pos_iff ∅ hS_full hdiag_full,
    mem_expandedPattern_iff, pow_mul_patternUnitMatrix_pos_iff _ hS hdiag]
  simp only [Finset.notMem_empty, false_and, exists_false, false_or, mem_socCoarseNeighbors]
  constructor
  · rintro ⟨m, hml, hreach⟩
    obtain ⟨j, hjc, r, hr, hff⟩ := (strongReach_fromBlocks_inl_inr_iff S_ff S_fc m i c).mp hreach
    exact ⟨j, hjc, r, by omega, hff⟩
  · rintro ⟨j, hjc, r, hr, hff⟩
    exact ⟨l, le_rfl, (strongReach_fromBlocks_inl_inr_iff S_ff S_fc l i c).mpr
      ⟨j, hjc, r, by omega, hff⟩⟩

end SocNeighbors

section MaxvolWeights

variable {F C K : Type*} [Fintype K] [DecidableEq K] [DecidableEq F] [DecidableEq C]

/-- Sparse `maxvol`-selected tentative row at fine node `i` when the local block
`B_i = localConstraintBlock V_c pat i` has injective `mulVec` (using the guaranteed `maxvol`
column basis `I : K → {c // (i, c) ∈ pat}`). -/
noncomputable def ptentSetupMaxvolRow (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    (i : F) (hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec) (v_i : K → ℝ) :
    C → ℝ :=
  let I := (exists_maxvol_selection_of_injective V_c pat i hinj).choose
  let w := maxvolSparseSol V_c pat i I v_i
  fun c ↦ if h : (i, c) ∈ pat then w ⟨c, h⟩ else 0

theorem ptentSetupMaxvolRow_def (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    (i : F) (hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec) (v_i : K → ℝ) :
    ptentSetupMaxvolRow V_c pat i hinj v_i =
      let I := (exists_maxvol_selection_of_injective V_c pat i hinj).choose
      let w := maxvolSparseSol V_c pat i I v_i
      fun c ↦ if h : (i, c) ∈ pat then w ⟨c, h⟩ else 0 := by rfl

private lemma ptentSetupMaxvolRow_zero_of_notMem (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    (i : F) (hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec)
    (v_i : K → ℝ) {c : C} (hc : (i, c) ∉ pat) :
    ptentSetupMaxvolRow V_c pat i hinj v_i c = 0 := by
  simp [ptentSetupMaxvolRow_def, hc]

private lemma ptentSetupMaxvolRow_card_support_le [Fintype C] (V_c : Matrix C K ℝ)
    (pat : Finset (F × C)) (i : F)
    (hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec) (v_i : K → ℝ) :
    (Finset.univ.filter fun c : C ↦ ptentSetupMaxvolRow V_c pat i hinj v_i c ≠ 0).card ≤
      Fintype.card K := by
  classical
  let I := (exists_maxvol_selection_of_injective V_c pat i hinj).choose
  have hsub : (Finset.univ.filter fun c : C ↦ ptentSetupMaxvolRow V_c pat i hinj v_i c ≠ 0) ⊆
      Finset.univ.image (fun k : K ↦ (I k).1) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases hic : (i, c) ∈ pat
    · have hrow : ptentSetupMaxvolRow V_c pat i hinj v_i c =
          maxvolSparseSol V_c pat i I v_i ⟨c, hic⟩ := by
        simp [ptentSetupMaxvolRow_def, I, hic]
      rcases support_maxvolSparseSol_subset V_c pat i I v_i
        (Function.mem_support.mpr (hrow ▸ hc)) with ⟨k, hk⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
    · exact False.elim (hc (ptentSetupMaxvolRow_zero_of_notMem V_c pat i hinj v_i hic))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma localConstraintBlock_transpose_mulVec_ptentSetupMaxvolRow [Fintype C]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec) (v_i : K → ℝ) :
    (localConstraintBlock V_c pat i)ᵀ *ᵥ
        (fun c : {c : C // (i, c) ∈ pat} ↦ ptentSetupMaxvolRow V_c pat i hinj v_i c.1) =
      v_i := by
  let hspec := (exists_maxvol_selection_of_injective V_c pat i hinj).choose_spec
  let I := (exists_maxvol_selection_of_injective V_c pat i hinj).choose
  have hrow_eq :
      (fun c : {c : C // (i, c) ∈ pat} ↦ ptentSetupMaxvolRow V_c pat i hinj v_i c.1) =
        maxvolSparseSol V_c pat i I v_i := by
    ext ⟨c, hic⟩; simp [ptentSetupMaxvolRow_def, I, hic]
  rw [hrow_eq]
  exact (localConstraintBlock_transpose_mulVec_maxvolSparseSol V_c pat i hspec.2.1 v_i).1

/-- Sparse `maxvol` tentative prolongation matrix whose rows have at most `Fintype.card K` nonzeros
while satisfying `W₀ * V_c = V_f` exactly. -/
noncomputable def ptentSetupMaxvolWeights (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C))
    (hloc : ∀ i : F, Function.Injective (localConstraintBlock V_c pat i).mulVec) :
    Matrix F C ℝ :=
  Matrix.of fun i ↦ ptentSetupMaxvolRow V_c pat i (hloc i) (fun k ↦ V_f i k)

theorem ptentSetupMaxvolWeights_def (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C))
    (hloc : ∀ i : F, Function.Injective (localConstraintBlock V_c pat i).mulVec) :
    ptentSetupMaxvolWeights V_c V_f pat hloc =
      Matrix.of fun i ↦ ptentSetupMaxvolRow V_c pat i (hloc i) (fun k ↦ V_f i k) := by rfl

@[simp, grind =] theorem ptentSetupMaxvolWeights_apply (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C))
    (hloc : ∀ i : F, Function.Injective (localConstraintBlock V_c pat i).mulVec)
    (i : F) (c : C) :
    ptentSetupMaxvolWeights V_c V_f pat hloc i c =
      ptentSetupMaxvolRow V_c pat i (hloc i) (fun k ↦ V_f i k) c := by rfl

/-- **Sparsity and exact constraint satisfaction of `maxvol` tentative prolongation**:
for every fine row `i`, `ptentSetupMaxvolWeights` has at most `Fintype.card K` nonzero entries
and satisfies `W₀ * V_c = V_f` on `pat`. -/
theorem card_support_ptentSetupMaxvolWeights_le [Fintype C] (V_c : Matrix C K ℝ)
    (V_f : Matrix F K ℝ) (pat : Finset (F × C))
    (hloc : ∀ i : F, Function.Injective (localConstraintBlock V_c pat i).mulVec) :
    let W₀ := ptentSetupMaxvolWeights V_c V_f pat hloc
    (∀ i : F, (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0).card ≤ Fintype.card K) ∧
      W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) ∧ W₀ * V_c = V_f := by
  classical
  intro W₀
  have hmem : W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) := by
    intro i c hic; rw [Finset.mem_coe] at hic
    exact ptentSetupMaxvolRow_zero_of_notMem V_c pat i (hloc i) _ hic
  have hcard : ∀ i : F, (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0).card ≤ Fintype.card K :=
    fun i ↦ ptentSetupMaxvolRow_card_support_le V_c pat i (hloc i) _
  have hmul : W₀ * V_c = V_f := by
    rw [mul_eq_iff_forall_row, forall_row_iff_forall_localConstraintBlock V_c V_f hmem]
    intro i; exact localConstraintBlock_transpose_mulVec_ptentSetupMaxvolRow V_c pat i (hloc i) _
  exact ⟨hcard, hmem, hmul⟩

end MaxvolWeights

section PtentFromSoC

variable {F C K : Type*} [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [DecidableEq K]

/-- Single-distance Algorithm 1 (`PTENT_SetUp`, `EMIN.tex:369-371`) row solve: when the local
constraint block `B_i = localConstraintBlock V_c pat i` has full rank (`Function.Injective
B_i.mulVec`), selects the `maxvol` `|K| × |K|` column basis (`ptentSetupMaxvolRow`); otherwise
computes the minimum-norm least-squares solution on `pat`. -/
noncomputable def ptentSetupStepRow (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (v_i : K → ℝ) : C → ℝ := by
  classical
  exact if hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec then
    ptentSetupMaxvolRow V_c pat i hinj v_i
  else
    let w := Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ)
      (localConstraintBlock V_c pat i)ᵀ v_i
    fun c ↦ if h : (i, c) ∈ pat then w ⟨c, h⟩ else 0

theorem ptentSetupStepRow_def (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (v_i : K → ℝ) :
    ptentSetupStepRow V_c pat i v_i = by
      classical
      exact if hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec then
        ptentSetupMaxvolRow V_c pat i hinj v_i
      else
        let w := Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ)
          (localConstraintBlock V_c pat i)ᵀ v_i
        fun c ↦ if h : (i, c) ∈ pat then w ⟨c, h⟩ else 0 := by rfl

private lemma ptentSetupStepRow_zero_of_notMem (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    (i : F) (v_i : K → ℝ) {c : C} (hc : (i, c) ∉ pat) :
    ptentSetupStepRow V_c pat i v_i c = 0 := by
  classical
  rw [ptentSetupStepRow_def]
  split_ifs with hinj
  · exact ptentSetupMaxvolRow_zero_of_notMem V_c pat i hinj v_i hc
  · simp [hc]

private lemma ptentSetupStepRow_res_zero_of_mem_range (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    (i : F) (v_i : K → ℝ)
    (hrange : v_i ∈ LinearMap.range (localConstraintBlock V_c pat i)ᵀ.mulVecLin) :
    ‖WithLp.toLp 2 (v_i - (localConstraintBlock V_c pat i)ᵀ *ᵥ
      (fun c : {c : C // (i, c) ∈ pat} ↦ ptentSetupStepRow V_c pat i v_i c.1))‖ = 0 := by
  classical
  dsimp only [ptentSetupStepRow]
  split_ifs with hinj
  · rw [localConstraintBlock_transpose_mulVec_ptentSetupMaxvolRow, sub_self]; simp
  · have hsub : (fun c : {c : C // (i, c) ∈ pat} ↦
        if h : (i, c.1) ∈ pat then Matrix.weightedMinNormSolPinv
          (1 : Matrix _ _ ℝ) (localConstraintBlock V_c pat i)ᵀ v_i ⟨c.1, h⟩
        else 0) = Matrix.weightedMinNormSolPinv
          (1 : Matrix _ _ ℝ) (localConstraintBlock V_c pat i)ᵀ v_i := by
      ext ⟨c, hc⟩; exact dite_eq_left hc
    rw [hsub, Matrix.mulVec_weightedMinNormSolPinv Matrix.PosDef.one hrange, sub_self]; simp

/-- Algorithm 1 (`PTENT_SetUp`, `EMIN.tex:365-376`) distance-expansion loop with in-loop
`maxvol` selection at each distance `l`. -/
noncomputable def ptentSetupSoCLoop (V_c : Matrix C K ℝ) (patOfDist : ℕ → Finset (F × C))
    (l_max : ℕ) (i : F) (v_i : K → ℝ) (l : ℕ) : ℕ × (C → ℝ) :=
  let pat_l := patOfDist l
  let B_l := localConstraintBlock V_c pat_l i
  let row_l := ptentSetupStepRow V_c pat_l i v_i
  if ‖WithLp.toLp 2 (v_i - B_lᵀ *ᵥ (fun c : {c : C // (i, c) ∈ pat_l} ↦ row_l c.1))‖ = 0 ∨
      l_max ≤ l then
    (l, row_l)
  else
    ptentSetupSoCLoop V_c patOfDist l_max i v_i (l + 1)
termination_by l_max - l
decreasing_by exact Nat.sub_lt_sub_left (not_le.mp fun h ↦ by simp_all) (Nat.lt_succ_self l)

theorem ptentSetupSoCLoop_def (V_c : Matrix C K ℝ) (patOfDist : ℕ → Finset (F × C))
    (l_max : ℕ) (i : F) (v_i : K → ℝ) (l : ℕ) :
    ptentSetupSoCLoop V_c patOfDist l_max i v_i l =
      let pat_l := patOfDist l
      let B_l := localConstraintBlock V_c pat_l i
      let row_l := ptentSetupStepRow V_c pat_l i v_i
      if ‖WithLp.toLp 2
            (v_i - B_lᵀ *ᵥ (fun c : {c : C // (i, c) ∈ pat_l} ↦ row_l c.1))‖ = 0 ∨
          l_max ≤ l then
        (l, row_l)
      else
        ptentSetupSoCLoop V_c patOfDist l_max i v_i (l + 1) := by
  conv_lhs => rw [ptentSetupSoCLoop]

private lemma ptentSetupSoCLoop_bounds (V_c : Matrix C K ℝ) (patOfDist : ℕ → Finset (F × C))
    (l_max : ℕ) (i : F) (v_i : K → ℝ) {k : ℕ} (hk : k ≤ l_max) :
    ∃ lStar : ℕ, k ≤ lStar ∧ lStar ≤ l_max ∧
      ptentSetupSoCLoop V_c patOfDist l_max i v_i k =
        (lStar, ptentSetupStepRow V_c (patOfDist lStar) i v_i) := by
  generalize hd : l_max - k = d
  induction d generalizing k with
  | zero =>
    have hkl : k = l_max := by omega
    subst hkl; refine ⟨k, le_rfl, le_rfl, ?_⟩; rw [ptentSetupSoCLoop]; simp
  | succ d ih =>
    rw [ptentSetupSoCLoop]; split_ifs with hstop
    · exact ⟨k, le_rfl, hk, rfl⟩
    · have hlt : k < l_max := not_le.mp fun h ↦ hstop (Or.inr h)
      obtain ⟨lStar, h1, h2, h3⟩ := ih (k := k + 1) (by omega) (by omega)
      exact ⟨lStar, Nat.le_of_succ_le h1, h2, h3⟩

private lemma ptentSetupSoCLoop_correct (V_c : Matrix C K ℝ) (patOfDist : ℕ → Finset (F × C))
    (l_max : ℕ) (i : F) (v_i : K → ℝ) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ l_max)
    (hrange : v_i ∈ LinearMap.range (localConstraintBlock V_c (patOfDist l) i)ᵀ.mulVecLin) :
    ∃ lStar : ℕ, k ≤ lStar ∧ lStar ≤ l ∧
      ‖WithLp.toLp 2 (v_i - (localConstraintBlock V_c (patOfDist lStar) i)ᵀ *ᵥ
          (fun c : {c : C // (i, c) ∈ patOfDist lStar} ↦
            ptentSetupStepRow V_c (patOfDist lStar) i v_i c.1))‖ = 0 ∧
      ptentSetupSoCLoop V_c patOfDist l_max i v_i k =
        (lStar, ptentSetupStepRow V_c (patOfDist lStar) i v_i) := by
  generalize hd : l - k = d
  induction d generalizing k with
  | zero =>
    have hkeq : k = l := by omega
    subst hkeq
    have hres0 := ptentSetupStepRow_res_zero_of_mem_range V_c (patOfDist k) i v_i hrange
    refine ⟨k, le_rfl, le_rfl, hres0, ?_⟩
    rw [ptentSetupSoCLoop]; exact ite_eq_left (Or.inl hres0)
  | succ d ih =>
    rw [ptentSetupSoCLoop]; split_ifs with hstop
    · rcases hstop with hres0 | hle
      · exact ⟨k, le_rfl, hkl, hres0, rfl⟩
      · omega
    · obtain ⟨lStar, h1, h2, h3, h4⟩ := ih (k := k + 1) (by omega) (by omega)
      exact ⟨lStar, Nat.le_of_succ_le h1, h2, h3, h4⟩

private lemma ptentSetupSoCLoop_congr_pat (V_c : Matrix C K ℝ)
    (pat₁ pat₂ : ℕ → Finset (F × C)) (l_max : ℕ) (i : F) (v_i : K → ℝ)
    (hpat : ∀ l, 1 ≤ l → l ≤ l_max → pat₁ l = pat₂ l)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ l_max) :
    ptentSetupSoCLoop V_c pat₁ l_max i v_i k = ptentSetupSoCLoop V_c pat₂ l_max i v_i k := by
  generalize hd : l_max - k = d
  induction d generalizing k with
  | zero =>
    have hkeq : k = l_max := by omega
    subst hkeq; conv_lhs => rw [ptentSetupSoCLoop]
    conv_rhs => rw [ptentSetupSoCLoop]
    rw [hpat k hk1 hk]; simp
  | succ d ih =>
    conv_lhs => rw [ptentSetupSoCLoop]
    conv_rhs => rw [ptentSetupSoCLoop]
    rw [hpat k hk1 hk]
    split_ifs with hstop
    · rfl
    · exact ih (k := k + 1) (by omega) (by omega) (by omega)

private lemma ptentSetupWeights_from_loop_aux (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (patOfDist : ℕ → Finset (F × C)) {l_max : ℕ}
    (hmono : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → patOfDist k₁ ⊆ patOfDist k₂)
    (hfeas : ∀ i : F, ∃ l : ℕ, 1 ≤ l ∧ l ≤ l_max ∧
      (fun k ↦ V_f i k) ∈ LinearMap.range (localConstraintBlock V_c (patOfDist l) i)ᵀ.mulVecLin) :
    let W₀ : Matrix F C ℝ := Matrix.of fun i ↦
      if l_max = 0 then 0 else (ptentSetupSoCLoop V_c patOfDist l_max i (fun k ↦ V_f i k) 1).2
    let dist : F → ℕ := fun i ↦
      if l_max = 0 then 0 else (ptentSetupSoCLoop V_c patOfDist l_max i (fun k ↦ V_f i k) 1).1
    W₀ ∈ Matrix.sparsitySubmodule ℝ (patOfDist l_max : Set (F × C)) ∧
      W₀ * V_c = V_f ∧
      (∀ i : F, 1 ≤ dist i ∧ dist i ≤ l_max ∧
        (Function.Injective (localConstraintBlock V_c (patOfDist (dist i)) i).mulVec →
          (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0).card ≤ Fintype.card K)) := by
  intro W₀ dist
  have hmem : W₀ ∈ Matrix.sparsitySubmodule ℝ (patOfDist l_max : Set (F × C)) := by
    rw [Matrix.mem_sparsitySubmodule_iff]
    intro i c hic; rw [Finset.mem_coe] at hic
    by_cases h0 : l_max = 0
    · simp [W₀, h0]
    · obtain ⟨lStar, _, hl_le, hloop⟩ :=
        ptentSetupSoCLoop_bounds V_c patOfDist l_max i (fun k ↦ V_f i k) (Nat.pos_of_ne_zero h0)
      have hc_not : (i, c) ∉ patOfDist lStar := fun hc_in ↦ hic (hmono hl_le hc_in)
      simp only [W₀, Matrix.of_apply, h0, ↓reduceIte, hloop]
      exact ptentSetupStepRow_zero_of_notMem V_c (patOfDist lStar) i _ hc_not
  have hdist_and_row : ∀ i : F, 1 ≤ dist i ∧ dist i ≤ l_max ∧
      (localConstraintBlock V_c (patOfDist (dist i)) i)ᵀ *ᵥ
          (fun c : {c : C // (i, c) ∈ patOfDist (dist i)} ↦ W₀ i c.1) = (fun k ↦ V_f i k) ∧
      (∀ c : C, (i, c) ∉ patOfDist (dist i) → W₀ i c = 0) ∧
      (Function.Injective (localConstraintBlock V_c (patOfDist (dist i)) i).mulVec →
        (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0).card ≤ Fintype.card K) := by
    intro i
    obtain ⟨l, hl1, hlmax, hrange⟩ := hfeas i
    have h0 : l_max ≠ 0 := by omega
    obtain ⟨lStar, hk1, hkl, hres0, hloop⟩ :=
      ptentSetupSoCLoop_correct V_c patOfDist l_max i (fun k ↦ V_f i k) hl1 hlmax hrange
    have hdist_eq : dist i = lStar := by simp [dist, h0, hloop]
    have hrow_eq : (fun c ↦ W₀ i c) =
        ptentSetupStepRow V_c (patOfDist lStar) i (fun k ↦ V_f i k) := by
      ext c; simp [W₀, h0, hloop]
    rw [hdist_eq]
    refine ⟨hk1, hkl.trans hlmax, ?_, ?_, ?_⟩
    · have h1 : (fun c : {c : C // (i, c) ∈ patOfDist lStar} ↦ W₀ i c.1) =
          fun c : {c : C // (i, c) ∈ patOfDist lStar} ↦
            ptentSetupStepRow V_c (patOfDist lStar) i (fun k ↦ V_f i k) c.1 := by
        ext c; exact congr_fun hrow_eq c.1
      rw [h1]
      exact (sub_eq_zero.mp (by simpa using congrArg WithLp.ofLp (norm_eq_zero.mp hres0))).symm
    · intro c hc; rw [congr_fun hrow_eq c]
      exact ptentSetupStepRow_zero_of_notMem V_c (patOfDist lStar) i _ hc
    · intro hinj
      have hfilt : (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0) =
          Finset.univ.filter fun c : C ↦
            ptentSetupMaxvolRow V_c (patOfDist lStar) i hinj (fun k ↦ V_f i k) c ≠ 0 := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [congr_fun hrow_eq c, ptentSetupStepRow_def]; dsimp only
        split_ifs; rfl
      rw [hfilt]; exact ptentSetupMaxvolRow_card_support_le V_c (patOfDist lStar) i hinj _
  have hmul : W₀ * V_c = V_f := by
    rw [mul_eq_iff_forall_row]
    intro i; obtain ⟨_, _, hloc_mul, hzero, _⟩ := hdist_and_row i
    rw [← hloc_mul]; ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hsum := Fintype.sum_subtype_add_sum_subtype
      (fun c : C ↦ (i, c) ∈ patOfDist (dist i)) (fun c ↦ V_c c k * W₀ i c)
    have hcomp0 : (∑ c : {c : C // ¬ (i, c) ∈ patOfDist (dist i)}, V_c c.1 k * W₀ i c.1) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by rw [hzero c.1 c.2, mul_zero]
    have hsub_lcb : (∑ c : {c : C // (i, c) ∈ patOfDist (dist i)},
        localConstraintBlock V_c (patOfDist (dist i)) i c k * W₀ i c.1) =
        ∑ c : {c : C // (i, c) ∈ patOfDist (dist i)}, V_c c.1 k * W₀ i c.1 :=
      Finset.sum_congr rfl fun c _ ↦ by rw [localConstraintBlock_apply]
    linarith
  exact ⟨hmem, hmul, fun i ↦ let h := hdist_and_row i; ⟨h.1, h.2.1, h.2.2.2.2⟩⟩

variable [Fintype F]

/-- Stopping distance `l*` selected by Algorithm 1 `PTENT_SetUp(S, V, l_max)` for a full
`(F ⊕ C) × (F ⊕ C)` SoC matrix `S` (starting at distance `l = 1`). -/
noncomputable def ptentSetupFromFullSoCDist (S : Matrix (F ⊕ C) (F ⊕ C) ℝ)
    (V_c : Matrix C K ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) : ℕ :=
  if l_max = 0 then 0
  else (ptentSetupSoCLoop V_c (fullExpandedFinePattern ∅ S) l_max i v_i 1).1

theorem ptentSetupFromFullSoCDist_def (S : Matrix (F ⊕ C) (F ⊕ C) ℝ)
    (V_c : Matrix C K ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) :
    ptentSetupFromFullSoCDist S V_c l_max i v_i = if l_max = 0 then 0
      else (ptentSetupSoCLoop V_c (fullExpandedFinePattern ∅ S) l_max i v_i 1).1 := by rfl

/-- Algorithm 1 `PTENT_SetUp(S, V, l_max)` driven by the full `(F ⊕ C) × (F ⊕ C)` SoC matrix `S`,
starting at distance `l = 1` (`fullExpandedFinePattern ∅ S 1`) with in-loop `maxvol` selection. -/
noncomputable def ptentSetupFromFullSoCWeights (S : Matrix (F ⊕ C) (F ⊕ C) ℝ)
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (l_max : ℕ) : Matrix F C ℝ :=
  Matrix.of fun i ↦ if l_max = 0 then 0
    else (ptentSetupSoCLoop V_c (fullExpandedFinePattern ∅ S) l_max i (fun k ↦ V_f i k) 1).2

theorem ptentSetupFromFullSoCWeights_def (S : Matrix (F ⊕ C) (F ⊕ C) ℝ)
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (l_max : ℕ) :
    ptentSetupFromFullSoCWeights S V_c V_f l_max = Matrix.of fun i ↦ if l_max = 0 then 0
      else (ptentSetupSoCLoop V_c (fullExpandedFinePattern ∅ S) l_max i (fun k ↦ V_f i k) 1).2 :=
  by rfl

/-- Stopping distance `l*` selected by Algorithm 1 `PTENT_SetUp` from `(S_ff, S_fc)` starting at
distance `l = 1` (`expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1)`). -/
noncomputable def ptentSetupFromSoCDist (S_ff : Matrix F F ℝ) (S_fc : Matrix F C ℝ)
    (V_c : Matrix C K ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) : ℕ :=
  if l_max = 0 then 0 else (ptentSetupSoCLoop V_c
    (fun l ↦ expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1)) l_max i v_i 1).1

theorem ptentSetupFromSoCDist_def (S_ff : Matrix F F ℝ) (S_fc : Matrix F C ℝ)
    (V_c : Matrix C K ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) :
    ptentSetupFromSoCDist S_ff S_fc V_c l_max i v_i = if l_max = 0 then 0
      else (ptentSetupSoCLoop V_c
        (fun l ↦ expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1)) l_max i v_i 1).1 := by rfl

/-- Algorithm 1 `PTENT_SetUp(S, V, l_max)` driven by `(S_ff, S_fc)`, `(V_f, V_c)`, and `l_max`:
starts at distance `l = 1` (`socCoarseNeighbors S_fc`) with in-loop `maxvol` column selection. -/
noncomputable def ptentSetupFromSoCWeights (S_ff : Matrix F F ℝ) (S_fc : Matrix F C ℝ)
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (l_max : ℕ) : Matrix F C ℝ :=
  Matrix.of fun i ↦ if l_max = 0 then 0 else (ptentSetupSoCLoop V_c
    (fun l ↦ expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1))
    l_max i (fun k ↦ V_f i k) 1).2

theorem ptentSetupFromSoCWeights_def (S_ff : Matrix F F ℝ) (S_fc : Matrix F C ℝ)
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (l_max : ℕ) :
    ptentSetupFromSoCWeights S_ff S_fc V_c V_f l_max = Matrix.of fun i ↦
      if l_max = 0 then 0 else (ptentSetupSoCLoop V_c
        (fun l ↦ expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1))
        l_max i (fun k ↦ V_f i k) 1).2 := by rfl

/-- Equivalence between `ptentSetupFromSoCWeights S_ff S_fc` and `ptentSetupFromFullSoCWeights`
applied to `Matrix.fromBlocks S_ff S_fc 0 1` when `0 ≤ S_ff`, `0 < S_ff i i`, and `0 ≤ S_fc`. -/
theorem ptentSetupFromSoCWeights_eq_full {S_ff : Matrix F F ℝ}
    (hS : ∀ i j : F, 0 ≤ S_ff i j) (hdiag : ∀ i : F, 0 < S_ff i i)
    {S_fc : Matrix F C ℝ} (hS_fc : ∀ i : F, ∀ c : C, 0 ≤ S_fc i c)
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (l_max : ℕ) :
    ptentSetupFromSoCWeights S_ff S_fc V_c V_f l_max =
      ptentSetupFromFullSoCWeights
        (Matrix.fromBlocks S_ff S_fc (0 : Matrix C F ℝ) (1 : Matrix C C ℝ))
        V_c V_f l_max := by
  ext i c
  by_cases h0 : l_max = 0
  · subst h0; simp [ptentSetupFromSoCWeights_def, ptentSetupFromFullSoCWeights_def]
  · have heq := ptentSetupSoCLoop_congr_pat V_c
      (fun l ↦ expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1))
      (fullExpandedFinePattern ∅
        (Matrix.fromBlocks S_ff S_fc (0 : Matrix C F ℝ) (1 : Matrix C C ℝ)))
      l_max i (fun k ↦ V_f i k)
      (fun l hl1 _ ↦ (fullExpandedFinePattern_empty_fromBlocks hS hdiag hS_fc hl1).symm)
      le_rfl (Nat.pos_of_ne_zero h0)
    simp [ptentSetupFromSoCWeights_def, ptentSetupFromFullSoCWeights_def, h0, heq]

/-- **Algorithm 1 `PTENT_SetUp(S, V, l_max)` feasibility and `maxvol` sparsity theorem** for a
general full `(F ⊕ C) × (F ⊕ C)` SoC matrix `S`. -/
theorem ptentSetupFromFullSoCWeights_mul_eq {S : Matrix (F ⊕ C) (F ⊕ C) ℝ}
    (hS : ∀ x y : F ⊕ C, 0 ≤ S x y) (hdiag : ∀ x : F ⊕ C, 0 < S x x)
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) {l_max : ℕ}
    (hfeas : ∀ i : F, ∃ l : ℕ, 1 ≤ l ∧ l ≤ l_max ∧
      (fun k ↦ V_f i k) ∈ LinearMap.range
        (localConstraintBlock V_c (fullExpandedFinePattern ∅ S l) i)ᵀ.mulVecLin) :
    let W₀ := ptentSetupFromFullSoCWeights S V_c V_f l_max
    W₀ ∈ Matrix.sparsitySubmodule ℝ ((fullExpandedFinePattern ∅ S l_max : Finset (F × C)) :
      Set (F × C)) ∧
    W₀ * V_c = V_f ∧
    (∀ i : F,
      let lStar := ptentSetupFromFullSoCDist S V_c l_max i (fun k ↦ V_f i k)
      1 ≤ lStar ∧ lStar ≤ l_max ∧
      (Function.Injective
          (localConstraintBlock V_c (fullExpandedFinePattern ∅ S lStar) i).mulVec →
        (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0).card ≤ Fintype.card K)) :=
  ptentSetupWeights_from_loop_aux V_c V_f (fullExpandedFinePattern ∅ S)
    (fun _ _ hk ↦ fullExpandedFinePattern_mono ∅ hS hdiag hk) hfeas

/-- **Algorithm 1 `PTENT_SetUp(S, V, l_max)` feasibility and `maxvol` sparsity theorem** from
`(S_ff, S_fc)` blocks starting at distance `l = 1` with in-loop `maxvol` selection. -/
theorem ptentSetupFromSoCWeights_mul_eq {S_ff : Matrix F F ℝ}
    (hS : ∀ i j : F, 0 ≤ S_ff i j) (hdiag : ∀ i : F, 0 < S_ff i i)
    (S_fc : Matrix F C ℝ) (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) {l_max : ℕ}
    (hfeas : ∀ i : F, ∃ l : ℕ, 1 ≤ l ∧ l ≤ l_max ∧
      (fun k ↦ V_f i k) ∈ LinearMap.range
        (localConstraintBlock V_c
          (expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1)) i)ᵀ.mulVecLin) :
    let pat₀ := socCoarseNeighbors S_fc
    let W₀ := ptentSetupFromSoCWeights S_ff S_fc V_c V_f l_max
    W₀ ∈ Matrix.sparsitySubmodule ℝ ((expandedPattern pat₀ S_ff (l_max - 1) : Finset (F × C)) :
      Set (F × C)) ∧
    W₀ * V_c = V_f ∧
    (∀ i : F,
      let lStar := ptentSetupFromSoCDist S_ff S_fc V_c l_max i (fun k ↦ V_f i k)
      1 ≤ lStar ∧ lStar ≤ l_max ∧
      (Function.Injective
          (localConstraintBlock V_c (expandedPattern pat₀ S_ff (lStar - 1)) i).mulVec →
        (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0).card ≤ Fintype.card K)) :=
  ptentSetupWeights_from_loop_aux V_c V_f
    (fun l ↦ expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1))
    (fun _ _ hk ↦
      expandedPattern_mono (socCoarseNeighbors S_fc) hS hdiag (Nat.sub_le_sub_right hk 1))
    hfeas

end PtentFromSoC

section FullSoCAndPtentWitness

/-- Concrete multi-node witness exercising general `(F ⊕ C) × (F ⊕ C)` SoC pattern expansion
and Algorithm 1 `PTENT_SetUp(S, V, l_max)` starting at `l = 1` with in-loop `maxvol` selection. -/
theorem fullSoC_and_ptentSetup_witness :
    let S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks
        (Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]) (Matrix.of ![![0, 0], ![0, 1]])
        (Matrix.of ![![1, 0], ![0, 0]]) (Matrix.of ![![1, 1 / 2], ![0, 1]])
    let S_ff : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
    let S_fc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    let pat : Finset (Fin 2 × Fin 2) := {(0, 0)}
    let V_c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let V_f : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![4]]
    let W₀ := ptentSetupFromSoCWeights S_ff S_fc V_c V_f 2
    (∀ x y, 0 ≤ S x y) ∧ (∀ x, 0 < S x x) ∧
      ((Sum.inl 0, (1 : Fin 2)) ∈ fullExpandedPattern pat S 2) ∧
      ((Sum.inl 0, (1 : Fin 2)) ∉ fullExpandedPattern pat
        (Matrix.fromBlocks (Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]) 0 0
          (Matrix.of ![![1, 1 / 2], ![0, 1]])) 2) ∧
      ptentSetupFromSoCDist S_ff S_fc V_c 2 0 (fun k ↦ V_f 0 k) = 2 ∧
      ptentSetupFromSoCDist S_ff S_fc V_c 2 1 (fun k ↦ V_f 1 k) = 1 ∧
      W₀ * V_c = V_f ∧
      (∀ i : Fin 2, (Finset.univ.filter fun c : Fin 2 ↦ W₀ i c ≠ 0).card ≤ 1) ∧
      W₀ = ptentSetupFromFullSoCWeights
        (Matrix.fromBlocks S_ff S_fc (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        V_c V_f 2 := by
  intro S S_ff S_fc pat V_c V_f W₀
  have hS_nonneg : ∀ x y, 0 ≤ S x y := fun x y ↦ by
    rcases x with i | c <;> rcases y with j | c'
    · fin_cases i <;> fin_cases j <;> norm_num [S]
    · fin_cases i <;> fin_cases c' <;> norm_num [S]
    · fin_cases c <;> fin_cases j <;> norm_num [S]
    · fin_cases c <;> fin_cases c' <;> norm_num [S]
  have hS_diag : ∀ x, 0 < S x x := fun x ↦ by
    rcases x with i | c
    · fin_cases i <;> norm_num [S]
    · fin_cases c <;> norm_num [S]
  have h_in : ((Sum.inl 0 : Fin 2 ⊕ Fin 2), (1 : Fin 2)) ∈ fullExpandedPattern pat S 2 := by
    rw [mem_fullExpandedPattern_iff, pow_mul_fullPatternUnitMatrix_pos_iff pat hS_nonneg hS_diag]
    exact Or.inr ⟨2, le_rfl, Sum.inl 1, by simp [S], Sum.inr 1, by simp [S], rfl⟩
  have h_notin : ((Sum.inl 0 : Fin 2 ⊕ Fin 2), (1 : Fin 2)) ∉ fullExpandedPattern pat
      (Matrix.fromBlocks (Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]) 0 0
        (Matrix.of ![![1, 1 / 2], ![0, 1]])) 2 := by
    rw [mem_fullExpandedPattern_iff, not_lt, pow_two, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [fullPatternUnitMatrix_def, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero,
      Matrix.fromRows_apply_inl, Matrix.mul_apply, Fin.sum_univ_two]
    simp [pat]
  have hS_ff : ∀ i j, 0 ≤ S_ff i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [S_ff]
  have hS_ff_diag : ∀ i, 0 < S_ff i i := fun i ↦ by fin_cases i <;> norm_num [S_ff]
  have hS_fc : ∀ i c, 0 ≤ S_fc i c := fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [S_fc]
  have hpat1_01 : ((0 : Fin 2), (1 : Fin 2)) ∈
      expandedPattern (socCoarseNeighbors S_fc) S_ff 1 := by
    rw [mem_expandedPattern_iff, pow_mul_patternUnitMatrix_pos_iff _ hS_ff hS_ff_diag]
    exact ⟨1, by simp [S_fc], 1, le_rfl, 1, by simp [S_ff], rfl⟩
  have hpat0_mem1 : ((1 : Fin 2), (1 : Fin 2)) ∈ socCoarseNeighbors S_fc := by simp [S_fc]
  have hpat0_nmem0 : ∀ c : Fin 2, (0, c) ∉ socCoarseNeighbors S_fc := fun c ↦ by
    fin_cases c <;> simp [S_fc]
  have huniq0 : ∀ x : {c : Fin 2 // (0, c) ∈ expandedPattern (socCoarseNeighbors S_fc) S_ff 1},
      x = ⟨1, hpat1_01⟩ := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
    fin_cases c
    · rw [mem_expandedPattern_iff, pow_mul_patternUnitMatrix_pos_iff _ hS_ff hS_ff_diag] at hc
      rcases hc with ⟨j, hjc, _⟩; fin_cases j <;> simp [S_fc] at hjc
    · rfl
  have huniq1 : ∀ x : {c : Fin 2 // (1, c) ∈ socCoarseNeighbors S_fc}, x = ⟨1, hpat0_mem1⟩ :=
    fun ⟨c, hc⟩ ↦ Subtype.ext <| by
      fin_cases c
      · simp [S_fc] at hc
      · rfl
  have hinj0 : Function.Injective
      (localConstraintBlock V_c (expandedPattern (socCoarseNeighbors S_fc) S_ff 1) 0).mulVec := by
    intro x y hxy; ext k; fin_cases k
    have h0 := congr_fun hxy ⟨1, hpat1_01⟩
    simp only [Matrix.mulVec, dotProduct, localConstraintBlock_apply, Fin.sum_univ_one,
      Fin.isValue, V_c, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    change x 0 = y 0; linarith
  have hinj1 : Function.Injective
      (localConstraintBlock V_c (socCoarseNeighbors S_fc) 1).mulVec := by
    intro x y hxy; ext k; fin_cases k
    have h0 := congr_fun hxy ⟨1, hpat0_mem1⟩
    simp only [Matrix.mulVec, dotProduct, localConstraintBlock_apply, Fin.sum_univ_one,
      Fin.isValue, V_c, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    change x 0 = y 0; linarith
  have hp : expandedPattern (socCoarseNeighbors S_fc) S_ff (1 - 1) = socCoarseNeighbors S_fc := by
    simp
  have hnot0 : ‖WithLp.toLp 2 ((fun k ↦ V_f 0 k) - (localConstraintBlock V_c
      (expandedPattern (socCoarseNeighbors S_fc) S_ff (1 - 1)) 0)ᵀ *ᵥ
        fun c : {c : Fin 2 // (0, c) ∈ expandedPattern (socCoarseNeighbors S_fc) S_ff (1 - 1)} ↦
          ptentSetupStepRow V_c (expandedPattern (socCoarseNeighbors S_fc) S_ff (1 - 1)) 0
            (fun k ↦ V_f 0 k) c.1)‖ ≠ 0 := by
    intro h0
    have h00 := congr_fun (congrArg WithLp.ofLp (norm_eq_zero.mp h0)) 0
    simp only [Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply] at h00
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_zero _ fun c ↦
      False.elim (hpat0_nmem0 c.1 (Finset.mem_of_subset hp.le c.2))] at h00
    norm_num [V_f] at h00
  have hrange0 : (fun k ↦ V_f 0 k) ∈ LinearMap.range (localConstraintBlock V_c
      (expandedPattern (socCoarseNeighbors S_fc) S_ff 1) 0)ᵀ.mulVecLin := by
    refine ⟨fun _ ↦ 1 / 2, ?_⟩
    ext k; fin_cases k
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨1, hpat1_01⟩
      (fun b _ hb ↦ absurd (huniq0 b) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [V_c, V_f]
  have hrange1 : (fun k ↦ V_f 1 k) ∈
      LinearMap.range (localConstraintBlock V_c (socCoarseNeighbors S_fc) 1)ᵀ.mulVecLin := by
    refine ⟨fun _ ↦ 2, ?_⟩
    ext k; fin_cases k
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨1, hpat0_mem1⟩
      (fun b _ hb ↦ absurd (huniq1 b) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [V_c, V_f]; norm_num
  have hrange1' : (fun k ↦ V_f 1 k) ∈ LinearMap.range (localConstraintBlock V_c
      (expandedPattern (socCoarseNeighbors S_fc) S_ff (1 - 1)) 1)ᵀ.mulVecLin := hp.symm ▸ hrange1
  have hres0 := ptentSetupStepRow_res_zero_of_mem_range V_c _ 0 _ hrange0
  have hres1 := ptentSetupStepRow_res_zero_of_mem_range V_c _ 1 _ hrange1'
  have hloop0_dist : (ptentSetupSoCLoop V_c
      (fun l ↦ expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1)) 2 0
      (fun k ↦ V_f 0 k) 1).1 = 2 := by
    conv_lhs => rw [ptentSetupSoCLoop]
    split_ifs with hstop
    · exfalso
      rcases hstop with h | h
      · exact hnot0 h
      · omega
    · conv_lhs => rw [ptentSetupSoCLoop]
      split_ifs with hstop2
      · rfl
      · exact False.elim (hstop2 (Or.inl hres0))
  have hloop1_dist : (ptentSetupSoCLoop V_c
      (fun l ↦ expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1)) 2 1
      (fun k ↦ V_f 1 k) 1).1 = 1 := by
    conv_lhs => rw [ptentSetupSoCLoop]
    split_ifs with hstop
    · rfl
    · exact False.elim (hstop (Or.inl hres1))
  have hfeas : ∀ i : Fin 2, ∃ l : ℕ, 1 ≤ l ∧ l ≤ 2 ∧
      (fun k ↦ V_f i k) ∈ LinearMap.range
        (localConstraintBlock V_c
          (expandedPattern (socCoarseNeighbors S_fc) S_ff (l - 1)) i)ᵀ.mulVecLin := by
    intro i; fin_cases i
    · exact ⟨2, by omega, le_rfl, hrange0⟩
    · exact ⟨1, le_rfl, by omega, hrange1'⟩
  have hmain := ptentSetupFromSoCWeights_mul_eq hS_ff hS_ff_diag S_fc V_c V_f hfeas
  have hcard : ∀ i : Fin 2, (Finset.univ.filter fun c : Fin 2 ↦ W₀ i c ≠ 0).card ≤ 1 := by
    intro i
    by_cases h0 : i = 0
    · subst h0
      have hi := (hmain.2.2 0).2.2
      have hd0 : ptentSetupFromSoCDist S_ff S_fc V_c 2 0 (fun k ↦ V_f 0 k) = 2 := by
        simp [ptentSetupFromSoCDist_def, hloop0_dist]
      rw [hd0] at hi; simpa using hi hinj0
    · have h1 : i = 1 := by omega
      subst h1
      have hi := (hmain.2.2 1).2.2
      have hd1 : ptentSetupFromSoCDist S_ff S_fc V_c 2 1 (fun k ↦ V_f 1 k) = 1 := by
        simp [ptentSetupFromSoCDist_def, hloop1_dist]
      rw [hd1] at hi; simpa using hi (hp.symm ▸ hinj1)
  exact ⟨hS_nonneg, hS_diag, h_in, h_notin,
    by simp [ptentSetupFromSoCDist_def, hloop0_dist],
    by simp [ptentSetupFromSoCDist_def, hloop1_dist],
    hmain.2.1, hcard, ptentSetupFromSoCWeights_eq_full hS_ff hS_ff_diag hS_fc V_c V_f 2⟩

end FullSoCAndPtentWitness

end AlgorithmOneFromSoC

/-! ### 3. Multi-Node SVD-Branch Witness (`n_l < m_l` and `FAIL_QR`) -/

section SVDBranchWitness

/-- Concrete multi-node witness exercising both SVD fallback branches of `EMIN_SetUp`
(`Algorithm 2`):
- Row `0 : Fin 2` has 1 neighbor (`n_l = 1 < 2 = m_l`, triggering the skinny branch `n_l < m_l`)
  with nonzero minimum-norm least-squares correction `δ₀ = ![1 / 2]` for target `v₀ = ![1, 0]`.
- Row `1 : Fin 2` has 2 collinear neighbors (`n_l = 2 ≥ 2 = m_l`, `rank = 1 < 2`, triggering the
  wide rank-deficient branch `FAIL_QR = true`) with feasible correction `δ₁ = ![1, 1]`. -/
theorem eminSetup_svd_branch_witness :
    let pat : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0), (1, 1)}
    let V_c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let V_f : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 2]]
    let W_start : Matrix (Fin 2) (Fin 2) ℝ := 0
    let W₀ := eminSetupWeights V_c V_f pat W_start
    let piB := globalSetupProj V_c pat
    Fintype.card {c : Fin 2 // (0, c) ∈ pat} < Fintype.card (Fin 2) ∧
    Fintype.card (Fin 2) ≤ Fintype.card {c : Fin 2 // (1, c) ∈ pat} ∧
    (localConstraintBlock V_c pat 1).rank < Fintype.card (Fin 2) ∧
    W₀ 0 0 = 1 / 2 ∧ W₀ 0 1 = 0 ∧ W₀ 1 0 = 1 ∧ W₀ 1 1 = 1 ∧
    piB * piB = piB ∧ (constraintMatrix V_c pat)ᵀ * piB = 0 := by
  intro pat V_c V_f W_start W₀ piB
  have h0_mem : ((0 : Fin 2), (0 : Fin 2)) ∈ pat := by decide
  have h01_nmem : ((0 : Fin 2), (1 : Fin 2)) ∉ pat := by decide
  have h10_mem : ((1 : Fin 2), (0 : Fin 2)) ∈ pat := by decide
  have h11_mem : ((1 : Fin 2), (1 : Fin 2)) ∈ pat := by decide
  have huniq0 : ∀ x : {c : Fin 2 // (0, c) ∈ pat}, x = ⟨0, h0_mem⟩ := fun ⟨c, hc⟩ ↦
    Subtype.ext (by
      fin_cases c
      · rfl
      · exact absurd hc h01_nmem)
  let e₀ : Fin 1 ≃ {c : Fin 2 // (0, c) ∈ pat} :=
    ⟨fun _ ↦ ⟨0, h0_mem⟩, fun _ ↦ 0, fun i ↦ by fin_cases i; rfl, fun x ↦ (huniq0 x).symm⟩
  let e : Fin 2 ≃ {c : Fin 2 // (1, c) ∈ pat} :=
    ⟨fun c ↦ ⟨c, by fin_cases c <;> decide⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hcard0 : Fintype.card {c : Fin 2 // (0, c) ∈ pat} = 1 := by
    rw [Fintype.card_congr e₀.symm, Fintype.card_fin]
  have hcard1 : Fintype.card {c : Fin 2 // (1, c) ∈ pat} = 2 := by
    rw [Fintype.card_congr e.symm, Fintype.card_fin]
  have hrank1 : (localConstraintBlock V_c pat 1).rank < Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    let ones : {c : Fin 2 // (1, c) ∈ pat} → ℝ := fun _ ↦ 1
    have hrange_le : LinearMap.range (localConstraintBlock V_c pat 1).mulVecLin ≤
        Submodule.span ℝ {ones} := by
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨x 0 + x 1, ?_⟩
      ext ⟨c, hc⟩; fin_cases c <;> simp [ones, Matrix.mulVec, dotProduct, V_c, Fin.sum_univ_two]
    have hdim : (localConstraintBlock V_c pat 1).rank ≤
        Module.finrank ℝ (Submodule.span ℝ {ones}) := Submodule.finrank_mono hrange_le
    have hones_ne : ones ≠ 0 := fun h ↦ by simpa [ones] using congr_fun h ⟨0, h10_mem⟩
    have hspan_eq : Module.finrank ℝ (Submodule.span ℝ {ones}) = 1 :=
      finrank_span_singleton hones_ne
    omega
  have hW01 : W₀ 0 1 = 0 := by simp [W₀, eminSetupWeights_apply, h01_nmem]
  have hcorr0 : eminSetupLocalCorr V_c pat 0 (fun k ↦ V_f 0 k) ⟨0, h0_mem⟩ = 1 / 2 := by
    rw [eminSetupLocalCorr_eq_pinv_mulVec]
    let B₀ := localConstraintBlock V_c pat 0
    have hinj : Function.Injective B₀ᵀ.mulVec := by
      intro x y hxy; ext a; rw [huniq0 a]
      have h00 := congr_fun hxy 0
      have hsum : ∀ z : {c : Fin 2 // (0, c) ∈ pat} → ℝ, (B₀ᵀ *ᵥ z) 0 = z ⟨0, h0_mem⟩ := fun z ↦ by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv e₀.symm (fun b ↦ B₀ᵀ 0 b * z b)
          (fun b : Fin 1 ↦ B₀ᵀ 0 (e₀ b) * z (e₀ b)) (fun b ↦ by rw [e₀.apply_symm_apply]),
          Fin.sum_univ_one]
        simp [B₀, V_c, e₀]
      rw [hsum x, hsum y] at h00; exact h00
    let G_inv : Matrix {c : Fin 2 // (0, c) ∈ pat} {c : Fin 2 // (0, c) ∈ pat} ℝ :=
      Matrix.of fun _ _ ↦ 1 / 2
    have hGram_inv : (B₀ᵀᴴ * B₀ᵀ)⁻¹ = G_inv := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b; rw [huniq0 a, huniq0 b, Matrix.mul_apply, Fintype.sum_equiv e₀.symm
        (fun x ↦ (B₀ᵀᴴ * B₀ᵀ) ⟨0, h0_mem⟩ x * G_inv x ⟨0, h0_mem⟩)
        (fun x : Fin 1 ↦ (B₀ᵀᴴ * B₀ᵀ) ⟨0, h0_mem⟩ (e₀ x) * G_inv (e₀ x) ⟨0, h0_mem⟩)
        (fun x ↦ by rw [e₀.apply_symm_apply]), Fin.sum_univ_one]
      simp [B₀, G_inv, Matrix.mul_apply, Fin.sum_univ_two, V_c, e₀]; norm_num
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, hGram_inv, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    have hrow0 : ∀ k : Fin 2, (G_inv * B₀ᵀᴴ) ⟨0, h0_mem⟩ k = 1 / 2 := fun k ↦ by
      rw [Matrix.mul_apply, Fintype.sum_equiv e₀.symm
        (fun x ↦ G_inv ⟨0, h0_mem⟩ x * B₀ᵀᴴ x k)
        (fun x : Fin 1 ↦ G_inv ⟨0, h0_mem⟩ (e₀ x) * B₀ᵀᴴ (e₀ x) k)
        (fun x ↦ by rw [e₀.apply_symm_apply]), Fin.sum_univ_one]
      fin_cases k <;> simp [B₀, G_inv, V_c, e₀]
    rw [hrow0 0, hrow0 1]; simp [V_f]
  have hW00 : W₀ 0 0 = 1 / 2 := by
    dsimp only [W₀]
    have hzero0 : (fun c' : {c : Fin 2 // (0, c) ∈ pat} ↦ W_start 0 c'.1) = 0 := rfl
    rw [eminSetupWeights_apply, dite_eq_left h0_mem, hzero0, Matrix.mulVec_zero, sub_zero, hcorr0]
    simp [W_start]
  have hcorr1 : eminSetupLocalCorr V_c pat 1 (fun k ↦ V_f 1 k) = fun _ ↦ 1 := by
    rw [eminSetupLocalCorr_eq_pinv_mulVec]
    let B₁ := localConstraintBlock V_c pat 1
    let v₁ : Fin 2 → ℝ := fun k ↦ V_f 1 k
    have hexact : (B₁ᵀ *ᵥ fun _ : {c : Fin 2 // (1, c) ∈ pat} ↦ (1 : ℝ)) = v₁ := by
      ext k; rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv e.symm
        (fun x ↦ B₁ᵀ k x * 1) (fun c : Fin 2 ↦ B₁ᵀ k (e c) * 1) (fun _ ↦ rfl), Fin.sum_univ_two]
      fin_cases k <;> simp [B₁, v₁, V_c, V_f, e] <;> norm_num
    have h0_diff : B₁ᵀ.toEuclideanLin (WithLp.toLp 2 fun _ ↦ 1) - WithLp.toLp 2 v₁ = 0 := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_zero] using hexact
    have hls_one : B₁ᵀ.IsLeastSquaresSol (WithLp.toLp 2 v₁) (WithLp.toLp 2 fun _ ↦ 1) := by
      rw [Matrix.isLeastSquaresSol_iff]; intro y; rw [h0_diff, norm_zero]; exact norm_nonneg _
    have hnorm1 : ‖WithLp.toLp 2 (B₁ᵀ.pinv *ᵥ v₁)‖ ≤
        ‖WithLp.toLp 2 (fun _ : {c : Fin 2 // (1, c) ∈ pat} ↦ (1 : ℝ))‖ := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        Matrix.norm_pinv_toEuclideanLin_le hls_one
    have hres_zero : B₁ᵀ *ᵥ (B₁ᵀ.pinv *ᵥ v₁) = v₁ := by
      have h0 := Matrix.isLeastSquaresSol_pinv B₁ᵀ (WithLp.toLp 2 v₁) (WithLp.toLp 2 fun _ ↦ 1)
      rw [h0_diff, norm_zero] at h0
      have h2 := le_antisymm h0 (norm_nonneg _)
      rw [norm_eq_zero, sub_eq_zero] at h2
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp h2
    set p := B₁ᵀ.pinv *ᵥ v₁
    have hsum2 : p ⟨0, h10_mem⟩ + p ⟨1, h11_mem⟩ = 2 := by
      have h0 := congr_fun hres_zero 0
      rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv e.symm (fun x ↦ B₁ᵀ 0 x * p x)
        (fun c : Fin 2 ↦ B₁ᵀ 0 (e c) * p (e c)) (fun _ ↦ rfl), Fin.sum_univ_two] at h0
      have he0 : e 0 = ⟨0, h10_mem⟩ := rfl
      have he1 : e 1 = ⟨1, h11_mem⟩ := rfl
      rw [he0, he1] at h0
      simpa only [B₁, v₁, V_c, V_f, Matrix.transpose_apply, localConstraintBlock_apply,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] using h0
    have hsq_le : p ⟨0, h10_mem⟩ ^ 2 + p ⟨1, h11_mem⟩ ^ 2 ≤ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hsq
      rw [Fintype.sum_equiv e.symm (fun x ↦ p x ^ 2) (fun c : Fin 2 ↦ p (e c) ^ 2)
        (fun _ ↦ rfl), Fintype.sum_equiv e.symm (fun _ ↦ (1 : ℝ) ^ 2)
        (fun _ : Fin 2 ↦ (1 : ℝ) ^ 2) (fun _ ↦ rfl), Fin.sum_univ_two, Fin.sum_univ_two] at hsq
      norm_num [e] at hsq; exact hsq
    have hdiff_sq : (p ⟨0, h10_mem⟩ - p ⟨1, h11_mem⟩) ^ 2 ≤ 0 := by nlinarith
    have heq_p : p ⟨0, h10_mem⟩ = p ⟨1, h11_mem⟩ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _)))
    ext ⟨c, hc⟩; fin_cases c <;> simp <;> linarith
  have hzero1 : (fun c' : {c : Fin 2 // (1, c) ∈ pat} ↦ W_start 1 c'.1) = 0 := rfl
  have hW10 : W₀ 1 0 = 1 := by
    dsimp only [W₀]
    rw [eminSetupWeights_apply, dite_eq_left h10_mem, hzero1, Matrix.mulVec_zero, sub_zero]
    simp [W_start, hcorr1]
  have hW11 : W₀ 1 1 = 1 := by
    dsimp only [W₀]
    rw [eminSetupWeights_apply, dite_eq_left h11_mem, hzero1, Matrix.mulVec_zero, sub_zero]
    simp [W_start, hcorr1]
  refine ⟨by rw [hcard0]; norm_num, by simp [hcard1], hrank1, hW00, hW01, hW10, hW11,
    globalSetupProj_mul_self V_c pat, transpose_constraintMatrix_mul_globalSetupProj V_c pat⟩

end SVDBranchWitness

/-! ### 4. Exact Finite-Set Krylov Subspace `K_m` (`EMIN.tex:282-283`) -/

section KrylovSubspaceSpan

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **Exact finite-set Krylov subspace `K_m`**:
`Module.End.krylovSubspace (projEnergyOp K B).toEuclideanLin v₀ (k + 1)` equals
`Submodule.span ℝ (Set.image (fun j : Fin (k + 1) ↦`
`  WithLp.toLp 2 ((projEnergyOp K B ^ (j : ℕ)) *ᵥ v₀)) Set.univ)`
for `v₀ = WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)`. -/
theorem krylovSubspace_projEnergyOp_eq_span_insert (K : Matrix m m ℝ) (B : Matrix m n ℝ)
    (f_bar : m → ℝ) (k : ℕ) :
    let K_pi := projEnergyOp K B
    let v₀ : EuclideanSpace ℝ m := WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)
    Module.End.krylovSubspace K_pi.toEuclideanLin v₀ (k + 1) =
      Submodule.span ℝ (Set.image (fun j : Fin (k + 1) ↦
        WithLp.toLp 2 ((K_pi ^ (j : ℕ)) *ᵥ (orthoProjB B *ᵥ f_bar))) Set.univ) := by
  intro K_pi v₀
  rw [Module.End.krylovSubspace_def]
  have hpow : ∀ j : ℕ, (K_pi.toEuclideanLin ^ j) v₀ =
      WithLp.toLp 2 ((K_pi ^ j) *ᵥ (orthoProjB B *ᵥ f_bar)) := by
    intro j; induction j with
    | zero => simp [v₀]
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      apply WithLp.ofLp_injective 2
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        pow_succ', Matrix.mulVec_mulVec]
  have himg : ((fun j : ℕ ↦ (K_pi.toEuclideanLin ^ j) v₀) '' Set.Iio (k + 1)) =
      (fun j : Fin (k + 1) ↦ WithLp.toLp 2 ((K_pi ^ (j : ℕ)) *ᵥ (orthoProjB B *ᵥ f_bar))) ''
        Set.univ := by
    ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h ▸ (hpow j).symm⟩,
      fun ⟨j, h⟩ ↦ ⟨j.1, j.2, h ▸ hpow j.1⟩⟩
  rw [himg]

end KrylovSubspaceSpan

/-! ### 5. Matrix-Free Block-SGS Forward/Backward Triangular Sweeps (`Implement.tex:64-73`) -/

section MatrixFreeBlockSGS

variable {F C : Type*} [Fintype F] [DecidableEq F] [DecidableEq C]

/-- **Matrix-free block-SGS triangular sweep equivalence (`Implement.tex:64-73`)**:
when `A_ff` has nonzero diagonal, applying `localSGSPrecond A_ff pat c *ᵥ r` is equivalent to a
forward lower-triangular solve `(A_loc.diagPart - A_loc.strictLowerNegPart) *ᵥ u = r` followed by a
backward upper-triangular solve
`(A_loc.diagPart - A_loc.strictUpperNegPart) *ᵥ z = A_loc.diagPart *ᵥ u`, where
`A_loc = (localEnergyBlock A_ff pat c).submatrix e.symm e.symm`. -/
theorem localSGSPrecond_mulVec_iff_triangular_sweeps {A_ff : Matrix F F ℝ}
    (hdiag : ∀ i : F, A_ff i i ≠ 0) (pat : Finset (F × C)) (c : C)
    (r z : {i : F // (i, c) ∈ pat} → ℝ) :
    let e := Fintype.equivFin {i : F // (i, c) ∈ pat}
    let A_loc := (localEnergyBlock A_ff pat c).submatrix e.symm e.symm
    let D := A_loc.diagPart
    let L := A_loc.strictLowerNegPart
    let U := A_loc.strictUpperNegPart
    z = localSGSPrecond A_ff pat c *ᵥ r ↔
      ∃ u : Fin (Fintype.card {i : F // (i, c) ∈ pat}) → ℝ,
        (D - L) *ᵥ u = r ∘ e.symm ∧ (D - U) *ᵥ (z ∘ e.symm) = D *ᵥ u := by
  intro e A_loc D L U
  have hL_unit : IsUnit (D - L) :=
    (Matrix.isMatrixSplitting_gaussSeidel (A := A_loc) fun k ↦ hdiag (e.symm k).1).isUnit
  have hL_det : IsUnit (D - L).det := (Matrix.isUnit_iff_isUnit_det _).mp hL_unit
  have hU_tri : (D - U).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [D, U, Matrix.diagPart_def, hij.ne', hij.asymm]
  have hU_det : IsUnit (D - U).det := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    simp only [D, U, Matrix.sub_apply, Matrix.diagPart_apply_eq, Matrix.strictUpperNegPart_apply,
      lt_irrefl, ↓reduceIte, sub_zero]
    exact hdiag (e.symm k).1
  have hU_unit : IsUnit (D - U) := (Matrix.isUnit_iff_isUnit_det _).mpr hU_det
  have hsgs_eq : localSGSPrecond A_ff pat c = ((D - U)⁻¹ * D * (D - L)⁻¹).submatrix e e := by
    rw [localSGSPrecond_def]
    dsimp only
    rw [Matrix.symmGaussSeidelPrecond_def]
  constructor
  · rintro rfl
    refine ⟨(D - L)⁻¹ *ᵥ (r ∘ e.symm), ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL_det, Matrix.one_mulVec]
    · have hcomp : ((localSGSPrecond A_ff pat c *ᵥ r) ∘ e.symm) =
          ((D - U)⁻¹ * D * (D - L)⁻¹) *ᵥ (r ∘ e.symm) := by
        rw [hsgs_eq, Matrix.submatrix_mulVec_equiv]
        ext k
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [hcomp, Matrix.mulVec_mulVec]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ hU_det, Matrix.one_mul, Matrix.mulVec_mulVec]
  · rintro ⟨u, huL, huU⟩
    have hu_eq : u = (D - L)⁻¹ *ᵥ (r ∘ e.symm) :=
      Matrix.mulVec_injective_of_isUnit hL_unit (by
        rw [huL, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL_det, Matrix.one_mulVec])
    have hz_eq : z ∘ e.symm = ((D - U)⁻¹ * D * (D - L)⁻¹) *ᵥ (r ∘ e.symm) :=
      Matrix.mulVec_injective_of_isUnit hU_unit (by
        rw [huU, hu_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU_det, Matrix.one_mul])
    ext i
    have hi := congr_fun hz_eq (e i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hi
    rw [hi, hsgs_eq, Matrix.submatrix_mulVec_equiv]
    rfl

end MatrixFreeBlockSGS

/-! ### 6. Algorithm 3 Quadratic Energy Drop & Jacobi Post-Projection Invariance -/

section AlgorithmThreeExtras

section QuadObjDrop

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

private lemma eminPcg_orthog_prev {K : Matrix m m ℝ} (M_inv : Matrix m m ℝ) (hK : K.PosDef)
    (B : Matrix m n ℝ) {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f : m → ℝ)
    (k : ℕ) :
    let piB := orthoProjB B
    (eminPcgSeq K piB M_inv f w₀ (k + 1)).2.1 ⬝ᵥ
        (eminPcgSeq K piB M_inv f w₀ (k + 1)).2.2.1 = 0 ∧
      piB *ᵥ (eminPcgSeq K piB M_inv f w₀ k).2.2.1 =
        (eminPcgSeq K piB M_inv f w₀ k).2.2.1 := by
  intro piB
  have hpi_symm : piBᵀ = piB := (orthoProjB_isSymm B).eq
  have hpi_idem : piB * piB = piB := orthoProjB_mul_self B
  have hquad_pos : ∀ y : m → ℝ, piB *ᵥ y = y → y ≠ 0 → 0 < y ⬝ᵥ (piB *ᵥ (K *ᵥ y)) := by
    intro y hy_sub hy0
    have h1 : y ⬝ᵥ (piB *ᵥ (K *ᵥ y)) = y ⬝ᵥ (K *ᵥ y) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hpi_symm, hy_sub]
    rw [h1]
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos hy0
  induction k with
  | zero =>
    have h0_sub : piB *ᵥ (eminPcgSeq K piB M_inv f w₀ 0).2.2.1 =
        (eminPcgSeq K piB M_inv f w₀ 0).2.2.1 := by
      simp [eminPcgSeq_zero, Matrix.mulVec_zero]
    refine ⟨?_, h0_sub⟩
    set r₀ := piB *ᵥ (f - K *ᵥ w₀)
    set z₀ := piB *ᵥ (M_inv *ᵥ r₀)
    have hz₀_sub : piB *ᵥ z₀ = z₀ := by
      dsimp only [z₀]
      rw [Matrix.mulVec_mulVec, hpi_idem]
    set γ₀ := r₀ ⬝ᵥ z₀
    set y_breve₀ := piB *ᵥ (K *ᵥ z₀)
    set α₀ := γ₀ / (z₀ ⬝ᵥ y_breve₀)
    change (r₀ - α₀ • y_breve₀) ⬝ᵥ z₀ = 0
    by_cases hz₀ : z₀ = 0
    · simp [hz₀]
    · have hden : z₀ ⬝ᵥ y_breve₀ ≠ 0 := (hquad_pos z₀ hz₀_sub hz₀).ne'
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm y_breve₀ z₀,
        div_mul_cancel₀ _ hden]
      exact sub_self γ₀
  | succ k ih =>
    rcases ih with ⟨horth_k, _⟩
    set st := eminPcgSeq K piB M_inv f w₀ (k + 1)
    set z := piB *ᵥ (M_inv *ᵥ st.2.1)
    set γ := st.2.1 ⬝ᵥ z
    set y := z + (γ / st.2.2.2) • st.2.2.1
    set y_breve := piB *ᵥ (K *ᵥ y)
    set α := γ / (y ⬝ᵥ y_breve)
    have hy_prev : piB *ᵥ st.2.2.1 = st.2.2.1 :=
      (eminPcg_invariants K M_inv B hw₀ f k).2.2.2.2.2.1
    have hz_sub : piB *ᵥ z = z := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, hpi_idem]
    have hy_sub : piB *ᵥ y = y := by
      dsimp only [y]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz_sub, hy_prev]
    refine ⟨?_, hy_prev⟩
    change (st.2.1 - α • y_breve) ⬝ᵥ y = 0
    have hdot_ry : st.2.1 ⬝ᵥ y = γ := by
      dsimp only [y]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, horth_k, mul_zero, add_zero]
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hden : y ⬝ᵥ y_breve ≠ 0 := (hquad_pos y hy_sub hy0).ne'
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm y_breve y,
        div_mul_cancel₀ _ hden, hdot_ry, sub_self]

/-- **Quadratic objective single-step drop in Algorithm 3 (`EMIN.tex:806-807`)**:
when `K.PosDef` and `Bᵀ *ᵥ w₀ = g`, the shifted quadratic objective
`quadObj δw = δw ⬝ᵥ (K *ᵥ δw) - 2 * ((f - K *ᵥ w₀) ⬝ᵥ δw)` satisfies
`quadObj (eminPcgDeltaW K piB M_inv f w₀ (k + 1)) - quadObj (eminPcgDeltaW K piB M_inv f w₀ k) =
  eminPcgEnergyDiff K piB M_inv f w₀ k` at every step `k`. -/
theorem eminPcg_quadObj_step_diff {K M_inv : Matrix m m ℝ} (hK : K.PosDef)
    (B : Matrix m n ℝ) {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f : m → ℝ) (k : ℕ) :
    let piB := orthoProjB B
    let quadObj : (m → ℝ) → ℝ := fun δw ↦ δw ⬝ᵥ (K *ᵥ δw) - 2 * ((f - K *ᵥ w₀) ⬝ᵥ δw)
    quadObj (eminPcgDeltaW K piB M_inv f w₀ (k + 1)) -
        quadObj (eminPcgDeltaW K piB M_inv f w₀ k) =
      eminPcgEnergyDiff K piB M_inv f w₀ k := by
  intro piB quadObj
  set st := eminPcgSeq K piB M_inv f w₀ k
  set b_bar := f - K *ᵥ w₀
  set y := eminPcgSearchDir K piB M_inv f w₀ k
  set γ := eminPcgGamma K piB M_inv f w₀ k
  set y_breve := piB *ᵥ (K *ᵥ y)
  set α := eminPcgAlpha K piB M_inv f w₀ k
  have hpi_symm : piBᵀ = piB := (orthoProjB_isSymm B).eq
  have hinv_k := eminPcg_invariants K M_inv B hw₀ f k
  rcases hinv_k with ⟨_, _, _, _, _, hy_sub, _, hres⟩
  have hy_sub' : piB *ᵥ y = y := hy_sub
  have hres' : piB *ᵥ (b_bar - K *ᵥ st.1) = st.2.1 := by
    dsimp only [piB, b_bar, st]
    rw [sub_sub, ← Matrix.mulVec_add]
    exact hres.symm
  have hnext : eminPcgDeltaW K piB M_inv f w₀ (k + 1) = st.1 + α • y := rfl
  have hcur : eminPcgDeltaW K piB M_inv f w₀ k = st.1 := rfl
  have hK_symm : st.1 ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ st.1) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Kᵀ = K from hK.isHermitian.eq, dotProduct_comm]
  have hy_dot_res : y ⬝ᵥ (b_bar - K *ᵥ st.1) = γ := by
    calc
      y ⬝ᵥ (b_bar - K *ᵥ st.1) = (piB *ᵥ y) ⬝ᵥ (b_bar - K *ᵥ st.1) := by rw [hy_sub']
      _ = (b_bar - K *ᵥ st.1) ⬝ᵥ (piB *ᵥ y) := dotProduct_comm _ _
      _ = ((b_bar - K *ᵥ st.1) ᵥ* piB) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
      _ = (piBᵀ *ᵥ (b_bar - K *ᵥ st.1)) ⬝ᵥ y :=
        congrArg (· ⬝ᵥ y) (Matrix.mulVec_transpose piB (b_bar - K *ᵥ st.1)).symm
      _ = y ⬝ᵥ (piBᵀ *ᵥ (b_bar - K *ᵥ st.1)) := dotProduct_comm _ _
      _ = y ⬝ᵥ st.2.1 := by rw [hpi_symm, hres']
      _ = st.2.1 ⬝ᵥ y := dotProduct_comm _ _
      _ = γ := by
        by_cases hk : k = 0
        · subst hk; rfl
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have horth := (eminPcg_orthog_prev M_inv hK B hw₀ f k').1
          dsimp only [y]
          rw [eminPcgSearchDir_def]
          change st.2.1 ⬝ᵥ (if k' + 1 = 0 then piB *ᵥ (M_inv *ᵥ st.2.1) else
            piB *ᵥ (M_inv *ᵥ st.2.1) +
              ((st.2.1 ⬝ᵥ (piB *ᵥ (M_inv *ᵥ st.2.1))) / st.2.2.2) • st.2.2.1) = γ
          rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k')),
            dotProduct_add, dotProduct_smul, smul_eq_mul, horth, mul_zero, add_zero]
          rfl
  have hexp : quadObj (st.1 + α • y) - quadObj st.1 =
      α ^ 2 * (y ⬝ᵥ (K *ᵥ y)) - 2 * α * (y ⬝ᵥ (b_bar - K *ᵥ st.1)) := by
    dsimp only [quadObj, b_bar]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hK_symm,
      dotProduct_comm (f - K *ᵥ w₀) y]
    ring
  rw [hnext, hcur, hexp, hy_dot_res]
  have hy_breve_dot : y ⬝ᵥ y_breve = y ⬝ᵥ (K *ᵥ y) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hpi_symm, hy_sub']
  by_cases hy0 : y = 0
  · have hα0 : α = 0 := by
      dsimp only [α]
      rw [eminPcgAlpha_def]
      change eminPcgGamma K piB M_inv f w₀ k / (y ⬝ᵥ (piB *ᵥ (K *ᵥ y))) = 0
      rw [hy0, zero_dotProduct, div_zero]
    rw [hy0, zero_dotProduct, mul_zero, zero_sub, hα0, mul_zero, zero_mul, neg_zero,
      eminPcgEnergyDiff_def]
    change 0 = -(γ * α)
    rw [hα0, mul_zero, neg_zero]
  · have hpos : 0 < y ⬝ᵥ (K *ᵥ y) := by
      simpa only [star_trivial] using hK.dotProduct_mulVec_pos hy0
    have hα_mul : α * (y ⬝ᵥ (K *ᵥ y)) = γ := by
      dsimp only [α]
      rw [eminPcgAlpha_def, ← hy_breve_dot]
      exact div_mul_cancel₀ γ (hy_breve_dot ▸ hpos.ne')
    calc
      α ^ 2 * (y ⬝ᵥ (K *ᵥ y)) - 2 * α * γ
          = α * (α * (y ⬝ᵥ (K *ᵥ y))) - 2 * α * γ := by ring
      _ = α * γ - 2 * α * γ := by rw [hα_mul]
      _ = -(γ * α) := by ring
      _ = eminPcgEnergyDiff K piB M_inv f w₀ k := (eminPcgEnergyDiff_def _ _ _ _ _ _).symm

end QuadObjDrop

section UnprojectedVariant

variable {m : Type*} [Fintype m]

/-- Unprojected-preconditioner variant of `eminPcgSeq` omitting post-multiplication by `piB` in
`z = M_inv *ᵥ r` (Algorithm 3 when `M_inv` commutes with `piB`, e.g., Jacobi `M_J⁻¹`,
`EMIN.tex:875-878`). -/
noncomputable def eminPcgSeqUnprojected (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) :
    ℕ → (m → ℝ) × (m → ℝ) × (m → ℝ) × ℝ
  | 0 => (0, piB *ᵥ (f - K *ᵥ w₀), 0, 0)
  | k + 1 =>
    let st := eminPcgSeqUnprojected K piB M_inv f w₀ k
    let z := M_inv *ᵥ st.2.1; let γ := st.2.1 ⬝ᵥ z
    let y := if k = 0 then z else z + (γ / st.2.2.2) • st.2.2.1
    let y_breve := piB *ᵥ (K *ᵥ y); let α := γ / (y ⬝ᵥ y_breve)
    (st.1 + α • y, st.2.1 - α • y_breve, y, γ)

@[simp, grind =] theorem eminPcgSeqUnprojected_zero (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) :
    eminPcgSeqUnprojected K piB M_inv f w₀ 0 = (0, piB *ᵥ (f - K *ᵥ w₀), 0, 0) := by rfl

@[simp, grind =] theorem eminPcgSeqUnprojected_succ (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ)
    (k : ℕ) :
    eminPcgSeqUnprojected K piB M_inv f w₀ (k + 1) =
      let st := eminPcgSeqUnprojected K piB M_inv f w₀ k
      let z := M_inv *ᵥ st.2.1; let γ := st.2.1 ⬝ᵥ z
      let y := if k = 0 then z else z + (γ / st.2.2.2) • st.2.2.1
      let y_breve := piB *ᵥ (K *ᵥ y); let α := γ / (y ⬝ᵥ y_breve)
      (st.1 + α • y, st.2.1 - α • y_breve, y, γ) := by rfl

theorem eminPcgSeqUnprojected_def (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgSeqUnprojected K piB M_inv f w₀ k =
      Nat.rec (0, piB *ᵥ (f - K *ᵥ w₀), 0, 0)
        (fun k st ↦
          let z := M_inv *ᵥ st.2.1; let γ := st.2.1 ⬝ᵥ z
          let y := if k = 0 then z else z + (γ / st.2.2.2) • st.2.2.1
          let y_breve := piB *ᵥ (K *ᵥ y); let α := γ / (y ⬝ᵥ y_breve)
          (st.1 + α • y, st.2.1 - α • y_breve, y, γ)) k := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only; rw [eminPcgSeqUnprojected_succ, ih]

private lemma eminPcgSeq_succ_aux (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgSeq K piB M_inv f w₀ (k + 1) =
      let st := eminPcgSeq K piB M_inv f w₀ k
      let z := piB *ᵥ (M_inv *ᵥ st.2.1); let γ := st.2.1 ⬝ᵥ z
      let y := if k = 0 then z else z + (γ / st.2.2.2) • st.2.2.1
      let y_breve := piB *ᵥ (K *ᵥ y); let α := γ / (y ⬝ᵥ y_breve)
      (st.1 + α • y, st.2.1 - α • y_breve, y, γ) := rfl

/-- **Jacobi post-projection invariance (`EMIN.tex:875-878`)**: whenever `piB * piB = piB` and
`piB * M_inv = M_inv * piB` (which holds for Jacobi preconditioning `M_J⁻¹`), omitting the
post-multiplication by `piB` in `z = M_inv *ᵥ r` produces the identical sequence of iterates,
residuals, search directions, and scalars `γ_k` as `eminPcgSeq`. -/
theorem eminPcgSeq_eq_unprojected_of_comm (K piB M_inv : Matrix m m ℝ)
    (hpi_idem : piB * piB = piB) (hcomm : piB * M_inv = M_inv * piB)
    (f w₀ : m → ℝ) (k : ℕ) :
    eminPcgSeq K piB M_inv f w₀ k = eminPcgSeqUnprojected K piB M_inv f w₀ k ∧
      piB *ᵥ (eminPcgSeq K piB M_inv f w₀ k).2.1 = (eminPcgSeq K piB M_inv f w₀ k).2.1 := by
  have hpi_mv : ∀ v : m → ℝ, piB *ᵥ (piB *ᵥ v) = piB *ᵥ v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, hpi_idem]
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [eminPcgSeq_zero, hpi_mv]
  | succ k ih =>
    rcases ih with ⟨hst_eq, hr_sub⟩
    have hz_eq : piB *ᵥ (M_inv *ᵥ (eminPcgSeq K piB M_inv f w₀ k).2.1) =
        M_inv *ᵥ (eminPcgSeqUnprojected K piB M_inv f w₀ k).2.1 := by
      rw [← hst_eq, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hr_sub]
    have hstep_eq : eminPcgSeq K piB M_inv f w₀ (k + 1) =
        eminPcgSeqUnprojected K piB M_inv f w₀ (k + 1) := by
      rw [eminPcgSeq_succ_aux, eminPcgSeqUnprojected_succ]
      dsimp only
      rw [hz_eq, hst_eq]
    refine ⟨hstep_eq, ?_⟩
    rw [eminPcgSeq_succ_aux]
    dsimp only
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hr_sub, hpi_mv]

end UnprojectedVariant

end AlgorithmThreeExtras

end Papers.arxiv_2208_02995
