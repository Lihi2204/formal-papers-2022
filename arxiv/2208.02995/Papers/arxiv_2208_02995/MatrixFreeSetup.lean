module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Janna, Andrea Franceschini,
   Jacob B. Schroder, and Luke Olson, "Parallel Energy-Minimization Prolongation for Algebraic
   Multigrid", arXiv:2208.02995, https://arxiv.org/abs/2208.02995 (SIAM J. Sci. Comput.,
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

Companion module to `Papers.«arxiv-2208.02995».TentativeSetup` and
`Papers.«arxiv-2208.02995».EminPcgConvergence` completing the remaining mathematical details in
Sections 3.0–3.4 and Section 4 of `arXiv:2208.02995`:

1. **Full `(F ⊕ C)` SoC pattern expansion `\eqref{enlPatt}` (`EMIN.tex:49-56`)**:
   defines `fullPatternUnitMatrix pat` on `(F ⊕ C) × C` (having `patternUnitMatrix pat` in the
   fine rows and `1` in the coarse rows) and proves that multiplying by a C-F block-lower SoC
   matrix `S^k` produces positive `(Sum.inl i, c)` entries iff `i` reaches some `(j, c) ∈ pat`
   within `k` strong-connection steps in `S_ff` (`pow_mul_fullPatternUnitMatrix_pos_iff`).
2. **Algorithm 1 `PTENT_SetUp(S, V, l_max)` from SoC `S` alone (`EMIN.tex:333-381`)**:
   extracts the distance-1 strong coarse neighbors `socCoarseNeighbors S` directly from the
   fine-to-coarse SoC block `S_fc`, defines `ptentSetupFromSoCWeights` (`PTENT_SetUp(S, V, l_max)`)
   together with its `maxvol` column-basis selection `ptentSetupMaxvolWeights`, proves that
   each row of `ptentSetupMaxvolWeights` uses at most `Fintype.card K` nonzero entries
   (`card_support_ptentSetupMaxvolWeights_le`), and proves constraint satisfaction `W₀ * V_c = V_f`
   when `l_max` suffices (`ptentSetupFromSoCWeights_mul_eq`).
3. **Multi-node SVD-branch witness (`EMIN.tex:455-515`)**:
   witnesses both under-covered skinny (`n_l < m_l`) and wide rank-deficient (`FAIL_QR`) fine rows
   in `eminSetupWeights` and `globalSetupProj` (`eminSetup_svd_branch_witness`).
4. **Exact finite-set Krylov subspace `\eqref{K_m}` (`EMIN.tex:282-283`)**:
   proves `krylovSubspace_projEnergyOp_eq_span_insert`, identifying
   `Module.End.krylovSubspace (projEnergyOp K B).toEuclideanLin v₀ (m + 1)` with
   `Submodule.span ℝ (Set.image (fun j : Fin (m + 1) ↦`
   `  WithLp.toLp 2 ((projEnergyOp K B ^ (j : ℕ)) *ᵥ v₀)) Set.univ)`
   for `v₀ = WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)`.
5. **Matrix-free block-SGS triangular sweeps (`EMIN.tex:880-903`, `Implement.tex:64-73`)**:
   proves `localSGSPrecond_mulVec_iff_triangular_sweeps`, establishing that applying
   `localSGSPrecond A_ff pat c *ᵥ r` is equivalent to solving the lower-triangular forward sweep
   `(A_loc.diagPart - A_loc.strictLowerNegPart) *ᵥ u = r` followed by the upper-triangular
   backward sweep
   `(A_loc.diagPart - A_loc.strictUpperNegPart) *ᵥ z = A_loc.diagPart *ᵥ u`.
6. **Algorithm 3 quadratic energy drop & Jacobi invariance (`EMIN.tex:806-807, 875-878`)**:
   proves `eminPcg_quadObj_step_diff` for the repaired quadratic objective
   `q(δw) = δw ⬝ᵥ (K *ᵥ δw) - 2 * ((f - K *ᵥ w₀) ⬝ᵥ δw)` and
   `eminPcgSeq_eq_unprojected_of_comm` showing that when `piB * M_inv = M_inv * piB` (such as
   Jacobi `M_J⁻¹`), omitting the post-multiplication by `piB` in `z = M⁻¹ r` yields the exact same
   iterates.

## Main declarations

- `Papers.«arxiv-2208.02995».fullPatternUnitMatrix`,
  `Papers.«arxiv-2208.02995».fullExpandedPattern`,
  `Papers.«arxiv-2208.02995».pow_mul_fullPatternUnitMatrix_pos_iff`.
- `Papers.«arxiv-2208.02995».socCoarseNeighbors`,
  `Papers.«arxiv-2208.02995».ptentSetupFromSoCWeights`,
  `Papers.«arxiv-2208.02995».ptentSetupMaxvolRow`,
  `Papers.«arxiv-2208.02995».ptentSetupMaxvolWeights`,
  `Papers.«arxiv-2208.02995».card_support_ptentSetupMaxvolWeights_le`,
  `Papers.«arxiv-2208.02995».ptentSetupFromSoCWeights_mul_eq`.
- `Papers.«arxiv-2208.02995».eminSetup_svd_branch_witness`.
- `Papers.«arxiv-2208.02995».krylovSubspace_projEnergyOp_eq_span_insert`.
- `Papers.«arxiv-2208.02995».localSGSPrecond_mulVec_iff_triangular_sweeps`.
- `Papers.«arxiv-2208.02995».eminPcg_quadObj_step_diff`,
  `Papers.«arxiv-2208.02995».eminPcgSeqUnprojected`,
  `Papers.«arxiv-2208.02995».eminPcgSeq_eq_unprojected_of_comm`.
-/

@[expose] public section

namespace Papers.arxiv_2208_02995

open Matrix
open scoped InnerProductSpace

/-! ### 1. Full `(F ⊕ C)` Block SoC Pattern Expansion (`\eqref{enlPatt}`) -/

section FullSoCPattern

variable {F C : Type*}

/-- Full `(F ⊕ C) × C` binary sparsity indicator matrix
`Pbar₀ = fromRows (patternUnitMatrix pat) 1` having `patternUnitMatrix pat` in the F-block and
identity `1` in the C-block (`\eqref{enlPatt}`). -/
def fullPatternUnitMatrix [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) :
    Matrix (F ⊕ C) C ℝ :=
  Matrix.fromRows (patternUnitMatrix pat) (1 : Matrix C C ℝ)

theorem fullPatternUnitMatrix_def [DecidableEq F] [DecidableEq C] (pat : Finset (F × C)) :
    fullPatternUnitMatrix pat = Matrix.fromRows (patternUnitMatrix pat) (1 : Matrix C C ℝ) := rfl

@[simp, grind =] theorem fullPatternUnitMatrix_apply_inl [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (i : F) (c : C) :
    fullPatternUnitMatrix pat (Sum.inl i) c = if (i, c) ∈ pat then 1 else 0 := rfl

@[simp, grind =] theorem fullPatternUnitMatrix_apply_inr [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (c c' : C) :
    fullPatternUnitMatrix pat (Sum.inr c) c' = (1 : Matrix C C ℝ) c c' := rfl

/-- Full `(F ⊕ C)` pattern expansion: for a block-upper C-F SoC matrix
`S_full = fromBlocks S_ff 0 0 S_cc` (where fine-row expansion propagates through `S_ff`) with
`0 ≤ S_ff i j` and `0 < S_ff i i`, the `(Sum.inl i, c)` entry of
`S_full ^ k * fullPatternUnitMatrix pat` is strictly positive iff `i` reaches some `(j, c) ∈ pat`
in at most `k` nonzero steps of `S_ff` (`\eqref{enlPatt}`). -/
theorem pow_mul_fullPatternUnitMatrix_pos_iff [Fintype F] [Fintype C]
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

/-- Enlarged full `(F ⊕ C) × C` pattern induced by `S_full ^ k * fullPatternUnitMatrix pat`. -/
noncomputable def fullExpandedPattern [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (S_ff : Matrix F F ℝ) (S_cc : Matrix C C ℝ) (k : ℕ) :
    Finset ((F ⊕ C) × C) := by
  classical
  exact Finset.univ.filter fun e : (F ⊕ C) × C ↦
    0 < (Matrix.fromBlocks S_ff (0 : Matrix F C ℝ) (0 : Matrix C F ℝ) S_cc ^ k *
      fullPatternUnitMatrix pat) e.1 e.2

theorem fullExpandedPattern_def [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (pat : Finset (F × C)) (S_ff : Matrix F F ℝ) (S_cc : Matrix C C ℝ) (k : ℕ) :
    fullExpandedPattern pat S_ff S_cc k = by
      classical
      exact Finset.univ.filter fun e : (F ⊕ C) × C ↦
        0 < (Matrix.fromBlocks S_ff (0 : Matrix F C ℝ) (0 : Matrix C F ℝ) S_cc ^ k *
          fullPatternUnitMatrix pat) e.1 e.2 := rfl

end FullSoCPattern

/-! ### 2. Algorithm 1 `PTENT_SetUp(S, V, l_max)` from `S` Alone & Row-Sparsity Bound -/

section AlgorithmOneFromSoC

section SocNeighbors

variable {F C : Type*} [Fintype F] [Fintype C]

/-- Distance-1 coarse neighborhood pattern `{(i, c) | S_fc i c ≠ 0}` extracted directly from
the fine-to-coarse strength-of-connection matrix `S_fc : Matrix F C ℝ`. -/
noncomputable def socCoarseNeighbors (S_fc : Matrix F C ℝ) : Finset (F × C) :=
  @Finset.filter (F × C) (fun e : F × C ↦ S_fc e.1 e.2 ≠ 0) (Classical.decPred _) Finset.univ

theorem socCoarseNeighbors_def (S_fc : Matrix F C ℝ) :
    socCoarseNeighbors S_fc =
      @Finset.filter (F × C) (fun e : F × C ↦ S_fc e.1 e.2 ≠ 0)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_socCoarseNeighbors (S_fc : Matrix F C ℝ) (i : F)
    (c : C) : (i, c) ∈ socCoarseNeighbors S_fc ↔ S_fc i c ≠ 0 := by
  simp [socCoarseNeighbors]

end SocNeighbors

section PtentFromSoC

variable {F C K : Type*} [Fintype F] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C]

/-- Algorithm 1 `PTENT_SetUp(S, V, l_max)` driven solely by the strength-of-connection blocks
`(S_ff, S_fc)`, near-kernel `(V_f, V_c)`, and maximum distance `l_max`. -/
noncomputable def ptentSetupFromSoCWeights (S_ff : Matrix F F ℝ)
    (S_fc : Matrix F C ℝ) (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (l_max : ℕ) :
    Matrix F C ℝ :=
  ptentSetupWeights V_c V_f (socCoarseNeighbors S_fc) S_ff l_max

theorem ptentSetupFromSoCWeights_def (S_ff : Matrix F F ℝ) (S_fc : Matrix F C ℝ)
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (l_max : ℕ) :
    ptentSetupFromSoCWeights S_ff S_fc V_c V_f l_max =
      ptentSetupWeights V_c V_f (socCoarseNeighbors S_fc) S_ff l_max := rfl

/-- Algorithm 1 `PTENT_SetUp(S, V, l_max)` satisfies the near-kernel constraint `W₀ * V_c = V_f`
whenever every fine node `i` has sufficient strong neighbors within distance `l_max`. -/
theorem ptentSetupFromSoCWeights_mul_eq {S_ff : Matrix F F ℝ}
    (hS : ∀ i j : F, 0 ≤ S_ff i j) (hdiag : ∀ i : F, 0 < S_ff i i)
    (S_fc : Matrix F C ℝ) (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) {l_max : ℕ}
    (hfeas : ∀ i : F, ∃ l : ℕ, 1 ≤ l ∧ l ≤ l_max ∧
      (fun k ↦ V_f i k) ∈ LinearMap.range
        (localConstraintBlock V_c
          (expandedPattern (socCoarseNeighbors S_fc) S_ff l) i)ᵀ.mulVecLin) :
    let pat₀ := socCoarseNeighbors S_fc
    let W₀ := ptentSetupFromSoCWeights S_ff S_fc V_c V_f l_max
    W₀ ∈ Matrix.sparsitySubmodule ℝ ((expandedPattern pat₀ S_ff l_max : Finset (F × C)) :
      Set (F × C)) ∧
    W₀ * V_c = V_f := by
  have h := ptentSetupWeights_mul_eq V_c V_f (socCoarseNeighbors S_fc) hS hdiag hfeas
  exact ⟨h.1, h.2.1⟩

end PtentFromSoC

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
      fun c ↦ if h : (i, c) ∈ pat then w ⟨c, h⟩ else 0 := rfl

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
      Matrix.of fun i ↦ ptentSetupMaxvolRow V_c pat i (hloc i) (fun k ↦ V_f i k) := rfl

@[simp, grind =] theorem ptentSetupMaxvolWeights_apply (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C))
    (hloc : ∀ i : F, Function.Injective (localConstraintBlock V_c pat i).mulVec)
    (i : F) (c : C) :
    ptentSetupMaxvolWeights V_c V_f pat hloc i c =
      ptentSetupMaxvolRow V_c pat i (hloc i) (fun k ↦ V_f i k) c := rfl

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
    intro i c hic
    rw [Finset.mem_coe] at hic
    simp [W₀, ptentSetupMaxvolWeights_def, ptentSetupMaxvolRow, hic]
  have hcard : ∀ i : F, (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0).card ≤ Fintype.card K := by
    intro i
    let hspec := (exists_maxvol_selection_of_injective V_c pat i (hloc i)).choose_spec
    let I := (exists_maxvol_selection_of_injective V_c pat i (hloc i)).choose
    have hsub : (Finset.univ.filter fun c : C ↦ W₀ i c ≠ 0) ⊆
        Finset.univ.image (fun k : K ↦ (I k).1) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_cases hic : (i, c) ∈ pat
      · have hW_eq : W₀ i c = maxvolSparseSol V_c pat i I (fun k ↦ V_f i k) ⟨c, hic⟩ := by
          simp [W₀, ptentSetupMaxvolWeights_def, ptentSetupMaxvolRow, I, hic]
        have hw_ne : maxvolSparseSol V_c pat i I (fun k ↦ V_f i k) ⟨c, hic⟩ ≠ 0 := hW_eq ▸ hc
        have hmem_range := support_maxvolSparseSol_subset V_c pat i I (fun k ↦ V_f i k)
          (Function.mem_support.mpr hw_ne)
        rcases hmem_range with ⟨k, hk⟩
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
      · exact False.elim (hc (by simp [W₀, ptentSetupMaxvolWeights_def, ptentSetupMaxvolRow, hic]))
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hmul : W₀ * V_c = V_f := by
    rw [mul_eq_iff_forall_row, forall_row_iff_forall_localConstraintBlock V_c V_f hmem]
    intro i
    let hspec := (exists_maxvol_selection_of_injective V_c pat i (hloc i)).choose_spec
    let I := (exists_maxvol_selection_of_injective V_c pat i (hloc i)).choose
    have hrow_eq : (fun c : {c : C // (i, c) ∈ pat} ↦ W₀ i c.1) =
        maxvolSparseSol V_c pat i I (fun k ↦ V_f i k) := by
      ext ⟨c, hic⟩
      simp [W₀, ptentSetupMaxvolWeights_def, ptentSetupMaxvolRow, I, hic]
    rw [hrow_eq]
    exact (localConstraintBlock_transpose_mulVec_maxvolSparseSol V_c pat i hspec.2.1
      (fun k ↦ V_f i k)).1
  exact ⟨hcard, hmem, hmul⟩

end MaxvolWeights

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
    { toFun := fun _ ↦ ⟨0, h0_mem⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun x ↦ (huniq0 x).symm }
  let e : Fin 2 ≃ {c : Fin 2 // (1, c) ∈ pat} :=
    { toFun := fun c ↦ ⟨c, by fin_cases c <;> decide⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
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
      ext ⟨c, hc⟩
      fin_cases c <;> simp [ones, Matrix.mulVec, dotProduct, V_c, Fin.sum_univ_two]
    have hdim : (localConstraintBlock V_c pat 1).rank ≤
        Module.finrank ℝ (Submodule.span ℝ {ones}) :=
      Submodule.finrank_mono hrange_le
    have hones_ne : ones ≠ 0 := fun h ↦ by simpa [ones] using congr_fun h ⟨0, h10_mem⟩
    have hspan_eq : Module.finrank ℝ (Submodule.span ℝ {ones}) = 1 :=
      finrank_span_singleton hones_ne
    omega
  have hW01 : W₀ 0 1 = 0 := by simp [W₀, eminSetupWeights_apply, h01_nmem]
  have hcorr0 : eminSetupLocalCorr V_c pat 0 (fun k ↦ V_f 0 k) ⟨0, h0_mem⟩ = 1 / 2 := by
    rw [eminSetupLocalCorr_eq_pinv_mulVec]
    let B₀ := localConstraintBlock V_c pat 0
    have hinj : Function.Injective B₀ᵀ.mulVec := by
      intro x y hxy
      ext a
      rw [huniq0 a]
      have h00 := congr_fun hxy 0
      have hsum : ∀ z : {c : Fin 2 // (0, c) ∈ pat} → ℝ,
          (B₀ᵀ *ᵥ z) 0 = z ⟨0, h0_mem⟩ := fun z ↦ by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv e₀.symm
          (fun b ↦ B₀ᵀ 0 b * z b) (fun b : Fin 1 ↦ B₀ᵀ 0 (e₀ b) * z (e₀ b))
          (fun b ↦ by rw [e₀.apply_symm_apply]), Fin.sum_univ_one]
        simp [B₀, V_c, e₀]
      rw [hsum x, hsum y] at h00
      exact h00
    let G_inv : Matrix {c : Fin 2 // (0, c) ∈ pat} {c : Fin 2 // (0, c) ∈ pat} ℝ :=
      Matrix.of fun _ _ ↦ 1 / 2
    have hGram_inv : (B₀ᵀᴴ * B₀ᵀ)⁻¹ = G_inv := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b
      rw [huniq0 a, huniq0 b]
      rw [Matrix.mul_apply, Fintype.sum_equiv e₀.symm
        (fun x ↦ (B₀ᵀᴴ * B₀ᵀ) ⟨0, h0_mem⟩ x * G_inv x ⟨0, h0_mem⟩)
        (fun x : Fin 1 ↦ (B₀ᵀᴴ * B₀ᵀ) ⟨0, h0_mem⟩ (e₀ x) * G_inv (e₀ x) ⟨0, h0_mem⟩)
        (fun x ↦ by rw [e₀.apply_symm_apply]), Fin.sum_univ_one]
      simp [B₀, G_inv, Matrix.mul_apply, Fin.sum_univ_two, V_c, e₀]
      norm_num
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, hGram_inv, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    have hrow0 : ∀ k : Fin 2, (G_inv * B₀ᵀᴴ) ⟨0, h0_mem⟩ k = 1 / 2 := fun k ↦ by
      rw [Matrix.mul_apply, Fintype.sum_equiv e₀.symm
        (fun x ↦ G_inv ⟨0, h0_mem⟩ x * B₀ᵀᴴ x k)
        (fun x : Fin 1 ↦ G_inv ⟨0, h0_mem⟩ (e₀ x) * B₀ᵀᴴ (e₀ x) k)
        (fun x ↦ by rw [e₀.apply_symm_apply]), Fin.sum_univ_one]
      fin_cases k <;> simp [B₀, G_inv, V_c, e₀]
    rw [hrow0 0, hrow0 1]
    simp [V_f]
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
      ext k
      rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv e.symm
        (fun x ↦ B₁ᵀ k x * 1) (fun c : Fin 2 ↦ B₁ᵀ k (e c) * 1) (fun _ ↦ rfl), Fin.sum_univ_two]
      fin_cases k <;> simp [B₁, v₁, V_c, V_f, e] <;> norm_num
    have h0_diff : B₁ᵀ.toEuclideanLin (WithLp.toLp 2 fun _ ↦ 1) - WithLp.toLp 2 v₁ = 0 := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_zero] using hexact
    have hls_one : B₁ᵀ.IsLeastSquaresSol (WithLp.toLp 2 v₁) (WithLp.toLp 2 fun _ ↦ 1) := by
      rw [Matrix.isLeastSquaresSol_iff]
      intro y
      rw [h0_diff, norm_zero]
      exact norm_nonneg _
    have hls_pinv := Matrix.isLeastSquaresSol_pinv B₁ᵀ (WithLp.toLp 2 v₁)
    have hnorm1 : ‖WithLp.toLp 2 (B₁ᵀ.pinv *ᵥ v₁)‖ ≤
        ‖WithLp.toLp 2 (fun _ : {c : Fin 2 // (1, c) ∈ pat} ↦ (1 : ℝ))‖ := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        Matrix.norm_pinv_toEuclideanLin_le hls_one
    have hres_zero : B₁ᵀ *ᵥ (B₁ᵀ.pinv *ᵥ v₁) = v₁ := by
      have h0 : ‖B₁ᵀ.toEuclideanLin (B₁ᵀ.pinv.toEuclideanLin (WithLp.toLp 2 v₁)) -
          WithLp.toLp 2 v₁‖ ≤
          ‖B₁ᵀ.toEuclideanLin (WithLp.toLp 2 fun _ ↦ 1) - WithLp.toLp 2 v₁‖ :=
        hls_pinv (WithLp.toLp 2 fun _ ↦ 1)
      rw [h0_diff, norm_zero] at h0
      have h2 := le_antisymm h0 (norm_nonneg _)
      rw [norm_eq_zero, sub_eq_zero] at h2
      have h3 := congrArg WithLp.ofLp h2
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h3
    set p := B₁ᵀ.pinv *ᵥ v₁
    have hsum2 : p ⟨0, h10_mem⟩ + p ⟨1, h11_mem⟩ = 2 := by
      have h0 := congr_fun hres_zero 0
      rw [Matrix.mulVec, dotProduct, Fintype.sum_equiv e.symm
        (fun x ↦ B₁ᵀ 0 x * p x) (fun c : Fin 2 ↦ B₁ᵀ 0 (e c) * p (e c)) (fun _ ↦ rfl),
        Fin.sum_univ_two] at h0
      have he0 : e 0 = ⟨0, h10_mem⟩ := rfl
      have he1 : e 1 = ⟨1, h11_mem⟩ := rfl
      rw [he0, he1] at h0
      simp only [B₁, v₁, V_c, V_f, Matrix.transpose_apply, localConstraintBlock_apply,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0
      exact h0
    have hsq_le : p ⟨0, h10_mem⟩ ^ 2 + p ⟨1, h11_mem⟩ ^ 2 ≤ 2 := by
      have hsq : ‖WithLp.toLp 2 p‖ ^ 2 ≤
          ‖WithLp.toLp 2 (fun _ : {c : Fin 2 // (1, c) ∈ pat} ↦ (1 : ℝ))‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hsq
      rw [Fintype.sum_equiv e.symm (fun x ↦ p x ^ 2) (fun c : Fin 2 ↦ p (e c) ^ 2)
        (fun _ ↦ rfl), Fintype.sum_equiv e.symm (fun _ ↦ (1 : ℝ) ^ 2)
        (fun _ : Fin 2 ↦ (1 : ℝ) ^ 2) (fun _ ↦ rfl), Fin.sum_univ_two, Fin.sum_univ_two] at hsq
      norm_num [e] at hsq
      exact hsq
    have hdiff_sq : (p ⟨0, h10_mem⟩ - p ⟨1, h11_mem⟩) ^ 2 ≤ 0 := by nlinarith
    have heq_p : p ⟨0, h10_mem⟩ = p ⟨1, h11_mem⟩ := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hdiff_sq (sq_nonneg _)))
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

/-! ### 4. Exact Finite-Set Krylov Subspace `\eqref{K_m}` (`EMIN.tex:282-283`) -/

section KrylovSubspaceSpan

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **Exact finite-set Krylov subspace `\eqref{K_m}`**:
`Module.End.krylovSubspace (projEnergyOp K B).toEuclideanLin v₀ (k + 1)` equals
`Submodule.span ℝ (Set.image (fun j : Fin (k + 1) ↦`
`  WithLp.toLp 2 ((projEnergyOp K B ^ (j : ℕ)) *ᵥ v₀)) Set.univ)`
for `v₀ = WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)`. -/
theorem krylovSubspace_projEnergyOp_eq_span_insert (K : Matrix m m ℝ) (B : Matrix m n ℝ)
    (f_bar : m → ℝ) (k : ℕ) :
    let K_pi := projEnergyOp K B
    let v₀ : EuclideanSpace ℝ m := WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)
    Module.End.krylovSubspace K_pi.toEuclideanLin v₀ (k + 1) =
      Submodule.span ℝ
        (Set.image (fun j : Fin (k + 1) ↦
          WithLp.toLp 2 ((K_pi ^ (j : ℕ)) *ᵥ (orthoProjB B *ᵥ f_bar)))
          Set.univ) := by
  intro K_pi v₀
  rw [Module.End.krylovSubspace_def]
  have hpow : ∀ j : ℕ, (K_pi.toEuclideanLin ^ j) v₀ =
      WithLp.toLp 2 ((K_pi ^ j) *ᵥ (orthoProjB B *ᵥ f_bar)) := by
    intro j
    induction j with
    | zero => simp [v₀]
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      apply WithLp.ofLp_injective 2
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        pow_succ', Matrix.mulVec_mulVec]
  have himg : ((fun j : ℕ ↦ (K_pi.toEuclideanLin ^ j) v₀) '' Set.Iio (k + 1)) =
      (fun j : Fin (k + 1) ↦ WithLp.toLp 2 ((K_pi ^ (j : ℕ)) *ᵥ (orthoProjB B *ᵥ f_bar))) ''
        Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, (hpow j).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.1, j.2, hpow j.1⟩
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
    eminPcgSeqUnprojected K piB M_inv f w₀ 0 = (0, piB *ᵥ (f - K *ᵥ w₀), 0, 0) := rfl

@[simp, grind =] theorem eminPcgSeqUnprojected_succ (K piB M_inv : Matrix m m ℝ) (f w₀ : m → ℝ)
    (k : ℕ) :
    eminPcgSeqUnprojected K piB M_inv f w₀ (k + 1) =
      let st := eminPcgSeqUnprojected K piB M_inv f w₀ k
      let z := M_inv *ᵥ st.2.1; let γ := st.2.1 ⬝ᵥ z
      let y := if k = 0 then z else z + (γ / st.2.2.2) • st.2.2.1
      let y_breve := piB *ᵥ (K *ᵥ y); let α := γ / (y ⬝ᵥ y_breve)
      (st.1 + α • y, st.2.1 - α • y_breve, y, γ) := rfl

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
