module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqian Guo, Zhitao Li, "Robust Set
   Stability of Logic Dynamical Systems with respect to Uncertain Switching", arXiv:2210.01015
   (v1), https://arxiv.org/abs/2210.01015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01015.RobustStability
public import Papers.arxiv_2210_01015.Examples

/-!
# Source Statement Discrepancies, Non-Implication Witnesses, and Non-Vacuity

This module formalizes counterexamples to two statement discrepancies in Yuqian Guo and Zhitao Li,
"Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching"
(`arXiv:2210.01015v1`), together with the non-implication witnesses and the joint intended-domain
non-vacuity witness from Section 7:

1. **Unrepaired self-reachability index set (`\label{Theorem3}`, line 533)**:
   `example1LDS_gammaMat_two_three`, `example1LDS_reachMat_two_two`,
   `example1LDS_reachMat_diag_ne_one`, `erratum1_theorem3_unrepaired_holds`, and
   `erratum1_theorem3_counterexample` show that on `(example1LDS, exampleM)`, every diagonal entry
   `[\mathbf R]_{s,s}` differs from `1` (`0` for `s ∈ {0, 1, 4, 7}`, `15 / 16` for `s ∈ {2, 3}`,
   and `> 1` for `s ∈ {5, 6}`), so the literal `[\mathbf R]_{s,s} = 1` condition holds vacuously
   even though `example1LDS` is not uniformly robustly `exampleM`-stable.
2. **Intermediate LRIS membership step (`\label{Proposition7}`, lines 864--865)**:
   `example1LDS_traj_const0`, `example1LDS_traj_mem_exampleM`,
   `example1LDS_traj_not_mem_lris`, and `erratum2_prop7_proof_step_counterexample` show that on
   `(example1LDS, exampleM)`, the trajectory from `\ddelta_8^3` under constant switching mode `0`
   remains in `exampleM` for all `t ≥ 0` while never entering `example1LDS.lris exampleM`.
3. **Non-implication witnesses**:
   `section7_example1_non_implications` and `section7_example3_non_implication`.
4. **Joint intended-domain non-vacuity witness**:
   `example2_joint_main_hypotheses_inhabited`.

## Source correspondence

- `ForArXiv.tex` (`arXiv:2210.01015v1`, Sections 5.1 & 7):
  - `\label{Theorem3}` (line 533): `example1LDS_gammaMat_two_three`, `example1LDS_reachMat_two_two`,
    `example1LDS_reachMat_diag_ne_one`, `erratum1_theorem3_unrepaired_holds`,
    `erratum1_theorem3_counterexample`, `erratum1_theorem3_repaired_witness`.
  - `\label{Proposition7}` proof (lines 864--865): `example1LDS_traj_const0`,
    `example1LDS_traj_mem_exampleM`, `example1LDS_traj_not_mem_lris`,
    `erratum2_prop7_proof_step_counterexample`.
  - `\label{Example1}`, `\label{Figure2}`:
    `section7_example1_non_implications`, `section7_example3_non_implication`.
  - `\label{Example2}`: `example2_joint_main_hypotheses_inhabited`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2210_01015

/-! ### 1. Exact Reachability Matrix Computation and Unrepaired Matrix Criterion -/

section Theorem3Counterexample

private def example1GammaQ (i j : Fin 8) : ℚ :=
  ((if example1F 0 j == i then 1 else 0) + (if example1F 1 j == i then 1 else 0)) / 2

private def example1GammaPowQ : ℕ → Fin 8 → Fin 8 → ℚ
  | 0, i, j => if i == j then 1 else 0
  | k + 1, i, j => ∑ r : Fin 8, example1GammaQ i r * example1GammaPowQ k r j

private def example1ReachQ (i j : Fin 8) : ℚ :=
  ∑ k : Fin 8, example1GammaPowQ (k.1 + 1) i j

private theorem example1LDS_gammaMat_eq (i j : Fin 8) :
    example1LDS.gammaMat i j = (example1GammaQ i j : ℝ) := by
  rw [SwitchedLDS.gammaMat_apply, SwitchedLDS.sumMat_apply, Fin.sum_univ_two,
    example1LDS_def, SwitchedLDS.ofColFun_def,
    logicMatrixOfCols_val_apply, logicMatrixOfCols_val_apply]
  simp only [example1GammaQ, Fin.isValue, beq_iff_eq]
  by_cases h0 : example1F 0 j = i <;> by_cases h1 : example1F 1 j = i
  · simp [h0, h1]
    norm_num
  · have h1' : ¬ (i = example1F 1 j) := fun h ↦ h1 h.symm
    simp [h0, h1, h1']
  · have h0' : ¬ (i = example1F 0 j) := fun h ↦ h0 h.symm
    simp [h0, h0', h1]
  · have h0' : ¬ (i = example1F 0 j) := fun h ↦ h0 h.symm
    have h1' : ¬ (i = example1F 1 j) := fun h ↦ h1 h.symm
    simp [h0, h0', h1, h1']

private theorem example1LDS_gammaMat_pow_eq (k : ℕ) (i j : Fin 8) :
    (example1LDS.gammaMat ^ k) i j = (example1GammaPowQ k i j : ℝ) := by
  induction k generalizing i j with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      simp only [example1GammaPowQ, beq_iff_eq]
      split_ifs <;> norm_num
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp only [example1GammaPowQ, ih, example1LDS_gammaMat_eq]
      push_cast
      rfl

private theorem example1LDS_reachMat_eq (i j : Fin 8) :
    example1LDS.reachMat i j = (example1ReachQ i j : ℝ) := by
  rw [SwitchedLDS.reachMat_apply]
  simp only [example1LDS_gammaMat_pow_eq, example1ReachQ]
  push_cast
  rfl

private theorem example1GammaQ_row0 (r : Fin 8) : example1GammaQ 0 r = 0 := by
  revert r
  decide +kernel

private theorem example1GammaQ_row1 (r : Fin 8) :
    example1GammaQ 1 r = if r == 0 then 1 / 2 else 0 := by
  revert r
  decide +kernel

private theorem example1GammaQ_row2 (r : Fin 8) :
    example1GammaQ 2 r = if r == 1 then 1 / 2 else if r == 3 then 1 else 0 := by
  revert r
  decide +kernel

private theorem example1GammaQ_row3 (r : Fin 8) :
    example1GammaQ 3 r = if r == 2 then 1 / 2 else 0 := by
  revert r
  decide +kernel

private theorem example1GammaPowQ_succ_row0 (k : ℕ) (j : Fin 8) :
    example1GammaPowQ (k + 1) ⟨0, by omega⟩ j = 0 := by
  simp [example1GammaPowQ, example1GammaQ_row0]

private theorem example1GammaPowQ_succ_row1 (k : ℕ) (j : Fin 8) :
    example1GammaPowQ (k + 1) ⟨1, by omega⟩ j =
      (1 / 2 : ℚ) * example1GammaPowQ k ⟨0, by omega⟩ j := by
  rw [example1GammaPowQ, Fin.sum_univ_eight]
  simp [example1GammaQ_row1]

private theorem example1GammaPowQ_succ_row2 (k : ℕ) (j : Fin 8) :
    example1GammaPowQ (k + 1) ⟨2, by omega⟩ j =
      (1 / 2 : ℚ) * example1GammaPowQ k ⟨1, by omega⟩ j +
        example1GammaPowQ k ⟨3, by omega⟩ j := by
  rw [example1GammaPowQ, Fin.sum_univ_eight]
  simp [example1GammaQ_row2]

private theorem example1GammaPowQ_succ_row3 (k : ℕ) (j : Fin 8) :
    example1GammaPowQ (k + 1) ⟨3, by omega⟩ j =
      (1 / 2 : ℚ) * example1GammaPowQ k ⟨2, by omega⟩ j := by
  rw [example1GammaPowQ, Fin.sum_univ_eight]
  simp [example1GammaQ_row3]

private theorem example1GammaPowQ_row01_eq_zero (k : ℕ) (j : Fin 8) (hj : 2 ≤ j.1) :
    example1GammaPowQ k ⟨0, by omega⟩ j = 0 ∧
      example1GammaPowQ k ⟨1, by omega⟩ j = 0 := by
  induction k with
  | zero =>
      have h0 : (0 : Fin 8) ≠ j := fun h ↦ by omega
      have h1 : (1 : Fin 8) ≠ j := fun h ↦ by omega
      simp [example1GammaPowQ, h0, h1]
  | succ k ih =>
      rw [example1GammaPowQ_succ_row0, example1GammaPowQ_succ_row1, ih.1, mul_zero]
      exact ⟨rfl, rfl⟩

private theorem example1GammaPowQ_two_three (k : ℕ) :
    example1GammaPowQ k ⟨2, by omega⟩ ⟨2, by omega⟩ =
      (if Even k then (1 / 2 : ℚ) ^ (k / 2) else 0) ∧
    example1GammaPowQ k ⟨3, by omega⟩ ⟨3, by omega⟩ =
      (if Even k then (1 / 2 : ℚ) ^ (k / 2) else 0) ∧
    example1GammaPowQ k ⟨3, by omega⟩ ⟨2, by omega⟩ =
      (if Even k then 0 else (1 / 2 : ℚ) ^ (k / 2 + 1)) ∧
    example1GammaPowQ k ⟨2, by omega⟩ ⟨3, by omega⟩ =
      (if Even k then 0 else (1 / 2 : ℚ) ^ (k / 2)) := by
  induction k with
  | zero =>
      simp [example1GammaPowQ]
  | succ k ih =>
      rcases ih with ⟨h22, h33, h32, h23⟩
      have h12 : example1GammaPowQ k ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 :=
        (example1GammaPowQ_row01_eq_zero k ⟨2, by omega⟩ (by decide)).2
      have h13 : example1GammaPowQ k ⟨1, by omega⟩ ⟨3, by omega⟩ = 0 :=
        (example1GammaPowQ_row01_eq_zero k ⟨3, by omega⟩ (by decide)).2
      rw [example1GammaPowQ_succ_row2, example1GammaPowQ_succ_row3,
        example1GammaPowQ_succ_row3, example1GammaPowQ_succ_row2,
        h12, h13, mul_zero, zero_add]
      by_cases hk : Even k
      · have hnot : ¬ Even (k + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr hk
        have hdiv : (k + 1) / 2 = k / 2 := by
          obtain ⟨m, rfl⟩ := hk
          omega
        simp only [hnot, ↓reduceIte, hk, h22, h33, h32, h23, hdiv, mul_zero, zero_add, pow_succ',
          and_self]
      · have hev : Even (k + 1) := Nat.even_add_one.mpr hk
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by
          obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk
          omega
        simp only [hev, ↓reduceIte, hk, h22, h33, h32, h23, hdiv, mul_zero, zero_add, pow_succ',
          and_self]

/-- Exact `k`-th power entries of `example1LDS.gammaMat` on the two-state cycle
`{\ddelta_8^3, \ddelta_8^4}` (`0`-based indices `2` and `3`). -/
theorem example1LDS_gammaMat_two_three (k : ℕ) :
    (example1LDS.gammaMat ^ k) ⟨2, by omega⟩ ⟨2, by omega⟩ =
      (if Even k then (1 / 2 : ℝ) ^ (k / 2) else 0) ∧
    (example1LDS.gammaMat ^ k) ⟨3, by omega⟩ ⟨3, by omega⟩ =
      (if Even k then (1 / 2 : ℝ) ^ (k / 2) else 0) ∧
    (example1LDS.gammaMat ^ k) ⟨3, by omega⟩ ⟨2, by omega⟩ =
      (if Even k then 0 else (1 / 2 : ℝ) ^ (k / 2 + 1)) ∧
    (example1LDS.gammaMat ^ k) ⟨2, by omega⟩ ⟨3, by omega⟩ =
      (if Even k then 0 else (1 / 2 : ℝ) ^ (k / 2)) := by
  obtain ⟨h22, h33, h32, h23⟩ := example1GammaPowQ_two_three k
  simp only [example1LDS_gammaMat_pow_eq, h22, h33, h32, h23]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> push_cast <;> rfl

/-- Exact diagonal reachability entry `[\mathbf R]_{2,2} = 15 / 16` (`1`-based `[\mathbf R]_{3,3}`)
for `example1LDS`. -/
theorem example1LDS_reachMat_two_two :
    example1LDS.reachMat ⟨2, by omega⟩ ⟨2, by omega⟩ = 15 / 16 := by
  rw [example1LDS_reachMat_eq,
    show example1ReachQ ⟨2, by omega⟩ ⟨2, by omega⟩ = 15 / 16 by decide +kernel]
  norm_num

/-- The diagonal reachability entry `[\mathbf R]_{2,2} = 15 / 16` of `example1LDS` is strictly
positive yet unequal to `1`. -/
theorem example1LDS_reachMat_two_two_ne_one :
    0 < example1LDS.reachMat ⟨2, by omega⟩ ⟨2, by omega⟩ ∧
      example1LDS.reachMat ⟨2, by omega⟩ ⟨2, by omega⟩ ≠ 1 := by
  rw [example1LDS_reachMat_two_two]
  norm_num

private theorem example1ReachQ_diag_zero (s : Fin 8)
    (hs : s.1 ∈ ({0, 1, 4, 7} : Finset ℕ)) :
    example1ReachQ s s = 0 := by
  revert s hs
  decide +kernel

private theorem example1ReachQ_diag_two_three (s : Fin 8)
    (hs : s.1 ∈ ({2, 3} : Finset ℕ)) :
    example1ReachQ s s = 15 / 16 := by
  revert s hs
  decide +kernel

private theorem example1ReachQ_diag_gt_one (s : Fin 8)
    (hs : s.1 ∈ ({5, 6} : Finset ℕ)) :
    1 < example1ReachQ s s := by
  revert s hs
  decide +kernel

private theorem example1ReachQ_diag_ne_one (s : Fin 8) :
    example1ReachQ s s ≠ 1 := by
  revert s
  decide +kernel

/-- For `example1LDS`, the diagonal reachability entries `[\mathbf R]_{s,s}` vanish at transient
and absorbing-leaf indices `s ∈ {0, 1, 4, 7}`. -/
theorem example1LDS_reachMat_diag_eq_zero (s : Fin 8)
    (hs : s.1 ∈ ({0, 1, 4, 7} : Finset ℕ)) :
    example1LDS.reachMat s s = 0 := by
  rw [example1LDS_reachMat_eq, example1ReachQ_diag_zero s hs, Rat.cast_zero]

/-- For `example1LDS`, the diagonal reachability entries `[\mathbf R]_{s,s}` equal `15 / 16` at
the self-reachable cycle indices `s ∈ {2, 3}`. -/
theorem example1LDS_reachMat_diag_eq_fifteen_sixteenths (s : Fin 8)
    (hs : s.1 ∈ ({2, 3} : Finset ℕ)) :
    example1LDS.reachMat s s = 15 / 16 := by
  rw [example1LDS_reachMat_eq, example1ReachQ_diag_two_three s hs]
  norm_num

/-- For `example1LDS`, the diagonal reachability entries `[\mathbf R]_{s,s}` strictly exceed `1`
at the absorbing cycle indices `s ∈ {5, 6}`. -/
theorem example1LDS_reachMat_diag_gt_one (s : Fin 8)
    (hs : s.1 ∈ ({5, 6} : Finset ℕ)) :
    1 < example1LDS.reachMat s s := by
  rw [example1LDS_reachMat_eq]
  exact_mod_cast example1ReachQ_diag_gt_one s hs

/-- Every diagonal entry `[\mathbf R]_{s,s}` of the reachability matrix of `example1LDS` is
unequal to `1`. -/
theorem example1LDS_reachMat_diag_ne_one (s : Fin 8) :
    example1LDS.reachMat s s ≠ 1 := by
  rw [example1LDS_reachMat_eq]
  exact_mod_cast example1ReachQ_diag_ne_one s

/-- On `(example1LDS, exampleM)`, the condition `[\mathbf R]_{i,s} = 0` for all
`\ddelta_8^i \in \mathcal M^c` and all `s` with `[\mathbf R]_{s,s} = 1` holds vacuously because no
diagonal entry `[\mathbf R]_{s,s}` equals `1`. -/
theorem erratum1_theorem3_unrepaired_holds :
    ∀ i s : Fin 8,
      deltaState 8 i ∈ exampleMᶜ →
      example1LDS.reachMat s s = 1 →
      example1LDS.reachMat i s = 0 :=
  fun _ s _ hs ↦ False.elim (example1LDS_reachMat_diag_ne_one s hs)

/-- Counterexample disproving the literal equivalence between uniform robust stability and the
`[\mathbf R]_{s,s} = 1` matrix condition on `(example1LDS, exampleM)`. -/
theorem erratum1_theorem3_counterexample :
    ¬ ((example1LDS.IsUniformlyRobustlyStable exampleM) ↔
      (∀ i s : Fin 8,
        deltaState 8 i ∈ exampleMᶜ →
        example1LDS.reachMat s s = 1 →
        example1LDS.reachMat i s = 0)) := by
  intro hiff
  exact example1LDS_not_isUniformlyRobustlyStable
    (hiff.mpr erratum1_theorem3_unrepaired_holds)

/-- Under the repaired positivity characterization `0 < [\mathbf R]_{s,s}` for self-reachable
states, the index pair `(i, s) = (4, 2)` explicitly witnesses the failure of uniform robust
stability on `(example1LDS, exampleM)`. -/
theorem erratum1_theorem3_repaired_witness :
    deltaState 8 ⟨4, by omega⟩ ∈ exampleMᶜ ∧
      0 < example1LDS.reachMat ⟨2, by omega⟩ ⟨2, by omega⟩ ∧
      example1LDS.reachMat ⟨4, by omega⟩ ⟨2, by omega⟩ ≠ 0 := by
  refine ⟨?_, example1LDS_reachMat_two_two_ne_one.1, ne_of_gt example1LDS_reachMat_five_pos.1⟩
  rw [Set.mem_compl_iff, mem_exampleM_iff, idx_deltaState]
  decide +kernel

end Theorem3Counterexample

/-! ### 2. Counterexample to Intermediate LRIS Membership Claim -/

section Proposition7ProofCounterexample

/-- Exact parity formula for the trajectory of `example1LDS` starting at `\ddelta_8^3`
(`deltaState 8 ⟨2, by omega⟩`) under the constant switching signal `fun _ ↦ 0`. -/
theorem example1LDS_traj_const0 (t : ℕ) :
    example1LDS.traj t (deltaState 8 ⟨2, by omega⟩) (fun _ ↦ 0) =
      if Even t then deltaState 8 ⟨2, by omega⟩ else deltaState 8 ⟨3, by omega⟩ := by
  induction t with
  | zero =>
      simp
  | succ t ih =>
      rw [SwitchedLDS.traj_succ, ih]
      by_cases ht : Even t
      · have hnot : ¬ Even (t + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr ht
        simp only [ht, ↓reduceIte, hnot, example1LDS_def, SwitchedLDS.step_ofColFun,
          idx_deltaState]
        congr 1
      · have hev : Even (t + 1) := Nat.even_add_one.mpr ht
        simp only [ht, ↓reduceIte, hev, example1LDS_def, SwitchedLDS.step_ofColFun,
          idx_deltaState]
        congr 1

/-- Every state along the trajectory of `example1LDS` starting at `\ddelta_8^3` under the
constant switching signal `fun _ ↦ 0` belongs to `exampleM`. -/
theorem example1LDS_traj_mem_exampleM (t : ℕ) :
    example1LDS.traj t (deltaState 8 ⟨2, by omega⟩) (fun _ ↦ 0) ∈ exampleM := by
  rw [example1LDS_traj_const0 t]
  split_ifs
  · rw [mem_exampleM_iff, idx_deltaState]
    decide +kernel
  · rw [mem_exampleM_iff, idx_deltaState]
    decide +kernel

/-- No state along the trajectory of `example1LDS` starting at `\ddelta_8^3` under the
constant switching signal `fun _ ↦ 0` belongs to the LRIS `example1LDS.lris exampleM`. -/
theorem example1LDS_traj_not_mem_lris (t : ℕ) :
    example1LDS.traj t (deltaState 8 ⟨2, by omega⟩) (fun _ ↦ 0) ∉
      example1LDS.lris exampleM := by
  rw [example1LDS_traj_const0 t, example1LDS_lris_eq]
  split_ifs
  · simp only [Set.mem_ofPred_eq, idx_deltaState]
    decide +kernel
  · simp only [Set.mem_ofPred_eq, idx_deltaState]
    decide +kernel

/-- Counterexample disproving the intermediate claim that any trajectory entering `exampleM`
after a finite threshold `T > 0` must lie in the LRIS `example1LDS.lris exampleM` for `t₁ > T`,
even when `example1LDS` is robustly `exampleM`-stable. -/
theorem erratum2_prop7_proof_step_counterexample :
    example1LDS.IsRobustlyStable exampleM ∧
      ∃ (x₀ : LogicState 8) (σ : ℕ → Fin 2) (T : ℕ),
        0 < T ∧
        (∀ t > T, example1LDS.traj t x₀ σ ∈ exampleM) ∧
        ∀ t₁ > T, example1LDS.traj t₁ x₀ σ ∉ example1LDS.lris exampleM :=
  ⟨example1LDS_isRobustlyStable,
    deltaState 8 ⟨2, by omega⟩,
    fun _ ↦ 0,
    1,
    Nat.one_pos,
    fun t _ ↦ example1LDS_traj_mem_exampleM t,
    fun t₁ _ ↦ example1LDS_traj_not_mem_lris t₁⟩

end Proposition7ProofCounterexample

/-! ### 3. Non-Implication Witnesses and Joint Non-Vacuity Witness -/

section NonImplicationsAndNonVacuity

/-- Non-implication witness from the first illustrative eight-state system: `example1LDS` is
robustly `exampleM`-stable, yet neither uniformly robustly `exampleM`-stable nor robustly
`example1LDS.lris exampleM`-stable. -/
theorem section7_example1_non_implications :
    example1LDS.IsRobustlyStable exampleM ∧
      ¬ example1LDS.IsUniformlyRobustlyStable exampleM ∧
      ¬ example1LDS.IsRobustlyStable (example1LDS.lris exampleM) :=
  ⟨example1LDS_isRobustlyStable,
    example1LDS_not_isUniformlyRobustlyStable,
    example1LDS_not_isRobustlyStable_lris⟩

/-- Non-implication witness from the third illustrative eight-state system: `example3LDS` is
asymptotically `exampleM`-stable with ratio one, yet not robustly `exampleM`-stable. -/
theorem section7_example3_non_implication :
    example3LDS.IsAsymptoticallyStableRatioOne exampleM ∧
      ¬ example3LDS.IsRobustlyStable exampleM :=
  ⟨example3LDS_isAsymptoticallyStableRatioOne, example3LDS_not_isRobustlyStable⟩

/-- Joint intended-domain non-vacuity witness on the second illustrative eight-state system:
`(8, 2, example2LDS, exampleM)` simultaneously satisfies positive dimensions, robust stability,
uniform robust stability, finite-time stability with ratio one, robust and uniform robust
stability with respect to the LRIS, and nonemptiness of the LRIS. -/
theorem example2_joint_main_hypotheses_inhabited :
    ∃ (n m : ℕ) (sys : SwitchedLDS n m) (M : Set (LogicState n)),
      0 < n ∧
      0 < m ∧
      sys.IsRobustlyStable M ∧
      sys.IsUniformlyRobustlyStable M ∧
      sys.IsFiniteTimeStableRatioOne M ∧
      sys.IsRobustlyStable (sys.lris M) ∧
      sys.IsUniformlyRobustlyStable (sys.lris M) ∧
      (sys.lris M).Nonempty :=
  ⟨8, 2, example2LDS, exampleM,
    by omega,
    zero_lt_two,
    example2LDS_isUniformlyRobustlyStable.isRobustlyStable,
    example2LDS_isUniformlyRobustlyStable,
    example2LDS_isFiniteTimeStableRatioOne,
    example2LDS_isRobustlyStable_lris,
    example2LDS_isUniformlyRobustlyStable_lris,
    ⟨deltaState 8 ⟨5, by omega⟩, by rw [example2LDS_lris_eq]; simp⟩⟩

end NonImplicationsAndNonVacuity

end Papers.arxiv_2210_01015
