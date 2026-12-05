module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven H. Low,
   "A Three-phase Power Flow Model and Balanced Network Analysis",
   arXiv:2207.12519 (v1), https://arxiv.org/abs/2207.12519.
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_12519.BalancedNetwork

/-!
# Per-Phase Positive- and Zero-Sequence Networks (`arXiv:2207.12519v1`, Section 4.2)

This module formalizes the per-phase positive-sequence and zero-sequence networks associated with a
balanced three-phase network analysis problem from Steven H. Low's *A Three-phase Power Flow Model
and Balanced Network Analysis* (`arXiv:2207.12519v1`, Section 4.2):

- **Submatrices (`eq:Ysubmatrices.1`, `eq:Ysubmatrices.2`)**: $A_{11}, A_{21}, A_{22}, A_{22}',
  A_{22}^0, Y_{-c,v}^{1\phi}, Y_{-c,-v}^{1\phi}$, complex symmetry of $A_{22}, A_{22}', A_{22}^0$,
  and equality $A_{22}^0 = A_{22}$ whenever $N_i^Y = \emptyset$.
- **Per-phase positive-sequence network (`eq:1pspec`, `eq:i=Y1phiv.2`, `eq:i=Y1phiv.3`, `eq:vi`)**:
  `IsPerPhaseSolution`, reduced linear system `A_{22}' v_{-v} = b`, explicit closed-form
  `perPhaseSolutionV` and `perPhaseSolutionI`, existence and uniqueness under `IsUnit A_{22}'`,
  and closed-form non-current injection formula `eq:i-c`.
- **Per-phase zero-sequence network (`submatA22Zero`)**:
  exact zero-sequence matrix $A_{22}^0 := A_{22} + \mathrm{diag}(\epsilon_j \mathbf{1}_{j \in
  N_i^Y})$, `IsZeroSeqSolution`, unique solvability under `IsUnit A_{22}^0`, and trivial solution
  `(0, 0)` under assumptions C1 and C2.

## Main declarations

- `submatA11`, `submatA21`, `submatA22`, `submatA22Prime`, `submatA22Zero`,
  `submatYNonCurrentV`, `submatYNonCurrentNonV`: block submatrices of $Y^{1\phi}$.
- `submatA22_isSymm`, `submatA22Prime_isSymm`, `submatA22Zero_isSymm`,
  `submatA22Zero_eq_submatA22_of_no_impedanceY`: structural matrix properties.
- `perPhaseVoltageSpec`, `perPhaseCurrentSpecNonV`, `perPhaseRHS`, `IsPerPhaseSolution`,
  `isPerPhaseSolution_reduced_eq`, `perPhaseSolutionV`, `perPhaseSolutionI`,
  `perPhaseSolution_existsUnique`, `perPhaseSolutionI_nonCurrent_eq`:
  positive-sequence per-phase network equations and unique solvability.
- `zeroSeqVoltageSpec`, `zeroSeqRHS`, `IsZeroSeqSolution`, `zeroSeqSolutionGamma`,
  `zeroSeqSolutionBeta`, `isZeroSeqSolution_reduced_eq`, `zeroSeqSolution_existsUnique`,
  `zeroSeqSolution_zero_of_C1_C2`: zero-sequence per-phase network equations and unique solvability.

## Source correspondence

- `BalancedNk.tex`:
  - Section 4.2 (`\label{...subsec:1pNetwork}`, lines 242–429, `eq:1pspec`, `eq:i=Y1phiv.2`,
    `eq:Ysubmatrices.1`, `eq:Ysubmatrices.2`, `eq:i=Y1phiv.3`, `eq:i-c`, `eq:vi`):
    `submatA11`, `submatA21`, `submatA22`, `submatA22Prime`, `submatYNonCurrentV`,
    `submatYNonCurrentNonV`, `IsPerPhaseSolution`, `isPerPhaseSolution_reduced_eq`,
    `perPhaseSolution_existsUnique`, `perPhaseSolutionI_nonCurrent_eq`.

## Formalization Notes

See `PerPhaseAnalysis.lean`, `BalancedExamples.lean`, and `README.md#formalization-notes` for the
zero-sequence
$N_i^Y$ admittance contribution captured here in `submatA22Zero`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12519

open Complex Matrix
open scoped BigOperators

/-! ### 1. Per-phase admittance submatrices (`eq:Ysubmatrices.1`, `eq:Ysubmatrices.2`) -/

/-- Submatrix `A_{11} := Y^{1\phi}_{v, v}` indexed by voltage-source buses `N_v`. -/
def submatA11 {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    Matrix {j : N // prob.IsVoltageBus j} {k : N // prob.IsVoltageBus k} ℂ :=
  Matrix.of fun j k ↦ perPhaseAdmittanceMatrix prob.network j.val k.val

theorem submatA11_apply {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (j k : {j : N // prob.IsVoltageBus j}) :
    submatA11 prob j k = perPhaseAdmittanceMatrix prob.network j.val k.val := rfl

/-- Submatrix `A_{21} := Y^{1\phi}_{-v, v}` mapping `N_v` to `N_{-v} = N_c ∪ N_i`. -/
def submatA21 {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    Matrix {j : N // prob.IsNonVoltageBus j} {k : N // prob.IsVoltageBus k} ℂ :=
  Matrix.of fun j k ↦ perPhaseAdmittanceMatrix prob.network j.val k.val

theorem submatA21_apply {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (j : {j : N // prob.IsNonVoltageBus j}) (k : {k : N // prob.IsVoltageBus k}) :
    submatA21 prob j k = perPhaseAdmittanceMatrix prob.network j.val k.val := rfl

/-- Submatrix `A_{22} := Y^{1\phi}_{-v, -v}` on non-voltage buses `N_{-v} = N_c ∪ N_i`. -/
def submatA22 {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    Matrix {j : N // prob.IsNonVoltageBus j} {k : N // prob.IsNonVoltageBus k} ℂ :=
  Matrix.of fun j k ↦ perPhaseAdmittanceMatrix prob.network j.val k.val

theorem submatA22_apply {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (j k : {j : N // prob.IsNonVoltageBus j}) :
    submatA22 prob j k = perPhaseAdmittanceMatrix prob.network j.val k.val := rfl

/-- Positive-sequence reduced admittance matrix
`A_{22}' := A_{22} + diag (α̂_j ε_j · 1_{j ∈ N_i})` on `N_{-v}`. -/
def submatA22Prime {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    Matrix {j : N // prob.IsNonVoltageBus j} {k : N // prob.IsNonVoltageBus k} ℂ :=
  submatA22 prob + Matrix.diagonal (fun j ↦ (prob.device j.val).perPhaseAdmittance)

theorem submatA22Prime_def {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    submatA22Prime prob =
      submatA22 prob + Matrix.diagonal (fun j ↦ (prob.device j.val).perPhaseAdmittance) := rfl

/-- Zero-sequence reduced admittance matrix
`A_{22}^0 := A_{22} + diag (ε_j · 1_{j ∈ N_i^Y})` on `N_{-v}`.
When `N_i^Y = ∅`, `submatA22Zero prob = submatA22 prob`. -/
def submatA22Zero {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    Matrix {j : N // prob.IsNonVoltageBus j} {k : N // prob.IsNonVoltageBus k} ℂ :=
  submatA22 prob + Matrix.diagonal (fun j ↦ (prob.device j.val).zeroSeqAdmittance)

theorem submatA22Zero_def {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    submatA22Zero prob =
      submatA22 prob + Matrix.diagonal (fun j ↦ (prob.device j.val).zeroSeqAdmittance) := rfl

/-- When no bus hosts a $Y$-configured impedance ($N_i^Y = \emptyset$), `A_{22}^0 = A_{22}`. -/
theorem submatA22Zero_eq_submatA22_of_no_impedanceY {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hno : ∀ j : N, (prob.device j).kind ≠ .impedanceY) :
    submatA22Zero prob = submatA22 prob := by
  have hdiag : Matrix.diagonal (fun j : {j : N // prob.IsNonVoltageBus j} ↦
      (prob.device j.val).zeroSeqAdmittance) = 0 := by
    ext j k
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hjk
    · have hk := hno j.val
      cases hd : prob.device j.val with
      | impedanceY eps γ =>
        rw [hd] at hk
        exact absurd rfl hk
      | voltageY _ _ | voltageDelta _ _ _ | currentY _ _ | currentDelta _ | impedanceDelta _ _ =>
        rfl
    · rfl
  rw [submatA22Zero_def, hdiag, add_zero]

/-- Submatrix `Y^{1\phi}_{-c, v}` mapping `N_v` to `N_{-c} = N_v ∪ N_i`. -/
def submatYNonCurrentV {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    Matrix {j : N // prob.IsNonCurrentBus j} {k : N // prob.IsVoltageBus k} ℂ :=
  Matrix.of fun j k ↦ perPhaseAdmittanceMatrix prob.network j.val k.val

theorem submatYNonCurrentV_apply {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (j : {j : N // prob.IsNonCurrentBus j}) (k : {k : N // prob.IsVoltageBus k}) :
    submatYNonCurrentV prob j k = perPhaseAdmittanceMatrix prob.network j.val k.val := rfl

/-- Submatrix `Y^{1\phi}_{-c, -v}` mapping `N_{-v}` to `N_{-c} = N_v ∪ N_i`. -/
def submatYNonCurrentNonV {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    Matrix {j : N // prob.IsNonCurrentBus j} {k : N // prob.IsNonVoltageBus k} ℂ :=
  Matrix.of fun j k ↦ perPhaseAdmittanceMatrix prob.network j.val k.val

theorem submatYNonCurrentNonV_apply {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (j : {j : N // prob.IsNonCurrentBus j}) (k : {k : N // prob.IsNonVoltageBus k}) :
    submatYNonCurrentNonV prob j k = perPhaseAdmittanceMatrix prob.network j.val k.val := rfl

/-- `submatA22 prob` is complex symmetric. -/
theorem submatA22_isSymm {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    (submatA22 prob).IsSymm := by
  ext j k
  simp only [transpose_apply, submatA22_apply]
  exact (perPhaseAdmittanceMatrix_isSymm prob.network).apply j.val k.val

/-- `submatA22Prime prob` is complex symmetric. -/
theorem submatA22Prime_isSymm {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    (submatA22Prime prob).IsSymm := by
  rw [Matrix.IsSymm, submatA22Prime_def, transpose_add, (submatA22_isSymm prob).eq,
    diagonal_transpose]

/-- `submatA22Zero prob` is complex symmetric. -/
theorem submatA22Zero_isSymm {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    (submatA22Zero prob).IsSymm := by
  rw [Matrix.IsSymm, submatA22Zero_def, transpose_add, (submatA22_isSymm prob).eq,
    diagonal_transpose]

/-- Helper splitting a bus sum into `N_v` and `N_{-v}`. -/
theorem sum_voltage_add_nonVoltage {N : Type*} [Fintype N]
    (prob : BalancedAnalysisProblem N) (f : N → ℂ) :
    (∑ k : {k : N // prob.IsVoltageBus k}, f k.val) +
        (∑ k : {k : N // prob.IsNonVoltageBus k}, f k.val) =
      ∑ k : N, f k := by
  have hv : ∑ k : {k : N // prob.IsVoltageBus k}, f k.val =
      ∑ k : N, if prob.IsVoltageBus k then f k else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter prob.IsVoltageBus) (fun _ ↦ by simp) f).symm
  have hnv : ∑ k : {k : N // prob.IsNonVoltageBus k}, f k.val =
      ∑ k : N, if prob.IsNonVoltageBus k then f k else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter prob.IsNonVoltageBus) (fun _ ↦ by simp) f).symm
  rw [hv, hnv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : prob.IsVoltageBus k
  · have hnv' : ¬prob.IsNonVoltageBus k := by
      rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
      rw [BalancedAnalysisProblem.isVoltageBus_iff] at h
      rw [h]
      decide
    rw [ite_eq_left h, ite_eq_right hnv', add_zero]
  · have hnv' : prob.IsNonVoltageBus k := by
      rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
      rw [BalancedAnalysisProblem.isVoltageBus_iff] at h
      cases hb : (prob.device k).kind.isVoltage <;> simp_all
    rw [ite_eq_right h, ite_eq_left hnv', zero_add]

/-! ### 2. Per-phase positive-sequence network (`eq:1pspec`, `eq:vi`) -/

/-- Specified voltage-source vector `v_v` on `N_v`. -/
noncomputable def perPhaseVoltageSpec {N : Type*} (prob : BalancedAnalysisProblem N) :
    {j : N // prob.IsVoltageBus j} → ℂ :=
  fun j ↦ (prob.device j.val).perPhaseVoltage

theorem perPhaseVoltageSpec_apply {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : {j : N // prob.IsVoltageBus j}) :
    perPhaseVoltageSpec prob j = (prob.device j.val).perPhaseVoltage := rfl

/-- Specified current-injection vector `i_{-v} := (i_c, 0)` on `N_{-v}`. -/
noncomputable def perPhaseCurrentSpecNonV {N : Type*} (prob : BalancedAnalysisProblem N) :
    {j : N // prob.IsNonVoltageBus j} → ℂ :=
  fun j ↦ (prob.device j.val).perPhaseCurrent

theorem perPhaseCurrentSpecNonV_apply {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : {j : N // prob.IsNonVoltageBus j}) :
    perPhaseCurrentSpecNonV prob j = (prob.device j.val).perPhaseCurrent := rfl

/-- Reduced positive-sequence right-hand side `b := i_{-v} - A_{21} v_v`. -/
noncomputable def perPhaseRHS {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    {j : N // prob.IsNonVoltageBus j} → ℂ :=
  perPhaseCurrentSpecNonV prob - submatA21 prob *ᵥ perPhaseVoltageSpec prob

theorem perPhaseRHS_def {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    perPhaseRHS prob =
      perPhaseCurrentSpecNonV prob - submatA21 prob *ᵥ perPhaseVoltageSpec prob := rfl

/-- Per-phase positive-sequence solution predicate:
`i = Y^{1\phi} *ᵥ v`, `v_j = α̂_j λ_j` on $N_v$, `i_j = -α̂_j μ_j` on $N_c$, and
`i_j = -α̂_j ε_j v_j` on $N_i$. -/
def IsPerPhaseSolution {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (v i : N → ℂ) : Prop :=
  i = perPhaseAdmittanceMatrix prob.network *ᵥ v ∧
    (∀ j : N, prob.IsVoltageBus j → v j = (prob.device j).perPhaseVoltage) ∧
    (∀ j : N, prob.IsCurrentBus j → i j = (prob.device j).perPhaseCurrent) ∧
    (∀ j : N, prob.IsImpedanceBus j → i j = -(prob.device j).perPhaseAdmittance * v j)

@[simp, grind =]
theorem isPerPhaseSolution_iff {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (v i : N → ℂ) :
    IsPerPhaseSolution prob v i ↔
      i = perPhaseAdmittanceMatrix prob.network *ᵥ v ∧
        (∀ j : N, prob.IsVoltageBus j → v j = (prob.device j).perPhaseVoltage) ∧
        (∀ j : N, prob.IsCurrentBus j → i j = (prob.device j).perPhaseCurrent) ∧
        (∀ j : N, prob.IsImpedanceBus j → i j = -(prob.device j).perPhaseAdmittance * v j) :=
  Iff.rfl

/-- Reduced positive-sequence equation: any per-phase solution `(v, i)` satisfies
`A_{22}' *ᵥ v_{-v} = b` and `i_{-c} = Y^{1\phi}_{-c, v} v_v + Y^{1\phi}_{-c, -v} v_{-v}`. -/
theorem isPerPhaseSolution_reduced_eq {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    {v i : N → ℂ} (hsol : IsPerPhaseSolution prob v i) :
    submatA22Prime prob *ᵥ (fun j : {j : N // prob.IsNonVoltageBus j} ↦ v j.val) =
        perPhaseRHS prob ∧
      (fun j : {j : N // prob.IsNonCurrentBus j} ↦ i j.val) =
        submatYNonCurrentV prob *ᵥ perPhaseVoltageSpec prob +
          submatYNonCurrentNonV prob *ᵥ
            (fun k : {k : N // prob.IsNonVoltageBus k} ↦ v k.val) := by
  rcases hsol with ⟨hY, hv, hc, hi⟩
  refine ⟨?_, ?_⟩
  · ext ⟨j, hj⟩
    simp only [submatA22Prime_def, add_mulVec, Pi.add_apply, mulVec_diagonal, perPhaseRHS_def,
      Pi.sub_apply, perPhaseCurrentSpecNonV_apply]
    have hsplit : (submatA21 prob *ᵥ perPhaseVoltageSpec prob) ⟨j, hj⟩ +
        (submatA22 prob *ᵥ fun k : {k : N // prob.IsNonVoltageBus k} ↦ v k.val) ⟨j, hj⟩ = i j := by
      rw [hY]
      simp only [mulVec, dotProduct, submatA21_apply, submatA22_apply, perPhaseVoltageSpec_apply]
      have hsub : ∑ k : {k : N // prob.IsVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * (prob.device k.val).perPhaseVoltage =
          ∑ k : {k : N // prob.IsVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * v k.val :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hv k.val k.property]
      rw [hsub]
      exact sum_voltage_add_nonVoltage prob
        (fun k ↦ perPhaseAdmittanceMatrix prob.network j k * v k)
    rcases (prob.device j).kind.trichotomy with ⟨hvj, _, _⟩ | ⟨_, hcj, _⟩ | ⟨_, _, hij⟩
    · rw [BalancedAnalysisProblem.isNonVoltageBus_iff] at hj
      exact absurd hvj (by rw [hj]; decide)
    · have hzeroAdm : (prob.device j).perPhaseAdmittance = 0 := by
        cases hd : prob.device j with
        | currentY _ _ | currentDelta _ => rfl
        | voltageY _ _ | voltageDelta _ _ _ | impedanceY _ _ | impedanceDelta _ _ =>
          rw [hd] at hcj
          simp at hcj
      have hij_eq := hc j hcj
      rw [hzeroAdm, zero_mul, add_zero]
      linear_combination hsplit + hij_eq
    · have hzeroCur : (prob.device j).perPhaseCurrent = 0 := by
        cases hd : prob.device j with
        | impedanceY _ _ | impedanceDelta _ _ => rfl
        | voltageY _ _ | voltageDelta _ _ _ | currentY _ _ | currentDelta _ =>
          rw [hd] at hij
          simp at hij
      have hij_eq := hi j hij
      rw [hzeroCur]
      linear_combination hsplit + hij_eq
  · ext ⟨j, hj⟩
    rw [hY]
    simp only [Pi.add_apply, mulVec, dotProduct, submatYNonCurrentV_apply,
      submatYNonCurrentNonV_apply, perPhaseVoltageSpec_apply]
    have hsub : ∑ k : {k : N // prob.IsVoltageBus k},
          perPhaseAdmittanceMatrix prob.network j k.val * (prob.device k.val).perPhaseVoltage =
        ∑ k : {k : N // prob.IsVoltageBus k},
          perPhaseAdmittanceMatrix prob.network j k.val * v k.val :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hv k.val k.property]
    rw [hsub]
    exact (sum_voltage_add_nonVoltage prob
      (fun k ↦ perPhaseAdmittanceMatrix prob.network j k * v k)).symm

/-- Explicit solution voltage vector `v` of the per-phase positive-sequence network
when `A_{22}'` is invertible. -/
noncomputable def perPhaseSolutionV {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] : N → ℂ :=
  fun j ↦
    if h : prob.IsVoltageBus j then
      (prob.device j).perPhaseVoltage
    else
      ((submatA22Prime prob)⁻¹ *ᵥ perPhaseRHS prob) ⟨j, by
        rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
        rw [BalancedAnalysisProblem.isVoltageBus_iff] at h
        cases hkind : (prob.device j).kind.isVoltage <;> simp_all⟩

theorem perPhaseSolutionV_of_isVoltageBus {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    {j : N} (hj : prob.IsVoltageBus j) :
    perPhaseSolutionV prob j = (prob.device j).perPhaseVoltage :=
  dite_eq_left hj

theorem perPhaseSolutionV_of_isNonVoltageBus {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (j : {j : N // prob.IsNonVoltageBus j}) :
    perPhaseSolutionV prob j.val = ((submatA22Prime prob)⁻¹ *ᵥ perPhaseRHS prob) j := by
  have hnot : ¬prob.IsVoltageBus j.val := by
    rw [BalancedAnalysisProblem.isVoltageBus_iff]
    have hnv : (prob.device j.val).kind.isVoltage = false :=
      (BalancedAnalysisProblem.isNonVoltageBus_iff prob j.val).mp j.property
    rw [hnv]
    decide
  exact dite_eq_right hnot

/-- Explicit solution current vector `i := Y^{1\phi} *ᵥ v` of the per-phase positive-sequence
network. -/
noncomputable def perPhaseSolutionI {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] : N → ℂ :=
  perPhaseAdmittanceMatrix prob.network *ᵥ perPhaseSolutionV prob

theorem perPhaseSolutionI_def {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    perPhaseSolutionI prob = perPhaseAdmittanceMatrix prob.network *ᵥ perPhaseSolutionV prob := rfl

/-- Existence and uniqueness of the positive-sequence per-phase solution `(v, i)`
whenever `IsUnit (submatA22Prime prob)`. -/
theorem perPhaseSolution_existsUnique {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA22' : IsUnit (submatA22Prime prob)) :
    IsPerPhaseSolution prob (perPhaseSolutionV prob) (perPhaseSolutionI prob) ∧
      ∀ v i : N → ℂ, IsPerPhaseSolution prob v i →
        v = perPhaseSolutionV prob ∧ i = perPhaseSolutionI prob := by
  have hdet : IsUnit (submatA22Prime prob).det :=
    (Matrix.isUnit_iff_isUnit_det (submatA22Prime prob)).mp hA22'
  let solNV := (submatA22Prime prob)⁻¹ *ᵥ perPhaseRHS prob
  have hmul : submatA22Prime prob *ᵥ solNV = perPhaseRHS prob := by
    simp only [solNV, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hv_eq : ∀ j : N, prob.IsVoltageBus j →
      perPhaseSolutionV prob j = (prob.device j).perPhaseVoltage :=
    fun _ hj ↦ perPhaseSolutionV_of_isVoltageBus prob hj
  have hnv_eq : ∀ j : {j : N // prob.IsNonVoltageBus j},
      perPhaseSolutionV prob j.val = solNV j :=
    fun j ↦ perPhaseSolutionV_of_isNonVoltageBus prob j
  have hAeq : ∀ j : {j : N // prob.IsNonVoltageBus j},
      perPhaseSolutionI prob j.val + (prob.device j.val).perPhaseAdmittance *
          perPhaseSolutionV prob j.val = (prob.device j.val).perPhaseCurrent := by
    intro ⟨j, hj⟩
    have hrow : (submatA22 prob *ᵥ solNV) ⟨j, hj⟩ +
        (prob.device j).perPhaseAdmittance * solNV ⟨j, hj⟩ =
        (prob.device j).perPhaseCurrent - (submatA21 prob *ᵥ perPhaseVoltageSpec prob) ⟨j, hj⟩ := by
      have h := congr_fun hmul ⟨j, hj⟩
      simpa only [submatA22Prime_def, add_mulVec, Pi.add_apply, mulVec_diagonal, perPhaseRHS_def,
        Pi.sub_apply, perPhaseCurrentSpecNonV_apply] using h
    have hsum : (submatA21 prob *ᵥ perPhaseVoltageSpec prob) ⟨j, hj⟩ +
        (submatA22 prob *ᵥ solNV) ⟨j, hj⟩ = perPhaseSolutionI prob j := by
      simp only [perPhaseSolutionI_def, mulVec, dotProduct, submatA21_apply, submatA22_apply,
        perPhaseVoltageSpec_apply]
      have h1 : ∑ k : {k : N // prob.IsVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * (prob.device k.val).perPhaseVoltage =
          ∑ k : {k : N // prob.IsVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * perPhaseSolutionV prob k.val :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hv_eq k.val k.property]
      have h2 : ∑ k : {k : N // prob.IsNonVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * solNV k =
          ∑ k : {k : N // prob.IsNonVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * perPhaseSolutionV prob k.val :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hnv_eq k]
      rw [h1, h2]
      exact sum_voltage_add_nonVoltage prob
        (fun k ↦ perPhaseAdmittanceMatrix prob.network j k * perPhaseSolutionV prob k)
    rw [hnv_eq ⟨j, hj⟩]
    linear_combination hrow - hsum
  have hsol : IsPerPhaseSolution prob (perPhaseSolutionV prob) (perPhaseSolutionI prob) := by
    refine ⟨rfl, hv_eq, ?_, ?_⟩
    · intro j hcj
      rw [BalancedAnalysisProblem.isCurrentBus_iff] at hcj
      have hj : prob.IsNonVoltageBus j := by
        rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
        rcases (prob.device j).kind.trichotomy with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
        · exact absurd hcj (by rw [h2]; decide)
        · exact h1
        · exact absurd hcj (by rw [h2]; decide)
      have hzeroAdm : (prob.device j).perPhaseAdmittance = 0 := by
        cases hd : prob.device j with
        | currentY _ _ | currentDelta _ => rfl
        | voltageY _ _ | voltageDelta _ _ _ | impedanceY _ _ | impedanceDelta _ _ =>
          rw [hd] at hcj
          simp at hcj
      have h := hAeq ⟨j, hj⟩
      rw [hzeroAdm, zero_mul, add_zero] at h
      exact h
    · intro j hij
      rw [BalancedAnalysisProblem.isImpedanceBus_iff] at hij
      have hj : prob.IsNonVoltageBus j := by
        rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
        rcases (prob.device j).kind.trichotomy with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
        · exact absurd hij (by rw [h3]; decide)
        · exact absurd hij (by rw [h3]; decide)
        · exact h1
      have hzeroCur : (prob.device j).perPhaseCurrent = 0 := by
        cases hd : prob.device j with
        | impedanceY _ _ | impedanceDelta _ _ => rfl
        | voltageY _ _ | voltageDelta _ _ _ | currentY _ _ | currentDelta _ =>
          rw [hd] at hij
          simp at hij
      have h := hAeq ⟨j, hj⟩
      rw [hzeroCur] at h
      linear_combination h
  refine ⟨hsol, ?_⟩
  intro v i hvi
  have hv_same : v = perPhaseSolutionV prob := by
    have hred := (isPerPhaseSolution_reduced_eq prob hvi).1
    have hvnv : (fun j : {j : N // prob.IsNonVoltageBus j} ↦ v j.val) = solNV := by
      calc
        (fun j : {j : N // prob.IsNonVoltageBus j} ↦ v j.val)
          = ((submatA22Prime prob)⁻¹ * submatA22Prime prob) *ᵥ
              (fun j : {j : N // prob.IsNonVoltageBus j} ↦ v j.val) := by
                rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
        _ = (submatA22Prime prob)⁻¹ *ᵥ
              (submatA22Prime prob *ᵥ fun j : {j : N // prob.IsNonVoltageBus j} ↦ v j.val) := by
                rw [← mulVec_mulVec]
        _ = solNV := by rw [hred]
    ext j
    by_cases hvj : prob.IsVoltageBus j
    · rw [hvi.2.1 j hvj, hv_eq j hvj]
    · have hnvj : prob.IsNonVoltageBus j := by
        rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
        rw [BalancedAnalysisProblem.isVoltageBus_iff] at hvj
        cases hkind : (prob.device j).kind.isVoltage <;> simp_all
      rw [hnv_eq ⟨j, hnvj⟩]
      exact congr_fun hvnv ⟨j, hnvj⟩
  refine ⟨hv_same, ?_⟩
  rw [hvi.1, hv_same, perPhaseSolutionI_def]

/-- Explicit closed-form formula for non-current bus currents:
`i_{-c} = Y^{1\phi}_{-c, v} v_v + Y^{1\phi}_{-c, -v} ((A_{22}')⁻¹ b)`. -/
theorem perPhaseSolutionI_nonCurrent_eq {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA22' : IsUnit (submatA22Prime prob)) :
    (fun j : {j : N // prob.IsNonCurrentBus j} ↦ perPhaseSolutionI prob j.val) =
      submatYNonCurrentV prob *ᵥ perPhaseVoltageSpec prob +
        submatYNonCurrentNonV prob *ᵥ ((submatA22Prime prob)⁻¹ *ᵥ perPhaseRHS prob) := by
  have hred := (isPerPhaseSolution_reduced_eq prob (perPhaseSolution_existsUnique prob hA22').1).2
  rw [hred]
  congr 1
  congr 1
  ext j
  exact perPhaseSolutionV_of_isNonVoltageBus prob j

/-! ### 3. Per-phase zero-sequence network (`submatA22Zero`) -/

/-- Specified zero-sequence voltage vector `γ_v` on `N_v`. -/
def zeroSeqVoltageSpec {N : Type*} (prob : BalancedAnalysisProblem N) :
    {j : N // prob.IsVoltageBus j} → ℂ :=
  fun j ↦ (prob.device j.val).specGamma

theorem zeroSeqVoltageSpec_apply {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : {j : N // prob.IsVoltageBus j}) :
    zeroSeqVoltageSpec prob j = (prob.device j.val).specGamma := rfl

/-- Zero-sequence current injection driving term on `N_{-v}`:
`ε_j γ_j` on $N_i^Y$ (coming from `I_j = -ε_j (V_j - γ_j 1)`) and `0` elsewhere, minus
`A_{21} γ_v`. -/
def zeroSeqRHS {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    {j : N // prob.IsNonVoltageBus j} → ℂ :=
  (fun j ↦ (prob.device j.val).zeroSeqAdmittance * (prob.device j.val).specGamma) -
    submatA21 prob *ᵥ zeroSeqVoltageSpec prob

theorem zeroSeqRHS_def {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    zeroSeqRHS prob =
      (fun j ↦ (prob.device j.val).zeroSeqAdmittance * (prob.device j.val).specGamma) -
        submatA21 prob *ᵥ zeroSeqVoltageSpec prob := rfl

/-- Per-phase zero-sequence solution predicate for `(γ̃, β̃) : (N → ℂ) × (N → ℂ)`:
- `β̃ = Y^{1\phi} *ᵥ γ̃`,
- `γ̃_j = γ_j` on $N_v$,
- `β̃_j = 0` on $N_c \cup N_i^\Delta$,
- `β̃_j = -ε_j (γ̃_j - γ_j)` on $N_i^Y$. -/
def IsZeroSeqSolution {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (γt βt : N → ℂ) : Prop :=
  βt = perPhaseAdmittanceMatrix prob.network *ᵥ γt ∧
    (∀ j : N, prob.IsVoltageBus j → γt j = (prob.device j).specGamma) ∧
    (∀ j : N, prob.IsNonVoltageBus j →
      βt j = -(prob.device j).zeroSeqAdmittance * (γt j - (prob.device j).specGamma))

@[simp, grind =]
theorem isZeroSeqSolution_iff {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (γt βt : N → ℂ) :
    IsZeroSeqSolution prob γt βt ↔
      βt = perPhaseAdmittanceMatrix prob.network *ᵥ γt ∧
        (∀ j : N, prob.IsVoltageBus j → γt j = (prob.device j).specGamma) ∧
        (∀ j : N, prob.IsNonVoltageBus j →
          βt j = -(prob.device j).zeroSeqAdmittance * (γt j - (prob.device j).specGamma)) :=
  Iff.rfl

/-- Explicit zero-sequence voltage vector `γ̃` when `A_{22}^0` is invertible. -/
noncomputable def zeroSeqSolutionGamma {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] : N → ℂ :=
  fun j ↦
    if h : prob.IsVoltageBus j then
      (prob.device j).specGamma
    else
      ((submatA22Zero prob)⁻¹ *ᵥ zeroSeqRHS prob) ⟨j, by
        rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
        rw [BalancedAnalysisProblem.isVoltageBus_iff] at h
        cases hkind : (prob.device j).kind.isVoltage <;> simp_all⟩

theorem zeroSeqSolutionGamma_of_isVoltageBus {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    {j : N} (hj : prob.IsVoltageBus j) :
    zeroSeqSolutionGamma prob j = (prob.device j).specGamma :=
  dite_eq_left hj

theorem zeroSeqSolutionGamma_of_isNonVoltageBus {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (j : {j : N // prob.IsNonVoltageBus j}) :
    zeroSeqSolutionGamma prob j.val = ((submatA22Zero prob)⁻¹ *ᵥ zeroSeqRHS prob) j := by
  have hnot : ¬prob.IsVoltageBus j.val := by
    rw [BalancedAnalysisProblem.isVoltageBus_iff]
    have hnv : (prob.device j.val).kind.isVoltage = false :=
      (BalancedAnalysisProblem.isNonVoltageBus_iff prob j.val).mp j.property
    rw [hnv]
    decide
  exact dite_eq_right hnot

/-- Explicit zero-sequence current vector `β̃ := Y^{1\phi} *ᵥ γ̃`. -/
noncomputable def zeroSeqSolutionBeta {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] : N → ℂ :=
  perPhaseAdmittanceMatrix prob.network *ᵥ zeroSeqSolutionGamma prob

theorem zeroSeqSolutionBeta_def {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    zeroSeqSolutionBeta prob =
      perPhaseAdmittanceMatrix prob.network *ᵥ zeroSeqSolutionGamma prob := rfl

/-- Reduced zero-sequence equation: any zero-sequence solution `(γ̃, β̃)` satisfies
`A_{22}^0 *ᵥ γ̃_{-v} = zeroSeqRHS prob`. -/
theorem isZeroSeqSolution_reduced_eq {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    {γt βt : N → ℂ} (hsol : IsZeroSeqSolution prob γt βt) :
    submatA22Zero prob *ᵥ (fun j : {j : N // prob.IsNonVoltageBus j} ↦ γt j.val) =
      zeroSeqRHS prob := by
  rcases hsol with ⟨hY, hv, hnv⟩
  ext ⟨j, hj⟩
  simp only [submatA22Zero_def, add_mulVec, Pi.add_apply, mulVec_diagonal, zeroSeqRHS_def,
    Pi.sub_apply]
  have hsplit : (submatA21 prob *ᵥ zeroSeqVoltageSpec prob) ⟨j, hj⟩ +
      (submatA22 prob *ᵥ fun k : {k : N // prob.IsNonVoltageBus k} ↦ γt k.val) ⟨j, hj⟩ = βt j := by
    rw [hY]
    simp only [mulVec, dotProduct, submatA21_apply, submatA22_apply, zeroSeqVoltageSpec_apply]
    have hsub : ∑ k : {k : N // prob.IsVoltageBus k},
          perPhaseAdmittanceMatrix prob.network j k.val * (prob.device k.val).specGamma =
        ∑ k : {k : N // prob.IsVoltageBus k},
          perPhaseAdmittanceMatrix prob.network j k.val * γt k.val :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hv k.val k.property]
    rw [hsub]
    exact sum_voltage_add_nonVoltage prob (fun k ↦ perPhaseAdmittanceMatrix prob.network j k * γt k)
  have hbus := hnv j hj
  linear_combination hsplit + hbus

/-- Existence and uniqueness of the zero-sequence solution `(γ̃, β̃)` whenever
`IsUnit (submatA22Zero prob)`. -/
theorem zeroSeqSolution_existsUnique {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hA220 : IsUnit (submatA22Zero prob)) :
    IsZeroSeqSolution prob (zeroSeqSolutionGamma prob) (zeroSeqSolutionBeta prob) ∧
      ∀ γt βt : N → ℂ, IsZeroSeqSolution prob γt βt →
        γt = zeroSeqSolutionGamma prob ∧ βt = zeroSeqSolutionBeta prob := by
  have hdet : IsUnit (submatA22Zero prob).det :=
    (Matrix.isUnit_iff_isUnit_det (submatA22Zero prob)).mp hA220
  let solNV := (submatA22Zero prob)⁻¹ *ᵥ zeroSeqRHS prob
  have hmul : submatA22Zero prob *ᵥ solNV = zeroSeqRHS prob := by
    simp only [solNV, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hv_eq : ∀ j : N, prob.IsVoltageBus j →
      zeroSeqSolutionGamma prob j = (prob.device j).specGamma :=
    fun _ hj ↦ zeroSeqSolutionGamma_of_isVoltageBus prob hj
  have hnv_eq : ∀ j : {j : N // prob.IsNonVoltageBus j},
      zeroSeqSolutionGamma prob j.val = solNV j :=
    fun j ↦ zeroSeqSolutionGamma_of_isNonVoltageBus prob j
  have hsol : IsZeroSeqSolution prob (zeroSeqSolutionGamma prob) (zeroSeqSolutionBeta prob) := by
    refine ⟨rfl, hv_eq, ?_⟩
    intro j hj
    have hrow : (submatA22 prob *ᵥ solNV) ⟨j, hj⟩ +
        (prob.device j).zeroSeqAdmittance * solNV ⟨j, hj⟩ =
        (prob.device j).zeroSeqAdmittance * (prob.device j).specGamma -
          (submatA21 prob *ᵥ zeroSeqVoltageSpec prob) ⟨j, hj⟩ := by
      have h := congr_fun hmul ⟨j, hj⟩
      simpa only [submatA22Zero_def, add_mulVec, Pi.add_apply, mulVec_diagonal, zeroSeqRHS_def,
        Pi.sub_apply] using h
    have hsum : (submatA21 prob *ᵥ zeroSeqVoltageSpec prob) ⟨j, hj⟩ +
        (submatA22 prob *ᵥ solNV) ⟨j, hj⟩ = zeroSeqSolutionBeta prob j := by
      simp only [zeroSeqSolutionBeta_def, mulVec, dotProduct, submatA21_apply, submatA22_apply,
        zeroSeqVoltageSpec_apply]
      have h1 : ∑ k : {k : N // prob.IsVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * (prob.device k.val).specGamma =
          ∑ k : {k : N // prob.IsVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * zeroSeqSolutionGamma prob k.val :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hv_eq k.val k.property]
      have h2 : ∑ k : {k : N // prob.IsNonVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * solNV k =
          ∑ k : {k : N // prob.IsNonVoltageBus k},
            perPhaseAdmittanceMatrix prob.network j k.val * zeroSeqSolutionGamma prob k.val :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hnv_eq k]
      rw [h1, h2]
      exact sum_voltage_add_nonVoltage prob
        (fun k ↦ perPhaseAdmittanceMatrix prob.network j k * zeroSeqSolutionGamma prob k)
    rw [hnv_eq ⟨j, hj⟩]
    linear_combination hrow - hsum
  refine ⟨hsol, ?_⟩
  intro γt βt hgb
  have hγ_same : γt = zeroSeqSolutionGamma prob := by
    have hred := isZeroSeqSolution_reduced_eq prob hgb
    have hgnv : (fun j : {j : N // prob.IsNonVoltageBus j} ↦ γt j.val) = solNV := by
      calc
        (fun j : {j : N // prob.IsNonVoltageBus j} ↦ γt j.val)
          = ((submatA22Zero prob)⁻¹ * submatA22Zero prob) *ᵥ
              (fun j : {j : N // prob.IsNonVoltageBus j} ↦ γt j.val) := by
                rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
        _ = (submatA22Zero prob)⁻¹ *ᵥ
              (submatA22Zero prob *ᵥ fun j : {j : N // prob.IsNonVoltageBus j} ↦ γt j.val) := by
                rw [← mulVec_mulVec]
        _ = solNV := by rw [hred]
    ext j
    by_cases hvj : prob.IsVoltageBus j
    · rw [hgb.2.1 j hvj, hv_eq j hvj]
    · have hnvj : prob.IsNonVoltageBus j := by
        rw [BalancedAnalysisProblem.isNonVoltageBus_iff]
        rw [BalancedAnalysisProblem.isVoltageBus_iff] at hvj
        cases hkind : (prob.device j).kind.isVoltage <;> simp_all
      rw [hnv_eq ⟨j, hnvj⟩]
      exact congr_fun hgnv ⟨j, hnvj⟩
  refine ⟨hγ_same, ?_⟩
  rw [hgb.1, hγ_same, zeroSeqSolutionBeta_def]

/-- Under assumptions C1 and C2, `(0, 0)` is a zero-sequence solution (hence the unique one
whenever `IsUnit (submatA22Zero prob)`). -/
theorem zeroSeqSolution_zero_of_C1_C2 {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (hC1 : prob.AssumesC1) (hC2 : prob.AssumesC2) :
    IsZeroSeqSolution prob 0 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · intro j hvj
    cases hd : prob.device j with
    | voltageY lam γ =>
      have h := hC1 j (by simp [hd])
      simpa [hd] using h.symm
    | voltageDelta lam γ β =>
      have h := hC2 j (by simp [hd])
      simpa [hd] using h.symm
    | currentY _ _ | currentDelta _ | impedanceY _ _ | impedanceDelta _ _ =>
      rw [BalancedAnalysisProblem.isVoltageBus_iff, hd] at hvj
      simp at hvj
  · intro j _
    cases hd : prob.device j with
    | impedanceY eps γ =>
      have h := hC1 j (by simp [hd])
      simp [hd] at h
      simp [h]
    | voltageY _ _ | voltageDelta _ _ _ | currentY _ _ | currentDelta _ | impedanceDelta _ _ =>
      simp

end Papers.arxiv_2207_12519
