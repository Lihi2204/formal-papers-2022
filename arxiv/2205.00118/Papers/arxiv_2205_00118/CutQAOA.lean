module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Liu, Ruslan Shaydulin, Ilya Safro,
   "Quantum Approximate Optimization Algorithm with Sparsified Phase Operator",
   arXiv:2205.00118, https://arxiv.org/abs/2205.00118, DOI:
   https://doi.org/10.1109/QCE53715.2022.00032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00118.EnergyAlignment

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cut QAOA, Random Cut QAOA, Symmetry, Dominance, and Witnesses (`arXiv:2205.00118`, §3.5)

This module formalizes Section 3.5 (`alg:cut_qaoa`, `alg:random_cut_qaoa`, `main.tex:241-269`)
together with global `ℤ/2ℤ` bit-flip symmetry, depth monotonicity, and concrete intended-domain
non-vacuity witnesses:

* Exact special-case reductions (`main.tex:242`):
  - `cutQAOAState G x₀ γ γ β = standardQAOAState G γ β` (setting `γ_{p1} = γ_{p2}`).
  - `cutQAOAState G x₀ γ 0 β = sparseQAOAState G x₀ γ β` (setting `γ_{p2} = 0`).
  - `randomCutQAOAState G S γ γ β = standardQAOAState G γ β` (setting `γ_{p1} = γ_{p2}`).
  - `randomCutQAOAState G S 0 γ β = qaoaTrialState (H_{G \ S}) γ β` (setting `γ_{p1} = 0`).
* Optimal performance dominance theorems (`main.tex:242`): Cut QAOA dominates both Standard QAOA
  and Sparse QAOA in optimal expected objective value and optimal approximation ratio; Random Cut
  QAOA dominates both Standard QAOA and Random Sparse QAOA realization-wise and in expectation over
  the Bernoulli edge-selection distribution (`p_e ∈ [0, 1]`).
* Depth monotonicity (`optQAOAExpectation_mono_depth`, `optTwoParamQAOAExpectation_mono_depth`)
  and the `p = 0` random-cut baseline `|E(G)| / 2` (`approxRatio ≥ 1/2`).
* `ℤ/2ℤ` global bit-flip invariance of MaxCut QAOA, Sparse QAOA, and Cut QAOA trial states.
* Unconditional non-degenerate intended-domain joint-hypothesis witnesses on `K₃` (`Fin 3`) and
  `chordedC4` (`Fin 4`).
-/

public section

namespace Papers.arxiv_2205_00118

open Matrix Finset Cslib.Quantum Cslib.BitString

section BitFlipSymmetry

/-- Global bit-flip operator `X^{⊗ n} = ∏_j σ_j^x`. -/
def globalBitFlip (V : Type*) [Fintype V] :
    Matrix (V → Bool) (V → Bool) ℂ :=
  pauliXPow (fun _ ↦ true)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem commute_globalBitFlip_maxCutHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj] :
    Commute (globalBitFlip V) (maxCutHamiltonian G) := by
  rw [Commute, SemiconjBy, globalBitFlip, maxCutHamiltonian_eq_diagonal]
  ext y z
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, pauliXPow_apply]
  by_cases h : z = y + fun _ ↦ true
  · subst h
    have hnot : (y + fun _ : V ↦ true) = fun v ↦ !y v := by
      ext v
      simp only [Pi.add_apply]
      cases y v <;> decide
    simp only [ite_true, one_mul, mul_one, hnot, cutValue_compl]
  · simp only [h, ite_false, zero_mul, mul_zero]

theorem commute_globalBitFlip_mixerHamiltonian :
    Commute (globalBitFlip V) (mixerHamiltonian V) := by
  rw [Commute, SemiconjBy, globalBitFlip, mixerHamiltonian_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ commute_pauliXPow_sigmaX (fun _ : V ↦ true) j

theorem globalBitFlip_fix_plusState :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (globalBitFlip V) (plusState V) = plusState V := by
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, plusState_apply]
  simp_rw [globalBitFlip, pauliXPow_apply, plusState_apply]
  rw [Finset.sum_eq_single (y + fun _ ↦ true) (fun w _ hw ↦ by simp [hw]) (by simp)]
  simp

/-- Every `p`-level QAOA trial state for any graph Hamiltonian `H_{G'}` is invariant under global
bit-flip `X^{⊗ n}` (`ψ(!x) = ψ(x)`). -/
theorem globalBitFlip_fix_qaoaTrialState (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (globalBitFlip V)
        (qaoaTrialState (maxCutHamiltonian G) γ β) =
        qaoaTrialState (maxCutHamiltonian G) γ β
  | 0, γ, β => by
    rw [qaoaTrialState_zero]
    exact globalBitFlip_fix_plusState
  | p + 1, γ, β => by
    rw [qaoaTrialState_succ]
    have hcomm_mix : Commute (globalBitFlip V) (mixerOp V (β (Fin.last p))) := by
      rw [mixerOp_eq_unitaryExp]
      exact commute_unitaryExp_right (commute_globalBitFlip_mixerHamiltonian (V := V)) _
    have hcomm_ph : Commute (globalBitFlip V) (phaseOp (maxCutHamiltonian G) (γ (Fin.last p))) := by
      rw [phaseOp_eq_unitaryExp]
      exact commute_unitaryExp_right (commute_globalBitFlip_maxCutHamiltonian G) _
    have hcomm : Commute (globalBitFlip V)
        (mixerOp V (β (Fin.last p)) * phaseOp (maxCutHamiltonian G) (γ (Fin.last p))) :=
      hcomm_mix.mul_right hcomm_ph
    have hclm : ∀ A B : Matrix (V → Bool) (V → Bool) ℂ, ∀ ψ : EuclideanSpace ℂ (V → Bool),
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B ψ) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) ψ := fun A B ψ ↦ by
      ext y; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    rw [hclm, hcomm.eq, ← hclm, globalBitFlip_fix_qaoaTrialState G]

end BitFlipSymmetry

section CutQAOAReductionsAndDominance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-parameter QAOA at equal angles `γ₁ = γ₂ = γ` reduces to single-parameter QAOA on
`H₁ + H₂`. -/
theorem twoParamQAOAState_diag_angle (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      twoParamQAOAState H₁ H₂ γ γ β = qaoaTrialState (H₁ + H₂) γ β
  | 0, _, _ => by rw [twoParamQAOAState_zero, qaoaTrialState_zero]
  | p + 1, γ, β => by
    rw [twoParamQAOAState_succ, qaoaTrialState_succ, twoParamPhaseOp_diag_angle,
      twoParamQAOAState_diag_angle]

/-- Two-parameter QAOA with `γ₂ = 0` reduces to single-parameter QAOA on `H₁`. -/
theorem twoParamQAOAState_right_zero (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      twoParamQAOAState H₁ H₂ γ 0 β = qaoaTrialState H₁ γ β
  | 0, _, _ => by rw [twoParamQAOAState_zero, qaoaTrialState_zero]
  | p + 1, γ, β => by
    rw [twoParamQAOAState_succ, qaoaTrialState_succ]
    have h0 : (0 : Fin (p + 1) → ℝ) (Fin.last p) = 0 := rfl
    have hinit : Fin.init (0 : Fin (p + 1) → ℝ) = 0 := rfl
    rw [h0, hinit, twoParamPhaseOp_right_zero, twoParamQAOAState_right_zero]

/-- Two-parameter QAOA with `γ₁ = 0` reduces to single-parameter QAOA on `H₂`. -/
theorem twoParamQAOAState_left_zero (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      twoParamQAOAState H₁ H₂ 0 γ β = qaoaTrialState H₂ γ β
  | 0, _, _ => by rw [twoParamQAOAState_zero, qaoaTrialState_zero]
  | p + 1, γ, β => by
    rw [twoParamQAOAState_succ, qaoaTrialState_succ]
    have h0 : (0 : Fin (p + 1) → ℝ) (Fin.last p) = 0 := rfl
    have hinit : Fin.init (0 : Fin (p + 1) → ℝ) = 0 := rfl
    rw [h0, hinit, twoParamPhaseOp_left_zero, twoParamQAOAState_left_zero]

/-- Standard QAOA is the `γ_{p1} = γ_{p2}` special case of Cut QAOA (`main.tex:242`). -/
theorem cutQAOAState_diag_angle (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool)
    {p : ℕ} (γ β : Fin p → ℝ) :
    cutQAOAState G x₀ γ γ β = standardQAOAState G γ β := by
  change twoParamQAOAState (maxCutHamiltonian (cutSubgraph G x₀))
      (maxCutHamiltonian (nonCutSubgraph G x₀)) γ γ β =
    qaoaTrialState (maxCutHamiltonian G) γ β
  rw [twoParamQAOAState_diag_angle, ← maxCutHamiltonian_cut_add_nonCut G x₀]

/-- Algorithm 1 (Sparse QAOA) is the `γ_{p2} = 0` special case of Cut QAOA (`main.tex:160, 242`).
-/
theorem cutQAOAState_right_zero (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool)
    {p : ℕ} (γ β : Fin p → ℝ) :
    cutQAOAState G x₀ γ 0 β = sparseQAOAState G x₀ γ β :=
  twoParamQAOAState_right_zero _ _ γ β

/-- Standard QAOA is the `γ_{p1} = γ_{p2}` special case of Random Cut QAOA (`alg:random_cut_qaoa`,
`main.tex:254-263`). -/
theorem randomCutQAOAState_diag_angle (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) {p : ℕ} (γ β : Fin p → ℝ) :
    randomCutQAOAState G S γ γ β = standardQAOAState G γ β := by
  change twoParamQAOAState (maxCutHamiltonian (keepEdgeFinset G S))
      (maxCutHamiltonian (removeEdgeFinset G S)) γ γ β =
    qaoaTrialState (maxCutHamiltonian G) γ β
  rw [twoParamQAOAState_diag_angle,
    ← maxCutHamiltonian_add_of_disjoint (keepEdgeFinset_sup_removeEdgeFinset G S)
      (disjoint_keepEdgeFinset_removeEdgeFinset G S)]

/-- Algorithm 2 (Random Sparse QAOA) for removed edge subset `S` is the `γ_{p1} = 0` special case
of Random Cut QAOA (`alg:random_sparse_qaoa`, `alg:random_cut_qaoa`, `main.tex:182, 254`). -/
theorem randomCutQAOAState_left_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) {p : ℕ} (γ β : Fin p → ℝ) :
    randomCutQAOAState G S 0 γ β = qaoaTrialState (maxCutHamiltonian (removeEdgeFinset G S)) γ β :=
  twoParamQAOAState_left_zero _ _ γ β

/-- Main theoretical dominance claim of Section 3.5 (`main.tex:242`):
*"The standard QAOA will be a special case of Cut QAOA when `γ_{p1} = γ_{p2}`, therefore, the
performance of Cut QAOA should be at least good as standard QAOA."* -/
theorem optStandardQAOA_le_optCutQAOA (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool)
    (p : ℕ) :
    optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian G) p ≤
      optTwoParamQAOAExpectation (maxCutHamiltonian G)
        (maxCutHamiltonian (cutSubgraph G x₀))
        (maxCutHamiltonian (nonCutSubgraph G x₀)) p := by
  refine optQAOAExpectation_le_of_forall G (maxCutHamiltonian G) p fun γ β ↦ ?_
  have hst : qaoaTrialState (maxCutHamiltonian G) γ β =
      twoParamQAOAState (maxCutHamiltonian (cutSubgraph G x₀))
        (maxCutHamiltonian (nonCutSubgraph G x₀)) γ γ β :=
    (cutQAOAState_diag_angle G x₀ γ β).symm
  rw [hst]
  exact expectation_le_optTwoParamQAOAExpectation G
    (maxCutHamiltonian_isHermitian _) (maxCutHamiltonian_isHermitian _) γ γ β

/-- Approximation-ratio dominance of Cut QAOA over Standard QAOA (`main.tex:72, 242`). -/
theorem optApproxRatio_standard_le_cutQAOA (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (p : ℕ) :
    optQAOAApproxRatio G (maxCutHamiltonian G) p ≤
      optTwoParamQAOAApproxRatio G (maxCutHamiltonian (cutSubgraph G x₀))
        (maxCutHamiltonian (nonCutSubgraph G x₀)) p :=
  optQAOAApproxRatio_le_twoParam_of_expectation_le G (optStandardQAOA_le_optCutQAOA G x₀ p)

/-- Cut QAOA also dominates Algorithm 1 (Sparse QAOA) at every depth `p`. -/
theorem optSparseQAOA_le_optCutQAOA (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool)
    (p : ℕ) :
    optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian (cutSubgraph G x₀)) p ≤
      optTwoParamQAOAExpectation (maxCutHamiltonian G)
        (maxCutHamiltonian (cutSubgraph G x₀))
        (maxCutHamiltonian (nonCutSubgraph G x₀)) p := by
  refine optQAOAExpectation_le_of_forall G (maxCutHamiltonian (cutSubgraph G x₀)) p fun γ β ↦ ?_
  have hst : qaoaTrialState (maxCutHamiltonian (cutSubgraph G x₀)) γ β =
      twoParamQAOAState (maxCutHamiltonian (cutSubgraph G x₀))
        (maxCutHamiltonian (nonCutSubgraph G x₀)) γ 0 β :=
    (cutQAOAState_right_zero G x₀ γ β).symm
  rw [hst]
  exact expectation_le_optTwoParamQAOAExpectation G
    (maxCutHamiltonian_isHermitian _) (maxCutHamiltonian_isHermitian _) γ 0 β

/-- Approximation-ratio dominance of Cut QAOA over Sparse QAOA (`main.tex:72, 160, 242`). -/
theorem optApproxRatio_sparse_le_cutQAOA (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (p : ℕ) :
    optQAOAApproxRatio G (maxCutHamiltonian (cutSubgraph G x₀)) p ≤
      optTwoParamQAOAApproxRatio G (maxCutHamiltonian (cutSubgraph G x₀))
        (maxCutHamiltonian (nonCutSubgraph G x₀)) p :=
  optQAOAApproxRatio_le_twoParam_of_expectation_le G (optSparseQAOA_le_optCutQAOA G x₀ p)

/-- Random Cut QAOA (`alg:random_cut_qaoa`) dominates Standard QAOA for every edge subset `S`. -/
theorem optStandardQAOA_le_optRandomCutQAOA (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (p : ℕ) :
    optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian G) p ≤
      optTwoParamQAOAExpectation (maxCutHamiltonian G)
        (maxCutHamiltonian (keepEdgeFinset G S))
        (maxCutHamiltonian (removeEdgeFinset G S)) p := by
  refine optQAOAExpectation_le_of_forall G (maxCutHamiltonian G) p fun γ β ↦ ?_
  have hst : qaoaTrialState (maxCutHamiltonian G) γ β =
      twoParamQAOAState (maxCutHamiltonian (keepEdgeFinset G S))
        (maxCutHamiltonian (removeEdgeFinset G S)) γ γ β :=
    (randomCutQAOAState_diag_angle G S γ β).symm
  rw [hst]
  exact expectation_le_optTwoParamQAOAExpectation G
    (maxCutHamiltonian_isHermitian _) (maxCutHamiltonian_isHermitian _) γ γ β

/-- Random Cut QAOA (`alg:random_cut_qaoa`) dominates Random Sparse QAOA (`alg:random_sparse_qaoa`)
for every edge subset `S`. -/
theorem optRandomSparseQAOA_le_optRandomCutQAOA (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (p : ℕ) :
    optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian (removeEdgeFinset G S)) p ≤
      optTwoParamQAOAExpectation (maxCutHamiltonian G)
        (maxCutHamiltonian (keepEdgeFinset G S))
        (maxCutHamiltonian (removeEdgeFinset G S)) p := by
  refine optQAOAExpectation_le_of_forall G
    (maxCutHamiltonian (removeEdgeFinset G S)) p fun γ β ↦ ?_
  rw [← randomCutQAOAState_left_zero G S γ β]
  exact expectation_le_optTwoParamQAOAExpectation G
    (maxCutHamiltonian_isHermitian _) (maxCutHamiltonian_isHermitian _) 0 γ β

/-- Expected performance dominance of Random Cut QAOA over Standard QAOA across the Bernoulli
edge-selection distribution (`alg:random_cut_qaoa`, `main.tex:254-263`). -/
theorem expected_optRandomCutQAOA_ge_standard (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) {p_e : ℝ} (hp0 : 0 ≤ p_e) (hp1 : p_e ≤ 1) (p : ℕ) :
    optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian G) p ≤
      ∑ S ∈ (nonCutSubgraph G x₀).edgeFinset.powerset,
        bernoulliSubsetWeight (nonCutSubgraph G x₀).edgeFinset p_e S *
          optTwoParamQAOAExpectation (maxCutHamiltonian G)
            (maxCutHamiltonian (keepEdgeFinset G S))
            (maxCutHamiltonian (removeEdgeFinset G S)) p := by
  set E_nc := (nonCutSubgraph G x₀).edgeFinset
  calc
    optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian G) p
      = (∑ S ∈ E_nc.powerset, bernoulliSubsetWeight E_nc p_e S) *
          optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian G) p := by
        rw [sum_powerset_bernoulliSubsetWeight, one_mul]
    _ = ∑ S ∈ E_nc.powerset, bernoulliSubsetWeight E_nc p_e S *
          optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian G) p := Finset.sum_mul ..
    _ ≤ ∑ S ∈ E_nc.powerset, bernoulliSubsetWeight E_nc p_e S *
          optTwoParamQAOAExpectation (maxCutHamiltonian G)
            (maxCutHamiltonian (keepEdgeFinset G S))
            (maxCutHamiltonian (removeEdgeFinset G S)) p := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (optStandardQAOA_le_optRandomCutQAOA G S p)
          (bernoulliSubsetWeight_nonneg E_nc hp0 hp1 S)

/-- Expected performance dominance of Random Cut QAOA over Random Sparse QAOA across the Bernoulli
edge-selection distribution (`alg:random_sparse_qaoa`, `alg:random_cut_qaoa`). -/
theorem expected_optRandomCutQAOA_ge_randomSparse (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) {p_e : ℝ} (hp0 : 0 ≤ p_e) (hp1 : p_e ≤ 1) (p : ℕ) :
    ∑ S ∈ (nonCutSubgraph G x₀).edgeFinset.powerset,
        bernoulliSubsetWeight (nonCutSubgraph G x₀).edgeFinset p_e S *
          optQAOAExpectation (maxCutHamiltonian G)
            (maxCutHamiltonian (removeEdgeFinset G S)) p ≤
      ∑ S ∈ (nonCutSubgraph G x₀).edgeFinset.powerset,
        bernoulliSubsetWeight (nonCutSubgraph G x₀).edgeFinset p_e S *
          optTwoParamQAOAExpectation (maxCutHamiltonian G)
            (maxCutHamiltonian (keepEdgeFinset G S))
            (maxCutHamiltonian (removeEdgeFinset G S)) p := by
  set E_nc := (nonCutSubgraph G x₀).edgeFinset
  refine Finset.sum_le_sum fun S _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (optRandomSparseQAOA_le_optRandomCutQAOA G S p)
    (bernoulliSubsetWeight_nonneg E_nc hp0 hp1 S)

end CutQAOAReductionsAndDominance

section DepthMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem qaoaTrialState_snoc_zero (H : Matrix (V → Bool) (V → Bool) ℂ) {p : ℕ}
    (γ β : Fin p → ℝ) :
    qaoaTrialState H (Fin.snoc γ 0) (Fin.snoc β 0) = qaoaTrialState H γ β := by
  rw [qaoaTrialState_succ, Fin.snoc_last, Fin.snoc_last, Fin.init_snoc, Fin.init_snoc,
    mixerOp_zero, phaseOp_zero, mul_one, map_one, one_apply_eq_self]

private theorem twoParamQAOAState_snoc_zero (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) {p : ℕ}
    (γ₁ γ₂ β : Fin p → ℝ) :
    twoParamQAOAState H₁ H₂ (Fin.snoc γ₁ 0) (Fin.snoc γ₂ 0) (Fin.snoc β 0) =
      twoParamQAOAState H₁ H₂ γ₁ γ₂ β := by
  rw [twoParamQAOAState_succ, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last, Fin.init_snoc,
    Fin.init_snoc, Fin.init_snoc, mixerOp_zero, twoParamPhaseOp_zero_zero, mul_one, map_one,
    one_apply_eq_self]

/-- Optimal QAOA expected energy is monotonically non-decreasing in circuit depth `p`. -/
theorem optQAOAExpectation_mono_depth (G : SimpleGraph V) [DecidableRel G.Adj]
    {Hphase : Matrix (V → Bool) (V → Bool) ℂ} (hH : Hphase.IsHermitian) (p : ℕ) :
    optQAOAExpectation (maxCutHamiltonian G) Hphase p ≤
      optQAOAExpectation (maxCutHamiltonian G) Hphase (p + 1) := by
  refine optQAOAExpectation_le_of_forall G Hphase p fun γ β ↦ ?_
  rw [← qaoaTrialState_snoc_zero Hphase γ β]
  exact expectation_le_optQAOAExpectation G hH (Fin.snoc γ 0) (Fin.snoc β 0)

/-- Optimal two-parameter QAOA (Cut QAOA / Random Cut QAOA) expected energy is monotonically
non-decreasing in circuit depth `p`. -/
theorem optTwoParamQAOAExpectation_mono_depth (G : SimpleGraph V) [DecidableRel G.Adj]
    {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (p : ℕ) :
    optTwoParamQAOAExpectation (maxCutHamiltonian G) H₁ H₂ p ≤
      optTwoParamQAOAExpectation (maxCutHamiltonian G) H₁ H₂ (p + 1) := by
  refine optTwoParamQAOAExpectation_le_of_forall G H₁ H₂ p fun γ₁ γ₂ β ↦ ?_
  rw [← twoParamQAOAState_snoc_zero H₁ H₂ γ₁ γ₂ β]
  exact expectation_le_optTwoParamQAOAExpectation G h₁ h₂
    (Fin.snoc γ₁ 0) (Fin.snoc γ₂ 0) (Fin.snoc β 0)

/-- Depth-`0` baseline: for any phase Hamiltonian `Hphase` and depth `p`, the optimal QAOA
expected MaxCut value is at least `|E(G)| / 2`. -/
theorem half_card_edges_le_optQAOAExpectation (G : SimpleGraph V) [DecidableRel G.Adj]
    {Hphase : Matrix (V → Bool) (V → Bool) ℂ} (hH : Hphase.IsHermitian) (p : ℕ) :
    (G.edgeFinset.card : ℝ) / 2 ≤ optQAOAExpectation (maxCutHamiltonian G) Hphase p := by
  induction p with
  | zero =>
    rw [← expectation_maxCut_plusState G,
      ← qaoaTrialState_zero Hphase (0 : Fin 0 → ℝ) (0 : Fin 0 → ℝ)]
    exact expectation_le_optQAOAExpectation G hH 0 0
  | succ k ih =>
    exact ih.trans (optQAOAExpectation_mono_depth G hH k)

/-- Every non-empty graph has MaxCut value at least `|E(G)| / 2` and optimal QAOA approximation
ratio at least `1 / 2` at any depth `p`. -/
theorem half_le_optQAOAApproxRatio (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) {Hphase : Matrix (V → Bool) (V → Bool) ℂ}
    (hH : Hphase.IsHermitian) (p : ℕ) : (1 / 2 : ℝ) ≤ optQAOAApproxRatio G Hphase p := by
  have hpos : (0 : ℝ) < (maxCutValue G : ℝ) :=
    Nat.cast_pos.mpr (maxCutValue_pos_of_edgeFinset_nonempty G hne)
  have hle_edges : (maxCutValue G : ℝ) ≤ (G.edgeFinset.card : ℝ) :=
    Nat.cast_le.mpr (maxCutValue_le_card_edgeFinset G)
  rw [optQAOAApproxRatio_eq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
  have hhalf := half_card_edges_le_optQAOAExpectation G hH p
  linarith

end DepthMonotonicity

section IntendedDomainWitnesses

/-- Unconditional non-degenerate intended-domain witness on the complete graph `K₃` (`Fin 3`) with
optimal cut `x₀ = ![false, true, true]` (2 cut edges, 1 non-cut edge) and `p = 1`, jointly
exhibiting: optimal-cut preservation, ground-state alignment, strict CNOT reduction for Sparse
QAOA (`4 < 6`), identical gate resources for Cut QAOA (`6 = 6`), basis-gate membership, and Cut
QAOA dominance over both Standard QAOA and Sparse QAOA. -/
theorem witness_triangle_sparse_and_cut_qaoa :
    let G : SimpleGraph (Fin 3) := ⊤
    let x₀ : Fin 3 → Bool := ![false, true, true]
    let γ : Fin 1 → ℝ := fun _ ↦ 1
    let γ₂ : Fin 1 → ℝ := fun _ ↦ 2
    let β : Fin 1 → ℝ := fun _ ↦ 1
    x₀ ∈ optimalCuts G ∧
      maxCutValue (cutSubgraph G x₀) = 2 ∧
      optimalCuts (cutSubgraph G x₀) ⊆ optimalCuts G ∧
      1 ≤ alignedEnergyLevelsPrefix G (cutSubgraph G x₀) ∧
      cnotCount (maxCutQAOACircuit (cutSubgraph G x₀) γ β) = 4 ∧
      cnotCount (maxCutQAOACircuit G γ β) = 6 ∧
      cnotCount (cutQAOACircuit G x₀ γ γ₂ β) = 6 ∧
      (maxCutQAOACircuit (cutSubgraph G x₀) γ β).IsOver qaoaBasisGateSet ∧
      (cutQAOACircuit G x₀ γ γ₂ β).IsOver qaoaBasisGateSet ∧
      optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian G) 1 ≤
        optTwoParamQAOAExpectation (maxCutHamiltonian G)
          (maxCutHamiltonian (cutSubgraph G x₀)) (maxCutHamiltonian (nonCutSubgraph G x₀)) 1 ∧
      optQAOAExpectation (maxCutHamiltonian G) (maxCutHamiltonian (cutSubgraph G x₀)) 1 ≤
        optTwoParamQAOAExpectation (maxCutHamiltonian G)
          (maxCutHamiltonian (cutSubgraph G x₀)) (maxCutHamiltonian (nonCutSubgraph G x₀)) 1 := by
  intro G x₀ γ γ₂ β
  have hopt : x₀ ∈ optimalCuts G := by decide
  have hcardG : G.edgeFinset.card = 3 := by decide
  have hcardCut : (cutSubgraph G x₀).edgeFinset.card = 2 := by decide
  have hmaxCut : maxCutValue (cutSubgraph G x₀) = 2 := by decide
  have hsub : optimalCuts (cutSubgraph G x₀) ⊆ optimalCuts G :=
    optimalCuts_subset_of_optimal_nonCut_deleted hopt le_rfl (cutSubgraph_le G x₀)
  have hal : 1 ≤ alignedEnergyLevelsPrefix G (cutSubgraph G x₀) :=
    (aligned_of_optimal_nonCut_deleted hopt le_rfl (cutSubgraph_le G x₀)).2
  refine ⟨hopt, hmaxCut, hsub, hal, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cnotCount_maxCutQAOACircuit, hcardCut]
  · rw [cnotCount_maxCutQAOACircuit, hcardG]
  · rw [cnotCount_cutQAOACircuit_eq_standard, cnotCount_maxCutQAOACircuit, hcardG]
  · exact maxCutQAOACircuit_isOver _ _ _
  · exact cutQAOACircuit_isOver _ _ _ _ _
  · exact optStandardQAOA_le_optCutQAOA G x₀ 1
  · exact optSparseQAOA_le_optCutQAOA G x₀ 1

/-- Unconditional non-degenerate intended-domain witness on `chordedC4` (`Fin 4`, 5 edges,
`C_max = 4`) with suboptimal cut `x₀ = ![false, false, true, true]` (`cutValue = 3 < 4`), jointly
exhibiting strict `C_max` loss under Algorithm 1, broken ground-state inclusion, and inevitable
deletion of at least one optimal-cut edge for every optimal cut `y*`. -/
theorem witness_chordedC4_suboptimal_sparse_qaoa :
    let x₀ : Fin 4 → Bool := ![false, false, true, true]
    cutValue chordedC4 x₀ = 3 ∧
      maxCutValue chordedC4 = 4 ∧
      maxCutValue (cutSubgraph chordedC4 x₀) = 3 ∧
      ¬(optimalCuts (cutSubgraph chordedC4 x₀) ⊆ optimalCuts chordedC4) ∧
      ∀ y ∈ optimalCuts chordedC4,
        ∃ e ∈ cutEdges chordedC4 y, e ∉ (cutSubgraph chordedC4 x₀).edgeFinset := by
  intro x₀
  have hcut : cutValue chordedC4 x₀ = 3 := by decide
  have hmax : maxCutValue chordedC4 = 4 := by decide
  have hsub : cutValue chordedC4 x₀ < maxCutValue chordedC4 := by omega
  refine ⟨hcut, hmax, ?_, not_optimalCuts_cutSubgraph_subset_of_suboptimal hsub,
    fun y hy ↦ exists_optimalCut_edge_removed_of_suboptimal hsub hy⟩
  rw [maxCutValue_cutSubgraph, hcut]

end IntendedDomainWitnesses

end Papers.arxiv_2205_00118
