module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2205_03370.OptimalPowerFlow

import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three-Bus OPF Witness and Rescaled Gaussian Demand Covariance Matrix

This module formalizes the illustrative three-bus power system (`Figure \ref{fig:3bus}`,
`arXiv.tex` lines 393–425) and the rescaled Gaussian net-load covariance matrix construction
$\Sigma$ (`arXiv.tex`, lines 534–540) from Section 3 of Porras, Domínguez, Morales, and Pineda
(`arXiv:2205.03370`).

## Source correspondence

- Illustrative three-bus power system (`Figure \ref{fig:3bus}`, `arXiv.tex`, lines 393–425):
  `threeBusSystem`, `threeBusDispatchP`, `threeBusDispatchBeta`, `threeBusScenarios`,
  `threeBusIndicatorY`, `threeBusSystem_mem_opfDeterministicSet`,
  `threeBusSystem_opfDeterministicSet_nonempty`, `threeBusSystem_isValidBigM`,
  `threeBusSystem_isBigMOPFFeasible`, `threeBusSystem_scenario_three_violated`.
- Rescaled Gaussian demand covariance matrix $\Sigma$ (`arXiv.tex`, lines 534–540):
  `opfCovarianceMatrix`, `opfCovarianceMatrix_def`, `opfCovarianceMatrix_apply`,
  `mul_transpose_diag_pos_iff`, `isSymm_opfCovarianceMatrix`, `opfCovarianceMatrix_diag_eq`,
  `dotProduct_mulVec_opfCovarianceMatrix_nonneg`, `posSemidef_opfCovarianceMatrix`,
  `posDef_opfCovarianceMatrix`, `posDef_opfCovarianceMatrix_iff`.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

open scoped Matrix

/-! ### 1. Illustrative Three-Bus Power System Witness -/

/-- Three-bus, three-line, two-generator power system on a symmetric triangle network with
generators at buses `0` and `1`, electricity demand of `100` at bus `2` (reference bus), and
physical equal-reactance PTDF matrix. -/
noncomputable def threeBusSystem : PowerSystemData (Fin 3) (Fin 3) (Fin 2) where
  lineSrc := ![0, 0, 1]
  lineDst := ![1, 2, 2]
  busOf := ![0, 1]
  demand := ![0, 0, 100]
  pMin := ![10, 10]
  pMax := ![90, 90]
  ptdf := !![(1 / 3 : ℝ), -1 / 3, 0; 2 / 3, 1 / 3, 0; 1 / 3, 2 / 3, 0]
  fMax := ![60, 80, 80]
  c2 := ![1, 2]
  c1 := ![10, 15]
  c0 := ![5, 5]

/-- Symmetric nominal dispatch `p = ![50, 50]` for `threeBusSystem`. -/
def threeBusDispatchP : Fin 2 → ℝ := ![50, 50]

/-- Equal participation factors `β = ![1 / 2, 1 / 2]` for `threeBusSystem`. -/
noncomputable def threeBusDispatchBeta : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Four-scenario forecast error sample for `threeBusSystem`, including three moderate load
fluctuations (`s = 0, 1, 2`) and one extreme spike scenario (`s = 3`). -/
def threeBusScenarios : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 10]
  | 1 => ![0, 0, -10]
  | 2 => ![6, -6, 0]
  | 3 => ![0, 0, -100]

/-- Binary scenario violation indicator `y = ![0, 0, 0, 1]` violating only the extreme scenario
`s = 3` within budget `pBudget = 1` (`ε = 1 / 4`). -/
def threeBusIndicatorY : Fin 4 → ℝ := ![0, 0, 0, 1]

private lemma threeBus_nodalGen_eq (q : Fin 2 → ℝ) :
    threeBusSystem.nodalGen q 0 = q 0 ∧
      threeBusSystem.nodalGen q 1 = q 1 ∧
      threeBusSystem.nodalGen q 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [PowerSystemData.nodalGen_eq_sum_filter, Finset.sum_filter, Fin.sum_univ_two]
     simp [threeBusSystem])

/-- The deterministic OPF dispatch polyhedron of `threeBusSystem` is nonempty, witnessed by
`p = ![50, 50]` and `β = ![1 / 2, 1 / 2]`. -/
theorem threeBusSystem_mem_opfDeterministicSet :
    Sum.elim threeBusDispatchP threeBusDispatchBeta ∈ threeBusSystem.opfDeterministicSet := by
  obtain ⟨hn0, hn1, hn2⟩ := threeBus_nodalGen_eq threeBusDispatchP
  rw [PowerSystemData.mem_opfDeterministicSet_sumElim_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g; fin_cases g <;> norm_num [threeBusDispatchP]
  · intro g; fin_cases g <;> norm_num [threeBusDispatchBeta]
  · rw [Fin.sum_univ_two]; norm_num [threeBusDispatchBeta]
  · rw [Fin.sum_univ_two, Fin.sum_univ_three]; norm_num [threeBusDispatchP, threeBusSystem]
  · intro g; fin_cases g <;> norm_num [threeBusDispatchP, threeBusSystem]
  · intro l; rw [Fin.sum_univ_three, hn0, hn1, hn2]
    fin_cases l <;> norm_num [threeBusDispatchP, threeBusSystem]

theorem threeBusSystem_opfDeterministicSet_nonempty :
    threeBusSystem.opfDeterministicSet.Nonempty :=
  ⟨Sum.elim threeBusDispatchP threeBusDispatchBeta, threeBusSystem_mem_opfDeterministicSet⟩

/-- Uniform constant `M = 200` provides a valid Big-$M$ upper bound over the compact deterministic
polyhedron of `threeBusSystem` across all four scenarios of `threeBusScenarios`. -/
theorem threeBusSystem_isValidBigM :
    (threeBusSystem.toRankOneJCCPProblem 1 threeBusScenarios 1).IsValidBigM
      (combineOPFBigM (fun _ _ ↦ (200 : ℝ)) (fun _ _ ↦ 200)
        (fun _ _ ↦ 200) (fun _ _ ↦ 200)) := by
  rw [RankOneJCCPProblem.isValidBigM_iff]
  intro x hx j s
  have hsplit : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext i; cases i <;> rfl
  rw [PowerSystemData.toRankOneJCCPProblem_X] at hx
  rw [hsplit] at hx ⊢
  set p := x ∘ Sum.inl
  set β := x ∘ Sum.inr
  rcases (threeBusSystem.mem_opfDeterministicSet_sumElim_iff p β).mp hx with
    ⟨_, hβnn, hβsum, _, hplim, _⟩
  have hp0 : 10 ≤ p 0 ∧ p 0 ≤ 90 := by simpa [threeBusSystem] using hplim 0
  have hp1 : 10 ≤ p 1 ∧ p 1 ≤ 90 := by simpa [threeBusSystem] using hplim 1
  have hβ0_nn : 0 ≤ β 0 := hβnn 0
  have hβ1_nn : 0 ≤ β 1 := hβnn 1
  have hβ01 : β 0 + β 1 = 1 := by rwa [Fin.sum_univ_two] at hβsum
  obtain ⟨hnp0, hnp1, hnp2⟩ := threeBus_nodalGen_eq p
  obtain ⟨hnβ0, hnβ1, hnβ2⟩ := threeBus_nodalGen_eq β
  rcases j with (g | g) | (l | l)
  · rw [PowerSystemData.toRankOneJCCPProblem_Ω, PowerSystemData.toRankOneJCCPProblem_aHat,
      PowerSystemData.toRankOneJCCPProblem_b, PowerSystemData.toRankOneJCCPProblem_aZero,
      PowerSystemData.opfRowHat_dotProduct_sumElim_genLB, PowerSystemData.opfRHS_genLB,
      PowerSystemData.opfRowZero_dotProduct_sumElim_genLB, combineOPFBigM_genLB]
    fin_cases g <;> fin_cases s <;>
      simp [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios, threeBusSystem] <;>
      linarith
  · rw [PowerSystemData.toRankOneJCCPProblem_Ω, PowerSystemData.toRankOneJCCPProblem_aHat,
      PowerSystemData.toRankOneJCCPProblem_b, PowerSystemData.toRankOneJCCPProblem_aZero,
      PowerSystemData.opfRowHat_dotProduct_sumElim_genUB, PowerSystemData.opfRHS_genUB,
      PowerSystemData.opfRowZero_dotProduct_sumElim_genUB, combineOPFBigM_genUB]
    fin_cases g <;> fin_cases s <;>
      simp [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios, threeBusSystem] <;>
      linarith
  · rw [PowerSystemData.toRankOneJCCPProblem_Ω, PowerSystemData.toRankOneJCCPProblem_aHat,
      PowerSystemData.toRankOneJCCPProblem_b, PowerSystemData.toRankOneJCCPProblem_aZero,
      PowerSystemData.opfRowHat_dotProduct_sumElim_flowLB, PowerSystemData.opfRHS_flowLB,
      PowerSystemData.opfRowZero_dotProduct_sumElim_flowLB, combineOPFBigM_flowLB]
    simp only [Fin.sum_univ_three, hnp0, hnp1, hnp2, hnβ0, hnβ1, hnβ2]
    fin_cases l <;> fin_cases s <;>
      simp [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios, threeBusSystem] <;>
      linarith
  · rw [PowerSystemData.toRankOneJCCPProblem_Ω, PowerSystemData.toRankOneJCCPProblem_aHat,
      PowerSystemData.toRankOneJCCPProblem_b, PowerSystemData.toRankOneJCCPProblem_aZero,
      PowerSystemData.opfRowHat_dotProduct_sumElim_flowUB, PowerSystemData.opfRHS_flowUB,
      PowerSystemData.opfRowZero_dotProduct_sumElim_flowUB, combineOPFBigM_flowUB]
    simp only [Fin.sum_univ_three, hnp0, hnp1, hnp2, hnβ0, hnβ1, hnβ2]
    fin_cases l <;> fin_cases s <;>
      simp [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios, threeBusSystem] <;>
      linarith

/-- Joint multi-scenario SAA non-vacuity witness on `threeBusSystem`: `(p, β, y)` satisfies
`IsBigMOPFFeasible` with budget `pBudget = violationBudget (1 / 4) 4 = 1`, satisfying scenarios
`0, 1, 2` (`y s = 0`) while actively using `y 3 = 1` on extreme spike scenario `s = 3`. -/
theorem threeBusSystem_isBigMOPFFeasible :
    threeBusSystem.IsBigMOPFFeasible threeBusScenarios 1
      (fun _ _ ↦ 200) (fun _ _ ↦ 200) (fun _ _ ↦ 200) (fun _ _ ↦ 200)
      threeBusDispatchP threeBusDispatchBeta threeBusIndicatorY := by
  rw [PowerSystemData.isBigMOPFFeasible_iff]
  refine ⟨threeBusSystem_mem_opfDeterministicSet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g s; fin_cases g <;> fin_cases s <;>
      norm_num [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios,
        threeBusDispatchP, threeBusDispatchBeta, threeBusIndicatorY, threeBusSystem]
  · intro g s; fin_cases g <;> fin_cases s <;>
      norm_num [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios,
        threeBusDispatchP, threeBusDispatchBeta, threeBusIndicatorY, threeBusSystem]
  · intro l s
    obtain ⟨hn0, hn1, hn2⟩ := threeBus_nodalGen_eq fun g ↦
      threeBusDispatchP g - aggForecastError (threeBusScenarios s) * threeBusDispatchBeta g
    rw [Fin.sum_univ_three, hn0, hn1, hn2]
    fin_cases l <;> fin_cases s <;>
      norm_num [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios,
        threeBusDispatchP, threeBusDispatchBeta, threeBusIndicatorY, threeBusSystem]
  · intro l s
    obtain ⟨hn0, hn1, hn2⟩ := threeBus_nodalGen_eq fun g ↦
      threeBusDispatchP g - aggForecastError (threeBusScenarios s) * threeBusDispatchBeta g
    rw [Fin.sum_univ_three, hn0, hn1, hn2]
    fin_cases l <;> fin_cases s <;>
      norm_num [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios,
        threeBusDispatchP, threeBusDispatchBeta, threeBusIndicatorY, threeBusSystem]
  · simp [Fin.sum_univ_four, threeBusIndicatorY]
  · intro s; fin_cases s <;> simp [threeBusIndicatorY]

/-- Scenario `s = 3` of `threeBusScenarios` genuinely violates the upper generation limit of
unit `0` (`100 > 90`) at `(threeBusDispatchP, threeBusDispatchBeta)`, confirming non-triviality
of the binary recourse indicator `threeBusIndicatorY 3 = 1`. -/
theorem threeBusSystem_scenario_three_violated :
    Sum.elim threeBusDispatchP threeBusDispatchBeta ∉
      (threeBusSystem.toRankOneJCCPProblem 1 threeBusScenarios 1).scenarioSet 3 := by
  intro hmem
  have hrow := (RankOneJCCPProblem.mem_scenarioSet_iff _ 3 _).mp hmem (Sum.inl (Sum.inr 0))
  rw [PowerSystemData.toRankOneJCCPProblem_Ω, PowerSystemData.toRankOneJCCPProblem_aHat,
    PowerSystemData.toRankOneJCCPProblem_b, PowerSystemData.toRankOneJCCPProblem_aZero,
    PowerSystemData.opfRowHat_dotProduct_sumElim_genUB, PowerSystemData.opfRHS_genUB,
    PowerSystemData.opfRowZero_dotProduct_sumElim_genUB] at hrow
  norm_num [aggForecastError_apply, Fin.sum_univ_three, threeBusScenarios,
    threeBusDispatchP, threeBusDispatchBeta, threeBusSystem] at hrow

/-! ### 2. Rescaled Gaussian Demand Covariance Matrix -/

/-- Rescaled Gaussian net-load covariance matrix `Σ` constructed from sample factor matrix
`cHat : Matrix N K ℝ` (`C = cHat * cHatᵀ`), fluctuation scaling parameter `ζ : ℝ`, and predicted
nodal demands `d : N → ℝ`, with entries
`σ_{nn'} = ζ^2 * (C_{nn'} / √(C_{nn} * C_{n'n'})) * d_n * d_{n'}`. -/
noncomputable def opfCovarianceMatrix {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) : Matrix N N ℝ :=
  let C : Matrix N N ℝ := cHat * cHatᵀ
  Matrix.of fun n n' ↦ ζ ^ 2 * (C n n' / Real.sqrt (C n n * C n' n')) * d n * d n'

theorem opfCovarianceMatrix_def {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) :
    opfCovarianceMatrix cHat ζ d = Matrix.of fun n n' ↦
      ζ ^ 2 * ((cHat * cHatᵀ) n n' /
        Real.sqrt ((cHat * cHatᵀ) n n * (cHat * cHatᵀ) n' n')) * d n * d n' := by
  rfl

@[simp, grind =]
theorem opfCovarianceMatrix_apply {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) (n n' : N) :
    opfCovarianceMatrix cHat ζ d n n' =
      ζ ^ 2 * ((cHat * cHatᵀ) n n' /
        Real.sqrt ((cHat * cHatᵀ) n n * (cHat * cHatᵀ) n' n')) * d n * d n' := by
  rfl

private lemma mul_transpose_diag_nonneg {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (n : N) : 0 ≤ (cHat * cHatᵀ) n n := by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (cHat n k)

/-- Strict positivity of diagonal entry `(cHat * cHatᵀ) n n` holds if and only if row `n` of
`cHat` has at least one nonzero entry. -/
theorem mul_transpose_diag_pos_iff {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (n : N) :
    0 < (cHat * cHatᵀ) n n ↔ ∃ k : K, cHat n k ≠ 0 := by
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
  refine ⟨fun hpos ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (cHat n k))
    ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩⟩
  by_contra! hall; simp [hall] at hpos

private lemma opfCovarianceMatrix_entry_eq {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) (n n' : N) :
    opfCovarianceMatrix cHat ζ d n n' =
      (ζ * d n / Real.sqrt ((cHat * cHatᵀ) n n)) * (cHat * cHatᵀ) n n' *
        (ζ * d n' / Real.sqrt ((cHat * cHatᵀ) n' n')) := by
  rw [opfCovarianceMatrix_apply, Real.sqrt_mul (mul_transpose_diag_nonneg cHat n)]
  set rn := Real.sqrt ((cHat * cHatᵀ) n n)
  set rn' := Real.sqrt ((cHat * cHatᵀ) n' n')
  rcases eq_or_ne rn 0 with hn0 | hn0
  · simp [hn0]
  · rcases eq_or_ne rn' 0 with hn'0 | hn'0
    · simp [hn'0]
    · field_simp [hn0, hn'0]

/-- Symmetry `(opfCovarianceMatrix cHat ζ d)ᵀ = opfCovarianceMatrix cHat ζ d`. -/
theorem isSymm_opfCovarianceMatrix {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) :
    (opfCovarianceMatrix cHat ζ d).IsSymm := by
  ext n n'
  rw [Matrix.transpose_apply, opfCovarianceMatrix_entry_eq, opfCovarianceMatrix_entry_eq]
  have hC : (cHat * cHatᵀ) n' n = (cHat * cHatᵀ) n n' := by
    change (cHat * cHatᵀ)ᵀ n n' = _; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hC]; ring

/-- Diagonal variance identity: whenever `(cHat * cHatᵀ) n n > 0`, the `n`-th diagonal entry of
`opfCovarianceMatrix cHat ζ d` equals `(ζ * d n) ^ 2`. -/
theorem opfCovarianceMatrix_diag_eq {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) {n : N} (hpos : 0 < (cHat * cHatᵀ) n n) :
    opfCovarianceMatrix cHat ζ d n n = (ζ * d n) ^ 2 := by
  rw [opfCovarianceMatrix_apply, Real.sqrt_mul_self hpos.le, div_self hpos.ne']; ring

private noncomputable def opfScaledVec {N K : Type*} [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d v : N → ℝ) : N → ℝ :=
  fun n ↦ (ζ * d n / Real.sqrt ((cHat * cHatᵀ) n n)) * v n

private lemma dotProduct_mul_transpose_self {N K : Type*} [Fintype N] [Fintype K]
    (cHat : Matrix N K ℝ) (u : N → ℝ) :
    u ⬝ᵥ ((cHat * cHatᵀ) *ᵥ u) = ∑ k : K, ((cHatᵀ *ᵥ u) k) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose cHat u]
  simp [dotProduct, sq]

private lemma dotProduct_mulVec_opfCovarianceMatrix_eq {N K : Type*} [Fintype N] [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d v : N → ℝ) :
    v ⬝ᵥ (opfCovarianceMatrix cHat ζ d *ᵥ v) =
      ∑ k : K, ((cHatᵀ *ᵥ opfScaledVec cHat ζ d v) k) ^ 2 := by
  rw [← dotProduct_mul_transpose_self cHat (opfScaledVec cHat ζ d v)]
  simp only [dotProduct, Matrix.mulVec, opfScaledVec]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [opfCovarianceMatrix_entry_eq]; ring

/-- Explicit quadratic-form nonnegativity `0 ≤ v ⬝ᵥ (opfCovarianceMatrix cHat ζ d *ᵥ v)`. -/
theorem dotProduct_mulVec_opfCovarianceMatrix_nonneg {N K : Type*} [Fintype N] [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) (v : N → ℝ) :
    0 ≤ v ⬝ᵥ (opfCovarianceMatrix cHat ζ d *ᵥ v) := by
  rw [dotProduct_mulVec_opfCovarianceMatrix_eq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positive semidefiniteness of `opfCovarianceMatrix cHat ζ d`. -/
theorem posSemidef_opfCovarianceMatrix {N K : Type*} [Finite N] [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) :
    (opfCovarianceMatrix cHat ζ d).PosSemidef := by
  let _ := Fintype.ofFinite N
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_opfCovarianceMatrix cHat ζ d))
    fun v ↦ by simpa using dotProduct_mulVec_opfCovarianceMatrix_nonneg cHat ζ d v

/-- Positive definiteness of `opfCovarianceMatrix cHat ζ d` when `cHatᵀ *ᵥ w = 0 → w = 0`
(full row rank of `cHat`), `ζ ≠ 0`, and `∀ n, d n ≠ 0`. -/
theorem posDef_opfCovarianceMatrix {N K : Type*} [Fintype N] [Fintype K]
    (cHat : Matrix N K ℝ) {ζ : ℝ} {d : N → ℝ}
    (hcHat : ∀ w : N → ℝ, cHatᵀ *ᵥ w = 0 → w = 0)
    (hζ : ζ ≠ 0) (hd : ∀ n : N, d n ≠ 0) :
    (opfCovarianceMatrix cHat ζ d).PosDef := by
  classical
  have hdiag_pos : ∀ n : N, 0 < (cHat * cHatᵀ) n n := fun n ↦ by
    rw [mul_transpose_diag_pos_iff]
    by_contra! hzero
    let en : N → ℝ := fun m ↦ if m = n then 1 else 0
    have hmul : cHatᵀ *ᵥ en = 0 := by ext k; simp [Matrix.mulVec, dotProduct, en, hzero k]
    have h10 : (1 : ℝ) = 0 := by simpa [en] using congr_fun (hcHat en hmul) n
    norm_num at h10
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_opfCovarianceMatrix cHat ζ d)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_opfCovarianceMatrix_eq]
  have hu_ne : opfScaledVec cHat ζ d v ≠ 0 := fun hu0 ↦ hv <| funext fun n ↦ by
    have hn : opfScaledVec cHat ζ d v n = 0 := congr_fun hu0 n
    dsimp [opfScaledVec] at hn
    have hscale : ζ * d n / Real.sqrt ((cHat * cHatᵀ) n n) ≠ 0 :=
      div_ne_zero (mul_ne_zero hζ (hd n)) (Real.sqrt_pos.mpr (hdiag_pos n)).ne'
    exact (mul_eq_zero.mp hn).resolve_left hscale
  have hw_ne : cHatᵀ *ᵥ opfScaledVec cHat ζ d v ≠ 0 := fun hw0 ↦ hu_ne (hcHat _ hw0)
  obtain ⟨k₀, hk₀⟩ : ∃ k : K, (cHatᵀ *ᵥ opfScaledVec cHat ζ d v) k ≠ 0 := by
    by_contra! hall; exact hw_ne (funext hall)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩

/-- Sharp characterization of positive definiteness of `opfCovarianceMatrix cHat ζ d` on a
nonempty bus set `N`: `Σ` is positive definite if and only if `C = cHat * cHatᵀ` is positive
definite, `ζ ≠ 0`, and every nodal demand `d n` is nonzero. -/
theorem posDef_opfCovarianceMatrix_iff {N K : Type*} [Finite N] [Nonempty N] [Fintype K]
    (cHat : Matrix N K ℝ) (ζ : ℝ) (d : N → ℝ) :
    (opfCovarianceMatrix cHat ζ d).PosDef ↔
      (cHat * cHatᵀ).PosDef ∧ ζ ≠ 0 ∧ ∀ n : N, d n ≠ 0 := by
  let _ := Fintype.ofFinite N
  constructor
  · intro hSig
    have hdiagSig : ∀ n : N, 0 < opfCovarianceMatrix cHat ζ d n n := fun _ ↦ hSig.diag_pos
    obtain ⟨n₀⟩ := ‹Nonempty N›
    have hζ : ζ ≠ 0 := fun h0 ↦ by have hpos := hdiagSig n₀; simp [h0] at hpos
    have hd : ∀ n : N, d n ≠ 0 := fun n h0 ↦ by have hpos := hdiagSig n; simp [h0] at hpos
    have hdiagC : ∀ n : N, 0 < (cHat * cHatᵀ) n n := fun n ↦
      lt_of_le_of_ne (mul_transpose_diag_nonneg cHat n) fun h0 ↦ by
        have hpos := hdiagSig n; simp [← h0] at hpos
    refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_, hζ, hd⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · let v : N → ℝ := fun n ↦ w n * Real.sqrt ((cHat * cHatᵀ) n n) / (ζ * d n)
      have hscale_v : opfScaledVec cHat ζ d v = w := by
        ext n; dsimp [opfScaledVec, v]
        have hdn : d n ≠ 0 := hd n
        have hsq : Real.sqrt ((cHat * cHatᵀ) n n) ≠ 0 := (Real.sqrt_pos.mpr (hdiagC n)).ne'
        field_simp [hζ, hdn, hsq]
      have hv_ne : v ≠ 0 := fun hv0 ↦ hw (by rw [← hscale_v, hv0]; ext; simp [opfScaledVec])
      have hpos := hSig.dotProduct_mulVec_pos hv_ne
      rw [star_trivial, dotProduct_mulVec_opfCovarianceMatrix_eq, hscale_v,
        ← dotProduct_mul_transpose_self] at hpos
      simpa using hpos
  · rintro ⟨hC, hζ, hd⟩
    refine posDef_opfCovarianceMatrix cHat (fun w hw ↦ ?_) hζ hd
    by_contra hne
    have hpos := hC.dotProduct_mulVec_pos hne
    rw [star_trivial, dotProduct_mul_transpose_self, hw] at hpos
    simp at hpos

end Papers.arxiv_2205_03370
