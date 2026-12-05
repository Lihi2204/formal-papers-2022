module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruigang Wang, Armaghan Zafar, Ian R.
   Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation",
   arXiv:2210.15798 (v1), https://arxiv.org/abs/2210.15798. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15798.ClosedLoopStability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Non-Degenerate Witness for Two-Node Sparse MPC

This module constructs `nonvacuous_mpc_instance`, an explicit joint-hypothesis witness on a
two-node directed network under standard Lean axioms. The witness verifies simultaneous
satisfaction of the rate-bound, spectral-radius (`SatisfiesAssumption1`), stabilizing-set
(`SatisfiesAssumption2`), `\Gamma_M` exponential-cone feasibility, multi-step closed-loop MPC
optimality (`IsClosedLoopMpcRun`), and initial exponential-cone optimality (`IsEcpOptimal`)
conditions of Wang, Zafar, and Manchester (`arXiv:2210.15798`).

## Main declarations
- `nonvacuous_mpc_instance`: joint witness for a two-node directed edge `(0, 1)` where the
  first step uses the full budget `\log (3 / 2)` to transition from `1 / 2` to `1 / 3`, and the
  second step reaches `\underline{\beta} = 1 / 4` and remains there thereafter.
-/

public section

namespace Papers.arxiv_2210_15798

open scoped Matrix

private def witE : Finset (Fin 2 × Fin 2) := {(0, 1)}
private noncomputable def witH : ℝ := 1 / 2
private noncomputable def witAlpha : ℝ := 1 / 2
private noncomputable def witEps : ℝ := 1 / 2
private noncomputable def witGammaBar : ℝ := Real.log (3 / 2)
private noncomputable def witDeltaBar : Fin 2 → ℝ := fun _ ↦ 1
private noncomputable def witDeltaLow : Fin 2 → ℝ := fun _ ↦ 1 / 2
private noncomputable def witDeltaHigh : Fin 2 → ℝ := fun _ ↦ 1 / 2
private noncomputable def edgeRate (b : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if i = 0 ∧ j = 1 then b else 0
private noncomputable def witBetaLow : Fin 2 → Fin 2 → ℝ := edgeRate (1 / 4)
private noncomputable def witBetaHigh : Fin 2 → Fin 2 → ℝ := edgeRate (1 / 2)
private noncomputable def witBetaStar : Fin 2 → Fin 2 → ℝ := edgeRate (1 / 3)
private noncomputable def witC : Fin 2 → ℝ := fun _ ↦ 1
private noncomputable def witW : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
private noncomputable def witX0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 4
private noncomputable def witStepRate (k : ℕ) : ℝ := if k = 0 then 1 / 3 else 1 / 4
private noncomputable def witBetaStep (k : ℕ) : Fin 2 → Fin 2 → ℝ := edgeRate (witStepRate k)

private noncomputable def priVec (b : ℝ) : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then 8 / 5 else 8 / 5 + 16 / 25 * b
private noncomputable def witPStar : Fin 2 → ℝ := priVec (1 / 3)
private noncomputable def witPStep (k : ℕ) : Fin 2 → ℝ := priVec (witStepRate k)

private noncomputable def witXTraj : ℕ → Fin 2 → ℝ
  | 0 => witX0
  | k + 1 => nlStep witE witH (witBetaStep k) witDeltaLow (witXTraj k)

private noncomputable def resCand (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 8 / 5 else if i = 0 ∧ j = 1 then 16 / 25 * b else 0

@[simp] private lemma witH_eq : witH = 1 / 2 := rfl
@[simp] private lemma witAlpha_eq : witAlpha = 1 / 2 := rfl
@[simp] private lemma witEps_eq : witEps = 1 / 2 := rfl
@[simp] private lemma witDeltaBar_apply (i : Fin 2) : witDeltaBar i = 1 := rfl
@[simp] private lemma witDeltaLow_apply (i : Fin 2) : witDeltaLow i = 1 / 2 := rfl
@[simp] private lemma witDeltaHigh_apply (i : Fin 2) : witDeltaHigh i = 1 / 2 := rfl
@[simp] private lemma edgeRate_apply (b : ℝ) (i j : Fin 2) :
    edgeRate b i j = if i = 0 ∧ j = 1 then b else 0 := rfl
@[simp] private lemma witBetaLow_apply (i j : Fin 2) :
    witBetaLow i j = if i = 0 ∧ j = 1 then 1 / 4 else 0 := rfl
@[simp] private lemma witBetaHigh_apply (i j : Fin 2) :
    witBetaHigh i j = if i = 0 ∧ j = 1 then 1 / 2 else 0 := rfl
@[simp] private lemma witBetaStar_apply (i j : Fin 2) :
    witBetaStar i j = if i = 0 ∧ j = 1 then 1 / 3 else 0 := rfl
@[simp] private lemma witC_apply (i : Fin 2) : witC i = 1 := rfl
@[simp] private lemma witW_apply (i j : Fin 2) : witW i j = 1 := rfl
@[simp] private lemma witX0_apply (i : Fin 2) :
    witX0 i = if i = 0 then 1 / 2 else 1 / 4 := rfl
@[simp] private lemma witBetaStep_apply (k : ℕ) (i j : Fin 2) :
    witBetaStep k i j = if i = 0 ∧ j = 1 then witStepRate k else 0 := rfl
@[simp] private lemma priVec_apply (b : ℝ) (j : Fin 2) :
    priVec b j = if j = 0 then 8 / 5 else 8 / 5 + 16 / 25 * b := rfl
@[simp] private lemma witPStar_apply (j : Fin 2) :
    witPStar j = if j = 0 then 8 / 5 else 8 / 5 + 16 / 25 * (1 / 3) := rfl
@[simp] private lemma witPStep_apply (k : ℕ) (j : Fin 2) :
    witPStep k j = if j = 0 then 8 / 5 else 8 / 5 + 16 / 25 * witStepRate k := rfl

private lemma mem_witE_iff (e : Fin 2 × Fin 2) : e ∈ witE ↔ e.1 = 0 ∧ e.2 = 1 := by
  simp [witE, Prod.ext_iff]

private lemma witE_loopless : ∀ e ∈ witE, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨h1, h2⟩ := (mem_witE_iff e).mp he
  rw [h1, h2]
  decide

private lemma sysMatrix_edgeRate_eval (b : ℝ) (i j : Fin 2) :
    sysMatrix witE witH (edgeRate b) witDeltaLow i j =
      if i = j then 3 / 4 else if i = 0 ∧ j = 1 then b / 2 else 0 := by
  classical
  fin_cases i <;> fin_cases j <;> simp [sysMatrix_apply, mem_witE_iff] <;> ring

private lemma one_sub_smul_sysMatrix_mul_resCand (b : ℝ) :
    (1 - witAlpha • sysMatrix witE witH (edgeRate b) witDeltaLow) * resCand b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    sysMatrix_edgeRate_eval, witAlpha_eq]
  fin_cases i <;> fin_cases j <;> simp [resCand]
  · norm_num
  · ring
  · norm_num

private lemma inv_one_sub_smul_sysMatrix_eq (b : ℝ) :
    (1 - witAlpha • sysMatrix witE witH (edgeRate b) witDeltaLow)⁻¹ = resCand b :=
  Matrix.inv_eq_right_inv (one_sub_smul_sysMatrix_mul_resCand b)

private lemma sum_mul_inv_sysMatrix_eq (b : ℝ) (j : Fin 2) :
    (∑ i : Fin 2, witC i * (1 - witAlpha • sysMatrix witE witH (edgeRate b) witDeltaLow)⁻¹ i j) =
      priVec b j := by
  rw [inv_one_sub_smul_sysMatrix_eq b, Fin.sum_univ_two]
  fin_cases j <;> simp [resCand]; ring

private lemma priVec_bellman_eq (b : ℝ) (j : Fin 2) :
    witC j + witAlpha * ∑ i : Fin 2,
      priVec b i * sysMatrix witE witH (edgeRate b) witDeltaLow i j = priVec b j := by
  rw [Fin.sum_univ_two]
  simp only [sysMatrix_edgeRate_eval]
  fin_cases j <;> simp <;> ring

private lemma priVec_pos {b : ℝ} (hb : 0 ≤ b) (j : Fin 2) : 0 < priVec b j := by
  fin_cases j
  · norm_num [priVec]
  · simp [priVec]; linarith

private lemma wit_validRateBounds :
    IsValidRateBounds witE witH witBetaLow witBetaHigh witDeltaLow witDeltaHigh witDeltaBar := by
  refine ⟨by norm_num, fun e he ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_witE_iff e).mp he
    simp only [witBetaLow_apply, witBetaHigh_apply, h1, h2, and_self, ↓reduceIte]
    norm_num
  · rw [mem_witE_iff] at hij
    simp [hij]
  · simp; norm_num
  · fin_cases i <;> simp; norm_num

private lemma edgeRate_admissible {b : ℝ} (hb1 : 1 / 4 ≤ b) (hb2 : b ≤ 1 / 2) :
    IsAdmissibleRate witE witBetaLow witBetaHigh witDeltaLow witDeltaHigh
      (edgeRate b) witDeltaLow := by
  refine ⟨fun e he ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ⟨le_rfl, le_rfl⟩⟩
  · obtain ⟨h1, h2⟩ := (mem_witE_iff e).mp he
    simp only [edgeRate_apply, witBetaLow_apply, witBetaHigh_apply, h1, h2, and_self, ↓reduceIte]
    exact ⟨hb1, hb2⟩
  · rw [mem_witE_iff] at hij
    simp [hij]

private lemma wit_asmp1 : SatisfiesAssumption1 witE witH witBetaHigh witDeltaLow witAlpha := by
  have hM_nn : ∀ i j : Fin 2,
      0 ≤ (witAlpha • sysMatrix witE witH witBetaHigh witDeltaLow) i j := fun i j ↦ by
    change 0 ≤ (witAlpha • sysMatrix witE witH (edgeRate (1 / 2)) witDeltaLow) i j
    simp only [Matrix.smul_apply, smul_eq_mul, sysMatrix_edgeRate_eval]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hU_nn : ∀ i j : Fin 2, 0 ≤ resCand (1 / 2) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [resCand] <;> norm_num
  have hr : (witAlpha • sysMatrix witE witH witBetaHigh witDeltaLow).realSpectralRadius < 1 :=
    Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hM_nn
      (one_sub_smul_sysMatrix_mul_resCand (1 / 2)) hU_nn
  rw [satisfiesAssumption1_iff, ← realSpectralRadius_smul (by norm_num)]
  exact hr

private lemma wit_asmp2 :
    SatisfiesAssumption2 witE witBetaLow witBetaHigh witDeltaLow witDeltaHigh witC := by
  rw [satisfiesAssumption2_iff]
  refine ⟨(witBetaLow, witDeltaHigh), mem_stabilizingSet_iff.mpr
    ⟨isAdmissibleRate_low wit_validRateBounds, fun j ↦ ?_⟩⟩
  fin_cases j <;> simp; norm_num

private lemma resourceCost_edgeRate (b₁ : ℝ) (β₂ : Fin 2 → Fin 2 → ℝ) :
    resourceCost witE witW witDeltaBar (edgeRate b₁) witDeltaLow β₂ witDeltaLow =
      Real.log (b₁ / β₂ 0 1) := by
  classical
  simp only [resourceCost_def, Fin.sum_univ_two, resourceAlloc_apply, mem_witE_iff,
    witW_apply, witDeltaBar_apply, witDeltaLow_apply, edgeRate_apply]
  norm_num

private lemma wit_stepRate_bounds (k : ℕ) : 1 / 4 ≤ witStepRate k ∧ witStepRate k ≤ 1 / 2 := by
  dsimp only [witStepRate]
  split_ifs <;> constructor <;> norm_num

private lemma wit_xTraj_mem_unitCube : ∀ (k : ℕ) (i : Fin 2), witXTraj k i ∈ Set.Icc (0 : ℝ) 1
  | 0, i => by
    fin_cases i <;> simp [witXTraj] <;> norm_num
  | k + 1, i => by
    have hadm := edgeRate_admissible (wit_stepRate_bounds k).1 (wit_stepRate_bounds k).2
    exact nlStep_mem_unitCube witE_loopless wit_validRateBounds hadm
      (fun j ↦ wit_xTraj_mem_unitCube k j) i

private lemma wit_step_feasible (k : ℕ) :
    IsRelaxedOcpFeasible witE witH witW witDeltaBar witBetaLow witDeltaHigh witC witAlpha
      witGammaBar 1 (if k = 0 then witBetaHigh else witBetaStep (k - 1)) witDeltaLow
      (fun _ ↦ witPStep k) (fun _ ↦ witBetaStep k) (fun _ ↦ witDeltaLow) := by
  have hb_step := wit_stepRate_bounds k
  refine ⟨⟨fun _ _ i j hij ↦ ?_, fun ℓ hℓ e he ↦ ?_,
      fun _ _ i ↦ ⟨by split_ifs <;> exact le_rfl, le_rfl⟩, fun ℓ hℓ ↦ ?_⟩,
    ⟨le_rfl, fun _ _ j ↦ (priVec_pos (by linarith [hb_step.1]) j).le,
      fun _ _ j ↦ (priVec_bellman_eq (witStepRate k) j).le, rfl⟩⟩
  · rw [mem_witE_iff] at hij
    simp [hij]
  · obtain ⟨h1, h2⟩ := (mem_witE_iff e).mp he
    have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ
    subst hℓ0
    simp only [↓reduceIte, witBetaStep_apply, witBetaLow_apply, h1, h2, and_self]
    rcases k with _ | _ | k
    · simp only [↓reduceIte, witBetaHigh_apply, and_self, witStepRate]; norm_num
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        witBetaStep_apply, and_self, witStepRate]; norm_num
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        witBetaStep_apply, and_self, witStepRate]; norm_num
  · have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ
    subst hℓ0
    simp only [↓reduceIte, witGammaBar]
    rcases k with _ | _ | k
    · simp only [↓reduceIte]
      change resourceCost witE witW witDeltaBar (edgeRate (1 / 2)) witDeltaLow
        (witBetaStep 0) witDeltaLow ≤ Real.log (3 / 2)
      rw [resourceCost_edgeRate]
      simp [witStepRate]
      norm_num
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      change resourceCost witE witW witDeltaBar (edgeRate (witStepRate 0)) witDeltaLow
        (witBetaStep 1) witDeltaLow ≤ Real.log (3 / 2)
      rw [resourceCost_edgeRate]
      simp only [witBetaStep_apply, witStepRate, ↓reduceIte, one_ne_zero, and_self]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      change resourceCost witE witW witDeltaBar (edgeRate (witStepRate (k + 1))) witDeltaLow
        (witBetaStep (k + 2)) witDeltaLow ≤ Real.log (3 / 2)
      rw [resourceCost_edgeRate]
      simp only [witBetaStep_apply, witStepRate, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, and_self]
      exact Real.log_le_log (by norm_num) (by norm_num)

private lemma wit_step_optimal (k : ℕ) :
    IsRelaxedOcpOptimal witE witH witW witDeltaBar witBetaLow witDeltaHigh witC witAlpha witEps
      witGammaBar 1 (if k = 0 then witBetaHigh else witBetaStep (k - 1)) witDeltaLow
      (witXTraj k) (fun _ ↦ witPStep k) (fun _ ↦ witBetaStep k) (fun _ ↦ witDeltaLow) := by
  refine ⟨wit_step_feasible k, fun p β_plan δ_plan hfeas ↦ ?_⟩
  rcases hfeas with ⟨hocp, hbell⟩
  have hδ0 : δ_plan 0 = witDeltaLow := funext fun i ↦ by
    have h1 := hocp.2.2.1 0 one_pos i
    simp only [↓reduceIte] at h1
    exact le_antisymm h1.2 h1.1
  have hβ01_lb : 1 / 4 ≤ β_plan 0 0 1 := by
    have h1 := (hocp.2.1 0 one_pos (0, 1) ((mem_witE_iff (0, 1)).mpr ⟨rfl, rfl⟩)).2
    simpa using h1
  have hβ_step_le : witBetaStep k 0 1 ≤ β_plan 0 0 1 := by
    by_cases hk : k = 0
    · subst hk
      have hbud := hocp.2.2.2 0 one_pos
      simp only [↓reduceIte, hδ0, witGammaBar] at hbud
      change resourceCost witE witW witDeltaBar (edgeRate (1 / 2)) witDeltaLow
        (β_plan 0) witDeltaLow ≤ Real.log (3 / 2) at hbud
      rw [resourceCost_edgeRate] at hbud
      have hpos_β : 0 < β_plan 0 0 1 := by linarith
      have hdiv_le : (1 / 2) / β_plan 0 0 1 ≤ 3 / 2 :=
        (Real.log_le_log_iff (div_pos (by norm_num) hpos_β) (by norm_num)).mp hbud
      have hmul : (1 / 2 : ℝ) ≤ (3 / 2) * β_plan 0 0 1 := (div_le_iff₀ hpos_β).mp hdiv_le
      simp only [witBetaStep_apply, witStepRate, ↓reduceIte, and_self]
      linarith
    · simp only [witBetaStep_apply, witStepRate, hk, ↓reduceIte, and_self]
      exact hβ01_lb
  have hA_le : EntrywiseLe (sysMatrix witE witH (witBetaStep k) witDeltaLow)
      (sysMatrix witE witH (β_plan 0) (δ_plan 0)) := by
    rw [sysMatrix_le_iff witE_loopless (by norm_num [witH])]
    refine ⟨fun e he ↦ ?_, fun i ↦ by rw [hδ0]⟩
    obtain ⟨h1, h2⟩ := (mem_witE_iff e).mp he
    rw [h1, h2]
    exact hβ_step_le
  have hp1_eq : p 1 = p 0 := hbell.2.2.2
  have hp0_nn : ∀ i : Fin 2, 0 ≤ p 0 i := hbell.2.1 0 (Nat.zero_le 1)
  have hbell_step : ∀ j : Fin 2,
      witC j + witAlpha * ∑ i : Fin 2,
        p 0 i * sysMatrix witE witH (witBetaStep k) witDeltaLow i j ≤ p 0 j := by
    intro j
    have horig := hbell.2.2.1 0 one_pos j
    rw [Nat.zero_add, hp1_eq] at horig
    have hsum_le :
        ∑ i : Fin 2, p 0 i * sysMatrix witE witH (witBetaStep k) witDeltaLow i j ≤
          ∑ i : Fin 2, p 0 i * sysMatrix witE witH (β_plan 0) (δ_plan 0) i j :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hA_le i j) (hp0_nn i)
    linarith [mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ witAlpha)]
  have hp_ge : ∀ j : Fin 2, witPStep k j ≤ p 0 j := fun j ↦ by
    have hadm_step := edgeRate_admissible (wit_stepRate_bounds k).1 (wit_stepRate_bounds k).2
    have hres := resolvent_row_le_of_bellman_le witE_loopless wit_validRateBounds
      (by norm_num : (0 : ℝ) ≤ witAlpha) wit_asmp1 hadm_step hbell_step j
    rwa [sum_mul_inv_sysMatrix_eq] at hres
  simp only [regRiskBound_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hp_ge i) ?_
  have hx_nonneg : 0 ≤ witXTraj k i := (wit_xTraj_mem_unitCube k i).1
  linarith [show (0 : ℝ) ≤ witEps by norm_num]

private lemma wit_gammaM_ecp :
    ∃ U_M : Matrix (Fin 2) (Fin 2) ℝ,
      IsGammaMEcpFeasible witE witDeltaBar witBetaLow witBetaHigh witDeltaLow witDeltaHigh witC
        (1 / 4) U_M := by
  classical
  let U_M : Matrix (Fin 2) (Fin 2) ℝ :=
    resourceAlloc witE witDeltaBar witBetaHigh witDeltaLow witBetaLow witDeltaHigh
  refine ⟨U_M, (gammaMEcp_feasible_expCone_form witE witDeltaBar witBetaLow witBetaHigh witDeltaLow
    witDeltaHigh witC (by norm_num) U_M).mpr ?_⟩
  refine ⟨fun i j ↦ Real.exp (Real.log (witC i * witBetaHigh i j / (witC j * witDeltaBar j)) -
      U_M i j),
    fun j ↦ Real.exp (Real.log ((witDeltaBar j - witDeltaLow j) / witDeltaBar j) - U_M j j),
    fun i j ↦ ⟨resourceAlloc_nonneg (fun e he ↦ wit_validRateBounds.2.1 e he)
      (fun r ↦ ⟨(wit_validRateBounds.2.2.2.1 r).2.1, (wit_validRateBounds.2.2.2.1 r).2.2.1⟩)
      i j, le_rfl⟩,
    fun i j hij hmem ↦ by simp [U_M, resourceAlloc_apply, hij, hmem], fun j ↦ ?_⟩
  refine ⟨fun _ _ ↦ ProperCone.exp_le_iff_expTriple_mem_exponentialCone.mp le_rfl,
    ProperCone.exp_le_iff_expTriple_mem_exponentialCone.mp le_rfl, ?_⟩
  fin_cases j
  · simp only [Fin.sum_univ_two, Fin.isValue, U_M, resourceAlloc_apply, mem_witE_iff, witC_apply,
      witBetaHigh_apply, witDeltaBar_apply, witDeltaLow_apply]
    norm_num [Real.exp_sub, Real.exp_log]
  · simp only [Fin.sum_univ_two, Fin.isValue, U_M, resourceAlloc_apply, mem_witE_iff, witC_apply,
      witBetaHigh_apply, witDeltaBar_apply, witDeltaLow_apply, witBetaLow_apply]
    norm_num [Real.exp_sub, Real.exp_log]

private lemma wit_ecp_optimal :
    ∃ (r_opt : ℝ) (y_opt : ℕ → Fin 2 → ℝ) (U_opt : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      IsEcpOptimal witE witH witW witDeltaBar witBetaLow witDeltaHigh witC witAlpha witEps
        witGammaBar 1 witBetaHigh witDeltaLow witX0 r_opt y_opt U_opt := by
  let y_opt : ℕ → Fin 2 → ℝ := fun _ i ↦ Real.log (witPStar i)
  let U_opt : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ℓ ↦ resourceAlloc witE witDeltaBar (if ℓ = 0 then witBetaHigh else witBetaStar)
      witDeltaLow witBetaStar witDeltaLow
  let r_opt : ℝ := Real.log (regRiskBound witEps (fun _ ↦ witPStar) witX0)
  have hreg_pos : 0 < regRiskBound witEps (fun _ ↦ witPStar) witX0 := by
    simp only [regRiskBound_def]
    refine Finset.sum_pos (fun i _ ↦ mul_pos (priVec_pos (by norm_num) i) ?_)
      Finset.univ_nonempty
    have hx_nonneg : 0 ≤ witX0 i := (wit_xTraj_mem_unitCube 0 i).1
    linarith [show (0 : ℝ) < witEps by norm_num]
  have hecp_feas :
      IsEcpFeasible witE witH witW witDeltaBar witBetaLow witDeltaHigh witC witAlpha witEps
        witGammaBar 1 witBetaHigh witDeltaLow witX0 r_opt y_opt U_opt := by
    have hrel0 := relaxedOcp_to_ecp_feasible witE_loopless wit_validRateBounds
      (fun j ↦ by norm_num) witW (fun _ ↦ by norm_num)
      (by norm_num) (by norm_num) (isAdmissibleRate_high wit_validRateBounds)
      (fun i ↦ (wit_xTraj_mem_unitCube 0 i).1) (wit_step_feasible 0)
      (r := r_opt) (Real.exp_log hreg_pos).ge
    have hx_eq : witXTraj 0 = witX0 := rfl
    have hy_eq : (fun ℓ i ↦ Real.log (witPStep 0 i)) = y_opt := by
      ext ℓ i
      simp [y_opt, witStepRate]
    have hU_eq : (fun ℓ ↦ resourceAlloc witE witDeltaBar
        (if ℓ = 0 then witBetaHigh else witBetaStep 0)
        (if ℓ = 0 then witDeltaLow else witDeltaLow)
        (witBetaStep 0) witDeltaLow) = U_opt := by
      ext ℓ i j
      simp only [U_opt, resourceAlloc_apply]
      split_ifs <;> simp [witStepRate]
    rwa [hx_eq, hy_eq, hU_eq] at hrel0
  obtain ⟨hrel_feas, _⟩ := ecp_to_relaxedOcp_feasible witE_loopless wit_validRateBounds
    (fun j ↦ by norm_num) witW (fun _ ↦ by norm_num)
    (by norm_num) (by norm_num) (isAdmissibleRate_high wit_validRateBounds)
    (fun i ↦ (wit_xTraj_mem_unitCube 0 i).1) hecp_feas
  have hp_exp : (fun ℓ i ↦ Real.exp (y_opt ℓ i)) = fun _ ↦ witPStar := by
    ext ℓ i
    exact Real.exp_log (priVec_pos (by norm_num) i)
  refine ⟨r_opt, y_opt, U_opt, (ecp_optimal_iff_relaxedOcp_optimal (ι := Fin 2)
    witE_loopless wit_validRateBounds (fun j ↦ by norm_num) witW (c := witC)
    (fun _ ↦ by norm_num) (α := witAlpha) (ε := witEps) (Γ_bar := witGammaBar)
    (by norm_num) (by norm_num) (L := 1) (isAdmissibleRate_high wit_validRateBounds)
    (x := witX0) (fun i ↦ (wit_xTraj_mem_unitCube 0 i).1) r_opt y_opt U_opt
    (fun _ _ i j hij hmem ↦ by simp [U_opt, resourceAlloc_apply, hij, hmem])).mpr ?_⟩
  refine ⟨⟨hrel_feas, fun p β_plan δ_plan hf ↦ ?_⟩, ?_⟩
  · rw [hp_exp]
    have hp0_eq : (fun (_ : ℕ) ↦ witPStar) = fun _ ↦ witPStep 0 := by
      ext ℓ i
      simp [witStepRate]
    rw [hp0_eq]
    exact (wit_step_optimal 0).2 p β_plan δ_plan hf
  · rw [hp_exp]
    exact (Real.exp_log hreg_pos).symm

/-- An explicit, unconditional, non-degenerate joint-hypothesis witness on the two-node directed
network `E = {(0, 1)}`, demonstrating joint satisfiability of rate bounds, Assumption 1,
Assumption 2, `\Gamma_M` exponential-cone feasibility, a two-stage closed-loop MPC rollout, and
initial exponential-cone optimality under standard Lean axioms. -/
theorem nonvacuous_mpc_instance :
    let E : Finset (Fin 2 × Fin 2) := {(0, 1)}
    let h : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let Γ_bar : ℝ := Real.log (3 / 2)
    let Δ_bar : Fin 2 → ℝ := fun _ ↦ 1
    let δ_low : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let δ_high : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let β_low : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 / 4 else 0
    let β_high : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 / 2 else 0
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let W : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 4
    E.Nonempty ∧ (∀ e ∈ E, e.1 ≠ e.2) ∧ (∀ j : Fin 2, h * Δ_bar j < 1) ∧
      0 < Γ_bar ∧ VecLt 0 x₀ ∧ (∀ i : Fin 2, x₀ i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar ∧
      SatisfiesAssumption1 E h β_high δ_low α ∧
      SatisfiesAssumption2 E β_low β_high δ_low δ_high c ∧
      Γ_bar < resourceCost E W Δ_bar β_high δ_low β_low δ_high ∧
      (∃ U_M : Matrix (Fin 2) (Fin 2) ℝ,
        IsGammaMEcpFeasible E Δ_bar β_low β_high δ_low δ_high c (1 / 4) U_M) ∧
      (∃ run : ClosedLoopMpcRun (Fin 2),
        IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar 1 β_high δ_low x₀ run ∧
        EntrywiseLt (sysMatrix E h β_low δ_high) (sysMatrix E h (run.β 0 0) (run.δ 0 0)) ∧
        run.β 1 0 = β_low) ∧
      (∃ (r_opt : ℝ) (y_opt : ℕ → Fin 2 → ℝ) (U_opt : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
        IsEcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar 1 β_high δ_low x₀ r_opt y_opt U_opt) := by
  dsimp only
  change witE.Nonempty ∧ (∀ e ∈ witE, e.1 ≠ e.2) ∧ (∀ j : Fin 2, witH * witDeltaBar j < 1) ∧
    0 < witGammaBar ∧ VecLt 0 witX0 ∧ (∀ i : Fin 2, witX0 i ∈ Set.Icc (0 : ℝ) 1) ∧
    IsValidRateBounds witE witH witBetaLow witBetaHigh witDeltaLow witDeltaHigh witDeltaBar ∧
    SatisfiesAssumption1 witE witH witBetaHigh witDeltaLow witAlpha ∧
    SatisfiesAssumption2 witE witBetaLow witBetaHigh witDeltaLow witDeltaHigh witC ∧
    witGammaBar < resourceCost witE witW witDeltaBar witBetaHigh witDeltaLow witBetaLow
      witDeltaHigh ∧
    (∃ U_M : Matrix (Fin 2) (Fin 2) ℝ,
      IsGammaMEcpFeasible witE witDeltaBar witBetaLow witBetaHigh witDeltaLow witDeltaHigh witC
        (1 / 4) U_M) ∧
    (∃ run : ClosedLoopMpcRun (Fin 2),
      IsClosedLoopMpcRun witE witH witW witDeltaBar witBetaLow witDeltaHigh witC witAlpha witEps
        witGammaBar 1 witBetaHigh witDeltaLow witX0 run ∧
      EntrywiseLt (sysMatrix witE witH witBetaLow witDeltaHigh)
        (sysMatrix witE witH (run.β 0 0) (run.δ 0 0)) ∧
      run.β 1 0 = witBetaLow) ∧
    (∃ (r_opt : ℝ) (y_opt : ℕ → Fin 2 → ℝ) (U_opt : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      IsEcpOptimal witE witH witW witDeltaBar witBetaLow witDeltaHigh witC witAlpha witEps
        witGammaBar 1 witBetaHigh witDeltaLow witX0 r_opt y_opt U_opt)
  refine ⟨⟨(0, 1), Finset.mem_singleton_self _⟩, witE_loopless,
    fun j ↦ by norm_num, Real.log_pos (by norm_num),
    ⟨fun i ↦ by fin_cases i <;> simp,
      ⟨0, by simp⟩⟩,
    fun i ↦ by fin_cases i <;> simp <;> norm_num,
    wit_validRateBounds, wit_asmp1, wit_asmp2, ?_, wit_gammaM_ecp, ?_, wit_ecp_optimal⟩
  · change witGammaBar <
      resourceCost witE witW witDeltaBar (edgeRate (1 / 2)) witDeltaLow witBetaLow witDeltaLow
    rw [resourceCost_edgeRate]
    simp only [witGammaBar, witBetaLow_apply, and_self, ↓reduceIte]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · let run : ClosedLoopMpcRun (Fin 2) :=
      { x := witXTraj
        p := fun k _ ↦ witPStep k
        β := fun k _ ↦ witBetaStep k
        δ := fun _ _ ↦ witDeltaLow }
    refine ⟨run, (isClosedLoopMpcRun_iff ..).mpr
        ⟨rfl, fun _ ↦ rfl, fun k ↦ by simpa [run] using wit_step_optimal k⟩, ?_, ?_⟩
    · refine ⟨?_, ⟨0, 1, ?_⟩⟩
      · rw [sysMatrix_le_iff witE_loopless (by norm_num)]
        refine ⟨fun e he ↦ ?_, fun i ↦ le_rfl⟩
        obtain ⟨h1, h2⟩ := (mem_witE_iff e).mp he
        simp [run, witStepRate, h1, h2]
        norm_num
      · change sysMatrix witE witH (edgeRate (1 / 4)) witDeltaLow 0 1 <
          sysMatrix witE witH (edgeRate (witStepRate 0)) witDeltaLow 0 1
        simp only [sysMatrix_edgeRate_eval, witStepRate]
        norm_num
    · ext i j
      simp [run, witStepRate]

end Papers.arxiv_2210_15798
