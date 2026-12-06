module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruigang Wang, Armaghan Zafar, Ian R.
   Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation",
   arXiv:2210.15798v1, https://arxiv.org/abs/2210.15798. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15798.ClosedLoopStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples

This module formalizes compiling, non-vacuous finite-network counterexamples documenting three
mathematical discrepancies in the compiled source of Wang, Zafar, and Manchester
(`arXiv:2210.15798v1`) under standard Lean axioms and all standing hypotheses of the paper:

1. **Unit-cube invariance under column-sum bounds (`problem.tex:25`)**: A 3-node directed network
   satisfying `h * δ j ≤ 1` and the column-sum bound `h * ∑ i, β i j < 1` for all `j` can leave
   `[0, 1]^3` in one Euler-forward step (`x(1)_0 = 8 / 5 ∉ [0, 1]`).
2. **Policy-shift inequality for the unregularized risk bound (`theory.tex:89`, `proof.tex:201`)**:
   In `proof.tex:201`, optimality of the relaxed OCP (Eq. (12), minimizing `regRiskBound ε p x`) is
   invoked via policy shifting to claim `p^*(0|k+1) x(k+1) ≤ p^*(1|k) x(k+1)`. A 2-node
   empty-graph `L = 2` instance with globally optimal (`IsRelaxedOcpOptimal`) policies at both
   `k = 0` and `k = 1`, `(β_0 0, δ_0 0) ∈ stabilizingSet`, and positive states `x_0, x_1 > 0`
   satisfies `∑ i, p_0 1 i * x_1 i = 11 / 237 < 2 / 43 = riskBound p_1 x_1`.
3. **Resource threshold, membership in the stabilizing set, and Theorem 9 (`theory.tex:89`,
   `proof.tex:194`)**: In `proof.tex:194`, `k ≥ K = ⌈Γ_M / Γ̄⌉` is argued to imply
   `A^*(0|k) ∈ 𝒜`, and Theorem 9 (`theory.tex:89`) concludes `\bar{R}(x(k+1)) < \bar{R}(x(k))` for
   `k ≥ K` and `x(k) \gneqq 0`. Along a full optimal closed-loop trajectory (`IsClosedLoopMpcRun`)
   on a 3-node single-edge network (`L = 1`) with uniform weights `W = 1` satisfying
   `IsValidRateBounds`, `SatisfiesAssumption1`, and `SatisfiesAssumption2`, one has
   `stabilizationStep = 1` yet at `k = 1` both `(run.β 1 0, run.δ 1 0) ∉ stabilizingSet` and
   `riskBound (run.p 1) (run.x 1) < riskBound (run.p 2) (run.x 2)`.

## Main declarations
- `erratum1_column_sum_leaves_unitCube`: 3-node counterexample where column-sum bounds fail to
  preserve `[0, 1]^3`.
- `regRiskBound_le_iff_riskBound_sub_le`: exact algebraic characterization of one-step decrease
  of `regRiskBound` in terms of `riskBound` and the `ℓ₁` priority weight `∑ i, p 0 i`.
- `erratum2_optimal_policy_shift_fails_unregularized`: 2-node `L = 2` corner-optimum
  counterexample with consecutive `IsRelaxedOcpOptimal` steps `k = 0, 1` refuting
  `p^*(0|k+1) x(k+1) ≤ p^*(1|k) x(k+1)`.
- `erratum3_thm1_riskBound_increases_at_K`: 3-node `L = 1` uniform-weight `IsClosedLoopMpcRun`
  with `stabilizationStep = 1`, `VecLt 0 (run.x 1)`, `(run.β 1 0, run.δ 1 0) ∉ stabilizingSet`,
  and `riskBound (run.p 1) (run.x 1) < riskBound (run.p 2) (run.x 2)`.

## Source correspondence
- `problem.tex` (Section II-A, Euler-forward invariance claim following Eq. (3), line 25).
- `theory.tex` (Section III-B, Theorem 9, line 89).
- `proof.tex` (Section IV, Proof of Theorem 9, lines 194 and 201).

## Formalization Notes
- All three counterexamples hold under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) and satisfy all standing admissibility, spectral-radius (`SatisfiesAssumption1`),
  stabilizability (`SatisfiesAssumption2`), and optimality (`IsRelaxedOcpOptimal` /
  `IsClosedLoopMpcRun`) hypotheses of the paper.
- Sharp repairs for the closed-loop theory appear in `Papers/arxiv_2210_15798/Model.lean` and
  `Papers/arxiv_2210_15798/ClosedLoopStability.lean`.
-/

public section

namespace Papers.arxiv_2210_15798

section Erratum1UnitCube

/-- Three-node directed network (`ι = Fin 3`, edges `(0, 1)` and `(0, 2)`, `h = 1`,
`δ = fun _ ↦ 1 / 10`, `β 0 1 = 4 / 5`, `β 0 2 = 4 / 5`) satisfying `∀ j, h * δ j ≤ 1` and the
column-sum bound `∀ j, h * ∑ i, β i j < 1` (`problem.tex`), with `x0 = (0, 1, 1) ∈ [0, 1]^3`,
whose one-step nonlinear state `nlTraj E h (fun _ ↦ β) (fun _ ↦ δ) x0 1 0 = 8 / 5` exits
`[0, 1]`. -/
theorem erratum1_column_sum_leaves_unitCube :
    ∃ (E : Finset (Fin 3 × Fin 3)) (h : ℝ) (β : Fin 3 → Fin 3 → ℝ) (δ x0 : Fin 3 → ℝ),
      (∀ e ∈ E, e.1 ≠ e.2) ∧
      0 < h ∧
      (∀ i j, 0 ≤ β i j) ∧
      (∀ i j, (i, j) ∉ E → β i j = 0) ∧
      (∀ j, 0 < δ j ∧ h * δ j ≤ 1) ∧
      (∀ j, h * ∑ i : Fin 3, β i j < 1) ∧
      (∀ i, x0 i ∈ Set.Icc (0 : ℝ) 1) ∧
      nlTraj E h (fun _ ↦ β) (fun _ ↦ δ) x0 1 0 = 8 / 5 ∧
      nlTraj E h (fun _ ↦ β) (fun _ ↦ δ) x0 1 0 ∉ Set.Icc (0 : ℝ) 1 := by
  classical
  let E : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2)}
  let β : Fin 3 → Fin 3 → ℝ := fun i j ↦ if (i, j) ∈ E then 4 / 5 else 0
  let δ : Fin 3 → ℝ := fun _ ↦ 1 / 10
  let x0 : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hE : ∀ e ∈ E, e.1 ≠ e.2 := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  have hstep : nlTraj E 1 (fun _ ↦ β) (fun _ ↦ δ) x0 1 0 = 8 / 5 := by
    rw [nlTraj_succ, nlTraj_zero, nlStep_apply hE]
    simp only [Fin.sum_univ_three, β, δ, x0, E, Finset.mem_insert, Finset.mem_singleton]
    norm_num
  refine ⟨E, 1, β, δ, x0, hE, zero_lt_one, ?_, ?_, ?_, ?_, ?_, hstep, ?_⟩
  · intro i j
    simp only [β]
    split_ifs <;> norm_num
  · intro i j hij
    simp [β, hij]
  · intro j
    norm_num [δ]
  · intro j
    fin_cases j <;> simp [β, E] <;> norm_num
  · intro i
    fin_cases i <;> simp [x0]
  · rw [hstep, Set.mem_Icc]
    norm_num

end Erratum1UnitCube

section Erratum2RiskBound

/-- Exact algebraic equivalence characterizing when `regRiskBound` decreases across a one-step
policy update from `p_shift` to `p_next` at state `x_next` (`proof.tex`). -/
theorem regRiskBound_le_iff_riskBound_sub_le {ι : Type*} [Fintype ι] (ε : ℝ)
    (p_next p_shift : ℕ → ι → ℝ) (x_next : ι → ℝ) :
    regRiskBound ε p_next x_next ≤ regRiskBound ε p_shift x_next ↔
      riskBound p_next x_next - riskBound p_shift x_next ≤
        ε * (∑ i : ι, p_shift 0 i - ∑ i : ι, p_next 0 i) := by
  simp only [regRiskBound_eq_riskBound_add]
  constructor <;> intro h <;> linarith

private noncomputable def e2W : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
private noncomputable def e2ΔBar : Fin 2 → ℝ := fun _ ↦ 1
private noncomputable def e2c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 20
private noncomputable def e2βZero : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
private noncomputable def e2δLow : Fin 2 → ℝ := fun _ ↦ 19 / 20
private noncomputable def e2δHigh : Fin 2 → ℝ := fun _ ↦ 99 / 100

private noncomputable def e2δ0 : ℕ → Fin 2 → ℝ
  | 0 => fun i ↦ if i = 0 then 21 / 22 else 19 / 20
  | _ + 1 => fun i ↦ if i = 0 then 116 / 121 else 19 / 20

private noncomputable def e2p0 : ℕ → Fin 2 → ℝ
  | 0 => fun i ↦ if i = 0 then 485 / 474 else 800 / 39
  | _ + 1 => fun i ↦ if i = 0 then 242 / 237 else 800 / 39

private noncomputable def e2δ1 : ℕ → Fin 2 → ℝ
  | 0 => fun _ ↦ 21 / 22
  | _ + 1 => fun i ↦ if i = 0 then 21 / 22 else 116 / 121

private noncomputable def e2p1 : ℕ → Fin 2 → ℝ
  | 0 => fun i ↦ if i = 0 then 44 / 43 else 4850 / 237
  | _ + 1 => fun i ↦ if i = 0 then 44 / 43 else 4840 / 237

private lemma e2_f_diff_eq (c r0 r1 s0 s1 : ℝ) (hr : 1 - (1 / 2 : ℝ) * r1 ≠ 0)
    (hs : 1 - (1 / 2 : ℝ) * s1 ≠ 0) :
    (c + (1 / 2) * c * r0 / (1 - (1 / 2) * r1)) -
        (c + (1 / 2) * c * s0 / (1 - (1 / 2) * s1)) =
      (1 / 2) * c * (r0 - s0) / (1 - (1 / 2) * r1) +
        (1 / 4) * c * s0 * (r1 - s1) / ((1 - (1 / 2) * r1) * (1 - (1 / 2) * s1)) := by
  have hr2 : 2 - r1 ≠ 0 := fun h ↦ hr (by linarith)
  have hs2 : 2 - s1 ≠ 0 := fun h ↦ hs (by linarith)
  field_simp
  ring

private lemma e2_feasible_bounds {β_prev : Fin 2 → Fin 2 → ℝ} {δ_prev : Fin 2 → ℝ}
    (hprev_low : ∀ i, 19 / 20 ≤ δ_prev i) (hprev_high : ∀ i, δ_prev i ≤ 99 / 100)
    {p : ℕ → Fin 2 → ℝ} {β_plan : ℕ → Fin 2 → Fin 2 → ℝ} {δ_plan : ℕ → Fin 2 → ℝ}
    (hfeas : IsRelaxedOcpFeasible ∅ 1 e2W e2ΔBar e2βZero e2δHigh e2c (1 / 2) (Real.log (11 / 10))
      2 β_prev δ_prev p β_plan δ_plan) :
    let a := fun i : Fin 2 ↦ 1 - δ_prev i
    let r0 := fun i : Fin 2 ↦ 1 - δ_plan 0 i
    let r1 := fun i : Fin 2 ↦ 1 - δ_plan 1 i
    (∀ i, 1 / 100 ≤ r1 i ∧ r1 i ≤ r0 i ∧ r0 i ≤ a i) ∧
    10 * (a 0 * a 1) ≤ 11 * (r0 0 * r0 1) ∧
    100 * (a 0 * a 1) ≤ 121 * (r1 0 * r1 1) ∧
    ∀ i, e2c i + (1 / 2) * e2c i * r0 i / (1 - (1 / 2) * r1 i) ≤ p 0 i := by
  rcases hfeas with ⟨⟨_, _, hδ, hbud⟩, _, _, hbell, hpL⟩
  dsimp only
  have hδ0 : ∀ i : Fin 2, δ_prev i ≤ δ_plan 0 i ∧ δ_plan 0 i ≤ 99 / 100 := by
    simpa [e2δHigh] using hδ 0 (by omega)
  have hδ1 : ∀ i : Fin 2, δ_plan 0 i ≤ δ_plan 1 i ∧ δ_plan 1 i ≤ 99 / 100 := by
    simpa [e2δHigh] using hδ 1 (by omega)
  have hr : ∀ i : Fin 2, 1 / 100 ≤ 1 - δ_plan 1 i ∧ 1 - δ_plan 1 i ≤ 1 - δ_plan 0 i ∧
      1 - δ_plan 0 i ≤ 1 - δ_prev i := fun i ↦ by
    have hi0 := hδ0 i
    have hi1 := hδ1 i
    exact ⟨by linarith, by linarith, by linarith⟩
  have ha_pos : ∀ i : Fin 2, 0 < 1 - δ_prev i := fun i ↦ by linarith [hprev_high i]
  have hr0_pos : ∀ i : Fin 2, 0 < 1 - δ_plan 0 i := fun i ↦ by linarith [(hr i).1, (hr i).2.1]
  have hr1_pos : ∀ i : Fin 2, 0 < 1 - δ_plan 1 i := fun i ↦ by linarith [(hr i).1]
  have hbud0 : resourceCost ∅ e2W e2ΔBar β_prev δ_prev (β_plan 0) (δ_plan 0) ≤
      Real.log (11 / 10) := by
    simpa using hbud 0 (by omega)
  have hbud1 : resourceCost ∅ e2W e2ΔBar (β_plan 0) (δ_plan 0) (β_plan 1) (δ_plan 1) ≤
      Real.log (11 / 10) := by
    simpa using hbud 1 (by omega)
  have hrc0 : resourceCost ∅ e2W e2ΔBar β_prev δ_prev (β_plan 0) (δ_plan 0) =
      Real.log ((1 - δ_prev 0) / (1 - δ_plan 0 0)) +
        Real.log ((1 - δ_prev 1) / (1 - δ_plan 0 1)) := by
    simp only [resourceCost_def, Fin.sum_univ_two, resourceAlloc_apply, e2W, e2ΔBar,
      Finset.notMem_empty]
    norm_num
  have hrc1 : resourceCost ∅ e2W e2ΔBar β_prev δ_prev (β_plan 1) (δ_plan 1) =
      Real.log ((1 - δ_prev 0) / (1 - δ_plan 1 0)) +
        Real.log ((1 - δ_prev 1) / (1 - δ_plan 1 1)) := by
    simp only [resourceCost_def, Fin.sum_univ_two, resourceAlloc_apply, e2W, e2ΔBar,
      Finset.notMem_empty]
    norm_num
  have hprod0 : 10 * ((1 - δ_prev 0) * (1 - δ_prev 1)) ≤
      11 * ((1 - δ_plan 0 0) * (1 - δ_plan 0 1)) := by
    rw [hrc0, ← Real.log_mul (div_pos (ha_pos 0) (hr0_pos 0)).ne'
      (div_pos (ha_pos 1) (hr0_pos 1)).ne'] at hbud0
    have hlog := (Real.log_le_log_iff
      (mul_pos (div_pos (ha_pos 0) (hr0_pos 0)) (div_pos (ha_pos 1) (hr0_pos 1)))
      (by norm_num)).mp hbud0
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos (hr0_pos 0) (hr0_pos 1))] at hlog
    linarith
  have hprod1 : 100 * ((1 - δ_prev 0) * (1 - δ_prev 1)) ≤
      121 * ((1 - δ_plan 1 0) * (1 - δ_plan 1 1)) := by
    have htele := resourceCost_add ∅ e2W (Δ_bar := e2ΔBar)
      (β₀ := β_prev) (β₁ := β_plan 0) (β₂ := β_plan 1)
      (δ₀ := δ_prev) (δ₁ := δ_plan 0) (δ₂ := δ_plan 1)
      (fun _ he ↦ absurd he (Finset.notMem_empty _))
      (fun _ he ↦ absurd he (Finset.notMem_empty _))
      (fun _ he ↦ absurd he (Finset.notMem_empty _))
      (fun i ↦ by dsimp only [e2ΔBar]; linarith [hprev_high i])
      (fun i ↦ by dsimp only [e2ΔBar]; linarith [(hδ0 i).2])
      (fun i ↦ by dsimp only [e2ΔBar]; linarith [(hδ1 i).2])
    have hle2 : resourceCost ∅ e2W e2ΔBar β_prev δ_prev (β_plan 1) (δ_plan 1) ≤
        Real.log (11 / 10) + Real.log (11 / 10) := by linarith
    rw [hrc1, ← Real.log_mul (div_pos (ha_pos 0) (hr1_pos 0)).ne'
      (div_pos (ha_pos 1) (hr1_pos 1)).ne',
      ← Real.log_mul (by norm_num) (by norm_num)] at hle2
    have hlog := (Real.log_le_log_iff
      (mul_pos (div_pos (ha_pos 0) (hr1_pos 0)) (div_pos (ha_pos 1) (hr1_pos 1)))
      (by norm_num)).mp hle2
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos (hr1_pos 0) (hr1_pos 1))] at hlog
    linarith
  have hp_lb : ∀ i : Fin 2,
      e2c i + (1 / 2) * e2c i * (1 - δ_plan 0 i) / (1 - (1 / 2) * (1 - δ_plan 1 i)) ≤
        p 0 i := by
    intro i
    have hb0 := hbell 0 (by omega) i
    have hb1 := hbell 1 (by omega) i
    rw [show (1 + 1 : ℕ) = 2 by rfl, hpL] at hb1
    simp only [Nat.zero_add] at hb0 hb1
    have hsys0 : (∑ m : Fin 2, p 1 m * sysMatrix ∅ 1 (β_plan 0) (δ_plan 0) m i) =
        p 1 i * (1 - δ_plan 0 i) := by
      fin_cases i <;> simp [sysMatrix_apply]
    have hsys1 : (∑ m : Fin 2, p 1 m * sysMatrix ∅ 1 (β_plan 1) (δ_plan 1) m i) =
        p 1 i * (1 - δ_plan 1 i) := by
      fin_cases i <;> simp [sysMatrix_apply]
    rw [hsys0] at hb0
    rw [hsys1] at hb1
    have hd_pos : 0 < 1 - (1 / 2 : ℝ) * (1 - δ_plan 1 i) := by
      have hhi := (hr i).2.1.trans ((hr i).2.2)
      linarith [hprev_low i]
    have hp1_lb : e2c i / (1 - (1 / 2) * (1 - δ_plan 1 i)) ≤ p 1 i := by
      rw [div_le_iff₀ hd_pos]
      linarith
    have hr0_nn : 0 ≤ (1 / 2 : ℝ) * (1 - δ_plan 0 i) := mul_nonneg (by norm_num) (hr0_pos i).le
    have hmul := mul_le_mul_of_nonneg_left hp1_lb hr0_nn
    have hmul_eq : (1 / 2 : ℝ) * (1 - δ_plan 0 i) * (e2c i / (1 - (1 / 2) * (1 - δ_plan 1 i))) =
        (1 / 2) * e2c i * (1 - δ_plan 0 i) / (1 - (1 / 2) * (1 - δ_plan 1 i)) := by ring
    linarith
  exact ⟨hr, hprod0, hprod1, hp_lb⟩

private lemma e2_step0_optimal :
    IsRelaxedOcpOptimal ∅ 1 e2W e2ΔBar e2βZero e2δHigh e2c (1 / 2) (1 / 100)
      (Real.log (11 / 10)) 2 e2βZero e2δLow (fun i ↦ if i = 0 then 1 else 0) e2p0
      (fun _ ↦ e2βZero) e2δ0 := by
  have hlog_pos : 0 ≤ Real.log (11 / 10) := Real.log_nonneg (by norm_num)
  have hfeas0 : IsRelaxedOcpFeasible ∅ 1 e2W e2ΔBar e2βZero e2δHigh e2c (1 / 2)
      (Real.log (11 / 10)) 2 e2βZero e2δLow e2p0 (fun _ ↦ e2βZero) e2δ0 := by
    refine ⟨⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ he ↦ absurd he (Finset.notMem_empty _),
      fun ℓ hℓ i ↦ ?_, fun ℓ hℓ ↦ ?_⟩, ⟨by omega, fun ℓ hℓ i ↦ ?_, fun ℓ hℓ j ↦ ?_, ?_⟩⟩
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> fin_cases i <;>
        norm_num [e2δ0, e2δLow, e2δHigh]
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
      · simp only [↓reduceIte, resourceCost_def, Fin.sum_univ_two, resourceAlloc_apply,
          e2W, e2ΔBar, e2δLow, e2δ0, Finset.notMem_empty]
        norm_num
      · simp only [one_ne_zero, ↓reduceIte, resourceCost_def, Fin.sum_univ_two,
          resourceAlloc_apply, e2W, e2ΔBar, e2δ0, Finset.notMem_empty]
        norm_num
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl <;> fin_cases i <;>
        norm_num [e2p0]
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> fin_cases j
      · simp only [Fin.sum_univ_two, sysMatrix_apply, Finset.notMem_empty, Fin.isValue,
          one_ne_zero, ↓reduceIte, e2c, e2p0, e2δ0]
        norm_num
      · simp only [Fin.sum_univ_two, sysMatrix_apply, Finset.notMem_empty, Fin.isValue,
          one_ne_zero, ↓reduceIte, e2c, e2p0, e2δ0]
        norm_num
      · simp only [Fin.sum_univ_two, sysMatrix_apply, Finset.notMem_empty, Fin.isValue,
          one_ne_zero, ↓reduceIte, e2c, e2p0, e2δ0]
        norm_num
      · simp only [Fin.sum_univ_two, sysMatrix_apply, Finset.notMem_empty, Fin.isValue,
          one_ne_zero, ↓reduceIte, e2c, e2p0, e2δ0]
        norm_num
    · ext i
      fin_cases i <;> simp [e2p0]
  refine ⟨hfeas0, fun p β_plan δ_plan hf ↦ ?_⟩
  obtain ⟨hr, hprod0, hprod1, hp_lb⟩ := e2_feasible_bounds
    (fun i ↦ by norm_num [e2δLow]) (fun i ↦ by norm_num [e2δLow]) hf
  dsimp only at hr hprod0 hprod1 hp_lb
  have ha0 : 1 - e2δLow 0 = 1 / 20 := by norm_num [e2δLow]
  have ha1 : 1 - e2δLow 1 = 1 / 20 := by norm_num [e2δLow]
  rw [ha0, ha1] at hprod0 hprod1
  let r0 : Fin 2 → ℝ := fun i ↦ 1 - δ_plan 0 i
  let r1 : Fin 2 → ℝ := fun i ↦ 1 - δ_plan 1 i
  have hr0_0_ub : r0 0 ≤ 1 / 20 := (hr 0).2.2.trans_eq ha0
  have hr0_1_ub : r0 1 ≤ 1 / 20 := (hr 1).2.2.trans_eq ha1
  have hr1_1_ub : r1 1 ≤ 1 / 20 := (hr 1).2.1.trans hr0_1_ub
  have hr0_0_lb : 1 / 22 ≤ r0 0 := by
    have hmul : 11 * (r0 0 * r0 1) ≤ 11 * (r0 0 * (1 / 20)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hr0_1_ub (by linarith only [(hr 0).1, (hr 0).2.1]))
        (by norm_num)
    linarith only [hprod0, hmul]
  have hr1_0_lb : 5 / 121 ≤ r1 0 := by
    have hmul : 121 * (r1 0 * r1 1) ≤ 121 * (r1 0 * (1 / 20)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1_1_ub (by linarith only [(hr 0).1]))
        (by norm_num)
    linarith only [hprod1, hmul]
  have hlin0 : (10 / 11 : ℝ) * (1 / 20 - r0 1) ≤ r0 0 - 1 / 22 := by
    have hmul : (r0 0 - 1 / 22) * r0 1 ≤ (r0 0 - 1 / 22) * (1 / 20) :=
      mul_le_mul_of_nonneg_left hr0_1_ub (by linarith only [hr0_0_lb])
    have hexp : (r0 0 - 1 / 22) * r0 1 = r0 0 * r0 1 - (1 / 22) * r0 1 := by ring
    linarith only [hprod0, hmul, hexp]
  have hlin1 : (100 / 121 : ℝ) * (1 / 20 - r1 1) ≤ r1 0 - 5 / 121 := by
    have hmul : (r1 0 - 5 / 121) * r1 1 ≤ (r1 0 - 5 / 121) * (1 / 20) :=
      mul_le_mul_of_nonneg_left hr1_1_ub (by linarith only [hr1_0_lb])
    have hexp : (r1 0 - 5 / 121) * r1 1 = r1 0 * r1 1 - (5 / 121) * r1 1 := by ring
    linarith only [hprod1, hmul, hexp]
  have hd0_pos : 0 < 1 - (1 / 2 : ℝ) * r1 0 := by
    have : r1 0 ≤ 1 / 20 := (hr 0).2.1.trans hr0_0_ub
    linarith only [this]
  have hd0_le_one : 1 - (1 / 2 : ℝ) * r1 0 ≤ 1 := by linarith only [(hr 0).1]
  have hd1_ge : 39 / 40 ≤ 1 - (1 / 2 : ℝ) * r1 1 := by linarith only [hr1_1_ub]
  have hf0_eq : e2c 0 + (1 / 2) * e2c 0 * (1 / 22) / (1 - (1 / 2) * (5 / 121)) = e2p0 0 0 := by
    norm_num [e2c, e2p0]
  have hf1_eq : e2c 1 + (1 / 2) * e2c 1 * (1 / 20) / (1 - (1 / 2) * (1 / 20)) = e2p0 0 1 := by
    norm_num [e2c, e2p0]
  have hdiff0 := e2_f_diff_eq (e2c 0) (r0 0) (r1 0) (1 / 22) (5 / 121) hd0_pos.ne' (by norm_num)
  have hdiff1 := e2_f_diff_eq (e2c 1) (1 / 20) (1 / 20) (r0 1) (r1 1) (by norm_num)
    (by linarith only [hd1_ge])
  have hterm0_a : (1 / 2 : ℝ) * (r0 0 - 1 / 22) ≤
      (1 / 2) * e2c 0 * (r0 0 - 1 / 22) / (1 - (1 / 2) * r1 0) := by
    rw [le_div_iff₀ hd0_pos]
    simp only [e2c, ↓reduceIte, mul_one]
    have hmul : (1 / 2 : ℝ) * (r0 0 - 1 / 22) * (1 - (1 / 2) * r1 0) ≤
        (1 / 2) * (r0 0 - 1 / 22) * 1 :=
      mul_le_mul_of_nonneg_left hd0_le_one (by linarith only [hr0_0_lb])
    linarith only [hmul]
  have hterm0_b : (1 / 4 : ℝ) * (1 / 22) * (r1 0 - 5 / 121) / (237 / 242) ≤
      (1 / 4) * e2c 0 * (1 / 22) * (r1 0 - 5 / 121) /
        ((1 - (1 / 2) * r1 0) * (1 - (1 / 2) * (5 / 121))) := by
    rw [div_le_div_iff₀ (by norm_num) (mul_pos hd0_pos (by norm_num))]
    simp only [e2c, ↓reduceIte, mul_one]
    have hnum_nn : 0 ≤ (1 / 4 : ℝ) * (1 / 22) * (r1 0 - 5 / 121) := by linarith only [hr1_0_lb]
    have hfac : (1 - (1 / 2 : ℝ) * r1 0) * (1 - (1 / 2) * (5 / 121)) ≤ 237 / 242 := by
      rw [show (1 - (1 / 2 : ℝ) * (5 / 121)) = 237 / 242 by norm_num]
      exact mul_le_of_le_one_left (by norm_num) hd0_le_one
    exact mul_le_mul_of_nonneg_left hfac hnum_nn
  have hterm1_a : (1 / 2 : ℝ) * e2c 1 * (1 / 20 - r0 1) / (1 - (1 / 2) * (1 / 20)) ≤
      10 * (1 / 20 - r0 1) / (39 / 40) :=
    le_of_eq (by simp only [e2c, Fin.isValue, one_ne_zero, ↓reduceIte]; ring)
  have hterm1_b : (1 / 4 : ℝ) * e2c 1 * r0 1 * (1 / 20 - r1 1) /
        ((1 - (1 / 2) * (1 / 20)) * (1 - (1 / 2) * r1 1)) ≤
      (1 / 4 : ℝ) * (1 / 20 - r1 1) / ((39 / 40) * (39 / 40)) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (by linarith only [hd1_ge])) (by norm_num)]
    simp only [e2c, Fin.isValue, one_ne_zero, ↓reduceIte]
    have hnum_le : (1 / 4 : ℝ) * 20 * r0 1 * (1 / 20 - r1 1) ≤ (1 / 4) * (1 / 20 - r1 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hr0_1_ub]) (by linarith only [hr1_1_ub])
    have hden_ge : (39 / 40 : ℝ) * (39 / 40) ≤ (1 - (1 / 2) * (1 / 20)) * (1 - (1 / 2) * r1 1) := by
      rw [show (1 - (1 / 2 : ℝ) * (1 / 20)) = 39 / 40 by norm_num]
      exact mul_le_mul_of_nonneg_left hd1_ge (by norm_num)
    exact mul_le_mul hnum_le hden_ge (by norm_num) (by linarith only [hr1_1_ub])
  have h0_lb : (5 / 11 : ℝ) * (1 / 20 - r0 1) + (25 / 2607) * (1 / 20 - r1 1) ≤
      p 0 0 - e2p0 0 0 := by
    have hp0_0 : e2c 0 + (1 / 2) * e2c 0 * r0 0 / (1 - (1 / 2) * r1 0) ≤ p 0 0 := hp_lb 0
    have ha := mul_le_mul_of_nonneg_left hlin0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hb := mul_le_mul_of_nonneg_left hlin1 (by norm_num : (0 : ℝ) ≤ 11 / 948)
    have h0a : (1 / 2 : ℝ) * ((10 / 11) * (1 / 20 - r0 1)) = (5 / 11) * (1 / 20 - r0 1) := by ring
    have h0b : (1 / 4 : ℝ) * (1 / 22) * (r1 0 - 5 / 121) / (237 / 242) =
        (11 / 948) * (r1 0 - 5 / 121) := by ring
    have h0b' : (11 / 948 : ℝ) * ((100 / 121) * (1 / 20 - r1 1)) =
        (25 / 2607) * (1 / 20 - r1 1) := by ring
    linarith only [hp0_0, hf0_eq, hdiff0, hterm0_a, hterm0_b, ha, hb, h0a, h0b, h0b']
  have h1_ub : e2p0 0 1 - p 0 1 ≤
      (400 / 39 : ℝ) * (1 / 20 - r0 1) + (400 / 1521) * (1 / 20 - r1 1) := by
    have hp0_1 : e2c 1 + (1 / 2) * e2c 1 * r0 1 / (1 - (1 / 2) * r1 1) ≤ p 0 1 := hp_lb 1
    have h1a : (10 : ℝ) * (1 / 20 - r0 1) / (39 / 40) = (400 / 39) * (1 / 20 - r0 1) := by ring
    have h1b : (1 / 4 : ℝ) * (1 / 20 - r1 1) / ((39 / 40) * (39 / 40)) =
        (400 / 1521) * (1 / 20 - r1 1) := by ring
    linarith only [hp0_1, hf1_eq, hdiff1, hterm1_a, hterm1_b, h1a, h1b]
  have hcomb : (0 : ℝ) ≤
      (101 / 100) * (p 0 0 - e2p0 0 0) - (1 / 100) * (e2p0 0 1 - p 0 1) := by
    have h1 := mul_le_mul_of_nonneg_left h0_lb (by norm_num : (0 : ℝ) ≤ 101 / 100)
    have h2 := mul_le_mul_of_nonneg_left h1_ub (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h0_nn : (0 : ℝ) ≤ 1 / 20 - r0 1 := by linarith only [hr0_1_ub]
    have h1_nn : (0 : ℝ) ≤ 1 / 20 - r1 1 := by linarith only [hr1_1_ub]
    have hgap : (101 / 100 : ℝ) * ((5 / 11) * (1 / 20 - r0 1) + (25 / 2607) * (1 / 20 - r1 1)) -
          (1 / 100) * ((400 / 39) * (1 / 20 - r0 1) + (400 / 1521) * (1 / 20 - r1 1)) =
        (3059 / 8580) * (1 / 20 - r0 1) + (37303 / 5286996) * (1 / 20 - r1 1) := by ring
    have hgap_nn : (0 : ℝ) ≤
        (3059 / 8580 : ℝ) * (1 / 20 - r0 1) + (37303 / 5286996) * (1 / 20 - r1 1) := by positivity
    linarith only [h1, h2, hgap, hgap_nn]
  simp only [regRiskBound_def, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero]
  have hgoal : (e2p0 0 0 * (1 + 1 / 100) + e2p0 0 1 * (0 + 1 / 100)) +
      ((101 / 100) * (p 0 0 - e2p0 0 0) - (1 / 100) * (e2p0 0 1 - p 0 1)) =
      p 0 0 * (1 + 1 / 100) + p 0 1 * (0 + 1 / 100) := by ring
  linarith only [hcomb, hgoal]

private lemma e2_step1_optimal :
    IsRelaxedOcpOptimal ∅ 1 e2W e2ΔBar e2βZero e2δHigh e2c (1 / 2) (1 / 100)
      (Real.log (11 / 10)) 2 e2βZero (e2δ0 0) (fun i ↦ if i = 0 then 1 / 22 else 0) e2p1
      (fun _ ↦ e2βZero) e2δ1 := by
  have hfeas1 : IsRelaxedOcpFeasible ∅ 1 e2W e2ΔBar e2βZero e2δHigh e2c (1 / 2)
      (Real.log (11 / 10)) 2 e2βZero (e2δ0 0) e2p1 (fun _ ↦ e2βZero) e2δ1 := by
    refine ⟨⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ he ↦ absurd he (Finset.notMem_empty _),
      fun ℓ hℓ i ↦ ?_, fun ℓ hℓ ↦ ?_⟩, ⟨by omega, fun ℓ hℓ i ↦ ?_, fun ℓ hℓ j ↦ ?_, ?_⟩⟩
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> fin_cases i <;>
        norm_num [e2δ1, e2δ0, e2δHigh]
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
      · simp only [↓reduceIte, resourceCost_def, Fin.sum_univ_two, resourceAlloc_apply,
          e2W, e2ΔBar, e2δ0, e2δ1, Finset.notMem_empty]
        norm_num
      · simp only [one_ne_zero, ↓reduceIte, resourceCost_def, Fin.sum_univ_two,
          resourceAlloc_apply, e2W, e2ΔBar, e2δ1, Finset.notMem_empty]
        norm_num
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl <;> fin_cases i <;>
        norm_num [e2p1]
    · rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> fin_cases j
      · simp only [Fin.sum_univ_two, sysMatrix_apply, Finset.notMem_empty, Fin.isValue,
          one_ne_zero, ↓reduceIte, e2c, e2p1, e2δ1]
        norm_num
      · simp only [Fin.sum_univ_two, sysMatrix_apply, Finset.notMem_empty, Fin.isValue,
          one_ne_zero, ↓reduceIte, e2c, e2p1, e2δ1]
        norm_num
      · simp only [Fin.sum_univ_two, sysMatrix_apply, Finset.notMem_empty, Fin.isValue,
          one_ne_zero, ↓reduceIte, e2c, e2p1, e2δ1]
        norm_num
      · simp only [Fin.sum_univ_two, sysMatrix_apply, Finset.notMem_empty, Fin.isValue,
          one_ne_zero, ↓reduceIte, e2c, e2p1, e2δ1]
        norm_num
    · ext i
      fin_cases i <;> simp [e2p1]
  refine ⟨hfeas1, fun p β_plan δ_plan hf ↦ ?_⟩
  obtain ⟨hr, hprod0, hprod1, hp_lb⟩ := e2_feasible_bounds
    (fun i ↦ by fin_cases i <;> norm_num [e2δ0])
    (fun i ↦ by fin_cases i <;> norm_num [e2δ0]) hf
  dsimp only at hr hprod0 hprod1 hp_lb
  have ha0 : 1 - e2δ0 0 0 = 1 / 22 := by norm_num [e2δ0]
  have ha1 : 1 - e2δ0 0 1 = 1 / 20 := by norm_num [e2δ0]
  rw [ha0, ha1] at hprod0 hprod1
  let r0 : Fin 2 → ℝ := fun i ↦ 1 - δ_plan 0 i
  let r1 : Fin 2 → ℝ := fun i ↦ 1 - δ_plan 1 i
  have hr0_0_ub : r0 0 ≤ 1 / 22 := (hr 0).2.2.trans_eq ha0
  have hr0_1_ub : r0 1 ≤ 1 / 20 := (hr 1).2.2.trans_eq ha1
  have hr1_0_ub : r1 0 ≤ 1 / 22 := (hr 0).2.1.trans hr0_0_ub
  have hr0_1_lb : 1 / 22 ≤ r0 1 := by
    have hmul : 11 * (r0 0 * r0 1) ≤ 11 * ((1 / 22) * r0 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hr0_0_ub (by linarith only [(hr 1).1, (hr 1).2.1]))
        (by norm_num)
    linarith only [hprod0, hmul]
  have hr1_1_lb : 5 / 121 ≤ r1 1 := by
    have hmul : 121 * (r1 0 * r1 1) ≤ 121 * ((1 / 22) * r1 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr1_0_ub (by linarith only [(hr 1).1]))
        (by norm_num)
    linarith only [hprod1, hmul]
  have hlin0 : (1 / 22 : ℝ) - r0 0 ≤ r0 1 - 1 / 22 := by
    have hmul : (r0 1 - 1 / 22) * r0 0 ≤ (r0 1 - 1 / 22) * (1 / 22) :=
      mul_le_mul_of_nonneg_left hr0_0_ub (by linarith only [hr0_1_lb])
    have hexp : (r0 1 - 1 / 22) * r0 0 = r0 0 * r0 1 - (1 / 22) * r0 0 := by ring
    linarith only [hprod0, hmul, hexp]
  have hlin1 : (10 / 11 : ℝ) * (1 / 22 - r1 0) ≤ r1 1 - 5 / 121 := by
    have hmul : (r1 1 - 5 / 121) * r1 0 ≤ (r1 1 - 5 / 121) * (1 / 22) :=
      mul_le_mul_of_nonneg_left hr1_0_ub (by linarith only [hr1_1_lb])
    have hexp : (r1 1 - 5 / 121) * r1 0 = r1 0 * r1 1 - (5 / 121) * r1 0 := by ring
    linarith only [hprod1, hmul, hexp]
  have hd1_pos : 0 < 1 - (1 / 2 : ℝ) * r1 1 := by
    have : r1 1 ≤ 1 / 20 := (hr 1).2.1.trans hr0_1_ub
    linarith only [this]
  have hd1_le_one : 1 - (1 / 2 : ℝ) * r1 1 ≤ 1 := by linarith only [(hr 1).1]
  have hd0_ge : 43 / 44 ≤ 1 - (1 / 2 : ℝ) * r1 0 := by linarith only [hr1_0_ub]
  have hf0_eq : e2c 0 + (1 / 2) * e2c 0 * (1 / 22) / (1 - (1 / 2) * (1 / 22)) = e2p1 0 0 := by
    norm_num [e2c, e2p1]
  have hf1_eq : e2c 1 + (1 / 2) * e2c 1 * (1 / 22) / (1 - (1 / 2) * (5 / 121)) = e2p1 0 1 := by
    norm_num [e2c, e2p1]
  have hdiff0 := e2_f_diff_eq (e2c 0) (1 / 22) (1 / 22) (r0 0) (r1 0) (by norm_num)
    (by linarith only [hd0_ge])
  have hdiff1 := e2_f_diff_eq (e2c 1) (r0 1) (r1 1) (1 / 22) (5 / 121) hd1_pos.ne' (by norm_num)
  have hterm1_a : 10 * (r0 1 - 1 / 22) ≤
      (1 / 2) * e2c 1 * (r0 1 - 1 / 22) / (1 - (1 / 2) * r1 1) := by
    rw [le_div_iff₀ hd1_pos]
    simp only [e2c, Fin.isValue, one_ne_zero, ↓reduceIte]
    have hmul : 10 * (r0 1 - 1 / 22) * (1 - (1 / 2 : ℝ) * r1 1) ≤ 10 * (r0 1 - 1 / 22) * 1 :=
      mul_le_mul_of_nonneg_left hd1_le_one (by linarith only [hr0_1_lb])
    have heq : (10 : ℝ) * (r0 1 - 1 / 22) * 1 = 1 / 2 * 20 * (r0 1 - 1 / 22) := by ring
    linarith only [hmul, heq]
  have hterm1_b : (1 / 4 : ℝ) * 20 * (1 / 22) * (r1 1 - 5 / 121) / (237 / 242) ≤
      (1 / 4) * e2c 1 * (1 / 22) * (r1 1 - 5 / 121) /
        ((1 - (1 / 2) * r1 1) * (1 - (1 / 2) * (5 / 121))) := by
    rw [div_le_div_iff₀ (by norm_num) (mul_pos hd1_pos (by norm_num))]
    simp only [e2c, Fin.isValue, one_ne_zero, ↓reduceIte]
    have hnum_nn : 0 ≤ (1 / 4 : ℝ) * 20 * (1 / 22) * (r1 1 - 5 / 121) := by linarith only [hr1_1_lb]
    have hfac : (1 - (1 / 2 : ℝ) * r1 1) * (1 - (1 / 2) * (5 / 121)) ≤ 237 / 242 := by
      rw [show (1 - (1 / 2 : ℝ) * (5 / 121)) = 237 / 242 by norm_num]
      exact mul_le_of_le_one_left (by norm_num) hd1_le_one
    exact mul_le_mul_of_nonneg_left hfac hnum_nn
  have hterm0_a : (1 / 2 : ℝ) * e2c 0 * (1 / 22 - r0 0) / (1 - (1 / 2) * (1 / 22)) ≤
      (1 / 2) * (1 / 22 - r0 0) / (43 / 44) :=
    le_of_eq (by simp only [e2c, ↓reduceIte, mul_one]; ring)
  have hterm0_b : (1 / 4 : ℝ) * e2c 0 * r0 0 * (1 / 22 - r1 0) /
        ((1 - (1 / 2) * (1 / 22)) * (1 - (1 / 2) * r1 0)) ≤
      (1 / 4 : ℝ) * (1 / 22) * (1 / 22 - r1 0) / ((43 / 44) * (43 / 44)) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (by linarith only [hd0_ge])) (by norm_num)]
    simp only [e2c, ↓reduceIte, mul_one]
    have hnum_le : (1 / 4 : ℝ) * r0 0 * (1 / 22 - r1 0) ≤
        (1 / 4) * (1 / 22) * (1 / 22 - r1 0) :=
      mul_le_mul_of_nonneg_right (by linarith only [hr0_0_ub]) (by linarith only [hr1_0_ub])
    have hden_ge : (43 / 44 : ℝ) * (43 / 44) ≤ (1 - (1 / 2) * (1 / 22)) * (1 - (1 / 2) * r1 0) := by
      rw [show (1 - (1 / 2 : ℝ) * (1 / 22)) = 43 / 44 by norm_num]
      exact mul_le_mul_of_nonneg_left hd0_ge (by norm_num)
    exact mul_le_mul hnum_le hden_ge (by norm_num) (by linarith only [hr1_0_ub])
  have h0_ub : e2p1 0 0 - p 0 0 ≤
      (22 / 43 : ℝ) * (1 / 22 - r0 0) + (22 / 1849) * (1 / 22 - r1 0) := by
    have hp0_0 : e2c 0 + (1 / 2) * e2c 0 * r0 0 / (1 - (1 / 2) * r1 0) ≤ p 0 0 := hp_lb 0
    have h0a : (1 / 2 : ℝ) * e2c 0 * (1 / 22 - r0 0) / (1 - (1 / 2) * (1 / 22)) ≤
        (22 / 43) * (1 / 22 - r0 0) :=
      le_trans hterm0_a (le_of_eq (by ring))
    have h0b : (1 / 4 : ℝ) * e2c 0 * r0 0 * (1 / 22 - r1 0) /
          ((1 - (1 / 2) * (1 / 22)) * (1 - (1 / 2) * r1 0)) ≤
        (22 / 1849) * (1 / 22 - r1 0) :=
      le_trans hterm0_b (le_of_eq (by ring))
    linarith only [hp0_0, hf0_eq, hdiff0, h0a, h0b]
  have h1_lb : (10 : ℝ) * (1 / 22 - r0 0) + (50 / 237) * (1 / 22 - r1 0) ≤
      p 0 1 - e2p1 0 1 := by
    have hp0_1 : e2c 1 + (1 / 2) * e2c 1 * r0 1 / (1 - (1 / 2) * r1 1) ≤ p 0 1 := hp_lb 1
    have ha := mul_le_mul_of_nonneg_left hlin0 (by norm_num : (0 : ℝ) ≤ 10)
    have hb := mul_le_mul_of_nonneg_left hlin1 (by norm_num : (0 : ℝ) ≤ 55 / 237)
    have h1a : (10 : ℝ) * (r0 1 - 1 / 22) = 10 * (r0 1 - 1 / 22) := rfl
    have h1b : (1 / 4 : ℝ) * 20 * (1 / 22) * (r1 1 - 5 / 121) / (237 / 242) =
        (55 / 237) * (r1 1 - 5 / 121) := by ring
    have h1b' : (55 / 237 : ℝ) * ((10 / 11) * (1 / 22 - r1 0)) =
        (50 / 237) * (1 / 22 - r1 0) := by ring
    linarith only [hp0_1, hf1_eq, hdiff1, hterm1_a, hterm1_b, ha, hb, h1a, h1b, h1b']
  have hcomb : (0 : ℝ) ≤
      (1 / 100) * (p 0 1 - e2p1 0 1) - (61 / 1100) * (e2p1 0 0 - p 0 0) := by
    have h1 := mul_le_mul_of_nonneg_left h1_lb (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 := mul_le_mul_of_nonneg_left h0_ub (by norm_num : (0 : ℝ) ≤ 61 / 1100)
    have h0_nn : (0 : ℝ) ≤ 1 / 22 - r0 0 := by linarith only [hr0_0_ub]
    have h1_nn : (0 : ℝ) ≤ 1 / 22 - r1 0 := by linarith only [hr1_0_ub]
    have hgap : (1 / 100 : ℝ) * ((10 : ℝ) * (1 / 22 - r0 0) + (50 / 237) * (1 / 22 - r1 0)) -
          (61 / 1100) * ((22 / 43) * (1 / 22 - r0 0) + (22 / 1849) * (1 / 22 - r1 0)) =
        (77 / 1075) * (1 / 22 - r0 0) + (15884 / 10955325) * (1 / 22 - r1 0) := by ring
    have hgap_nn : (0 : ℝ) ≤
        (77 / 1075 : ℝ) * (1 / 22 - r0 0) + (15884 / 10955325) * (1 / 22 - r1 0) := by positivity
    linarith only [h1, h2, hgap, hgap_nn]
  simp only [regRiskBound_def, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero]
  have hgoal : (e2p1 0 0 * (1 / 22 + 1 / 100) + e2p1 0 1 * (0 + 1 / 100)) +
      ((1 / 100) * (p 0 1 - e2p1 0 1) - (61 / 1100) * (e2p1 0 0 - p 0 0)) =
      p 0 0 * (1 / 22 + 1 / 100) + p 0 1 * (0 + 1 / 100) := by ring
  linarith only [hcomb, hgoal]

/-- Two-node empty-graph `L = 2` corner-optimum counterexample (`ι = Fin 2`, `E = ∅`, `h = 1`,
`α = 1 / 2`, `ε = 1 / 100`, `Γ_bar = Real.log (11 / 10)`, `W = 1`, `Δ_bar = 1`, `c = (1, 20)`,
`δ_low = 19 / 20`, `δ_high = 99 / 100`) satisfying all standing hypotheses (`IsValidRateBounds`,
`SatisfiesAssumption1`, `SatisfiesAssumption2`), `(β_0 0, δ_0 0) ∈ stabilizingSet`, global
optimality (`IsRelaxedOcpOptimal`) at both `k = 0` and `k = 1`, `x_1 = nlStep E h (β_0 0) (δ_0 0)
x_0`, `VecLt 0 x_0`, and `VecLt 0 x_1`, while `∑ i, p_0 1 i * x_1 i = 11 / 237 < 2 / 43 =
riskBound p_1 x_1`, directly refuting the policy-shift step `p^*(0|k+1) x(k+1) ≤ p^*(1|k) x(k+1)`
in `proof.tex:201`. -/
theorem erratum2_optimal_policy_shift_fails_unregularized :
    ∃ (W : Fin 2 → Fin 2 → ℝ) (β_low β_high : Fin 2 → Fin 2 → ℝ)
      (δ_low δ_high Δ_bar c : Fin 2 → ℝ) (h α ε Γ_bar : ℝ)
      (p_0 p_1 : ℕ → Fin 2 → ℝ) (β_0 β_1 : ℕ → Fin 2 → Fin 2 → ℝ)
      (δ_0 δ_1 : ℕ → Fin 2 → ℝ) (x_0 x_1 : Fin 2 → ℝ),
      h = 1 ∧ α = 1 / 2 ∧ ε = 1 / 100 ∧ Γ_bar = Real.log (11 / 10) ∧
      W = (fun _ _ ↦ 1) ∧ Δ_bar = (fun _ ↦ 1) ∧
      c = (fun i ↦ if i = 0 then 1 else 20) ∧
      β_low = (fun _ _ ↦ 0) ∧ β_high = (fun _ _ ↦ 0) ∧
      δ_low = (fun _ ↦ 19 / 20) ∧ δ_high = (fun _ ↦ 99 / 100) ∧
      x_0 = (fun i ↦ if i = 0 then 1 else 0) ∧
      (∀ i, x_0 i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsValidRateBounds ∅ h β_low β_high δ_low δ_high Δ_bar ∧
      SatisfiesAssumption1 ∅ h β_high δ_low α ∧
      SatisfiesAssumption2 ∅ β_low β_high δ_low δ_high c ∧
      (β_0 0, δ_0 0) ∈ stabilizingSet ∅ β_low β_high δ_low δ_high c ∧
      IsRelaxedOcpOptimal ∅ h W Δ_bar β_low δ_high c α ε Γ_bar 2
        β_high δ_low x_0 p_0 β_0 δ_0 ∧
      IsRelaxedOcpOptimal ∅ h W Δ_bar β_low δ_high c α ε Γ_bar 2
        (β_0 0) (δ_0 0) x_1 p_1 β_1 δ_1 ∧
      x_1 = nlStep ∅ h (β_0 0) (δ_0 0) x_0 ∧
      VecLt 0 x_0 ∧ VecLt 0 x_1 ∧
      (∑ i : Fin 2, p_0 1 i * x_1 i) = 11 / 237 ∧
      riskBound p_1 x_1 = 2 / 43 ∧
      (∑ i : Fin 2, p_0 1 i * x_1 i) < riskBound p_1 x_1 := by
  classical
  let x_0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let x_1 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 22 else 0
  have hvalid : IsValidRateBounds ∅ 1 e2βZero e2βZero e2δLow e2δHigh e2ΔBar := by
    refine ⟨zero_lt_one, fun _ he ↦ absurd he (Finset.notMem_empty _),
      fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · norm_num [e2δLow, e2δHigh, e2ΔBar]
    · simp [e2βZero]
  have hasmp1 : SatisfiesAssumption1 ∅ 1 e2βZero e2δLow (1 / 2) := by
    rw [satisfiesAssumption1_iff]
    let A := sysMatrix (∅ : Finset (Fin 2 × Fin 2)) 1 e2βZero e2δLow
    let U : Matrix (Fin 2) (Fin 2) ℝ := (20 / 19 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hA_nn : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ by
      simp only [A, sysMatrix_apply, e2δLow, e2βZero]
      split_ifs <;> norm_num
    have hU_nn : ∀ i j : Fin 2, 0 ≤ U i j := fun i j ↦ by
      simp only [U, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    have hAU : (1 - A) * U = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, U, sysMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, e2δLow]
    have hrho := Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hA_nn hAU hU_nn
    linarith
  have hasmp2 : SatisfiesAssumption2 ∅ e2βZero e2βZero e2δLow e2δHigh e2c := by
    rw [satisfiesAssumption2_iff]
    refine ⟨(e2βZero, e2δHigh), mem_stabilizingSet_iff.mpr ⟨isAdmissibleRate_low hvalid,
      fun j ↦ ?_⟩⟩
    fin_cases j
    · norm_num [e2c, e2βZero, e2δHigh]
    · norm_num [e2c, e2βZero, e2δHigh]
  have hstab : (e2βZero, e2δ0 0) ∈ stabilizingSet ∅ e2βZero e2βZero e2δLow e2δHigh e2c := by
    rw [mem_stabilizingSet_iff]
    refine ⟨⟨fun _ he ↦ absurd he (Finset.notMem_empty _), fun _ _ _ ↦ rfl, fun i ↦ ?_⟩,
      fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [e2δ0, e2δLow, e2δHigh]
    · fin_cases j
      · norm_num [e2c, e2βZero, e2δ0]
      · norm_num [e2c, e2βZero, e2δ0]
  have hx1_eq : x_1 = nlStep ∅ 1 e2βZero (e2δ0 0) x_0 := by
    ext i
    rw [nlStep_apply (fun _ he ↦ absurd he (Finset.notMem_empty _))]
    fin_cases i
    · simp [x_1, x_0, e2δ0]; norm_num
    · simp [x_1, x_0, e2δ0]
  have hsum_eq : (∑ i : Fin 2, e2p0 1 i * x_1 i) = 11 / 237 := by
    simp only [Fin.sum_univ_two, e2p0, x_1]
    norm_num
  have hrb_eq : riskBound e2p1 x_1 = 2 / 43 := by
    simp only [riskBound_def, Fin.sum_univ_two, e2p1, x_1]
    norm_num
  refine ⟨e2W, e2βZero, e2βZero, e2δLow, e2δHigh, e2ΔBar, e2c, 1, 1 / 2, 1 / 100,
    Real.log (11 / 10), e2p0, e2p1, (fun _ ↦ e2βZero), (fun _ ↦ e2βZero), e2δ0, e2δ1,
    x_0, x_1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun i ↦ by fin_cases i <;> simp [x_0], hvalid, hasmp1, hasmp2, hstab,
    e2_step0_optimal, e2_step1_optimal, hx1_eq,
    ⟨fun i ↦ by fin_cases i <;> norm_num [x_0], ⟨0, by norm_num [x_0]⟩⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [x_1], ⟨0, by norm_num [x_1]⟩⟩,
    hsum_eq, hrb_eq, by linarith⟩

end Erratum2RiskBound

section Erratum3ResourceThreshold

private def e3E : Finset (Fin 3 × Fin 3) := {(0, 1)}
private noncomputable def e3W : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
private noncomputable def e3βLow : Fin 3 → Fin 3 → ℝ :=
  fun i j ↦ if i = 0 ∧ j = 1 then 1 / 2000 else 0
private noncomputable def e3βHigh : Fin 3 → Fin 3 → ℝ :=
  fun i j ↦ if i = 0 ∧ j = 1 then 1 / 100 else 0
private noncomputable def e3δLow : Fin 3 → ℝ := fun _ ↦ 1 / 10
private noncomputable def e3δHigh : Fin 3 → ℝ :=
  fun i ↦ if i = 2 then 1 - 9 / 40960 else 1 / 10
private noncomputable def e3ΔBar : Fin 3 → ℝ := fun _ ↦ 1
private noncomputable def e3c : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 100 else if i = 1 then 1 else (10 ^ 8 : ℝ)
private noncomputable def e3x0 : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 / 10000 else 0

private noncomputable def e3bSeq : ℕ → ℝ
  | 0 => 1 / 100
  | 1 => 1 / 100
  | 2 => 1 / 100
  | 3 => 1 / 1600
  | _ + 4 => 1 / 2000

private noncomputable def e3aSeq : ℕ → ℝ
  | 0 => 9 / 160
  | 1 => 9 / 2560
  | _ + 2 => 9 / 40960

private noncomputable def e3βStep (k : ℕ) : Fin 3 → Fin 3 → ℝ :=
  fun i j ↦ if i = 0 ∧ j = 1 then e3bSeq k else 0

private noncomputable def e3δStep (k : ℕ) : Fin 3 → ℝ :=
  fun i ↦ if i = 2 then 1 - e3aSeq k else 1 / 10

private noncomputable def e3pStep (k : ℕ) (i : Fin 3) : ℝ :=
  if i = 0 then 10000 / 19
  else if i = 1 then 100 / 19 + (900000 / 361) * e3bSeq k
  else (10 ^ 8 : ℝ) / (1 - (9 / 10) * e3aSeq k)

private noncomputable def e3Run : ClosedLoopMpcRun (Fin 3) where
  x := nlTraj e3E 1 e3βStep e3δStep e3x0
  p := fun k _ ↦ e3pStep k
  β := fun k _ ↦ e3βStep k
  δ := fun k _ ↦ e3δStep k

private lemma e3_E_loopless : ∀ e ∈ e3E, e.1 ≠ e.2 := by
  intro e he
  simp only [e3E, Finset.mem_singleton] at he
  subst he
  decide

private lemma e3_valid : IsValidRateBounds e3E 1 e3βLow e3βHigh e3δLow e3δHigh e3ΔBar := by
  refine ⟨zero_lt_one, fun e he ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [e3E, Finset.mem_singleton] at he
    subst he
    norm_num [e3βLow, e3βHigh]
  · simp only [e3E, Finset.mem_singleton] at hij
    fin_cases i <;> fin_cases j <;> simp_all [e3βLow, e3βHigh]
  · fin_cases i <;> norm_num [e3δLow, e3δHigh, e3ΔBar]
  · fin_cases i
    · simp [e3βHigh]; norm_num
    · simp [e3βHigh]
    · simp [e3βHigh]

private lemma e3_asmp1 : SatisfiesAssumption1 e3E 1 e3βHigh e3δLow (9 / 10) := by
  rw [satisfiesAssumption1_iff]
  let A := sysMatrix e3E 1 e3βHigh e3δLow
  let M := (9 / 10 : ℝ) • A
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 100 / 19
      else if i = 0 ∧ j = 1 then 90 / 361
      else if i = 1 ∧ j = 1 then 100 / 19
      else if i = 2 ∧ j = 2 then 100 / 19
      else 0
  have hM_nn : ∀ i j : Fin 3, 0 ≤ M i j := fun i j ↦ by
    simp only [M, A, Matrix.smul_apply, smul_eq_mul, sysMatrix_apply, e3E, e3βHigh, e3δLow,
      Finset.mem_singleton, Prod.mk.injEq]
    split_ifs <;> norm_num
  have hU_nn : ∀ i j : Fin 3, 0 ≤ U i j := fun i j ↦ by
    simp only [U, Matrix.of_apply]
    split_ifs <;> norm_num
  have hMU : (1 - M) * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, A, U, sysMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three,
        e3E, e3βHigh, e3δLow] <;> norm_num
  have hrho := Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hM_nn hMU hU_nn
  rwa [realSpectralRadius_smul (by norm_num)] at hrho

private lemma e3_asmp2 : SatisfiesAssumption2 e3E e3βLow e3βHigh e3δLow e3δHigh e3c := by
  rw [satisfiesAssumption2_iff]
  refine ⟨(e3βLow, e3δHigh), mem_stabilizingSet_iff.mpr ⟨isAdmissibleRate_low e3_valid,
    fun j ↦ ?_⟩⟩
  fin_cases j <;> simp [e3c, e3βLow, e3δHigh] <;> norm_num

private lemma e3_stabilizationStep :
    stabilizationStep e3E e3W e3ΔBar e3βLow e3βHigh e3δLow e3δHigh e3c (Real.log 16) = 1 := by
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hbdd : BddBelow {r : ℝ | ∃ (β_A : Fin 3 → Fin 3 → ℝ) (δ_A : Fin 3 → ℝ),
      (β_A, δ_A) ∈ stabilizingSet e3E e3βLow e3βHigh e3δLow e3δHigh e3c ∧
        r = resourceCost e3E e3W e3ΔBar e3βHigh e3δLow β_A δ_A} := by
    refine ⟨0, ?_⟩
    rintro r ⟨β_A, δ_A, hmem, rfl⟩
    have hadm := (mem_stabilizingSet_iff.mp hmem).1
    refine resourceCost_nonneg (fun _ _ ↦ by norm_num [e3W])
      (fun e he ↦ ⟨lt_of_lt_of_le (e3_valid.2.1 e he).1 (hadm.1 e he).1, (hadm.1 e he).2⟩)
      (fun i ↦ ⟨(hadm.2.2 i).1, lt_of_le_of_lt (hadm.2.2 i).2 (e3_valid.2.2.2.1 i).2.2.1⟩)
  have hgm_pos : 0 < gammaM e3E e3W e3ΔBar e3βLow e3βHigh e3δLow e3δHigh e3c := by
    have hlow_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    obtain ⟨p_w, hp_w⟩ := (satisfiesAssumption2_iff _ _ _ _ _ _).mp e3_asmp2
    have hne : {r : ℝ | ∃ (β_A : Fin 3 → Fin 3 → ℝ) (δ_A : Fin 3 → ℝ),
        (β_A, δ_A) ∈ stabilizingSet e3E e3βLow e3βHigh e3δLow e3δHigh e3c ∧
          r = resourceCost e3E e3W e3ΔBar e3βHigh e3δLow β_A δ_A}.Nonempty :=
      ⟨_, p_w.1, p_w.2, hp_w, rfl⟩
    have hle : Real.log 10 ≤
        gammaM e3E e3W e3ΔBar e3βLow e3βHigh e3δLow e3δHigh e3c := by
      rw [gammaM_def]
      refine le_csInf hne ?_
      rintro r ⟨β_A, δ_A, hmem, rfl⟩
      rcases mem_stabilizingSet_iff.mp hmem with ⟨hadm, hstab⟩
      have hstab1 := hstab 1
      have hβ11 : β_A 1 1 = 0 := hadm.2.1 1 1 (by simp [e3E])
      have hβ21 : β_A 2 1 = 0 := hadm.2.1 2 1 (by simp [e3E])
      simp only [Fin.sum_univ_three] at hstab1
      rw [hβ11, hβ21] at hstab1
      norm_num [e3c] at hstab1
      have hδ1 : δ_A 1 ≤ 1 / 10 := by
        simpa [e3δHigh] using (hadm.2.2 1).2
      have hβ01_lt : β_A 0 1 < 1 / 1000 := by linarith
      have hβ01_pos : 0 < β_A 0 1 := by
        have := (hadm.1 (0, 1) (by simp [e3E])).1
        norm_num [e3βLow] at this
        linarith
      have hnn := resourceAlloc_nonneg (E := e3E) (Δ_bar := e3ΔBar)
        (β₁ := e3βHigh) (δ₁ := e3δLow) (β₂ := β_A) (δ₂ := δ_A)
        (fun e he ↦ ⟨lt_of_lt_of_le (e3_valid.2.1 e he).1 (hadm.1 e he).1, (hadm.1 e he).2⟩)
        (fun i ↦ ⟨(hadm.2.2 i).1, lt_of_le_of_lt (hadm.2.2 i).2 (e3_valid.2.2.2.1 i).2.2.1⟩)
      have h01_le : Real.log 10 ≤
          e3W 0 1 * resourceAlloc e3E e3ΔBar e3βHigh e3δLow β_A δ_A 0 1 := by
        simp only [e3W, one_mul, resourceAlloc_apply, e3E, Finset.mem_singleton,
          zero_ne_one, ↓reduceIte, e3βHigh, and_self]
        have hdiv : (10 : ℝ) ≤ (1 / 100) / β_A 0 1 := by
          rw [le_div_iff₀ hβ01_pos]
          linarith
        exact Real.log_le_log (by norm_num) hdiv
      have hall_nn : ∀ i j : Fin 3, 0 ≤
          e3W i j * resourceAlloc e3E e3ΔBar e3βHigh e3δLow β_A δ_A i j :=
        fun i j ↦ mul_nonneg (by norm_num [e3W]) (hnn i j)
      have hsum_le : e3W 0 1 * resourceAlloc e3E e3ΔBar e3βHigh e3δLow β_A δ_A 0 1 ≤
          resourceCost e3E e3W e3ΔBar e3βHigh e3δLow β_A δ_A := by
        rw [resourceCost_def]
        exact le_trans
          (Finset.single_le_sum (f := fun j ↦
            e3W 0 j * resourceAlloc e3E e3ΔBar e3βHigh e3δLow β_A δ_A 0 j)
            (fun j _ ↦ hall_nn 0 j) (Finset.mem_univ 1))
          (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin 3,
            e3W i j * resourceAlloc e3E e3ΔBar e3βHigh e3δLow β_A δ_A i j)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hall_nn i j) (Finset.mem_univ 0))
      linarith
    linarith
  have hgm_lt : gammaM e3E e3W e3ΔBar e3βLow e3βHigh e3δLow e3δHigh e3c < Real.log 16 := by
    let β_s : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 / 1200 else 0
    have hs_mem : (β_s, e3δLow) ∈ stabilizingSet e3E e3βLow e3βHigh e3δLow e3δHigh e3c := by
      rw [mem_stabilizingSet_iff]
      refine ⟨⟨fun e he ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ⟨le_rfl, ?_⟩⟩, fun j ↦ ?_⟩
      · simp only [e3E, Finset.mem_singleton] at he
        subst he
        norm_num [e3βLow, e3βHigh, β_s]
      · simp only [e3E, Finset.mem_singleton] at hij
        fin_cases i <;> fin_cases j <;> simp_all [β_s]
      · fin_cases i <;> norm_num [e3δLow, e3δHigh]
      · fin_cases j
        · simp [e3c, β_s, e3δLow]
        · simp [e3c, β_s, e3δLow]; norm_num
        · simp [e3c, β_s, e3δLow]
    have hcost_s : resourceCost e3E e3W e3ΔBar e3βHigh e3δLow β_s e3δLow < Real.log 16 := by
      have heq : resourceCost e3E e3W e3ΔBar e3βHigh e3δLow β_s e3δLow = Real.log 12 := by
        simp only [resourceCost_def, Fin.sum_univ_three, resourceAlloc_apply, e3W, e3ΔBar,
          e3βHigh, β_s, e3δLow, e3E, Finset.mem_singleton, Prod.mk.injEq]
        norm_num
      rw [heq]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [gammaM_def]
    exact lt_of_le_of_lt (csInf_le hbdd ⟨β_s, e3δLow, hs_mem, rfl⟩) hcost_s
  rw [stabilizationStep_def, Nat.ceil_eq_iff one_ne_zero]
  refine ⟨?_, ?_⟩
  · rw [Nat.sub_self, Nat.cast_zero]
    exact div_pos hgm_pos hlog16_pos
  · rw [Nat.cast_one]
    exact (div_le_one hlog16_pos).mpr hgm_lt.le

private lemma e3bSeq_bounds (k : ℕ) :
    1 / 2000 ≤ e3bSeq k ∧ e3bSeq k ≤ 1 / 100 ∧ e3bSeq (k + 1) ≤ e3bSeq k := by
  rcases k with _ | _ | _ | _ | _ <;> norm_num [e3bSeq]

private lemma e3aSeq_bounds (k : ℕ) :
    9 / 40960 ≤ e3aSeq k ∧ e3aSeq k ≤ 9 / 160 ∧ e3aSeq (k + 1) ≤ e3aSeq k := by
  rcases k with _ | _ | _ <;> norm_num [e3aSeq]

private lemma e3_step_adm (k : ℕ) :
    IsAdmissibleRate e3E e3βLow e3βHigh e3δLow e3δHigh (e3βStep k) (e3δStep k) := by
  refine ⟨fun e he ↦ ?_, fun r s hrs ↦ ?_, fun i ↦ ?_⟩
  · simp only [e3E, Finset.mem_singleton] at he
    subst he
    simp only [e3βStep, e3βLow, e3βHigh, and_self, ↓reduceIte]
    exact ⟨(e3bSeq_bounds k).1, (e3bSeq_bounds k).2.1⟩
  · simp only [e3E, Finset.mem_singleton] at hrs
    fin_cases r <;> fin_cases s <;> simp_all [e3βStep]
  · fin_cases i
    · norm_num [e3δStep, e3δLow, e3δHigh]
    · norm_num [e3δStep, e3δLow, e3δHigh]
    · have ha := e3aSeq_bounds k
      norm_num [e3δStep, e3δLow, e3δHigh]
      exact ⟨by linarith [ha.2.1], by linarith [ha.1]⟩

private lemma e3_step_feasible (k : ℕ) :
    let β_prev := if k = 0 then e3βHigh else e3βStep (k - 1)
    let δ_prev := if k = 0 then e3δLow else e3δStep (k - 1)
    IsRelaxedOcpFeasible e3E 1 e3W e3ΔBar e3βLow e3δHigh e3c (9 / 10) (Real.log 16) 1
      β_prev δ_prev (e3Run.p k) (e3Run.β k) (e3Run.δ k) := by
  dsimp only
  refine ⟨⟨fun ℓ _ i j hij ↦ ?_, fun ℓ hℓ e he ↦ ?_, fun ℓ hℓ i ↦ ?_, fun ℓ hℓ ↦ ?_⟩,
    ⟨le_rfl, fun ℓ _ i ↦ ?_, fun ℓ hℓ j ↦ ?_, rfl⟩⟩
  · simp only [e3Run, e3βStep, e3E, Finset.mem_singleton] at hij ⊢
    fin_cases i <;> fin_cases j <;> simp_all
  · have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ
    subst hℓ0
    simp only [e3E, Finset.mem_singleton] at he
    subst he
    simp only [↓reduceIte, e3Run, e3βStep, e3βLow, and_self]
    refine ⟨?_, (e3bSeq_bounds k).1⟩
    rcases k with _ | _ | _ | _ | _ | _ <;> norm_num [e3βStep, e3bSeq, e3βHigh]
  · have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ
    subst hℓ0
    fin_cases i <;> rcases k with _ | _ | _ | _ <;>
      norm_num [e3Run, e3δStep, e3aSeq, e3δLow, e3δHigh]
  · have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ
    subst hℓ0
    simp only [↓reduceIte, resourceCost_def, Fin.sum_univ_three, resourceAlloc_apply,
      e3W, e3ΔBar, e3E, Finset.mem_singleton, Prod.mk.injEq, e3Run]
    rcases k with _ | _ | _ | _ | _ | _
    · norm_num [e3βHigh, e3βStep, e3δStep, e3bSeq, e3δLow, e3aSeq]
    · norm_num [e3βStep, e3δStep, e3bSeq, e3aSeq]
    · norm_num [e3βStep, e3δStep, e3bSeq, e3aSeq]
    · norm_num [e3βStep, e3δStep, e3bSeq, e3aSeq]
    · norm_num [e3βStep, e3δStep, e3bSeq, e3aSeq]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · norm_num [e3βStep, e3δStep, e3bSeq, e3aSeq]
      exact Real.log_nonneg (by norm_num)
  · have ha : 0 < 1 - (9 / 10 : ℝ) * e3aSeq k := by linarith [(e3aSeq_bounds k).2.1]
    have hb : 0 ≤ e3bSeq k := by linarith [(e3bSeq_bounds k).1]
    fin_cases i <;> simp only [e3Run, e3pStep] <;> positivity
  · have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ
    subst hℓ0
    fin_cases j
    · change e3c 0 + (9 / 10 : ℝ) * ∑ i : Fin 3,
          e3Run.p k (0 + 1) i * sysMatrix e3E 1 (e3Run.β k 0) (e3Run.δ k 0) i 0 ≤
          e3Run.p k 0 0
      simp only [Fin.sum_univ_three, sysMatrix_apply, e3Run, e3pStep, e3βStep, e3δStep, e3c, e3E,
        Finset.mem_singleton, Prod.mk.injEq]
      norm_num
    · change e3c 1 + (9 / 10 : ℝ) * ∑ i : Fin 3,
          e3Run.p k (0 + 1) i * sysMatrix e3E 1 (e3Run.β k 0) (e3Run.δ k 0) i 1 ≤
          e3Run.p k 0 1
      simp only [Fin.sum_univ_three, sysMatrix_apply, e3Run, e3pStep, e3βStep, e3δStep, e3c, e3E,
        Finset.mem_singleton, Prod.mk.injEq]
      norm_num
      linarith
    · change e3c 2 + (9 / 10 : ℝ) * ∑ i : Fin 3,
          e3Run.p k (0 + 1) i * sysMatrix e3E 1 (e3Run.β k 0) (e3Run.δ k 0) i 2 ≤
          e3Run.p k 0 2
      have hlhs : e3c 2 + (9 / 10 : ℝ) * ∑ i : Fin 3,
          e3Run.p k (0 + 1) i * sysMatrix e3E 1 (e3Run.β k 0) (e3Run.δ k 0) i 2 =
          (10 ^ 8 : ℝ) + (9 / 10) *
            ((10 ^ 8 : ℝ) / (1 - (9 / 10) * e3aSeq k) * e3aSeq k) := by
        simp [sysMatrix_apply, e3Run, e3pStep, e3δStep, e3c, e3E]
      have hrhs : e3Run.p k 0 2 = (10 ^ 8 : ℝ) / (1 - (9 / 10) * e3aSeq k) := by
        simp [e3Run, e3pStep]
      rw [hlhs, hrhs]
      have hne : (1 - (9 / 10 : ℝ) * e3aSeq k) ≠ 0 := by linarith [(e3aSeq_bounds k).2.1]
      refine le_of_eq ((eq_div_iff hne).mpr ?_)
      rw [add_mul, mul_assoc, mul_right_comm _ (e3aSeq k), div_mul_cancel₀ _ hne]
      ring

private lemma e3_opt_first_three {a_prev a b x₁ x₂ : ℝ}
    (ha_prev_lb : 9 / 2560 ≤ a_prev) (ha_prev_ub : a_prev ≤ 9 / 10)
    (ha_lb : 9 / 40960 ≤ a) (ha_ub : a ≤ a_prev)
    (hb_lb : 1 / 2000 ≤ b) (hb_ub : b ≤ 1 / 100)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hbud : Real.log (a_prev / a) + Real.log ((1 / 100) / b) ≤ Real.log 16) :
    (x₁ + 1 / 100) * ((900000 / 361 : ℝ) * (1 / 100 - b)) ≤
      (x₂ + 1 / 100) * ((10 ^ 8 : ℝ) / (1 - (9 / 10) * a) -
        (10 ^ 8 : ℝ) / (1 - (9 / 10) * (a_prev / 16))) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  let u₁ : ℝ := Real.log ((1 / 100) / b)
  have hu₁_nn : 0 ≤ u₁ := Real.log_nonneg ((one_le_div hb_pos).mpr hb_ub)
  have ha_exp : a_prev / a ≤ 16 * Real.exp (-u₁) := by
    have h1 : Real.log (a_prev / a) ≤ Real.log 16 - u₁ := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (div_pos (by linarith) ha_pos), sub_eq_add_neg, Real.exp_add,
      Real.exp_log (by norm_num)] at h2
    exact h2
  have ha_ge_exp : (a_prev / 16) * Real.exp u₁ ≤ a := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha_exp ha_pos.le) (Real.exp_pos u₁).le
    have hl : a_prev / a * a * Real.exp u₁ = a_prev * Real.exp u₁ := by
      field_simp [ha_pos.ne']
    have hr : 16 * Real.exp (-u₁) * a * Real.exp u₁ = 16 * a := by
      rw [mul_assoc (16 : ℝ), mul_comm _ a, ← mul_assoc, mul_assoc (16 * a),
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have ha_ge_lin : (a_prev / 16) * (1 + u₁) ≤ a :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u₁])
      (by linarith)) ha_ge_exp
  have ha_diff : (9 / 40960 : ℝ) * u₁ ≤ a - a_prev / 16 := by
    have h1 : (9 / 40960 : ℝ) * u₁ ≤ (a_prev / 16) * u₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hu₁_nn
    linarith
  have hb_ge_lin : (1 / 100 : ℝ) * (1 - u₁) ≤ b := by
    have h1 : 1 - u₁ ≤ Real.exp (-u₁) := by linarith [Real.add_one_le_exp (-u₁)]
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hb_pos), inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h3 : (1 / 100 : ℝ) * (b / (1 / 100)) = b := by ring
    linarith
  have hlhs_le : (x₁ + 1 / 100) * ((900000 / 361 : ℝ) * (1 / 100 - b)) ≤ 26 * u₁ := by
    have hdiff_b : (900000 / 361 : ℝ) * (1 / 100 - b) ≤ (9000 / 361) * u₁ := by
      linarith only [hb_ge_lin]
    have hx₁_nn : 0 ≤ x₁ + 1 / 100 := by linarith only [hx₁.1]
    have hx₁_ub : x₁ + 1 / 100 ≤ 101 / 100 := by linarith only [hx₁.2]
    have h1 := mul_le_mul_of_nonneg_left hdiff_b hx₁_nn
    have h2 := mul_le_mul_of_nonneg_right hx₁_ub
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9000 / 361) hu₁_nn)
    have h3 : (101 / 100 : ℝ) * ((9000 / 361) * u₁) ≤ 26 * u₁ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hu₁_nn
    exact le_trans h1 (le_trans h2 h3)
  have hd1_pos : 0 < 1 - (9 / 10 : ℝ) * a := by linarith only [ha_ub, ha_prev_ub]
  have hd0_pos : 0 < 1 - (9 / 10 : ℝ) * (a_prev / 16) := by linarith only [ha_prev_ub]
  have hd_prod_le : (1 - (9 / 10 : ℝ) * a) * (1 - (9 / 10 : ℝ) * (a_prev / 16)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [ha_pos] : 1 - (9 / 10 : ℝ) * a ≤ 1)
      hd0_pos.le) (by linarith only [ha_prev_lb])
  have hdiff_eq : (10 ^ 8 : ℝ) / (1 - (9 / 10) * a) -
      (10 ^ 8 : ℝ) / (1 - (9 / 10) * (a_prev / 16)) =
      (9 * 10 ^ 7 : ℝ) * (a - a_prev / 16) /
        ((1 - (9 / 10) * a) * (1 - (9 / 10) * (a_prev / 16))) := by
    rw [div_sub_div _ _ hd1_pos.ne' hd0_pos.ne']
    congr 1
    ring
  have hdiff_lb : (9 * 10 ^ 7 : ℝ) * ((9 / 40960) * u₁) ≤
      (10 ^ 8 : ℝ) / (1 - (9 / 10) * a) -
        (10 ^ 8 : ℝ) / (1 - (9 / 10) * (a_prev / 16)) := by
    have ha_diff_nn : 0 ≤ a - a_prev / 16 := le_trans (mul_nonneg (by norm_num) hu₁_nn) ha_diff
    have hnum_le : (9 * 10 ^ 7 : ℝ) * ((9 / 40960) * u₁) ≤
        (9 * 10 ^ 7 : ℝ) * (a - a_prev / 16) :=
      mul_le_mul_of_nonneg_left ha_diff (by norm_num)
    have hdiv_ge : (9 * 10 ^ 7 : ℝ) * (a - a_prev / 16) ≤
        (9 * 10 ^ 7 : ℝ) * (a - a_prev / 16) /
          ((1 - (9 / 10) * a) * (1 - (9 / 10) * (a_prev / 16))) := by
      rw [le_div_iff₀ (mul_pos hd1_pos hd0_pos)]
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) ha_diff_nn) hd_prod_le
    rw [hdiff_eq]
    exact le_trans hnum_le hdiv_ge
  have hrhs_ge : 26 * u₁ ≤
      (x₂ + 1 / 100) * ((10 ^ 8 : ℝ) / (1 - (9 / 10) * a) -
        (10 ^ 8 : ℝ) / (1 - (9 / 10) * (a_prev / 16))) := by
    have hx₂_lb : (1 / 100 : ℝ) ≤ x₂ + 1 / 100 := by linarith only [hx₂.1]
    have h1 := mul_le_mul_of_nonneg_left hdiff_lb (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 := mul_le_mul_of_nonneg_right hx₂_lb
      (le_trans (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hu₁_nn)) hdiff_lb)
    have h3 : 26 * u₁ ≤ (1 / 100 : ℝ) * ((9 * 10 ^ 7 : ℝ) * ((9 / 40960) * u₁)) := by
      have hc : (26 : ℝ) ≤ (1 / 100) * (9 * 10 ^ 7 * (9 / 40960)) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc hu₁_nn
      linarith only [hmul]
    exact le_trans h3 (le_trans h1 h2)
  exact le_trans hlhs_le hrhs_ge

private lemma e3_step_optimal (k : ℕ) {x : Fin 3 → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    let β_prev := if k = 0 then e3βHigh else e3βStep (k - 1)
    let δ_prev := if k = 0 then e3δLow else e3δStep (k - 1)
    IsRelaxedOcpOptimal e3E 1 e3W e3ΔBar e3βLow e3δHigh e3c (9 / 10) (1 / 100) (Real.log 16)
      1 β_prev δ_prev x (e3Run.p k) (e3Run.β k) (e3Run.δ k) := by
  refine ⟨e3_step_feasible k, fun p β_plan δ_plan hf ↦ ?_⟩
  rcases hf with ⟨⟨_, hβ, hδ, hbud⟩, _, _, hbell, hpL⟩
  have hβ0 := hβ 0 zero_lt_one (0, 1) (by simp [e3E])
  have hδ0 := hδ 0 zero_lt_one 0
  have hδ1 := hδ 0 zero_lt_one 1
  have hδ2 := hδ 0 zero_lt_one 2
  have hbud0 := hbud 0 zero_lt_one
  simp only [↓reduceIte, e3βLow, e3δHigh, Fin.isValue, and_self] at hβ0 hδ0 hδ1 hδ2
  simp only [↓reduceIte] at hbud0
  let β_prev := if k = 0 then e3βHigh else e3βStep (k - 1)
  let δ_prev := if k = 0 then e3δLow else e3δStep (k - 1)
  have hδ_prev0 : δ_prev 0 = 1 / 10 := by
    dsimp only [δ_prev]; split_ifs <;> simp [e3δLow, e3δStep]
  have hδ_prev1 : δ_prev 1 = 1 / 10 := by
    dsimp only [δ_prev]; split_ifs <;> simp [e3δLow, e3δStep]
  have hδ0_eq : δ_plan 0 0 = 1 / 10 := le_antisymm (by norm_num at hδ0; linarith only [hδ0.2])
    (by linarith only [hδ0.1, hδ_prev0])
  have hδ1_eq : δ_plan 0 1 = 1 / 10 := le_antisymm (by norm_num at hδ1; linarith only [hδ1.2])
    (by linarith only [hδ1.1, hδ_prev1])
  let a := 1 - δ_plan 0 2
  let b := β_plan 0 0 1
  let a_prev := 1 - δ_prev 2
  let b_prev := β_prev 0 1
  have ha_lb : 9 / 40960 ≤ a := by
    dsimp [a]
    norm_num at hδ2
    linarith only [hδ2.2]
  have ha_ub : a ≤ a_prev := by dsimp [a, a_prev]; linarith only [hδ2.1]
  have ha_pos : 0 < a := by linarith only [ha_lb]
  have ha_prev_ub : a_prev ≤ 9 / 10 := by
    dsimp [a_prev, δ_prev]
    split_ifs
    · norm_num [e3δLow]
    · simp only [e3δStep, ↓reduceIte]
      linarith only [(e3aSeq_bounds (k - 1)).2.1]
  have hb_lb : 1 / 2000 ≤ b := hβ0.2
  have hb_ub : b ≤ b_prev := hβ0.1
  have hcost_eq : resourceCost e3E e3W e3ΔBar β_prev δ_prev (β_plan 0) (δ_plan 0) =
      Real.log (a_prev / a) + Real.log (b_prev / b) := by
    simp only [resourceCost_def, Fin.sum_univ_three, resourceAlloc_apply, e3W, e3ΔBar,
      e3E, Finset.mem_singleton, Prod.mk.injEq, hδ0_eq, hδ1_eq, hδ_prev0, hδ_prev1]
    norm_num
    dsimp only [a, a_prev, b, b_prev]
    ring
  rw [hcost_eq] at hbud0
  have hp0_lb : 10000 / 19 ≤ p 0 0 := by
    have h0 := hbell 0 zero_lt_one 0
    rw [show (0 + 1 : ℕ) = 1 by rfl, hpL] at h0
    simp only [Fin.sum_univ_three, sysMatrix_apply, e3c, e3E, Finset.mem_singleton,
      Prod.mk.injEq, hδ0_eq] at h0
    norm_num at h0
    linarith only [h0]
  have hp1_lb : 100 / 19 + (900000 / 361) * b ≤ p 0 1 := by
    have h1 := hbell 0 zero_lt_one 1
    rw [show (0 + 1 : ℕ) = 1 by rfl, hpL] at h1
    simp only [Fin.sum_univ_three, sysMatrix_apply, e3c, e3E, Finset.mem_singleton,
      Prod.mk.injEq, hδ1_eq] at h1
    norm_num at h1
    have hmul : (9 / 10 : ℝ) * ((10000 / 19) * b) ≤ (9 / 10) * (p 0 0 * b) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp0_lb (by linarith only [hb_lb])) (by norm_num)
    linarith only [h1, hmul]
  have hp2_lb : (10 ^ 8 : ℝ) / (1 - (9 / 10) * a) ≤ p 0 2 := by
    have h2 := hbell 0 zero_lt_one 2
    rw [show (0 + 1 : ℕ) = 1 by rfl, hpL] at h2
    simp only [Fin.sum_univ_three, sysMatrix_apply, e3c, e3E, Finset.mem_singleton,
      Prod.mk.injEq] at h2
    norm_num at h2
    have hd : 0 < 1 - (9 / 10 : ℝ) * a := by linarith only [ha_ub, ha_prev_ub]
    rw [div_le_iff₀ hd]
    dsimp [a] at hd ⊢
    linarith only [h2]
  have hp0_dom : e3Run.p k 0 0 ≤ p 0 0 := by
    simpa [e3Run, e3pStep] using hp0_lb
  have h12_dom : (x 1 + 1 / 100) * (e3Run.p k 0 1 - p 0 1) ≤
      (x 2 + 1 / 100) * (p 0 2 - e3Run.p k 0 2) := by
    have hcomp_of_le : e3aSeq k ≤ a → e3bSeq k ≤ b →
        (x 1 + 1 / 100) * (e3Run.p k 0 1 - p 0 1) ≤
          (x 2 + 1 / 100) * (p 0 2 - e3Run.p k 0 2) := by
      intro ha_le hb_le
      have hp1_le : e3Run.p k 0 1 ≤ p 0 1 := by
        simp only [e3Run, e3pStep, Fin.isValue, one_ne_zero, ↓reduceIte]
        linarith only [hp1_lb, hb_le]
      have hp2_le : e3Run.p k 0 2 ≤ p 0 2 := by
        simp only [e3Run, e3pStep, Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        have hd_a : 0 < 1 - (9 / 10 : ℝ) * a := by linarith only [ha_ub, ha_prev_ub]
        have hfrac : (10 ^ 8 : ℝ) / (1 - (9 / 10) * e3aSeq k) ≤
            (10 ^ 8 : ℝ) / (1 - (9 / 10) * a) :=
          div_le_div_of_nonneg_left (by norm_num) hd_a (by linarith only [ha_le])
        linarith only [hp2_lb, hfrac]
      have hx1_nn : 0 ≤ x 1 + 1 / 100 := by linarith only [(hx 1).1]
      have hx2_nn : 0 ≤ x 2 + 1 / 100 := by linarith only [(hx 2).1]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx1_nn (by linarith only [hp1_le]))
        (mul_nonneg hx2_nn (by linarith only [hp2_le]))
    have hfirst3 : ∀ ap : ℝ, 9 / 2560 ≤ ap → ap ≤ 9 / 10 → a_prev = ap → b_prev = 1 / 100 →
        e3aSeq k = ap / 16 → e3bSeq k = 1 / 100 →
        (x 1 + 1 / 100) * (e3Run.p k 0 1 - p 0 1) ≤
          (x 2 + 1 / 100) * (p 0 2 - e3Run.p k 0 2) := by
      intro ap hap_lb hap_ub hap hbp hak hbk
      have hbud' : Real.log (ap / a) + Real.log ((1 / 100) / b) ≤ Real.log 16 := by
        simpa only [hap, hbp] using hbud0
      have hopt3 := e3_opt_first_three hap_lb hap_ub ha_lb (by linarith only [ha_ub, hap])
        hb_lb (by linarith only [hb_ub, hbp]) (hx 1) (hx 2) hbud'
      have hl : (x 1 + 1 / 100) * (e3Run.p k 0 1 - p 0 1) ≤
          (x 1 + 1 / 100) * ((900000 / 361 : ℝ) * (1 / 100 - b)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith only [(hx 1).1])
        simp only [e3Run, e3pStep, Fin.isValue, one_ne_zero, ↓reduceIte, hbk]
        linarith only [hp1_lb]
      have hr : (x 2 + 1 / 100) * ((10 ^ 8 : ℝ) / (1 - (9 / 10) * a) -
          (10 ^ 8 : ℝ) / (1 - (9 / 10) * (ap / 16))) ≤
          (x 2 + 1 / 100) * (p 0 2 - e3Run.p k 0 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith only [(hx 2).1])
        simp only [e3Run, e3pStep, Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, hak]
        linarith only [hp2_lb]
      exact le_trans hl (le_trans hopt3 hr)
    rcases k with _ | _ | _ | _ | m
    · exact hfirst3 (9 / 10) (by norm_num) (by norm_num)
        (by norm_num [a_prev, δ_prev, e3δLow]) (by norm_num [b_prev, β_prev, e3βHigh])
        (by norm_num [e3aSeq]) (by norm_num [e3bSeq])
    · exact hfirst3 (9 / 160) (by norm_num) (by norm_num)
        (by norm_num [a_prev, δ_prev, e3δStep, e3aSeq])
        (by norm_num [b_prev, β_prev, e3βStep, e3bSeq])
        (by norm_num [e3aSeq]) (by norm_num [e3bSeq])
    · exact hfirst3 (9 / 2560) (by norm_num) (by norm_num)
        (by norm_num [a_prev, δ_prev, e3δStep, e3aSeq])
        (by norm_num [b_prev, β_prev, e3βStep, e3bSeq])
        (by norm_num [e3aSeq]) (by norm_num [e3bSeq])
    · have hap : a_prev = 9 / 40960 := by norm_num [a_prev, δ_prev, e3δStep, e3aSeq]
      have hbp : b_prev = 1 / 100 := by norm_num [b_prev, β_prev, e3βStep, e3bSeq]
      have ha_eq : a = 9 / 40960 := le_antisymm (by linarith only [ha_ub, hap]) ha_lb
      have hb_ge : 1 / 1600 ≤ b := by
        rw [ha_eq, hap, hbp, div_self (by norm_num), Real.log_one, zero_add] at hbud0
        have hb_pos : 0 < b := by linarith only [hb_lb]
        have hle := (Real.log_le_log_iff (div_pos (by norm_num) hb_pos) (by norm_num)).mp hbud0
        rw [div_le_iff₀ hb_pos] at hle
        linarith only [hle]
      exact hcomp_of_le (by norm_num [e3aSeq, ha_eq]) (by norm_num [e3bSeq]; exact hb_ge)
    · have hap : a_prev = 9 / 40960 := by
        simp [a_prev, δ_prev, e3δStep, e3aSeq]
      have ha_eq : a = 9 / 40960 := le_antisymm (by linarith only [ha_ub, hap]) ha_lb
      exact hcomp_of_le (by norm_num [e3aSeq, ha_eq]) (by norm_num [e3bSeq]; exact hb_lb)
  simp only [regRiskBound_def, Fin.sum_univ_three]
  have h0 : e3Run.p k 0 0 * (x 0 + 1 / 100) ≤ p 0 0 * (x 0 + 1 / 100) :=
    mul_le_mul_of_nonneg_right hp0_dom (by linarith only [(hx 0).1])
  linarith only [h0, h12_dom]

/-- Three-node uniform-weight (`W = 1`) closed-loop MPC counterexample (`ι = Fin 3`,
`E = {(0, 1)}`, `L = 1`, `h = 1`, `α = 9 / 10`, `ε = 1 / 100`, `Γ_bar = Real.log 16`,
`Δ_bar = 1`, `c = (100, 1, 10^8)`, `δ_low = (1/10, 1/10, 1/10)`,
`δ_high = (1/10, 1/10, 1 - 9/40960)`, `β_low 0 1 = 1 / 2000`, `β_high 0 1 = 1 / 100`,
`x₀ = (0, 1 / 10000, 0)`) satisfying `IsValidRateBounds`, `SatisfiesAssumption1`,
`SatisfiesAssumption2`, and `IsClosedLoopMpcRun` (`run.p k` optimal at every `k ∈ ℕ`), where
`stabilizationStep = 1` (`K = ⌈Γ_M / Γ̄⌉ = 1`) yet at `k = 1` we have `VecLt 0 (run.x 1)`,
`(run.β 1 0, run.δ 1 0) ∉ stabilizingSet`, and `riskBound (run.p 1) (run.x 1) <
riskBound (run.p 2) (run.x 2)`, refuting both `proof.tex:194` and Theorem 9's risk-bound
decrease (`theory.tex:89`). -/
theorem erratum3_thm1_riskBound_increases_at_K :
    ∃ (E : Finset (Fin 3 × Fin 3)) (W β_low β_high : Fin 3 → Fin 3 → ℝ)
      (δ_low δ_high Δ_bar c x₀ : Fin 3 → ℝ) (h α ε Γ_bar : ℝ)
      (run : ClosedLoopMpcRun (Fin 3)),
      E = {(0, 1)} ∧
      (∀ e ∈ E, e.1 ≠ e.2) ∧
      (∀ i j, W i j = 1) ∧
      h = 1 ∧ α = 9 / 10 ∧ ε = 1 / 100 ∧ Γ_bar = Real.log 16 ∧
      (∀ i, 0 < c i) ∧
      0 < α ∧ α ≤ 1 ∧ 0 < ε ∧ 0 < Γ_bar ∧
      IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar ∧
      SatisfiesAssumption1 E h β_high δ_low α ∧
      SatisfiesAssumption2 E β_low β_high δ_low δ_high c ∧
      (∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar 1 β_high δ_low x₀ run ∧
      stabilizationStep E W Δ_bar β_low β_high δ_low δ_high c Γ_bar = 1 ∧
      VecLt 0 (run.x 1) ∧
      (run.β 1 0, run.δ 1 0) ∉ stabilizingSet E β_low β_high δ_low δ_high c ∧
      riskBound (run.p 1) (run.x 1) < riskBound (run.p 2) (run.x 2) := by
  have hx0_mem : ∀ i : Fin 3, e3x0 i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num [e3x0]
  have hrun : IsClosedLoopMpcRun e3E 1 e3W e3ΔBar e3βLow e3δHigh e3c (9 / 10) (1 / 100)
      (Real.log 16) 1 e3βHigh e3δLow e3x0 e3Run :=
    (isClosedLoopMpcRun_iff e3E 1 e3W e3ΔBar e3βLow e3δHigh e3c (9 / 10) (1 / 100)
      (Real.log 16) 1 e3βHigh e3δLow e3x0 e3Run).mpr
      ⟨nlTraj_zero _ _ _ _ _, fun k ↦ nlTraj_succ _ _ _ _ _ k, fun k ↦ e3_step_optimal k
        (fun i ↦ nlTraj_mem_unitCube e3_E_loopless e3_valid e3_step_adm hx0_mem k i)⟩
  have hx1_0 : e3Run.x 1 0 = 1 / 1000000 := by
    change nlTraj e3E 1 e3βStep e3δStep e3x0 1 0 = 1 / 1000000
    rw [nlTraj_succ, nlTraj_zero, nlStep_apply e3_E_loopless]
    simp [e3E, e3βStep, e3δStep, e3bSeq, e3x0]
    norm_num
  have hx1_1 : e3Run.x 1 1 = 9 / 100000 := by
    change nlTraj e3E 1 e3βStep e3δStep e3x0 1 1 = 9 / 100000
    rw [nlTraj_succ, nlTraj_zero, nlStep_apply e3_E_loopless]
    simp [e3E, e3δStep, e3x0]
    norm_num
  have hx1_2 : e3Run.x 1 2 = 0 := by
    change nlTraj e3E 1 e3βStep e3δStep e3x0 1 2 = 0
    rw [nlTraj_succ, nlTraj_zero, nlStep_apply e3_E_loopless]
    simp [e3E, e3δStep, e3x0]
  have hx2_0 : e3Run.x 2 0 = 17999991 / 10000000000000 := by
    change nlTraj e3E 1 e3βStep e3δStep e3x0 2 0 = 17999991 / 10000000000000
    rw [nlTraj_succ, nlStep_apply e3_E_loopless]
    change (1 - 1 * e3δStep 1 0) * e3Run.x 1 0 + (1 - e3Run.x 1 0) *
      (1 * ∑ j : Fin 3, @ite _ ((0, j) ∈ e3E) (Classical.propDecidable _)
        (e3βStep 1 0 j * e3Run.x 1 j) 0) = _
    simp only [Fin.sum_univ_three, e3E, Finset.mem_singleton, Prod.mk.injEq,
      e3βStep, e3δStep, e3bSeq, hx1_0, hx1_1]
    norm_num
  have hx2_1 : e3Run.x 2 1 = 81 / 1000000 := by
    change nlTraj e3E 1 e3βStep e3δStep e3x0 2 1 = 81 / 1000000
    rw [nlTraj_succ, nlStep_apply e3_E_loopless]
    change (1 - 1 * e3δStep 1 1) * e3Run.x 1 1 + (1 - e3Run.x 1 1) *
      (1 * ∑ j : Fin 3, @ite _ ((1, j) ∈ e3E) (Classical.propDecidable _)
        (e3βStep 1 1 j * e3Run.x 1 j) 0) = _
    simp only [Fin.sum_univ_three, e3E, Finset.mem_singleton, Prod.mk.injEq,
      e3βStep, e3δStep, hx1_1]
    norm_num
  have hx2_2 : e3Run.x 2 2 = 0 := by
    change nlTraj e3E 1 e3βStep e3δStep e3x0 2 2 = 0
    rw [nlTraj_succ, nlStep_apply e3_E_loopless]
    change (1 - 1 * e3δStep 1 2) * e3Run.x 1 2 + (1 - e3Run.x 1 2) *
      (1 * ∑ j : Fin 3, @ite _ ((2, j) ∈ e3E) (Classical.propDecidable _)
        (e3βStep 1 2 j * e3Run.x 1 j) 0) = _
    simp only [Fin.sum_univ_three, e3E, Finset.mem_singleton, Prod.mk.injEq, hx1_2]
    norm_num
  have hx1_pos : VecLt 0 (e3Run.x 1) := by
    refine ⟨fun i ↦ ?_, ⟨0, by change 0 < e3Run.x 1 0; rw [hx1_0]; norm_num⟩⟩
    fin_cases i
    · change 0 ≤ e3Run.x 1 0; rw [hx1_0]; norm_num
    · change 0 ≤ e3Run.x 1 1; rw [hx1_1]; norm_num
    · change 0 ≤ e3Run.x 1 2; rw [hx1_2]
  have hnot_mem : (e3Run.β 1 0, e3Run.δ 1 0) ∉
      stabilizingSet e3E e3βLow e3βHigh e3δLow e3δHigh e3c := by
    intro hmem
    have h1 := (mem_stabilizingSet_iff.mp hmem).2 1
    simp only [Fin.sum_univ_three, e3Run, e3βStep, e3δStep, e3bSeq] at h1
    norm_num [e3c] at h1
  have hrb_inc : riskBound (e3Run.p 1) (e3Run.x 1) < riskBound (e3Run.p 2) (e3Run.x 2) := by
    simp only [riskBound_def, Fin.sum_univ_three, hx1_0, hx1_1, hx1_2, hx2_0, hx2_1, hx2_2]
    simp only [e3Run, e3pStep, e3bSeq, Fin.isValue]
    norm_num
  refine ⟨e3E, e3W, e3βLow, e3βHigh, e3δLow, e3δHigh, e3ΔBar, e3c, e3x0,
    1, 9 / 10, 1 / 100, Real.log 16, e3Run,
    rfl, e3_E_loopless, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl,
    fun i ↦ by fin_cases i <;> norm_num [e3c],
    by norm_num, by norm_num, by norm_num, Real.log_pos (by norm_num),
    e3_valid, e3_asmp1, e3_asmp2, hx0_mem, hrun, e3_stabilizationStep,
    hx1_pos, hnot_mem, hrb_inc⟩

end Erratum3ResourceThreshold

end Papers.arxiv_2210_15798
