module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Kaan Topaloglu, Banu Kabakulak, "A
   Two-Phase Method for Production Planning and Machine Speed Optimization Problem",
   arXiv:2205.07524 (v1), https://arxiv.org/abs/2205.07524. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_07524.Subproblems

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Section 3.2 (Part 2): Algorithm 1 (*Two-Phase* Heuristic), Monotone Descent, and Complexity

This module formalizes Algorithm 1 (*Two-Phase* Heuristic), its monotone objective descent,
fixed-point termination, and $\mathcal{O}((\mathrm{SP}_1 + \mathrm{SP}_2) T_{\max})$ runtime
complexity from Section 3.2 of Mustafa Kaan Topaloglu and Banu Kabakulak, *A Two-Phase Method
for Production Planning and Machine Speed Optimization Problem* (`arXiv:2205.07524v1`):

* **Monotone Descent (`twoPhase_cycle_objective_le`, `twoPhaseIter_feasible_and_objective_le`)**:
  every $\text{SP}_1 \to \text{SP}_2$ cycle produces a feasible solution of the full nonlinear
  LSMS model with monotonically non-increasing objective value $z$; by induction, any bounded
  iteration sequence starting from a feasible LSMS schedule stays feasible and non-increasing.
* **Algorithm 1 Execution (`initialSpeed`, `twoPhaseStep`, `twoPhaseIter`, `twoPhaseRun`)**:
  initialization $\hat{v}_{mt} \leftarrow v_m^{\min}$ (Step 1), alternating $\text{SP}_1$/
  $\text{SP}_2$ cycles, fixed-point early termination (`twoPhaseIter_eq_of_fixedPoint`), and
  the literal Steps 9–15 branching rule (`algorithm1LiteralLoopNext`, whose inverted boolean
  condition is analyzed in `SourceDiscrepancies.lean`; see `README.md#formalization-notes`).
* **Cycle Count and $\mathcal{O}((\mathrm{SP}_1 + \mathrm{SP}_2) T_{\max})$ Complexity
  (`twoPhaseCycles`, `twoPhaseCost`, `twoPhaseCost_le`, `isBigO_twoPhaseCost`)**: exact count of
  executed cycles within budget $T_{\max}$ and formal `Asymptotics.IsBigO` bound matching
  Section 3.2 (`main.tex:410`).

## Main declarations

* `Papers.arxiv_2205_07524.twoPhase_cycle_objective_le`,
  `Papers.arxiv_2205_07524.twoPhaseIter_feasible_and_objective_le`.
* `Papers.arxiv_2205_07524.initialSpeed`,
  `Papers.arxiv_2205_07524.satisfiesSpeedBounds_initialSpeed`,
  `Papers.arxiv_2205_07524.twoPhaseStep`, `Papers.arxiv_2205_07524.twoPhaseIter`,
  `Papers.arxiv_2205_07524.twoPhaseRun`,
  `Papers.arxiv_2205_07524.twoPhaseIter_eq_of_fixedPoint`.
* `Papers.arxiv_2205_07524.twoPhaseCycles`, `Papers.arxiv_2205_07524.twoPhaseCycles_le`,
  `Papers.arxiv_2205_07524.twoPhaseCost`, `Papers.arxiv_2205_07524.twoPhaseCost_le`,
  `Papers.arxiv_2205_07524.isBigO_twoPhaseCost`.
* `Papers.arxiv_2205_07524.algorithm1LiteralLoopNext`.

## Source correspondence

* Section 3.2, Algorithm 1 & Figure 3 (, `main.tex:374-418`): Two-Phase
  alternating minimization cycle, initial state $\hat{v}_{mt} \leftarrow v_m^{\min}$, stopping
  rule, monotone descent, and $\mathcal{O}((\mathrm{SP}_1 + \mathrm{SP}_2) T_{\max})$
  complexity (`main.tex:410`).

## Formalization Notes

* Steps 9–15 of Algorithm 1 (`main.tex:395-402`) and the accompanying prose (`main.tex:374`)
  invert the loop continuation condition (setting `loop ← false` when variables change and
  continuing when unchanged). `twoPhaseIter` implements the intended fixed-point stopping rule,
  while `algorithm1LiteralLoopNext` records the literal branching logic analyzed in
  `SourceDiscrepancies.lean` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2205_07524

variable {T : ℕ}

/-- Monotone cost descent across one complete cycle ($\text{SP}_1$ followed by $\text{SP}_2$) of
the Two-Phase heuristic: if `x₁ = (y₁, s₁, u₁)` is feasible for $\text{SP}_1(v_0)$ with
objective at most that of `(y₀, s₀, u₀)`, and `x₂ = (v₁, s₂, u₂)` is feasible for
$\text{SP}_2(y₁)$ with objective at most that of `(v₀, s₁, u₁)`, then the updated solution
`⟨y₁, s₂, u₂, v₁⟩` is feasible for the full nonlinear LSMS model and achieves a monotonically
non-increasing objective value $z$. -/
theorem twoPhase_cycle_objective_le (P : LSMSParams T)
    (sol₀ : LSMSSolution T)
    (x₁ : SP1Vars T) (x₂ : SP2Vars T)
    (hSP1Feas : IsSP1Feasible P sol₀.v x₁)
    (hSP1Opt : sp1Objective P sol₀.v x₁ ≤ sp1Objective P sol₀.v (sol₀.y, sol₀.s, sol₀.u))
    (hSP2Feas : IsSP2Feasible P x₁.1 x₂)
    (hSP2Opt : sp2Objective P x₁.1 x₂ ≤ sp2Objective P x₁.1 (sol₀.v, x₁.2.1, x₁.2.2)) :
    IsLSMSFeasible P ⟨x₁.1, x₂.2.1, x₂.2.2, x₂.1⟩ ∧
      lsmsObjective P ⟨x₁.1, x₂.2.1, x₂.2.2, x₂.1⟩ ≤
        lsmsObjective P ⟨x₁.1, x₁.2.1, x₁.2.2, sol₀.v⟩ ∧
      lsmsObjective P ⟨x₁.1, x₁.2.1, x₁.2.2, sol₀.v⟩ ≤ lsmsObjective P sol₀ := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hSP2Feas.1, hSP1Feas.2.1, hSP1Feas.2.2.1, hSP2Feas.2.1, hSP2Feas.2.2.1,
      hSP2Feas.2.2.2.1, hSP2Feas.2.2.2.2.1, hSP2Feas.2.2.2.2.2.1, hSP2Feas.2.2.2.2.2.2.1,
      hSP2Feas.2.2.2.2.2.2.2.1, ⟨hSP1Feas.2.2.2.2.2.2.2.2.2.1, hSP2Feas.2.2.2.2.2.2.2.2.1,
      hSP2Feas.2.2.2.2.2.2.2.2.2⟩⟩
  · simpa only [sp2Objective_eq_lsmsObjective] using hSP2Opt
  · simpa only [sp1Objective_eq_lsmsObjective] using hSP1Opt

/-- Initial unit processing time schedule $\hat{v}_{mt} \leftarrow v_m^{\min}$ in Step 1 of
Algorithm 1 (*Two-Phase*): all machines start at their fastest operating speed (smallest unit
processing time $v_m^{\min}$). -/
def initialSpeed (P : LSMSParams T) : MachineIdx → Fin T → ℝ :=
  fun m _ ↦ P.vMin m

@[simp]
lemma initialSpeed_apply (P : LSMSParams T) (m : MachineIdx) (t : Fin T) :
    initialSpeed P m t = P.vMin m := rfl

/-- If $v_m^{\min} \le v_m^{\max}$ for all machines $m \in \mathbf{M}$, the initial speed
schedule `initialSpeed P` satisfies the processing time bounds (8). -/
theorem satisfiesSpeedBounds_initialSpeed (P : LSMSParams T)
    (hBnd : ∀ m, P.vMin m ≤ P.vMax m) :
    SatisfiesSpeedBounds P (initialSpeed P) := by
  intro m t
  exact ⟨le_rfl, hBnd m⟩

/-- One cycle of Algorithm 1 (*Two-Phase*) given step solvers `sp1Solve` and `sp2Solve` for
$\text{SP}_1$ and $\text{SP}_2$: first execute $\text{SP}_1$ at the current unit processing times
$\hat{v}_{mt}$ to obtain $\hat{y}_{imt}$, then execute $\text{SP}_2$ at $\hat{y}_{imt}$ to obtain
updated $(v_{mt}, s_{it}, u_{it})$. -/
def twoPhaseStep
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (vHat : MachineIdx → Fin T → ℝ) : LSMSSolution T :=
  let x₁ := sp1Solve vHat
  let x₂ := sp2Solve x₁.1
  ⟨x₁.1, x₂.2.1, x₂.2.2, x₂.1⟩

lemma twoPhaseStep_def
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (vHat : MachineIdx → Fin T → ℝ) :
    twoPhaseStep sp1Solve sp2Solve vHat =
      ⟨(sp1Solve vHat).1, (sp2Solve (sp1Solve vHat).1).2.1,
        (sp2Solve (sp1Solve vHat).1).2.2, (sp2Solve (sp1Solve vHat).1).1⟩ := rfl

/-- Bounded-iteration execution of Algorithm 1 (*Two-Phase*) for at most `fuel` cycles,
terminating early as soon as two consecutive cycles produce identical decision variables
$(y_{imt}, s_{it}, u_{it}, v_{mt})$. -/
noncomputable def twoPhaseIter
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T) :
    ℕ → LSMSSolution T → LSMSSolution T
  | 0, prev => prev
  | k + 1, prev =>
    let _ : DecidableEq (LSMSSolution T) := Classical.decEq _
    let next := twoPhaseStep sp1Solve sp2Solve prev.v
    if next = prev then next
    else twoPhaseIter sp1Solve sp2Solve k next

/-- Full entry-point execution of Algorithm 1 (*Two-Phase*) starting from Step 1's initial speed
schedule $\hat{v}_{mt} \leftarrow v_m^{\min}$ (`initialSpeed P`) for at most `Tmax + 1` cycles:
executes the first cycle from `initialSpeed P`, then iterates up to `Tmax` refinement cycles. -/
noncomputable def twoPhaseRun (P : LSMSParams T)
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (Tmax : ℕ) : LSMSSolution T :=
  twoPhaseIter sp1Solve sp2Solve Tmax (twoPhaseStep sp1Solve sp2Solve (initialSpeed P))

lemma twoPhaseRun_def (P : LSMSParams T)
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (Tmax : ℕ) :
    twoPhaseRun P sp1Solve sp2Solve Tmax =
      twoPhaseIter sp1Solve sp2Solve Tmax (twoPhaseStep sp1Solve sp2Solve (initialSpeed P)) := rfl

/-- If `cur` is a fixed point of `twoPhaseStep sp1Solve sp2Solve` (`twoPhaseStep ... cur.v = cur`),
then `twoPhaseIter` terminates immediately at `cur` for any positive iteration budget. -/
theorem twoPhaseIter_eq_of_fixedPoint
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (k : ℕ) (cur : LSMSSolution T)
    (hFix : twoPhaseStep sp1Solve sp2Solve cur.v = cur) :
    twoPhaseIter sp1Solve sp2Solve (k + 1) cur = cur := by
  simp [twoPhaseIter, hFix]

/-- Multi-iteration feasibility and monotone objective descent for Algorithm 1 (*Two-Phase*):
whenever `sp1Solve` and `sp2Solve` return feasible global minimizers on nonempty subproblems
(whose existence is guaranteed by `exists_isMinOn_sp1Objective` and
`exists_isMinOn_sp2Objective`), every bounded run `twoPhaseIter sp1Solve sp2Solve k sol₀` from a
feasible LSMS schedule `sol₀` remains feasible for the full nonlinear LSMS model and has
objective value at most `lsmsObjective P sol₀`. -/
theorem twoPhaseIter_feasible_and_objective_le (P : LSMSParams T)
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (hSP1 : ∀ vHat, (sp1FeasibleSet P vHat).Nonempty →
      IsSP1Feasible P vHat (sp1Solve vHat) ∧
        ∀ x, IsSP1Feasible P vHat x → sp1Objective P vHat (sp1Solve vHat) ≤ sp1Objective P vHat x)
    (hSP2 : ∀ yHat, (sp2FeasibleSet P yHat).Nonempty →
      IsSP2Feasible P yHat (sp2Solve yHat) ∧
        ∀ x, IsSP2Feasible P yHat x → sp2Objective P yHat (sp2Solve yHat) ≤ sp2Objective P yHat x)
    (k : ℕ) (sol₀ : LSMSSolution T) (hFeas₀ : IsLSMSFeasible P sol₀) :
    IsLSMSFeasible P (twoPhaseIter sp1Solve sp2Solve k sol₀) ∧
      lsmsObjective P (twoPhaseIter sp1Solve sp2Solve k sol₀) ≤ lsmsObjective P sol₀ := by
  induction k generalizing sol₀ with
  | zero => exact ⟨hFeas₀, le_rfl⟩
  | succ k ih =>
    have hSP1In : IsSP1Feasible P sol₀.v (sol₀.y, sol₀.s, sol₀.u) :=
      (isLSMSFeasible_iff_sp1_and_speedBounds P sol₀).mp hFeas₀ |>.1
    have hSpeed₀ : SatisfiesSpeedBounds P sol₀.v :=
      (isLSMSFeasible_iff_sp1_and_speedBounds P sol₀).mp hFeas₀ |>.2
    obtain ⟨h1Feas, h1Opt⟩ := hSP1 sol₀.v ⟨(sol₀.y, sol₀.s, sol₀.u), hSP1In⟩
    have hSP2In : IsSP2Feasible P (sp1Solve sol₀.v).1
        (sol₀.v, (sp1Solve sol₀.v).2.1, (sp1Solve sol₀.v).2.2) := by
      have hMid : IsLSMSFeasible P ⟨(sp1Solve sol₀.v).1, (sp1Solve sol₀.v).2.1,
          (sp1Solve sol₀.v).2.2, sol₀.v⟩ :=
        (isLSMSFeasible_iff_sp1_and_speedBounds P _).mpr ⟨h1Feas, hSpeed₀⟩
      exact (isLSMSFeasible_iff_sp1_and_sp2 P _).mp hMid |>.2
    obtain ⟨h2Feas, h2Opt⟩ := hSP2 (sp1Solve sol₀.v).1 ⟨_, hSP2In⟩
    have hStep := twoPhase_cycle_objective_le P sol₀ (sp1Solve sol₀.v)
      (sp2Solve (sp1Solve sol₀.v).1) h1Feas (h1Opt _ hSP1In) h2Feas (h2Opt _ hSP2In)
    have hNextFeas : IsLSMSFeasible P (twoPhaseStep sp1Solve sp2Solve sol₀.v) := hStep.1
    have hNextLe : lsmsObjective P (twoPhaseStep sp1Solve sp2Solve sol₀.v) ≤
        lsmsObjective P sol₀ := le_trans hStep.2.1 hStep.2.2
    simp only [twoPhaseIter]
    split_ifs with hEq
    · exact ⟨hNextFeas, hNextLe⟩
    · obtain ⟨hFinFeas, hFinLe⟩ := ih (twoPhaseStep sp1Solve sp2Solve sol₀.v) hNextFeas
      exact ⟨hFinFeas, le_trans hFinLe hNextLe⟩

/-- Exact number of $\text{SP}_1 \to \text{SP}_2$ cycles executed by `twoPhaseIter` within an
iteration limit `Tmax`, stopping early upon reaching a fixed point. -/
noncomputable def twoPhaseCycles
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T) :
    ℕ → LSMSSolution T → ℕ
  | 0, _ => 0
  | k + 1, prev =>
    let _ : DecidableEq (LSMSSolution T) := Classical.decEq _
    let next := twoPhaseStep sp1Solve sp2Solve prev.v
    if next = prev then 1
    else 1 + twoPhaseCycles sp1Solve sp2Solve k next

/-- The number of cycles executed by `twoPhaseIter` never exceeds the iteration limit `Tmax`. -/
theorem twoPhaseCycles_le
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (Tmax : ℕ) (sol₀ : LSMSSolution T) :
    twoPhaseCycles sp1Solve sp2Solve Tmax sol₀ ≤ Tmax := by
  induction Tmax generalizing sol₀ with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [twoPhaseCycles]
    split_ifs
    · exact Nat.succ_le_succ (Nat.zero_le k)
    · have hk := ih (twoPhaseStep sp1Solve sp2Solve sol₀.v)
      omega

/-- At a fixed point, `twoPhaseIter` executes exactly one cycle under any positive iteration
limit. -/
theorem twoPhaseCycles_eq_one_of_fixedPoint
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (k : ℕ) (cur : LSMSSolution T)
    (hFix : twoPhaseStep sp1Solve sp2Solve cur.v = cur) :
    twoPhaseCycles sp1Solve sp2Solve (k + 1) cur = 1 := by
  simp [twoPhaseCycles, hFix]

/-- Total computational work of `twoPhaseIter` when one call to $\text{SP}_1$ costs `cSP1` and
one call to $\text{SP}_2$ costs `cSP2`. -/
noncomputable def twoPhaseCost
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (cSP1 cSP2 Tmax : ℕ) (sol₀ : LSMSSolution T) : ℕ :=
  (cSP1 + cSP2) * twoPhaseCycles sp1Solve sp2Solve Tmax sol₀

/-- Deterministic runtime bound for Algorithm 1 (*Two-Phase*, Section 3.2, `main.tex:410`): the
total cost across all executed cycles up to budget `Tmax` is at most
`(cSP1 + cSP2) * Tmax`. -/
theorem twoPhaseCost_le
    (sp1Solve : (MachineIdx → Fin T → ℝ) → SP1Vars T)
    (sp2Solve : (ProductIdx → MachineIdx → Fin T → ℝ) → SP2Vars T)
    (cSP1 cSP2 Tmax : ℕ) (sol₀ : LSMSSolution T) :
    twoPhaseCost sp1Solve sp2Solve cSP1 cSP2 Tmax sol₀ ≤ (cSP1 + cSP2) * Tmax :=
  Nat.mul_le_mul_left (cSP1 + cSP2) (twoPhaseCycles_le sp1Solve sp2Solve Tmax sol₀)

/-- Asymptotic time complexity bound $\mathcal{O}((\mathrm{SP}_1 + \mathrm{SP}_2) T_{\max})$
stated at the end of Section 3.2 (`main.tex:410`): across any parameterized family of instances
along any filter `l`, the executed cost `twoPhaseCost` of Algorithm 1 is bounded in the
`Asymptotics.IsBigO` sense by `(cSP1 + cSP2) * Tmax`. -/
theorem isBigO_twoPhaseCost {α : Type*} (l : Filter α)
    (H : α → ℕ)
    (sp1Solve : ∀ a, (MachineIdx → Fin (H a) → ℝ) → SP1Vars (H a))
    (sp2Solve : ∀ a, (ProductIdx → MachineIdx → Fin (H a) → ℝ) → SP2Vars (H a))
    (cSP1 cSP2 Tmax : α → ℕ)
    (sol₀ : ∀ a, LSMSSolution (H a)) :
    (fun a ↦ (twoPhaseCost (sp1Solve a) (sp2Solve a) (cSP1 a) (cSP2 a) (Tmax a) (sol₀ a) : ℝ))
      =O[l]
    (fun a ↦ (((cSP1 a + cSP2 a) * Tmax a : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  refine Filter.Eventually.of_forall fun a ↦ ?_
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast twoPhaseCost_le (sp1Solve a) (sp2Solve a) (cSP1 a) (cSP2 a) (Tmax a) (sol₀ a)

/-- Literal loop-continuation boolean produced by Steps 9–15 of Algorithm 1 (`main.tex:395-402`),
given `changed : Bool` indicating whether any decision variable $(y, v, s, u)$ changed in the
current cycle: Steps 9–11 set `condition := changed`, Step 13 continues (`loop := true`) when
`condition = false`, and Step 14 terminates (`loop := false`) when `condition = true`. -/
def algorithm1LiteralLoopNext (changed : Bool) : Bool :=
  let condition := changed
  if !condition then true else false

lemma algorithm1LiteralLoopNext_def (changed : Bool) :
    algorithm1LiteralLoopNext changed = (if !changed then true else false) := rfl

end Papers.arxiv_2205_07524

end
