module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v2), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2208_06444.SubproblemAndAlgorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Successive Linear Relaxation (SLR) Algorithm, Convergence, and Complexity

This module formalizes under standard Lean axioms Algorithm 1 (the Successive Linear Relaxation
method), trace-level and constructive total termination, exact soundness and relaxed-lower
optimality, the worst-case iteration complexity bound, the optimality erratum counterexample, and a
non-vacuous execution witness on the multivariate mixed-integer benchmark MINLP.

## Main declarations

* `Papers.arxiv_2208_06444.AlgState`, `Papers.arxiv_2208_06444.AlgOutcome`,
  `Papers.arxiv_2208_06444.initAlgState`, `Papers.arxiv_2208_06444.stepAlgState`,
  `Papers.arxiv_2208_06444.IsValidAlgStep`, `Papers.arxiv_2208_06444.IsValidOptAlgStep`,
  `Papers.arxiv_2208_06444.IsAlgTerminal`, `Papers.arxiv_2208_06444.IsAlgBoxCover`:
  algorithm partition state, outcomes, step transitions, termination criteria, and box-cover
  invariance.
* `Papers.arxiv_2208_06444.worstCaseSubdivisions`,
  `Papers.arxiv_2208_06444.worstCaseIterBound`,
  `Papers.arxiv_2208_06444.worstCaseSubdivisions_anti`,
  `Papers.arxiv_2208_06444.worstCaseIterBound_anti`,
  `Papers.arxiv_2208_06444.worstCaseIterBound_half_le`,
  `Papers.arxiv_2208_06444.algTrace_step_le_worstCaseIterBound`,
  `Papers.arxiv_2208_06444.validAlgTrace_convergence_and_bound`: universal finite termination,
  worst-case iteration bound for all valid execution traces, and minimality of the worst-case
  iteration bound at $\lambda = 1 / 2$.
* `Papers.arxiv_2208_06444.step_or_terminal_of_isAlgBoxCover`,
  `Papers.arxiv_2208_06444.exists_validOptAlgTrace_terminates`,
  `Papers.arxiv_2208_06444.algRun`, `Papers.arxiv_2208_06444.algRun_spec`,
  `Papers.arxiv_2208_06444.IsRelaxedLowerOptimal.objective_sandwich`: constructive total
  execution of Algorithm 1 and two-sided objective bounds.
* `Papers.arxiv_2208_06444.erratum2MINLP`,
  `Papers.arxiv_2208_06444.erratum2_counterexample_not_isApproxGlobalOptimal`,
  `Papers.arxiv_2208_06444.benchmarkMINLP_algRun_nonvacuous`: optimality erratum counterexample
  and non-vacuous benchmark execution witness.

## Source correspondence

* Section 3.3 (Algorithm 1 `\label{alg:mult-method}`, Theorem 3.6
  `\label{thm:mult-method-convergence}`, Theorem 3.7 `\label{thm:iterations-worst-case}`,
  Remark 3.8):
  `AlgState`, `AlgOutcome`, `IsValidAlgStep`, `IsValidOptAlgStep`, `IsAlgTerminal`,
  `IsAlgBoxCover.isAlgBoxCover`, `worstCaseSubdivisions`, `worstCaseIterBound`,
  `worstCaseSubdivisions_anti`, `worstCaseIterBound_anti`, `worstCaseIterBound_half_le`,
  `algTrace_step_le_worstCaseIterBound`, `validAlgTrace_convergence_and_bound`,
  `isAlgTerminal_sound`, `exists_validOptAlgTrace_terminates`, `algRun`, `algRun_spec`.

## Formalization Notes

In `arXiv:2208.06444v2`, Section 2 (`problem-definition.tex`, lines 60–61) defines an "approximate
global optimal solution" as a global minimizer of the $\varepsilon$-relaxed problem `(2)`
(`IsApproxGlobalOptimal`), while Theorem 3.6 (`algorithm.tex`, lines 412–419) asserts that
Algorithm 1 returns an approximate global optimal solution upon termination. Because the master
problem relaxes the exact graph rather than the $\pm \varepsilon$-band around the graph, Algorithm 1
can terminate at iteration $0$ with an $\varepsilon$-feasible point that lower-bounds all exact
feasible points (`IsRelaxedLowerOptimal`) yet has strictly larger objective value than another
$\varepsilon$-feasible point (`erratum2_counterexample_not_isApproxGlobalOptimal`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

open Matrix

/-! ### SLR algorithm execution traces, termination, and worst-case iteration complexity -/

section Algorithm

variable {n m q p : ℕ}

/-- Box-partition state of the successive linear relaxation (SLR) algorithm at a given iteration:
box counts `J i` and coordinate endpoint pairs `boxes i j` for each nonlinearity `i : Fin p`. -/
structure AlgState (P : MINLPData n m q p) where
  /-- Number of boxes $|J_i^k|$ in the partition of $f_i$'s domain. -/
  J : Fin p → ℕ
  /-- Lower and upper endpoints $(\underline{v}_i^k(j), \overline{v}_i^k(j))$ of each box. -/
  boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)

/-- Terminal return value of the successive linear relaxation (SLR) algorithm: either an indication
of MINLP infeasibility or an $\varepsilon$-feasible solution vector. -/
inductive AlgOutcome (n m : ℕ) where
  | infeasible : AlgOutcome n m
  | solution (x : Fin n ⊕ Fin m → ℝ) : AlgOutcome n m

/-- Initial box state $\mathcal{B}_i^0 = \{B(\underline{x}_{I_i}, \overline{x}_{I_i})\}$ at
iteration $k = 0$. -/
def initAlgState (P : MINLPData n m q p) : AlgState P where
  J := fun _ ↦ 1
  boxes := fun i _ ↦ (projArgs (P.argIndices i) P.xLb, projArgs (P.argIndices i) P.xUb)

/-- Deterministic box-state update in a non-terminal iteration given master iterate `xk`, active
box indices `jSel`, and subproblem splitting candidate `xTilde`. -/
noncomputable def stepAlgState (P : MINLPData n m q p) (ε : ℝ) (s : AlgState P)
    (xk : Fin n ⊕ Fin m → ℝ) (jSel : (i : Fin p) → Fin (s.J i))
    (xTilde : Fin n ⊕ Fin m → ℝ) : AlgState P :=
  let J' : Fin p → ℕ := fun i ↦
    if ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| then
      s.J i - 1 + 2 ^ Fintype.card (P.argIndices i)
    else s.J i
  { J := J'
    boxes := fun i k ↦
      if h : ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| then
        refineBoxes (s.boxes i) (jSel i) (projArgs (P.argIndices i) xTilde)
          (Fin.cast (ite_eq_left h) k)
      else s.boxes i (Fin.cast (ite_eq_right h) k) }

private theorem stepAlgState_boxes_of_le {P : MINLPData n m q p} {ε : ℝ} (s : AlgState P)
    (xk : Fin n ⊕ Fin m → ℝ) (jSel : (i : Fin p) → Fin (s.J i)) (xTilde : Fin n ⊕ Fin m → ℝ)
    {i : Fin p}
    (hLe : |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| ≤ ε) :
    ∃ hJ : (stepAlgState P ε s xk jSel xTilde).J i = s.J i,
      ∀ k : Fin ((stepAlgState P ε s xk jSel xTilde).J i),
        (stepAlgState P ε s xk jSel xTilde).boxes i k = s.boxes i (Fin.cast hJ k) := by
  have hNot : ¬ ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| :=
    not_lt.mpr hLe
  refine ⟨ite_eq_right hNot, fun k ↦ ?_⟩
  dsimp only [stepAlgState]; rw [dite_eq_right hNot]

private theorem stepAlgState_boxes_of_gt {P : MINLPData n m q p} {ε : ℝ} (s : AlgState P)
    (xk : Fin n ⊕ Fin m → ℝ) (jSel : (i : Fin p) → Fin (s.J i)) (xTilde : Fin n ⊕ Fin m → ℝ)
    {i : Fin p}
    (hGt : ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|) :
    ∃ hJ : (stepAlgState P ε s xk jSel xTilde).J i =
        s.J i - 1 + 2 ^ Fintype.card (P.argIndices i),
      ∀ k : Fin ((stepAlgState P ε s xk jSel xTilde).J i),
        (stepAlgState P ε s xk jSel xTilde).boxes i k =
          refineBoxes (s.boxes i) (jSel i) (projArgs (P.argIndices i) xTilde) (Fin.cast hJ k) := by
  refine ⟨ite_eq_left hGt, fun k ↦ ?_⟩
  dsimp only [stepAlgState]; rw [dite_eq_left hGt]

/-- Valid non-terminal iteration transition of the successive linear relaxation (SLR) algorithm
using any feasible subproblem point `xTilde`. -/
def IsValidAlgStep (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ)
    (s₁ s₂ : AlgState P) : Prop :=
  ∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s₁.J s₁.boxes xk ∧
    (∃ i : Fin p, ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|) ∧
    ∃ jSel : (i : Fin p) → Fin (s₁.J i),
      (∀ i : Fin p, projAll (P.argIndices i) (P.rhsIndex i) xk ∈
        omegaBox (P.nonlin i) (N i) (P.lipConst i)
          (s₁.boxes i (jSel i)).1 (s₁.boxes i (jSel i)).2) ∧
      ∃ xTilde : Fin n ⊕ Fin m → ℝ, IsSubproblemFeasible P N lam s₁.J s₁.boxes jSel xTilde ∧
        s₂ = stepAlgState P ε s₁ xk jSel xTilde

theorem isValidAlgStep_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ)
    (s₁ s₂ : AlgState P) : IsValidAlgStep P N lam ε s₁ s₂ =
      (∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s₁.J s₁.boxes xk ∧
        (∃ i : Fin p, ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|) ∧
        ∃ jSel : (i : Fin p) → Fin (s₁.J i),
          (∀ i : Fin p, projAll (P.argIndices i) (P.rhsIndex i) xk ∈
            omegaBox (P.nonlin i) (N i) (P.lipConst i)
              (s₁.boxes i (jSel i)).1 (s₁.boxes i (jSel i)).2) ∧
          ∃ xTilde : Fin n ⊕ Fin m → ℝ, IsSubproblemFeasible P N lam s₁.J s₁.boxes jSel xTilde ∧
            s₂ = stepAlgState P ε s₁ xk jSel xTilde) := rfl
@[simp, grind =] theorem isValidAlgStep_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ} {s₁ s₂ : AlgState P} :
    IsValidAlgStep P N lam ε s₁ s₂ ↔
      ∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s₁.J s₁.boxes xk ∧
        (∃ i : Fin p, ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|) ∧
        ∃ jSel : (i : Fin p) → Fin (s₁.J i),
          (∀ i : Fin p, projAll (P.argIndices i) (P.rhsIndex i) xk ∈
            omegaBox (P.nonlin i) (N i) (P.lipConst i)
              (s₁.boxes i (jSel i)).1 (s₁.boxes i (jSel i)).2) ∧
          ∃ xTilde : Fin n ⊕ Fin m → ℝ, IsSubproblemFeasible P N lam s₁.J s₁.boxes jSel xTilde ∧
            s₂ = stepAlgState P ε s₁ xk jSel xTilde := Iff.rfl

/-- Stricter non-terminal iteration transition of the successive linear relaxation (SLR) algorithm
solving the subproblem to global optimality (`IsSubproblemOptimal`). -/
def IsValidOptAlgStep (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ)
    (s₁ s₂ : AlgState P) : Prop :=
  ∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s₁.J s₁.boxes xk ∧
    (∃ i : Fin p, ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|) ∧
    ∃ jSel : (i : Fin p) → Fin (s₁.J i),
      (∀ i : Fin p, projAll (P.argIndices i) (P.rhsIndex i) xk ∈
        omegaBox (P.nonlin i) (N i) (P.lipConst i)
          (s₁.boxes i (jSel i)).1 (s₁.boxes i (jSel i)).2) ∧
      ∃ xTilde : Fin n ⊕ Fin m → ℝ, IsSubproblemOptimal P N lam s₁.J s₁.boxes jSel xk xTilde ∧
        s₂ = stepAlgState P ε s₁ xk jSel xTilde

theorem isValidOptAlgStep_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ)
    (s₁ s₂ : AlgState P) : IsValidOptAlgStep P N lam ε s₁ s₂ =
      (∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s₁.J s₁.boxes xk ∧
        (∃ i : Fin p, ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|) ∧
        ∃ jSel : (i : Fin p) → Fin (s₁.J i),
          (∀ i : Fin p, projAll (P.argIndices i) (P.rhsIndex i) xk ∈
            omegaBox (P.nonlin i) (N i) (P.lipConst i)
              (s₁.boxes i (jSel i)).1 (s₁.boxes i (jSel i)).2) ∧
          ∃ xTilde : Fin n ⊕ Fin m → ℝ, IsSubproblemOptimal P N lam s₁.J s₁.boxes jSel xk xTilde ∧
            s₂ = stepAlgState P ε s₁ xk jSel xTilde) := rfl
@[simp, grind =] theorem isValidOptAlgStep_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ} {s₁ s₂ : AlgState P} :
    IsValidOptAlgStep P N lam ε s₁ s₂ ↔
      ∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s₁.J s₁.boxes xk ∧
        (∃ i : Fin p, ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|) ∧
        ∃ jSel : (i : Fin p) → Fin (s₁.J i),
          (∀ i : Fin p, projAll (P.argIndices i) (P.rhsIndex i) xk ∈
            omegaBox (P.nonlin i) (N i) (P.lipConst i)
              (s₁.boxes i (jSel i)).1 (s₁.boxes i (jSel i)).2) ∧
          ∃ xTilde : Fin n ⊕ Fin m → ℝ, IsSubproblemOptimal P N lam s₁.J s₁.boxes jSel xk xTilde ∧
            s₂ = stepAlgState P ε s₁ xk jSel xTilde := Iff.rfl

theorem IsValidOptAlgStep.isValidAlgStep {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ} {s₁ s₂ : AlgState P}
    (h : IsValidOptAlgStep P N lam ε s₁ s₂) : IsValidAlgStep P N lam ε s₁ s₂ := by
  rcases h with ⟨xk, hOpt, hViol, jSel, hjSel, xTilde, hxT, rfl⟩
  exact ⟨xk, hOpt, hViol, jSel, hjSel, xTilde, hxT.1, rfl⟩

/-- Terminal stopping condition of the successive linear relaxation (SLR) algorithm at state `s`
producing outcome `out`. -/
def IsAlgTerminal (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (ε : ℝ) (s : AlgState P)
    (out : AlgOutcome n m) : Prop :=
  ((¬ ∃ x : Fin n ⊕ Fin m → ℝ, IsMasterFeasible P N s.J s.boxes x) ∧ out = .infeasible) ∨
    ∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s.J s.boxes xk ∧
      (∀ i : Fin p, |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| ≤ ε) ∧
      out = .solution xk

theorem isAlgTerminal_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (ε : ℝ) (s : AlgState P)
    (out : AlgOutcome n m) : IsAlgTerminal P N ε s out =
      (((¬ ∃ x : Fin n ⊕ Fin m → ℝ, IsMasterFeasible P N s.J s.boxes x) ∧ out = .infeasible) ∨
        ∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s.J s.boxes xk ∧
          (∀ i : Fin p,
            |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| ≤ ε) ∧
          out = .solution xk) := rfl
@[simp, grind =] theorem isAlgTerminal_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {ε : ℝ} {s : AlgState P}
    {out : AlgOutcome n m} : IsAlgTerminal P N ε s out ↔
      ((¬ ∃ x : Fin n ⊕ Fin m → ℝ, IsMasterFeasible P N s.J s.boxes x) ∧ out = .infeasible) ∨
        ∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N s.J s.boxes xk ∧
          (∀ i : Fin p,
            |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| ≤ ε) ∧
          out = .solution xk := Iff.rfl

/-- Box-cover invariant across all nonlinearities for an algorithm state `s`. -/
def IsAlgBoxCover (P : MINLPData n m q p) (s : AlgState P) : Prop :=
  ∀ i : Fin p, IsBoxCover (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
    (s.boxes i)

theorem isAlgBoxCover_def (P : MINLPData n m q p) (s : AlgState P) :
    IsAlgBoxCover P s = ∀ i : Fin p,
      IsBoxCover (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
        (s.boxes i) := rfl
@[simp, grind =] theorem isAlgBoxCover_iff {P : MINLPData n m q p} {s : AlgState P} :
    IsAlgBoxCover P s ↔ ∀ i : Fin p,
      IsBoxCover (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
        (s.boxes i) := Iff.rfl

theorem isAlgBoxCover_initAlgState {P : MINLPData n m q p} (hLe : P.xLb ≤ P.xUb) :
    IsAlgBoxCover P (initAlgState P) :=
  fun i ↦ isBoxCover_singleton (projArgs_mono (P.argIndices i) hLe)

private theorem isBoxCover_cast {ι : Type*} [TopologicalSpace (ι → ℝ)] {J₁ J₂ : ℕ}
    {xLb0 xUb0 : ι → ℝ} {boxes : Fin J₂ → (ι → ℝ) × (ι → ℝ)}
    (hCover : IsBoxCover xLb0 xUb0 boxes) (hJ : J₁ = J₂) :
    IsBoxCover xLb0 xUb0 (fun k : Fin J₁ ↦ boxes (Fin.cast hJ k)) := by subst hJ; exact hCover

/-- Every valid step of the successive linear relaxation (SLR) algorithm preserves
`IsAlgBoxCover`. -/
theorem IsValidAlgStep.isAlgBoxCover {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ} {s₁ s₂ : AlgState P}
    (hCover : IsAlgBoxCover P s₁) (hStep : IsValidAlgStep P N lam ε s₁ s₂) :
    IsAlgBoxCover P s₂ := by
  rcases hStep with ⟨xk, _, _, jSel, _, xTilde, hxT, rfl⟩
  intro i
  by_cases hGt : ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|
  · obtain ⟨hJ, hEq⟩ := stepAlgState_boxes_of_gt s₁ xk jSel xTilde hGt
    have hxMem : projArgs (P.argIndices i) xTilde ∈
        Set.Icc (s₁.boxes i (jSel i)).1 (s₁.boxes i (jSel i)).2 := (hxT i).2.1.1
    have hFun : (stepAlgState P ε s₁ xk jSel xTilde).boxes i =
        fun k ↦ refineBoxes (s₁.boxes i) (jSel i) (projArgs (P.argIndices i) xTilde)
          (Fin.cast hJ k) := funext hEq
    rw [hFun]; exact isBoxCover_cast ((hCover i).refineBoxes (jSel i) hxMem) hJ
  · obtain ⟨hJ, hEq⟩ := stepAlgState_boxes_of_le s₁ xk jSel xTilde (not_lt.mp hGt)
    have hFun : (stepAlgState P ε s₁ xk jSel xTilde).boxes i =
        fun k ↦ s₁.boxes i (Fin.cast hJ k) := funext hEq
    rw [hFun]; exact isBoxCover_cast (hCover i) hJ

/-- Terminal soundness of the successive linear relaxation (SLR) algorithm: under
`IsWellFormedMINLP` and `IsAlgBoxCover`, `.infeasible` certifies exact MINLP infeasibility, and
`.solution xStar` satisfies `IsRelaxedLowerOptimal`. -/
theorem isAlgTerminal_sound {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {ε : ℝ} {s : AlgState P}
    {out : AlgOutcome n m} (hWF : IsWellFormedMINLP P N) (hCover : IsAlgBoxCover P s)
    (hTerm : IsAlgTerminal P N ε s out) :
    (out = .infeasible → ¬ ∃ x : Fin n ⊕ Fin m → ℝ, IsFeasible P x) ∧
      ∀ xStar : Fin n ⊕ Fin m → ℝ, out = .solution xStar → IsRelaxedLowerOptimal P ε xStar := by
  refine ⟨fun hOut ↦ ?_, fun xStar hOut ↦ ?_⟩
  · rcases hTerm with ⟨hInf, _⟩ | ⟨_, _, _, hSol⟩
    · exact not_exists_isFeasible_of_not_exists_isMasterFeasible hWF hCover hInf
    · cases hOut.symm.trans hSol
  · rcases hTerm with ⟨_, hInf⟩ | ⟨xk, hOpt, hRes, hSol⟩
    · cases hOut.symm.trans hInf
    · cases AlgOutcome.solution.inj (hOut.symm.trans hSol)
      exact hOpt.isRelaxedLowerOptimal_of_residual_le hWF hCover hRes

/-- Worst-case subdivision depth bound
`if d₀ ≤ ε then 0 else Nat.ceil (Real.logb (1 - lam) (ε / d₀))` where `d₀` is the initial
vertical relaxation width, guarding against division by zero when `d₀ = 0` while coinciding with
`Nat.ceil (Real.logb (1 - lam) (ε / d₀))` for every positive initial width `d₀ > 0`. -/
noncomputable def worstCaseSubdivisions (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ) (i : Fin p) : ℕ :=
  let d0 := boxRhsWidth (N i) (P.lipConst i)
    (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
  if d0 ≤ ε then 0 else Nat.ceil (Real.logb (1 - lam) (ε / d0))

theorem worstCaseSubdivisions_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ) (i : Fin p) :
    worstCaseSubdivisions P N lam ε i =
      let d0 := boxRhsWidth (N i) (P.lipConst i)
        (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
      if d0 ≤ ε then 0 else Nat.ceil (Real.logb (1 - lam) (ε / d0)) := rfl

/-- When the initial vertical relaxation width `d₀` is strictly positive, `worstCaseSubdivisions`
equals the unguarded logarithm ceiling `Nat.ceil (Real.logb (1 - lam) (ε / d₀))`. -/
theorem worstCaseSubdivisions_eq_ceil_logb_of_pos {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ} {i : Fin p}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hdPos : 0 < boxRhsWidth (N i) (P.lipConst i)
      (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    worstCaseSubdivisions P N lam ε i = Nat.ceil (Real.logb (1 - lam)
      (ε / boxRhsWidth (N i) (P.lipConst i)
        (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb))) := by
  rw [worstCaseSubdivisions_def]; dsimp only
  split_ifs with hdLe
  · symm; rw [Nat.ceil_eq_zero, Real.logb]
    exact div_nonpos_of_nonneg_of_nonpos
      (Real.log_nonneg ((one_le_div hdPos).mpr hdLe))
      (Real.log_neg (by linarith [hlam.2]) (by linarith [hlam.1])).le
  · rfl

/-- Worst-case iteration bound $K = \sum_{i \in [p]} \sum_{k = 0}^{S_i} 2^{k l_i}$. -/
noncomputable def worstCaseIterBound (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ) : ℕ :=
  ∑ i : Fin p, ∑ k ∈ Finset.range (worstCaseSubdivisions P N lam ε i + 1),
    2 ^ (k * (P.argIndices i).card)

theorem worstCaseIterBound_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ) :
    worstCaseIterBound P N lam ε =
      ∑ i : Fin p, ∑ k ∈ Finset.range (worstCaseSubdivisions P N lam ε i + 1),
        2 ^ (k * (P.argIndices i).card) := rfl

/-- Antitonicity of `worstCaseSubdivisions` in the contraction parameter $\lambda \in (0, 1 / 2]$:
larger $\lambda$ yields a smaller or equal worst-case subdivision depth. -/
theorem worstCaseSubdivisions_anti {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam₁ lam₂ ε : ℝ} {i : Fin p}
    (hlam₁ : lam₁ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hlam₂ : lam₂ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hlamLe : lam₁ ≤ lam₂) (hε : 0 < ε) :
    worstCaseSubdivisions P N lam₂ ε i ≤ worstCaseSubdivisions P N lam₁ ε i := by
  rw [worstCaseSubdivisions_def, worstCaseSubdivisions_def]; dsimp only
  set d0 := boxRhsWidth (N i) (P.lipConst i)
    (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
  split_ifs with hdLe
  · exact le_rfl
  · have hdGt : ε < d0 := lt_of_not_ge hdLe
    have hdPos : 0 < d0 := hε.trans hdGt
    have hRatPos : 0 < ε / d0 := div_pos hε hdPos
    have hRatLt1 : ε / d0 < 1 := (div_lt_one hdPos).mpr hdGt
    have hLogRatNeg : Real.log (ε / d0) < 0 := Real.log_neg hRatPos hRatLt1
    have hBase₂Pos : 0 < 1 - lam₂ := by linarith [hlam₂.2]
    have hBase₁Lt1 : 1 - lam₁ < 1 := by linarith [hlam₁.1]
    have hBaseLe : 1 - lam₂ ≤ 1 - lam₁ := by linarith
    have hLog₁Neg : Real.log (1 - lam₁) < 0 := Real.log_neg (by linarith [hlam₁.2]) hBase₁Lt1
    have hLogLe : Real.log (1 - lam₂) ≤ Real.log (1 - lam₁) :=
      Real.log_le_log hBase₂Pos hBaseLe
    refine Nat.ceil_mono ?_
    rw [Real.logb, Real.logb, ← neg_div_neg_eq (Real.log (ε / d0)) (Real.log (1 - lam₂)),
      ← neg_div_neg_eq (Real.log (ε / d0)) (Real.log (1 - lam₁))]
    exact div_le_div_of_nonneg_left (neg_nonneg.mpr hLogRatNeg.le) (neg_pos.mpr hLog₁Neg)
      (neg_le_neg hLogLe)

/-- Antitonicity of `worstCaseIterBound` in the contraction parameter $\lambda \in (0, 1 / 2]$:
increasing $\lambda$ cannot increase the worst-case iteration bound. -/
theorem worstCaseIterBound_anti {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam₁ lam₂ ε : ℝ}
    (hlam₁ : lam₁ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hlam₂ : lam₂ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hlamLe : lam₁ ≤ lam₂) (hε : 0 < ε) :
    worstCaseIterBound P N lam₂ ε ≤ worstCaseIterBound P N lam₁ ε := by
  rw [worstCaseIterBound_def, worstCaseIterBound_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset ?_
  exact Finset.range_mono (Nat.add_le_add_right
    (worstCaseSubdivisions_anti hlam₁ hlam₂ hlamLe hε) 1)

/-- Choosing $\lambda = 1 / 2$ minimizes the worst-case iteration bound `worstCaseIterBound` over
all contraction parameters $\lambda \in (0, 1 / 2]$. -/
theorem worstCaseIterBound_half_le {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    worstCaseIterBound P N (1 / 2) ε ≤ worstCaseIterBound P N lam ε :=
  worstCaseIterBound_anti hlam ⟨by norm_num, le_rfl⟩ hlam.2 hε

/-- Contraction threshold property of `worstCaseSubdivisions`: after
`worstCaseSubdivisions P N lam ε i` subdivisions the contracted initial width never exceeds `ε`. -/
theorem worstCaseSubdivisions_spec {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ} {i : Fin p}
    (hL : 0 ≤ P.lipConst i) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    (1 - lam) ^ worstCaseSubdivisions P N lam ε i *
      boxRhsWidth (N i) (P.lipConst i)
        (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) ≤ ε := by
  let d0 := boxRhsWidth (N i) (P.lipConst i)
    (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
  let S := worstCaseSubdivisions P N lam ε i
  have hd0 : 0 ≤ d0 := boxRhsWidth_nonneg (N i) hL _ _
  have hBasePos : 0 < 1 - lam := by linarith [hlam.2]
  have hBaseLt1 : 1 - lam < 1 := by linarith [hlam.1]
  rcases le_or_gt d0 ε with hdLe | hdGt
  · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hBasePos.le hBaseLt1.le) hd0).trans
      ((one_mul d0).trans_le hdLe)
  · have hdPos : 0 < d0 := hε.trans hdGt
    have hSEq : S = Nat.ceil (Real.logb (1 - lam) (ε / d0)) := by
      dsimp only [S, d0]; rw [worstCaseSubdivisions_def]; dsimp only
      exact ite_eq_right (not_le.mpr hdGt)
    have hRpow : (1 - lam) ^ (S : ℝ) ≤ (1 - lam) ^ Real.logb (1 - lam) (ε / d0) := by
      rw [hSEq]; exact Real.rpow_le_rpow_of_exponent_ge hBasePos hBaseLt1.le (Nat.le_ceil _)
    rw [Real.rpow_natCast, Real.rpow_logb hBasePos hBaseLt1.ne (div_pos hε hdPos)] at hRpow
    exact (le_div_iff₀ hdPos).mp hRpow

private noncomputable def stepAlgDepths {P : MINLPData n m q p} {ε : ℝ}
    (s : AlgState P) (xk : Fin n ⊕ Fin m → ℝ) (jSel : (i : Fin p) → Fin (s.J i))
    (xTilde : Fin n ⊕ Fin m → ℝ) (depths : (i : Fin p) → Fin (s.J i) → ℕ) (i : Fin p)
    (j : Fin ((stepAlgState P ε s xk jSel xTilde).J i)) : ℕ :=
  if hGt : ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| then
    refineDepths (P.argIndices i) (depths i) (jSel i) (Fin.cast (ite_eq_left hGt) j)
  else depths i (Fin.cast (ite_eq_right hGt) j)

private theorem isValidAlgTrace_potential_bound {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ}
    (hWF : IsWellFormedMINLP P N) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    ∀ (k : ℕ) (trace : ℕ → AlgState P),
      trace 0 = initAlgState P →
      (∀ t < k, IsValidAlgStep P N lam ε (trace t) (trace (t + 1))) →
      IsAlgBoxCover P (trace k) ∧
      ∃ depths : (i : Fin p) → Fin ((trace k).J i) → ℕ,
        (∀ i j, boxRhsWidth (N i) (P.lipConst i) ((trace k).boxes i j).1 ((trace k).boxes i j).2 ≤
          (1 - lam) ^ depths i j * boxRhsWidth (N i) (P.lipConst i)
            (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) ∧
        (∑ i : Fin p, ∑ j : Fin ((trace k).J i),
          boxSplitPotential (2 ^ (P.argIndices i).card)
            (worstCaseSubdivisions P N lam ε i) (depths i j)) + k ≤
          ∑ i : Fin p, ∑ r ∈ Finset.range (worstCaseSubdivisions P N lam ε i),
            2 ^ (r * (P.argIndices i).card) := by
  intro k
  induction k with
  | zero =>
    intro trace h0 _
    rw [h0]
    refine ⟨isAlgBoxCover_initAlgState hWF.xLb_le_xUb, fun _ _ ↦ 0, fun i j ↦ ?_, ?_⟩
    · simp only [pow_zero, one_mul, initAlgState, boxRhsWidth_apply]; exact le_rfl
    · rw [add_zero]
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hOne : (∑ _ : Fin ((initAlgState P).J i), boxSplitPotential (2 ^ (P.argIndices i).card)
          (worstCaseSubdivisions P N lam ε i) 0) =
          boxSplitPotential (2 ^ (P.argIndices i).card)
            (worstCaseSubdivisions P N lam ε i) 0 := by
        dsimp only [initAlgState]; exact Fin.sum_univ_one _
      rw [hOne, boxSplitPotential_def, Nat.sub_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
  | succ k ih =>
    intro trace h0 hSteps
    obtain ⟨hCover, depths, hWidth, hPotBound⟩ :=
      ih trace h0 (fun t ht ↦ hSteps t (Nat.lt_succ_of_lt ht))
    have hStepK := hSteps k (Nat.lt_succ_self k)
    have hCoverNext := hStepK.isAlgBoxCover hCover
    rcases hStepK with ⟨xk, _, ⟨iViol, hiViol⟩, jSel, hjSel, xTilde, hxT, hTraceEq⟩
    let d0 : Fin p → ℝ := fun i ↦ boxRhsWidth (N i) (P.lipConst i)
      (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
    let S : Fin p → ℕ := fun i ↦ worstCaseSubdivisions P N lam ε i
    have hDepthLtOfGt : ∀ i : Fin p,
        ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| →
        depths i (jSel i) < S i := by
      intro i hGt; by_contra hGe
      have hErrLe := abs_sub_le_boxRhsWidth_of_mem_omegaBox (hWF.monotoneSeminorm i)
        (hWF.lipschitzOnBox i) ((hCover i).subset_Icc (jSel i)) (hjSel i)
      have hPowAntitone : (1 - lam) ^ depths i (jSel i) ≤ (1 - lam) ^ S i :=
        pow_le_pow_of_le_one (by linarith [hlam.2]) (by linarith [hlam.1]) (le_of_not_gt hGe)
      have hChain : |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| ≤ ε :=
        calc |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|
            ≤ boxRhsWidth (N i) (P.lipConst i)
                ((trace k).boxes i (jSel i)).1 ((trace k).boxes i (jSel i)).2 := hErrLe
          _ ≤ (1 - lam) ^ depths i (jSel i) * d0 i := hWidth i (jSel i)
          _ ≤ (1 - lam) ^ S i * d0 i := mul_le_mul_of_nonneg_right hPowAntitone
              (boxRhsWidth_nonneg (N i) (hWF.lipschitzOnBox i).1 _ _)
          _ ≤ ε := worstCaseSubdivisions_spec (i := i) (hWF.lipschitzOnBox i).1 hlam hε
      linarith
    let sNext := stepAlgState P ε (trace k) xk jSel xTilde
    have hDepthsNext : ∃ depthsNext : (i : Fin p) → Fin (sNext.J i) → ℕ,
        (∀ i j, boxRhsWidth (N i) (P.lipConst i) (sNext.boxes i j).1 (sNext.boxes i j).2 ≤
          (1 - lam) ^ depthsNext i j * d0 i) ∧
        (∑ i : Fin p, ∑ j : Fin (sNext.J i),
          boxSplitPotential (2 ^ (P.argIndices i).card) (S i) (depthsNext i j)) + (k + 1) ≤
          ∑ i : Fin p, ∑ r ∈ Finset.range (S i), 2 ^ (r * (P.argIndices i).card) := by
      let depthsNext : (i : Fin p) → Fin (sNext.J i) → ℕ :=
        stepAlgDepths (trace k) xk jSel xTilde depths
      refine ⟨depthsNext, fun i j ↦ ?_, ?_⟩
      · by_cases hGt : ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|
        · obtain ⟨hJ, hBoxEq⟩ := stepAlgState_boxes_of_gt (trace k) xk jSel xTilde hGt
          have hDepEq : depthsNext i j =
              refineDepths (P.argIndices i) (depths i) (jSel i) (Fin.cast hJ j) := by
            dsimp only [depthsNext, stepAlgDepths]; rw [dite_eq_left hGt]; rfl
          rw [hBoxEq j, hDepEq, refineBoxes_apply, refineDepths_apply]
          rcases (refineBoxesEquiv (P.argIndices i) (jSel i)).symm (Fin.cast hJ j) with
              ⟨jOld, _⟩ | σ
          · exact hWidth i jOld
          · have hChild := boxRhsWidth_splitChild_le (hWF.monotoneSeminorm i)
              (hWF.lipschitzOnBox i).1 hlam ((hCover i).1 (jSel i)) (hxT i).2.2 σ
            change boxRhsWidth (N i) (P.lipConst i)
                  (splitChildBox ((trace k).boxes i (jSel i)).1
                    ((trace k).boxes i (jSel i)).2 (projArgs (P.argIndices i) xTilde) σ).1
                  (splitChildBox ((trace k).boxes i (jSel i)).1
                    ((trace k).boxes i (jSel i)).2 (projArgs (P.argIndices i) xTilde) σ).2 ≤
                (1 - lam) ^ (depths i (jSel i) + 1) * d0 i
            rw [splitChildBox_apply]
            calc boxRhsWidth (N i) (P.lipConst i)
                  (splitChildLb ((trace k).boxes i (jSel i)).1
                    (projArgs (P.argIndices i) xTilde) σ)
                  (splitChildUb ((trace k).boxes i (jSel i)).2
                    (projArgs (P.argIndices i) xTilde) σ)
                ≤ (1 - lam) * boxRhsWidth (N i) (P.lipConst i)
                    ((trace k).boxes i (jSel i)).1 ((trace k).boxes i (jSel i)).2 := hChild
              _ ≤ (1 - lam) * ((1 - lam) ^ depths i (jSel i) * d0 i) :=
                  mul_le_mul_of_nonneg_left (hWidth i (jSel i)) (by linarith [hlam.2])
              _ = (1 - lam) ^ (depths i (jSel i) + 1) * d0 i := by rw [pow_succ']; ring
        · obtain ⟨hJ, hBoxEq⟩ := stepAlgState_boxes_of_le (trace k) xk jSel xTilde (not_lt.mp hGt)
          have hDepEq : depthsNext i j = depths i (Fin.cast hJ j) := by
            dsimp only [depthsNext, stepAlgDepths]; rw [dite_eq_right hGt]; rfl
          rw [hBoxEq j, hDepEq]; exact hWidth i (Fin.cast hJ j)
      · have hTermLe : ∀ i : Fin p,
            (∑ j : Fin (sNext.J i),
              boxSplitPotential (2 ^ (P.argIndices i).card) (S i) (depthsNext i j)) +
              (if i = iViol then 1 else 0) ≤
            ∑ j : Fin ((trace k).J i),
              boxSplitPotential (2 ^ (P.argIndices i).card) (S i) (depths i j) := by
          intro i
          by_cases hGt : ε < |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk|
          · obtain ⟨hJ, _⟩ := stepAlgState_boxes_of_gt (trace k) xk jSel xTilde hGt
            have hCard : Fintype.card (P.argIndices i) = (P.argIndices i).card := Fintype.card_coe _
            have hSumCast : (∑ j : Fin (sNext.J i),
                boxSplitPotential (2 ^ (P.argIndices i).card) (S i) (depthsNext i j)) =
                ∑ k' : Fin ((trace k).J i - 1 + 2 ^ Fintype.card (P.argIndices i)),
                  boxSplitPotential (2 ^ Fintype.card (P.argIndices i)) (S i)
                    (refineDepths (P.argIndices i) (depths i) (jSel i) k') :=
              Fintype.sum_equiv (finCongr hJ) _ _ fun j ↦ by
                dsimp only [depthsNext, stepAlgDepths, finCongr_apply]
                rw [dite_eq_left hGt]
                exact congrArg (fun b ↦ boxSplitPotential (2 ^ b) (S i) _) hCard.symm
            have hDec := sum_boxSplitPotential_refineDepths (ι := P.argIndices i) (depths i)
              (jSel i) (hDepthLtOfGt i hGt)
            rw [hSumCast]; simp_rw [← hCard]; split_ifs <;> omega
          · have hNeViol : i ≠ iViol := fun hEq ↦ hGt (hEq ▸ hiViol)
            obtain ⟨hJ, _⟩ := stepAlgState_boxes_of_le (trace k) xk jSel xTilde (not_lt.mp hGt)
            have hSumCast : (∑ j : Fin (sNext.J i),
                boxSplitPotential (2 ^ (P.argIndices i).card) (S i) (depthsNext i j)) =
                ∑ j : Fin ((trace k).J i),
                  boxSplitPotential (2 ^ (P.argIndices i).card) (S i) (depths i j) :=
              Fintype.sum_equiv (finCongr hJ) _ _ fun j ↦ by
                dsimp only [depthsNext, stepAlgDepths, finCongr_apply]
                rw [dite_eq_right hGt]; rfl
            rw [hSumCast, ite_eq_right hNeViol, add_zero]
        have hSumStep := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hTermLe i
        rw [Finset.sum_add_distrib] at hSumStep
        have hOne : (∑ i : Fin p, if i = iViol then 1 else 0) = 1 := by simp
        rw [hOne] at hSumStep
        have hPotBound' : (∑ i : Fin p, ∑ j : Fin ((trace k).J i),
            boxSplitPotential (2 ^ (P.argIndices i).card) (S i) (depths i j)) + k ≤
            ∑ i : Fin p, ∑ r ∈ Finset.range (S i), 2 ^ (r * (P.argIndices i).card) := hPotBound
        omega
    rw [hTraceEq]; exact ⟨hTraceEq ▸ hCoverNext, hDepthsNext⟩

/-- Every valid execution trace of the successive linear relaxation (SLR) algorithm starting from
`initAlgState P` has length `k ≤ worstCaseIterBound P N lam ε`, and when `0 < p` satisfies
`k + 1 ≤ worstCaseIterBound`. -/
theorem algTrace_step_le_worstCaseIterBound {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ}
    (hWF : IsWellFormedMINLP P N) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε)
    {k : ℕ} {trace : ℕ → AlgState P} (h0 : trace 0 = initAlgState P)
    (hSteps : ∀ t < k, IsValidAlgStep P N lam ε (trace t) (trace (t + 1))) :
    k ≤ worstCaseIterBound P N lam ε ∧ (0 < p → k + 1 ≤ worstCaseIterBound P N lam ε) := by
  rcases Nat.eq_zero_or_pos p with rfl | hpPos
  · refine ⟨?_, fun hp ↦ False.elim (Nat.lt_irrefl 0 hp)⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkPos
    · exact Nat.zero_le _
    · rcases hSteps 0 hkPos with ⟨_, _, ⟨i, _⟩, _⟩; exact Fin.elim0 i
  · obtain ⟨_, _, _, hPotBound⟩ := isValidAlgTrace_potential_bound hWF hlam hε k trace h0 hSteps
    have hkLeSplits : k ≤ ∑ i : Fin p,
        ∑ r ∈ Finset.range (worstCaseSubdivisions P N lam ε i),
          2 ^ (r * (P.argIndices i).card) := by omega
    have hGap : (∑ i : Fin p, ∑ r ∈ Finset.range (worstCaseSubdivisions P N lam ε i),
        2 ^ (r * (P.argIndices i).card)) + (∑ _ : Fin p, 1) ≤ worstCaseIterBound P N lam ε := by
      unfold worstCaseIterBound; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_range_succ]
      have hPowPos : 1 ≤ 2 ^ (worstCaseSubdivisions P N lam ε i * (P.argIndices i).card) :=
        Nat.one_le_pow _ 2 (by norm_num)
      omega
    have hpSum : (∑ _ : Fin p, 1) = p := by simp
    rw [hpSum] at hGap; exact ⟨by omega, fun _ ↦ by omega⟩

/-- Complete convergence and worst-case complexity theorem for every valid execution trace of the
successive linear relaxation (SLR) algorithm terminating at iteration `kStar` with outcome
`out`. -/
theorem validAlgTrace_convergence_and_bound {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ}
    (hWF : IsWellFormedMINLP P N) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε)
    {kStar : ℕ} {trace : ℕ → AlgState P} {out : AlgOutcome n m}
    (h0 : trace 0 = initAlgState P)
    (hSteps : ∀ t < kStar, IsValidAlgStep P N lam ε (trace t) (trace (t + 1)))
    (hTerm : IsAlgTerminal P N ε (trace kStar) out) :
    kStar ≤ worstCaseIterBound P N lam ε ∧
      (0 < p → kStar + 1 ≤ worstCaseIterBound P N lam ε) ∧
      (out = .infeasible → ¬ ∃ x : Fin n ⊕ Fin m → ℝ, IsFeasible P x) ∧
      (∀ xStar : Fin n ⊕ Fin m → ℝ, out = .solution xStar → IsRelaxedLowerOptimal P ε xStar) := by
  have hBound := algTrace_step_le_worstCaseIterBound hWF hlam hε h0 hSteps
  obtain ⟨hCover, _⟩ := isValidAlgTrace_potential_bound hWF hlam hε kStar trace h0 hSteps
  have hSound := isAlgTerminal_sound hWF hCover hTerm
  exact ⟨hBound.1, hBound.2, hSound.1, hSound.2⟩

/-- From any state `s` satisfying `IsAlgBoxCover`, the successive linear relaxation (SLR) algorithm
either terminates immediately or takes a globally subproblem-optimal step `IsValidOptAlgStep`. -/
theorem step_or_terminal_of_isAlgBoxCover {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ}
    (hWF : IsWellFormedMINLP P N) (hDisj : HasDisjointNonlinearIndices P)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) {s : AlgState P} (hCover : IsAlgBoxCover P s) :
    (∃ out : AlgOutcome n m, IsAlgTerminal P N ε s out) ∨
      ∃ s' : AlgState P, IsValidOptAlgStep P N lam ε s s' := by
  classical
  by_cases hFeas : ∃ x : Fin n ⊕ Fin m → ℝ, IsMasterFeasible P N s.J s.boxes x
  · obtain ⟨xk, hOpt⟩ := exists_isMasterOptimal_of_nonempty P N s.J s.boxes hFeas
    by_cases hRes : ∀ i : Fin p,
        |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| ≤ ε
    · exact Or.inl ⟨.solution xk, Or.inr ⟨xk, hOpt, hRes, rfl⟩⟩
    · push Not at hRes
      have hPick : ∀ i : Fin p, ∃ j : Fin (s.J i),
          projAll (P.argIndices i) (P.rhsIndex i) xk ∈
            omegaBox (P.nonlin i) (N i) (P.lipConst i) (s.boxes i j).1 (s.boxes i j).2 :=
        fun i ↦ mem_omegaRegion_iff.mp (hOpt.1.2 i)
      let jSel : (i : Fin p) → Fin (s.J i) := fun i ↦ Classical.choose (hPick i)
      obtain ⟨xTilde, hxT⟩ := exists_isSubproblemOptimal jSel xk hWF hDisj hlam
        (fun i ↦ (hCover i).1 (jSel i)) (fun i ↦ (hCover i).subset_Icc (jSel i))
      exact Or.inr ⟨stepAlgState P ε s xk jSel xTilde,
        xk, hOpt, hRes, jSel, fun i ↦ Classical.choose_spec (hPick i), xTilde, hxT, rfl⟩
  · exact Or.inl ⟨.infeasible, Or.inl ⟨hFeas, rfl⟩⟩

private noncomputable def buildOptAlgTrace (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ)
    (hWF : IsWellFormedMINLP P N) (hDisj : HasDisjointNonlinearIndices P)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (t : ℕ) → {s : AlgState P // IsAlgBoxCover P s}
  | 0 => ⟨initAlgState P, isAlgBoxCover_initAlgState hWF.xLb_le_xUb⟩
  | t + 1 => by
    classical
    exact
      let cur := buildOptAlgTrace P N lam ε hWF hDisj hlam t
      if hStep : ∃ s' : AlgState P, IsValidOptAlgStep P N lam ε cur.1 s' then
        ⟨Classical.choose hStep, (Classical.choose_spec hStep).isValidAlgStep.isAlgBoxCover cur.2⟩
      else cur

private theorem buildOptAlgTrace_succ_of_exists {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ}
    (hWF : IsWellFormedMINLP P N) (hDisj : HasDisjointNonlinearIndices P)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (t : ℕ)
    (hStep : ∃ s' : AlgState P, IsValidOptAlgStep P N lam ε
      (buildOptAlgTrace P N lam ε hWF hDisj hlam t).1 s') :
    IsValidOptAlgStep P N lam ε (buildOptAlgTrace P N lam ε hWF hDisj hlam t).1
      (buildOptAlgTrace P N lam ε hWF hDisj hlam (t + 1)).1 := by
  classical
  have hUnfold : buildOptAlgTrace P N lam ε hWF hDisj hlam (t + 1) =
      let cur := buildOptAlgTrace P N lam ε hWF hDisj hlam t
      if hS : ∃ s' : AlgState P, IsValidOptAlgStep P N lam ε cur.1 s' then
        ⟨Classical.choose hS, (Classical.choose_spec hS).isValidAlgStep.isAlgBoxCover cur.2⟩
      else cur := rfl
  rw [hUnfold]; dsimp only; rw [dite_eq_left hStep]; exact Classical.choose_spec hStep

/-- Unconditional existence of a terminating execution trace of the successive linear relaxation
(SLR) algorithm (solving all master problems and subproblems to global optimality) within
`worstCaseIterBound P N lam ε` iterations. -/
theorem exists_validOptAlgTrace_terminates {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam ε : ℝ}
    (hWF : IsWellFormedMINLP P N) (hDisj : HasDisjointNonlinearIndices P)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    ∃ (kStar : ℕ) (trace : ℕ → AlgState P) (out : AlgOutcome n m),
      trace 0 = initAlgState P ∧
      (∀ t < kStar, IsValidOptAlgStep P N lam ε (trace t) (trace (t + 1))) ∧
      IsAlgTerminal P N ε (trace kStar) out ∧
      kStar ≤ worstCaseIterBound P N lam ε ∧
      (0 < p → kStar + 1 ≤ worstCaseIterBound P N lam ε) := by
  classical
  let seq := buildOptAlgTrace P N lam ε hWF hDisj hlam
  let trace : ℕ → AlgState P := fun t ↦ (seq t).1
  have h0 : trace 0 = initAlgState P := rfl
  have hTermExists : ∃ k : ℕ, ∃ out : AlgOutcome n m, IsAlgTerminal P N ε (trace k) out := by
    by_contra hNoTerm; push Not at hNoTerm
    let K := worstCaseIterBound P N lam ε
    have hAllSteps : ∀ t < K + 1, IsValidAlgStep P N lam ε (trace t) (trace (t + 1)) := fun t _ ↦
      match step_or_terminal_of_isAlgBoxCover (lam := lam) (ε := ε) hWF hDisj hlam (seq t).2 with
      | Or.inl ⟨out, hTerm⟩ => False.elim (hNoTerm t out hTerm)
      | Or.inr hExStep => (buildOptAlgTrace_succ_of_exists hWF hDisj hlam t hExStep).isValidAlgStep
    have hBnd := (algTrace_step_le_worstCaseIterBound hWF hlam hε h0 hAllSteps).1; omega
  let kStar := Nat.find hTermExists
  obtain ⟨out, hOut⟩ := Nat.find_spec hTermExists
  have hOptSteps : ∀ t < kStar, IsValidOptAlgStep P N lam ε (trace t) (trace (t + 1)) := by
    intro t ht
    have hNotTerm : ¬ ∃ out', IsAlgTerminal P N ε (trace t) out' := Nat.find_min hTermExists ht
    rcases step_or_terminal_of_isAlgBoxCover (lam := lam) (ε := ε) hWF hDisj hlam (seq t).2 with
      hTerm | hExStep
    · exact False.elim (hNotTerm hTerm)
    · exact buildOptAlgTrace_succ_of_exists hWF hDisj hlam t hExStep
  have hBnd := algTrace_step_le_worstCaseIterBound hWF hlam hε h0
    (fun t ht ↦ (hOptSteps t ht).isValidAlgStep)
  exact ⟨kStar, trace, out, h0, hOptSteps, hOut, hBnd.1, hBnd.2⟩

/-- Total execution `algRun` of the successive linear relaxation (SLR) algorithm returning
`(kStar, outcome)` unconditionally under the standing MINLP assumptions. -/
noncomputable def algRun (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ)
    (hWF : IsWellFormedMINLP P N) (hDisj : HasDisjointNonlinearIndices P)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) : ℕ × AlgOutcome n m :=
  let hEx := exists_validOptAlgTrace_terminates hWF hDisj hlam hε
  (Classical.choose hEx, Classical.choose (Classical.choose_spec (Classical.choose_spec hEx)))

/-- Full correctness and worst-case iteration bound specification for `algRun`. -/
theorem algRun_spec (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam ε : ℝ)
    (hWF : IsWellFormedMINLP P N) (hDisj : HasDisjointNonlinearIndices P)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    let res := algRun P N lam ε hWF hDisj hlam hε
    res.1 ≤ worstCaseIterBound P N lam ε ∧
      (0 < p → res.1 + 1 ≤ worstCaseIterBound P N lam ε) ∧
      (res.2 = .infeasible → ¬ ∃ x : Fin n ⊕ Fin m → ℝ, IsFeasible P x) ∧
      (∀ xStar : Fin n ⊕ Fin m → ℝ, res.2 = .solution xStar → IsRelaxedLowerOptimal P ε xStar) := by
  let hEx := exists_validOptAlgTrace_terminates hWF hDisj hlam hε
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
  exact validAlgTrace_convergence_and_bound hWF hlam hε hSpec.1
    (fun t ht ↦ (hSpec.2.1 t ht).isValidAlgStep) hSpec.2.2.1

/-- Two-sided objective sandwich for `IsRelaxedLowerOptimal`: any relaxed-lower-optimal solution
`xStar` achieves an objective value bounded below by any $\varepsilon$-relaxed global optimum and
bounded above by any exact global optimum of the MINLP `P`. -/
theorem IsRelaxedLowerOptimal.objective_sandwich {P : MINLPData n m q p} {ε : ℝ}
    {xStar xApprox xExact : Fin n ⊕ Fin m → ℝ}
    (hRel : IsRelaxedLowerOptimal P ε xStar) (hApprox : IsApproxGlobalOptimal P ε xApprox)
    (hExact : IsGlobalOptimal P xExact) :
    dotProduct P.c xApprox ≤ dotProduct P.c xStar ∧
      dotProduct P.c xStar ≤ dotProduct P.c xExact :=
  ⟨hApprox.2 xStar hRel.1, hRel.2 xExact hExact.1⟩

end Algorithm

/-! ### Optimality erratum counterexample and benchmark execution witness -/

/-- Concrete `1`-nonlinearity MINLP (`n = 2`, `m = 0`, `q = 0`, `p = 1`) with
$x_0 \in [0, 1]$, $x_1 \in [-1, 1]$, objective $\min x_1$, and $f_0(x_0) = \frac{1}{100} x_0$. -/
noncomputable def erratum2MINLP : MINLPData 2 0 0 1 where
  c := Sum.elim ![0, 1] ![]
  A := Matrix.of fun r _ ↦ Fin.elim0 r
  b := fun r ↦ Fin.elim0 r
  xLb := Sum.elim ![0, -1] ![]
  xUb := Sum.elim ![1, 1] ![]
  argIndices := fun _ ↦ {0}
  rhsIndex := fun _ ↦ 1
  nonlin := fun _ u ↦ (1 / 100 : ℝ) * u ⟨0, by simp⟩
  lipConst := fun _ ↦ 1 / 100

/-- Counterexample demonstrating that on `erratum2MINLP` (`ε = 1 / 10`, `lam = 1 / 2`) the
successive linear relaxation method terminates at iteration `kStar = 0` with a master-optimal
solution `x0` satisfying `IsRelaxedLowerOptimal erratum2MINLP (1 / 10) x0` (objective `0`) that is
NOT a global minimum of the $\varepsilon$-relaxed MINLP
(`¬ IsApproxGlobalOptimal erratum2MINLP (1 / 10) x0`, since `Sum.elim ![0, -1 / 10] ![]` is
$\varepsilon$-feasible with objective `-1 / 10 < 0`). -/
theorem erratum2_counterexample_not_isApproxGlobalOptimal :
    let P := erratum2MINLP
    let N : (i : Fin 1) → Seminorm ℝ (P.argIndices i → ℝ) := fun i ↦ supSeminorm (P.argIndices i)
    let ε : ℝ := 1 / 10
    IsWellFormedMINLP P N ∧ HasDisjointNonlinearIndices P ∧ 0 < ε ∧ (∃ x, IsFeasible P x) ∧
      (¬ ∃ s', IsValidAlgStep P N (1 / 2) ε (initAlgState P) s') ∧
      (∃ x0, IsAlgTerminal P N ε (initAlgState P) (.solution x0) ∧
        IsRelaxedLowerOptimal P ε x0 ∧ ¬ IsApproxGlobalOptimal P ε x0) ∧
      (∀ x0, IsAlgTerminal P N ε (initAlgState P) (.solution x0) →
        ¬ IsApproxGlobalOptimal P ε x0) := by
  intro P N ε
  let ℓ0 : P.argIndices 0 := ⟨0, by simp [P, erratum2MINLP]⟩
  have hArgEq : ∀ ℓ : P.argIndices 0, ℓ = ℓ0 := fun ⟨a, ha⟩ ↦ by
    have ha0 : a = 0 := Finset.mem_singleton.mp (by simpa [P, erratum2MINLP] using ha)
    subst ha0; rfl
  have hWF : IsWellFormedMINLP P N := by
    refine ⟨?_, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun i ↦ by fin_cases i; decide,
      fun _ ↦ isMonotoneSeminorm_supSeminorm _, fun i ↦ ?_⟩
    · rintro (j | k); · fin_cases j <;> norm_num [P, erratum2MINLP]
      · exact Fin.elim0 k
    · fin_cases i
      refine ⟨by norm_num [P, erratum2MINLP], fun u _ v _ ↦ ?_⟩
      have hd : |u ℓ0 - v ℓ0| ≤ ‖u - v‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - v) ℓ0
      change |(1 / 100 : ℝ) * u ℓ0 - (1 / 100 : ℝ) * v ℓ0| ≤ (1 / 100 : ℝ) * ‖u - v‖
      rw [show (1 / 100 : ℝ) * u ℓ0 - (1 / 100 : ℝ) * v ℓ0 = (1 / 100 : ℝ) * (u ℓ0 - v ℓ0) by ring,
        abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have hDisj : HasDisjointNonlinearIndices P := hasDisjointNonlinearIndices_of_le_one P le_rfl
  let xZero : Fin 2 ⊕ Fin 0 → ℝ := Sum.elim ![0, 0] ![]
  have hxZeroFeas : IsFeasible P xZero := by
    refine ⟨⟨fun r ↦ Fin.elim0 r, ?_, ?_, fun k ↦ Fin.elim0 k⟩, fun i ↦ ?_⟩
    · rintro (j | k); · fin_cases j <;> norm_num [P, erratum2MINLP, xZero]
      · exact Fin.elim0 k
    · rintro (j | k); · fin_cases j <;> norm_num [P, erratum2MINLP, xZero]
      · exact Fin.elim0 k
    · fin_cases i
      simp only [P, erratum2MINLP, xZero, projArgs_apply, projRhs_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Sum.elim_inl, mul_zero]
  have hDiffNorm : N 0 (projArgs (P.argIndices 0) P.xUb - projArgs (P.argIndices 0) P.xLb) = 1 := by
    change ‖projArgs (P.argIndices 0) P.xUb - projArgs (P.argIndices 0) P.xLb‖ = 1
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ℓ ↦ ?_
      rw [hArgEq ℓ]; norm_num [P, erratum2MINLP, projArgs_apply, ℓ0]
    · have h1 := norm_le_pi_norm
        (projArgs (P.argIndices 0) P.xUb - projArgs (P.argIndices 0) P.xLb) ℓ0
      norm_num [P, erratum2MINLP, projArgs_apply, ℓ0] at h1; exact h1
  have hCenterVal : P.nonlin 0 (boxCenter (projArgs (P.argIndices 0) P.xLb)
      (projArgs (P.argIndices 0) P.xUb)) = 1 / 200 := by
    simp only [P, erratum2MINLP, boxCenter_apply, projArgs_apply, Sum.elim_inl,
      Matrix.cons_val_zero]
    norm_num
  have hMasterRes : ∀ x : Fin 2 ⊕ Fin 0 → ℝ,
      IsMasterFeasible P N (initAlgState P).J (initAlgState P).boxes x →
      0 ≤ x (Sum.inl 1) ∧
        (∀ i : Fin 1,
          |P.nonlin i (projArgs (P.argIndices i) x) - projRhs (P.rhsIndex i) x| ≤ ε) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_omegaRegion_iff.mp (hx.2 0)
    have hjEq : j = ⟨0, by simp [initAlgState]⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    rw [hjEq] at hj
    have hCover0 := isAlgBoxCover_initAlgState hWF.xLb_le_xUb 0
    have hWidthLe : |P.nonlin 0 (projArgs (P.argIndices 0) x) - projRhs (P.rhsIndex 0) x| ≤
        1 / 100 := by
      have hB := abs_sub_le_boxRhsWidth_of_mem_omegaBox (hWF.monotoneSeminorm 0)
        (hWF.lipschitzOnBox 0) (hCover0.subset_Icc ⟨0, by simp [initAlgState]⟩) hj
      have hLip0 : P.lipConst 0 = 1 / 100 := rfl
      simpa only [initAlgState, boxRhsWidth_apply, hDiffNorm, mul_one, hLip0] using hB
    rw [mem_omegaBox_iff] at hj
    have hLb1 := hj.2.1
    simp only [initAlgState, projAll_apply, projRhs_apply, hCenterVal, hDiffNorm] at hLb1
    have hx1Nonneg : 0 ≤ x (Sum.inl 1) := by norm_num [P, erratum2MINLP] at hLb1; linarith
    refine ⟨hx1Nonneg, fun i ↦ ?_⟩
    fin_cases i
    exact hWidthLe.trans (by norm_num [ε])
  have hDot : ∀ x : Fin 2 ⊕ Fin 0 → ℝ, dotProduct P.c x = x (Sum.inl 1) := fun x ↦ by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, P, erratum2MINLP]
  have hxZeroOpt : IsMasterOptimal P N (initAlgState P).J (initAlgState P).boxes xZero := by
    refine ⟨hxZeroFeas.isMasterFeasible_of_isBoxCover hWF
      (isAlgBoxCover_initAlgState hWF.xLb_le_xUb), fun y hy ↦ ?_⟩
    rw [hDot, hDot]; simpa [xZero] using (hMasterRes y hy).1
  have hNotApprox : ∀ x0 : Fin 2 ⊕ Fin 0 → ℝ,
      IsMasterFeasible P N (initAlgState P).J (initAlgState P).boxes x0 →
      ¬ IsApproxGlobalOptimal P ε x0 := by
    intro x0 hx0 hApp
    let y : Fin 2 ⊕ Fin 0 → ℝ := Sum.elim ![0, -1 / 10] ![]
    have hyEps : IsEpsFeasible P ε y := by
      refine ⟨⟨fun r ↦ Fin.elim0 r, ?_, ?_, fun k ↦ Fin.elim0 k⟩, fun i ↦ ?_⟩
      · rintro (j | k); · fin_cases j <;> norm_num [P, erratum2MINLP, y]
        · exact Fin.elim0 k
      · rintro (j | k); · fin_cases j <;> norm_num [P, erratum2MINLP, y]
        · exact Fin.elim0 k
      · fin_cases i
        change |(1 / 100 : ℝ) * y (Sum.inl 0) - y (Sum.inl 1)| ≤ 1 / 10
        norm_num [y]
    have hCmp := hApp.2 y hyEps
    rw [hDot, hDot] at hCmp
    have hx0Nonneg := (hMasterRes x0 hx0).1
    have hyVal : y (Sum.inl 1) = -1 / 10 := by simp [y]
    linarith
  have hNoStep : ¬ ∃ s', IsValidAlgStep P N (1 / 2) ε (initAlgState P) s' := by
    rintro ⟨_, xk, hOpt, ⟨i, hi⟩, _⟩
    have hLe := (hMasterRes xk hOpt.1).2 i
    linarith
  have hTermZero : IsAlgTerminal P N ε (initAlgState P) (.solution xZero) :=
    Or.inr ⟨xZero, hxZeroOpt, (hMasterRes xZero hxZeroOpt.1).2, rfl⟩
  refine ⟨hWF, hDisj, by norm_num [ε], ⟨xZero, hxZeroFeas⟩, hNoStep,
    ⟨xZero, hTermZero, hxZeroOpt.isRelaxedLowerOptimal_of_residual_le hWF
      (isAlgBoxCover_initAlgState hWF.xLb_le_xUb) (hMasterRes xZero hxZeroOpt.1).2,
      hNotApprox xZero hxZeroOpt.1⟩, fun x0 hTerm ↦ ?_⟩
  rcases hTerm with ⟨_, hInf⟩ | ⟨xk, hOpt, _, hSol⟩
  · cases hInf
  · cases AlgOutcome.solution.inj hSol
    exact hNotApprox x0 hOpt.1

/-- Joint intended-domain execution witness on `benchmarkMINLP` (`n = 3`, `m = 1`, `q = 1`,
`p = 1`, `lam = 1 / 4`, `ε = 1 / 8`): `algRun` terminates within `worstCaseIterBound` iterations
and returns `.solution xStar` (not `.infeasible`) satisfying `IsRelaxedLowerOptimal`. -/
theorem benchmarkMINLP_algRun_nonvacuous :
    let P := benchmarkMINLP
    let N : (i : Fin 1) → Seminorm ℝ (P.argIndices i → ℝ) := fun i ↦ supSeminorm (P.argIndices i)
    let lam : ℝ := 1 / 4
    let ε : ℝ := 1 / 8
    ∃ (hWF : IsWellFormedMINLP P N) (hDisj : HasDisjointNonlinearIndices P)
      (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) (xStar : Fin 3 ⊕ Fin 1 → ℝ),
      let res := algRun P N lam ε hWF hDisj hlam hε
      res.1 + 1 ≤ worstCaseIterBound P N lam ε ∧
        res.2 = .solution xStar ∧
        IsRelaxedLowerOptimal P ε xStar := by
  intro P N lam ε
  obtain ⟨hWF, _, hFeas, _, _⟩ := benchmarkMINLP_joint_nonvacuous
  have hDisj : HasDisjointNonlinearIndices P := hasDisjointNonlinearIndices_benchmarkMINLP
  have hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num [lam], by norm_num [lam]⟩
  have hε : 0 < ε := by norm_num [ε]
  let res := algRun P N lam ε hWF hDisj hlam hε
  have hSpec := algRun_spec P N lam ε hWF hDisj hlam hε
  rcases hOut : res.2 with _ | xStar
  · exact False.elim (hSpec.2.2.1 hOut hFeas)
  · exact ⟨hWF, hDisj, hlam, hε, xStar, hSpec.2.1 Nat.one_pos, hOut, hSpec.2.2.2 xStar hOut⟩

end Papers.arxiv_2208_06444
