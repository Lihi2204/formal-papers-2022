module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v3),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_02134.OnlineMPC
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Feasibility, Regional ISpS, and Asymptotic Stability (`arXiv:2204.02134v3`)

Formalization of Section 1.1 comparison functions (`\mathscr{K}` and `\mathscr{K}\mathscr{L}`),
Section 4.2 (`\eqref{eq:ISpS}`, Theorem `\ref{Th:RecFeasStab}`, Proposition `\ref{Prop:Stability}`),
and Appendix `\ref{Ap:StabProof}` of *Scalable tube model predictive control of uncertain linear
systems using ellipsoidal sets* (`arXiv:2204.02134v3`):

1. **Comparison function classes (`\mathscr{K}` and `\mathscr{K}\mathscr{L}`, Section 1.1)**:
   `Papers.«arxiv-2204.02134».IsClassK`, `Papers.«arxiv-2204.02134».IsClassKL`,
   `Papers.«arxiv-2204.02134».isClassK_id`, and `Papers.«arxiv-2204.02134».isClassKL_mul_pow`.
2. **Regional Input-to-State Practical Stability (`\eqref{eq:ISpS}`) and ISS (`c = 0`)**:
   `Papers.«arxiv-2204.02134».disturbanceHistorySupNorm`,
   `Papers.«arxiv-2204.02134».IsRegionallyISpSInSet` (robust positive invariance + ISpS trajectory
   bound), `Papers.«arxiv-2204.02134».IsRegionallyISpS` (additionally requiring compactness of the
   invariant region and `0` in its interior), and `Papers.«arxiv-2204.02134».IsRegionallyISS`.
3. **Theorem 1 (`\label{Th:RecFeasStab}`) and Erratum 3 (non-compactness of `\mathbb{X}_N`)**:
   `Papers.«arxiv-2204.02134».theorem_1_recursiveFeasibility_and_isps` proving recursive
   feasibility, robust positive invariance of `\mathbb{X}_N(\mathcal{X}_T)`, closed-loop polytopic
   constraint satisfaction, `IsRegionallyISpSInSet` on `\mathbb{X}_N(\mathcal{X}_T)`, and
   compactness + interior-origin property of `closure (\mathbb{X}_N(\mathcal{X}_T))` under compact
   `plant.constraintPolytope`; paired with
   `Papers.«arxiv-2204.02134».erratum3_feasibleInitialSet_not_isCompact` proving on a
   non-degenerate 2-state LFT plant with compact `0 ∈ interior C` that `\mathbb{X}_1(\mathcal{X}_T)`
   is not closed (hence not compact) at polytopic corners due to the strict tube scaling inequality
   `α_{0|k} > 0` in `\eqref{eq:OnlOptiProb}`.
4. **Proposition 6 (`\label{Prop:Stability}`) and Appendix `\ref{Ap:StabProof}`**:
   `Papers.«arxiv-2204.02134».switchingControl`, `Papers.«arxiv-2204.02134».switchingRollout`, and
   `Papers.«arxiv-2204.02134».proposition_6_stability` proving finite-time entry and robust
   positive invariance in `\mathcal{X}_T` for all `k ≥ t₁ + N` together with explicit `P`-weighted
   and supremum-norm exponential convergence to `0` once `w_k = 0` for `k ≥ t₂`.

## Main declarations

- `Papers.«arxiv-2204.02134».IsClassK`, `Papers.«arxiv-2204.02134».IsClassKL`,
  `Papers.«arxiv-2204.02134».disturbanceHistorySupNorm`,
  `Papers.«arxiv-2204.02134».IsRegionallyISpSInSet`,
  `Papers.«arxiv-2204.02134».IsRegionallyISpS`, `Papers.«arxiv-2204.02134».IsRegionallyISS`.
- `Papers.«arxiv-2204.02134».IsSoundOnlineSolver`,
  `Papers.«arxiv-2204.02134».exists_soundOnlineSolver`,
  `Papers.«arxiv-2204.02134».etmpcRollout_mem_feasibleInitialSet`,
  `Papers.«arxiv-2204.02134».theorem_1_recursiveFeasibility_and_isps`,
  `Papers.«arxiv-2204.02134».erratum3_feasibleInitialSet_not_isCompact`.
- `Papers.«arxiv-2204.02134».switchingControl`, `Papers.«arxiv-2204.02134».switchingRollout`,
  `Papers.«arxiv-2204.02134».proposition_6_stability`.

## Source correspondence

- Comparison functions `\mathscr{K}` and `\mathscr{K}\mathscr{L}`
  (`main.tex`, lines 122--125):
  `Papers.«arxiv-2204.02134».IsClassK`, `Papers.«arxiv-2204.02134».IsClassKL`.
- Regional ISpS Definition (`\eqref{eq:ISpS}`, lines 798--806):
  `Papers.«arxiv-2204.02134».IsRegionallyISpSInSet`,
  `Papers.«arxiv-2204.02134».IsRegionallyISpS`, `Papers.«arxiv-2204.02134».IsRegionallyISS`.
- Theorem 1 (`\label{Th:RecFeasStab}`, lines 808--824):
  `Papers.«arxiv-2204.02134».theorem_1_recursiveFeasibility_and_isps`.
- Proposition 6 (`\label{Prop:Stability}`, lines 828--830) and Appendix `\ref{Ap:StabProof}`
  (lines 1056--1065):
  `Papers.«arxiv-2204.02134».switchingControl`, `Papers.«arxiv-2204.02134».switchingRollout`,
  `Papers.«arxiv-2204.02134».proposition_6_stability`.

## Formalization notes

- **Erratum 3 (non-closedness / non-compactness of `\mathbb{X}_N(\mathcal{X}_T)` in Theorem 1)**:
  Definition 1 (`\eqref{eq:ISpS}`, line 799) requires the region `\mathbb{X}` to be compact, and
  the proof of Theorem 1 (line 823) writes `\max_{x ∈ \mathbb{X}_N(\mathcal{X}_T)} ‖x‖`. Because
  `\eqref{eq:OnlOptiProb}` imposes strict positivity `α_{0|k} > 0`, no smooth ellipsoid
  `z₀ ⊕ α₀ \bar{\mathcal{X}}` (`α₀ > 0`) can touch a sharp corner of the polytopic constraint set
  while remaining inside the polytope
  (`Papers.«arxiv-2204.02134».erratum3_feasibleInitialSet_not_isCompact`: `x_bd = (2, 2)` lies in
  `closure (\mathbb{X}_1(\mathcal{X}_T))` as the limit of `(2 - r, 2 - r)`, yet
  `(2, 2) ∉ \mathbb{X}_1(\mathcal{X}_T)`). Nevertheless, `\mathbb{X}_N(\mathcal{X}_T)` is
  bounded (`isBounded_feasibleInitialSet_of_isCompact`), so replacing `\max` by an upper bound
  `c ≥ 0` on `‖x‖` over `\mathbb{X}_N(\mathcal{X}_T)` establishes the regional ISpS trajectory
  bound on `\mathbb{X}_N(\mathcal{X}_T)` (`IsRegionallyISpSInSet`), while
  `closure (\mathbb{X}_N(\mathcal{X}_T))` is compact with `0` in its interior.
- **Candidate terminal shift in Theorem 1 proof (`\eqref{eq:CandidateSoln}`, line 817)**:
  `\eqref{eq:CandidateSoln}` sets `z_{N|k+1} = (A + B K) z^*_{N|k}, α_{N|k+1} = α^*_{N|k}`, whereas
  Proposition 4 guarantees transition into `\mathcal{X}_T = \mathcal{X}(0, 1)` rather than into
  `\mathcal{X}((A + B K) z^*_{N|k}, α^*_{N|k})`. Resetting `(z_{N|k+1}, α_{N|k+1}) = (0, 1)`
  (`exists_onlineFeasible_next`) makes Proposition 4 apply directly.
- **Indexing in Proposition 6 and Appendix `\ref{Ap:StabProof}` (lines 246, 829, 1060)**:
  after switching to the frozen plan `R^*(x_{t₁})` at step `t₁`, open-loop tube control applies for
  `k - t₁ ∈ {0, …, N - 1}` and terminal feedback `u_k = K x_k` applies at `k - t₁ ≥ N` (including
  `l = N`); exponential contraction holds once `w_k = 0` for `k ≥ t₂` starting at
  `t₃ = max (t₁ + N) t₂`.
-/

@[expose] public section

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixOrder

namespace Papers.arxiv_2204_02134

/-! ### Section 1.1: Comparison Functions (`\mathscr{K}` and `\mathscr{K}\mathscr{L}`) -/

section ComparisonFunctions

/-- Class `\mathscr{K}` comparison function on `[0, ∞)` (Section 1.1, line 122): continuous on
`[0, ∞)`, `α 0 = 0`, positive on `(0, ∞)`, and strictly increasing on `[0, ∞)`. -/
def IsClassK (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Ici 0) ∧
  α 0 = 0 ∧
  (∀ s > 0, 0 < α s) ∧
  StrictMonoOn α (Ici 0)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».IsClassK`. -/
lemma isClassK_def (α : ℝ → ℝ) :
    IsClassK α =
      (ContinuousOn α (Ici 0) ∧
        α 0 = 0 ∧
        (∀ s > 0, 0 < α s) ∧
        StrictMonoOn α (Ici 0)) :=
  rfl

/-- Nonnegativity of any `\mathscr{K}` function on `[0, ∞)`. -/
lemma IsClassK.nonneg {α : ℝ → ℝ} (hα : IsClassK α) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ α s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [hα.2.1]
  · exact (hα.2.2.1 s hpos).le

/-- Linear scaling `s ↦ a * s` (`a > 0`) belongs to `\mathscr{K}`. -/
theorem isClassK_mul_id {a : ℝ} (ha : 0 < a) : IsClassK (fun s ↦ a * s) := by
  refine ⟨(continuous_const.mul continuous_id).continuousOn, mul_zero a,
    fun s hs ↦ mul_pos ha hs, ?_⟩
  intro x _ y _ hxy
  exact mul_lt_mul_of_pos_left hxy ha

/-- Identity map `s ↦ s` belongs to `\mathscr{K}`. -/
theorem isClassK_id : IsClassK id := by
  have h : (id : ℝ → ℝ) = fun s ↦ 1 * s := funext fun s ↦ (one_mul s).symm
  rw [h]
  exact isClassK_mul_id zero_lt_one

/-- Discrete-time class `\mathscr{K}\mathscr{L}` function `β : ℝ → ℕ → ℝ` (Section 1.1, line 124):
`s ↦ β s t` is in `\mathscr{K}` for every `t : ℕ`, `t ↦ β s t` is strictly decreasing for every
`s > 0`, and `β s t → 0` as `t → ∞` for every `s ≥ 0`. -/
def IsClassKL (β : ℝ → ℕ → ℝ) : Prop :=
  (∀ t : ℕ, IsClassK (fun s ↦ β s t)) ∧
  (∀ s > 0, StrictAnti (fun t : ℕ ↦ β s t)) ∧
  (∀ s ≥ 0, Tendsto (fun t : ℕ ↦ β s t) atTop (𝓝 0))

/-- Definitional expansion of `Papers.«arxiv-2204.02134».IsClassKL`. -/
lemma isClassKL_def (β : ℝ → ℕ → ℝ) :
    IsClassKL β =
      ((∀ t : ℕ, IsClassK (fun s ↦ β s t)) ∧
        (∀ s > 0, StrictAnti (fun t : ℕ ↦ β s t)) ∧
        (∀ s ≥ 0, Tendsto (fun t : ℕ ↦ β s t) atTop (𝓝 0))) :=
  rfl

/-- Geometric decay `β s t = a * r ^ t * s` (`a > 0`, `0 < r < 1`) belongs to
`\mathscr{K}\mathscr{L}`. -/
theorem isClassKL_mul_pow {a r : ℝ} (ha : 0 < a) (hr₀ : 0 < r) (hr₁ : r < 1) :
    IsClassKL (fun s t ↦ a * r ^ t * s) := by
  refine ⟨fun t ↦ isClassK_mul_id (mul_pos ha (pow_pos hr₀ t)), ?_, ?_⟩
  · intro s hs t₁ t₂ ht
    have hpow : r ^ t₂ < r ^ t₁ := pow_lt_pow_right_of_lt_one₀ hr₀ hr₁ ht
    have hmul1 : a * r ^ t₂ < a * r ^ t₁ := mul_lt_mul_of_pos_left hpow ha
    exact mul_lt_mul_of_pos_right hmul1 hs
  · intro s _
    have hlim : Tendsto (fun t : ℕ ↦ a * (r ^ t * s)) atTop (𝓝 (a * (0 * s))) :=
      tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).mul
        tendsto_const_nhds)
    simpa only [zero_mul, mul_zero, mul_assoc] using hlim

end ComparisonFunctions

/-! ### Section 4.2: Regional Input-to-State Practical Stability (`\eqref{eq:ISpS}`) -/

section RegionalISpS

variable {nx nw : Type*}

/-- Finite-horizon disturbance history supremum norm `\sup_{0 ≤ j < t} ‖w_j‖` (`0` when `t = 0`),
corresponding to `‖\mathbf{w}‖_∞` in `\eqref{eq:ISpS}`. -/
def disturbanceHistorySupNorm [Norm (nw → ℝ)] (w : ℕ → nw → ℝ) (t : ℕ) : ℝ :=
  if ht : 0 < t then
    (Finset.range t).sup' ⟨0, Finset.mem_range.mpr ht⟩ (fun j ↦ ‖w j‖)
  else
    0

/-- Evaluation of `Papers.«arxiv-2204.02134».disturbanceHistorySupNorm` at `t = 0`. -/
@[simp]
lemma disturbanceHistorySupNorm_zero [Norm (nw → ℝ)] (w : ℕ → nw → ℝ) :
    disturbanceHistorySupNorm w 0 = 0 := by
  simp [disturbanceHistorySupNorm]

/-- Nonnegativity of `Papers.«arxiv-2204.02134».disturbanceHistorySupNorm`. -/
lemma disturbanceHistorySupNorm_nonneg [SeminormedAddCommGroup (nw → ℝ)]
    (w : ℕ → nw → ℝ) (t : ℕ) :
    0 ≤ disturbanceHistorySupNorm w t := by
  dsimp [disturbanceHistorySupNorm]
  split_ifs with ht
  · exact le_trans (norm_nonneg (w 0))
      (Finset.le_sup' (fun j ↦ ‖w j‖) (Finset.mem_range.mpr ht))
  · exact le_rfl

/-- Pointwise bound `‖w j‖ ≤ disturbanceHistorySupNorm w t` for `j < t`. -/
lemma norm_le_disturbanceHistorySupNorm [Norm (nw → ℝ)] (w : ℕ → nw → ℝ) {j t : ℕ} (hj : j < t) :
    ‖w j‖ ≤ disturbanceHistorySupNorm w t := by
  have ht : 0 < t := Nat.zero_lt_of_lt hj
  simp only [disturbanceHistorySupNorm, ht, ↓reduceDIte]
  exact Finset.le_sup' (fun i ↦ ‖w i‖) (Finset.mem_range.mpr hj)

/-- Regional Input-to-State Practical Stability (ISpS) trajectory and robust positive invariance
property in a set `X` (`\eqref{eq:ISpS}` without compactness of `X`), stated on canonical
`Dynamics.IsRobustPositiveInvariantSet` and `Dynamics.stateRollout`. -/
def IsRegionallyISpSInSet {nx nw nΔ_mat : Type*}
    [SeminormedAddCommGroup (nx → ℝ)] [SeminormedAddCommGroup (nw → ℝ)]
    (step : (nx → ℝ) → nΔ_mat × (nw → ℝ) → (nx → ℝ))
    (D : Set nΔ_mat) (W : Set (nw → ℝ)) (X : Set (nx → ℝ)) : Prop :=
  Dynamics.IsRobustPositiveInvariantSet step X (D ×ˢ W) X ∧
  ∃ (β : ℝ → ℕ → ℝ) (δ₁ : ℝ → ℝ) (c : ℝ),
    IsClassKL β ∧ IsClassK δ₁ ∧ 0 ≤ c ∧
    ∀ x₀ ∈ X, ∀ (Δ : ℕ → nΔ_mat) (w : ℕ → nw → ℝ),
      (∀ k, Δ k ∈ D) → (∀ k, w k ∈ W) →
      ∀ t > 0,
        ‖Dynamics.stateRollout (fun _ x dw ↦ step x dw) x₀ (fun k ↦ (Δ k, w k)) t‖ ≤
          β ‖x₀‖ t + δ₁ (disturbanceHistorySupNorm w t) + c

/-- Full Regional ISpS in a compact region `X` containing `0` in its interior
(Definition 1, `\eqref{eq:ISpS}`, lines 798--804). -/
def IsRegionallyISpS {nx nw nΔ_mat : Type*}
    [SeminormedAddCommGroup (nx → ℝ)] [SeminormedAddCommGroup (nw → ℝ)]
    (step : (nx → ℝ) → nΔ_mat × (nw → ℝ) → (nx → ℝ))
    (D : Set nΔ_mat) (W : Set (nw → ℝ)) (X : Set (nx → ℝ)) : Prop :=
  IsCompact X ∧
  (0 : nx → ℝ) ∈ interior X ∧
  IsRegionallyISpSInSet step D W X

/-- Regional Input-to-State Stability (ISS, line 805): Regional ISpS with constant `c = 0`. -/
def IsRegionallyISS {nx nw nΔ_mat : Type*}
    [SeminormedAddCommGroup (nx → ℝ)] [SeminormedAddCommGroup (nw → ℝ)]
    (step : (nx → ℝ) → nΔ_mat × (nw → ℝ) → (nx → ℝ))
    (D : Set nΔ_mat) (W : Set (nw → ℝ)) (X : Set (nx → ℝ)) : Prop :=
  IsCompact X ∧
  (0 : nx → ℝ) ∈ interior X ∧
  Dynamics.IsRobustPositiveInvariantSet step X (D ×ˢ W) X ∧
  ∃ (β : ℝ → ℕ → ℝ) (δ₁ : ℝ → ℝ),
    IsClassKL β ∧ IsClassK δ₁ ∧
    ∀ x₀ ∈ X, ∀ (Δ : ℕ → nΔ_mat) (w : ℕ → nw → ℝ),
      (∀ k, Δ k ∈ D) → (∀ k, w k ∈ W) →
      ∀ t > 0,
        ‖Dynamics.stateRollout (fun _ x dw ↦ step x dw) x₀ (fun k ↦ (Δ k, w k)) t‖ ≤
          β ‖x₀‖ t + δ₁ (disturbanceHistorySupNorm w t)

/-- Every regionally ISS system is regionally ISpS (`c = 0`). -/
theorem IsRegionallyISS.isRegionallyISpS {nx nw nΔ_mat : Type*}
    [SeminormedAddCommGroup (nx → ℝ)] [SeminormedAddCommGroup (nw → ℝ)]
    {step : (nx → ℝ) → nΔ_mat × (nw → ℝ) → (nx → ℝ)}
    {D : Set nΔ_mat} {W : Set (nw → ℝ)} {X : Set (nx → ℝ)}
    (h : IsRegionallyISS step D W X) :
    IsRegionallyISpS step D W X := by
  rcases h with ⟨hComp, hInt, hRPI, β, δ₁, hβ, hδ₁, hBound⟩
  refine ⟨hComp, hInt, hRPI, β, δ₁, 0, hβ, hδ₁, le_rfl, ?_⟩
  intro x₀ hx₀ Δ w hΔ hw t ht
  simpa only [add_zero] using hBound x₀ hx₀ Δ w hΔ hw t ht

end RegionalISpS

/-! ### Section 4.2: Theorem 1 (`Th:RecFeasStab`) and Erratum 3 Counterexample -/

section Theorem1AndErratum3

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Soundness predicate for an online ETMPC solver: for every state `x ∈ feasibleInitialSet`,
`solver x` returns a feasible solution of `\eqref{eq:OnlOptiProb}`. -/
def IsSoundOnlineSolver
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    (P L : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ) (N : ℕ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N) : Prop :=
  ∀ x ∈ feasibleInitialSet plant P L K PC N, IsOnlineFeasible plant P L K PC N x (solver x)

/-- Existence of a sound online solver for `\eqref{eq:OnlOptiProb}` via classical choice on
`feasibleInitialSet` (defaulting to a stationary dummy outside `feasibleInitialSet`). -/
theorem exists_soundOnlineSolver
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    (P L : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ) (N : ℕ) :
    ∃ solver : (nx → ℝ) → OnlineSolution nx nu δ N,
      IsSoundOnlineSolver plant P L K PC N solver := by
  classical
  let defaultSol : OnlineSolution nx nu δ N :=
    { z := fun _ ↦ 0
      α := fun _ ↦ 1
      v := fun _ ↦ 0
      τ₁ := fun _ ↦ 1
      τ₂ := fun _ _ ↦ 1
      τ₃ := fun _ ↦ 1
      τ₄ := fun _ ↦ 1
      γ := fun _ ↦ 1
      τ₁T := 1
      τ₂T := 1
      γT := 1 }
  refine ⟨fun x ↦ if hx : x ∈ feasibleInitialSet plant P L K PC N then hx.choose else defaultSol,
    fun x hx ↦ ?_⟩
  simp only [hx, ↓reduceDIte]
  exact hx.choose_spec

/-- Closed-loop trajectory invariance in `feasibleInitialSet` for all `k : ℕ` under any sound
online solver. -/
theorem etmpcRollout_mem_feasibleInitialSet
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    {sol : OfflineSolution nx nu δ} (hOff : IsOfflineFeasible plant sol)
    {L : Matrix nx nx ℝ} (hL : sol.P = Lᵀ * L)
    {PC : Matrix nx nx ℝ} (hPC : PC.PosDef) {N : ℕ}
    {solver : (nx → ℝ) → OnlineSolution nx nu δ N}
    (hSolver : IsSoundOnlineSolver plant sol.P L sol.K PC N solver)
    {x₀ : nx → ℝ} (hx₀ : x₀ ∈ feasibleInitialSet plant sol.P L sol.K PC N)
    {Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hΔ : ∀ k, Δ k ∈ plant.deltaSet)
    {w : ℕ → nw → ℝ} (hw : ∀ k, w k ∈ plant.disturbanceSet) :
    ∀ k : ℕ, etmpcRollout plant sol.K solver x₀ Δ w k ∈
      feasibleInitialSet plant sol.P L sol.K PC N := by
  intro k
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [etmpcRollout_succ, etmpcControl_def]
    exact exists_onlineFeasible_next plant hOff hL hPC (hSolver _ ih) (hΔ k) (hw k)

/-- **Theorem 1 (`\label{Th:RecFeasStab}`)**:
Let `sol` be a feasible solution of the offline design problem `\eqref{eq:OfflineOpt}`,
`P = Lᵀ * L`, `PC ≻ 0`, `plant.constraintPolytope` be compact, and `solver` be any sound online
ETMPC solver. Then:
1. `feasibleInitialSet plant sol.P L sol.K PC N` contains `0` in its interior and is a robust
   positively invariant set of the closed-loop ETMPC dynamics;
2. `closure (feasibleInitialSet plant sol.P L sol.K PC N)` is compact and contains `0` in its
   interior;
3. For every `x₀ ∈ feasibleInitialSet`, the online SDP `\eqref{eq:OnlOptiProb}` is feasible at every
   step `k : ℕ`, the state trajectory remains in `feasibleInitialSet`, and all state-input pairs
   `(x_k, u_k)` satisfy `plant.constraintPolytope`;
4. The closed-loop ETMPC dynamics satisfy `IsRegionallyISpSInSet` on `feasibleInitialSet` with
   respect to `w_k`. -/
theorem theorem_1_recursiveFeasibility_and_isps
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    (hCompactC : IsCompact plant.constraintPolytope)
    {sol : OfflineSolution nx nu δ} (hOff : IsOfflineFeasible plant sol)
    {L : Matrix nx nx ℝ} (hL : sol.P = Lᵀ * L)
    {PC : Matrix nx nx ℝ} (hPC : PC.PosDef) (N : ℕ)
    {solver : (nx → ℝ) → OnlineSolution nx nu δ N}
    (hSolver : IsSoundOnlineSolver plant sol.P L sol.K PC N solver) :
    let XN := feasibleInitialSet plant sol.P L sol.K PC N
    let step := fun (x : nx → ℝ) (dw : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ × (nw → ℝ)) ↦
      plant.closedLoopStep dw.1 x (etmpcControl sol.K solver x) dw.2
    (0 : nx → ℝ) ∈ interior XN ∧
    IsCompact (closure XN) ∧
    (0 : nx → ℝ) ∈ interior (closure XN) ∧
    (∀ x₀ ∈ XN, ∀ (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ),
      (∀ k, Δ k ∈ plant.deltaSet) → (∀ k, w k ∈ plant.disturbanceSet) →
      ∀ k : ℕ,
        let xk := etmpcRollout plant sol.K solver x₀ Δ w k
        xk ∈ XN ∧
        IsOnlineFeasible plant sol.P L sol.K PC N xk (solver xk) ∧
        (xk, etmpcControl sol.K solver xk) ∈ plant.constraintPolytope) ∧
    IsRegionallyISpSInSet step plant.deltaSet plant.disturbanceSet XN := by
  intro XN step
  have hP : sol.P.PosDef := hOff.p_posDef
  have h0_int : (0 : nx → ℝ) ∈ interior XN :=
    zero_mem_interior_feasibleInitialSet plant hOff hL hPC N
  have hBounded : Bornology.IsBounded XN :=
    isBounded_feasibleInitialSet_of_isCompact plant hCompactC hP hL sol.K PC
      hOff.terminal_constraints N
  have hCompactClosure : IsCompact (closure XN) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hBounded.closure⟩
  have h0_int_closure : (0 : nx → ℝ) ∈ interior (closure XN) :=
    interior_mono subset_closure h0_int
  have hRPI :
      Dynamics.IsRobustPositiveInvariantSet step XN
        (plant.deltaSet ×ˢ plant.disturbanceSet) XN := by
    rw [Dynamics.isRobustPositiveInvariantSet_iff]
    refine ⟨Subset.rfl, ?_⟩
    rintro x hx ⟨Δ, w⟩ ⟨hΔ, hw⟩
    exact exists_onlineFeasible_next plant hOff hL hPC (hSolver x hx) hΔ hw
  have hTraj :
      ∀ x₀ ∈ XN, ∀ (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ),
        (∀ k, Δ k ∈ plant.deltaSet) → (∀ k, w k ∈ plant.disturbanceSet) →
        ∀ k : ℕ,
          let xk := etmpcRollout plant sol.K solver x₀ Δ w k
          xk ∈ XN ∧
          IsOnlineFeasible plant sol.P L sol.K PC N xk (solver xk) ∧
          (xk, etmpcControl sol.K solver xk) ∈ plant.constraintPolytope := by
    intro x₀ hx₀ Δ w hΔ hw k
    have hmem := etmpcRollout_mem_feasibleInitialSet plant hOff hL hPC hSolver hx₀ hΔ hw k
    have hfeas := hSolver _ hmem
    exact ⟨hmem, hfeas, hfeas.applied_mem_constraintPolytope hP hL hOff.terminal_constraints⟩
  obtain ⟨c_bound, hc_bound⟩ := Metric.isBounded_iff_subset_closedBall (0 : nx → ℝ) |>.mp hBounded
  let c : ℝ := max c_bound 0
  have hc_nonneg : 0 ≤ c := le_max_right _ _
  have hnorm_le_c : ∀ x ∈ XN, ‖x‖ ≤ c := by
    intro x hx
    have hx_ball := hc_bound hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    exact le_trans hx_ball (le_max_left _ _)
  have hISpS : IsRegionallyISpSInSet step plant.deltaSet plant.disturbanceSet XN := by
    refine ⟨hRPI, (fun s t ↦ (1 / 2 : ℝ) ^ t * s), id, c,
      ?_, isClassK_id, hc_nonneg, ?_⟩
    · simpa only [one_mul] using isClassKL_mul_pow zero_lt_one (by norm_num) (by norm_num)
    · intro x₀ hx₀ Δ w hΔ hw t _
      have hxt_mem :
          Dynamics.stateRollout (fun _ x dw ↦ step x dw) x₀ (fun k ↦ (Δ k, w k)) t ∈ XN :=
        etmpcRollout_mem_feasibleInitialSet plant hOff hL hPC hSolver hx₀ hΔ hw t
      have hxt_le :
          ‖Dynamics.stateRollout (fun _ x dw ↦ step x dw) x₀ (fun k ↦ (Δ k, w k)) t‖ ≤ c :=
        hnorm_le_c _ hxt_mem
      have hβ_nonneg : 0 ≤ (1 / 2 : ℝ) ^ t * ‖x₀‖ := by positivity
      have hδ_nonneg : 0 ≤ id (disturbanceHistorySupNorm w t) :=
        disturbanceHistorySupNorm_nonneg w t
      linarith
  exact ⟨h0_int, hCompactClosure, h0_int_closure, hTraj, hISpS⟩

private def erratum3Fmat : Matrix (Fin 8) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2
    else if i = 1 ∧ j = 0 then -1 / 2
    else if i = 2 ∧ j = 1 then 1 / 2
    else if i = 3 ∧ j = 1 then -1 / 2
    else 0

private def erratum3Gmat : Matrix (Fin 8) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 4 ∧ j = 0 then 1 / 2
    else if i = 5 ∧ j = 0 then -1 / 2
    else if i = 6 ∧ j = 1 then 1 / 2
    else if i = 7 ∧ j = 1 then -1 / 2
    else 0

private def erratum3Plant : LFTPlant (Fin 2) (Fin 2) (Fin 2) (Fin 8) 1 (fun _ ↦ Fin 2) where
  A := (1 / 4 : ℝ) • 1
  B := (1 / 4 : ℝ) • 1
  Bp := Matrix.of fun i j ↦ if i = j.2 then (1 / 8 : ℝ) else 0
  Bw := (1 / 8 : ℝ) • 1
  Cq := Matrix.of fun i j ↦ if i.2 = j then (1 / 8 : ℝ) else 0
  Du := 0
  Dw := 0
  PΔ := 1
  Pw := 1
  F := erratum3Fmat
  G := erratum3Gmat
  Qx := 1
  Qu := 1
  hPΔ_pos := PosDef.one
  hPw_pos := PosDef.one
  hQx_pos := PosDef.one
  hQu_pos := PosDef.one

private def erratum3Sol : OfflineSolution (Fin 2) (Fin 2) 1 where
  Pinv := 1
  Y := -(1 : ℝ) • 1
  τ₁O := 1 / 4
  τ₂O := fun _ ↦ 1
  τ₃O := 1 / 4

private lemma erratum3Sol_p_eq : erratum3Sol.P = 1 := by
  rw [offlineSolution_p_def]
  simp [erratum3Sol]

private lemma erratum3Sol_k_eq : erratum3Sol.K = -1 := by
  rw [offlineSolution_k_def]
  simp [erratum3Sol]

private lemma erratum3_blockScale_one :
    blockScale (fun _ : Fin 1 ↦ Fin 2) (fun _ ↦ (1 : ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;> simp

private lemma erratum3_matrices_ne_zero :
    erratum3Plant.A ≠ 0 ∧ erratum3Plant.B ≠ 0 ∧ erratum3Plant.Bp ≠ 0 ∧
    erratum3Plant.Bw ≠ 0 ∧ erratum3Plant.Cq ≠ 0 ∧ erratum3Plant.F ≠ 0 ∧
    erratum3Plant.G ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [erratum3Plant] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [erratum3Plant] at h0
  · intro h; have h0 := congrFun (congrFun h 0) ⟨0, 0⟩; norm_num [erratum3Plant] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [erratum3Plant] at h0
  · intro h; have h0 := congrFun (congrFun h ⟨0, 0⟩) 0; norm_num [erratum3Plant] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [erratum3Plant, erratum3Fmat] at h0
  · intro h; have h0 := congrFun (congrFun h 4) 0; norm_num [erratum3Plant, erratum3Gmat] at h0

private lemma erratum3_compact_and_interior :
    IsCompact erratum3Plant.constraintPolytope ∧
    ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈ interior erratum3Plant.constraintPolytope := by
  refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩, ?_⟩
  · have heq :
        erratum3Plant.constraintPolytope =
          ⋂ i : Fin 8, { xu : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
            (erratum3Plant.F *ᵥ xu.1 + erratum3Plant.G *ᵥ xu.2) i ≤ 1 } := by
      ext ⟨x, u⟩
      simp [LFTPlant.mem_constraintPolytope_iff]
    rw [heq]
    exact isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
    rintro ⟨x, u⟩ hxu
    rw [erratum3Plant.mem_constraintPolytope_iff] at hxu
    have h0 := hxu 0; have h1 := hxu 1; have h2 := hxu 2; have h3 := hxu 3
    have h4 := hxu 4; have h5 := hxu 5; have h6 := hxu 6; have h7 := hxu 7
    simp only [erratum3Plant, erratum3Fmat, erratum3Gmat, mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Pi.add_apply] at h0 h1 h2 h3 h4 h5 h6 h7
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7
    have hx0 : |x 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx1 : |x 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hu0 : |u 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hu1 : |u 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_norm : ‖x‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> simpa [Real.norm_eq_abs]
    have hu_norm : ‖u‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> simpa [Real.norm_eq_abs]
    rw [Prod.norm_def]
    exact max_le hx_norm hu_norm
  · refine mem_interior.mpr
      ⟨Metric.ball ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) 1, ?_, Metric.isOpen_ball,
        Metric.mem_ball_self zero_lt_one⟩
    rintro ⟨x, u⟩ hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hball
    have hdx : ‖x‖ < 1 := by simpa [dist_zero_right] using hball.1
    have hdu : ‖u‖ < 1 := by simpa [dist_zero_right] using hball.2
    have hx0 : |x 0| < 1 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm x 0) hdx
    have hx1 : |x 1| < 1 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm x 1) hdx
    have hu0 : |u 0| < 1 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm u 0) hdu
    have hu1 : |u 1| < 1 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm u 1) hdu
    rw [erratum3Plant.mem_constraintPolytope_iff]
    intro i
    fin_cases i <;>
    · simp only [erratum3Plant, erratum3Fmat, erratum3Gmat, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Pi.add_apply]
      norm_num
      linarith [abs_lt.mp hx0, abs_lt.mp hx1, abs_lt.mp hu0, abs_lt.mp hu1]

private lemma erratum3_isOfflineFeasible : IsOfflineFeasible erratum3Plant erratum3Sol := by
  have hT₂ : blockScale (fun _ : Fin 1 ↦ Fin 2) erratum3Sol.τ₂O = 1 := erratum3_blockScale_one
  have hInvLMI :
      invarianceLMI erratum3Plant erratum3Sol.Pinv erratum3Sol.Y
        erratum3Sol.τ₁O erratum3Sol.τ₂O erratum3Sol.τ₃O ≤ 0 := by
    rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [invarianceLMI_def]
      have hM₁₁_symm :
          (fromBlocks
            (fromBlocks (-erratum3Sol.τ₁O • erratum3Sol.Pinv) 0 0
              (-blockScale (fun _ ↦ Fin 2) erratum3Sol.τ₂O * erratum3Plant.PΔ))
            0 0 (-erratum3Sol.τ₃O • erratum3Plant.Pw)).IsSymm := by
        refine isSymm_fromBlocks_diag
          (isSymm_fromBlocks_diag (by simp [IsSymm, erratum3Sol])
            (by rw [hT₂]; simp [IsSymm, erratum3Plant]))
          (by simp [IsSymm, erratum3Plant])
      have hM₂₂_symm :
          (fromBlocks (-erratum3Sol.Pinv) 0 0
            (-blockScale (fun _ : Fin 1 ↦ Fin 2) erratum3Sol.τ₂O)).IsSymm :=
        isSymm_fromBlocks_diag (by simp [IsSymm, erratum3Sol]) (by rw [hT₂]; simp [IsSymm])
      exact isSymm_fromBlocks_symm hM₁₁_symm hM₂₂_symm
    · let u₁ : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inl i)))
      let u₂ : (Σ _ : Fin 1, Fin 2) → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inr i)))
      let u₃ : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inr i))
      let u₄ : Fin 2 → ℝ := fun i ↦ v (Sum.inr (Sum.inl i))
      let u₅ : (Σ _ : Fin 1, Fin 2) → ℝ := fun i ↦ v (Sum.inr (Sum.inr i))
      have hv_eq : v = invarianceVec u₁ u₂ u₃ u₄ u₅ := by
        ext (((i | i) | i) | (i | i)) <;> rfl
      rw [hv_eq, dotProduct_invarianceLMI_mulVec erratum3Plant (by simp [IsSymm, erratum3Sol])]
      have hABx :
          erratum3Plant.A *ᵥ (erratum3Sol.Pinv *ᵥ u₁) +
            erratum3Plant.B *ᵥ (erratum3Sol.Y *ᵥ u₁) = 0 := by
        ext i; fin_cases i <;>
          simp [erratum3Plant, erratum3Sol, mulVec, dotProduct, Fin.sum_univ_two]
      rw [hT₂, hABx]
      simp only [erratum3Plant, erratum3Sol, one_mulVec, zero_mulVec, smul_mulVec, zero_add,
        add_zero, dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply,
        Matrix.one_apply, ite_mul, one_mul, zero_mul]
      norm_num
      have hsos :
          0 ≤ (1 / 4 : ℝ) * (u₁ 0 - u₅ ⟨0, 0⟩ / 2) ^ 2 +
            (1 / 4 : ℝ) * (u₁ 1 - u₅ ⟨0, 1⟩ / 2) ^ 2 +
            (15 / 16 : ℝ) * (u₅ ⟨0, 0⟩ ^ 2 + u₅ ⟨0, 1⟩ ^ 2) +
            (1 / 2 : ℝ) * (u₄ 0 - u₂ ⟨0, 0⟩ / 4) ^ 2 +
            (1 / 2 : ℝ) * (u₄ 1 - u₂ ⟨0, 1⟩ / 4) ^ 2 +
            (31 / 32 : ℝ) * (u₂ ⟨0, 0⟩ ^ 2 + u₂ ⟨0, 1⟩ ^ 2) +
            (1 / 2 : ℝ) * (u₄ 0 - u₃ 0 / 4) ^ 2 +
            (1 / 2 : ℝ) * (u₄ 1 - u₃ 1 / 4) ^ 2 +
            (7 / 32 : ℝ) * (u₃ 0 ^ 2 + u₃ 1 ^ 2) := by positivity
      have hid :
          -(1 / 4 * (u₁ 0 * u₁ 0 + u₁ 1 * u₁ 1)) -
            (u₂ ⟨0, 0⟩ * u₂ ⟨0, 0⟩ + u₂ ⟨0, 1⟩ * u₂ ⟨0, 1⟩) -
            1 / 4 * (u₃ 0 * u₃ 0 + u₃ 1 * u₃ 1) - (u₄ 0 * u₄ 0 + u₄ 1 * u₄ 1) -
            (u₅ ⟨0, 0⟩ * u₅ ⟨0, 0⟩ + u₅ ⟨0, 1⟩ * u₅ ⟨0, 1⟩) +
            2 * (u₄ 0 * (1 / 8 * u₂ ⟨0, 0⟩ + 1 / 8 * u₃ 0) +
              u₄ 1 * (1 / 8 * u₂ ⟨0, 1⟩ + 1 / 8 * u₃ 1)) +
            2 * (u₅ ⟨0, 0⟩ * (1 / 8 * u₁ 0) + u₅ ⟨0, 1⟩ * (1 / 8 * u₁ 1)) =
          -((1 / 4 : ℝ) * (u₁ 0 - u₅ ⟨0, 0⟩ / 2) ^ 2 +
            (1 / 4 : ℝ) * (u₁ 1 - u₅ ⟨0, 1⟩ / 2) ^ 2 +
            (15 / 16 : ℝ) * (u₅ ⟨0, 0⟩ ^ 2 + u₅ ⟨0, 1⟩ ^ 2) +
            (1 / 2 : ℝ) * (u₄ 0 - u₂ ⟨0, 0⟩ / 4) ^ 2 +
            (1 / 2 : ℝ) * (u₄ 1 - u₂ ⟨0, 1⟩ / 4) ^ 2 +
            (31 / 32 : ℝ) * (u₂ ⟨0, 0⟩ ^ 2 + u₂ ⟨0, 1⟩ ^ 2) +
            (1 / 2 : ℝ) * (u₄ 0 - u₃ 0 / 4) ^ 2 +
            (1 / 2 : ℝ) * (u₄ 1 - u₃ 1 / 4) ^ 2 +
            (7 / 32 : ℝ) * (u₃ 0 ^ 2 + u₃ 1 ^ 2)) := by ring
      linarith
  have hConstrLMI :
      ∀ i : Fin 8, offlineConstraintLMI erratum3Plant erratum3Sol.Pinv erratum3Sol.Y i ≤ 0 := by
    have hP_pos : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
    have hPoly :
        ∀ y ∈ baseEllipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (y, (-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) ∈ erratum3Plant.constraintPolytope := by
      intro y hy
      rw [mem_baseEllipsoid_iff, one_mulVec, dotProduct, Fin.sum_univ_two] at hy
      have hy0_abs : |y 0| ≤ 1 := by
        have hsq : |y 0| ^ 2 ≤ 1 ^ 2 := by
          rw [sq_abs, sq]; nlinarith [mul_self_nonneg (y 1)]
        simpa using sq_le_sq.mp hsq
      have hy1_abs : |y 1| ≤ 1 := by
        have hsq : |y 1| ^ 2 ≤ 1 ^ 2 := by
          rw [sq_abs, sq]; nlinarith [mul_self_nonneg (y 0)]
        simpa using sq_le_sq.mp hsq
      rw [erratum3Plant.mem_constraintPolytope_iff]
      intro i
      fin_cases i <;>
      · simp only [erratum3Plant, erratum3Fmat, erratum3Gmat, neg_mulVec, one_mulVec, mulVec,
          dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Pi.add_apply, Pi.neg_apply]
        norm_num
        linarith [abs_le.mp hy0_abs, abs_le.mp hy1_abs]
    have hiff := (offlineConstraintLMI_iff erratum3Plant hP_pos (-1)).mp hPoly
    simpa [erratum3Sol, inv_one] using hiff
  exact ⟨PosDef.one, fun _ ↦ zero_lt_one, by norm_num [erratum3Sol], by norm_num [erratum3Sol],
    hInvLMI, by norm_num [erratum3Sol], hConstrLMI⟩

private lemma erratum3_pcDesign :
    pcDesignLMI erratum3Plant erratum3Sol.K ((4 : ℝ) • 1) (fun _ : Fin 1 ↦ (2 : ℝ)) ≤ 0 := by
  let PC : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  have hPC_pos : PC.PosDef := PosDef.one.smul (by norm_num)
  have hPC_symm : PC.IsSymm := isSymm_one.smul (4 : ℝ)
  have hAcl : erratum3Plant.A + erratum3Plant.B * erratum3Sol.K = 0 := by
    rw [erratum3Sol_k_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [erratum3Plant]
  have hT₄ : blockScale (fun _ : Fin 1 ↦ Fin 2) (fun _ : Fin 1 ↦ (2 : ℝ)) = (2 : ℝ) • 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;> simp
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [pcDesignLMI_def]
    dsimp only
    have hM₁₁_symm :
        ((erratum3Plant.A + erratum3Plant.B * erratum3Sol.K)ᵀ * PC *
            (erratum3Plant.A + erratum3Plant.B * erratum3Sol.K) - PC +
            erratum3Plant.Qx + erratum3Sol.Kᵀ * erratum3Plant.Qu * erratum3Sol.K +
            (erratum3Plant.Cq + erratum3Plant.Du * erratum3Sol.K)ᵀ *
              blockScale (fun _ : Fin 1 ↦ Fin 2) (fun _ : Fin 1 ↦ (2 : ℝ)) *
              (erratum3Plant.Cq + erratum3Plant.Du * erratum3Sol.K)).IsSymm := by
      rw [hAcl, erratum3Sol_k_eq, hT₄]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PC, erratum3Plant, Matrix.mul_apply, Fintype.sum_sigma]
    have hM₂₂_symm :
        (-blockScale (fun _ : Fin 1 ↦ Fin 2) (fun _ : Fin 1 ↦ (2 : ℝ)) * erratum3Plant.PΔ +
            erratum3Plant.Bpᵀ * PC * erratum3Plant.Bp).IsSymm := by
      rw [hT₄]
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
        simp [PC, erratum3Plant, Matrix.mul_apply]
    exact isSymm_fromBlocks_symm hM₁₁_symm hM₂₂_symm
  · let u₁ : Fin 2 → ℝ := fun i ↦ v (Sum.inl i)
    let u₂ : (Σ _ : Fin 1, Fin 2) → ℝ := fun i ↦ v (Sum.inr i)
    have hv_eq : v = Sum.elim u₁ u₂ := by ext (i | i) <;> rfl
    rw [hv_eq, dotProduct_pcDesignLMI_mulVec erratum3Plant erratum3Sol.K hPC_symm]
    rw [hAcl, erratum3Sol_k_eq, hT₄]
    simp only [erratum3Plant, PC, zero_mulVec, zero_add, Matrix.zero_mul, Matrix.mul_one,
      dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.one_apply, Matrix.add_apply, Matrix.zero_apply, ite_mul, one_mul,
      zero_mul]
    norm_num
    nlinarith [sq_nonneg (u₁ 0), sq_nonneg (u₁ 1), sq_nonneg (u₂ ⟨0, 0⟩), sq_nonneg (u₂ ⟨0, 1⟩)]

private lemma erratum3_tightening_all (i : Fin 8) :
    stateInputTightening erratum3Plant erratum3Sol.P erratum3Sol.K i = 1 / 2 := by
  have hsqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [stateInputTightening_def, erratum3Sol_p_eq, erratum3Sol_k_eq]
  fin_cases i <;>
  · simp only [erratum3Plant, erratum3Fmat, erratum3Gmat, Matrix.mul_neg, Matrix.mul_one, inv_one,
      one_mulVec, Matrix.add_apply, Matrix.neg_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply]
    norm_num [hsqrt_quarter]

private lemma erratum3_bd_not_mem :
    (fun _ : Fin 2 ↦ (2 : ℝ)) ∉
      feasibleInitialSet erratum3Plant erratum3Sol.P 1 erratum3Sol.K ((4 : ℝ) • 1) 1 := by
  have hL : erratum3Sol.P = (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 := by
    simp [erratum3Sol_p_eq]
  rintro ⟨R, hR⟩
  have hα0_pos : 0 < R.α 0 := hR.2.2.2.1 0
  have hmem0 : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ tubeEllipsoid erratum3Sol.P (R.z 0) (R.α 0) :=
    hR.mem_initial_tube hL
  rw [erratum3Sol_p_eq, mem_tubeEllipsoid_iff, one_mulVec, dotProduct, Fin.sum_univ_two] at hmem0
  have ht0 := hR.2.2.2.2.2.2.1 0 0
  have ht2 := hR.2.2.2.2.2.2.1 0 2
  rw [Fin.castSucc_zero, erratum3_tightening_all 0] at ht0
  rw [Fin.castSucc_zero, erratum3_tightening_all 2] at ht2
  simp only [erratum3Plant, erratum3Fmat, erratum3Gmat, mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Pi.add_apply] at ht0 ht2
  norm_num at ht0 ht2
  have hd0 : R.α 0 ≤ 2 - R.z 0 0 := by linarith
  have hd1 : R.α 0 ≤ 2 - R.z 0 1 := by linarith
  have hpos_sq : 0 < (R.α 0) ^ 2 := sq_pos_of_pos hα0_pos
  change (2 - R.z 0 0) * (2 - R.z 0 0) + (2 - R.z 0 1) * (2 - R.z 0 1) ≤ (R.α 0) ^ 2 at hmem0
  nlinarith

private lemma erratum3_approx_mem {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1) :
    (fun _ : Fin 2 ↦ 2 - r) ∈
      feasibleInitialSet erratum3Plant erratum3Sol.P 1 erratum3Sol.K ((4 : ℝ) • 1) 1 := by
  have hP : erratum3Sol.P.PosDef := erratum3_isOfflineFeasible.p_posDef
  have hL : erratum3Sol.P = (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 := by
    simp [erratum3Sol_p_eq]
  have hPC_pos : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    PosDef.one.smul (by norm_num)
  have hAcl : erratum3Plant.A + erratum3Plant.B * erratum3Sol.K = 0 := by
    rw [erratum3Sol_k_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [erratum3Plant]
  obtain ⟨τ₁T, hτ₁T_pos, hTermCons⟩ :=
    (subset_baseEllipsoid_iff_termConsLMI hP 0 zero_lt_one).mp
      (by simp only [tubeEllipsoid_zero_one, Subset.rfl])
  obtain ⟨γT, τ₂T, hγT_pos, hτ₂T_pos, hTermCost⟩ :=
    exists_termCostLMI_of_posDef hP hPC_pos 0 zero_lt_one
  let xr : Fin 2 → ℝ := fun _ ↦ 2 - r
  obtain ⟨γ_0, τ₄_0, hγ_0, hτ₄_0, hStage0⟩ :=
    exists_stageCostLMI_of_posDef erratum3Plant hP erratum3Sol.K xr hr_pos
  have hInc0 :
      inclusionLMI erratum3Plant erratum3Sol.P erratum3Sol.K xr 0 (erratum3Sol.K *ᵥ xr)
        r 1 (1 / 4) (fun _ ↦ 1) (1 / 4) ≤ 0 := by
    rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [inclusionLMI_def, erratum3Sol_p_eq]
      dsimp only
      refine isSymm_fromBlocks_symm
        (isSymm_fromBlocks_diag
          (isSymm_fromBlocks_diag (by simp [IsSymm])
            (by rw [erratum3_blockScale_one]; simp [IsSymm, erratum3Plant]))
          (isSymm_fromBlocks_diag (by simp [IsSymm, erratum3Plant]) (by ext ⟨⟩ ⟨⟩; rfl)))
        (isSymm_fromBlocks_diag (by simp [IsSymm]) (by rw [erratum3_blockScale_one]; simp [IsSymm]))
    · let u₁ : Fin 2 → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inl i)))
      let u₂ : (Σ _ : Fin 1, Fin 2) → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inr i)))
      let u₃ : Fin 2 → ℝ := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
      let u₄ : ℝ := w (Sum.inl (Sum.inr (Sum.inr ())))
      let u₅ : Fin 2 → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
      let u₆ : (Σ _ : Fin 1, Fin 2) → ℝ := fun i ↦ w (Sum.inr (Sum.inr i))
      have hw_eq : w = inclusionVec u₁ u₂ u₃ u₄ u₅ u₆ := by
        ext (((i | i) | (i | ⟨⟩)) | (i | i)) <;> rfl
      rw [hw_eq, dotProduct_inclusionLMI_mulVec, hAcl, erratum3Sol_p_eq]
      have hd_zero :
          erratum3Plant.A *ᵥ xr + erratum3Plant.B *ᵥ (erratum3Sol.K *ᵥ xr) - 0 = 0 := by
        rw [sub_zero, mulVec_mulVec, ← add_mulVec, hAcl, zero_mulVec]
      rw [hd_zero, erratum3_blockScale_one, erratum3Sol_k_eq]
      simp only [erratum3Plant, xr, add_zero, zero_mulVec, smul_zero, zero_add, inv_one, one_mulVec,
        dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.one_apply, ite_mul,
        one_mul, zero_mul]
      norm_num
      have hr_sq : r ^ 2 ≤ 1 := by nlinarith
      have hq0 : r ^ 2 * (u₁ 0 * u₁ 0) ≤ u₁ 0 * u₁ 0 :=
        mul_le_of_le_one_left (mul_self_nonneg _) hr_sq
      have hq1 : r ^ 2 * (u₁ 1 * u₁ 1) ≤ u₁ 1 * u₁ 1 :=
        mul_le_of_le_one_left (mul_self_nonneg _) hr_sq
      have hc_sq : (2 - r) ^ 2 ≤ 4 := by nlinarith
      have hc4 : (2 - r) ^ 2 * u₄ ^ 2 ≤ 4 * u₄ ^ 2 :=
        mul_le_mul_of_nonneg_right hc_sq (sq_nonneg u₄)
      have hsos :
          0 ≤ (1 / 2 : ℝ) * (u₅ 0 - u₂ ⟨0, 0⟩ / 4) ^ 2 +
            (1 / 2 : ℝ) * (u₅ 1 - u₂ ⟨0, 1⟩ / 4) ^ 2 +
            (31 / 32 : ℝ) * (u₂ ⟨0, 0⟩ ^ 2 + u₂ ⟨0, 1⟩ ^ 2) +
            (1 / 2 : ℝ) * (u₅ 0 - u₃ 0 / 4) ^ 2 +
            (1 / 2 : ℝ) * (u₅ 1 - u₃ 1 / 4) ^ 2 +
            (7 / 32 : ℝ) * (u₃ 0 ^ 2 + u₃ 1 ^ 2) +
            (1 / 4 : ℝ) * (r * u₁ 0 - u₆ ⟨0, 0⟩ / 2) ^ 2 +
            (1 / 4 : ℝ) * (r * u₁ 1 - u₆ ⟨0, 1⟩ / 2) ^ 2 +
            (1 / 16 : ℝ) * ((2 - r) * u₄ - 2 * u₆ ⟨0, 0⟩) ^ 2 +
            (1 / 16 : ℝ) * ((2 - r) * u₄ - 2 * u₆ ⟨0, 1⟩) ^ 2 +
            (11 / 16 : ℝ) * (u₆ ⟨0, 0⟩ ^ 2 + u₆ ⟨0, 1⟩ ^ 2) := by positivity
      have hid :
          -(1 / 4 * (r ^ 2 * (u₁ 0 * u₁ 0) + r ^ 2 * (u₁ 1 * u₁ 1))) -
            (u₂ ⟨0, 0⟩ * u₂ ⟨0, 0⟩ + u₂ ⟨0, 1⟩ * u₂ ⟨0, 1⟩) -
            1 / 4 * (u₃ 0 * u₃ 0 + u₃ 1 * u₃ 1) +
            -(1 / 8 * ((2 - r) ^ 2 * u₄ ^ 2)) -
            (u₅ 0 * u₅ 0 + u₅ 1 * u₅ 1) -
            (u₆ ⟨0, 0⟩ * u₆ ⟨0, 0⟩ + u₆ ⟨0, 1⟩ * u₆ ⟨0, 1⟩) +
            2 * (u₅ 0 * (1 / 8 * u₂ ⟨0, 0⟩ + 1 / 8 * u₃ 0) +
              u₅ 1 * (1 / 8 * u₂ ⟨0, 1⟩ + 1 / 8 * u₃ 1)) +
            2 * (u₆ ⟨0, 0⟩ * (r * (1 / 8 * u₁ 0) + u₄ * (1 / 8 * (2 - r))) +
              u₆ ⟨0, 1⟩ * (r * (1 / 8 * u₁ 1) + u₄ * (1 / 8 * (2 - r)))) =
          -((1 / 2 : ℝ) * (u₅ 0 - u₂ ⟨0, 0⟩ / 4) ^ 2 +
            (1 / 2 : ℝ) * (u₅ 1 - u₂ ⟨0, 1⟩ / 4) ^ 2 +
            (31 / 32 : ℝ) * (u₂ ⟨0, 0⟩ ^ 2 + u₂ ⟨0, 1⟩ ^ 2) +
            (1 / 2 : ℝ) * (u₅ 0 - u₃ 0 / 4) ^ 2 +
            (1 / 2 : ℝ) * (u₅ 1 - u₃ 1 / 4) ^ 2 +
            (7 / 32 : ℝ) * (u₃ 0 ^ 2 + u₃ 1 ^ 2) +
            (1 / 4 : ℝ) * (r * u₁ 0 - u₆ ⟨0, 0⟩ / 2) ^ 2 +
            (1 / 4 : ℝ) * (r * u₁ 1 - u₆ ⟨0, 1⟩ / 2) ^ 2 +
            (1 / 16 : ℝ) * ((2 - r) * u₄ - 2 * u₆ ⟨0, 0⟩) ^ 2 +
            (1 / 16 : ℝ) * ((2 - r) * u₄ - 2 * u₆ ⟨0, 1⟩) ^ 2 +
            (11 / 16 : ℝ) * (u₆ ⟨0, 0⟩ ^ 2 + u₆ ⟨0, 1⟩ ^ 2)) := by ring
      linarith
  let R : OnlineSolution (Fin 2) (Fin 2) 1 1 :=
    { z := fun l ↦ if l.val = 0 then xr else 0
      α := fun l ↦ if l.val = 0 then r else 1
      v := fun _ ↦ erratum3Sol.K *ᵥ xr
      τ₁ := fun _ ↦ 1 / 4
      τ₂ := fun _ _ ↦ 1
      τ₃ := fun _ ↦ 1 / 4
      τ₄ := fun _ ↦ τ₄_0
      γ := fun _ ↦ γ_0
      τ₁T := τ₁T
      τ₂T := τ₂T
      γT := γT }
  refine ⟨R, ?_⟩
  rw [isOnlineFeasible_def]
  refine ⟨hτ₁T_pos, hτ₂T_pos, hγT_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; fin_cases l
    · exact hr_pos
    · exact zero_lt_one
  · intro l; fin_cases l
    exact ⟨by norm_num, fun _ ↦ zero_lt_one, by norm_num, hτ₄_0, hγ_0⟩
  · change initCondConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) xr xr r
    rw [initCondConstraint_iff_mem_tubeEllipsoid hL xr xr hr_pos.le, mem_tubeEllipsoid_iff]
    simp [sq_nonneg r]
  · intro l i; fin_cases l
    change (erratum3Plant.F *ᵥ xr + erratum3Plant.G *ᵥ (erratum3Sol.K *ᵥ xr)) i +
      r * stateInputTightening erratum3Plant erratum3Sol.P erratum3Sol.K i ≤ 1
    rw [erratum3_tightening_all i]
    have hv_cs : erratum3Sol.K *ᵥ xr = fun _ ↦ -(2 - r) := by
      rw [erratum3Sol_k_eq, neg_mulVec, one_mulVec]
      rfl
    rw [hv_cs]
    fin_cases i <;>
    · simp only [erratum3Plant, erratum3Fmat, erratum3Gmat, xr, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Pi.add_apply]
      norm_num
      linarith
  · exact hTermCons
  · exact hTermCost
  · intro l; fin_cases l
    exact hInc0
  · intro l; fin_cases l
    exact hStage0

/-- **Erratum 3 (`Th:RecFeasStab`, non-closedness / non-compactness of `\mathbb{X}_N`)**:
There exists a non-degenerate 2-state LFT plant (`A, B, Bp, Bw, Cq, F, G ≠ 0`) with compact
polytopic constraint set `C` (`0 ∈ interior C`), a feasible offline design `sol`, Cholesky factor
`L` (`sol.P = Lᵀ * L`), and `PC ≻ 0` satisfying `pcDesignLMI ≤ 0` such that for `N = 1`,
`feasibleInitialSet plant sol.P L sol.K PC 1` is **not** closed (and therefore **not** compact):
the polytopic corner `x_bd = (2, 2)` lies in `closure feasibleInitialSet` (approached by
`x_r = (2 - r, 2 - r)` for `r ∈ (0, 1]`), yet `(2, 2) ∉ feasibleInitialSet` because any feasible
ball `B(z₀, α₀)` (`α₀ > 0`) inside `[-2, 2]²` satisfies `z₀ i ≤ 2 - α₀` for `i = 0, 1`, whence
`‖(2, 2) - z₀‖₂ ≥ √2 α₀ > α₀`. -/
theorem erratum3_feasibleInitialSet_not_isCompact :
    ∃ (plant : LFTPlant (Fin 2) (Fin 2) (Fin 2) (Fin 8) 1 (fun _ ↦ Fin 2))
      (sol : OfflineSolution (Fin 2) (Fin 2) 1)
      (L PC : Matrix (Fin 2) (Fin 2) ℝ) (τ₄O : Fin 1 → ℝ),
      plant.A ≠ 0 ∧ plant.B ≠ 0 ∧ plant.Bp ≠ 0 ∧ plant.Bw ≠ 0 ∧
      plant.Cq ≠ 0 ∧ plant.F ≠ 0 ∧ plant.G ≠ 0 ∧
      IsCompact plant.constraintPolytope ∧
      ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈ interior plant.constraintPolytope ∧
      IsOfflineFeasible plant sol ∧
      sol.P = Lᵀ * L ∧
      PC.PosDef ∧ (∀ j, 0 < τ₄O j) ∧ pcDesignLMI plant sol.K PC τ₄O ≤ 0 ∧
      ¬ IsClosed (feasibleInitialSet plant sol.P L sol.K PC 1) ∧
      ¬ IsCompact (feasibleInitialSet plant sol.P L sol.K PC 1) := by
  let x_bd : Fin 2 → ℝ := fun _ ↦ 2
  have hx_bd_closure :
      x_bd ∈
        closure
          (feasibleInitialSet erratum3Plant erratum3Sol.P 1 erratum3Sol.K ((4 : ℝ) • 1) 1) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ := min (ε / 2) 1
    have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
    have hr_le : r ≤ 1 := min_le_right _ _
    refine ⟨fun _ ↦ 2 - r, erratum3_approx_mem hr_pos hr_le, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    simp only [x_bd, Real.dist_eq]
    have hdiff : |2 - (2 - r)| = r := by
      have h : 2 - (2 - r) = r := by ring
      rw [h, abs_of_pos hr_pos]
    rw [hdiff]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hNotClosed :
      ¬ IsClosed
          (feasibleInitialSet erratum3Plant erratum3Sol.P 1 erratum3Sol.K ((4 : ℝ) • 1) 1) := by
    intro hClosed
    exact erratum3_bd_not_mem (hClosed.closure_eq ▸ hx_bd_closure)
  have hNotCompact :
      ¬ IsCompact
          (feasibleInitialSet erratum3Plant erratum3Sol.P 1 erratum3Sol.K ((4 : ℝ) • 1) 1) := by
    intro hComp
    exact hNotClosed hComp.isClosed
  exact ⟨erratum3Plant, erratum3Sol, 1, (4 : ℝ) • 1, fun _ ↦ 2,
    erratum3_matrices_ne_zero.1, erratum3_matrices_ne_zero.2.1, erratum3_matrices_ne_zero.2.2.1,
    erratum3_matrices_ne_zero.2.2.2.1, erratum3_matrices_ne_zero.2.2.2.2.1,
    erratum3_matrices_ne_zero.2.2.2.2.2.1, erratum3_matrices_ne_zero.2.2.2.2.2.2,
    erratum3_compact_and_interior.1, erratum3_compact_and_interior.2,
    erratum3_isOfflineFeasible, by simp [erratum3Sol_p_eq],
    PosDef.one.smul (by norm_num), fun _ ↦ by norm_num, erratum3_pcDesign,
    hNotClosed, hNotCompact⟩

end Theorem1AndErratum3

/-! ### Section 4.2 and Appendix A.4: Proposition 6 (`Prop:Stability`) -/

section Proposition6Stability

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Control policy of Proposition 6 (`\label{Prop:Stability}`, lines 828--830 and
`\eqref{eq:InputParameterization}`):
- for `k ≤ t₁`, receding-horizon ETMPC control `etmpcControl K solver x_k`;
- for `t₁ < k < t₁ + N`, frozen open-loop tube control
  `K (x_k - z^*_{k - t₁ | t₁}) + v^*_{k - t₁ | t₁}`;
- for `k ≥ t₁ + N`, terminal feedback `K x_k`. -/
def switchingControl [Fintype nx] {N : ℕ}
    (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N)
    (t₁ : ℕ) (R_star : OnlineSolution nx nu δ N)
    (k : ℕ) (xk : nx → ℝ) : nu → ℝ :=
  if k ≤ t₁ then
    if k < t₁ then
      etmpcControl K solver xk
    else
      R_star.appliedInput K xk
  else if hlt : k - t₁ < N then
    tubeControlLaw K (R_star.z ⟨k - t₁, Nat.lt_succ_of_lt hlt⟩) (R_star.v ⟨k - t₁, hlt⟩) xk
  else
    K *ᵥ xk

/-- Closed-loop state trajectory under `Papers.«arxiv-2204.02134».switchingControl`, defined via
canonical `Dynamics.stateRollout`, using the online plan `solver x_{t₁}` computed at step `t₁`. -/
def switchingRollout [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] {N : ℕ}
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N)
    (t₁ : ℕ) (x₀ : nx → ℝ)
    (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ) : ℕ → nx → ℝ :=
  let xt₁ := etmpcRollout plant K solver x₀ Δ w t₁
  let R_star := solver xt₁
  Dynamics.stateRollout
    (fun k x dw ↦ plant.closedLoopStep dw.1 x (switchingControl K solver t₁ R_star k x) dw.2)
    x₀
    (fun k ↦ (Δ k, w k))

/-- Initial state of `Papers.«arxiv-2204.02134».switchingRollout`. -/
@[simp, grind =]
lemma switchingRollout_zero [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] {N : ℕ}
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N)
    (t₁ : ℕ) (x₀ : nx → ℝ)
    (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ) :
    switchingRollout plant K solver t₁ x₀ Δ w 0 = x₀ :=
  rfl

/-- One-step transition of `Papers.«arxiv-2204.02134».switchingRollout`. -/
@[simp, grind =]
lemma switchingRollout_succ [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] {N : ℕ}
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N)
    (t₁ : ℕ) (x₀ : nx → ℝ)
    (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ) (k : ℕ) :
    switchingRollout plant K solver t₁ x₀ Δ w (k + 1) =
      let xt₁ := etmpcRollout plant K solver x₀ Δ w t₁
      let xk := switchingRollout plant K solver t₁ x₀ Δ w k
      plant.closedLoopStep (Δ k) xk
        (switchingControl K solver t₁ (solver xt₁) k xk) (w k) :=
  rfl

/-- Up to step `t₁`, `switchingRollout` coincides identically with receding-horizon
`etmpcRollout`. -/
theorem switchingRollout_eq_etmpcRollout_of_le
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] {N : ℕ}
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N)
    (t₁ : ℕ) (x₀ : nx → ℝ)
    (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ)
    {k : ℕ} (hk : k ≤ t₁) :
    switchingRollout plant K solver t₁ x₀ Δ w k = etmpcRollout plant K solver x₀ Δ w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < t₁ := Nat.lt_of_succ_le hk
    have hk_le : k ≤ t₁ := hk_lt.le
    rw [switchingRollout_succ, etmpcRollout_succ, ih hk_le]
    simp [switchingControl, hk_le, hk_lt]

/-- **Proposition 6 (`\label{Prop:Stability}` and Appendix `\ref{Ap:StabProof}`)**:
Let `sol` be an offline-feasible design (`\eqref{eq:OfflineOpt}`), `sol.P = Lᵀ * L`, `PC ≻ 0`,
`solver` be any sound online ETMPC solver, `x₀ ∈ feasibleInitialSet`, and `t₁ : ℕ` (including
`t₁ > 0` as in Proposition 6). Let `x` be `switchingRollout plant sol.K solver t₁ x₀ Δ w`. Then:
1. For all `k : ℕ`, state-input polytopic constraints hold along the switched trajectory;
2. For all `l : Fin (N + 1)`, `x (t₁ + l) ∈ tubeEllipsoid sol.P (R_star.z l) (R_star.α l)` where
   `R_star = solver (x t₁)`;
3. **Finite-time convergence to and invariance in `\mathcal{X}_T`**: for all `k ≥ t₁ + N`,
   `x k ∈ baseEllipsoid sol.P`;
4. **Exponential convergence to the origin under vanishing disturbance**: if `w k = 0` for all
   `k ≥ t₂`, then setting `t₃ = max (t₁ + N) t₂` and `λ_c = √sol.τ₁O ∈ (0, 1)`, for all `k ≥ t₃`:
   `√(x k ⬝ᵥ sol.P *ᵥ x k) ≤ λ_c ^ (k - t₃) * √(x t₃ ⬝ᵥ sol.P *ᵥ x t₃)`, and
   `Tendsto x atTop (𝓝 0)` exponentially in norm. -/
theorem proposition_6_stability
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    {sol : OfflineSolution nx nu δ} (hOff : IsOfflineFeasible plant sol)
    {L : Matrix nx nx ℝ} (hL : sol.P = Lᵀ * L)
    {PC : Matrix nx nx ℝ} (hPC : PC.PosDef) {N : ℕ}
    {solver : (nx → ℝ) → OnlineSolution nx nu δ N}
    (hSolver : IsSoundOnlineSolver plant sol.P L sol.K PC N solver)
    {x₀ : nx → ℝ} (hx₀ : x₀ ∈ feasibleInitialSet plant sol.P L sol.K PC N)
    (t₁ : ℕ)
    {Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hΔ : ∀ k, Δ k ∈ plant.deltaSet)
    {w : ℕ → nw → ℝ} (hw : ∀ k, w k ∈ plant.disturbanceSet) :
    let x := switchingRollout plant sol.K solver t₁ x₀ Δ w
    let xt₁ := etmpcRollout plant sol.K solver x₀ Δ w t₁
    let R_star := solver xt₁
    let lamC := √sol.τ₁O
    (0 < lamC ∧ lamC < 1) ∧
    (∀ l : Fin (N + 1), x (t₁ + l.val) ∈ tubeEllipsoid sol.P (R_star.z l) (R_star.α l)) ∧
    (∀ k ≥ t₁ + N, x k ∈ baseEllipsoid sol.P) ∧
    (∀ k : ℕ,
      (x k, switchingControl sol.K solver t₁ R_star k (x k)) ∈ plant.constraintPolytope) ∧
    (∀ t₂ : ℕ, (∀ k ≥ t₂, w k = 0) →
      let t₃ := max (t₁ + N) t₂
      (∀ k ≥ t₃,
        √(x k ⬝ᵥ sol.P *ᵥ x k) ≤ lamC ^ (k - t₃) * √(x t₃ ⬝ᵥ sol.P *ᵥ x t₃)) ∧
      (∃ C > 0, ∀ k ≥ t₃, ‖x k‖ ≤ C * lamC ^ (k - t₃)) ∧
      Tendsto x atTop (𝓝 0)) := by
  intro x xt₁ R_star lamC
  have hP : sol.P.PosDef := hOff.p_posDef
  have hlamC_pos : 0 < lamC := Real.sqrt_pos.mpr hOff.2.2.1
  have hlamC_lt_one : lamC < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt hOff.2.2.1.le hOff.tau1O_lt_one
  have hxt₁_mem : xt₁ ∈ feasibleInitialSet plant sol.P L sol.K PC N :=
    etmpcRollout_mem_feasibleInitialSet plant hOff hL hPC hSolver hx₀ hΔ hw t₁
  have hFeas_t₁ : IsOnlineFeasible plant sol.P L sol.K PC N xt₁ R_star :=
    hSolver xt₁ hxt₁_mem
  have hx_eq_xt₁ : x t₁ = xt₁ :=
    switchingRollout_eq_etmpcRollout_of_le plant sol.K solver t₁ x₀ Δ w le_rfl
  -- Part 1: Tube membership along prediction horizon l = 0, ..., N
  have hTube_slice :
      ∀ (j : ℕ) (hj : j ≤ N),
        x (t₁ + j) ∈ tubeEllipsoid sol.P (R_star.z ⟨j, Nat.lt_succ_of_le hj⟩)
          (R_star.α ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j hj
    induction j with
    | zero =>
      simp only [add_zero]
      rw [hx_eq_xt₁]
      exact hFeas_t₁.mem_initial_tube hL
    | succ j ih =>
      have hj_lt : j < N := Nat.lt_of_succ_le hj
      have hj_le : j ≤ N := hj_lt.le
      have hprev := ih hj_le
      have hstep :
          x (t₁ + (j + 1)) =
            plant.closedLoopStep (Δ (t₁ + j)) (x (t₁ + j))
              (switchingControl sol.K solver t₁ R_star (t₁ + j) (x (t₁ + j))) (w (t₁ + j)) := by
        rw [← Nat.add_assoc]
        exact switchingRollout_succ plant sol.K solver t₁ x₀ Δ w (t₁ + j)
      have hctrl :
          switchingControl sol.K solver t₁ R_star (t₁ + j) (x (t₁ + j)) =
            tubeControlLaw sol.K (R_star.z ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
              (R_star.v ⟨j, hj_lt⟩) (x (t₁ + j)) := by
        by_cases hj0 : j = 0
        · subst hj0
          simp only [add_zero, switchingControl, le_refl, ↓reduceIte, lt_irrefl,
            onlineSolution_appliedInput_def, hj_lt, ↓reduceDIte]
          rfl
        · have hnle : ¬(t₁ + j ≤ t₁) := by omega
          have hsub : (t₁ + j) - t₁ = j := Nat.add_sub_cancel_left t₁ j
          simp only [switchingControl, hnle, ↓reduceIte, hsub, hj_lt, ↓reduceDIte]
      rw [hstep, hctrl]
      exact hFeas_t₁.step_tube_inclusion hP ⟨j, hj_lt⟩ hprev (hΔ (t₁ + j)) (hw (t₁ + j))
  have hTube :
      ∀ l : Fin (N + 1), x (t₁ + l.val) ∈ tubeEllipsoid sol.P (R_star.z l) (R_star.α l) :=
    fun l ↦ hTube_slice l.val (Nat.le_of_lt_succ l.isLt)
  -- Part 2: Terminal set membership for all k ≥ t₁ + N
  have hTerm_all : ∀ k ≥ t₁ + N, x k ∈ baseEllipsoid sol.P := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero =>
      simp only [add_zero]
      exact hFeas_t₁.terminal_tube_subset hP (hTube (Fin.last N))
    | succ m ih =>
      have hstep :
          x (t₁ + N + (m + 1)) =
            plant.closedLoopStep (Δ (t₁ + N + m)) (x (t₁ + N + m))
              (switchingControl sol.K solver t₁ R_star (t₁ + N + m) (x (t₁ + N + m)))
              (w (t₁ + N + m)) := by
        rw [← Nat.add_assoc]
        exact switchingRollout_succ plant sol.K solver t₁ x₀ Δ w (t₁ + N + m)
      have hctrl :
          switchingControl sol.K solver t₁ R_star (t₁ + N + m) (x (t₁ + N + m)) =
            sol.K *ᵥ x (t₁ + N + m) := by
        by_cases hNm : N + m = 0
        · have hN0 : N = 0 := by omega
          have hm0 : m = 0 := by omega
          subst hN0; subst hm0
          simp [switchingControl, onlineSolution_appliedInput_def]
        · have hnle : ¬(t₁ + N + m ≤ t₁) := by omega
          have hnlt : ¬(t₁ + N + m - t₁ < N) := by omega
          simp [switchingControl, hnle, hnlt]
      rw [hstep, hctrl]
      exact hOff.terminalInvariant _ (ih (Nat.le_add_right _ _)) _ (hΔ _) _ (hw _)
  -- Part 3: Polytopic constraint satisfaction for all k : ℕ
  have hPoly_all :
      ∀ k : ℕ,
        (x k, switchingControl sol.K solver t₁ R_star k (x k)) ∈ plant.constraintPolytope := by
    intro k
    by_cases hk_le : k ≤ t₁
    · by_cases hk_lt : k < t₁
      · have hxk_eq : x k = etmpcRollout plant sol.K solver x₀ Δ w k :=
          switchingRollout_eq_etmpcRollout_of_le plant sol.K solver t₁ x₀ Δ w hk_le
        have hmem_k := etmpcRollout_mem_feasibleInitialSet plant hOff hL hPC hSolver hx₀ hΔ hw k
        have hfeas_k := hSolver _ hmem_k
        simp only [switchingControl, hk_le, ↓reduceIte, hk_lt, hxk_eq, etmpcControl_def]
        exact hfeas_k.applied_mem_constraintPolytope hP hL hOff.terminal_constraints
      · have hk_eq : k = t₁ := by omega
        subst hk_eq
        simp only [switchingControl, le_refl, ↓reduceIte, lt_irrefl, hx_eq_xt₁]
        exact hFeas_t₁.applied_mem_constraintPolytope hP hL hOff.terminal_constraints
    · by_cases hlt : k - t₁ < N
      · set l : Fin (N + 1) := ⟨k - t₁, Nat.lt_succ_of_lt hlt⟩
        have hdecomp : k = t₁ + l.val := by dsimp only [l]; omega
        have hmem_slice : x k ∈ tubeEllipsoid sol.P (R_star.z l) (R_star.α l) := by
          rw [hdecomp]
          exact hTube l
        simp only [switchingControl, hk_le, ↓reduceIte, hlt, ↓reduceDIte]
        exact hFeas_t₁.step_mem_constraintPolytope hP ⟨k - t₁, hlt⟩ hmem_slice
      · have hk_ge : k ≥ t₁ + N := by omega
        simp only [switchingControl, hk_le, ↓reduceIte, hlt, ↓reduceDIte]
        exact hOff.terminal_constraints (x k) (hTerm_all k hk_ge)
  -- Part 4: Exponential convergence to 0 when w_k = 0 for k ≥ t₂
  refine ⟨⟨hlamC_pos, hlamC_lt_one⟩, hTube, hTerm_all, hPoly_all, ?_⟩
  intro t₂ hw_zero t₃
  have hContract := hOff.contractive_lft
  have hStep_contract :
      ∀ k ≥ t₃, √(x (k + 1) ⬝ᵥ sol.P *ᵥ x (k + 1)) ≤ lamC * √(x k ⬝ᵥ sol.P *ᵥ x k) := by
    intro k hk
    have hk_t1N : k ≥ t₁ + N := le_trans (le_max_left _ _) hk
    have hk_t2 : k ≥ t₂ := le_trans (le_max_right _ _) hk
    have hwk0 : w k = 0 := hw_zero k hk_t2
    have hstep :
        x (k + 1) =
          plant.closedLoopStep (Δ k) (x k)
            (switchingControl sol.K solver t₁ R_star k (x k)) (w k) :=
      switchingRollout_succ plant sol.K solver t₁ x₀ Δ w k
    have hctrl : switchingControl sol.K solver t₁ R_star k (x k) = sol.K *ᵥ x k := by
      by_cases hle : k ≤ t₁
      · have hN0 : N = 0 := by omega
        have hk_eq : k = t₁ := by omega
        subst hN0; subst hk_eq
        simp [switchingControl, onlineSolution_appliedInput_def]
      · have hnlt : ¬(k - t₁ < N) := by omega
        simp [switchingControl, hle, hnlt]
    rw [hstep, hctrl, hwk0]
    have hcl_eq :
        plant.closedLoopStep (Δ k) (x k) (sol.K *ᵥ x k) 0 =
          (plant.A + plant.B * sol.K) *ᵥ x k +
            plant.Bp *ᵥ (Δ k *ᵥ ((plant.Cq + plant.Du * sol.K) *ᵥ x k)) := by
      rw [LFTPlant.closedLoopStep_def, LFTPlant.nextState_def, LFTPlant.perturbationOutput_def]
      simp only [mulVec_zero, add_zero, add_mulVec, mulVec_mulVec]
    rw [hcl_eq]
    exact hContract (x k) (Δ k) (hΔ k)
  have hPow_contract :
      ∀ k ≥ t₃, √(x k ⬝ᵥ sol.P *ᵥ x k) ≤ lamC ^ (k - t₃) * √(x t₃ ⬝ᵥ sol.P *ᵥ x t₃) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hStep_contract (t₃ + d) (Nat.le_add_right _ _)
      have h2 := ih (Nat.le_add_right _ _)
      rw [Nat.add_assoc] at h1
      calc
        √(x (t₃ + (d + 1)) ⬝ᵥ sol.P *ᵥ x (t₃ + (d + 1)))
            ≤ lamC * √(x (t₃ + d) ⬝ᵥ sol.P *ᵥ x (t₃ + d)) := h1
        _ ≤ lamC * (lamC ^ d * √(x t₃ ⬝ᵥ sol.P *ᵥ x t₃)) :=
            mul_le_mul_of_nonneg_left h2 hlamC_pos.le
        _ = lamC ^ (d + 1) * √(x t₃ ⬝ᵥ sol.P *ᵥ x t₃) := by rw [pow_succ', mul_assoc]
  -- Norm bound via coercivity of P:
  obtain ⟨m_coerc, hm_pos, hm_ge⟩ := exists_pos_dotProduct_mulVec_ge hP
  have hsqrt_m_pos : 0 < √m_coerc := Real.sqrt_pos.mpr hm_pos
  let C_norm : ℝ := (√(x t₃ ⬝ᵥ sol.P *ᵥ x t₃) + 1) / √m_coerc
  have hC_pos : 0 < C_norm := by positivity
  have hNorm_decay : ∀ k ≥ t₃, ‖x k‖ ≤ C_norm * lamC ^ (k - t₃) := by
    intro k hk
    have hcoerc_k : m_coerc * ‖x k‖ ^ 2 ≤ x k ⬝ᵥ sol.P *ᵥ x k := hm_ge (x k)
    have hnorm_le_sqrt : √m_coerc * ‖x k‖ ≤ √(x k ⬝ᵥ sol.P *ᵥ x k) := by
      have hsq : (√m_coerc * ‖x k‖) ^ 2 ≤ x k ⬝ᵥ sol.P *ᵥ x k := by
        calc
          (√m_coerc * ‖x k‖) ^ 2 = (√m_coerc) ^ 2 * ‖x k‖ ^ 2 := by ring
          _ = m_coerc * ‖x k‖ ^ 2 := by rw [Real.sq_sqrt hm_pos.le]
          _ ≤ x k ⬝ᵥ sol.P *ᵥ x k := hcoerc_k
      have h := Real.le_sqrt_of_sq_le hsq
      exact le_trans (by positivity) h |> fun _ ↦ h
    have hpow := hPow_contract k hk
    have hnum_le :
        √(x k ⬝ᵥ sol.P *ᵥ x k) ≤ (√(x t₃ ⬝ᵥ sol.P *ᵥ x t₃) + 1) * lamC ^ (k - t₃) := by
      have hpow_pos : 0 ≤ lamC ^ (k - t₃) := pow_nonneg hlamC_pos.le _
      nlinarith
    have hdiv : ‖x k‖ ≤ ((√(x t₃ ⬝ᵥ sol.P *ᵥ x t₃) + 1) * lamC ^ (k - t₃)) / √m_coerc :=
      (le_div_iff₀' hsqrt_m_pos).mpr (le_trans hnorm_le_sqrt hnum_le)
    simpa [C_norm, div_mul_eq_mul_div] using hdiv
  -- Tendsto x atTop (𝓝 0):
  have hTendsto : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_pow : Tendsto (fun d : ℕ ↦ C_norm * lamC ^ d) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hlamC_pos.le hlamC_lt_one)
    have hlim_shift : Tendsto (fun k : ℕ ↦ C_norm * lamC ^ (k - t₃)) atTop (𝓝 0) := by
      have h_add : Tendsto (fun d : ℕ ↦ C_norm * lamC ^ ((d + t₃) - t₃)) atTop (𝓝 0) := by
        simpa only [Nat.add_sub_cancel] using hlim_pow
      exact (tendsto_add_atTop_iff_nat t₃).mp h_add
    refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg (x k)) ?_ hlim_shift
    exact eventually_atTop.mpr ⟨t₃, hNorm_decay⟩
  exact ⟨hPow_contract, ⟨C_norm, hC_pos, hNorm_decay⟩, hTendsto⟩

end Proposition6Stability

end Papers.arxiv_2204_02134
