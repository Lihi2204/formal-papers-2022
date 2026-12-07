module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Bold, Marc Goerigk, "A faster exact
   method for solving the robust multi-mode resource-constrained project scheduling problem",
   arXiv:2203.06983, https://arxiv.org/abs/2203.06983. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06983.Problem
public import Mathlib.Data.Finset.Lattice.Fold

import Papers.arxiv_2203_06983.ResourceFlow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact MILP Formulation for the Robust MRCPSP

This module formalizes Section 3 (`\section{A compact formulation}`, compiled equations
`(5)`–`(20)`) of Matthew Bold and Marc Goerigk, *A faster exact method for solving the robust
multi-mode resource-constrained project scheduling problem* (`arXiv:2203.06983`), in Lean with
standard axioms.

The compact mixed-integer linear programming (MILP) formulation encodes:
1. **Constants `bigN` and `flowCapP`**: the worst-case horizon big-M bound `N` and renewable
   resource flow capacity upper bounds `P_{ijk}`.
2. **Decision variables `CompactSolution`** `(S, y, f, x)` and feasibility predicates:
   - `IsCompactFeasibleMinimal`: the core MILP constraints (Eqs. (6)–(9) and (12)–(20) with
     repaired non-renewable sum), omitting the optional two-index and three-index transitivity cuts.
   - `IsCompactFeasibleCore`: `IsCompactFeasibleMinimal` together with the two-index antisymmetry
     cuts `y_{ij} + y_{ji} ≤ 1`.
   - `IsCompactTransitive`: the repaired three-index transitivity cuts
     `y_{ij} ≥ y_{ip} + y_{pj} - 1`.
   - `IsCompactFeasible`: full compact feasibility (`IsCompactFeasibleCore ∧ IsCompactTransitive`).
   - `IsCompactFeasibleRaw`: the verbatim printed equations retaining equality in Eq. (11)
     (`paper.tex:142`) and the missing sum over `i ∈ V` in Eq. (16) (`paper.tex:147`).
3. **Soundness**: any `IsCompactFeasibleMinimal` (hence `IsCompactFeasibleCore` or
   `IsCompactFeasible`) solution extracts a unique non-renewable feasible mode selection
   `modeOfCompact` and an acyclic precedence extension `selectionOfCompact`, proves absence of
   forbidden antichains via `no_forbidden_antichain_of_isSingleResourceFlow`, and bounds
   `worstCaseMakespan` above by `sol.S inst.sink ⟨inst.gamma, _⟩`.
4. **Completeness and exactness**: conversely, any non-renewable feasible mode selection `m` and
   sufficient selection `X` lift via budgeted longest-path dynamic programming and
   `exists_isSingleResourceFlow_of_no_forbidden_antichain_of_imp` to a full `IsCompactFeasible`
   solution attaining `worstCaseMakespan inst m X`, proving
   `compactOpt inst = robustMRCPSPOpt inst` and confirming that the optional transitivity cuts
   Eq. (10) (`paper.tex:141`) and Eq. (11) (`paper.tex:142`) do not alter the optimal value
   (`compactCoreOpt_eq_compactOpt`, `compactMinimalOpt_eq_compactOpt`).

## Main declarations

- `Papers.arxiv_2203_06983.bigN`, `Papers.arxiv_2203_06983.bigN_nonneg`,
  `Papers.arxiv_2203_06983.sum_worstCase_le_bigN`,
  `Papers.arxiv_2203_06983.worstCaseMakespan_le_bigN`
- `Papers.arxiv_2203_06983.flowCapP`, `Papers.arxiv_2203_06983.flowCapP_nonneg`,
  `Papers.arxiv_2203_06983.min_r_le_flowCapP`
- `Papers.arxiv_2203_06983.CompactSolution`,
  `Papers.arxiv_2203_06983.IsCompactFeasibleMinimal`,
  `Papers.arxiv_2203_06983.IsCompactFeasibleCore`,
  `Papers.arxiv_2203_06983.IsCompactTransitive`,
  `Papers.arxiv_2203_06983.IsCompactFeasible`,
  `Papers.arxiv_2203_06983.IsCompactFeasibleRaw`
- `Papers.arxiv_2203_06983.compactOpt`,
  `Papers.arxiv_2203_06983.compactCoreOpt`,
  `Papers.arxiv_2203_06983.compactMinimalOpt`
- `Papers.arxiv_2203_06983.modeOfCompact`,
  `Papers.arxiv_2203_06983.isNonRenewableFeasible_modeOfCompact`,
  `Papers.arxiv_2203_06983.digraphOfCompact`,
  `Papers.arxiv_2203_06983.isAcyclic_digraphOfCompact`,
  `Papers.arxiv_2203_06983.selectionOfCompact`,
  `Papers.arxiv_2203_06983.isSufficientSelection_of_isCompactFeasibleMinimal`
- `Papers.arxiv_2203_06983.worstCaseMakespan_le_of_isCompactFeasibleMinimal`,
  `Papers.arxiv_2203_06983.exists_compactFeasible_eq_worstCaseMakespan`,
  `Papers.arxiv_2203_06983.compactOpt_eq_robustMRCPSPOpt`,
  `Papers.arxiv_2203_06983.compactCoreOpt_eq_compactOpt`,
  `Papers.arxiv_2203_06983.compactMinimalOpt_eq_compactOpt`,
  `Papers.arxiv_2203_06983.exists_optimal_compactFeasible`,
  `Papers.arxiv_2203_06983.not_exists_isCompactFeasibleRaw_of_one_le_numActivities`

## Source correspondence

- `paper.tex`, Section 3:
  - Objective and big-M start-time constraints (Eqs. (5)–(8), `paper.tex:135-139`):
    `compactOpt`, `CompactSolution`, `bigN`, `S_source`, `bigM_nom`, `bigM_dev`.
  - Project precedences and transitivity cuts (Eqs. (9)–(11), `paper.tex:140-142`):
    `y_E`, `y_sink_sink`, `y_antisym`, `IsCompactTransitive`.
  - Renewable flow, mode uniqueness, and non-renewable constraints
    (Eqs. (12)–(20), `paper.tex:143-151`): `flowCapP`, `f_cap`, `f_in`, `f_out`, `x_sum`,
    `nonrenewable`, `S_nonneg`, `y_binary`, `f_nonneg`, `x_binary`.
  - Equivalence with the two-stage robust MRCPSP and redundancy of transitivity cuts (text after
    Eq. (20), `paper.tex:155`): `compactOpt_eq_robustMRCPSPOpt`, `compactCoreOpt_eq_compactOpt`,
    `compactMinimalOpt_eq_compactOpt`.

## Formalization Notes

- In `paper.tex:142` (Eq. (11)),
  the three-index transitivity cut is printed with `=` (`y_{ij} = y_{ip} + y_{pj} - 1`) instead of
  `≥` (`y_{ij} ≥ y_{ip} + y_{pj} - 1`). With `=`, taking `(i, j, p) = (n + 1, 0, a)` for any
  non-dummy activity `a` gives `y_{n+1,0} = y_{n+1,a} + y_{a,0} - 1 = -1`, making the verbatim
  model infeasible on every instance with `numActivities ≥ 1`
  (`not_exists_isCompactFeasibleRaw_of_one_le_numActivities`).
- In `paper.tex:147` (Eq. (16)),
  the non-renewable resource constraint omits `\sum_{i \in V}` and places `\forall i \in V`
  on the right, bounding each individual activity by `R'_k` rather than the total project
  consumption `∑_{i ∈ V} ∑_{m ∈ M_i} r'_{imk} x_{im} ≤ R'_k`. Both verbatim forms are retained in
  `IsCompactFeasibleRaw`, while `IsCompactFeasibleMinimal`, `IsCompactFeasibleCore`, and
  `IsCompactFeasible` formalize the repaired constraints.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2203_06983

section Constants

/-- Big-M makespan upper bound `N = ∑ i, max_{m ∈ M_i} (dBar i m + dHat i m)`. -/
noncomputable def bigN (inst : MRCPSPInstance) : ℝ :=
  ∑ i : Fin (inst.numActivities + 2),
    (Finset.univ : Finset (Fin (inst.numModes i))).sup'
      ⟨⟨0, inst.numModes_pos i⟩, Finset.mem_univ _⟩
      (fun m ↦ inst.dBar i m + inst.dHat i m)

lemma bigN_def (inst : MRCPSPInstance) :
    bigN inst =
      ∑ i : Fin (inst.numActivities + 2),
        (Finset.univ : Finset (Fin (inst.numModes i))).sup'
          ⟨⟨0, inst.numModes_pos i⟩, Finset.mem_univ _⟩
          (fun m ↦ inst.dBar i m + inst.dHat i m) := by rfl

/-- The big-M bound `bigN inst` is nonnegative. -/
theorem bigN_nonneg (inst : MRCPSPInstance) : 0 ≤ bigN inst := by
  rw [bigN_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let m₀ : Fin (inst.numModes i) := ⟨0, inst.numModes_pos i⟩
  have h0 : 0 ≤ inst.dBar i m₀ + inst.dHat i m₀ :=
    add_nonneg (inst.dBar_nonneg i m₀) (inst.dHat_nonneg i m₀)
  exact h0.trans (Finset.le_sup' (fun m ↦ inst.dBar i m + inst.dHat i m) (Finset.mem_univ m₀))

/-- For any mode selection `m`, the sum of full worst-case durations does not exceed `bigN inst`.
-/
theorem sum_worstCase_le_bigN (inst : MRCPSPInstance) (m : ModeSelection inst) :
    ∑ i : Fin (inst.numActivities + 2), (inst.dBar i (m i) + inst.dHat i (m i)) ≤ bigN inst := by
  rw [bigN_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.le_sup' (fun m' ↦ inst.dBar i m' + inst.dHat i m') (Finset.mem_univ (m i))

private lemma sum_path_add_delay_le_bigN (inst : MRCPSPInstance) (m : ModeSelection inst)
    {S D : Finset (Fin (inst.numActivities + 2))} (hDS : D ⊆ S) :
    ∑ i ∈ S, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i) ≤ bigN inst := by
  have hdHat_sub : ∑ i ∈ D, inst.dHat i (m i) ≤ ∑ i ∈ S, inst.dHat i (m i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hDS fun i _ _ ↦ inst.dHat_nonneg i (m i)
  have hsum_S : ∑ i ∈ S, (inst.dBar i (m i) + inst.dHat i (m i)) ≤
      ∑ i : Fin (inst.numActivities + 2), (inst.dBar i (m i) + inst.dHat i (m i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦
      add_nonneg (inst.dBar_nonneg i (m i)) (inst.dHat_nonneg i (m i))
  rw [Finset.sum_add_distrib] at hsum_S
  linarith [sum_worstCase_le_bigN inst m]

private lemma sum_path_add_delay_add_extra_le_bigN (inst : MRCPSPInstance)
    (m : ModeSelection inst) {S D : Finset (Fin (inst.numActivities + 2))} (hDS : D ⊆ S)
    {v : Fin (inst.numActivities + 2)} (hv : v ∉ S) :
    (∑ i ∈ S, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i)) +
        (inst.dBar v (m v) + inst.dHat v (m v)) ≤ bigN inst := by
  have hdHat_sub : ∑ i ∈ D, inst.dHat i (m i) ≤ ∑ i ∈ S, inst.dHat i (m i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hDS fun i _ _ ↦ inst.dHat_nonneg i (m i)
  have hins : (∑ i ∈ S, (inst.dBar i (m i) + inst.dHat i (m i))) +
      (inst.dBar v (m v) + inst.dHat v (m v)) =
      ∑ i ∈ insert v S, (inst.dBar i (m i) + inst.dHat i (m i)) := by
    rw [Finset.sum_insert hv, add_comm]
  have hsub : ∑ i ∈ insert v S, (inst.dBar i (m i) + inst.dHat i (m i)) ≤
      ∑ i : Fin (inst.numActivities + 2), (inst.dBar i (m i) + inst.dHat i (m i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
      add_nonneg (inst.dBar_nonneg i (m i)) (inst.dHat_nonneg i (m i))
  rw [Finset.sum_add_distrib] at hins
  linarith [sum_worstCase_le_bigN inst m]

/-- For any mode selection `m` and acyclic extension `X`, `worstCaseMakespan inst m X` is at most
`bigN inst`. -/
theorem worstCaseMakespan_le_bigN (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    worstCaseMakespan inst m X ≤ bigN inst := by
  obtain ⟨⟨P, D, hDS, -, hmk⟩, -⟩ := worstCaseMakespan_eq_isGreatest_path_binary inst m hacyc
  rw [hmk]
  exact sum_path_add_delay_le_bigN inst m hDS

/-- Flow capacity upper bound `P_{ijk} = min (max_{m ∈ M_i} r_{imk}) (max_{m ∈ M_j} r_{jmk})` for
transferring renewable resource `k` from `i` to `j`. -/
noncomputable def flowCapP (inst : MRCPSPInstance)
    (i j : Fin (inst.numActivities + 2)) (k : Fin inst.numRenewable) : ℝ :=
  min
    ((Finset.univ : Finset (Fin (inst.numModes i))).sup'
      ⟨⟨0, inst.numModes_pos i⟩, Finset.mem_univ _⟩ (fun m ↦ inst.r i m k))
    ((Finset.univ : Finset (Fin (inst.numModes j))).sup'
      ⟨⟨0, inst.numModes_pos j⟩, Finset.mem_univ _⟩ (fun m ↦ inst.r j m k))

lemma flowCapP_def (inst : MRCPSPInstance)
    (i j : Fin (inst.numActivities + 2)) (k : Fin inst.numRenewable) :
    flowCapP inst i j k =
      min
        ((Finset.univ : Finset (Fin (inst.numModes i))).sup'
          ⟨⟨0, inst.numModes_pos i⟩, Finset.mem_univ _⟩ (fun m ↦ inst.r i m k))
        ((Finset.univ : Finset (Fin (inst.numModes j))).sup'
          ⟨⟨0, inst.numModes_pos j⟩, Finset.mem_univ _⟩ (fun m ↦ inst.r j m k)) := by rfl

/-- The flow capacity upper bound `flowCapP inst i j k` is nonnegative. -/
theorem flowCapP_nonneg (inst : MRCPSPInstance)
    (i j : Fin (inst.numActivities + 2)) (k : Fin inst.numRenewable) :
    0 ≤ flowCapP inst i j k := by
  rw [flowCapP_def]
  let mi : Fin (inst.numModes i) := ⟨0, inst.numModes_pos i⟩
  let mj : Fin (inst.numModes j) := ⟨0, inst.numModes_pos j⟩
  exact le_min
    ((inst.r_nonneg i mi k).trans (Finset.le_sup' (fun m ↦ inst.r i m k) (Finset.mem_univ mi)))
    ((inst.r_nonneg j mj k).trans (Finset.le_sup' (fun m ↦ inst.r j m k) (Finset.mem_univ mj)))

/-- For any mode selection `m`, `min (inst.r i (m i) k) (inst.r j (m j) k) ≤ flowCapP inst i j k`.
-/
theorem min_r_le_flowCapP (inst : MRCPSPInstance) (m : ModeSelection inst)
    (i j : Fin (inst.numActivities + 2)) (k : Fin inst.numRenewable) :
    min (inst.r i (m i) k) (inst.r j (m j) k) ≤ flowCapP inst i j k := by
  rw [flowCapP_def]
  exact min_le_min
    (Finset.le_sup' (fun m' ↦ inst.r i m' k) (Finset.mem_univ (m i)))
    (Finset.le_sup' (fun m' ↦ inst.r j m' k) (Finset.mem_univ (m j)))

end Constants

section Formulation

/-- Decision variables `(S, y, f, x)` for the compact MILP formulation of `inst`:
level-indexed start times `S_{iγ}`, transitive precedence indicators `y_{ij}`,
renewable resource flows `f_{ijk}`, and mode selection indicators `x_{im}`. -/
@[ext]
structure CompactSolution (inst : MRCPSPInstance) where
  /-- Worst-case start time `S_{iγ}` of activity `i` at delay level `γ ∈ {0, ..., Γ}`. -/
  S : Fin (inst.numActivities + 2) → Fin (inst.gamma + 1) → ℝ
  /-- Transitive precedence indicator `y_{ij}` between activities `i` and `j`. -/
  y : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ
  /-- Flow `f_{ijk}` of renewable resource `k` transferred from activity `i` to `j`. -/
  f : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → Fin inst.numRenewable → ℝ
  /-- Binary mode indicator `x_{im}` selecting mode `m` for activity `i`. -/
  x : ∀ i, Fin (inst.numModes i) → ℝ

/-- Minimal feasibility predicate for the compact MILP formulation, comprising the start-time
big-M constraints, project precedences (and sink self-arc), renewable resource flow conservation and
capacities, unique mode selection, repaired total non-renewable resource inequalities, and variable
domains, while omitting both families of optional transitivity cuts. -/
structure IsCompactFeasibleMinimal (inst : MRCPSPInstance)
    (sol : CompactSolution inst) : Prop where
  /-- Source starts at time `0` at delay level `0`. -/
  S_source : sol.S inst.source 0 = 0
  /-- Same-level big-M precedence constraints using nominal durations `dBar`. -/
  bigM_nom : ∀ i j (m : Fin (inst.numModes i)) (γ : Fin (inst.gamma + 1)),
    inst.dBar i m * sol.x i m - bigN inst * (1 - sol.y i j) ≤ sol.S j γ - sol.S i γ
  /-- Cross-level big-M precedence constraints using worst-case durations `dBar + dHat`. -/
  bigM_dev : ∀ i j (m : Fin (inst.numModes i)) (γ : Fin inst.gamma),
    (inst.dBar i m + inst.dHat i m) * sol.x i m - bigN inst * (1 - sol.y i j) ≤
      sol.S j γ.succ - sol.S i γ.castSucc
  /-- Original precedence arcs of `inst.E` are active in `sol.y`. -/
  y_E : ∀ i j, inst.E.Adj i j → sol.y i j = 1
  /-- Sink self-arc indicator is fixed to `1`, enforcing `S_{n+1,γ} ≤ S_{n+1,γ+1}`. -/
  y_sink_sink : sol.y inst.sink inst.sink = 1
  /-- Renewable resource flow capacity constraints bounded by `flowCapP * y`. -/
  f_cap : ∀ i j k, i ≠ inst.sink → j ≠ inst.source →
    sol.f i j k ≤ flowCapP inst i j k * sol.y i j
  /-- Renewable resource inflow conservation at every non-source activity. -/
  f_in : ∀ j k, j ≠ inst.source →
    ∑ i ∈ Finset.univ.erase inst.sink, sol.f i j k = ∑ m, inst.r j m k * sol.x j m
  /-- Renewable resource outflow conservation at every non-sink activity. -/
  f_out : ∀ i k, i ≠ inst.sink →
    ∑ j ∈ Finset.univ.erase inst.source, sol.f i j k = ∑ m, inst.r i m k * sol.x i m
  /-- Each activity is assigned exactly one processing mode. -/
  x_sum : ∀ i, ∑ m, sol.x i m = 1
  /-- Repaired non-renewable resource availability constraints summed over all activities `i`. -/
  nonrenewable : ∀ k, ∑ i, ∑ m, inst.r' i m k * sol.x i m ≤ inst.R' k
  /-- Start times are nonnegative. -/
  S_nonneg : ∀ i γ, 0 ≤ sol.S i γ
  /-- Precedence variables `y_{ij}` are binary in `{0, 1}`. -/
  y_binary : ∀ i j, sol.y i j = 0 ∨ sol.y i j = 1
  /-- Resource flows `f_{ijk}` are nonnegative. -/
  f_nonneg : ∀ i j k, 0 ≤ sol.f i j k
  /-- Mode variables `x_{im}` are binary in `{0, 1}`. -/
  x_binary : ∀ i m, sol.x i m = 0 ∨ sol.x i m = 1

/-- Core feasibility predicate for the compact MILP formulation, adding the two-index antisymmetry
cuts `y_{ij} + y_{ji} ≤ 1` (`i < j`) to `IsCompactFeasibleMinimal` while keeping the three-index
transitivity inequalities separate. -/
structure IsCompactFeasibleCore (inst : MRCPSPInstance)
    (sol : CompactSolution inst) : Prop extends IsCompactFeasibleMinimal inst sol where
  /-- Two-index antisymmetry cuts `y_{ij} + y_{ji} ≤ 1` for `i < j`. -/
  y_antisym : ∀ i j, i < j → sol.y i j + sol.y j i ≤ 1

/-- Every `IsCompactFeasibleCore` solution satisfies `IsCompactFeasibleMinimal`. -/
theorem IsCompactFeasibleCore.toMinimal {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (h : IsCompactFeasibleCore inst sol) : IsCompactFeasibleMinimal inst sol :=
  h.toIsCompactFeasibleMinimal

/-- Repaired three-index transitivity inequalities `y_{ip} + y_{pj} - 1 ≤ y_{ij}` for pairwise
distinct activities `i, j, p`. -/
def IsCompactTransitive (inst : MRCPSPInstance) (sol : CompactSolution inst) : Prop :=
  ∀ i j p, i ≠ j → j ≠ p → i ≠ p → sol.y i p + sol.y p j - 1 ≤ sol.y i j

lemma isCompactTransitive_def (inst : MRCPSPInstance) (sol : CompactSolution inst) :
    IsCompactTransitive inst sol =
      ∀ i j p, i ≠ j → j ≠ p → i ≠ p → sol.y i p + sol.y p j - 1 ≤ sol.y i j := by rfl

@[grind =] theorem isCompactTransitive_iff (inst : MRCPSPInstance)
    (sol : CompactSolution inst) :
    IsCompactTransitive inst sol ↔
      ∀ i j p, i ≠ j → j ≠ p → i ≠ p → sol.y i p + sol.y p j - 1 ≤ sol.y i j := .rfl

/-- Full repaired feasibility predicate for the compact MILP formulation. -/
@[expose] def IsCompactFeasible (inst : MRCPSPInstance) (sol : CompactSolution inst) : Prop :=
  IsCompactFeasibleCore inst sol ∧ IsCompactTransitive inst sol

lemma isCompactFeasible_def (inst : MRCPSPInstance) (sol : CompactSolution inst) :
    IsCompactFeasible inst sol =
      (IsCompactFeasibleCore inst sol ∧ IsCompactTransitive inst sol) := by rfl

@[grind =] theorem isCompactFeasible_iff (inst : MRCPSPInstance)
    (sol : CompactSolution inst) :
    IsCompactFeasible inst sol ↔
      IsCompactFeasibleCore inst sol ∧ IsCompactTransitive inst sol := .rfl

/-- Every `IsCompactFeasible` solution satisfies `IsCompactFeasibleCore`. -/
theorem IsCompactFeasible.toCore {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (h : IsCompactFeasible inst sol) : IsCompactFeasibleCore inst sol := h.1

/-- Every `IsCompactFeasible` solution satisfies `IsCompactFeasibleMinimal`. -/
theorem IsCompactFeasible.toMinimal {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (h : IsCompactFeasible inst sol) : IsCompactFeasibleMinimal inst sol := h.1.toMinimal

/-- Verbatim printed compact MILP feasibility predicate retaining equality in the three-index
transitivity constraint and the unsummed per-activity non-renewable resource constraint. -/
structure IsCompactFeasibleRaw (inst : MRCPSPInstance) (sol : CompactSolution inst) : Prop where
  /-- Source starts at time `0` at delay level `0`. -/
  S_source : sol.S inst.source 0 = 0
  /-- Same-level big-M precedence constraints using nominal durations `dBar`. -/
  bigM_nom : ∀ i j (m : Fin (inst.numModes i)) (γ : Fin (inst.gamma + 1)),
    inst.dBar i m * sol.x i m - bigN inst * (1 - sol.y i j) ≤ sol.S j γ - sol.S i γ
  /-- Cross-level big-M precedence constraints using worst-case durations `dBar + dHat`. -/
  bigM_dev : ∀ i j (m : Fin (inst.numModes i)) (γ : Fin inst.gamma),
    (inst.dBar i m + inst.dHat i m) * sol.x i m - bigN inst * (1 - sol.y i j) ≤
      sol.S j γ.succ - sol.S i γ.castSucc
  /-- Original precedence arcs of `inst.E` are active in `sol.y`. -/
  y_E : ∀ i j, inst.E.Adj i j → sol.y i j = 1
  /-- Sink self-arc indicator is fixed to `1`. -/
  y_sink_sink : sol.y inst.sink inst.sink = 1
  /-- Two-index antisymmetry cuts `y_{ij} + y_{ji} ≤ 1` for `i < j`. -/
  y_antisym : ∀ i j, i < j → sol.y i j + sol.y j i ≤ 1
  /-- Verbatim printed three-index transitivity equality `y_{ij} = y_{ip} + y_{pj} - 1`. -/
  y_trans_eq : ∀ i j p, i ≠ j → j ≠ p → i ≠ p → sol.y i j = sol.y i p + sol.y p j - 1
  /-- Renewable resource flow capacity constraints bounded by `flowCapP * y`. -/
  f_cap : ∀ i j k, i ≠ inst.sink → j ≠ inst.source →
    sol.f i j k ≤ flowCapP inst i j k * sol.y i j
  /-- Renewable resource inflow conservation at every non-source activity. -/
  f_in : ∀ j k, j ≠ inst.source →
    ∑ i ∈ Finset.univ.erase inst.sink, sol.f i j k = ∑ m, inst.r j m k * sol.x j m
  /-- Renewable resource outflow conservation at every non-sink activity. -/
  f_out : ∀ i k, i ≠ inst.sink →
    ∑ j ∈ Finset.univ.erase inst.source, sol.f i j k = ∑ m, inst.r i m k * sol.x i m
  /-- Each activity is assigned exactly one processing mode. -/
  x_sum : ∀ i, ∑ m, sol.x i m = 1
  /-- Verbatim printed per-activity non-renewable constraint omitting the outer sum over `i`. -/
  nonrenewable_raw : ∀ i k, ∑ m, inst.r' i m k * sol.x i m ≤ inst.R' k
  /-- Start times are nonnegative. -/
  S_nonneg : ∀ i γ, 0 ≤ sol.S i γ
  /-- Precedence variables `y_{ij}` are binary in `{0, 1}`. -/
  y_binary : ∀ i j, sol.y i j = 0 ∨ sol.y i j = 1
  /-- Resource flows `f_{ijk}` are nonnegative. -/
  f_nonneg : ∀ i j k, 0 ≤ sol.f i j k
  /-- Mode variables `x_{im}` are binary in `{0, 1}`. -/
  x_binary : ∀ i m, sol.x i m = 0 ∨ sol.x i m = 1

/-- Optimal objective value of the full compact MILP formulation. -/
noncomputable def compactOpt (inst : MRCPSPInstance) : ℝ :=
  sInf {t : ℝ | ∃ sol, IsCompactFeasible inst sol ∧
    sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t}

lemma compactOpt_def (inst : MRCPSPInstance) :
    compactOpt inst =
      sInf {t : ℝ | ∃ sol, IsCompactFeasible inst sol ∧
        sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t} := by rfl

/-- Optimal objective value of the core compact MILP formulation (without three-index transitivity
inequalities). -/
noncomputable def compactCoreOpt (inst : MRCPSPInstance) : ℝ :=
  sInf {t : ℝ | ∃ sol, IsCompactFeasibleCore inst sol ∧
    sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t}

lemma compactCoreOpt_def (inst : MRCPSPInstance) :
    compactCoreOpt inst =
      sInf {t : ℝ | ∃ sol, IsCompactFeasibleCore inst sol ∧
        sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t} := by rfl

/-- Optimal objective value of the minimal compact MILP formulation (without either family of
optional transitivity cuts). -/
noncomputable def compactMinimalOpt (inst : MRCPSPInstance) : ℝ :=
  sInf {t : ℝ | ∃ sol, IsCompactFeasibleMinimal inst sol ∧
    sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t}

lemma compactMinimalOpt_def (inst : MRCPSPInstance) :
    compactMinimalOpt inst =
      sInf {t : ℝ | ∃ sol, IsCompactFeasibleMinimal inst sol ∧
        sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t} := by rfl

end Formulation

section Soundness

/-- Any binary mode indicator vector summing to `1` selects a unique mode `m₀`. -/
lemma exists_unique_binary_mode (inst : MRCPSPInstance) (sol : CompactSolution inst)
    (hx_bin : ∀ i m, sol.x i m = 0 ∨ sol.x i m = 1) (hx_sum : ∀ i, ∑ m, sol.x i m = 1)
    (i : Fin (inst.numActivities + 2)) :
    ∃ m₀, sol.x i m₀ = 1 ∧ ∀ m, m ≠ m₀ → sol.x i m = 0 := by
  have hnonneg : ∀ m, 0 ≤ sol.x i m := fun m ↦ by
    rcases hx_bin i m with h0 | h1 <;> linarith
  have hex : ∃ m₀, sol.x i m₀ = 1 := by
    by_contra hnone
    push Not at hnone
    have hv0 : ∀ m, sol.x i m = 0 := fun m ↦ (hx_bin i m).resolve_right (hnone m)
    have h0 : ∑ m, sol.x i m = 0 := Finset.sum_eq_zero fun m _ ↦ hv0 m
    linarith [hx_sum i]
  obtain ⟨m₀, hm₀⟩ := hex
  refine ⟨m₀, hm₀, fun m hm ↦ (hx_bin i m).resolve_right fun h1 ↦ ?_⟩
  have hle : ∑ x ∈ ({m₀, m} : Finset (Fin (inst.numModes i))), sol.x i x ≤ ∑ x, sol.x i x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hnonneg x
  rw [Finset.sum_pair hm.symm, hm₀, h1, hx_sum i] at hle
  linarith

/-- Extract the unique chosen mode selection from any `IsCompactFeasibleMinimal` solution. -/
noncomputable def modeOfCompact {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) : ModeSelection inst :=
  fun i ↦ (exists_unique_binary_mode inst sol hsol.x_binary hsol.x_sum i).choose

/-- At the extracted mode `modeOfCompact hsol i`, the binary indicator `sol.x` equals `1`. -/
theorem x_modeOfCompact_eq_one {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) (i : Fin (inst.numActivities + 2)) :
    sol.x i (modeOfCompact hsol i) = 1 :=
  (exists_unique_binary_mode inst sol hsol.x_binary hsol.x_sum i).choose_spec.1

/-- For any mode distinct from `modeOfCompact hsol i`, the binary indicator `sol.x` equals `0`. -/
theorem x_eq_zero_of_ne_modeOfCompact {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) {i : Fin (inst.numActivities + 2)}
    {m : Fin (inst.numModes i)} (hm : m ≠ modeOfCompact hsol i) :
    sol.x i m = 0 :=
  (exists_unique_binary_mode inst sol hsol.x_binary hsol.x_sum i).choose_spec.2 m hm

/-- Weighted sums against `sol.x i` collapse to evaluation at `modeOfCompact hsol i`. -/
theorem sum_mul_x_eq {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) (i : Fin (inst.numActivities + 2))
    (g : Fin (inst.numModes i) → ℝ) :
    ∑ m, g m * sol.x i m = g (modeOfCompact hsol i) := by
  have hsingle : ∀ m ∈ (Finset.univ : Finset (Fin (inst.numModes i))),
      m ≠ modeOfCompact hsol i → g m * sol.x i m = 0 := by
    intro m _ hm
    rw [x_eq_zero_of_ne_modeOfCompact hsol hm, mul_zero]
  rw [Finset.sum_eq_single (modeOfCompact hsol i) hsingle (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [x_modeOfCompact_eq_one hsol i, mul_one]

/-- The mode selection extracted from an `IsCompactFeasibleMinimal` solution satisfies
non-renewable resource feasibility. -/
theorem isNonRenewableFeasible_modeOfCompact {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) :
    IsNonRenewableFeasible inst (modeOfCompact hsol) := by
  rw [isNonRenewableFeasible_iff]
  intro k
  calc
    ∑ i, inst.r' i (modeOfCompact hsol i) k =
        ∑ i, ∑ m, inst.r' i m k * sol.x i m :=
      Finset.sum_congr rfl fun i _ ↦ (sum_mul_x_eq hsol i (fun m ↦ inst.r' i m k)).symm
    _ ≤ inst.R' k := hsol.nonrenewable k

/-- The precedence digraph extracted from a compact MILP solution `sol`: arcs `(i, j)` with
`i ≠ inst.sink`, `j ≠ inst.source`, `i ≠ j`, and `sol.y i j = 1`. -/
def digraphOfCompact (inst : MRCPSPInstance) (sol : CompactSolution inst) :
    Digraph (Fin (inst.numActivities + 2)) where
  Adj i j := i ≠ inst.sink ∧ j ≠ inst.source ∧ i ≠ j ∧ sol.y i j = 1

lemma digraphOfCompact_def (inst : MRCPSPInstance) (sol : CompactSolution inst) :
    digraphOfCompact inst sol =
      ⟨fun i j ↦ i ≠ inst.sink ∧ j ≠ inst.source ∧ i ≠ j ∧ sol.y i j = 1⟩ := by rfl

@[simp, grind =] theorem digraphOfCompact_adj (inst : MRCPSPInstance)
    (sol : CompactSolution inst) (i j : Fin (inst.numActivities + 2)) :
    (digraphOfCompact inst sol).Adj i j ↔
      i ≠ inst.sink ∧ j ≠ inst.source ∧ i ≠ j ∧ sol.y i j = 1 := .rfl

/-- The base project network `inst.E` is a spanning subdigraph of `digraphOfCompact inst sol`
whenever `sol` satisfies `IsCompactFeasibleMinimal`. -/
theorem le_digraphOfCompact {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) :
    inst.E ≤ digraphOfCompact inst sol := by
  intro i j hij
  have hisnk : i ≠ inst.sink := by
    rintro rfl
    exact inst.isSink_of_le_of_isAcyclic le_rfl inst.E_acyclic j hij
  have hjsrc : j ≠ inst.source := by
    rintro rfl
    exact inst.isSource_of_le_of_isAcyclic le_rfl inst.E_acyclic i hij
  exact ⟨hisnk, hjsrc, inst.E_acyclic.isLoopless.ne_of_adj hij, hsol.y_E i j hij⟩

/-- Any `IsCompactFeasibleMinimal` solution produces an acyclic precedence digraph
`digraphOfCompact inst sol`. -/
theorem isAcyclic_digraphOfCompact {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) :
    (digraphOfCompact inst sol).IsAcyclic := by
  let m := modeOfCompact hsol
  have hstep : ∀ {a b : Fin (inst.numActivities + 2)},
      (digraphOfCompact inst sol).Adj a b → sol.S a 0 + inst.dBar a (m a) ≤ sol.S b 0 := by
    intro a b hab
    have hbm := hsol.bigM_nom a b (m a) 0
    rw [hab.2.2.2, x_modeOfCompact_eq_one hsol a] at hbm
    linarith
  have hwalk : ∀ {a b : Fin (inst.numActivities + 2)},
      Relation.TransGen (digraphOfCompact inst sol).Adj a b →
        sol.S a 0 + inst.dBar a (m a) ≤ sol.S b 0 := by
    intro a b hab
    induction hab with
    | single hij => exact hstep hij
    | @tail w z _ hwz ih =>
      have h1 := hstep hwz
      have h2 : 0 ≤ inst.dBar w (m w) := inst.dBar_nonneg w (m w)
      linarith
  intro v hvv
  obtain ⟨w, hvw, hwv⟩ := Relation.TransGen.head'_iff.mp hvv
  have htr : Relation.TransGen (digraphOfCompact inst sol).Adj w v := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwv with rfl | htr
    · exact (hvw.2.2.1 rfl).elim
    · exact htr
  obtain ⟨u, -, huv⟩ := Relation.TransGen.tail'_iff.mp htr
  have hpos : 0 < inst.dBar v (m v) := inst.dBar_pos_nonDummy v huv.2.1 hvw.1 (m v)
  linarith [hwalk hvv]

/-- The extra precedence arc set `X = E(digraphOfCompact) \ E` extracted from a compact MILP
solution. -/
def selectionOfCompact (inst : MRCPSPInstance) (sol : CompactSolution inst) :
    Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)) :=
  {p | (digraphOfCompact inst sol).Adj p.1 p.2 ∧ ¬ inst.E.Adj p.1 p.2}

lemma selectionOfCompact_def (inst : MRCPSPInstance) (sol : CompactSolution inst) :
    selectionOfCompact inst sol =
      {p | (digraphOfCompact inst sol).Adj p.1 p.2 ∧ ¬ inst.E.Adj p.1 p.2} := by rfl

/-- Extending `inst.E` by `selectionOfCompact inst sol` recovers `digraphOfCompact inst sol`. -/
theorem extNetwork_selectionOfCompact {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) :
    extNetwork inst (selectionOfCompact inst sol) = digraphOfCompact inst sol := by
  ext i j
  rw [extNetwork_adj, selectionOfCompact_def]
  constructor
  · rintro (hE | ⟨hG, -⟩)
    · exact le_digraphOfCompact hsol hE
    · exact hG
  · intro hG
    by_cases hE : inst.E.Adj i j
    · exact Or.inl hE
    · exact Or.inr ⟨hG, hE⟩

private lemma y_self_eq_zero_of_nonDummy {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) {i : Fin (inst.numActivities + 2)}
    (hisrc : i ≠ inst.source) (hisnk : i ≠ inst.sink) : sol.y i i = 0 := by
  rcases hsol.y_binary i i with h0 | h1
  · exact h0
  · exfalso
    let m := modeOfCompact hsol
    have hbm := hsol.bigM_nom i i (m i) 0
    rw [h1, x_modeOfCompact_eq_one hsol i] at hbm
    linarith [inst.dBar_pos_nonDummy i hisrc hisnk (m i)]

private lemma isSingleResourceFlow_of_isCompactFeasibleMinimal {inst : MRCPSPInstance}
    {sol : CompactSolution inst} (hsol : IsCompactFeasibleMinimal inst sol)
    (k : Fin inst.numRenewable) :
    IsSingleResourceFlow sol.y inst.source inst.sink
      (fun i ↦ inst.r i (modeOfCompact hsol i) k)
      (fun i j ↦ if i = inst.sink ∨ j = inst.source then 0 else sol.f i j k) := by
  let f' : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ :=
    fun i j ↦ if i = inst.sink ∨ j = inst.source then 0 else sol.f i j k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    split_ifs
    · exact le_rfl
    · exact hsol.f_nonneg i j k
  · intro i j hij
    split_ifs with hdom
    · rfl
    · push Not at hdom
      rcases hij with rfl | rfl | hyne
      · exact (hdom.1 rfl).elim
      · exact (hdom.2 rfl).elim
      · have hy0 : sol.y i j = 0 := (hsol.y_binary i j).resolve_right hyne
        have hcap := hsol.f_cap i j k hdom.1 hdom.2
        rw [hy0, mul_zero] at hcap
        exact le_antisymm hcap (hsol.f_nonneg i j k)
  · intro j hj
    have hcongr : ∑ i ∈ Finset.univ.erase inst.sink, f' i j =
        ∑ i ∈ Finset.univ.erase inst.sink, sol.f i j k := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hisnk : i ≠ inst.sink := (Finset.mem_erase.mp hi).1
      dsimp only [f']
      rw [ite_eq_right_iff]
      rintro (rfl | rfl) <;> contradiction
    rw [hcongr, hsol.f_in j k hj]
    exact sum_mul_x_eq hsol j (fun m ↦ inst.r j m k)
  · intro i hi
    have hcongr : ∑ j ∈ Finset.univ.erase inst.source, f' i j =
        ∑ j ∈ Finset.univ.erase inst.source, sol.f i j k := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjsrc : j ≠ inst.source := (Finset.mem_erase.mp hj).1
      dsimp only [f']
      rw [ite_eq_right_iff]
      rintro (rfl | rfl) <;> contradiction
    rw [hcongr, hsol.f_out i k hi]
    exact sum_mul_x_eq hsol i (fun m ↦ inst.r i m k)

/-- The precedence extension `selectionOfCompact inst sol` is a sufficient selection for
`modeOfCompact hsol` whenever `sol` satisfies `IsCompactFeasibleMinimal`. -/
theorem isSufficientSelection_of_isCompactFeasibleMinimal {inst : MRCPSPInstance}
    {sol : CompactSolution inst} (hsol : IsCompactFeasibleMinimal inst sol) :
    IsSufficientSelection inst (modeOfCompact hsol) (selectionOfCompact inst sol) := by
  rw [isSufficientSelection_iff]
  have hEG : inst.E ≤ digraphOfCompact inst sol := le_digraphOfCompact hsol
  have hacyc : (digraphOfCompact inst sol).IsAcyclic := isAcyclic_digraphOfCompact hsol
  have hext : extNetwork inst (selectionOfCompact inst sol) = digraphOfCompact inst sol :=
    extNetwork_selectionOfCompact hsol
  refine ⟨fun p hp ↦ hp.2, hext ▸ hacyc, fun F hF ↦ ?_⟩
  rw [hext] at hF
  obtain ⟨hanti, k, hk⟩ := (isForbiddenSet_iff inst (modeOfCompact hsol) _ F).mp hF
  have hbound := no_forbidden_antichain_of_isSingleResourceFlow
    hacyc inst.source_ne_sink
    (fun i hi ↦ Relation.TransGen.mono hEG _ _ (inst.source_reach hi))
    (fun i hi ↦ Relation.TransGen.mono hEG _ _ (inst.reach_sink hi))
    (isSingleResourceFlow_of_isCompactFeasibleMinimal hsol k)
    (fun i j hy hi hj hij ↦ Relation.TransGen.single ⟨hi, hj, hij, hy⟩)
    (fun i hisrc hisnk ↦ y_self_eq_zero_of_nonDummy hsol hisrc hisnk)
    (hF.source_notMem hEG) (hF.sink_notMem hEG) hanti
  rw [inst.r_source_eq] at hbound
  exact hbound.not_gt hk

/-- The precedence extension `selectionOfCompact inst sol` is a sufficient selection for
`modeOfCompact hsol.toMinimal` whenever `sol` satisfies `IsCompactFeasibleCore`. -/
theorem isSufficientSelection_of_isCompactFeasibleCore {inst : MRCPSPInstance}
    {sol : CompactSolution inst} (hsol : IsCompactFeasibleCore inst sol) :
    IsSufficientSelection inst (modeOfCompact hsol.toMinimal) (selectionOfCompact inst sol) :=
  isSufficientSelection_of_isCompactFeasibleMinimal hsol.toMinimal

private lemma sum_chain_budget_le_S {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol)
    (D : Finset (Fin (inst.numActivities + 2))) :
    ∀ (l : List (Fin (inst.numActivities + 2))) (hne : l ≠ []),
      l.IsChain (digraphOfCompact inst sol).Adj →
      l.Nodup →
      l.head hne = inst.source →
      ∀ (hcard : (D ∩ l.dropLast.toFinset).card ≤ inst.gamma),
        ∑ i ∈ l.dropLast.toFinset, inst.dBar i (modeOfCompact hsol i) +
            ∑ i ∈ D ∩ l.dropLast.toFinset, inst.dHat i (modeOfCompact hsol i) ≤
          sol.S (l.getLast hne)
            ⟨(D ∩ l.dropLast.toFinset).card, Nat.lt_succ_of_le hcard⟩ := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro hne; exact (hne rfl).elim
  | append_singleton l' w ih =>
    intro hne hchain hnd hhead hcard
    rcases eq_or_ne l' [] with rfl | hl'
    · have hsrc : w = inst.source := by simpa using hhead
      subst hsrc
      simp [hsol.S_source]
    · have hchain_app := List.isChain_append.mp hchain
      have hnd_app := List.nodup_append.mp hnd
      let v := l'.getLast hl'
      have hvw : (digraphOfCompact inst sol).Adj v w := by
        refine hchain_app.2.2 v ?_ w ?_
        · rw [List.getLast?_eq_some_getLast hl']; exact Option.mem_some_iff.mpr rfl
        · exact Option.mem_some_iff.mpr rfl
      have hv_not : v ∉ l'.dropLast.toFinset := by
        rw [List.mem_toFinset]
        have hnd' : (l'.dropLast ++ [v]).Nodup := by
          rw [List.dropLast_append_getLast hl']; exact hnd_app.1
        rw [List.nodup_append] at hnd'
        intro hv; exact hnd'.2.2 v hv v (List.mem_singleton_self v) rfl
      have hdrop : (l' ++ [w]).dropLast.toFinset = insert v l'.dropLast.toFinset := by
        rw [List.dropLast_concat]
        conv_lhs => rw [← List.dropLast_append_getLast hl']
        ext x; simp [v]
      have hhead' : l'.head hl' = inst.source := by
        rwa [List.head_append_of_ne_nil hl'] at hhead
      have hsub_inter : D ∩ l'.dropLast.toFinset ⊆ D ∩ (l' ++ [w]).dropLast.toFinset := by
        rw [hdrop]
        exact Finset.inter_subset_inter_left (Finset.subset_insert _ _)
      have hcard' : (D ∩ l'.dropLast.toFinset).card ≤ inst.gamma :=
        (Finset.card_le_card hsub_inter).trans hcard
      have ih' := ih hl' hchain_app.1 hnd_app.1 hhead' hcard'
      have hlast : (l' ++ [w]).getLast hne = w := List.getLast_concat
      have hyvw : sol.y v w = 1 := hvw.2.2.2
      have hxv : sol.x v (modeOfCompact hsol v) = 1 := x_modeOfCompact_eq_one hsol v
      by_cases hvD : v ∈ D
      · have hinter : D ∩ (l' ++ [w]).dropLast.toFinset = insert v (D ∩ l'.dropLast.toFinset) := by
          rw [hdrop]; ext x; simp [Finset.mem_inter, Finset.mem_insert, hvD]
        have hv_not_inter : v ∉ D ∩ l'.dropLast.toFinset := fun h ↦
          hv_not (Finset.mem_inter.mp h).2
        have hcard_eq : (D ∩ (l' ++ [w]).dropLast.toFinset).card =
            (D ∩ l'.dropLast.toFinset).card + 1 := by
          rw [hinter, Finset.card_insert_of_notMem hv_not_inter]
        let γ : Fin inst.gamma := ⟨(D ∩ l'.dropLast.toFinset).card, by omega⟩
        have hbig := hsol.bigM_dev v w (modeOfCompact hsol v) γ
        rw [hyvw, hxv, sub_self, mul_zero, sub_zero, mul_one] at hbig
        have hS_eq : sol.S ((l' ++ [w]).getLast hne)
            ⟨(D ∩ (l' ++ [w]).dropLast.toFinset).card, Nat.lt_succ_of_le hcard⟩ =
            sol.S w γ.succ := by
          rw [hlast]; congr 1; exact Fin.ext hcard_eq
        rw [hS_eq, hinter, hdrop, Finset.sum_insert hv_not, Finset.sum_insert hv_not_inter]
        have hcast : sol.S (l'.getLast hl')
            ⟨(D ∩ l'.dropLast.toFinset).card, Nat.lt_succ_of_le hcard'⟩ =
            sol.S v γ.castSucc := rfl
        rw [hcast] at ih'
        linarith
      · have hinter : D ∩ (l' ++ [w]).dropLast.toFinset = D ∩ l'.dropLast.toFinset := by
          rw [hdrop]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hxD, hx⟩ ↦ ⟨hxD, hx.resolve_left fun h ↦ hvD (h ▸ hxD)⟩,
            fun ⟨hxD, hx⟩ ↦ ⟨hxD, Or.inr hx⟩⟩
        have hcard_eq : (D ∩ (l' ++ [w]).dropLast.toFinset).card =
            (D ∩ l'.dropLast.toFinset).card := by rw [hinter]
        let γ : Fin (inst.gamma + 1) :=
          ⟨(D ∩ l'.dropLast.toFinset).card, Nat.lt_succ_of_le hcard'⟩
        have hbig := hsol.bigM_nom v w (modeOfCompact hsol v) γ
        rw [hyvw, hxv, sub_self, mul_zero, sub_zero, mul_one] at hbig
        have hS_eq : sol.S ((l' ++ [w]).getLast hne)
            ⟨(D ∩ (l' ++ [w]).dropLast.toFinset).card, Nat.lt_succ_of_le hcard⟩ =
            sol.S w γ := by
          rw [hlast]; congr 1; exact Fin.ext hcard_eq
        rw [hS_eq, hinter, hdrop, Finset.sum_insert hv_not]
        have hcast : sol.S (l'.getLast hl')
            ⟨(D ∩ l'.dropLast.toFinset).card, Nat.lt_succ_of_le hcard'⟩ =
            sol.S v γ := rfl
        rw [hcast] at ih'
        linarith

private lemma S_sink_mono_level {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (hsol : IsCompactFeasibleMinimal inst sol) {c₁ c₂ : ℕ} (hc₁₂ : c₁ ≤ c₂)
    (hc₂ : c₂ ≤ inst.gamma) :
    sol.S inst.sink ⟨c₁, Nat.lt_succ_of_le (hc₁₂.trans hc₂)⟩ ≤
      sol.S inst.sink ⟨c₂, Nat.lt_succ_of_le hc₂⟩ := by
  have hsucc : ∀ (c : ℕ) (hc : c < inst.gamma),
      sol.S inst.sink ⟨c, Nat.lt_succ_of_le hc.le⟩ ≤
        sol.S inst.sink ⟨c + 1, Nat.succ_lt_succ hc⟩ := by
    intro c hc
    let m := modeOfCompact hsol
    have hbig := hsol.bigM_dev inst.sink inst.sink (m inst.sink) ⟨c, hc⟩
    rw [hsol.y_sink_sink, x_modeOfCompact_eq_one hsol inst.sink, inst.dBar_sink_eq,
      inst.dHat_sink_eq] at hbig
    norm_num at hbig
    exact hbig
  induction c₂ with
  | zero =>
    have hc₁0 : c₁ = 0 := Nat.eq_zero_of_le_zero hc₁₂
    subst hc₁0; exact le_rfl
  | succ c₂ ih =>
    rcases Nat.eq_or_lt_of_le hc₁₂ with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hc₂)).trans (hsucc c₂ hc₂)

/-- **Compact formulation soundness (minimal/core)**: for any `IsCompactFeasibleMinimal`
solution `sol`, the worst-case makespan of `(modeOfCompact hsol, selectionOfCompact inst sol)` is at
most `sol.S inst.sink ⟨inst.gamma, _⟩`. -/
theorem worstCaseMakespan_le_of_isCompactFeasibleMinimal {inst : MRCPSPInstance}
    {sol : CompactSolution inst} (hsol : IsCompactFeasibleMinimal inst sol) :
    worstCaseMakespan inst (modeOfCompact hsol) (selectionOfCompact inst sol) ≤
      sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ := by
  let m := modeOfCompact hsol
  let X := selectionOfCompact inst sol
  have hacyc : (extNetwork inst X).IsAcyclic :=
    (isSufficientSelection_of_isCompactFeasibleMinimal hsol).isAcyclic
  obtain ⟨⟨P, D, hDsub, hDcard, hmk⟩, -⟩ := worstCaseMakespan_eq_isGreatest_path_binary inst m hacyc
  rw [hmk]
  have hext : extNetwork inst X = digraphOfCompact inst sol := extNetwork_selectionOfCompact hsol
  have hchain : P.vertices.IsChain (digraphOfCompact inst sol).Adj := by
    rw [← hext]; exact P.isChain
  have hinter : D ∩ P.vertices.dropLast.toFinset = D := by
    rw [← DirectedPath.tailVertices_def]
    exact Finset.inter_eq_left.mpr hDsub
  have hcard' : (D ∩ P.vertices.dropLast.toFinset).card ≤ inst.gamma := by rwa [hinter]
  have hle := sum_chain_budget_le_S hsol D P.vertices P.nonempty hchain P.nodup P.head_eq hcard'
  have hS_eq : sol.S (P.vertices.getLast P.nonempty)
      ⟨(D ∩ P.vertices.dropLast.toFinset).card, Nat.lt_succ_of_le hcard'⟩ =
      sol.S inst.sink ⟨D.card, Nat.lt_succ_of_le hDcard⟩ := by
    rw [P.getLast_eq]; congr 1; exact Fin.ext (by dsimp only; rw [hinter])
  have hsum_eq : ∑ i ∈ P.vertices.dropLast.toFinset, inst.dBar i (m i) +
      ∑ i ∈ D ∩ P.vertices.dropLast.toFinset, inst.dHat i (m i) =
      ∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i) := by
    rw [DirectedPath.tailVertices_def, hinter]
  rw [hS_eq, hsum_eq] at hle
  exact hle.trans (S_sink_mono_level hsol hDcard le_rfl)

/-- Every `IsCompactFeasibleMinimal` solution yields an upper bound `robustMRCPSPOpt inst ≤
sol.S inst.sink ⟨inst.gamma, _⟩`. -/
theorem robustMRCPSPOpt_le_of_isCompactFeasibleMinimal {inst : MRCPSPInstance}
    {sol : CompactSolution inst} (hsol : IsCompactFeasibleMinimal inst sol) :
    robustMRCPSPOpt inst ≤ sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ := by
  have hopt_le : robustMRCPSPOpt inst ≤
      worstCaseMakespan inst (modeOfCompact hsol) (selectionOfCompact inst sol) := by
    rw [robustMRCPSPOpt_def]
    refine csInf_le ⟨0, ?_⟩ ⟨modeOfCompact hsol, selectionOfCompact inst sol,
      isNonRenewableFeasible_modeOfCompact hsol,
      isSufficientSelection_of_isCompactFeasibleMinimal hsol, rfl⟩
    rintro _ ⟨m', X', -, hX', rfl⟩
    exact worstCaseMakespan_nonneg inst m' hX'.isAcyclic
  exact hopt_le.trans (worstCaseMakespan_le_of_isCompactFeasibleMinimal hsol)

/-- Every `IsCompactFeasibleCore` solution yields an upper bound `robustMRCPSPOpt inst ≤
sol.S inst.sink ⟨inst.gamma, _⟩`. -/
theorem robustMRCPSPOpt_le_of_isCompactFeasibleCore {inst : MRCPSPInstance}
    {sol : CompactSolution inst} (hsol : IsCompactFeasibleCore inst sol) :
    robustMRCPSPOpt inst ≤ sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ :=
  robustMRCPSPOpt_le_of_isCompactFeasibleMinimal hsol.toMinimal

/-- Every `IsCompactFeasible` solution yields an upper bound `robustMRCPSPOpt inst ≤
sol.S inst.sink ⟨inst.gamma, _⟩`. -/
theorem robustMRCPSPOpt_le_of_isCompactFeasible {inst : MRCPSPInstance}
    {sol : CompactSolution inst} (hsol : IsCompactFeasible inst sol) :
    robustMRCPSPOpt inst ≤ sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ :=
  robustMRCPSPOpt_le_of_isCompactFeasibleMinimal hsol.toMinimal

end Soundness

section Completeness

private def pathVal (inst : MRCPSPInstance) (dBar dHat : Fin (inst.numActivities + 2) → ℝ)
    {G : Digraph (Fin (inst.numActivities + 2))} {v : Fin (inst.numActivities + 2)}
    (P : DirectedPath G inst.source v) (D : Finset (Fin (inst.numActivities + 2))) : ℝ :=
  ∑ i ∈ P.tailVertices, dBar i + ∑ i ∈ D, dHat i

private def pathSet (inst : MRCPSPInstance) (G : Digraph (Fin (inst.numActivities + 2)))
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    (v : Fin (inst.numActivities + 2)) : Set ℝ :=
  {t : ℝ | ∃ (P : DirectedPath G inst.source v) (D : Finset (Fin (inst.numActivities + 2))),
    D ⊆ P.tailVertices ∧ D.card ≤ c ∧ t = pathVal inst dBar dHat P D}

private noncomputable def pathDP (inst : MRCPSPInstance)
    (G : Digraph (Fin (inst.numActivities + 2)))
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    (v : Fin (inst.numActivities + 2)) : ℝ :=
  sSup (pathSet inst G dBar dHat c v)

private lemma pathSet_nonempty (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    (v : Fin (inst.numActivities + 2)) :
    (pathSet inst G dBar dHat c v).Nonempty := by
  have htr : ReflTransGen G.Adj inst.source v := by
    by_cases hv : v = inst.source
    · subst hv; exact .refl
    · exact (Relation.TransGen.mono hEG _ _ (inst.source_reach hv)).to_reflTransGen
  obtain ⟨P⟩ := DirectedPath.exists_of_reflTransGen hG htr
  exact ⟨pathVal inst dBar dHat P ∅, P, ∅, Finset.empty_subset _, Nat.zero_le _, rfl⟩

private lemma pathSet_finite (inst : MRCPSPInstance)
    (G : Digraph (Fin (inst.numActivities + 2)))
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    (v : Fin (inst.numActivities + 2)) :
    (pathSet inst G dBar dHat c v).Finite := by
  let F : Set (DirectedPath G inst.source v × Finset (Fin (inst.numActivities + 2))) :=
    {p | p.2 ⊆ p.1.tailVertices ∧ p.2.card ≤ c}
  have hF : Set.Finite F := Set.toFinite F
  have hsub : pathSet inst G dBar dHat c v ⊆
      (fun p : DirectedPath G inst.source v × Finset (Fin (inst.numActivities + 2)) ↦
        pathVal inst dBar dHat p.1 p.2) '' F := by
    rintro t ⟨P, D, hDS, hDc, rfl⟩
    exact ⟨(P, D), ⟨hDS, hDc⟩, rfl⟩
  exact (hF.image _).subset hsub

private lemma pathDP_isGreatest (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    (v : Fin (inst.numActivities + 2)) :
    IsGreatest (pathSet inst G dBar dHat c v) (pathDP inst G dBar dHat c v) := by
  classical
  have hne := pathSet_nonempty inst hEG hG dBar dHat c v
  have hfin := pathSet_finite inst G dBar dHat c v
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image (Set.Finite.toFinset hfin) id (by simpa using hne)
  rw [Set.Finite.mem_toFinset] at hM_mem
  have hM_le : ∀ x ∈ pathSet inst G dBar dHat c v, x ≤ M := fun x hx ↦
    hM_max x ((Set.Finite.mem_toFinset hfin).mpr hx)
  have hsup : pathDP inst G dBar dHat c v = M := by
    rw [pathDP]
    exact le_antisymm (csSup_le hne hM_le) (le_csSup hfin.bddAbove hM_mem)
  rw [hsup]
  exact ⟨hM_mem, hM_le⟩

private lemma tailVertices_self_eq_empty {V : Type*} [DecidableEq V] {G : Digraph V} {v : V}
    (P : DirectedPath G v v) : P.tailVertices = ∅ := by
  rw [DirectedPath.tailVertices_def, List.toFinset_eq_empty_iff]
  by_contra hne
  have hsplit : P.vertices.dropLast ++ [v] = P.vertices := by
    conv_rhs => rw [← List.dropLast_append_getLast P.nonempty]
    rw [P.getLast_eq]
  have hh : (P.vertices.dropLast ++ [v]).head (List.append_ne_nil_of_left_ne_nil hne [v]) =
      P.vertices.dropLast.head hne := List.head_append_of_ne_nil hne
  have hhead' :
      (P.vertices.dropLast ++ [v]).head (List.append_ne_nil_of_left_ne_nil hne [v]) = v := by
    simp only [hsplit, P.head_eq]
  have hv_mem : v ∈ P.tailVertices := by
    rw [DirectedPath.tailVertices_def, List.mem_toFinset]
    exact @Eq.subst V (fun x ↦ x ∈ P.vertices.dropLast) _ _ (hh.symm.trans hhead')
      (List.head_mem hne)
  exact P.target_notMem_tailVertices hv_mem

private lemma pathDP_source_eq_zero (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ) :
    pathDP inst G dBar dHat c inst.source = 0 := by
  obtain ⟨⟨P, D, hDS, -, heq⟩, -⟩ := pathDP_isGreatest inst hEG hG dBar dHat c inst.source
  have hP0 : P.tailVertices = ∅ := tailVertices_self_eq_empty P
  have hD0 : D = ∅ := Finset.subset_empty.mp (hP0 ▸ hDS)
  rw [heq, pathVal, hP0, hD0]
  simp

private lemma pathDP_nonneg (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    {dBar dHat : Fin (inst.numActivities + 2) → ℝ} (hdBar : ∀ i, 0 ≤ dBar i)
    (hdHat : ∀ i, 0 ≤ dHat i) (c : ℕ) (v : Fin (inst.numActivities + 2)) :
    0 ≤ pathDP inst G dBar dHat c v := by
  obtain ⟨⟨P, D, -, -, heq⟩, -⟩ := pathDP_isGreatest inst hEG hG dBar dHat c v
  rw [heq, pathVal]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hdBar i) (Finset.sum_nonneg fun i _ ↦ hdHat i)

private lemma pathDP_mono_budget (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (v : Fin (inst.numActivities + 2)) :
    pathDP inst G dBar dHat c₁ v ≤ pathDP inst G dBar dHat c₂ v := by
  obtain ⟨⟨P, D, hDS, hDc, heq⟩, -⟩ := pathDP_isGreatest inst hEG hG dBar dHat c₁ v
  rw [heq]
  exact (pathDP_isGreatest inst hEG hG dBar dHat c₂ v).2 ⟨P, D, hDS, hDc.trans hc, rfl⟩

private lemma pathDP_adj_nom (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    {u v : Fin (inst.numActivities + 2)} (huv : G.Adj u v) :
    pathDP inst G dBar dHat c u + dBar u ≤ pathDP inst G dBar dHat c v := by
  obtain ⟨⟨P, D, hDS, hDc, heq⟩, -⟩ := pathDP_isGreatest inst hEG hG dBar dHat c u
  have hv_not : v ∉ P.vertices := fun hv ↦ hG v (.tail' (P.reflTransGen_to_target hv) huv)
  let P' := P.snoc v huv hv_not
  have hval : pathVal inst dBar dHat P' D = pathVal inst dBar dHat P D + dBar u := by
    rw [pathVal, pathVal, DirectedPath.tailVertices_snoc,
      Finset.sum_insert P.target_notMem_tailVertices]
    ring
  rw [heq, ← hval]
  refine (pathDP_isGreatest inst hEG hG dBar dHat c v).2 ⟨P', D, ?_, hDc, rfl⟩
  rw [DirectedPath.tailVertices_snoc]
  exact hDS.trans (Finset.subset_insert u _)

private lemma pathDP_adj_delay (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    (dBar dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    {u v : Fin (inst.numActivities + 2)} (huv : G.Adj u v) :
    pathDP inst G dBar dHat c u + (dBar u + dHat u) ≤ pathDP inst G dBar dHat (c + 1) v := by
  obtain ⟨⟨P, D, hDS, hDc, heq⟩, -⟩ := pathDP_isGreatest inst hEG hG dBar dHat c u
  have hv_not : v ∉ P.vertices := fun hv ↦ hG v (.tail' (P.reflTransGen_to_target hv) huv)
  let P' := P.snoc v huv hv_not
  have hu_not_D : u ∉ D := fun hu ↦ P.target_notMem_tailVertices (hDS hu)
  have hval : pathVal inst dBar dHat P' (insert u D) =
      pathVal inst dBar dHat P D + (dBar u + dHat u) := by
    rw [pathVal, pathVal, DirectedPath.tailVertices_snoc,
      Finset.sum_insert P.target_notMem_tailVertices, Finset.sum_insert hu_not_D]
    ring
  rw [heq, ← hval]
  refine (pathDP_isGreatest inst hEG hG dBar dHat (c + 1) v).2 ⟨P', insert u D, ?_, ?_, rfl⟩
  · rw [DirectedPath.tailVertices_snoc]
    exact Finset.insert_subset_insert u hDS
  · rw [Finset.card_insert_of_notMem hu_not_D]
    exact Nat.succ_le_succ hDc

private lemma pathDP_transGen_nom (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    {dBar : Fin (inst.numActivities + 2) → ℝ} (hdBar : ∀ i, 0 ≤ dBar i)
    (dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    {i j : Fin (inst.numActivities + 2)} (hij : Relation.TransGen G.Adj i j) :
    pathDP inst G dBar dHat c i + dBar i ≤ pathDP inst G dBar dHat c j := by
  induction hij with
  | single h => exact pathDP_adj_nom inst hEG hG dBar dHat c h
  | @tail w z _ hwz ih =>
    have hstep := pathDP_adj_nom inst hEG hG dBar dHat c hwz
    have h0 : 0 ≤ dBar w := hdBar w
    linarith

private lemma pathDP_transGen_delay (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    {dBar : Fin (inst.numActivities + 2) → ℝ} (hdBar : ∀ i, 0 ≤ dBar i)
    (dHat : Fin (inst.numActivities + 2) → ℝ) (c : ℕ)
    {i j : Fin (inst.numActivities + 2)} (hij : Relation.TransGen G.Adj i j) :
    pathDP inst G dBar dHat c i + (dBar i + dHat i) ≤ pathDP inst G dBar dHat (c + 1) j := by
  induction hij with
  | single h => exact pathDP_adj_delay inst hEG hG dBar dHat c h
  | @tail w z _ hwz ih =>
    have hstep := pathDP_adj_nom inst hEG hG dBar dHat (c + 1) hwz
    have h0 : 0 ≤ dBar w := hdBar w
    linarith

private lemma pathDP_add_worstCase_le_bigN (inst : MRCPSPInstance) (m : ModeSelection inst)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    (c : ℕ) (i : Fin (inst.numActivities + 2)) :
    pathDP inst G (fun v ↦ inst.dBar v (m v)) (fun v ↦ inst.dHat v (m v)) c i +
        (inst.dBar i (m i) + inst.dHat i (m i)) ≤ bigN inst := by
  obtain ⟨⟨P, D, hDS, -, heq⟩, -⟩ := pathDP_isGreatest inst hEG hG
    (fun v ↦ inst.dBar v (m v)) (fun v ↦ inst.dHat v (m v)) c i
  rw [heq, pathVal]
  exact sum_path_add_delay_add_extra_le_bigN inst m hDS P.target_notMem_tailVertices

private lemma pathDP_bigM_nom (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    (i j : Fin (inst.numActivities + 2)) (m' : Fin (inst.numModes i)) (γ : Fin (inst.gamma + 1))
    {yVal xVal : ℝ} (hy01 : yVal = 0 ∨ yVal = 1)
    (hy1 : yVal = 1 →
      Relation.TransGen (extNetwork inst X).Adj i j ∨ (i = inst.sink ∧ j = inst.sink))
    (hx : (m' = m i ∧ xVal = 1) ∨ (m' ≠ m i ∧ xVal = 0)) :
    let G := extNetwork inst X
    let dBar : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dBar v (m v)
    let dHat : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dHat v (m v)
    inst.dBar i m' * xVal - bigN inst * (1 - yVal) ≤
      pathDP inst G dBar dHat γ.1 j - pathDP inst G dBar dHat γ.1 i := by
  let G := extNetwork inst X
  let dBar : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dBar v (m v)
  let dHat : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dHat v (m v)
  have hEG : inst.E ≤ G := le_extNetwork inst X
  have hdBar0 : ∀ v, 0 ≤ dBar v := fun v ↦ inst.dBar_nonneg v (m v)
  have hdHat0 : ∀ v, 0 ≤ dHat v := fun v ↦ inst.dHat_nonneg v (m v)
  have hSi := pathDP_add_worstCase_le_bigN inst m hEG hacyc γ.1 i
  have hSj : 0 ≤ pathDP inst G dBar dHat γ.1 j :=
    pathDP_nonneg inst hEG hacyc hdBar0 hdHat0 γ.1 j
  rcases hy01 with rfl | rfl
  · rcases hx with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · have hdH := hdHat0 i
      change pathDP inst G dBar dHat γ.1 i + (dBar i + dHat i) ≤ bigN inst at hSi
      linarith
    · have hdB := hdBar0 i; have hdH := hdHat0 i
      change pathDP inst G dBar dHat γ.1 i + (dBar i + dHat i) ≤ bigN inst at hSi
      linarith
  · rcases hy1 rfl with htr | ⟨rfl, rfl⟩
    · have hdp := pathDP_transGen_nom inst hEG hacyc hdBar0 dHat γ.1 htr
      rcases hx with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ <;> linarith [hdBar0 i]
    · rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [inst.dBar_sink_eq]

private lemma pathDP_bigM_dev (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    (i j : Fin (inst.numActivities + 2)) (m' : Fin (inst.numModes i)) (γ : Fin inst.gamma)
    {yVal xVal : ℝ} (hy01 : yVal = 0 ∨ yVal = 1)
    (hy1 : yVal = 1 →
      Relation.TransGen (extNetwork inst X).Adj i j ∨ (i = inst.sink ∧ j = inst.sink))
    (hx : (m' = m i ∧ xVal = 1) ∨ (m' ≠ m i ∧ xVal = 0)) :
    let G := extNetwork inst X
    let dBar : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dBar v (m v)
    let dHat : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dHat v (m v)
    (inst.dBar i m' + inst.dHat i m') * xVal - bigN inst * (1 - yVal) ≤
      pathDP inst G dBar dHat γ.succ.1 j - pathDP inst G dBar dHat γ.castSucc.1 i := by
  let G := extNetwork inst X
  let dBar : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dBar v (m v)
  let dHat : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dHat v (m v)
  have hEG : inst.E ≤ G := le_extNetwork inst X
  have hdBar0 : ∀ v, 0 ≤ dBar v := fun v ↦ inst.dBar_nonneg v (m v)
  have hdHat0 : ∀ v, 0 ≤ dHat v := fun v ↦ inst.dHat_nonneg v (m v)
  have hSi := pathDP_add_worstCase_le_bigN inst m hEG hacyc γ.1 i
  have hSj : 0 ≤ pathDP inst G dBar dHat (γ.1 + 1) j :=
    pathDP_nonneg inst hEG hacyc hdBar0 hdHat0 (γ.1 + 1) j
  rw [Fin.val_succ, Fin.val_castSucc]
  rcases hy01 with rfl | rfl
  · rcases hx with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · change pathDP inst G dBar dHat γ.1 i + (dBar i + dHat i) ≤ bigN inst at hSi
      linarith
    · have hdB := hdBar0 i; have hdH := hdHat0 i
      change pathDP inst G dBar dHat γ.1 i + (dBar i + dHat i) ≤ bigN inst at hSi
      linarith
  · rcases hy1 rfl with htr | ⟨rfl, rfl⟩
    · have hdp := pathDP_transGen_delay inst hEG hacyc hdBar0 dHat γ.1 htr
      rcases hx with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ <;> linarith [hdBar0 i, hdHat0 i]
    · have hmono : pathDP inst G dBar dHat γ.1 inst.sink ≤
          pathDP inst G dBar dHat (γ.1 + 1) inst.sink :=
        pathDP_mono_budget inst hEG hacyc dBar dHat (by omega) inst.sink
      rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [inst.dBar_sink_eq, inst.dHat_sink_eq]; linarith
      · rw [inst.dBar_sink_eq, inst.dHat_sink_eq]; linarith

/-- **Compact formulation completeness**: every pair `(m, X)` of a non-renewable feasible mode
selection `m` and a sufficient selection `X` lifts to a full `IsCompactFeasible` solution whose
objective value equals `worstCaseMakespan inst m X`. -/
theorem exists_compactFeasible_eq_worstCaseMakespan (inst : MRCPSPInstance)
    (m : ModeSelection inst) (hm : IsNonRenewableFeasible inst m)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : IsSufficientSelection inst m X) :
    ∃ sol : CompactSolution inst,
      IsCompactFeasible inst sol ∧
      sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = worstCaseMakespan inst m X := by
  classical
  let G := extNetwork inst X
  have hEG : inst.E ≤ G := le_extNetwork inst X
  have hacyc : G.IsAcyclic := hX.isAcyclic
  let dBar : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dBar v (m v)
  let dHat : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dHat v (m v)
  let S : Fin (inst.numActivities + 2) → Fin (inst.gamma + 1) → ℝ :=
    fun v γ ↦ pathDP inst G dBar dHat γ.1 v
  let y : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ :=
    fun i j ↦ if Relation.TransGen G.Adj i j ∨ (i = inst.sink ∧ j = inst.sink) then 1 else 0
  let x : ∀ i, Fin (inst.numModes i) → ℝ := fun i m' ↦ if m' = m i then 1 else 0
  have hy_nonneg : ∀ i j, 0 ≤ y i j := fun i j ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hy_imp : ∀ i j, Relation.TransGen G.Adj i j → y i j = 1 := fun i j hij ↦ by
    dsimp only [y]
    split_ifs with h
    · rfl
    · exact (h (Or.inl hij)).elim
  have hf_ex : ∀ k : Fin inst.numRenewable,
      ∃ f : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ,
        IsSingleResourceFlow y inst.source inst.sink (fun i ↦ inst.r i (m i) k) f ∧
        ∀ i j, f i j ≤ min (inst.r i (m i) k) (inst.r j (m j) k) * y i j := by
    intro k
    refine exists_isSingleResourceFlow_of_no_forbidden_antichain_of_imp
      hacyc inst.source_ne_sink
      (fun i hi ↦ Relation.TransGen.mono hEG _ _ (inst.source_reach hi))
      (fun i hi ↦ Relation.TransGen.mono hEG _ _ (inst.reach_sink hi))
      (fun i ↦ inst.r_nonneg i (m i) k) (inst.r_source_eq _ k) (inst.r_sink_eq _ k)
      (fun F hsrc hsnk hanti ↦ ?_) hy_nonneg hy_imp
    have hnotF := hX.not_isForbiddenSet F
    rw [isForbiddenSet_iff] at hnotF
    by_contra hlt; push Not at hlt; exact hnotF ⟨hanti, k, hlt⟩
  let sol : CompactSolution inst := ⟨S, y, fun i j k ↦ (hf_ex k).choose i j, x⟩
  have hsum_mul_x : ∀ i (g : Fin (inst.numModes i) → ℝ),
      ∑ m', g m' * sol.x i m' = g (m i) := fun i g ↦ by simp [sol, x]
  have hy_bin : ∀ i j, sol.y i j = 0 ∨ sol.y i j = 1 := fun i j ↦ by
    dsimp only [sol, y]; split_ifs <;> simp
  have hy_cond : ∀ {i j}, sol.y i j = 1 →
      Relation.TransGen G.Adj i j ∨ (i = inst.sink ∧ j = inst.sink) := by
    intro i j hy1
    dsimp only [sol, y] at hy1
    split_ifs at hy1 with h
    · exact h
    · norm_num at hy1
  have hy_tr : ∀ {i j}, i ≠ j → sol.y i j = 1 → Relation.TransGen G.Adj i j :=
    fun hne hy1 ↦ (hy_cond hy1).resolve_right fun ⟨hi, hj⟩ ↦ hne (hi.trans hj.symm)
  have hx_cases : ∀ {i} (m' : Fin (inst.numModes i)),
      (m' = m i ∧ sol.x i m' = 1) ∨ (m' ≠ m i ∧ sol.x i m' = 0) := by
    intro i m'
    by_cases hm' : m' = m i
    · exact Or.inl ⟨hm', by simp [sol, x, hm']⟩
    · exact Or.inr ⟨hm', by simp [sol, x, hm']⟩
  have hcore : IsCompactFeasibleCore inst sol :=
    { S_source := pathDP_source_eq_zero inst hEG hacyc dBar dHat 0
      bigM_nom := fun i j m' γ ↦
        pathDP_bigM_nom inst m hacyc i j m' γ (hy_bin i j) hy_cond (hx_cases m')
      bigM_dev := fun i j m' γ ↦
        pathDP_bigM_dev inst m hacyc i j m' γ (hy_bin i j) hy_cond (hx_cases m')
      y_E := fun i j hij ↦ hy_imp i j (.single (hEG hij))
      y_sink_sink := by dsimp only [sol, y]; simp
      y_antisym := fun i j hij ↦ by
        rcases hy_bin i j with hy0 | hy1
        · rcases hy_bin j i with h0 | h1 <;> linarith
        · have htr := hy_tr hij.ne hy1
          have hyji0 : sol.y j i = 0 := by
            dsimp only [sol, y]
            split_ifs with h
            · exfalso
              rcases h with htr2 | ⟨hj, hi⟩
              · exact hacyc.not_transGen_symm htr htr2
              · exact hij.ne (hi.trans hj.symm)
            · rfl
          linarith
      f_cap := fun i j k _ _ ↦
        ((hf_ex k).choose_spec.2 i j).trans
          (mul_le_mul_of_nonneg_right (min_r_le_flowCapP inst m i j k) (hy_nonneg i j))
      f_in := fun j k hj ↦ by rw [(hf_ex k).choose_spec.1.inflow_eq j hj, hsum_mul_x]
      f_out := fun i k hi ↦ by rw [(hf_ex k).choose_spec.1.outflow_eq i hi, hsum_mul_x]
      x_sum := fun i ↦ by simp [sol, x]
      nonrenewable := fun k ↦ by
        calc
          ∑ i, ∑ m', inst.r' i m' k * sol.x i m' = ∑ i, inst.r' i (m i) k :=
            Finset.sum_congr rfl fun i _ ↦ hsum_mul_x i _
          _ ≤ inst.R' k := (isNonRenewableFeasible_iff inst m).mp hm k
      S_nonneg := fun i γ ↦
        pathDP_nonneg inst hEG hacyc (fun v ↦ inst.dBar_nonneg v (m v))
          (fun v ↦ inst.dHat_nonneg v (m v)) γ.1 i
      y_binary := hy_bin
      f_nonneg := fun i j k ↦ (hf_ex k).choose_spec.1.nonneg i j
      x_binary := fun i m' ↦ by dsimp only [sol, x]; split_ifs <;> simp }
  have htrans : IsCompactTransitive inst sol := by
    intro i j p hij hjp hip
    rcases hy_bin i p with hyp0 | hyp1 <;> rcases hy_bin p j with hpj0 | hpj1
    · have := hy_nonneg i j; linarith
    · have := hy_nonneg i j; linarith
    · have := hy_nonneg i j; linarith
    · have hij1 : sol.y i j = 1 :=
        hy_imp i j ((hy_tr hip hyp1).trans (hy_tr hjp.symm hpj1))
      linarith
  have hobj : sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = worstCaseMakespan inst m X := by
    rw [worstCaseMakespan_eq_max_path_binary inst m hacyc]; rfl
  exact ⟨sol, ⟨hcore, htrans⟩, hobj⟩

private theorem compactMinimal_nonempty_iff (inst : MRCPSPInstance) :
    (∃ sol : CompactSolution inst, IsCompactFeasibleMinimal inst sol) ↔
      (∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) := by
  constructor
  · rintro ⟨sol, hsol⟩
    exact ⟨modeOfCompact hsol, selectionOfCompact inst sol,
      isNonRenewableFeasible_modeOfCompact hsol,
      isSufficientSelection_of_isCompactFeasibleMinimal hsol⟩
  · rintro ⟨m, X, hm, hX⟩
    obtain ⟨sol, hsol, -⟩ := exists_compactFeasible_eq_worstCaseMakespan inst m hm hX
    exact ⟨sol, hsol.toMinimal⟩

private theorem compactCore_nonempty_iff (inst : MRCPSPInstance) :
    (∃ sol : CompactSolution inst, IsCompactFeasibleCore inst sol) ↔
      (∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) := by
  constructor
  · rintro ⟨sol, hsol⟩
    exact (compactMinimal_nonempty_iff inst).mp ⟨sol, hsol.toMinimal⟩
  · rintro ⟨m, X, hm, hX⟩
    obtain ⟨sol, hsol, -⟩ := exists_compactFeasible_eq_worstCaseMakespan inst m hm hX
    exact ⟨sol, hsol.toCore⟩

private theorem compactFeasible_nonempty_iff (inst : MRCPSPInstance) :
    (∃ sol : CompactSolution inst, IsCompactFeasible inst sol) ↔
      (∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) := by
  constructor
  · rintro ⟨sol, hsol⟩
    exact (compactMinimal_nonempty_iff inst).mp ⟨sol, hsol.toMinimal⟩
  · rintro ⟨m, X, hm, hX⟩
    obtain ⟨sol, hsol, -⟩ := exists_compactFeasible_eq_worstCaseMakespan inst m hm hX
    exact ⟨sol, hsol⟩

private lemma opt_eq_robustMRCPSPOpt_of_pred (inst : MRCPSPInstance)
    (P : CompactSolution inst → Prop)
    (hnonempty : (∃ sol, P sol) ↔
      ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X)
    (hbound : ∀ sol, P sol →
      robustMRCPSPOpt inst ≤ sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩)
    (hsound_nonneg : ∀ sol, P sol → 0 ≤ sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩)
    (hcomplete : ∀ m X, IsNonRenewableFeasible inst m → IsSufficientSelection inst m X →
      ∃ sol, P sol ∧
        sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = worstCaseMakespan inst m X) :
    sInf {t : ℝ | ∃ sol, P sol ∧
      sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t} = robustMRCPSPOpt inst := by
  by_cases hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X
  · have hP_ne : {t : ℝ | ∃ sol, P sol ∧
        sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t}.Nonempty := by
      obtain ⟨sol, hsol⟩ := hnonempty.mpr hfeas
      exact ⟨_, sol, hsol, rfl⟩
    have hrob_ne : {t : ℝ | ∃ m X, IsNonRenewableFeasible inst m ∧
        IsSufficientSelection inst m X ∧ worstCaseMakespan inst m X = t}.Nonempty := by
      obtain ⟨m, X, hm, hX⟩ := hfeas
      exact ⟨_, m, X, hm, hX, rfl⟩
    apply le_antisymm
    · rw [robustMRCPSPOpt_def]
      refine le_csInf hrob_ne ?_
      rintro _ ⟨m, X, hm, hX, rfl⟩
      obtain ⟨sol, hsol, hobj⟩ := hcomplete m X hm hX
      rw [← hobj]
      refine csInf_le ⟨0, ?_⟩ ⟨sol, hsol, rfl⟩
      rintro _ ⟨sol', hsol', rfl⟩
      exact hsound_nonneg sol' hsol'
    · refine le_csInf hP_ne ?_
      rintro _ ⟨sol, hsol, rfl⟩
      exact hbound sol hsol
  · have hno_P : {t : ℝ | ∃ sol, P sol ∧
        sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = t} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨sol, hsol, -⟩
      exact hfeas (hnonempty.mp ⟨sol, hsol⟩)
    have hno_rob : {t : ℝ | ∃ m X, IsNonRenewableFeasible inst m ∧
        IsSufficientSelection inst m X ∧ worstCaseMakespan inst m X = t} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨m, X, hm, hX, -⟩
      exact hfeas ⟨m, X, hm, hX⟩
    rw [robustMRCPSPOpt_def, hno_P, hno_rob]

/-- **Exactness of the compact formulation**: the optimal objective value `compactOpt inst` of the
repaired compact MILP equals the two-stage robust MRCPSP optimum `robustMRCPSPOpt inst`. -/
theorem compactOpt_eq_robustMRCPSPOpt (inst : MRCPSPInstance) :
    compactOpt inst = robustMRCPSPOpt inst := by
  rw [compactOpt_def]
  exact opt_eq_robustMRCPSPOpt_of_pred inst (IsCompactFeasible inst)
    (compactFeasible_nonempty_iff inst)
    (fun _ h ↦ robustMRCPSPOpt_le_of_isCompactFeasible h)
    (fun _ h ↦ h.toMinimal.S_nonneg inst.sink _)
    (fun m X hm hX ↦ exists_compactFeasible_eq_worstCaseMakespan inst m hm hX)

/-- Redundancy of the three-index transitivity cuts: omitting `IsCompactTransitive` leaves the
optimal objective value unchanged (`compactCoreOpt inst = compactOpt inst`). -/
theorem compactCoreOpt_eq_compactOpt (inst : MRCPSPInstance) :
    compactCoreOpt inst = compactOpt inst := by
  rw [compactOpt_eq_robustMRCPSPOpt, compactCoreOpt_def]
  refine opt_eq_robustMRCPSPOpt_of_pred inst (IsCompactFeasibleCore inst)
    (compactCore_nonempty_iff inst)
    (fun _ h ↦ robustMRCPSPOpt_le_of_isCompactFeasibleCore h)
    (fun _ h ↦ h.S_nonneg inst.sink _)
    (fun m X hm hX ↦ ?_)
  obtain ⟨sol, hsol, hobj⟩ := exists_compactFeasible_eq_worstCaseMakespan inst m hm hX
  exact ⟨sol, hsol.toCore, hobj⟩

/-- Redundancy of both families of transitivity cuts (`y_{ij} + y_{ji} ≤ 1` and
`y_{ij} ≥ y_{ip} + y_{pj} - 1`): omitting both leaves the optimal objective value unchanged
(`compactMinimalOpt inst = compactOpt inst`). -/
theorem compactMinimalOpt_eq_compactOpt (inst : MRCPSPInstance) :
    compactMinimalOpt inst = compactOpt inst := by
  rw [compactOpt_eq_robustMRCPSPOpt, compactMinimalOpt_def]
  refine opt_eq_robustMRCPSPOpt_of_pred inst (IsCompactFeasibleMinimal inst)
    (compactMinimal_nonempty_iff inst)
    (fun _ h ↦ robustMRCPSPOpt_le_of_isCompactFeasibleMinimal h)
    (fun _ h ↦ h.S_nonneg inst.sink _)
    (fun m X hm hX ↦ ?_)
  obtain ⟨sol, hsol, hobj⟩ := exists_compactFeasible_eq_worstCaseMakespan inst m hm hX
  exact ⟨sol, hsol.toMinimal, hobj⟩

/-- Attainment of the compact MILP optimum whenever at least one `IsCompactFeasible` solution
exists. -/
theorem exists_optimal_compactFeasible (inst : MRCPSPInstance)
    (hfeas : ∃ sol, IsCompactFeasible inst sol) :
    ∃ sol, IsCompactFeasible inst sol ∧
      sol.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ = compactOpt inst ∧
      ∀ sol', IsCompactFeasible inst sol' →
        compactOpt inst ≤ sol'.S inst.sink ⟨inst.gamma, Nat.lt_succ_self _⟩ := by
  have hrob_feas := (compactFeasible_nonempty_iff inst).mp hfeas
  obtain ⟨m, X, hm, hX, hmk, -⟩ := exists_optimal_robustMRCPSP inst hrob_feas
  obtain ⟨sol, hsol, hobj⟩ := exists_compactFeasible_eq_worstCaseMakespan inst m hm hX
  refine ⟨sol, hsol, ?_, fun sol' hsol' ↦ ?_⟩
  · rw [hobj, hmk, compactOpt_eq_robustMRCPSPOpt]
  · rw [compactOpt_eq_robustMRCPSPOpt]
    exact robustMRCPSPOpt_le_of_isCompactFeasible hsol'

end Completeness

section ErrataInfeasibility

/-- **Infeasibility of the verbatim printed three-index transitivity equality**: on any instance
with at least one non-dummy activity (`1 ≤ inst.numActivities`), no `CompactSolution` satisfies
`IsCompactFeasibleRaw inst sol`, because for any non-dummy activity `a`, `(i, j, p) = (n + 1, 0, a)`
forces `y_{n+1, a} = 0` and `y_{a, 0} = 0`, whence `y_{n+1, 0} = -1 ∉ {0, 1}`. -/
theorem not_exists_isCompactFeasibleRaw_of_one_le_numActivities (inst : MRCPSPInstance)
    (hn : 1 ≤ inst.numActivities) :
    ¬ ∃ sol : CompactSolution inst, IsCompactFeasibleRaw inst sol := by
  rintro ⟨sol, hraw⟩
  let a : Fin (inst.numActivities + 2) := ⟨1, by omega⟩
  have ha_src : a ≠ inst.source := by
    intro h
    have hval := congrArg Fin.val h
    simp [a, MRCPSPInstance.source_def] at hval
  have ha_snk : a ≠ inst.sink := by
    intro h
    have hval := congrArg Fin.val h
    simp only [a, MRCPSPInstance.sink_def, Fin.val_last] at hval
    omega
  obtain ⟨m_a, hxm_a, -⟩ :=
    exists_unique_binary_mode inst sol hraw.x_binary hraw.x_sum a
  obtain ⟨m_snk, hxm_snk, -⟩ :=
    exists_unique_binary_mode inst sol hraw.x_binary hraw.x_sum inst.sink
  have hE_mono : ∀ {u v : Fin (inst.numActivities + 2)},
      Relation.ReflTransGen inst.E.Adj u v → sol.S u 0 ≤ sol.S v 0 := by
    intro u v huv
    induction huv with
    | refl => exact le_rfl
    | @tail x w _ hxw ih =>
      obtain ⟨m_x, hxm_x, -⟩ :=
        exists_unique_binary_mode inst sol hraw.x_binary hraw.x_sum x
      have hbig := hraw.bigM_nom x w m_x 0
      rw [hraw.y_E x w hxw, hxm_x] at hbig
      have hd0 : 0 ≤ inst.dBar x m_x := inst.dBar_nonneg x m_x
      linarith
  obtain ⟨w, haw, hwsnk⟩ := Relation.TransGen.head'_iff.mp (inst.reach_sink ha_snk)
  have hSaw : sol.S a 0 + inst.dBar a m_a ≤ sol.S w 0 := by
    have hbig := hraw.bigM_nom a w m_a 0
    rw [hraw.y_E a w haw, hxm_a] at hbig
    linarith
  have hSwsnk : sol.S w 0 ≤ sol.S inst.sink 0 := hE_mono hwsnk
  have hd_pos : 0 < inst.dBar a m_a := inst.dBar_pos_nonDummy a ha_src ha_snk m_a
  have hSa_lt_snk : sol.S a 0 < sol.S inst.sink 0 := by linarith
  have hya0 : sol.y a inst.source = 0 := by
    rcases hraw.y_binary a inst.source with h0 | h1
    · exact h0
    · exfalso
      have hbig := hraw.bigM_nom a inst.source m_a 0
      rw [h1, hxm_a, hraw.S_source] at hbig
      have hSa_nonneg : 0 ≤ sol.S a 0 := hraw.S_nonneg a 0
      linarith
  have hysnka : sol.y inst.sink a = 0 := by
    rcases hraw.y_binary inst.sink a with h0 | h1
    · exact h0
    · exfalso
      have hbig := hraw.bigM_nom inst.sink a m_snk 0
      rw [h1, hxm_snk, inst.dBar_sink_eq] at hbig
      linarith
  have htrans := hraw.y_trans_eq inst.sink inst.source a
    inst.sink_ne_source ha_src.symm ha_snk.symm
  rw [hysnka, hya0] at htrans
  rcases hraw.y_binary inst.sink inst.source with h0 | h1 <;> linarith

end ErrataInfeasibility

end Papers.arxiv_2203_06983
