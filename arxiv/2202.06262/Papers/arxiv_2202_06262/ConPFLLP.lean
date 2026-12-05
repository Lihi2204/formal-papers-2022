module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Neelima Gupta, "Locating
   Charging Stations: Connected, Capacitated and Prize- Collecting", arXiv:2202.06262,
   https://arxiv.org/abs/2202.06262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2202_06262.Defs
public import Papers.arxiv_2202_06262.Steiner

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# LP Rounding for Connected Prize-Collecting Facility Location (Section 4: Lemma 1 & Theorem 4)

Formalizes Section 4 (, Lemma 1 , and Theorem 4
) of Dabas and Gupta (`arXiv:2202.06262`): the rooted LP relaxation for
`ConPFL`, exact embedding of integral solutions, attainment of an LP optimum by compactness,
thresholding clients with `z*_j ≥ 1/2`, proportional scaling to a fractional feasible solution of
`ConFL` within factor `2`, and the resulting `2α`-approximation for `ConPFL`.

## Main definitions

- `Papers.arxiv_2202_06262.ConPFLLPSol`, `ConPFLLPSol.IsFeasible`, `ConPFLLPSol.cost`:
  rooted LP relaxation (1)–(5) for `ConPFL`.
- `Papers.arxiv_2202_06262.ConFLLPSol`, `ConFLLPSol.IsFeasible`, `ConFLLPSol.cost`:
  rooted LP relaxation (6)–(10) for `ConFL`.
- `Papers.arxiv_2202_06262.ConPFLSolution.toLPSol`: integral-to-LP embedding.
- `Papers.arxiv_2202_06262.thresholdPenaltyClients`,
  `Papers.arxiv_2202_06262.reducedConFLInstance`,
  `Papers.arxiv_2202_06262.roundedConFLLPSol`: Section 4.1–4.2 thresholding and LP rounding.

## Main results

- `Papers.arxiv_2202_06262.ConPFLSolution.toLPSol_isFeasible`,
  `Papers.arxiv_2202_06262.ConPFLSolution.toLPSol_cost`: every integral `ConPFL` solution
  opening `v` is feasible for the rooted LP at `v` with identical cost.
- `Papers.arxiv_2202_06262.exists_optimal_conPFLLP`: unconditional attainment of an optimal
  fractional solution to the rooted `ConPFL` LP via compactness.
- `Papers.arxiv_2202_06262.lemma_fs_confl`: Lemma 1, proving feasibility
  and the factor-`2` cost bound of `roundedConFLLPSol` for `ConFL`.
- `Papers.arxiv_2202_06262.thm_ConPFL`: Theorem 4, establishing a
  `2α`-approximation for `ConPFL` from any LP-based `α`-approximation (`1 ≤ α`) for `ConFL`.
- `Papers.arxiv_2202_06262.counterexample_empty_max_w_prime`: documents why the opening scaling
  `w'_i = min 1 (2 * w*_i)` is needed when the root `v` serves no surviving client.
-/

public section

namespace Papers.arxiv_2202_06262

open SimpleGraph

/-! ### Helper intersection without `DecidableEq` leakage -/

section FilterHelper

variable {V : Type*}

/-- Classical intersection `A ∩ S` of two finsets, avoiding `DecidableEq` parameters in LP
signatures. -/
noncomputable def interFinset (A S : Finset V) : Finset V := by
  classical
  exact A ∩ S

@[simp]
theorem mem_interFinset_iff {A S : Finset V} {x : V} :
    x ∈ interFinset A S ↔ x ∈ A ∧ x ∈ S := by
  classical
  simp [interFinset]

theorem interFinset_subset_left (A S : Finset V) : interFinset A S ⊆ A := by
  intro x hx
  exact (mem_interFinset_iff.1 hx).1

end FilterHelper

/-! ### Rooted LP relaxations for `ConPFL` (Eqs. 1–5) and `ConFL` (Eqs. 6–10) -/

section LPRelaxations

variable {V : Type*}

/-- Fractional solution `ρ = ⟨w, x, y, z⟩` to the rooted `ConPFL` LP relaxation (Section 4,
lines 750–759). -/
@[ext]
structure ConPFLLPSol (V : Type*) where
  /-- Facility opening variables `w_i ∈ [0, 1]`. -/
  w : V → ℝ
  /-- Client-to-facility assignment variables `x_{ij} ∈ [0, 1]`. -/
  x : V → V → ℝ
  /-- Steiner-tree edge variables `y_e ∈ [0, 1]`. -/
  y : Sym2 V → ℝ
  /-- Client penalty variables `z_j ∈ [0, 1]`. -/
  z : V → ℝ

/-- Feasibility for the rooted `ConPFL` LP relaxation at root facility `v` (Eqs. 1–5). -/
structure ConPFLLPSol.IsFeasible [Fintype V] (I : PFLInstance V) (v : V)
    (ρ : ConPFLLPSol V) : Prop where
  /-- Constraint (1): every client is fractionally served or pays penalty (`∑ x_{ij} + z_j = 1`). -/
  assign_add_pen : ∀ j ∈ I.clients, (∑ i ∈ I.facilities, ρ.x i j) + ρ.z j = 1
  /-- Constraint (2): a client is assigned only to open facilities (`x_{ij} ≤ w_i`). -/
  assign_le_open : ∀ i ∈ I.facilities, ∀ j ∈ I.clients, ρ.x i j ≤ ρ.w i
  /-- Constraint (3): the guessed root facility `v` is fully opened (`w_v = 1`). -/
  root_open : ρ.w v = 1
  /-- Constraint (4): cut constraints (`∑_{i ∈ S ∩ ℱ} x_{ij} ≤ ∑_{e ∈ δ(S)} y_e` for `v ∉ S`). -/
  cut_le : ∀ S : Finset V, v ∉ S → ∀ j ∈ I.clients,
    ∑ i ∈ interFinset I.facilities S, ρ.x i j ≤ ∑ e ∈ cutEdges S, ρ.y e
  /-- Relaxation bounds `0 ≤ w_i ≤ 1` for `i ∈ ℱ`. -/
  w_bounds : ∀ i ∈ I.facilities, 0 ≤ ρ.w i ∧ ρ.w i ≤ 1
  /-- Relaxation bounds `0 ≤ x_{ij} ≤ 1` for `i ∈ ℱ, j ∈ 𝒞`. -/
  x_bounds : ∀ i ∈ I.facilities, ∀ j ∈ I.clients, 0 ≤ ρ.x i j ∧ ρ.x i j ≤ 1
  /-- Relaxation bounds `0 ≤ y_e ≤ 1` for `e ∈ E(K_V)`. -/
  y_bounds : ∀ e ∈ completeEdges (V := V), 0 ≤ ρ.y e ∧ ρ.y e ≤ 1
  /-- Relaxation bounds `0 ≤ z_j ≤ 1` for `j ∈ 𝒞`. -/
  z_bounds : ∀ j ∈ I.clients, 0 ≤ ρ.z j ∧ ρ.z j ≤ 1

/-- Objective value of a fractional `ConPFL` LP solution (Section 4, line 750 with facility cost
term `f_i w_i`). -/
noncomputable def ConPFLLPSol.cost [PseudoMetricSpace V] [Fintype V]
    (I : PFLInstance V) (ρ : ConPFLLPSol V) : ℝ :=
  (∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
    (∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j) +
    (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e) +
    (∑ j ∈ I.clients, I.penalty j * ρ.z j)

theorem ConPFLLPSol.cost_eq [PseudoMetricSpace V] [Fintype V]
    (I : PFLInstance V) (ρ : ConPFLLPSol V) :
    ρ.cost I = (∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
      (∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j) +
      (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e) +
      (∑ j ∈ I.clients, I.penalty j * ρ.z j) := by
  rfl

/-- Fractional solution `ρ' = ⟨w', x', y'⟩` to the rooted `ConFL` LP relaxation (LP2,
Section 4.2, lines 771–778). -/
@[ext]
structure ConFLLPSol (V : Type*) where
  /-- Facility opening variables `w'_i ∈ [0, 1]`. -/
  w : V → ℝ
  /-- Client-to-facility assignment variables `x'_{ij} ∈ [0, 1]`. -/
  x : V → V → ℝ
  /-- Steiner-tree edge variables `y'_e ∈ [0, 1]`. -/
  y : Sym2 V → ℝ

/-- Feasibility for the rooted `ConFL` LP relaxation at root facility `v` (Eqs. 6–10). -/
structure ConFLLPSol.IsFeasible [Fintype V] (I : FLInstance V) (v : V)
    (ρ : ConFLLPSol V) : Prop where
  /-- Constraint (6): every client is fully served (`∑_{i ∈ ℱ} x_{ij} = 1`). -/
  assign_sum : ∀ j ∈ I.clients, ∑ i ∈ I.facilities, ρ.x i j = 1
  /-- Constraint (7): a client is assigned only to open facilities (`x_{ij} ≤ w_i`). -/
  assign_le_open : ∀ i ∈ I.facilities, ∀ j ∈ I.clients, ρ.x i j ≤ ρ.w i
  /-- Constraint (8): the root facility `v` is opened (`w_v = 1`). -/
  root_open : ρ.w v = 1
  /-- Constraint (9): cut constraints (`∑_{i ∈ S ∩ ℱ} x_{ij} ≤ ∑_{e ∈ δ(S)} y_e` for `v ∉ S`). -/
  cut_le : ∀ S : Finset V, v ∉ S → ∀ j ∈ I.clients,
    ∑ i ∈ interFinset I.facilities S, ρ.x i j ≤ ∑ e ∈ cutEdges S, ρ.y e
  /-- Relaxation bounds `0 ≤ w_i ≤ 1` for `i ∈ ℱ`. -/
  w_bounds : ∀ i ∈ I.facilities, 0 ≤ ρ.w i ∧ ρ.w i ≤ 1
  /-- Relaxation bounds `0 ≤ x_{ij} ≤ 1` for `i ∈ ℱ, j ∈ 𝒞`. -/
  x_bounds : ∀ i ∈ I.facilities, ∀ j ∈ I.clients, 0 ≤ ρ.x i j ∧ ρ.x i j ≤ 1
  /-- Relaxation bounds `0 ≤ y_e ≤ 1` for `e ∈ E(K_V)`. -/
  y_bounds : ∀ e ∈ completeEdges (V := V), 0 ≤ ρ.y e ∧ ρ.y e ≤ 1

/-- Objective value of a fractional `ConFL` LP solution (LP2, line 771). -/
noncomputable def ConFLLPSol.cost [PseudoMetricSpace V] [Fintype V]
    (I : FLInstance V) (ρ : ConFLLPSol V) : ℝ :=
  (∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
    (∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j) +
    (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e)

theorem ConFLLPSol.cost_eq [PseudoMetricSpace V] [Fintype V]
    (I : FLInstance V) (ρ : ConFLLPSol V) :
    ρ.cost I = (∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
      (∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j) +
      (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e) := by
  rfl

end LPRelaxations

/-! ### Exact embedding of integral `ConPFL` solutions into the rooted LP -/

section IntegralEmbedding

variable {V : Type*}

/-- Canonical `{0, 1}` LP indicator solution associated with an integral `ConPFL` solution. -/
noncomputable def ConPFLSolution.toLPSol (I : PFLInstance V) (S : ConPFLSolution V) :
    ConPFLLPSol V := by
  classical
  exact
    { w := fun i => if i ∈ S.opened then 1 else 0
      x := fun i j => if j ∈ servedClients I.clients S.penaltyClients ∧ S.assign j = i then 1 else 0
      y := fun e => if e ∈ S.tree.edgeSet then 1 else 0
      z := fun j => if j ∈ S.penaltyClients then 1 else 0 }

/-- Every integral feasible `ConPFL` solution opening facility `v` embeds into a feasible
solution of the rooted `ConPFL` LP at `v`. -/
theorem ConPFLSolution.toLPSol_isFeasible [Fintype V] {I : PFLInstance V} {v : V}
    {S : ConPFLSolution V} (hS : S.IsConPFLFeasible I) (hv : v ∈ S.opened) :
    (S.toLPSol I).IsFeasible I v := by
  classical
  unfold ConPFLSolution.toLPSol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    dsimp only
    by_cases hjP : j ∈ S.penaltyClients
    · have hsum : ∑ i ∈ I.facilities,
          (if j ∈ servedClients I.clients S.penaltyClients ∧ S.assign j = i then (1 : ℝ) else 0) =
          0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [mem_servedClients_iff, hjP]
      rw [hsum]
      simp [hjP]
    · have hmem_open : S.assign j ∈ S.opened := hS.toPFL.assign_mem j hj hjP
      have hmem_fac : S.assign j ∈ I.facilities := hS.toPFL.opened_subset hmem_open
      have hserved : j ∈ servedClients I.clients S.penaltyClients :=
        mem_servedClients_iff.2 ⟨hj, hjP⟩
      have hsum : ∑ i ∈ I.facilities,
          (if j ∈ servedClients I.clients S.penaltyClients ∧ S.assign j = i then (1 : ℝ) else 0) =
          1 := by
        rw [Finset.sum_eq_single (S.assign j)]
        · simp [hserved]
        · intro i _ hne
          simp [Ne.symm hne]
        · intro hnot
          exact False.elim (hnot hmem_fac)
      rw [hsum]
      simp [hjP]
  · intro i _ j _
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      obtain ⟨hserv, rfl⟩ := h1
      obtain ⟨hjC, hjP⟩ := mem_servedClients_iff.1 hserv
      exact h2 (hS.toPFL.assign_mem j hjC hjP)
    · norm_num
    · exact le_rfl
  · simp [hv]
  · intro cut hv_not_cut j hj
    dsimp only
    by_cases hjP : j ∈ S.penaltyClients
    · have hlhs : ∑ i ∈ interFinset I.facilities cut,
          (if j ∈ servedClients I.clients S.penaltyClients ∧ S.assign j = i then (1 : ℝ) else 0) =
          0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [mem_servedClients_iff, hjP]
      rw [hlhs]
      exact Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
    · have hmem_open : S.assign j ∈ S.opened := hS.toPFL.assign_mem j hj hjP
      have hmem_fac : S.assign j ∈ I.facilities := hS.toPFL.opened_subset hmem_open
      have hserved : j ∈ servedClients I.clients S.penaltyClients :=
        mem_servedClients_iff.2 ⟨hj, hjP⟩
      by_cases hcut : S.assign j ∈ cut
      · have hlhs : ∑ i ∈ interFinset I.facilities cut,
            (if j ∈ servedClients I.clients S.penaltyClients ∧ S.assign j = i then (1 : ℝ)
             else 0) = 1 := by
          rw [Finset.sum_eq_single (S.assign j)]
          · simp [hserved]
          · intro i _ hne
            simp [Ne.symm hne]
          · intro hnot
            exact False.elim (hnot (mem_interFinset_iff.2 ⟨hmem_fac, hcut⟩))
        rw [hlhs]
        obtain ⟨e, heT, heCut⟩ :=
          exists_cut_edge_of_isSteinerTree hS.isSteinerTree hmem_open hv hcut hv_not_cut
        have h1 : (1 : ℝ) = if e ∈ S.tree.edgeSet then 1 else 0 := by simp [heT]
        calc
          (1 : ℝ) = if e ∈ S.tree.edgeSet then 1 else 0 := h1
          _ ≤ ∑ e' ∈ cutEdges cut, if e' ∈ S.tree.edgeSet then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun e' => if e' ∈ S.tree.edgeSet then (1 : ℝ) else 0)
              (fun e' _ => by split_ifs <;> norm_num) heCut
      · have hlhs : ∑ i ∈ interFinset I.facilities cut,
            (if j ∈ servedClients I.clients S.penaltyClients ∧ S.assign j = i then (1 : ℝ)
             else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hiCut : i ∈ cut := (mem_interFinset_iff.1 hi).2
          have hne : S.assign j ≠ i := fun h => hcut (h ▸ hiCut)
          simp [hne]
        rw [hlhs]
        exact Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
  · intro i _; dsimp only; split_ifs <;> norm_num
  · intro i _ j _; dsimp only; split_ifs <;> norm_num
  · intro e _; dsimp only; split_ifs <;> norm_num
  · intro j _; dsimp only; split_ifs <;> norm_num

/-- The LP objective value of `S.toLPSol I` equals the exact integral `ConPFL` cost `S.cost I`. -/
theorem ConPFLSolution.toLPSol_cost [PseudoMetricSpace V] [Fintype V] {I : PFLInstance V}
    {S : ConPFLSolution V} (hS : S.IsConPFLFeasible I) :
    (S.toLPSol I).cost I = S.cost I := by
  classical
  rw [ConPFLLPSol.cost_eq, ConPFLSolution.cost_eq, PFLSolution.cost_eq,
    facilityCost_eq, serviceCost_eq, penaltyCost_eq, steinerSumCost_eq]
  unfold ConPFLSolution.toLPSol
  dsimp only
  -- Facility opening cost term
  have hfac : (∑ i ∈ I.facilities, I.openCost i * if i ∈ S.opened then 1 else 0) =
      ∑ i ∈ S.opened, I.openCost i := by
    calc
      (∑ i ∈ I.facilities, I.openCost i * if i ∈ S.opened then 1 else 0)
          = ∑ i ∈ I.facilities, if i ∈ S.opened then I.openCost i else 0 := by
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      _ = ∑ i ∈ I.facilities.filter (· ∈ S.opened), I.openCost i := by
        rw [Finset.sum_filter]
      _ = ∑ i ∈ S.opened, I.openCost i := by
        congr 1; ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hi => hS.toPFL.opened_subset hi
  -- Service cost term
  have hserv : (∑ i ∈ I.facilities, ∑ j ∈ I.clients,
      dist i j * if j ∈ servedClients I.clients S.penaltyClients ∧ S.assign j = i then 1 else 0) =
      ∑ j ∈ servedClients I.clients S.penaltyClients, dist (S.assign j) j := by
    rw [Finset.sum_comm]
    calc
      (∑ j ∈ I.clients, ∑ i ∈ I.facilities,
          dist i j *
            if j ∈ servedClients I.clients S.penaltyClients ∧ S.assign j = i then 1 else 0)
          = ∑ j ∈ I.clients,
              if j ∈ servedClients I.clients S.penaltyClients then dist (S.assign j) j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hservj : j ∈ servedClients I.clients S.penaltyClients
        · simp only [hservj, ↓reduceIte]
          have hopen := hS.toPFL.assign_mem j hj (mem_servedClients_iff.1 hservj).2
          have hfacj := hS.toPFL.opened_subset hopen
          rw [Finset.sum_eq_single (S.assign j)]
          · simp
          · intro i _ hne; simp [Ne.symm hne]
          · intro hnot; exact False.elim (hnot hfacj)
        · simp only [hservj, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro i _; simp
      _ = ∑ j ∈ I.clients.filter (· ∈ servedClients I.clients S.penaltyClients),
            dist (S.assign j) j := by
        rw [Finset.sum_filter]
      _ = ∑ j ∈ servedClients I.clients S.penaltyClients, dist (S.assign j) j := by
        congr 1; ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hj => servedClients_subset _ _ hj
  -- Connection cost term
  have hconn : (∑ e ∈ completeEdges (V := V), edgeDist e * if e ∈ S.tree.edgeSet then 1 else 0) =
      ∑ e ∈ steinerEdgeFinset S.tree, edgeDist e := by
    calc
      (∑ e ∈ completeEdges (V := V), edgeDist e * if e ∈ S.tree.edgeSet then 1 else 0)
          = ∑ e ∈ completeEdges (V := V), if e ∈ S.tree.edgeSet then edgeDist e else 0 := by
        apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
      _ = ∑ e ∈ (completeEdges (V := V)).filter (· ∈ S.tree.edgeSet), edgeDist e := by
        rw [Finset.sum_filter]
      _ = ∑ e ∈ steinerEdgeFinset S.tree, edgeDist e := by
        congr 1; ext e
        simp only [Finset.mem_filter, mem_steinerEdgeFinset_iff, and_iff_right_iff_imp]
        intro he
        exact edgeSet_subset_completeEdges S.tree (mem_steinerEdgeFinset_iff.2 he)
  -- Penalty cost term
  have hpen : (∑ j ∈ I.clients, I.penalty j * if j ∈ S.penaltyClients then 1 else 0) =
      ∑ j ∈ S.penaltyClients, I.penalty j := by
    calc
      (∑ j ∈ I.clients, I.penalty j * if j ∈ S.penaltyClients then 1 else 0)
          = ∑ j ∈ I.clients, if j ∈ S.penaltyClients then I.penalty j else 0 := by
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      _ = ∑ j ∈ I.clients.filter (· ∈ S.penaltyClients), I.penalty j := by
        rw [Finset.sum_filter]
      _ = ∑ j ∈ S.penaltyClients, I.penalty j := by
        congr 1; ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hj => hS.toPFL.penalty_subset hj
  linarith

end IntegralEmbedding

/-! ### Compactness and existence of an optimal `ConPFL` LP solution -/

section LPOptimum

variable {V : Type*}

private abbrev LPProd (V : Type*) :=
  (V → ℝ) × (V → V → ℝ) × (Sym2 V → ℝ) × (V → ℝ)

private def toLPProd (ρ : ConPFLLPSol V) : LPProd V :=
  (ρ.w, ρ.x, ρ.y, ρ.z)

private def ofLPProd (p : LPProd V) : ConPFLLPSol V :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

private noncomputable def zeroOutsideLP [Fintype V] (I : PFLInstance V) (ρ : ConPFLLPSol V) :
    ConPFLLPSol V := by
  classical
  exact
    { w := fun i => if i ∈ I.facilities then ρ.w i else 0
      x := fun i j => if i ∈ I.facilities ∧ j ∈ I.clients then ρ.x i j else 0
      y := fun e => if e ∈ completeEdges (V := V) then ρ.y e else 0
      z := fun j => if j ∈ I.clients then ρ.z j else 0 }

private lemma zeroOutsideLP_isFeasible [Fintype V] {I : PFLInstance V} {v : V}
    (hv : v ∈ I.facilities) {ρ : ConPFLLPSol V} (hρ : ρ.IsFeasible I v) :
    (zeroOutsideLP I ρ).IsFeasible I v := by
  classical
  unfold zeroOutsideLP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hsum : (∑ i ∈ I.facilities, if i ∈ I.facilities ∧ j ∈ I.clients then ρ.x i j else 0) =
        ∑ i ∈ I.facilities, ρ.x i j := by
      apply Finset.sum_congr rfl; intro i hi; simp [hi, hj]
    simpa [hj, hsum] using hρ.assign_add_pen j hj
  · intro i hi j hj
    simpa [hi, hj] using hρ.assign_le_open i hi j hj
  · simpa [hv] using hρ.root_open
  · intro S hvS j hj
    have hlhs : (∑ i ∈ interFinset I.facilities S,
          if i ∈ I.facilities ∧ j ∈ I.clients then ρ.x i j else 0) =
        ∑ i ∈ interFinset I.facilities S, ρ.x i j := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [(mem_interFinset_iff.1 hi).1, hj]
    have hrhs : (∑ e ∈ cutEdges S, if e ∈ completeEdges (V := V) then ρ.y e else 0) =
        ∑ e ∈ cutEdges S, ρ.y e := by
      apply Finset.sum_congr rfl
      intro e he
      simp [cutEdges_subset_completeEdges S he]
    rw [hlhs, hrhs]
    exact hρ.cut_le S hvS j hj
  · intro i hi; simpa [hi] using hρ.w_bounds i hi
  · intro i hi j hj; simpa [hi, hj] using hρ.x_bounds i hi j hj
  · intro e he; simpa [he] using hρ.y_bounds e he
  · intro j hj; simpa [hj] using hρ.z_bounds j hj

private lemma zeroOutsideLP_cost [PseudoMetricSpace V] [Fintype V] (I : PFLInstance V)
    (ρ : ConPFLLPSol V) : (zeroOutsideLP I ρ).cost I = ρ.cost I := by
  classical
  rw [ConPFLLPSol.cost_eq, ConPFLLPSol.cost_eq]
  unfold zeroOutsideLP
  dsimp only
  have h1 : (∑ i ∈ I.facilities, I.openCost i * if i ∈ I.facilities then ρ.w i else 0) =
      ∑ i ∈ I.facilities, I.openCost i * ρ.w i :=
    Finset.sum_congr rfl fun i hi => by simp [hi]
  have h2 : (∑ i ∈ I.facilities, ∑ j ∈ I.clients,
        dist i j * if i ∈ I.facilities ∧ j ∈ I.clients then ρ.x i j else 0) =
      ∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by simp [hi, hj]
  have h3 : (∑ e ∈ completeEdges (V := V),
        edgeDist e * if e ∈ completeEdges (V := V) then ρ.y e else 0) =
      ∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e :=
    Finset.sum_congr rfl fun e he => by simp [he]
  have h4 : (∑ j ∈ I.clients, I.penalty j * if j ∈ I.clients then ρ.z j else 0) =
      ∑ j ∈ I.clients, I.penalty j * ρ.z j :=
    Finset.sum_congr rfl fun j hj => by simp [hj]
  linarith

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun x => ∑ i ∈ s, f i x :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert hfa.add hfs using 1
    ext x
    exact Finset.sum_insert ha

/-- Unconditional attainment of an optimal fractional solution `ρ*` to the rooted `ConPFL` LP
at any root facility `v ∈ I.facilities`, proved via compactness of the `[0, 1]`-bounded polytope
under standard Lean axioms. -/
theorem exists_optimal_conPFLLP [PseudoMetricSpace V] [Fintype V] (I : PFLInstance V)
    {v : V} (hv : v ∈ I.facilities) :
    ∃ ρ : ConPFLLPSol V, ρ.IsFeasible I v ∧
      ∀ σ : ConPFLLPSol V, σ.IsFeasible I v → ρ.cost I ≤ σ.cost I := by
  classical
  let Kw : Set (V → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  let Kx : Set (V → V → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  let Ky : Set (Sym2 V → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  let Kz : Set (V → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  let K : Set (LPProd V) := Kw ×ˢ (Kx ×ˢ (Ky ×ˢ Kz))
  have hKw : IsCompact Kw := isCompact_univ_pi fun _ => isCompact_Icc
  have hKx : IsCompact Kx := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hKy : IsCompact Ky := isCompact_univ_pi fun _ => isCompact_Icc
  have hKz : IsCompact Kz := isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact K := hKw.prod (hKx.prod (hKy.prod hKz))
  let F : Set (LPProd V) := K ∩ { p : LPProd V | (ofLPProd p).IsFeasible I v }
  have hcw : ∀ i : V, Continuous (fun p : LPProd V => p.1 i) :=
    fun i => (continuous_apply i).comp continuous_fst
  have hcx : ∀ i j : V, Continuous (fun p : LPProd V => p.2.1 i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp continuous_snd))
  have hcy : ∀ e : Sym2 V, Continuous (fun p : LPProd V => p.2.2.1 e) :=
    fun e => (continuous_apply e).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hcz : ∀ j : V, Continuous (fun p : LPProd V => p.2.2.2 j) :=
    fun j => (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hF_closed : IsClosed F := by
    have hK_closed : IsClosed K := hK.isClosed
    have hFeas_closed : IsClosed { p : LPProd V | (ofLPProd p).IsFeasible I v } := by
      have hset : { p : LPProd V | (ofLPProd p).IsFeasible I v } =
          (⋂ j ∈ I.clients, { p : LPProd V | (∑ i ∈ I.facilities, p.2.1 i j) + p.2.2.2 j = 1 }) ∩
          (⋂ i ∈ I.facilities, ⋂ j ∈ I.clients, { p : LPProd V | p.2.1 i j ≤ p.1 i }) ∩
          { p : LPProd V | p.1 v = 1 } ∩
          (⋂ S : Finset V, ⋂ (_ : v ∉ S), ⋂ j ∈ I.clients,
            { p : LPProd V |
              ∑ i ∈ interFinset I.facilities S, p.2.1 i j ≤ ∑ e ∈ cutEdges S, p.2.2.1 e }) ∩
          (⋂ i ∈ I.facilities, { p : LPProd V | 0 ≤ p.1 i ∧ p.1 i ≤ 1 }) ∩
          (⋂ i ∈ I.facilities, ⋂ j ∈ I.clients,
            { p : LPProd V | 0 ≤ p.2.1 i j ∧ p.2.1 i j ≤ 1 }) ∩
          (⋂ e ∈ completeEdges (V := V),
            { p : LPProd V | 0 ≤ p.2.2.1 e ∧ p.2.2.1 e ≤ 1 }) ∩
          (⋂ j ∈ I.clients, { p : LPProd V | 0 ≤ p.2.2.2 j ∧ p.2.2.2 j ≤ 1 }) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro h
          exact ⟨⟨⟨⟨⟨⟨⟨h.assign_add_pen, h.assign_le_open⟩, h.root_open⟩, h.cut_le⟩,
            h.w_bounds⟩, h.x_bounds⟩, h.y_bounds⟩, h.z_bounds⟩
        · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [hset]
      have h1 : IsClosed (⋂ j ∈ I.clients,
          { p : LPProd V | (∑ i ∈ I.facilities, p.2.1 i j) + p.2.2.2 j = 1 }) :=
        isClosed_biInter fun j _ =>
          isClosed_eq ((continuous_finset_sum_real _ fun i _ => hcx i j).add (hcz j))
            continuous_const
      have h2 : IsClosed (⋂ i ∈ I.facilities, ⋂ j ∈ I.clients,
          { p : LPProd V | p.2.1 i j ≤ p.1 i }) :=
        isClosed_biInter fun i _ => isClosed_biInter fun j _ => isClosed_le (hcx i j) (hcw i)
      have h3 : IsClosed { p : LPProd V | p.1 v = 1 } :=
        isClosed_eq (hcw v) continuous_const
      have h4 : IsClosed (⋂ S : Finset V, ⋂ (_ : v ∉ S), ⋂ j ∈ I.clients,
          { p : LPProd V |
            ∑ i ∈ interFinset I.facilities S, p.2.1 i j ≤ ∑ e ∈ cutEdges S, p.2.2.1 e }) :=
        isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_biInter fun j _ =>
          isClosed_le (continuous_finset_sum_real _ fun i _ => hcx i j)
            (continuous_finset_sum_real _ fun e _ => hcy e)
      have h5 : IsClosed (⋂ i ∈ I.facilities, { p : LPProd V | 0 ≤ p.1 i ∧ p.1 i ≤ 1 }) :=
        isClosed_biInter fun i _ =>
          (isClosed_le continuous_const (hcw i)).inter (isClosed_le (hcw i) continuous_const)
      have h6 : IsClosed (⋂ i ∈ I.facilities, ⋂ j ∈ I.clients,
          { p : LPProd V | 0 ≤ p.2.1 i j ∧ p.2.1 i j ≤ 1 }) :=
        isClosed_biInter fun i _ => isClosed_biInter fun j _ =>
          (isClosed_le continuous_const (hcx i j)).inter
            (isClosed_le (hcx i j) continuous_const)
      have h7 : IsClosed (⋂ e ∈ completeEdges (V := V),
          { p : LPProd V | 0 ≤ p.2.2.1 e ∧ p.2.2.1 e ≤ 1 }) :=
        isClosed_biInter fun e _ =>
          (isClosed_le continuous_const (hcy e)).inter (isClosed_le (hcy e) continuous_const)
      have h8 : IsClosed (⋂ j ∈ I.clients, { p : LPProd V | 0 ≤ p.2.2.2 j ∧ p.2.2.2 j ≤ 1 }) :=
        isClosed_biInter fun j _ =>
          (isClosed_le continuous_const (hcz j)).inter (isClosed_le (hcz j) continuous_const)
      exact ((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter h8
    exact hK_closed.inter hFeas_closed
  have hF_compact : IsCompact F := hK.of_isClosed_subset hF_closed Set.inter_subset_left
  let p0 : LPProd V := (fun i => if i = v then 1 else 0, fun _ _ => 0, fun _ => 0, fun _ => 1)
  have hp0_mem : p0 ∈ F := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun i _ => by dsimp [p0]; split_ifs <;> norm_num,
        fun _ _ _ _ => by dsimp [p0]; norm_num,
        fun _ _ => by dsimp [p0]; norm_num,
        fun _ _ => by dsimp [p0]; norm_num⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j _; simp [ofLPProd, p0]
      · intro i _ j _; dsimp [ofLPProd, p0]; split_ifs <;> norm_num
      · simp [ofLPProd, p0]
      · intro S _ j _; simp [ofLPProd, p0]
      · intro i _; dsimp [ofLPProd, p0]; split_ifs <;> norm_num
      · intro i _ j _; dsimp [ofLPProd, p0]; norm_num
      · intro e _; dsimp [ofLPProd, p0]; norm_num
      · intro j _; dsimp [ofLPProd, p0]; norm_num
  let obj : LPProd V → ℝ := fun p => (ofLPProd p).cost I
  have hobj_cont : Continuous obj := by
    have h1 : Continuous fun p : LPProd V => ∑ i ∈ I.facilities, I.openCost i * p.1 i :=
      continuous_finset_sum_real _ fun i _ => continuous_const.mul (hcw i)
    have h2 : Continuous fun p : LPProd V =>
        ∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * p.2.1 i j :=
      continuous_finset_sum_real _ fun i _ => continuous_finset_sum_real _ fun j _ =>
        continuous_const.mul (hcx i j)
    have h3 : Continuous fun p : LPProd V =>
        ∑ e ∈ completeEdges (V := V), edgeDist e * p.2.2.1 e :=
      continuous_finset_sum_real _ fun e _ => continuous_const.mul (hcy e)
    have h4 : Continuous fun p : LPProd V => ∑ j ∈ I.clients, I.penalty j * p.2.2.2 j :=
      continuous_finset_sum_real _ fun j _ => continuous_const.mul (hcz j)
    exact ((h1.add h2).add h3).add h4
  obtain ⟨pstar, hpstar_mem, hpstar_min⟩ :=
    hF_compact.exists_isMinOn ⟨p0, hp0_mem⟩ hobj_cont.continuousOn
  refine ⟨ofLPProd pstar, hpstar_mem.2, ?_⟩
  intro σ hσ
  let σ0 := zeroOutsideLP I σ
  have hσ0_feas : σ0.IsFeasible I v := zeroOutsideLP_isFeasible hv hσ
  have hσ0_K : toLPProd σ0 ∈ K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i _
      dsimp [toLPProd, σ0, zeroOutsideLP]
      split_ifs with hi
      · exact hσ.w_bounds i hi
      · norm_num
    · intro i _ j _
      dsimp [toLPProd, σ0, zeroOutsideLP]
      split_ifs with hij
      · exact hσ.x_bounds i hij.1 j hij.2
      · norm_num
    · intro e _
      dsimp [toLPProd, σ0, zeroOutsideLP]
      split_ifs with he
      · exact hσ.y_bounds e he
      · norm_num
    · intro j _
      dsimp [toLPProd, σ0, zeroOutsideLP]
      split_ifs with hj
      · exact hσ.z_bounds j hj
      · norm_num
  have hσ0_F : toLPProd σ0 ∈ F := ⟨hσ0_K, hσ0_feas⟩
  have hle : obj pstar ≤ obj (toLPProd σ0) := hpstar_min hσ0_F
  have hof : ofLPProd (toLPProd σ0) = σ0 := rfl
  change (ofLPProd pstar).cost I ≤ (ofLPProd (toLPProd σ0)).cost I at hle
  rw [hof, zeroOutsideLP_cost] at hle
  exact hle

end LPOptimum

/-! ### Thresholding and Lemma 1 -/

section ThresholdAndLemma1

variable {V : Type*}

/-- Thresholded penalty-paying client set `𝒞_p = { j ∈ 𝒞 | z*_j ≥ 1/2 }` (Section 4.1,
line 764). -/
noncomputable def thresholdPenaltyClients (I : PFLInstance V) (ρ : ConPFLLPSol V) : Finset V := by
  classical
  exact I.clients.filter fun j => (1 : ℝ) / 2 ≤ ρ.z j

theorem mem_thresholdPenaltyClients_iff {I : PFLInstance V} {ρ : ConPFLLPSol V} {j : V} :
    j ∈ thresholdPenaltyClients I ρ ↔ j ∈ I.clients ∧ (1 : ℝ) / 2 ≤ ρ.z j := by
  classical
  simp [thresholdPenaltyClients]

theorem thresholdPenaltyClients_subset (I : PFLInstance V) (ρ : ConPFLLPSol V) :
    thresholdPenaltyClients I ρ ⊆ I.clients := by
  intro j hj
  exact (mem_thresholdPenaltyClients_iff.1 hj).1

/-- Penalty cost bound from thresholding (Section 4.1, line 764):
`∑_{j ∈ 𝒞_p} p_j ≤ 2 · ∑_{j ∈ 𝒞_p} p_j z*_j`. -/
theorem thresholdPenalty_cost_le (I : PFLInstance V) (ρ : ConPFLLPSol V) :
    penaltyCost I.penalty (thresholdPenaltyClients I ρ) ≤
      2 * ∑ j ∈ thresholdPenaltyClients I ρ, I.penalty j * ρ.z j := by
  rw [penaltyCost_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hjC, hzj⟩ := mem_thresholdPenaltyClients_iff.1 hj
  have hp : 0 ≤ I.penalty j := I.penalty_nonneg j hjC
  nlinarith

/-- Reduced `ConFL` instance `I_confl` on the remaining clients `𝒞 \ 𝒞_p` (Section 4.2,
line 769). -/
noncomputable def reducedConFLInstance (I : PFLInstance V) (ρ : ConPFLLPSol V) : FLInstance V where
  facilities := I.facilities
  clients := servedClients I.clients (thresholdPenaltyClients I ρ)
  openCost := I.openCost
  openCost_nonneg := I.openCost_nonneg

theorem reducedConFLInstance_facilities (I : PFLInstance V) (ρ : ConPFLLPSol V) :
    (reducedConFLInstance I ρ).facilities = I.facilities := by
  rfl

theorem reducedConFLInstance_clients (I : PFLInstance V) (ρ : ConPFLLPSol V) :
    (reducedConFLInstance I ρ).clients = servedClients I.clients (thresholdPenaltyClients I ρ) := by
  rfl

/-- Scaled fractional `ConFL` LP solution `ρ' = ⟨w', x', y'⟩` for Lemma 1:
- `x'_{ij} = x*_ij / ∑_{i' ∈ ℱ} x*_{i'j}`,
- `w'_i = min 1 (2 · w*_i)`,
- `y'_e = min 1 (2 · y*_e)`. -/
noncomputable def roundedConFLLPSol (I : PFLInstance V) (ρ : ConPFLLPSol V) : ConFLLPSol V where
  w := fun i => min 1 (2 * ρ.w i)
  x := fun i j => ρ.x i j / ∑ i' ∈ I.facilities, ρ.x i' j
  y := fun e => min 1 (2 * ρ.y e)

/-- **Lemma 1**: Given a fractional feasible solution `ρ* = ⟨w*, x*, y*, z*⟩`
to the rooted `ConPFL` LP at `v`, `roundedConFLLPSol I ρ*` is a fractional feasible solution to the
rooted `ConFL` LP (`LP2`) on `I_confl` whose cost is at most
`2 · (∑_{i ∈ ℱ} f_i w*_i + ∑_{i ∈ ℱ} ∑_{j ∈ 𝒞 \ 𝒞_p} c(i, j) x*_{ij} + ∑_e c(e) y*_e)`. -/
theorem lemma_fs_confl [PseudoMetricSpace V] [Fintype V] (I : PFLInstance V) {v : V}
    (ρ : ConPFLLPSol V) (hρ : ρ.IsFeasible I v) :
    let I' := reducedConFLInstance I ρ
    let ρ' := roundedConFLLPSol I ρ
    ρ'.IsFeasible I' v ∧
      ρ'.cost I' ≤
        2 * ((∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
          (∑ i ∈ I.facilities, ∑ j ∈ I'.clients, dist i j * ρ.x i j) +
          (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e)) := by
  dsimp only
  set I' := reducedConFLInstance I ρ
  set ρ' := roundedConFLLPSol I ρ
  -- Every surviving client `j ∈ 𝒞 \ 𝒞_p` has `z*_j < 1/2`, hence `∑_{i ∈ ℱ} x*_{ij} > 1/2`.
  have hsum_gt_half : ∀ j ∈ I'.clients, (1 : ℝ) / 2 < ∑ i ∈ I.facilities, ρ.x i j := by
    intro j hj
    obtain ⟨hjC, hjNotPen⟩ := mem_servedClients_iff.1 hj
    have hz_lt : ρ.z j < (1 : ℝ) / 2 := by
      by_contra hge
      push Not at hge
      exact hjNotPen (mem_thresholdPenaltyClients_iff.2 ⟨hjC, hge⟩)
    have hsum_eq := hρ.assign_add_pen j hjC
    linarith
  have hsum_pos : ∀ j ∈ I'.clients, 0 < ∑ i ∈ I.facilities, ρ.x i j :=
    fun j hj => lt_trans (by norm_num) (hsum_gt_half j hj)
  have hx_le_two : ∀ i ∈ I.facilities, ∀ j ∈ I'.clients, ρ'.x i j ≤ 2 * ρ.x i j := by
    intro i hi j hj
    have hgt := hsum_gt_half j hj
    have hpos := hsum_pos j hj
    have hx0 : 0 ≤ ρ.x i j := (hρ.x_bounds i hi j (servedClients_subset _ _ hj)).1
    dsimp [ρ', roundedConFLLPSol]
    rw [div_le_iff₀ hpos]
    nlinarith
  have hx_nonneg : ∀ i ∈ I.facilities, ∀ j ∈ I'.clients, 0 ≤ ρ'.x i j := by
    intro i hi j hj
    exact div_nonneg (hρ.x_bounds i hi j (servedClients_subset _ _ hj)).1 (hsum_pos j hj).le
  have hassign_sum : ∀ j ∈ I'.clients, ∑ i ∈ I.facilities, ρ'.x i j = 1 := by
    intro j hj
    dsimp [ρ', roundedConFLLPSol]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (hsum_pos j hj))
  have hx_le_one : ∀ i ∈ I.facilities, ∀ j ∈ I'.clients, ρ'.x i j ≤ 1 := by
    intro i hi j hj
    calc
      ρ'.x i j ≤ ∑ i' ∈ I.facilities, ρ'.x i' j :=
        Finset.single_le_sum (fun i' hi' => hx_nonneg i' hi' j hj) hi
      _ = 1 := hassign_sum j hj
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Constraint (6): `∑_{i ∈ ℱ} x'_{ij} = 1`
    exact hassign_sum
  · -- Constraint (7): `x'_{ij} ≤ w'_i`
    intro i hi j hj
    dsimp [ρ', roundedConFLLPSol]
    apply le_min
    · exact hx_le_one i hi j hj
    · calc
        ρ.x i j / ∑ i' ∈ I.facilities, ρ.x i' j ≤ 2 * ρ.x i j := hx_le_two i hi j hj
        _ ≤ 2 * ρ.w i := by
          linarith [hρ.assign_le_open i hi j (servedClients_subset _ _ hj)]
  · -- Constraint (8): `w'_v = 1`
    dsimp [ρ', roundedConFLLPSol]
    rw [hρ.root_open]
    norm_num
  · -- Constraint (9): cut constraints `∑_{i ∈ S ∩ ℱ} x'_{ij} ≤ ∑_{e ∈ δ(S)} y'_e`
    intro S hvS j hj
    have hjC : j ∈ I.clients := servedClients_subset _ _ hj
    by_cases hsat : ∃ e ∈ cutEdges S, (1 : ℝ) ≤ 2 * ρ.y e
    · obtain ⟨e₀, he₀, hge⟩ := hsat
      have hrhs_ge : (1 : ℝ) ≤ ∑ e ∈ cutEdges S, ρ'.y e := by
        have he₀_eq : ρ'.y e₀ = 1 := by
          dsimp [ρ', roundedConFLLPSol]
          exact min_eq_left hge
        calc
          (1 : ℝ) = ρ'.y e₀ := he₀_eq.symm
          _ ≤ ∑ e ∈ cutEdges S, ρ'.y e := by
            apply Finset.single_le_sum _ he₀
            intro e he
            dsimp [ρ', roundedConFLLPSol]
            have hy0 := (hρ.y_bounds e (cutEdges_subset_completeEdges S he)).1
            exact le_min (by norm_num) (by linarith)
      have hlhs_le : ∑ i ∈ interFinset I.facilities S, ρ'.x i j ≤ 1 := by
        calc
          ∑ i ∈ interFinset I.facilities S, ρ'.x i j
              ≤ ∑ i ∈ I.facilities, ρ'.x i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (interFinset_subset_left _ _)
              fun i hi _ => hx_nonneg i hi j hj
          _ = 1 := hassign_sum j hj
      exact hlhs_le.trans hrhs_ge
    · push Not at hsat
      have hrhs_eq : ∑ e ∈ cutEdges S, ρ'.y e = 2 * ∑ e ∈ cutEdges S, ρ.y e := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        dsimp [ρ', roundedConFLLPSol]
        exact min_eq_right (hsat e he).le
      rw [hrhs_eq]
      have hlhs_le : ∑ i ∈ interFinset I.facilities S, ρ'.x i j ≤
          2 * ∑ i ∈ interFinset I.facilities S, ρ.x i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        exact hx_le_two i (mem_interFinset_iff.1 hi).1 j hj
      have hcut := hρ.cut_le S hvS j hjC
      dsimp only [I', reducedConFLInstance]
      linarith
  · -- Bounds on `w'_i`
    intro i hi
    dsimp [ρ', roundedConFLLPSol]
    have hw0 := (hρ.w_bounds i hi).1
    exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  · -- Bounds on `x'_{ij}`
    intro i hi j hj
    exact ⟨hx_nonneg i hi j hj, hx_le_one i hi j hj⟩
  · -- Bounds on `y'_e`
    intro e he
    dsimp [ρ', roundedConFLLPSol]
    have hy0 := (hρ.y_bounds e he).1
    exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  · -- Cost bound
    rw [ConFLLPSol.cost_eq]
    have hfac : ∑ i ∈ I.facilities, I.openCost i * ρ'.w i ≤
        2 * ∑ i ∈ I.facilities, I.openCost i * ρ.w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hf := I.openCost_nonneg i hi
      have hw : ρ'.w i ≤ 2 * ρ.w i := min_le_right _ _
      nlinarith
    have hserv : ∑ i ∈ I.facilities, ∑ j ∈ I'.clients, dist i j * ρ'.x i j ≤
        2 * ∑ i ∈ I.facilities, ∑ j ∈ I'.clients, dist i j * ρ.x i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hd : 0 ≤ dist i j := dist_nonneg
      have hx := hx_le_two i hi j hj
      nlinarith
    have hconn : ∑ e ∈ completeEdges (V := V), edgeDist e * ρ'.y e ≤
        2 * ∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      have hd := edgeDist_nonneg e
      have hy : ρ'.y e ≤ 2 * ρ.y e := min_le_right _ _
      nlinarith
    dsimp only [I', reducedConFLInstance] at hserv ⊢
    linarith

/-- Concrete 2-point witness documenting that in Lemma 1, if the root
facility `v` serves no surviving client (`{ j ∈ 𝒞 \ 𝒞_p | x*_{vj} > 0 } = ∅`), taking an empty
maximum `0` in `w'_v = min(1, w*_v · max_{j : x*_{vj} > 0} (x'_{vj}/x*_{vj}))` produces
`w'_v = 0 ≠ 1`, violating Constraint (8); setting `w'_i = min(1, 2 · w*_i)` repairs this while
preserving all constraints and the factor-`2` cost bound. -/
theorem counterexample_empty_max_w_prime :
    ∃ (I : PFLInstance (Fin 2)) (ρ : ConPFLLPSol (Fin 2)),
      (0 : Fin 2) ∈ I.facilities ∧
      ρ.IsFeasible I 0 ∧
      (∀ j ∈ (reducedConFLInstance I ρ).clients, ρ.x 0 j = 0) ∧
      min (1 : ℝ) (ρ.w 0 * 0) ≠ 1 ∧
      (roundedConFLLPSol I ρ).w 0 = 1 := by
  let I : PFLInstance (Fin 2) :=
    { facilities := {0, 1}
      clients := {1}
      openCost := fun _ => 1
      openCost_nonneg := fun _ _ => by norm_num
      penalty := fun _ => 10
      penalty_nonneg := fun _ _ => by norm_num }
  let ρ : ConPFLLPSol (Fin 2) :=
    { w := fun _ => 1
      x := fun i _ => if i = 1 then 1 else 0
      y := fun _ => 1
      z := fun _ => 0 }
  refine ⟨I, ρ, by simp [I], ?_, ?_, by norm_num [ρ], by norm_num [roundedConFLLPSol, ρ]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp [I, ρ] at hj ⊢
    · intro i _ j _; dsimp [ρ]; split_ifs <;> norm_num
    · rfl
    · intro S h0S j hj
      by_cases h1S : (1 : Fin 2) ∈ S
      · have hcut : s((0 : Fin 2), 1) ∈ cutEdges S :=
          mem_cutEdges_mk_iff.2 (Or.inr ⟨h1S, h0S⟩)
        have hrhs : (1 : ℝ) ≤ ∑ e ∈ cutEdges S, ρ.y e := by
          calc
            (1 : ℝ) = ρ.y s(0, 1) := rfl
            _ ≤ ∑ e ∈ cutEdges S, ρ.y e :=
              Finset.single_le_sum (fun _ _ => by norm_num [ρ]) hcut
        have hlhs : ∑ i ∈ interFinset I.facilities S, ρ.x i j ≤ 1 := by
          have hsub := interFinset_subset_left I.facilities S
          calc
            ∑ i ∈ interFinset I.facilities S, ρ.x i j
                ≤ ∑ i ∈ I.facilities, ρ.x i j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by
                dsimp [ρ]; split_ifs <;> norm_num
            _ = 1 := by simp [I, ρ]
        exact hlhs.trans hrhs
      · have hlhs : ∑ i ∈ interFinset I.facilities S, ρ.x i j = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hiS : i ∈ S := (mem_interFinset_iff.1 hi).2
          have hne : i ≠ 1 := fun h => h1S (h ▸ hiS)
          simp [ρ, hne]
        rw [hlhs]
        exact Finset.sum_nonneg fun _ _ => by norm_num [ρ]
    · intro i _; norm_num [ρ]
    · intro i _ j _; dsimp [ρ]; split_ifs <;> norm_num
    · intro e _; norm_num [ρ]
    · intro j _; norm_num [ρ]
  · intro j _
    simp [ρ]

end ThresholdAndLemma1

/-! ### Theorem 4: `2α`-approximation for `ConPFL` -/

section Theorem4Helpers

variable {V : Type*}

/-- Trivial all-penalty solution for `ConPFL`: opens no facilities (`∅`), pays penalty for all
clients `𝒞`, and uses the empty Steiner tree `⊥`. -/
def allPenaltyConPFLSol (I : PFLInstance V) : ConPFLSolution V where
  opened := ∅
  penaltyClients := I.clients
  assign := id
  tree := ⊥

theorem allPenaltyConPFLSol_isFeasible (I : PFLInstance V) :
    (allPenaltyConPFLSol I).IsConPFLFeasible I := by
  refine ⟨⟨Finset.empty_subset _, Finset.Subset.rfl, ?_⟩, isSteinerTree_bot⟩
  intro j hj hnot
  exact False.elim (hnot hj)

theorem allPenaltyConPFLSol_cost [PseudoMetricSpace V] [Fintype V] (I : PFLInstance V) :
    (allPenaltyConPFLSol I).cost I = penaltyCost I.penalty I.clients := by
  rw [ConPFLSolution.cost_eq, PFLSolution.cost_eq, allPenaltyConPFLSol, facilityCost_eq,
    serviceCost_eq]
  have hemp : servedClients I.clients I.clients = ∅ := by
    ext j
    simp [mem_servedClients_iff]
  simp [hemp]

/-- Lift a `ConFL` solution on the reduced instance `reducedConFLInstance I ρ` back to a `ConPFL`
solution on `I` by paying penalty for `thresholdPenaltyClients I ρ`. -/
noncomputable def liftConFLToConPFL (I : PFLInstance V) (ρ : ConPFLLPSol V)
    (S : ConFLSolution V) : ConPFLSolution V where
  opened := S.opened
  penaltyClients := thresholdPenaltyClients I ρ
  assign := S.assign
  tree := S.tree

theorem liftConFLToConPFL_isFeasible {I : PFLInstance V} {ρ : ConPFLLPSol V}
    {S : ConFLSolution V} (hS : S.IsConFLFeasible (reducedConFLInstance I ρ)) :
    (liftConFLToConPFL I ρ S).IsConPFLFeasible I := by
  refine ⟨⟨hS.toFL.opened_subset, thresholdPenaltyClients_subset I ρ, ?_⟩, hS.isSteinerTree⟩
  intro j hjC hjNotPen
  exact hS.toFL.assign_mem j (mem_servedClients_iff.2 ⟨hjC, hjNotPen⟩)

theorem liftConFLToConPFL_cost [PseudoMetricSpace V] [Fintype V] (I : PFLInstance V)
    (ρ : ConPFLLPSol V) (S : ConFLSolution V) :
    (liftConFLToConPFL I ρ S).cost I =
      S.cost (reducedConFLInstance I ρ) +
        penaltyCost I.penalty (thresholdPenaltyClients I ρ) := by
  rw [ConPFLSolution.cost_eq, PFLSolution.cost_eq, ConFLSolution.cost_eq, FLSolution.cost_eq]
  dsimp [liftConFLToConPFL, reducedConFLInstance]
  ring

end Theorem4Helpers

section Theorem4

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

/-- **Theorem 4**:
Given an LP-based `α`-approximation algorithm (`1 ≤ α`) for rooted `ConFL` — i.e., for every
root facility `v ∈ ℱ` and every client subset `𝒞' ⊆ 𝒞`, it produces a feasible `ConFL` solution
whose cost is at most `α` times the cost of any fractional feasible solution to the rooted `ConFL`
LP (`LP2`) — there exists a feasible `ConPFL` solution (obtained as the minimum-cost solution among
the all-penalty candidate and the thresholded candidates for each guessed root `v ∈ ℱ`) with cost
at most `2α · Cost(opt)` for every feasible `ConPFL` solution `opt`. -/
theorem thm_ConPFL (I : PFLInstance V) {α : ℝ} (hα : 1 ≤ α)
    (solveConFL : ∀ (v : V) (clients' : Finset V), v ∈ I.facilities → clients' ⊆ I.clients →
      ConFLSolution V)
    (hsolve_feas : ∀ (v : V) (clients' : Finset V) (hv : v ∈ I.facilities)
      (hc : clients' ⊆ I.clients),
      (solveConFL v clients' hv hc).IsConFLFeasible
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg })
    (hsolve_approx : ∀ (v : V) (clients' : Finset V) (hv : v ∈ I.facilities)
      (hc : clients' ⊆ I.clients) (ρ' : ConFLLPSol V),
      ρ'.IsFeasible
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } v →
      (solveConFL v clients' hv hc).cost
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } ≤
        α * ρ'.cost
          { facilities := I.facilities
            clients := clients'
            openCost := I.openCost
            openCost_nonneg := I.openCost_nonneg }) :
    ∃ S : ConPFLSolution V, S.IsConPFLFeasible I ∧
      ∀ opt : ConPFLSolution V, opt.IsConPFLFeasible I → S.cost I ≤ 2 * α * opt.cost I := by
  classical
  -- Step 1: Build the candidate `ConPFL` solution for each guessed root `v ∈ I.facilities`.
  have hcand : ∀ v : V, v ∈ I.facilities →
      ∃ S : ConPFLSolution V, S.IsConPFLFeasible I ∧
        ∀ opt : ConPFLSolution V, opt.IsConPFLFeasible I → v ∈ opt.opened →
          S.cost I ≤ 2 * α * opt.cost I := by
    intro v hv
    obtain ⟨ρ, hρ_feas, hρ_opt⟩ := exists_optimal_conPFLLP I hv
    let I' := reducedConFLInstance I ρ
    have hc_sub : I'.clients ⊆ I.clients := servedClients_subset _ _
    let S_confl := solveConFL v I'.clients hv hc_sub
    have hS_confl_feas : S_confl.IsConFLFeasible I' := hsolve_feas v I'.clients hv hc_sub
    let S := liftConFLToConPFL I ρ S_confl
    refine ⟨S, liftConFLToConPFL_isFeasible hS_confl_feas, ?_⟩
    intro opt hopt hv_opt
    -- Lemma 1 gives a feasible LP2 solution within factor 2 of the non-penalty part of `ρ`.
    obtain ⟨hρ'_feas, hρ'_cost⟩ := lemma_fs_confl I ρ hρ_feas
    have hconfl_bound : S_confl.cost I' ≤ α * (roundedConFLLPSol I ρ).cost I' :=
      hsolve_approx v I'.clients hv hc_sub (roundedConFLLPSol I ρ) hρ'_feas
    have hpen_bound : penaltyCost I.penalty (thresholdPenaltyClients I ρ) ≤
        2 * ∑ j ∈ thresholdPenaltyClients I ρ, I.penalty j * ρ.z j :=
      thresholdPenalty_cost_le I ρ
    -- Bound the surviving-client service sum by the full-client service sum.
    have hserv_sub :
        (∑ i ∈ I.facilities, ∑ j ∈ I'.clients, dist i j * ρ.x i j) ≤
        (∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum_of_subset_of_nonneg hc_sub
      intro j hj _
      exact mul_nonneg dist_nonneg (hρ_feas.x_bounds i hi j hj).1
    -- Bound the thresholded penalty sum by the full penalty sum.
    have hpen_sub :
        (∑ j ∈ thresholdPenaltyClients I ρ, I.penalty j * ρ.z j) ≤
        (∑ j ∈ I.clients, I.penalty j * ρ.z j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (thresholdPenaltyClients_subset I ρ)
      intro j hj _
      exact mul_nonneg (I.penalty_nonneg j hj) (hρ_feas.z_bounds j hj).1
    have hpen_nonneg : 0 ≤ ∑ j ∈ thresholdPenaltyClients I ρ, I.penalty j * ρ.z j := by
      apply Finset.sum_nonneg
      intro j hj
      have hjC := thresholdPenaltyClients_subset I ρ hj
      exact mul_nonneg (I.penalty_nonneg j hjC) (hρ_feas.z_bounds j hjC).1
    have hα_nonneg : 0 ≤ α := by linarith
    have hlp_le_opt : ρ.cost I ≤ opt.cost I := by
      rw [← opt.toLPSol_cost hopt]
      exact hρ_opt (opt.toLPSol I) (opt.toLPSol_isFeasible hopt hv_opt)
    have hScost : S.cost I = S_confl.cost I' +
        penaltyCost I.penalty (thresholdPenaltyClients I ρ) :=
      liftConFLToConPFL_cost I ρ S_confl
    have hconfl_2α : S_confl.cost I' ≤
        2 * α * ((∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
          (∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j) +
          (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e)) := by
      calc
        S_confl.cost I' ≤ α * (roundedConFLLPSol I ρ).cost I' := hconfl_bound
        _ ≤ α * (2 * ((∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
              (∑ i ∈ I.facilities, ∑ j ∈ I'.clients, dist i j * ρ.x i j) +
              (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e))) :=
          mul_le_mul_of_nonneg_left hρ'_cost hα_nonneg
        _ ≤ α * (2 * ((∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
              (∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j) +
              (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e))) := by
          apply mul_le_mul_of_nonneg_left _ hα_nonneg
          linarith
        _ = 2 * α * ((∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
              (∑ i ∈ I.facilities, ∑ j ∈ I.clients, dist i j * ρ.x i j) +
              (∑ e ∈ completeEdges (V := V), edgeDist e * ρ.y e)) := by
          ring
    have hpen_2α : penaltyCost I.penalty (thresholdPenaltyClients I ρ) ≤
        2 * α * ∑ j ∈ I.clients, I.penalty j * ρ.z j := by
      calc
        penaltyCost I.penalty (thresholdPenaltyClients I ρ)
            ≤ 2 * ∑ j ∈ thresholdPenaltyClients I ρ, I.penalty j * ρ.z j := hpen_bound
        _ ≤ 2 * α * ∑ j ∈ thresholdPenaltyClients I ρ, I.penalty j * ρ.z j := by nlinarith
        _ ≤ 2 * α * ∑ j ∈ I.clients, I.penalty j * ρ.z j :=
          mul_le_mul_of_nonneg_left hpen_sub (by linarith)
    rw [hScost]
    rw [ConPFLLPSol.cost_eq] at hlp_le_opt
    nlinarith
  -- Step 2: Take the minimum-cost solution over `{allPenaltyConPFLSol I} ∪ {cand v | v ∈ ℱ}`.
  let candFun : Option { v // v ∈ I.facilities } → ConPFLSolution V
    | none => allPenaltyConPFLSol I
    | some ⟨v, hv⟩ => (hcand v hv).choose
  have hcandFun_feas : ∀ k, (candFun k).IsConPFLFeasible I := by
    rintro (rfl | ⟨v, hv⟩)
    · exact allPenaltyConPFLSol_isFeasible I
    · exact (hcand v hv).choose_spec.1
  obtain ⟨kmin, _, hkmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Option { v // v ∈ I.facilities }))
      (fun k => (candFun k).cost I) ⟨none, Finset.mem_univ none⟩
  refine ⟨candFun kmin, hcandFun_feas kmin, ?_⟩
  intro opt hopt
  by_cases hopen : opt.opened.Nonempty
  · obtain ⟨v, hv_opt⟩ := hopen
    have hv_fac : v ∈ I.facilities := hopt.toPFL.opened_subset hv_opt
    have hle_cand : (candFun kmin).cost I ≤ (candFun (some ⟨v, hv_fac⟩)).cost I :=
      hkmin (some ⟨v, hv_fac⟩) (Finset.mem_univ _)
    exact hle_cand.trans ((hcand v hv_fac).choose_spec.2 opt hopt hv_opt)
  · have hemp : opt.opened = ∅ := Finset.not_nonempty_iff_eq_empty.1 hopen
    have hpen_eq : opt.penaltyClients = I.clients := by
      apply Finset.Subset.antisymm hopt.toPFL.penalty_subset
      intro j hjC
      by_contra hjNot
      have hmem := hopt.toPFL.assign_mem j hjC hjNot
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    have hall_le_opt : (allPenaltyConPFLSol I).cost I ≤ opt.cost I := by
      rw [allPenaltyConPFLSol_cost, ConPFLSolution.cost_eq, PFLSolution.cost_eq, hpen_eq]
      have hfac := facilityCost_nonneg fun i hi => I.openCost_nonneg i (hopt.toPFL.opened_subset hi)
      have hserv := serviceCost_nonneg (servedClients I.clients I.clients) opt.assign
      have htree := steinerSumCost_nonneg opt.tree
      linarith
    have hle_none : (candFun kmin).cost I ≤ (allPenaltyConPFLSol I).cost I :=
      hkmin none (Finset.mem_univ _)
    have hopt_nonneg : 0 ≤ opt.cost I := opt.cost_nonneg hopt
    nlinarith

end Theorem4

end Papers.arxiv_2202_06262
