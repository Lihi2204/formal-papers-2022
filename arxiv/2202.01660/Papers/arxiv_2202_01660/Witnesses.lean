module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Markakis, Georgios
   Papasotiropoulos, "On the Complexity of Winner Determination and Strategic Control in
   Conditional Approval Voting", arXiv:2202.01660, https://arxiv.org/abs/2202.01660. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_2202_01660.Approx
public import Papers.arxiv_2202_01660.Defs
public import Papers.arxiv_2202_01660.Elimination
public import Papers.arxiv_2202_01660.Lemma3
public import Papers.arxiv_2202_01660.MinSat
public import Papers.arxiv_2202_01660.OptimalTreewidth
public import Papers.arxiv_2202_01660.TreewidthAlgo

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

This module constructs unconditional, non-degenerate, intended-domain joint-hypothesis witnesses
for every main theorem of `arXiv:2202.01660`, ruling out vacuous hypotheses or degenerate carrier
interpretations:

* `cycle4Profile`: a frustrated 4-cycle conditional approval profile on `4` issues and `2` voters
  with `Δ_i ≤ 1`, global undirected dependency graph isomorphic to `SimpleGraph.cycleGraph 4`
  (exact treewidth `2`, strictly non-acyclic and non-chordal), and `optCost ≥ 1`.
* `witness_theorem1`: instantiates Theorem 1 (`theorem1_approx_msat_unconditional_two`) on
  `cycle4Profile` at `ρ = 8`.
* `witness_theorem2`: instantiates Theorem 2 (`theorem2_cmboundeddegree_ratio`) on
  `degTwoWitnessProfile` (`3` issues, `2` voters, `Δ_i ≤ 2`, `¬InDegreeLe 1`, `optCost ≥ 1`) at
  `k = 2, ρ = 18`.
* `witness_lemma3_claim2`: instantiates Lemma 3 and Claim 2 on `cycle4Profile` eliminating
  issue `3` (`|N(3)| = 2`, Case 3), certifying preservation of `WellFormed`, `InDegreeLe 1`,
  `treewidth ≤ 2`, and exact `optCost`.
* `claim2_literal_same_cost_counterexample`: exhibits a concrete Case-2 profile (`Δ_i ≤ 1`,
  `|N(1)| = 1`) where a suboptimal assignment of `P` has cost `1` while every assignment of
  `elimProfile P 1` has cost `0`, clarifying the literal first sentence of Claim 2 (`cl:sameopt2`).
* `witness_theorem3_cycle4`: instantiates Theorem 3 (`theorem3_opt_correct`) on `cycle4Profile`,
  certifying exact treewidth `2`, `optCost ≥ 1`, and exact optimality of `solveTreewidthTwo`.
-/

public section

namespace Papers.arxiv_2202_01660

open SimpleGraph

/-! ### Frustrated 4-cycle profile (`cycle4Profile`, exact `treewidth = 2`) -/

/-- Concrete 4-issue, 2-voter profile whose global dependency graph is the 4-cycle
`0 → 1 → 2 → 3 → 0` (frustrated on Voter 1 so `optCost ≥ 1`, with symmetry broken by Voter 2).
Its undirected version is isomorphic to `SimpleGraph.cycleGraph 4` and has exact treewidth `2`. -/
def cycle4Profile : Profile :=
  { numIssues := 4
    ballots :=
      [ [ ⟨[3], [([false], false), ([true], true)]⟩,
          ⟨[0], [([false], false), ([true], true)]⟩,
          ⟨[1], [([false], false), ([true], true)]⟩,
          ⟨[2], [([false], true), ([true], false)]⟩ ],
        [ ⟨[], [([], true)]⟩,
          ⟨[], [([], true)]⟩,
          ⟨[], [([], true)]⟩,
          ⟨[], [([], false)]⟩ ] ] }

private theorem cycle4Profile_wellFormed : cycle4Profile.WellFormed := by
  rw [Profile.wellFormed_iff]
  intro b hb
  simp only [cycle4Profile, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> refine ⟨rfl, fun j hj => ?_⟩ <;>
    (simp only [List.length_cons, List.length_nil] at hj; interval_cases j <;> simp [cycle4Profile])

private theorem cycle4Profile_inDegreeLe_one : cycle4Profile.InDegreeLe 1 := by
  rw [Profile.inDegreeLe_iff]
  intro b hb ib hib
  simp only [cycle4Profile, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hib <;>
    rcases hib with rfl | rfl | rfl | rfl <;> decide

private theorem cycle4Profile_globalDepAdj_iff (u v : Fin cycle4Profile.numIssues) :
    cycle4Profile.globalDepAdj u v ↔
      (u.val = 3 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 1) ∨
      (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 3) := by
  rw [Profile.globalDepAdj_iff]
  constructor
  · rintro ⟨b, hb, hv, hu⟩
    simp only [cycle4Profile, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · fin_cases v <;> simp at hu <;> simp [hu]
    · fin_cases v <;> simp at hu
  · intro h
    refine ⟨[⟨[3], [([false], false), ([true], true)]⟩,
      ⟨[0], [([false], false), ([true], true)]⟩,
      ⟨[1], [([false], false), ([true], true)]⟩,
      ⟨[2], [([false], true), ([true], false)]⟩], by simp [cycle4Profile], v.isLt, ?_⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hv' : v = ⟨0, by decide⟩ := Fin.ext hv; subst hv'; rw [hu]; decide
    · have hv' : v = ⟨1, by decide⟩ := Fin.ext hv; subst hv'; rw [hu]; decide
    · have hv' : v = ⟨2, by decide⟩ := Fin.ext hv; subst hv'; rw [hu]; decide
    · have hv' : v = ⟨3, by decide⟩ := Fin.ext hv; subst hv'; rw [hu]; decide

private theorem cycle4Profile_treewidth_eq_two :
    cycle4Profile.globalUndirGraph.treewidth = 2 := by
  have hwf := cycle4Profile_wellFormed
  have hiso : cycle4Profile.globalUndirGraph ≃g SimpleGraph.cycleGraph 4 :=
    { toFun := fun u => ⟨u.val, u.isLt⟩
      invFun := fun u => ⟨u.val, u.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro u v
        change (SimpleGraph.cycleGraph 4).Adj ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩ ↔
          cycle4Profile.globalUndirGraph.Adj u v
        rw [SimpleGraph.cycleGraph_adj, cycle4Profile.globalUndirGraph_adj_iff hwf u v,
          cycle4Profile_globalDepAdj_iff u v, cycle4Profile_globalDepAdj_iff v u]
        fin_cases u <;> fin_cases v <;> decide }
  have hle : ∀ k : ℕ, cycle4Profile.globalUndirGraph.treewidth ≤ k ↔
      (SimpleGraph.cycleGraph 4).treewidth ≤ k := fun k => by
    rw [SimpleGraph.treewidth_le_iff, hiso.hasTreewidthLe_iff, ← SimpleGraph.treewidth_le_iff]
  have h4 := SimpleGraph.treewidth_cycleGraph_four
  have h1 : cycle4Profile.globalUndirGraph.treewidth ≤ 2 := (hle 2).mpr (le_of_eq h4)
  have h2 : ¬(cycle4Profile.globalUndirGraph.treewidth ≤ 1) := by
    rw [hle 1, h4]; omega
  omega

private theorem cycle4Profile_optCost_pos : 1 ≤ cycle4Profile.optCost := by
  obtain ⟨s, hs⟩ := cycle4Profile.exists_optimal
  rw [← hs, Profile.totalDissat_eq_listSum]
  simp only [cycle4Profile, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h1 : 1 ≤ voterDissat
      [⟨[3], [([false], false), ([true], true)]⟩,
       ⟨[0], [([false], false), ([true], true)]⟩,
       ⟨[1], [([false], false), ([true], true)]⟩,
       ⟨[2], [([false], true), ([true], false)]⟩] s := by
    rw [voterDissat_eq_sum]
    change 1 ≤ ∑ j : Fin 4, _
    rw [Fin.sum_univ_four]
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      IssueBallot.isDissatisfied_eq_not_contains, List.getElem_cons_zero, List.getElem_cons_succ,
      List.map_cons, List.map_nil]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> decide
  omega

/-! ### Witness 1: Theorem 1 (`thm:approx-msat`) -/

/-- Non-degenerate joint-hypothesis witness for Theorem 1 (`thm:approx-msat`): `cycle4Profile` has
`4` issues, `2` voters, `Δ_i ≤ 1`, nontrivial cyclic dependencies (`treewidth = 2`), and
`1 ≤ optCost`, satisfying `OPT(P) ≥ n * m / ρ` at `ρ = 8`. -/
theorem witness_theorem1 :
    cycle4Profile.WellFormed ∧
    cycle4Profile.InDegreeLe 1 ∧
    1 ≤ cycle4Profile.optCost ∧
    ((cycle4Profile.numVoters * cycle4Profile.numIssues : ℕ) : ℝ) / (8 : ℝ) ≤
      (cycle4Profile.optCost : ℝ) ∧
    (cycle4Profile.totalDissatList (cmsBoundedDegreeApprox 1 cycle4Profile) : ℝ) ≤
      2 * (1 + (8 : ℝ)) * (cycle4Profile.optCost : ℝ) := by
  have hwf := cycle4Profile_wellFormed
  have hdeg := cycle4Profile_inDegreeLe_one
  have hge1 := cycle4Profile_optCost_pos
  have hnumV : cycle4Profile.numVoters = 2 := rfl
  have hnumI : cycle4Profile.numIssues = 4 := rfl
  have hopt_cond :
      ((cycle4Profile.numVoters * cycle4Profile.numIssues : ℕ) : ℝ) / (8 : ℝ) ≤
        (cycle4Profile.optCost : ℝ) := by
    rw [hnumV, hnumI]
    have hge1' : (1 : ℝ) ≤ (cycle4Profile.optCost : ℝ) := by exact_mod_cast hge1
    linarith
  have happrox :=
    theorem1_approx_msat_unconditional_two (ρ := 8) (by norm_num) hwf hdeg hopt_cond
  exact ⟨hwf, hdeg, hge1, hopt_cond, happrox⟩

/-! ### Witness 2: Theorem 2 (`thm:cmboundeddegree`) on a genuine in-degree-2 profile -/

/-- Concrete 3-issue, 2-voter profile with genuine in-degree `2` dependencies on issue `2`
and conflicting unconditional ballots on issue `0` (forcing `optCost ≥ 1`). -/
def degTwoWitnessProfile : Profile :=
  { numIssues := 3
    ballots :=
      [ [ ⟨[], [([], true)]⟩,
          ⟨[], [([], true)]⟩,
          ⟨[0, 1], [([true, true], true), ([false, false], false)]⟩ ],
        [ ⟨[], [([], false)]⟩,
          ⟨[], [([], true)]⟩,
          ⟨[0, 1], [([true, false], false)]⟩ ] ] }

/-- Non-degenerate joint-hypothesis witness for Theorem 2 (`thm:cmboundeddegree`, `k = 2`):
`degTwoWitnessProfile` is well-formed, satisfies `InDegreeLe 2` and `¬InDegreeLe 1`, has
`optCost ≥ 1`, and satisfies `theorem2_cmboundeddegree_ratio` at `k = 2, ρ = 18`. -/
theorem witness_theorem2 :
    degTwoWitnessProfile.WellFormed ∧
    degTwoWitnessProfile.InDegreeLe 2 ∧
    ¬degTwoWitnessProfile.InDegreeLe 1 ∧
    1 ≤ degTwoWitnessProfile.optCost ∧
    (degTwoWitnessProfile.totalDissatList (cmsBoundedDegreeApprox 2 degTwoWitnessProfile) : ℝ) ≤
      2 * (1 + (18 : ℝ)) * (degTwoWitnessProfile.optCost : ℝ) := by
  have hwf : degTwoWitnessProfile.WellFormed := by
    rw [Profile.wellFormed_iff]
    intro b hb
    simp only [degTwoWitnessProfile, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> refine ⟨rfl, fun j hj => ?_⟩ <;>
      (simp only [List.length_cons, List.length_nil] at hj
       interval_cases j <;> simp [degTwoWitnessProfile])
  have hdeg2 : degTwoWitnessProfile.InDegreeLe 2 := by
    rw [Profile.inDegreeLe_iff]
    intro b hb ib hib
    simp only [degTwoWitnessProfile, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hib <;>
      rcases hib with rfl | rfl | rfl <;> decide
  have hnot1 : ¬degTwoWitnessProfile.InDegreeLe 1 := by
    rw [Profile.inDegreeLe_iff]
    intro h
    have hle := h _ (List.mem_cons_self ..)
      ⟨[0, 1], [([true, true], true), ([false, false], false)]⟩ (by simp)
    simp at hle
  have hge1 : 1 ≤ degTwoWitnessProfile.optCost := by
    obtain ⟨s, hs⟩ := degTwoWitnessProfile.exists_optimal
    rw [← hs, Profile.totalDissat_eq_listSum]
    simp only [degTwoWitnessProfile, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    rw [voterDissat_eq_sum, voterDissat_eq_sum]
    change 1 ≤ (∑ j : Fin 3, _) + ∑ j : Fin 3, _
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two,
      IssueBallot.isDissatisfied_eq_not_contains, List.getElem_cons_zero, List.getElem_cons_succ,
      List.map_cons, List.map_nil]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> decide
  have hopt_cond :
      ((degTwoWitnessProfile.numVoters * degTwoWitnessProfile.numIssues * (2 ^ 2 - 1) : ℕ) : ℝ) /
          (18 : ℝ) ≤ (degTwoWitnessProfile.optCost : ℝ) := by
    have hnumV : degTwoWitnessProfile.numVoters = 2 := rfl
    have hnumI : degTwoWitnessProfile.numIssues = 3 := rfl
    rw [hnumV, hnumI]
    have hge1' : (1 : ℝ) ≤ (degTwoWitnessProfile.optCost : ℝ) := by exact_mod_cast hge1
    linarith
  have happrox :=
    theorem2_cmboundeddegree_ratio (k := 2) (ρ := 18) (by norm_num) hwf hdeg2 hopt_cond
  exact ⟨hwf, hdeg2, hnot1, hge1, happrox⟩

/-! ### Witness 3: Lemma 3 (`lem:basic_positive`) and Claim 2 (`cl:sameopt2`) -/

/-- Non-degenerate Case-3 witness for Lemma 3 and Claim 2: in `cycle4Profile`, issue `3` has
exact undirected degree `2` (`N(3) = {0, 2}`), and `elimProfile cycle4Profile 3` preserves
`WellFormed`, `InDegreeLe 1`, `treewidth ≤ 2`, and exact `optCost`. -/
theorem witness_lemma3_claim2 :
    (undirNeighbors cycle4Profile 3).length = 2 ∧
    (elimProfile cycle4Profile 3).WellFormed ∧
    (elimProfile cycle4Profile 3).InDegreeLe 1 ∧
    (elimProfile cycle4Profile 3).numIssues = 3 ∧
    (elimProfile cycle4Profile 3).globalUndirGraph.treewidth ≤ 2 ∧
    (elimProfile cycle4Profile 3).optCost = cycle4Profile.optCost := by
  have hwf := cycle4Profile_wellFormed
  have hdeg1 := cycle4Profile_inDegreeLe_one
  let y : Fin cycle4Profile.numIssues := ⟨3, by decide⟩
  have hnbr : (undirNeighbors cycle4Profile 3).length = 2 := by
    have hmem_iff : ∀ u : ℕ, u ∈ undirNeighbors cycle4Profile 3 ↔ u = 0 ∨ u = 2 := by
      intro u
      rw [mem_undirNeighbors_iff hwf y u]
      constructor
      · rintro ⟨hu, hadj⟩
        rw [cycle4Profile.globalUndirGraph_adj_iff hwf y ⟨u, hu⟩,
          cycle4Profile_globalDepAdj_iff, cycle4Profile_globalDepAdj_iff] at hadj
        dsimp only [y] at hadj
        omega
      · rintro (rfl | rfl)
        · refine ⟨by decide, (cycle4Profile.globalUndirGraph_adj_iff hwf y ⟨0, by decide⟩).mpr
            (Or.inl ((cycle4Profile_globalDepAdj_iff ..).mpr (Or.inl ⟨rfl, rfl⟩)))⟩
        · refine ⟨by decide, (cycle4Profile.globalUndirGraph_adj_iff hwf y ⟨2, by decide⟩).mpr
            (Or.inr ((cycle4Profile_globalDepAdj_iff ..).mpr
              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
    have hfin : (undirNeighbors cycle4Profile 3).toFinset = {0, 2} := by
      ext u
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, hmem_iff]
    rw [← List.toFinset_card_of_nodup (undirNeighbors_nodup cycle4Profile 3), hfin]
    decide
  have hle2 : (undirNeighbors cycle4Profile 3).length ≤ 2 := by omega
  have hge1 : 1 ≤ (undirNeighbors cycle4Profile 3).length := by omega
  have hclaim2 := claim2_sameopt hwf hdeg1 y hge1 hle2
  have htw := (elimProfile_treewidth_le hwf y hle2).trans (le_of_eq cycle4Profile_treewidth_eq_two)
  exact ⟨hnbr, elimProfile_wellFormed hwf y hle2, elimProfile_inDegreeLe_one hdeg1 3 hle2,
    elimProfile_numIssues hle2, htw, hclaim2.2.2⟩

/-- Concrete 2-issue, 1-voter profile (`Δ_i ≤ 1`, `|N(1)| = 1`, Case 2 of Lemma 3) demonstrating
that an arbitrary suboptimal assignment `s` of `P` need not have a same-cost counterpart in
`elimProfile P 1` (since `elimProfile` minimizes over the eliminated variable `y`). -/
def claim2CounterexampleProfile : Profile :=
  { numIssues := 2
    ballots :=
      [ [ ⟨[], [([], false), ([], true)]⟩,
          ⟨[0], [([false], true), ([true], true)]⟩ ] ] }

/-- Counterexample to the literal first sentence of Claim 2 (`cl:sameopt2`, `main.tex:459-462`):
for `claim2CounterexampleProfile` (well-formed, `Δ_i ≤ 1`, `|N(1)| = 1`), the assignment
`s = (false, false)` has dissatisfaction cost `1`, whereas every assignment `s'` of
`elimProfile claim2CounterexampleProfile 1` has dissatisfaction cost `0`. (The optimal values
still agree: `OPT(P') = OPT(P) = 0`, as established in `claim2_sameopt`.) -/
theorem claim2_literal_same_cost_counterexample :
    claim2CounterexampleProfile.WellFormed ∧
    claim2CounterexampleProfile.InDegreeLe 1 ∧
    (undirNeighbors claim2CounterexampleProfile 1).length = 1 ∧
    claim2CounterexampleProfile.totalDissat (fun _ => false) = 1 ∧
    (∀ s' : ℕ → Bool, (elimProfile claim2CounterexampleProfile 1).totalDissat s' = 0) := by
  have hwf : claim2CounterexampleProfile.WellFormed := by
    rw [Profile.wellFormed_iff]
    intro b hb
    simp only [claim2CounterexampleProfile, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [claim2CounterexampleProfile]
  have hdeg1 : claim2CounterexampleProfile.InDegreeLe 1 := by
    rw [Profile.inDegreeLe_iff]
    intro b hb ib hib
    simp only [claim2CounterexampleProfile, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hib
    rcases hib with rfl | rfl <;> decide
  have hdep_iff : ∀ u v : Fin claim2CounterexampleProfile.numIssues,
      claim2CounterexampleProfile.globalDepAdj u v ↔ u.val = 0 ∧ v.val = 1 := by
    intro u v
    rw [Profile.globalDepAdj_iff]
    constructor
    · rintro ⟨b, hb, hv, hu⟩
      simp only [claim2CounterexampleProfile, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      fin_cases v <;> simp at hu; simp [hu]
    · rintro ⟨hu, hv⟩
      refine ⟨[⟨[], [([], false), ([], true)]⟩, ⟨[0], [([false], true), ([true], true)]⟩],
        by simp [claim2CounterexampleProfile], v.isLt, ?_⟩
      have hv' : v = ⟨1, by decide⟩ := Fin.ext hv
      subst hv'
      rw [hu]
      decide
  let y : Fin claim2CounterexampleProfile.numIssues := ⟨1, by decide⟩
  have hnbr : (undirNeighbors claim2CounterexampleProfile 1).length = 1 := by
    have hmem_iff : ∀ u : ℕ, u ∈ undirNeighbors claim2CounterexampleProfile 1 ↔ u = 0 := by
      intro u
      rw [mem_undirNeighbors_iff hwf y u]
      constructor
      · rintro ⟨hu, hadj⟩
        rw [claim2CounterexampleProfile.globalUndirGraph_adj_iff hwf y ⟨u, hu⟩,
          hdep_iff, hdep_iff] at hadj
        dsimp only [y] at hadj
        omega
      · rintro rfl
        exact ⟨by decide,
          (claim2CounterexampleProfile.globalUndirGraph_adj_iff hwf y ⟨0, by decide⟩).mpr
            (Or.inr ((hdep_iff ..).mpr ⟨rfl, rfl⟩))⟩
    have hfin : (undirNeighbors claim2CounterexampleProfile 1).toFinset = {0} := by
      ext u
      simp only [List.mem_toFinset, Finset.mem_singleton, hmem_iff]
    rw [← List.toFinset_card_of_nodup (undirNeighbors_nodup claim2CounterexampleProfile 1), hfin]
    decide
  have hcost_false : claim2CounterexampleProfile.totalDissat (fun _ => false) = 1 := by
    rw [Profile.totalDissat_eq_listSum]
    simp only [claim2CounterexampleProfile, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    rw [voterDissat_eq_sum]
    change ∑ j : Fin 2, _ = 1
    rw [Fin.sum_univ_two]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one,
      IssueBallot.isDissatisfied_eq_not_contains, List.getElem_cons_zero, List.getElem_cons_succ,
      List.map_cons, List.map_nil]
    decide
  have hall_zero : ∀ s' : ℕ → Bool,
      (elimProfile claim2CounterexampleProfile 1).totalDissat s' = 0 := by
    intro s'
    have hle2 : (undirNeighbors claim2CounterexampleProfile 1).length ≤ 2 := by omega
    have hge1 : 1 ≤ (undirNeighbors claim2CounterexampleProfile 1).length := by omega
    have hwf' := elimProfile_wellFormed hwf y hle2
    have hnum' : (elimProfile claim2CounterexampleProfile 1).numIssues = 1 := by
      rw [elimProfile_numIssues hle2]
      rfl
    let sGood : ℕ → Bool := fun u => if u == 1 then true else s' 0
    have hcongr : (elimProfile claim2CounterexampleProfile 1).totalDissat s' =
        (elimProfile claim2CounterexampleProfile 1).totalDissat (restrictAssign 1 sGood) := by
      refine Profile.totalDissat_congr hwf' fun j hj => ?_
      rw [hnum'] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [restrictAssign_of_lt (by omega) sGood]
      rfl
    have hle : (elimProfile claim2CounterexampleProfile 1).totalDissat (restrictAssign 1 sGood) ≤
        claim2CounterexampleProfile.totalDissat sGood :=
      (claim2_sameopt hwf hdeg1 y hge1 hle2).2.1 sGood
    have hgood_zero : claim2CounterexampleProfile.totalDissat sGood = 0 := by
      rw [Profile.totalDissat_eq_listSum]
      simp only [claim2CounterexampleProfile, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      rw [voterDissat_eq_sum]
      change ∑ j : Fin 2, _ = 0
      rw [Fin.sum_univ_two]
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one,
        IssueBallot.isDissatisfied_eq_not_contains, List.getElem_cons_zero, List.getElem_cons_succ,
        List.map_cons, List.map_nil, sGood]
      cases s' 0 <;> decide
    omega
  exact ⟨hwf, hdeg1, hnbr, hcost_false, hall_zero⟩

/-! ### Witness 4: Theorem 3 (`cor:opt`) on a frustrated 4-cycle (`treewidth = 2`) -/

/-- Non-degenerate intended-domain witness for Theorem 3 (`cor:opt`): `cycle4Profile` is
well-formed, satisfies `Δ_i ≤ 1`, has global undirected dependency graph isomorphic to
`cycleGraph 4` with **exact treewidth `2`** (strictly non-acyclic), has `optCost ≥ 1`, and
`solveTreewidthTwo cycle4Profile` produces an exact optimal outcome of length `4`. -/
theorem witness_theorem3_cycle4 :
    cycle4Profile.WellFormed ∧
    cycle4Profile.InDegreeLe 1 ∧
    cycle4Profile.globalUndirGraph.treewidth = 2 ∧
    1 ≤ cycle4Profile.optCost ∧
    (solveTreewidthTwo cycle4Profile).length = 4 ∧
    cycle4Profile.totalDissatList (solveTreewidthTwo cycle4Profile) = cycle4Profile.optCost := by
  have hwf := cycle4Profile_wellFormed
  have hdeg1 := cycle4Profile_inDegreeLe_one
  have htw := cycle4Profile_treewidth_eq_two
  have hge1 := cycle4Profile_optCost_pos
  have hcor := theorem3_opt_correct hwf hdeg1 (le_of_eq htw)
  exact ⟨hwf, hdeg1, htw, hge1, hcor.1, hcor.2⟩

end Papers.arxiv_2202_01660
