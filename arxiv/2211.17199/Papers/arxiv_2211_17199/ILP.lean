module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_17199.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Integer Linear Program Formulation `ILP-AG-MaxSA-MRM` (Section 5.2 / Appendix B.2)

Formalizes the integer linear program `ILP-AG-MaxSA-MRM` (also referred to as `ILP-MaxSA-AG-MRM`)
presented in Section 5.2(a) (`main.tex:1412-1420`) and Appendix B.2 (`main.tex:2587-2796`) of
Trabelsi, Adiga, Kraus, Ravi, and Rosenkrantz (*Resource Sharing Through Multi-Round Matchings*).

## Main definitions

- `ILPAssignment`: decision variables `(w, z, a, η, s)` for `ILP-AG-MaxSA-MRM`
  (`main.tex:2660-2688`).
- `ILPFeasible`: all linear and `{0, 1}` constraints of `ILP-AG-MaxSA-MRM` (`main.tex:2701-2781`),
  including Equation (1) (`eqn:s-i-ineq`, `main.tex:2776`).
- `ilpObjective`: linear objective `∑_{i=1}^n s_i` (`main.tex:2695-2696`).

## Main results

- `ilp_sat_constraint_iff`: exactness of Equation (1) (`η_i - ρ_i + 1 ≤ k s_i ≤ η_i - ρ_i + k`
  iff `s_i = 1 ↔ ρ_i ≤ η_i`, for `1 ≤ ρ_i ≤ k`, `η_i ≤ k`, `s_i ∈ {0, 1}`).
- `ilp_agMaxSAMRM_iff`: an `AGInstance` with `∀ i, 1 ≤ ρ_i` admits a solution to `AG-MaxSA-MRM`
  with at least `Q` satisfied agents if and only if `ILP-AG-MaxSA-MRM` has a feasible assignment
  of objective value at least `Q`.
- `ilp_agMRM_iff`: specialization to `Q = G.n` for `AG-MRM`.
-/

public section

namespace Papers.arxiv_2211_17199

open Finset

/-! ### `ILP-AG-MaxSA-MRM` variables, constraints, and objective -/

/-- Variable assignment `(w, z, a, η, s)` for `ILP-AG-MaxSA-MRM` (`main.tex:2660-2688`). -/
@[ext]
structure ILPAssignment (G : AGInstance) where
  /-- `w_i^t ∈ {0, 1}`: `1` iff agent `i` removes restriction label `c_i^t`. -/
  w : ∀ i : Fin G.n, Fin (G.numLabels i) → ℕ
  /-- `z_{ij} ∈ {0, 1}`: `1` iff edge `(i, j)` enters the induced compatibility graph. -/
  z : Fin G.n → Fin G.m → ℕ
  /-- `a_{ijr} ∈ {0, 1}`: `1` iff agent `i` is matched to resource `j` in round `r`. -/
  a : Fin G.n → Fin G.m → Fin G.k → ℕ
  /-- `η_i ∈ ℕ`: total number of rounds in which agent `i` is matched. -/
  eta : Fin G.n → ℕ
  /-- `s_i ∈ {0, 1}`: `1` iff agent `i` is satisfied (`η_i ≥ ρ_i`). -/
  s : Fin G.n → ℕ

/-- Linear objective `∑_{i=1}^n s_i` of `ILP-AG-MaxSA-MRM` (`main.tex:2695-2696`). -/
def ilpObjective {G : AGInstance} (sol : ILPAssignment G) : ℕ :=
  ∑ i : Fin G.n, sol.s i

/-- Sum characterization of `ilpObjective`. -/
theorem ilpObjective_eq_sum {G : AGInstance} (sol : ILPAssignment G) :
    ilpObjective sol = ∑ i : Fin G.n, sol.s i := by rfl

/-- Feasibility of an `ILPAssignment G` under all constraints of `ILP-AG-MaxSA-MRM`
(`main.tex:2632-2636, 2701-2781`). -/
structure ILPFeasible (G : AGInstance) (sol : ILPAssignment G) : Prop where
  /-- `w_i^t ∈ {0, 1}` (`main.tex:2779`). -/
  w_binary : ∀ (i : Fin G.n) (t : Fin (G.numLabels i)), sol.w i t = 0 ∨ sol.w i t = 1
  /-- `z_{ij} ∈ {0, 1}` (`main.tex:2779`). -/
  z_binary : ∀ (i : Fin G.n) (j : Fin G.m), sol.z i j = 0 ∨ sol.z i j = 1
  /-- `a_{ijr} ∈ {0, 1}` (`main.tex:2779`). -/
  a_binary : ∀ (i : Fin G.n) (j : Fin G.m) (r : Fin G.k), sol.a i j r = 0 ∨ sol.a i j r = 1
  /-- `s_i ∈ {0, 1}` (`main.tex:2780`). -/
  s_binary : ∀ i : Fin G.n, sol.s i = 0 ∨ sol.s i = 1
  /-- Per-agent budget constraint `∑_t ψ_i^t w_i^t ≤ β_i` (`main.tex:2705-2706`). -/
  budget_le : ∀ i : Fin G.n,
    ∑ t : Fin (G.numLabels i), G.cost i t * (sol.w i t : ℝ) ≤ G.budget i
  /-- Hard-infeasible edges (`(i, j) ∉ E_R`) cannot enter the compatibility graph
  (`main.tex:2632-2636`). -/
  hard_edge_zero : ∀ (i : Fin G.n) (j : Fin G.m), G.edgeInGR (i, j) = false → sol.z i j = 0
  /-- Upper bound `z_{ij} ≤ w_i^t` for every label `c_i^t ∈ Γ_{ij}` (`main.tex:2712`). -/
  edge_upper : ∀ (i : Fin G.n) (j : Fin G.m), G.edgeInGR (i, j) = true →
    ∀ t ∈ G.edgeLabels i j, sol.z i j ≤ sol.w i t
  /-- Lower bound `z_{ij} ≥ (∑_{t ∈ Γ_{ij}} w_i^t) - (|Γ_{ij}| - 1)` when `Γ_{ij} ≠ ∅`
  (`main.tex:2713`). -/
  edge_lower : ∀ (i : Fin G.n) (j : Fin G.m), G.edgeInGR (i, j) = true →
    (G.edgeLabels i j).Nonempty →
    ((∑ t ∈ G.edgeLabels i j, sol.w i t : ℕ) : ℤ) - ((G.edgeLabels i j).card - 1 : ℤ) ≤
      (sol.z i j : ℤ)
  /-- Unlabeled edges (`(i, j) ∈ E_R`, `Γ_{ij} = ∅`) are forced active: `z_{ij} = 1`
  (`main.tex:2726`). -/
  edge_unlabeled : ∀ (i : Fin G.n) (j : Fin G.m), G.edgeInGR (i, j) = true →
    G.edgeLabels i j = ∅ → sol.z i j = 1
  /-- Matchings may only use compatible edges: `a_{ijr} ≤ z_{ij}` (`main.tex:2733`). -/
  match_le_edge : ∀ (i : Fin G.n) (j : Fin G.m) (r : Fin G.k), sol.a i j r ≤ sol.z i j
  /-- Matched round count `η_i = ∑_r ∑_j a_{ijr}` (`main.tex:2740`). -/
  eta_eq : ∀ i : Fin G.n, sol.eta i = ∑ r : Fin G.k, ∑ j : Fin G.m, sol.a i j r
  /-- Each agent matched at most once per round: `∑_j a_{ijr} ≤ 1` (`main.tex:2753`). -/
  agent_round_le : ∀ (i : Fin G.n) (r : Fin G.k), ∑ j : Fin G.m, sol.a i j r ≤ 1
  /-- Each resource matched at most once per round: `∑_i a_{ijr} ≤ 1` (`main.tex:2760`). -/
  resource_round_le : ∀ (j : Fin G.m) (r : Fin G.k), ∑ i : Fin G.n, sol.a i j r ≤ 1
  /-- Permissible round restriction: `a_{ijr} = 0` for `r ∉ K_i` (`main.tex:2766`). -/
  perm_round : ∀ (i : Fin G.n) (j : Fin G.m) (r : Fin G.k), r ∉ G.permRounds i → sol.a i j r = 0
  /-- Satisfaction indicator constraint Equation (1) (`eqn:s-i-ineq`, `main.tex:2776`):
  `η_i - ρ_i + 1 ≤ k s_i ≤ η_i - ρ_i + k`. -/
  sat_ineq : ∀ i : Fin G.n,
    (sol.eta i : ℤ) - (G.req i : ℤ) + 1 ≤ (G.k : ℤ) * (sol.s i : ℤ) ∧
    (G.k : ℤ) * (sol.s i : ℤ) ≤ (sol.eta i : ℤ) - (G.req i : ℤ) + (G.k : ℤ)

/-! ### Exactness of Equation (1) and `ILP-AG-MaxSA-MRM` -/

/-- **Equation (1) (`eqn:s-i-ineq`, `main.tex:2770-2777`)**: For `1 ≤ ρ ≤ k`, `η ≤ k`,
and `s ∈ {0, 1}`, the linear inequality `η - ρ + 1 ≤ k * s ≤ η - ρ + k` holds if and only if
`s = 1 ↔ ρ ≤ η`. -/
theorem ilp_sat_constraint_iff {k ρ η s : ℕ} (hρ1 : 1 ≤ ρ) (hρk : ρ ≤ k)
    (hηk : η ≤ k) (hs : s = 0 ∨ s = 1) :
    (((η : ℤ) - (ρ : ℤ) + 1 ≤ (k : ℤ) * (s : ℤ) ∧
      (k : ℤ) * (s : ℤ) ≤ (η : ℤ) - (ρ : ℤ) + (k : ℤ)) ↔ (s = 1 ↔ ρ ≤ η)) := by
  rcases hs with rfl | rfl
  · simp only [Nat.cast_zero, mul_zero, zero_ne_one, false_iff, not_le]
    constructor <;> omega
  · simp only [Nat.cast_one, mul_one, true_iff]
    constructor <;> omega

private theorem ilp_edge_iff {G : AGInstance} {sol : ILPAssignment G} (hF : ILPFeasible G sol)
    (i : Fin G.n) (j : Fin G.m) :
    sol.z i j = 1 ↔ G.edgeInGR (i, j) = true ∧ ∀ t ∈ G.edgeLabels i j, sol.w i t = 1 := by
  constructor
  · intro hz1
    have hE : G.edgeInGR (i, j) = true := by
      cases h : G.edgeInGR (i, j)
      · exact absurd (hz1.symm.trans (hF.hard_edge_zero i j h)) (by decide)
      · rfl
    refine ⟨hE, fun t ht => ?_⟩
    have hle := hF.edge_upper i j hE t ht
    rcases hF.w_binary i t with hw | hw <;> omega
  · rintro ⟨hE, hall⟩
    by_cases hne : (G.edgeLabels i j).Nonempty
    · have hsum : ∑ t ∈ G.edgeLabels i j, sol.w i t = (G.edgeLabels i j).card := by
        rw [Finset.sum_congr rfl fun t ht => hall t ht, Finset.sum_const, smul_eq_mul, mul_one]
      have hlo := hF.edge_lower i j hE hne
      rw [hsum] at hlo
      have hpos : 1 ≤ (G.edgeLabels i j).card := Finset.card_pos.2 hne
      rcases hF.z_binary i j with hz | hz <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact hF.edge_unlabeled i j hE hne

/-- **Correctness of `ILP-AG-MaxSA-MRM` (`main.tex:2587-2796`)**: For any advice-generation
instance `G` with positive requirements `∀ i, 1 ≤ G.req i` (`main.tex:721`),
`G.HasAGMaxSASolution Q` holds if and only if there exists a feasible `ILPAssignment G` with
objective value `ilpObjective sol ≥ Q`. -/
theorem ilp_agMaxSAMRM_iff (G : AGInstance) (hreq : ∀ i : Fin G.n, 1 ≤ G.req i) (Q : ℕ) :
    G.HasAGMaxSASolution Q ↔ ∃ sol : ILPAssignment G, ILPFeasible G sol ∧ Q ≤ ilpObjective sol := by
  classical
  rw [AGInstance.hasAGMaxSASolution_iff]
  constructor
  · -- Forward: build an `ILPAssignment G` from advice `C` and `k`-round matching `M`.
    rintro ⟨C, hC, M, hQ⟩
    let sol : ILPAssignment G :=
      { w := fun i t => if t ∈ C i then 1 else 0
        z := fun i j => if (G.inducedMRM C).compat (i, j) = true then 1 else 0
        a := fun i j r => if (i, j) ∈ M.round r then 1 else 0
        eta := fun i => M.assignedCount i
        s := fun i => if M.IsSatisfied i then 1 else 0 }
    have heta_sum : ∀ i : Fin G.n,
        M.assignedCount i = ∑ r : Fin G.k, ∑ j : Fin G.m, sol.a i j r := by
      intro i
      let i' : Fin (G.inducedMRM C).n := i
      have hMcard : M.assignedCount i' = (M.matchedRounds i').card :=
        KRoundMatching.assignedCount_eq_card M i'
      have hrow : ∀ r : Fin (G.inducedMRM C).k,
          (∑ j : Fin (G.inducedMRM C).m, if (i', j) ∈ M.round r then (1 : ℕ) else 0) =
            if r ∈ M.matchedRounds i' then 1 else 0 := by
        intro r
        by_cases hr : r ∈ M.matchedRounds i'
        · obtain ⟨j₀, hj₀⟩ := (KRoundMatching.mem_matchedRounds_iff M).1 hr
          rw [ite_eq_left_iff.2 fun h => absurd hr h, Finset.sum_eq_single j₀]
          · exact ite_eq_left_iff.2 fun h => absurd hj₀ h
          · intro j _ hjne
            have hnot : (i', j) ∉ M.round r := fun hm =>
              hjne ((M.isMatching r).2.1 i' j j₀ hm hj₀)
            exact ite_eq_right_iff.2 fun h => absurd h hnot
          · intro habs; exact absurd (Finset.mem_univ j₀) habs
        · rw [ite_eq_right_iff.2 fun h => absurd h hr]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : (i', j) ∉ M.round r := fun hm =>
            hr ((KRoundMatching.mem_matchedRounds_iff M).2 ⟨j, hm⟩)
          exact ite_eq_right_iff.2 fun h => absurd h hnot
      have hsum_eq : (∑ r : Fin (G.inducedMRM C).k,
            ∑ j : Fin (G.inducedMRM C).m, if (i', j) ∈ M.round r then (1 : ℕ) else 0) =
          (M.matchedRounds i').card := by
        simp_rw [hrow]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      have hsol_eq : (∑ r : Fin G.k, ∑ j : Fin G.m, sol.a i j r) =
          (∑ r : Fin (G.inducedMRM C).k,
            ∑ j : Fin (G.inducedMRM C).m, if (i', j) ∈ M.round r then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by
          dsimp only [sol, i']; split_ifs <;> first | rfl | contradiction
      rw [hsol_eq]
      exact hMcard.trans hsum_eq.symm
    refine ⟨sol, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i t; dsimp only [sol]; split_ifs <;> simp
      · intro i j; dsimp only [sol]; split_ifs <;> simp
      · intro i j r; dsimp only [sol]; split_ifs <;> simp
      · intro i; dsimp only [sol]; split_ifs <;> simp
      · intro i
        have hsum :
            (∑ t : Fin (G.numLabels i), G.cost i t * (sol.w i t : ℝ)) = G.removalCost i (C i) := by
          rw [AGInstance.removalCost_eq_sum]
          dsimp only [sol]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsum]; exact (AGInstance.isValidAdvice_iff G C).1 hC i
      · intro i j hfalse
        dsimp only [sol]
        simp [AGInstance.inducedMRM_compat_eq_true_iff, hfalse]
      · intro i j hE t ht
        dsimp only [sol]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (((AGInstance.inducedMRM_compat_eq_true_iff G C i j).1 h1).2 ht) h2
        · exact Nat.zero_le _
        · exact le_rfl
      · intro i j hE hne
        dsimp only [sol]
        by_cases hsub : G.edgeLabels i j ⊆ C i
        · have hc : (G.inducedMRM C).compat (i, j) = true :=
            (AGInstance.inducedMRM_compat_eq_true_iff G C i j).2 ⟨hE, hsub⟩
          rw [ite_eq_left_iff.2 fun h => absurd hc h]
          have hsum_le : ∑ t ∈ G.edgeLabels i j, (if t ∈ C i then 1 else 0) ≤
              (G.edgeLabels i j).card := by
            calc ∑ t ∈ G.edgeLabels i j, (if t ∈ C i then 1 else 0)
                ≤ ∑ _t ∈ G.edgeLabels i j, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
              _ = (G.edgeLabels i j).card := by simp
          omega
        · rw [Finset.not_subset] at hsub
          obtain ⟨t₀, ht₀, ht₀C⟩ := hsub
          have hlt : ∑ t ∈ G.edgeLabels i j, (if t ∈ C i then 1 else 0) ≤
              (G.edgeLabels i j).card - 1 := by
            have h1 : (∑ t ∈ (G.edgeLabels i j).erase t₀, (if t ∈ C i then 1 else 0)) ≤
                ((G.edgeLabels i j).erase t₀).card := by
              calc _ ≤ ∑ _t ∈ (G.edgeLabels i j).erase t₀, 1 :=
                    Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
                _ = ((G.edgeLabels i j).erase t₀).card := by simp
            rw [← Finset.add_sum_erase _ _ ht₀, ite_eq_right_iff.2 fun h => absurd h ht₀C, zero_add]
            simpa only [Finset.card_erase_of_mem ht₀] using h1
          have hpos : 1 ≤ (G.edgeLabels i j).card := Finset.card_pos.2 hne
          split_ifs <;> omega
      · intro i j hE hemp
        dsimp only [sol]
        have hc : (G.inducedMRM C).compat (i, j) = true :=
          (AGInstance.inducedMRM_compat_eq_true_iff G C i j).2 ⟨hE, by simp [hemp]⟩
        rw [ite_eq_left_iff.2 fun h => absurd hc h]
      · intro i j r
        dsimp only [sol]
        split_ifs with ha hz
        · exact le_rfl
        · exact absurd ((M.isMatching r).1 (i, j) ha) hz
        · exact Nat.zero_le _
        · exact le_rfl
      · intro i; exact heta_sum i
      · intro i r
        let i' : Fin (G.inducedMRM C).n := i
        let r' : Fin (G.inducedMRM C).k := r
        by_cases hr : r' ∈ M.matchedRounds i'
        · obtain ⟨j₀, hj₀⟩ := (KRoundMatching.mem_matchedRounds_iff M).1 hr
          let j₀' : Fin G.m := j₀
          rw [Finset.sum_eq_single j₀']
          · dsimp only [sol]; exact le_of_eq (ite_eq_left_iff.2 fun h => absurd hj₀ h)
          · intro j _ hjne
            have hnot : (i', j) ∉ M.round r' := fun hm =>
              hjne ((M.isMatching r').2.1 i' j j₀ hm hj₀)
            dsimp only [sol]; exact ite_eq_right_iff.2 fun h => absurd h hnot
          · intro habs; exact absurd (Finset.mem_univ j₀') habs
        · have h0 : ∑ j : Fin G.m, sol.a i j r = 0 := Finset.sum_eq_zero fun j _ => by
            have hnot : (i', j) ∉ M.round r' := fun hm =>
              hr ((KRoundMatching.mem_matchedRounds_iff M).2 ⟨j, hm⟩)
            dsimp only [sol]; exact ite_eq_right_iff.2 fun h => absurd h hnot
          omega
      · intro j r
        by_cases hj : ∃ i₀ : Fin G.n, (i₀, j) ∈ M.round r
        · obtain ⟨i₀, hi₀⟩ := hj
          rw [Finset.sum_eq_single i₀]
          · dsimp only [sol]; exact le_of_eq (ite_eq_left_iff.2 fun h => absurd hi₀ h)
          · intro i _ hine
            have hnot : (i, j) ∉ M.round r := fun hm =>
              hine ((M.isMatching r).2.2 i i₀ j hm hi₀)
            dsimp only [sol]; exact ite_eq_right_iff.2 fun h => absurd h hnot
          · intro habs; exact absurd (Finset.mem_univ i₀) habs
        · push Not at hj
          have h0 : ∑ i : Fin G.n, sol.a i j r = 0 := Finset.sum_eq_zero fun i _ => by
            dsimp only [sol]; exact ite_eq_right_iff.2 fun h => absurd h (hj i)
          omega
      · intro i j r hr
        dsimp only [sol]
        have hnot : (i, j) ∉ M.round r := fun hm => hr (M.mem_permRounds r (i, j) hm)
        exact ite_eq_right_iff.2 fun h => absurd h hnot
      · intro i
        have hρk : G.req i ≤ G.k :=
          (G.req_le_card i).trans (by
            simpa only [Finset.card_univ, Fintype.card_fin] using
              Finset.card_le_card (Finset.subset_univ (G.permRounds i)))
        have hηk : M.assignedCount i ≤ G.k := by
          have hMcard : M.assignedCount i = (M.matchedRounds i).card :=
            KRoundMatching.assignedCount_eq_card M i
          have hle : (M.matchedRounds i).card ≤ (G.inducedMRM C).k := by
            simpa only [Finset.card_univ, Fintype.card_fin] using
              Finset.card_le_card (Finset.subset_univ (M.matchedRounds i))
          exact hMcard.trans_le hle
        have hbin : sol.s i = 0 ∨ sol.s i = 1 := by dsimp only [sol]; split_ifs <;> simp
        refine (ilp_sat_constraint_iff (hreq i) hρk hηk hbin).2 ?_
        have hsat_iff : M.IsSatisfied i ↔ G.req i ≤ M.assignedCount i :=
          KRoundMatching.isSatisfied_iff M i
        dsimp only [sol]
        rw [← hsat_iff]
        split_ifs with h <;> simp [h]
    · have hobj : ilpObjective sol = M.satCount := by
        dsimp only [ilpObjective, sol]
        rw [KRoundMatching.satCount_eq_card]
        trans (∑ i : Fin (G.inducedMRM C).n, if M.IsSatisfied i then (1 : ℕ) else 0)
        · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
        · simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero]
      rwa [hobj]
  · -- Backward: decode advice `C` and `k`-round matching `M` from a feasible `ILPAssignment G`.
    rintro ⟨sol, hF, hQ⟩
    let C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i)) := fun i =>
      univ.filter fun t => sol.w i t = 1
    have hC : G.IsValidAdvice C := by
      rw [AGInstance.isValidAdvice_iff]
      intro i
      have hsum :
          G.removalCost i (C i) = ∑ t : Fin (G.numLabels i), G.cost i t * (sol.w i t : ℝ) := by
        rw [AGInstance.removalCost_eq_sum]
        have hterm : ∀ t : Fin (G.numLabels i),
            G.cost i t * (sol.w i t : ℝ) = if t ∈ C i then G.cost i t else 0 := fun t => by
          rcases hF.w_binary i t with hw | hw <;> simp [C, hw]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum]; exact hF.budget_le i
    let M : KRoundMatching (G.inducedMRM C) :=
      { round := fun r => univ.filter fun e => sol.a e.1 e.2 r = 1
        isMatching := fun r => by
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            have ha1 : sol.a e.1 e.2 r = 1 := (Finset.mem_filter.1 he).2
            have hz1 : sol.z e.1 e.2 = 1 := by
              have hle := hF.match_le_edge e.1 e.2 r
              rcases hF.z_binary e.1 e.2 with hz | hz <;> omega
            obtain ⟨hE, hall⟩ := (ilp_edge_iff hF e.1 e.2).1 hz1
            exact (AGInstance.inducedMRM_compat_eq_true_iff G C e.1 e.2).2
              ⟨hE, fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, hall t ht⟩⟩
          · intro i j₁ j₂ h₁ h₂
            by_contra hne
            have ha1 : sol.a i j₁ r = 1 := (Finset.mem_filter.1 h₁).2
            have ha2 : sol.a i j₂ r = 1 := (Finset.mem_filter.1 h₂).2
            have hle := hF.agent_round_le i r
            have h2 : sol.a i j₁ r + sol.a i j₂ r ≤ ∑ j : Fin G.m, sol.a i j r := by
              calc sol.a i j₁ r + sol.a i j₂ r
                  = ∑ j ∈ ({j₁, j₂} : Finset (Fin G.m)), sol.a i j r :=
                    (Finset.sum_pair (f := fun j => sol.a i j r) hne).symm
                _ ≤ ∑ j : Fin G.m, sol.a i j r :=
                    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            omega
          · intro i₁ i₂ j h₁ h₂
            by_contra hne
            have ha1 : sol.a i₁ j r = 1 := (Finset.mem_filter.1 h₁).2
            have ha2 : sol.a i₂ j r = 1 := (Finset.mem_filter.1 h₂).2
            have hle := hF.resource_round_le j r
            have h2 : sol.a i₁ j r + sol.a i₂ j r ≤ ∑ i : Fin G.n, sol.a i j r := by
              calc sol.a i₁ j r + sol.a i₂ j r
                  = ∑ i ∈ ({i₁, i₂} : Finset (Fin G.n)), sol.a i j r :=
                    (Finset.sum_pair (f := fun i => sol.a i j r) hne).symm
                _ ≤ ∑ i : Fin G.n, sol.a i j r :=
                    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            omega
        mem_permRounds := fun r e he => by
          by_contra hnot
          have ha1 : sol.a e.1 e.2 r = 1 := (Finset.mem_filter.1 he).2
          have ha0 : sol.a e.1 e.2 r = 0 := hF.perm_round e.1 e.2 r hnot
          omega }
    have heta_eq : ∀ i : Fin G.n, sol.eta i = M.assignedCount i := by
      intro i
      let i' : Fin (G.inducedMRM C).n := i
      have hMcard : M.assignedCount i' = (M.matchedRounds i').card :=
        KRoundMatching.assignedCount_eq_card M i'
      have hrow : ∀ r : Fin (G.inducedMRM C).k,
          (∑ j : Fin (G.inducedMRM C).m, sol.a i' j r) =
            if r ∈ M.matchedRounds i' then 1 else 0 := by
        intro r
        by_cases hr : r ∈ M.matchedRounds i'
        · obtain ⟨j₀, hj₀⟩ := (KRoundMatching.mem_matchedRounds_iff M).1 hr
          have ha1 : sol.a i' j₀ r = 1 := (Finset.mem_filter.1 hj₀).2
          rw [ite_eq_left_iff.2 fun h => absurd hr h, Finset.sum_eq_single j₀]
          · exact ha1
          · intro j _ hjne
            rcases hF.a_binary i' j r with ha | ha
            · exact ha
            · exfalso
              exact hjne ((M.isMatching r).2.1 i' j j₀
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩) hj₀)
          · intro habs; exact absurd (Finset.mem_univ j₀) habs
        · rw [ite_eq_right_iff.2 fun h => absurd h hr]
          refine Finset.sum_eq_zero fun j _ => ?_
          rcases hF.a_binary i' j r with ha | ha
          · exact ha
          · exfalso
            exact hr ((KRoundMatching.mem_matchedRounds_iff M).2
              ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩)
      have hsum_eq : (∑ r : Fin (G.inducedMRM C).k, ∑ j : Fin (G.inducedMRM C).m, sol.a i' j r) =
          (M.matchedRounds i').card := by
        simp_rw [hrow]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      exact (hF.eta_eq i).trans (hsum_eq.trans hMcard.symm)
    have hs_iff : ∀ i : Fin G.n, sol.s i = 1 ↔ M.IsSatisfied i := by
      intro i
      have hρk : G.req i ≤ G.k :=
        (G.req_le_card i).trans (by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            Finset.card_le_card (Finset.subset_univ (G.permRounds i)))
      have hηk : sol.eta i ≤ G.k := by
        have hMcard : M.assignedCount i = (M.matchedRounds i).card :=
          KRoundMatching.assignedCount_eq_card M i
        have hle : (M.matchedRounds i).card ≤ (G.inducedMRM C).k := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            Finset.card_le_card (Finset.subset_univ (M.matchedRounds i))
        exact ((heta_eq i).trans hMcard).trans_le hle
      have hiff := (ilp_sat_constraint_iff (hreq i) hρk hηk (hF.s_binary i)).1 (hF.sat_ineq i)
      rw [heta_eq i] at hiff
      exact hiff.trans (KRoundMatching.isSatisfied_iff M i).symm
    have hobj : ilpObjective sol = M.satCount := by
      dsimp only [ilpObjective]
      rw [KRoundMatching.satCount_eq_card]
      have hterm : ∀ i : Fin (G.inducedMRM C).n,
          sol.s i = if M.IsSatisfied i then 1 else 0 := fun i => by
        rcases hF.s_binary i with hs | hs
        · simp [hs, ← hs_iff i]
        · simp [hs, (hs_iff i).1 hs]
      change (∑ i : Fin (G.inducedMRM C).n, sol.s i) =
        (univ.filter fun i : Fin (G.inducedMRM C).n => M.IsSatisfied i).card
      simp_rw [hterm]
      simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero]
    exact ⟨C, hC, M, hobj ▸ hQ⟩

/-- Specialization of `ilp_agMaxSAMRM_iff` to `AG-MRM` (`Q = G.n`). -/
theorem ilp_agMRM_iff (G : AGInstance) (hreq : ∀ i : Fin G.n, 1 ≤ G.req i) :
    G.IsAGMRMSolvable ↔ ∃ sol : ILPAssignment G, ILPFeasible G sol ∧ G.n ≤ ilpObjective sol := by
  rw [G.isAGMRMSolvable_iff_hasAGMaxSASolution, ilp_agMaxSAMRM_iff G hreq]

end Papers.arxiv_2211_17199
