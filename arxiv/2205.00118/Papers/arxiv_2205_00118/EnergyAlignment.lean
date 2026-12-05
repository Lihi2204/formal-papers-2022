module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Liu, Ruslan Shaydulin, Ilya Safro,
   "Quantum Approximate Optimization Algorithm with Sparsified Phase Operator",
   arXiv:2205.00118, https://arxiv.org/abs/2205.00118, DOI:
   https://doi.org/10.1109/QCE53715.2022.00032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00118.Sparsification
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.FinCases

/-!
# Energy Levels Alignment and Ground-State Analysis (`arXiv:2205.00118`, §3.4)

This module formalizes the energy-level alignment framework of Section 3.4 (`main.tex:225-239`):

* `sortedCutValues G` and `energyLevel G k` (`S(k, G)` for 1-indexed `k ≥ 1`, with `S(1, G) =
  optimalCuts G` corresponding to the optimal cut, `main.tex:229`).
* `IsEnergyLevelAligned G G' k`: `S(k, G) ⊆ S(k, G') ∨ S(k, G') ⊆ S(k, G)` within valid level
  indices (`main.tex:229`).
* Both the literal wording `alignedEnergyLevelsLiteral G G'` ("largest `k` such that the `k`th
  energy levels are aligned", `main.tex:229`) and the prefix refinement
  `alignedEnergyLevelsPrefix G G'` ("largest `k` such that every level `1 ≤ j ≤ k` is aligned").
* Two concrete compiling counterexample theorems documenting the statement discrepancy at
  `main.tex:229-231` ("Note that if the number of aligned energy levels is not zero, the optimal
  solutions of the sparsified graph are also optimal for the original graph"):
  1. `counterexample_literal_aligned_disjoint_ground_states`: on a 4-vertex chorded 4-cycle
     `chordedC4` and its 3-edge spanning path `path4Subgraph ≤ chordedC4`,
     `alignedEnergyLevelsLiteral = 4 ≠ 0` (the bottom level `S(4) = {0000, 1111}` agrees), yet
     `Disjoint (optimalCuts chordedC4) (optimalCuts path4Subgraph)`.
  2. `counterexample_prefix_aligned_nonoptimal_ground_state`: on `chordedC4` and its connected
     4-edge spanning subgraph `pawGraph ≤ chordedC4`, even `1 ≤ alignedEnergyLevelsPrefix` holds
     (via `S(1, chordedC4) ⊆ S(1, pawGraph)`), yet `![true, true, false, true] ∈ optimalCuts
     pawGraph` is not optimal for `chordedC4`.
* Sharp repair (`optimal_of_groundState_subset` and `aligned_of_optimal_nonCut_deleted`): under
  one-sided ground-state inclusion `energyLevel G' 1 ⊆ energyLevel G 1`—which holds automatically
  whenever `x₀ ∈ optimalCuts G` and `cutSubgraph G x₀ ≤ G' ≤ G`—every optimal solution of `G'`
  is optimal for `G` and `1 ≤ alignedEnergyLevelsPrefix G G'`.
-/

public section

namespace Papers.arxiv_2205_00118

open Finset

section EnergyLevels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of distinct MaxCut values attained on `G`. -/
@[expose] def distinctCutValues (G : SimpleGraph V) [DecidableRel G.Adj] : Finset ℕ :=
  Finset.univ.image (cutValue G)

/-- The distinct MaxCut values of `G` sorted in strictly decreasing order (`main.tex:229`). -/
@[expose] def sortedCutValues (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (distinctCutValues G).sort (· ≥ ·)

/-- Number of distinct energy (cut-value) levels of `G`. -/
@[expose] def numEnergyLevels (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (sortedCutValues G).length

/-- The `k`-th energy level `S(k, G)` (`main.tex:229`, 1-indexed): the set of all bit strings
achieving the `k`-th largest distinct cut value of `G` (empty if `k = 0` or
`k > numEnergyLevels G`). -/
@[expose] def energyLevel (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset (V → Bool) :=
  match k with
  | 0 => ∅
  | k' + 1 =>
      match (sortedCutValues G)[k']? with
      | none => ∅
      | some c => Finset.univ.filter fun x ↦ cutValue G x = c

theorem distinctCutValues_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] :
    (distinctCutValues G).Nonempty :=
  ⟨cutValue G (fun _ ↦ false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem maxCutValue_mem_distinctCutValues (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCutValue G ∈ distinctCutValues G := by
  obtain ⟨x, hx⟩ := exists_cutValue_eq_maxCutValue G
  rw [← hx]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

theorem le_maxCutValue_of_mem_distinctCutValues (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℕ} (hc : c ∈ distinctCutValues G) : c ≤ maxCutValue G := by
  rw [distinctCutValues, Finset.mem_image] at hc
  obtain ⟨x, _, rfl⟩ := hc
  exact cutValue_le_maxCutValue G x

theorem numEnergyLevels_pos (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < numEnergyLevels G := by
  rw [numEnergyLevels, sortedCutValues, Finset.length_sort]
  exact Finset.Nonempty.card_pos (distinctCutValues_nonempty G)

/-- The first entry of `sortedCutValues G` is `maxCutValue G` (`main.tex:229`). -/
theorem sortedCutValues_getElem?_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    (sortedCutValues G)[0]? = some (maxCutValue G) := by
  have hpos : 0 < (sortedCutValues G).length := numEnergyLevels_pos G
  rw [List.getElem?_eq_getElem hpos]
  congr 1
  set c := (sortedCutValues G)[0]'hpos
  have hc_mem : c ∈ distinctCutValues G := by
    have hmem : c ∈ sortedCutValues G := List.getElem_mem hpos
    exact (Finset.mem_sort (· ≥ ·)).mp hmem
  apply le_antisymm
  · exact le_maxCutValue_of_mem_distinctCutValues G hc_mem
  · have hmax_mem : maxCutValue G ∈ sortedCutValues G :=
      (Finset.mem_sort (· ≥ ·)).mpr (maxCutValue_mem_distinctCutValues G)
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hmax_mem
    by_cases hj0 : j = 0
    · subst hj0
      exact le_of_eq hgj.symm
    · have hpw : (sortedCutValues G).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
      have hge := (List.pairwise_iff_getElem.mp hpw) 0 j hpos hj (Nat.pos_of_ne_zero hj0)
      simpa [c, hgj] using hge

/-- The 1st energy level `S(1, G)` coincides with `optimalCuts G` (`main.tex:229`). -/
theorem energyLevel_one_eq_optimalCuts (G : SimpleGraph V) [DecidableRel G.Adj] :
    energyLevel G 1 = optimalCuts G := by
  ext x
  simp only [energyLevel, sortedCutValues_getElem?_zero, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_optimalCuts_iff]

theorem energyLevel_nonempty_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ numEnergyLevels G) : (energyLevel G k).Nonempty := by
  cases k with
  | zero => omega
  | succ k' =>
    have hlt : k' < (sortedCutValues G).length := by
      rw [numEnergyLevels] at hkl
      omega
    have hmem : (sortedCutValues G)[k']'hlt ∈ distinctCutValues G :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt)
    rw [distinctCutValues, Finset.mem_image] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    refine ⟨x, ?_⟩
    simp only [energyLevel, List.getElem?_eq_getElem hlt, Finset.mem_filter, Finset.mem_univ,
      true_and, hx]

/-- The `k`-th energy level alignment predicate (`main.tex:229`): within the valid range of both
graphs, either `S(k, G) ⊆ S(k, G')` or `S(k, G') ⊆ S(k, G)`. -/
@[expose] def IsEnergyLevelAligned (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ numEnergyLevels G ∧ k ≤ numEnergyLevels G' ∧
    (energyLevel G k ⊆ energyLevel G' k ∨ energyLevel G' k ⊆ energyLevel G k)

instance instDecidableIsEnergyLevelAligned (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (k : ℕ) : Decidable (IsEnergyLevelAligned G G' k) := by
  unfold IsEnergyLevelAligned
  infer_instance

/-- Literal wording from `main.tex:229`: "The number of aligned energy levels is equal to the
largest `k` such that `k`th energy levels are aligned" (0 if no level is aligned). -/
@[expose] def alignedEnergyLevelsLiteral (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] : ℕ :=
  ((Finset.range (min (numEnergyLevels G) (numEnergyLevels G') + 1)).filter
    fun k ↦ IsEnergyLevelAligned G G' k).sup id

/-- Prefix refinement of energy-level alignment: the largest `k` such that every level
`1 ≤ j ≤ k` is aligned. -/
@[expose] def alignedEnergyLevelsPrefix (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] : ℕ :=
  ((Finset.range (min (numEnergyLevels G) (numEnergyLevels G') + 1)).filter
    fun k ↦ ∀ j : Fin k, IsEnergyLevelAligned G G' (j.1 + 1)).sup id

theorem isEnergyLevelAligned_self (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk1 : 1 ≤ k) (hkl : k ≤ numEnergyLevels G) : IsEnergyLevelAligned G G k :=
  ⟨hk1, hkl, hkl, Or.inl Subset.rfl⟩

theorem alignedEnergyLevelsPrefix_le_literal (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] :
    alignedEnergyLevelsPrefix G G' ≤ alignedEnergyLevelsLiteral G G' := by
  rw [alignedEnergyLevelsPrefix, alignedEnergyLevelsLiteral]
  refine Finset.sup_le fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hlt : k - 1 < k := Nat.sub_lt hpos Nat.one_pos
    have hal : IsEnergyLevelAligned G G' k := by
      have h := hk.2 ⟨k - 1, hlt⟩
      rwa [Nat.sub_add_cancel hpos] at h
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hk.1, hal⟩)

theorem alignedEnergyLevelsPrefix_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    alignedEnergyLevelsPrefix G G = numEnergyLevels G := by
  apply le_antisymm
  · rw [alignedEnergyLevelsPrefix]
    refine Finset.sup_le fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range, min_self] at hk
    dsimp only [id]
    omega
  · rw [alignedEnergyLevelsPrefix]
    have hmem : numEnergyLevels G ∈
        (Finset.range (min (numEnergyLevels G) (numEnergyLevels G) + 1)).filter
          (fun k ↦ ∀ j : Fin k, IsEnergyLevelAligned G G (j.1 + 1)) := by
      rw [Finset.mem_filter, Finset.mem_range, min_self]
      refine ⟨Nat.lt_succ_self _, fun j ↦ isEnergyLevelAligned_self G (Nat.succ_pos _) j.2⟩
    exact Finset.le_sup (f := id) hmem

theorem one_le_alignedEnergyLevelsPrefix_of_aligned_one (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (h1 : IsEnergyLevelAligned G G' 1) :
    1 ≤ alignedEnergyLevelsPrefix G G' := by
  rw [alignedEnergyLevelsPrefix]
  have hmem : 1 ∈ (Finset.range (min (numEnergyLevels G) (numEnergyLevels G') + 1)).filter
      (fun k ↦ ∀ j : Fin k, IsEnergyLevelAligned G G' (j.1 + 1)) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, fun j ↦ ?_⟩
    · have hG := numEnergyLevels_pos G
      have hG' := numEnergyLevels_pos G'
      omega
    · have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
      rw [hj0]
      exact h1
  exact Finset.le_sup (f := id) hmem

/-- Characterizing `sortedCutValues G` by a strictly decreasing duplicate-free list with the same
elements as `distinctCutValues G`. -/
theorem sortedCutValues_eq_of_pairwise (G : SimpleGraph V) [DecidableRel G.Adj] {l : List ℕ}
    (hpw : l.Pairwise (· ≥ ·)) (hnd : l.Nodup) (hmem : ∀ c, c ∈ l ↔ c ∈ distinctCutValues G) :
    sortedCutValues G = l := by
  have hperm : List.Perm (sortedCutValues G) l :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun c ↦ by
      exact (Finset.mem_sort (· ≥ ·)).trans (hmem c).symm
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) hpw

/-- Sharp repair for `main.tex:231`: under one-sided ground-state inclusion
`S(1, G') ⊆ S(1, G)`, every optimal solution of `G'` is optimal for `G`. -/
theorem optimal_of_groundState_subset {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hsub : energyLevel G' 1 ⊆ energyLevel G 1) {x : V → Bool}
    (hx : x ∈ optimalCuts G') : x ∈ optimalCuts G := by
  rw [← energyLevel_one_eq_optimalCuts] at hx ⊢
  exact hsub hx

/-- Connecting Algorithm 1 / non-cut edge deletion to energy-level alignment (`main.tex:227-231`):
if `x₀ ∈ optimalCuts G` and `cutSubgraph G x₀ ≤ G' ≤ G`, then one-sided ground-state inclusion
`S(1, G') ⊆ S(1, G)` holds and `1 ≤ alignedEnergyLevelsPrefix G G'`. -/
theorem aligned_of_optimal_nonCut_deleted {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] {x₀ : V → Bool} (hopt : x₀ ∈ optimalCuts G)
    (hlo : cutSubgraph G x₀ ≤ G') (hhi : G' ≤ G) :
    energyLevel G' 1 ⊆ energyLevel G 1 ∧ 1 ≤ alignedEnergyLevelsPrefix G G' := by
  have hsub : energyLevel G' 1 ⊆ energyLevel G 1 := by
    rw [energyLevel_one_eq_optimalCuts, energyLevel_one_eq_optimalCuts]
    exact optimalCuts_subset_of_optimal_nonCut_deleted hopt hlo hhi
  have hal : IsEnergyLevelAligned G G' 1 :=
    ⟨le_rfl, numEnergyLevels_pos G, numEnergyLevels_pos G', Or.inr hsub⟩
  exact ⟨hsub, one_le_alignedEnergyLevelsPrefix_of_aligned_one G G' hal⟩

end EnergyLevels

section Counterexamples

/-- Concrete 4-vertex chorded 4-cycle (`{0,1}, {1,2}, {2,3}, {3,0}, {0,2}`) used in
`counterexample_literal_aligned_disjoint_ground_states`. -/
@[expose] def chordedC4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩

instance instDecidableRelChordedC4 : DecidableRel chordedC4.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Spanning 3-edge path `1 - 0 - 2 - 3` inside `chordedC4`. -/
@[expose] def path4Subgraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩

instance instDecidableRelPath4Subgraph : DecidableRel path4Subgraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Formalization-note counterexample 1 (`main.tex:229-231`): under the literal definition
`alignedEnergyLevelsLiteral` ("largest `k` such that the `k`th energy levels are aligned"),
both `chordedC4` and its spanning subgraph `path4Subgraph ≤ chordedC4` are connected, and
`alignedEnergyLevelsLiteral = 4 ≠ 0` (the bottom level `S(4) = {0000, 1111}` coincides), yet
their optimal cut sets are completely disjoint (and `alignedEnergyLevelsPrefix = 0`). -/
theorem counterexample_literal_aligned_disjoint_ground_states :
    path4Subgraph ≤ chordedC4 ∧
      chordedC4.Connected ∧
      path4Subgraph.Connected ∧
      alignedEnergyLevelsLiteral chordedC4 path4Subgraph = 4 ∧
      alignedEnergyLevelsPrefix chordedC4 path4Subgraph = 0 ∧
      Disjoint (optimalCuts chordedC4) (optimalCuts path4Subgraph) := by
  have hle : path4Subgraph ≤ chordedC4 :=
    fun u v h ↦ by dsimp [path4Subgraph, chordedC4] at h ⊢; tauto
  have hconnP4 : path4Subgraph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 4, path4Subgraph.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (v := (2 : Fin 4)) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
    exact (h0 u).symm.trans (h0 v)
  have hconnC4 : chordedC4.Connected :=
    ⟨fun u v ↦ (hconnP4.preconnected u v).mono hle⟩
  have hdistC4 : distinctCutValues chordedC4 = {4, 3, 2, 0} := by decide
  have hdistP4 : distinctCutValues path4Subgraph = {3, 2, 1, 0} := by decide
  have hsortC4 : sortedCutValues chordedC4 = [4, 3, 2, 0] :=
    sortedCutValues_eq_of_pairwise chordedC4 (by decide) (by decide) fun c ↦ by
      rw [hdistC4]; simp
  have hsortP4 : sortedCutValues path4Subgraph = [3, 2, 1, 0] :=
    sortedCutValues_eq_of_pairwise path4Subgraph (by decide) (by decide) fun c ↦ by
      rw [hdistP4]; simp
  have hnumC4 : numEnergyLevels chordedC4 = 4 := by rw [numEnergyLevels, hsortC4]; rfl
  have hnumP4 : numEnergyLevels path4Subgraph = 4 := by rw [numEnergyLevels, hsortP4]; rfl
  have h4 : IsEnergyLevelAligned chordedC4 path4Subgraph 4 := by
    refine ⟨by decide, by omega, by omega, Or.inl ?_⟩
    simp only [energyLevel, hsortC4, hsortP4]
    decide
  have hnot1 : ¬IsEnergyLevelAligned chordedC4 path4Subgraph 1 := by
    intro h
    have hsub := h.2.2.2
    simp only [energyLevel, hsortC4, hsortP4] at hsub
    revert hsub
    decide
  refine ⟨hle, hconnC4, hconnP4, ?_, ?_, by decide⟩
  · apply le_antisymm
    · rw [alignedEnergyLevelsLiteral]
      refine Finset.sup_le fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range, hnumC4, hnumP4] at hk
      dsimp only [id]
      omega
    · rw [alignedEnergyLevelsLiteral]
      set N := min (numEnergyLevels chordedC4) (numEnergyLevels path4Subgraph)
      have hmem : 4 ∈ (Finset.range (N + 1)).filter
            fun k ↦ IsEnergyLevelAligned chordedC4 path4Subgraph k := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, h4⟩
      exact Finset.le_sup (f := id) hmem
  · apply Nat.eq_zero_of_le_zero
    rw [alignedEnergyLevelsPrefix]
    refine Finset.sup_le fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    dsimp only [id]
    by_contra hpos
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by omega)
    exact hnot1 (hk.2 ⟨0, hkpos⟩)

/-- Connected 4-edge spanning subgraph (`{0,1}, {1,2}, {0,2}, {2,3}`, the paw graph) of `chordedC4`,
obtained by deleting the single edge `{3, 0}`. -/
@[expose] def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩

instance instDecidableRelPawGraph : DecidableRel pawGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Formalization-note counterexample 2 (`main.tex:229-231`): even under prefix alignment on
connected graphs, the symmetric inclusion `S(1, G) ⊆ S(1, G') ∨ S(1, G') ⊆ S(1, G)` allows
`S(1, chordedC4) ⊂ S(1, pawGraph)` so `1 ≤ alignedEnergyLevelsPrefix chordedC4 pawGraph`, yet
`![true, true, false, true] ∈ optimalCuts pawGraph` is strictly suboptimal for `chordedC4`
(`cutValue = 3 < 4 = maxCutValue chordedC4`). -/
theorem counterexample_prefix_aligned_nonoptimal_ground_state :
    pawGraph ≤ chordedC4 ∧
      chordedC4.Connected ∧
      pawGraph.Connected ∧
      1 ≤ alignedEnergyLevelsPrefix chordedC4 pawGraph ∧
      IsEnergyLevelAligned chordedC4 pawGraph 1 ∧
      ![true, true, false, true] ∈ optimalCuts pawGraph ∧
      ![true, true, false, true] ∉ optimalCuts chordedC4 := by
  have hle : pawGraph ≤ chordedC4 :=
    fun u v h ↦ by dsimp [pawGraph, chordedC4] at h ⊢; tauto
  have hconnPaw : pawGraph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 4, pawGraph.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (v := (2 : Fin 4)) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
    exact (h0 u).symm.trans (h0 v)
  have hconnC4 : chordedC4.Connected :=
    ⟨fun u v ↦ (hconnPaw.preconnected u v).mono hle⟩
  have hdistC4 : distinctCutValues chordedC4 = {4, 3, 2, 0} := by decide
  have hdistPaw : distinctCutValues pawGraph = {3, 2, 1, 0} := by decide
  have hsortC4 : sortedCutValues chordedC4 = [4, 3, 2, 0] :=
    sortedCutValues_eq_of_pairwise chordedC4 (by decide) (by decide) fun c ↦ by
      rw [hdistC4]; simp
  have hsortPaw : sortedCutValues pawGraph = [3, 2, 1, 0] :=
    sortedCutValues_eq_of_pairwise pawGraph (by decide) (by decide) fun c ↦ by
      rw [hdistPaw]; simp
  have hnumC4 : numEnergyLevels chordedC4 = 4 := by rw [numEnergyLevels, hsortC4]; rfl
  have hnumPaw : numEnergyLevels pawGraph = 4 := by rw [numEnergyLevels, hsortPaw]; rfl
  have h1 : IsEnergyLevelAligned chordedC4 pawGraph 1 := by
    refine ⟨by decide, by omega, by omega, Or.inl ?_⟩
    simp only [energyLevel, hsortC4, hsortPaw]
    decide
  refine ⟨hle, hconnC4, hconnPaw,
    one_le_alignedEnergyLevelsPrefix_of_aligned_one chordedC4 pawGraph h1, h1,
    by decide, by decide⟩

end Counterexamples

end Papers.arxiv_2205_00118
