module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Kostochka, Ruth Luo, Grace
   McCourt, "On a property of $2$-connected graphs and Dirac's Theorem", arXiv:2212.06897 (v2),
   https://arxiv.org/abs/2212.06897. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06897.Defs
public import PaperLib.Combinatorics.SimpleGraph.TwoConnectedPaths

/-!
# Counterexamples to Higher-Connectivity and Arbitrary-Endpoint Extensions

We formalize two counterexamples from Kostochka, Luo, and McCourt (`arXiv:2212.06897v2`,
`diracnote4.tex`) showing that the `2`-connected aligned-paths theorems fail both for higher
connectivity (`k = 3`) and when the target pair of `x`–`y` paths is replaced by two paths to
an arbitrary third vertex `z'`:

1. **Higher connectivity fails (`k = 3`, commented-out remark in `diracnote4.tex`, line 140)**:
   `kostochkaThreeConnGraph` on `Fin 8` (two vertex-disjoint `K₄` cliques `{0, 1, 4, 5}` and
   `{2, 3, 6, 7}` joined by the `3`-edge matching `{1, 2}`, `{3, 4}`, `{5, 6}`) is
   `3`-vertex-connected (`kostochkaThreeConnGraph_isVertexConnected_three`), yet its spanning
   `0`–`7` path `kostochkaSpinePath` tracing `[0, 1, 2, 3, 4, 5, 6, 7]` admits no three
   internally disjoint `0`–`7` paths all aligned with it
   (`not_exists_three_aligned_internallyDisjoint_kostochkaThreeConnGraph` and
   `not_exists_three_aligned_areInternallyDisjoint_kostochkaThreeConnGraph`). In
   `diracnote4.tex`, this `8`-vertex example is superseded by the general `k`-connected
   construction `G_k` and `3`-connected construction `H_3` in Remarks 3–4 (formalized in
   `Papers.arxiv_2212_06897.HigherConnectivityCounterexamples` and
   `Papers.arxiv_2212_06897.ZeroAlignedCounterexamples`).
2. **Arbitrary second terminal fails on cycles (`4 ≤ n`, `diracnote4.tex`, Remark 5,
   line 178)**:
   `SimpleGraph.cycleGraph n` is `2`-vertex-connected for `3 ≤ n`
   (`cycleGraph_isVertexConnected_two`), yet for every `4 ≤ n`
   (`not_exists_two_aligned_paths_cycleGraph`, including the literal Remark 5 threshold `5 ≤ n`
   in `not_exists_two_aligned_paths_cycleGraph_five`), there do not exist two distinct `0`–`2`
   paths both aligned with `cycleSpanningPath n hn`. The threshold `4 ≤ n` is sharp: at `n = 3`,
   two distinct internally disjoint `0`–`2` paths both aligned with `cycleSpanningPath 3` exist
   (`exists_two_aligned_paths_cycleGraph_three`).

## Main declarations

* `Papers.arxiv_2212_06897.kostochkaThreeConnGraph_isVertexConnected_three`
* `Papers.arxiv_2212_06897.not_exists_three_aligned_internallyDisjoint_kostochkaThreeConnGraph`
* `Papers.arxiv_2212_06897.not_exists_three_aligned_areInternallyDisjoint_kostochkaThreeConnGraph`
* `Papers.arxiv_2212_06897.cycleGraph_isVertexConnected_two`
* `Papers.arxiv_2212_06897.not_exists_two_aligned_paths_cycleGraph`
* `Papers.arxiv_2212_06897.not_exists_two_aligned_areInternallyDisjoint_cycleGraph`
* `Papers.arxiv_2212_06897.not_exists_two_aligned_paths_cycleGraph_five`
* `Papers.arxiv_2212_06897.not_exists_two_aligned_areInternallyDisjoint_cycleGraph_five`
* `Papers.arxiv_2212_06897.exists_two_aligned_paths_cycleGraph_three`

## Source correspondence

* `diracnote4.tex` (`arXiv:2212.06897v2`), Section 1, commented-out `8`-vertex `3`-connected
  example at line 140 (superseded by Remarks 3–4 in `HigherConnectivityCounterexamples` and
  `ZeroAlignedCounterexamples`):
  `kostochkaThreeConnGraph_isVertexConnected_three`,
  `not_exists_three_aligned_internallyDisjoint_kostochkaThreeConnGraph`,
  `not_exists_three_aligned_areInternallyDisjoint_kostochkaThreeConnGraph`.
* `diracnote4.tex` (`arXiv:2212.06897v2`), Section 1, Remark 5 (line 178; proving both the
  literal `5 ≤ n` statement and the sharp threshold `4 ≤ n` with `n = 3` witness):
  `cycleGraph_isVertexConnected_two`, `not_exists_two_aligned_paths_cycleGraph`,
  `not_exists_two_aligned_areInternallyDisjoint_cycleGraph`,
  `not_exists_two_aligned_paths_cycleGraph_five`,
  `not_exists_two_aligned_areInternallyDisjoint_cycleGraph_five`,
  `exists_two_aligned_paths_cycleGraph_three`.
-/

public section

namespace Papers.arxiv_2212_06897

open SimpleGraph
open scoped List

/-! ### List and walk order helpers -/

section Helpers

private lemma not_two_sublist_swap_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) {u v : α}
    (h₁ : [u, v] <+ l) (h₂ : [v, u] <+ l) : False := by
  induction l with
  | nil => cases h₁
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    rcases List.sublist_cons_iff.mp h₁ with h₁t | ⟨_, h₁eq, h₁sub⟩
    · rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
      · exact ih ht h₁t h₂t
      · obtain rfl := (List.cons.inj h₂eq).1
        exact hat (h₁t.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h₁eq
      rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
      · exact hat (h₂t.subset (by simp))
      · obtain rfl := (List.cons.inj h₂eq).1
        exact hat (List.singleton_sublist.mp h₁sub)

private lemma two_sublist_end_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {u : V} (hu : u ∈ p.support) (hub : u ≠ b) : [u, b] <+ p.support := by
  rw [← p.dropLast_support_concat] at hu ⊢
  have hu' := (List.mem_append.mp hu).resolve_right fun h ↦ hub (List.mem_singleton.mp h)
  simpa using (List.singleton_sublist.mpr hu').append (List.Sublist.refl [b])

private lemma two_sublist_of_lt {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < j) (hj : j < l.length) : [l[i], l[j]] <+ l := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact (ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)).trans
          (List.sublist_cons_self _ _)

end Helpers

/-! ### Kostochka–Luo–McCourt 3-connected counterexample -/

section ThreeConnectedCounterexample

private lemma kostochka_mem_left_or_right (v : Fin 8) :
    v ∈ ({0, 1, 4, 5} : Finset (Fin 8)) ∨ v ∈ ({2, 3, 6, 7} : Finset (Fin 8)) := by
  fin_cases v <;> decide

private lemma kostochka_adj_zero_iff (a : Fin 8) :
    kostochkaThreeConnGraph.Adj 0 a ↔ a = 1 ∨ a = 4 ∨ a = 5 := by
  rw [kostochkaThreeConnGraph_adj]
  fin_cases a <;> decide

private lemma kostochka_adj_four_iff (w : Fin 8) :
    kostochkaThreeConnGraph.Adj 4 w ↔ w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 5 := by
  rw [kostochkaThreeConnGraph_adj]
  fin_cases w <;> decide

private lemma reachable_induce_of_adj_or_eq {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : ↑sᶜ} (h : u = v ∨ G.Adj u.1 v.1) : (G.induce sᶜ).Reachable u v := by
  rcases h with rfl | hadj
  · exact .rfl
  · exact (induce_adj.mpr hadj).reachable

/-- The `8`-vertex graph `kostochkaThreeConnGraph` is `3`-vertex-connected. -/
theorem kostochkaThreeConnGraph_isVertexConnected_three :
    kostochkaThreeConnGraph.IsVertexConnected 3 := by
  classical
  refine isVertexConnected_iff.mpr ⟨?_, fun s hs u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast
  · have hbridge : (1 ∉ s ∧ 2 ∉ s) ∨ (4 ∉ s ∧ 3 ∉ s) ∨ (5 ∉ s ∧ 6 ∉ s) := by
      by_contra! h
      rcases h with ⟨h12, h43, h56⟩
      obtain ⟨a, has, ha'⟩ : ∃ a ∈ s, a = 1 ∨ a = 2 :=
        if h1 : (1 : Fin 8) ∈ s then ⟨1, h1, .inl rfl⟩ else ⟨2, h12 h1, .inr rfl⟩
      obtain ⟨b, hbs, hb'⟩ : ∃ b ∈ s, b = 3 ∨ b = 4 :=
        if h4 : (4 : Fin 8) ∈ s then ⟨4, h4, .inr rfl⟩ else ⟨3, h43 h4, .inl rfl⟩
      obtain ⟨c, hcs, hc'⟩ : ∃ c ∈ s, c = 5 ∨ c = 6 :=
        if h5 : (5 : Fin 8) ∈ s then ⟨5, h5, .inl rfl⟩ else ⟨6, h56 h5, .inr rfl⟩
      have hab : a ≠ b := by rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide
      have hac : a ≠ c := by rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl <;> decide
      have hbc : b ≠ c := by rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;> decide
      have hsub : ({a, b, c} : Set (Fin 8)) ⊆ s := by rintro x (rfl | rfl | rfl) <;> assumption
      have h3 : ({a, b, c} : Set (Fin 8)).encard = 3 := by
        rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]
        norm_num
      exact hs.not_ge (h3 ▸ Set.encard_le_encard hsub)
    obtain ⟨a, b, haL, hbR, has, hbs, hab⟩ : ∃ a b : Fin 8,
        a ∈ ({0, 1, 4, 5} : Finset (Fin 8)) ∧ b ∈ ({2, 3, 6, 7} : Finset (Fin 8)) ∧
        a ∉ s ∧ b ∉ s ∧ kostochkaThreeConnGraph.Adj a b := by
      rcases hbridge with ⟨h1, h2⟩ | ⟨h4, h3⟩ | ⟨h5, h6⟩
      · exact ⟨1, 2, by decide, by decide, h1, h2, by rw [kostochkaThreeConnGraph_adj]; decide⟩
      · exact ⟨4, 3, by decide, by decide, h4, h3, by rw [kostochkaThreeConnGraph_adj]; decide⟩
      · exact ⟨5, 6, by decide, by decide, h5, h6, by rw [kostochkaThreeConnGraph_adj]; decide⟩
    let a' : ↑sᶜ := ⟨a, has⟩
    let b' : ↑sᶜ := ⟨b, hbs⟩
    have hab' : (kostochkaThreeConnGraph.induce sᶜ).Reachable a' b' :=
      (induce_adj.mpr hab).reachable
    have hreach_a (x : ↑sᶜ) : (kostochkaThreeConnGraph.induce sᶜ).Reachable x a' := by
      rcases kostochka_mem_left_or_right x.1 with hxL | hxR
      · refine reachable_induce_of_adj_or_eq ?_
        by_cases hxa : x = a'
        · exact .inl hxa
        · exact .inr ((kostochkaThreeConnGraph_adj x.1 a).mpr
            ⟨fun h ↦ hxa (Subtype.ext h), .inl ⟨hxL, haL⟩⟩)
      · refine (reachable_induce_of_adj_or_eq ?_).trans hab'.symm
        by_cases hxb : x = b'
        · exact .inl hxb
        · exact .inr ((kostochkaThreeConnGraph_adj x.1 b).mpr
            ⟨fun h ↦ hxb (Subtype.ext h), .inr (.inl ⟨hxR, hbR⟩)⟩)
    exact (hreach_a u).trans (hreach_a v).symm

private lemma not_exists_three_aligned_internallyDisjoint_aux :
    ¬∃ P : Fin 3 → kostochkaThreeConnGraph.Walk 0 7,
      (∀ i, (P i).IsPath) ∧
        Pairwise (fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
        ∀ i, IsAlignedWith (P i) kostochkaSpinePath := by
  rintro ⟨P, hpath, hdisj, hal⟩
  let A : Finset (Fin 8) := {1, 4, 5}
  let B : Fin 3 → Finset (Fin 8) := fun i ↦ A.filter (· ∈ (P i).support)
  have hB_sub (i : Fin 3) : B i ⊆ A := Finset.filter_subset _ _
  have hB_nonempty (i : Fin 3) : 1 ≤ (B i).card := by
    rw [Finset.one_le_card]
    cases hPi : P i with
    | @cons _ w _ h0w R =>
      refine ⟨w, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rcases (kostochka_adj_zero_iff w).mp h0w with rfl | rfl | rfl <;> decide
      · rw [hPi, Walk.support_cons]
        exact List.mem_cons_of_mem _ R.start_mem_support
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [Finset.mem_filter] at hvi hvj
    rcases (Walk.internallyDisjoint_def.mp (hdisj hij) v hvi.2 hvj.2) with rfl | rfl <;>
      simp [A] at hvi
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), (B i).card ≤ 3 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hB_disj hij)]
    exact (Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ hB_sub i)).trans (by decide)
  have hB_card (i : Fin 3) : (B i).card = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ (B j).card) (Finset.mem_univ i)
    have hrest : 2 ≤ ∑ j ∈ Finset.univ.erase i, (B j).card := by
      have hcard_erase : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      calc 2 = ∑ _j ∈ Finset.univ.erase i, 1 := by simp [hcard_erase]
        _ ≤ ∑ j ∈ Finset.univ.erase i, (B j).card := Finset.sum_le_sum fun j _ ↦ hB_nonempty j
    have hbi := hB_nonempty i
    have hle := hsum
    rw [← hsplit] at hle
    omega
  have hunion_eq : Finset.univ.biUnion B = A := by
    refine Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr fun i _ ↦ hB_sub i) ?_
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hB_disj hij)]
    have hA_card : A.card = 3 := by decide
    simp [hA_card, hB_card]
  obtain ⟨k, -, hk4⟩ := Finset.mem_biUnion.mp (hunion_eq ▸ (by decide : (4 : Fin 8) ∈ A))
  have hBk_eq : B k = {4} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hB_card k)
    obtain rfl : 4 = x := Finset.mem_singleton.mp (hx ▸ hk4)
    exact hx
  have hk1 : (1 : Fin 8) ∉ (P k).support := fun hm ↦ by
    have : (1 : Fin 8) ∈ ({4} : Finset (Fin 8)) := hBk_eq ▸ Finset.mem_filter.mpr ⟨by decide, hm⟩
    exact absurd (Finset.mem_singleton.mp this) (by decide)
  have hk5 : (5 : Fin 8) ∉ (P k).support := fun hm ↦ by
    have : (5 : Fin 8) ∈ ({4} : Finset (Fin 8)) := hBk_eq ▸ Finset.mem_filter.mpr ⟨by decide, hm⟩
    exact absurd (Finset.mem_singleton.mp this) (by decide)
  have hk4_supp : (4 : Fin 8) ∈ (P k).support := (Finset.mem_filter.mp hk4).2
  have hsub_43 : [(4 : Fin 8), 3] <+ (P k).support := by
    cases hPk : P k with
    | @cons _ w _ h0w R =>
      have hw1 : w ≠ 1 := fun heq ↦ hk1 (hPk ▸ heq ▸ by simp)
      have hw5 : w ≠ 5 := fun heq ↦ hk5 (hPk ▸ heq ▸ by simp)
      have hw4 : w = 4 := by
        rcases (kostochka_adj_zero_iff w).mp h0w with rfl | rfl | rfl
        exacts [(hw1 rfl).elim, rfl, (hw5 rfl).elim]
      subst hw4
      have h0R : (0 : Fin 8) ∉ R.support := by
        have hPk_path := hpath k
        rw [hPk, Walk.cons_isPath_iff] at hPk_path
        exact hPk_path.2
      cases hR : R with
      | @cons _ u _ h4u R' =>
        have hu0 : u ≠ 0 := fun heq ↦ h0R (hR ▸ heq ▸ by simp)
        have hu1 : u ≠ 1 := fun heq ↦ hk1 (hPk ▸ hR ▸ heq ▸ by simp)
        have hu5 : u ≠ 5 := fun heq ↦ hk5 (hPk ▸ hR ▸ heq ▸ by simp)
        have hu3 : u = 3 := by
          rcases (kostochka_adj_four_iff u).mp h4u with rfl | rfl | rfl | rfl
          exacts [(hu0 rfl).elim, (hu1 rfl).elim, rfl, (hu5 rfl).elim]
        subst hu3
        rw [Walk.support_cons, Walk.support_cons]
        exact (List.cons_sublist_cons.mpr
          (List.singleton_sublist.mpr R'.start_mem_support)).trans
          (List.sublist_cons_self _ _)
  have hk3_supp : (3 : Fin 8) ∈ (P k).support := hsub_43.subset (by simp)
  have hsub_34_spine : [(3 : Fin 8), 4] <+ kostochkaSpinePath.support := by
    rw [support_kostochkaSpinePath]
    decide
  have hsub_34 : [(3 : Fin 8), 4] <+ (P k).support :=
    isAlignedWith_def.mp (hal k) hk3_supp hk4_supp hsub_34_spine
  exact not_two_sublist_swap_of_nodup (hpath k).support_nodup hsub_34 hsub_43

/-- In `kostochkaThreeConnGraph`, which is `3`-vertex-connected, there do not exist three distinct
internally disjoint `0`–`7` paths all aligned with `kostochkaSpinePath`. -/
theorem not_exists_three_aligned_internallyDisjoint_kostochkaThreeConnGraph :
    ¬∃ P : Fin 3 → kostochkaThreeConnGraph.Walk 0 7,
      Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        Pairwise (fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
        ∀ i, IsAlignedWith (P i) kostochkaSpinePath :=
  fun ⟨P, _, hpath, hdisj, hal⟩ ↦
    not_exists_three_aligned_internallyDisjoint_aux ⟨P, hpath, hdisj, hal⟩

/-- In `kostochkaThreeConnGraph`, there do not exist three `0`–`7` paths pairwise internally
disjoint in the edge-and-vertex sense (`AreInternallyDisjoint`) and all aligned with
`kostochkaSpinePath`. -/
theorem not_exists_three_aligned_areInternallyDisjoint_kostochkaThreeConnGraph :
    ¬∃ P : Fin 3 → kostochkaThreeConnGraph.Walk 0 7,
      (∀ i, (P i).IsPath) ∧
        Pairwise (fun i j ↦ AreInternallyDisjoint (P i) (P j)) ∧
        ∀ i, IsAlignedWith (P i) kostochkaSpinePath := by
  rintro ⟨P, hpath, hdisj, hal⟩
  refine not_exists_three_aligned_internallyDisjoint_aux ⟨P, hpath, fun i j hij ↦ ?_, hal⟩
  exact ((hpath i).areInternallyDisjoint_iff (hpath j) (by decide)).mp (hdisj hij) |>.2

end ThreeConnectedCounterexample

/-! ### Cycle counterexample and `n = 3` sharpness witness -/

section CycleCounterexample

/-- For `3 ≤ n`, the cycle graph `SimpleGraph.cycleGraph n` is `2`-vertex-connected. -/
theorem cycleGraph_isVertexConnected_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsVertexConnected 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hK : (cycleGraph.cycle m).toSubgraph.coe.IsVertexConnected 2 :=
    cycleGraph.isCycle_cycle.isVertexConnected_two_toSubgraph
  let f : (cycleGraph.cycle m).toSubgraph.coe →g cycleGraph (m + 3) :=
    ⟨Subtype.val, fun h ↦ (cycleGraph.cycle m).toSubgraph.coe_adj_sub _ _ h⟩
  have hf_inj : Function.Injective f := Subtype.val_injective
  have hf_surj : Function.Surjective f := fun x ↦
    ⟨⟨x, (cycleGraph.cycle m).mem_verts_toSubgraph.mpr (cycleGraph.mem_support_cycle x)⟩, rfl⟩
  refine isVertexConnected_def.mpr ⟨?_, fun u v ↦ ?_⟩
  · rw [← ENat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)]
    exact hK.add_one_le_card
  · obtain ⟨u', rfl⟩ := hf_surj u
    obtain ⟨v', rfl⟩ := hf_surj v
    exact (hK.isVertexReachable u' v').map f hf_inj

private lemma cycleGraph_adj_zero_iff {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ v ↔ v = ⟨1, by omega⟩ ∨ v = ⟨n - 1, by omega⟩ := by
  rw [cycleGraph_adj', Fin.ext_iff, Fin.ext_iff]
  rcases Nat.eq_zero_or_pos v.val with hv0 | hvpos
  · rw [(Fin.ext hv0 : v = ⟨0, by omega⟩), Fin.sub_val_of_le (le_refl _)]
    dsimp; omega
  · have hlt : (⟨0, by omega⟩ : Fin n) < v := Fin.lt_def.mpr hvpos
    rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.sub_val_of_le (Fin.le_of_lt hlt)]
    dsimp; omega

private lemma cycleGraph_adj_one_iff {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).Adj ⟨1, by omega⟩ v ↔ v = ⟨0, by omega⟩ ∨ v = ⟨2, by omega⟩ := by
  rw [cycleGraph_adj', Fin.ext_iff, Fin.ext_iff]
  rcases lt_trichotomy v.val 1 with hv0 | hv1 | hvgt
  · have hlt : v < (⟨1, by omega⟩ : Fin n) := Fin.lt_def.mpr hv0
    rw [Fin.sub_val_of_le (Fin.le_of_lt hlt), Fin.coe_sub_iff_lt.mpr hlt]
    dsimp; omega
  · rw [(Fin.ext hv1 : v = ⟨1, by omega⟩), Fin.sub_val_of_le (le_refl _)]
    dsimp; omega
  · have hlt : (⟨1, by omega⟩ : Fin n) < v := Fin.lt_def.mpr hvgt
    rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.sub_val_of_le (Fin.le_of_lt hlt)]
    dsimp; omega

private lemma mem_support_last_of_not_eq_two_steps {n : ℕ} (hn : 4 ≤ n)
    {P : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨2, by omega⟩} (hP : P.IsPath) :
    P.support = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] ∨
      (⟨n - 1, by omega⟩ : Fin n) ∈ P.support := by
  cases P with
  | @cons _ w _ h0w R =>
    rcases (cycleGraph_adj_zero_iff (by omega) w).mp h0w with rfl | rfl
    · obtain ⟨hR, h0R⟩ := (Walk.cons_isPath_iff h0w R).mp hP
      cases R with
      | @cons _ u _ h1u R' =>
        rcases (cycleGraph_adj_one_iff (by omega) u).mp h1u with rfl | rfl
        · exact (h0R (by simp)).elim
        · obtain ⟨hR', h1R'⟩ := (Walk.cons_isPath_iff h1u R').mp hR
          cases R' with
          | nil => exact .inl (by simp [Walk.support_cons])
          | @cons _ z _ h2z R'' =>
            have hnodup := hR'.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnodup
            exact (hnodup.1 (by simp)).elim
    · exact .inr (by simp)

/-- For every `n ≥ 4`, `SimpleGraph.cycleGraph n` admits no two distinct `0`–`2` paths both aligned
with `cycleSpanningPath n`. Thus in the `2`-connected aligned-paths theorem, `P₂` cannot be
replaced by a second path to an arbitrary vertex `z'`. -/
theorem not_exists_two_aligned_paths_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    ¬∃ P₁ P₂ : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨2, by omega⟩,
      P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
        IsAlignedWith P₁ (cycleSpanningPath n (by omega)) ∧
        IsAlignedWith P₂ (cycleSpanningPath n (by omega)) := by
  rintro ⟨P₁, P₂, hne, hP₁, hP₂, hal₁, hal₂⟩
  have hQ : ∃ Q : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨2, by omega⟩,
      Q.IsPath ∧ IsAlignedWith Q (cycleSpanningPath n (by omega)) ∧
      (⟨n - 1, by omega⟩ : Fin n) ∈ Q.support := by
    rcases mem_support_last_of_not_eq_two_steps hn hP₁ with h1 | h1
    · rcases mem_support_last_of_not_eq_two_steps hn hP₂ with h2 | h2
      · exact (hne (Walk.ext_support (h1.trans h2.symm))).elim
      · exact ⟨P₂, hP₂, hal₂, h2⟩
    · exact ⟨P₁, hP₁, hal₁, h1⟩
  obtain ⟨Q, hQp, halQ, hlastQ⟩ := hQ
  have hne_end : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
    rw [ne_eq, Fin.ext_iff]; dsimp; omega
  have hsub_end : [⟨n - 1, by omega⟩, ⟨2, by omega⟩] <+ Q.support :=
    two_sublist_end_support Q hlastQ hne_end
  have hsub_spine : [⟨2, by omega⟩, ⟨n - 1, by omega⟩] <+
      (cycleSpanningPath n (by omega)).support := by
    rw [support_cycleSpanningPath]
    have hlt := two_sublist_of_lt (l := List.finRange n) (i := 2) (j := n - 1)
      (by omega) (by simp; omega)
    simpa [List.getElem_finRange] using hlt
  have hsub_al : [⟨2, by omega⟩, ⟨n - 1, by omega⟩] <+ Q.support :=
    isAlignedWith_def.mp halQ Q.end_mem_support hlastQ hsub_spine
  exact not_two_sublist_swap_of_nodup hQp.support_nodup hsub_al hsub_end

/-- Literal `v2` Remark 5 threshold (`5 ≤ n`, `diracnote4.tex`, line 178) of
`not_exists_two_aligned_paths_cycleGraph`: on `SimpleGraph.cycleGraph n` with `n ≥ 5`, there do
not exist two distinct `0`–`2` paths both aligned with `cycleSpanningPath n`. -/
theorem not_exists_two_aligned_paths_cycleGraph_five {n : ℕ} (hn : 5 ≤ n) :
    ¬∃ P₁ P₂ : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨2, by omega⟩,
      P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
        IsAlignedWith P₁ (cycleSpanningPath n (by omega)) ∧
        IsAlignedWith P₂ (cycleSpanningPath n (by omega)) :=
  not_exists_two_aligned_paths_cycleGraph (by omega)

/-- For every `n ≥ 4`, `SimpleGraph.cycleGraph n` admits no two internally disjoint `0`–`2` paths
(`AreInternallyDisjoint`) both aligned with `cycleSpanningPath n`. -/
theorem not_exists_two_aligned_areInternallyDisjoint_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    ¬∃ P₁ P₂ : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨2, by omega⟩,
      P₁.IsPath ∧ P₂.IsPath ∧ AreInternallyDisjoint P₁ P₂ ∧
        IsAlignedWith P₁ (cycleSpanningPath n (by omega)) ∧
        IsAlignedWith P₂ (cycleSpanningPath n (by omega)) := by
  rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, hal₁, hal₂⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
    rw [ne_eq, Fin.ext_iff]
    dsimp
    omega
  exact not_exists_two_aligned_paths_cycleGraph hn
    ⟨P₁, P₂, ((hP₁.areInternallyDisjoint_iff hP₂ hne).mp hdisj).1, hP₁, hP₂, hal₁, hal₂⟩

/-- Literal `v2` Remark 5 threshold (`5 ≤ n`, `diracnote4.tex`, line 178) in
`AreInternallyDisjoint` form: on `SimpleGraph.cycleGraph n` with `n ≥ 5`, there do not exist two
internally disjoint `0`–`2` paths both aligned with `cycleSpanningPath n`. -/
theorem not_exists_two_aligned_areInternallyDisjoint_cycleGraph_five {n : ℕ} (hn : 5 ≤ n) :
    ¬∃ P₁ P₂ : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨2, by omega⟩,
      P₁.IsPath ∧ P₂.IsPath ∧ AreInternallyDisjoint P₁ P₂ ∧
        IsAlignedWith P₁ (cycleSpanningPath n (by omega)) ∧
        IsAlignedWith P₂ (cycleSpanningPath n (by omega)) :=
  not_exists_two_aligned_areInternallyDisjoint_cycleGraph (by omega)

/-- Sharpness witness for `not_exists_two_aligned_paths_cycleGraph`: on
`SimpleGraph.cycleGraph 3`, there do exist two distinct internally disjoint `0`–`2` paths
(`0 → 1 → 2` and `0 → 2`) both aligned with `cycleSpanningPath 3`. -/
theorem exists_two_aligned_paths_cycleGraph_three :
    ∃ P₁ P₂ : (cycleGraph 3).Walk ⟨0, by decide⟩ ⟨2, by decide⟩,
      P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧ P₁.InternallyDisjoint P₂ ∧
        IsAlignedWith P₁ (cycleSpanningPath 3 (by decide)) ∧
        IsAlignedWith P₂ (cycleSpanningPath 3 (by decide)) := by
  let P₁ : (cycleGraph 3).Walk ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    Walk.cons (by decide : (cycleGraph 3).Adj ⟨0, by decide⟩ ⟨1, by decide⟩)
      (Walk.cons (by decide : (cycleGraph 3).Adj ⟨1, by decide⟩ ⟨2, by decide⟩) .nil)
  let P₂ : (cycleGraph 3).Walk ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    Walk.cons (by decide : (cycleGraph 3).Adj ⟨0, by decide⟩ ⟨2, by decide⟩) .nil
  have hP₁ : P₁.IsPath := by rw [Walk.isPath_def]; simp [P₁]
  have hP₂ : P₂.IsPath := by rw [Walk.isPath_def]; simp [P₂]
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have := congrArg Walk.support h
    simp [P₁, P₂] at this
  have hdisj : P₁.InternallyDisjoint P₂ := by
    rw [Walk.internallyDisjoint_def]
    intro v hv₁ hv₂
    fin_cases v <;> simp_all [P₁, P₂]
  have hal₁ : IsAlignedWith P₁ (cycleSpanningPath 3 (by decide)) := by
    rw [isAlignedWith_def]
    intro u v hu hv hsub
    simpa [P₁, support_cycleSpanningPath, List.finRange_succ] using hsub
  have hal₂ : IsAlignedWith P₂ (cycleSpanningPath 3 (by decide)) := by
    rw [isAlignedWith_def]
    intro u v hu hv hsub
    have hP₂_supp : P₂.support = [⟨0, by decide⟩, ⟨2, by decide⟩] := rfl
    rw [hP₂_supp] at hu hv ⊢
    rw [support_cycleSpanningPath] at hsub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [absurd hsub (by decide), by decide, absurd hsub (by decide), absurd hsub (by decide)]
  exact ⟨P₁, P₂, hne, hP₁, hP₂, hdisj, hal₁, hal₂⟩

end CycleCounterexample

end Papers.arxiv_2212_06897
