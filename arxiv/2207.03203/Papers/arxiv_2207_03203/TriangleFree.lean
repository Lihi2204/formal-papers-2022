module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, "Thresholds for the monochromatic clique transversal game", arXiv:2207.03203v1,
   https://arxiv.org/abs/2207.03203, DOI: https://doi.org/10.1016/j.exmath.2022.11.001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.KIndependence
public import Papers.arxiv_2207_03203.Basic

/-!
# MCT Thresholds for Triangle-Free Graphs

Formalization of Section 2 of Csilla Bujtás, Pakanun Dokyeesun, and
Sandi Klavžar, *Thresholds for the monochromatic clique transversal game* (`arXiv:2207.03203v1`).

For a finite triangle-free graph `G` without isolated vertices, every maximal clique of `G` is a
2-element edge `{u, v}`, so Alice's Alice-start threshold $a_1(G)$ is governed by the minimax
deletion / $k$-independence invariant, while Alice's Bob-start threshold $a_1'(G)$ equals
$\Delta(G)$. When `G` is triangle-free but contains $\ell \ge 1$ isolated vertices, Bob wins the
Bob-start $(a, 1)$-MCT game for every $a \ge 1$ (so $a_1'(G) = \infty$), whereas $a_1(G)$ increases
by the additive isolated-vertex shift $\ell$.

## Main declarations

- **Claim 1 and Claim 2**:
  `Papers.arxiv_2207_03203.mctAliceWins_of_min_max_kIndepNum_le`,
  `Papers.arxiv_2207_03203.mctBobWins_of_lt_min_max_maxDegree_induce_compl`.
- **Main threshold theorem and corollaries**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_eq_min_max_kIndepNum`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_eq_min_max_maxDegree`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_le_max_maxDegree_induce_compl`,
  `Papers.arxiv_2207_03203.exists_finset_max_maxDegree_induce_compl_eq_mctAliceThreshold`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_le_iff_of_cliqueFree_three`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_eq_maxDegree`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_le_maxDegree_of_cliqueFree_three`.
- **Isolated-vertex remark**:
  `Papers.arxiv_2207_03203.mctBobWins_false_of_exists_isIsolated`,
  `Papers.arxiv_2207_03203.mctBobStartThresholdENat_eq_top_of_exists_isIsolated`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_eq_min_max_isolated_induce`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_eq_min_max_isolated`.
- **Concrete non-vacuity and separation witnesses**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_four`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_four`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_four`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_pathGraph_four`,
  `Papers.arxiv_2207_03203.mctBobStartThresholdENat_bot_fin_two_sum_top_fin_two`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_bot_fin_two_sum_top_fin_two`,
  `Papers.arxiv_2207_03203.min_max_kIndepNum_bot_fin_two_sum_top_fin_two`.

## Source correspondence

- `main.tex` (Section 2, ):
  - : `Papers.arxiv_2207_03203.mctAliceWins_of_min_max_kIndepNum_le`.
  - : `Papers.arxiv_2207_03203.mctBobWins_of_lt_min_max_maxDegree_induce_compl`.
  - : `SimpleGraph.min_max_maxDegree_induce_compl_eq_kIndepNum` (imported from
    `PaperLib.Combinatorics.SimpleGraph.KIndependence`).
  - : `Papers.arxiv_2207_03203.mctAliceThreshold_eq_min_max_kIndepNum`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_eq_min_max_maxDegree`,
    `Papers.arxiv_2207_03203.mctBobStartThreshold_eq_maxDegree`.
  - Corollary (lines 229–230):
    `Papers.arxiv_2207_03203.mctAliceThreshold_le_maxDegree_of_cliqueFree_three`.
  - Remark (lines 232–243): `Papers.arxiv_2207_03203.mctBobWins_false_of_exists_isIsolated`,
    `Papers.arxiv_2207_03203.mctBobStartThresholdENat_eq_top_of_exists_isIsolated`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_eq_min_max_isolated_induce`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_eq_min_max_isolated`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03203

open SimpleGraph

/-! ### 1. Structural Helpers for Triangle-Free Graphs -/

section Helpers

private lemma mctAliceWins_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (a b : ℕ) (isAliceStart : Bool) : mctAliceWins G a b isAliceStart := by
  classical
  rw [mctAliceWins_def, Combinatorics.turnBreakerWins_def]
  refine Combinatorics.TurnBreakerWinsFrom.terminal (by simp) fun S hS hSub ↦ ?_
  exact (nonempty_of_mem_cliqueHyperedgesFinset (Finset.mem_coe.mp hS)).ne_empty
    (Finset.subset_empty.mp hSub)

private lemma card_le_two_of_isClique_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {s : Finset V} (hs : G.IsClique (s : Set V)) : s.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact htf t ⟨hs.subset (Finset.coe_subset.mpr hts), htc⟩

private lemma pair_mem_cliqueHyperedgesFinset_of_cliqueFree_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (htf : G.CliqueFree 3) {u v : V} (hadj : G.Adj u v) :
    ({u, v} : Finset V) ∈ G.cliqueHyperedgesFinset := by
  have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by simp [hadj]
  obtain ⟨t, ht, hsub⟩ :=
    exists_mem_cliqueHyperedgesFinset_of_isClique ⟨u, by simp⟩ hcl
  have htle : t.card ≤ 2 :=
    card_le_two_of_isClique_of_cliqueFree_three htf (isClique_of_mem_cliqueHyperedgesFinset ht)
  have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair hadj.ne
  have hEq : ({u, v} : Finset V) = t := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hEq ▸ ht

private def induceComplEmptyIso {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.induce (((∅ : Finset V)ᶜ : Finset V) : Set V) ≃g G where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, by simp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private def induceNotIsIsolatedComplIso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred G.IsIsolated] {A : Finset V}
    (hI : Finset.univ.filter G.IsIsolated ⊆ A) :
    (G.induce {v : V | ¬ G.IsIsolated v}).induce
      ((Finset.univ.filter fun v' : {v : V | ¬ G.IsIsolated v} ↦ v'.1 ∈ Aᶜ :
        Finset {v : V | ¬ G.IsIsolated v}) : Set {v : V | ¬ G.IsIsolated v}) ≃g
      G.induce ((Aᶜ : Finset V) : Set V) where
  toEquiv :=
    { toFun := fun v ↦ ⟨v.1.1, (Finset.mem_filter.mp (Finset.mem_coe.mp v.2)).2⟩
      invFun := fun v ↦
        have hvA : v.1 ∈ Aᶜ := Finset.mem_coe.mp v.2
        have hvNotIso : ¬ G.IsIsolated v.1 := fun hiso ↦
          Finset.mem_compl.mp hvA (hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩))
        ⟨⟨v.1, hvNotIso⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma card_eq_card_filter_isIsolated_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred G.IsIsolated] :
    Fintype.card V =
      (Finset.univ.filter G.IsIsolated).card + Fintype.card {v : V | ¬ G.IsIsolated v} := by
  rw [Fintype.card_subtype]
  simpa using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := G.IsIsolated)).symm

private lemma one_le_min_max_isolated_induce {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidablePred G.IsIsolated] :
    1 ≤ sInf {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
      Fintype.card {v : V | ¬ G.IsIsolated v} -
        (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k)} := by
  let S : Set ℕ := {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
    Fintype.card {v : V | ¬ G.IsIsolated v} -
      (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k)}
  obtain ⟨k, hk⟩ := Nat.sInf_mem (s := S) ⟨_, 0, rfl⟩
  change 1 ≤ sInf S
  rw [hk]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · by_cases hiso : ∃ v : V, G.IsIsolated v
    · obtain ⟨v, hv⟩ := hiso
      have hpos : 1 ≤ (Finset.univ.filter G.IsIsolated).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      have hle := (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum_le_card 0
      omega
    · push Not at hiso
      obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨w₀, hadj⟩ := G.neighborSet_nonempty.mpr (hiso v₀)
      have hk0_lt : (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum 0 <
          Fintype.card {v : V | ¬ G.IsIsolated v} := by
        let G' := G.induce {v : V | ¬ G.IsIsolated v}
        obtain ⟨s, hs⟩ := G'.exists_isNKIndepSet_kIndepNum 0
        rw [← hs.card_eq]
        refine lt_of_le_of_ne s.card_le_univ fun hEq ↦ ?_
        have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hEq)
        have hind : G'.IsIndepSet Set.univ := by
          rw [← G'.isKIndepSet_zero_iff_isIndepSet, ← Finset.coe_univ, ← huniv]
          exact hs.isKIndepSet
        have hadj' : G'.Adj ⟨v₀, hiso v₀⟩ ⟨w₀, hiso w₀⟩ := hadj
        exact hind (Set.mem_univ ⟨v₀, hiso v₀⟩) (Set.mem_univ ⟨w₀, hiso w₀⟩) hadj'.ne hadj'
      omega
  · exact hkpos.trans_le (le_max_left _ _)

private lemma isKIndepSet_map_subtype_of_induce {V : Type*} {G : SimpleGraph V}
    {P : V → Prop} {k : ℕ} {Y' : Finset {v : V | P v}}
    (hY' : (G.induce {v : V | P v}).IsKIndepSet k (Y' : Set {v : V | P v})) :
    G.IsKIndepSet k ((Y'.map (Function.Embedding.subtype _) : Finset V) : Set V) := by
  rw [isKIndepSet_iff]
  intro v hv
  rw [Finset.mem_coe, Finset.mem_map] at hv
  obtain ⟨v', hvY', rfl⟩ := hv
  have hinter : G.neighborSet v'.1 ∩
      ((Y'.map (Function.Embedding.subtype _) : Finset V) : Set V) =
      Subtype.val '' ((G.induce {v : V | P v}).neighborSet v' ∩ (Y' : Set {v : V | P v})) := by
    ext w
    simp only [Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coe_subtype, Set.mem_image, induce_adj, Subtype.exists]
    refine ⟨fun ⟨hadj, u, hu, huY', hEq⟩ ↦ ⟨u, hu, ⟨hEq.symm ▸ hadj, huY'⟩, hEq⟩,
      fun ⟨u, hu, ⟨hadj, huY'⟩, hEq⟩ ↦ ⟨hEq ▸ hadj, u, hu, huY', hEq⟩⟩
  dsimp only [Function.Embedding.coe_subtype]
  rw [hinter]
  refine ⟨(hY'.finite_neighborSet_inter hvY').image Subtype.val, ?_⟩
  rw [Set.ncard_image_of_injective _ Subtype.val_injective]
  exact hY'.ncard_neighborSet_inter_le hvY'

private lemma exists_superset_card_eq {V : Type*} [Fintype V]
    {A : Finset V} {a : ℕ} (hAa : A.card ≤ a) (haV : a ≤ Fintype.card V) :
    ∃ Q : Finset V, A ⊆ Q ∧ Q.card = a := by
  classical
  have hAdd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  rw [Finset.card_univ] at hAdd
  obtain ⟨R, hRU, hRCard⟩ :=
    Finset.exists_subset_card_eq (by omega : a - A.card ≤ (Finset.univ \ A).card)
  have hDisj : Disjoint A R :=
    Finset.disjoint_left.mpr fun _ hxA hxR ↦ (Finset.mem_sdiff.mp (hRU hxR)).2 hxA
  refine ⟨A ∪ R, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hDisj, hRCard]
  omega

private lemma mctAliceWins_of_min_max_isolated_induce_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidablePred G.IsIsolated] (htf : G.CliqueFree 3) {a : ℕ}
    (ha : sInf {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
      Fintype.card {v : V | ¬ G.IsIsolated v} -
        (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k)} ≤ a) :
    mctAliceWins G a 1 true := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact mctAliceWins_of_isEmpty G a 1 true
  · have ha1 : 1 ≤ a := (one_le_min_max_isolated_induce G).trans ha
    let G' := G.induce {v : V | ¬ G.IsIsolated v}
    let S : Set ℕ := {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
      Fintype.card {v : V | ¬ G.IsIsolated v} - G'.kIndepNum k)}
    obtain ⟨k, hk⟩ := Nat.sInf_mem (s := S) ⟨_, 0, rfl⟩
    have hms : sInf S ≤ a := ha
    have hka : k ≤ a := (le_max_left _ _).trans (hk.symm.le.trans hms)
    have hrem : (Finset.univ.filter G.IsIsolated).card +
        Fintype.card {v : V | ¬ G.IsIsolated v} - G'.kIndepNum k ≤ a :=
      (le_max_right _ _).trans (hk.symm.le.trans hms)
    classical
    rw [mctAliceWins_iff_breakerWins, Combinatorics.turnBreakerWins_def]
    by_cases hVa : Fintype.card V ≤ a
    · have hUnivNe : (Finset.univ \ ((∅ : Finset V) ∪ ∅)).Nonempty := by simp
      have hCardEq : (Finset.univ : Finset V).card =
          min a (Finset.univ \ ((∅ : Finset V) ∪ ∅)).card := by
        simp [min_eq_right hVa]
      refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos ha1 hUnivNe (by simp) hCardEq ?_
      refine Combinatorics.TurnBreakerWinsFrom.terminal (by simp) fun e he hSub ↦ ?_
      exact (nonempty_of_mem_cliqueHyperedgesFinset (Finset.mem_coe.mp he)).ne_empty
        (Finset.subset_empty.mp hSub)
    · have haV : a < Fintype.card V := Nat.lt_of_not_le hVa
      obtain ⟨Y', hY'⟩ := G'.exists_isNKIndepSet_kIndepNum k
      let Y : Finset V := Y'.map (Function.Embedding.subtype _)
      have hY_indep : G.IsKIndepSet k (Y : Set V) :=
        isKIndepSet_map_subtype_of_induce hY'.isKIndepSet
      have hI_sub : Finset.univ.filter G.IsIsolated ⊆ Yᶜ := fun v hv ↦ by
        rw [Finset.mem_compl]
        intro hvY
        obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hvY
        exact v'.2 (Finset.mem_filter.mp hv).2
      have hcard_split : Fintype.card V =
          (Finset.univ.filter G.IsIsolated).card + Fintype.card {v : V | ¬ G.IsIsolated v} :=
        card_eq_card_filter_isIsolated_add G
      have hYc_card : Yᶜ.card ≤ a := by
        rw [Finset.card_compl, Finset.card_map, hY'.card_eq, hcard_split]
        exact hrem
      obtain ⟨Q, hYcQ, hQCard⟩ := exists_superset_card_eq hYc_card haV.le
      have hUnivNe : (Finset.univ \ ((∅ : Finset V) ∪ ∅)).Nonempty := by simp
      have hQCardMin : Q.card = min a (Finset.univ \ ((∅ : Finset V) ∪ ∅)).card := by
        simp [hQCard, haV.le]
      refine Combinatorics.TurnBreakerWinsFrom.breakerStep
        one_pos ha1 hUnivNe (by simp) hQCardMin ?_
      rw [Finset.empty_union]
      refine Combinatorics.turnBreakerWinsFrom_one_of_two_le_card ha1 (Finset.disjoint_empty_left Q)
        (fun e _ hM ↦ by simp at hM) (fun e he hDisj ↦ ?_) (fun v hv ↦ ?_)
      · have hnot1 : e.card ≠ 1 := by
          intro h1
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
          have hiso : G.IsIsolated v := mem_cliqueHyperedgesFinset_singleton_iff_isIsolated.mp he
          have hvQ : v ∈ Q := hYcQ (hI_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩))
          exact Finset.disjoint_left.mp hDisj (Finset.mem_singleton_self v) hvQ
        have hpos : 1 ≤ e.card := (nonempty_of_mem_cliqueHyperedgesFinset he).card_pos
        have hinter : e ∩ (Finset.univ \ (∅ ∪ Q)) = e := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.empty_union,
            true_and, and_iff_left_iff_imp]
          exact fun hx ↦ Finset.disjoint_left.mp hDisj hx
        rw [hinter]
        omega
      · have hvNotQ : v ∉ Q := by
          simpa using (Finset.mem_sdiff.mp hv).2
        have hvY : v ∈ Y := by
          by_contra hvNotY
          exact hvNotQ (hYcQ (Finset.mem_compl.mpr hvNotY))
        let ℱv := G.cliqueHyperedgesFinset.filter fun e ↦ Disjoint e Q ∧ v ∈ e
        have hsub : ℱv ⊆ (G.neighborFinset v ∩ Y).image (fun w ↦ ({v, w} : Finset V)) := by
          intro e heℱ
          obtain ⟨he, hDisj, hve⟩ := Finset.mem_filter.mp heℱ
          have hle2 : e.card ≤ 2 := card_le_two_of_isClique_of_cliqueFree_three htf
            (isClique_of_mem_cliqueHyperedgesFinset he)
          have hnot1 : e.card ≠ 1 := by
            intro h1
            obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
            have hiso : G.IsIsolated u := mem_cliqueHyperedgesFinset_singleton_iff_isIsolated.mp he
            have huQ : u ∈ Q := hYcQ (hI_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩))
            exact Finset.disjoint_left.mp hDisj (Finset.mem_singleton_self u) huQ
          have hpos : 1 ≤ e.card := (nonempty_of_mem_cliqueHyperedgesFinset he).card_pos
          have hcard2 : e.card = 2 := by omega
          have herase : (e.erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hve, hcard2]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
          have hwMem : w ∈ e.erase v := by rw [hw]; simp
          have hwne : w ≠ v := (Finset.mem_erase.mp hwMem).1
          have hwe : w ∈ e := (Finset.mem_erase.mp hwMem).2
          have hadj : G.Adj v w :=
            (isClique_of_mem_cliqueHyperedgesFinset he) hve hwe hwne.symm
          have hwNotQ : w ∉ Q := Finset.disjoint_left.mp hDisj hwe
          have hwY : w ∈ Y := by
            by_contra hwNotY
            exact hwNotQ (hYcQ (Finset.mem_compl.mpr hwNotY))
          refine Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hadj,
            hwY⟩, ?_⟩
          ext x
          rw [Finset.mem_insert, Finset.mem_singleton]
          by_cases hxv : x = v
          · subst hxv; simp [hve]
          · have : x ∈ e.erase v ↔ x = w := by rw [hw, Finset.mem_singleton]
            simpa [Finset.mem_erase, hxv] using this.symm
        have hncard : (G.neighborFinset v ∩ Y).card ≤ k := by
          have hcoe : ((G.neighborFinset v ∩ Y : Finset V) : Set V) =
              G.neighborSet v ∩ (Y : Set V) := by
            ext x
            simp
          rw [← Set.ncard_coe_finset, hcoe]
          exact hY_indep.ncard_neighborSet_inter_le hvY
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hncard.trans hka)

private lemma turnMakerWinsFrom_one_of_lt_maxDegree_induce_compl {V : Type*} [Fintype V]
    [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hPair : ∀ ⦃u v : V⦄, G.Adj u v → ({u, v} : Finset V) ∈ G.cliqueHyperedgesFinset)
    {a : ℕ} (ha : 1 ≤ a) {A₁ : Finset V}
    (hDeg : a < (G.induce ((A₁ᶜ : Finset V) : Set V)).maxDegree) :
    Combinatorics.TurnMakerWinsFrom 1 a (G.cliqueHyperedgesFinset : Set (Finset V)) true ∅ A₁ := by
  let H := G.induce ((A₁ᶜ : Finset V) : Set V)
  have hne_sub : Nonempty ((A₁ᶜ : Finset V) : Set V) := by
    by_contra hEmp
    have hZero : (G.induce ((A₁ᶜ : Finset V) : Set V)).maxDegree = 0 :=
      Nat.le_zero.mp ((G.induce ((A₁ᶜ : Finset V) : Set V)).maxDegree_le_of_forall_degree_le 0
        fun x ↦ False.elim (hEmp ⟨x⟩))
    omega
  obtain ⟨v', hv'⟩ := H.exists_maximal_degree_vertex
  let v : V := v'.1
  have hvA₁ : v ∉ A₁ := Finset.mem_compl.mp (Finset.mem_coe.mp v'.2)
  have hvU₁ : v ∈ Finset.univ \ ((∅ : Finset V) ∪ A₁) := by simp [hvA₁]
  have hU₁ : (Finset.univ \ ((∅ : Finset V) ∪ A₁)).Nonempty := ⟨v, hvU₁⟩
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos ha hU₁
    (Finset.singleton_subset_iff.mpr hvU₁)
    (by rw [Finset.card_singleton, Nat.min_eq_left hU₁.card_pos]) ?_
  rw [Finset.empty_union]
  let N : Finset V := (H.neighborFinset v').map (Function.Embedding.subtype _)
  have hN_card : a < N.card := by
    rw [Finset.card_map, card_neighborFinset_eq_degree, ← hv']
    exact hDeg
  have hN_sub : N ⊆ Finset.univ \ (({v} : Finset V) ∪ A₁) := by
    intro w hw
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    have hadj' : H.Adj v' w' := (mem_neighborFinset H v' w').mp hw'
    have hwA₁ : w'.1 ∉ A₁ := Finset.mem_compl.mp (Finset.mem_coe.mp w'.2)
    have hne : w'.1 ≠ v := fun hEq ↦ hadj'.ne (Subtype.ext hEq).symm
    simp [hne, hwA₁]
  have hU₂ : (Finset.univ \ (({v} : Finset V) ∪ A₁)).Nonempty :=
    ⟨_, hN_sub (Finset.card_pos.mp (by omega : 0 < N.card)).choose_spec⟩
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos ha hU₂ fun Q hQSub hQCard ↦ ?_
  have hQa : Q.card ≤ a := hQCard ▸ Nat.min_le_left _ _
  have hDiff : (N \ Q).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
    have hLe := Finset.card_le_card hEmp
    omega
  obtain ⟨w, hwDiff⟩ := hDiff
  have hwN : w ∈ N := (Finset.mem_sdiff.mp hwDiff).1
  have hwNotQ : w ∉ Q := (Finset.mem_sdiff.mp hwDiff).2
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hwN
  have hadj : G.Adj v w'.1 := (mem_neighborFinset H v' w').mp hw'
  have hwU₂ : w'.1 ∈ Finset.univ \ (({v} : Finset V) ∪ A₁) := hN_sub hwN
  have hwU₃ : w'.1 ∈ Finset.univ \ (({v} : Finset V) ∪ (A₁ ∪ Q)) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and] at hwU₂ ⊢
    exact fun h ↦ h.elim (fun hv' ↦ hwU₂ (Or.inl hv'))
      fun hAQ ↦ hAQ.elim (fun hA ↦ hwU₂ (Or.inr hA)) hwNotQ
  have hU₃ : (Finset.univ \ (({v} : Finset V) ∪ (A₁ ∪ Q))).Nonempty := ⟨w'.1, hwU₃⟩
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos ha hU₃
    (Finset.singleton_subset_iff.mpr hwU₃)
    (by rw [Finset.card_singleton, Nat.min_eq_left hU₃.card_pos]) ?_
  exact Combinatorics.TurnMakerWinsFrom.of_mem one_pos ha (Finset.mem_coe.mpr (hPair hadj))
    (fun x hx ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp)

private lemma mctBobWins_of_lt_min_max_isolated_induce {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidablePred G.IsIsolated] (htf : G.CliqueFree 3) {a : ℕ}
    (ha : 1 ≤ a)
    (hlt : a < sInf {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
      Fintype.card {v : V | ¬ G.IsIsolated v} -
        (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k)}) :
    mctBobWins G a 1 true := by
  classical
  let I : Finset V := Finset.univ.filter G.IsIsolated
  let G' := G.induce {v : V | ¬ G.IsIsolated v}
  have hcard_split : Fintype.card V = I.card + Fintype.card {v : V | ¬ G.IsIsolated v} :=
    card_eq_card_filter_isIsolated_add G
  have haV : a < Fintype.card V := by
    have hle0 : sInf {m : ℕ | ∃ k : ℕ, m = max k (I.card +
        Fintype.card {v : V | ¬ G.IsIsolated v} - G'.kIndepNum k)} ≤
        max 0 (I.card + Fintype.card {v : V | ¬ G.IsIsolated v} - G'.kIndepNum 0) :=
      Nat.sInf_le ⟨0, rfl⟩
    have hleV : max 0 (I.card + Fintype.card {v : V | ¬ G.IsIsolated v} - G'.kIndepNum 0) ≤
        Fintype.card V := by
      rw [hcard_split]
      omega
    exact hlt.trans_le (hle0.trans hleV)
  rw [mctBobWins_iff_makerWins, Bool.not_true, Combinatorics.turnMakerWins_def]
  have hUnivNe : (Finset.univ \ ((∅ : Finset V) ∪ ∅)).Nonempty := by simp
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos ha hUnivNe fun A₁ hA₁Sub hA₁Card ↦ ?_
  rw [Finset.empty_union]
  have hA₁_eq : A₁.card = a := by
    simpa [min_eq_left haV.le] using hA₁Card
  by_cases hI : I ⊆ A₁
  · let k : ℕ := (G.induce ((A₁ᶜ : Finset V) : Set V)).maxDegree
    let Y' : Finset {v : V | ¬ G.IsIsolated v} := Finset.univ.filter fun v' ↦ v'.1 ∈ A₁ᶜ
    have hY'_iso : G'.induce (Y' : Set {v : V | ¬ G.IsIsolated v}) ≃g
        G.induce ((A₁ᶜ : Finset V) : Set V) :=
      induceNotIsIsolatedComplIso G hI
    have hY'_indep : G'.IsKIndepSet k (Y' : Set {v : V | ¬ G.IsIsolated v}) := by
      rw [G'.isKIndepSet_finset_iff_maxDegree_induce_le, hY'_iso.maxDegree_eq]
    have hY'_card : Y'.card = (A₁ᶜ).card := by
      refine Finset.card_bij (fun v' _ ↦ v'.1) (fun v' hv' ↦ (Finset.mem_filter.mp hv').2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
      have hvNotIso : ¬ G.IsIsolated v := fun hiso ↦
        Finset.mem_compl.mp hv (hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩))
      exact ⟨⟨v, hvNotIso⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hk_le : Y'.card ≤ G'.kIndepNum k := hY'_indep.card_le_kIndepNum
    have hG'_le : G'.kIndepNum k ≤ Fintype.card {v : V | ¬ G.IsIsolated v} :=
      G'.kIndepNum_le_card k
    have hAc_card : (A₁ᶜ).card = Fintype.card V - a := by rw [Finset.card_compl, hA₁_eq]
    have hsub_le : I.card + Fintype.card {v : V | ¬ G.IsIsolated v} - G'.kIndepNum k ≤ a := by
      omega
    have hk_bound : a < max k (I.card + Fintype.card {v : V | ¬ G.IsIsolated v} -
        G'.kIndepNum k) :=
      hlt.trans_le (Nat.sInf_le ⟨k, rfl⟩)
    have hak : a < k := by omega
    exact turnMakerWinsFrom_one_of_lt_maxDegree_induce_compl
      (fun _ _ hadj ↦ pair_mem_cliqueHyperedgesFinset_of_cliqueFree_three htf hadj) ha hak
  · rw [Finset.not_subset] at hI
    obtain ⟨v, hvI, hvNotA₁⟩ := hI
    have hiso : G.IsIsolated v := (Finset.mem_filter.mp hvI).2
    have hMem : ({v} : Finset V) ∈ G.cliqueHyperedgesFinset :=
      mem_cliqueHyperedgesFinset_singleton_iff_isIsolated.mpr hiso
    have hvU : v ∈ Finset.univ \ ((∅ : Finset V) ∪ A₁) := by simp [hvNotA₁]
    have hU : (Finset.univ \ ((∅ : Finset V) ∪ A₁)).Nonempty := ⟨v, hvU⟩
    refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos ha hU
      (Finset.singleton_subset_iff.mpr hvU)
      (by rw [Finset.card_singleton, Nat.min_eq_left hU.card_pos]) ?_
    exact Combinatorics.TurnMakerWinsFrom.of_mem one_pos ha (Finset.mem_coe.mpr hMem) (by simp)

end Helpers

/-! ### 2. Claims 1 and 2 -/

section Claims

variable {V : Type*} [Fintype V]

/-- If `G` is a finite triangle-free graph without isolated vertices and
$\min_{k \ge 0} \max\{k, |V| - \alpha_k(G)\} \le a$, then Alice wins the Alice-start $(a, 1)$-MCT
game on `G`. -/
theorem mctAliceWins_of_min_max_kIndepNum_le {G : SimpleGraph V} (htf : G.CliqueFree 3)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) {a : ℕ}
    (ha : sInf {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)} ≤ a) :
    mctAliceWins G a 1 true := by
  classical
  have hFilter : Finset.univ.filter G.IsIsolated = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun v _ ↦ hiso v
  have hCard : Fintype.card {v : V | ¬ G.IsIsolated v} = Fintype.card V := by
    have hsplit := card_eq_card_filter_isIsolated_add G
    rw [hFilter, Finset.card_empty, Nat.zero_add] at hsplit
    exact hsplit.symm
  have hEq : {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
      Fintype.card {v : V | ¬ G.IsIsolated v} -
        (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k)} =
      {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)} := by
    ext m
    refine exists_congr fun k ↦ ?_
    have hk := G.kIndepNum_eq_kIndepNum_induce_not_isIsolated_add k
    rw [hFilter, Finset.card_empty, Nat.add_zero] at hk
    rw [hFilter, Finset.card_empty, Nat.zero_add, hCard, ← hk]
  exact mctAliceWins_of_min_max_isolated_induce_le htf (hEq ▸ ha)

/-- If `G` is a finite triangle-free graph without isolated vertices, `1 ≤ a`, and
$a < \min_{X \subseteq V} \max\{\Delta(G - X), |X|\}$, then Bob wins the Alice-start $(a, 1)$-MCT
game on `G`. -/
theorem mctBobWins_of_lt_min_max_maxDegree_induce_compl [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v) {a : ℕ}
    (ha : 1 ≤ a)
    (hlt : a < sInf {m : ℕ | ∃ X : Finset V,
      m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card}) :
    mctBobWins G a 1 true := by
  have haV : a < Fintype.card V := by
    have hle : sInf {m : ℕ | ∃ X : Finset V,
        m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card} ≤ Fintype.card V := by
      let H := G.induce (((Finset.univ : Finset V)ᶜ : Finset V) : Set V)
      have hDeg0 : H.maxDegree = 0 :=
        Nat.le_zero.mp (H.maxDegree_le_of_forall_degree_le 0 fun x ↦ by
          have hx := x.2
          simp at hx)
      have hMem : sInf {m : ℕ | ∃ X : Finset V,
          m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card} ≤
          max H.maxDegree (Finset.univ : Finset V).card :=
        Nat.sInf_le ⟨Finset.univ, rfl⟩
      simpa [hDeg0] using hMem
    exact hlt.trans_le hle
  rw [mctBobWins_iff_makerWins, Bool.not_true, Combinatorics.turnMakerWins_def]
  have hUnivNe : (Finset.univ \ ((∅ : Finset V) ∪ ∅)).Nonempty := by
    rw [Finset.empty_union, Finset.sdiff_empty, Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]
    omega
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos ha hUnivNe fun A₁ _ hA₁Card ↦ ?_
  rw [Finset.empty_union]
  have hA₁_eq : A₁.card = a := by
    simpa [min_eq_left haV.le] using hA₁Card
  have hMax : a < max ((G.induce ((A₁ᶜ : Finset V) : Set V)).maxDegree) A₁.card :=
    hlt.trans_le (Nat.sInf_le ⟨A₁, rfl⟩)
  have hDeg : a < (G.induce ((A₁ᶜ : Finset V) : Set V)).maxDegree := by omega
  refine turnMakerWinsFrom_one_of_lt_maxDegree_induce_compl (fun u v hadj ↦ ?_) ha hDeg
  exact (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso).mpr
    ⟨u, v, hadj.ne, hadj, rfl⟩

end Claims

/-! ### 3. Main Threshold Theorem and Corollaries -/

section ThresholdTheorem

variable {V : Type*} [Fintype V]

/-- **$k$-independence threshold formula**: for every nonempty finite triangle-free graph `G`
without isolated vertices,
$$a_1(G) = \min_{k \ge 0} \max\{k, |V| - \alpha_k(G)\}.$$ -/
theorem mctAliceThreshold_eq_min_max_kIndepNum [Nonempty V] {G : SimpleGraph V}
    (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    mctAliceThreshold G 1 =
      sInf {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)} := by
  let S : Set ℕ := {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)}
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨k₀, hk₀⟩ := Nat.sInf_mem hne
  have hm₀ : 1 ≤ sInf S := by
    rw [hk₀]
    rcases Nat.eq_zero_or_pos k₀ with rfl | hkpos
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨w₀, hadj⟩ := G.neighborSet_nonempty.mpr (hiso v₀)
      have hk_lt : G.kIndepNum 0 < Fintype.card V := by
        obtain ⟨s, hs⟩ := G.exists_isNKIndepSet_kIndepNum 0
        rw [← hs.card_eq]
        refine lt_of_le_of_ne s.card_le_univ fun hEq ↦ ?_
        have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hEq)
        have hind : G.IsIndepSet Set.univ := by
          rw [← G.isKIndepSet_zero_iff_isIndepSet, ← Finset.coe_univ, ← huniv]
          exact hs.isKIndepSet
        exact hind (Set.mem_univ v₀) (Set.mem_univ w₀) hadj.ne hadj
      omega
    · exact hkpos.trans_le (le_max_left _ _)
  have hLe : mctAliceThreshold G 1 ≤ sInf S :=
    (mctAliceWins_iff_le_mctAliceThreshold hm₀ le_rfl G).mp
      (mctAliceWins_of_min_max_kIndepNum_le htf hiso le_rfl)
  refine le_antisymm hLe ?_
  by_contra! hlt
  have ha1 : 1 ≤ mctAliceThreshold G 1 := one_le_mctAliceThreshold le_rfl G
  have hAlice : mctAliceWins G (mctAliceThreshold G 1) 1 true :=
    (mctAliceWins_iff_le_mctAliceThreshold ha1 le_rfl G).mpr le_rfl
  classical
  have hltDeg : mctAliceThreshold G 1 < sInf {m : ℕ | ∃ X : Finset V,
      m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card} := by
    rwa [G.min_max_maxDegree_induce_compl_eq_kIndepNum]
  have hBob : mctBobWins G (mctAliceThreshold G 1) 1 true :=
    mctBobWins_of_lt_min_max_maxDegree_induce_compl htf hiso ha1 hltDeg
  exact (mctAliceWins_iff_not_mctBobWins ha1 one_pos G true).mp hAlice hBob

/-- **Deletion-degree threshold formula**: for every nonempty finite triangle-free graph `G`
without isolated vertices,
$$a_1(G) = \min_{X \subseteq V} \max\{\Delta(G - X), |X|\}.$$ -/
theorem mctAliceThreshold_eq_min_max_maxDegree [Nonempty V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    mctAliceThreshold G 1 =
      sInf {m : ℕ | ∃ X : Finset V,
        m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card} := by
  rw [mctAliceThreshold_eq_min_max_kIndepNum htf hiso,
    ← G.min_max_maxDegree_induce_compl_eq_kIndepNum]

/-- Upper bound form of the deletion-degree threshold formula: for every vertex subset `X`,
`mctAliceThreshold G 1 ≤ max ((G.induce (Xᶜ)).maxDegree) X.card` when `G` is nonempty,
triangle-free, and isolate-free. -/
theorem mctAliceThreshold_le_max_maxDegree_induce_compl [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) (X : Finset V) :
    mctAliceThreshold G 1 ≤ max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card := by
  rw [mctAliceThreshold_eq_min_max_maxDegree htf hiso]
  exact Nat.sInf_le ⟨X, rfl⟩

/-- Attainment form of the deletion-degree threshold formula: for every nonempty finite
triangle-free graph `G` without isolated vertices, there exists `X : Finset V` attaining
`mctAliceThreshold G 1`. -/
theorem exists_finset_max_maxDegree_induce_compl_eq_mctAliceThreshold [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ X : Finset V,
      max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card = mctAliceThreshold G 1 := by
  rw [mctAliceThreshold_eq_min_max_maxDegree htf hiso]
  exact G.exists_min_max_maxDegree_induce_compl.2

/-- Equivalence characterization of `mctAliceThreshold G 1 ≤ a` for nonempty finite triangle-free
graphs without isolated vertices. -/
theorem mctAliceThreshold_le_iff_of_cliqueFree_three [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) {a : ℕ} :
    mctAliceThreshold G 1 ≤ a ↔
      ∃ X : Finset V, max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card ≤ a := by
  refine ⟨fun h ↦ ?_, fun ⟨X, hX⟩ ↦
    (mctAliceThreshold_le_max_maxDegree_induce_compl htf hiso X).trans hX⟩
  obtain ⟨X, hX⟩ := exists_finset_max_maxDegree_induce_compl_eq_mctAliceThreshold htf hiso
  exact ⟨X, hX ▸ h⟩

/-- **Bob-start threshold formula**: for every nonempty finite triangle-free graph `G` without
isolated vertices, $a_1'(G) = \Delta(G)$. -/
theorem mctBobStartThreshold_eq_maxDegree [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    mctBobStartThreshold G 1 = G.maxDegree := by
  classical
  have hLe : mctBobStartThreshold G 1 ≤ G.maxDegree :=
    (mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le hiso fun v ↦
      (card_filter_cliqueHyperedgesFinset_of_cliqueFree_three htf hiso).le.trans
        (G.degree_le_maxDegree v)).2
  refine le_antisymm hLe ?_
  by_contra! hlt
  have ha1 : 1 ≤ mctBobStartThreshold G 1 := one_le_mctBobStartThreshold hiso
  have hAlice : mctAliceWins G (mctBobStartThreshold G 1) 1 false :=
    (mctAliceWins_false_iff_le_mctBobStartThreshold ha1 hiso).mpr le_rfl
  have hDeg : mctBobStartThreshold G 1 <
      (G.induce (((∅ : Finset V)ᶜ : Finset V) : Set V)).maxDegree := by
    rwa [(induceComplEmptyIso G).maxDegree_eq]
  have hBob : mctBobWins G (mctBobStartThreshold G 1) 1 false := by
    rw [mctBobWins_iff_makerWins, Bool.not_false, Combinatorics.turnMakerWins_def]
    exact turnMakerWinsFrom_one_of_lt_maxDegree_induce_compl (fun u v hadj ↦
      (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso).mpr
        ⟨u, v, hadj.ne, hadj, rfl⟩) ha1 hDeg
  exact (mctAliceWins_iff_not_mctBobWins ha1 one_pos G false).mp hAlice hBob

/-- Direct corollary of the deletion-degree threshold formula (`X = ∅`): for every nonempty finite
triangle-free graph `G` without isolated vertices, $a_1(G) \le \Delta(G)$. -/
theorem mctAliceThreshold_le_maxDegree_of_cliqueFree_three [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    mctAliceThreshold G 1 ≤ G.maxDegree := by
  classical
  have hle := mctAliceThreshold_le_max_maxDegree_induce_compl htf hiso ∅
  simpa [(induceComplEmptyIso G).maxDegree_eq] using hle

end ThresholdTheorem

/-! ### 4. Isolated-Vertex Remark -/

section IsolatedRemark

variable {V : Type*} [Fintype V]

/-- If `G` contains at least one isolated vertex, then Bob wins the Bob-start `(a, 1)`-MCT game on
`G` for every `a ≥ 1` by claiming an isolated vertex on his first turn. -/
theorem mctBobWins_false_of_exists_isIsolated {G : SimpleGraph V}
    (hiso : ∃ v : V, G.IsIsolated v) {a : ℕ} (ha : 1 ≤ a) :
    mctBobWins G a 1 false := by
  classical
  obtain ⟨v, hv⟩ := hiso
  have hMem : ({v} : Finset V) ∈ G.cliqueHyperedgesFinset :=
    mem_cliqueHyperedgesFinset_singleton_iff_isIsolated.mpr hv
  rw [mctBobWins_iff_makerWins, Bool.not_false, Combinatorics.turnMakerWins_def]
  have hU : (Finset.univ \ ((∅ : Finset V) ∪ ∅)).Nonempty := ⟨v, by simp⟩
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos ha hU (Q := {v}) (by simp)
    (by rw [Finset.card_singleton, Nat.min_eq_left hU.card_pos]) ?_
  exact Combinatorics.TurnMakerWinsFrom.of_mem one_pos ha (Finset.mem_coe.mpr hMem) (by simp)

/-- If `G` contains at least one isolated vertex, then $a_1'(G) = \infty$ in `ℕ∞`. -/
theorem mctBobStartThresholdENat_eq_top_of_exists_isIsolated {G : SimpleGraph V}
    (hiso : ∃ v : V, G.IsIsolated v) : mctBobStartThresholdENat G 1 = ⊤ := by
  have hEmp : {a : ℕ | 1 ≤ a ∧
      Combinatorics.TurnBreakerWins 1 a (G.cliqueHyperedgesFinset : Set (Finset V)) true} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun a ⟨ha, hB⟩ ↦ ?_
    have hA : mctAliceWins G a 1 false := (mctAliceWins_iff_breakerWins G a 1 false).mpr hB
    exact (mctAliceWins_iff_not_mctBobWins ha one_pos G false).mp hA
      (mctBobWins_false_of_exists_isIsolated hiso ha)
  rw [mctBobStartThresholdENat_def, Combinatorics.turnBreakerThresholdENat_def, hEmp,
    Set.image_empty,
    sInf_empty]

/-- Isolated-vertex threshold formula (induced non-isolated subgraph form): for every nonempty
finite triangle-free graph `G`,
$$a_1(G) = \min_{k \ge 0} \max\{k, \ell + |V'| - \alpha_k(G')\},$$
where $\ell$ is the number of isolated vertices and $G'$ is obtained by deleting all isolated
vertices. -/
theorem mctAliceThreshold_eq_min_max_isolated_induce [Nonempty V] (G : SimpleGraph V)
    [DecidablePred G.IsIsolated] (htf : G.CliqueFree 3) :
    mctAliceThreshold G 1 =
      sInf {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
        Fintype.card {v : V | ¬ G.IsIsolated v} -
          (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k)} := by
  have hm₀ : 1 ≤ sInf {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
      Fintype.card {v : V | ¬ G.IsIsolated v} -
        (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k)} :=
    one_le_min_max_isolated_induce G
  have hLe : mctAliceThreshold G 1 ≤
      sInf {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
        Fintype.card {v : V | ¬ G.IsIsolated v} -
          (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k)} :=
    (mctAliceWins_iff_le_mctAliceThreshold hm₀ le_rfl G).mp
      (mctAliceWins_of_min_max_isolated_induce_le htf le_rfl)
  refine le_antisymm hLe ?_
  by_contra! hlt
  have ha1 : 1 ≤ mctAliceThreshold G 1 := one_le_mctAliceThreshold le_rfl G
  have hAlice : mctAliceWins G (mctAliceThreshold G 1) 1 true :=
    (mctAliceWins_iff_le_mctAliceThreshold ha1 le_rfl G).mpr le_rfl
  have hBob : mctBobWins G (mctAliceThreshold G 1) 1 true :=
    mctBobWins_of_lt_min_max_isolated_induce htf ha1 hlt
  exact (mctAliceWins_iff_not_mctBobWins ha1 one_pos G true).mp hAlice hBob

/-- Isolated-vertex threshold formula (full-graph $k$-independence form): for every nonempty finite
triangle-free graph `G`,
$$a_1(G) = \min_{k \ge 0} \max\{k, \ell + |V| - \alpha_k(G)\},$$
where $\ell$ is the number of isolated vertices of `G`. -/
theorem mctAliceThreshold_eq_min_max_isolated [Nonempty V] (G : SimpleGraph V)
    [DecidablePred G.IsIsolated] (htf : G.CliqueFree 3) :
    mctAliceThreshold G 1 =
      sInf {m : ℕ | ∃ k : ℕ, m = max k ((Finset.univ.filter G.IsIsolated).card +
        Fintype.card V - G.kIndepNum k)} := by
  rw [mctAliceThreshold_eq_min_max_isolated_induce G htf]
  congr 1
  ext m
  refine exists_congr fun k ↦ ?_
  have hcard : Fintype.card V =
      (Finset.univ.filter G.IsIsolated).card + Fintype.card {v : V | ¬ G.IsIsolated v} :=
    card_eq_card_filter_isIsolated_add G
  have hk := G.kIndepNum_eq_kIndepNum_induce_not_isIsolated_add k
  have hle := (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum_le_card k
  rw [hcard, hk]
  omega

end IsolatedRemark

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma cliqueFree_cycleGraph_four : (cycleGraph 4).CliqueFree 3 := by
  intro t ht
  have hcl : (cycleGraph 4).IsClique (t : Set (Fin 4)) := ht.isClique
  have hcard : t.card = 3 := ht.card_eq
  revert t hcl hcard
  decide

private lemma not_isIsolated_cycleGraph_four (v : Fin 4) : ¬ (cycleGraph 4).IsIsolated v := by
  fin_cases v
  · exact fun h ↦ h 1 (by decide)
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 1 (by decide)
  · exact fun h ↦ h 0 (by decide)

private lemma maxDegree_cycleGraph_four : (cycleGraph 4).maxDegree = 2 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by fin_cases v <;> decide) ?_
  have h0 : (cycleGraph 4).degree 0 = 2 := by decide
  exact h0 ▸ (cycleGraph 4).degree_le_maxDegree 0

/-- On `C₄` (`cycleGraph 4`), Alice's Alice-start threshold satisfies `a₁(C₄) = 2`. -/
theorem mctAliceThreshold_cycleGraph_four : mctAliceThreshold (cycleGraph 4) 1 = 2 := by
  have hle : mctAliceThreshold (cycleGraph 4) 1 ≤ 2 :=
    (mctAliceThreshold_le_maxDegree_of_cliqueFree_three cliqueFree_cycleGraph_four
      not_isIsolated_cycleGraph_four).trans maxDegree_cycleGraph_four.le
  have hnot : ¬ mctAliceThreshold (cycleGraph 4) 1 ≤ 1 := by
    rw [mctAliceThreshold_le_iff_of_cliqueFree_three cliqueFree_cycleGraph_four
      not_isIsolated_cycleGraph_four]
    rintro ⟨X, hX⟩
    have hX1 : X.card ≤ 1 := (le_max_right _ _).trans hX
    have hD1 : ((cycleGraph 4).induce ((Xᶜ : Finset (Fin 4)) : Set (Fin 4))).maxDegree ≤ 1 :=
      (le_max_left _ _).trans hX
    have hdeg_le : ∀ u : Fin 4, u ∉ X →
        (Finset.univ.filter fun w : Fin 4 ↦ w ∉ X ∧ (cycleGraph 4).Adj u w).card ≤ 1 := by
      intro u hu
      have hdu := (degree_le_maxDegree _ ⟨u, Finset.mem_coe.mpr (Finset.mem_compl.mpr hu)⟩).trans
        hD1
      have hcardEq : (Finset.univ.filter fun w : Fin 4 ↦ w ∉ X ∧ (cycleGraph 4).Adj u w).card =
          ((cycleGraph 4).induce ((Xᶜ : Finset (Fin 4)) : Set (Fin 4))).degree
            ⟨u, Finset.mem_coe.mpr (Finset.mem_compl.mpr hu)⟩ := by
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w hw ↦ ⟨w, Finset.mem_coe.mpr (Finset.mem_compl.mpr
            (Finset.mem_filter.mp hw).2.1)⟩)
          (fun w hw ↦ by simpa [mem_neighborFinset] using (Finset.mem_filter.mp hw).2.2)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w' hw' ↦ ⟨w'.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_compl.mp (Finset.mem_coe.mp w'.2),
              by simpa [mem_neighborFinset] using hw'⟩, rfl⟩)
      omega
    have hdec : ∀ Y : Finset (Fin 4), ¬ (Y.card ≤ 1 ∧
        ∀ u : Fin 4, u ∉ Y →
          (Finset.univ.filter fun w : Fin 4 ↦ w ∉ Y ∧ (cycleGraph 4).Adj u w).card ≤ 1) := by
      decide
    exact hdec X ⟨hX1, hdeg_le⟩
  omega

/-- On `C₄` (`cycleGraph 4`), Alice's Bob-start threshold satisfies `a₁'(C₄) = 2`, matching
`Δ(C₄) = 2`. -/
theorem mctBobStartThreshold_cycleGraph_four : mctBobStartThreshold (cycleGraph 4) 1 = 2 :=
  (mctBobStartThreshold_eq_maxDegree cliqueFree_cycleGraph_four
    not_isIsolated_cycleGraph_four).trans maxDegree_cycleGraph_four

private lemma cliqueFree_pathGraph_four : (pathGraph 4).CliqueFree 3 := by
  intro t ht
  have hcl : (pathGraph 4).IsClique (t : Set (Fin 4)) := ht.isClique
  have hcard : t.card = 3 := ht.card_eq
  revert t hcl hcard
  decide

private lemma not_isIsolated_pathGraph_four (v : Fin 4) : ¬ (pathGraph 4).IsIsolated v := by
  fin_cases v
  · exact fun h ↦ h 1 (by simp [pathGraph_adj])
  · exact fun h ↦ h 0 (by simp [pathGraph_adj])
  · exact fun h ↦ h 1 (by simp [pathGraph_adj])
  · exact fun h ↦ h 2 (by simp [pathGraph_adj])

private lemma maxDegree_pathGraph_four : (pathGraph 4).maxDegree = 2 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by fin_cases v <;> decide) ?_
  have h1 : (pathGraph 4).degree 1 = 2 := by decide
  exact h1 ▸ (pathGraph 4).degree_le_maxDegree 1

/-- On `P₄` (`pathGraph 4`), Alice's Alice-start threshold satisfies `a₁(P₄) = 1` (witnessed by
deleting vertex `1`). -/
theorem mctAliceThreshold_pathGraph_four : mctAliceThreshold (pathGraph 4) 1 = 1 := by
  have h1 := one_le_mctAliceThreshold le_rfl (pathGraph 4)
  have hle := mctAliceThreshold_le_max_maxDegree_induce_compl cliqueFree_pathGraph_four
    not_isIsolated_pathGraph_four {1}
  have hdeg : ((pathGraph 4).induce ((({1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) :
      Set (Fin 4))).maxDegree ≤ 1 := by
    refine maxDegree_le_of_forall_degree_le _ 1 fun v ↦ ?_
    have hv1 : v.1 ≠ 1 := by
      have hv : v.1 ∈ (({1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) := Finset.mem_coe.mp v.2
      exact Finset.mem_singleton.not.mp (Finset.mem_compl.mp hv)
    have hcard : ((pathGraph 4).induce ((({1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) :
        Set (Fin 4))).degree v =
        (Finset.univ.filter fun w : Fin 4 ↦ w ≠ 1 ∧ (pathGraph 4).Adj v.1 w).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w' _ ↦ w'.1)
        (fun w' hw' ↦ by
          have hmem : w'.1 ∈ (({1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) := Finset.mem_coe.mp w'.2
          have hw1 : w'.1 ≠ 1 := Finset.mem_singleton.not.mp (Finset.mem_compl.mp hmem)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1,
            (mem_neighborFinset _ v w').mp hw'⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦
          have hwf := Finset.mem_filter.mp hw
          ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hwf.2.1))⟩,
            (mem_neighborFinset _ v _).mpr hwf.2.2, rfl⟩)
    rw [hcard]
    have hdec : ∀ u : Fin 4, u ≠ 1 →
        (Finset.univ.filter fun w : Fin 4 ↦ w ≠ 1 ∧ (pathGraph 4).Adj u w).card ≤ 1 := by
      decide
    exact hdec v.1 hv1
  have hcard1 : ({1} : Finset (Fin 4)).card = 1 := Finset.card_singleton 1
  omega

/-- On `P₄` (`pathGraph 4`), Alice's Bob-start threshold satisfies `a₁'(P₄) = 2`, strictly
separating `a₁(P₄) = 1` from `a₁'(P₄) = Δ(P₄) = 2`. -/
theorem mctBobStartThreshold_pathGraph_four : mctBobStartThreshold (pathGraph 4) 1 = 2 :=
  (mctBobStartThreshold_eq_maxDegree cliqueFree_pathGraph_four
    not_isIsolated_pathGraph_four).trans maxDegree_pathGraph_four

private lemma cliqueFree_bot_fin_two_sum_top_fin_two :
    ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).CliqueFree 3 := by
  intro t ht
  have ht1 : 1 < t.card := by have := ht.card_eq; omega
  have hsub : t ⊆ {.inr 0, .inr 1} := by
    intro x hx
    rcases x with i | j
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp ht1
      by_cases hai : a = .inl i
      · have hadj := ht.isClique hx hb (hai ▸ hab)
        cases b <;> simp at hadj
      · have hadj := ht.isClique hx ha (Ne.symm hai)
        cases a <;> simp at hadj
    · fin_cases j <;> simp
  have hcard : t.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  have ht3 := ht.card_eq
  omega

private lemma isIsolated_bot_fin_two_sum_top_fin_two_iff (x : Fin 2 ⊕ Fin 2) :
    ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsIsolated x ↔
      ∃ i : Fin 2, x = .inl i := by
  rcases x with i | j
  · refine ⟨fun _ ↦ ⟨i, rfl⟩, fun _ w hadj ↦ ?_⟩
    cases w <;> simp at hadj
  · refine ⟨fun h ↦ False.elim (h (.inr (1 - j)) ?_), fun ⟨i, hEq⟩ ↦ False.elim (by cases hEq)⟩
    simp only [sum_adj_inr, top_adj, ne_eq]
    fin_cases j <;> decide

/-- On `2K₁ ∪dot K₂` (`(⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))`), Bob wins the
Bob-start `(a, 1)`-MCT game for every `a ≥ 1`, so `a₁'(2K₁ ∪dot K₂) = ⊤`. -/
theorem mctBobStartThresholdENat_bot_fin_two_sum_top_fin_two :
    mctBobStartThresholdENat ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) 1 = ⊤ :=
  mctBobStartThresholdENat_eq_top_of_exists_isIsolated
    ⟨.inl 0, (isIsolated_bot_fin_two_sum_top_fin_two_iff (.inl 0)).mpr ⟨0, rfl⟩⟩

private lemma card_filter_isIsolated_bot_fin_two_sum_top_fin_two
    [DecidablePred ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsIsolated] :
    (Finset.univ.filter
      ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsIsolated).card = 2 := by
  have heq : Finset.univ.filter
      ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsIsolated =
      {.inl 0, .inl 1} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, isIsolated_bot_fin_two_sum_top_fin_two_iff]
    rcases x with i | j
    · fin_cases i <;> simp
    · simp
  rw [heq, Finset.card_pair (by decide)]

/-- On `2K₁ ∪dot K₂`, Alice's Alice-start threshold satisfies `a₁(2K₁ ∪dot K₂) = 2`. -/
theorem mctAliceThreshold_bot_fin_two_sum_top_fin_two :
    mctAliceThreshold ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) 1 = 2 := by
  classical
  let G := (⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
  rw [mctAliceThreshold_eq_min_max_isolated G cliqueFree_bot_fin_two_sum_top_fin_two]
  have hI : (Finset.univ.filter G.IsIsolated).card = 2 :=
    card_filter_isIsolated_bot_fin_two_sum_top_fin_two
  have hV : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have hk : ∀ k : ℕ, G.kIndepNum k = 2 + min 2 (k + 1) := fun k ↦ by
    simp [G, kIndepNum_sum, kIndepNum_bot, kIndepNum_top]
  let S : Set ℕ := {m : ℕ | ∃ k : ℕ,
    m = max k ((Finset.univ.filter G.IsIsolated).card +
      Fintype.card (Fin 2 ⊕ Fin 2) - G.kIndepNum k)}
  refine le_antisymm ?_ ?_
  · refine (Nat.sInf_le (s := S) ⟨1, rfl⟩).trans ?_
    simp [hI, hV, hk 1]
  · refine le_csInf (s := S) ⟨_, 0, rfl⟩ ?_
    rintro m ⟨k, rfl⟩
    rw [hI, hV, hk k]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · rcases eq_or_ne k 1 with rfl | hne1
      · simp
      · have hk2 : 2 ≤ k := by omega
        exact hk2.trans (le_max_left _ _)

/-- Sharpness separation for the isolated-vertex formula: on `2K₁ ∪dot K₂`, the naive
isolate-free expression evaluates to `1`, strictly below `a₁(2K₁ ∪dot K₂) = 2`. -/
theorem min_max_kIndepNum_bot_fin_two_sum_top_fin_two :
    sInf {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card (Fin 2 ⊕ Fin 2) -
      ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).kIndepNum k)} = 1 := by
  let G := (⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
  have hV : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have hk : ∀ k : ℕ, G.kIndepNum k = 2 + min 2 (k + 1) := fun k ↦ by
    simp [G, kIndepNum_sum, kIndepNum_bot, kIndepNum_top]
  let S : Set ℕ := {m : ℕ | ∃ k : ℕ,
    m = max k (Fintype.card (Fin 2 ⊕ Fin 2) - G.kIndepNum k)}
  refine le_antisymm ?_ ?_
  · refine (Nat.sInf_le (s := S) ⟨0, rfl⟩).trans ?_
    simp [hV, hk 0]
  · refine le_csInf (s := S) ⟨_, 0, rfl⟩ ?_
    rintro m ⟨k, rfl⟩
    rw [hV, hk k]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · exact hk1.trans_le (le_max_left _ _)

end Witnesses

end Papers.arxiv_2207_03203
