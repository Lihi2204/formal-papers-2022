module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04216.SpanningTree
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 6 (`learn-cross-edge`) and Parallel Learning of Almost-Trees

This module formalizes Section 5.2 (**Algorithm 6 `alg:learn-cross-edge`, `main.tex:826-892`**)
of Afshar and Goodrich (`arXiv:2208.04216`): deterministic 2-round cross-edge recovery given a
spanning arborescence, and the full `O(n log n + n h)`-query, `O(log n)`-round almost-tree
learning algorithm.

## Main definitions

- `round1CrossEdgePairs`: the Round-1 batch of pairs `(c, t')` with `c ∈ children T v` and
  `t' ∈ descendants T v \ descendants T c`.
- `learnCrossEdgeAlg`: **Algorithm 6 (`alg:learn-cross-edge`, `main.tex:835-866`)**.
- `learnAlmostTreeAlg`: full randomized parallel almost-tree learner (`main.tex:663, 886-892`)
  composing Algorithm 2 (`learn-root`), Algorithm 5 (`learn-spanning-tree`), and Algorithm 6
  (`learn-cross-edge`).

## Main results

- `almostTree_reach_iff`: reachability in an almost-tree `G = T ⊔ singleEdge s t`.
- `lemma_learn_cross_edge`: **Lemma `lem:learn-cross-edge` (`main.tex:871-883`)** — deterministic
  exact recovery of the unique cross-edge `(s, t)` using at most `d * n * (h + 1) + n` (`O(n h)`)
  path queries in at most `2` parallel rounds.
- `thm_almost_tree_learning`: **Almost-Tree Learning Theorem (`main.tex:886-892`)** — exact
  learning of `(r, G)` with probability at least `1 - 1 / |V|` using `O(n log n + n h)` path
  queries in `O(log n)` parallel rounds.
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

/-! ## Algorithm 6 (`learn-cross-edge`) and Lemma `lem:learn-cross-edge` -/

section CrossEdgeLearning

variable {V : Type}

/-- Exact reachability characterization in an almost-tree `G = T ⊔ singleEdge s t`: `a` reaches
`b` in `G` iff `a` reaches `b` in `T`, or `a` reaches `s` in `T` and `t` reaches `b` in `T`. -/
theorem almostTree_reach_iff {G T : Digraph V} {r s t : V}
    (hG : IsAlmostTree G r) (hT : IsArborescence T r) (hnot : ¬T.Adj s t)
    (heq : G = T ⊔ singleEdge s t) (a b : V) :
    Relation.ReflTransGen G.Adj a b ↔
      Relation.ReflTransGen T.Adj a b ∨
        (Relation.ReflTransGen T.Adj a s ∧ Relation.ReflTransGen T.Adj t b) := by
  have hle : T ≤ G := fun _ _ h => heq ▸ Or.inl h
  have hstG : G.Adj s t := heq ▸ Or.inr ⟨rfl, rfl⟩
  have hinc := hG.crossEdge_incomparable hT hnot heq
  constructor
  · intro hr
    induction hr with
    | refl => exact Or.inl .refl
    | @tail x y _ hxy ih =>
      rw [heq] at hxy
      rcases hxy with hTxy | ⟨rfl, rfl⟩
      · rcases ih with hTax | ⟨hTas, hTtx⟩
        · exact Or.inl (hTax.tail hTxy)
        · exact Or.inr ⟨hTas, hTtx.tail hTxy⟩
      · rcases ih with hTas | ⟨_, hTts⟩
        · exact Or.inr ⟨hTas, .refl⟩
        · exact absurd hTts hinc.2
  · rintro (hTab | ⟨hTas, hTtb⟩)
    · exact reflTransGen_mono hle hTab
    · exact ((reflTransGen_mono hle hTas).tail hstG).trans (reflTransGen_mono hle hTtb)

/-- In an arborescence `T` of height at most `h`, every vertex has at most `h + 1` ancestors. -/
theorem card_ancestors_le_of_heightLe [Fintype V] {T : Digraph V} {r : V} {h : ℕ}
    (hT : IsArborescence T r) (hh : HeightLe T h) (x : V) :
    (ancestors T x).card ≤ h + 1 := by
  classical
  obtain ⟨p, hp, huniq⟩ := hT.unique_dipath x
  have hsub : ancestors T x ⊆ p.toFinset := by
    intro v hv
    rw [List.mem_toFinset]
    obtain ⟨p1, hp1⟩ := hT.isDAG.reflTransGen_iff_exists_dipath.mp (hT.reachable_from_root v)
    obtain ⟨p2, hp2⟩ := hT.isDAG.reflTransGen_iff_exists_dipath.mp (mem_ancestors.mp hv)
    have happ : T.IsDipath r x (p1 ++ p2.tail) := hT.isDAG.isDipath_append hp1 hp2
    have hEq : p1 ++ p2.tail = p := huniq _ happ
    rw [← hEq]
    exact List.mem_append_left _ (List.mem_of_getLast? hp1.2.2.1)
  have hlen : p.length ≤ h + 1 := hh r x p hp
  calc (ancestors T x).card
      ≤ p.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.length := List.toFinset_card_le p
    _ ≤ h + 1 := hlen

/-- Double counting: `∑ v, |descendants T v| = ∑ x, |ancestors T x|`. -/
theorem sum_card_descendants_eq_sum_card_ancestors [Fintype V] (T : Digraph V) :
    ∑ v ∈ (Finset.univ : Finset V), (descendants T v).card =
      ∑ x ∈ (Finset.univ : Finset V), (ancestors T x).card := by
  classical
  have h1 : ∀ v : V, (descendants T v).card =
      ∑ x ∈ (Finset.univ : Finset V), if Relation.ReflTransGen T.Adj v x then 1 else 0 := by
    intro v
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext x; simp [mem_descendants]
  have h2 : ∀ x : V, (ancestors T x).card =
      ∑ v ∈ (Finset.univ : Finset V), if Relation.ReflTransGen T.Adj v x then 1 else 0 := by
    intro x
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext v; simp [mem_ancestors]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Round-1 query batch for Algorithm 6 (`main.tex:846-852`): all pairs `(c, t')` where
`c ∈ children T v` and `t' ∈ descendants T v \ descendants T c`. -/
noncomputable def round1CrossEdgePairs [Fintype V] [DecidableEq V] (T : Digraph V) :
    List (V × V) :=
  (Finset.univ : Finset V).toList.flatMap fun v =>
    (children T v).toList.flatMap fun c =>
      (descendants T v \ descendants T c).toList.map fun t' => (c, t')

theorem mem_round1CrossEdgePairs_iff [Fintype V] [DecidableEq V] (T : Digraph V) (c t' : V) :
    (c, t') ∈ round1CrossEdgePairs T ↔
      ∃ v : V, T.Adj v c ∧ t' ∈ descendants T v ∧ t' ∉ descendants T c := by
  simp only [round1CrossEdgePairs, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, mem_children, Finset.mem_sdiff, Prod.mk.injEq]
  constructor
  · rintro ⟨v, c', hvc', t'', ⟨htv, htc⟩, rfl, rfl⟩
    exact ⟨v, hvc', htv, htc⟩
  · rintro ⟨v, hvc, htv, htc⟩
    exact ⟨v, c, hvc, t', ⟨htv, htc⟩, rfl, rfl⟩

theorem length_round1CrossEdgePairs_le [Fintype V] [DecidableEq V] {T : Digraph V} {r : V}
    {d h : ℕ} (hT : IsArborescence T r) (hdeg : MaxDegreeLe T d) (hh : HeightLe T h) :
    (round1CrossEdgePairs T).length ≤ d * Fintype.card V * (h + 1) := by
  classical
  have hsum_toList : ∀ (s : Finset V) (f : V → ℕ),
      (s.toList.map f).sum = ∑ x ∈ s, f x := fun s f => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hlen : (round1CrossEdgePairs T).length =
      ∑ v ∈ (Finset.univ : Finset V),
        ∑ c ∈ children T v, (descendants T v \ descendants T c).card := by
    unfold round1CrossEdgePairs
    rw [List.length_flatMap, hsum_toList Finset.univ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [List.length_flatMap, hsum_toList (children T v)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.length_map, Finset.length_toList]
  rw [hlen]
  have hstep1 : ∀ v : V,
      ∑ c ∈ children T v, (descendants T v \ descendants T c).card ≤
        d * (descendants T v).card := by
    intro v
    calc ∑ c ∈ children T v, (descendants T v \ descendants T c).card
        ≤ ∑ _c ∈ children T v, (descendants T v).card :=
          Finset.sum_le_sum fun c _ => Finset.card_le_card Finset.sdiff_subset
      _ = outDegree T v * (descendants T v).card := by
          rw [Finset.sum_const, smul_eq_mul]; rfl
      _ ≤ d * (descendants T v).card := by
          have hout : outDegree T v ≤ d := by have := hdeg v; omega
          exact Nat.mul_le_mul_right _ hout
  calc ∑ v ∈ (Finset.univ : Finset V),
          ∑ c ∈ children T v, (descendants T v \ descendants T c).card
      ≤ ∑ v ∈ (Finset.univ : Finset V), d * (descendants T v).card :=
        Finset.sum_le_sum fun v _ => hstep1 v
    _ = d * ∑ v ∈ (Finset.univ : Finset V), (descendants T v).card := (Finset.mul_sum _ _ _).symm
    _ = d * ∑ x ∈ (Finset.univ : Finset V), (ancestors T x).card := by
        rw [sum_card_descendants_eq_sum_card_ancestors]
    _ ≤ d * ∑ _x ∈ (Finset.univ : Finset V), (h + 1) :=
        Nat.mul_le_mul_left d (Finset.sum_le_sum fun x _ => card_ancestors_le_of_heightLe hT hh x)
    _ = d * Fintype.card V * (h + 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

/-- **Algorithm 6 (`alg:learn-cross-edge`, `main.tex:835-866`)**: given a spanning arborescence `T`
of an almost-tree (and a fallback vertex `r`), learns the unique cross-edge `(s, t)` in `2`
parallel rounds.
- Round 1 queries all pairs `(c, t') ∈ round1CrossEdgePairs T`; all positive hits share the unique
  child `c₀` on the path from `lca_T(s, t)` to `s`, and the unique `T`-minimal (equivalently
  maximum-height / minimum-depth) hit target `t'` is `t`.
- Round 2 queries `(s', t)` for all `s' ∈ descendants T c₀`; the unique `T`-maximal (minimum-height
  / maximum-depth) hit source `s'` is `s`. -/
noncomputable def learnCrossEdgeAlg [Fintype V] [DecidableEq V] (T : Digraph V) (r : V) :
    ParQueryAlg (V × V) (V × V) :=
  let pairs := round1CrossEdgePairs T
  (ParQueryAlg.queryBatch pairs).bind fun ans1 =>
    let hits1 := (pairs.zip ans1).filterMap fun p => if p.2 then some p.1 else none
    match hits1.find? fun p => hits1.all fun q => pathQuery T p.2 q.2 with
    | none => .ret (r, r)
    | some (c₀, t) =>
        let candS := (descendants T c₀).toList
        (ParQueryAlg.queryBatch (candS.map fun s' => (s', t))).map fun ans2 =>
          let hits2 := (candS.zip ans2).filterMap fun p => if p.2 then some p.1 else none
          match hits2.find? fun s' => hits2.all fun x => pathQuery T x s' with
          | some s => (s, t)
          | none => (c₀, t)

/-- Round bound for Algorithm 6: deterministically at most `2` parallel rounds on every input. -/
theorem numRounds_learnCrossEdgeAlg_le [Fintype V] [DecidableEq V] (oracle : V × V → Bool)
    (T : Digraph V) (r : V) :
    ParQueryAlg.numRounds oracle (learnCrossEdgeAlg T r) ≤ 2 := by
  unfold learnCrossEdgeAlg
  simp only [ParQueryAlg.numRounds_bind, ParQueryAlg.numRounds_queryBatch]
  cases List.find? _ _ with
  | none => simp
  | some p => simp

/-- **Lemma `lem:learn-cross-edge` (`main.tex:871-883`)**:
given any spanning arborescence `T ≤ G` rooted at `r` of a degree-`d`, height-`≤ h` almost-tree
`G = T ⊔ singleEdge s t`, Algorithm 6 (`learnCrossEdgeAlg T r`) deterministically recovers the
exact cross-edge `(s, t)` using at most `d * |V| * (h + 1) + |V|` (`O(n h)`) path queries in at
most `2` parallel rounds. -/
theorem lemma_learn_cross_edge [Fintype V] [DecidableEq V] {G T : Digraph V} {r s t : V}
    {d h : ℕ} (hG : IsAlmostTree G r) (hT : IsArborescence T r) (hnot : ¬T.Adj s t)
    (heq : G = T ⊔ singleEdge s t) (hdeg : MaxDegreeLe T d) (hh : HeightLe T h) :
    ParQueryAlg.eval (pairPathOracle G) (learnCrossEdgeAlg T r) = (s, t) ∧
    ParQueryAlg.numQueries (pairPathOracle G) (learnCrossEdgeAlg T r) ≤
      d * Fintype.card V * (h + 1) + Fintype.card V ∧
    ParQueryAlg.numRounds (pairPathOracle G) (learnCrossEdgeAlg T r) ≤ 2 := by
  classical
  have hinc := hG.crossEdge_incomparable hT hnot heq
  obtain ⟨v₀, hv₀s, hv₀t, hv₀_max⟩ := hT.exists_lca s t
  have hsv₀ : s ≠ v₀ := fun hEq => hinc.1 (hEq ▸ hv₀t)
  have htv₀ : t ≠ v₀ := fun hEq => hinc.2 (hEq ▸ hv₀s)
  obtain ⟨c₀, hv₀c₀, hc₀s⟩ : ∃ c₀, T.Adj v₀ c₀ ∧ Relation.ReflTransGen T.Adj c₀ s := by
    rcases Relation.ReflTransGen.cases_head hv₀s with hEq | ⟨c₀, h1, h2⟩
    · exact absurd hEq.symm hsv₀
    · exact ⟨c₀, h1, h2⟩
  have htc₀_not : t ∉ descendants T c₀ := by
    intro hmem
    have hc₀t : Relation.ReflTransGen T.Adj c₀ t := mem_descendants.mp hmem
    have hc₀v₀ : Relation.ReflTransGen T.Adj c₀ v₀ := hv₀_max c₀ hc₀s hc₀t
    exact hT.isDAG.irrefl v₀ (Relation.TransGen.head'_iff.mpr ⟨c₀, hv₀c₀, hc₀v₀⟩)
  -- Characterize `hits1` in Round 1
  set pairs := round1CrossEdgePairs T
  set hits1 := (pairs.zip (pairs.map (pairPathOracle G))).filterMap
    fun p => if p.2 then some p.1 else none
  have hhits1_mem : ∀ c t' : V, (c, t') ∈ hits1 ↔
      (c, t') ∈ pairs ∧ pathQuery G c t' = true := fun c t' =>
    mem_filterMap_zip_map_iff (pairPathOracle G) pairs (c, t')
  -- `(c₀, t)` is a hit in Round 1
  have hc₀t_hit : (c₀, t) ∈ hits1 := by
    rw [hhits1_mem]
    refine ⟨(mem_round1CrossEdgePairs_iff T c₀ t).mpr
      ⟨v₀, hv₀c₀, mem_descendants.mpr hv₀t, htc₀_not⟩, ?_⟩
    rw [pathQuery_eq_true, almostTree_reach_iff hG hT hnot heq]
    exact Or.inr ⟨hc₀s, .refl⟩
  -- Every hit `(c, t') ∈ hits1` satisfies `c = c₀ ∧ Relation.ReflTransGen T.Adj t t'`!
  have hhits1_char : ∀ p ∈ hits1, p.1 = c₀ ∧ Relation.ReflTransGen T.Adj t p.2 := by
    rintro ⟨c, t'⟩ hp
    obtain ⟨hpair, hpath⟩ := (hhits1_mem c t').mp hp
    obtain ⟨v, hvc, htv, htc⟩ := (mem_round1CrossEdgePairs_iff T c t').mp hpair
    have hnot_ct' : ¬Relation.ReflTransGen T.Adj c t' := fun h => htc (mem_descendants.mpr h)
    have hGct' := (almostTree_reach_iff hG hT hnot heq c t').mp (pathQuery_eq_true.mp hpath)
    obtain ⟨hcs, htt'⟩ := hGct'.resolve_left hnot_ct'
    have hvs : Relation.ReflTransGen T.Adj v s := .head hvc hcs
    have hvt' : Relation.ReflTransGen T.Adj v t' := mem_descendants.mp htv
    -- `v` must be an ancestor of `t` (since `t` cannot be an ancestor of `v`)
    have hvt : Relation.ReflTransGen T.Adj v t := by
      rcases hT.ancestors_total hvt' htt' with h1 | h2
      · exact h1
      · exact absurd (h2.trans hvs) hinc.2
    have hvv₀ : Relation.ReflTransGen T.Adj v v₀ := hv₀_max v hvs hvt
    -- `v₀` must be a strict ancestor of `c`
    have hv₀c : Relation.ReflTransGen T.Adj v₀ c := by
      rcases hT.ancestors_total hv₀s hcs with h1 | h2
      · exact h1
      · exact absurd (h2.trans (hv₀t.trans htt')) hnot_ct'
    have hv₀_ne_c : v₀ ≠ c := fun hEq => hnot_ct' (hEq ▸ hv₀t.trans htt')
    -- Since `T.Adj v c` and `v →* v₀ →+ c`, we must have `v = v₀`!
    have hvv₀_eq : v = v₀ := by
      by_contra hne
      have hv₀c_tr : Relation.TransGen T.Adj v₀ c :=
        (hT.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨hv₀c, hv₀_ne_c⟩
      obtain ⟨p', hv₀p', hp'c⟩ := Relation.TransGen.tail'_iff.mp hv₀c_tr
      have hcr : c ≠ r := fun h => (hT.root_unique r).mpr rfl v (h ▸ hvc)
      have hp'v : p' = v := (hT.existsUnique_parent hcr).unique hp'c hvc
      subst hp'v
      exact hne (hT.isDAG.antisymm_reflTransGen hvv₀ hv₀p')
    subst hvv₀_eq
    have hc_eq : c = c₀ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hT.disjoint_descendants_children hvc hv₀c₀ hne)
        (mem_descendants.mpr hcs) (mem_descendants.mpr hc₀s)
    exact ⟨hc_eq, htt'⟩
  -- Round 1 `find?` returns `some (c₀, t)`!
  have hfind1 : hits1.find? (fun p => hits1.all fun q => pathQuery T p.2 q.2) = some (c₀, t) := by
    cases hf : hits1.find? (fun p => hits1.all fun q => pathQuery T p.2 q.2) with
    | none =>
      exfalso
      have hall : hits1.all (fun q => pathQuery T t q.2) = true :=
        List.all_eq_true.mpr fun q hq => pathQuery_eq_true.mpr (hhits1_char q hq).2
      exact absurd hall (List.find?_eq_none.mp hf (c₀, t) hc₀t_hit)
    | some p =>
      have hp_mem : p ∈ hits1 := List.mem_of_find?_eq_some hf
      have hp_all : hits1.all (fun q => pathQuery T p.2 q.2) = true :=
        List.find?_some (p := fun p : V × V => hits1.all fun q => pathQuery T p.2 q.2) hf
      obtain ⟨hp1, htp2⟩ := hhits1_char p hp_mem
      have hp2t : Relation.ReflTransGen T.Adj p.2 t :=
        pathQuery_eq_true.mp (List.all_eq_true.mp hp_all (c₀, t) hc₀t_hit)
      have hp2_eq : p.2 = t := hT.isDAG.antisymm_reflTransGen hp2t htp2
      exact congrArg some (Prod.ext hp1 hp2_eq)
  -- Characterize `hits2` in Round 2
  set candS := (descendants T c₀).toList
  set hits2 := (candS.zip ((candS.map fun s' => (s', t)).map (pairPathOracle G))).filterMap
    fun p => if p.2 then some p.1 else none
  have hhits2_mem : ∀ s' : V, s' ∈ hits2 ↔
      s' ∈ descendants T c₀ ∧ Relation.ReflTransGen T.Adj s' s := by
    intro s'
    have hzip : hits2 = (candS.zip (candS.map fun x => pathQuery G x t)).filterMap
        fun p => if p.2 then some p.1 else none := by
      simp only [hits2, List.map_map]; rfl
    rw [hzip, mem_filterMap_zip_map_iff, Finset.mem_toList, pathQuery_eq_true,
      almostTree_reach_iff hG hT hnot heq]
    constructor
    · rintro ⟨hs'D, hs't | ⟨hs's, -⟩⟩
      · exact absurd (mem_descendants.mpr ((mem_descendants.mp hs'D).trans hs't)) htc₀_not
      · exact ⟨hs'D, hs's⟩
    · rintro ⟨hs'D, hs's⟩
      exact ⟨hs'D, Or.inr ⟨hs's, .refl⟩⟩
  have hs_hit2 : s ∈ hits2 := (hhits2_mem s).mpr ⟨mem_descendants.mpr hc₀s, .refl⟩
  have hfind2 : hits2.find? (fun s' => hits2.all fun x => pathQuery T x s') = some s := by
    cases hf : hits2.find? (fun s' => hits2.all fun x => pathQuery T x s') with
    | none =>
      exfalso
      have hall : hits2.all (fun x => pathQuery T x s) = true :=
        List.all_eq_true.mpr fun x hx => pathQuery_eq_true.mpr ((hhits2_mem x).mp hx).2
      exact absurd hall (List.find?_eq_none.mp hf s hs_hit2)
    | some s' =>
      have hs'_mem : s' ∈ hits2 := List.mem_of_find?_eq_some hf
      have hs'_all : hits2.all (fun x => pathQuery T x s') = true :=
        List.find?_some (p := fun s' : V => hits2.all fun x => pathQuery T x s') hf
      have hs's : Relation.ReflTransGen T.Adj s' s := ((hhits2_mem s').mp hs'_mem).2
      have hss' : Relation.ReflTransGen T.Adj s s' :=
        pathQuery_eq_true.mp (List.all_eq_true.mp hs'_all s hs_hit2)
      exact congrArg some (hT.isDAG.antisymm_reflTransGen hs's hss')
  refine ⟨?_, ?_, numRounds_learnCrossEdgeAlg_le _ T r⟩
  · simp only [learnCrossEdgeAlg, ParQueryAlg.eval_bind, ParQueryAlg.eval_queryBatch]
    change ParQueryAlg.eval (pairPathOracle G)
      (match hits1.find? fun p => hits1.all fun q => pathQuery T p.2 q.2 with
       | none => .ret (r, r)
       | some (c₀, t) =>
           let candS := (descendants T c₀).toList
           (ParQueryAlg.queryBatch (candS.map fun s' => (s', t))).map fun ans2 =>
             let hits2 := (candS.zip ans2).filterMap fun p => if p.2 then some p.1 else none
             match hits2.find? fun s' => hits2.all fun x => pathQuery T x s' with
             | some s => (s, t)
             | none => (c₀, t)) = (s, t)
    rw [hfind1]
    simp only [ParQueryAlg.eval_map, ParQueryAlg.eval_queryBatch]
    change (match hits2.find? fun s' => hits2.all fun x => pathQuery T x s' with
      | some s => (s, t)
      | none => (c₀, t)) = (s, t)
    rw [hfind2]
  · simp only [learnCrossEdgeAlg, ParQueryAlg.numQueries_bind, ParQueryAlg.numQueries_queryBatch,
      ParQueryAlg.eval_queryBatch]
    change pairs.length + ParQueryAlg.numQueries (pairPathOracle G)
      (match hits1.find? fun p => hits1.all fun q => pathQuery T p.2 q.2 with
       | none => .ret (r, r)
       | some (c₀, t) =>
           let candS := (descendants T c₀).toList
           (ParQueryAlg.queryBatch (candS.map fun s' => (s', t))).map fun ans2 =>
             let hits2 := (candS.zip ans2).filterMap fun p => if p.2 then some p.1 else none
             match hits2.find? fun s' => hits2.all fun x => pathQuery T x s' with
             | some s => (s, t)
             | none => (c₀, t)) ≤ d * Fintype.card V * (h + 1) + Fintype.card V
    rw [hfind1]
    simp only [ParQueryAlg.numQueries_map, ParQueryAlg.numQueries_queryBatch, List.length_map,
      Finset.length_toList]
    exact Nat.add_le_add (length_round1CrossEdgePairs_le hT hdeg hh) (Finset.card_le_univ _)

end CrossEdgeLearning

/-! ## Full Parallel Almost-Tree Learning Algorithm (`main.tex:886-892`) -/

section AlmostTreeLearning

variable {V : Type}

/-- Threshold above which 5-iteration `learnRootAlg` has failure probability `≤ 5 / n^2` and
`6 / n^2 ≤ 1 / n`. -/
noncomputable def almostTreeRootThreshold : ℕ :=
  max 10 (rootEpsThreshold 2 (1 / 4))

/-- Stage-1 root learner for almost-trees (`c = 2`): uses 1-round quadratic `queryMinimalIn` for
`|V| ≤ almostTreeRootThreshold` (0 failure probability) and 5-iteration `learnRootAlg` above it
(failure probability `≤ 5 / |V|²`). -/
noncomputable def almostTreeRootAlg [Fintype V] [DecidableEq V] [Nonempty V] :
    RandParAlg (V × V) V :=
  let v₀ := Classical.arbitrary V
  if Fintype.card V ≤ almostTreeRootThreshold then
    PMF.pure (queryMinimalIn (Finset.univ : Finset V).toList v₀)
  else
    learnRootAlg v₀ ⌈4 * Real.sqrt (Fintype.card V : ℝ)⌉₊ 5

/-- Full randomized parallel almost-tree learner (`main.tex:663, 886-892`):
1. Learn the unique root `r` via `almostTreeRootAlg` (`O(n)` queries, `O(1)` rounds).
2. Learn a spanning arborescence `T ≤ G` rooted at `r` via Algorithm 5
   (`learnSpanningTreeAlg d 2 2`) (`O(n log n)` queries, `O(log n)` rounds).
3. Learn the unique cross-edge `(s, t)` deterministically via Algorithm 6 (`learnCrossEdgeAlg T r`)
   (`O(n h)` queries, `2` rounds) and return `(r, T ⊔ singleEdge s t)`. -/
noncomputable def learnAlmostTreeAlg [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ) :
    RandParAlg (V × V) (V × Digraph V) :=
  let T := spanNumSteps d 2 (Fintype.card V)
  let g := spanBaseThreshold 2 d
  almostTreeRootAlg.bind fun aRoot =>
    (syncIterTapePMF V d T).map fun ωSpan =>
      aRoot.bind fun r =>
        (learnSpanningTreeDet d 2 g T r ωSpan).bind fun Ttree =>
          (learnCrossEdgeAlg Ttree r).map fun e => (r, Ttree ⊔ singleEdge e.1 e.2)

/-- **Almost-Tree Learning Theorem (`main.tex:886-892`)**:
for any constant maximum degree `d ≥ 2`, there exist explicit constants `Q_const, R_const` such
that on every finite degree-`d`, height-`≤ h` almost-tree `G = (V, E)` rooted at `r`,
`learnAlmostTreeAlg d` (taking only `V` and `d`, with no knowledge of `r` or `h`) learns `(r, G)`
exactly with probability at least `1 - 1 / |V|`, simultaneously using at most
`Q_const * (|V| * max 1 ⌈log |V|⌉₊ + |V| * (h + 1))` (`O(n log n + n h)`) path queries in at most
`R_const * max 1 ⌈log |V|⌉₊` (`O(log n)`) parallel rounds. -/
theorem thm_almost_tree_learning (d : ℕ) (hd : 2 ≤ d) :
    ∃ (Q_const R_const : ℕ),
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V} {r : V} {h : ℕ},
        IsAlmostTree G r →
        MaxDegreeLe G d →
        HeightLe G h →
        1 - 1 / (Fintype.card V : ℝ) ≤
          ((learnAlmostTreeAlg (V := V) d).toOuterMeasure {alg |
            ParQueryAlg.eval (pairPathOracle G) alg = (r, G) ∧
            ParQueryAlg.numQueries (pairPathOracle G) alg ≤
              Q_const * (Fintype.card V * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊ +
                Fintype.card V * (h + 1)) ∧
            ParQueryAlg.numRounds (pairPathOracle G) alg ≤
              R_const * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊}).toReal := by
  classical
  let N₀ := almostTreeRootThreshold
  let g := spanBaseThreshold 2 d
  let Kstep := 8 * d * (d + 2 + 5) + 1
  let Qroot := max N₀ 156
  let Qspan := max g 200 * Kstep
  refine ⟨max (Qroot + Qspan + 1) d, 14 + 18 * Kstep, ?_⟩
  intro V _ _ _ G r h hG hdeg hh
  set n := Fintype.card V
  set T := spanNumSteps d 2 n
  set M := max 1 ⌈Real.log (n : ℝ)⌉₊
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hM1 : 1 ≤ M := le_max_left _ _
  have hrootDAG : IsRootedDAG G r := hG.isRootedDAG
  have hbd2 : HasBoundedPathsFromRoot G r 2 := hG.hasBoundedPathsFromRoot_two
  have h200 : max g (2 * 2 + 196) = max g 200 := rfl
  -- Bound `T ≤ Kstep * M`
  have hT_le : T ≤ Kstep * M := by
    rw [show T = spanNumSteps d 2 n from rfl, spanNumSteps_eq]
    refine max_le ?_ ?_
    · exact Nat.le_mul_of_pos_left _ (by omega) |> le_trans (le_max_left 1 _)
    · have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
      have hceil_R : (⌈8 * (d : ℝ) * (((d : ℝ) + 2) + (2 : ℝ) + 3) * Real.log (n : ℝ)⌉₊ : ℝ) ≤
          ((Kstep * M : ℕ) : ℝ) := by
        have hlt := Nat.ceil_lt_add_one
          (show (0 : ℝ) ≤ 8 * (d : ℝ) * (((d : ℝ) + 2) + (2 : ℝ) + 3) * Real.log (n : ℝ) by
            positivity)
        have hlog_le : Real.log (n : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
        have h1_le : (1 : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast le_max_left 1 ⌈Real.log (n : ℝ)⌉₊
        rw [Nat.cast_mul]
        have hK : (Kstep : ℝ) = 8 * (d : ℝ) * ((d : ℝ) + 2 + 5) + 1 := by
          push_cast [Kstep]; ring
        rw [hK]
        have hmul := mul_le_mul_of_nonneg_left hlog_le
          (show (0 : ℝ) ≤ 8 * (d : ℝ) * ((d : ℝ) + 2 + 5) by positivity)
        linarith
      exact_mod_cast hceil_R
  -- Stage-1 failure probability and query/round bounds
  let goodRoot : Set (ParQueryAlg (V × V) V) :=
    {a | ParQueryAlg.eval (pairPathOracle G) a = r ∧
         ParQueryAlg.numQueries (pairPathOracle G) a ≤ Qroot * n ∧
         ParQueryAlg.numRounds (pairPathOracle G) a ≤ 12}
  have hroot_fail : (almostTreeRootAlg (V := V)).toOuterMeasure goodRootᶜ ≤
      ENNReal.ofReal (if n ≤ N₀ then 0 else 5 / ((n : ℝ) ^ 2)) := by
    unfold almostTreeRootAlg
    by_cases hsmall : n ≤ N₀
    · rw [ite_eq_left hsmall, ite_eq_left hsmall, ENNReal.ofReal_zero,
        PMF.toOuterMeasure_pure_apply]
      have hgood : queryMinimalIn (Finset.univ : Finset V).toList (Classical.arbitrary V) ∈
          goodRoot := by
        have hne : (Finset.univ : Finset V).toList ≠ [] := by
          intro hnil
          have := Finset.mem_toList.mpr (Finset.mem_univ (Classical.arbitrary V))
          rw [hnil] at this; simp at this
        obtain ⟨-, hmin⟩ := eval_queryMinimalIn_of_isDAG hrootDAG.isDAG hne (Classical.arbitrary V)
        have hroot_v : IsRoot G (ParQueryAlg.eval (pairPathOracle G)
            (queryMinimalIn Finset.univ.toList (Classical.arbitrary V))) := by
          intro u huv
          have hne_u : u ≠ ParQueryAlg.eval (pairPathOracle G)
              (queryMinimalIn Finset.univ.toList (Classical.arbitrary V)) := fun hEq =>
            hrootDAG.isDAG.not_adj_self u (hEq ▸ huv)
          exact hmin u (Finset.mem_toList.mpr (Finset.mem_univ u)) hne_u (.single huv)
        refine ⟨(hrootDAG.root_unique _).mp hroot_v, ?_, ?_⟩
        · rw [numQueries_queryMinimalIn, Finset.length_toList, Finset.card_univ]
          exact Nat.mul_le_mul_right n (hsmall.trans (le_max_left _ _))
        · rw [numRounds_queryMinimalIn]; omega
      rw [ite_eq_right (fun hc => hc hgood)]
    · rw [ite_eq_right hsmall, ite_eq_right hsmall]
      have hgt : rootEpsThreshold 2 (1 / 4) < n := by
        have : rootEpsThreshold 2 (1 / 4) ≤ N₀ := le_max_right _ _
        omega
      have hc2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 - (1 / 4 : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 - (1 / 4 : ℝ)) :=
          Real.one_le_rpow (by exact_mod_cast hn_pos) (by norm_num)
        linarith
      have hth := rootEpsThreshold_spec (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1 / 2) hgt hc2
      have hT5 : ⌈(1 : ℝ) / (1 / 4 : ℝ)⌉₊ + 1 = 5 := by
        rw [show (1 : ℝ) / (1 / 4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
      rw [hT5] at hth
      have hrspec := learnRootAlg_spec (v₀ := Classical.arbitrary V) hrootDAG.isDAG hth.1 hth.2.1
        (Nat.le_ceil _) (hrootDAG.hasBoundedRootPaths_of_fromRoot hbd2 (Classical.arbitrary V))
        hth.2.2.2
      have hsub_bad : goodRootᶜ ∩
          (learnRootAlg (Classical.arbitrary V) ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5).support ⊆
          {a | IsRoot G (ParQueryAlg.eval (pairPathOracle G) a)}ᶜ := by
        rintro a ⟨hbad, hsup⟩ hroot_a
        apply hbad
        obtain ⟨hq, hr⟩ := hrspec.2 a hsup
        refine ⟨(hrootDAG.root_unique _).mp hroot_a, ?_, hr⟩
        have hsq := ceil_four_sqrt_sq_le hn_pos
        calc ParQueryAlg.numQueries (pairPathOracle G) a
            ≤ (5 + 1) * (n + ⌈4 * Real.sqrt (n : ℝ)⌉₊ * ⌈4 * Real.sqrt (n : ℝ)⌉₊) := hq
          _ ≤ 6 * (n + 25 * n) := Nat.mul_le_mul_left 6 (Nat.add_le_add_left hsq n)
          _ = 156 * n := by ring
          _ ≤ Qroot * n := Nat.mul_le_mul_right n (le_max_right _ _)
      have hmeas_eq :
          (learnRootAlg (Classical.arbitrary V) ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5).toOuterMeasure
            goodRootᶜ =
          (learnRootAlg (Classical.arbitrary V) ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5).toOuterMeasure
            (goodRootᶜ ∩ (learnRootAlg (Classical.arbitrary V)
              ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5).support) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun a => ?_
        by_cases hm : a ∈ (learnRootAlg (Classical.arbitrary V) ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5).support
        · by_cases hb : a ∈ goodRootᶜ
          · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (s := goodRootᶜ ∩ _) ⟨hb, hm⟩]
          · rw [Set.indicator_of_notMem hb,
              Set.indicator_of_notMem (s := goodRootᶜ ∩ _) (fun h => hb h.1)]
        · have h0 : learnRootAlg (Classical.arbitrary V) ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5 a = 0 := by
            simpa [PMF.mem_support_iff] using hm
          rw [Set.indicator_apply, Set.indicator_apply, h0]; split_ifs <;> rfl
      rw [hmeas_eq]
      have h1 := MeasureTheory.measure_mono
        (μ := (learnRootAlg (Classical.arbitrary V) ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5).toOuterMeasure)
        hsub_bad
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (learnRootAlg (Classical.arbitrary V) ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5)
        {a | IsRoot G (ParQueryAlg.eval (pairPathOracle G) a)}
      have hreal : ((learnRootAlg (Classical.arbitrary V) ⌈4 * Real.sqrt (n : ℝ)⌉₊ 5).toOuterMeasure
          {a | IsRoot G (ParQueryAlg.eval (pairPathOracle G) a)}ᶜ).toReal ≤
          5 / ((n : ℝ) ^ 2) := by
        have hpr := hrspec.1
        push_cast at hpr
        linarith
      refine h1.trans ?_
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
  -- Stage-2 failure probability given a good `aRoot ∈ goodRoot`
  let goodAlg : Set (ParQueryAlg (V × V) (V × Digraph V)) := {alg |
    ParQueryAlg.eval (pairPathOracle G) alg = (r, G) ∧
    ParQueryAlg.numQueries (pairPathOracle G) alg ≤
      max (Qroot + Qspan + 1) d * (n * M + n * (h + 1)) ∧
    ParQueryAlg.numRounds (pairPathOracle G) alg ≤ (14 + 18 * Kstep) * M}
  have hspan_spec := learnSpanningTree_spec (V := V) (G := G) (r := r) (d := d) (c := 2) (α := 2)
    hd hrootDAG hdeg hbd2
  have hstep2 : ∀ aRoot ∉ goodRootᶜ,
      ((syncIterTapePMF V d T).map fun ωSpan =>
        aRoot.bind fun r' =>
          (learnSpanningTreeDet d 2 g T r' ωSpan).bind fun Ttree =>
            (learnCrossEdgeAlg Ttree r').map fun e =>
              (r', Ttree ⊔ singleEdge e.1 e.2)).toOuterMeasure
        goodAlgᶜ ≤
        ENNReal.ofReal (if n = 1 then 0 else 1 / ((n : ℝ) ^ 2)) := by
    intro aRoot haRoot
    have hgoodR : aRoot ∈ goodRoot := not_not.mp haRoot
    obtain ⟨hr_eq, hq_root, hr_root⟩ := hgoodR
    rw [PMF.toOuterMeasure_map_apply]
    let goodSpan : Set (ParQueryAlg (V × V) (Digraph V)) :=
      {a | let E := ParQueryAlg.eval (pairPathOracle G) a; E ≤ G ∧ IsArborescence E r}
    have hsub2 : ((fun ωSpan => aRoot.bind fun r' =>
          (learnSpanningTreeDet d 2 g T r' ωSpan).bind fun Ttree =>
            (learnCrossEdgeAlg Ttree r').map fun e => (r', Ttree ⊔ singleEdge e.1 e.2)) ⁻¹'
          goodAlgᶜ) ∩ (syncIterTapePMF V d T).support ⊆
        (learnSpanningTreeDet d 2 g T r) ⁻¹' goodSpanᶜ := by
      rintro ωSpan ⟨hbad, hω⟩ hsp
      apply hbad
      set Ttree := ParQueryAlg.eval (pairPathOracle G) (learnSpanningTreeDet d 2 g T r ωSpan)
      have hT_leG : Ttree ≤ G := hsp.1
      have hT_arb : IsArborescence Ttree r := hsp.2
      have hT_deg : MaxDegreeLe Ttree d := fun v => by
        have hin : inDegree Ttree v ≤ inDegree G v :=
          Finset.card_le_card fun u hu => mem_parents.mpr (hT_leG (mem_parents.mp hu))
        have hout : outDegree Ttree v ≤ outDegree G v :=
          Finset.card_le_card fun u hu => mem_children.mpr (hT_leG (mem_children.mp hu))
        exact (Nat.add_le_add hin hout).trans (hdeg v)
      have hT_hh : HeightLe Ttree h := fun u v p hp => hh u v p (isDipath_mono hT_leG hp)
      obtain ⟨⟨s, t⟩, ⟨hnot, heq_st, -, -⟩, -⟩ :=
        hG.unique_crossEdge_of_arborescence hT_leG hT_arb
      obtain ⟨hce_eval, hce_q, hce_r⟩ :=
        lemma_learn_cross_edge hG hT_arb hnot heq_st hT_deg hT_hh
      have hsp_supp : learnSpanningTreeDet d 2 g T r ωSpan ∈
          (learnSpanningTreeAlg d 2 2 r).support := by
        rw [learnSpanningTreeAlg_eq, learnSpanningTreeWithN_eq, PMF.mem_support_map_iff]
        exact ⟨ωSpan, hω, rfl⟩
      obtain ⟨hq_sp, hr_sp⟩ := hspan_spec.2 _ hsp_supp
      rw [h200] at hq_sp
      change ParQueryAlg.numQueries (pairPathOracle G) (learnSpanningTreeDet d 2 g T r ωSpan) ≤
        max g 200 * T * n at hq_sp
      change ParQueryAlg.numRounds (pairPathOracle G) (learnSpanningTreeDet d 2 g T r ωSpan) ≤
        18 * T at hr_sp
      change ParQueryAlg.numQueries (pairPathOracle G) (learnCrossEdgeAlg Ttree r) ≤
        d * n * (h + 1) + n at hce_q
      simp only [goodAlg, Set.mem_ofPred_eq, ParQueryAlg.eval_bind,
        ParQueryAlg.eval_map, ParQueryAlg.numQueries_bind, ParQueryAlg.numQueries_map,
        ParQueryAlg.numRounds_bind, ParQueryAlg.numRounds_map, hr_eq]
      refine ⟨by rw [hce_eval, ← heq_st], ?_, ?_⟩
      · change ParQueryAlg.numQueries (pairPathOracle G) aRoot +
            (ParQueryAlg.numQueries (pairPathOracle G) (learnSpanningTreeDet d 2 g T r ωSpan) +
              ParQueryAlg.numQueries (pairPathOracle G) (learnCrossEdgeAlg Ttree r)) ≤ _
        have hq_sp' : max g 200 * T * n ≤ Qspan * (n * M) := by
          calc max g 200 * T * n
              ≤ max g 200 * (Kstep * M) * n :=
                Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ hT_le)
            _ = Qspan * (n * M) := by simp only [Qspan]; ring
        have hq_root' : Qroot * n ≤ Qroot * (n * M) := by
          calc Qroot * n ≤ Qroot * n * M := Nat.le_mul_of_pos_right _ (by omega)
            _ = Qroot * (n * M) := by ring
        have h1n : n ≤ 1 * (n * M) := by
          calc n ≤ n * M := Nat.le_mul_of_pos_right _ (by omega)
            _ = 1 * (n * M) := by ring
        have hsum_le : Qroot * (n * M) + Qspan * (n * M) + (d * n * (h + 1) + 1 * (n * M)) ≤
            max (Qroot + Qspan + 1) d * (n * M + n * (h + 1)) := by
          have h1 : (Qroot + Qspan + 1) * (n * M) ≤ max (Qroot + Qspan + 1) d * (n * M) :=
            Nat.mul_le_mul_right _ (le_max_left _ _)
          have h2 : d * (n * (h + 1)) ≤ max (Qroot + Qspan + 1) d * (n * (h + 1)) :=
            Nat.mul_le_mul_right _ (le_max_right _ _)
          have hL : Qroot * (n * M) + Qspan * (n * M) + (d * n * (h + 1) + 1 * (n * M)) =
              (Qroot + Qspan + 1) * (n * M) + d * (n * (h + 1)) := by ring
          have hR : max (Qroot + Qspan + 1) d * (n * M + n * (h + 1)) =
              max (Qroot + Qspan + 1) d * (n * M) + max (Qroot + Qspan + 1) d * (n * (h + 1)) := by
            ring
          omega
        omega
      · change ParQueryAlg.numRounds (pairPathOracle G) aRoot +
            (ParQueryAlg.numRounds (pairPathOracle G) (learnSpanningTreeDet d 2 g T r ωSpan) +
              ParQueryAlg.numRounds (pairPathOracle G) (learnCrossEdgeAlg Ttree r)) ≤ _
        have hr_sp' : 18 * T ≤ 18 * Kstep * M := by
          calc 18 * T ≤ 18 * (Kstep * M) := Nat.mul_le_mul_left 18 hT_le
            _ = 18 * Kstep * M := by ring
        have h14 : 14 ≤ 14 * M := Nat.le_mul_of_pos_right 14 (by omega)
        have hR : (14 + 18 * Kstep) * M = 14 * M + 18 * Kstep * M := by ring
        omega
    have hmeas_eq : (syncIterTapePMF V d T).toOuterMeasure
        ((fun ωSpan => aRoot.bind fun r' =>
          (learnSpanningTreeDet d 2 g T r' ωSpan).bind fun Ttree =>
            (learnCrossEdgeAlg Ttree r').map fun e => (r', Ttree ⊔ singleEdge e.1 e.2)) ⁻¹'
          goodAlgᶜ) =
        (syncIterTapePMF V d T).toOuterMeasure
          (((fun ωSpan => aRoot.bind fun r' =>
            (learnSpanningTreeDet d 2 g T r' ωSpan).bind fun Ttree =>
              (learnCrossEdgeAlg Ttree r').map fun e => (r', Ttree ⊔ singleEdge e.1 e.2)) ⁻¹'
            goodAlgᶜ) ∩ (syncIterTapePMF V d T).support) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun ω => ?_
      by_cases hm : ω ∈ (syncIterTapePMF V d T).support
      · by_cases hb : ω ∈ (fun ωSpan => aRoot.bind fun r' =>
            (learnSpanningTreeDet d 2 g T r' ωSpan).bind fun Ttree =>
              (learnCrossEdgeAlg Ttree r').map fun e => (r', Ttree ⊔ singleEdge e.1 e.2)) ⁻¹'
            goodAlgᶜ
        · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (s := _ ∩ _) ⟨hb, hm⟩]
        · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (s := _ ∩ _) (fun h => hb h.1)]
      · have h0 : syncIterTapePMF V d T ω = 0 := by simpa [PMF.mem_support_iff] using hm
        rw [Set.indicator_apply, Set.indicator_apply, h0]; split_ifs <;> rfl
    rw [hmeas_eq]
    have h1 := MeasureTheory.measure_mono (μ := (syncIterTapePMF V d T).toOuterMeasure) hsub2
    have hmap : (syncIterTapePMF V d T).toOuterMeasure
        ((learnSpanningTreeDet d 2 g T r) ⁻¹' goodSpanᶜ) =
        (learnSpanningTreeAlg d 2 2 r).toOuterMeasure goodSpanᶜ := by
      rw [learnSpanningTreeAlg_eq, learnSpanningTreeWithN_eq, PMF.toOuterMeasure_map_apply]
    refine (h1.trans (le_of_eq hmap)).trans ?_
    by_cases hn1 : n = 1
    · rw [ite_eq_left hn1, ENNReal.ofReal_zero]
      -- On `n = 1`, `G` cannot be an almost-tree since `G.Adj s₀ t₀` implies `s₀ ≠ t₀`.
      exfalso
      obtain ⟨T₀, s₀, t₀, -, -, heq₀⟩ := hG.exists_decomp
      have hst : G.Adj s₀ t₀ := heq₀ ▸ Or.inr ⟨rfl, rfl⟩
      have hne : s₀ ≠ t₀ := fun hEq => hG.isDAG.not_adj_self s₀ (hEq ▸ hst)
      exact hne (Fintype.card_le_one_iff.mp (by omega) s₀ t₀)
    · rw [ite_eq_right hn1]
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (learnSpanningTreeAlg d 2 2 r) goodSpan
      have hreal : ((learnSpanningTreeAlg d 2 2 r).toOuterMeasure goodSpanᶜ).toReal ≤
          1 / ((n : ℝ) ^ 2) := by linarith [hspan_spec.1]
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
  -- Combine Stage 1 + Stage 2 via `toOuterMeasure_bind_le_add`!
  have hcompl_le : ((learnAlmostTreeAlg (V := V) d).toOuterMeasure goodAlgᶜ).toReal ≤
      1 / (n : ℝ) := by
    have hn2 : 2 ≤ n := by
      obtain ⟨T₀, s₀, t₀, -, -, heq₀⟩ := hG.exists_decomp
      have hst : G.Adj s₀ t₀ := heq₀ ▸ Or.inr ⟨rfl, rfl⟩
      have hne : s₀ ≠ t₀ := fun hEq => hG.isDAG.not_adj_self s₀ (hEq ▸ hst)
      have hcard : 2 ≤ ({s₀, t₀} : Finset V).card := by rw [Finset.card_pair hne]
      exact hcard.trans (Finset.card_le_univ _)
    have hn1 : n ≠ 1 := by omega
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le_add
      (almostTreeRootAlg (V := V)) _ goodRootᶜ goodAlgᶜ
      (ENNReal.ofReal (if n = 1 then 0 else 1 / ((n : ℝ) ^ 2)))
      (fun a _ ha => hstep2 a ha)
    change ((almostTreeRootAlg (V := V)).bind _).toOuterMeasure goodAlgᶜ ≤ _ at hbind
    have henn : (learnAlmostTreeAlg (V := V) d).toOuterMeasure goodAlgᶜ ≤
        ENNReal.ofReal (1 / (n : ℝ)) := by
      refine hbind.trans ?_
      rw [ite_eq_right hn1]
      by_cases hsmall : n ≤ N₀
      · rw [ite_eq_left hsmall, ENNReal.ofReal_zero] at hroot_fail
        calc (almostTreeRootAlg (V := V)).toOuterMeasure goodRootᶜ +
              ENNReal.ofReal (1 / ((n : ℝ) ^ 2))
            ≤ 0 + ENNReal.ofReal (1 / ((n : ℝ) ^ 2)) := by gcongr
          _ = ENNReal.ofReal (1 / ((n : ℝ) ^ 2)) := zero_add _
          _ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      · rw [ite_eq_right hsmall] at hroot_fail
        have h10 : 10 ≤ n := by
          have : 10 ≤ N₀ := le_max_left _ _
          omega
        calc (almostTreeRootAlg (V := V)).toOuterMeasure goodRootᶜ +
              ENNReal.ofReal (1 / ((n : ℝ) ^ 2))
            ≤ ENNReal.ofReal (5 / ((n : ℝ) ^ 2)) + ENNReal.ofReal (1 / ((n : ℝ) ^ 2)) := by gcongr
          _ = ENNReal.ofReal (6 / ((n : ℝ) ^ 2)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h10R : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h10
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (learnAlmostTreeAlg (V := V) d) goodAlg
  linarith

end AlmostTreeLearning

end Papers.arxiv_2208_04216
