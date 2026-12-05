module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16264.Algorithm
public import Papers.arxiv_2203_16264.ProbTools
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Neighborhood Packing, Stopping-Time Conditioning, and Single-Chunk Analysis

This module provides the combinatorial and probabilistic infrastructure supporting Subsection 5.1
(`lem:const`, `thm:fin1`, `cor:max`) and Section 4 (`thm:lower_bound`) of Aditya Acharya and
David M. Mount, *Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`).

## Main definitions

* `incidentEdges` and `closedEdgeNhd`: open and closed line-graph neighborhoods of a tree edge.
* `extendSwaps`: extends a finite swap sample `Fin M → T.edgeSet` to `ℕ → T.edgeSet`.
* `isIncreasingSwapAt2`: whether evolver swap `r` at speedup `c = 2` strictly increases
  `overallDist`.

## Main results

* `card_edgeSet_eq_pred`: a finite tree on `n` vertices has `n - 1` edges.
* `exists_disjoint_closed_edge_nhds`: any edge subset `E'` of a max-degree-`k` tree contains
  at least `|E'| / (2 k + 1) ^ 2` edges with pairwise disjoint closed neighborhoods.
* `uniformOfFintype_stopping_chunk_bound`: general stopping-time conditioning inequality for
  uniform finite-horizon swap sequences.
* `toOuterMeasure_uniformOfFintype_exists_le`: finite union bound on `uniformOfFintype`.
* `chunk_good_edges_le_nonincreasing`: every isolated double-swapped edge avoiding the
  algorithm's deterministic window yields a non-increasing evolver swap at `c = 2`.
* `chunk_good_edges_tail`: exponential tail bound on good edges in a single chunk via
  `lem:poisson` and `lem:ch`.
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph MeasureTheory ProbabilityTheory
open scoped NNReal

section TreeEdges

variable {V : Type*}

/-- A finite tree `T` on `|V|` vertices has `|T.edgeSet| + 1 = |V|`. -/
theorem card_edgeSet_eq_pred [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet] :
    Fintype.card T.edgeSet + 1 = Fintype.card V := by
  have h := (SimpleGraph.isTree_iff_connected_and_card (G := T)).mp hT |>.2
  simpa only [Nat.card_eq_fintype_card] using h

/-- Any finite tree with at least `2` vertices has a nonempty edge set. -/
theorem nonempty_edgeSet_of_two_le_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) : Nonempty T.edgeSet := by
  classical
  have : Fintype T.edgeSet := Fintype.ofFinite _
  have hcard := card_edgeSet_eq_pred hT
  exact Fintype.card_pos_iff.mp (by omega)

/-- The set of edges of `T` distinct from `e` and sharing a vertex with `e`. -/
noncomputable def incidentEdges (T : SimpleGraph V) [Fintype T.edgeSet] (e : T.edgeSet) :
    Finset T.edgeSet := by
  classical
  exact Finset.univ.filter fun f : T.edgeSet ↦ f ≠ e ∧ ∃ v : V, v ∈ e.1 ∧ v ∈ f.1

/-- Membership characterization of `incidentEdges`. -/
theorem mem_incidentEdges_iff (T : SimpleGraph V) [Fintype T.edgeSet] (e f : T.edgeSet) :
    f ∈ incidentEdges T e ↔ f ≠ e ∧ ∃ v : V, v ∈ e.1 ∧ v ∈ f.1 := by
  classical
  simp [incidentEdges]

/-- Closed line-graph neighborhood of `e`: `e` together with all edges incident to `e`. -/
noncomputable def closedEdgeNhd (T : SimpleGraph V) [Fintype T.edgeSet] (e : T.edgeSet) :
    Finset T.edgeSet := by
  classical
  exact insert e (incidentEdges T e)

/-- `e` is not in its open incident neighborhood `incidentEdges T e`. -/
theorem not_mem_incidentEdges (T : SimpleGraph V) [Fintype T.edgeSet] (e : T.edgeSet) :
    e ∉ incidentEdges T e := by
  classical
  simp [incidentEdges]

/-- Membership characterization of `closedEdgeNhd`. -/
theorem mem_closedEdgeNhd_iff (T : SimpleGraph V) [Fintype T.edgeSet] (e f : T.edgeSet) :
    f ∈ closedEdgeNhd T e ↔ ∃ v : V, v ∈ e.1 ∧ v ∈ f.1 := by
  classical
  simp only [closedEdgeNhd, incidentEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · rcases f with ⟨fs, hf⟩
      induction fs using Sym2.ind with
      | _ u v => exact ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩
    · exact h
  · intro h
    by_cases hfe : f = e
    · left; exact hfe
    · right; exact ⟨hfe, h⟩

/-- Every edge belongs to its own closed neighborhood `closedEdgeNhd T e`. -/
theorem mem_closedEdgeNhd_self (T : SimpleGraph V) [Fintype T.edgeSet] (e : T.edgeSet) :
    e ∈ closedEdgeNhd T e := by
  rw [mem_closedEdgeNhd_iff]
  rcases e with ⟨es, _⟩
  induction es using Sym2.ind with
  | _ u v => exact ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩

/-- `closedEdgeNhd` is symmetric. -/
theorem mem_closedEdgeNhd_comm (T : SimpleGraph V) [Fintype T.edgeSet] (e f : T.edgeSet) :
    f ∈ closedEdgeNhd T e ↔ e ∈ closedEdgeNhd T f := by
  simp only [mem_closedEdgeNhd_iff]
  exact ⟨fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩⟩

/-- The number of edges of `T` incident to a vertex `v` is at most `T.degree v`. -/
theorem card_edges_mem_vertex_le [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] [Fintype T.edgeSet] (v : V) :
    (Finset.univ.filter fun e : T.edgeSet ↦ v ∈ e.1).card ≤ T.degree v := by
  classical
  have hinj :
      (Finset.univ.filter fun e : T.edgeSet ↦ v ∈ e.1).card ≤ (T.neighborFinset v).card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ swapSym2 e.1 v) ?_ ?_
    · intro e he
      have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact swapSym2_adj e.2 hv
    · intro e₁ he₁ e₂ he₂ heq
      have hv₁ : v ∈ e₁.1 := (Finset.mem_filter.mp he₁).2
      have hv₂ : v ∈ e₂.1 := (Finset.mem_filter.mp he₂).2
      apply Subtype.ext
      rcases e₁ with ⟨e₁, he₁'⟩
      rcases e₂ with ⟨e₂, he₂'⟩
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          dsimp at hv₁ hv₂ heq ⊢
          rw [Sym2.mem_iff] at hv₁ hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with h2 | h2
          · subst h2; simp only [swapSym2_mk, Equiv.swap_apply_left] at heq; subst heq; rfl
          · subst h2
            simp only [swapSym2_mk, Equiv.swap_apply_left, Equiv.swap_apply_right] at heq
            subst heq; exact Sym2.eq_swap
          · subst h2
            simp only [swapSym2_mk, Equiv.swap_apply_left, Equiv.swap_apply_right] at heq
            subst heq; exact Sym2.eq_swap
          · subst h2; simp only [swapSym2_mk, Equiv.swap_apply_right] at heq; subst heq; rfl
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using hinj

/-- In a graph of maximum degree `≤ k`, every edge has at most `2 * k` incident edges. -/
theorem card_incidentEdges_le [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] [Fintype T.edgeSet] {k : ℕ} (hdeg : ∀ v : V, T.degree v ≤ k)
    (e : T.edgeSet) :
    (incidentEdges T e).card ≤ 2 * k := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hsub :
        incidentEdges T ⟨s(u, v), he⟩ ⊆
          (Finset.univ.filter fun f : T.edgeSet ↦ u ∈ f.1) ∪
            (Finset.univ.filter fun f : T.edgeSet ↦ v ∈ f.1) := by
      intro f hf
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf.2 with ⟨w, hw1, hw2⟩
      rw [Sym2.mem_iff] at hw1
      rw [Finset.mem_union]
      rcases hw1 with rfl | rfl
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩
    calc
      (incidentEdges T ⟨s(u, v), he⟩).card
          ≤ ((Finset.univ.filter fun f : T.edgeSet ↦ u ∈ f.1) ∪
              (Finset.univ.filter fun f : T.edgeSet ↦ v ∈ f.1)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun f : T.edgeSet ↦ u ∈ f.1).card +
            (Finset.univ.filter fun f : T.edgeSet ↦ v ∈ f.1).card := Finset.card_union_le _ _
      _ ≤ T.degree u + T.degree v :=
            Nat.add_le_add (card_edges_mem_vertex_le u) (card_edges_mem_vertex_le v)
      _ ≤ k + k := Nat.add_le_add (hdeg u) (hdeg v)
      _ = 2 * k := by omega

/-- In a graph of maximum degree `≤ k`, `|closedEdgeNhd T e| ≤ 2 * k + 1`. -/
theorem card_closedEdgeNhd_le [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] [Fintype T.edgeSet] {k : ℕ} (hdeg : ∀ v : V, T.degree v ≤ k)
    (e : T.edgeSet) :
    (closedEdgeNhd T e).card ≤ 2 * k + 1 := by
  classical
  have hsub : closedEdgeNhd T e ⊆ insert e (incidentEdges T e) := by
    intro f hf
    rw [Finset.mem_insert, mem_incidentEdges_iff]
    by_cases hfe : f = e
    · exact Or.inl hfe
    · exact Or.inr ⟨hfe, (mem_closedEdgeNhd_iff T e f).mp hf⟩
  have h1 : (closedEdgeNhd T e).card ≤ (incidentEdges T e).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le e (incidentEdges T e))
  have hinc := card_incidentEdges_le hdeg e
  omega

/-- Number of edges avoiding a vertex set `S` is at least `|E| - k * |S|`. -/
theorem card_edges_avoiding_vertices_ge [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] [Fintype T.edgeSet] {k : ℕ} (hdeg : ∀ v : V, T.degree v ≤ k)
    (S : Finset V) :
    Fintype.card T.edgeSet ≤
      (Finset.univ.filter fun e : T.edgeSet ↦ ∀ v ∈ e.1, v ∉ S).card + k * S.card := by
  classical
  let hit : Finset T.edgeSet := Finset.univ.filter fun e : T.edgeSet ↦ ∃ v ∈ S, v ∈ e.1
  let avoid : Finset T.edgeSet := Finset.univ.filter fun e : T.edgeSet ↦ ∀ v ∈ e.1, v ∉ S
  have hunion : Finset.univ ⊆ avoid ∪ hit := by
    intro e _
    rw [Finset.mem_union]
    by_cases h : ∃ v ∈ S, v ∈ e.1
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · left
      push Not at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv hvS ↦ h v hvS hv⟩
  have hhit_sub : hit ⊆ S.biUnion fun v ↦ Finset.univ.filter fun e : T.edgeSet ↦ v ∈ e.1 := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨v, hvS, hve⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩⟩
  have hhit_le : hit.card ≤ k * S.card := by
    calc
      hit.card ≤ (S.biUnion fun v ↦ Finset.univ.filter fun e : T.edgeSet ↦ v ∈ e.1).card :=
          Finset.card_le_card hhit_sub
      _ ≤ ∑ v ∈ S, (Finset.univ.filter fun e : T.edgeSet ↦ v ∈ e.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, k := Finset.sum_le_sum fun v _ ↦ (card_edges_mem_vertex_le v).trans (hdeg v)
      _ = S.card * k := by simp
      _ = k * S.card := mul_comm _ _
  have htot : Fintype.card T.edgeSet ≤ avoid.card + hit.card := by
    calc
      Fintype.card T.edgeSet = (Finset.univ : Finset T.edgeSet).card := rfl
      _ ≤ (avoid ∪ hit).card := Finset.card_le_card hunion
      _ ≤ avoid.card + hit.card := Finset.card_union_le _ _
  change Fintype.card T.edgeSet ≤ avoid.card + k * S.card
  omega

/-- Greedy packing in the square of the line graph: any edge subset `E'` of a max-degree-`k`
graph contains a subset `I ⊆ E'` with pairwise disjoint closed edge neighborhoods and
`|E'| ≤ |I| * (2 * k + 1) ^ 2`. -/
theorem exists_disjoint_closed_edge_nhds [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] [Fintype T.edgeSet] {k : ℕ} (hdeg : ∀ v : V, T.degree v ≤ k)
    (E' : Finset T.edgeSet) :
    ∃ I ⊆ E',
      (∀ e₁ ∈ I, ∀ e₂ ∈ I, e₁ ≠ e₂ → Disjoint (closedEdgeNhd T e₁) (closedEdgeNhd T e₂)) ∧
      E'.card ≤ I.card * (2 * k + 1) ^ 2 := by
  classical
  induction hcard : E'.card using Nat.strong_induction_on generalizing E' with
  | ind m ih =>
    rcases E'.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp [← hcard]⟩
    · let conflict : Finset T.edgeSet := (closedEdgeNhd T e).biUnion fun g ↦ closedEdgeNhd T g
      have hconf_card : conflict.card ≤ (2 * k + 1) ^ 2 := by
        calc
          conflict.card ≤ ∑ g ∈ closedEdgeNhd T e, (closedEdgeNhd T g).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ closedEdgeNhd T e, (2 * k + 1) :=
            Finset.sum_le_sum fun g _ ↦ card_closedEdgeNhd_le hdeg g
          _ = (closedEdgeNhd T e).card * (2 * k + 1) := by simp
          _ ≤ (2 * k + 1) * (2 * k + 1) :=
            Nat.mul_le_mul_right _ (card_closedEdgeNhd_le hdeg e)
          _ = (2 * k + 1) ^ 2 := by rw [sq]
      have he_conf : e ∈ conflict := by
        refine Finset.mem_biUnion.mpr ⟨e, mem_closedEdgeNhd_self T e, mem_closedEdgeNhd_self T e⟩
      let E'' : Finset T.edgeSet := E' \ conflict
      have hlt : E''.card < m := by
        have hsub : E'' ⊂ E' := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩
          have : e ∈ E'' := heq ▸ he
          exact (Finset.mem_sdiff.mp this).2 he_conf
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨I', hI'sub, hI'disj, hI'card⟩ := ih E''.card hlt E'' rfl
      have he_not_I' : e ∉ I' := fun h ↦ (Finset.mem_sdiff.mp (hI'sub h)).2 he_conf
      refine ⟨insert e I', Finset.insert_subset he (hI'sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro e₁ h₁ e₂ h₂ hne
        have hdisj_e : ∀ f ∈ I', Disjoint (closedEdgeNhd T e) (closedEdgeNhd T f) := by
          intro f hf
          rw [Finset.disjoint_left]
          intro g hge hgf
          have hf_conf : f ∈ conflict :=
            Finset.mem_biUnion.mpr ⟨g, hge, (mem_closedEdgeNhd_comm T f g).mp hgf⟩
          exact (Finset.mem_sdiff.mp (hI'sub hf)).2 hf_conf
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact absurd rfl hne
        · exact hdisj_e e₂ h₂'
        · exact (hdisj_e e₁ h₁').symm
        · exact hI'disj e₁ h₁' e₂ h₂' hne
      · have hE'le : E'.card ≤ E''.card + conflict.card := by
          have hsub : E' ⊆ E'' ∪ conflict := fun x hx ↦ by
            by_cases hxc : x ∈ conflict
            · exact Finset.mem_union_right _ hxc
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxc⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_insert_of_notMem he_not_I', Nat.add_mul, one_mul]
        omega

end TreeEdges

section FiniteHorizonProbability

/-- Extend a finite sequence of `M` swaps to `ℕ → α` using a default element `e₀` past `M`. -/
def extendSwaps {α : Type*} (e₀ : α) {M : ℕ} (swaps : Fin M → α) (r : ℕ) : α :=
  if h : r < M then swaps ⟨r, h⟩ else e₀

/-- Evaluating `extendSwaps` below `M`. -/
theorem extendSwaps_of_lt {α : Type*} (e₀ : α) {M : ℕ} (swaps : Fin M → α) {r : ℕ} (hr : r < M) :
    extendSwaps e₀ swaps r = swaps ⟨r, hr⟩ := by
  simp [extendSwaps, hr]

/-- `applyEvolverSwaps` for `AdversarialEvolver.ofSeq` depends only on swaps in `[r₀, r₀ + m)`. -/
theorem applyEvolverSwaps_ofSeq_congr {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} {sw₁ sw₂ : ℕ → T.edgeSet} {r₀ m : ℕ}
    (h : ∀ r, r₀ ≤ r → r < r₀ + m → sw₁ r = sw₂ r) (st : ExecState T A) :
    applyEvolverSwaps (AdversarialEvolver.ofSeq sw₁) r₀ m st =
      applyEvolverSwaps (AdversarialEvolver.ofSeq sw₂) r₀ m st := by
  induction m generalizing r₀ st with
  | zero => simp [applyEvolverSwaps_zero]
  | succ m ih =>
    rw [applyEvolverSwaps_succ, applyEvolverSwaps_succ]
    have hstep : evolverStep (AdversarialEvolver.ofSeq sw₁) r₀ st =
        evolverStep (AdversarialEvolver.ofSeq sw₂) r₀ st := by
      ext : 1
      · simp [evolverStep_trueLabeling, h r₀ le_rfl (by omega)]
      · simp
      · simp
    rw [hstep]
    exact ih (fun r h1 h2 ↦ h r (by omega) (by omega)) _

/-- `runExec` under an oblivious swap sequence depends only on swap indices `< evolverSteps c t`. -/
theorem runExec_ofSeq_eq_of_prefix {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T)
    {c : ℝ} (hc : 0 < c) (st₀ : ExecState T A) {sw₁ sw₂ : ℕ → T.edgeSet} {t : ℕ}
    (h : ∀ r < evolverSteps c t, sw₁ r = sw₂ r) :
    runExec hT A (AdversarialEvolver.ofSeq sw₁) c st₀ t =
      runExec hT A (AdversarialEvolver.ofSeq sw₂) c st₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmono : evolverSteps c t ≤ evolverSteps c (t + 1) :=
      evolverSteps_mono hc.le (Nat.le_succ t)
    have hih := ih (fun r hr ↦ h r (lt_of_lt_of_le hr hmono))
    rw [runExec_succ, runExec_succ, tickStep_eq, tickStep_eq, hih]
    refine applyEvolverSwaps_ofSeq_congr (fun r _ hr ↦ h r ?_) _
    omega

/-- `phaseTime` under an oblivious swap sequence is a stopping time: if two swap sequences agree
on all swap indices `< evolverSteps c (phaseTime ... sw₁ p)`, they have the same `phaseTime p`. -/
theorem phaseTime_ofSeq_eq_of_prefix {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    {c : ℝ} (hc : 2 ≤ c) (st₀ : ExecState T (trackingAlg T hn enum))
    (hinit : trackingPhase st₀ = 0) {sw₁ sw₂ : ℕ → T.edgeSet} {p : ℕ}
    (h : ∀ r < evolverSteps c (phaseTime hT (AdversarialEvolver.ofSeq sw₁) hc st₀ hinit p),
      sw₁ r = sw₂ r) :
    phaseTime hT (AdversarialEvolver.ofSeq sw₁) hc st₀ hinit p =
      phaseTime hT (AdversarialEvolver.ofSeq sw₂) hc st₀ hinit p := by
  classical
  let t₁ := phaseTime hT (AdversarialEvolver.ofSeq sw₁) hc st₀ hinit p
  have hagree : ∀ t ≤ t₁,
      runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw₁) c st₀ t =
        runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw₂) c st₀ t := by
    intro t ht
    refine runExec_ofSeq_eq_of_prefix hT _ (by linarith) st₀ (fun r hr ↦ h r ?_)
    exact lt_of_lt_of_le hr (evolverSteps_mono (by linarith) ht)
  have hreach₂ :
      trackingPhase (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw₂) c st₀ t₁) =
        p := by
    rw [← hagree t₁ le_rfl]
    exact trackingPhase_phaseTime hT (AdversarialEvolver.ofSeq sw₁) hc st₀ hinit p
  have hle : phaseTime hT (AdversarialEvolver.ofSeq sw₂) hc st₀ hinit p ≤ t₁ :=
    phaseTime_le_of_eq hT (AdversarialEvolver.ofSeq sw₂) hc st₀ hinit hreach₂
  refine le_antisymm ?_ hle
  by_contra hlt
  push Not at hlt
  let t₂ := phaseTime hT (AdversarialEvolver.ofSeq sw₂) hc st₀ hinit p
  have h2 : trackingPhase (runExec hT (trackingAlg T hn enum)
      (AdversarialEvolver.ofSeq sw₁) c st₀ t₂) = p := by
    rw [hagree t₂ (Nat.le_of_lt hlt)]
    exact trackingPhase_phaseTime hT (AdversarialEvolver.ofSeq sw₂) hc st₀ hinit p
  exact trackingPhase_ne_of_lt_phaseTime hT (AdversarialEvolver.ofSeq sw₁) hc st₀ hinit hlt h2

/-- Finite union bound for events under `Cslib.Probability.PMF.uniformOfFintype`. -/
theorem toOuterMeasure_uniformOfFintype_exists_le {α ι : Type*} [Fintype α] [Nonempty α]
    (S : Finset ι) (Bad : ι → α → Prop) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure
        {x | ∃ i ∈ S, Bad i x}).toReal ≤
      ∑ i ∈ S, ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure
        {x | Bad i x}).toReal := by
  classical
  simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun x : α ↦ ∃ i ∈ S, Bad i x) ⊆
      S.biUnion fun i ↦ Finset.univ.filter fun x : α ↦ Bad i x := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨i, hiS, hBad⟩
    exact Finset.mem_biUnion.mpr ⟨i, hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBad⟩⟩
  have hcard : (Finset.univ.filter fun x : α ↦ ∃ i ∈ S, Bad i x).card ≤
      ∑ i ∈ S, (Finset.univ.filter fun x : α ↦ Bad i x).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hcard

/-- Splicing a chunk `chunk : Fin m → α` into `f : Fin M → α` starting at offset `r₀`. -/
def spliceChunk {α : Type*} {M m : ℕ} (r₀ : ℕ) (f : Fin M → α) (chunk : Fin m → α)
    (i : Fin M) : α :=
  if h : r₀ ≤ i.val ∧ i.val < r₀ + m then chunk ⟨i.val - r₀, by omega⟩ else f i

/-- `spliceChunk` preserves coordinates before `r₀`. -/
theorem spliceChunk_of_lt {α : Type*} {M m : ℕ} (r₀ : ℕ) (f : Fin M → α) (chunk : Fin m → α)
    {i : Fin M} (hi : i.val < r₀) :
    spliceChunk r₀ f chunk i = f i := by
  unfold spliceChunk
  have h : ¬(r₀ ≤ i.val ∧ i.val < r₀ + m) := by omega
  simp [h]

/-- `spliceChunk` evaluates to `chunk` inside `[r₀, r₀ + m)`. -/
theorem spliceChunk_of_mem {α : Type*} {M m : ℕ} (r₀ : ℕ) (f : Fin M → α) (chunk : Fin m → α)
    {i : Fin M} (h1 : r₀ ≤ i.val) (h2 : i.val < r₀ + m) :
    spliceChunk r₀ f chunk i = chunk ⟨i.val - r₀, by omega⟩ := by
  unfold spliceChunk
  have h : r₀ ≤ i.val ∧ i.val < r₀ + m := ⟨h1, h2⟩
  simp [h]

/-- General stopping-time conditioning bound on `uniformOfFintype (Fin M → α)`:
if `τ : (Fin M → α) → ℕ` is a stopping time with `τ f + m ≤ M`, `Bad` depends only on coordinates
`< τ f + m`, and for every `f₀` the conditional probability of `Bad (spliceChunk (τ f₀) f₀ chunk)`
over uniform `chunk : Fin m → α` is at most `p`, then the unconditional probability of `Bad` is
at most `p`. -/
theorem uniformOfFintype_stopping_chunk_bound {α : Type*} [Fintype α] [Nonempty α]
    {M m : ℕ} (τ : (Fin M → α) → ℕ) (Bad : (Fin M → α) → Prop) {p : ℝ} (hp : 0 ≤ p)
    (hbound : ∀ f, τ f + m ≤ M)
    (hstop : ∀ f g, (∀ i : Fin M, i.val < τ f → f i = g i) → τ f = τ g)
    (hlocal : ∀ f g, (∀ i : Fin M, i.val < τ f + m → f i = g i) → (Bad f ↔ Bad g))
    (hcond : ∀ f₀ : Fin M → α,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → α)).toOuterMeasure
        {chunk | Bad (spliceChunk (τ f₀) f₀ chunk)}).toReal ≤ p) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin M → α)).toOuterMeasure
        {f | Bad f}).toReal ≤ p := by
  classical
  let a : ℕ := Fintype.card α
  have ha_pos : 0 < a := Fintype.card_pos
  have haM_pos : (0 : ℝ) < (a : ℝ) ^ M := by positivity
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq, Fintype.card_fun, Fintype.card_fin]
  rw [Nat.cast_pow, div_le_iff₀ haM_pos]
  -- Partition `{f | Bad f}` by `r₀ = τ f ∈ range (M + 1)`.
  have hpart_bad :
      (Finset.univ.filter fun f : Fin M → α ↦ Bad f).card =
        ∑ r₀ ∈ Finset.range (M + 1),
          (Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀ ∧ Bad f).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := τ) (s := Finset.univ.filter fun f : Fin M → α ↦ Bad f) (t := Finset.range (M + 1))
      (fun f _ ↦ Finset.mem_range.mpr (by have := hbound f; omega))
    rw [hfib]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hpart_all :
      a ^ M =
        ∑ r₀ ∈ Finset.range (M + 1),
          (Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := τ) (s := (Finset.univ : Finset (Fin M → α))) (t := Finset.range (M + 1))
      (fun f _ ↦ Finset.mem_range.mpr (by have := hbound f; omega))
    simpa [a, Fintype.card_fun, Fintype.card_fin] using hfib
  -- Bound each fiber `r₀`: `#{τ f = r₀ ∧ Bad f} ≤ p * #{τ f = r₀}`.
  have hfiber (r₀ : ℕ) :
      ((Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀ ∧ Bad f).card : ℝ) ≤
        p * ((Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀).card : ℝ) := by
    by_cases hrm : r₀ + m ≤ M
    · -- Split `Fin M → α` into `(Fin r₀ → α) × (Fin m → α) × (Fin (M - r₀ - m) → α)`.
      let split : (Fin M → α) ≃ (Fin r₀ → α) × (Fin m → α) × (Fin (M - r₀ - m) → α) :=
        { toFun := fun f ↦
            (fun i ↦ f ⟨i.val, by omega⟩,
             fun j ↦ f ⟨r₀ + j.val, by omega⟩,
             fun k ↦ f ⟨r₀ + m + k.val, by omega⟩)
          invFun := fun ⟨pre, chunk, suf⟩ i ↦
            if h1 : i.val < r₀ then pre ⟨i.val, h1⟩
            else if h2 : i.val < r₀ + m then chunk ⟨i.val - r₀, by omega⟩
            else suf ⟨i.val - r₀ - m, by omega⟩
          left_inv := fun f ↦ by
            funext i
            dsimp
            split_ifs with h1 h2
            · rfl
            · congr 1; apply Fin.ext; dsimp; omega
            · congr 1; apply Fin.ext; dsimp; omega
          right_inv := fun ⟨pre, chunk, suf⟩ ↦ by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext i; simp [i.isLt]
            · funext j
              have h1 : ¬(r₀ + j.val < r₀) := by omega
              have h2 : r₀ + j.val < r₀ + m := by omega
              simp [h1, h2]
            · funext k
              have h1 : ¬(r₀ + m + k.val < r₀) := by omega
              have h2 : ¬(r₀ + m + k.val < r₀ + m) := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega }
      let preGood : Finset (Fin r₀ → α) :=
        Finset.univ.filter fun pre ↦
          ∃ f : Fin M → α, (split f).1 = pre ∧ τ f = r₀
      have hcard_all :
          (Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀).card =
            preGood.card * a ^ m * a ^ (M - r₀ - m) := by
        have hbij :
            (Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀).card =
              (preGood ×ˢ ((Finset.univ : Finset (Fin m → α)) ×ˢ
                (Finset.univ : Finset (Fin (M - r₀ - m) → α)))).card := by
          refine Finset.card_bij (fun f _ ↦ split f) ?_ ?_ ?_
          · intro f hf
            have hτ : τ f = r₀ := (Finset.mem_filter.mp hf).2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, rfl, hτ⟩,
                Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
          · intro f₁ _ f₂ _ heq
            exact split.injective heq
          · rintro ⟨pre, chunk, suf⟩ hmem
            rcases Finset.mem_filter.mp (Finset.mem_product.mp hmem).1 with
              ⟨_, f₀, hf₀_pre, hf₀_τ⟩
            refine ⟨split.symm (pre, chunk, suf), ?_, split.apply_symm_apply _⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hpre_eq : ∀ i : Fin M, i.val < τ f₀ →
                f₀ i = split.symm (pre, chunk, suf) i := by
              intro i hi
              rw [hf₀_τ] at hi
              have h1 : f₀ i = (split f₀).1 ⟨i.val, hi⟩ := rfl
              rw [h1, hf₀_pre]
              simp [split, hi]
            rw [← hstop f₀ _ hpre_eq, hf₀_τ]
        rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      have hcard_bad_le :
          ((Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀ ∧ Bad f).card : ℝ) ≤
            p * (preGood.card * a ^ m * a ^ (M - r₀ - m) : ℝ) := by
        have hfib_pre :
            (Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀ ∧ Bad f).card =
              ∑ pre ∈ preGood,
                ((Finset.univ.filter fun f : Fin M → α ↦
                    τ f = r₀ ∧ Bad f ∧ (split f).1 = pre).card) := by
          have h := Finset.card_eq_sum_card_fiberwise
            (f := fun f ↦ (split f).1)
            (s := Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀ ∧ Bad f)
            (t := preGood)
            (fun f hf ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, f, rfl, (Finset.mem_filter.mp hf).2.1⟩)
          rw [h]
          refine Finset.sum_congr rfl fun pre _ ↦ ?_
          congr 1
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
        have hpre_bound (pre : Fin r₀ → α) (hpre : pre ∈ preGood) :
            ((Finset.univ.filter fun f : Fin M → α ↦
                τ f = r₀ ∧ Bad f ∧ (split f).1 = pre).card : ℝ) ≤
              p * (a : ℝ) ^ m * (a : ℝ) ^ (M - r₀ - m) := by
          obtain ⟨f₀, hf₀_pre, hf₀_τ⟩ := (Finset.mem_filter.mp hpre).2
          have hbij :
              (Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀ ∧ Bad f ∧ (split f).1 = pre).card =
                ((Finset.univ.filter fun chunk : Fin m → α ↦
                    Bad (spliceChunk (τ f₀) f₀ chunk)) ×ˢ
                  (Finset.univ : Finset (Fin (M - r₀ - m) → α))).card := by
            refine Finset.card_bij (fun f _ ↦ ((split f).2.1, (split f).2.2)) ?_ ?_ ?_
            · intro f hf
              rcases (Finset.mem_filter.mp hf).2 with ⟨hτ, hBad, hsp⟩
              refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Finset.mem_univ _⟩
              have hloc : ∀ i : Fin M, i.val < τ f + m →
                  f i = spliceChunk (τ f₀) f₀ (split f).2.1 i := by
                intro i hi
                rw [hτ] at hi
                unfold spliceChunk
                rw [hf₀_τ]
                split_ifs with hmid
                · dsimp only [split]
                  congr 1; apply Fin.ext; dsimp; omega
                · have hlt : i.val < r₀ := by omega
                  have h1 : f i = (split f).1 ⟨i.val, hlt⟩ := rfl
                  have h2 : f₀ i = (split f₀).1 ⟨i.val, hlt⟩ := rfl
                  rw [h1, h2, hsp, hf₀_pre]
              exact (hlocal f _ hloc).mp hBad
            · intro f₁ hf₁ f₂ hf₂ heq
              have hsp1 := (Finset.mem_filter.mp hf₁).2.2.2
              have hsp2 := (Finset.mem_filter.mp hf₂).2.2.2
              apply split.injective
              exact Prod.ext (hsp1.trans hsp2.symm)
                (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
            · rintro ⟨chunk, suf⟩ hmem
              have hBad : Bad (spliceChunk (τ f₀) f₀ chunk) :=
                (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
              let f : Fin M → α := split.symm (pre, chunk, suf)
              have hsf : split f = (pre, chunk, suf) := split.apply_symm_apply _
              have hpre_eq : ∀ i : Fin M, i.val < τ f₀ → f₀ i = f i := by
                intro i hi
                rw [hf₀_τ] at hi
                have h1 : f₀ i = (split f₀).1 ⟨i.val, hi⟩ := rfl
                rw [h1, hf₀_pre]
                simp [f, split, hi]
              have hτf : τ f = r₀ := by rw [← hstop f₀ f hpre_eq, hf₀_τ]
              have hloc : ∀ i : Fin M, i.val < τ (spliceChunk (τ f₀) f₀ chunk) + m →
                  spliceChunk (τ f₀) f₀ chunk i = f i := by
                have hτsp : τ (spliceChunk (τ f₀) f₀ chunk) = r₀ := by
                  rw [← hstop f₀ _ (fun i hi ↦ by
                    unfold spliceChunk
                    have : ¬(τ f₀ ≤ i.val ∧ i.val < τ f₀ + m) := by omega
                    simp [this]), hf₀_τ]
                intro i hi
                rw [hτsp] at hi
                unfold spliceChunk
                rw [hf₀_τ]
                by_cases h1 : i.val < r₀
                · have hnot : ¬(r₀ ≤ i.val ∧ i.val < r₀ + m) := by omega
                  simp only [hnot, ↓reduceDIte]
                  exact hpre_eq i (by omega)
                · have hmid : r₀ ≤ i.val ∧ i.val < r₀ + m := by omega
                  simp only [hmid]
                  simp [f, split, h1, hi]
              refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτf,
                (hlocal _ f hloc).mp hBad, by rw [hsf]⟩, by rw [hsf]⟩
          rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          have hc_f₀ := hcond f₀
          rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hc_f₀
          simp only [Set.mem_ofPred_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hc_f₀
          have ham_pos : (0 : ℝ) < (a : ℝ) ^ m := by positivity
          have hmul := (div_le_iff₀ ham_pos).mp hc_f₀
          push_cast
          calc
            (((Finset.univ.filter fun chunk : Fin m → α ↦
                  Bad (spliceChunk (τ f₀) f₀ chunk)).card : ℝ) * (a : ℝ) ^ (M - r₀ - m))
                ≤ (p * (a : ℝ) ^ m) * (a : ℝ) ^ (M - r₀ - m) :=
                  mul_le_mul_of_nonneg_right hmul (by positivity)
            _ = p * (a : ℝ) ^ m * (a : ℝ) ^ (M - r₀ - m) := by ring
        rw [hfib_pre, Nat.cast_sum]
        calc
          ∑ pre ∈ preGood,
              ((Finset.univ.filter fun f : Fin M → α ↦
                τ f = r₀ ∧ Bad f ∧ (split f).1 = pre).card : ℝ)
              ≤ ∑ _ ∈ preGood, (p * (a : ℝ) ^ m * (a : ℝ) ^ (M - r₀ - m)) :=
                Finset.sum_le_sum fun pre hpre ↦ hpre_bound pre hpre
          _ = p * (preGood.card * (a : ℝ) ^ m * (a : ℝ) ^ (M - r₀ - m)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hcard_all]
      simpa [Nat.cast_mul, Nat.cast_pow] using hcard_bad_le
    · have hempty : Finset.univ.filter (fun f : Fin M → α ↦ τ f = r₀ ∧ Bad f) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f _ ⟨hτ, _⟩
        have := hbound f
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hp (Nat.cast_nonneg _)
  rw [hpart_bad, Nat.cast_sum]
  calc
    ∑ r₀ ∈ Finset.range (M + 1),
        ((Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀ ∧ Bad f).card : ℝ)
        ≤ ∑ r₀ ∈ Finset.range (M + 1),
            p * ((Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀).card : ℝ) :=
          Finset.sum_le_sum fun r₀ _ ↦ hfiber r₀
    _ = p * ∑ r₀ ∈ Finset.range (M + 1),
          ((Finset.univ.filter fun f : Fin M → α ↦ τ f = r₀).card : ℝ) :=
          (Finset.mul_sum _ _ _).symm
    _ = p * (a : ℝ) ^ M := by
          rw [← Nat.cast_sum, ← hpart_all, Nat.cast_pow]

end FiniteHorizonProbability

section DoubleSwapChunk

/-- At speedup `c = 2`, swap index `r` executes at exact tick `2 * r + 1`. -/
theorem evolverSteps_two_tick_even (r : ℕ) :
    evolverSteps 2 (2 * r + 1) - evolverSteps 2 (2 * r) = 0 := by
  rw [evolverSteps_two, evolverSteps_two]
  omega

/-- At speedup `c = 2`, tick `2 * r + 1` executes exactly one evolver swap, at index `r`. -/
theorem evolverSteps_two_tick_odd (r : ℕ) :
    evolverSteps 2 (2 * r + 1) = r ∧
      evolverSteps 2 (2 * r + 2) - evolverSteps 2 (2 * r + 1) = 1 := by
  rw [evolverSteps_two, evolverSteps_two]
  omega

/-- Whether evolver swap `r` at speedup `c = 2` strictly increases `overallDist`. -/
noncomputable def isIncreasingSwapAt2 {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n}
    {enum : Fin n ≃ L} (sw : ℕ → T.edgeSet)
    (st₀ : ExecState T (trackingAlg T hn enum)) (r : ℕ) : Bool := by
  classical
  let st₁ := algStep hT (trackingAlg T hn enum)
    (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀ (2 * r + 1))
  let st₂ := evolverStep (AdversarialEvolver.ofSeq sw) r st₁
  exact decide (overallDist T st₁.trueLabeling st₁.hypLabeling <
    overallDist T st₂.trueLabeling st₂.hypLabeling)

/-- At `c = 2`, `countIncreasingSwaps` summed over `[s, s + 2 * m)` equals the number of indices
`i : Fin m` with `isIncreasingSwapAt2 (s / 2 + i) = true`. -/
theorem sum_countIncreasingSwaps_chunk {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n}
    {enum : Fin n ≃ L} (sw : ℕ → T.edgeSet) (st₀ : ExecState T (trackingAlg T hn enum))
    (s m : ℕ) :
    (∑ t ∈ Finset.Ico s (s + 2 * m),
      countIncreasingSwaps (AdversarialEvolver.ofSeq sw) (evolverSteps 2 t)
        (evolverSteps 2 (t + 1) - evolverSteps 2 t)
        (algStep hT (trackingAlg T hn enum)
          (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀ t))) =
      ∑ i : Fin m, if isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) then 1 else 0 := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ∑ t ∈ Finset.Ico s (s + 2 * (m + 1)),
          countIncreasingSwaps (AdversarialEvolver.ofSeq sw) (evolverSteps 2 t)
            (evolverSteps 2 (t + 1) - evolverSteps 2 t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀ t)) =
        (∑ t ∈ Finset.Ico s (s + 2 * m),
          countIncreasingSwaps (AdversarialEvolver.ofSeq sw) (evolverSteps 2 t)
            (evolverSteps 2 (t + 1) - evolverSteps 2 t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀ t))) +
        countIncreasingSwaps (AdversarialEvolver.ofSeq sw) (evolverSteps 2 (s + 2 * m))
          (evolverSteps 2 (s + 2 * m + 1) - evolverSteps 2 (s + 2 * m))
          (algStep hT (trackingAlg T hn enum)
            (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀ (s + 2 * m))) +
        countIncreasingSwaps (AdversarialEvolver.ofSeq sw) (evolverSteps 2 (s + 2 * m + 1))
          (evolverSteps 2 (s + 2 * m + 2) - evolverSteps 2 (s + 2 * m + 1))
          (algStep hT (trackingAlg T hn enum)
            (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
              (s + 2 * m + 1))) := by
      rw [show s + 2 * (m + 1) = (s + 2 * m + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    rw [hsplit, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [add_assoc]
    congr 1
    rcases Nat.even_or_odd' s with ⟨q, rfl | rfl⟩
    · have hq : (2 * q) / 2 = q := by omega
      have hev1 : evolverSteps 2 (2 * q + 2 * m + 1) - evolverSteps 2 (2 * q + 2 * m) = 0 := by
        simpa [show 2 * q + 2 * m = 2 * (q + m) by omega] using evolverSteps_two_tick_even (q + m)
      have hev2 := evolverSteps_two_tick_odd (q + m)
      rw [hev1, countIncreasingSwaps_zero, zero_add]
      have heq : 2 * q + 2 * m + 1 = 2 * (q + m) + 1 := by omega
      have heq2 : 2 * q + 2 * m + 2 = 2 * (q + m) + 2 := by omega
      rw [heq2, heq, hev2.2, hev2.1, hq, countIncreasingSwaps_succ, countIncreasingSwaps_zero]
      simp [isIncreasingSwapAt2]
    · have hq : (2 * q + 1) / 2 = q := by omega
      have hev1 := evolverSteps_two_tick_odd (q + m)
      have hev2 :
          evolverSteps 2 (2 * q + 1 + 2 * m + 2) - evolverSteps 2 (2 * q + 1 + 2 * m + 1) = 0 := by
        have h1 : 2 * q + 1 + 2 * m + 2 = 2 * (q + m + 1) + 1 := by omega
        have h2 : 2 * q + 1 + 2 * m + 1 = 2 * (q + m + 1) := by omega
        rw [h1, h2]
        exact evolverSteps_two_tick_even (q + m + 1)
      rw [hev2, countIncreasingSwaps_zero, add_zero]
      have heq : 2 * q + 1 + 2 * m = 2 * (q + m) + 1 := by omega
      have heq2 : 2 * q + 1 + 2 * m + 1 = 2 * (q + m) + 2 := by omega
      rw [heq2, heq, hev1.2, hev1.1, hq, countIncreasingSwaps_succ, countIncreasingSwaps_zero]
      simp [isIncreasingSwapAt2]

/-- Signed distance change identity: swapping edge `e = s(u, v)` twice (with fixed hypothesis
locations for the two labels at `u, v`) produces opposite changes in `overallDist`, so at least
one of the two swaps does NOT strictly increase `overallDist`. -/
theorem not_both_strictly_increasing_double_swap {V L : Type*} [DecidableEq V] [Fintype L]
    {T : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ T.edgeSet) {M₁ M₂ : L ≃ V} {H₁ H₂ : L → V}
    {u v : V} (heq : e = s(u, v))
    (hswap : M₁.symm u = M₂.symm v ∧ M₁.symm v = M₂.symm u)
    (hH : H₁ (M₁.symm u) = H₂ (M₁.symm u) ∧ H₁ (M₁.symm v) = H₂ (M₁.symm v)) :
    ¬(overallDist T M₁ H₁ < overallDist T (swapLabels e M₁) H₁ ∧
      overallDist T M₂ H₂ < overallDist T (swapLabels e M₂) H₂) := by
  classical
  subst heq
  have hadj : T.Adj u v := (mem_edgeSet (G := T)).mp he
  have huv : u ≠ v := hadj.ne
  let lu : L := M₁.symm u
  let lv : L := M₁.symm v
  have hlu_ne : lu ≠ lv := fun h ↦ huv (by simpa [lu, lv] using congrArg M₁ h)
  have hdiff (M : L ≃ V) (H : L → V) (hM : M lu = u ∧ M lv = v ∨ M lu = v ∧ M lv = u) :
      (overallDist T (swapLabels s(u, v) M) H : ℤ) - (overallDist T M H : ℤ) =
        ((T.dist (swapLabels s(u, v) M lu) (H lu) : ℤ) +
          (T.dist (swapLabels s(u, v) M lv) (H lv) : ℤ)) -
        ((T.dist (M lu) (H lu) : ℤ) + (T.dist (M lv) (H lv) : ℤ)) := by
    have hpair : ∀ l : L, l ≠ lu → l ≠ lv → M l ∉ s(u, v) := by
      intro l h1 h2 hmem
      rw [Sym2.mem_iff] at hmem
      rcases hM with ⟨hMu, hMv⟩ | ⟨hMu, hMv⟩ <;> rcases hmem with h | h
      · exact h1 (M.injective (h.trans hMu.symm))
      · exact h2 (M.injective (h.trans hMv.symm))
      · exact h2 (M.injective (h.trans hMv.symm))
      · exact h1 (M.injective (h.trans hMu.symm))
    have hsplit (f : L → V) :
        overallDist T f H =
          T.dist (f lu) (H lu) + T.dist (f lv) (H lv) +
            ∑ l ∈ (Finset.univ.erase lu).erase lv, T.dist (f l) (H l) := by
      rw [overallDist_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ lu)]
      have hlv_mem : lv ∈ Finset.univ.erase lu :=
        Finset.mem_erase.mpr ⟨hlu_ne.symm, Finset.mem_univ lv⟩
      rw [← Finset.add_sum_erase _ _ hlv_mem, add_assoc]
    have hrest :
        ∑ l ∈ (Finset.univ.erase lu).erase lv, T.dist (swapLabels s(u, v) M l) (H l) =
          ∑ l ∈ (Finset.univ.erase lu).erase lv, T.dist (M l) (H l) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlv' : l ≠ lv := (Finset.mem_erase.mp hl).1
      have hlu' : l ≠ lu := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      exact dist_swapLabels_of_not_mem (T := T) M H (hpair l hlu' hlv')
    rw [hsplit (swapLabels s(u, v) M), hsplit M, hrest]
    omega
  have hM1 : M₁ lu = u ∧ M₁ lv = v := ⟨by simp [lu], by simp [lv]⟩
  have hM2 : M₂ lu = v ∧ M₂ lv = u := by
    refine ⟨?_, ?_⟩
    · rw [show lu = M₂.symm v from hswap.1]; simp
    · rw [show lv = M₂.symm u from hswap.2]; simp
  have hd1 := hdiff M₁ H₁ (Or.inl hM1)
  have hd2 := hdiff M₂ H₂ (Or.inr hM2)
  have hsw1u : swapLabels s(u, v) M₁ lu = v := by simp [swapLabels_apply, hM1.1]
  have hsw1v : swapLabels s(u, v) M₁ lv = u := by simp [swapLabels_apply, hM1.2]
  have hsw2u : swapLabels s(u, v) M₂ lu = u := by simp [swapLabels_apply, hM2.1]
  have hsw2v : swapLabels s(u, v) M₂ lv = v := by simp [swapLabels_apply, hM2.2]
  rw [hsw1u, hsw1v, hM1.1, hM1.2] at hd1
  rw [hsw2u, hsw2v, hM2.1, hM2.2, ← hH.1, ← hH.2] at hd2
  dsimp only [lu, lv] at hd1 hd2
  rintro ⟨hlt1, hlt2⟩
  omega

/-- Deterministic set of labels that Algorithm 1 can touch during `L` ticks starting from phase
`p₀`: namely `enum ⟨(p₀ + d) % n, _⟩` for `d < L`. -/
def algWindowLabels {L : Type*} [DecidableEq L] {n : ℕ} (hn : 0 < n) (enum : Fin n ≃ L)
    (p₀ L_len : ℕ) : Finset L :=
  (Finset.range L_len).image fun d ↦ enum ⟨(p₀ + d) % n, Nat.mod_lt _ hn⟩

/-- The deterministic algorithm window has cardinality at most `L_len`. -/
theorem card_algWindowLabels_le {L : Type*} [DecidableEq L] {n : ℕ} (hn : 0 < n)
    (enum : Fin n ≃ L) (p₀ L_len : ℕ) :
    (algWindowLabels hn enum p₀ L_len).card ≤ L_len :=
  (Finset.card_image_le).trans (by simp)

/-- For any label `l ∉ algWindowLabels hn enum (trackingPhase (runExec s)) L_len`, Algorithm 1
never modifies `hypLabeling l` during `[s, s + L_len]`. -/
theorem hypLabeling_unchanged_outside_window {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ}
    {hn : 0 < n} {enum : Fin n ≃ L} (E : AdversarialEvolver T (trackingAlg T hn enum))
    (c : ℝ) (st₀ : ExecState T (trackingAlg T hn enum)) (s L_len : ℕ) {l : L}
    (hl : l ∉ algWindowLabels hn enum
      (trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ s)) L_len) :
    ∀ t, s ≤ t → t ≤ s + L_len →
      (runExec hT (trackingAlg T hn enum) E c st₀ t).hypLabeling l =
        (runExec hT (trackingAlg T hn enum) E c st₀ s).hypLabeling l := by
  let p₀ := trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ s)
  have hph_bound : ∀ d : ℕ,
      trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ (s + d)) ≤ p₀ + d := by
    intro d
    induction d with
    | zero => simp [p₀]
    | succ d ih =>
      rw [show s + (d + 1) = (s + d) + 1 by omega, runExec_succ, trackingPhase_tickStep]
      split_ifs <;> omega
  intro t hst htle
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
  have hd_le : d ≤ L_len := by omega
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show s + (d + 1) = (s + d) + 1 by omega, runExec_succ, tickStep_eq,
      applyEvolverSwaps_hypLabeling]
    have hih := ih (by omega) (by omega) (by omega)
    let st := runExec hT (trackingAlg T hn enum) E c st₀ (s + d)
    have hph_ge : p₀ ≤ trackingPhase st :=
      trackingPhase_runExec_mono hT E c st₀ (Nat.le_add_right s d)
    have hph_le : trackingPhase st ≤ p₀ + d := hph_bound d
    have hne : l ≠ enum st.algState.2 := by
      intro heq
      apply hl
      refine Finset.mem_image.mpr ⟨trackingPhase st - p₀, Finset.mem_range.mpr (by omega), ?_⟩
      rw [heq]
      congr 1
      apply Fin.ext
      have hadd : p₀ + (trackingPhase st - p₀) = trackingPhase st := by omega
      change (p₀ + (trackingPhase st - p₀)) % n = st.algState.2.val
      rw [hadd, trackingPhase_eq, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt st.algState.2.isLt]
    cases hfix : isFixState st
    · rw [(algStep_tracking_of_move hT st hfix).2.2.1 l hne, hih]
    · rw [(algStep_tracking_of_fix hT st hfix).1, hih]

/-- Deterministic single-chunk lower bound at `c = 2`:
given a chunk `[s, s + 2 * m)` (`r₀ = s / 2`) with chunk swaps `chunk i = sw (r₀ + i)`,
let `E'` be the edges avoiding the true vertices of `algWindowLabels` at time `s`.
Then the number of non-increasing evolver swaps in `[s, s + 2 * m)` is at least the number of
edges `e ∈ E'` with `binLoads chunk e ≥ 2` and `∀ e' ∈ incidentEdges T e, binLoads chunk e' = 0`. -/
theorem chunk_good_edges_le_nonincreasing {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet]
    {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L} (sw : ℕ → T.edgeSet)
    (st₀ : ExecState T (trackingAlg T hn enum)) (s m : ℕ)
    (I : Finset T.edgeSet)
    (hI_avoid : ∀ e ∈ I, ∀ v ∈ e.1,
      ((runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀ s).trueLabeling.symm
          v) ∉
        algWindowLabels hn enum
          (trackingPhase (runExec hT (trackingAlg T hn enum)
            (AdversarialEvolver.ofSeq sw) 2 st₀ s)) (2 * m)) :
    let chunk : Fin m → T.edgeSet := fun i ↦ sw (s / 2 + i.val)
    (I.filter fun e ↦ 2 ≤ binLoads chunk e ∧
        ∀ e' ∈ incidentEdges T e, binLoads chunk e' = 0).card ≤
      m - ∑ t ∈ Finset.Ico s (s + 2 * m),
        countIncreasingSwaps (AdversarialEvolver.ofSeq sw) (evolverSteps 2 t)
          (evolverSteps 2 (t + 1) - evolverSteps 2 t)
          (algStep hT (trackingAlg T hn enum)
            (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀ t)) := by
  classical
  intro chunk
  rw [sum_countIncreasingSwaps_chunk hT sw st₀ s m]
  let nonInc : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) = false
  have hnonInc_eq :
      nonInc.card =
        m - ∑ i : Fin m, if isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) then 1 else 0 := by
    have htot :
        (∑ i : Fin m, if isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) then 1 else 0) +
          nonInc.card = m := by
      have h1 : nonInc.card =
          ∑ i : Fin m, if isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) then 0 else 1 := by
        simp only [nonInc, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) <;> simp
      rw [h1, ← Finset.sum_add_distrib]
      have h2 : ∀ i : Fin m,
          (if isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) then 1 else 0) +
          (if isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) then 0 else 1) = 1 := by
        intro i; cases isIncreasingSwapAt2 hT sw st₀ (s / 2 + i.val) <;> simp
      rw [Finset.sum_congr rfl fun i _ ↦ h2 i]
      simp
    omega
  rw [← hnonInc_eq]
  -- Helper: track `trueLabeling` across ticks at `c = 2`!
  -- Specifically, `trueLabeling` at time `t` only changes at swap indices `r < t / 2`, so if we
  -- know the swaps in `[s / 2, r)`, we know `trueLabeling` right before swap `r`!
  have htrue_step : ∀ (r : ℕ) (x : L),
      (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
          (2 * r + 2)).trueLabeling x =
        swapLabels (sw r).1
          (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
            (2 * r + 1)).trueLabeling x := by
    intro r x
    have hodd := evolverSteps_two_tick_odd r
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, runExec_succ, tickStep_eq,
      show 2 * r + 1 + 1 = 2 * r + 2 by omega, hodd.2, hodd.1,
      applyEvolverSwaps_succ, applyEvolverSwaps_zero, evolverStep_trueLabeling,
      AdversarialEvolver.ofSeq_chooseEdge, algStep_trueLabeling]
  have htrue_even : ∀ (r : ℕ),
      (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
          (2 * r + 1)).trueLabeling =
        (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
          (2 * r)).trueLabeling := by
    intro r
    rw [runExec_succ, tickStep_eq, evolverSteps_two_tick_even r, applyEvolverSwaps_zero,
      algStep_trueLabeling]
  have htrue_start :
      (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
          (2 * (s / 2) + 1)).trueLabeling =
        (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
          s).trueLabeling := by
    rcases Nat.even_or_odd' s with ⟨q, rfl | rfl⟩
    · have hq : (2 * q) / 2 = q := by omega
      rw [hq, htrue_even]
    · have hq : (2 * q + 1) / 2 = q := by omega
      rw [hq]
  -- For each good edge `e`, exhibit a non-increasing swap index `i ∈ nonInc` with `chunk i = e`.
  have hexists (e : T.edgeSet)
      (he : e ∈ I.filter fun e ↦ 2 ≤ binLoads chunk e ∧
        ∀ e' ∈ incidentEdges T e, binLoads chunk e' = 0) :
      ∃ i ∈ nonInc, chunk i = e := by
    rcases Finset.mem_filter.mp he with ⟨heI, hge2, hnoinc⟩
    let hits : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ chunk i = e
    have hhits_card : 2 ≤ hits.card := by rwa [binLoads_eq_card] at hge2
    have hhits_ne : hits.Nonempty := Finset.card_pos.mp (by omega)
    let i₁ : Fin m := hits.min' hhits_ne
    have hi₁_mem : i₁ ∈ hits := Finset.min'_mem hits hhits_ne
    have hi₁_eq : chunk i₁ = e := (Finset.mem_filter.mp hi₁_mem).2
    have hrest_ne : (hits.erase i₁).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard1 : (hits.erase i₁).card = hits.card - 1 := Finset.card_erase_of_mem hi₁_mem
      rw [hemp, Finset.card_empty] at hcard1
      omega
    let i₂ : Fin m := (hits.erase i₁).min' hrest_ne
    have hi₂_erase : i₂ ∈ hits.erase i₁ := Finset.min'_mem _ hrest_ne
    have hi₂_ne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂_erase).1
    have hi₂_mem : i₂ ∈ hits := (Finset.mem_erase.mp hi₂_erase).2
    have hi₂_eq : chunk i₂ = e := (Finset.mem_filter.mp hi₂_mem).2
    have hi₁_lt_i₂ : i₁ < i₂ := lt_of_le_of_ne (Finset.min'_le hits i₂ hi₂_mem) hi₂_ne.symm
    have hno_before : ∀ j : Fin m, j < i₁ → chunk j ≠ e := fun j hj heq ↦
      not_lt_of_ge (Finset.min'_le hits j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) hj
    have hno_between : ∀ j : Fin m, i₁ < j → j < i₂ → chunk j ≠ e := fun j h1 h2 heq ↦ by
      have hj_er : j ∈ hits.erase i₁ :=
        Finset.mem_erase.mpr ⟨ne_of_gt h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
      exact not_lt_of_ge (Finset.min'_le (hits.erase i₁) j hj_er) h2
    -- Any swap `chunk j ≠ e` avoids both endpoints of `e`!
    have havoid_swap : ∀ j : Fin m, chunk j ≠ e → ∀ v ∈ e.1, v ∉ (chunk j).1 := by
      intro j hjne v hve hvj
      have hinc : chunk j ∈ incidentEdges T e :=
        (mem_incidentEdges_iff T e (chunk j)).mpr ⟨hjne, v, hve, hvj⟩
      have h0 := hnoinc (chunk j) hinc
      have hpos : 0 < binLoads chunk (chunk j) := by
        rw [binLoads_eq_card]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      omega
    -- Track `trueLabeling` for labels at endpoints of `e` up to `i₁` and between `i₁` and `i₂`.
    rcases he_eq : e with ⟨e_sym, he_edge⟩
    induction e_sym using Sym2.ind with
    | _ u v =>
      let st_s := runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀ s
      let lu : L := st_s.trueLabeling.symm u
      let lv : L := st_s.trueLabeling.symm v
      have hbefore : ∀ d ≤ i₁.val,
          (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
              (2 * (s / 2 + d) + 1)).trueLabeling lu = u ∧
          (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
              (2 * (s / 2 + d) + 1)).trueLabeling lv = v := by
        intro d
        induction d with
        | zero =>
          intro _
          simp only [add_zero, htrue_start]
          exact ⟨by simp [lu, st_s], by simp [lv, st_s]⟩
        | succ d ih =>
          intro hd
          obtain ⟨hu_d, hv_d⟩ := ih (by omega)
          let j : Fin m := ⟨d, by omega⟩
          have hj_ne : chunk j ≠ e := hno_before j (show j.val < i₁.val by dsimp only [j]; omega)
          have hu_not : u ∉ (chunk j).1 := havoid_swap j hj_ne u (by rw [he_eq]; simp)
          have hv_not : v ∉ (chunk j).1 := havoid_swap j hj_ne v (by rw [he_eq]; simp)
          rw [show 2 * (s / 2 + (d + 1)) + 1 = 2 * (s / 2 + d + 1) + 1 by omega, htrue_even,
            show 2 * (s / 2 + d + 1) = 2 * (s / 2 + d) + 2 by omega]
          constructor
          · rw [htrue_step, swapLabels_apply, hu_d]
            exact swapSym2_apply_of_not_mem hu_not
          · rw [htrue_step, swapLabels_apply, hv_d]
            exact swapSym2_apply_of_not_mem hv_not
      have hbetween : ∀ d, i₁.val + 1 ≤ d → d ≤ i₂.val →
          (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
              (2 * (s / 2 + d) + 1)).trueLabeling lu = v ∧
          (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
              (2 * (s / 2 + d) + 1)).trueLabeling lv = u := by
        intro d
        induction d with
        | zero => intro h; omega
        | succ d ih =>
          intro h1 h2
          by_cases hbase : d = i₁.val
          · subst hbase
            obtain ⟨hu_1, hv_1⟩ := hbefore i₁.val le_rfl
            rw [show 2 * (s / 2 + (i₁.val + 1)) + 1 = 2 * (s / 2 + i₁.val + 1) + 1 by omega,
              htrue_even, show 2 * (s / 2 + i₁.val + 1) = 2 * (s / 2 + i₁.val) + 2 by omega]
            have hsw_i1 : (sw (s / 2 + i₁.val)).1 = s(u, v) := by
              change (chunk i₁).1 = s(u, v)
              rw [hi₁_eq, he_eq]
            constructor
            · rw [htrue_step, hsw_i1, swapLabels_apply, hu_1, swapSym2_mk, Equiv.swap_apply_left]
            · rw [htrue_step, hsw_i1, swapLabels_apply, hv_1, swapSym2_mk, Equiv.swap_apply_right]
          · obtain ⟨hu_d, hv_d⟩ := ih (by omega) (by omega)
            let j : Fin m := ⟨d, by omega⟩
            have hj_ne : chunk j ≠ e :=
              hno_between j (show i₁.val < j.val by dsimp only [j]; omega)
                (show j.val < i₂.val by dsimp only [j]; omega)
            have hu_not : u ∉ (chunk j).1 := havoid_swap j hj_ne u (by rw [he_eq]; simp)
            have hv_not : v ∉ (chunk j).1 := havoid_swap j hj_ne v (by rw [he_eq]; simp)
            rw [show 2 * (s / 2 + (d + 1)) + 1 = 2 * (s / 2 + d + 1) + 1 by omega, htrue_even,
              show 2 * (s / 2 + d + 1) = 2 * (s / 2 + d) + 2 by omega]
            constructor
            · rw [htrue_step, swapLabels_apply, hu_d]
              exact swapSym2_apply_of_not_mem hv_not
            · rw [htrue_step, swapLabels_apply, hv_d]
              exact swapSym2_apply_of_not_mem hu_not
      obtain ⟨hu1, hv1⟩ := hbefore i₁.val le_rfl
      obtain ⟨hu2, hv2⟩ := hbetween i₂.val (by omega) le_rfl
      -- Both ticks `2 * (s / 2 + i₁) + 1` and `2 * (s / 2 + i₂) + 1` lie in `[s, s + 2 * m)`,
      -- so `hypLabeling` on `lu` and `lv` stays constant!
      have ht1_range : s ≤ 2 * (s / 2 + i₁.val) + 1 ∧ 2 * (s / 2 + i₁.val) + 1 + 1 ≤ s + 2 * m := by
        have := i₁.isLt; omega
      have ht2_range : s ≤ 2 * (s / 2 + i₂.val) + 1 ∧ 2 * (s / 2 + i₂.val) + 1 + 1 ≤ s + 2 * m := by
        have := i₂.isLt; omega
      have hlu_out := hI_avoid e heI u (by rw [he_eq]; simp)
      have hlv_out := hI_avoid e heI v (by rw [he_eq]; simp)
      have hH_const (t : ℕ) (ht1 : s ≤ t) (ht2 : t + 1 ≤ s + 2 * m) :
          (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
                t)).hypLabeling lu = st_s.hypLabeling lu ∧
          (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
                t)).hypLabeling lv = st_s.hypLabeling lv := by
        have hstep (l : L) (hl : l ∉ algWindowLabels hn enum (trackingPhase st_s) (2 * m)) :
            (algStep hT (trackingAlg T hn enum)
                (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
                  t)).hypLabeling l = st_s.hypLabeling l := by
          have h := hypLabeling_unchanged_outside_window hT (AdversarialEvolver.ofSeq sw) 2 st₀
            s (2 * m) hl (t + 1) (by omega) (by omega)
          rwa [runExec_succ, tickStep_eq, applyEvolverSwaps_hypLabeling] at h
        exact ⟨hstep lu hlu_out, hstep lv hlv_out⟩
      obtain ⟨hH1u, hH1v⟩ := hH_const (2 * (s / 2 + i₁.val) + 1) ht1_range.1 ht1_range.2
      obtain ⟨hH2u, hH2v⟩ := hH_const (2 * (s / 2 + i₂.val) + 1) ht2_range.1 ht2_range.2
      let st₁ := algStep hT (trackingAlg T hn enum)
        (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
          (2 * (s / 2 + i₁.val) + 1))
      let st₂ := algStep hT (trackingAlg T hn enum)
        (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) 2 st₀
          (2 * (s / 2 + i₂.val) + 1))
      have hnotboth : ¬(overallDist T st₁.trueLabeling st₁.hypLabeling <
            overallDist T (swapLabels s(u, v) st₁.trueLabeling) st₁.hypLabeling ∧
          overallDist T st₂.trueLabeling st₂.hypLabeling <
            overallDist T (swapLabels s(u, v) st₂.trueLabeling) st₂.hypLabeling) := by
        refine not_both_strictly_increasing_double_swap he_edge rfl ?_ ?_
        · constructor
          · apply st₂.trueLabeling.injective
            have h1 : st₁.trueLabeling.symm u = lu := st₁.trueLabeling.injective (by
              simp only [st₁, algStep_trueLabeling, Equiv.apply_symm_apply, hu1])
            rw [h1]
            simp only [st₂, algStep_trueLabeling, Equiv.apply_symm_apply, hu2]
          · apply st₂.trueLabeling.injective
            have h1 : st₁.trueLabeling.symm v = lv := st₁.trueLabeling.injective (by
              simp only [st₁, algStep_trueLabeling, Equiv.apply_symm_apply, hv1])
            rw [h1]
            simp only [st₂, algStep_trueLabeling, Equiv.apply_symm_apply, hv2]
        · have h1u : st₁.trueLabeling.symm u = lu := st₁.trueLabeling.injective (by
            simp only [st₁, algStep_trueLabeling, Equiv.apply_symm_apply, hu1])
          have h1v : st₁.trueLabeling.symm v = lv := st₁.trueLabeling.injective (by
            simp only [st₁, algStep_trueLabeling, Equiv.apply_symm_apply, hv1])
          rw [h1u, h1v]
          exact ⟨hH1u.trans hH2u.symm, hH1v.trans hH2v.symm⟩
      have he1_val : (sw (s / 2 + i₁.val)).1 = s(u, v) := by
        change (chunk i₁).1 = s(u, v); rw [hi₁_eq, he_eq]
      have he2_val : (sw (s / 2 + i₂.val)).1 = s(u, v) := by
        change (chunk i₂).1 = s(u, v); rw [hi₂_eq, he_eq]
      by_cases hinc1 : isIncreasingSwapAt2 hT sw st₀ (s / 2 + i₁.val) = false
      · exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc1⟩, by rw [← he_eq]; exact hi₁_eq⟩
      · refine ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [← he_eq]; exact hi₂_eq⟩
        by_contra hinc2
        have h1true : isIncreasingSwapAt2 hT sw st₀ (s / 2 + i₁.val) = true := by
          cases h : isIncreasingSwapAt2 hT sw st₀ (s / 2 + i₁.val)
          · exact absurd h hinc1
          · rfl
        have h2true : isIncreasingSwapAt2 hT sw st₀ (s / 2 + i₂.val) = true := by
          cases h : isIncreasingSwapAt2 hT sw st₀ (s / 2 + i₂.val)
          · exact absurd h hinc2
          · rfl
        have hlt1 : overallDist T st₁.trueLabeling st₁.hypLabeling <
            overallDist T (swapLabels s(u, v) st₁.trueLabeling) st₁.hypLabeling := by
          have := of_decide_eq_true h1true
          simpa [st₁, evolverStep_trueLabeling, evolverStep_hypLabeling,
            AdversarialEvolver.ofSeq_chooseEdge, he1_val] using this
        have hlt2 : overallDist T st₂.trueLabeling st₂.hypLabeling <
            overallDist T (swapLabels s(u, v) st₂.trueLabeling) st₂.hypLabeling := by
          have := of_decide_eq_true h2true
          simpa [st₂, evolverStep_trueLabeling, evolverStep_hypLabeling,
            AdversarialEvolver.ofSeq_chooseEdge, he2_val] using this
        exact hnotboth ⟨hlt1, hlt2⟩
  -- Inject good edges into `nonInc` via `Classical.choose`.
  let good : Finset T.edgeSet := I.filter fun e ↦ 2 ≤ binLoads chunk e ∧
    ∀ e' ∈ incidentEdges T e, binLoads chunk e' = 0
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hgood0 : good = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ ⟨hge2, _⟩
      have h0 : binLoads chunk e = 0 := by simp [binLoads_eq_card]
      omega
    change good.card ≤ nonInc.card
    rw [hgood0]
    simp
  · refine Finset.card_le_card_of_injOn
      (fun e ↦ if h : e ∈ good then (hexists e h).choose else ⟨0, hmpos⟩) ?_ ?_
    · intro e he
      simp only [Finset.mem_coe] at he ⊢
      change e ∈ good at he
      simp only [he, ↓reduceDIte]
      exact (hexists e he).choose_spec.1
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe] at he₁ he₂
      change e₁ ∈ good at he₁
      change e₂ ∈ good at he₂
      simp only [he₁, he₂, ↓reduceDIte] at heq
      have h1 := (hexists e₁ he₁).choose_spec.2
      have h2 := (hexists e₂ he₂).choose_spec.2
      rw [← h1, heq, h2]

/-- Single-chunk exponential tail bound via `lem:poisson` and `lem:ch`:
given a packing `I : Finset T.edgeSet` with pairwise disjoint closed edge neighborhoods in a
tree of max degree `≤ k`, and `m ≥ 1` uniform random edge draws `chunk : Fin m → T.edgeSet`,
letting `r = m / |E|` and `p₀ = (1 - exp (-r) - r * exp (-r)) * exp (-2 * k * r)`,
the probability that at most `(p₀ * |I|) / 2` edges in `I` are isolated double-swapped is at most
`exp (-(p₀ * |I|) / 8) * exp 1 * √m`. -/
theorem chunk_good_edges_tail {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] [Fintype T.edgeSet]
    [Nonempty T.edgeSet] {k : ℕ} (hdeg : ∀ v : V, T.degree v ≤ k)
    (I : Finset T.edgeSet)
    (hdisj : ∀ e₁ ∈ I, ∀ e₂ ∈ I, e₁ ≠ e₂ → Disjoint (closedEdgeNhd T e₁) (closedEdgeNhd T e₂))
    {m : ℕ} (hm : 1 ≤ m) :
    let r : ℝ := (m : ℝ) / Fintype.card T.edgeSet
    let p₀ : ℝ := (1 - Real.exp (-r) - r * Real.exp (-r)) * Real.exp (-(2 * k : ℝ) * r)
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → T.edgeSet)).toOuterMeasure
        {chunk | ((I.filter fun e ↦ 2 ≤ binLoads chunk e ∧
            ∀ e' ∈ incidentEdges T e, binLoads chunk e' = 0).card : ℝ) ≤
          (p₀ * (I.card : ℝ)) / 2}).toReal ≤
      Real.exp (-(p₀ * (I.card : ℝ)) / 8) * Real.exp 1 * Real.sqrt m := by
  classical
  intro r p₀
  let rNN : ℝ≥0 := (m : ℝ≥0) / (Fintype.card T.edgeSet : ℝ≥0)
  have hr_eq : (rNN : ℝ) = r := by simp [rNN, r]
  let E : Set (T.edgeSet → ℕ) :=
    {ω | ((I.filter fun e ↦ 2 ≤ ω e ∧ ∀ e' ∈ incidentEdges T e, ω e' = 0).card : ℝ) ≤
      (p₀ * (I.card : ℝ)) / 2}
  have hpois := poisson_approximation (ι := T.edgeSet) hm E
  -- Express `E` as a sum of independent indicator variables over `a : I` under `poissonProd`.
  let X : I → (T.edgeSet → ℕ) → ℝ := fun a ω ↦
    if 2 ≤ ω a.1 ∧ ∀ e' ∈ incidentEdges T a.1, ω e' = 0 then 1 else 0
  have hX_meas (a : I) : Measurable (X a) := measurable_of_countable (X a)
  have hX_indep : iIndepFun X (poissonProd T.edgeSet rNN) := by
    refine poissonProd_iIndepFun_disjoint_blocks rNN (fun a : I ↦ closedEdgeNhd T a.1) ?_ X ?_
    · intro a b hab
      exact hdisj a.1 a.2 b.1 b.2 (fun heq ↦ hab (Subtype.ext heq))
    · intro a x y hxy
      have hself : x a.1 = y a.1 := hxy a.1 (mem_closedEdgeNhd_self T a.1)
      have hinc : ∀ e' ∈ incidentEdges T a.1, x e' = y e' := fun e' he' ↦
        hxy e' ((mem_closedEdgeNhd_iff T a.1 e').mpr ((mem_incidentEdges_iff T a.1 e').mp he').2)
      simp only [X, hself]
      congr 1
      exact propext (and_congr Iff.rfl (forall₂_congr fun e' he' ↦ by rw [hinc e' he']))
  have hX_01 (a : I) (ω : T.edgeSet → ℕ) : X a ω ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [X]; split_ifs <;> norm_num
  have hX_sum (ω : T.edgeSet → ℕ) :
      ∑ a : I, X a ω =
        ((I.filter fun e ↦ 2 ≤ ω e ∧ ∀ e' ∈ incidentEdges T e, ω e' = 0).card : ℝ) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach I
      (fun e ↦ if 2 ≤ ω e ∧ ∀ e' ∈ incidentEdges T e, ω e' = 0 then (1 : ℝ) else 0)]
    simp
  have hX_mean (a : I) : p₀ ≤ ∫ ω, X a ω ∂(poissonProd T.edgeSet rNN) := by
    have hset : X a = Set.indicator {ω : T.edgeSet → ℕ |
        2 ≤ ω a.1 ∧ ∀ e' ∈ incidentEdges T a.1, ω e' = 0} (1 : (T.edgeSet → ℕ) → ℝ) := by
      funext ω
      simp [X, Set.indicator]
    rw [hset, integral_indicator_one (Set.to_countable _).measurableSet,
      poissonProd_real_ge_two_and_zero rNN a.1 (incidentEdges T a.1) (not_mem_incidentEdges T a.1),
      hr_eq]
    have h1 : 0 ≤ 1 - Real.exp (-r) - r * Real.exp (-r) := by
      have hr0 : 0 ≤ r := by positivity
      have hexp := Real.add_one_le_exp r
      have hmul : (1 + r) * Real.exp (-r) ≤ Real.exp r * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have hdeg_le : ((incidentEdges T a.1).card : ℝ) ≤ (2 * k : ℝ) := by
      exact_mod_cast card_incidentEdges_le hdeg a.1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h1
    have hr0 : 0 ≤ r := by positivity
    nlinarith
  have hmean_ge : p₀ * (I.card : ℝ) ≤ ∑ a : I, ∫ ω, X a ω ∂(poissonProd T.edgeSet rNN) := by
    calc
      p₀ * (I.card : ℝ) = ∑ _ : I, p₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a : I, ∫ ω, X a ω ∂(poissonProd T.edgeSet rNN) :=
        Finset.sum_le_sum fun a _ ↦ hX_mean a
  have hch := chernoff_lower_half_of_le hX_meas hX_indep hX_01 hmean_ge
  have hE_eq : E = {ω | ∑ a : I, X a ω ≤ (p₀ * (I.card : ℝ)) / 2} := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, hX_sum]
  rw [← hE_eq] at hch
  have hce_nn : 0 ≤ Real.exp 1 * Real.sqrt m := by positivity
  calc
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → T.edgeSet)).toOuterMeasure
        {chunk | binLoads chunk ∈ E}).toReal
        ≤ (poissonProd T.edgeSet rNN).real E * Real.exp 1 * Real.sqrt m := hpois
    _ ≤ Real.exp (-(p₀ * (I.card : ℝ)) / 8) * Real.exp 1 * Real.sqrt m := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hch hce_nn

end DoubleSwapChunk

end Papers.arxiv_2203_16264

end
