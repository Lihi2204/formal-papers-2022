module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Tree-Bipartite Decompositions and Sparse MAX CUT

This module defines the graph-theoretic notions from Sections 2 and 3 of Eiichiro Sato,
*Improved Combinatorial Approximation Algorithms for MAX CUT in Sparse Graphs*
(`arXiv:2202.13727`), together with adjacency-list representations and unit-cost RAM-array
`Cslib.Algorithms.Lean.TimeM` primitives used by the executable combinatorial algorithms.

## Main definitions

* `edgesBetween`, `cutSize`, `cutSizeBool`, `maxCut`: edge sets between vertex subsets, cut size
  `|E_G(A, B)|`, and maximum cut size `mc(G)` (Section 2).
* `HasCycle`, `HasOddCycle`, `HasEvenCycle`, `oddCycleCount`: simple cycles, odd/even cycles, and
  the number of distinct odd cycles (as edge sets).
* `IsCBGraph`: cyclic bipartite graphs (Section 3, Definition 2).
* `IsVertexDecomp`, `suffixVerts`, `strictSuffixVerts`, `IsIOCTree`, `IsTreeBipartiteDecomp`:
  vertex-disjoint induced decompositions, trees inducing an odd cycle (Section 3, Definition 1),
  and tree-bipartite decompositions (Section 3, Definition 3).
* `AdjList`: duplicate-free adjacency-list representation of a `SimpleGraph (Fin n)`.
* `vget`, `vset`, `vinit`, `listFoldM`, `finFoldM`: unit-cost `TimeM ℕ` array and list primitives.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

section GraphNotations

variable {V : Type*}

/-- A graph contains a cycle if some vertex admits a closed walk that is a simple cycle. -/
def HasCycle (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle

/-- Characterization of `HasCycle`. -/
theorem hasCycle_iff {G : SimpleGraph V} :
    HasCycle G ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle :=
  Iff.rfl

/-- A graph contains an odd cycle if some vertex admits a simple cycle of odd length. -/
def HasOddCycle (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Odd p.length

/-- Characterization of `HasOddCycle`. -/
theorem hasOddCycle_iff {G : SimpleGraph V} :
    HasOddCycle G ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Odd p.length :=
  Iff.rfl

/-- A graph contains an even cycle if some vertex admits a simple cycle of even length. -/
def HasEvenCycle (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Even p.length

/-- Characterization of `HasEvenCycle`. -/
theorem hasEvenCycle_iff {G : SimpleGraph V} :
    HasEvenCycle G ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Even p.length :=
  Iff.rfl

/-- The set of undirected edge sets of odd simple cycles in `G`. -/
def oddCycleEdgeSets [DecidableEq V] (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Odd p.length ∧ E = p.edges.toFinset}

/-- Membership characterization for `oddCycleEdgeSets`. -/
theorem mem_oddCycleEdgeSets [DecidableEq V] {G : SimpleGraph V} {E : Finset (Sym2 V)} :
    E ∈ oddCycleEdgeSets G ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ Odd p.length ∧ E = p.edges.toFinset :=
  Iff.rfl

/-- The number of distinct odd cycles in `G`, counted by their undirected edge sets. -/
noncomputable def oddCycleCount [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  (oddCycleEdgeSets G).ncard

/-- `oddCycleCount G` is the `Set.ncard` of `oddCycleEdgeSets G`. -/
theorem oddCycleCount_eq_ncard [DecidableEq V] (G : SimpleGraph V) :
    oddCycleCount G = (oddCycleEdgeSets G).ncard := by
  rfl

/-- A cyclic bipartite graph (CB graph) is a connected bipartite graph containing at least one
cycle (Section 3, Definition 2 of `arXiv:2202.13727`). -/
def IsCBGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.IsBipartite ∧ HasCycle G

/-- Characterization of `IsCBGraph`. -/
theorem isCBGraph_iff {G : SimpleGraph V} :
    IsCBGraph G ↔ G.Connected ∧ G.IsBipartite ∧ HasCycle G :=
  Iff.rfl

/-- `G` contains a cycle if and only if `G` is not acyclic. -/
theorem hasCycle_iff_not_isAcyclic {G : SimpleGraph V} :
    HasCycle G ↔ ¬ G.IsAcyclic := by
  simp only [HasCycle, SimpleGraph.IsAcyclic, not_forall, not_not]

private theorem walk_getElem_edges {G : SimpleGraph V} :
    ∀ {x y : V} (r : G.Walk x y) (k : ℕ) (hk : k < r.edges.length),
      r.edges[k]'hk = s(r.getVert k, r.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h r', 0, _ => by simp
  | _, _, .cons h r', k + 1, hk => by
    have hk' : k < r'.edges.length := by simpa using hk
    simpa using walk_getElem_edges r' k hk'

private theorem walk_split_at {G : SimpleGraph V} :
    ∀ {x y : V} (r : G.Walk x y) (k : ℕ), k ≤ r.length →
      ∃ (r₁ : G.Walk x (r.getVert k)) (r₂ : G.Walk (r.getVert k) y),
        r = r₁.append r₂ ∧ r₁.length = k
  | _, _, .nil, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨.nil, .nil, rfl, rfl⟩
  | _, _, .cons hxz r', 0, _ => ⟨.nil, .cons hxz r', rfl, rfl⟩
  | _, _, .cons hxz r', k' + 1, hk => by
    have hk' : k' ≤ r'.length := by simp at hk; omega
    obtain ⟨r₁, r₂, hr', hlen1⟩ := walk_split_at r' k' hk'
    exact ⟨.cons hxz r₁, r₂, by simp [hr'], by simp [hlen1]⟩

/-- Any non-bipartite graph contains an odd simple cycle. -/
theorem hasOddCycle_of_not_isBipartite {G : SimpleGraph V} (h : ¬ G.IsBipartite) :
    HasOddCycle G := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at h
  push Not at h
  obtain ⟨u, p, hodd⟩ := h
  classical
  have hex : ∃ n : ℕ, ∃ (v : V) (q : G.Walk v v), Odd q.length ∧ q.length = n :=
    ⟨p.length, u, p, hodd, rfl⟩
  let n := Nat.find hex
  obtain ⟨v, q, hq_odd, hq_len⟩ := Nat.find_spec hex
  have hmin : ∀ (w : V) (r : G.Walk w w), Odd r.length → n ≤ r.length := fun w r hr =>
    Nat.find_min' hex ⟨w, r, hr, rfl⟩
  refine ⟨v, q, ?_, hq_odd⟩
  have hne : q ≠ .nil := by
    intro hnil
    subst hnil
    exact Nat.not_odd_zero hq_odd
  have htail_nodup : q.support.tail.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    simp only [Function.Injective, not_forall] at hdup
    obtain ⟨i, j, hij, hne_ij⟩ := hdup
    have hpair : ∃ a b : ℕ, a < b ∧ 1 ≤ a ∧ b ≤ q.length ∧ q.getVert a = q.getVert b := by
      have htl : q.support.tail.length = q.support.length - 1 := List.length_tail
      have hi_lt : i.val + 1 < q.support.length := by have := i.isLt; omega
      have hj_lt : j.val + 1 < q.support.length := by have := j.isLt; omega
      have hget_eq : q.getVert (i.val + 1) = q.getVert (j.val + 1) := by
        have h1 : q.support.tail[i.val] = q.support[i.val + 1] := by simp
        have h2 : q.support.tail[j.val] = q.support[j.val + 1] := by simp
        have heq : q.support[i.val + 1] = q.support[j.val + 1] := by
          rw [← h1, ← h2]; exact hij
        have hls : q.support.length = q.length + 1 := q.length_support
        rw [SimpleGraph.Walk.getVert_eq_support_getElem q (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
        exact heq
      have hls : q.support.length = q.length + 1 := q.length_support
      rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hgt
      · exact ⟨i.val + 1, j.val + 1, by omega, by omega, by omega, hget_eq⟩
      · exact ⟨j.val + 1, i.val + 1, by omega, by omega, by omega, hget_eq.symm⟩
    obtain ⟨a, b, hab, ha1, hbq, hget_eq⟩ := hpair
    obtain ⟨r₁, r₂₃, hq1, hr1_len⟩ := walk_split_at q a (by omega)
    have hq_len1 : q.length = r₁.length + r₂₃.length :=
      (congrArg SimpleGraph.Walk.length hq1).trans (SimpleGraph.Walk.length_append _ _)
    obtain ⟨r₂, r₃, hr23, hr2_len⟩ := walk_split_at r₂₃ (b - a) (by omega)
    have hget_r23 : r₂₃.getVert (b - a) = q.getVert b := by
      have h := SimpleGraph.Walk.getVert_append r₁ r₂₃ b
      have hq_b : (r₁.append r₂₃).getVert b = q.getVert b :=
        congrArg (fun w => w.getVert b) hq1.symm
      rw [hq_b, ite_eq_right (by omega), hr1_len] at h
      exact h.symm
    have heq_w : r₂₃.getVert (b - a) = q.getVert a := hget_r23.trans hget_eq.symm
    let r₂' : G.Walk (q.getVert a) (q.getVert a) := r₂.copy rfl heq_w
    let r₃' : G.Walk (q.getVert a) v := r₃.copy heq_w rfl
    have hr_sum : q.length = r₁.length + r₂'.length + r₃'.length := by
      have hr23_len : r₂₃.length = r₂.length + r₃.length :=
        (congrArg SimpleGraph.Walk.length hr23).trans (SimpleGraph.Walk.length_append _ _)
      simp [r₂', r₃']
      omega
    have hr2'_pos : 0 < r₂'.length := by simp [r₂', hr2_len]; omega
    have hr1_pos : 0 < r₁.length := by omega
    rcases Nat.even_or_odd r₂'.length with heven2 | hodd2
    · have hodd13 : Odd (r₁.append r₃').length := by
        rw [SimpleGraph.Walk.length_append]
        obtain ⟨k, hk⟩ := hq_odd
        obtain ⟨m, hm⟩ := heven2
        exact ⟨k - m, by omega⟩
      have hge := hmin v (r₁.append r₃') hodd13
      rw [SimpleGraph.Walk.length_append] at hge
      omega
    · have hge := hmin (q.getVert a) r₂' hodd2
      omega
  have hge3 : 3 ≤ q.length := by
    have h0 : q.length ≠ 0 := fun h => Nat.not_odd_zero (h ▸ hq_odd)
    have h1 : q.length ≠ 1 := by
      intro h1
      cases q with
      | nil => simp at h1
      | @cons _ w _ hadj rest =>
        cases rest with
        | nil => exact G.loopless.irrefl _ hadj
        | cons _ _ => simp at h1
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have htrail : q.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have hi : i.val < q.length := by simpa [q.length_edges] using i.isLt
    have hj : j.val < q.length := by simpa [q.length_edges] using j.isLt
    rw [walk_getElem_edges q i.val i.isLt, walk_getElem_edges q j.val j.isLt, Sym2.eq_iff] at hij
    have huniq : ∀ k l, 1 ≤ k → k ≤ q.length → 1 ≤ l → l ≤ q.length →
        q.getVert k = q.getVert l → k = l := by
      intro k l hk1 hk2 hl1 hl2 hkl
      have hk_lt : k - 1 < q.support.tail.length := by
        rw [List.length_tail, q.length_support]; omega
      have hl_lt : l - 1 < q.support.tail.length := by
        rw [List.length_tail, q.length_support]; omega
      have h1 : q.support.tail[k - 1] = q.getVert k := by
        rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
        congr 1; omega
      have h2 : q.support.tail[l - 1] = q.getVert l := by
        rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
        congr 1; omega
      have := (List.nodup_iff_injective_getElem.mp htail_nodup)
        (a₁ := ⟨k - 1, hk_lt⟩) (a₂ := ⟨l - 1, hl_lt⟩) (by dsimp only; rw [h1, h2, hkl])
      have hsub : k - 1 = l - 1 := congrArg Fin.val this
      omega
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := huniq (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega) (by omega) h2
      exact Fin.ext (by omega)
    · by_cases hi0 : i.val = 0
      · have hv_end : q.getVert 0 = q.getVert q.length := by simp
        rw [hi0, hv_end] at h1
        have hj_eq := huniq q.length (j.val + 1) (by omega) le_rfl (by omega) (by omega) h1
        have hi1 := huniq (i.val + 1) j.val (by omega) (by omega) (by omega) (by omega) h2
        omega
      · by_cases hj0 : j.val = 0
        · have hv_end : q.getVert 0 = q.getVert q.length := by simp
          rw [hj0, hv_end] at h2
          have hi_eq := huniq (i.val + 1) q.length (by omega) (by omega) (by omega) le_rfl h2
          have hj1 := huniq i.val (j.val + 1) (by omega) (by omega) (by omega) (by omega) h1
          omega
        · have h1' := huniq i.val (j.val + 1) (by omega) (by omega) (by omega) (by omega) h1
          have h2' := huniq (i.val + 1) j.val (by omega) (by omega) (by omega) (by omega) h2
          omega
  exact ⟨⟨htrail, hne⟩, htail_nodup⟩

/-- A graph contains an odd simple cycle if and only if it is not bipartite. -/
theorem hasOddCycle_iff_not_isBipartite {G : SimpleGraph V} :
    HasOddCycle G ↔ ¬ G.IsBipartite := by
  constructor
  · rintro ⟨u, p, _, hodd⟩ hbip
    have heven := (SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip) u p
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  · exact hasOddCycle_of_not_isBipartite

end GraphNotations

section CutSideSection

variable {V : Type*} [Fintype V]

/-- The `true`-side vertex set of a Boolean vertex partition `c : V → Bool`. -/
def cutSide (c : V → Bool) : Finset V :=
  Finset.univ.filter fun v => c v = true

/-- Membership characterization for `cutSide`. -/
theorem mem_cutSide {c : V → Bool} {v : V} : v ∈ cutSide c ↔ c v = true := by
  simp [cutSide]

end CutSideSection

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of edges of `G` with one endpoint in `V₁` and the other in `V₂`,
denoted `E_G(V₁, V₂)` in Section 2 of `arXiv:2202.13727`. -/
def edgesBetween (G : SimpleGraph V) [DecidableRel G.Adj] (V₁ V₂ : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v)

/-- Membership characterization for `edgesBetween`. -/
theorem mem_edgesBetween {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    {e : Sym2 V} :
    e ∈ edgesBetween G V₁ V₂ ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v) := by
  simp [edgesBetween]

/-- `edgesBetween` is symmetric in its two vertex sets. -/
theorem edgesBetween_comm (G : SimpleGraph V) [DecidableRel G.Adj] (V₁ V₂ : Finset V) :
    edgesBetween G V₁ V₂ = edgesBetween G V₂ V₁ := by
  ext e
  simp only [mem_edgesBetween, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨v, hv, u, hu, rfl⟩
    exact ⟨u, hu, v, hv, Sym2.eq_swap⟩

/-- Every edge between `V₁` and `V₂` lies in `G.edgeFinset`. -/
theorem edgesBetween_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) :
    edgesBetween G V₁ V₂ ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- For disjoint `V₁` and `V₂`, `|E_G(V₁, V₂)|` equals `(G.interedges V₁ V₂).card`. -/
theorem card_edgesBetween_eq_interedges {G : SimpleGraph V} [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) :
    (edgesBetween G V₁ V₂).card = (G.interedges V₁ V₂).card := by
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rw [SimpleGraph.mem_interedges_iff] at hp
    rw [mem_edgesBetween]
    exact ⟨SimpleGraph.mem_edgeFinset.mpr hp.2.2, u, hp.1, v, hp.2.1, rfl⟩
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    rw [SimpleGraph.mem_interedges_iff] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp₁.1 (Finset.disjoint_right.mp hdisj hp₂.2.1)
  · intro e he
    rw [mem_edgesBetween] at he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := he
    refine ⟨(u, v), ?_, rfl⟩
    rw [SimpleGraph.mem_interedges_iff]
    exact ⟨hu, hv, SimpleGraph.mem_edgeFinset.mp heG⟩

/-- The size `|E_G(A, V \ A)|` of the cut `(A, Aᶜ)` in `G` (Section 2 of `arXiv:2202.13727`). -/
def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  (edgesBetween G A Aᶜ).card

/-- `cutSize G A` agrees with `(G.interedges A Aᶜ).card`. -/
theorem cutSize_eq_card_interedges (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutSize G A = (G.interedges A Aᶜ).card :=
  card_edgesBetween_eq_interedges disjoint_compl_right

/-- Complementing a cut preserves its size. -/
theorem cutSize_compl (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutSize G Aᶜ = cutSize G A := by
  simp only [cutSize, compl_compl, edgesBetween_comm]

/-- For any partition `(A, B)` of `V`, `cutSize G A = |E_G(A, B)|`. -/
theorem cutSize_eq_card_edgesBetween {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) :
    cutSize G A = (edgesBetween G A B).card := by
  have hB : B = Aᶜ := by
    ext x
    simp only [Finset.mem_compl]
    constructor
    · intro hxB hxA
      exact Finset.disjoint_left.mp hdisj hxA hxB
    · intro hxA
      have hx : x ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ x
      exact (Finset.mem_union.mp hx).resolve_left hxA
  rw [hB, cutSize]

/-- The size of any cut is at most the number of edges of `G`. -/
theorem cutSize_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutSize G A ≤ G.edgeFinset.card :=
  Finset.card_le_card (edgesBetween_subset_edgeFinset G A Aᶜ)

/-- The size of the cut induced by a Boolean 2-coloring `c : V → Bool`. -/
def cutSizeBool (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : ℕ :=
  cutSize G (cutSide c)

/-- Negating a Boolean vertex assignment preserves its cut size. -/
theorem cutSizeBool_not (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    cutSizeBool G (fun v => !c v) = cutSizeBool G c := by
  have h : cutSide (fun v => !c v) = (cutSide c)ᶜ := by
    ext v
    simp [cutSide]
  rw [cutSizeBool, h, cutSize_compl, cutSizeBool]

/-- An undirected edge `s(u, v)` crosses the cut of `c` iff `G.Adj u v` and `c u ≠ c v`. -/
theorem mem_edgesBetween_cutSide_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {u v : V} :
    s(u, v) ∈ edgesBetween G (cutSide c) (cutSide c)ᶜ ↔ G.Adj u v ∧ c u ≠ c v := by
  rw [mem_edgesBetween, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨hadj, x, hx, y, hy, heq⟩
    simp only [Finset.mem_compl, mem_cutSide] at hx hy
    rw [Sym2.eq_iff] at heq
    refine ⟨hadj, ?_⟩
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h; exact hy (h ▸ hx)
    · intro h; exact hy (h.symm ▸ hx)
  · rintro ⟨hadj, hne⟩
    refine ⟨hadj, ?_⟩
    cases hcu : c u
    · cases hcv : c v
      · exact absurd (hcu.trans hcv.symm) hne
      · exact ⟨v, mem_cutSide.mpr hcv, u, by simp [cutSide, hcu], Sym2.eq_swap⟩
    · cases hcv : c v
      · exact ⟨u, mem_cutSide.mpr hcu, v, by simp [cutSide, hcv], rfl⟩
      · exact absurd (hcu.trans hcv.symm) hne

/-- `cutSizeBool G c` counts edges of `G` whose endpoints receive distinct Boolean sides. -/
theorem cutSizeBool_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    cutSizeBool G c =
      (G.edgeFinset.filter fun e => e.lift ⟨fun u v => decide (c u ≠ c v), by
        intro u v; simp [ne_comm]⟩).card := by
  rw [cutSizeBool, cutSize]
  congr 1
  ext e
  refine Sym2.ind (fun u v => ?_) e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq]
  exact mem_edgesBetween_cutSide_iff

/-- The maximum cut size `mc(G)` of a finite simple graph `G` (Section 2 of `arXiv:2202.13727`). -/
def maxCut (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (cutSize G)

/-- Every cut has size at most `maxCut G`. -/
theorem cutSize_le_maxCut (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutSize G A ≤ maxCut G :=
  Finset.le_sup (f := cutSize G) (Finset.mem_univ A)

/-- Every Boolean vertex assignment yields a cut of size at most `maxCut G`. -/
theorem cutSizeBool_le_maxCut (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    cutSizeBool G c ≤ maxCut G :=
  cutSize_le_maxCut G (cutSide c)

/-- There exists a vertex subset achieving `maxCut G`. -/
theorem exists_cutSize_eq_maxCut (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A : Finset V, cutSize G A = maxCut G := by
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (cutSize G)
  exact ⟨A, hA.symm⟩

/-- There exists a Boolean vertex assignment achieving `maxCut G`. -/
theorem exists_cutSizeBool_eq_maxCut (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → Bool, cutSizeBool G c = maxCut G := by
  obtain ⟨A, hA⟩ := exists_cutSize_eq_maxCut G
  refine ⟨fun v => decide (v ∈ A), ?_⟩
  have hside : cutSide (fun v => decide (v ∈ A)) = A := by
    ext v; simp [cutSide]
  rw [cutSizeBool, hside, hA]

/-- `maxCut G` is at most the number of edges of `G`. -/
theorem maxCut_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCut G ≤ G.edgeFinset.card :=
  Finset.sup_le fun A _ => cutSize_le_card_edgeFinset G A

/-- A Boolean coloring `c` cuts all edges of `G` iff `c` is a proper 2-coloring of `G`. -/
theorem cutSizeBool_eq_card_edgeFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} :
    cutSizeBool G c = G.edgeFinset.card ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [cutSizeBool_eq_card_filter, Finset.card_filter_eq_iff]
  constructor
  · intro h u v hadj
    have := h s(u, v) (SimpleGraph.mem_edgeFinset.mpr hadj)
    simpa using this
  · intro h e he
    refine Sym2.ind (fun u v he' => ?_) e he
    simpa using h (SimpleGraph.mem_edgeFinset.mp he')

/-- `maxCut G = |E(G)|` if and only if `G` is bipartite. -/
theorem maxCut_eq_card_edgeFinset_iff_isBipartite (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCut G = G.edgeFinset.card ↔ G.IsBipartite := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_cutSizeBool_eq_maxCut G
    rw [h] at hc
    have hprop := cutSizeBool_eq_card_edgeFinset_iff.mp hc
    refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then 0 else 1) ?_⟩
    intro u v hadj
    have hne := hprop hadj
    cases hcu : c u <;> cases hcv : c v <;> simp_all
  · rintro ⟨col⟩
    refine le_antisymm (maxCut_le_card_edgeFinset G) ?_
    let c : V → Bool := fun v => decide (col v = 0)
    have hprop : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
      intro u v hadj
      have hne : col u ≠ col v := col.valid hadj
      have hu2 : (col u).val < 2 := (col u).isLt
      have hv2 : (col v).val < 2 := (col v).isLt
      have hne_val : (col u).val ≠ (col v).val := fun h => hne (Fin.ext h)
      simp only [c, ne_eq, decide_eq_decide]
      intro hiff
      have h0 : col u = 0 ↔ (col u).val = 0 := Fin.ext_iff
      have h1 : col v = 0 ↔ (col v).val = 0 := Fin.ext_iff
      rw [h0, h1] at hiff
      omega
    calc G.edgeFinset.card = cutSizeBool G c := (cutSizeBool_eq_card_edgeFinset_iff.mpr hprop).symm
      _ ≤ maxCut G := cutSizeBool_le_maxCut G c

end FiniteGraph

section DecompositionDefs

variable {V : Type*}

/-- A vertex-disjoint decomposition of a graph `G` into nonempty induced subgraphs
`G[H[0]], …, G[H[t-1]]` partitioning `V`. -/
structure IsVertexDecomp (G : SimpleGraph V) (H : List (Finset V)) : Prop where
  /-- Every component has a nonempty vertex set. -/
  nonempty_parts : ∀ s ∈ H, s.Nonempty
  /-- Distinct components have disjoint vertex sets. -/
  pairwise_disjoint : H.Pairwise Disjoint
  /-- Every vertex of `G` belongs to some component. -/
  cover : ∀ v : V, ∃ s ∈ H, v ∈ s

/-- Distinct indices in a vertex decomposition have disjoint vertex sets. -/
theorem IsVertexDecomp.disjoint_getElem {G : SimpleGraph V} {H : List (Finset V)}
    (hH : IsVertexDecomp G H) {i j : ℕ} (hi : i < H.length) (hj : j < H.length) (hij : i ≠ j) :
    Disjoint H[i] H[j] := by
  have hp := List.pairwise_iff_getElem.mp hH.pairwise_disjoint
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hp i j hi hj hlt
  · exact (hp j i hj hi hgt).symm

section DecidableDecomp

variable [DecidableEq V]

/-- The union of vertex sets `V(H_i) ∪ ⋯ ∪ V(H_{t-1})`, corresponding to `V(G[H_{≥ i}])`
in Section 2 of `arXiv:2202.13727` (0-indexed). -/
def suffixVerts (H : List (Finset V)) (i : ℕ) : Finset V :=
  (H.drop i).foldr (· ∪ ·) ∅

/-- The union of vertex sets `V(H_{i+1}) ∪ ⋯ ∪ V(H_{t-1})`, corresponding to `V(G[H_{> i}])`
in Section 2 of `arXiv:2202.13727` (0-indexed). -/
def strictSuffixVerts (H : List (Finset V)) (i : ℕ) : Finset V :=
  suffixVerts H (i + 1)

/-- `strictSuffixVerts H i` equals `suffixVerts H (i + 1)`. -/
theorem strictSuffixVerts_eq (H : List (Finset V)) (i : ℕ) :
    strictSuffixVerts H i = suffixVerts H (i + 1) := by
  rfl

/-- Membership characterization for `suffixVerts`. -/
theorem mem_suffixVerts {H : List (Finset V)} {i : ℕ} {v : V} :
    v ∈ suffixVerts H i ↔ ∃ j, i ≤ j ∧ ∃ hj : j < H.length, v ∈ H[j] := by
  have hfold : ∀ (L : List (Finset V)), v ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, v ∈ s := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [suffixVerts, hfold]
  constructor
  · rintro ⟨s, hs, hvs⟩
    rw [List.mem_iff_getElem] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    rw [List.length_drop] at hk
    refine ⟨i + k, Nat.le_add_right i k, by omega, ?_⟩
    simpa [List.getElem_drop] using hvs
  · rintro ⟨j, hij, hj, hv⟩
    refine ⟨H[j], ?_, hv⟩
    rw [List.mem_iff_getElem]
    refine ⟨j - i, by rw [List.length_drop]; omega, ?_⟩
    simp [List.getElem_drop, Nat.add_sub_of_le hij]

/-- Membership characterization for `strictSuffixVerts`. -/
theorem mem_strictSuffixVerts {H : List (Finset V)} {i : ℕ} {v : V} :
    v ∈ strictSuffixVerts H i ↔ ∃ j, i < j ∧ ∃ hj : j < H.length, v ∈ H[j] := by
  rw [strictSuffixVerts, mem_suffixVerts]
  constructor
  · rintro ⟨j, hij, hj, hv⟩; exact ⟨j, Nat.lt_of_succ_le hij, hj, hv⟩
  · rintro ⟨j, hij, hj, hv⟩; exact ⟨j, Nat.succ_le_of_lt hij, hj, hv⟩

/-- Decomposition of `suffixVerts H i` into `H[i]` and `strictSuffixVerts H i`. -/
theorem suffixVerts_eq_union {H : List (Finset V)} {i : ℕ} (hi : i < H.length) :
    suffixVerts H i = H[i] ∪ strictSuffixVerts H i := by
  ext v
  simp only [Finset.mem_union, mem_suffixVerts, mem_strictSuffixVerts]
  constructor
  · rintro ⟨j, hij, hj, hv⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Or.inl hv
    · exact Or.inr ⟨j, hlt, hj, hv⟩
  · rintro (hv | ⟨j, hlt, hj, hv⟩)
    · exact ⟨i, le_rfl, hi, hv⟩
    · exact ⟨j, Nat.le_of_lt hlt, hj, hv⟩

/-- `suffixVerts H i` is empty once `i ≥ H.length`. -/
theorem suffixVerts_of_length_le {H : List (Finset V)} {i : ℕ} (hi : H.length ≤ i) :
    suffixVerts H i = ∅ := by
  simp [suffixVerts, List.drop_eq_nil_of_le hi]

/-- Each component `H[i]` is disjoint from the strict suffix `strictSuffixVerts H i`. -/
theorem IsVertexDecomp.disjoint_strictSuffixVerts {G : SimpleGraph V} {H : List (Finset V)}
    (hH : IsVertexDecomp G H) {i : ℕ} (hi : i < H.length) :
    Disjoint H[i] (strictSuffixVerts H i) := by
  rw [Finset.disjoint_left]
  intro v hvi hvs
  rw [mem_strictSuffixVerts] at hvs
  obtain ⟨j, hij, hj, hvj⟩ := hvs
  exact Finset.disjoint_left.mp (hH.disjoint_getElem hi hj (Nat.ne_of_lt hij)) hvi hvj

/-- The full suffix `suffixVerts H 0` covers all vertices of `V`. -/
theorem IsVertexDecomp.suffixVerts_zero [Fintype V] {G : SimpleGraph V} {H : List (Finset V)}
    (hH : IsVertexDecomp G H) :
    suffixVerts H 0 = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true, mem_suffixVerts]
  obtain ⟨s, hs, hvs⟩ := hH.cover v
  rw [List.mem_iff_getElem] at hs
  obtain ⟨j, hj, rfl⟩ := hs
  exact ⟨j, Nat.zero_le j, hj, hvs⟩

/-- Component `H[i]` (`0 ≤ i < t - 1`) is a tree inducing an odd cycle (IOC tree) if
`G[H[i]]` is a tree and there exists a root `r ∈ V(G[H_{> i}])` such that
`G[H[i] ∪ {r}]` contains an odd cycle (Section 3, Definition 1 of `arXiv:2202.13727`). -/
def IsIOCTree (G : SimpleGraph V) (H : List (Finset V)) (i : ℕ) (hi : i < H.length) : Prop :=
  i + 1 < H.length ∧
    (G.induce (H[i] : Set V)).IsTree ∧
    ∃ r ∈ strictSuffixVerts H i, HasOddCycle (G.induce (insert r H[i] : Set V))

/-- Characterization of `IsIOCTree`. -/
theorem isIOCTree_iff {G : SimpleGraph V} {H : List (Finset V)} {i : ℕ} {hi : i < H.length} :
    IsIOCTree G H i hi ↔
      i + 1 < H.length ∧
        (G.induce (H[i] : Set V)).IsTree ∧
        ∃ r ∈ strictSuffixVerts H i, HasOddCycle (G.induce (insert r H[i] : Set V)) :=
  Iff.rfl

/-- A vertex-disjoint decomposition `H_0, …, H_{t-1}` of `G` is a tree-bipartite decomposition
if every `H_i` (`i < t - 1`) is an IOC tree or CB graph, `H_{t-1}` is a CB graph or a tree,
and every `H_i` (`i < t - 1`) has at least one edge to some `H_j` with `j > i`
(Section 3, Definition 3 of `arXiv:2202.13727`). -/
structure IsTreeBipartiteDecomp (G : SimpleGraph V) (H : List (Finset V)) : Prop
    extends IsVertexDecomp G H where
  /-- The decomposition has at least one component (`t ≥ 1`). -/
  ne_nil : H ≠ []
  /-- Every component before the last is either an IOC tree or a CB graph. -/
  init_ioc_or_cb : ∀ (i : ℕ) (hi : i + 1 < H.length),
    IsIOCTree G H i (Nat.lt_of_succ_lt hi) ∨
      IsCBGraph (G.induce (H[i]'(Nat.lt_of_succ_lt hi) : Set V))
  /-- The last component is either a CB graph or a tree. -/
  last_cb_or_tree :
    have hlast : H.length - 1 < H.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil ne_nil) Nat.one_pos
    IsCBGraph (G.induce (H[H.length - 1]'hlast : Set V)) ∨
      (G.induce (H[H.length - 1]'hlast : Set V)).IsTree
  /-- Every non-final component has an edge to some strictly later component. -/
  has_forward_edge : ∀ (i : ℕ) (hi : i + 1 < H.length),
    ∃ j, i < j ∧ ∃ hj : j < H.length,
      ∃ u ∈ H[i]'(Nat.lt_of_succ_lt hi), ∃ v ∈ H[j]'hj, G.Adj u v

/-- The number of IOC trees among components with index `i ≤ k < H.length`. -/
noncomputable def iocCountFrom (G : SimpleGraph V) (H : List (Finset V)) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin H.length => i ≤ k.val ∧ IsIOCTree G H k.val k.isLt).card

/-- The number of IOC trees among components with index `k < i`. -/
noncomputable def iocCountBefore (G : SimpleGraph V) (H : List (Finset V)) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin H.length => k.val < i ∧ IsIOCTree G H k.val k.isLt).card

/-- The total number of IOC trees in a decomposition `H`. -/
noncomputable def iocCount (G : SimpleGraph V) (H : List (Finset V)) : ℕ :=
  iocCountFrom G H 0

/-- `iocCount G H` equals `iocCountFrom G H 0`. -/
theorem iocCount_eq_iocCountFrom_zero (G : SimpleGraph V) (H : List (Finset V)) :
    iocCount G H = iocCountFrom G H 0 := by
  rfl

/-- Partitioning the IOC-tree count at index `i`. -/
theorem iocCountBefore_add_iocCountFrom (G : SimpleGraph V) (H : List (Finset V)) (i : ℕ) :
    iocCountBefore G H i + iocCountFrom G H i = iocCount G H := by
  classical
  simp only [iocCount, iocCountBefore, iocCountFrom]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
    by_cases hki : k.val < i
    · simp [hki, Nat.not_le_of_lt hki]
    · have hle : i ≤ k.val := Nat.le_of_not_lt hki
      simp [hki, hle]
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    omega

/-- Cardinality formula for `iocCountBefore` using any decidable predicate instance. -/
theorem iocCountBefore_eq_card_filter (G : SimpleGraph V) (H : List (Finset V)) (i : ℕ)
    [DecidablePred fun k : Fin H.length => k.val < i ∧ IsIOCTree G H k.val k.isLt] :
    iocCountBefore G H i =
      (Finset.univ.filter fun k : Fin H.length => k.val < i ∧ IsIOCTree G H k.val k.isLt).card := by
  classical
  simp only [iocCountBefore]
  congr 1
  ext k
  simp

/-- Cardinality formula for `iocCountFrom` using any decidable predicate instance. -/
theorem iocCountFrom_eq_card_filter (G : SimpleGraph V) (H : List (Finset V)) (i : ℕ)
    [DecidablePred fun k : Fin H.length => i ≤ k.val ∧ IsIOCTree G H k.val k.isLt] :
    iocCountFrom G H i =
      (Finset.univ.filter fun k : Fin H.length => i ≤ k.val ∧ IsIOCTree G H k.val k.isLt).card := by
  classical
  simp only [iocCountFrom]
  congr 1
  ext k
  simp

/-- `iocCountBefore G H i` equals `iocCount G H` when `H.length ≤ i`. -/
theorem iocCountBefore_eq_iocCount_of_length_le (G : SimpleGraph V) (H : List (Finset V)) {i : ℕ}
    (hi : H.length ≤ i) :
    iocCountBefore G H i = iocCount G H := by
  classical
  simp only [iocCountBefore, iocCount, iocCountFrom]
  congr 1
  ext k
  have hk : k.val < i := lt_of_lt_of_le k.isLt hi
  simp [hk]

/-- `iocCountFrom G H i` is zero when `H.length ≤ i`. -/
theorem iocCountFrom_of_length_le (G : SimpleGraph V) (H : List (Finset V)) {i : ℕ}
    (hi : H.length ≤ i) :
    iocCountFrom G H i = 0 := by
  have h1 := iocCountBefore_add_iocCountFrom G H i
  have h2 := iocCountBefore_eq_iocCount_of_length_le G H hi
  omega

end DecidableDecomp

end DecompositionDefs

section AdjListSection

/-- A duplicate-free adjacency-list representation of a simple graph `G` on `Fin n`. -/
structure AdjList {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- The list of neighbors for each vertex `v : Fin n`. -/
  adj : Vector (List (Fin n)) n
  /-- Each adjacency list has no duplicate entries. -/
  nodup : ∀ v : Fin n, (adj[v]).Nodup
  /-- Membership in `adj[u]` agrees with adjacency in `G`. -/
  mem_iff : ∀ u v : Fin n, v ∈ adj[u] ↔ G.Adj u v

/-- The total number of entries across all adjacency lists of `adj`. -/
@[expose] def adjListSize {n : ℕ} (adj : Vector (List (Fin n)) n) : ℕ :=
  ∑ v : Fin n, (adj[v]).length

/-- Linear combination of vertex adjacency-list lengths summed over all vertices. -/
theorem sum_mul_adj_length_add_const {n : ℕ} (adj : Vector (List (Fin n)) n) (c d : ℕ) :
    (∑ v : Fin n, (c * (adj[v]).length + d)) = c * adjListSize adj + d * n := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, adjListSize, Nat.mul_comm n d]

/-- Mapping adjacency-list lengths over `List.finRange n` sums to `adjListSize adj`. -/
theorem finRange_map_adj_length_sum {n : ℕ} (adj : Vector (List (Fin n)) n) :
    ((List.finRange n).map fun v => (adj[v]).length).sum = adjListSize adj := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  have hu : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [hu, adjListSize]

/-- The length of each adjacency list equals the vertex degree in `G`. -/
theorem AdjList.length_eq_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (v : Fin n) :
    (A.adj[v]).length = G.degree v := by
  rw [← List.toFinset_card_of_nodup (A.nodup v)]
  congr 1
  ext w
  rw [List.mem_toFinset, SimpleGraph.mem_neighborFinset]
  exact A.mem_iff v w

/-- The total adjacency-list length equals `2 * |E(G)|` by the handshaking lemma. -/
theorem AdjList.adjListSize_eq_two_mul_card_edgeFinset {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (A : AdjList G) :
    adjListSize A.adj = 2 * G.edgeFinset.card := by
  rw [adjListSize, ← SimpleGraph.sum_degrees_eq_twice_card_edges G]
  exact Finset.sum_congr rfl fun v _ => A.length_eq_degree v

/-- Canonical adjacency-list representation of any decidable `SimpleGraph (Fin n)`. -/
def AdjList.ofGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : AdjList G where
  adj := Vector.ofFn fun u => (List.finRange n).filter fun v => decide (G.Adj u v)
  nodup := fun u => by
    change ((Vector.ofFn fun u =>
      (List.finRange n).filter fun v => decide (G.Adj u v))[u.val]).Nodup
    rw [Vector.getElem_ofFn]
    exact (List.nodup_finRange n).filter _
  mem_iff := fun u v => by
    change v ∈ (Vector.ofFn fun u =>
      (List.finRange n).filter fun v => decide (G.Adj u v))[u.val] ↔ G.Adj u v
    rw [Vector.getElem_ofFn, List.mem_filter]
    simp

end AdjListSection

section TimePrimitives

/-- Unit-cost RAM array read on a fixed-length vector (`1` tick). -/
@[expose] def vget {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) : TimeM ℕ α :=
  ⟨v[i], 1⟩

/-- Return value of `vget`. -/
@[simp] theorem vget_ret {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    (vget v i).ret = v[i] := rfl

/-- Tick cost of `vget`. -/
@[simp] theorem vget_time {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    (vget v i).time = 1 := rfl

/-- Monadic bind law for `vget`: reads `v[i]` directly into the continuation at cost `1`. -/
@[simp] theorem vget_bind.{u} {α β : Type u} {n : ℕ} (v : Vector α n) (i : Fin n)
    (f : α → TimeM ℕ β) :
    (vget v i >>= f) = ⟨(f v[i]).ret, 1 + (f v[i]).time⟩ := rfl

/-- Unit-cost RAM array write on a fixed-length vector (`1` tick). -/
@[expose] def vset {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    TimeM ℕ (Vector α n) :=
  ⟨v.set i x, 1⟩

/-- Return value of `vset`. -/
@[simp] theorem vset_ret {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (vset v i x).ret = v.set i x := rfl

/-- Tick cost of `vset`. -/
@[simp] theorem vset_time {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (vset v i x).time = 1 := rfl

/-- Monadic bind law for `vset`: writes `v.set i x` directly into the continuation at cost `1`. -/
@[simp] theorem vset_bind.{u} {α β : Type u} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α)
    (f : Vector α n → TimeM ℕ β) :
    (vset v i x >>= f) = ⟨(f (v.set i x)).ret, 1 + (f (v.set i x)).time⟩ := rfl

/-- Linear-cost RAM array initialization of length `n` (`n + 1` ticks). -/
@[expose] def vinit {α : Type*} (n : ℕ) (x : α) : TimeM ℕ (Vector α n) :=
  ⟨Vector.replicate n x, n + 1⟩

/-- Return value of `vinit`. -/
@[simp] theorem vinit_ret {α : Type*} (n : ℕ) (x : α) :
    (vinit n x).ret = Vector.replicate n x := rfl

/-- Tick cost of `vinit`. -/
@[simp] theorem vinit_time {α : Type*} (n : ℕ) (x : α) :
    (vinit n x).time = n + 1 := rfl

/-- Monadic bind law for `vinit`: initializes `Vector.replicate n x` at cost `n + 1`. -/
@[simp] theorem vinit_bind.{u} {α β : Type u} (n : ℕ) (x : α) (f : Vector α n → TimeM ℕ β) :
    (vinit n x >>= f) =
      ⟨(f (Vector.replicate n x)).ret, n + 1 + (f (Vector.replicate n x)).time⟩ := rfl

/-- Ticked monadic left fold over a list, charging `1` tick per list node plus the step cost. -/
@[expose] def listFoldM {α β : Type*} : List α → β → (β → α → TimeM ℕ β) → TimeM ℕ β
  | [], acc, _ => ⟨acc, 1⟩
  | a :: as, acc, f => do
    TimeM.tick 1
    let acc' ← f acc a
    listFoldM as acc' f

/-- Return value of `listFoldM` on the empty list. -/
@[simp] theorem listFoldM_nil_ret {α β : Type*} (acc : β) (f : β → α → TimeM ℕ β) :
    (listFoldM [] acc f).ret = acc := rfl

/-- Tick cost of `listFoldM` on the empty list. -/
@[simp] theorem listFoldM_nil_time {α β : Type*} (acc : β) (f : β → α → TimeM ℕ β) :
    (listFoldM [] acc f).time = 1 := rfl

/-- Return value of `listFoldM` on a cons list. -/
@[simp] theorem listFoldM_cons_ret {α β : Type*} (a : α) (as : List α) (acc : β)
    (f : β → α → TimeM ℕ β) :
    (listFoldM (a :: as) acc f).ret = (listFoldM as (f acc a).ret f).ret := rfl

/-- Tick cost of `listFoldM` on a cons list. -/
@[simp] theorem listFoldM_cons_time {α β : Type*} (a : α) (as : List α) (acc : β)
    (f : β → α → TimeM ℕ β) :
    (listFoldM (a :: as) acc f).time =
      1 + ((f acc a).time + (listFoldM as (f acc a).ret f).time) := rfl

/-- Uniform time bound for `listFoldM` when each step takes at most `c` ticks. -/
theorem listFoldM_time_le {α β : Type*} (l : List α) (acc : β) (f : β → α → TimeM ℕ β)
    (c : ℕ) (hf : ∀ b a, a ∈ l → (f b a).time ≤ c) :
    (listFoldM l acc f).time ≤ l.length * (c + 1) + 1 := by
  induction l generalizing acc with
  | nil => simp [listFoldM]
  | cons a as ih =>
    simp only [listFoldM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have ha := hf acc a List.mem_cons_self
    have hrec := ih (f acc a).ret fun b x hx => hf b x (List.mem_cons_of_mem a hx)
    linarith

/-- Per-element time bound for `listFoldM` when element `a` takes at most `g a` ticks. -/
theorem listFoldM_time_le_sum {α β : Type*} (l : List α) (acc : β) (f : β → α → TimeM ℕ β)
    (g : α → ℕ) (hf : ∀ b a, a ∈ l → (f b a).time ≤ g a) :
    (listFoldM l acc f).time ≤ (l.map g).sum + l.length + 1 := by
  induction l generalizing acc with
  | nil => simp [listFoldM]
  | cons a as ih =>
    simp only [listFoldM, TimeM.time_bind, TimeM.time_tick, List.map_cons, List.sum_cons,
      List.length_cons]
    have ha := hf acc a List.mem_cons_self
    have hrec := ih (f acc a).ret fun b x hx => hf b x (List.mem_cons_of_mem a hx)
    omega

/-- Return value of `listFoldM` matches `List.foldl`. -/
theorem listFoldM_ret {α β : Type*} (l : List α) (acc : β) (f : β → α → TimeM ℕ β) :
    (listFoldM l acc f).ret = l.foldl (fun b a => (f b a).ret) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih =>
    simp only [listFoldM, TimeM.ret_bind, List.foldl_cons]
    exact ih _

/-- Ticked monadic fold over `Fin n` in increasing order (`0, 1, …, n - 1`). -/
@[expose] def finFoldM {β : Type*} (n : ℕ) (acc : β) (f : β → Fin n → TimeM ℕ β) : TimeM ℕ β :=
  listFoldM (List.finRange n) acc f

/-- Return value of `finFoldM` expressed via `listFoldM` over `List.finRange n`. -/
theorem finFoldM_ret_eq {β : Type*} (n : ℕ) (acc : β) (f : β → Fin n → TimeM ℕ β) :
    (finFoldM n acc f).ret = (listFoldM (List.finRange n) acc f).ret := rfl

/-- Tick cost of `finFoldM` expressed via `listFoldM` over `List.finRange n`. -/
theorem finFoldM_time_eq {β : Type*} (n : ℕ) (acc : β) (f : β → Fin n → TimeM ℕ β) :
    (finFoldM n acc f).time = (listFoldM (List.finRange n) acc f).time := rfl

/-- Uniform time bound for `finFoldM`. -/
theorem finFoldM_time_le {β : Type*} (n : ℕ) (acc : β) (f : β → Fin n → TimeM ℕ β)
    (c : ℕ) (hf : ∀ b i, (f b i).time ≤ c) :
    (finFoldM n acc f).time ≤ n * (c + 1) + 1 := by
  simpa [finFoldM] using listFoldM_time_le (List.finRange n) acc f c (fun b i _ => hf b i)

/-- Per-index time bound for `finFoldM`. -/
theorem finFoldM_time_le_sum {β : Type*} (n : ℕ) (acc : β) (f : β → Fin n → TimeM ℕ β)
    (g : Fin n → ℕ) (hf : ∀ b i, (f b i).time ≤ g i) :
    (finFoldM n acc f).time ≤ (∑ i : Fin n, g i) + n + 1 := by
  have h := listFoldM_time_le_sum (List.finRange n) acc f g (fun b i _ => hf b i)
  have hsum : ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    have hu : (List.finRange n).toFinset = Finset.univ := by
      ext i; simp
    rw [hu]
  simpa [finFoldM, hsum] using h

/-- Return value of `finFoldM` matches `List.foldl` over `List.finRange n`. -/
theorem finFoldM_ret {β : Type*} (n : ℕ) (acc : β) (f : β → Fin n → TimeM ℕ β) :
    (finFoldM n acc f).ret = (List.finRange n).foldl (fun b i => (f b i).ret) acc :=
  listFoldM_ret _ _ _

end TimePrimitives

end Papers.arxiv_2202_13727
