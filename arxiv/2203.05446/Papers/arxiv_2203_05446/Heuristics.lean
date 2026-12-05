module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro O. Pinheiro, Alexsandro Oliveira
   Alexandrino, Andre R. Oliveira, Cid C. de Souza, Zanoni Dias, "Algorithms for the Maximum
   Eulerian Cycle Decomposition Problem", arXiv:2203.05446, https://arxiv.org/abs/2203.05446.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.BFSTree
public import Papers.arxiv_2203_05446.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# BFS Fundamental Cycles, the `GREEDY` Heuristic, and the `ILP-Heuristic`

This module formalizes the BFS fundamental-cycle machinery (`main.tex:410-413, 558`) and
Section 4 (`\label{sec:heuristics}`, `main.tex:490-519`) of Pinheiro, Alexandrino, Oliveira,
de Souza, and Dias, *Algorithms for the Maximum Eulerian Cycle Decomposition Problem*
(`arXiv:2203.05446`), reusing `PaperLib`'s `SimpleGraph.IsBFSTree` and `SimpleGraph.IsTree`
rooted-tree APIs.

## Main definitions

- `fundamentalCycleWalk`, `fundamentalCycleOf`: fundamental cycle created by inserting a non-tree
  edge into a spanning tree `T` (`main.tex:411`).
- `IsFundamentalCycle`: predicate that `C : CycleOf G` is a fundamental cycle of a spanning tree
  `T ≤ G`.
- `GreedySelector`, `greedyDecomp`, `greedyWork`: Algorithm 2 (`GREEDY` heuristic,
  `main.tex:498-512`) and its BFS operation-count bound.
- `IsRestrictedILPFeasible`, `IsRestrictedILPOptimal`, `ilpHeuristicPostProcess`: the
  `ILP-Heuristic` restricted cycle-packing model and its `GREEDY` post-processing step
  (`main.tex:514-519`).

## Main results

- `exists_isBFSTree_of_connected`: every finite connected graph admits a BFS tree rooted at any
  vertex (`main.tex:411`).
- `triangle_isFundamentalCycle_of_isBFSTree`: every triangle containing `r` is a fundamental cycle
  of every BFS tree rooted at `r` (`main.tex:558`).
- `bfs_min_fundamentalCycle_eq_minCycle_through_root`: in any connected graph, a BFS tree rooted
  at `r` has a fundamental cycle through `r` achieving the minimum length among all cycles through
  `r` (`main.tex:494, 507`).
- `greedyRun_spec`: Algorithm 2 always terminates with a valid cycle decomposition of any finite
  even-degree (or Eulerian) graph in at most `|E| / 3` iterations and at most `|E| ^ 2` BFS
  vertex/edge visits (`O(|E|^2)`, `main.tex:496`).
- `restrictedILPOptimal_ge_best`, `ilpHeuristicPostProcess_spec`,
  `ilpHeuristicPostProcess_ge_best`: the `ILP-Heuristic` with `GREEDY` post-processing always
  produces a valid cycle decomposition of cardinality at least the best of the `k` input `GREEDY`
  decompositions (`main.tex:514-518`).
-/

public section

namespace Papers.arxiv_2203_05446

open SimpleGraph

section BFSTreeAndFundamentalCycles

variable {V : Type*}

/-- Every connected simple graph `G` admits a BFS spanning tree `T` rooted at any vertex
`r : V` (`main.tex:411`). -/
theorem exists_isBFSTree_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) : ∃ T : SimpleGraph V, IsBFSTree G T r := by
  classical
  have hex_parent : ∀ u : V, u ≠ r → ∃ p : V, G.Adj p u ∧ G.dist r p + 1 = G.dist r u := by
    intro u hur
    obtain ⟨w, _, hwlen⟩ := hconn.exists_path_of_dist r u
    have hnil : ¬ w.Nil := Walk.not_nil_of_ne hur.symm
    have hadj : G.Adj w.penultimate u := w.adj_penultimate hnil
    refine ⟨w.penultimate, hadj, ?_⟩
    have hconcat := congrArg Walk.length (w.concat_dropLast hadj)
    rw [Walk.length_concat, hwlen] at hconcat
    have hle : G.dist r w.penultimate ≤ w.dropLast.length := G.dist_le w.dropLast
    have htri : G.dist r u ≤ G.dist r w.penultimate + G.dist w.penultimate u :=
      hconn.dist_triangle
    have hstep : G.dist w.penultimate u ≤ 1 := G.dist_le hadj.toWalk
    omega
  let parent : V → V := fun u ↦ if h : u = r then r else (hex_parent u h).choose
  have hparent_adj : ∀ {u : V}, u ≠ r → G.Adj (parent u) u := fun {u} hur ↦ by
    have hp : parent u = (hex_parent u hur).choose := by simp [parent, hur]
    rw [hp]
    exact (hex_parent u hur).choose_spec.1
  have hparent_dist : ∀ {u : V}, u ≠ r → G.dist r (parent u) + 1 = G.dist r u := fun {u} hur ↦ by
    have hp : parent u = (hex_parent u hur).choose := by simp [parent, hur]
    rw [hp]
    exact (hex_parent u hur).choose_spec.2
  let T : SimpleGraph V :=
    { Adj := fun x y ↦ (x ≠ r ∧ parent x = y) ∨ (y ≠ r ∧ parent y = x)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x hx ↦ by
        rcases hx with ⟨hxr, hp⟩ | ⟨hxr, hp⟩ <;>
          exact (hparent_adj hxr).ne hp⟩ }
  have hTG : T ≤ G := by
    intro x y hxy
    rcases hxy with ⟨hxr, rfl⟩ | ⟨hyr, rfl⟩
    · exact (hparent_adj hxr).symm
    · exact hparent_adj hyr
  have hT_acyc : T.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (G.dist r) ?_
    intro v u w hvu hvw hdu hdw
    have hdir : ∀ {a b : V}, T.Adj a b → G.dist r b ≤ G.dist r a → a ≠ r ∧ parent a = b := by
      intro a b hab hle
      rcases hab with ⟨har, rfl⟩ | ⟨hbr, rfl⟩
      · exact ⟨har, rfl⟩
      · have hd := hparent_dist hbr
        omega
    have h1 := hdir hvu hdu
    have h2 := hdir hvw hdw
    exact h1.2.symm.trans h2.2
  have hT_reach_le : ∀ (d : ℕ) (u : V), G.dist r u = d → T.Reachable r u ∧ T.dist r u ≤ d := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have hur : r = u := hconn.dist_eq_zero_iff.mp hu
      subst hur
      exact ⟨Reachable.refl r, by simp⟩
    | succ d ih =>
      intro u hu
      have hur : u ≠ r := by
        rintro rfl
        simp at hu
      have hp_dist : G.dist r (parent u) = d := by
        have := hparent_dist hur
        omega
      obtain ⟨hreach, hle⟩ := ih (parent u) hp_dist
      have hadjT : T.Adj (parent u) u := Or.inr ⟨hur, rfl⟩
      refine ⟨hreach.trans hadjT.reachable, ?_⟩
      obtain ⟨q, hqlen⟩ := hreach.exists_walk_length_eq_dist
      have hwalk : T.dist r u ≤ (q.concat hadjT).length := T.dist_le _
      rw [Walk.length_concat, hqlen] at hwalk
      omega
  have hT_conn : T.Connected :=
    { preconnected := fun a b ↦ (hT_reach_le _ a rfl).1.symm.trans (hT_reach_le _ b rfl).1
      nonempty := ⟨r⟩ }
  refine ⟨T, ⟨hT_conn, hT_acyc⟩, hTG, fun u ↦ ?_⟩
  refine le_antisymm (hT_reach_le _ u rfl).2 ?_
  obtain ⟨q, hqlen⟩ := (hT_conn r u).exists_walk_length_eq_dist
  have hle : G.dist r u ≤ (q.mapLe hTG).length := G.dist_le (q.mapLe hTG)
  simpa [hqlen] using hle

/-- The fundamental cycle walk created by inserting a non-tree edge `s(u, v) ∈ E(G) \ E(T)` into
a spanning tree `T ≤ G` (`main.tex:411`). -/
noncomputable def fundamentalCycleWalk {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (hGuv : G.Adj u v) (_hTuv : ¬ T.Adj u v) : G.Walk v v :=
  Walk.cons hGuv.symm ((hT.uniquePath u v).mapLe hTG)

/-- Every fundamental cycle walk is a simple cycle in `G`. -/
theorem fundamentalCycleWalk_isCycle {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (hGuv : G.Adj u v) (hTuv : ¬ T.Adj u v) :
    (fundamentalCycleWalk hTG hT hGuv hTuv).IsCycle := by
  have hp : ((hT.uniquePath u v).mapLe hTG).IsPath := (hT.uniquePath_isPath u v).mapLe hTG
  have hnot : s(v, u) ∉ ((hT.uniquePath u v).mapLe hTG).edges := by
    intro hmem
    have hmemT : s(v, u) ∈ (hT.uniquePath u v).edges := by simpa using hmem
    have hadjT : T.Adj v u := (hT.uniquePath u v).edges_subset_edgeSet hmemT
    exact hTuv hadjT.symm
  refine ⟨⟨(Walk.isTrail_cons hGuv.symm _).mpr ⟨hp.isTrail, hnot⟩, by simp [fundamentalCycleWalk]⟩,
    ?_⟩
  simpa [fundamentalCycleWalk] using hp.support_nodup

/-- The fundamental cycle (`CycleOf G`) associated with a non-tree edge `s(u, v)` of a spanning
tree `T ≤ G` (`main.tex:411`). -/
noncomputable def fundamentalCycleOf {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (hGuv : G.Adj u v) (hTuv : ¬ T.Adj u v) : CycleOf G :=
  CycleOf.ofWalk (fundamentalCycleWalk hTG hT hGuv hTuv)
    (fundamentalCycleWalk_isCycle hTG hT hGuv hTuv)

/-- The edge count of a fundamental cycle equals `T.dist u v + 1`. -/
theorem card_edges_fundamentalCycleOf {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (hGuv : G.Adj u v) (hTuv : ¬ T.Adj u v) :
    (fundamentalCycleOf hTG hT hGuv hTuv).edges.card = T.dist u v + 1 := by
  unfold fundamentalCycleOf
  rw [CycleOf.edges_ofWalk]
  have hcard :
      (fundamentalCycleWalk_isCycle hTG hT hGuv hTuv).isTrail.edgesFinset.card =
        (fundamentalCycleWalk hTG hT hGuv hTuv).length := by
    change Multiset.card (Multiset.ofList _) = _
    simp
  rw [hcard]
  simp [fundamentalCycleWalk, hT.uniquePath_length_eq_dist]

/-- Membership of an edge in `fundamentalCycleOf`. -/
theorem mem_edges_fundamentalCycleOf_iff {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (hGuv : G.Adj u v) (hTuv : ¬ T.Adj u v) {e : Sym2 V} :
    e ∈ (fundamentalCycleOf hTG hT hGuv hTuv).edges ↔
      e = s(u, v) ∨ e ∈ (hT.uniquePath u v).edges := by
  unfold fundamentalCycleOf
  rw [CycleOf.edges_ofWalk]
  simp [Walk.IsTrail.edgesFinset, fundamentalCycleWalk, Sym2.eq_swap]

/-- Predicate that `C : CycleOf G` is a fundamental cycle of a spanning tree `T ≤ G`
(`main.tex:411`). -/
def IsFundamentalCycle {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (C : CycleOf G) : Prop :=
  ∃ (u v : V) (hGuv : G.Adj u v) (hTuv : ¬ T.Adj u v),
    C = fundamentalCycleOf hTG hT hGuv hTuv

/-- Predicate that a vertex `r` lies on a cycle `C : CycleOf G` (is incident to some edge of `C`).
-/
def CycleThrough (G : SimpleGraph V) (r : V) (C : CycleOf G) : Prop :=
  ∃ e ∈ C.edges, r ∈ e

/-- Characterization of `CycleThrough`: `r` lies on `C` iff `C` has a simple cycle walk starting
and ending at `r`. -/
theorem cycleThrough_iff_exists_walk {G : SimpleGraph V} {r : V} {C : CycleOf G} :
    CycleThrough G r C ↔
      ∃ c : G.Walk r r, c.IsCycle ∧ c.edgeSet = (C.edges : Set (Sym2 V)) := by
  classical
  constructor
  · rintro ⟨e, heC, hre⟩
    obtain ⟨u, c, hc, hce⟩ := isCycleEdgeSet_iff.mp C.isCycle
    have hec : e ∈ c.edges := by rw [← Walk.mem_edgeSet, hce]; exact heC
    have hrs : r ∈ c.support := c.mem_support_of_mem_edges hec hre
    refine ⟨c.rotate r hrs, (Walk.isCycle_rotate hrs).mpr hc, ?_⟩
    rw [← hce]
    ext e'
    simp only [Walk.mem_edgeSet]
    exact (c.rotate_edges r hrs).mem_iff
  · rintro ⟨c, hc, hce⟩
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | @cons _ b _ hrb p =>
      refine ⟨s(r, b), ?_, by simp⟩
      have : s(r, b) ∈ (Walk.cons hrb p).edgeSet := by simp [Walk.mem_edgeSet]
      rwa [hce, Finset.mem_coe] at this

/-- **Section 5.1 (`main.tex:558`)**: every triangle (3-cycle) containing vertex `r` is a
fundamental cycle of EVERY BFS tree of `G` rooted at `r`. -/
theorem triangle_isFundamentalCycle_of_isBFSTree {G T : SimpleGraph V} {r : V}
    (hBFS : IsBFSTree G T r) {C : CycleOf G} (hr : CycleThrough G r C) (h3 : C.edges.card = 3) :
    IsFundamentalCycle hBFS.le hBFS.isTree C := by
  classical
  obtain ⟨c, hc, hce⟩ := cycleThrough_iff_exists_walk.mp hr
  have hlen : c.length = 3 := by
    have hfe : hc.isTrail.edgesFinset = C.edges := by
      ext e
      simpa [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet] using Set.ext_iff.mp hce e
    have hcard : hc.isTrail.edgesFinset.card = c.length := by
      change Multiset.card (Multiset.ofList c.edges) = c.length
      simp
    rw [← hfe, hcard] at h3
    exact h3
  cases c with
  | nil => simp at hlen
  | @cons _ u _ hru p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | @cons _ v _ huv p₂ =>
      cases p₂ with
      | nil => simp at hlen
      | @cons _ r' _ hvr p₃ =>
        cases p₃ with
        | cons _ _ => simp at hlen
        | nil =>
          have hG_dist_u : G.dist r u = 1 := G.dist_eq_one_iff_adj.mpr hru
          have hG_dist_v : G.dist r v = 1 := G.dist_eq_one_iff_adj.mpr hvr.symm
          have hT_dist_u : T.dist r u = 1 := (hBFS.dist_eq u).trans hG_dist_u
          have hT_dist_v : T.dist r v = 1 := (hBFS.dist_eq v).trans hG_dist_v
          have hTru : T.Adj r u := T.dist_eq_one_iff_adj.mp hT_dist_u
          have hTrv : T.Adj r v := T.dist_eq_one_iff_adj.mp hT_dist_v
          have hTuv : ¬ T.Adj u v := by
            intro hadj
            have hne_uv : u ≠ v := huv.ne
            have hne_ru : r ≠ u := hru.ne
            have hne_rv : r ≠ v := hvr.ne.symm
            have hcycT :
                (Walk.cons hTru (Walk.cons hadj (Walk.cons hTrv.symm Walk.nil))).IsCycle := by
              refine ⟨⟨?_, by simp⟩, ?_⟩
              · simp only [Walk.isTrail_cons, Walk.IsTrail.nil, Walk.edges_cons,
                  Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  not_false_eq_true, true_and]
                refine ⟨?_, ?_, ?_⟩
                · intro heq; rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hne_uv h1
                  · exact hne_ru h1.symm
                · intro heq; rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hne_ru h1
                  · exact hne_rv h1
                · intro heq; rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hne_rv h1
                  · exact hne_uv h2
              · simp [hne_uv, hne_ru.symm, hne_rv.symm]
            exact hBFS.isTree.isAcyclic _ hcycT
          refine ⟨u, v, huv, hTuv, ?_⟩
          have hp_uv :
              hBFS.isTree.uniquePath u v = Walk.cons hTru.symm (Walk.cons hTrv Walk.nil) :=
            (hBFS.isTree.uniquePath_eq_of_isPath
              (p := Walk.cons hTru.symm (Walk.cons hTrv Walk.nil))
              (by
                rw [Walk.isPath_def]
                have hne_uv : u ≠ v := huv.ne
                have hne_ru : r ≠ u := hru.ne
                have hne_rv : r ≠ v := hvr.ne.symm
                simp [hne_uv, hne_ru.symm, hne_rv])).symm
          apply CycleOf.ext
          ext e
          rw [mem_edges_fundamentalCycleOf_iff, hp_uv]
          have hmemC :
              e ∈ C.edges ↔ e ∈ (Walk.cons hru (Walk.cons huv (Walk.cons hvr Walk.nil))).edges := by
            rw [← Finset.mem_coe, ← hce, Walk.mem_edgeSet]
          rw [hmemC]
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
            Sym2.eq_swap]
          tauto

/-! ### Shortest Cycle through `r` is Realized by a BFS Fundamental Cycle -/

private lemma getElem_support_eq_getVert {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (i : ℕ)
    (hi : i < w.support.length) : w.support[i] = w.getVert i := by
  induction w generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | cons _ q ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih j (by simpa using hi)

private lemma getVert_one_eq_snd {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.getVert 1 = w.snd := by
  cases w <;> rfl

private lemma eq_of_walk_length_zero {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (h : w.length = 0) : u = v := by
  cases w with
  | nil => rfl
  | cons _ _ => simp at h

private lemma snd_copy_eq {G : SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).snd = p.snd := by
  subst hu; subst hv; rfl

private lemma exists_shorter_cycle_of_detour_path {G : SimpleGraph V} {r : V}
    {c : G.Walk r r} (hc : c.IsCycle) {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < c.length)
    {q : G.Walk r (c.getVert i)} (hq : q.IsPath) (hqlen : q.length < c.length - i)
    (hsnd : q.snd ≠ c.getVert 1) :
    ∃ c' : G.Walk r r, c'.IsCycle ∧ c'.length < c.length := by
  classical
  let prefixVerts : Finset V := (Finset.Icc 1 i).image c.getVert
  have hq_end_mem : c.getVert i ∈ prefixVerts :=
    Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, le_rfl⟩, rfl⟩
  have hgetVert_inj_q : ∀ a b : ℕ, a ≤ q.length → b ≤ q.length →
      q.getVert a = q.getVert b → a = b := by
    intro a b ha hb hab
    have hnd := hq.support_nodup
    have hlen_s : q.support.length = q.length + 1 := Walk.length_support q
    have ha' : a < q.support.length := by omega
    have hb' : b < q.support.length := by omega
    have heq : q.support[a]'ha' = q.support[b]'hb' := by
      rw [getElem_support_eq_getVert, getElem_support_eq_getVert]; exact hab
    have hfin := List.nodup_iff_injective_getElem.mp hnd
    have hfin_eq : (⟨a, ha'⟩ : Fin q.support.length) = ⟨b, hb'⟩ := hfin heq
    exact congrArg Fin.val hfin_eq
  have hgetVert_inj_c : ∀ a b : ℕ, a < c.length → b < c.length →
      c.getVert a = c.getVert b → a = b := by
    intro a b ha hb hab
    have hnd := hc.support_nodup
    have hlen_s : c.support.length = c.length + 1 := Walk.length_support c
    have hfin := List.nodup_iff_injective_getElem.mp hnd
    have htail_eq : ∀ k : ℕ, (hk : k < c.support.tail.length) →
        c.support.tail[k]'hk = c.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, getElem_support_eq_getVert]
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · omega
    · subst ha0
      have hmem1 : b - 1 < c.support.tail.length := by simp [hlen_s]; omega
      have hmem2 : c.length - 1 < c.support.tail.length := by simp [hlen_s]; omega
      have h1 : b - 1 + 1 = b := by omega
      have h2 : c.length - 1 + 1 = c.length := by omega
      have heq : c.support.tail[b - 1]'hmem1 = c.support.tail[c.length - 1]'hmem2 := by
        rw [htail_eq, htail_eq, h1, h2, Walk.getVert_length, ← hab, Walk.getVert_zero]
      have hfin_eq : (⟨b - 1, hmem1⟩ : Fin c.support.tail.length) = ⟨c.length - 1, hmem2⟩ :=
        hfin heq
      have hval : b - 1 = c.length - 1 := congrArg Fin.val hfin_eq
      omega
    · subst hb0
      have hmem1 : a - 1 < c.support.tail.length := by simp [hlen_s]; omega
      have hmem2 : c.length - 1 < c.support.tail.length := by simp [hlen_s]; omega
      have h1 : a - 1 + 1 = a := by omega
      have h2 : c.length - 1 + 1 = c.length := by omega
      have heq : c.support.tail[a - 1]'hmem1 = c.support.tail[c.length - 1]'hmem2 := by
        rw [htail_eq, htail_eq, h1, h2, Walk.getVert_length, hab, Walk.getVert_zero]
      have hfin_eq : (⟨a - 1, hmem1⟩ : Fin c.support.tail.length) = ⟨c.length - 1, hmem2⟩ :=
        hfin heq
      have hval : a - 1 = c.length - 1 := congrArg Fin.val hfin_eq
      omega
    · have hmem1 : a - 1 < c.support.tail.length := by simp [hlen_s]; omega
      have hmem2 : b - 1 < c.support.tail.length := by simp [hlen_s]; omega
      have h1 : a - 1 + 1 = a := by omega
      have h2 : b - 1 + 1 = b := by omega
      have heq : c.support.tail[a - 1]'hmem1 = c.support.tail[b - 1]'hmem2 := by
        rw [htail_eq, htail_eq, h1, h2, hab]
      have hfin_eq : (⟨a - 1, hmem1⟩ : Fin c.support.tail.length) = ⟨b - 1, hmem2⟩ := hfin heq
      have hval : a - 1 = b - 1 := congrArg Fin.val hfin_eq
      omega
  have hex_t : ∃ t : ℕ, 1 ≤ t ∧ t ≤ q.length ∧ q.getVert t ∈ prefixVerts := by
    have hq_pos : 1 ≤ q.length := by
      by_contra h0
      have hlen0 : q.length = 0 := by omega
      have hstart : r = c.getVert i := eq_of_walk_length_zero q hlen0
      have h0eq : c.getVert 0 = c.getVert i := by simpa [Walk.getVert_zero] using hstart
      have := hgetVert_inj_c 0 i (by omega) hiL h0eq
      omega
    exact ⟨q.length, hq_pos, le_rfl, by simpa [Walk.getVert_length] using hq_end_mem⟩
  let t₀ : ℕ := Nat.find hex_t
  obtain ⟨ht₀_ge1, ht₀_le, ht₀_mem⟩ := Nat.find_spec hex_t
  have ht₀_min : ∀ s : ℕ, 1 ≤ s → s < t₀ → q.getVert s ∉ prefixVerts := fun s hs1 hslt hmem ↦
    Nat.find_min hex_t hslt ⟨hs1, le_trans (le_of_lt hslt) ht₀_le, hmem⟩
  obtain ⟨m, hm_icc, hm_eq⟩ := Finset.mem_image.mp ht₀_mem
  obtain ⟨hm1, hmi⟩ := Finset.mem_Icc.mp hm_icc
  let q₁ : G.Walk r (q.getVert t₀) := q.takeUntil (q.getVert t₀) (Walk.getVert_mem_support q t₀)
  let p₁ : G.Walk r (c.getVert m) := c.takeUntil (c.getVert m) (Walk.getVert_mem_support c m)
  have hlen_takeUntil : ∀ {u v : V} (w : G.Walk u v) (k : ℕ) (hk : k ≤ w.length),
      (∀ a : ℕ, a < k → w.getVert a ≠ w.getVert k) →
      (w.takeUntil (w.getVert k) (Walk.getVert_mem_support w k)).length = k := by
    intro u v w k hk hinj
    induction k generalizing u with
    | zero =>
      cases w with
      | nil => rfl
      | cons _ _ =>
        dsimp only [Walk.getVert, Walk.takeUntil]
        simp
    | succ k ih =>
      cases w with
      | nil => simp at hk
      | @cons _ b _ hab w' =>
        have hne : u ≠ w'.getVert k := by
          have := hinj 0 (Nat.zero_lt_succ k)
          simpa using this
        have htake_len :
            ((Walk.cons hab w').takeUntil ((Walk.cons hab w').getVert (k + 1))
              (Walk.getVert_mem_support _ _)).length =
            (w'.takeUntil (w'.getVert k) (Walk.getVert_mem_support w' k)).length + 1 := by
          change (if h : u = w'.getVert k then h ▸ Walk.nil
            else Walk.cons hab (w'.takeUntil (w'.getVert k) _)).length = _
          simp [hne]
        rw [htake_len]
        have hk' : k ≤ w'.length := by simp at hk; omega
        have hinj' : ∀ j < k, w'.getVert j ≠ w'.getVert k := fun j hj ↦ by
          have := hinj (j + 1) (Nat.succ_lt_succ hj)
          simpa using this
        rw [ih w' hk' hinj']
  have hq₁_len : q₁.length = t₀ :=
    hlen_takeUntil q t₀ ht₀_le fun a ha hab ↦
      Nat.ne_of_lt ha (hgetVert_inj_q a t₀ (le_trans (le_of_lt ha) ht₀_le) ht₀_le hab)
  have hp₁_len : p₁.length = m :=
    hlen_takeUntil c m (le_of_lt (lt_of_le_of_lt hmi hiL)) fun a ha hab ↦
      Nat.ne_of_lt ha (hgetVert_inj_c a m (lt_of_lt_of_le ha (le_of_lt (lt_of_le_of_lt hmi hiL)))
        (lt_of_le_of_lt hmi hiL) hab)
  have hq₁_path : q₁.IsPath := hq.takeUntil _
  have hp₁_path : p₁.IsPath := by
    rw [Walk.isPath_def]
    have hnd_get : ∀ a b, a ≤ p₁.length → b ≤ p₁.length → p₁.getVert a = p₁.getVert b → a = b := by
      intro a b ha hb hab
      have hpa : p₁.getVert a = c.getVert a :=
        Walk.getVert_takeUntil (Walk.getVert_mem_support c m) ha
      have hpb : p₁.getVert b = c.getVert b :=
        Walk.getVert_takeUntil (Walk.getVert_mem_support c m) hb
      rw [hpa, hpb] at hab
      exact hgetVert_inj_c a b (by omega) (by omega) hab
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hlen_s : p₁.support.length = p₁.length + 1 := Walk.length_support p₁
    have hab' : p₁.getVert a = p₁.getVert b := by
      dsimp only at hab
      rw [getElem_support_eq_getVert, getElem_support_eq_getVert] at hab
      exact hab
    exact Fin.ext (hnd_get a b (by omega) (by omega) hab')
  let p₁' : G.Walk r (q.getVert t₀) := p₁.copy rfl hm_eq
  have hp₁'_path : p₁'.IsPath := (Walk.isPath_copy p₁ rfl hm_eq).mpr hp₁_path
  let c' : G.Walk r r := q₁.append p₁'.reverse
  have hc'_len : c'.length = t₀ + m := by
    simp [c', p₁', hq₁_len, hp₁_len]
  have hc'_lt : c'.length < c.length := by omega
  have hq₁_support : ∀ x ∈ q₁.support, ∃ s ≤ t₀, q.getVert s = x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    have hlen_s : q₁.support.length = q₁.length + 1 := Walk.length_support q₁
    have hs' : s ≤ q₁.length := by omega
    refine ⟨s, hq₁_len ▸ hs', ?_⟩
    rw [getElem_support_eq_getVert]
    exact (Walk.getVert_takeUntil (Walk.getVert_mem_support q t₀) hs').symm
  have hp₁_support : ∀ x ∈ p₁.support, ∃ j ≤ m, c.getVert j = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hlen_s : p₁.support.length = p₁.length + 1 := Walk.length_support p₁
    have hj' : j ≤ p₁.length := by omega
    refine ⟨j, hp₁_len ▸ hj', ?_⟩
    rw [getElem_support_eq_getVert]
    exact (Walk.getVert_takeUntil (Walk.getVert_mem_support c m) hj').symm
  have hdisj_internal : ∀ x, x ∈ q₁.support → x ∈ p₁'.support → x = r ∨ x = q.getVert t₀ := by
    intro x hxq hxp
    obtain ⟨s, hs_le, rfl⟩ := hq₁_support x hxq
    have hxp' : q.getVert s ∈ p₁.support := by simpa [p₁'] using hxp
    obtain ⟨j, hj_le, hj_eq⟩ := hp₁_support _ hxp'
    by_cases hs0 : s = 0
    · left; simp [hs0]
    · by_cases hst : s = t₀
      · right; rw [hst]
      · exfalso
        have hs1 : 1 ≤ s := by omega
        have hslt : s < t₀ := by omega
        by_cases hj0 : j = 0
        · subst hj0
          have heq0 : q.getVert s = q.getVert 0 := by simpa [Walk.getVert_zero] using hj_eq.symm
          have := hgetVert_inj_q s 0 (le_trans hs_le ht₀_le) (Nat.zero_le _) heq0
          omega
        · have hj_mem : c.getVert j ∈ prefixVerts :=
            Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, le_trans hj_le hmi⟩, rfl⟩
          exact ht₀_min s hs1 hslt (hj_eq ▸ hj_mem)
  have hlen3 : 3 ≤ c'.length := by
    by_contra hlt3
    have htm : t₀ + m ≤ 2 := by omega
    have ht1 : t₀ = 1 := by omega
    have hm1' : m = 1 := by omega
    have hqsnd : q.snd = q.getVert 1 := (getVert_one_eq_snd q).symm
    rw [← ht1, ← hm_eq, hm1'] at hqsnd
    exact hsnd hqsnd
  -- Helper: in a path `w : G.Walk a b`, if `s(a, b) ∈ w.edges` then `w.length = 1`.
  have hpath_len_one_of_edge : ∀ {a b : V} (w : G.Walk a b), w.IsPath → s(a, b) ∈ w.edges →
      w.length = 1 := by
    intro a b w hw hedge
    cases w with
    | nil => simp at hedge
    | @cons _ x _ hax w' =>
      rw [Walk.edges_cons, List.mem_cons] at hedge
      rcases hedge with heq_hd | heq_tl
      · have hxb : x = b := by
          rw [Sym2.eq_iff] at heq_hd
          rcases heq_hd with ⟨_, h⟩ | ⟨h, _⟩
          · exact h.symm
          · exact (hax.ne h).elim
        subst hxb
        cases w' with
        | nil => rfl
        | cons _ w'' =>
          have hnd := hw.of_cons.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact (hnd.1 w''.end_mem_support).elim
      · exfalso
        have ha_in : a ∈ w'.support := w'.mem_support_of_mem_edges heq_tl (by simp)
        have hnd := hw.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ha_in
  have hdisj_edges : q₁.edges.Disjoint p₁'.reverse.edges := by
    intro e heq hep
    rw [Walk.edges_reverse, List.mem_reverse] at hep
    induction e using Sym2.ind with
    | _ a b =>
      have haq : a ∈ q₁.support := q₁.mem_support_of_mem_edges heq (by simp)
      have hbq : b ∈ q₁.support := q₁.mem_support_of_mem_edges heq (by simp)
      have hap : a ∈ p₁'.support := p₁'.mem_support_of_mem_edges hep (by simp)
      have hbp : b ∈ p₁'.support := p₁'.mem_support_of_mem_edges hep (by simp)
      have hab_ne : a ≠ b := (q₁.edges_subset_edgeSet heq).ne
      have ha_end := hdisj_internal a haq hap
      have hb_end := hdisj_internal b hbq hbp
      have hpair : s(a, b) = s(r, q.getVert t₀) := by
        rcases ha_end with rfl | rfl <;> rcases hb_end with rfl | rfl
        · exact (hab_ne rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hab_ne rfl).elim
      have hq1_len1 : q₁.length = 1 := hpath_len_one_of_edge q₁ hq₁_path (hpair ▸ heq)
      have hp1_len1 : p₁'.length = 1 := hpath_len_one_of_edge p₁' hp₁'_path (hpair ▸ hep)
      have hpm1 : m = 1 := by simpa [p₁', hp₁_len] using hp1_len1
      omega
  have hc'_trail : c'.IsTrail :=
    (Walk.isTrail_append _ _).mpr ⟨hq₁_path.isTrail, hp₁'_path.reverse.isTrail, hdisj_edges⟩
  have hc'_ne_nil : c' ≠ Walk.nil := by
    intro hnil
    have h0 : c'.length = 0 := by rw [hnil]; rfl
    omega
  -- Helper: if `w : G.Walk a b` is a path of length ≥ 1, then `a ∉ w.support.tail`.
  have hnotMem_tail_start : ∀ {a b : V} (w : G.Walk a b), w.IsPath → 1 ≤ w.length →
      a ∉ w.support.tail := by
    intro a b w hw hlen
    cases w with
    | nil => simp at hlen
    | cons _ _ =>
      have hnd := hw.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      simpa using hnd.1
  -- Helper: `(w₁.append w₂).support.tail = w₁.support.tail ++ w₂.support.tail`
  -- whenever `1 ≤ w₁.length`.
  have htail_append : ∀ {a b d : V} (w₁ : G.Walk a b) (w₂ : G.Walk b d), 1 ≤ w₁.length →
      (w₁.append w₂).support.tail = w₁.support.tail ++ w₂.support.tail := by
    intro a b d w₁ w₂ hlen
    cases w₁ with
    | nil => simp at hlen
    | cons _ _ =>
      have h1 := Walk.support_append (Walk.cons ‹_› ‹_›) w₂
      simpa using congrArg List.tail h1
  have hc'_nodup : c'.support.tail.Nodup := by
    have hsupp_eq : c'.support.tail = q₁.support.tail ++ p₁'.reverse.support.tail :=
      htail_append q₁ p₁'.reverse (by omega)
    rw [hsupp_eq, List.nodup_append]
    refine ⟨hq₁_path.support_nodup.tail, hp₁'_path.reverse.support_nodup.tail, ?_⟩
    intro x hxq y hxp hxy
    subst hxy
    have hx_in_q : x ∈ q₁.support := List.mem_of_mem_tail hxq
    have hx_in_p : x ∈ p₁'.support := by
      have : x ∈ p₁'.reverse.support := List.mem_of_mem_tail hxp
      simpa using this
    rcases hdisj_internal x hx_in_q hx_in_p with rfl | rfl
    · exact hnotMem_tail_start q₁ hq₁_path (by omega) hxq
    · exact hnotMem_tail_start p₁'.reverse hp₁'_path.reverse (by simp [p₁', hp₁_len]; omega) hxp
  exact ⟨c', ⟨⟨hc'_trail, hc'_ne_nil⟩, hc'_nodup⟩, hc'_lt⟩

private lemma getVert_reverse_eq {G : SimpleGraph V} {u v : V} (w : G.Walk u v) {i : ℕ}
    (hi : i ≤ w.length) : w.reverse.getVert i = w.getVert (w.length - i) := by
  have h1 : w.reverse.support.length = w.length + 1 := by simp [Walk.length_support]
  have hi' : i < w.reverse.support.length := by omega
  have h2 : w.reverse.support[i]'hi' = w.reverse.getVert i :=
    getElem_support_eq_getVert w.reverse i hi'
  rw [← h2]
  simp only [Walk.support_reverse, List.getElem_reverse]
  have hlen : w.support.length = w.length + 1 := Walk.length_support w
  have hi'' : w.support.length - 1 - i < w.support.length := by omega
  rw [getElem_support_eq_getVert w (w.support.length - 1 - i) hi'']
  congr 1
  omega

/-- **Section 4 (`main.tex:494, 507`)**: in a connected simple graph `G`, if `c : G.Walk r r` is
a minimum-length simple cycle passing through `r`, then ANY BFS spanning tree `T` of `G` rooted
at `r` has a fundamental cycle passing through `r` whose length equals `c.length`. -/
theorem bfs_min_fundamentalCycle_eq_minCycle_through_root {G T : SimpleGraph V} {r : V}
    (hBFS : IsBFSTree G T r) {c : G.Walk r r} (hc : c.IsCycle)
    (hmin : ∀ c' : G.Walk r r, c'.IsCycle → c.length ≤ c'.length) :
    ∃ (u v : V) (hGuv : G.Adj u v) (hTuv : ¬ T.Adj u v),
      CycleThrough G r (fundamentalCycleOf hBFS.le hBFS.isTree hGuv hTuv) ∧
      (fundamentalCycleOf hBFS.le hBFS.isTree hGuv hTuv).edges.card = c.length := by
  classical
  have hL3 : 3 ≤ c.length := hc.three_le_length
  have hmin_rev : ∀ c' : G.Walk r r, c'.IsCycle → c.reverse.length ≤ c'.length := by
    intro c' hc'; rw [Walk.length_reverse]; exact hmin c' hc'
  -- Step 1: `c.getVert 1 ≠ c.getVert (c.length - 1)`.
  have h1_ne_last : c.getVert 1 ≠ c.getVert (c.length - 1) := by
    intro heq
    have hnd := hc.support_nodup
    have hlen_s : c.support.length = c.length + 1 := Walk.length_support c
    have h0 : 0 < c.support.tail.length := by simp [hlen_s]; omega
    have h2 : c.length - 2 < c.support.tail.length := by simp [hlen_s]; omega
    have hfin := List.nodup_iff_injective_getElem.mp hnd
    have htail_eq : ∀ k : ℕ, (hk : k < c.support.tail.length) →
        c.support.tail[k]'hk = c.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, getElem_support_eq_getVert]
    have hidx : c.length - 2 + 1 = c.length - 1 := by omega
    have heq' : c.support.tail[0]'h0 = c.support.tail[c.length - 2]'h2 := by
      rw [htail_eq, htail_eq, hidx]
      exact heq
    have hfin_eq : (⟨0, h0⟩ : Fin c.support.tail.length) = ⟨c.length - 2, h2⟩ := hfin heq'
    have hval : 0 = c.length - 2 := congrArg Fin.val hfin_eq
    omega
  -- Helper: `G.dist a (w.getVert k) ≤ k` for any walk `w` starting at `a`.
  have hwalk_dist_le : ∀ {a b : V} (w : G.Walk a b) (k : ℕ), k ≤ w.length →
      G.dist a (w.getVert k) ≤ k := by
    intro a b w k
    induction k generalizing a with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      cases w with
      | nil => simp at hk
      | @cons _ a₂ _ ha₁₂ w' =>
        have hk' : k ≤ w'.length := by simp at hk; omega
        have hstep := ih w' hk'
        have htri : G.dist a (w'.getVert k) ≤ G.dist a a₂ + G.dist a₂ (w'.getVert k) :=
          hBFS.connected.dist_triangle
        have hadj1 : G.dist a a₂ ≤ 1 := G.dist_le ha₁₂.toWalk
        simpa using le_trans htri (by omega)
  -- Step 2: For every `i ≤ c.length`, `G.dist r (c.getVert i) = min i (c.length - i)`.
  have hdist_eq : ∀ i ≤ c.length, G.dist r (c.getVert i) = min i (c.length - i) := by
    intro i hi
    have hle_i : G.dist r (c.getVert i) ≤ i := hwalk_dist_le c i hi
    have hle_sub : G.dist r (c.getVert i) ≤ c.length - i := by
      have hrev := hwalk_dist_le c.reverse (c.length - i) (by simp)
      rw [getVert_reverse_eq c (by omega), Nat.sub_sub_self hi] at hrev
      exact hrev
    refine le_antisymm (le_min hle_i hle_sub) ?_
    by_contra hlt
    push Not at hlt
    have hi1 : 1 ≤ i := by omega
    have hiL : i < c.length := by omega
    obtain ⟨q, hq_path, hq_len⟩ := hBFS.connected.exists_path_of_dist r (c.getVert i)
    by_cases hsnd : q.snd = c.getVert 1
    · have hsnd_rev : q.snd ≠ c.reverse.getVert 1 := by
        rw [getVert_reverse_eq c (by omega), hsnd]
        exact h1_ne_last
      have heq_rv : c.getVert i = c.reverse.getVert (c.length - i) := by
        rw [getVert_reverse_eq c (by omega), Nat.sub_sub_self hi]
      let q_rev : G.Walk r (c.reverse.getVert (c.length - i)) := q.copy rfl heq_rv
      have hq_copy : q_rev.IsPath := (Walk.isPath_copy q rfl heq_rv).mpr hq_path
      have hlen_rev : q_rev.length < c.reverse.length - (c.length - i) := by
        simp only [q_rev, Walk.length_copy, Walk.length_reverse, hq_len]
        omega
      have hsnd_copy : q_rev.snd ≠ c.reverse.getVert 1 := by
        simpa [q_rev, snd_copy_eq] using hsnd_rev
      obtain ⟨c', hc', hlt'⟩ :=
        exists_shorter_cycle_of_detour_path hc.reverse (i := c.length - i) (by omega)
          (by rw [Walk.length_reverse]; omega) hq_copy hlen_rev hsnd_copy
      have := hmin_rev c' hc'
      omega
    · obtain ⟨c', hc', hlt'⟩ :=
        exists_shorter_cycle_of_detour_path hc hi1 hiL hq_path (by omega) hsnd
      have := hmin c' hc'
      omega
  -- Step 3: For every `1 ≤ i` with `2 * i < c.length`, the tree path `r → c.getVert i` starts
  -- with `c.getVert 1`.
  have htree_snd : ∀ i : ℕ, 1 ≤ i → 2 * i < c.length →
      (hBFS.isTree.uniquePath r (c.getVert i)).snd = c.getVert 1 := by
    intro i hi1 h2i
    by_contra hsnd
    let qG : G.Walk r (c.getVert i) := (hBFS.isTree.uniquePath r (c.getVert i)).mapLe hBFS.le
    have hqG_path : qG.IsPath := (hBFS.isTree.uniquePath_isPath r (c.getVert i)).mapLe hBFS.le
    have hqG_len : qG.length < c.length - i := by
      simp only [qG, Walk.length_mapLe, hBFS.isTree.uniquePath_length_eq_dist, hBFS.dist_eq,
        hdist_eq i (by omega)]
      omega
    have hqG_snd : qG.snd ≠ c.getVert 1 := by
      simpa [qG] using hsnd
    obtain ⟨c', hc', hlt'⟩ :=
      exists_shorter_cycle_of_detour_path hc hi1 (by omega) hqG_path hqG_len hqG_snd
    have := hmin c' hc'
    omega
  have htree_snd_rev : ∀ j : ℕ, 1 ≤ j → 2 * j < c.length →
      (hBFS.isTree.uniquePath r (c.getVert (c.length - j))).snd = c.getVert (c.length - 1) := by
    intro j hj1 h2j
    by_contra hsnd
    have heq_rv : c.getVert (c.length - j) = c.reverse.getVert j :=
      (getVert_reverse_eq c (by omega)).symm
    let qG : G.Walk r (c.reverse.getVert j) :=
      ((hBFS.isTree.uniquePath r (c.getVert (c.length - j))).mapLe hBFS.le).copy rfl heq_rv
    have hqG_path : qG.IsPath :=
      (Walk.isPath_copy _ _ _).mpr ((hBFS.isTree.uniquePath_isPath r _).mapLe hBFS.le)
    have hqG_len : qG.length < c.reverse.length - j := by
      simp only [qG, Walk.length_copy, Walk.length_mapLe, Walk.length_reverse,
        hBFS.isTree.uniquePath_length_eq_dist, hBFS.dist_eq, hdist_eq (c.length - j) (by omega)]
      omega
    have hqG_snd : qG.snd ≠ c.reverse.getVert 1 := by
      have h1 : qG.snd = (hBFS.isTree.uniquePath r (c.getVert (c.length - j))).snd := by
        simp [qG]
      rw [h1, getVert_reverse_eq c (by omega)]
      exact hsnd
    obtain ⟨c', hc', hlt'⟩ :=
      exists_shorter_cycle_of_detour_path hc.reverse hj1 (by rw [Walk.length_reverse]; omega)
        hqG_path hqG_len hqG_snd
    have := hmin_rev c' hc'
    omega
  -- Helper: if two adjacent vertices `u, v` lie in different subtrees of `r` in `T`, then
  -- `s(u, v)` is a non-tree edge whose fundamental cycle passes through `r` and has length
  -- `G.dist r u + G.dist r v + 1`.
  have hfun_of_diff_branch :
      ∀ {u v : V} (hGuv : G.Adj u v), u ≠ r → v ≠ r →
        (hBFS.isTree.uniquePath r u).snd ≠ (hBFS.isTree.uniquePath r v).snd →
        ∃ (hTuv : ¬ T.Adj u v),
          CycleThrough G r (fundamentalCycleOf hBFS.le hBFS.isTree hGuv hTuv) ∧
          (fundamentalCycleOf hBFS.le hBFS.isTree hGuv hTuv).edges.card =
            G.dist r u + G.dist r v + 1 := by
    intro u v hGuv hur hvr hdiff
    let pu := hBFS.isTree.uniquePath r u
    let pv := hBFS.isTree.uniquePath r v
    have hchild_of_path : ∀ {x : V} (hx : x ≠ r),
        hBFS.isTree.IsChild r r (hBFS.isTree.uniquePath r x).snd ∧
        x ∈ hBFS.isTree.sector r (hBFS.isTree.uniquePath r x).snd := by
      intro x hxr
      cases hp : hBFS.isTree.uniquePath r x with
      | nil => exact (hxr rfl).elim
      | @cons _ b _ hrb q =>
        have hrb_child : hBFS.isTree.IsChild r r b := by
          rw [hBFS.isTree.isChild_def]
          exact ⟨hrb, hBFS.isTree.isAncestor_root r b⟩
        have hx_sec : x ∈ hBFS.isTree.sector r b := by
          rw [hBFS.isTree.mem_sector_iff, hBFS.isTree.isAncestor_def, hp]
          simp [q.start_mem_support]
        simpa [Walk.snd] using And.intro hrb_child hx_sec
    obtain ⟨hcu, hsu⟩ := hchild_of_path hur
    obtain ⟨hcv, hsv⟩ := hchild_of_path hvr
    have hdisj_sec : Disjoint (hBFS.isTree.sector r pu.snd) (hBFS.isTree.sector r pv.snd) :=
      hBFS.isTree.disjoint_sector_of_isChild_ne hcu hcv hdiff
    have hTuv : ¬ T.Adj u v := by
      intro hadjT
      rcases (hBFS.isTree.adj_iff_isChild_or_isChild (o := r)).mp hadjT with hchild | hchild
      · have hv_in_u : v ∈ hBFS.isTree.sector r pu.snd :=
          hBFS.isTree.isAncestor_trans hsu hchild.isAncestor
        exact Set.disjoint_left.mp hdisj_sec hv_in_u hsv
      · have hu_in_v : u ∈ hBFS.isTree.sector r pv.snd :=
          hBFS.isTree.isAncestor_trans hsv hchild.isAncestor
        exact Set.disjoint_left.mp hdisj_sec hsu hu_in_v
    have hp_cat_path : (pu.reverse.append pv).IsPath := by
      have hpu_path : pu.IsPath := hBFS.isTree.uniquePath_isPath r u
      have hpv_path : pv.IsPath := hBFS.isTree.uniquePath_isPath r v
      have hinter : ∀ x ∈ pu.support, x ∈ pv.support → x = r := by
        intro x hxu hxv
        by_contra hxr
        have hsec_of_mem : ∀ {y : V} (hy : y ≠ r) {z : V},
            z ∈ (hBFS.isTree.uniquePath r y).support → z ≠ r →
            z ∈ hBFS.isTree.sector r (hBFS.isTree.uniquePath r y).snd := by
          intro y hy z hzy hzr
          cases hp : hBFS.isTree.uniquePath r y with
          | nil => exact (hy rfl).elim
          | @cons _ b _ hrb q =>
            rw [hp] at hzy
            simp only [Walk.support_cons, List.mem_cons] at hzy
            have hzq : z ∈ q.support := hzy.elim (fun h ↦ (hzr h).elim) id
            have hq_path : q.IsPath := by
              have hfull := hBFS.isTree.uniquePath_isPath r y
              rw [hp] at hfull
              exact hfull.of_cons
            have hsub_path : (Walk.cons hrb (q.takeUntil z hzq)).IsPath := by
              have hnd := (hBFS.isTree.uniquePath_isPath r y).support_nodup
              rw [hp, Walk.support_cons, List.nodup_cons] at hnd
              rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
              refine ⟨fun hrq ↦ hnd.1 (Walk.support_takeUntil_subset_support q hzq hrq),
                (hq_path.takeUntil hzq).support_nodup⟩
            have huniq_z : hBFS.isTree.uniquePath r z = Walk.cons hrb (q.takeUntil z hzq) :=
              (hBFS.isTree.uniquePath_eq_of_isPath hsub_path).symm
            rw [hBFS.isTree.mem_sector_iff, hBFS.isTree.isAncestor_def, huniq_z]
            simp [Walk.snd, (q.takeUntil z hzq).start_mem_support]
        exact Set.disjoint_left.mp hdisj_sec (hsec_of_mem hur hxu hxr) (hsec_of_mem hvr hxv hxr)
      rw [Walk.isPath_def]
      have hsupp_app : (pu.reverse.append pv).support = pu.reverse.support ++ pv.support.tail :=
        Walk.support_append pu.reverse pv
      rw [hsupp_app, List.nodup_append]
      refine ⟨hpu_path.reverse.support_nodup, hpv_path.support_nodup.tail, ?_⟩
      intro x hxu y hxv hxy
      subst hxy
      have hxu' : x ∈ pu.support := by simpa using hxu
      have hxv' : x ∈ pv.support := List.mem_of_mem_tail hxv
      have hxr : x = r := hinter x hxu' hxv'
      subst hxr
      cases hpv_eq : pv with
      | nil => exact (hvr rfl).elim
      | cons _ _ =>
        have hnd := hpv_path.support_nodup
        rw [hpv_eq, Walk.support_cons, List.nodup_cons] at hnd
        rw [hpv_eq, Walk.support_cons, List.tail_cons] at hxv
        exact hnd.1 hxv
    have huniq_uv : hBFS.isTree.uniquePath u v = pu.reverse.append pv :=
      (hBFS.isTree.uniquePath_eq_of_isPath hp_cat_path).symm
    refine ⟨hTuv, ?_, ?_⟩
    · cases hpv_eq : pv with
      | nil => exact (hvr rfl).elim
      | @cons _ b _ hrb q =>
        refine ⟨s(r, b), ?_, by simp⟩
        rw [mem_edges_fundamentalCycleOf_iff, huniq_uv, hpv_eq]
        right
        simp
    · rw [card_edges_fundamentalCycleOf, ← hBFS.isTree.uniquePath_length_eq_dist, huniq_uv,
        Walk.length_append, Walk.length_reverse, hBFS.isTree.uniquePath_length_eq_dist,
        hBFS.isTree.uniquePath_length_eq_dist, hBFS.dist_eq u, hBFS.dist_eq v]
  -- Step 4: Split into odd `c.length = 2k + 1` and even `c.length = 2k`.
  let k : ℕ := c.length / 2
  by_cases hodd : c.length = 2 * k + 1
  · have hk1 : 1 ≤ k := by omega
    have h2k : 2 * k < c.length := by omega
    have hGuv : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ (by omega)
    have hur : c.getVert k ≠ r := by
      intro h; have := hdist_eq k (by omega); rw [h, dist_self] at this; omega
    have hvr : c.getVert (k + 1) ≠ r := by
      intro h; have := hdist_eq (k + 1) (by omega); rw [h, dist_self] at this; omega
    have hsnd_u : (hBFS.isTree.uniquePath r (c.getVert k)).snd = c.getVert 1 :=
      htree_snd k hk1 h2k
    have hsnd_v :
        (hBFS.isTree.uniquePath r (c.getVert (k + 1))).snd = c.getVert (c.length - 1) := by
      have hk_eq : c.length - k = k + 1 := by omega
      rw [← hk_eq]
      exact htree_snd_rev k hk1 h2k
    have hdiff : (hBFS.isTree.uniquePath r (c.getVert k)).snd ≠
        (hBFS.isTree.uniquePath r (c.getVert (k + 1))).snd := by
      rw [hsnd_u, hsnd_v]; exact h1_ne_last
    obtain ⟨hTuv, hthru, hcard⟩ := hfun_of_diff_branch hGuv hur hvr hdiff
    refine ⟨c.getVert k, c.getVert (k + 1), hGuv, hTuv, hthru, ?_⟩
    rw [hcard, hdist_eq k (by omega), hdist_eq (k + 1) (by omega)]
    omega
  · have heven : c.length = 2 * k := by omega
    have hk2 : 2 ≤ k := by omega
    have hsnd_prev : (hBFS.isTree.uniquePath r (c.getVert (k - 1))).snd = c.getVert 1 :=
      htree_snd (k - 1) (by omega) (by omega)
    have hsnd_next : (hBFS.isTree.uniquePath r (c.getVert (k + 1))).snd =
        c.getVert (c.length - 1) := by
      have hidx : c.length - (k - 1) = k + 1 := by omega
      rw [← hidx]
      exact htree_snd_rev (k - 1) (by omega) (by omega)
    have hkr : c.getVert k ≠ r := by
      intro h; have := hdist_eq k (by omega); rw [h, dist_self] at this; omega
    by_cases hbranch : (hBFS.isTree.uniquePath r (c.getVert k)).snd = c.getVert 1
    · have hGuv : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ (by omega)
      have hvr : c.getVert (k + 1) ≠ r := by
        intro h; have := hdist_eq (k + 1) (by omega); rw [h, dist_self] at this; omega
      have hdiff : (hBFS.isTree.uniquePath r (c.getVert k)).snd ≠
          (hBFS.isTree.uniquePath r (c.getVert (k + 1))).snd := by
        rw [hbranch, hsnd_next]; exact h1_ne_last
      obtain ⟨hTuv, hthru, hcard⟩ := hfun_of_diff_branch hGuv hkr hvr hdiff
      refine ⟨c.getVert k, c.getVert (k + 1), hGuv, hTuv, hthru, ?_⟩
      rw [hcard, hdist_eq k (by omega), hdist_eq (k + 1) (by omega)]
      omega
    · have hGuv : G.Adj (c.getVert (k - 1)) (c.getVert k) := by
        have hstep := c.adj_getVert_succ (i := k - 1) (by omega)
        have hidx : k - 1 + 1 = k := by omega
        rwa [hidx] at hstep
      have hur : c.getVert (k - 1) ≠ r := by
        intro h; have := hdist_eq (k - 1) (by omega); rw [h, dist_self] at this; omega
      have hdiff : (hBFS.isTree.uniquePath r (c.getVert (k - 1))).snd ≠
          (hBFS.isTree.uniquePath r (c.getVert k)).snd := by
        rw [hsnd_prev]; exact Ne.symm hbranch
      obtain ⟨hTuv, hthru, hcard⟩ := hfun_of_diff_branch hGuv hur hkr hdiff
      refine ⟨c.getVert (k - 1), c.getVert k, hGuv, hTuv, hthru, ?_⟩
      rw [hcard, hdist_eq (k - 1) (by omega), hdist_eq k (by omega)]
      omega

private lemma map_induce_walk {G : SimpleGraph V} (s : Set V) {u v : V} (w : G.Walk u v)
    (hw : ∀ x ∈ w.support, x ∈ s) :
    (w.induce s hw).map (Embedding.induce s).toHom = w := by
  induction w with
  | nil => rfl
  | cons _ q ih =>
    simp only [Walk.induce, Walk.map_cons]
    congr 1
    exact ih (fun x hx ↦ hw x (by simp [hx]))

/-- **Component-level BFS shortest-cycle guarantee (`main.tex:494, 496, 507`)**: in ANY finite
even-degree graph `G` (even if disconnected after removing cycles), for every vertex `v` with
`0 < G.degree v` there exist a BFS tree `T` of the connected component of `v` rooted at `v` and a
fundamental cycle of `T` (lifted to `G`) passing through `v` whose length equals the minimum
length of ALL cycles of `G` passing through `v`. -/
theorem exists_bfs_min_cycle_of_even_degree_pos [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w)) {v : V} (hv : 0 < G.degree v) :
    let comp : Set V := { w : V | G.Reachable v w }
    let Gc : SimpleGraph comp := G.induce comp
    ∃ (T : SimpleGraph comp) (hBFS : IsBFSTree Gc T ⟨v, Reachable.refl v⟩)
      (C : CycleOf G),
      CycleThrough G v C ∧
      (∃ (u₁ u₂ : comp) (hGu : Gc.Adj u₁ u₂) (hTu : ¬ T.Adj u₁ u₂),
        (C.edges : Set (Sym2 V)) =
          Sym2.map Subtype.val '' ((fundamentalCycleOf hBFS.le hBFS.isTree hGu hTu).edges :
            Set (Sym2 comp))) ∧
      ∀ C' : CycleOf G, CycleThrough G v C' → C.edges.card ≤ C'.edges.card := by
  classical
  intro comp Gc
  have hGc_conn : Gc.Connected :=
    { preconnected := fun a b ↦ by
        obtain ⟨w⟩ := a.2.symm.trans b.2
        have hmem : ∀ z ∈ w.support, z ∈ comp := fun z hz ↦
          a.2.trans (w.takeUntil z hz).reachable
        exact (w.induce comp hmem).reachable
      nonempty := ⟨⟨v, Reachable.refl v⟩⟩ }
  obtain ⟨T, hBFS⟩ := exists_isBFSTree_of_connected hGc_conn ⟨v, Reachable.refl v⟩
  obtain ⟨_, c₀, hc₀, _⟩ := exists_cycle_through_of_even_degree_pos hG hv
  obtain ⟨cmin, hcmin, hcmin_le⟩ :=
    Walk.exists_isCycle_forall_isCircuit_length_le_length ⟨c₀, hc₀.isCircuit⟩
  have hcmin_mem : ∀ z ∈ cmin.support, z ∈ comp := fun z hz ↦
    (cmin.takeUntil z hz).reachable
  let cmin_c : Gc.Walk ⟨v, Reachable.refl v⟩ ⟨v, Reachable.refl v⟩ :=
    cmin.induce comp hcmin_mem
  have hcmin_c_cyc : cmin_c.IsCycle := by
    have hmap : cmin_c.map (Embedding.induce comp).toHom = cmin :=
      map_induce_walk comp cmin hcmin_mem
    exact (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp (hmap ▸ hcmin)
  have hcmin_c_len : cmin_c.length = cmin.length := by
    have hmap := congrArg Walk.length (map_induce_walk comp cmin hcmin_mem)
    rw [Walk.length_map] at hmap
    exact hmap
  have hcmin_c_min : ∀ c' : Gc.Walk ⟨v, Reachable.refl v⟩ ⟨v, Reachable.refl v⟩,
      c'.IsCycle → cmin_c.length ≤ c'.length := by
    intro c' hc'
    have hv_eq : (Embedding.induce (G := G) comp).toHom ⟨v, Reachable.refl v⟩ = v := rfl
    let c'G : G.Walk v v := (c'.map (Embedding.induce comp).toHom).copy hv_eq hv_eq
    have hmap_cyc : c'G.IsCycle :=
      (Walk.isCycle_copy _ hv_eq).mpr (hc'.map Subtype.val_injective)
    have hle : cmin.length ≤ c'G.length := hcmin_le c'G hmap_cyc.isCircuit
    have hlen_map : c'G.length = c'.length := by
      dsimp only [c'G]
      rw [Walk.length_copy, Walk.length_map]
    omega
  obtain ⟨u₁, u₂, hGu, hTu, hthru_c, hcard_c⟩ :=
    bfs_min_fundamentalCycle_eq_minCycle_through_root hBFS hcmin_c_cyc hcmin_c_min
  let cf_walk :=
    (fundamentalCycleWalk hBFS.le hBFS.isTree hGu hTu).map (Embedding.induce comp).toHom
  have hcf_cyc : cf_walk.IsCycle :=
    (fundamentalCycleWalk_isCycle hBFS.le hBFS.isTree hGu hTu).map Subtype.val_injective
  let C : CycleOf G := CycleOf.ofWalk cf_walk hcf_cyc
  have hC_img : (C.edges : Set (Sym2 V)) =
      Sym2.map Subtype.val '' ((fundamentalCycleOf hBFS.le hBFS.isTree hGu hTu).edges :
        Set (Sym2 comp)) := by
    ext e
    unfold C fundamentalCycleOf
    rw [CycleOf.edges_ofWalk, CycleOf.edges_ofWalk]
    simp only [Walk.IsTrail.edgesFinset, Finset.mem_coe, Finset.mem_mk, Multiset.mem_coe,
      Set.mem_image, cf_walk]
    rw [Walk.edges_map, List.mem_map]
    rfl
  have hC_thru : CycleThrough G v C := by
    obtain ⟨ec, hec, hvec⟩ := hthru_c
    refine ⟨Sym2.map Subtype.val ec, ?_, Sym2.mem_map.mpr ⟨⟨v, Reachable.refl v⟩, hvec, rfl⟩⟩
    rw [← Finset.mem_coe, hC_img]
    exact Set.mem_image_of_mem _ hec
  have hC_card : C.edges.card = cmin.length := by
    have h1 : C.edges.card = cf_walk.length := by
      unfold C
      rw [CycleOf.edges_ofWalk]
      change Multiset.card (Multiset.ofList cf_walk.edges) = cf_walk.length
      rw [Multiset.coe_card, cf_walk.length_edges]
    have h2 : cf_walk.length = (fundamentalCycleWalk hBFS.le hBFS.isTree hGu hTu).length :=
      Walk.length_map _ _
    have h3 : (fundamentalCycleOf hBFS.le hBFS.isTree hGu hTu).edges.card =
        (fundamentalCycleWalk hBFS.le hBFS.isTree hGu hTu).length := by
      unfold fundamentalCycleOf
      rw [CycleOf.edges_ofWalk]
      change Multiset.card (Multiset.ofList _) = _
      simp
    omega
  refine ⟨T, hBFS, C, hC_thru, ⟨u₁, u₂, hGu, hTu, hC_img⟩, ?_⟩
  intro C' hC'
  obtain ⟨c', hc', hce'⟩ := cycleThrough_iff_exists_walk.mp hC'
  have hc'_card : C'.edges.card = c'.length := by
    have hfe : hc'.isTrail.edgesFinset = C'.edges := by
      ext e
      simpa [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet] using Set.ext_iff.mp hce' e
    rw [← hfe]
    change Multiset.card (Multiset.ofList c'.edges) = c'.length
    simp
  rw [hC_card, hc'_card]
  exact hcmin_le c' hc'.isCircuit

end BFSTreeAndFundamentalCycles

section GreedyHeuristic

variable {V : Type*}

/-- Choice oracle for one iteration of Algorithm 2 (`GREEDY`, `main.tex:505-510`): given any
nonempty finite even-degree residual graph `K`, picks a vertex `v` with `0 < K.degree v` and a
minimum-size BFS fundamental cycle `C` through `v`. -/
structure GreedySelector (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Chooses an active vertex `v` (`0 < K.degree v`) in any nonempty even-degree graph `K`. -/
  pickVertex :
    ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.Nonempty → (∀ w : V, Even (K.degree w)) → { v : V // 0 < K.degree v }
  /-- Chooses a minimum-length cycle through the selected vertex `v` (realized by a BFS
  fundamental cycle, as guaranteed by `exists_bfs_min_cycle_of_even_degree_pos`). -/
  pickCycle :
    ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (_hK : ∀ w : V, Even (K.degree w))
      (v : V) (_hv : 0 < K.degree v),
      { C : CycleOf K //
        CycleThrough K v C ∧
        ∀ C' : CycleOf K, CycleThrough K v C' → C.edges.card ≤ C'.edges.card }

/-- Canonical non-vacuity instance: every finite vertex type admits a `GreedySelector` backed by
`exists_bfs_min_cycle_of_even_degree_pos` (`main.tex:496, 507`). -/
noncomputable def canonicalGreedySelector (V : Type*) [Fintype V] [DecidableEq V] :
    GreedySelector V where
  pickVertex := fun K _ hne _ ↦ by
    have hex : ∃ v : V, 0 < K.degree v := by
      obtain ⟨e, he⟩ := hne
      have he' : e ∈ K.edgeSet := mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ a b => exact ⟨a, (K.degree_pos_iff_exists_adj a).mpr ⟨b, he'⟩⟩
    exact ⟨hex.choose, hex.choose_spec⟩
  pickCycle := fun K _ hK v hv ↦ by
    have hex := exists_bfs_min_cycle_of_even_degree_pos hK hv
    exact ⟨hex.choose_spec.choose_spec.choose,
      hex.choose_spec.choose_spec.choose_spec.1,
      hex.choose_spec.choose_spec.choose_spec.2.2⟩

/-- Number of vertices and edges in the connected component of `v` in `K` (the work of one BFS pass
in Algorithm 2, `main.tex:496, 507`). -/
noncomputable def bfsComponentWork [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (v : V) : ℕ := by
  classical
  let compV : Finset V := Finset.univ.filter (fun w : V ↦ K.Reachable v w)
  let compE : Finset (Sym2 V) := K.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ compV)
  exact compV.card + compE.card

/-- In an even-degree graph, the BFS component of any vertex `v` with `0 < K.degree v` has at most
`2 * K.edgeFinset.card` vertices and edges combined (since every vertex in the component has degree
`≥ 2`). -/
theorem bfsComponentWork_le_two_mul_card_edges [Fintype V] {K : SimpleGraph V} [DecidableRel K.Adj]
    (hK : ∀ w : V, Even (K.degree w)) {v : V} (hv : 0 < K.degree v) :
    bfsComponentWork K v ≤ 2 * K.edgeFinset.card := by
  classical
  unfold bfsComponentWork
  dsimp only
  set compV : Finset V := Finset.univ.filter (fun w : V ↦ K.Reachable v w)
  set compE : Finset (Sym2 V) := K.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ compV)
  have hcompE_le : compE.card ≤ K.edgeFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hcompV_le : compV.card ≤ K.edgeFinset.card := by
    have hdeg2 : ∀ w ∈ compV, 2 ≤ K.degree w := by
      intro w hw
      have hreach : K.Reachable v w := (Finset.mem_filter.mp hw).2
      have hpos : 0 < K.degree w := by
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => exact hv
        | @cons a b _ hab q =>
          have hne : ¬ (Walk.cons hab q).Nil := by simp
          exact (K.degree_pos_iff_exists_adj w).mpr
            ⟨(Walk.cons hab q).penultimate, ((Walk.cons hab q).adj_penultimate hne).symm⟩
      obtain ⟨m, hm⟩ := hK w
      omega
    have hsum : 2 * compV.card ≤ ∑ w ∈ compV, K.degree w := by
      calc
        2 * compV.card = ∑ _w ∈ compV, 2 := by simp [mul_comm]
        _ ≤ ∑ w ∈ compV, K.degree w := Finset.sum_le_sum hdeg2
    have hsum_le : ∑ w ∈ compV, K.degree w ≤ ∑ w : V, K.degree w :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hhand := K.sum_degrees_eq_twice_card_edges
    omega
  change compV.card + compE.card ≤ 2 * K.edgeFinset.card
  omega

/-- **Algorithm 2 (`GREEDY`, `main.tex:498-512`)**: recursively picks an active vertex `v`, extracts
a minimum-size BFS fundamental cycle `C` through `v`, removes `C` from the graph, and accumulates
`C` until `|E| = 0`. Returns `(ℋ, totalBFSWork)`. -/
noncomputable def greedyRun [Fintype V] [DecidableEq V] (sel : GreedySelector V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w)) :
    Finset (CycleOf G) × ℕ := by
  classical
  by_cases hne : G.edgeFinset.Nonempty
  · let v := sel.pickVertex G hne hG
    let C := (sel.pickCycle G hG v.1 v.2).1
    let stepWork := bfsComponentWork G v.1
    let G' : SimpleGraph V := removeCycle G C
    have _hlt : G'.edgeFinset.card < G.edgeFinset.card := by
      have hcard : G'.edgeFinset.card + C.edges.card = G.edgeFinset.card :=
        card_edgeFinset_removeCycle C
      have h3 := C.three_le_card_edges
      omega
    have hG' : ∀ w : V, Even (G'.degree w) := even_degree_removeCycle hG C
    let res := greedyRun sel G' hG'
    exact (insert C (res.1.image (CycleOf.mapLe (removeCycle_le C))), stepWork + res.2)
  · exact (∅, 0)
termination_by G.edgeFinset.card

/-- The cycle collection `ℋ` returned by Algorithm 2 (`GREEDY`, `main.tex:498-512`). -/
noncomputable def greedyDecomp [Fintype V] [DecidableEq V] (sel : GreedySelector V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w)) :
    Finset (CycleOf G) :=
  (greedyRun sel G hG).1

/-- Total BFS vertex/edge work performed by Algorithm 2 (`GREEDY`, `main.tex:496`). -/
noncomputable def greedyWork [Fintype V] [DecidableEq V] (sel : GreedySelector V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w)) : ℕ :=
  (greedyRun sel G hG).2

/-- **Section 4 (`main.tex:496`, Algorithm 2)**: for any finite even-degree (in particular
Eulerian) graph `G` and any valid `GreedySelector`, Algorithm 2 returns a valid cycle decomposition
of `G` (pairwise edge-disjoint cycles covering all edges of `G`) in `≤ |E| / 3` iterations and at
most `|E| ^ 2` BFS vertex/edge visits (`O(|E|^2)`). -/
theorem greedyRun_spec [Fintype V] [DecidableEq V] (sel : GreedySelector V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w)) :
    IsCycleDecomposition G (greedyDecomp sel G hG) ∧
    (greedyDecomp sel G hG).card ≤ G.edgeFinset.card / 3 ∧
    greedyWork sel G hG ≤ G.edgeFinset.card ^ 2 := by
  classical
  have hmain : ∀ (m : ℕ) (K : SimpleGraph V) [DecidableRel K.Adj]
      (hK : ∀ w : V, Even (K.degree w)),
      K.edgeFinset.card = m →
      IsCycleDecomposition K (greedyDecomp sel K hK) ∧
      (greedyDecomp sel K hK).card ≤ K.edgeFinset.card / 3 ∧
      greedyWork sel K hK ≤ K.edgeFinset.card ^ 2 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro K _ hK hm
      by_cases hne : K.edgeFinset.Nonempty
      · have hstep :
            greedyRun sel K hK =
              let v := sel.pickVertex K hne hK
              let C := (sel.pickCycle K hK v.1 v.2).1
              let G' : SimpleGraph V := removeCycle K C
              let res := greedyRun sel G' (even_degree_removeCycle hK C)
              (insert C (res.1.image (CycleOf.mapLe (removeCycle_le C))),
                bfsComponentWork K v.1 + res.2) := by
          rw [greedyRun]
          simp only [hne, ↓reduceDIte]
        set v := sel.pickVertex K hne hK
        set C := (sel.pickCycle K hK v.1 v.2).1
        set K' : SimpleGraph V := removeCycle K C
        have hK' : ∀ w : V, Even (K'.degree w) := even_degree_removeCycle hK C
        have hcard_drop : K'.edgeFinset.card + C.edges.card = K.edgeFinset.card :=
          card_edgeFinset_removeCycle C
        have h3 : 3 ≤ C.edges.card := C.three_le_card_edges
        have hlt : K'.edgeFinset.card < m := by omega
        obtain ⟨hdecomp', hcard', hwork'⟩ := ih K'.edgeFinset.card hlt K' hK' rfl
        have hH_eq : greedyDecomp sel K hK =
            insert C ((greedyDecomp sel K' hK').image (CycleOf.mapLe (removeCycle_le C))) := by
          unfold greedyDecomp
          rw [hstep]
        have hW_eq : greedyWork sel K hK = bfsComponentWork K v.1 + greedyWork sel K' hK' := by
          unfold greedyWork
          rw [hstep]
        let f : CycleOf K' → CycleOf K := CycleOf.mapLe (removeCycle_le C)
        have hdecomp : IsCycleDecomposition K (greedyDecomp sel K hK) := by
          rw [hH_eq, isCycleDecomposition_iff]
          refine ⟨?_, ?_⟩
          · rw [isCyclePacking_iff]
            intro C₁ h₁ C₂ h₂ hneC
            rw [Finset.mem_coe, Finset.mem_insert] at h₁ h₂
            have hdisj_C : ∀ D ∈ greedyDecomp sel K' hK', Disjoint C.edges (f D).edges := by
              intro D _
              rw [Finset.disjoint_left]
              intro e heC heD
              have heK' : e ∈ K'.edgeSet := D.edges_subset_edgeSet (by simpa [f] using heD)
              rw [edgeSet_removeCycle, Set.mem_sdiff] at heK'
              exact heK'.2 heC
            rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
            · exact (hneC rfl).elim
            · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h₂
              exact hdisj_C D hD
            · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h₁
              exact (hdisj_C D hD).symm
            · obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp h₁
              obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp h₂
              have hdisjD : Disjoint D₁.edges D₂.edges :=
                (isCyclePacking_iff.mp hdecomp'.packing) hD₁ hD₂ (fun h ↦ hneC (h ▸ rfl))
              simpa [Function.onFun, f] using hdisjD
          · ext e
            simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨D, rfl | ⟨D', _, rfl⟩, heD⟩
              · exact C.edges_subset_edgeSet heD
              · exact edgeSet_mono (removeCycle_le C)
                  (D'.edges_subset_edgeSet (by simpa [f] using heD))
            · intro heK
              by_cases heC : e ∈ C.edges
              · exact ⟨C, Or.inl rfl, heC⟩
              · have heK' : e ∈ K'.edgeSet := by
                  rw [edgeSet_removeCycle, Set.mem_sdiff]; exact ⟨heK, heC⟩
                rw [← hdecomp'.iUnion_eq, Set.mem_iUnion₂] at heK'
                obtain ⟨D', hD', heD'⟩ := heK'
                exact ⟨f D', Or.inr ⟨D', hD', rfl⟩, by simpa [f] using heD'⟩
        refine ⟨hdecomp, card_le_card_edgeFinset_div_three hdecomp.packing, ?_⟩
        rw [hW_eq]
        have hbfs_le : bfsComponentWork K v.1 ≤ 2 * K.edgeFinset.card :=
          bfsComponentWork_le_two_mul_card_edges hK v.2
        have hsub_le : K'.edgeFinset.card ≤ K.edgeFinset.card - 3 := by omega
        have hsq_le : K'.edgeFinset.card ^ 2 ≤ (K.edgeFinset.card - 3) ^ 2 :=
          Nat.pow_le_pow_left hsub_le 2
        have h3K : 3 ≤ K.edgeFinset.card := by omega
        have hnum : 2 * K.edgeFinset.card + (K.edgeFinset.card - 3) ^ 2 ≤
            K.edgeFinset.card ^ 2 := by
          zify [h3K]
          nlinarith
        omega
      · have hstep : greedyRun sel K hK = (∅, 0) := by
          rw [greedyRun]
          simp only [hne, ↓reduceDIte]
        have hemp : K.edgeFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hbot : K.edgeSet = ∅ := by
          ext e
          simp only [Set.mem_empty_iff_false, iff_false]
          intro he
          have : e ∈ K.edgeFinset := mem_edgeFinset.mpr he
          rw [hemp] at this
          exact Finset.notMem_empty e this
        refine ⟨?_, ?_, ?_⟩
        · unfold greedyDecomp
          rw [hstep, isCycleDecomposition_iff]
          exact ⟨by rw [isCyclePacking_iff]; simp, by simp [hbot]⟩
        · unfold greedyDecomp; rw [hstep]; simp
        · unfold greedyWork; rw [hstep]; simp
  exact hmain G.edgeFinset.card G hG rfl

/-- Corollary: Algorithm 2 (`GREEDY`) returns a valid cycle decomposition of every finite Eulerian
graph (`main.tex:496`). -/
theorem greedyDecomp_isCycleDecomposition_of_eulerian [Fintype V] [DecidableEq V]
    (sel : GreedySelector V) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasEulerianCircuit G) :
    IsCycleDecomposition G (greedyDecomp sel G hG.even_degree) :=
  (greedyRun_spec sel G hG.even_degree).1

end GreedyHeuristic

section ILPHeuristic

variable {V : Type*}

/-- Feasibility for the restricted ILP model used by `ILP-Heuristic` over a cycle subset
`C' ⊆ \mathcal{C}` (`main.tex:514`). -/
def IsRestrictedILPFeasible (G : SimpleGraph V) (C' : Finset (CycleOf G))
    (H : Finset (CycleOf G)) : Prop :=
  H ⊆ C' ∧ IsCyclePacking G H

/-- Optimality of a cycle packing `H` for the restricted ILP over `C' ⊆ \mathcal{C}`
(`main.tex:514-516`). -/
def IsRestrictedILPOptimal (G : SimpleGraph V) (C' : Finset (CycleOf G))
    (H : Finset (CycleOf G)) : Prop :=
  IsRestrictedILPFeasible G C' H ∧
    ∀ H' : Finset (CycleOf G), IsRestrictedILPFeasible G C' H' → H'.card ≤ H.card

/-- Characterization of restricted ILP feasibility. -/
theorem isRestrictedILPFeasible_iff {G : SimpleGraph V} {C' H : Finset (CycleOf G)} :
    IsRestrictedILPFeasible G C' H ↔ H ⊆ C' ∧ IsCyclePacking G H := by
  rfl

/-- Characterization of restricted ILP optimality. -/
theorem isRestrictedILPOptimal_iff {G : SimpleGraph V} {C' H : Finset (CycleOf G)} :
    IsRestrictedILPOptimal G C' H ↔
      IsRestrictedILPFeasible G C' H ∧
        ∀ H' : Finset (CycleOf G), IsRestrictedILPFeasible G C' H' → H'.card ≤ H.card := by
  rfl

/-- Every optimal solution to the restricted ILP is a cycle packing. -/
theorem IsRestrictedILPOptimal.packing {G : SimpleGraph V} {C' H : Finset (CycleOf G)}
    (hopt : IsRestrictedILPOptimal G C' H) : IsCyclePacking G H :=
  hopt.1.2

/-- Every finite cycle subset `C'` admits an optimal solution to the restricted ILP. -/
theorem exists_isRestrictedILPOptimal (G : SimpleGraph V) (C' : Finset (CycleOf G)) :
    ∃ H : Finset (CycleOf G), IsRestrictedILPOptimal G C' H := by
  classical
  let feas : Finset (Finset (CycleOf G)) := C'.powerset.filter (fun H ↦ IsCyclePacking G H)
  have hne : feas.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    rw [isCyclePacking_iff]; simp
  obtain ⟨H, hHmem, hHmax⟩ := Finset.exists_max_image feas Finset.card hne
  obtain ⟨hHsub, hHpack⟩ := Finset.mem_filter.mp hHmem
  refine ⟨H, ⟨Finset.mem_powerset.mp hHsub, hHpack⟩, fun H' hH' ↦ ?_⟩
  exact hHmax H' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH'.1, hH'.2⟩)

/-- **Section 4 (`main.tex:514-516`)**: if `C'` contains all cycles of `k` valid cycle
decompositions `H_1, ..., H_k` (e.g., `k` runs of `GREEDY`), then every optimal solution `H` of
the restricted ILP on `C'` is at least as large as the best of `H_1, ..., H_k`. -/
theorem restrictedILPOptimal_ge_best {G : SimpleGraph V} {C' : Finset (CycleOf G)} {k : ℕ}
    {Hs : Fin k → Finset (CycleOf G)}
    (hsub : ∀ j : Fin k, Hs j ⊆ C')
    (hdecomp : ∀ j : Fin k, IsCycleDecomposition G (Hs j))
    {H : Finset (CycleOf G)} (hopt : IsRestrictedILPOptimal G C' H) (j : Fin k) :
    (Hs j).card ≤ H.card :=
  hopt.2 (Hs j) ⟨hsub j, (hdecomp j).packing⟩

/-- **Section 4 (`main.tex:518`)**: post-processing step of `ILP-Heuristic` — given a feasible
cycle packing `H` of an even-degree graph `G`, run `GREEDY` on the residual graph
`removePacking G H` to obtain `H'` and return `H ∪ H'`. -/
noncomputable def ilpHeuristicPostProcess [Fintype V] [DecidableEq V] (sel : GreedySelector V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w))
    {H : Finset (CycleOf G)} (hH : IsCyclePacking G H) : Finset (CycleOf G) := by
  classical
  let G' : SimpleGraph V := removePacking G H
  let H' : Finset (CycleOf G') := greedyDecomp sel G' (even_degree_removePacking hG hH)
  exact H ∪ H'.image (CycleOf.mapLe (removePacking_le H))

/-- **Section 4 (`main.tex:518`)**: the post-processed `ILP-Heuristic` output `H ∪ H'` is always
a valid cycle decomposition of `G`, and satisfies `H.card ≤ (H ∪ H').card`. -/
theorem ilpHeuristicPostProcess_spec [Fintype V] [DecidableEq V] (sel : GreedySelector V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w))
    {H : Finset (CycleOf G)} (hH : IsCyclePacking G H) :
    IsCycleDecomposition G (ilpHeuristicPostProcess sel hG hH) ∧
    H.card ≤ (ilpHeuristicPostProcess sel hG hH).card := by
  classical
  unfold ilpHeuristicPostProcess
  set G' : SimpleGraph V := removePacking G H
  set H' : Finset (CycleOf G') := greedyDecomp sel G' (even_degree_removePacking hG hH)
  have hH'_decomp : IsCycleDecomposition G' H' :=
    (greedyRun_spec sel G' (even_degree_removePacking hG hH)).1
  let f : CycleOf G' → CycleOf G := CycleOf.mapLe (removePacking_le H)
  refine ⟨?_, Finset.card_le_card Finset.subset_union_left⟩
  rw [isCycleDecomposition_iff]
  refine ⟨?_, ?_⟩
  · rw [isCyclePacking_iff]
    intro C₁ h₁ C₂ h₂ hne
    rw [Finset.mem_coe, Finset.mem_union] at h₁ h₂
    have hdisj_cross : ∀ C ∈ H, ∀ D ∈ H', Disjoint C.edges (f D).edges := by
      intro C hC D _
      rw [Finset.disjoint_left]
      intro e heC heD
      have heG' : e ∈ G'.edgeSet := D.edges_subset_edgeSet (by simpa [f] using heD)
      rw [edgeSet_removePacking, Set.mem_sdiff] at heG'
      exact heG'.2 (Set.mem_iUnion₂.mpr ⟨C, hC, heC⟩)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (isCyclePacking_iff.mp hH) h₁ h₂ hne
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h₂
      exact hdisj_cross C₁ h₁ D hD
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h₁
      exact (hdisj_cross C₂ h₂ D hD).symm
    · obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp h₂
      have hdisjD : Disjoint D₁.edges D₂.edges :=
        (isCyclePacking_iff.mp hH'_decomp.packing) hD₁ hD₂ (fun h ↦ hne (h ▸ rfl))
      simpa [Function.onFun, f] using hdisjD
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨C, hC | ⟨D, _, rfl⟩, heC⟩
      · exact C.edges_subset_edgeSet heC
      · exact edgeSet_mono (removePacking_le H)
          (D.edges_subset_edgeSet (by simpa [f] using heC))
    · intro heG
      by_cases heH : e ∈ ⋃ C ∈ H, (C.edges : Set (Sym2 V))
      · rw [Set.mem_iUnion₂] at heH
        obtain ⟨C, hC, heC⟩ := heH
        exact ⟨C, Or.inl hC, heC⟩
      · have heG' : e ∈ G'.edgeSet := by
          rw [edgeSet_removePacking, Set.mem_sdiff]
          exact ⟨heG, heH⟩
        rw [← hH'_decomp.iUnion_eq, Set.mem_iUnion₂] at heG'
        obtain ⟨D, hD, heD⟩ := heG'
        exact ⟨f D, Or.inr ⟨D, hD, rfl⟩, by simpa [f] using heD⟩

/-- Every cycle in the initial packing `H` is retained by `ilpHeuristicPostProcess`. -/
theorem subset_ilpHeuristicPostProcess [Fintype V] [DecidableEq V] (sel : GreedySelector V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w))
    {H : Finset (CycleOf G)} (hH : IsCyclePacking G H) :
    H ⊆ ilpHeuristicPostProcess sel hG hH := by
  unfold ilpHeuristicPostProcess
  exact Finset.subset_union_left

/-- **Section 4 (`main.tex:518`)**: whenever the restricted ILP optimum `H` does not cover all
edges of `G`, `ilpHeuristicPostProcess` strictly increases the cardinality of the solution. -/
theorem card_lt_ilpHeuristicPostProcess_of_not_decomp [Fintype V] [DecidableEq V]
    (sel : GreedySelector V) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ∀ w : V, Even (G.degree w)) {H : Finset (CycleOf G)} (hH : IsCyclePacking G H)
    (hnot : ¬ IsCycleDecomposition G H) :
    H.card < (ilpHeuristicPostProcess sel hG hH).card := by
  have hspec := ilpHeuristicPostProcess_spec sel hG hH
  have hsub := subset_ilpHeuristicPostProcess sel hG hH
  by_contra! hle
  have heq : H = ilpHeuristicPostProcess sel hG hH := Finset.eq_of_subset_of_card_le hsub hle
  exact hnot (heq ▸ hspec.1)

/-- **Section 4 (`main.tex:516, 518`)**: combining the restricted ILP optimum over `k` `GREEDY`
decompositions with the `GREEDY` post-processing step yields a valid cycle decomposition of `G`
whose cardinality is at least the best of the `k` `GREEDY` decompositions. -/
theorem ilpHeuristicPostProcess_ge_best [Fintype V] [DecidableEq V] (sel : GreedySelector V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w))
    {C' : Finset (CycleOf G)} {k : ℕ} {Hs : Fin k → Finset (CycleOf G)}
    (hsub : ∀ j : Fin k, Hs j ⊆ C')
    (hdecomp : ∀ j : Fin k, IsCycleDecomposition G (Hs j))
    {H : Finset (CycleOf G)} (hopt : IsRestrictedILPOptimal G C' H) (j : Fin k) :
    (Hs j).card ≤ (ilpHeuristicPostProcess sel hG hopt.packing).card :=
  le_trans (restrictedILPOptimal_ge_best hsub hdecomp hopt j)
    (ilpHeuristicPostProcess_spec sel hG hopt.packing).2

end ILPHeuristic

end Papers.arxiv_2203_05446
