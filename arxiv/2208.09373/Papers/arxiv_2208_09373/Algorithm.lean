module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
public import Papers.arxiv_2208_09373.BellmanFord

import CslibFrontier.Algorithms.Lean.MaxFlow.Decomposition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness and $2\sqrt{2k}$-Approximation Guarantee of `minPowerKEDPAlgo`

Formalization of **Theorem `t2`** (`main.tex:138-140, 159-166`) of Zeev Nutov, *A
$2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint $st$-paths*
(`arXiv:2208.09373`).

Using the layered Bellman–Ford and minimum-hop backtracking invariants from
`Papers.arxiv_2208_09373.BellmanFord`, we prove that Successive Shortest Path (`sspFlow`)
maintains complementary slackness (`Cslib.Algorithms.Lean.MaxFlow.CostNetwork.CompSlackness`) and
antiparallel-freedom, hence produces a minimum-edge-cost $k$-$st$-edge-connected spanning subgraph
whose total power satisfies $p_c(F) \le 2\sqrt{2k} \cdot \mathrm{optPower}(I)$.

## Main definitions

* `instNetwork`, `instCostInt`, `flowNat`: bidirected unit-capacity cost network and Boolean-matrix
  flow interpretation associated with `I : MinPowerKEDPInstance`.

## Main results

* `sspFlow_correct`: on any valid instance with $s \ne t$, `sspFlow I` computes an
  antiparallel-free minimum-cost $k$-flow on the bidirected unit-capacity cost network.
* `minPowerKEDPAlgo_isApprox`: **Theorem `t2`** (approximation guarantee) — `minPowerKEDPAlgo` is a
  $2\sqrt{2k}$-approximation algorithm for `Min-Power k-EDP` (`main.tex:138-140, 159-166`).
-/

public section

namespace Papers.arxiv_2208_09373

open Cslib.Algorithms.Lean.MaxFlow Finset

/-! ### Part 1: Bidirected unit-capacity cost network and SSP invariant -/

/-- Bidirected unit-capacity flow network associated with `I` (when `s, t < n`). -/
def instNetwork (I : MinPowerKEDPInstance) (hs : I.s < I.numVerts)
    (ht : I.t < I.numVerts) : Network (Fin I.numVerts) where
  cap u v := if I.toGraph.Adj u v then 1 else 0
  s := ⟨I.s, hs⟩
  t := ⟨I.t, ht⟩

/-- Symmetric integer edge cost matrix on `Fin I.numVerts`. -/
def instCostInt (I : MinPowerKEDPInstance) (u v : Fin I.numVerts) : ℤ :=
  (findEdgeCost I u.val v.val : ℤ)

/-- Bit-matrix flow value (`0` or `1`) for `f : List Bool`. -/
def flowNat (n : ℕ) (f : List Bool) (u v : Fin n) : ℕ :=
  if flowGet n f u.val v.val then 1 else 0

/-- SSP invariant after `j` augmentations on `I` (with `s ≠ t`). -/
private def SSPInvariant (I : MinPowerKEDPInstance) (hs : I.s < I.numVerts)
    (ht : I.t < I.numVerts) (j : ℕ) (f : List Bool) : Prop :=
  f.length = I.numVerts * I.numVerts ∧
  (∀ u v : Fin I.numVerts, flowGet I.numVerts f u.val v.val = false ∨
    flowGet I.numVerts f v.val u.val = false) ∧
  ∃ (fl : (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) (j : ℤ)).Flow)
    (π : Fin I.numVerts → ℤ),
    (∀ u v : Fin I.numVerts, fl u v = flowNat I.numVerts f u v) ∧
    (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) (j : ℤ)).CompSlackness fl π

private theorem resWeight_reduced_nonneg {I : MinPowerKEDPInstance} {hs : I.s < I.numVerts}
    {ht : I.t < I.numVerts} {j : ℕ} {f : List Bool}
    {fl : (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) (j : ℤ)).Flow}
    {π : Fin I.numVerts → ℤ}
    (hfl : ∀ u v : Fin I.numVerts, fl u v = flowNat I.numVerts f u v)
    (hcs : (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) (j : ℤ)).CompSlackness
      fl π)
    (u v : Fin I.numVerts) (hav : resAvail I f u.val v.val = true) :
    0 ≤ resWeight I f u.val v.val + π u - π v := by
  obtain ⟨hadj, hfuv⟩ := (resAvail_eq_true_iff I f u.val v.val).mp hav
  by_cases hfvu : flowGet I.numVerts f v.val u.val = true
  · rw [resWeight_of_rev_true I f hfvu]
    have hpos : 0 < fl v u := by
      rw [hfl v u]; simp [flowNat, hfvu]
    have hle := hcs.2 v u hpos
    simp only [CostNetwork.ofNetwork, instCostInt] at hle
    rw [findEdgeCost_symm I u.val v.val]
    linarith
  · rw [resWeight_of_rev_false I f (Bool.eq_false_iff.mpr hfvu)]
    have hlt : fl u v < (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) (j : ℤ)).cap
        u v := by
      rw [hfl u v]
      have hadj' : I.toGraph.Adj u v := (I.toGraph_adj u v).mpr hadj
      simp [flowNat, hfuv, CostNetwork.ofNetwork, instNetwork, hadj']
    have hge := hcs.1 u v hlt
    simpa [CostNetwork.ofNetwork, instCostInt] using hge

private theorem card_undirectedCutEdges_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    (undirectedCutEdges G R).card =
      ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, if G.Adj u v then 1 else 0 := by
  classical
  symm
  rw [← Finset.sum_product', ← Finset.card_filter]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun e he ↦ ?_)
  · obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    exact mem_undirectedCutEdges.mpr ⟨hadj, Or.inl ⟨h1, (Finset.mem_sdiff.mp h2).2⟩⟩
  · obtain ⟨h1, -⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨h2, -⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp h1
    obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp h2
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact absurd (ha ▸ h1a) (Finset.mem_sdiff.mp h2b).2
  · induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy, hside⟩ := mem_undirectedCutEdges.mp he
      rcases hside with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact ⟨(x, y), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩, hxy⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩,
            G.symm.symm _ _ hxy⟩, Sym2.eq_swap⟩

/-- Under `SSPInvariant` with `j < I.k` on a valid instance (`s ≠ t`), `t` is reachable from `s`
in the effective residual network. -/
private theorem exists_effWalk_of_lt_k {I : MinPowerKEDPInstance} {hs : I.s < I.numVerts}
    {ht : I.t < I.numVerts}
    (hpaths : HasEdgeDisjointPaths I.toGraph ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k)
    {j : ℕ} (hjk : j < I.k) {f : List Bool}
    (hinv : SSPInvariant I hs ht j f) :
    ∃ p : List ℕ, IsEffWalk I f I.s I.t p := by
  classical
  obtain ⟨-, hanti, fl, -, hfl, -⟩ := hinv
  let R : Finset (Fin I.numVerts) :=
    Finset.univ.filter fun v ↦ ∃ p : List ℕ, IsEffWalk I f I.s v.val p
  by_contra hnot
  have hsR : (⟨I.s, hs⟩ : Fin I.numVerts) ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, [I.s], rfl, rfl, hs⟩
  have htR : (⟨I.t, ht⟩ : Fin I.numVerts) ∉ R := fun h ↦
    hnot (Finset.mem_filter.mp h).2
  have hcross_fwd : ∀ u ∈ R, ∀ v ∉ R, fl u v = if I.toGraph.Adj u v then 1 else 0 := by
    intro u hu v hv
    by_cases hadj : I.toGraph.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hfuv : flowGet I.numVerts f u.val v.val = true := by
        by_contra hf0
        have hfalse : flowGet I.numVerts f u.val v.val = false := Bool.eq_false_iff.mpr hf0
        have hav : resAvail I f u.val v.val = true :=
          (resAvail_eq_true_iff I f u.val v.val).mpr ⟨(I.toGraph_adj u v).mp hadj, hfalse⟩
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p ++ [v.val],
          isEffWalk_snoc hp hav v.isLt⟩)
      rw [hfl u v]
      simp [flowNat, hfuv]
    · simp only [hadj, ↓reduceIte]
      have hle := fl.le_cap u v
      simp only [CostNetwork.ofNetwork, instNetwork, hadj, ↓reduceIte] at hle
      omega
  have hcross_back : ∀ u ∈ R, ∀ v ∉ R, fl v u = 0 := by
    intro u hu v hv
    by_contra hpos
    have h1 : fl v u = 1 := by
      have hle := fl.le_cap v u
      have hcap1 : (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) (j : ℤ)).cap
          v u ≤ 1 := by
        simp only [CostNetwork.ofNetwork, instNetwork]; split_ifs <;> omega
      omega
    have hadj_vu : I.toGraph.Adj v u := by
      by_contra hna
      have hle := fl.le_cap v u
      simp only [CostNetwork.ofNetwork, instNetwork, hna, ↓reduceIte] at hle
      omega
    have hadj_uv : I.toGraph.Adj u v := I.toGraph.symm.symm v u hadj_vu
    have hfvu : flowGet I.numVerts f v.val u.val = true := by
      rw [hfl v u] at h1
      by_contra hf0
      simp [flowNat, Bool.eq_false_iff.mpr hf0] at h1
    have hfuv : flowGet I.numVerts f u.val v.val = false := by
      rcases hanti u v with h | h
      · exact h
      · rw [hfvu] at h; simp at h
    have hav : resAvail I f u.val v.val = true :=
      (resAvail_eq_true_iff I f u.val v.val).mpr ⟨(I.toGraph_adj u v).mp hadj_uv, hfuv⟩
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p ++ [v.val],
      isEffWalk_snoc hp hav v.isLt⟩)
  have hbal_sum : (∑ u ∈ R, (∑ v : Fin I.numVerts, (fl u v : ℤ))) -
      (∑ u ∈ R, (∑ v : Fin I.numVerts, (fl v u : ℤ))) = (j : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ u ∈ R, ((∑ v : Fin I.numVerts, (fl u v : ℤ)) - ∑ v : Fin I.numVerts, (fl v u : ℤ))
        = ∑ u ∈ R, ((if u = ⟨I.s, hs⟩ then (j : ℤ) else 0) -
            (if u = ⟨I.t, ht⟩ then (j : ℤ) else 0)) :=
          Finset.sum_congr rfl fun u _ ↦ fl.balance_eq u
      _ = (∑ u ∈ R, if u = ⟨I.s, hs⟩ then (j : ℤ) else 0) -
          (∑ u ∈ R, if u = ⟨I.t, ht⟩ then (j : ℤ) else 0) := Finset.sum_sub_distrib _ _
      _ = (j : ℤ) - 0 := by simp [hsR, htR]
      _ = (j : ℤ) := sub_zero _
  have hsplit_out : ∑ u ∈ R, ∑ v : Fin I.numVerts, (fl u v : ℤ) =
      (∑ u ∈ R, ∑ v ∈ R, (fl u v : ℤ)) + ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, (fl u v : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ R)]
  have hsplit_in : ∑ u ∈ R, ∑ v : Fin I.numVerts, (fl v u : ℤ) =
      (∑ u ∈ R, ∑ v ∈ R, (fl v u : ℤ)) + ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, (fl v u : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ R)]
  have hback0 : ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, (fl v u : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    simp [hcross_back u hu v (Finset.mem_sdiff.mp hv).2]
  have hswap : ∑ u ∈ R, ∑ v ∈ R, (fl v u : ℤ) = ∑ u ∈ R, ∑ v ∈ R, (fl u v : ℤ) :=
    Finset.sum_comm
  have hcut_eq_j : (∑ u ∈ R, ∑ v ∈ Finset.univ \ R,
      if I.toGraph.Adj u v then (1 : ℕ) else 0) = j := by
    have hcast : ((∑ u ∈ R, ∑ v ∈ Finset.univ \ R,
        if I.toGraph.Adj u v then (1 : ℕ) else 0 : ℕ) : ℤ) = (j : ℤ) := by
      rw [Nat.cast_sum]
      have hcongr : ∑ u ∈ R, ((∑ v ∈ Finset.univ \ R,
          if I.toGraph.Adj u v then (1 : ℕ) else 0 : ℕ) : ℤ) =
          ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, (fl u v : ℤ) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [hcross_fwd u hu v (Finset.mem_sdiff.mp hv).2]
      rw [hcongr]
      linarith
    exact Int.ofNat.inj hcast
  have hcut_card := card_undirectedCutEdges_eq_sum I.toGraph R
  have hge := hpaths.card_le_cut hsR htR
  omega

private theorem sspInvariant_zero (I : MinPowerKEDPInstance) (hs : I.s < I.numVerts)
    (ht : I.t < I.numVerts) :
    SSPInvariant I hs ht 0 (List.replicate (I.numVerts * I.numVerts) false) := by
  refine ⟨List.length_replicate, fun u v ↦ Or.inl (flowGet_replicate_false _ _ _), ?_⟩
  let M0 := CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) 0
  let fl0 : M0.Flow := CostNetwork.Flow.zero M0 (fun v ↦ by simp [M0, CostNetwork.ofNetwork])
  refine ⟨fl0, fun _ ↦ 0, fun u v ↦ ?_, ?_⟩
  · simp [fl0, CostNetwork.Flow.zero, flowNat, flowGet_replicate_false]
  · refine ⟨fun u v _ ↦ ?_, fun u v hpos ↦ by simp [fl0, CostNetwork.Flow.zero] at hpos⟩
    simp [CostNetwork.ofNetwork, instCostInt]

private theorem not_both_dir_mem_zip_tail {α : Type*} {p : List α} (hnd : p.Nodup) {u v : α}
    (h1 : (u, v) ∈ p.zip p.tail) (h2 : (v, u) ∈ p.zip p.tail) : False := by
  have hpath : ∀ q : List α, pathArcs q = q.zip q.tail := fun q ↦ by
    induction q with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest' => simp [pathArcs_cons_cons, ih]
  rw [← hpath] at h1 h2
  exact not_swap_mem_pathArcs hnd h1 h2

private theorem sum_zip_tail_sign {n : ℕ} {s t : Fin n} {p : List ℕ}
    (hnd : p.Nodup) (hhead : p.head? = some s.val) (hlast : p.getLast? = some t.val)
    (hlt : ∀ x ∈ p, x < n) (x : Fin n) :
    (∑ w : Fin n, if (x.val, w.val) ∈ p.zip p.tail then (1 : ℤ) else 0) -
      (∑ u : Fin n, if (u.val, x.val) ∈ p.zip p.tail then (1 : ℤ) else 0) =
      (if x = s then (1 : ℤ) else 0) - (if x = t then (1 : ℤ) else 0) := by
  let q : List (Fin n) := p.pmap (fun a ha ↦ ⟨a, ha⟩) hlt
  have hq_nd : q.Nodup := List.Nodup.pmap (fun _ _ _ _ h ↦ congrArg Fin.val h) hnd
  have hq_head : q.head? = some s := by
    cases p with
    | nil => simp at hhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [q, List.pmap, List.head?_cons, Option.some.injEq]
      exact Fin.ext hhead
  have hq_last : q.getLast? = some t := by
    cases p with
    | nil => simp at hlast
    | cons a rest =>
      have hne : q ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a rest), Option.some.injEq] at hlast
      refine Fin.ext ?_
      have hmap : q.map Fin.val = a :: rest := by
        simp [q, List.map_pmap]
      have h1 : (q.getLast hne).val = (q.map Fin.val).getLast (by simp [hmap]) := by
        rw [List.getLast_map]
      rw [h1]
      simpa [hmap] using hlast
  have hmem_iff : ∀ u v : Fin n, (u.val, v.val) ∈ p.zip p.tail ↔ (u, v) ∈ pathArcs q := by
    have haux : ∀ (r : List ℕ) (hr : ∀ z ∈ r, z < n) (u v : Fin n),
        (u.val, v.val) ∈ r.zip r.tail ↔
          (u, v) ∈ pathArcs (r.pmap (fun z hz ↦ (⟨z, hz⟩ : Fin n)) hr) := by
      intro r
      induction r with
      | nil => intro _ _ _; simp
      | cons a rest ihr =>
        intro hr u v
        cases rest with
        | nil => simp
        | cons b rest' =>
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, List.pmap,
            pathArcs_cons_cons]
          have h1 : (u.val = a ∧ v.val = b) ↔
              (u = ⟨a, hr a List.mem_cons_self⟩ ∧
               v = ⟨b, hr b (List.mem_cons_of_mem a List.mem_cons_self)⟩) := by
            simp [Fin.ext_iff]
          have ih := ihr (fun z hz ↦ hr z (List.mem_cons_of_mem a hz)) u v
          simp only [List.tail_cons, List.pmap] at ih
          rw [h1, ih]
    exact haux p hlt
  simp_rw [hmem_iff]
  rw [← Finset.sum_sub_distrib]
  simpa [eq_comm] using sum_pathArcs_sign hq_nd hq_head hq_last x

/-- Inductive step of Successive Shortest Path. -/
private theorem sspInvariant_step {I : MinPowerKEDPInstance} {hs : I.s < I.numVerts}
    {ht : I.t < I.numVerts}
    (hpaths : HasEdgeDisjointPaths I.toGraph ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k)
    {j : ℕ} (hjk : j < I.k) {f : List Bool}
    (hinv : SSPInvariant I hs ht j f) :
    SSPInvariant I hs ht (j + 1) (sspAugmentStep I f) := by
  classical
  have hn_pos : 0 < I.numVerts := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  obtain ⟨hflen, hanti, fl, π, hfl, hcs⟩ := hinv
  have hπ_nonneg : ∀ u v : Fin I.numVerts, resAvail I f u.val v.val = true →
      0 ≤ resWeight I f u.val v.val + π u - π v :=
    resWeight_reduced_nonneg hfl hcs
  -- Step 1: `t` is reachable in `R_f`, so `dpAt (n - 1) t = some dStar`.
  obtain ⟨p_reach, hp_reach⟩ := exists_effWalk_of_lt_k hpaths hjk
    ⟨hflen, hanti, fl, π, hfl, hcs⟩
  obtain ⟨p_nd, hp_nd, hnd_p, -, -, -⟩ := exists_nodup_effWalk_le π hπ_nonneg hp_reach
  have hplen_le : p_nd.length ≤ (I.numVerts - 1) + 1 := by
    have := nodup_effWalk_length_le hp_nd hnd_p
    omega
  have hcomp_t := dpAt_complete hs hp_nd (I.numVerts - 1) hplen_le
  cases hdStar : dpAt I f (I.numVerts - 1) I.t with
  | none => rw [hdStar] at hcomp_t; exact hcomp_t.elim
  | some dStar =>
    -- Step 2: `j0` is the smallest layer `< n` achieving `dpAt j0 t = some dStar`.
    set lay := bellmanFordLayers I f
    have hlay_last : (lay.getD (I.numVerts - 1) []).getD I.t none = some dStar := by
      dsimp [lay]
      rw [bellmanFordLayers_getD I f (by omega)]
      exact hdStar
    set jPred : ℕ → Bool := fun r ↦
      ((lay.getD r []).getD I.t none).elim false (fun d ↦ decide (d = dStar))
    have hj_ex : ∃ r ∈ List.range I.numVerts, jPred r = true := by
      refine ⟨I.numVerts - 1, List.mem_range.mpr (by omega), ?_⟩
      dsimp only [jPred]
      rw [hlay_last]
      simp
    obtain ⟨j0, hj0_find⟩ : ∃ j0, (List.range I.numVerts).find? jPred = some j0 := by
      cases hf : (List.range I.numVerts).find? jPred with
      | none =>
        obtain ⟨r, hr, hpr⟩ := hj_ex
        exact absurd (List.find?_eq_none.mp hf r hr) (by simp [hpr])
      | some j0 => exact ⟨j0, rfl⟩
    have hj0_lt : j0 < I.numVerts := List.mem_range.mp (List.mem_of_find?_eq_some hj0_find)
    have hj0_dp : dpAt I f j0 I.t = some dStar := by
      have hp := List.find?_some hj0_find
      dsimp only [jPred] at hp
      rw [bellmanFordLayers_getD I f hj0_lt] at hp
      cases hd0 : dpAt I f j0 I.t with
      | none =>
        rw [dpAt_eq_getD] at hd0; rw [hd0] at hp; simp at hp
      | some d0 =>
        rw [dpAt_eq_getD] at hd0; rw [hd0] at hp
        rw [of_decide_eq_true hp]
    have hj0_min : ∀ j' < j0, ∀ d', dpAt I f j' I.t = some d' → dStar < d' := by
      intro j' hj' d' hd'
      have hant := dpAt_antitone I f (show j' ≤ I.numVerts - 1 by omega) ht
      rw [hdStar, hd'] at hant
      have hne : d' ≠ dStar := by
        intro heq
        subst heq
        obtain ⟨as, bs, hrange, hnot⟩ := (List.find?_eq_some_iff_append.mp hj0_find).2
        have hlt_j' : j' ∈ as := by
          have hj'_mem : j' ∈ List.range I.numVerts := List.mem_range.mpr (by omega)
          rw [hrange] at hj'_mem
          rcases List.mem_append.mp hj'_mem with ha | hb
          · exact ha
          · exfalso
            have hsorted : (List.range I.numVerts).Pairwise (· < ·) := List.pairwise_lt_range
            rw [hrange] at hsorted
            rcases List.mem_cons.mp hb with rfl | hb'
            · omega
            · have := (List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1).1 j' hb'
              omega
        have hfalse := hnot j' hlt_j'
        dsimp only [jPred] at hfalse
        rw [bellmanFordLayers_getD I f (by omega)] at hfalse
        rw [dpAt_eq_getD] at hd'
        rw [hd'] at hfalse
        simp at hfalse
      rw [optLe_some_some] at hant
      omega
    -- Step 3: Backtrack the minimum-hop shortest walk `p` of length `j0 + 1` and weight `dStar`.
    obtain ⟨p, hp_walk, hp_len, hp_wt, hp_zip⟩ :=
      backtrack_spec hs j0 I.t dStar [] hj0_lt ht hj0_dp hj0_min
    have hp_nodup : p.Nodup := by
      by_contra hnot_nd
      obtain ⟨q, hq_walk, -, hq_wt, -, hq_lt⟩ := exists_nodup_effWalk_le π hπ_nonneg hp_walk
      have hlt_len : q.length < j0 + 1 := hp_len ▸ hq_lt hnot_nd
      have hq_pos : 1 ≤ q.length := by
        cases q with
        | nil => exact hq_walk.elim
        | cons _ _ => simp
      have hcomp_q := dpAt_complete hs hq_walk (q.length - 1) (by omega)
      cases hdq : dpAt I f (q.length - 1) I.t with
      | none => rw [hdq] at hcomp_q; exact hcomp_q.elim
      | some dq =>
        rw [hdq] at hcomp_q
        have hlt_d := hj0_min (q.length - 1) (by omega) dq hdq
        rw [optLe_some_some] at hcomp_q
        linarith
    -- Step 4: Identify `sspAugmentStep I f = augmentFlow I.numVerts f (p.zip p.tail)`.
    have haug_eq : sspAugmentStep I f = augmentFlow I.numVerts f (p.zip p.tail) := by
      rw [sspAugmentStep_eq_augmentFlow ht hlay_last hj0_find, hp_zip, List.append_nil]
    rw [haug_eq]
    set path := p.zip p.tail
    set f' := augmentFlow I.numVerts f path
    have hpath_avail : ∀ e ∈ path, resAvail I f e.1 e.2 = true := by
      have haux : ∀ {u v : ℕ} (q : List ℕ), IsEffWalk I f u v q →
          ∀ e ∈ q.zip q.tail, resAvail I f e.1 e.2 = true := by
        intro u v q
        induction q generalizing u with
        | nil => intro h; exact h.elim
        | cons x rest ihq =>
          cases rest with
          | nil => intro _ _ he; simp at he
          | cons y rest' =>
            rintro ⟨_, _, hxy, hrest⟩ e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact hxy
            · exact ihq hrest e he'
      exact haux p hp_walk
    have hpath_any : ∀ u v : ℕ,
        path.any (fun e ↦ e.1 == u && e.2 == v) = true ↔ (u, v) ∈ path := by
      intro u v
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨e, he, h1, h2⟩ ↦ by rwa [← h1, ← h2], fun h ↦ ⟨(u, v), h, rfl, rfl⟩⟩
    -- Step 5: Verify length, antiparallel-freedom, and flow feasibility of `f'`.
    have hf'_len : f'.length = I.numVerts * I.numVerts := length_augmentFlow _ _ _
    have hf'_anti : ∀ u v : Fin I.numVerts,
        flowGet I.numVerts f' u.val v.val = false ∨
        flowGet I.numVerts f' v.val u.val = false := by
      intro u v
      rw [flowGet_augmentFlow f path u.isLt v.isLt, flowGet_augmentFlow f path v.isLt u.isLt]
      by_cases h1 : (u.val, v.val) ∈ path
      · have h2 : (v.val, u.val) ∉ path := fun h2 ↦ not_both_dir_mem_zip_tail hp_nodup h1 h2
        have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = true :=
          (hpath_any u.val v.val).mpr h1
        have hb2 : path.any (fun e ↦ e.1 == v.val && e.2 == u.val) = false :=
          Bool.eq_false_iff.mpr fun h ↦ h2 ((hpath_any v.val u.val).mp h)
        simp [hb1, hb2]
      · by_cases h2 : (v.val, u.val) ∈ path
        · have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = false :=
            Bool.eq_false_iff.mpr fun h ↦ h1 ((hpath_any u.val v.val).mp h)
          have hb2 : path.any (fun e ↦ e.1 == v.val && e.2 == u.val) = true :=
            (hpath_any v.val u.val).mpr h2
          simp [hb1, hb2]
        · have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = false :=
            Bool.eq_false_iff.mpr fun h ↦ h1 ((hpath_any u.val v.val).mp h)
          have hb2 : path.any (fun e ↦ e.1 == v.val && e.2 == u.val) = false :=
            Bool.eq_false_iff.mpr fun h ↦ h2 ((hpath_any v.val u.val).mp h)
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
          exact hanti u v
    have hdiff_pair : ∀ u v : Fin I.numVerts,
        ((flowNat I.numVerts f' u v : ℤ) - (flowNat I.numVerts f' v u : ℤ)) -
          ((flowNat I.numVerts f u v : ℤ) - (flowNat I.numVerts f v u : ℤ)) =
        (if (u.val, v.val) ∈ path then (1 : ℤ) else 0) -
          (if (v.val, u.val) ∈ path then (1 : ℤ) else 0) := by
      intro u v
      simp only [flowNat]
      rw [flowGet_augmentFlow f path u.isLt v.isLt, flowGet_augmentFlow f path v.isLt u.isLt]
      by_cases h1 : (u.val, v.val) ∈ path
      · have h2 : (v.val, u.val) ∉ path := fun h2 ↦ not_both_dir_mem_zip_tail hp_nodup h1 h2
        have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = true :=
          (hpath_any u.val v.val).mpr h1
        have hb2 : path.any (fun e ↦ e.1 == v.val && e.2 == u.val) = false :=
          Bool.eq_false_iff.mpr fun h ↦ h2 ((hpath_any v.val u.val).mp h)
        have hfuv : flowGet I.numVerts f u.val v.val = false :=
          ((resAvail_eq_true_iff I f u.val v.val).mp (hpath_avail (u.val, v.val) h1)).2
        cases hfvu : flowGet I.numVerts f v.val u.val <;>
          simp [h1, h2, hb1, hb2, hfuv]
      · by_cases h2 : (v.val, u.val) ∈ path
        · have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = false :=
            Bool.eq_false_iff.mpr fun h ↦ h1 ((hpath_any u.val v.val).mp h)
          have hb2 : path.any (fun e ↦ e.1 == v.val && e.2 == u.val) = true :=
            (hpath_any v.val u.val).mpr h2
          have hfvu : flowGet I.numVerts f v.val u.val = false :=
            ((resAvail_eq_true_iff I f v.val u.val).mp (hpath_avail (v.val, u.val) h2)).2
          cases hfuv : flowGet I.numVerts f u.val v.val <;>
            simp [h1, h2, hb1, hb2, hfvu]
        · have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = false :=
            Bool.eq_false_iff.mpr fun h ↦ h1 ((hpath_any u.val v.val).mp h)
          have hb2 : path.any (fun e ↦ e.1 == v.val && e.2 == u.val) = false :=
            Bool.eq_false_iff.mpr fun h ↦ h2 ((hpath_any v.val u.val).mp h)
          simp [h1, h2, hb1, hb2]
    let M' := CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) ((j + 1 : ℕ) : ℤ)
    let fl' : M'.Flow :=
      { toFun := flowNat I.numVerts f'
        le_cap := fun u v ↦ by
          dsimp [M', CostNetwork.ofNetwork, instNetwork, flowNat]
          by_cases hadj : I.toGraph.Adj u v
          · simp only [hadj, ↓reduceIte]
            split_ifs <;> omega
          · simp only [hadj, ↓reduceIte]
            have hf'0 : flowGet I.numVerts f' u.val v.val = false := by
              rw [flowGet_augmentFlow f path u.isLt v.isLt]
              split_ifs with h1 h2
              · exfalso
                have hav := hpath_avail (u.val, v.val) ((hpath_any u.val v.val).mp h1)
                exact hadj ((I.toGraph_adj u v).mpr
                  ((resAvail_eq_true_iff I f u.val v.val).mp hav).1)
              · rfl
              · have hle := fl.le_cap u v
                rw [hfl u v] at hle
                simp only [CostNetwork.ofNetwork, instNetwork, hadj, ↓reduceIte, flowNat] at hle
                by_contra ht'
                have ht1 : flowGet I.numVerts f u.val v.val = true :=
                  Bool.eq_true_of_not_eq_false ht'
                simp [ht1] at hle
            simp only [hf'0, Bool.false_eq_true, ↓reduceIte]
            exact le_rfl
        balance_eq := fun x ↦ by
          have hsum_diff :
              (∑ w : Fin I.numVerts,
                (((flowNat I.numVerts f' x w : ℤ) - (flowNat I.numVerts f' w x : ℤ)) -
                  ((flowNat I.numVerts f x w : ℤ) - (flowNat I.numVerts f w x : ℤ)))) =
              ∑ w : Fin I.numVerts,
                ((if (x.val, w.val) ∈ path then (1 : ℤ) else 0) -
                  if (w.val, x.val) ∈ path then (1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun w _ ↦ hdiff_pair x w
          simp only [Finset.sum_sub_distrib] at hsum_diff
          have hbal_fl := fl.balance_eq x
          simp only [hfl, CostNetwork.ofNetwork, instNetwork] at hbal_fl
          have hsign := sum_zip_tail_sign (s := ⟨I.s, hs⟩) (t := ⟨I.t, ht⟩) hp_nodup
            (isEffWalk_head hp_walk) (isEffWalk_getLast hp_walk) (isEffWalk_mem_lt hp_walk) x
          have hsign' :
              (∑ w : Fin I.numVerts, (if (x.val, w.val) ∈ path then (1 : ℤ) else 0)) -
                (∑ u : Fin I.numVerts, (if (u.val, x.val) ∈ path then (1 : ℤ) else 0)) =
                (if x = ⟨I.s, hs⟩ then (1 : ℤ) else 0) - (if x = ⟨I.t, ht⟩ then 1 else 0) := by
            convert hsign
          simp only [M', CostNetwork.ofNetwork, instNetwork, Nat.cast_add, Nat.cast_one]
          rw [hbal_fl, hsign'] at hsum_diff
          by_cases hxs : x = ⟨I.s, hs⟩
          · by_cases hxt : x = ⟨I.t, ht⟩
            · have hst' : (⟨I.s, hs⟩ : Fin I.numVerts) = ⟨I.t, ht⟩ := hxs.symm.trans hxt
              simp only [hxs, hst', ↓reduceIte] at hsum_diff ⊢; linarith
            · have hst' : (⟨I.s, hs⟩ : Fin I.numVerts) ≠ ⟨I.t, ht⟩ := hxs ▸ hxt
              simp only [hxs, hst', ↓reduceIte] at hsum_diff ⊢; linarith
          · by_cases hxt : x = ⟨I.t, ht⟩
            · have hst' : (⟨I.t, ht⟩ : Fin I.numVerts) ≠ ⟨I.s, hs⟩ := hxt ▸ hxs
              simp only [hxt, hst', ↓reduceIte] at hsum_diff ⊢; linarith
            · simp only [hxs, hxt, ↓reduceIte] at hsum_diff ⊢; linarith }
    -- Step 6: Construct updated complementary-slackness potential `π'`.
    have htri : ∀ u v : Fin I.numVerts, resAvail I f u.val v.val = true →
        ∀ du : ℤ, dpAt I f (I.numVerts - 1) u.val = some du →
        ∃ dv : ℤ, dpAt I f (I.numVerts - 1) v.val = some dv ∧
          dv ≤ du + resWeight I f u.val v.val := by
      intro u v hav du hdu
      obtain ⟨pu, hpu, -, hpu_wt⟩ := dpAt_sound hs (I.numVerts - 1) u.isLt hdu
      have hpv := isEffWalk_snoc hpu hav v.isLt
      obtain ⟨qv, hqv, hqv_nd, hqv_wt, -, -⟩ := exists_nodup_effWalk_le π hπ_nonneg hpv
      have hqv_len : qv.length ≤ (I.numVerts - 1) + 1 := by
        have := nodup_effWalk_length_le hqv hqv_nd
        omega
      have hcv := dpAt_complete hs hqv (I.numVerts - 1) hqv_len
      cases hdv : dpAt I f (I.numVerts - 1) v.val with
      | none => rw [hdv] at hcv; exact hcv.elim
      | some dv =>
        rw [hdv] at hcv
        rw [optLe_some_some] at hcv
        rw [effWalkWeight_snoc hpu hav v.isLt, hpu_wt] at hqv_wt
        exact ⟨dv, rfl, le_trans hcv hqv_wt⟩
    have hpath_tight : ∀ u v : Fin I.numVerts, (u.val, v.val) ∈ path →
        ∃ du dv : ℤ, dpAt I f (I.numVerts - 1) u.val = some du ∧
          dpAt I f (I.numVerts - 1) v.val = some dv ∧
          dv = du + resWeight I f u.val v.val := by
      have hpref_opt : ∀ {w : ℕ} (L₁ L₂ : List ℕ),
          p = L₁ ++ w :: L₂ →
          ∃ dw : ℤ, dpAt I f (I.numVerts - 1) w = some dw ∧
            dw = effWalkWeight I f (L₁ ++ [w]) := by
        intro w L₁ L₂ hp_split
        obtain ⟨hw1, hw2, hwt⟩ := isEffWalk_split_mid L₁ L₂ w (hp_split ▸ hp_walk)
        have h1_nd : (L₁ ++ [w]).Nodup := by
          have hsub : List.Sublist (L₁ ++ [w]) p := by
            rw [hp_split]
            exact List.Sublist.append_left (List.Sublist.cons_cons w (List.nil_sublist L₂)) L₁
          exact hp_nodup.sublist hsub
        have h1_len : (L₁ ++ [w]).length ≤ (I.numVerts - 1) + 1 := by
          have := nodup_effWalk_length_le hw1 h1_nd
          omega
        have hc1 := dpAt_complete hs hw1 (I.numVerts - 1) h1_len
        cases hdw : dpAt I f (I.numVerts - 1) w with
        | none => rw [hdw] at hc1; exact hc1.elim
        | some dw =>
          rw [hdw] at hc1
          rw [optLe_some_some] at hc1
          obtain ⟨qw, hqw, -, hqw_wt⟩ := dpAt_sound hs (I.numVerts - 1) (isEffWalk_end_lt hw1) hdw
          have hcomb := isEffWalk_append hqw hw2
          obtain ⟨qt, hqt, hqt_nd, hqt_wt, -, -⟩ := exists_nodup_effWalk_le π hπ_nonneg hcomb
          have hqt_len : qt.length ≤ (I.numVerts - 1) + 1 := by
            have := nodup_effWalk_length_le hqt hqt_nd
            omega
          have hct := dpAt_complete hs hqt (I.numVerts - 1) hqt_len
          rw [hdStar] at hct
          rw [optLe_some_some] at hct
          have hcomb_wt := effWalkWeight_append hqw hw2
          have hp_wt' : effWalkWeight I f (L₁ ++ w :: L₂) = dStar := by
            rw [← hp_split, hp_wt]
          exact ⟨dw, rfl, by linarith⟩
      intro u v huv
      have hsplit_pair : ∀ {a b : ℕ} (q : List ℕ), (a, b) ∈ q.zip q.tail →
          ∃ L₁ L₂ : List ℕ, q = L₁ ++ a :: b :: L₂ := by
        intro a b q
        induction q with
        | nil => simp
        | cons x rest ihq =>
          cases rest with
          | nil => simp
          | cons y rest' =>
            intro hmem
            rcases List.mem_cons.mp hmem with heq | hmem'
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨[], rest', rfl⟩
            · obtain ⟨L₁, L₂, hEq⟩ := ihq hmem'
              exact ⟨x :: L₁, L₂, by simp [hEq]⟩
      obtain ⟨L₁, L₂, hp_sp⟩ := hsplit_pair p huv
      obtain ⟨du, hdu, hdu_wt⟩ := hpref_opt L₁ (v.val :: L₂) hp_sp
      obtain ⟨dv, hdv, hdv_wt⟩ :=
        hpref_opt (L₁ ++ [u.val]) L₂ (by simpa [List.append_assoc] using hp_sp)
      have hpref_u := (isEffWalk_split_mid L₁ (v.val :: L₂) u.val (hp_sp ▸ hp_walk)).1
      have hwt_step := effWalkWeight_snoc hpref_u (hpath_avail (u.val, v.val) huv) v.isLt
      exact ⟨du, dv, hdu, hdv, by linarith⟩
    let M_big : ℤ := (Finset.univ : Finset (Fin I.numVerts)).sup'
      ⟨⟨I.s, hs⟩, Finset.mem_univ _⟩
      fun v ↦ match dpAt I f (I.numVerts - 1) v.val with
        | some dv => dv - π v
        | none => 0
    have hM_big : ∀ v : Fin I.numVerts, ∀ dv : ℤ,
        dpAt I f (I.numVerts - 1) v.val = some dv → dv - π v ≤ M_big := by
      intro v dv hdv
      have hle := Finset.le_sup' (f := fun x : Fin I.numVerts ↦
        match dpAt I f (I.numVerts - 1) x.val with
        | some dx => dx - π x
        | none => 0) (Finset.mem_univ v)
      simpa [hdv] using hle
    let π' : Fin I.numVerts → ℤ := fun v ↦
      match dpAt I f (I.numVerts - 1) v.val with
      | some dv => dv
      | none => π v + M_big
    have hcs' : M'.CompSlackness fl' π' := by
      constructor
      · intro u v hlt
        have hadj : I.toGraph.Adj u v := by
          by_contra hna
          simp only [M', CostNetwork.ofNetwork, instNetwork, hna, ↓reduceIte] at hlt
          omega
        have hf'uv : flowGet I.numVerts f' u.val v.val = false := by
          dsimp [fl', flowNat] at hlt
          by_contra ht'
          simp [Bool.eq_true_of_not_eq_false ht', M', CostNetwork.ofNetwork,
            instNetwork, hadj] at hlt
        simp only [M', CostNetwork.ofNetwork, instCostInt]
        by_cases hfuv : flowGet I.numVerts f u.val v.val = true
        · have hvu_path : (v.val, u.val) ∈ path := by
            rw [flowGet_augmentFlow f path u.isLt v.isLt] at hf'uv
            by_contra hnot_vu
            have hb2 : path.any (fun e ↦ e.1 == v.val && e.2 == u.val) = false :=
              Bool.eq_false_iff.mpr fun h ↦ hnot_vu ((hpath_any v.val u.val).mp h)
            have hnot_uv : (u.val, v.val) ∉ path := fun h ↦ by
              have h0 :=
                ((resAvail_eq_true_iff I f u.val v.val).mp (hpath_avail (u.val, v.val) h)).2
              simp [hfuv] at h0
            have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = false :=
              Bool.eq_false_iff.mpr fun h ↦ hnot_uv ((hpath_any u.val v.val).mp h)
            simp [hb1, hb2, hfuv] at hf'uv
          obtain ⟨dv, du, hdv, hdu, htight⟩ := hpath_tight v u hvu_path
          have hwt_vu : resWeight I f v.val u.val = -(findEdgeCost I u.val v.val : ℤ) := by
            rw [resWeight_of_rev_true I f hfuv, findEdgeCost_symm I v.val u.val]
          simp only [π', hdu, hdv]
          linarith
        · have hfuv0 : flowGet I.numVerts f u.val v.val = false := Bool.eq_false_iff.mpr hfuv
          have hav : resAvail I f u.val v.val = true :=
            (resAvail_eq_true_iff I f u.val v.val).mpr ⟨(I.toGraph_adj u v).mp hadj, hfuv0⟩
          have hres_le : resWeight I f u.val v.val ≤ (findEdgeCost I u.val v.val : ℤ) :=
            resWeight_le_findEdgeCost I f u.val v.val
          cases hdu : dpAt I f (I.numVerts - 1) u.val with
          | some du =>
            obtain ⟨dv, hdv, hle⟩ := htri u v hav du hdu
            simp only [π', hdu, hdv]
            linarith
          | none =>
            have hfl_lt : fl u v < (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I)
                (j : ℤ)).cap u v := by
              rw [hfl u v]; simp [flowNat, hfuv0, CostNetwork.ofNetwork, instNetwork, hadj]
            have hcs_uv := hcs.1 u v hfl_lt
            simp only [CostNetwork.ofNetwork, instCostInt] at hcs_uv
            cases hdv : dpAt I f (I.numVerts - 1) v.val with
            | some dv =>
              have hmb := hM_big v dv hdv
              simp only [π', hdu, hdv]
              linarith
            | none =>
              simp only [π', hdu, hdv]
              linarith
      · intro u v hpos
        have hf'uv : flowGet I.numVerts f' u.val v.val = true := by
          dsimp [fl', flowNat] at hpos
          by_contra hf0
          simp [Bool.eq_false_iff.mpr hf0] at hpos
        simp only [M', CostNetwork.ofNetwork, instCostInt]
        by_cases hfuv : flowGet I.numVerts f u.val v.val = true
        · have hadj_uv : I.toGraph.Adj u v := by
            have hle := fl.le_cap u v
            rw [hfl u v] at hle
            by_contra hna
            simp [flowNat, hfuv, CostNetwork.ofNetwork, instNetwork, hna] at hle
          have hadj_vu : I.toGraph.Adj v u := I.toGraph.symm.symm u v hadj_uv
          have hfvu0 : flowGet I.numVerts f v.val u.val = false := by
            rcases hanti u v with h | h
            · rw [hfuv] at h; simp at h
            · exact h
          have hav : resAvail I f v.val u.val = true :=
            (resAvail_eq_true_iff I f v.val u.val).mpr ⟨(I.toGraph_adj v u).mp hadj_vu, hfvu0⟩
          have hwt_vu : resWeight I f v.val u.val = -(findEdgeCost I u.val v.val : ℤ) := by
            rw [resWeight_of_rev_true I f hfuv, findEdgeCost_symm I v.val u.val]
          cases hdv : dpAt I f (I.numVerts - 1) v.val with
          | some dv =>
            obtain ⟨du, hdu, hle⟩ := htri v u hav dv hdv
            simp only [π', hdu, hdv]
            linarith
          | none =>
            have hfl_pos : 0 < fl u v := by rw [hfl u v]; simp [flowNat, hfuv]
            have hcs_uv := hcs.2 u v hfl_pos
            simp only [CostNetwork.ofNetwork, instCostInt] at hcs_uv
            cases hdu : dpAt I f (I.numVerts - 1) u.val with
            | some du =>
              have hmb := hM_big u du hdu
              simp only [π', hdu, hdv]
              linarith
            | none =>
              simp only [π', hdu, hdv]
              linarith
        · have hfuv0 : flowGet I.numVerts f u.val v.val = false := Bool.eq_false_iff.mpr hfuv
          have huv_path : (u.val, v.val) ∈ path ∧ flowGet I.numVerts f v.val u.val = false := by
            rw [flowGet_augmentFlow f path u.isLt v.isLt] at hf'uv
            by_cases h1 : (u.val, v.val) ∈ path
            · have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = true :=
                (hpath_any u.val v.val).mpr h1
              simp only [hb1, ↓reduceIte, Bool.not_eq_true'] at hf'uv
              exact ⟨h1, hf'uv⟩
            · have hb1 : path.any (fun e ↦ e.1 == u.val && e.2 == v.val) = false :=
                Bool.eq_false_iff.mpr fun h ↦ h1 ((hpath_any u.val v.val).mp h)
              simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hf'uv
              by_cases h2 : path.any (fun e ↦ e.1 == v.val && e.2 == u.val) = true
              · simp [h2] at hf'uv
              · simp [h2, hfuv0] at hf'uv
          obtain ⟨du, dv, hdu, hdv, htight⟩ := hpath_tight u v huv_path.1
          have hwt_uv : resWeight I f u.val v.val = (findEdgeCost I u.val v.val : ℤ) :=
            resWeight_of_rev_false I f huv_path.2
          simp only [π', hdu, hdv]
          linarith
    exact ⟨hf'_len, hf'_anti, fl', π', fun _ _ ↦ rfl, hcs'⟩

private theorem k_lt_numVerts_of_hasPaths {I : MinPowerKEDPInstance} {hs : I.s < I.numVerts}
    {ht : I.t < I.numVerts} (hst : I.s ≠ I.t)
    (hpaths : HasEdgeDisjointPaths I.toGraph ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k) :
    I.k < I.numVerts := by
  have hs_in : (⟨I.s, hs⟩ : Fin I.numVerts) ∈ ({⟨I.s, hs⟩} : Finset (Fin I.numVerts)) :=
    Finset.mem_singleton_self _
  have ht_out : (⟨I.t, ht⟩ : Fin I.numVerts) ∉ ({⟨I.s, hs⟩} : Finset (Fin I.numVerts)) := by
    simp [Fin.ext_iff, Ne.symm hst]
  have hle := hpaths.card_le_cut hs_in ht_out
  rw [card_undirectedCutEdges_eq_sum] at hle
  simp only [Finset.sum_singleton] at hle
  have hle2 : (∑ v ∈ Finset.univ \ ({⟨I.s, hs⟩} : Finset (Fin I.numVerts)),
      if I.toGraph.Adj ⟨I.s, hs⟩ v then 1 else 0) ≤
      (Finset.univ \ ({⟨I.s, hs⟩} : Finset (Fin I.numVerts))).card := by
    calc _ ≤ ∑ _v ∈ Finset.univ \ ({⟨I.s, hs⟩} : Finset (Fin I.numVerts)), 1 :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = _ := by simp
  have hcard : (Finset.univ \ ({⟨I.s, hs⟩} : Finset (Fin I.numVerts))).card = I.numVerts - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  omega

/-- **Correctness of `sspFlow`**: on any valid instance with $s \ne t$, `sspFlow I` computes an
antiparallel-free minimum-cost $k$-flow on the bidirected unit-capacity cost network. -/
theorem sspFlow_correct (I : MinPowerKEDPInstance) {hs : I.s < I.numVerts}
    {ht : I.t < I.numVerts} (hst : I.s ≠ I.t)
    (hpaths : HasEdgeDisjointPaths I.toGraph ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k) :
    (∀ u v : Fin I.numVerts,
      flowGet I.numVerts (sspFlow I) u.val v.val = false ∨
      flowGet I.numVerts (sspFlow I) v.val u.val = false) ∧
    ∃ fl : (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) (I.k : ℤ)).Flow,
      (∀ u v : Fin I.numVerts, fl u v = flowNat I.numVerts (sspFlow I) u v) ∧
      fl.IsMinCost := by
  have hk_lt : I.k < I.numVerts := k_lt_numVerts_of_hasPaths hst hpaths
  have hiter : ∀ r ≤ I.k, SSPInvariant I hs ht r
      ((sspAugmentStep I)^[r] (List.replicate (I.numVerts * I.numVerts) false)) := by
    intro r
    induction r with
    | zero => intro _; exact sspInvariant_zero I hs ht
    | succ r ih =>
      intro hr
      rw [Function.iterate_succ_apply']
      exact sspInvariant_step hpaths (by omega) (ih (by omega))
  obtain ⟨-, hanti, fl, π, hfl, hcs⟩ := hiter I.k le_rfl
  have hssp : sspFlow I = (sspAugmentStep I)^[I.k]
      (List.replicate (I.numVerts * I.numVerts) false) :=
    sspFlow_eq_iterate_of_le I (Nat.le_of_lt hk_lt)
  rw [hssp]
  refine ⟨hanti, fl, hfl, ?_⟩
  exact (CostNetwork.isMinCost_iff_exists_compSlackness (f := fl)).mpr ⟨π, hcs⟩

/-! ### Part 2: Bridge from minimum-cost $k$-flow to Theorem `t2` -/

private theorem subgraphOf_extractEdges_adj (I : MinPowerKEDPInstance) (f : List Bool)
    (hle : ∀ u v : Fin I.numVerts, flowGet I.numVerts f u.val v.val = true → I.toGraph.Adj u v)
    (u v : Fin I.numVerts) :
    (I.subgraphOf (extractEdges I.numVerts f)).Adj u v ↔
      flowGet I.numVerts f u.val v.val = true ∨ flowGet I.numVerts f v.val u.val = true := by
  rw [MinPowerKEDPInstance.subgraphOf_adj]
  have hmem : ∀ a b : Fin I.numVerts,
      (a.val, b.val) ∈ extractEdges I.numVerts f ↔
      a.val < b.val ∧ (flowGet I.numVerts f a.val b.val = true ∨
        flowGet I.numVerts f b.val a.val = true) := by
    intro a b
    rw [mem_extractEdges_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.isLt, b.isLt, h⟩⟩
  constructor
  · rintro ⟨_, hany⟩
    rw [List.any_eq_true] at hany
    obtain ⟨e, he, hmatch⟩ := hany
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (u.val, v.val) ∈ extractEdges I.numVerts f := by rwa [← h1, ← h2]
      exact ((hmem u v).mp this).2
    · have : (v.val, u.val) ∈ extractEdges I.numVerts f := by rwa [← h1, ← h2]
      exact ((hmem v u).mp this).2.symm
  · intro hfl
    have hadj : I.toGraph.Adj u v := by
      rcases hfl with h | h
      · exact hle u v h
      · exact I.toGraph.symm.symm v u (hle v u h)
    have hne : u.val ≠ v.val := fun h ↦ I.toGraph.loopless.irrefl u (Fin.ext h ▸ hadj)
    refine ⟨hadj, List.any_eq_true.mpr ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(u.val, v.val), (hmem u v).mpr ⟨hlt, hfl⟩, by simp⟩
    · exact ⟨(v.val, u.val), (hmem v u).mpr ⟨hgt, hfl.symm⟩, by simp⟩

/-- **Theorem `t2` (approximation guarantee)** (`main.tex:138-140, 159-166`):
`minPowerKEDPAlgo` is a $2\sqrt{2k}$-approximation algorithm for `Min-Power k-EDP`: on every valid
instance `I`, it returns a feasible $k$-$st$-edge-connected spanning subgraph `F ≤ G` whose total
power satisfies $p_c(F) \le 2\sqrt{2k} \cdot \mathrm{optPower}(I)$. -/
theorem minPowerKEDPAlgo_isApprox (I : MinPowerKEDPInstance) (hvalid : I.IsValid) :
    I.Feasible (minPowerKEDPAlgo I) ∧
      powerCost (I.subgraphOf (minPowerKEDPAlgo I)) I.edgeWeight ≤
        2 * Real.sqrt (2 * (I.k : ℝ)) * I.optPower := by
  classical
  obtain ⟨hs, ht, hGpaths⟩ := (MinPowerKEDPInstance.isValid_iff I).mp hvalid
  by_cases hst : I.s = I.t
  · have halgo : minPowerKEDPAlgo I = [] := minPowerKEDPAlgo_of_eq I hst
    have hF_bot : I.subgraphOf [] = ⊥ := by
      ext u v
      simp [MinPowerKEDPInstance.subgraphOf_adj]
    have hfeas : I.Feasible [] := by
      rw [MinPowerKEDPInstance.feasible_iff]
      refine ⟨hs, ht, ?_⟩
      have hst_fin : (⟨I.s, hs⟩ : Fin I.numVerts) = ⟨I.t, ht⟩ := Fin.ext hst
      rw [hst_fin, hasEdgeDisjointPaths_iff]
      exact ⟨fun _ ↦ SimpleGraph.Walk.nil, fun _ ↦ SimpleGraph.Walk.IsPath.nil,
        fun _ _ _ _ h ↦ by simp at h⟩
    have hcost0 : powerCost (I.subgraphOf []) I.edgeWeight = 0 := by
      rw [hF_bot, powerCost_eq_sum]
      refine Finset.sum_eq_zero fun v _ ↦ nodePower_of_empty ?_
      ext e
      simp [mem_incidenceFinsetOf, SimpleGraph.incidenceSet]
    have hopt_nonneg : 0 ≤ I.optPower := by
      obtain ⟨Lopt, -, hLopt⟩ := I.exists_optPower hvalid
      rw [← hLopt]
      exact powerCost_nonneg fun e _ ↦ I.edgeWeight_nonneg e
    rw [halgo]
    refine ⟨hfeas, ?_⟩
    rw [hcost0]
    exact mul_nonneg (by positivity) hopt_nonneg
  · have halgo : minPowerKEDPAlgo I = extractEdges I.numVerts (sspFlow I) :=
      minPowerKEDPAlgo_of_ne I hst
    rw [halgo]
    set f := sspFlow I
    obtain ⟨hanti, fl, hfl, hfl_min⟩ := sspFlow_correct I hst hGpaths
    have hf_adj : ∀ u v : Fin I.numVerts,
        flowGet I.numVerts f u.val v.val = true → I.toGraph.Adj u v := by
      intro u v h
      have hle := fl.le_cap u v
      rw [hfl u v] at hle
      change flowGet I.numVerts (sspFlow I) u.val v.val = true at h
      by_contra hna
      simp [flowNat, h, CostNetwork.ofNetwork, instNetwork, hna] at hle
    set F := I.subgraphOf (extractEdges I.numVerts f)
    have hF_adj : ∀ u v : Fin I.numVerts,
        F.Adj u v ↔ flowGet I.numVerts f u.val v.val = true ∨
          flowGet I.numVerts f v.val u.val = true :=
      subgraphOf_extractEdges_adj I f hf_adj
    -- 1. Feasibility of `F`.
    have hF_paths : HasEdgeDisjointPaths F ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k := by
      have hst_fin : (⟨I.s, hs⟩ : Fin I.numVerts) ≠ ⟨I.t, ht⟩ :=
        fun h ↦ hst (congrArg Fin.val h)
      let netFl := fl.toNetworkFlow
      have hval : netFl.value = (I.k : ℤ) := by
        dsimp only [netFl]
        rw [CostNetwork.Flow.value_toNetworkFlow]
        simp [instNetwork, hst_fin]
      obtain ⟨P, hP, hPcap⟩ := netFl.exists_flowPaths
      have hk_eq : netFl.value.toNat = I.k := by rw [hval]; rfl
      let P' : Fin I.k → List (Fin I.numVerts) := fun i ↦ P (Fin.cast hk_eq.symm i)
      have hwalk : ∀ i : Fin I.k, ∃ w : F.Walk ⟨I.s, hs⟩ ⟨I.t, ht⟩,
          w.IsPath ∧ w.support = P' i := by
        intro i
        obtain ⟨hnd, hhs, hht, hch⟩ := hP (Fin.cast hk_eq.symm i)
        have hchain_of_arcs : ∀ (L : List (Fin I.numVerts)),
            (∀ e ∈ pathArcs L, 0 < netFl.toFun e.1 e.2) → L.IsChain F.Adj := by
          intro L
          induction L with
          | nil => intro _; exact List.isChain_nil
          | cons a rest ihL =>
            cases rest with
            | nil => intro _; exact List.isChain_singleton a
            | cons b rest' =>
              intro h
              rw [List.isChain_cons_cons]
              refine ⟨?_, ihL fun e he ↦ h e (by
                rw [pathArcs_cons_cons]; exact List.mem_cons_of_mem _ he)⟩
              have hpos : 0 < fl a b :=
                h (a, b) (by rw [pathArcs_cons_cons]; exact List.mem_cons_self)
              rw [hfl a b] at hpos
              have h1 : flowGet I.numVerts f a.val b.val = true := by
                by_contra hf0
                change ¬flowGet I.numVerts (sspFlow I) a.val b.val = true at hf0
                simp [flowNat, Bool.eq_false_iff.mpr hf0] at hpos
              exact (hF_adj a b).mpr (Or.inl h1)
        have hchF : (P' i).IsChain F.Adj := hchain_of_arcs (P' i) hch
        have hne : P' i ≠ [] := fun h ↦ by dsimp [P'] at h; simp [h] at hhs
        refine ⟨(SimpleGraph.Walk.ofSupport (P' i) hne hchF).copy
          (Option.some.inj (by rwa [← List.head?_eq_some_head hne]))
          (Option.some.inj (by rwa [← List.getLast?_eq_some_getLast hne])),
          by rw [SimpleGraph.Walk.isPath_copy]
             exact SimpleGraph.Walk.IsPath.mk'
               (by rw [SimpleGraph.Walk.support_ofSupport]; exact hnd),
          by rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]⟩
      choose W hW hWs using hwalk
      rw [hasEdgeDisjointPaths_iff]
      refine ⟨W, hW, fun i j hij e hei hej ↦ ?_⟩
      have hedges_eq : ∀ {a b : Fin I.numVerts} (w : F.Walk a b),
          w.edges = (pathArcs w.support).map fun p ↦ s(p.1, p.2) := by
        intro a b w
        induction w with
        | nil => rfl
        | cons _ rest ihw =>
          cases rest with
          | nil => simp [pathArcs]
          | cons _ _ => simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons,
              pathArcs_cons_cons, List.map_cons, ihw]
      rw [hedges_eq (W i), hWs i] at hei
      rw [hedges_eq (W j), hWs j] at hej
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hei
      obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hej
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he₂' : e₁ ∈ pathArcs (P' j) := by
          have : e₁ = e₂ := Prod.ext h1.symm h2.symm
          rwa [this]
        have hcard2 : 2 ≤ (Finset.univ.filter fun l : Fin netFl.value.toNat ↦
            (e₁.1, e₁.2) ∈ pathArcs (P l)).card := by
          let i' := Fin.cast hk_eq.symm i
          let j' := Fin.cast hk_eq.symm j
          have hij' : i' ≠ j' := fun h ↦ hij (Fin.cast_injective hk_eq.symm h)
          have hsub : ({i', j'} : Finset (Fin netFl.value.toNat)) ⊆
              Finset.univ.filter fun l ↦ (e₁.1, e₁.2) ∈ pathArcs (P l) := by
            intro l hl
            rcases Finset.mem_insert.mp hl with rfl | hl'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩
            · rw [Finset.mem_singleton.mp hl']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂'⟩
          calc 2 = ({i', j'} : Finset (Fin netFl.value.toNat)).card := (Finset.card_pair hij').symm
            _ ≤ _ := Finset.card_le_card hsub
        have hle := hPcap e₁.1 e₁.2
        have hle1 : netFl e₁.1 e₁.2 ≤ 1 := by
          change fl e₁.1 e₁.2 ≤ 1
          rw [hfl]; dsimp [flowNat]; split_ifs <;> omega
        omega
      · have hpos1 : 0 < fl e₁.1 e₁.2 := by
          have h1' := hPcap e₁.1 e₁.2
          have hcard1 : 1 ≤ (Finset.univ.filter fun l : Fin netFl.value.toNat ↦
              (e₁.1, e₁.2) ∈ pathArcs (P l)).card :=
            Finset.card_pos.mpr ⟨Fin.cast hk_eq.symm i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩
          exact lt_of_lt_of_le (by omega) h1'
        have hpos2 : 0 < fl e₁.2 e₁.1 := by
          have he₂' : (e₁.2, e₁.1) ∈ pathArcs (P' j) := by
            have : (e₁.2, e₁.1) = e₂ := Prod.ext h1.symm h2.symm
            rwa [this]
          have h2' := hPcap e₁.2 e₁.1
          have hcard1 : 1 ≤ (Finset.univ.filter fun l : Fin netFl.value.toNat ↦
              (e₁.2, e₁.1) ∈ pathArcs (P l)).card :=
            Finset.card_pos.mpr ⟨Fin.cast hk_eq.symm j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂'⟩⟩
          exact lt_of_lt_of_le (by omega) h2'
        rw [hfl] at hpos1 hpos2
        rcases hanti e₁.1 e₁.2 with h | h <;> simp [flowNat, h] at hpos1 hpos2
    -- 2. Minimum edge cost of `F`.
    have hF_cost_eq : edgeCost F I.edgeWeight = (fl.totalCost : ℝ) := by
      rw [edgeCost_eq_sum]
      have htot : (fl.totalCost : ℝ) =
          ∑ u : Fin I.numVerts, ∑ v : Fin I.numVerts,
            if flowGet I.numVerts f u.val v.val = true then (findEdgeCost I u.val v.val : ℝ)
            else 0 := by
        unfold CostNetwork.Flow.totalCost
        push_cast
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hfl u v]
        simp only [flowNat, CostNetwork.ofNetwork, instCostInt]
        split_ifs <;> simp
      rw [htot, ← Finset.sum_product', ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun e he ↦ ?_) (fun p _ ↦ ?_)
      · exact mem_edgeFinsetOf.mpr ((hF_adj p.1 p.2).mpr (Or.inl (Finset.mem_filter.mp hp).2))
      · have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext ha hb
        · rcases hanti p₁.1 p₁.2 with hf | hf
          · rw [h1] at hf; simp at hf
          · rw [ha, hb, h2] at hf; simp at hf
      · induction e using Sym2.ind with
        | _ x y =>
          rcases (hF_adj x y).mp (mem_edgeFinsetOf.mp he) with hxy | hyx
          · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
          · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩, Sym2.eq_swap⟩
      · rw [MinPowerKEDPInstance.edgeWeight_mk]
    have hF_minEdge : ∀ H : SimpleGraph (Fin I.numVerts), H ≤ I.toGraph →
        HasEdgeDisjointPaths H ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k →
        edgeCost F I.edgeWeight ≤ edgeCost H I.edgeWeight := by
      intro H hHG hHpaths
      obtain ⟨W, hW, hWdisj⟩ := hasEdgeDisjointPaths_iff.mp hHpaths
      let gFun : Fin I.numVerts → Fin I.numVerts → ℕ := fun u v ↦
        if ∃ i : Fin I.k, (u, v) ∈ pathArcs (W i).support then 1 else 0
      have hedges_eq : ∀ {a b : Fin I.numVerts} (w : H.Walk a b),
          w.edges = (pathArcs w.support).map fun p ↦ s(p.1, p.2) := by
        intro a b w
        induction w with
        | nil => rfl
        | cons _ rest ihw =>
          cases rest with
          | nil => simp [pathArcs]
          | cons _ _ => simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons,
              pathArcs_cons_cons, List.map_cons, ihw]
      have hg_adj : ∀ u v, gFun u v = 1 → H.Adj u v := by
        intro u v h
        have hex : ∃ i : Fin I.k, (u, v) ∈ pathArcs (W i).support := by
          by_contra h1
          simp [gFun, h1] at h
        obtain ⟨i, hi⟩ := hex
        have hmem : s(u, v) ∈ (W i).edges := by
          rw [hedges_eq (W i)]; exact List.mem_map.mpr ⟨(u, v), hi, rfl⟩
        exact SimpleGraph.Walk.adj_of_mem_edges (W i) hmem
      have hg_anti : ∀ u v, gFun u v = 0 ∨ gFun v u = 0 := by
        intro u v
        by_contra h
        push Not at h
        have h1 : ∃ i : Fin I.k, (u, v) ∈ pathArcs (W i).support := by
          dsimp [gFun] at h; split_ifs at h <;> tauto
        have h2 : ∃ j : Fin I.k, (v, u) ∈ pathArcs (W j).support := by
          dsimp [gFun] at h; split_ifs at h <;> tauto
        obtain ⟨i, hi⟩ := h1
        obtain ⟨j, hj⟩ := h2
        by_cases hij : i = j
        · subst hij
          exact not_swap_mem_pathArcs (hW i).support_nodup hi hj
        · have hm1 : s(u, v) ∈ (W i).edges := by
            rw [hedges_eq (W i)]; exact List.mem_map.mpr ⟨(u, v), hi, rfl⟩
          have hm2 : s(u, v) ∈ (W j).edges := by
            rw [hedges_eq (W j)]; exact List.mem_map.mpr ⟨(v, u), hj, Sym2.eq_swap⟩
          exact hWdisj hij s(u, v) hm1 hm2
      have hg_uniq : ∀ u v (i j : Fin I.k),
          (u, v) ∈ pathArcs (W i).support → (u, v) ∈ pathArcs (W j).support → i = j := by
        intro u v i j hi hj
        by_contra hij
        have hm1 : s(u, v) ∈ (W i).edges := by
          rw [hedges_eq (W i)]; exact List.mem_map.mpr ⟨(u, v), hi, rfl⟩
        have hm2 : s(u, v) ∈ (W j).edges := by
          rw [hedges_eq (W j)]; exact List.mem_map.mpr ⟨(u, v), hj, rfl⟩
        exact hWdisj hij s(u, v) hm1 hm2
      let gFl : (CostNetwork.ofNetwork (instNetwork I hs ht) (instCostInt I) (I.k : ℤ)).Flow :=
        { toFun := gFun
          le_cap := fun u v ↦ by
            by_cases h1 : gFun u v = 1
            · simp [CostNetwork.ofNetwork, instNetwork, hHG (hg_adj u v h1), h1]
            · have h0 : gFun u v = 0 := by dsimp [gFun] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
              simp [h0]
          balance_eq := fun x ↦ by
            have hrew : ∀ a b : Fin I.numVerts, (gFun a b : ℤ) =
                ∑ i : Fin I.k, if (a, b) ∈ pathArcs (W i).support then (1 : ℤ) else 0 := by
              intro a b
              by_cases hex : ∃ i : Fin I.k, (a, b) ∈ pathArcs (W i).support
              · obtain ⟨i₀, hi₀⟩ := hex
                have hsum1 : (∑ i : Fin I.k,
                    if (a, b) ∈ pathArcs (W i).support then (1 : ℤ) else 0) = 1 := by
                  rw [Finset.sum_eq_single i₀]
                  · simp [hi₀]
                  · intro i _ hne
                    have hnot : (a, b) ∉ pathArcs (W i).support :=
                      fun hi ↦ hne (hg_uniq a b i i₀ hi hi₀)
                    simp [hnot]
                  · intro h; exact absurd (Finset.mem_univ i₀) h
                rw [hsum1]
                have hex' : ∃ i : Fin I.k, (a, b) ∈ pathArcs (W i).support := ⟨i₀, hi₀⟩
                simp [gFun, hex']
              · have hsum0 : (∑ i : Fin I.k,
                    if (a, b) ∈ pathArcs (W i).support then (1 : ℤ) else 0) = 0 :=
                  Finset.sum_eq_zero fun i _ ↦ by
                    have hnot : (a, b) ∉ pathArcs (W i).support := fun hi ↦ hex ⟨i, hi⟩
                    simp [hnot]
                rw [hsum0]
                simp [gFun, hex]
            simp_rw [hrew]
            have hsw1 : (∑ w : Fin I.numVerts, ∑ i : Fin I.k,
                if (x, w) ∈ pathArcs (W i).support then (1 : ℤ) else 0) =
                ∑ i : Fin I.k, ∑ w : Fin I.numVerts,
                if (x, w) ∈ pathArcs (W i).support then (1 : ℤ) else 0 := Finset.sum_comm
            have hsw2 : (∑ u : Fin I.numVerts, ∑ i : Fin I.k,
                if (u, x) ∈ pathArcs (W i).support then (1 : ℤ) else 0) =
                ∑ i : Fin I.k, ∑ u : Fin I.numVerts,
                if (u, x) ∈ pathArcs (W i).support then (1 : ℤ) else 0 := Finset.sum_comm
            rw [hsw1, hsw2, ← Finset.sum_sub_distrib]
            calc ∑ i : Fin I.k, ((∑ w : Fin I.numVerts,
                    if (x, w) ∈ pathArcs (W i).support then (1 : ℤ) else 0) -
                    ∑ u : Fin I.numVerts,
                    if (u, x) ∈ pathArcs (W i).support then (1 : ℤ) else 0)
                = ∑ _i : Fin I.k, ((if x = ⟨I.s, hs⟩ then (1 : ℤ) else 0) -
                    if x = ⟨I.t, ht⟩ then (1 : ℤ) else 0) :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    rw [← Finset.sum_sub_distrib]
                    have hhead : (W i).support.head? = some ⟨I.s, hs⟩ := by
                      rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
                        SimpleGraph.Walk.head_support]
                    have hlast : (W i).support.getLast? = some ⟨I.t, ht⟩ := by
                      rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
                        SimpleGraph.Walk.getLast_support]
                    simpa [eq_comm] using sum_pathArcs_sign (hW i).support_nodup hhead hlast x
              _ = (if x = ⟨I.s, hs⟩ then (I.k : ℤ) else 0) -
                  (if x = ⟨I.t, ht⟩ then (I.k : ℤ) else 0) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  split_ifs <;> ring }
      have hg_le_H : (gFl.totalCost : ℝ) ≤ edgeCost H I.edgeWeight := by
        rw [edgeCost_eq_sum]
        let S : Finset (Fin I.numVerts × Fin I.numVerts) :=
          Finset.univ.filter fun p ↦ gFun p.1 p.2 = 1
        have htot : (gFl.totalCost : ℝ) =
            ∑ p ∈ S, I.edgeWeight s(p.1, p.2) := by
          unfold CostNetwork.Flow.totalCost
          push_cast
          rw [← Finset.sum_product', Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp [gFl, CostNetwork.ofNetwork, instCostInt]
          by_cases h1 : gFun p.1 p.2 = 1
          · simp [h1, MinPowerKEDPInstance.edgeWeight_mk]
          · have h0 : gFun p.1 p.2 = 0 := by dsimp [gFun] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
            simp [h0]
        have hinj : Set.InjOn (fun p : Fin I.numVerts × Fin I.numVerts ↦ s(p.1, p.2)) S := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Prod.ext ha hb
          · rcases hg_anti p₁.1 p₁.2 with h0 | h0
            · omega
            · rw [ha, hb] at h0; omega
        have hsub : S.image (fun p ↦ s(p.1, p.2)) ⊆ edgeFinsetOf H := by
          intro e he
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
          exact mem_edgeFinsetOf.mpr (hg_adj p.1 p.2 (Finset.mem_filter.mp hp).2)
        rw [htot, ← Finset.sum_image hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ I.edgeWeight_nonneg e
      have hmin_R : (fl.totalCost : ℝ) ≤ (gFl.totalCost : ℝ) := by exact_mod_cast hfl_min gFl
      linarith
    -- 3. Apply `powerCost_le_two_sqrt_two_mul_of_minEdgeCost` (`PowerBound.lean`).
    refine ⟨(MinPowerKEDPInstance.feasible_iff I _).mpr ⟨hs, ht, hF_paths⟩, ?_⟩
    obtain ⟨Lopt, hLopt_feas, hLopt_eq⟩ := I.exists_optPower hvalid
    rw [← hLopt_eq]
    obtain ⟨_, _, hLopt_paths⟩ := (MinPowerKEDPInstance.feasible_iff I Lopt).mp hLopt_feas
    exact powerCost_le_two_sqrt_two_mul_of_minEdgeCost
      (fun e _ ↦ I.edgeWeight_nonneg e) (I.subgraphOf_le _) hF_minEdge
      (I.subgraphOf_le Lopt) hLopt_paths

end Papers.arxiv_2208_09373
