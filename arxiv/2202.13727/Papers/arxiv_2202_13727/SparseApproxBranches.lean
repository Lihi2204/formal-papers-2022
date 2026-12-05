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

public import Papers.arxiv_2202_13727.SparseApproxSplit
public import Papers.arxiv_2202_13727.BipartiteAlg
import Mathlib.Tactic.Linarith

/-!
# Case-Branch Solvers for Theorems 2 and 3

This module implements and verifies the shared and Theorem-2 case-branch subroutines invoked by
`maxCutThm2` and `maxCutThm3` (`arXiv:2202.13727`, Section 4):

## Main definitions

* `countIOCComps` and `getCompAt`: linear-time `TimeM ℕ` list utilities over `List (TBDComp n)`.
* `solveLastCB`: `O(m)`-time solver when the final TBD component `H_{t-1}` is a CB graph.
* `solveWholeECF`: `O(m)`-time exact Max-Cut solver when the entire graph `G` is even-cycle-free.
* `solveMergeCB`: `O(m)`-time solver merging a CB component `H_{k₀ - 1}` with an even-cycle-free
  suffix `H_{≥ k₀}` (shared by Theorems 2 and 3).
* `tryDeleteEdgeGlue` and `solveMergeIOCThm2`: `O(nm)`-time solver merging an IOC tree
  `H_{k₀ - 1}` with `H_{≥ k₀}` by testing single-edge deletions along an odd cycle of `G'`.

## Main results

* `countIOCComps_spec`, `getCompAt_spec`, `solveLastCB_spec`, `solveWholeECF_spec`,
  `solveMergeCB_spec`, and `solveMergeIOCThm2_spec`.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

section SharedBranchHelpers

/-- Counts components with `c.isIOC = true` in `O(comps.length)` ticks. -/
def countIOCComps {n : ℕ} (comps : List (TBDComp n)) : TimeM ℕ ℕ :=
  listFoldM comps 0 fun acc c => pure (if c.isIOC then acc + 1 else acc)

private theorem list_filter_length_eq_card_fin {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length =
      (Finset.univ.filter fun i : Fin L.length => p (L[i.val]'i.isLt) = true).card := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    rw [List.filter_cons]
    let S0 := Finset.univ.filter fun i : Fin (c :: cs).length =>
      p ((c :: cs)[i.val]'i.isLt) = true
    let S1 := Finset.univ.filter fun i : Fin cs.length => p (cs[i.val]'i.isLt) = true
    have hbij : (S0.erase 0).card = S1.card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - 1, by
          have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
          have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
          have hlt := i.isLt; simp only [List.length_cons] at hlt; omega⟩) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
        have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
        have hm := (Finset.mem_filter.mp hiS).2
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases i with ⟨iv, ilt⟩
        cases iv with
        | zero => simp at hpos
        | succ m => exact hm
      · intro i hi j hj heq
        have hpi : 0 < i.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hpj : 0 < j.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hval : i.val - 1 = j.val - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        refine ⟨⟨j.val + 1, by simp only [List.length_cons]; omega⟩, ?_, Fin.ext (by simp)⟩
        rw [Finset.mem_erase]
        refine ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero _), ?_⟩
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hj).2
    change (if p c = true then c :: cs.filter p else cs.filter p).length = S0.card
    cases hc : p c with
    | true =>
      have h0 : (0 : Fin (c :: cs).length) ∈ S0 := by simp [S0, hc]
      have her := Finset.card_erase_add_one h0
      simp only [↓reduceIte, List.length_cons]
      have hih : (cs.filter p).length = S1.card := ih
      omega
    | false =>
      have h0 : (0 : Fin (c :: cs).length) ∉ S0 := by simp [S0, hc]
      have her := Finset.erase_eq_of_notMem h0
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hih : (cs.filter p).length = S1.card := ih
      rw [hih, ← hbij, her]

/-- Specification of `countIOCComps`. -/
theorem countIOCComps_spec {n : ℕ} {G : SimpleGraph (Fin n)} (comps : List (TBDComp n))
    (hioc_iff : ∀ (i : ℕ) (hi : i < comps.length),
      (comps[i]'hi).isIOC = true ↔
        IsIOCTree G (tbdFinsets comps) i (by rw [tbdFinsets_length]; exact hi)) :
    (countIOCComps comps).ret = iocCount G (tbdFinsets comps) ∧
    (countIOCComps comps).time ≤ comps.length + 1 := by
  classical
  have hfold : ∀ (L : List (TBDComp n)) (acc : ℕ),
      (listFoldM L acc fun a c => pure (if c.isIOC then a + 1 else a)).ret =
        acc + (L.filter (·.isIOC)).length ∧
      (listFoldM L acc fun a c => pure (if c.isIOC then a + 1 else a)).time = L.length + 1 := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons c cs ih =>
      intro acc
      obtain ⟨hr, ht⟩ := ih (if c.isIOC then acc + 1 else acc)
      simp only [listFoldM_cons_ret, listFoldM_cons_time, TimeM.ret_pure, TimeM.time_pure, hr, ht,
        List.filter_cons, List.length_cons]
      cases c.isIOC <;> constructor <;> simp <;> omega
  obtain ⟨hr, ht⟩ := hfold comps 0
  have hlenH : (tbdFinsets comps).length = comps.length := tbdFinsets_length comps
  have hfilt_eq : (comps.filter (·.isIOC)).length = iocCount G (tbdFinsets comps) := by
    rw [iocCount_eq_iocCountFrom_zero, iocCountFrom_eq_card_filter,
      list_filter_length_eq_card_fin comps (·.isIOC)]
    refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le] at hi ⊢
      exact (hioc_iff i.val i.isLt).mp hi
    · intro i _ j _ heq
      exact Fin.ext (congrArg (fun x : Fin (tbdFinsets comps).length => x.val) heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le] at hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hioc_iff j.val (by omega)).mpr hj
  exact ⟨by unfold countIOCComps; rw [hr, Nat.zero_add, hfilt_eq],
    by unfold countIOCComps; omega⟩

/-- Retrieves `comps[idx]?` with explicit `O(idx + 1)` tick accounting. -/
def getCompAt {n : ℕ} (comps : List (TBDComp n)) (idx : ℕ) :
    TimeM ℕ (Option (TBDComp n)) := do
  TimeM.tick (idx + 1)
  pure comps[idx]?

/-- Specification of `getCompAt`. -/
theorem getCompAt_spec {n : ℕ} (comps : List (TBDComp n)) {idx : ℕ}
    (hidx : idx < comps.length) :
    (getCompAt comps idx).ret = some (comps[idx]'hidx) ∧
    (getCompAt comps idx).time = idx + 1 := by
  exact ⟨by simp [getCompAt, List.getElem?_eq_getElem hidx], by simp [getCompAt]⟩

/-- Splits `iocCountFrom G H (k₀ - 1)` by whether component `k₀ - 1` is an IOC tree. -/
theorem iocCountFrom_pred {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : List (Finset V)} {k₀ : ℕ} (hk₀_pos : 0 < k₀) (hk₀_lt : k₀ < H.length) :
    (IsIOCTree G H (k₀ - 1) (by omega) →
      iocCountFrom G H (k₀ - 1) = iocCountFrom G H k₀ + 1) ∧
    (¬ IsIOCTree G H (k₀ - 1) (by omega) →
      iocCountFrom G H (k₀ - 1) = iocCountFrom G H k₀) := by
  classical
  let kFin : Fin H.length := ⟨k₀ - 1, by omega⟩
  have hnot : kFin ∉ Finset.univ.filter fun j : Fin H.length =>
      k₀ ≤ j.val ∧ IsIOCTree G H j.val j.isLt := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kFin]; omega
  constructor
  · intro hioc
    rw [iocCountFrom_eq_card_filter, iocCountFrom_eq_card_filter]
    have hfilt : (Finset.univ.filter fun j : Fin H.length =>
          k₀ - 1 ≤ j.val ∧ IsIOCTree G H j.val j.isLt) =
        insert kFin (Finset.univ.filter fun j : Fin H.length =>
          k₀ ≤ j.val ∧ IsIOCTree G H j.val j.isLt) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kFin, Fin.ext_iff]
      constructor
      · rintro ⟨hle, hj⟩
        by_cases heq : j.val = k₀ - 1
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hj⟩
      · rintro (heq | ⟨hle, hj⟩)
        · exact ⟨by omega, by convert hioc⟩
        · exact ⟨by omega, hj⟩
    rw [hfilt, Finset.card_insert_of_notMem hnot]
  · intro hnot_ioc
    rw [iocCountFrom_eq_card_filter, iocCountFrom_eq_card_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, hj⟩
      by_cases heq : j.val = k₀ - 1
      · exfalso; apply hnot_ioc; convert hj; exact heq.symm
      · exact ⟨by omega, hj⟩
    · rintro ⟨hle, hj⟩
      exact ⟨by omega, hj⟩

/-- Extends a maximum Boolean cut of `G[S]` to a global Boolean coloring on `Fin n`. -/
theorem exists_maxCut_bool_induce {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    ∃ c : Fin n → Bool,
      cutSizeBool (G.induce (S : Set (Fin n))) (fun z => c z.1) =
        maxCut (G.induce (S : Set (Fin n))) := by
  obtain ⟨c0, hc0⟩ := exists_cutSizeBool_eq_maxCut (G.induce (S : Set (Fin n)))
  refine ⟨fun v => if hv : v ∈ S then c0 ⟨v, Finset.mem_coe.mpr hv⟩ else false, ?_⟩
  have hfn : (fun z : (S : Set (Fin n)) =>
      if hv : z.1 ∈ S then c0 ⟨z.1, Finset.mem_coe.mpr hv⟩ else false) = c0 :=
    funext fun z => by simp [Finset.mem_coe.mp z.2]
  rw [hfn, hc0]

/-- Any Boolean cut cuts at most `|E(G)|` edges. -/
theorem cutSizeBool_le_card_edgeFinset {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (c : α → Bool) :
    cutSizeBool G c ≤ G.edgeFinset.card :=
  (cutSizeBool_le_maxCut G c).trans (maxCut_le_card_edgeFinset G)

/-- On a connected even-cycle-free graph, any Boolean cut has size at most `|E| - oddCycleCount`. -/
theorem cutSizeBool_le_sub_odd_of_evenCycleFree {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hconn : G.Connected) (hno : ¬ HasEvenCycle G)
    (c : α → Bool) :
    cutSizeBool G c ≤ G.edgeFinset.card - oddCycleCount G := by
  obtain ⟨H, hH⟩ := exists_treeBipartiteDecomp hconn
  have hmc := (hH.maxCut_eq_of_not_hasEvenCycle hconn hno).2.2.2.1
  exact (cutSizeBool_le_maxCut G c).trans hmc.le

private theorem isBipartite_of_bool_coloring {α : Type*} {G : SimpleGraph α} (c : α → Bool)
    (h : ∀ u v : α, G.Adj u v → c u ≠ c v) : G.IsBipartite :=
  ⟨⟨fun v => if c v then (1 : Fin 2) else 0, fun {u v} huv => by
    have hne := h u v huv
    cases h1 : c u <;> cases h2 : c v <;> simp [h1, h2] at hne ⊢⟩⟩

/-- On a non-bipartite graph, any Boolean cut leaves at least one edge uncut. -/
theorem cutSizeBool_add_one_le_of_not_isBipartite {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hnot : ¬ G.IsBipartite) (c : α → Bool) :
    cutSizeBool G c + 1 ≤ G.edgeFinset.card := by
  have hle := cutSizeBool_le_card_edgeFinset G c
  have hne : cutSizeBool G c ≠ G.edgeFinset.card := by
    intro heq
    have hprop := cutSizeBool_eq_card_edgeFinset_iff.mp heq
    exact hnot (isBipartite_of_bool_coloring c fun u v huv => hprop huv)
  omega

private theorem nat_tight_sum_eq_zero {a b e1 e2 o : ℕ}
    (h1 : a ≤ e1) (h2 : b ≤ e2 - o) (hge : e1 + e2 ≤ a + b + o) (ho : o ≤ e2) :
    a = e1 ∧ b = e2 - o := by
  omega

private theorem nat_tight_sum_eq_one {a b e1 e2 o : ℕ}
    (h1 : a + 1 ≤ e1) (h2 : b ≤ e2 - o) (hge : e1 + e2 ≤ a + b + (o + 1)) (ho : o ≤ e2) :
    a = e1 - 1 ∧ b = e2 - o := by
  omega

private theorem cutSizeBool_ge_sub_one_of_proper_deleteEdge {α : Type*} [Fintype α]
    [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {a b : α} (hab : G.Adj a b)
    {c : α → Bool} (hprop : ∀ u v : α, (G.deleteEdges {s(a, b)}).Adj u v → c u ≠ c v) :
    G.edgeFinset.card - 1 ≤ cutSizeBool G c := by
  rw [cutSizeBool_eq_card_filter]
  have hsub : G.edgeFinset.erase s(a, b) ⊆
      G.edgeFinset.filter (fun e =>
        (e.lift ⟨fun u v => decide (c u ≠ c v), fun u v => by simp [ne_comm]⟩) = true) := by
    intro e he
    rw [Finset.mem_erase] at he
    rw [Finset.mem_filter]
    refine ⟨he.2, ?_⟩
    refine Sym2.ind (fun u v huv hne => ?_) e he.2 he.1
    have hadj_del : (G.deleteEdges {s(a, b)}).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.mem_edgeFinset.mp huv,
        fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
    simp [hprop u v hadj_del]
  have hmem : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hcard
  exact hcard

private theorem isProper_deleteEdge_of_cutSizeBool_eq_sub_one {α : Type*} [Fintype α]
    [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj] {a b : α} (hab : G.Adj a b)
    {c : α → Bool} (hcut : cutSizeBool G c = G.edgeFinset.card - 1) (hcab : c a = c b) :
    ∀ u v : α, (G.deleteEdges {s(a, b)}).Adj u v → c u ≠ c v := by
  let cutSet := G.edgeFinset.filter fun e =>
    (e.lift ⟨fun u v => decide (c u ≠ c v), fun u v => by simp [ne_comm]⟩) = true
  have hcard_cut : cutSet.card = G.edgeFinset.card - 1 := by
    rw [← cutSizeBool_eq_card_filter]; exact hcut
  have hmem : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
  have hnot_mem : s(a, b) ∉ cutSet := by
    simp [cutSet, hcab]
  have hsub : cutSet ⊆ G.edgeFinset.erase s(a, b) := by
    intro e he
    rw [Finset.mem_erase]
    exact ⟨fun h => hnot_mem (h ▸ he), (Finset.mem_filter.mp he).1⟩
  have heq : cutSet = G.edgeFinset.erase s(a, b) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hmem, hcard_cut])
  intro u v huv
  obtain ⟨huvG, huv_ne⟩ := SimpleGraph.deleteEdges_adj.mp huv
  have hm : s(u, v) ∈ cutSet := by
    rw [heq, Finset.mem_erase]
    exact ⟨fun h => huv_ne (Set.mem_singleton_iff.mpr h), SimpleGraph.mem_edgeFinset.mpr huvG⟩
  simpa [cutSet] using (Finset.mem_filter.mp hm).2

end SharedBranchHelpers

section Branch1And2

/-- Branch 1 solver (`O(m)` ticks): when the last TBD component `H_{t-1}` is a CB graph, computes
its exact bipartite 2-coloring and extends it via `extendFromSuffixCut` (Lemma 2). -/
def solveLastCB {n : ℕ} (adj : Vector (List (Fin n)) n) (comps : List (TBDComp n))
    (compId : Vector ℕ n) : TimeM ℕ (Vector Bool n) := do
  let lastIdx := comps.length - 1
  let mask ← buildSuffixMask compId lastIdx
  let E ← extractMaskedGraphAdj adj mask (fun _ _ => pure true)
  let res ← bipartiteOrOddCycle E.adj
  let init0 ← vinit n false
  let initCol ← match res with
    | .coloring col => writeSubColor E.toOrig col init0
    | .oddCycle _ => pure init0
  extendFromSuffixCut adj comps lastIdx initCol

private theorem combine_lastCB_time {t1 t2 t3 t4 t5 t6 m n k adjSz subSz : ℕ}
    (h1 : t1 ≤ 4 * n + 2) (h2 : t2 ≤ 2 * adjSz + 13 * n + 10)
    (h3 : t3 ≤ 17 * subSz + 52 * k + 20) (h4 : t4 = n + 1)
    (h5 : t5 ≤ 4 * k + 1) (h6 : t6 ≤ 80 * m)
    (hk : k ≤ n) (hsub : subSz ≤ adjSz) (hadj : adjSz = 2 * m)
    (hn : n ≤ m + 1) (hm : 1 ≤ m) :
    t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 340 * m ∧
    t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 38 * adjSz + 74 * n + 80 * m + 34 := by
  omega

/-- Specification of `solveLastCB`: when `H_{t-1}` is a CB graph, achieves ratio
`1/2 + n / (2m)` in `≤ 340 * m` ticks (and `≤ 38 * adjListSize + 74 * n + 80 * m + 34`). -/
theorem solveLastCB_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    (comps : List (TBDComp n)) (compId : Vector ℕ n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (hcid : ∀ (i : ℕ) (hi : i < comps.length) (v : Fin n),
      v ∈ (comps[i]'hi).verts → compId[v] = i)
    (hcb : IsCBGraph (G.induce
      ((tbdFinsets comps)[(tbdFinsets comps).length - 1]'(Nat.sub_lt
        (List.length_pos_of_ne_nil htbd.ne_nil) Nat.one_pos) : Set (Fin n)))) :
    let col := (solveLastCB A.adj comps compId).ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (solveLastCB A.adj comps compId).time ≤ 340 * G.edgeFinset.card ∧
    (solveLastCB A.adj comps compId).time ≤
      38 * adjListSize A.adj + 74 * n + 80 * G.edgeFinset.card + 34 := by
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hpos : 0 < comps.length := by
    have := List.length_pos_of_ne_nil htbd.ne_nil; omega
  set lastIdx := comps.length - 1
  have hlast_lt : lastIdx < comps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_H : lastIdx < H.length := by omega
  have hsuf_eq : suffixVerts H lastIdx = H[H.length - 1]'(by omega) := by
    rw [suffixVerts_eq_union hlast_H, strictSuffixVerts_eq,
      suffixVerts_of_length_le (by omega), Finset.union_empty]
    congr 1; omega
  obtain ⟨hm_iff, hm_t⟩ := buildSuffixMask_spec compId lastIdx
  set mask := (buildSuffixMask compId lastIdx).ret
  obtain ⟨hk_le, hinj, _, _, hsurj_m, hnd_E, hadj_E, hsz_E, hE_t⟩ :=
    extractMaskedGraphAdj_spec A mask (fun _ _ => pure true) 0 (fun _ _ => le_rfl)
      (fun _ _ _ => rfl)
  set E := (extractMaskedGraphAdj A.adj mask (fun _ _ => pure true)).ret
  let GE := maskedSimpleGraph G (fun _ _ => true) (fun _ _ _ => rfl) E
  let AE : AdjList GE := ⟨E.adj, hnd_E, hadj_E⟩
  have hsurj : ∀ v : Fin n,
      (∃ i : Fin E.k, E.toOrig[i] = v) ↔ v ∈ suffixVerts H lastIdx := by
    intro v
    rw [hsurj_m v, hm_iff v]
    obtain ⟨U, hU, hvU⟩ := htbd.cover v
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hU
    have hvj : v ∈ (comps[j]'(by omega)).verts := by
      rw [tbdFinsets_getElem] at hvU; exact List.mem_toFinset.mp hvU
    have hcj : compId[v] = j := hcid j (by omega) v hvj
    rw [hcj, mem_suffixVerts]
    constructor
    · intro hle; exact ⟨j, hle, hj, hvU⟩
    · rintro ⟨j', hle', hj', hvj'⟩
      have heq : j = j' := by
        by_contra hne
        exact Finset.disjoint_left.mp (htbd.disjoint_getElem hj hj' hne) hvU hvj'
      omega
  let φ : GE ≃g G.induce (suffixVerts H lastIdx : Set (Fin n)) := extractedIsoInduce hinj hsurj
  have hbip_suf : (G.induce (suffixVerts H lastIdx : Set (Fin n))).IsBipartite := by
    rw [hsuf_eq]; exact (isCBGraph_iff.mp hcb).2.1
  have hbip_GE : GE.IsBipartite := by
    obtain ⟨col⟩ := hbip_suf; exact ⟨col.comp φ.toHom⟩
  have heven_suf : HasEvenCycle (G.induce (suffixVerts H lastIdx : Set (Fin n))) := by
    rw [hsuf_eq]; exact hcb.hasEvenCycle
  have hbip_spec := bipartiteOrOddCycle_spec AE
  have hbip_t := bipartiteOrOddCycle_time_le AE
  cases hres : (bipartiteOrOddCycle E.adj).ret with
  | oddCycle edges =>
    change (bipartiteOrOddCycle AE.adj).ret = .oddCycle edges at hres
    rw [hres] at hbip_spec
    exact absurd hbip_GE hbip_spec.2.2.2.2.2
  | coloring colE =>
    have hres' : (bipartiteOrOddCycle AE.adj).ret = .coloring colE := hres
    rw [hres'] at hbip_spec
    obtain ⟨hpropE, _, _⟩ := hbip_spec
    obtain ⟨hw_in, _, hw_t⟩ := writeSubColor_spec E.toOrig colE (vinit n false).ret hinj
    set initCol := (writeSubColor E.toOrig colE (vinit n false).ret).ret
    have hinit_max : cutSizeBool (G.induce (suffixVerts H lastIdx : Set (Fin n)))
        (fun z => initCol[z.1]) =
        maxCut (G.induce (suffixVerts H lastIdx : Set (Fin n))) := by
      have hcut_all : cutSizeBool (G.induce (suffixVerts H lastIdx : Set (Fin n)))
          (fun z => initCol[z.1]) =
          (G.induce (suffixVerts H lastIdx : Set (Fin n))).edgeFinset.card := by
        rw [cutSizeBool_eq_card_edgeFinset_iff]
        intro a b hab
        obtain ⟨ia, hia⟩ := (hsurj a.1).mpr (Finset.mem_coe.mp a.2)
        obtain ⟨ib, hib⟩ := (hsurj b.1).mpr (Finset.mem_coe.mp b.2)
        have hadjE : GE.Adj ia ib :=
          maskedSimpleGraph_adj.mpr ⟨by rw [hia, hib]; exact hab, rfl⟩
        have hget_a : initCol[a.1] = colE[ia] := by
          have := congrArg (fun v : Fin n => initCol[v]) hia.symm
          exact this.trans (hw_in ia)
        have hget_b : initCol[b.1] = colE[ib] := by
          have := congrArg (fun v : Fin n => initCol[v]) hib.symm
          exact this.trans (hw_in ib)
        rw [hget_a, hget_b]
        exact hpropE ia ib hadjE
      have hmc_all : maxCut (G.induce (suffixVerts H lastIdx : Set (Fin n))) =
          (G.induce (suffixVerts H lastIdx : Set (Fin n))).edgeFinset.card :=
        (maxCut_eq_card_edgeFinset_iff_isBipartite _).mpr hbip_suf
      rw [hcut_all, hmc_all]
    obtain ⟨happrox, hext_t⟩ :=
      lemma_2_even_cycle_suffix A hconn hm comps htbd hnd lastIdx hlast_lt heven_suf initCol
        hinit_max
    have hres_raw : (bipartiteOrOddCycle
        (extractMaskedGraphAdj A.adj (buildSuffixMask compId (comps.length - 1)).ret
          (fun _ _ => pure true)).ret.adj).ret = .coloring colE := hres
    have hret_eq : (solveLastCB A.adj comps compId).ret =
        (extendFromSuffixCut A.adj comps lastIdx initCol).ret := by
      unfold solveLastCB
      simp only [TimeM.ret_bind]
      rw [hres_raw]
      simp only [TimeM.ret_bind]
      rfl
    have htm_eq : (solveLastCB A.adj comps compId).time =
        (buildSuffixMask compId lastIdx).time +
        ((extractMaskedGraphAdj A.adj mask (fun _ _ => pure true)).time +
        ((bipartiteOrOddCycle E.adj).time +
        ((vinit n false).time +
        ((writeSubColor E.toOrig colE (vinit n false).ret).time +
        (extendFromSuffixCut A.adj comps lastIdx initCol).time)))) := by
      unfold solveLastCB
      simp only [TimeM.time_bind]
      rw [hres_raw]
      simp only [TimeM.time_bind]
      rfl
    have hn_le : n ≤ G.edgeFinset.card + 1 := by
      simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
    have hadj_sz : adjListSize A.adj = 2 * G.edgeFinset.card :=
      A.adjListSize_eq_two_mul_card_edgeFinset
    have htm_bds := combine_lastCB_time hm_t hE_t hbip_t rfl hw_t hext_t hk_le hsz_E hadj_sz
      hn_le hm
    dsimp only
    rw [hret_eq, htm_eq]
    exact ⟨happrox, htm_bds.1, htm_bds.2⟩

/-- Branch 2 solver (`O(m)` ticks): when the entire graph `G` has no even cycles (`k₀ = 0`),
computes an exact maximum cut via Lemma 4 (`solveEvenCycleFreeCut`) with no fixed vertices. -/
def solveWholeECF {n : ℕ} (adj : Vector (List (Fin n)) n) : TimeM ℕ (Vector Bool n) := do
  let fixed ← vinit n (none : Option Bool)
  let ans ← solveEvenCycleFreeCut adj fixed
  match ans with
  | some col => pure col
  | none => vinit n false

/-- Specification of `solveWholeECF`: returns an exact maximum cut `cutSizeBool G col = maxCut G`
on any connected even-cycle-free graph `G`, in `O(n + m)` ticks. -/
theorem solveWholeECF_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hno : ¬ HasEvenCycle G) :
    let col := (solveWholeECF A.adj).ret
    cutSizeBool G (fun v => col[v]) = maxCut G ∧
    (solveWholeECF A.adj).time ≤ 30 * adjListSize A.adj + 141 * n + 56 := by
  have hn : 0 < n := by
    have : Nonempty (Fin n) := hconn.nonempty
    exact Fin.pos (Classical.arbitrary (Fin n))
  obtain ⟨hH, _, _, _, _⟩ := buildTBD_spec A hconn
  have hmc_eq : maxCut G = G.edgeFinset.card - oddCycleCount G :=
    (hH.maxCut_eq_of_not_hasEvenCycle hconn hno).2.2.2.1
  set fixed := (vinit n (none : Option Bool)).ret
  obtain ⟨hs_iff, hs_some, hs_t⟩ := solveEvenCycleFreeCut_spec hn A hconn hno fixed
  have hfixed_none : ∀ v : Fin n, fixed[v] = none := fun v => by simp [fixed]
  have hex : ∃ c : Fin n → Bool,
      cutSizeBool G c = G.edgeFinset.card - oddCycleCount G ∧
      ∀ v : Fin n, ∀ cv, fixed[v] = some cv → c v = cv := by
    obtain ⟨c0, hc0⟩ := exists_cutSizeBool_eq_maxCut G
    refine ⟨c0, hc0.trans hmc_eq, fun v cv hfv => by rw [hfixed_none v] at hfv; cases hfv⟩
  have hsome : (solveEvenCycleFreeCut A.adj fixed).ret.isSome = true := hs_iff.mpr hex
  obtain ⟨col, hcol_eq⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hcut, _⟩ := hs_some col hcol_eq
  have hret_eq : (solveWholeECF A.adj).ret = col := by
    unfold solveWholeECF
    rw [TimeM.ret_bind, TimeM.ret_bind]
    change (match (solveEvenCycleFreeCut A.adj fixed).ret with
      | some c => (pure c : TimeM ℕ (Vector Bool n))
      | none => vinit n false).ret = col
    rw [hcol_eq]; rfl
  have htm_eq : (solveWholeECF A.adj).time =
      (vinit n (none : Option Bool)).time + (solveEvenCycleFreeCut A.adj fixed).time := by
    unfold solveWholeECF
    rw [TimeM.time_bind, TimeM.time_bind]
    change (vinit n (none : Option Bool)).time + ((solveEvenCycleFreeCut A.adj fixed).time +
      (match (solveEvenCycleFreeCut A.adj fixed).ret with
      | some c => (pure c : TimeM ℕ (Vector Bool n))
      | none => vinit n false).time) = _
    rw [hcol_eq]; simp
  have hv_t : (vinit n (none : Option Bool)).time = n + 1 := rfl
  dsimp only
  rw [hret_eq, htm_eq]
  exact ⟨hcut.trans hmc_eq.symm, by omega⟩

end Branch1And2

section Branch3MergeCB

/-- Branch 3 solver (`O(m)` ticks, shared by Theorems 2 and 3): merges CB component `H_{k₀ - 1}`
with even-cycle-free suffix `H_{≥ k₀}`, gluing via Lemma 4 if `G'` is bipartite and falling back
to Lemma 3 otherwise. -/
def solveMergeCB {n : ℕ} (adj : Vector (List (Fin n)) n) (comps : List (TBDComp n))
    (compId : Vector ℕ n) (k₀ : ℕ) (vertsPrev : List (Fin n)) :
    TimeM ℕ (Vector Bool n) := do
  let mask1 ← buildCompWithCrossMask adj compId (k₀ - 1) vertsPrev
  let E₁ ← extractMaskedGraphAdj adj mask1 (keepECompWithCross compId (k₀ - 1))
  let mask2 ← buildSuffixMask compId k₀
  let E₂ ← extractMaskedGraphAdj adj mask2 (fun _ _ => pure true)
  let bip ← bipartiteOrOddCycle E₁.adj
  let glued ← match bip with
    | .oddCycle _ => pure none
    | .coloring col₁ => tryGlueBipartiteAndECF E₁ col₁ E₂
  match glued with
  | some initCol => extendFromSuffixCut adj comps (k₀ - 1) initCol
  | none => do
    let init0 ← vinit n false
    extendFromSuffixCut adj comps comps.length init0

private theorem combine_mergeCB_time {t1 t2 t3 t4 t5 t6 t7 adjSz sub1 sub2 k1 m n : ℕ}
    (h1 : t1 ≤ 3 * adjSz + 5 * n + 3)
    (h2 : t2 ≤ 4 * adjSz + 13 * n + 10)
    (h3 : t3 ≤ 4 * n + 2)
    (h4 : t4 ≤ 2 * adjSz + 13 * n + 10)
    (h5 : t5 ≤ 17 * sub1 + 52 * k1 + 20)
    (h6 : t6 ≤ 30 * sub2 + 156 * n + 65)
    (h7 : t7 ≤ 83 * m)
    (hs1 : sub1 ≤ adjSz) (hs2 : sub2 ≤ adjSz) (hk1 : k1 ≤ n)
    (hadj : adjSz = 2 * m) (hn : n ≤ m + 1) (hm : 1 ≤ m) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 800 * m ∧
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 56 * adjSz + 243 * n + 83 * m + 110 := by
  omega

/-- Specification of `solveMergeCB`: when `H_{k₀ - 1}` is a CB graph and `G[H_{≥ k₀}]` has no
even cycles, returns a cut achieving ratio `1/2 + n / (2m)` in `O(n + m)` ticks. -/
theorem solveMergeCB_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    (comps : List (TBDComp n)) (compId : Vector ℕ n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (hcid : ∀ (i : ℕ) (hi : i < comps.length) (v : Fin n),
      v ∈ (comps[i]'hi).verts → compId[v] = i)
    {k₀ : ℕ} (hk₀_pos : 0 < k₀) (hk₀_lt : k₀ < comps.length)
    (hno_tail : ¬ HasEvenCycle (G.induce (suffixVerts (tbdFinsets comps) k₀ : Set (Fin n))))
    (heven_prev : HasEvenCycle (G.induce (suffixVerts (tbdFinsets comps) (k₀ - 1) : Set (Fin n))))
    (hnot_ioc : ¬ IsIOCTree G (tbdFinsets comps) (k₀ - 1) (by rw [tbdFinsets_length]; omega)) :
    let col := (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'(by omega)).verts).ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'(by omega)).verts).time ≤
      800 * G.edgeFinset.card ∧
    (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'(by omega)).verts).time ≤
      56 * adjListSize A.adj + 243 * n + 83 * G.edgeFinset.card + 110 := by
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hk_lt : k₀ - 1 < comps.length := by omega
  have hsucc : (k₀ - 1) + 1 = k₀ := by omega
  change ¬ IsIOCTree G H (k₀ - 1) (by omega) at hnot_ioc
  have hprev_nd : (comps[k₀ - 1]'hk_lt).verts.Nodup :=
    (hnd (comps[k₀ - 1]'hk_lt) (List.getElem_mem hk_lt)).1
  obtain ⟨hm1_iff, hm1_t⟩ := buildCompWithCrossMask_spec A compId (k₀ - 1)
    (comps[k₀ - 1]'hk_lt).verts hprev_nd
  set mask1 := (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
  have hsym₁ : ∀ u v : Fin n, G.Adj u v →
      (keepECompWithCross compId (k₀ - 1) u v).ret =
        (keepECompWithCross compId (k₀ - 1) v u).ret := fun u v _ => by
    rw [(keepECompWithCross_spec compId (k₀ - 1) u v).1,
      (keepECompWithCross_spec compId (k₀ - 1) v u).1]
    exact Bool.or_comm _ _
  obtain ⟨hk1_le, hinj1, _, hiff1, hsurj1_m, hnd1, hadj1, hsz1, hE1_t⟩ :=
    extractMaskedGraphAdj_spec A mask1 (keepECompWithCross compId (k₀ - 1)) 2
      (fun u v => (keepECompWithCross_spec compId (k₀ - 1) u v).2) hsym₁
  set E₁ := (extractMaskedGraphAdj A.adj mask1 (keepECompWithCross compId (k₀ - 1))).ret
  obtain ⟨hm2_iff, hm2_t⟩ := buildSuffixMask_spec compId k₀
  set mask2 := (buildSuffixMask compId k₀).ret
  obtain ⟨hk2_le, hinj2, _, _, hsurj2_m, hnd2, hadj2, hsz2, hE2_t⟩ :=
    extractMaskedGraphAdj_spec A mask2 (fun _ _ => pure true) 0 (fun _ _ => le_rfl)
      (fun _ _ _ => rfl)
  set E₂ := (extractMaskedGraphAdj A.adj mask2 (fun _ _ => pure true)).ret
  have hsurj1 : ∀ v : Fin n, (∃ i : Fin E₁.k, E₁.toOrig[i] = v) ↔
      v ∈ (comps[k₀ - 1]'hk_lt).verts ∨
        (k₀ - 1 < compId[v] ∧ ∃ u ∈ (comps[k₀ - 1]'hk_lt).verts, G.Adj u v) :=
    fun v => (hsurj1_m v).trans (hm1_iff v)
  have hsurj2_ge : ∀ v : Fin n,
      (∃ j : Fin E₂.k, E₂.toOrig[j] = v) ↔ (k₀ - 1) + 1 ≤ compId[v] :=
    fun v => (hsurj2_m v).trans (by rw [hsucc]; exact hm2_iff v)
  obtain ⟨hG1_conn, hsurj2_suf, hdisj_E, hpart_E, _⟩ :=
    extractCompWithCross_props comps compId htbd hcid (k := k₀ - 1) (by omega) E₁ E₂
      hinj1 hsurj1 hsurj2_ge
  let kE₁ : Fin n → Fin n → Bool :=
    fun u v => (compId[u] == k₀ - 1) || (compId[v] == k₀ - 1)
  let hsym₁' : ∀ u v : Fin n, G.Adj u v → kE₁ u v = kE₁ v u :=
    fun u v _ => Bool.or_comm _ _
  let G₁ := maskedSimpleGraph G kE₁ hsym₁' E₁
  let G₂ := maskedSimpleGraph G (fun _ _ => true) (fun _ _ _ => rfl) E₂
  let A₁ : AdjList G₁ := ⟨E₁.adj, hnd1, fun i j => (hadj1 i j).trans (by
    rw [maskedSimpleGraph_adj, maskedSimpleGraph_adj,
      (keepECompWithCross_spec compId (k₀ - 1) _ _).1])⟩
  let A₂ : AdjList G₂ := ⟨E₂.adj, hnd2, hadj2⟩
  have hsurj2' : ∀ v : Fin n,
      (∃ j : Fin E₂.k, E₂.toOrig[j] = v) ↔ v ∈ suffixVerts H k₀ := by
    have hsu : suffixVerts H ((k₀ - 1) + 1) = suffixVerts H k₀ := congrArg (suffixVerts H) hsucc
    exact fun v => (hsurj2_suf v).trans (by rw [hsu])
  let φ₂ : G₂ ≃g G.induce (suffixVerts H k₀ : Set (Fin n)) :=
    extractedIsoInduce hinj2 hsurj2'
  have hG2_conn : G₂.Connected := iso_connected φ₂ (htbd.connected_suffix k₀ (by omega))
  have hk2_pos : 0 < E₂.k := Fin.pos hG2_conn.nonempty.some
  have hG2_no : ¬ HasEvenCycle G₂ := fun h => hno_tail (iso_hasEvenCycle φ₂ h)
  have hodd_G2 : oddCycleCount G₂ = iocCountFrom G H (k₀ - 1) := by
    rw [iso_oddCycleCount φ₂,
      (htbd.evenCycleFree_suffix_structure k₀ (by omega) hno_tail).2.2.1,
      ← (htbd.evenCycleFree_suffix_structure k₀ (by omega) hno_tail).2.2.2.1,
      (iocCountFrom_pred hk₀_pos (by omega)).2 hnot_ioc]
  have hodd_G2_le : oddCycleCount G₂ ≤ G₂.edgeFinset.card := by
    obtain ⟨H₂, hH₂⟩ := exists_treeBipartiteDecomp hG2_conn
    have h1 := (hH₂.maxCut_eq_of_not_hasEvenCycle hG2_conn hG2_no).2.2.1
    rw [Fintype.card_fin] at h1; omega
  obtain ⟨hedge_sum, hcut_sum⟩ := cutSizeBool_induce_eq_add_of_edge_partition G
    (suffixVerts H (k₀ - 1)) hinj1 hinj2 hdisj_E hpart_E
  change (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card =
      G₁.edgeFinset.card + G₂.edgeFinset.card at hedge_sum
  change ∀ c : Fin n → Bool,
      cutSizeBool (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) (fun z => c z.1) =
        cutSizeBool G₁ (fun i => c E₁.toOrig[i]) +
        cutSizeBool G₂ (fun j => c E₂.toOrig[j]) at hcut_sum
  have hmc_upper : maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) +
      oddCycleCount G₂ ≤
        (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card := by
    obtain ⟨c, hc_eq⟩ := exists_maxCut_bool_induce G (suffixVerts H (k₀ - 1))
    have h1 := cutSizeBool_le_card_edgeFinset G₁ (fun i => c E₁.toOrig[i])
    have h2 := cutSizeBool_le_sub_odd_of_evenCycleFree hG2_conn hG2_no (fun j => c E₂.toOrig[j])
    have hs := hcut_sum c
    omega
  have hbip_spec := bipartiteOrOddCycle_spec A₁
  have hbip_t : (bipartiteOrOddCycle E₁.adj).time ≤
      17 * adjListSize E₁.adj + 52 * E₁.k + 20 := bipartiteOrOddCycle_time_le A₁
  have hn_le : n ≤ G.edgeFinset.card + 1 := by
    simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
  have hadj_sz : adjListSize A.adj = 2 * G.edgeFinset.card :=
    A.adjListSize_eq_two_mul_card_edgeFinset
  cases hbip : (bipartiteOrOddCycle E₁.adj).ret with
  | oddCycle edges =>
    have hbip' : (bipartiteOrOddCycle A₁.adj).ret = .oddCycle edges := hbip
    rw [hbip'] at hbip_spec
    have hnot_bip1 : ¬ G₁.IsBipartite := hbip_spec.2.2.2.2.2
    have hstrict : maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) +
        iocCountFrom G H (k₀ - 1) <
        (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card := by
      obtain ⟨c, hc_eq⟩ := exists_maxCut_bool_induce G (suffixVerts H (k₀ - 1))
      have h1 := cutSizeBool_add_one_le_of_not_isBipartite hnot_bip1 (fun i => c E₁.toOrig[i])
      have h2 := cutSizeBool_le_sub_odd_of_evenCycleFree hG2_conn hG2_no (fun j => c E₂.toOrig[j])
      have hs := hcut_sum c
      omega
    obtain ⟨happrox, hrun_t⟩ :=
      lemma_3_strict_suffix_bound_of_tbd A hconn hm comps htbd hnd (k₀ - 1) hstrict
    have hbip_raw : (bipartiteOrOddCycle
        (extractMaskedGraphAdj A.adj
          (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
          (keepECompWithCross compId (k₀ - 1))).ret.adj).ret = .oddCycle edges := hbip
    have hret_eq : (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).ret =
        (do let init0 ← vinit n false
            extendFromSuffixCut A.adj comps comps.length init0).ret := by
      unfold solveMergeCB
      simp only [TimeM.ret_bind]
      rw [hbip_raw]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
    have htm_eq : (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).time =
        (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).time +
        ((extractMaskedGraphAdj A.adj mask1 (keepECompWithCross compId (k₀ - 1))).time +
        ((buildSuffixMask compId k₀).time +
        ((extractMaskedGraphAdj A.adj mask2 (fun _ _ => pure true)).time +
        ((bipartiteOrOddCycle E₁.adj).time + (0 +
          (do let init0 ← vinit n false
              extendFromSuffixCut A.adj comps comps.length init0).time))))) := by
      unfold solveMergeCB
      simp only [TimeM.time_bind]
      rw [hbip_raw]
      simp only [TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
      rfl
    have hbds := combine_mergeCB_time hm1_t hE1_t hm2_t hE2_t hbip_t (Nat.zero_le _) hrun_t
      hsz1 hsz2 hk1_le hadj_sz hn_le hm
    dsimp only
    rw [hret_eq, htm_eq]
    exact ⟨happrox, hbds.1, hbds.2⟩
  | coloring col₁ =>
    have hbip' : (bipartiteOrOddCycle A₁.adj).ret = .coloring col₁ := hbip
    rw [hbip'] at hbip_spec
    obtain ⟨hprop₁, _, hcut₁⟩ := hbip_spec
    obtain ⟨hgl_some, hgl_none, hgl_t⟩ :=
      tryGlueBipartiteAndECF_spec hG1_conn col₁ hprop₁ hinj1 hiff1 hk1_le A₂ rfl hk2_pos
        hk2_le hG2_conn hG2_no hinj2
    have hbip_raw : (bipartiteOrOddCycle
        (extractMaskedGraphAdj A.adj
          (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
          (keepECompWithCross compId (k₀ - 1))).ret.adj).ret = .coloring col₁ := hbip
    cases hgl : (tryGlueBipartiteAndECF E₁ col₁ E₂).ret with
    | some initCol =>
      obtain ⟨hag₁, hcut₂⟩ := hgl_some initCol hgl
      have hinit_cut : cutSizeBool (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n)))
          (fun z => initCol[z.1]) =
          (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card -
            oddCycleCount G₂ := by
        rw [hcut_sum (fun v => initCol[v]), hcut₂]
        have hfn1 : (fun i : Fin E₁.k => initCol[E₁.toOrig[i]]) = (fun i => col₁[i]) :=
          funext hag₁
        rw [hfn1, hcut₁, hedge_sum]; omega
      have hinit_max : cutSizeBool (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n)))
          (fun z => initCol[z.1]) =
          maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) := by
        have hle := cutSizeBool_le_maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n)))
          (fun z => initCol[z.1])
        omega
      obtain ⟨happrox, hext_t⟩ :=
        lemma_2_even_cycle_suffix A hconn hm comps htbd hnd (k₀ - 1) hk_lt heven_prev initCol
          hinit_max
      have hgl_raw : (tryGlueBipartiteAndECF
          (extractMaskedGraphAdj A.adj
            (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
            (keepECompWithCross compId (k₀ - 1))).ret col₁
          (extractMaskedGraphAdj A.adj (buildSuffixMask compId k₀).ret
            (fun _ _ => pure true)).ret).ret = some initCol := hgl
      have hret_eq : (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).ret =
          (extendFromSuffixCut A.adj comps (k₀ - 1) initCol).ret := by
        unfold solveMergeCB
        simp only [TimeM.ret_bind]
        rw [hbip_raw]
        simp only [TimeM.ret_bind]
        rw [hgl_raw]
      have htm_eq : (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).time =
          (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).time +
          ((extractMaskedGraphAdj A.adj mask1 (keepECompWithCross compId (k₀ - 1))).time +
          ((buildSuffixMask compId k₀).time +
          ((extractMaskedGraphAdj A.adj mask2 (fun _ _ => pure true)).time +
          ((bipartiteOrOddCycle E₁.adj).time + ((tryGlueBipartiteAndECF E₁ col₁ E₂).time +
            (extendFromSuffixCut A.adj comps (k₀ - 1) initCol).time))))) := by
        unfold solveMergeCB
        simp only [TimeM.time_bind]
        rw [hbip_raw]
        simp only [TimeM.time_bind]
        rw [hgl_raw]
      have hbds := combine_mergeCB_time hm1_t hE1_t hm2_t hE2_t hbip_t hgl_t
        (hext_t.trans (by omega : 80 * G.edgeFinset.card ≤ 83 * G.edgeFinset.card))
        hsz1 hsz2 hk1_le hadj_sz hn_le hm
      dsimp only
      rw [hret_eq, htm_eq]
      exact ⟨happrox, hbds.1, hbds.2⟩
    | none =>
      have hstrict : maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) +
          iocCountFrom G H (k₀ - 1) <
          (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card := by
        by_contra hge
        push Not at hge
        obtain ⟨c, hc_eq⟩ := exists_maxCut_bool_induce G (suffixVerts H (k₀ - 1))
        have h1 := cutSizeBool_le_card_edgeFinset G₁ (fun i => c E₁.toOrig[i])
        have h2 := cutSizeBool_le_sub_odd_of_evenCycleFree hG2_conn hG2_no
          (fun j => c E₂.toOrig[j])
        have hs := hcut_sum c
        have htight := nat_tight_sum_eq_zero h1 h2
          (by rw [← hedge_sum, ← hs, hc_eq, hodd_G2]; exact hge) hodd_G2_le
        exact hgl_none hgl c (cutSizeBool_eq_card_edgeFinset_iff.mp htight.1) htight.2
      obtain ⟨happrox, hrun_t⟩ :=
        lemma_3_strict_suffix_bound_of_tbd A hconn hm comps htbd hnd (k₀ - 1) hstrict
      have hgl_raw : (tryGlueBipartiteAndECF
          (extractMaskedGraphAdj A.adj
            (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
            (keepECompWithCross compId (k₀ - 1))).ret col₁
          (extractMaskedGraphAdj A.adj (buildSuffixMask compId k₀).ret
            (fun _ _ => pure true)).ret).ret = none := hgl
      have hret_eq : (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).ret =
          (do let init0 ← vinit n false
              extendFromSuffixCut A.adj comps comps.length init0).ret := by
        unfold solveMergeCB
        simp only [TimeM.ret_bind]
        rw [hbip_raw]
        simp only [TimeM.ret_bind]
        rw [hgl_raw]
        simp only [TimeM.ret_bind]
      have htm_eq : (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).time =
          (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).time +
          ((extractMaskedGraphAdj A.adj mask1 (keepECompWithCross compId (k₀ - 1))).time +
          ((buildSuffixMask compId k₀).time +
          ((extractMaskedGraphAdj A.adj mask2 (fun _ _ => pure true)).time +
          ((bipartiteOrOddCycle E₁.adj).time + ((tryGlueBipartiteAndECF E₁ col₁ E₂).time +
            (do let init0 ← vinit n false
                extendFromSuffixCut A.adj comps comps.length init0).time))))) := by
        unfold solveMergeCB
        simp only [TimeM.time_bind]
        rw [hbip_raw]
        simp only [TimeM.time_bind]
        rw [hgl_raw]
        rfl
      have hbds := combine_mergeCB_time hm1_t hE1_t hm2_t hE2_t hbip_t hgl_t hrun_t
        hsz1 hsz2 hk1_le hadj_sz hn_le hm
      dsimp only
      rw [hret_eq, htm_eq]
      exact ⟨happrox, hbds.1, hbds.2⟩

end Branch3MergeCB

section Branch4MergeIOCThm2

/-- Single iteration of Theorem 2's IOC merge loop: deletes edge `e` from `E₁`, checks whether
`E₁ - e` is bipartite, and glues its 2-coloring with `E₂` via Lemma 4. -/
def tryDeleteEdgeGlue {n : ℕ} (E₁ E₂ : ExtractedGraph n) (acc : Option (Vector Bool n))
    (e : Fin E₁.k × Fin E₁.k) : TimeM ℕ (Option (Vector Bool n)) := do
  match acc with
  | some col => pure (some col)
  | none => do
    let adjDel ← deleteEdgeAdj E₁.adj e.1 e.2
    let bip ← bipartiteOrOddCycle adjDel
    match bip with
    | .oddCycle _ => pure none
    | .coloring col₁ => tryGlueBipartiteAndECF E₁ col₁ E₂

/-- Branch 4 solver (`O(nm)` ticks, Theorem 2): merges an IOC tree `H_{k₀ - 1}` with an
even-cycle-free suffix `H_{≥ k₀}` by trying single-edge deletions along an odd cycle of `G'`. -/
def solveMergeIOCThm2 {n : ℕ} (adj : Vector (List (Fin n)) n) (comps : List (TBDComp n))
    (compId : Vector ℕ n) (k₀ : ℕ) (vertsPrev : List (Fin n)) :
    TimeM ℕ (Vector Bool n) := do
  let mask1 ← buildCompWithCrossMask adj compId (k₀ - 1) vertsPrev
  let E₁ ← extractMaskedGraphAdj adj mask1 (keepECompWithCross compId (k₀ - 1))
  let mask2 ← buildSuffixMask compId k₀
  let E₂ ← extractMaskedGraphAdj adj mask2 (fun _ _ => pure true)
  let bip ← bipartiteOrOddCycle E₁.adj
  let glued ← match bip with
    | .coloring col₁ => tryGlueBipartiteAndECF E₁ col₁ E₂
    | .oddCycle edges => listFoldM edges none (tryDeleteEdgeGlue E₁ E₂)
  match glued with
  | some initCol => extendFromSuffixCut adj comps (k₀ - 1) initCol
  | none => do
    let init0 ← vinit n false
    extendFromSuffixCut adj comps comps.length init0

private theorem combine_mergeIOC2_time {t1 t2 t3 t4 t5 t6 t7 adjSz sub1 k1 len m n : ℕ}
    (h1 : t1 ≤ 3 * adjSz + 5 * n + 3)
    (h2 : t2 ≤ 4 * adjSz + 13 * n + 10)
    (h3 : t3 ≤ 4 * n + 2)
    (h4 : t4 ≤ 2 * adjSz + 13 * n + 10)
    (h5 : t5 ≤ 17 * sub1 + 52 * k1 + 20)
    (h6 : t6 ≤ len * (51 * adjSz + 208 * n + 92) + 1)
    (h7 : t7 ≤ 83 * m)
    (hs1 : sub1 ≤ adjSz) (hk1 : k1 ≤ n) (hlen : len ≤ n)
    (hadj : adjSz = 2 * m) (hn : n ≤ m + 1) (hm : 1 ≤ m) (hn1 : 1 ≤ n) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 1100 * n * m := by
  let nm := n * m
  have hper : 51 * adjSz + 208 * n + 92 ≤ 610 * m := by omega
  have hmul : len * (51 * adjSz + 208 * n + 92) ≤ 610 * nm := by
    have := Nat.mul_le_mul hlen hper
    have hc : n * (610 * m) = 610 * nm := by dsimp only [nm]; ring
    omega
  have hpre : t1 + t2 + t3 + t4 + t5 + t7 + 1 ≤ 370 * m := by omega
  have h1nm : 370 * m ≤ 370 * nm := by
    have := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 370 hn1)
    have hc : 370 * 1 * m = 370 * m := by ring
    have hc2 : 370 * n * m = 370 * nm := by dsimp only [nm]; ring
    omega
  have hgoal : 1100 * n * m = 1100 * nm := by dsimp only [nm]; ring
  omega

private theorem tryDeleteEdgeGlue_step_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {E₁ E₂ : ExtractedGraph n}
    {G₁ : SimpleGraph (Fin E₁.k)} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph (Fin E₂.k)} [DecidableRel G₂.Adj]
    (A₁ : AdjList G₁) (hA₁ : A₁.adj = E₁.adj)
    (A₂ : AdjList G₂) (hA₂ : A₂.adj = E₂.adj)
    (hinj1 : Function.Injective fun i : Fin E₁.k => E₁.toOrig[i])
    (hiff1 : ∀ (v : Fin n) (i : Fin E₁.k), E₁.toSub[v] = some i ↔ E₁.toOrig[i] = v)
    (hk1_le : E₁.k ≤ n) (hk2_pos : 0 < E₂.k) (hk2_le : E₂.k ≤ n)
    (hinj2 : Function.Injective fun j : Fin E₂.k => E₂.toOrig[j])
    (hG1_conn : G₁.Connected) (hG2_conn : G₂.Connected) (hG2_no : ¬ HasEvenCycle G₂)
    (hodd_le : oddCycleCount G₂ ≤ G₂.edgeFinset.card)
    (hG1_epos : 1 ≤ G₁.edgeFinset.card)
    (hedge_sum : (G.induce (S : Set (Fin n))).edgeFinset.card =
      G₁.edgeFinset.card + G₂.edgeFinset.card)
    (hcut_sum : ∀ c : Fin n → Bool,
      cutSizeBool (G.induce (S : Set (Fin n))) (fun z => c z.1) =
        cutSizeBool G₁ (fun i => c E₁.toOrig[i]) + cutSizeBool G₂ (fun j => c E₂.toOrig[j]))
    (hmc_upper : maxCut (G.induce (S : Set (Fin n))) + (oddCycleCount G₂ + 1) ≤
      (G.induce (S : Set (Fin n))).edgeFinset.card)
    {top : Fin E₁.k} {cyc : G₁.Walk top top} (hcyc_is : cyc.IsCycle)
    {e : Fin E₁.k × Fin E₁.k} (he_adj : G₁.Adj e.1 e.2) (he_cyc : s(e.1, e.2) ∈ cyc.edges)
    {adjSz : ℕ} (hsz1 : adjListSize E₁.adj ≤ adjSz) (hsz2 : adjListSize E₂.adj ≤ adjSz) :
    (∀ initCol : Vector Bool n, (tryDeleteEdgeGlue E₁ E₂ none e).ret = some initCol →
      cutSizeBool (G.induce (S : Set (Fin n))) (fun z => initCol[z.1]) =
        maxCut (G.induce (S : Set (Fin n)))) ∧
    ((tryDeleteEdgeGlue E₁ E₂ none e).ret = none →
      ∀ c : Fin n → Bool,
        (∀ u v : Fin E₁.k, (G₁.deleteEdges {s(e.1, e.2)}).Adj u v →
          c E₁.toOrig[u] ≠ c E₁.toOrig[v]) →
        cutSizeBool G₂ (fun j => c E₂.toOrig[j]) ≠
          G₂.edgeFinset.card - oddCycleCount G₂) ∧
    (tryDeleteEdgeGlue E₁ E₂ none e).time ≤ 51 * adjSz + 208 * n + 91 := by
  have hdel_conn : (G₁.deleteEdges {s(e.1, e.2)}).Connected :=
    connected_deleteEdges_of_mem_cycle hG1_conn hcyc_is he_cyc
  obtain ⟨hnd_d, hadj_d, hsz_d⟩ := deleteEdgeAdj_spec A₁ e.1 e.2
  rw [hA₁] at hnd_d hadj_d hsz_d
  have hdel_t := deleteEdgeAdj_time_le E₁.adj e.1 e.2
  set adjDel := (deleteEdgeAdj E₁.adj e.1 e.2).ret
  let Gdel := G₁.deleteEdges {s(e.1, e.2)}
  let Adel : AdjList Gdel := ⟨adjDel, hnd_d, hadj_d⟩
  have hbipd_spec := bipartiteOrOddCycle_spec Adel
  have hbipd_t : (bipartiteOrOddCycle adjDel).time ≤
      17 * adjListSize adjDel + 52 * E₁.k + 20 := bipartiteOrOddCycle_time_le Adel
  cases hbd : (bipartiteOrOddCycle adjDel).ret with
  | oddCycle _ =>
    have hbd' : (bipartiteOrOddCycle Adel.adj).ret = .oddCycle _ := hbd
    rw [hbd'] at hbipd_spec
    have hnot_bd : ¬ Gdel.IsBipartite := hbipd_spec.2.2.2.2.2
    have hbd_raw : (bipartiteOrOddCycle (deleteEdgeAdj E₁.adj e.1 e.2).ret).ret =
        .oddCycle _ := hbd
    have hret_n : (tryDeleteEdgeGlue E₁ E₂ none e).ret = none := by
      unfold tryDeleteEdgeGlue; simp only [TimeM.ret_bind]; rw [hbd_raw]; rfl
    have htm_n : (tryDeleteEdgeGlue E₁ E₂ none e).time =
        (deleteEdgeAdj E₁.adj e.1 e.2).time + (bipartiteOrOddCycle adjDel).time := by
      unfold tryDeleteEdgeGlue; simp only [TimeM.time_bind]; rw [hbd_raw]; simp [adjDel]
    refine ⟨(fun initCol h => by rw [hret_n] at h; cases h), fun _ c hc_prop _ => ?_, ?_⟩
    · exact hnot_bd (isBipartite_of_bool_coloring (fun u => c E₁.toOrig[u]) hc_prop)
    · rw [htm_n]; omega
  | coloring col₁ =>
    have hbd' : (bipartiteOrOddCycle Adel.adj).ret = .coloring col₁ := hbd
    rw [hbd'] at hbipd_spec
    obtain ⟨hprop_del, _, _⟩ := hbipd_spec
    obtain ⟨hgl_some, hgl_none, hgl_t⟩ :=
      tryGlueBipartiteAndECF_spec hdel_conn col₁ hprop_del hinj1 hiff1 hk1_le A₂ hA₂ hk2_pos
        hk2_le hG2_conn hG2_no hinj2
    have hbd_raw : (bipartiteOrOddCycle (deleteEdgeAdj E₁.adj e.1 e.2).ret).ret =
        .coloring col₁ := hbd
    have hret_c : (tryDeleteEdgeGlue E₁ E₂ none e).ret =
        (tryGlueBipartiteAndECF E₁ col₁ E₂).ret := by
      unfold tryDeleteEdgeGlue; simp only [TimeM.ret_bind]; rw [hbd_raw]
    have htm_c : (tryDeleteEdgeGlue E₁ E₂ none e).time =
        (deleteEdgeAdj E₁.adj e.1 e.2).time +
          ((bipartiteOrOddCycle adjDel).time + (tryGlueBipartiteAndECF E₁ col₁ E₂).time) := by
      unfold tryDeleteEdgeGlue; simp only [TimeM.time_bind]; rw [hbd_raw]
    refine ⟨fun initCol hs => ?_, fun hn => ?_, by rw [htm_c]; omega⟩
    · rw [hret_c] at hs
      obtain ⟨hag₁, hcut₂⟩ := hgl_some initCol hs
      have hge1 : G₁.edgeFinset.card - 1 ≤
          cutSizeBool G₁ (fun i => initCol[E₁.toOrig[i]]) := by
        have hfn1 : (fun i : Fin E₁.k => initCol[E₁.toOrig[i]]) = (fun i => col₁[i]) :=
          funext hag₁
        rw [hfn1]
        exact cutSizeBool_ge_sub_one_of_proper_deleteEdge he_adj hprop_del
      have hcut_tot := hcut_sum (fun v => initCol[v])
      have hle_mc := cutSizeBool_le_maxCut (G.induce (S : Set (Fin n))) (fun z => initCol[z.1])
      omega
    · rw [hret_c] at hn
      exact hgl_none hn

private theorem listFoldM_tryDeleteEdgeGlue_spec {n : ℕ} (E₁ E₂ : ExtractedGraph n)
    (P : Vector Bool n → Prop) (B : ℕ) (L : List (Fin E₁.k × Fin E₁.k))
    (acc : Option (Vector Bool n))
    (hstep : ∀ e ∈ L,
      (∀ c, (tryDeleteEdgeGlue E₁ E₂ none e).ret = some c → P c) ∧
      (tryDeleteEdgeGlue E₁ E₂ none e).time ≤ B)
    (hacc : ∀ c, acc = some c → P c) :
    (∀ c, (listFoldM L acc (tryDeleteEdgeGlue E₁ E₂)).ret = some c → P c) ∧
    ((listFoldM L acc (tryDeleteEdgeGlue E₁ E₂)).ret = none →
      acc = none ∧ ∀ e ∈ L, (tryDeleteEdgeGlue E₁ E₂ none e).ret = none) ∧
    (listFoldM L acc (tryDeleteEdgeGlue E₁ E₂)).time ≤ L.length * (B + 1) + 1 := by
  induction L generalizing acc with
  | nil =>
    exact ⟨hacc, fun hn => ⟨hn, fun _ h => by cases h⟩, by simp ⟩
  | cons e es ih =>
    have hes : ∀ x ∈ es,
        (∀ c, (tryDeleteEdgeGlue E₁ E₂ none x).ret = some c → P c) ∧
        (tryDeleteEdgeGlue E₁ E₂ none x).time ≤ B :=
      fun x hx => hstep x (List.mem_cons_of_mem e hx)
    cases acc with
    | some col =>
      have hst_r : (tryDeleteEdgeGlue E₁ E₂ (some col) e).ret = some col := rfl
      have hst_t : (tryDeleteEdgeGlue E₁ E₂ (some col) e).time = 0 := rfl
      obtain ⟨ih1, ih2, iht⟩ := ih (some col) hes hacc
      have hcr : (listFoldM (e :: es) (some col) (tryDeleteEdgeGlue E₁ E₂)).ret =
          (listFoldM es (some col) (tryDeleteEdgeGlue E₁ E₂)).ret := by
        simp [hst_r]
      have hct : (listFoldM (e :: es) (some col) (tryDeleteEdgeGlue E₁ E₂)).time =
          1 + (listFoldM es (some col) (tryDeleteEdgeGlue E₁ E₂)).time := by
        simp [hst_r, hst_t]
      rw [hcr, hct, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact ⟨ih1, (fun hn => by cases (ih2 hn).1), by omega⟩
    | none =>
      obtain ⟨hs_some, hs_t⟩ := hstep e List.mem_cons_self
      set acc1 := (tryDeleteEdgeGlue E₁ E₂ none e).ret
      obtain ⟨ih1, ih2, iht⟩ := ih acc1 hes hs_some
      have hcr : (listFoldM (e :: es) none (tryDeleteEdgeGlue E₁ E₂)).ret =
          (listFoldM es acc1 (tryDeleteEdgeGlue E₁ E₂)).ret := by simp [acc1]
      have hct : (listFoldM (e :: es) none (tryDeleteEdgeGlue E₁ E₂)).time =
          1 + (tryDeleteEdgeGlue E₁ E₂ none e).time +
            (listFoldM es acc1 (tryDeleteEdgeGlue E₁ E₂)).time := by
        simp only [listFoldM_cons_time, acc1]; omega
      rw [hcr, hct, List.length_cons, Nat.add_mul, Nat.one_mul]
      refine ⟨ih1, fun hn => ⟨rfl, fun x hx => ?_⟩, by omega⟩
      obtain ⟨hacc1_n, hes_n⟩ := ih2 hn
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hacc1_n
      · exact hes_n x hx'

/-- Specification of `solveMergeIOCThm2`: when `H_{k₀ - 1}` is an IOC tree and `G[H_{≥ k₀}]`
has no even cycles, returns a cut achieving ratio `1/2 + n / (2m)` in `≤ 1100 * n * m` ticks. -/
theorem solveMergeIOCThm2_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    (comps : List (TBDComp n)) (compId : Vector ℕ n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (hcid : ∀ (i : ℕ) (hi : i < comps.length) (v : Fin n),
      v ∈ (comps[i]'hi).verts → compId[v] = i)
    {k₀ : ℕ} (hk₀_pos : 0 < k₀) (hk₀_lt : k₀ < comps.length)
    (hno_tail : ¬ HasEvenCycle (G.induce (suffixVerts (tbdFinsets comps) k₀ : Set (Fin n))))
    (heven_prev : HasEvenCycle (G.induce (suffixVerts (tbdFinsets comps) (k₀ - 1) : Set (Fin n))))
    (hioc : IsIOCTree G (tbdFinsets comps) (k₀ - 1) (by rw [tbdFinsets_length]; omega)) :
    let col := (solveMergeIOCThm2 A.adj comps compId k₀ (comps[k₀ - 1]'(by omega)).verts).ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (solveMergeIOCThm2 A.adj comps compId k₀ (comps[k₀ - 1]'(by omega)).verts).time ≤
      1100 * n * G.edgeFinset.card := by
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hk_lt : k₀ - 1 < comps.length := by omega
  have hsucc : (k₀ - 1) + 1 = k₀ := by omega
  change IsIOCTree G H (k₀ - 1) (by omega) at hioc
  have hprev_nd : (comps[k₀ - 1]'hk_lt).verts.Nodup :=
    (hnd (comps[k₀ - 1]'hk_lt) (List.getElem_mem hk_lt)).1
  obtain ⟨hm1_iff, hm1_t⟩ := buildCompWithCrossMask_spec A compId (k₀ - 1)
    (comps[k₀ - 1]'hk_lt).verts hprev_nd
  set mask1 := (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
  have hsym₁ : ∀ u v : Fin n, G.Adj u v →
      (keepECompWithCross compId (k₀ - 1) u v).ret =
        (keepECompWithCross compId (k₀ - 1) v u).ret := fun u v _ => by
    rw [(keepECompWithCross_spec compId (k₀ - 1) u v).1,
      (keepECompWithCross_spec compId (k₀ - 1) v u).1]
    exact Bool.or_comm _ _
  obtain ⟨hk1_le, hinj1, _, hiff1, hsurj1_m, hnd1, hadj1, hsz1, hE1_t⟩ :=
    extractMaskedGraphAdj_spec A mask1 (keepECompWithCross compId (k₀ - 1)) 2
      (fun u v => (keepECompWithCross_spec compId (k₀ - 1) u v).2) hsym₁
  set E₁ := (extractMaskedGraphAdj A.adj mask1 (keepECompWithCross compId (k₀ - 1))).ret
  obtain ⟨hm2_iff, hm2_t⟩ := buildSuffixMask_spec compId k₀
  set mask2 := (buildSuffixMask compId k₀).ret
  obtain ⟨hk2_le, hinj2, _, _, hsurj2_m, hnd2, hadj2, hsz2, hE2_t⟩ :=
    extractMaskedGraphAdj_spec A mask2 (fun _ _ => pure true) 0 (fun _ _ => le_rfl)
      (fun _ _ _ => rfl)
  set E₂ := (extractMaskedGraphAdj A.adj mask2 (fun _ _ => pure true)).ret
  have hsurj1 : ∀ v : Fin n, (∃ i : Fin E₁.k, E₁.toOrig[i] = v) ↔
      v ∈ (comps[k₀ - 1]'hk_lt).verts ∨
        (k₀ - 1 < compId[v] ∧ ∃ u ∈ (comps[k₀ - 1]'hk_lt).verts, G.Adj u v) :=
    fun v => (hsurj1_m v).trans (hm1_iff v)
  have hsurj2_ge : ∀ v : Fin n,
      (∃ j : Fin E₂.k, E₂.toOrig[j] = v) ↔ (k₀ - 1) + 1 ≤ compId[v] :=
    fun v => (hsurj2_m v).trans (by rw [hsucc]; exact hm2_iff v)
  obtain ⟨hG1_conn, hsurj2_suf, hdisj_E, hpart_E, hG1_not_bip_fn⟩ :=
    extractCompWithCross_props comps compId htbd hcid (k := k₀ - 1) (by omega) E₁ E₂
      hinj1 hsurj1 hsurj2_ge
  let kE₁ : Fin n → Fin n → Bool :=
    fun u v => (compId[u] == k₀ - 1) || (compId[v] == k₀ - 1)
  let hsym₁' : ∀ u v : Fin n, G.Adj u v → kE₁ u v = kE₁ v u :=
    fun u v _ => Bool.or_comm _ _
  let G₁ := maskedSimpleGraph G kE₁ hsym₁' E₁
  let G₂ := maskedSimpleGraph G (fun _ _ => true) (fun _ _ _ => rfl) E₂
  let A₁ : AdjList G₁ := ⟨E₁.adj, hnd1, fun i j => (hadj1 i j).trans (by
    rw [maskedSimpleGraph_adj, maskedSimpleGraph_adj,
      (keepECompWithCross_spec compId (k₀ - 1) _ _).1])⟩
  let A₂ : AdjList G₂ := ⟨E₂.adj, hnd2, hadj2⟩
  have hG1_not_bip : ¬ G₁.IsBipartite := hG1_not_bip_fn hioc
  have hsurj2' : ∀ v : Fin n,
      (∃ j : Fin E₂.k, E₂.toOrig[j] = v) ↔ v ∈ suffixVerts H k₀ := by
    have hsu : suffixVerts H ((k₀ - 1) + 1) = suffixVerts H k₀ := congrArg (suffixVerts H) hsucc
    exact fun v => (hsurj2_suf v).trans (by rw [hsu])
  let φ₂ : G₂ ≃g G.induce (suffixVerts H k₀ : Set (Fin n)) :=
    extractedIsoInduce hinj2 hsurj2'
  have hG2_conn : G₂.Connected := iso_connected φ₂ (htbd.connected_suffix k₀ (by omega))
  have hk2_pos : 0 < E₂.k := Fin.pos hG2_conn.nonempty.some
  have hG2_no : ¬ HasEvenCycle G₂ := fun h => hno_tail (iso_hasEvenCycle φ₂ h)
  have hodd_G2 : oddCycleCount G₂ + 1 = iocCountFrom G H (k₀ - 1) := by
    rw [iso_oddCycleCount φ₂,
      (htbd.evenCycleFree_suffix_structure k₀ (by omega) hno_tail).2.2.1,
      ← (htbd.evenCycleFree_suffix_structure k₀ (by omega) hno_tail).2.2.2.1,
      (iocCountFrom_pred hk₀_pos (by omega)).1 hioc]
  have hodd_G2_le : oddCycleCount G₂ ≤ G₂.edgeFinset.card := by
    obtain ⟨H₂, hH₂⟩ := exists_treeBipartiteDecomp hG2_conn
    have h1 := (hH₂.maxCut_eq_of_not_hasEvenCycle hG2_conn hG2_no).2.2.1
    rw [Fintype.card_fin] at h1; omega
  obtain ⟨hedge_sum, hcut_sum⟩ := cutSizeBool_induce_eq_add_of_edge_partition G
    (suffixVerts H (k₀ - 1)) hinj1 hinj2 hdisj_E hpart_E
  change (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card =
      G₁.edgeFinset.card + G₂.edgeFinset.card at hedge_sum
  change ∀ c : Fin n → Bool,
      cutSizeBool (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) (fun z => c z.1) =
        cutSizeBool G₁ (fun i => c E₁.toOrig[i]) +
        cutSizeBool G₂ (fun j => c E₂.toOrig[j]) at hcut_sum
  have hbip_spec := bipartiteOrOddCycle_spec A₁
  have hbip_t : (bipartiteOrOddCycle E₁.adj).time ≤
      17 * adjListSize E₁.adj + 52 * E₁.k + 20 := bipartiteOrOddCycle_time_le A₁
  cases hbip : (bipartiteOrOddCycle E₁.adj).ret with
  | coloring col₁ =>
    have hbip' : (bipartiteOrOddCycle A₁.adj).ret = .coloring col₁ := hbip
    rw [hbip'] at hbip_spec
    exact absurd hbip_spec.2.1 hG1_not_bip
  | oddCycle edges =>
    have hbip' : (bipartiteOrOddCycle A₁.adj).ret = .oddCycle edges := hbip
    rw [hbip'] at hbip_spec
    obtain ⟨hedges_len, _, hall_adj, ⟨top, cyc, hcyc_is, _, hcov⟩, huncut, _⟩ := hbip_spec
    have hG1_epos : 1 ≤ G₁.edgeFinset.card := by
      have := cutSizeBool_add_one_le_of_not_isBipartite hG1_not_bip (fun _ => false); omega
    have hmc_upper : maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) +
        (oddCycleCount G₂ + 1) ≤
        (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card := by
      obtain ⟨c, hc_eq⟩ := exists_maxCut_bool_induce G (suffixVerts H (k₀ - 1))
      have h1 := cutSizeBool_add_one_le_of_not_isBipartite hG1_not_bip (fun i => c E₁.toOrig[i])
      have h2 := cutSizeBool_le_sub_odd_of_evenCycleFree hG2_conn hG2_no (fun j => c E₂.toOrig[j])
      have hs := hcut_sum c
      omega
    have hstep := fun e (he : e ∈ edges) =>
      tryDeleteEdgeGlue_step_spec A₁ rfl A₂ rfl hinj1 hiff1 hk1_le hk2_pos hk2_le hinj2
        hG1_conn hG2_conn hG2_no hodd_G2_le hG1_epos hedge_sum hcut_sum hmc_upper
        hcyc_is (hall_adj e he) ((hcov s(e.1, e.2)).mpr ⟨e, he, rfl⟩) hsz1 hsz2
    obtain ⟨hf_some, hf_none, hf_t⟩ := listFoldM_tryDeleteEdgeGlue_spec E₁ E₂
      (fun col => cutSizeBool (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n)))
        (fun z => col[z.1]) = maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))))
      (51 * adjListSize A.adj + 208 * n + 91) edges none
      (fun e he => ⟨(hstep e he).1, (hstep e he).2.2⟩) (fun _ h => by cases h)
    have hbip_raw : (bipartiteOrOddCycle
        (extractMaskedGraphAdj A.adj
          (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
          (keepECompWithCross compId (k₀ - 1))).ret.adj).ret = .oddCycle edges := hbip
    have hn_le : n ≤ G.edgeFinset.card + 1 := by
      simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
    have hn1 : 1 ≤ n := Fin.pos hconn.nonempty.some
    have hadj_sz : adjListSize A.adj = 2 * G.edgeFinset.card :=
      A.adjListSize_eq_two_mul_card_edgeFinset
    cases hgl : (listFoldM edges none (tryDeleteEdgeGlue E₁ E₂)).ret with
    | some initCol =>
      have hinit_max := hf_some initCol hgl
      obtain ⟨happrox, hext_t⟩ :=
        lemma_2_even_cycle_suffix A hconn hm comps htbd hnd (k₀ - 1) hk_lt heven_prev initCol
          hinit_max
      have hgl_raw : (listFoldM edges none (tryDeleteEdgeGlue
          (extractMaskedGraphAdj A.adj
            (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
            (keepECompWithCross compId (k₀ - 1))).ret
          (extractMaskedGraphAdj A.adj (buildSuffixMask compId k₀).ret
            (fun _ _ => pure true)).ret)).ret = some initCol := hgl
      have hret_eq : (solveMergeIOCThm2 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).ret =
          (extendFromSuffixCut A.adj comps (k₀ - 1) initCol).ret := by
        unfold solveMergeIOCThm2; simp only [TimeM.ret_bind]; rw [hbip_raw]
        simp only [TimeM.ret_bind]; rw [hgl_raw]
      have htm_eq : (solveMergeIOCThm2 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).time =
          (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).time +
          ((extractMaskedGraphAdj A.adj mask1 (keepECompWithCross compId (k₀ - 1))).time +
          ((buildSuffixMask compId k₀).time +
          ((extractMaskedGraphAdj A.adj mask2 (fun _ _ => pure true)).time +
          ((bipartiteOrOddCycle E₁.adj).time +
          ((listFoldM edges none (tryDeleteEdgeGlue E₁ E₂)).time +
            (extendFromSuffixCut A.adj comps (k₀ - 1) initCol).time))))) := by
        unfold solveMergeIOCThm2; simp only [TimeM.time_bind]; rw [hbip_raw]
        simp only [TimeM.time_bind]; rw [hgl_raw]
      have htm := combine_mergeIOC2_time hm1_t hE1_t hm2_t hE2_t hbip_t hf_t
        (hext_t.trans (by omega : 80 * G.edgeFinset.card ≤ 83 * G.edgeFinset.card))
        hsz1 hk1_le (hedges_len.trans hk1_le) hadj_sz hn_le hm hn1
      dsimp only; rw [hret_eq, htm_eq]; exact ⟨happrox, htm⟩
    | none =>
      have hall_n := (hf_none hgl).2
      have hstrict : maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) +
          iocCountFrom G H (k₀ - 1) <
          (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card := by
        by_contra hge
        push Not at hge
        obtain ⟨c, hc_eq⟩ := exists_maxCut_bool_induce G (suffixVerts H (k₀ - 1))
        have h1 := cutSizeBool_add_one_le_of_not_isBipartite hG1_not_bip (fun i => c E₁.toOrig[i])
        have h2 := cutSizeBool_le_sub_odd_of_evenCycleFree hG2_conn hG2_no
          (fun j => c E₂.toOrig[j])
        have hs := hcut_sum c
        have htight := nat_tight_sum_eq_one h1 h2
          (by rw [← hedge_sum, ← hs, hc_eq, hodd_G2]; exact hge) hodd_G2_le
        obtain ⟨e, he_mem, he_same⟩ := huncut (fun i => c E₁.toOrig[i])
        have hprop_e := isProper_deleteEdge_of_cutSizeBool_eq_sub_one (hall_adj e he_mem)
          htight.1 he_same
        exact (hstep e he_mem).2.1 (hall_n e he_mem) c hprop_e htight.2
      obtain ⟨happrox, hrun_t⟩ :=
        lemma_3_strict_suffix_bound_of_tbd A hconn hm comps htbd hnd (k₀ - 1) hstrict
      have hgl_raw : (listFoldM edges none (tryDeleteEdgeGlue
          (extractMaskedGraphAdj A.adj
            (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).ret
            (keepECompWithCross compId (k₀ - 1))).ret
          (extractMaskedGraphAdj A.adj (buildSuffixMask compId k₀).ret
            (fun _ _ => pure true)).ret)).ret = none := hgl
      have hret_eq : (solveMergeIOCThm2 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).ret =
          (do let init0 ← vinit n false
              extendFromSuffixCut A.adj comps comps.length init0).ret := by
        unfold solveMergeIOCThm2; simp only [TimeM.ret_bind]; rw [hbip_raw]
        simp only [TimeM.ret_bind]; rw [hgl_raw]; simp only [TimeM.ret_bind]
      have htm_eq : (solveMergeIOCThm2 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).time =
          (buildCompWithCrossMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts).time +
          ((extractMaskedGraphAdj A.adj mask1 (keepECompWithCross compId (k₀ - 1))).time +
          ((buildSuffixMask compId k₀).time +
          ((extractMaskedGraphAdj A.adj mask2 (fun _ _ => pure true)).time +
          ((bipartiteOrOddCycle E₁.adj).time +
          ((listFoldM edges none (tryDeleteEdgeGlue E₁ E₂)).time +
            (do let init0 ← vinit n false
                extendFromSuffixCut A.adj comps comps.length init0).time))))) := by
        unfold solveMergeIOCThm2; simp only [TimeM.time_bind]; rw [hbip_raw]
        simp only [TimeM.time_bind]; rw [hgl_raw]; simp only [TimeM.time_bind]; rfl
      have htm := combine_mergeIOC2_time hm1_t hE1_t hm2_t hE2_t hbip_t hf_t hrun_t
        hsz1 hk1_le (hedges_len.trans hk1_le) hadj_sz hn_le hm hn1
      dsimp only; rw [hret_eq, htm_eq]; exact ⟨happrox, htm⟩

end Branch4MergeIOCThm2

end Papers.arxiv_2202_13727
