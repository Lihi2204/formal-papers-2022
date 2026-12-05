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

public import Papers.arxiv_2202_13727.SparseApproxBranches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Linear-Time Sparse Approximation Algorithm (Theorem 3, Corollaries 2 and 3)

This module implements and verifies the `O(n)`-time combinatorial Max-Cut approximation algorithm
for sparse graphs (`m ≤ 2n`) from Section 4 of `arXiv:2202.13727`:

## Main definitions

* `solveMergeIOCThm3`: `O(n + m)`-time solver for the `x ≤ 1` single-IOC merge case.
* `maxCutThm3`: full `O(n)`-time combinatorial Max-Cut algorithm for graphs with `m ≤ 2n`.

## Main results

* `solveMergeIOCThm3_spec`: correctness and linear-time bound for `solveMergeIOCThm3`.
* `theorem_3_linear_sparse`: **Theorem 3** (`thm3`), achieving ratio `1/2 + n / (2m)` in
  `≤ 1200 * n` ticks on connected graphs with `n ≤ m ≤ 2n`.
* `theorem_3_linear_sparse_unified`: unified version achieving `min 1 (1/2 + n / (2m))` on all
  connected graphs with `1 ≤ m ≤ 2n` (including trees).
* `corollary_2_max_degree_four`: **Corollary 2** (`col2`), `3/4`-approximation in `≤ 1200 * n`
  ticks on connected graphs of maximum degree at most `4`.
* `corollary_3_subcubic`: **Corollary 3** (`col3`), `5/6`-approximation in `≤ 1200 * n` ticks
  on connected subcubic graphs (maximum degree at most `3`).
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

section Branch5MergeIOCThm3

/-- Branch 5 solver (`O(n + m)` ticks, Theorem 3 `x ≤ 1` single-IOC case): splits `H'` into
`G_rem` and `U₀` (the IOC tree plus `r₀` and two opposite-parity cross edges) and glues via
Lemma 4 (or falls back to Lemma 3). -/
def solveMergeIOCThm3 {n : ℕ} (adj : Vector (List (Fin n)) n) (comps : List (TBDComp n))
    (compId : Vector ℕ n) (k₀ : ℕ) (cPrev : TBDComp n) : TimeM ℕ (Vector Bool n) := do
  match cPrev.iocRoot with
  | none => do
    let init0 ← vinit n false
    extendFromSuffixCut adj comps comps.length init0
  | some r₀ => do
    let opp ← findOppositeParityPair adj compId (k₀ - 1) cPrev.verts r₀
    match opp with
    | none => do
      let init0 ← vinit n false
      extendFromSuffixCut adj comps comps.length init0
    | some (u₁, u₂) => do
      let mask1 ← buildGremMask adj compId (k₀ - 1) cPrev.verts r₀ u₁ u₂
      let E₁ ← extractMaskedGraphAdj adj mask1 (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)
      let mask2 ← buildU0Mask compId (k₀ - 1) r₀
      let E₂ ← extractMaskedGraphAdj adj mask2 (keepEU0 compId (k₀ - 1) r₀ u₁ u₂)
      let bip ← bipartiteOrOddCycle E₁.adj
      let glued ← match bip with
        | .oddCycle _ => pure none
        | .coloring col₁ => tryGlueBipartiteAndECF E₁ col₁ E₂
      match glued with
      | some initCol => extendFromSuffixCut adj comps (k₀ - 1) initCol
      | none => do
        let init0 ← vinit n false
        extendFromSuffixCut adj comps comps.length init0

private theorem combine_mergeIOC3_time {t0 t1 t2 t3 t4 t5 t6 t7 adjSz sub1 sub2 k1 m n : ℕ}
    (h0 : t0 ≤ 10 * adjSz + 7 * n + 10)
    (h1 : t1 ≤ 2 * adjSz + 8 * n + 4)
    (h2 : t2 ≤ 4 * adjSz + 13 * n + 10)
    (h3 : t3 ≤ 4 * n + 2)
    (h4 : t4 ≤ 4 * adjSz + 13 * n + 10)
    (h5 : t5 ≤ 17 * sub1 + 52 * k1 + 20)
    (h6 : t6 ≤ 30 * sub2 + 156 * n + 65)
    (h7 : t7 ≤ 83 * m)
    (hs1 : sub1 ≤ adjSz) (hs2 : sub2 ≤ adjSz) (hk1 : k1 ≤ n) :
    t0 + (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7)))))) ≤
      67 * adjSz + 253 * n + 83 * m + 121 := by
  omega

/-- Specification of `solveMergeIOCThm3`: when `x = iocCount G H ≤ 1`, `H_{k₀ - 1}` is an IOC
tree, and `G[H_{≥ k₀}]` has no even cycles, returns a cut achieving ratio `1/2 + n / (2m)` in
`≤ 67 * adjListSize A.adj + 253 * n + 83 * m + 121` ticks (`O(n)` when `m ≤ 2n`). -/
theorem solveMergeIOCThm3_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    (comps : List (TBDComp n)) (compId : Vector ℕ n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (hioc_root : ∀ (i : ℕ) (hi : i < comps.length), (comps[i]'hi).isIOC = true →
      ∃ r : Fin n, (comps[i]'hi).iocRoot = some r ∧
        r ∈ strictSuffixVerts (tbdFinsets comps) i ∧
        HasOddCycle (G.induce
          (insert r
            ((tbdFinsets comps)[i]'(by rw [tbdFinsets_length]; exact hi) : Set (Fin n)))) ∧
        ∃ u ∈ (tbdFinsets comps)[i]'(by rw [tbdFinsets_length]; exact hi), G.Adj u r)
    (hcid : ∀ (i : ℕ) (hi : i < comps.length) (v : Fin n),
      v ∈ (comps[i]'hi).verts → compId[v] = i)
    (hx_le1 : iocCount G (tbdFinsets comps) ≤ 1)
    {k₀ : ℕ} (hk₀_pos : 0 < k₀) (hk₀_lt : k₀ < comps.length)
    (hno_tail : ¬ HasEvenCycle (G.induce (suffixVerts (tbdFinsets comps) k₀ : Set (Fin n))))
    (heven_prev : HasEvenCycle (G.induce (suffixVerts (tbdFinsets comps) (k₀ - 1) : Set (Fin n))))
    (hioc_b : (comps[k₀ - 1]'(by omega)).isIOC = true)
    (hioc : IsIOCTree G (tbdFinsets comps) (k₀ - 1) (by rw [tbdFinsets_length]; omega)) :
    let col := (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'(by omega))).ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'(by omega))).time ≤
      67 * adjListSize A.adj + 253 * n + 83 * G.edgeFinset.card + 121 := by
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hk_lt : k₀ - 1 < comps.length := by omega
  have hsucc : (k₀ - 1) + 1 = k₀ := by omega
  change IsIOCTree G H (k₀ - 1) (by omega) at hioc
  obtain ⟨_, hlast_tree, _, hioc_from_k0, _⟩ :=
    htbd.evenCycleFree_suffix_structure k₀ (by omega) hno_tail
  have hioc_from_prev : iocCountFrom G H (k₀ - 1) = (comps.length - 1 - k₀) + 1 := by
    rw [(iocCountFrom_pred hk₀_pos (by omega)).1 hioc, hioc_from_k0, hlenH]
  have hioc_le_tot : iocCountFrom G H (k₀ - 1) ≤ iocCount G H := by
    have := iocCountBefore_add_iocCountFrom G H (k₀ - 1); omega
  have hk_last2 : (k₀ - 1) + 2 = comps.length := by omega
  have hioc_from1 : iocCountFrom G H (k₀ - 1) = 1 := by omega
  obtain ⟨r₀, hr0_eq, hr0_str, hr0_odd, _⟩ := hioc_root (k₀ - 1) hk_lt hioc_b
  have hS_eq : H[k₀ - 1]'(by omega) = (comps[k₀ - 1]'hk_lt).verts.toFinset :=
    tbdFinsets_getElem comps (k₀ - 1) (by rw [tbdFinsets_length]; exact hk_lt)
  have hr0_T : r₀ ∈ H[(k₀ - 1) + 1]'(by omega) := by
    have hsuf_T : strictSuffixVerts H (k₀ - 1) = H[(k₀ - 1) + 1]'(by omega) := by
      rw [strictSuffixVerts_eq, suffixVerts_eq_union (by omega), strictSuffixVerts_eq,
        suffixVerts_of_length_le (by omega), Finset.union_empty]
    rwa [← hsuf_T]
  have hr0_not_S : r₀ ∉ (comps[k₀ - 1]'hk_lt).verts.toFinset := by
    rw [← hS_eq]
    exact Finset.disjoint_right.mp (htbd.disjoint_getElem (by omega) (by omega) (by omega)) hr0_T
  have htreeS : (G.induce (H[k₀ - 1]'(by omega) : Set (Fin n))).IsTree :=
    (isIOCTree_iff.mp hioc).2.1
  have htreeT : (G.induce (H[(k₀ - 1) + 1]'(by omega) : Set (Fin n))).IsTree := by
    have hHeq : H[(k₀ - 1) + 1]'(by omega) = H[H.length - 1]'(by omega) := by congr 1; omega
    rw [hHeq]; exact hlast_tree
  obtain ⟨hprev_nd, hprev_ne⟩ := hnd (comps[k₀ - 1]'hk_lt) (List.getElem_mem hk_lt)
  have hcid_S : ∀ v : Fin n,
      compId[v] = k₀ - 1 ↔ v ∈ (comps[k₀ - 1]'hk_lt).verts.toFinset := by
    intro v
    obtain ⟨U, hU, hvU⟩ := htbd.cover v
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hU
    have hvj : v ∈ (comps[j]'(by omega)).verts := by
      rw [tbdFinsets_getElem] at hvU; exact List.mem_toFinset.mp hvU
    have hcj : compId[v] = j := hcid j (by omega) v hvj
    rw [hcj, ← hS_eq]
    constructor
    · rintro rfl; exact hvU
    · intro hvS
      by_contra hne
      exact Finset.disjoint_left.mp (htbd.disjoint_getElem hj (by omega) hne) hvU hvS
  have hodd_fin : HasOddCycle (G.induce
      ((insert r₀ (comps[k₀ - 1]'hk_lt).verts.toFinset : Finset (Fin n)) : Set (Fin n))) := by
    rw [Finset.coe_insert, ← hS_eq]; exact hr0_odd
  obtain ⟨⟨u₁, u₂, hopp_eq, hu1S, hu2S, hne12, hadj1, hadj2, colS, hcolS_prop, hcolS_opp⟩,
      hopp_t⟩ := findOppositeParityPair_spec A compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts
        hprev_nd hprev_ne hcid_S (hS_eq ▸ htreeS) r₀ hr0_not_S hodd_fin
  obtain ⟨hm1_iff, hm1_t⟩ := buildGremMask_spec A compId (k₀ - 1)
    (comps[k₀ - 1]'hk_lt).verts hprev_nd r₀ u₁ u₂
  set mask1 :=
    (buildGremMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀ u₁ u₂).ret
  have hsym1 : ∀ u v : Fin n, G.Adj u v →
      (keepEGrem compId (k₀ - 1) r₀ u₁ u₂ u v).ret =
        (keepEGrem compId (k₀ - 1) r₀ u₁ u₂ v u).ret := fun u v _ => by
    rw [(keepEU0_keepEGrem_spec compId (k₀ - 1) r₀ u₁ u₂ u v).2.2.1,
      (keepEU0_keepEGrem_spec compId (k₀ - 1) r₀ u₁ u₂ v u).2.2.1]
    exact congrArg (!·) (keepEU0Bool_symm compId (k₀ - 1) r₀ u₁ u₂ u v)
  obtain ⟨hk1_le, hinj1, _, hiff1, hsurj1_m, hnd1, hadj1_E, hsz1, hE1_t⟩ :=
    extractMaskedGraphAdj_spec A mask1 (keepEGrem compId (k₀ - 1) r₀ u₁ u₂) 2
      (fun u v => (keepEU0_keepEGrem_spec compId (k₀ - 1) r₀ u₁ u₂ u v).2.2.2) hsym1
  set E₁ := (extractMaskedGraphAdj A.adj mask1 (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)).ret
  obtain ⟨hm2_iff, hm2_t⟩ := buildU0Mask_spec compId (k₀ - 1) r₀
  set mask2 := (buildU0Mask compId (k₀ - 1) r₀).ret
  have hsym2 : ∀ u v : Fin n, G.Adj u v →
      (keepEU0 compId (k₀ - 1) r₀ u₁ u₂ u v).ret =
        (keepEU0 compId (k₀ - 1) r₀ u₁ u₂ v u).ret := fun u v _ => by
    rw [(keepEU0_keepEGrem_spec compId (k₀ - 1) r₀ u₁ u₂ u v).1,
      (keepEU0_keepEGrem_spec compId (k₀ - 1) r₀ u₁ u₂ v u).1]
    exact keepEU0Bool_symm compId (k₀ - 1) r₀ u₁ u₂ u v
  obtain ⟨hk2_le, hinj2, _, _, hsurj2_m, hnd2, hadj2_E, hsz2, hE2_t⟩ :=
    extractMaskedGraphAdj_spec A mask2 (keepEU0 compId (k₀ - 1) r₀ u₁ u₂) 2
      (fun u v => (keepEU0_keepEGrem_spec compId (k₀ - 1) r₀ u₁ u₂ u v).2.1) hsym2
  set E₂ := (extractMaskedGraphAdj A.adj mask2 (keepEU0 compId (k₀ - 1) r₀ u₁ u₂)).ret
  obtain ⟨hGrem_conn, hk2_pos, hU0_conn, hU0_no, hU0_odd, hdisj_E, hpart_E⟩ :=
    extractThm3Split_props comps compId htbd hcid hk_last2 htreeS htreeT hr0_T
      (hS_eq.symm ▸ hu1S) (hS_eq.symm ▸ hu2S) hne12 hadj1 hadj2 colS
      (fun x hx y hy => hcolS_prop x (hS_eq ▸ hx) y (hS_eq ▸ hy)) hcolS_opp E₁ E₂
      hinj1 (fun v => (hsurj1_m v).trans (hm1_iff v))
      hinj2 (fun v => (hsurj2_m v).trans (hm2_iff v))
  let kE₂ := keepEU0Bool compId (k₀ - 1) r₀ u₁ u₂
  let kE₁ : Fin n → Fin n → Bool := fun u v => !kE₂ u v
  let hsym₂' : ∀ u v : Fin n, G.Adj u v → kE₂ u v = kE₂ v u :=
    fun u v _ => keepEU0Bool_symm compId (k₀ - 1) r₀ u₁ u₂ u v
  let hsym₁' : ∀ u v : Fin n, G.Adj u v → kE₁ u v = kE₁ v u :=
    fun u v _ => congrArg (!·) (keepEU0Bool_symm compId (k₀ - 1) r₀ u₁ u₂ u v)
  let G_rem := maskedSimpleGraph G kE₁ hsym₁' E₁
  let U₀ := maskedSimpleGraph G kE₂ hsym₂' E₂
  let A₁ : AdjList G_rem := ⟨E₁.adj, hnd1, fun i j => (hadj1_E i j).trans (by
    rw [maskedSimpleGraph_adj, maskedSimpleGraph_adj,
      (keepEU0_keepEGrem_spec compId (k₀ - 1) r₀ u₁ u₂ _ _).2.2.1])⟩
  let A₂ : AdjList U₀ := ⟨E₂.adj, hnd2, fun i j => (hadj2_E i j).trans (by
    rw [maskedSimpleGraph_adj, maskedSimpleGraph_adj,
      (keepEU0_keepEGrem_spec compId (k₀ - 1) r₀ u₁ u₂ _ _).1])⟩
  obtain ⟨hedge_sum, hcut_sum⟩ := cutSizeBool_induce_eq_add_of_edge_partition G
    (suffixVerts H (k₀ - 1)) hinj1 hinj2 hdisj_E hpart_E
  change U₀.Connected at hU0_conn
  change ¬ HasEvenCycle U₀ at hU0_no
  change oddCycleCount U₀ = 1 at hU0_odd
  change (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card =
      G_rem.edgeFinset.card + U₀.edgeFinset.card at hedge_sum
  change ∀ c : Fin n → Bool,
      cutSizeBool (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) (fun z => c z.1) =
        cutSizeBool G_rem (fun i => c E₁.toOrig[i]) +
        cutSizeBool U₀ (fun j => c E₂.toOrig[j]) at hcut_sum
  have hU0_edge_ge1 : 1 ≤ U₀.edgeFinset.card := by
    obtain ⟨H₂, hH₂⟩ := exists_treeBipartiteDecomp hU0_conn
    have h1 := (hH₂.maxCut_eq_of_not_hasEvenCycle hU0_conn hU0_no).2.2.1
    rw [Fintype.card_fin] at h1; omega
  have hmc_upper : maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) + 1 ≤
      (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card := by
    obtain ⟨c, hc_eq⟩ := exists_maxCut_bool_induce G (suffixVerts H (k₀ - 1))
    have h1 := cutSizeBool_le_card_edgeFinset G_rem (fun i => c E₁.toOrig[i])
    have h2 := cutSizeBool_le_sub_odd_of_evenCycleFree hU0_conn hU0_no (fun j => c E₂.toOrig[j])
    have hs := hcut_sum c
    omega
  have hbip_spec := bipartiteOrOddCycle_spec A₁
  have hbip_t : (bipartiteOrOddCycle E₁.adj).time ≤
      17 * adjListSize E₁.adj + 52 * E₁.k + 20 := bipartiteOrOddCycle_time_le A₁
  cases hbip : (bipartiteOrOddCycle E₁.adj).ret with
  | oddCycle edges =>
    have hbip' : (bipartiteOrOddCycle A₁.adj).ret = .oddCycle edges := hbip
    rw [hbip'] at hbip_spec
    have hnot_bip1 : ¬ G_rem.IsBipartite := hbip_spec.2.2.2.2.2
    have hstrict : maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) +
        iocCountFrom G H (k₀ - 1) <
        (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card := by
      obtain ⟨c, hc_eq⟩ := exists_maxCut_bool_induce G (suffixVerts H (k₀ - 1))
      have h1 := cutSizeBool_add_one_le_of_not_isBipartite hnot_bip1 (fun i => c E₁.toOrig[i])
      have h2 := cutSizeBool_le_sub_odd_of_evenCycleFree hU0_conn hU0_no
        (fun j => c E₂.toOrig[j])
      have hs := hcut_sum c
      omega
    obtain ⟨happrox, hrun_t⟩ :=
      lemma_3_strict_suffix_bound_of_tbd A hconn hm comps htbd hnd (k₀ - 1) hstrict
    have hbip_raw : (bipartiteOrOddCycle
        (extractMaskedGraphAdj A.adj
          (buildGremMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀ u₁ u₂).ret
          (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)).ret.adj).ret = .oddCycle edges := hbip
    have hret_eq : (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt)).ret =
        (do let init0 ← vinit n false
            extendFromSuffixCut A.adj comps comps.length init0).ret := by
      unfold solveMergeIOCThm3; rw [hr0_eq]; simp only [TimeM.ret_bind]; rw [hopp_eq]
      simp only [TimeM.ret_bind]; rw [hbip_raw]; simp only [TimeM.ret_bind, TimeM.ret_pure]
    have htm_eq : (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt)).time =
        (findOppositeParityPair A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀).time +
        ((buildGremMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀ u₁ u₂).time +
        ((extractMaskedGraphAdj A.adj mask1 (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)).time +
        ((buildU0Mask compId (k₀ - 1) r₀).time +
        ((extractMaskedGraphAdj A.adj mask2 (keepEU0 compId (k₀ - 1) r₀ u₁ u₂)).time +
        ((bipartiteOrOddCycle E₁.adj).time + (0 +
          (do let init0 ← vinit n false
              extendFromSuffixCut A.adj comps comps.length init0).time)))))) := by
      unfold solveMergeIOCThm3; rw [hr0_eq]; simp only [TimeM.time_bind]; rw [hopp_eq]
      simp only [TimeM.time_bind]; rw [hbip_raw]
      simp only [TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]; rfl
    have htm := combine_mergeIOC3_time hopp_t hm1_t hE1_t hm2_t hE2_t hbip_t (Nat.zero_le _)
      hrun_t hsz1 hsz2 hk1_le
    dsimp only; rw [hret_eq, htm_eq]; exact ⟨happrox, htm⟩
  | coloring col₁ =>
    have hbip' : (bipartiteOrOddCycle A₁.adj).ret = .coloring col₁ := hbip
    rw [hbip'] at hbip_spec
    obtain ⟨hprop₁, _, hcut₁⟩ := hbip_spec
    obtain ⟨hgl_some, hgl_none, hgl_t⟩ :=
      tryGlueBipartiteAndECF_spec hGrem_conn col₁ hprop₁ hinj1 hiff1 hk1_le A₂ rfl hk2_pos
        hk2_le hU0_conn hU0_no hinj2
    have hbip_raw : (bipartiteOrOddCycle
        (extractMaskedGraphAdj A.adj
          (buildGremMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀ u₁ u₂).ret
          (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)).ret.adj).ret = .coloring col₁ := hbip
    cases hgl : (tryGlueBipartiteAndECF E₁ col₁ E₂).ret with
    | some initCol =>
      obtain ⟨hag₁, hcut₂⟩ := hgl_some initCol hgl
      have hinit_max : cutSizeBool (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n)))
          (fun z => initCol[z.1]) =
          maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) := by
        have hcut_tot := hcut_sum (fun v => initCol[v])
        have hfn1 : (fun i : Fin E₁.k => initCol[E₁.toOrig[i]]) = (fun i => col₁[i]) :=
          funext hag₁
        rw [hfn1, hcut₁, hcut₂, hU0_odd] at hcut_tot
        have hle := cutSizeBool_le_maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n)))
          (fun z => initCol[z.1])
        omega
      obtain ⟨happrox, hext_t⟩ :=
        lemma_2_even_cycle_suffix A hconn hm comps htbd hnd (k₀ - 1) hk_lt heven_prev initCol
          hinit_max
      have hgl_raw : (tryGlueBipartiteAndECF
          (extractMaskedGraphAdj A.adj
            (buildGremMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀ u₁ u₂).ret
            (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)).ret col₁
          (extractMaskedGraphAdj A.adj (buildU0Mask compId (k₀ - 1) r₀).ret
            (keepEU0 compId (k₀ - 1) r₀ u₁ u₂)).ret).ret = some initCol := hgl
      have hret_eq : (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt)).ret =
          (extendFromSuffixCut A.adj comps (k₀ - 1) initCol).ret := by
        unfold solveMergeIOCThm3; rw [hr0_eq]; simp only [TimeM.ret_bind]; rw [hopp_eq]
        simp only [TimeM.ret_bind]; rw [hbip_raw]; simp only [TimeM.ret_bind]; rw [hgl_raw]
      have htm_eq : (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt)).time =
          (findOppositeParityPair A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀).time +
          ((buildGremMask A.adj compId (k₀ - 1)
            (comps[k₀ - 1]'hk_lt).verts r₀ u₁ u₂).time +
          ((extractMaskedGraphAdj A.adj mask1 (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)).time +
          ((buildU0Mask compId (k₀ - 1) r₀).time +
          ((extractMaskedGraphAdj A.adj mask2 (keepEU0 compId (k₀ - 1) r₀ u₁ u₂)).time +
          ((bipartiteOrOddCycle E₁.adj).time + ((tryGlueBipartiteAndECF E₁ col₁ E₂).time +
            (extendFromSuffixCut A.adj comps (k₀ - 1) initCol).time)))))) := by
        unfold solveMergeIOCThm3; rw [hr0_eq]; simp only [TimeM.time_bind]; rw [hopp_eq]
        simp only [TimeM.time_bind]; rw [hbip_raw]; simp only [TimeM.time_bind]; rw [hgl_raw]
      have htm := combine_mergeIOC3_time hopp_t hm1_t hE1_t hm2_t hE2_t hbip_t hgl_t
        (hext_t.trans (by omega : 80 * G.edgeFinset.card ≤ 83 * G.edgeFinset.card))
        hsz1 hsz2 hk1_le
      dsimp only; rw [hret_eq, htm_eq]; exact ⟨happrox, htm⟩
    | none =>
      have hstrict : maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) +
          iocCountFrom G H (k₀ - 1) <
          (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card := by
        by_contra hge
        push Not at hge
        obtain ⟨c, hc_eq⟩ := exists_maxCut_bool_induce G (suffixVerts H (k₀ - 1))
        have h1 := cutSizeBool_le_card_edgeFinset G_rem (fun i => c E₁.toOrig[i])
        have h2 := cutSizeBool_le_sub_odd_of_evenCycleFree hU0_conn hU0_no
          (fun j => c E₂.toOrig[j])
        have hs := hcut_sum c
        have hge1 : (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))).edgeFinset.card ≤
            maxCut (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n))) + 1 := by omega
        have htight : cutSizeBool G_rem (fun i => c E₁.toOrig[i]) = G_rem.edgeFinset.card ∧
            cutSizeBool U₀ (fun j => c E₂.toOrig[j]) =
              U₀.edgeFinset.card - oddCycleCount U₀ := by
          omega
        exact hgl_none hgl c (cutSizeBool_eq_card_edgeFinset_iff.mp htight.1) htight.2
      obtain ⟨happrox, hrun_t⟩ :=
        lemma_3_strict_suffix_bound_of_tbd A hconn hm comps htbd hnd (k₀ - 1) hstrict
      have hgl_raw : (tryGlueBipartiteAndECF
          (extractMaskedGraphAdj A.adj
            (buildGremMask A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀ u₁ u₂).ret
            (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)).ret col₁
          (extractMaskedGraphAdj A.adj (buildU0Mask compId (k₀ - 1) r₀).ret
            (keepEU0 compId (k₀ - 1) r₀ u₁ u₂)).ret).ret = none := hgl
      have hret_eq : (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt)).ret =
          (do let init0 ← vinit n false
              extendFromSuffixCut A.adj comps comps.length init0).ret := by
        unfold solveMergeIOCThm3; rw [hr0_eq]; simp only [TimeM.ret_bind]; rw [hopp_eq]
        simp only [TimeM.ret_bind]; rw [hbip_raw]; simp only [TimeM.ret_bind]
        rw [hgl_raw]; simp only [TimeM.ret_bind]
      have htm_eq : (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt)).time =
          (findOppositeParityPair A.adj compId (k₀ - 1) (comps[k₀ - 1]'hk_lt).verts r₀).time +
          ((buildGremMask A.adj compId (k₀ - 1)
            (comps[k₀ - 1]'hk_lt).verts r₀ u₁ u₂).time +
          ((extractMaskedGraphAdj A.adj mask1 (keepEGrem compId (k₀ - 1) r₀ u₁ u₂)).time +
          ((buildU0Mask compId (k₀ - 1) r₀).time +
          ((extractMaskedGraphAdj A.adj mask2 (keepEU0 compId (k₀ - 1) r₀ u₁ u₂)).time +
          ((bipartiteOrOddCycle E₁.adj).time + ((tryGlueBipartiteAndECF E₁ col₁ E₂).time +
            (do let init0 ← vinit n false
                extendFromSuffixCut A.adj comps comps.length init0).time)))))) := by
        unfold solveMergeIOCThm3; rw [hr0_eq]; simp only [TimeM.time_bind]; rw [hopp_eq]
        simp only [TimeM.time_bind]; rw [hbip_raw]; simp only [TimeM.time_bind]
        rw [hgl_raw]; simp only [TimeM.time_bind]; rfl
      have htm := combine_mergeIOC3_time hopp_t hm1_t hE1_t hm2_t hE2_t hbip_t hgl_t hrun_t
        hsz1 hsz2 hk1_le
      dsimp only; rw [hret_eq, htm_eq]; exact ⟨happrox, htm⟩

end Branch5MergeIOCThm3

section Theorem3AndCorollaries

/-- Linear-time combinatorial Max-Cut approximation algorithm for sparse graphs (`m ≤ 2n`)
from Theorem 3 (`arXiv:2202.13727`, Section 4). -/
def maxCutThm3 {n : ℕ} (adj : Vector (List (Fin n)) n) : TimeM ℕ (Vector Bool n) := do
  let comps ← buildTBD adj
  let x ← countIOCComps comps
  if 2 ≤ x then
    let init0 ← vinit n false
    extendFromSuffixCut adj comps comps.length init0
  else
    let compId ← buildCompId comps
    let lastTree ← isLastCompTree adj compId comps
    if !lastTree then
      solveLastCB adj comps compId
    else
      let k₀ ← findMaxEvenCycleFreeSuffix adj compId comps
      if k₀ == 0 then
        solveWholeECF adj
      else
        let opt ← getCompAt comps (k₀ - 1)
        match opt with
        | none => do
          let init0 ← vinit n false
          extendFromSuffixCut adj comps comps.length init0
        | some cPrev =>
          if cPrev.isIOC then
            solveMergeIOCThm3 adj comps compId k₀ cPrev
          else
            solveMergeCB adj comps compId k₀ cPrev.verts

private theorem tbd_comps_sum_length_and_count {n : ℕ} {G : SimpleGraph (Fin n)}
    (comps : List (TBDComp n)) (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ []) :
    (comps.map fun c => c.verts.length).sum = n ∧ comps.length ≤ n := by
  have hlenH : (tbdFinsets comps).length = comps.length := tbdFinsets_length comps
  have hsum : (comps.map fun c => c.verts.length).sum =
      ((tbdFinsets comps).map Finset.card).sum := by
    have hmap : comps.map (fun c => c.verts.length) = (tbdFinsets comps).map Finset.card := by
      refine List.ext_getElem (by simp [hlenH]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map]
      have hi_c : i < comps.length := by simpa using hi1
      have hi_H : i < (tbdFinsets comps).length := by omega
      rw [tbdFinsets_getElem comps i hi_H,
        List.toFinset_card_of_nodup (hnd (comps[i]'hi_c) (List.getElem_mem hi_c)).1]
    rw [hmap]
  have hfold_mem : ∀ (L : List (Finset (Fin n))) (x : Fin n),
      x ∈ L.foldr (· ∪ ·) (∅ : Finset (Fin n)) ↔ ∃ s ∈ L, x ∈ s := by
    intro L x
    induction L with
    | nil => simp
    | cons s ss ih => simp [ih]
  have hfold_card : ∀ (L : List (Finset (Fin n))), L.Pairwise Disjoint →
      (L.map Finset.card).sum = (L.foldr (· ∪ ·) (∅ : Finset (Fin n))).card := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons s ss ih =>
      intro hpw
      obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
      have hd : Disjoint s (ss.foldr (· ∪ ·) (∅ : Finset (Fin n))) := by
        rw [Finset.disjoint_left]
        intro x hxs hxss
        obtain ⟨t, ht, hxt⟩ := (hfold_mem ss x).mp hxss
        exact Finset.disjoint_left.mp (hdisj t ht) hxs hxt
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.card_union_of_disjoint hd, ih hpw']
  have huniv : (tbdFinsets comps).foldr (· ∪ ·) (∅ : Finset (Fin n)) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, hfold_mem]
    exact htbd.cover x
  have hcov : ((tbdFinsets comps).map Finset.card).sum = n := by
    rw [hfold_card _ htbd.pairwise_disjoint, huniv, Finset.card_univ, Fintype.card_fin]
  have hle_gen : ∀ L : List (TBDComp n), (∀ c ∈ L, 1 ≤ c.verts.length) →
      L.length ≤ (L.map fun c => c.verts.length).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons c cs ih =>
      intro hge1
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hge1 c List.mem_cons_self
      have h2 := ih fun x hx => hge1 x (List.mem_cons_of_mem c hx)
      omega
  have hle := hle_gen comps fun c hc => List.length_pos_of_ne_nil (hnd c hc).2
  omega

private theorem tbd_comps_pairwise_disjoint {n : ℕ} {G : SimpleGraph (Fin n)}
    (comps : List (TBDComp n)) (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps)) :
    comps.Pairwise fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset := by
  have hlenH : (tbdFinsets comps).length = comps.length := tbdFinsets_length comps
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h1 := tbdFinsets_getElem comps i (by omega)
  have h2 := tbdFinsets_getElem comps j (by omega)
  rw [← h1, ← h2]
  exact htbd.disjoint_getElem (by omega) (by omega) (Nat.ne_of_lt hij)

private theorem thm3_ratio_of_two_ioc {n m x mc cut : ℕ}
    (hm : 1 ≤ m) (hm2n : m ≤ 2 * n) (hx : 2 ≤ x)
    (hcut : m + n ≤ 2 * cut + x + 1) (hmc : mc + x ≤ m) :
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) ≤ (cut : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hm2nR : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm2n
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hcutR : (m : ℝ) + (n : ℝ) ≤ 2 * (cut : ℝ) + (x : ℝ) + 1 := by exact_mod_cast hcut
  have hmcR : (mc : ℝ) + (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmc
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnx_ge : (m : ℝ) ≤ (n : ℝ) * (x : ℝ) := by nlinarith
  have hmul : ((m : ℝ) + (n : ℝ)) * (mc : ℝ) ≤ 2 * (m : ℝ) * (cut : ℝ) := by nlinarith
  have hLHS : ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) =
      (((m : ℝ) + (n : ℝ)) * (mc : ℝ)) / (2 * (m : ℝ)) := by
    field_simp
  rw [hLHS, div_le_iff₀ h2m_pos]
  linarith

private theorem ratio_min_of_ge {n m mc cut : ℕ}
    (h : ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) ≤ (cut : ℝ)) :
    min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) ≤ (cut : ℝ) :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg mc)).trans h

private theorem ratio_min_of_exact {n m mc cut : ℕ} (h : cut = mc) :
    min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) ≤ (cut : ℝ) := by
  rw [h]
  calc min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ)
      ≤ 1 * (mc : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg mc)
    _ = (mc : ℝ) := one_mul _

private theorem maxCutThm3_spec_all {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm2n : G.edgeFinset.card ≤ 2 * n) :
    let col := (maxCutThm3 A.adj).ret
    ((1 ≤ G.edgeFinset.card →
      min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        (maxCut G : ℝ) ≤ (cutSizeBool G (fun v => col[v]) : ℝ)) ∧
      (G.edgeFinset.card = 0 → cutSizeBool G (fun v => col[v]) = maxCut G)) ∧
    (maxCutThm3 A.adj).time ≤ 1200 * n := by
  have hn1 : 1 ≤ n := Fin.pos hconn.nonempty.some
  have hadj : adjListSize A.adj = 2 * G.edgeFinset.card :=
    A.adjListSize_eq_two_mul_card_edgeFinset
  obtain ⟨htbd, hnd, hioc_iff, hioc_root, htbd_t⟩ := buildTBD_spec A hconn
  set comps := (buildTBD A.adj).ret
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  obtain ⟨hsum_len, hlen_le_n⟩ := tbd_comps_sum_length_and_count comps htbd hnd
  have hioc_iff' : ∀ (i : ℕ) (hi : i < comps.length),
      (comps[i]'hi).isIOC = true ↔
        IsIOCTree G (tbdFinsets comps) i (by rw [tbdFinsets_length]; exact hi) := hioc_iff
  obtain ⟨hx_ret, hx_t⟩ := countIOCComps_spec comps hioc_iff'
  set x := (countIOCComps comps).ret
  change x = iocCount G H at hx_ret
  by_cases hx2 : 2 ≤ x
  · have hm_pos : 1 ≤ G.edgeFinset.card := by
      have hmc_x := htbd.maxCut_add_iocCount_le
      omega
    obtain ⟨_, _, hcut_all, hext_t⟩ :=
      extendFromSuffixCut_spec A comps comps.length le_rfl (vinit n false).ret htbd hnd
    have hmc_x := htbd.maxCut_add_iocCount_le
    have happrox := thm3_ratio_of_two_ioc hm_pos hm2n (by omega : 2 ≤ iocCount G H)
      (hcut_all hlenH.symm) hmc_x
    have hx2_raw : 2 ≤ (countIOCComps (buildTBD A.adj).ret).ret := hx2
    have hret_eq : (maxCutThm3 A.adj).ret =
        (extendFromSuffixCut A.adj comps comps.length (vinit n false).ret).ret := by
      unfold maxCutThm3; simp only [TimeM.ret_bind, hx2_raw, ↓reduceIte]; rfl
    have htm_eq : (maxCutThm3 A.adj).time =
        (buildTBD A.adj).time + ((countIOCComps comps).time +
          ((vinit n false).time +
            (extendFromSuffixCut A.adj comps comps.length (vinit n false).ret).time)) := by
      unfold maxCutThm3; simp only [TimeM.time_bind, hx2_raw, ↓reduceIte]; rfl
    have hv_t : (vinit n false).time = n + 1 := rfl
    dsimp only
    rw [hret_eq, htm_eq]
    exact ⟨⟨fun _ => ratio_min_of_ge happrox, fun h0 => by omega⟩, by omega⟩
  · have hx_le1 : iocCount G H ≤ 1 := by omega
    have hx2_raw : ¬ 2 ≤ (countIOCComps (buildTBD A.adj).ret).ret := hx2
    have hdisj := tbd_comps_pairwise_disjoint comps htbd
    have hcid := buildCompId_spec comps hdisj
    have hcid_t := buildCompId_time_le comps
    set compId := (buildCompId comps).ret
    obtain ⟨hlast_t_iff, hlast_f_iff, hlast_t⟩ :=
      isLastCompTree_spec A comps compId htbd hnd hcid
    cases hlt_b : (isLastCompTree A.adj compId comps).ret with
    | false =>
      have hcb := hlast_f_iff.mp hlt_b
      have hm_pos : 1 ≤ G.edgeFinset.card := by
        obtain ⟨_, _, hcyc⟩ := isCBGraph_iff.mp hcb
        obtain ⟨u, p, hp⟩ := hasCycle_iff.mp hcyc
        cases p with
        | nil => exact absurd rfl hp.ne_nil
        | @cons _ v _ hab _ =>
          exact Finset.card_pos.mpr ⟨s(u.1, v.1), SimpleGraph.mem_edgeFinset.mpr hab⟩
      obtain ⟨happrox, _, hcb_t⟩ :=
        solveLastCB_spec A hconn hm_pos comps compId htbd hnd hcid hcb
      have hlt_raw : (isLastCompTree A.adj (buildCompId (buildTBD A.adj).ret).ret
          (buildTBD A.adj).ret).ret = false := hlt_b
      have hret_eq : (maxCutThm3 A.adj).ret = (solveLastCB A.adj comps compId).ret := by
        unfold maxCutThm3
        simp only [TimeM.ret_bind, hx2_raw, ↓reduceIte, hlt_raw, Bool.not_false]; rfl
      have htm_eq : (maxCutThm3 A.adj).time =
          (buildTBD A.adj).time + ((countIOCComps comps).time +
            ((buildCompId comps).time + ((isLastCompTree A.adj compId comps).time +
              (solveLastCB A.adj comps compId).time))) := by
        unfold maxCutThm3
        simp only [TimeM.time_bind, hx2_raw, ↓reduceIte, hlt_raw, Bool.not_false]; rfl
      dsimp only; rw [hret_eq, htm_eq]
      exact ⟨⟨fun _ => ratio_min_of_ge happrox, fun h0 => by omega⟩, by omega⟩
    | true =>
      have hlast_tree := hlast_t_iff.mp hlt_b
      have hlt_raw : (isLastCompTree A.adj (buildCompId (buildTBD A.adj).ret).ret
          (buildTBD A.adj).ret).ret = true := hlt_b
      obtain ⟨hk₀_lt, hno_tail, heven_prev, hfind_t⟩ :=
        findMaxEvenCycleFreeSuffix_spec A comps compId htbd hnd hioc_iff' hcid hlast_tree
      set k₀ := (findMaxEvenCycleFreeSuffix A.adj compId comps).ret
      by_cases hk0 : k₀ = 0
      · have hno_G : ¬ HasEvenCycle G := by
          rw [hk0, htbd.suffixVerts_zero] at hno_tail
          intro hev
          obtain ⟨u, p, hp, hev_l⟩ := hasEvenCycle_iff.mp hev
          apply hno_tail
          rw [hasEvenCycle_iff]
          let φ : G ≃g G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
            { toFun := fun v => ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
              invFun := fun z => z.1
              left_inv := fun _ => rfl
              right_inv := fun _ => Subtype.ext rfl
              map_rel_iff' := Iff.rfl }
          exact ⟨φ u, p.map φ.toHom, hp.map φ.injective, by simpa using hev_l⟩
        obtain ⟨hcut_eq, hecf_t⟩ := solveWholeECF_spec A hconn hno_G
        have hbeq0_raw : ((findMaxEvenCycleFreeSuffix A.adj
            (buildCompId (buildTBD A.adj).ret).ret (buildTBD A.adj).ret).ret == 0) = true :=
          beq_iff_eq.mpr hk0
        have hret_eq : (maxCutThm3 A.adj).ret = (solveWholeECF A.adj).ret := by
          unfold maxCutThm3
          simp only [TimeM.ret_bind, hx2_raw, ↓reduceIte, hlt_raw, Bool.not_true,
            Bool.false_eq_true, hbeq0_raw]
        have htm_eq : (maxCutThm3 A.adj).time =
            (buildTBD A.adj).time + ((countIOCComps comps).time +
              ((buildCompId comps).time + ((isLastCompTree A.adj compId comps).time +
                ((findMaxEvenCycleFreeSuffix A.adj compId comps).time +
                  (solveWholeECF A.adj).time)))) := by
          unfold maxCutThm3
          simp only [TimeM.time_bind, hx2_raw, ↓reduceIte, hlt_raw, Bool.not_true,
            Bool.false_eq_true, hbeq0_raw]; rfl
        dsimp only; rw [hret_eq, htm_eq]
        exact ⟨⟨fun _ => ratio_min_of_exact hcut_eq, fun _ => hcut_eq⟩, by omega⟩
      · have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero hk0
        have hk_lt : k₀ - 1 < comps.length := by omega
        have hev := heven_prev hk₀_pos
        have hm_pos : 1 ≤ G.edgeFinset.card := by
          obtain ⟨u, p, hp, _⟩ := hasEvenCycle_iff.mp hev
          cases p with
          | nil => exact absurd rfl hp.ne_nil
          | @cons _ v _ hab _ =>
            exact Finset.card_pos.mpr ⟨s(u.1, v.1), SimpleGraph.mem_edgeFinset.mpr hab⟩
        have hbeq0_raw : ((findMaxEvenCycleFreeSuffix A.adj
            (buildCompId (buildTBD A.adj).ret).ret (buildTBD A.adj).ret).ret == 0) = false :=
          beq_false_of_ne hk0
        obtain ⟨hget_ret, hget_t⟩ := getCompAt_spec comps hk_lt
        have hget_raw : (getCompAt (buildTBD A.adj).ret
            ((findMaxEvenCycleFreeSuffix A.adj (buildCompId (buildTBD A.adj).ret).ret
              (buildTBD A.adj).ret).ret - 1)).ret = some (comps[k₀ - 1]'hk_lt) := hget_ret
        cases hioc_b : (comps[k₀ - 1]'hk_lt).isIOC with
        | true =>
          have hioc_p : IsIOCTree G (tbdFinsets comps) (k₀ - 1)
              (by rw [tbdFinsets_length]; omega) := (hioc_iff' (k₀ - 1) hk_lt).mp hioc_b
          obtain ⟨happrox, hbr_t⟩ := solveMergeIOCThm3_spec A hconn hm_pos comps compId htbd hnd
            hioc_root hcid hx_le1 hk₀_pos hk₀_lt hno_tail hev hioc_b hioc_p
          have hret_eq : (maxCutThm3 A.adj).ret =
              (solveMergeIOCThm3 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt)).ret := by
            unfold maxCutThm3
            simp only [TimeM.ret_bind, hx2_raw, ↓reduceIte, hlt_raw, Bool.not_true,
              Bool.false_eq_true, hbeq0_raw, hget_raw, hioc_b]; rfl
          have htm_eq : (maxCutThm3 A.adj).time =
              (buildTBD A.adj).time + ((countIOCComps comps).time +
                ((buildCompId comps).time + ((isLastCompTree A.adj compId comps).time +
                  ((findMaxEvenCycleFreeSuffix A.adj compId comps).time +
                    ((getCompAt comps (k₀ - 1)).time +
                      (solveMergeIOCThm3 A.adj comps compId k₀
                        (comps[k₀ - 1]'hk_lt)).time))))) := by
            unfold maxCutThm3
            simp only [TimeM.time_bind, hx2_raw, ↓reduceIte, hlt_raw, Bool.not_true,
              Bool.false_eq_true, hbeq0_raw, hget_raw, hioc_b]; rfl
          dsimp only; rw [hret_eq, htm_eq]
          exact ⟨⟨fun _ => ratio_min_of_ge happrox, fun h0 => by omega⟩, by omega⟩
        | false =>
          have hnot_ioc : ¬ IsIOCTree G (tbdFinsets comps) (k₀ - 1)
              (by rw [tbdFinsets_length]; omega) := fun h => by
            have := (hioc_iff' (k₀ - 1) hk_lt).mpr h
            rw [hioc_b] at this; cases this
          obtain ⟨happrox, _, hbr_t⟩ := solveMergeCB_spec A hconn hm_pos comps compId htbd hnd
            hcid hk₀_pos hk₀_lt hno_tail hev hnot_ioc
          have hret_eq : (maxCutThm3 A.adj).ret =
              (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).ret := by
            unfold maxCutThm3
            simp only [TimeM.ret_bind, hx2_raw, ↓reduceIte, hlt_raw, Bool.not_true,
              Bool.false_eq_true, hbeq0_raw, hget_raw, hioc_b]; rfl
          have htm_eq : (maxCutThm3 A.adj).time =
              (buildTBD A.adj).time + ((countIOCComps comps).time +
                ((buildCompId comps).time + ((isLastCompTree A.adj compId comps).time +
                  ((findMaxEvenCycleFreeSuffix A.adj compId comps).time +
                    ((getCompAt comps (k₀ - 1)).time +
                      (solveMergeCB A.adj comps compId k₀
                        (comps[k₀ - 1]'hk_lt).verts).time))))) := by
            unfold maxCutThm3
            simp only [TimeM.time_bind, hx2_raw, ↓reduceIte, hlt_raw, Bool.not_true,
              Bool.false_eq_true, hbeq0_raw, hget_raw, hioc_b]; rfl
          dsimp only; rw [hret_eq, htm_eq]
          exact ⟨⟨fun _ => ratio_min_of_ge happrox, fun h0 => by omega⟩, by omega⟩

/-- Unified **Theorem 3** (`thm3`, Section 4 of `arXiv:2202.13727`): on any connected graph with
`1 ≤ m ≤ 2n` (including trees), `maxCutThm3` computes a cut achieving approximation ratio
`min 1 (1/2 + n / (2m))` in `O(n)` time (`≤ 1200 * n` ticks). -/
theorem theorem_3_linear_sparse_unified {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    (hm2n : G.edgeFinset.card ≤ 2 * n) :
    let col := (maxCutThm3 A.adj).ret
    min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
      (maxCut G : ℝ) ≤ (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm3 A.adj).time ≤ 1200 * n :=
  let h := maxCutThm3_spec_all A hconn hm2n
  ⟨h.1.1 hm, h.2⟩

/-- **Theorem 3** (`thm3`, Section 4 of `arXiv:2202.13727`): on any connected non-tree graph
with `n ≤ m ≤ 2n`, `maxCutThm3` computes a `(1/2 + n / (2m))`-approximate maximum cut in
`O(n)` time (`≤ 1200 * n` ticks). (Trees have `m = n - 1` where `1/2 + n / (2m) > 1`; see
`counterexample_thm2_thm3_K2` and `theorem_3_linear_sparse_unified`.) -/
theorem theorem_3_linear_sparse {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hnm : n ≤ G.edgeFinset.card)
    (hm2n : G.edgeFinset.card ≤ 2 * n) :
    let col := (maxCutThm3 A.adj).ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm3 A.adj).time ≤ 1200 * n := by
  have hn1 : 1 ≤ n := Fin.pos hconn.nonempty.some
  have hm : 1 ≤ G.edgeFinset.card := by omega
  obtain ⟨happrox, htm⟩ := theorem_3_linear_sparse_unified A hconn hm hm2n
  have hle1 : (1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ)) ≤ 1 := by
    have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by positivity
    have hnmR : (n : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hnm
    have hdiv : (n : ℝ) / (2 * (G.edgeFinset.card : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  rw [min_eq_right hle1] at happrox
  exact ⟨happrox, htm⟩

private theorem twice_card_edges_le_mul_max_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) :
    2 * G.edgeFinset.card ≤ n * Δ := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
  calc ∑ v : Fin n, G.degree v
      ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ => hdeg v
    _ = n * Δ := by simp [Fintype.card_fin]

/-- **Corollary 2** (`col2`, Section 4 of `arXiv:2202.13727`): on any connected graph of maximum
degree at most `4`, `maxCutThm3` computes a `3/4`-approximate maximum cut in `O(n)` time
(`≤ 1200 * n` ticks). -/
theorem corollary_2_max_degree_four {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hdeg : ∀ v : Fin n, G.degree v ≤ 4) :
    let col := (maxCutThm3 A.adj).ret
    ((3 : ℝ) / 4) * (maxCut G : ℝ) ≤ (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm3 A.adj).time ≤ 1200 * n := by
  have h2m : 2 * G.edgeFinset.card ≤ n * 4 := twice_card_edges_le_mul_max_degree hdeg
  have hm2n : G.edgeFinset.card ≤ 2 * n := by omega
  obtain ⟨⟨hpos, hzero⟩, htm⟩ := maxCutThm3_spec_all A hconn hm2n
  refine ⟨?_, htm⟩
  by_cases hm0 : G.edgeFinset.card = 0
  · have hmc0 : maxCut G = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ maxCut_le_card_edgeFinset G)
    simp [hmc0]
  · have hm : 1 ≤ G.edgeFinset.card := Nat.pos_of_ne_zero hm0
    have hmin_ge : (3 : ℝ) / 4 ≤
        min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) := by
      refine le_min (by norm_num) ?_
      have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by positivity
      have hm2nR : (G.edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm2n
      have hdiv : (1 : ℝ) / 4 ≤ (n : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact (mul_le_mul_of_nonneg_right hmin_ge (Nat.cast_nonneg (maxCut G))).trans (hpos hm)

/-- **Corollary 3** (`col3`, Section 4 of `arXiv:2202.13727`, resolving the open problem of
Bazgan–Tuza 2008): on any connected subcubic graph (maximum degree at most `3`), `maxCutThm3`
computes a `5/6`-approximate maximum cut in `O(n)` time (`≤ 1200 * n` ticks). -/
theorem corollary_3_subcubic {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hdeg : ∀ v : Fin n, G.degree v ≤ 3) :
    let col := (maxCutThm3 A.adj).ret
    ((5 : ℝ) / 6) * (maxCut G : ℝ) ≤ (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm3 A.adj).time ≤ 1200 * n := by
  have h2m : 2 * G.edgeFinset.card ≤ n * 3 := twice_card_edges_le_mul_max_degree hdeg
  have hm2n : G.edgeFinset.card ≤ 2 * n := by omega
  obtain ⟨⟨hpos, hzero⟩, htm⟩ := maxCutThm3_spec_all A hconn hm2n
  refine ⟨?_, htm⟩
  by_cases hm0 : G.edgeFinset.card = 0
  · have hmc0 : maxCut G = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ maxCut_le_card_edgeFinset G)
    simp [hmc0]
  · have hm : 1 ≤ G.edgeFinset.card := Nat.pos_of_ne_zero hm0
    have hmin_ge : (5 : ℝ) / 6 ≤
        min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) := by
      refine le_min (by norm_num) ?_
      have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by positivity
      have h2mR : 2 * (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) := by
        have : 2 * G.edgeFinset.card ≤ 3 * n := by omega
        exact_mod_cast this
      have hdiv : (1 : ℝ) / 3 ≤ (n : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact (mul_le_mul_of_nonneg_right hmin_ge (Nat.cast_nonneg (maxCut G))).trans (hpos hm)

end Theorem3AndCorollaries

end Papers.arxiv_2202_13727
