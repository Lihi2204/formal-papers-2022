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

public import Papers.arxiv_2202_13727.EvenCycleFreeCutForward
public import Papers.arxiv_2202_13727.EvenCycleFree
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Constrained Max-Cut Solver on Even-Cycle-Free Graphs (Lemma 4)

This module implements `solveEvenCycleFreeCut` and proves **Lemma 4** (`lem4`, Section 4 of
`arXiv:2202.13727`): given a connected simple graph `G` with no even cycles (`¬ HasEvenCycle G`)
and disjoint vertex subsets `A_set, B_set` whose colors are fixed to opposite sides of the cut,
`solveEvenCycleFreeCut` decides in `O(m)` time whether `G` admits a maximum cut (of size
`|E(G)| - y`, where `y = oddCycleCount G`) separating `A_set` and `B_set`, and outputs such a
cut whenever one exists.

## Main definitions

* `solveEvenCycleFreeCut`: linear-time constrained Max-Cut solver for connected even-cycle-free
  graphs.
* `buildFixedVec`: computable linear-time builder encoding disjoint sets `A_set, B_set` as a
  constraint vector `Vector (Option Bool) n`.

## Main results

* `solveEvenCycleFreeCut_spec`: exact soundness, completeness, and linear `O(n + m)` time bound
  for `solveEvenCycleFreeCut` on every connected even-cycle-free graph (including trees and
  single-vertex graphs).
* `lemma_4_even_cycle_free_cut`: **Lemma 4** (`lem4`) of `arXiv:2202.13727` in `O(m)` time
  (`≤ 440 * m` ticks for `m ≥ 1`).
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

private theorem vec_get_set_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (v.set i x)[i] = x := by
  change (v.set i.val x)[i.val] = x
  simp

private theorem vec_get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (h : j ≠ i)
    (x : α) :
    (v.set i x)[j] = v[j] := by
  change (v.set i.val x)[j.val] = v[j.val]
  have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
  simp [hne]

private theorem listFoldM_append_spec {α β : Type*} (L1 L2 : List α) (a : β)
    (f : β → α → TimeM ℕ β) :
    (listFoldM (L1 ++ L2) a f).ret = (listFoldM L2 (listFoldM L1 a f).ret f).ret ∧
    (listFoldM (L1 ++ L2) a f).time + 1 =
      (listFoldM L1 a f).time + (listFoldM L2 (listFoldM L1 a f).ret f).time := by
  induction L1 generalizing a with
  | nil => simp [Nat.add_comm]
  | cons x xs ih =>
    simp only [List.cons_append, listFoldM_cons_ret, listFoldM_cons_time]
    obtain ⟨hr, ht⟩ := ih (f a x).ret
    exact ⟨hr, by omega⟩

/-- Fold specification for the entire forward pass over `comps.dropLast.zipIdx`. -/
theorem ecfForward_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) {comps : List (TBDComp n)} {compId : Vector ℕ n}
    (hH : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hcid : ∀ (i : ℕ) (hi : i < comps.length), ∀ v : Fin n,
      compId[v] = i ↔ v ∈ (tbdFinsets comps)[i]'(by simpa [tbdFinsets_length] using hi))
    (hnd_verts : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (rOf : (i : ℕ) → i + 1 < (tbdFinsets comps).length → Fin n)
    (hr_suf : ∀ (i : ℕ) (hi : i + 1 < (tbdFinsets comps).length),
      rOf i hi ∈ strictSuffixVerts (tbdFinsets comps) i)
    (hodd_b : ∀ (i : ℕ) (hi : i + 1 < (tbdFinsets comps).length),
      HasOddCycle (G.induce
        ((insert (rOf i hi) ((tbdFinsets comps)[i]'(Nat.lt_of_succ_lt hi)) : Finset (Fin n)) :
          Set (Fin n))))
    (htree_b : ∀ (i : ℕ) (hi : i + 1 < (tbdFinsets comps).length),
      (G.induce ((tbdFinsets comps)[i]'(Nat.lt_of_succ_lt hi) : Set (Fin n))).IsTree)
    (hcard2_b : ∀ (i : ℕ) (hi : i + 1 < (tbdFinsets comps).length),
      (edgesBetween G ((tbdFinsets comps)[i]'(Nat.lt_of_succ_lt hi))
        (strictSuffixVerts (tbdFinsets comps) i)).card = 2)
    (fixed0 : Vector (Option Bool) n) (r₀ : Fin n) :
    let H := tbdFinsets comps
    let t := comps.length - 1
    let st0 : ECFState n := ⟨⟨(vinit n false).ret, (vinit n 0).ret, (vinit n r₀).ret⟩,
      (vinit n (none : Option ℕ)).ret, fixed0, [], true⟩
    let m := listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep A.adj compId)
    let stEnd := m.ret
    (∀ v ∈ suffixVerts H t, stEnd.dfs.vis[v] = false) ∧
    (∀ v ∈ suffixVerts H t, ∀ cv, fixed0[v] = some cv → stEnd.fixed[v] = some cv) ∧
    (∀ c : Fin n → Bool,
      (∀ (i : ℕ) (_ : i < t) (hii : i + 1 < H.length),
        (uncutBlockEdges G (H[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii) c).card ≤ 1) →
      (∀ v : Fin n, ∀ cv, fixed0[v] = some cv → c v = cv) →
      stEnd.ok = true ∧ ∀ v ∈ suffixVerts H t, ∀ cv, stEnd.fixed[v] = some cv → c v = cv) ∧
    (stEnd.ok = true →
      BackInv G H rOf fixed0 t stEnd.dfs.dep stEnd.pidx stEnd.fixed stEnd.recsRev) ∧
    (stEnd.recsRev.map (fun r => r.verts.length)).sum ≤ (prefixVerts H t).card ∧
    stEnd.recsRev.length ≤ t ∧
    m.time ≤ 12 * (∑ v ∈ prefixVerts H t, (A.adj[v]).length) + 35 * (prefixVerts H t).card + 1 := by
  let H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  let st0 : ECFState n := ⟨⟨(vinit n false).ret, (vinit n 0).ret, (vinit n r₀).ret⟩,
    (vinit n (none : Option ℕ)).ret, fixed0, [], true⟩
  have hpref : ∀ k (_ : k ≤ comps.length - 1),
      let entries := (comps.dropLast.zipIdx).take k
      let m := listFoldM entries st0 (ecfBlockStep A.adj compId)
      let st := m.ret
      (∀ v ∈ suffixVerts H k, st.dfs.vis[v] = false) ∧
      (∀ v ∈ suffixVerts H k, st.pidx[v] = none) ∧
      (∀ v ∈ suffixVerts H k, ∀ cv, fixed0[v] = some cv → st.fixed[v] = some cv) ∧
      (∀ c : Fin n → Bool,
        (∀ (i : ℕ) (_ : i < k) (hii : i + 1 < H.length),
          (uncutBlockEdges G (H[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii) c).card ≤ 1) →
        (∀ v : Fin n, ∀ cv, fixed0[v] = some cv → c v = cv) →
        st.ok = true ∧ ∀ v ∈ suffixVerts H k, ∀ cv, st.fixed[v] = some cv → c v = cv) ∧
      (st.ok = true → BackInv G H rOf fixed0 k st.dfs.dep st.pidx st.fixed st.recsRev) ∧
      (st.recsRev.map (fun r => r.verts.length)).sum ≤ (prefixVerts H k).card ∧
      st.recsRev.length ≤ k ∧
      m.time ≤
        12 * (∑ v ∈ prefixVerts H k, (A.adj[v]).length) + 35 * (prefixVerts H k).card + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, listFoldM_nil_ret, listFoldM_nil_time]
      refine ⟨fun v _ => by simp [st0], fun v _ => by simp [st0],
        fun _ _ _ h => h, fun c _ hcf => ⟨rfl, fun v _ => hcf v⟩, ?_, by simp [st0],
        by simp [st0], by omega⟩
      intro _
      rw [backInv_iff]
      intro _ _ _ ans _
      refine ⟨fun _ _ => rfl, fun _ hi => by omega,
        fun v hv => by obtain ⟨j, hj, _⟩ := mem_prefixVerts.mp hv; omega⟩
    | succ k ih =>
      intro hk
      have hk_lt : k + 1 < comps.length := by
        have hpos : 0 < comps.length := by rw [← hlenH]; exact List.length_pos_of_ne_nil hH.ne_nil
        omega
      obtain ⟨iv, ip, ifix, icomp, iback, irec_sum, irec_len, itime⟩ := ih (by omega)
      have hlen_z : comps.dropLast.zipIdx.length = comps.length - 1 := by
        simp [List.length_dropLast]
      have htake_eq : comps.dropLast.zipIdx.take (k + 1) =
          comps.dropLast.zipIdx.take k ++ [(comps[k]'(by omega), k)] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
        congr 2
        simp [List.getElem_dropLast]
      obtain ⟨hret_app, htime_app⟩ := listFoldM_append_spec (comps.dropLast.zipIdx.take k)
        [(comps[k]'(by omega), k)] st0 (ecfBlockStep A.adj compId)
      set st := (listFoldM (comps.dropLast.zipIdx.take k) st0 (ecfBlockStep A.adj compId)).ret
      have hret_step : (listFoldM (comps.dropLast.zipIdx.take (k + 1)) st0
            (ecfBlockStep A.adj compId)).ret =
          (ecfBlockStep A.adj compId st (comps[k]'(by omega), k)).ret := by
        rw [htake_eq, hret_app]; simp [st]
      have htime_step : (listFoldM (comps.dropLast.zipIdx.take (k + 1)) st0
            (ecfBlockStep A.adj compId)).time =
          (listFoldM (comps.dropLast.zipIdx.take k) st0 (ecfBlockStep A.adj compId)).time +
            1 + (ecfBlockStep A.adj compId st (comps[k]'(by omega), k)).time := by
        rw [htake_eq]
        have h1 : (listFoldM [(comps[k]'(by omega), k)] st (ecfBlockStep A.adj compId)).time =
            1 + (ecfBlockStep A.adj compId st (comps[k]'(by omega), k)).time + 1 := by
          simp only [listFoldM_cons_time, listFoldM_nil_time]; omega
        omega
      obtain ⟨_, hs_vis, hs_pidx, hs_fix, hs_comp, hs_back, hs_rsum, hs_rlen, hs_t⟩ :=
        ecfBlockStep_spec A hH hcid hnd_verts rOf hr_suf hodd_b htree_b hcard2_b fixed0 k hk_lt
          st iv ip ifix icomp iback
      have hkH : k < H.length := by omega
      have hdisj_pre_k : Disjoint (prefixVerts H k) (H[k]'hkH) := by
        rw [Finset.disjoint_left]
        intro v hvp hvS
        obtain ⟨j, hjk, hj, hvj⟩ := mem_prefixVerts.mp hvp
        exact Finset.disjoint_left.mp (hH.disjoint_getElem hj hkH (by omega)) hvj hvS
      have hcard_pre : (prefixVerts H (k + 1)).card = (prefixVerts H k).card + (H[k]'hkH).card := by
        rw [prefixVerts_succ hkH, Finset.card_union_of_disjoint hdisj_pre_k]
      have hsum_pre : ∑ v ∈ prefixVerts H (k + 1), (A.adj[v]).length =
          (∑ v ∈ prefixVerts H k, (A.adj[v]).length) + ∑ v ∈ H[k]'hkH, (A.adj[v]).length := by
        rw [prefixVerts_succ hkH, Finset.sum_union hdisj_pre_k]
      have hHk_pos : 1 ≤ (H[k]'hkH).card := by
        obtain ⟨x, hx⟩ := hH.nonempty_parts (H[k]'hkH) (List.getElem_mem hkH)
        exact Finset.card_pos.mpr ⟨x, hx⟩
      dsimp only [H] at hcard_pre hsum_pre hHk_pos hs_rsum hs_rlen hs_t irec_sum irec_len itime ⊢
      rw [hret_step, htime_step]
      refine ⟨hs_vis, hs_pidx, hs_fix, hs_comp, hs_back, by omega, by omega, by omega⟩
  have htake_all : comps.dropLast.zipIdx.take (comps.length - 1) = comps.dropLast.zipIdx := by
    apply List.take_of_length_le
    simp [List.length_dropLast]
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8⟩ := hpref (comps.length - 1) le_rfl
  rw [htake_all] at h1 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h3, h4, h5, h6, h7, h8⟩

/-- Time bound for the backward reconstruction fold over saved `BlockRec` records. -/
theorem colorBlockVerts_fold_time_le {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n) :
    ∀ (recs : List (BlockRec n)) (ans : Vector Bool n),
      (listFoldM recs ans (colorBlockVerts dep pidx)).time ≤
        4 * (recs.map (fun r => r.verts.length)).sum + 3 * recs.length + 1 := by
  intro recs
  induction recs with
  | nil => intro ans; simp
  | cons r rs ih =>
    intro ans
    simp only [listFoldM_cons_time, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := (colorBlockVerts_spec dep pidx ans r).2.2
    have h2 := ih (colorBlockVerts dep pidx ans r).ret
    omega

/-- Post-forward-pass tail of `solveEvenCycleFreeCut`: validates the final tree and runs the
backward reconstruction pass. -/
private def solveECFTail {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (stEnd : ECFState n) (kLast : ℕ) (verts : List (Fin n)) (u₀ : Fin n) :
    TimeM ℕ (Option (Vector Bool n)) := do
  let visL ← vset stEnd.dfs.vis u₀ true
  let depL ← vset stEnd.dfs.dep u₀ 0
  let parL ← vset stEnd.dfs.par u₀ u₀
  let dfsF ← treeDFSLoop adj compId kLast verts.length ⟨visL, depL, parL⟩ [u₀]
  let flags ← checkLastTree dfsF.dep stEnd.fixed verts
  if !flags.1 && !flags.2 then pure none
  else
    let ans0 ← vinit n false
    let ans1 ← writeLastTree dfsF.dep ans0 (!flags.1) verts
    let ansF ← listFoldM stEnd.recsRev ans1 (colorBlockVerts dfsF.dep stEnd.pidx)
    pure (some ansF)

/-- Linear-time constrained Max-Cut solver for connected even-cycle-free graphs
(Section 4, Lemma 4 of `arXiv:2202.13727`). Returns `some col` encoding a maximum cut agreeing with
all `some b` entries of `fixed`, or `none` if no such maximum cut exists. -/
def solveEvenCycleFreeCut {n : ℕ} (adj : Vector (List (Fin n)) n)
    (fixed : Vector (Option Bool) n) : TimeM ℕ (Option (Vector Bool n)) := do
  if hn : 0 < n then
    let r₀ : Fin n := ⟨0, hn⟩
    let comps ← buildTBD adj
    let compId ← buildCompId comps
    let vis0 ← vinit n false
    let dep0 ← vinit n 0
    let par0 ← vinit n r₀
    let pidx0 ← vinit n (none : Option ℕ)
    let st0 : ECFState n := ⟨⟨vis0, dep0, par0⟩, pidx0, fixed, [], true⟩
    let stEnd ← listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)
    if !stEnd.ok then pure none
    else
      match comps.getLast? with
      | none => pure none
      | some lastComp =>
        match lastComp.verts with
        | [] => pure none
        | u₀ :: _ => solveECFTail adj compId stEnd (comps.length - 1) lastComp.verts u₀
  else pure none

/-- Computably builds a constraint vector `fixed` pinning `v ∈ A_set` to `true` and `v ∈ B_set` to
`false` in `≤ 3 * n + 2` ticks. -/
def buildFixedVec {n : ℕ} (A_set B_set : Finset (Fin n)) : TimeM ℕ (Vector (Option Bool) n) := do
  let f0 ← vinit n (none : Option Bool)
  listFoldM (List.finRange n) f0 fun vec v =>
    if v ∈ A_set then vset vec v (some true)
    else if v ∈ B_set then vset vec v (some false)
    else pure vec

private theorem solveECFTail_branch {n : ℕ} (stEnd : ECFState n) (dfsF : TreeDFSState n)
    (flags : Bool × Bool) (verts : List (Fin n)) :
    let m : TimeM ℕ (Option (Vector Bool n)) :=
      if (!flags.1 && !flags.2) = true then pure none
      else do
        let ans0 ← vinit n false
        let ans1 ← writeLastTree dfsF.dep ans0 (!flags.1) verts
        let ansF ← listFoldM stEnd.recsRev ans1 (colorBlockVerts dfsF.dep stEnd.pidx)
        pure (some ansF)
    m.ret =
      (if (!flags.1 && !flags.2) = true then none
       else some (listFoldM stEnd.recsRev
         (writeLastTree dfsF.dep (vinit n false).ret (!flags.1) verts).ret
         (colorBlockVerts dfsF.dep stEnd.pidx)).ret) ∧
    m.time =
      (if (!flags.1 && !flags.2) = true then 0
       else (n + 1) + (writeLastTree dfsF.dep (vinit n false).ret (!flags.1) verts).time +
         (listFoldM stEnd.recsRev
           (writeLastTree dfsF.dep (vinit n false).ret (!flags.1) verts).ret
           (colorBlockVerts dfsF.dep stEnd.pidx)).time) := by
  dsimp only
  by_cases hb : (!flags.1 && !flags.2) = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
      TimeM.time_bind, TimeM.time_pure]
    have hv : (vinit n false).time = n + 1 := rfl
    exact ⟨trivial, by omega⟩

private theorem solveECFTail_spec {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (stEnd : ECFState n) (kLast : ℕ) (verts : List (Fin n)) (u₀ : Fin n) :
    let dfsL0 : TreeDFSState n :=
      ⟨stEnd.dfs.vis.set u₀.val true u₀.isLt, stEnd.dfs.dep.set u₀.val 0 u₀.isLt,
       stEnd.dfs.par.set u₀.val u₀ u₀.isLt⟩
    let dfsF := (treeDFSLoop adj compId kLast verts.length dfsL0 [u₀]).ret
    let flags := (checkLastTree dfsF.dep stEnd.fixed verts).ret
    let ans0 := (vinit n false).ret
    let ans1 := (writeLastTree dfsF.dep ans0 (!flags.1) verts).ret
    let ansF := (listFoldM stEnd.recsRev ans1 (colorBlockVerts dfsF.dep stEnd.pidx)).ret
    (solveECFTail adj compId stEnd kLast verts u₀).ret =
      (if (!flags.1 && !flags.2) = true then none else some ansF) ∧
    (solveECFTail adj compId stEnd kLast verts u₀).time =
      3 + (treeDFSLoop adj compId kLast verts.length dfsL0 [u₀]).time +
      (checkLastTree dfsF.dep stEnd.fixed verts).time +
      (if (!flags.1 && !flags.2) = true then 0
       else (n + 1) + (writeLastTree dfsF.dep ans0 (!flags.1) verts).time +
         (listFoldM stEnd.recsRev ans1 (colorBlockVerts dfsF.dep stEnd.pidx)).time) := by
  unfold solveECFTail
  simp only [TimeM.ret_bind, TimeM.time_bind, vset_ret, vset_time]
  have hbr := solveECFTail_branch stEnd
    (treeDFSLoop adj compId kLast verts.length
      ⟨stEnd.dfs.vis.set u₀.val true u₀.isLt, stEnd.dfs.dep.set u₀.val 0 u₀.isLt,
       stEnd.dfs.par.set u₀.val u₀ u₀.isLt⟩ [u₀]).ret
    (checkLastTree
      (treeDFSLoop adj compId kLast verts.length
        ⟨stEnd.dfs.vis.set u₀.val true u₀.isLt, stEnd.dfs.dep.set u₀.val 0 u₀.isLt,
         stEnd.dfs.par.set u₀.val u₀ u₀.isLt⟩ [u₀]).ret.dep
      stEnd.fixed verts).ret verts
  refine ⟨hbr.1, ?_⟩
  have hbt := hbr.2
  have hadd : ∀ a b c : ℕ, 1 + (1 + (1 + (a + (b + c)))) = 3 + a + b + c := fun _ _ _ => by omega
  rw [hadd, hbt]

private theorem solveECF_unfold_fail {n : ℕ} (hn : 0 < n) (adj : Vector (List (Fin n)) n)
    (fixed : Vector (Option Bool) n) :
    let r₀ : Fin n := ⟨0, hn⟩
    let comps := (buildTBD adj).ret
    let compId := (buildCompId comps).ret
    let st0 : ECFState n := ⟨⟨(vinit n false).ret, (vinit n 0).ret, (vinit n r₀).ret⟩,
      (vinit n (none : Option ℕ)).ret, fixed, [], true⟩
    let stEnd := (listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)).ret
    stEnd.ok = false →
    (solveEvenCycleFreeCut adj fixed).ret = none ∧
    (solveEvenCycleFreeCut adj fixed).time =
      (buildTBD adj).time + (buildCompId comps).time + 4 * (n + 1) +
      (listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)).time := by
  intro r₀ comps compId st0 stEnd hok
  have hif : (if (!stEnd.ok) = true then (pure none : TimeM ℕ (Option (Vector Bool n)))
      else match comps.getLast? with
        | none => pure none
        | some lc => match lc.verts with
          | [] => pure none
          | u₀ :: _ => solveECFTail adj compId stEnd (comps.length - 1) lc.verts u₀) =
      pure none := by
    simp [hok]
  have h1 : (solveEvenCycleFreeCut adj fixed).ret =
      (pure none : TimeM ℕ (Option (Vector Bool n))).ret := by
    unfold solveEvenCycleFreeCut
    simp only [hn, ↓reduceDIte, TimeM.ret_bind]
    exact congrArg TimeM.ret hif
  have h2 : (solveEvenCycleFreeCut adj fixed).time =
      (buildTBD adj).time + ((buildCompId comps).time +
      ((vinit n false).time + ((vinit n 0).time + ((vinit n r₀).time +
      ((vinit n (none : Option ℕ)).time +
      ((listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)).time +
      (pure none : TimeM ℕ (Option (Vector Bool n))).time)))))) := by
    unfold solveEvenCycleFreeCut
    simp only [hn, ↓reduceDIte, TimeM.time_bind]
    exact congrArg (fun z => (buildTBD adj).time + ((buildCompId comps).time +
      ((vinit n false).time + ((vinit n 0).time + ((vinit n r₀).time +
      ((vinit n (none : Option ℕ)).time +
      ((listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)).time + z)))))))
      (congrArg TimeM.time hif)
  have hv1 : (vinit n false).time = n + 1 := rfl
  have hv2 : (vinit n 0).time = n + 1 := rfl
  have hv3 : (vinit n r₀).time = n + 1 := rfl
  have hv4 : (vinit n (none : Option ℕ)).time = n + 1 := rfl
  have hp : (pure none : TimeM ℕ (Option (Vector Bool n))).time = 0 := rfl
  exact ⟨h1, by omega⟩

private theorem solveECF_unfold_ok {n : ℕ} (hn : 0 < n) (adj : Vector (List (Fin n)) n)
    (fixed : Vector (Option Bool) n) (lastComp : TBDComp n) (u₀ : Fin n) (restL : List (Fin n)) :
    let r₀ : Fin n := ⟨0, hn⟩
    let comps := (buildTBD adj).ret
    let compId := (buildCompId comps).ret
    let st0 : ECFState n := ⟨⟨(vinit n false).ret, (vinit n 0).ret, (vinit n r₀).ret⟩,
      (vinit n (none : Option ℕ)).ret, fixed, [], true⟩
    let stEnd := (listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)).ret
    stEnd.ok = true → comps.getLast? = some lastComp → lastComp.verts = u₀ :: restL →
    let t := comps.length - 1
    let dfsL0 : TreeDFSState n :=
      ⟨stEnd.dfs.vis.set u₀.val true u₀.isLt, stEnd.dfs.dep.set u₀.val 0 u₀.isLt,
       stEnd.dfs.par.set u₀.val u₀ u₀.isLt⟩
    let dfsF := (treeDFSLoop adj compId t (u₀ :: restL).length dfsL0 [u₀]).ret
    let flags := (checkLastTree dfsF.dep stEnd.fixed (u₀ :: restL)).ret
    let ans0 := (vinit n false).ret
    let ans1 := (writeLastTree dfsF.dep ans0 (!flags.1) (u₀ :: restL)).ret
    let ansF := (listFoldM stEnd.recsRev ans1 (colorBlockVerts dfsF.dep stEnd.pidx)).ret
    (solveEvenCycleFreeCut adj fixed).ret =
      (if (!flags.1 && !flags.2) = true then none else some ansF) ∧
    (solveEvenCycleFreeCut adj fixed).time ≤
      (buildTBD adj).time + (buildCompId comps).time + 4 * (n + 1) +
      (listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)).time + 3 +
      (treeDFSLoop adj compId t (u₀ :: restL).length dfsL0 [u₀]).time +
      (checkLastTree dfsF.dep stEnd.fixed (u₀ :: restL)).time +
      (if (!flags.1 && !flags.2) = true then 0
       else (n + 1) + (writeLastTree dfsF.dep ans0 (!flags.1) (u₀ :: restL)).time +
         (listFoldM stEnd.recsRev ans1 (colorBlockVerts dfsF.dep stEnd.pidx)).time) := by
  intro r₀ comps compId st0 stEnd hok hlast hlv
  have htail_eq :
      (if (!stEnd.ok) = true then (pure none : TimeM ℕ (Option (Vector Bool n)))
       else match comps.getLast? with
         | none => pure none
         | some lc => match lc.verts with
           | [] => pure none
           | u :: _ => solveECFTail adj compId stEnd (comps.length - 1) lc.verts u) =
      solveECFTail adj compId stEnd (comps.length - 1) (u₀ :: restL) u₀ := by
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlast, hlv]
  have h1 : (solveEvenCycleFreeCut adj fixed).ret =
      (solveECFTail adj compId stEnd (comps.length - 1) (u₀ :: restL) u₀).ret := by
    unfold solveEvenCycleFreeCut
    simp only [hn, ↓reduceDIte, TimeM.ret_bind]
    exact congrArg TimeM.ret htail_eq
  have h2 : (solveEvenCycleFreeCut adj fixed).time =
      (buildTBD adj).time + ((buildCompId comps).time +
      ((vinit n false).time + ((vinit n 0).time + ((vinit n r₀).time +
      ((vinit n (none : Option ℕ)).time +
      ((listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)).time +
      (solveECFTail adj compId stEnd (comps.length - 1) (u₀ :: restL) u₀).time)))))) := by
    unfold solveEvenCycleFreeCut
    simp only [hn, ↓reduceDIte, TimeM.time_bind]
    exact congrArg (fun z => (buildTBD adj).time + ((buildCompId comps).time +
      ((vinit n false).time + ((vinit n 0).time + ((vinit n r₀).time +
      ((vinit n (none : Option ℕ)).time +
      ((listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep adj compId)).time + z)))))))
      (congrArg TimeM.time htail_eq)
  obtain ⟨htr, htt⟩ := solveECFTail_spec adj compId stEnd (comps.length - 1) (u₀ :: restL) u₀
  have hv1 : (vinit n false).time = n + 1 := rfl
  have hv2 : (vinit n 0).time = n + 1 := rfl
  have hv3 : (vinit n r₀).time = n + 1 := rfl
  have hv4 : (vinit n (none : Option ℕ)).time = n + 1 := rfl
  refine ⟨h1.trans htr, ?_⟩
  rw [h2, htt]
  have hsum : ∀ a b c d e f : ℕ,
      a + (b + ((n + 1) + ((n + 1) + ((n + 1) + ((n + 1) + (c + (3 + d + e + f))))))) =
      a + b + 4 * (n + 1) + c + 3 + d + e + f := fun _ _ _ _ _ _ => by omega
  rw [hv1, hv2, hv3, hv4, hsum]

private theorem combine_ecf_pre_time
    {t_bd t_cid t_fwd t_dfs t_chk deg_pre deg_last pre_c last_c n adj_sz : ℕ}
    (hbd : t_bd ≤ 17 * adj_sz + 85 * n + 35)
    (hcid : t_cid ≤ 5 * n + 3)
    (hfwd : t_fwd ≤ 12 * deg_pre + 35 * pre_c + 1)
    (hdfs : t_dfs ≤ 6 * deg_last + 4 * last_c)
    (hchk : t_chk ≤ 3 * last_c + 1)
    (hdeg : deg_pre + deg_last = adj_sz)
    (hcard : pre_c + last_c = n) :
    t_bd + t_cid + 4 * (n + 1) + t_fwd + 3 + t_dfs + t_chk ≤
      30 * adj_sz + 130 * n + 48 := by
  omega

private theorem combine_ecf_time_bad {t_tot t_pre n adj_sz : ℕ}
    (hunf : t_tot ≤ t_pre + 0)
    (hpre : t_pre ≤ 30 * adj_sz + 130 * n + 48) :
    t_tot ≤ 30 * adj_sz + 140 * n + 55 := by
  omega

private theorem combine_ecf_time_ok {t_tot t_pre t_w t_b rsum rlen pre_c last_c t_k n adj_sz : ℕ}
    (hunf : t_tot ≤ t_pre + ((n + 1) + t_w + t_b))
    (hpre : t_pre ≤ 30 * adj_sz + 130 * n + 48)
    (hw : t_w ≤ 3 * last_c + 1)
    (hb : t_b ≤ 4 * rsum + 3 * rlen + 1)
    (hrsum : rsum ≤ pre_c) (hrlen : rlen ≤ t_k) (htk : t_k ≤ pre_c)
    (hcard : pre_c + last_c = n) :
    t_tot ≤ 30 * adj_sz + 140 * n + 55 := by
  omega

/-- Full specification of `solveEvenCycleFreeCut` for any connected even-cycle-free graph on
`Fin n` (`n ≥ 1`, including trees and `n = 1, m = 0`). -/
theorem solveEvenCycleFreeCut_spec {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (A : AdjList G) (hconn : G.Connected) (hno : ¬ HasEvenCycle G)
    (fixed : Vector (Option Bool) n) :
    let m := solveEvenCycleFreeCut A.adj fixed
    (m.ret.isSome = true ↔
      ∃ c : Fin n → Bool,
        cutSizeBool G c = G.edgeFinset.card - oddCycleCount G ∧
        ∀ v : Fin n, ∀ cv, fixed[v] = some cv → c v = cv) ∧
    (∀ ans : Vector Bool n, m.ret = some ans →
      cutSizeBool G (fun v => ans[v]) = G.edgeFinset.card - oddCycleCount G ∧
      ∀ v : Fin n, ∀ cv, fixed[v] = some cv → ans[v] = cv) ∧
    m.time ≤ 30 * adjListSize A.adj + 140 * n + 55 := by
  classical
  let r₀ : Fin n := ⟨0, hn⟩
  obtain ⟨hH, hnd_verts, hioc_iff, hioc_root, hbuild_t⟩ := buildTBD_spec A hconn
  set comps := (buildTBD A.adj).ret
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hH_pos : 0 < H.length := List.length_pos_of_ne_nil hH.ne_nil
  have hno0 : ¬ HasEvenCycle (G.induce (suffixVerts H 0 : Set (Fin n))) := by
    intro h
    obtain ⟨u, p, hp_cyc, hp_even⟩ := hasEvenCycle_iff.mp h
    let emb := SimpleGraph.Embedding.induce (G := G) (suffixVerts H 0 : Set (Fin n))
    exact hno (hasEvenCycle_iff.mpr ⟨emb.toHom u, p.map emb.toHom, hp_cyc.map emb.injective,
      by rw [SimpleGraph.Walk.length_map]; exact hp_even⟩)
  obtain ⟨hstr_init, hlast_tree, _, _, _⟩ := hH.evenCycleFree_suffix_structure 0 hH_pos hno0
  obtain ⟨hodd_eq, _, _, _, _⟩ := hH.maxCut_eq_of_not_hasEvenCycle hconn hno
  have hpw_comps : comps.Pairwise fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hiH : i < H.length := by omega
    have hjH : j < H.length := by omega
    have hd := hH.disjoint_getElem hiH hjH (Nat.ne_of_lt hij)
    rwa [tbdFinsets_getElem comps i hiH, tbdFinsets_getElem comps j hjH] at hd
  have hcid_raw := buildCompId_spec comps hpw_comps
  have hcomps_sum : (comps.map fun c => c.verts.length).sum = n := by
    have hmap : comps.map (fun c => c.verts.length) = H.map Finset.card := by
      apply List.ext_getElem (by simp [hlenH])
      intro i hi1 hi2
      have hiH : i < H.length := by simpa using hi2
      have hiC : i < comps.length := by simpa using hi1
      simp only [List.getElem_map]
      rw [tbdFinsets_getElem comps i hiH,
        List.toFinset_card_of_nodup (hnd_verts comps[i] (List.getElem_mem hiC)).1]
    rw [hmap]
    have hsum_H : ∀ (L : List (Finset (Fin n))), L.Pairwise Disjoint →
        (L.map Finset.card).sum = (L.foldr (· ∪ ·) (∅ : Finset (Fin n))).card := by
      intro L
      induction L with
      | nil => simp
      | cons s ss ih =>
        intro hpw
        obtain ⟨hd_s, hpw_ss⟩ := List.pairwise_cons.mp hpw
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        rw [Finset.card_union_of_disjoint, ← ih hpw_ss]
        rw [Finset.disjoint_left]
        intro v hvs hvss
        have hmem_ex : ∃ a ∈ ss, v ∈ a := by
          clear ih hd_s hpw_ss hpw
          induction ss with
          | nil => simp at hvss
          | cons a as iha =>
            simp only [List.foldr_cons, Finset.mem_union] at hvss
            rcases hvss with h | h
            · exact ⟨a, List.mem_cons_self, h⟩
            · obtain ⟨b, hb, hvb⟩ := iha h
              exact ⟨b, List.mem_cons_of_mem _ hb, hvb⟩
        obtain ⟨a, ha, hva⟩ := hmem_ex
        exact Finset.disjoint_left.mp (hd_s a ha) hvs hva
    rw [hsum_H H hH.pairwise_disjoint]
    have hmem_foldr : ∀ (L : List (Finset (Fin n))) (s : Finset (Fin n)), s ∈ L →
        ∀ v ∈ s, v ∈ L.foldr (· ∪ ·) (∅ : Finset (Fin n)) := by
      intro L
      induction L with
      | nil => intro _ hs; cases hs
      | cons a as iha =>
        intro s hs v hvs
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact Or.inl hvs
        · exact Or.inr (iha s hs' v hvs)
    have huniv : H.foldr (· ∪ ·) (∅ : Finset (Fin n)) = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨s, hs, hvs⟩ := hH.cover v
      exact hmem_foldr H s hs v hvs
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hcomps_len_le : comps.length ≤ n := by
    have hle : comps.length ≤ (comps.map fun c => c.verts.length).sum := by
      have : ∀ L : List (TBDComp n), (∀ c ∈ L, c.verts ≠ []) →
          L.length ≤ (L.map fun c => c.verts.length).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons c cs ih =>
          intro h
          have hc : 1 ≤ c.verts.length := List.length_pos_of_ne_nil (h c List.mem_cons_self)
          have hcs := ih fun c' hc' => h c' (List.mem_cons_of_mem c hc')
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
      exact this comps fun c hc => (hnd_verts c hc).2
    omega
  have hcid_t : (buildCompId comps).time ≤ 5 * n + 3 := by
    have ht := buildCompId_time_le comps
    omega
  set compId := (buildCompId comps).ret
  have hcid : ∀ (i : ℕ) (hi : i < comps.length), ∀ v : Fin n,
      compId[v] = i ↔ v ∈ H[i]'(by omega) := by
    intro i hi v
    have hiH : i < H.length := by omega
    constructor
    · intro hEq
      obtain ⟨S, hS, hvS⟩ := hH.cover v
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hS
      have hjC : j < comps.length := by omega
      have hv_j : v ∈ (comps[j]'hjC).verts := by
        rwa [tbdFinsets_getElem comps j hj, List.mem_toFinset] at hvS
      have hcj : compId[v] = j := hcid_raw j hjC v hv_j
      have hij : j = i := hcj.symm.trans hEq
      subst hij
      exact hvS
    · intro hv
      rw [tbdFinsets_getElem comps i hiH, List.mem_toFinset] at hv
      exact hcid_raw i hi v hv
  have hr_exists : ∀ (k : ℕ) (hk : k + 1 < H.length),
      ∃ r : Fin n, r ∈ strictSuffixVerts H k ∧
        HasOddCycle (G.induce ((insert r (H[k]'(Nat.lt_of_succ_lt hk)) : Finset (Fin n)) :
          Set (Fin n))) := by
    intro k hk
    have hioc_k := (hstr_init k (Nat.zero_le k) hk).1
    have hk_c : k < (buildTBD A.adj).ret.length := by
      change k < comps.length; omega
    have htrue : (comps[k]'hk_c).isIOC = true := (hioc_iff k hk_c).mpr hioc_k
    obtain ⟨r, _, hr_s, hodd_r, _⟩ := hioc_root k hk_c htrue
    refine ⟨r, hr_s, ?_⟩
    rw [Finset.coe_insert]
    exact hodd_r
  let rOf : (k : ℕ) → k + 1 < H.length → Fin n := fun k hk => Classical.choose (hr_exists k hk)
  have hr_suf : ∀ (k : ℕ) (hk : k + 1 < H.length), rOf k hk ∈ strictSuffixVerts H k :=
    fun k hk => (Classical.choose_spec (hr_exists k hk)).1
  have hodd_b : ∀ (k : ℕ) (hk : k + 1 < H.length),
      HasOddCycle (G.induce ((insert (rOf k hk) (H[k]'(Nat.lt_of_succ_lt hk)) : Finset (Fin n)) :
        Set (Fin n))) :=
    fun k hk => (Classical.choose_spec (hr_exists k hk)).2
  have htree_b : ∀ (k : ℕ) (hk : k + 1 < H.length),
      (G.induce (H[k]'(Nat.lt_of_succ_lt hk) : Set (Fin n))).IsTree :=
    fun k hk => (isIOCTree_iff.mp (hstr_init k (Nat.zero_le k) hk).1).2.1
  have hcard2_b : ∀ (k : ℕ) (hk : k + 1 < H.length),
      (edgesBetween G (H[k]'(Nat.lt_of_succ_lt hk)) (strictSuffixVerts H k)).card = 2 :=
    fun k hk => (hstr_init k (Nat.zero_le k) hk).2
  have honly_b : ∀ (k : ℕ) (hk : k + 1 < H.length),
      ∀ u ∈ H[k]'(Nat.lt_of_succ_lt hk), ∀ w ∈ strictSuffixVerts H k, G.Adj u w → w = rOf k hk := by
    intro k hk u hu w hw hadj
    have hdisj : Disjoint (H[k]'(Nat.lt_of_succ_lt hk)) (strictSuffixVerts H k) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨j, hkj, hj, hvj⟩ := mem_strictSuffixVerts.mp hv2
      exact Finset.disjoint_left.mp (hH.disjoint_getElem (Nat.lt_of_succ_lt hk) hj (by omega))
        hv1 hvj
    have hk_c : k < comps.length := by omega
    have hcross_nd := (findCrossEdges_spec A compId k (comps[k]'hk_c).verts
      (hnd_verts _ (List.getElem_mem hk_c)).1).1
    have hcross_mem := (findCrossEdges_spec A compId k (comps[k]'hk_c).verts
      (hnd_verts _ (List.getElem_mem hk_c)).1).2.1
    have hcid_gt : ∀ z : Fin n, k < compId[z] ↔ z ∈ strictSuffixVerts H k := by
      intro z
      obtain ⟨Sz, hSz, hzSz⟩ := hH.cover z
      obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hSz
      rw [(hcid iz (by omega) z).mpr hzSz, mem_strictSuffixVerts]
      constructor
      · intro hlt; exact ⟨iz, hlt, hiz, hzSz⟩
      · rintro ⟨j, hkj, hj, hzj⟩
        have heq : iz = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hH.disjoint_getElem hiz hj hne) hzSz hzj
        omega
    obtain ⟨_, _, _, _, _, _, _, _, hall⟩ := two_cross_edges_at_root hdisj
      (htree_b k hk).2 (hr_suf k hk) (hodd_b k hk) (hcard2_b k hk) hcross_nd
      (fun p => by
        rw [hcross_mem, ← List.mem_toFinset, ← tbdFinsets_getElem comps k (Nat.lt_of_succ_lt hk),
          hcid_gt])
    exact (hall u hu w hw hadj).1
  let st0 : ECFState n := ⟨⟨(vinit n false).ret, (vinit n 0).ret, (vinit n r₀).ret⟩,
    (vinit n (none : Option ℕ)).ret, fixed, [], true⟩
  obtain ⟨hf_vis, hf_fix, hf_comp, hf_back, hf_rsum, hf_rlen, hf_t⟩ :=
    ecfForward_spec A hH hcid hnd_verts rOf hr_suf hodd_b htree_b hcard2_b fixed r₀
  set stEnd := (listFoldM comps.dropLast.zipIdx st0 (ecfBlockStep A.adj compId)).ret
  let t := comps.length - 1
  have ht_lt_c : t < comps.length := by omega
  have ht_lt_H : t < H.length := by omega
  let lastComp := comps[t]'ht_lt_c
  let Slast := H[t]'ht_lt_H
  have hlast_eq : comps.getLast? = some lastComp := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem ht_lt_c]
  have hSlast_eq : Slast = lastComp.verts.toFinset := tbdFinsets_getElem comps t ht_lt_H
  have hnd_last : lastComp.verts.Nodup := (hnd_verts lastComp (List.getElem_mem ht_lt_c)).1
  have hne_last : lastComp.verts ≠ [] := (hnd_verts lastComp (List.getElem_mem ht_lt_c)).2
  have hcard_last : lastComp.verts.length = Slast.card := by
    rw [hSlast_eq, List.toFinset_card_of_nodup hnd_last]
  have hsuft_eq : suffixVerts H t = Slast := by
    ext v
    simp only [mem_suffixVerts]
    constructor
    · rintro ⟨j, htj, hj, hvj⟩
      have hjt : j = t := by omega
      subst hjt; exact hvj
    · intro hv; exact ⟨t, le_rfl, ht_lt_H, hv⟩
  have hpre_disj_last : Disjoint (prefixVerts H t) Slast := by
    rw [← hsuft_eq]; exact disjoint_prefix_suffix hH t
  have hpre_union_last : prefixVerts H t ∪ Slast = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_prefixVerts, Finset.mem_univ, iff_true]
    obtain ⟨Sv, hSv, hv⟩ := hH.cover v
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hSv
    by_cases hlt : iv < t
    · exact Or.inl ⟨iv, hlt, hiv, hv⟩
    · right
      have heq : iv = t := by omega
      subst heq; exact hv
  have hcard_sum : (prefixVerts H t).card + Slast.card = n := by
    rw [← Finset.card_union_of_disjoint hpre_disj_last, hpre_union_last, Finset.card_univ,
      Fintype.card_fin]
  have hdeg_sum : (∑ v ∈ prefixVerts H t, (A.adj[v]).length) +
      (∑ v ∈ Slast, (A.adj[v]).length) = adjListSize A.adj := by
    rw [← Finset.sum_union hpre_disj_last, hpre_union_last]
    rfl
  have ht_le_pre : t ≤ (prefixVerts H t).card := by
    have h1 : ∀ k (_ : k ≤ H.length), k ≤ (prefixVerts H k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ihk =>
        intro hk
        have hdisj_k : Disjoint (prefixVerts H k) (H[k]'(by omega)) := by
          rw [Finset.disjoint_left]
          intro v hvp hvS
          obtain ⟨j, hjk, hj, hvj⟩ := mem_prefixVerts.mp hvp
          exact Finset.disjoint_left.mp (hH.disjoint_getElem hj (by omega) (by omega)) hvj hvS
        rw [prefixVerts_succ (by omega), Finset.card_union_of_disjoint hdisj_k]
        obtain ⟨x, hx⟩ := hH.nonempty_parts (H[k]'(by omega)) (List.getElem_mem _)
        have hpos_k : 1 ≤ (H[k]'(by omega)).card := Finset.card_pos.mpr ⟨x, hx⟩
        have := ihk (by omega)
        omega
    exact h1 t (by omega)
  cases hok_end : stEnd.ok with
  | false =>
    obtain ⟨hret_none, htime_none⟩ := solveECF_unfold_fail hn A.adj fixed hok_end
    have htime_le : (solveEvenCycleFreeCut A.adj fixed).time ≤
        30 * adjListSize A.adj + 140 * n + 55 := by
      have h1 : (buildTBD A.adj).time ≤ 17 * adjListSize A.adj + 85 * n + 35 := hbuild_t
      have h2 : (buildCompId (buildTBD A.adj).ret).time ≤ 5 * n + 3 := hcid_t
      have h3 : (listFoldM (buildTBD A.adj).ret.dropLast.zipIdx st0
            (ecfBlockStep A.adj (buildCompId (buildTBD A.adj).ret).ret)).time ≤
          12 * (∑ v ∈ prefixVerts H t, (A.adj[v]).length) + 35 * (prefixVerts H t).card + 1 :=
        hf_t
      have h4 : (solveEvenCycleFreeCut A.adj fixed).time =
          (buildTBD A.adj).time + (buildCompId (buildTBD A.adj).ret).time + 4 * (n + 1) +
          (listFoldM (buildTBD A.adj).ret.dropLast.zipIdx st0
            (ecfBlockStep A.adj (buildCompId (buildTBD A.adj).ret).ret)).time :=
        htime_none
      omega
    dsimp only
    rw [hret_none]
    refine ⟨?_, (fun _ h => by cases h), htime_le⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    rintro c ⟨hcut, hcf⟩
    rw [hodd_eq] at hcut
    have hblocks := (cut_eq_sub_odd_iff_blocks hH rOf hr_suf hodd_b honly_b c).mp hcut |>.1
    have htrue := (hf_comp c (fun i hi hii => hblocks i hii) hcf).1
    rw [hok_end] at htrue; cases htrue
  | true =>
    cases hlv : lastComp.verts with
    | nil => exact absurd hlv hne_last
    | cons u₀ restL =>
      obtain ⟨hunf_ret, hunf_t⟩ := solveECF_unfold_ok hn A.adj fixed lastComp u₀ restL
        hok_end hlast_eq hlv
      have hu₀_in : u₀ ∈ Slast := by rw [hSlast_eq, hlv]; simp
      have hSlast_eq_H : H[H.length - 1]'(Nat.sub_lt hH_pos Nat.one_pos) = Slast := by
        simp only [Slast, t, hlenH]
      have hlast_tree' : (G.induce (Slast : Set (Fin n))).IsTree := by
        rwa [← hSlast_eq_H]
      let dfsL0 : TreeDFSState n :=
        ⟨stEnd.dfs.vis.set u₀.val true u₀.isLt, stEnd.dfs.dep.set u₀.val 0 u₀.isLt,
         stEnd.dfs.par.set u₀.val u₀ u₀.isLt⟩
      have hrem_L : (treeRemSet Slast dfsL0.vis [u₀]).card ≤ (u₀ :: restL).length := by
        rw [← hlv, hcard_last]; exact Finset.card_le_card fun w hw => (mem_treeRemSet.mp hw).1
      have hpar_L0 : TreeParInv G Slast u₀ dfsL0 := by
        rw [treeParInv_iff]
        intro w hwS hwv
        by_cases hwu : w = u₀
        · subst hwu
          exact Or.inl ⟨rfl, vec_get_set_eq stEnd.dfs.dep w 0, vec_get_set_eq stEnd.dfs.par w w⟩
        · rw [vec_get_set_ne _ hwu, hf_vis w (hsuft_eq.symm ▸ hwS)] at hwv; cases hwv
      have hfront_L0 : ∀ x ∈ Slast, dfsL0.vis[x] = true → x ∉ [u₀] →
          ∀ y ∈ Slast, G.Adj x y → dfsL0.vis[y] = true := by
        intro x hxS hxv hx_not
        have hne : x ≠ u₀ := fun h => hx_not (h ▸ List.mem_cons_self)
        rw [vec_get_set_ne _ hne, hf_vis x (hsuft_eq.symm ▸ hxS)] at hxv; cases hxv
      obtain ⟨hL_out, hL_mon, hL_par, hL_closed, hL_t⟩ :=
        treeDFSLoop_spec A compId t Slast u₀ (hcid t ht_lt_c) (u₀ :: restL).length dfsL0 [u₀]
          hrem_L (vec_get_set_eq stEnd.dfs.vis u₀ true) (List.nodup_singleton u₀)
          (fun w hw => by
            rcases List.mem_singleton.mp hw with rfl; exact ⟨hu₀_in, vec_get_set_eq _ _ _⟩)
          hpar_L0 hfront_L0
      set dfsF := (treeDFSLoop A.adj compId t (u₀ :: restL).length dfsL0 [u₀]).ret
      have hL_all_vis : ∀ w ∈ Slast, dfsF.vis[w] = true :=
        all_vis_of_connected hlast_tree'.1 hL_closed hu₀_in
          (hL_mon u₀ (vec_get_set_eq stEnd.dfs.vis u₀ true)).1
      have htree_L : ∀ w ∈ Slast,
          (w = u₀ ∧ dfsF.dep[w] = 0 ∧ dfsF.par[w] = u₀) ∨
          (w ≠ u₀ ∧ dfsF.par[w] ∈ Slast ∧ G.Adj dfsF.par[w] w ∧
            dfsF.dep[w] = dfsF.dep[dfsF.par[w]] + 1) :=
        fun w hwS => by
          rcases (treeParInv_iff.mp hL_par) w hwS (hL_all_vis w hwS) with h | ⟨h1, h2, _, h4, h5⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, h4, h5⟩
      have hL_pre_dep : ∀ v ∈ prefixVerts H t, dfsF.dep[v] = stEnd.dfs.dep[v] ∧
          stEnd.pidx[v] = stEnd.pidx[v] := fun v hv => by
        have hv_not : v ∉ Slast := fun h => Finset.disjoint_left.mp hpre_disj_last hv h
        have hv_ne : v ≠ u₀ := fun h => hv_not (h ▸ hu₀_in)
        exact ⟨(hL_out v hv_not).2.1.trans (vec_get_set_ne _ hv_ne _), rfl⟩
      obtain ⟨hchk1, hchk2, hchk_t⟩ := checkLastTree_spec dfsF.dep stEnd.fixed (u₀ :: restL)
      set flags := (checkLastTree dfsF.dep stEnd.fixed (u₀ :: restL)).ret
      have hSlast_mem : ∀ v, v ∈ u₀ :: restL ↔ v ∈ Slast := fun v => by
        rw [hSlast_eq, hlv, List.mem_toFinset]
      have hL_t_le : (treeDFSLoop A.adj compId t (u₀ :: restL).length dfsL0 [u₀]).time ≤
          6 * (∑ v ∈ Slast, (A.adj[v]).length) + 4 * Slast.card := by
        have h1 := hL_t.trans (treeDFSPot_le A.adj Slast dfsL0.vis [u₀])
        have h2 : ∑ v ∈ Slast, (6 * (A.adj[v]).length + 4) =
            6 * (∑ v ∈ Slast, (A.adj[v]).length) + 4 * Slast.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]; ring
        omega
      have hlen_u : (u₀ :: restL).length = Slast.card := by rw [← hlv, hcard_last]
      have hchk_t' : (checkLastTree dfsF.dep stEnd.fixed (u₀ :: restL)).time ≤
          3 * Slast.card + 1 := by
        rw [← hlen_u]; exact hchk_t
      have htree_col_iff : ∀ c : Fin n → Bool, uncutTreeEdges G Slast c = ∅ ↔
          (∀ v ∈ Slast, c v = (dfsF.dep[v] % 2 == 1)) ∨
          (∀ v ∈ Slast, c v = !(dfsF.dep[v] % 2 == 1)) := by
        intro c
        constructor
        · intro hemp
          have hprop_c : ∀ x y : (Slast : Set (Fin n)),
              (G.induce (Slast : Set (Fin n))).Adj x y → c x.1 ≠ c y.1 := fun x y hxy hEq => by
            have hm : s(x.1, y.1) ∈ uncutTreeEdges G Slast c :=
              mem_uncutTreeEdges_mk.mpr ⟨hxy, x.2, y.2, hEq⟩
            rw [hemp] at hm; cases hm
          have hprop_d : ∀ x y : (Slast : Set (Fin n)),
              (G.induce (Slast : Set (Fin n))).Adj x y →
              (dfsF.dep[x.1] % 2 == 1) ≠ (dfsF.dep[y.1] % 2 == 1) := fun x y hxy =>
            dep_adj_parity_ne hlast_tree'.2 hu₀_in htree_L x.2 y.2 hxy
          rcases eq_or_eq_not_of_isProper_connected hlast_tree'.1 hprop_c hprop_d with
            h | h
          · exact Or.inl fun v hv => congrFun h ⟨v, hv⟩
          · exact Or.inr fun v hv => congrFun h ⟨v, hv⟩
        · intro hor
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            rw [mem_uncutTreeEdges_mk] at he
            have hne := dep_adj_parity_ne hlast_tree'.2 hu₀_in htree_L he.2.1 he.2.2.1 he.1
            rcases hor with h | h
            · rw [h x he.2.1, h y he.2.2.1] at he; exact hne he.2.2.2
            · rw [h x he.2.1, h y he.2.2.1] at he
              have hnot_inj : ∀ a b : Bool, (!a) = (!b) → a = b := by decide
              exact hne (hnot_inj _ _ he.2.2.2)
      have hpre_t_all : (buildTBD A.adj).time + (buildCompId (buildTBD A.adj).ret).time +
          4 * (n + 1) +
          (listFoldM (buildTBD A.adj).ret.dropLast.zipIdx st0
            (ecfBlockStep A.adj (buildCompId (buildTBD A.adj).ret).ret)).time + 3 +
          (treeDFSLoop A.adj compId t (u₀ :: restL).length dfsL0 [u₀]).time +
          (checkLastTree dfsF.dep stEnd.fixed (u₀ :: restL)).time ≤
          30 * adjListSize A.adj + 130 * n + 48 :=
        combine_ecf_pre_time hbuild_t hcid_t hf_t hL_t_le hchk_t' hdeg_sum hcard_sum
      by_cases hfl_bad : (!flags.1 && !flags.2) = true
      · have hf1 : flags.1 = false := by cases h : flags.1 <;> simp [h] at hfl_bad ⊢
        have hf2 : flags.2 = false := by cases h : flags.2 <;> simp [h] at hfl_bad ⊢
        simp only [hfl_bad, ↓reduceIte] at hunf_ret hunf_t
        have htime_le : (solveEvenCycleFreeCut A.adj fixed).time ≤
            30 * adjListSize A.adj + 140 * n + 55 :=
          combine_ecf_time_bad hunf_t hpre_t_all
        dsimp only
        rw [hunf_ret]
        refine ⟨?_, (fun _ h => by cases h), htime_le⟩
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
        rintro c ⟨hcut, hcf⟩
        rw [hodd_eq] at hcut
        obtain ⟨hblocks, hlast_emp⟩ :=
          (cut_eq_sub_odd_iff_blocks hH rOf hr_suf hodd_b honly_b c).mp hcut
        have hfix_L := (hf_comp c (fun i hi hii => hblocks i hii) hcf).2
        rcases (htree_col_iff c).mp (by rwa [hSlast_eq_H] at hlast_emp) with hc1 | hc2
        · have htrue : flags.1 = true := hchk1.mpr fun v hv cv hfv => by
            have hvS := (hSlast_mem v).mp hv
            rw [← hc1 v hvS]; exact (hfix_L v (hsuft_eq.symm ▸ hvS) cv hfv).symm
          rw [hf1] at htrue; cases htrue
        · have htrue : flags.2 = true := hchk2.mpr fun v hv cv hfv => by
            have hvS := (hSlast_mem v).mp hv
            rw [← hc2 v hvS]; exact (hfix_L v (hsuft_eq.symm ▸ hvS) cv hfv).symm
          rw [hf2] at htrue; cases htrue
      · simp only [hfl_bad, Bool.false_eq_true, ↓reduceIte] at hunf_ret hunf_t
        let ans0 := (vinit n false).ret
        let ans1 := (writeLastTree dfsF.dep ans0 (!flags.1) (u₀ :: restL)).ret
        let ansF := (listFoldM stEnd.recsRev ans1 (colorBlockVerts dfsF.dep stEnd.pidx)).ret
        obtain ⟨_, hw_in, hw_t⟩ := writeLastTree_spec dfsF.dep ans0 (!flags.1) (u₀ :: restL)
        have hw_t' : (writeLastTree dfsF.dep ans0 (!flags.1) (u₀ :: restL)).time ≤
            3 * Slast.card + 1 := by rw [← hlen_u]; exact hw_t
        have hback_t := colorBlockVerts_fold_time_le dfsF.dep stEnd.pidx stEnd.recsRev ans1
        have htime_le : (solveEvenCycleFreeCut A.adj fixed).time ≤
            30 * adjListSize A.adj + 140 * n + 55 :=
          combine_ecf_time_ok hunf_t hpre_t_all hw_t' hback_t hf_rsum hf_rlen ht_le_pre hcard_sum
        have hans1_fix : ∀ v ∈ suffixVerts H t, ∀ cv,
            stEnd.fixed[v.val]'v.isLt = some cv → ans1[v.val]'v.isLt = cv := by
          intro v hv cv hfv
          have hvS : v ∈ Slast := hsuft_eq ▸ hv
          have hvL : v ∈ u₀ :: restL := (hSlast_mem v).mpr hvS
          have hwi : ans1[v.val]'v.isLt =
              if (!flags.1) = true then !(dfsF.dep[v.val]'v.isLt % 2 == 1)
              else (dfsF.dep[v.val]'v.isLt % 2 == 1) := hw_in v hvL
          rw [hwi]
          cases hf1 : flags.1 with
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact (hchk1.mp hf1 v hvL cv hfv).symm
          | false =>
            have hf2 : flags.2 = true := by cases h : flags.2 <;> simp [hf1, h] at hfl_bad ⊢
            simp only [Bool.not_false, ↓reduceIte]
            exact (hchk2.mp hf2 v hvL cv hfv).symm
        obtain ⟨hb_suf, hb_blocks, hb_pre⟩ :=
          (backInv_iff.mp (hf_back hok_end)) dfsF.dep stEnd.pidx hL_pre_dep ans1 hans1_fix
        have hansF_cut : cutSizeBool G (fun v => ansF[v.val]'v.isLt) =
            G.edgeFinset.card - oddCycleCount G := by
          rw [hodd_eq, cut_eq_sub_odd_iff_blocks hH rOf hr_suf hodd_b honly_b]
          refine ⟨fun k hk => hb_blocks k (Nat.lt_sub_of_add_lt (hlenH ▸ hk)) hk, ?_⟩
          rw [hSlast_eq_H, htree_col_iff]
          cases hf1 : flags.1 with
          | true =>
            left
            intro v hvS
            have h1 : ansF[v.val]'v.isLt = ans1[v.val]'v.isLt := hb_suf v (hsuft_eq.symm ▸ hvS)
            have h2 : ans1[v.val]'v.isLt =
                if (!flags.1) = true then !(dfsF.dep[v.val]'v.isLt % 2 == 1)
                else (dfsF.dep[v.val]'v.isLt % 2 == 1) := hw_in v ((hSlast_mem v).mpr hvS)
            rw [h1, h2, hf1]; rfl
          | false =>
            right
            intro v hvS
            have h1 : ansF[v.val]'v.isLt = ans1[v.val]'v.isLt := hb_suf v (hsuft_eq.symm ▸ hvS)
            have h2 : ans1[v.val]'v.isLt =
                if (!flags.1) = true then !(dfsF.dep[v.val]'v.isLt % 2 == 1)
                else (dfsF.dep[v.val]'v.isLt % 2 == 1) := hw_in v ((hSlast_mem v).mpr hvS)
            rw [h1, h2, hf1]; rfl
        have hansF_fix : ∀ v : Fin n, ∀ cv,
            fixed[v.val]'v.isLt = some cv → ansF[v.val]'v.isLt = cv := by
          intro v cv hfv
          have hmem : v ∈ prefixVerts H t ∪ Slast := by
            rw [hpre_union_last]; exact Finset.mem_univ v
          rcases Finset.mem_union.mp hmem with hvp | hvS
          · exact hb_pre v hvp cv hfv
          · exact (hb_suf v (hsuft_eq.symm ▸ hvS)).trans
              (hans1_fix v (hsuft_eq.symm ▸ hvS) cv (hf_fix v (hsuft_eq.symm ▸ hvS) cv hfv))
        dsimp only
        rw [hunf_ret]
        refine ⟨⟨fun _ => ⟨fun v => ansF[v.val]'v.isLt, hansF_cut, hansF_fix⟩, fun _ => rfl⟩,
          fun ans hans => ?_, htime_le⟩
        cases hans
        exact ⟨hansF_cut, hansF_fix⟩

/-- Specification of `buildFixedVec`. -/
theorem buildFixedVec_spec {n : ℕ} (A_set B_set : Finset (Fin n)) (hdisj : Disjoint A_set B_set) :
    let res := (buildFixedVec A_set B_set).ret
    (∀ v : Fin n, res[v] = some true ↔ v ∈ A_set) ∧
    (∀ v : Fin n, res[v] = some false ↔ v ∈ B_set) ∧
    (buildFixedVec A_set B_set).time ≤ 3 * n + 2 := by
  let step : Vector (Option Bool) n → Fin n → TimeM ℕ (Vector (Option Bool) n) := fun vec v =>
    if v ∈ A_set then vset vec v (some true)
    else if v ∈ B_set then vset vec v (some false)
    else pure vec
  have hfold : ∀ (L : List (Fin n)) (f : Vector (Option Bool) n),
      let r := (listFoldM L f step).ret
      (∀ v : Fin n, v ∉ L → r[v] = f[v]) ∧
      (∀ v ∈ L, r[v] =
        if v ∈ A_set then some true else if v ∈ B_set then some false else f[v]) := by
    intro L
    induction L with
    | nil => intro f; exact ⟨fun _ _ => rfl, (fun _ h => by cases h)⟩
    | cons u us ih =>
      intro f
      have hcons : (listFoldM (u :: us) f step).ret = (listFoldM us (step f u).ret step).ret := by
        simp
      have hst : (step f u).ret =
          if u ∈ A_set then f.set u (some true)
          else if u ∈ B_set then f.set u (some false)
          else f := by
        dsimp only [step]
        split_ifs <;> rfl
      dsimp only
      rw [hcons, hst]
      obtain ⟨i1, i2⟩ := ih _
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have hne : v ≠ u := fun h => hv (h ▸ List.mem_cons_self)
        have hnot : v ∉ us := fun h => hv (List.mem_cons_of_mem u h)
        rw [i1 v hnot]
        split_ifs
        · exact vec_get_set_ne f hne _
        · exact vec_get_set_ne f hne _
        · rfl
      · by_cases hv_us : v ∈ us
        · rw [i2 v hv_us]
          by_cases hvu : v = u
          · subst hvu
            split_ifs with hA hB
            · rfl
            · rfl
            · rfl
          · split_ifs <;> first | rfl | exact vec_get_set_ne f hvu _
        · rcases List.mem_cons.mp hv with rfl | h
          · rw [i1 v hv_us]
            split_ifs
            · exact vec_get_set_eq f v _
            · exact vec_get_set_eq f v _
            · rfl
          · exact absurd h hv_us
  obtain ⟨_, h2⟩ := hfold (List.finRange n) (vinit n (none : Option Bool)).ret
  have hret : (buildFixedVec A_set B_set).ret =
      (listFoldM (List.finRange n) (vinit n (none : Option Bool)).ret step).ret := by
    simp [buildFixedVec, step]
  have ht : (buildFixedVec A_set B_set).time ≤ 3 * n + 2 := by
    unfold buildFixedVec
    rw [TimeM.time_bind]
    have t0 : (vinit n (none : Option Bool)).time = n + 1 := rfl
    have t1 := listFoldM_time_le (List.finRange n) (vinit n (none : Option Bool)).ret step 1
      (fun vec v _ => by dsimp only [step]; split_ifs <;> simp)
    simp only [List.length_finRange] at t1
    change (vinit n (none : Option Bool)).time +
      (listFoldM (List.finRange n) (vinit n (none : Option Bool)).ret step).time ≤ _
    omega
  dsimp only
  rw [hret]
  refine ⟨fun v => ?_, fun v => ?_, ht⟩
  · rw [h2 v (List.mem_finRange v)]
    by_cases hvA : v ∈ A_set
    · simp [hvA]
    · by_cases hvB : v ∈ B_set <;> simp [hvA, hvB]
  · rw [h2 v (List.mem_finRange v)]
    by_cases hvB : v ∈ B_set
    · have hvA : v ∉ A_set := fun hA => Finset.disjoint_left.mp hdisj hA hvB
      simp [hvA, hvB]
    · by_cases hvA : v ∈ A_set <;> simp [hvA, hvB]

/-- **Lemma 4** (`lem4`, Section 4 of `arXiv:2202.13727`): Given a connected even-cycle-free graph
`G = (V, E)` with `m ≥ 1` edges and disjoint subsets `A_set, B_set ⊆ V`, there is an `O(m)`-time
algorithm (`≤ 440 * m` ticks) that decides whether `G` has a maximum cut separating `A_set` and
`B_set` (i.e. a cut of size `|E(G)| - oddCycleCount G` assigning `true` to `A_set` and `false` to
`B_set`) and returns such a cut whenever one exists. -/
theorem lemma_4_even_cycle_free_cut {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hno : ¬ HasEvenCycle G)
    (hm : 1 ≤ G.edgeFinset.card) (A_set B_set : Finset (Fin n)) (hdisj : Disjoint A_set B_set) :
    let alg : TimeM ℕ (Option (Vector Bool n)) := do
      let fixed ← buildFixedVec A_set B_set
      solveEvenCycleFreeCut A.adj fixed
    (alg.ret.isSome = true ↔
      ∃ c : Fin n → Bool,
        cutSizeBool G c = maxCut G ∧
        (∀ v ∈ A_set, c v = true) ∧ (∀ v ∈ B_set, c v = false)) ∧
    (∀ ans : Vector Bool n, alg.ret = some ans →
      cutSizeBool G (fun v => ans[v]) = maxCut G ∧
      (∀ v ∈ A_set, ans[v] = true) ∧ (∀ v ∈ B_set, ans[v] = false)) ∧
    alg.time ≤ 440 * G.edgeFinset.card := by
  have hn : 0 < n := by
    have : Nonempty (Fin n) := hconn.nonempty
    exact Fin.pos (Classical.arbitrary (Fin n))
  obtain ⟨hH, _, _, _, _⟩ := buildTBD_spec A hconn
  have hmc_eq : maxCut G = G.edgeFinset.card - oddCycleCount G :=
    (hH.maxCut_eq_of_not_hasEvenCycle hconn hno).2.2.2.1
  obtain ⟨hfA, hfB, hf_t⟩ := buildFixedVec_spec A_set B_set hdisj
  set fixed := (buildFixedVec A_set B_set).ret
  obtain ⟨hs_iff, hs_some, hs_t⟩ := solveEvenCycleFreeCut_spec hn A hconn hno fixed
  have hfix_iff : ∀ c : Fin n → Bool,
      (∀ v : Fin n, ∀ cv, fixed[v] = some cv → c v = cv) ↔
      (∀ v ∈ A_set, c v = true) ∧ (∀ v ∈ B_set, c v = false) := fun c => by
    constructor
    · intro h
      exact ⟨fun v hv => h v true ((hfA v).mpr hv), fun v hv => h v false ((hfB v).mpr hv)⟩
    · rintro ⟨hA, hB⟩ v cv hcv
      cases cv with
      | true => exact hA v ((hfA v).mp hcv)
      | false => exact hB v ((hfB v).mp hcv)
  have hn_le : n ≤ G.edgeFinset.card + 1 := by
    simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
  have hadj_eq : adjListSize A.adj = 2 * G.edgeFinset.card :=
    A.adjListSize_eq_two_mul_card_edgeFinset
  dsimp only
  simp only [TimeM.ret_bind, TimeM.time_bind]
  refine ⟨?_, fun ans hans => ?_, ?_⟩
  · rw [hs_iff, hmc_eq]
    constructor
    · rintro ⟨c, hcut, hfix⟩; exact ⟨c, hcut, (hfix_iff c).mp hfix⟩
    · rintro ⟨c, hcut, hA, hB⟩; exact ⟨c, hcut, (hfix_iff c).mpr ⟨hA, hB⟩⟩
  · obtain ⟨hcut, hfix⟩ := hs_some ans hans
    exact ⟨hmc_eq.symm ▸ hcut, (hfix_iff (fun v => ans[v])).mp hfix⟩
  · change (buildFixedVec A_set B_set).time + (solveEvenCycleFreeCut A.adj fixed).time ≤ _
    omega

end Papers.arxiv_2202_13727
