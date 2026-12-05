module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15912.Representation
public import Papers.arxiv_2205_15912.Subroutines

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 & Appendix B: Deterministic `O(wn + n log n)` Algorithm (`GET-EDGES-DET`)

This module formalizes Section 6 (L521–L556) and Appendix B (`GET-EDGES-DET`, L683–L734) of
*Efficient Algorithms for Sorting in Trees* (`arXiv:2205.15912`), entirely under standard Lean
axioms:

- **`chainDecompLoop` / `getEdgesDetProg` (`GET-EDGES-DET`, Appendix B L685–L734)**:
  decomposes a finite tree poset `T` of size `n` and width `w` into `w` disjoint maximal chains
  via repeated minimal-element extraction and `CslibFrontier` merge sort, then recovers all
  `|T| - 1` tree edges via consecutive chain pairs and parent queries for chain heads.
- **Lemma (Section 6, L545–L555)** (`getEdgesDetProg_spec`): exact duplicate-free output of
  `treeEdges T` in worst-case time and query complexity at most
  `(4 * posetWidth T + 1) * T.card + T.card * Nat.clog 2 T.card` (`O(wn + n log n)`).
- **Theorem 2 (Section 6, L523–L525)** (`theorem_deterministic_tree_sorting`): deterministic
  end-to-end sorting algorithm combining `GET-EDGES-DET` with `CONSTRUCT-REPRESENTATION` and
  `COMPARISON-QUERY`, producing a valid `O(1)`-query `CompDataStructure α` in `O(wn + n log n)`
  worst-case query and time complexity.
-/

public section

namespace Papers.arxiv_2205_15912

open Cslib

/-! ## 1. Chain Decomposition and Consecutive-Pair Helpers -/

section ChainDecomp

/-- Phase 1 loop of `GET-EDGES-DET` (Appendix B, L696–L713): repeatedly find a minimal element `x`
of `H`, extract and sort its ancestor chain `c = {h ∈ H | h = x ∨ h ≻ x}`, and remove `c` from
`H`. -/
def chainDecompLoop {α : Type} [DecidableEq α] :
    ℕ → List α → FreeM (TimedCompQuery α) (List (List α))
  | 0, _ => pure []
  | fuel + 1, hList =>
    match hList with
    | [] => pure []
    | _ :: _ => do
      let ox ← getMinimalProg hList
      match ox with
      | none => pure []
      | some x => do
        let (chain, hNext) ← partitionAncestorsProg x hList
        let chainSorted ← sortChainDescProg chain
        let rest ← chainDecompLoop fuel hNext
        pure (chainSorted :: rest)

/-- Extract consecutive pairs `[(d₁, d₂), (d₂, d₃), ...]` from a chain (L729–L731), charging 1
step per pair. -/
def chainConsecEdgesProg {α : Type} : List α → FreeM (TimedCompQuery α) (List (α × α))
  | [] => pure []
  | [_] => pure []
  | a :: b :: rest => do
    let _ ← TimedCompQuery.step
    let tail ← chainConsecEdgesProg (b :: rest)
    pure ((a, b) :: tail)

/-- Phase 2 loop of `GET-EDGES-DET` (Appendix B, L716–L732): for each chain `c = d₁ :: rest`,
find the parent of `d₁` in `T` (if any) and emit `(parent, d₁)` together with all consecutive
edges along `c`. -/
def edgesFromChainsProg {α : Type} (xs : List α) :
    List (List α) → FreeM (TimedCompQuery α) (List (α × α))
  | [] => pure []
  | c :: cs =>
    match c with
    | [] => edgesFromChainsProg xs cs
    | d₁ :: rest => do
      let op ← findParentProg d₁ xs
      let consec ← chainConsecEdgesProg (d₁ :: rest)
      let tail ← edgesFromChainsProg xs cs
      let headEdge := Option.elim op [] fun p ↦ [(p, d₁)]
      pure (headEdge ++ consec ++ tail)

/-- **Algorithm `GET-EDGES-DET` (Section 6 & Appendix B, L685–L734)**: deterministic tree-sorting
edge finder running in worst-case `O(wn + n log n)` query and time complexity. -/
def getEdgesDetProg {α : Type} [DecidableEq α] (xs : List α) :
    FreeM (TimedCompQuery α) (List (α × α)) := do
  let chains ← chainDecompLoop xs.length xs
  edgesFromChainsProg xs chains

private theorem timedTimeCost_chainConsecEdgesProg {α : Type} (O : α → α → CompResult)
    (c : List α) :
    timedTimeCost O (chainConsecEdgesProg c) ≤ c.length := by
  induction c with
  | nil => simp [chainConsecEdgesProg]
  | cons a rest ih =>
    cases rest with
    | nil => simp [chainConsecEdgesProg]
    | cons b bs =>
      simp only [chainConsecEdgesProg, timedTimeCost_bind, timedTimeCost_step, timedTimeCost_pure,
        add_zero, List.length_cons] at ih ⊢
      omega

private theorem eval_chainConsecEdgesProg_spec {α : Type} (O : α → α → CompResult) :
    ∀ (c : List α),
      let es := (chainConsecEdgesProg c).eval (TimedCompQuery.oracleOf O)
      (∀ e, e ∈ es ↔ ∃ (i : ℕ) (h : i + 1 < c.length), e = (c[i], c[i + 1])) ∧
      es.map Prod.snd = c.tail := by
  intro c
  induction c with
  | nil =>
    simp [chainConsecEdgesProg]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [chainConsecEdgesProg]
    | cons b bs =>
      simp only [chainConsecEdgesProg, FreeM.eval_bind, FreeM.eval_pure]
      obtain ⟨ihMem, ihSnd⟩ := ih
      constructor
      · intro e
        simp only [List.mem_cons, ihMem]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => exact Or.inl rfl
          | succ k =>
            exact Or.inr ⟨k, by simp only [List.length_cons] at hi ⊢; omega, rfl⟩
      · simp only [List.map_cons, List.tail_cons]
        exact congrArg (b :: ·) ihSnd

private theorem chainDecompLoop_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {T : Finset α} :
    ∀ (fuel : ℕ) (hList : List α),
      hList.Nodup →
      IsDownwardClosedIn T hList.toFinset →
      (minimalElements T ∩ hList.toFinset).card ≤ fuel →
      let cs := (chainDecompLoop fuel hList).eval (TimedCompQuery.oracleOf compOracleFn)
      cs.length = (minimalElements T ∩ hList.toFinset).card ∧
      (∀ c ∈ cs, c.Nodup ∧ c ≠ [] ∧ c.Pairwise (fun a b ↦ b < a) ∧
        IsConvexIn T c.toFinset ∧ c.toFinset ⊆ hList.toFinset) ∧
      cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.toFinset c₂.toFinset) ∧
      (∀ v, v ∈ hList ↔ ∃ c ∈ cs, v ∈ c) ∧
      (cs.map List.length).sum = hList.length ∧
      timedTimeCost compOracleFn (chainDecompLoop fuel hList) ≤
        2 * (minimalElements T ∩ hList.toFinset).card * hList.length +
          hList.length * Nat.clog 2 hList.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro hList _ hDC hcard
    have hempty : minimalElements T ∩ hList.toFinset = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hnil : hList = [] := by
      by_contra hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil hList hne
      obtain ⟨m, hmMin, hmy⟩ := exists_minimal_le (hDC.1 (List.mem_toFinset.mpr hy))
      have hmInH : m ∈ hList.toFinset := hDC.2 y (List.mem_toFinset.mpr hy) m hmMin.1 hmy
      have hmInInter : m ∈ minimalElements T ∩ hList.toFinset :=
        Finset.mem_inter.mpr ⟨mem_minimalElements_iff.mpr hmMin, hmInH⟩
      rw [hempty] at hmInInter
      exact Finset.notMem_empty m hmInInter
    subst hnil
    simp [chainDecompLoop]
  | succ fuel ih =>
    intro hList hnd hDC hcard
    cases hList with
    | nil =>
      have hempty : minimalElements T ∩ (∅ : Finset α) = ∅ := Finset.inter_empty _
      simp [chainDecompLoop]
    | cons h hs =>
      set sl := h :: hs
      have hsl_ne : sl ≠ [] := List.cons_ne_nil h hs
      obtain ⟨x, hxEq, hxMem, hxMinH⟩ := eval_getMinimalProg_spec hsl_ne
      have hxT : x ∈ T := hDC.1 (List.mem_toFinset.mpr hxMem)
      have hxMinT : IsMinimalIn T x := by
        refine ⟨hxT, fun y hyT hyx ↦ ?_⟩
        exact hxMinH.2 y (hDC.2 x (List.mem_toFinset.mpr hxMem) y hyT hyx.le) hyx
      have hxInInter : x ∈ minimalElements T ∩ sl.toFinset :=
        Finset.mem_inter.mpr ⟨mem_minimalElements_iff.mpr hxMinT, List.mem_toFinset.mpr hxMem⟩
      set part := (partitionAncestorsProg x sl).eval (TimedCompQuery.oracleOf compOracleFn)
      set cRaw := part.1
      set hNext := part.2
      have hndPair := nodup_eval_partitionAncestorsProg x hnd
      have hndRaw : cRaw.Nodup := hndPair.1
      have hndNext : hNext.Nodup := hndPair.2
      have hlenAdd : cRaw.length + hNext.length = sl.length :=
        length_eval_partitionAncestorsProg_add x sl
      have hcRaw_chain : ∀ a ∈ cRaw, ∀ b ∈ cRaw, a ≤ b ∨ b ≤ a := by
        intro a ha b hb
        exact hT.le_ancestors_comparable
          ((mem_eval_partitionAncestorsProg_fst x a sl).mp ha).2
          ((mem_eval_partitionAncestorsProg_fst x b sl).mp hb).2
      set cSorted := (sortChainDescProg cRaw).eval (TimedCompQuery.oracleOf compOracleFn)
      have hperm : cSorted.Perm cRaw := eval_sortChainDescProg_perm compOracleFn cRaw
      have hndSorted : cSorted.Nodup := hperm.nodup_iff.mpr hndRaw
      have hpwSorted : cSorted.Pairwise (fun a b ↦ b < a) :=
        eval_sortChainDescProg_strictPairwise hndRaw hcRaw_chain
      have hcMem : ∀ v, v ∈ cSorted ↔ v ∈ sl ∧ x ≤ v := fun v ↦ by
        rw [hperm.mem_iff, mem_eval_partitionAncestorsProg_fst]
      have hcNe : cSorted ≠ [] := by
        intro hnil
        have hxIn : x ∈ cSorted := (hcMem x).mpr ⟨hxMem, le_rfl⟩
        simp [hnil] at hxIn
      have hcSubH : cSorted.toFinset ⊆ sl.toFinset := fun v hv ↦
        List.mem_toFinset.mpr ((hcMem v).mp (List.mem_toFinset.mp hv)).1
      have hcConvex : IsConvexIn T cSorted.toFinset := by
        refine ⟨Finset.Subset.trans hcSubH hDC.1, fun a ha b hb z hzT haz hzb ↦ ?_⟩
        rw [List.mem_toFinset, hcMem] at ha hb ⊢
        have hzInH : z ∈ sl :=
          List.mem_toFinset.mp (hDC.2 b (List.mem_toFinset.mpr hb.1) z hzT hzb)
        exact ⟨hzInH, le_trans ha.2 haz⟩
      have hNextDC : IsDownwardClosedIn T hNext.toFinset := by
        refine ⟨fun v hv ↦ hDC.1 (List.mem_toFinset.mpr
            ((mem_eval_partitionAncestorsProg_snd x v sl).mp (List.mem_toFinset.mp hv)).1),
          fun a ha z hzT hza ↦ ?_⟩
        rw [List.mem_toFinset, mem_eval_partitionAncestorsProg_snd] at ha ⊢
        have hzInH : z ∈ sl :=
          List.mem_toFinset.mp (hDC.2 a (List.mem_toFinset.mpr ha.1) z hzT hza)
        exact ⟨hzInH, fun hxz ↦ ha.2 (le_trans hxz hza)⟩
      have hNextInter : minimalElements T ∩ hNext.toFinset =
          (minimalElements T ∩ sl.toFinset).erase x := by
        ext m
        simp only [Finset.mem_inter, Finset.mem_erase, List.mem_toFinset,
          mem_minimalElements_iff]
        have hmNext : m ∈ hNext ↔ m ∈ sl ∧ ¬ x ≤ m :=
          mem_eval_partitionAncestorsProg_snd x m sl
        rw [hmNext]
        constructor
        · rintro ⟨hmMin, hmSl, hnot⟩
          exact ⟨fun hEq ↦ hnot (hEq ▸ le_rfl), hmMin, hmSl⟩
        · rintro ⟨hmx, hmMin, hmSl⟩
          refine ⟨hmMin, hmSl, fun hxm ↦ ?_⟩
          rcases eq_or_lt_of_le hxm with hEq | hlt
          · exact hmx hEq.symm
          · exact hmMin.2 x hxT hlt
      have hInterCard : (minimalElements T ∩ hNext.toFinset).card =
          (minimalElements T ∩ sl.toFinset).card - 1 := by
        rw [hNextInter, Finset.card_erase_of_mem hxInInter]
      have hInterPos : 1 ≤ (minimalElements T ∩ sl.toFinset).card :=
        Finset.card_pos.mpr ⟨x, hxInInter⟩
      obtain ⟨ihLen, ihMem, ihPw, ihCov, ihSum, ihCost⟩ :=
        ih hNext hndNext hNextDC (by omega)
      have heval : (chainDecompLoop (fuel + 1) sl).eval (TimedCompQuery.oracleOf compOracleFn) =
          cSorted :: (chainDecompLoop fuel hNext).eval (TimedCompQuery.oracleOf compOracleFn) := by
        dsimp only [sl, chainDecompLoop]
        rw [FreeM.eval_bind, hxEq]
        simp only [FreeM.eval_bind, FreeM.eval_pure]
        rfl
      have hcost : timedTimeCost compOracleFn (chainDecompLoop (fuel + 1) sl) =
          timedTimeCost compOracleFn (getMinimalProg sl) +
          timedTimeCost compOracleFn (partitionAncestorsProg x sl) +
          timedTimeCost compOracleFn (sortChainDescProg cRaw) +
          timedTimeCost compOracleFn (chainDecompLoop fuel hNext) := by
        dsimp only [sl, chainDecompLoop, cRaw, hNext, part]
        rw [timedTimeCost_bind, hxEq]
        simp only [timedTimeCost_bind, timedTimeCost_pure, add_zero]
        omega
      rw [heval]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, ihLen, hInterCard]
        omega
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hndSorted, hcNe, hpwSorted, hcConvex, hcSubH⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := ihMem c hc'
          have hsub : hNext.toFinset ⊆ sl.toFinset := fun v hv ↦
            List.mem_toFinset.mpr
              ((mem_eval_partitionAncestorsProg_snd x v sl).mp (List.mem_toFinset.mp hv)).1
          exact ⟨h1, h2, h3, h4, Finset.Subset.trans h5 hsub⟩
      · rw [List.pairwise_cons]
        refine ⟨fun c₂ hc₂ ↦ ?_, ihPw⟩
        have hc₂Sub : c₂.toFinset ⊆ hNext.toFinset := (ihMem c₂ hc₂).2.2.2.2
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (hcMem v).mp (List.mem_toFinset.mp hv1)
        have h2 := (mem_eval_partitionAncestorsProg_snd x v sl).mp
          (List.mem_toFinset.mp (hc₂Sub hv2))
        exact h2.2 h1.2
      · intro v
        simp only [List.mem_cons, exists_eq_or_imp, hcMem, ← ihCov]
        have hvNext : v ∈ hNext ↔ v ∈ sl ∧ ¬ x ≤ v :=
          mem_eval_partitionAncestorsProg_snd x v sl
        rw [hvNext]
        by_cases hxv : x ≤ v <;> tauto
      · simp only [List.map_cons, List.sum_cons, ihSum, hperm.length_eq, hlenAdd]
      · rw [hcost]
        have hc1 := timedTimeCost_getMinimalProg_le compOracleFn sl
        have hc2 := timedTimeCost_partitionAncestorsProg compOracleFn x sl
        have hc3 : timedTimeCost compOracleFn (sortChainDescProg cRaw) ≤
            cRaw.length * Nat.clog 2 sl.length :=
          (timedTimeCost_sortChainDescProg_le compOracleFn cRaw).trans
            (Nat.mul_le_mul_left cRaw.length (Nat.clog_mono_right 2 (by omega)))
        have hc4 : hNext.length * Nat.clog 2 hNext.length ≤
            hNext.length * Nat.clog 2 sl.length :=
          Nat.mul_le_mul_left hNext.length (Nat.clog_mono_right 2 (by omega))
        have hlin1 : 2 * (minimalElements T ∩ hNext.toFinset).card * hNext.length ≤
            2 * ((minimalElements T ∩ sl.toFinset).card - 1) * sl.length := by
          rw [hInterCard]
          exact Nat.mul_le_mul_left _ (by omega)
        have hlin2 : 2 * ((minimalElements T ∩ sl.toFinset).card - 1) * sl.length +
              2 * sl.length = 2 * (minimalElements T ∩ sl.toFinset).card * sl.length := by
          have hsub : ((minimalElements T ∩ sl.toFinset).card - 1) + 1 =
              (minimalElements T ∩ sl.toFinset).card := by omega
          calc 2 * ((minimalElements T ∩ sl.toFinset).card - 1) * sl.length + 2 * sl.length
              = 2 * (((minimalElements T ∩ sl.toFinset).card - 1) + 1) * sl.length := by ring
            _ = 2 * (minimalElements T ∩ sl.toFinset).card * sl.length := by rw [hsub]
        have hlog_add : cRaw.length * Nat.clog 2 sl.length + hNext.length * Nat.clog 2 sl.length =
            sl.length * Nat.clog 2 sl.length := by
          rw [← Nat.add_mul, hlenAdd]
        omega

private theorem edgesFromChainsProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {T : Finset α} {xs : List α} (hxs : xs.toFinset = T) :
    ∀ (cs : List (List α)),
      (∀ c ∈ cs, c.Nodup ∧ c ≠ [] ∧ c.Pairwise (fun a b ↦ b < a) ∧
        IsConvexIn T c.toFinset ∧ c.toFinset ⊆ T) →
      cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.toFinset c₂.toFinset) →
      let es := (edgesFromChainsProg xs cs).eval (TimedCompQuery.oracleOf compOracleFn)
      es.Nodup ∧
      (∀ e : α × α, e ∈ es ↔
        IsChildIn T e.1 e.2 ∧ ∃ c ∈ cs, e.2 ∈ c) ∧
      timedTimeCost compOracleFn (edgesFromChainsProg xs cs) ≤
        2 * cs.length * xs.length + (cs.map List.length).sum := by
  intro cs
  induction cs with
  | nil =>
    intro _ _
    simp [edgesFromChainsProg]
  | cons c cs ih =>
    intro hMem hPw
    obtain ⟨hndc, hcne, hpwc, hconvc, hcsubT⟩ := hMem c (List.mem_cons_self ..)
    obtain ⟨d₁, rest, rfl⟩ : ∃ d₁ rest, c = d₁ :: rest := List.exists_cons_of_ne_nil hcne
    have hMem' := fun c' hc' ↦ hMem c' (List.mem_cons_of_mem _ hc')
    have hPw' := (List.pairwise_cons.mp hPw).2
    have hDisj := (List.pairwise_cons.mp hPw).1
    obtain ⟨ihNd, ihMem, ihCost⟩ := ih hMem' hPw'
    have hd₁T : d₁ ∈ T := hcsubT (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hxsSub : xs.toFinset ⊆ T := hxs.le
    have hxsAnc : ancestors T d₁ ⊆ xs.toFinset := by
      rw [hxs]; intro y hy; exact (mem_ancestors.mp hy).1
    set op := (findParentProg d₁ xs).eval (TimedCompQuery.oracleOf compOracleFn)
    have hpar : match op with | none => IsMaximalIn T d₁ | some p => IsChildIn T p d₁ :=
      eval_findParentProg_spec hd₁T hxsSub hxsAnc
    set consec := (chainConsecEdgesProg (d₁ :: rest)).eval (TimedCompQuery.oracleOf compOracleFn)
    set tail := (edgesFromChainsProg xs cs).eval (TimedCompQuery.oracleOf compOracleFn)
    obtain ⟨hconsecMem, hconsecSnd⟩ := eval_chainConsecEdgesProg_spec compOracleFn (d₁ :: rest)
    -- Every consecutive pair `(d_i, d_{i+1})` in `d₁ :: rest` is an exact child edge in `T`:
    have hconsec_child : ∀ e ∈ consec, IsChildIn T e.1 e.2 ∧ e.2 ∈ rest := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := (hconsecMem e).mp he
      have haT : (d₁ :: rest)[i] ∈ T :=
        hcsubT (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
      have hbT : (d₁ :: rest)[i + 1] ∈ T :=
        hcsubT (List.mem_toFinset.mpr (List.getElem_mem hi))
      have hlt : (d₁ :: rest)[i + 1] < (d₁ :: rest)[i] :=
        (List.pairwise_iff_getElem.mp hpwc) i (i + 1) (by omega) hi (by omega)
      have hbRest : (d₁ :: rest)[i + 1] ∈ rest := by
        simp only [List.getElem_cons_succ]
        exact List.getElem_mem (by simp only [List.length_cons] at hi; omega)
      refine ⟨⟨haT, hbT, hlt, fun z hzT ⟨hbz, hza⟩ ↦ ?_⟩, hbRest⟩
      have hzInC : z ∈ (d₁ :: rest).toFinset :=
        hconvc.2 _ (List.mem_toFinset.mpr (List.getElem_mem hi))
          _ (List.mem_toFinset.mpr (List.getElem_mem (by omega))) z hzT hbz.le hza.le
      obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hzInC)
      rw [← hkEq] at hbz hza
      have hki : i < k := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact lt_irrefl _ hza
        · exact lt_asymm hza ((List.pairwise_iff_getElem.mp hpwc) k i hk (by omega) hlt')
      have hki1 : k < i + 1 := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact lt_irrefl _ hbz
        · exact lt_asymm hbz ((List.pairwise_iff_getElem.mp hpwc) (i + 1) k hi hk hlt')
      omega
    -- Conversely, for any `v ∈ rest`, `(parent v, v)` is in `consec`:
    have hconsec_complete : ∀ u v, IsChildIn T u v → v ∈ rest → (u, v) ∈ consec := by
      intro u v huv hvRest
      obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hvRest
      have hj1 : j + 1 < (d₁ :: rest).length := by simp only [List.length_cons]; omega
      have hpair_in : ((d₁ :: rest)[j], (d₁ :: rest)[j + 1]) ∈ consec :=
        (hconsecMem _).mpr ⟨j, hj1, rfl⟩
      have hch_pair : IsChildIn T (d₁ :: rest)[j] (d₁ :: rest)[j + 1] :=
        (hconsec_child _ hpair_in).1
      have hv_eq : (d₁ :: rest)[j + 1] = v := by simpa using hjEq
      rw [hv_eq] at hch_pair
      have hnm : ¬ IsMaximalIn T v := fun hm ↦ hm.2 u huv.1 huv.2.2.1
      obtain ⟨p, _, hpUniq⟩ := hT.existsUnique_parent huv.2.1 hnm
      have hu_eq : u = (d₁ :: rest)[j] := (hpUniq u huv).trans (hpUniq _ hch_pair).symm
      rw [hu_eq, ← hv_eq]
      exact hpair_in
    -- `consec` is duplicate-free because `consec.map Prod.snd = rest` and `rest.Nodup`:
    have hndRest : rest.Nodup := (List.nodup_cons.mp hndc).2
    have hndConsec : consec.Nodup := by
      have hmapNd : (consec.map Prod.snd).Nodup := by
        dsimp only [consec]
        rw [hconsecSnd]
        exact hndRest
      exact List.Nodup.of_map Prod.snd hmapNd
    -- `consec` and `tail` are disjoint because their `.2` coordinates lie in disjoint chains:
    have hdisj_consec_tail : ∀ e, e ∈ consec → e ∉ tail := by
      intro e he1 he2
      have heRest : e.2 ∈ rest := (hconsec_child e he1).2
      obtain ⟨_, c₂, hc₂, he2In⟩ := (ihMem e).mp he2
      exact Finset.disjoint_left.mp (hDisj c₂ hc₂)
        (List.mem_toFinset.mpr (List.mem_cons_of_mem d₁ heRest))
        (List.mem_toFinset.mpr he2In)
    have hd₁_not_rest : d₁ ∉ rest := (List.nodup_cons.mp hndc).1
    have hd₁_not_tail : ∀ p, (p, d₁) ∉ tail := by
      intro p hm
      obtain ⟨_, c₂, hc₂, hd₁In⟩ := (ihMem (p, d₁)).mp hm
      exact Finset.disjoint_left.mp (hDisj c₂ hc₂)
        (List.mem_toFinset.mpr (List.mem_cons_self ..)) (List.mem_toFinset.mpr hd₁In)
    have hd₁_not_consec : ∀ p, (p, d₁) ∉ consec := fun p hm ↦
      hd₁_not_rest (hconsec_child (p, d₁) hm).2
    have heval : (edgesFromChainsProg xs ((d₁ :: rest) :: cs)).eval
          (TimedCompQuery.oracleOf compOracleFn) =
        (Option.elim op [] fun p ↦ [(p, d₁)]) ++ consec ++ tail := by
      simp only [edgesFromChainsProg, FreeM.eval_bind, FreeM.eval_pure]
      rfl
    have hcost : timedTimeCost compOracleFn (edgesFromChainsProg xs ((d₁ :: rest) :: cs)) =
        timedTimeCost compOracleFn (findParentProg d₁ xs) +
        timedTimeCost compOracleFn (chainConsecEdgesProg (d₁ :: rest)) +
        timedTimeCost compOracleFn (edgesFromChainsProg xs cs) := by
      simp only [edgesFromChainsProg, timedTimeCost_bind, timedTimeCost_pure, add_zero]
      omega
    rw [heval]
    refine ⟨?_, ?_, ?_⟩
    · cases hop : op with
      | none =>
        simp only [Option.elim_none, List.nil_append]
        exact List.nodup_append.mpr ⟨hndConsec, ihNd, fun a ha b hb hab ↦
          hdisj_consec_tail a ha (hab ▸ hb)⟩
      | some p =>
        simp only [Option.elim_some, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_append, not_or]
        refine ⟨⟨hd₁_not_consec p, hd₁_not_tail p⟩,
          List.nodup_append.mpr ⟨hndConsec, ihNd, fun a ha b hb hab ↦
            hdisj_consec_tail a ha (hab ▸ hb)⟩⟩
    · intro e
      cases hop : op with
      | none =>
        rw [hop] at hpar
        have hd₁Max : IsMaximalIn T d₁ := hpar
        rw [Option.elim_none, List.nil_append, List.mem_append, ihMem]
        constructor
        · rintro (heC | ⟨hch, c₂, hc₂, he2⟩)
          · obtain ⟨hch, heR⟩ := hconsec_child e heC
            exact ⟨hch, d₁ :: rest, List.mem_cons_self .., List.mem_cons_of_mem d₁ heR⟩
          · exact ⟨hch, c₂, List.mem_cons_of_mem _ hc₂, he2⟩
        · rintro ⟨hch, c₂, hc₂, he2⟩
          rcases List.mem_cons.mp hc₂ with rfl | hc₂'
          · rcases List.mem_cons.mp he2 with hEq | heR
            · exact absurd (hEq ▸ hch.2.2.1) (hd₁Max.2 e.1 hch.1)
            · exact Or.inl (hconsec_complete e.1 e.2 hch heR)
          · exact Or.inr ⟨hch, c₂, hc₂', he2⟩
      | some p =>
        rw [hop] at hpar
        have hpd₁ : IsChildIn T p d₁ := hpar
        rw [Option.elim_some, List.singleton_append, List.cons_append, List.mem_cons,
          List.mem_append, ihMem]
        constructor
        · rintro (rfl | heC | ⟨hch, c₂, hc₂, he2⟩)
          · exact ⟨hpd₁, d₁ :: rest, List.mem_cons_self .., List.mem_cons_self ..⟩
          · obtain ⟨hch, heR⟩ := hconsec_child e heC
            exact ⟨hch, d₁ :: rest, List.mem_cons_self .., List.mem_cons_of_mem d₁ heR⟩
          · exact ⟨hch, c₂, List.mem_cons_of_mem _ hc₂, he2⟩
        · rintro ⟨hch, c₂, hc₂, he2⟩
          rcases List.mem_cons.mp hc₂ with rfl | hc₂'
          · rcases List.mem_cons.mp he2 with hEq | heR
            · have hnm : ¬ IsMaximalIn T d₁ := fun hm ↦ hm.2 p hpd₁.1 hpd₁.2.2.1
              obtain ⟨p', _, hpUniq⟩ := hT.existsUnique_parent hd₁T hnm
              have he1 : e.1 = p := (hpUniq e.1 (hEq ▸ hch)).trans (hpUniq p hpd₁).symm
              exact Or.inl (Prod.ext he1 hEq)
            · exact Or.inr (Or.inl (hconsec_complete e.1 e.2 hch heR))
          · exact Or.inr (Or.inr ⟨hch, c₂, hc₂', he2⟩)
    · rw [hcost]
      have hc1 := timedTimeCost_findParentProg_le compOracleFn d₁ xs
      have hc2 := timedTimeCost_chainConsecEdgesProg compOracleFn (d₁ :: rest)
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hc2 ⊢
      have hmul : 2 * (cs.length + 1) * xs.length = 2 * cs.length * xs.length + 2 * xs.length := by
        ring
      omega

end ChainDecomp

/-! ## 2. Lemma (Section 6, L545–L555) and Theorem 2 (Section 6, L523–L525) -/

section MainDeterministicResults

/-- **Lemma (Section 6, L545–L555)**: `GET-EDGES-DET(T)` deterministically outputs a duplicate-free
list of all `|T| - 1` edges of `T` (`E.toFinset = treeEdges T`), in worst-case query and time
complexity at most `(4 * posetWidth T + 1) * T.card + T.card * Nat.clog 2 T.card`
(`O(wn + n log n)`). -/
theorem getEdgesDetProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {T : Finset α}
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = T) :
    let E := (getEdgesDetProg xs).eval (TimedCompQuery.oracleOf compOracleFn)
    E.Nodup ∧
    E.toFinset = treeEdges T ∧
    timedQueryCount compOracleFn (getEdgesDetProg xs) ≤
      (4 * posetWidth T + 1) * T.card + T.card * Nat.clog 2 T.card ∧
    timedTimeCost compOracleFn (getEdgesDetProg xs) ≤
      (4 * posetWidth T + 1) * T.card + T.card * Nat.clog 2 T.card := by
  have hlen : xs.length = T.card := by rw [← hxs, List.toFinset_card_of_nodup hnd]
  have hDC : IsDownwardClosedIn T xs.toFinset := by
    rw [hxs]; exact ⟨Finset.Subset.rfl, fun _ _ _ hz _ ↦ hz⟩
  have hInter : minimalElements T ∩ xs.toFinset = minimalElements T := by
    rw [hxs, Finset.inter_eq_left]
    intro m hm; exact (mem_minimalElements_iff.mp hm).1
  have hWidth : (minimalElements T ∩ xs.toFinset).card = posetWidth T := by
    rw [hInter, hT.posetWidth_eq_card_minimalElements T]
  have hFuel : (minimalElements T ∩ xs.toFinset).card ≤ xs.length := by
    rw [hInter, hlen]
    exact Finset.card_le_card fun m hm ↦ (mem_minimalElements_iff.mp hm).1
  obtain ⟨hLenCs, hMemCs, hPwCs, hCovCs, hSumCs, hCost1⟩ :=
    chainDecompLoop_spec hT xs.length xs hnd hDC hFuel
  set cs := (chainDecompLoop xs.length xs).eval (TimedCompQuery.oracleOf compOracleFn)
  obtain ⟨hNdE, hMemE, hCost2⟩ :=
    edgesFromChainsProg_spec hT hxs cs
      (fun c hc ↦ by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hMemCs c hc
        exact ⟨h1, h2, h3, h4, hxs ▸ h5⟩)
      hPwCs
  have hTotalCost : timedTimeCost compOracleFn (getEdgesDetProg xs) ≤
      (4 * posetWidth T + 1) * T.card + T.card * Nat.clog 2 T.card := by
    simp only [getEdgesDetProg, timedTimeCost_bind]
    have hCost1' : timedTimeCost compOracleFn (chainDecompLoop xs.length xs) ≤
        2 * posetWidth T * T.card + T.card * Nat.clog 2 T.card :=
      hCost1.trans (by rw [hWidth, hlen])
    rw [hLenCs, hWidth, hlen, hSumCs, hlen] at hCost2
    dsimp only [cs] at hCost2
    have hlin : 2 * posetWidth T * T.card + (2 * posetWidth T * T.card + T.card) =
        (4 * posetWidth T + 1) * T.card := by ring
    omega
  refine ⟨?_, ?_, (timedQueryCount_le_timedTimeCost compOracleFn _).trans hTotalCost, hTotalCost⟩
  · simpa [getEdgesDetProg, FreeM.eval_bind] using hNdE
  · ext e
    simp only [getEdgesDetProg, FreeM.eval_bind, List.mem_toFinset, mem_treeEdges_iff]
    dsimp only [cs] at hMemE
    rw [hMemE]
    constructor
    · exact And.left
    · intro hch
      have he2In : e.2 ∈ xs := List.mem_toFinset.mp (hxs.symm ▸ hch.2.1)
      exact ⟨hch, (hCovCs e.2).mp he2In⟩

/-- End-to-end deterministic tree-sorting algorithm combining Stage 1 (`GET-EDGES-DET`) with
Stage 2 (`CONSTRUCT-REPRESENTATION` + `COMPARISON-QUERY`, Appendix B). -/
def detSortTreeProg {α : Type} [DecidableEq α] (xs : List α) :
    FreeM (TimedCompQuery α) (CompDataStructure α) := do
  let edges ← getEdgesDetProg xs
  let oroot ← getRootProg xs
  match oroot with
  | none =>
    pure ⟨fun _ _ ↦ .incomp⟩
  | some r => do
    let adjTM := bucketAdj edges
    let _ ← TimedCompQuery.ticks adjTM.time
    let repTM := constructRepresentation xs.toFinset r adjTM.ret
    let _ ← TimedCompQuery.ticks repTM.time
    pure (comparisonQueryRepaired repTM.ret.1 repTM.ret.2)

/-- **Theorem 2 (Section 6, L523–L525)**: There is a deterministic algorithm (`detSortTreeProg`)
which sorts any single-rooted finite tree poset `T` of `n` elements and width `w`—producing a
valid `O(1)`-query comparison data structure `CompDataStructure α`—in worst-case query and time
complexity at most `(4 * w + 7) * n + n * ⌈log₂ n⌉` (`O(wn + n log n)`). -/
theorem theorem_deterministic_tree_sorting {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (hT : IsTreePoset α) {T : Finset α} (hSR : SingleRooted T)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = T) :
    let ds := (detSortTreeProg xs).eval (TimedCompQuery.oracleOf compOracleFn)
    ds.ValidOn T ∧
    timedQueryCount compOracleFn (detSortTreeProg xs) ≤
      (4 * posetWidth T + 7) * T.card + T.card * Nat.clog 2 T.card ∧
    timedTimeCost compOracleFn (detSortTreeProg xs) ≤
      (4 * posetWidth T + 7) * T.card + T.card * Nat.clog 2 T.card := by
  have hlen : xs.length = T.card := by rw [← hxs, List.toFinset_card_of_nodup hnd]
  have hne : xs ≠ [] := by
    intro hnil
    have := hSR.nonempty
    rw [← hxs, hnil] at this
    simp at this
  obtain ⟨hEdNd, hEdSet, _, hEdCost⟩ := getEdgesDetProg_spec hT hnd hxs
  obtain ⟨r, hrEq, _, hrMax⟩ := eval_getRootProg_spec hne
  have hrMaxT : IsMaximalIn T r := hxs ▸ hrMax
  set edges := (getEdgesDetProg xs).eval (TimedCompQuery.oracleOf compOracleFn)
  have hEdLen : edges.length ≤ T.card := by
    rw [← List.toFinset_card_of_nodup hEdNd, hEdSet, hT.card_treeEdges_eq_sub_one hSR]
    omega
  set adjTM := bucketAdj edges
  have hAdjValid : IsChildrenAdj T adjTM.ret :=
    isChildrenAdj_bucketAdj hEdNd fun e ↦ by rw [← List.mem_toFinset, hEdSet]
  have hAdjTime : adjTM.time ≤ 2 * T.card := by
    dsimp only [adjTM]
    rw [bucketAdj_time]
    omega
  set repTM := constructRepresentation T r adjTM.ret
  have hRepSpec := constructRepresentation_spec hT hrMaxT hSR hAdjValid
  have hdsValid : (comparisonQueryRepaired repTM.ret.1 repTM.ret.2).ValidOn T :=
    comparisonQueryRepaired_valid hT hrMaxT hSR hAdjValid
  have hdsEq : (detSortTreeProg xs).eval (TimedCompQuery.oracleOf compOracleFn) =
      comparisonQueryRepaired repTM.ret.1 repTM.ret.2 := by
    simp only [detSortTreeProg, FreeM.eval_bind, hrEq, FreeM.eval_pure, hxs]
    rfl
  have hTime : timedTimeCost compOracleFn (detSortTreeProg xs) ≤
      (4 * posetWidth T + 7) * T.card + T.card * Nat.clog 2 T.card := by
    simp only [detSortTreeProg, timedTimeCost_bind, hrEq, timedTimeCost_ticks,
      timedTimeCost_pure, add_zero, hxs]
    have hrootCost : timedTimeCost compOracleFn (getRootProg xs) ≤ T.card := by
      rw [← hlen]; exact timedTimeCost_getRootProg_le compOracleFn xs
    have hrepTime : repTM.time ≤ 3 * T.card := hRepSpec.1
    change timedTimeCost compOracleFn (getEdgesDetProg xs) +
        (timedTimeCost compOracleFn (getRootProg xs) + (adjTM.time + repTM.time)) ≤ _
    have hlin : (4 * posetWidth T + 1) * T.card + T.card + 2 * T.card + 3 * T.card =
        (4 * posetWidth T + 7) * T.card := by ring
    omega
  refine ⟨hdsEq ▸ hdsValid, (timedQueryCount_le_timedTimeCost compOracleFn _).trans hTime, hTime⟩

end MainDeterministicResults

end Papers.arxiv_2205_15912
