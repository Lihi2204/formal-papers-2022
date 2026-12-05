module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.UnweightedLayers
public import Papers.arxiv_2212_00508.RankOracles
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Subquadratic Unweighted Matroid Intersection Under Rank Oracles

This module formalizes the `O(n √r log n)` rank-query unweighted matroid intersection algorithm
(Chakrabarty–Lee–Sidford–Singla–Wong 2019, cited in Section 2 of `arXiv:2212.00508`, `main.tex:303`)
used to compute the maximum common independent set size `r` before weight-scaling padding.

## Main definitions

* `DfsState`, `dfsStep`, `dfsLoop`, `blockingFlowProg`: rank-oracle DFS blocking-flow phase that
  exhausts all shortest augmenting paths of length `L + 1` in `≤ 2 n (⌊log₂ n⌋ + 1)` rank queries.
* `unweightedMILoop`, `unweightedMatroidIntersectionProg`: full unweighted matroid intersection
  algorithm alternating `unweightedBfsProg` and `blockingFlowProg`.

## Main results

* `blockingFlowProg_spec`: preserves `LayerPot`, eliminates all length-`(L + 1)` augmenting walks
  (forcing next shortest augmenting walk length `≥ L + 3`), strictly grows `|I|` whenever a
  length-`(L + 1)` augmenting walk existed, and uses `≤ 2 n (⌊log₂ n⌋ + 1)` rank queries.
* `unweighted_matroid_intersection_spec`: `unweightedMatroidIntersectionProg` returns a maximum
  common independent set `I` of `(M₁, M₂)` on `V` (`IsMaxCommonIndep M₁ M₂ V I`) using at most
  `16 * vs.length * (Nat.sqrt I.card + 1) * (Nat.log 2 vs.length + 1)` rank queries.
-/

public section

namespace Papers.arxiv_2212_00508

open Cslib Cslib.Algorithms.Lean.Matroid
open scoped symmDiff

section BlockingFlowProgram

variable {α : Type} [DecidableEq α]

/-- Mutable state of a rank-oracle DFS blocking-flow phase at target distance `L`. -/
structure DfsState (α : Type) where
  /-- Current common independent set maintained during the blocking-flow phase. -/
  I : Finset α
  /-- Active (unvisited / unpruned) vertex list at each BFS layer `ℓ`. -/
  A : ℕ → List α
  /-- Active DFS path stack in reverse order (head is the current vertex). -/
  stk : List α

/-- One step of the rank-oracle DFS blocking-flow search on layered exchange graph `H(M₁, M₂, I)`.
The stack `stk` stores the active path in reverse order (top = current vertex at layer
`stk.length - 1`). -/
def dfsStep (L : ℕ) (st : DfsState α) : FreeM (RankPairQuery α) (DfsState α) :=
  match st.stk with
  | [] =>
    match st.A 0 with
    | [] => pure st
    | v₀ :: rest₀ => do
      let A' := Function.update st.A 0 rest₀
      let r₁ ← RankPairQuery.liftLeft (RankQuery.ask (insert v₀ st.I))
      if r₁ == st.I.card + 1 then
        if L == 0 then
          let r₂ ← RankPairQuery.liftRight (RankQuery.ask (insert v₀ st.I))
          if r₂ == st.I.card + 1 then
            pure { I := insert v₀ st.I, A := A', stk := [] }
          else
            pure { st with A := A' }
        else
          pure { st with A := A', stk := [v₀] }
      else
        pure { st with A := A' }
  | u :: rest =>
    let j := rest.length
    if j % 2 == 0 then do
      let w? ← RankPairQuery.liftRight (findExchangeIn st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ)))
      match w? with
      | none => pure { st with stk := rest }
      | some w =>
        let A' := Function.update st.A (j + 1) ((st.A (j + 1)).erase w)
        pure { st with A := A', stk := w :: u :: rest }
    else do
      let w? ← RankPairQuery.liftLeft (findExchangeOut st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ)))
      match w? with
      | none => pure { st with stk := rest }
      | some w =>
        let A' := Function.update st.A (j + 1) ((st.A (j + 1)).erase w)
        if j + 1 == L then do
          let r₂ ← RankPairQuery.liftRight (RankQuery.ask (insert w st.I))
          if r₂ == st.I.card + 1 then
            pure { I := st.I ∆ (w :: u :: rest).toFinset, A := A', stk := [] }
          else
            pure { st with A := A' }
        else
          pure { st with A := A', stk := w :: u :: rest }

/-- Bounded-fuel execution of `dfsStep` until `stk = []` and `A 0 = []`. -/
def dfsLoop (L : ℕ) : ℕ → DfsState α → FreeM (RankPairQuery α) (DfsState α)
  | 0, st => pure st
  | fuel + 1, st =>
    if st.stk.isEmpty && (st.A 0).isEmpty then pure st
    else do
      let st' ← dfsStep L st
      dfsLoop L fuel st'

/-- Full blocking-flow phase on frozen BFS distances `dist` with even target distance `L`. -/
def blockingFlowProg (vs : List α) (dist : α → Option ℕ) (L : ℕ) (I : Finset α) :
    FreeM (RankPairQuery α) (Finset α) := do
  let st₀ : DfsState α :=
    { I := I
      A := fun j ↦ vs.filter (fun x ↦ decide (dist x = some j))
      stk := [] }
  let st ← dfsLoop L (2 * vs.length + 1) st₀
  pure st.I

/-- Outer unweighted matroid intersection loop alternating `unweightedBfsProg` and
`blockingFlowProg`. -/
def unweightedMILoop (vs : List α) : ℕ → Finset α → FreeM (RankPairQuery α) (Finset α)
  | 0, I => pure I
  | fuel + 1, I => do
    let (_, _, dist, d?) ← unweightedBfsProg vs I
    match d? with
    | none => pure I
    | some d => do
      let I' ← blockingFlowProg vs dist d I
      unweightedMILoop vs fuel I'

/-- Full `O(n √r log n)` rank-oracle unweighted matroid intersection algorithm. -/
def unweightedMatroidIntersectionProg (vs : List α) : FreeM (RankPairQuery α) (Finset α) :=
  unweightedMILoop vs (vs.length + 1) ∅

end BlockingFlowProgram

section BlockingFlowProof

variable {α : Type} [DecidableEq α]

private def dfsPot (L : ℕ) (st : DfsState α) : ℕ :=
  2 * (∑ j ∈ Finset.range (L + 1), (st.A j).length) + st.stk.length

omit [DecidableEq α] in
private lemma sum_update_length (A : ℕ → List α) (L k : ℕ) (hk : k ≤ L) (l' : List α) :
    (∑ i ∈ Finset.range (L + 1), (Function.update A k l' i).length) + (A k).length =
      (∑ i ∈ Finset.range (L + 1), (A i).length) + l'.length := by
  have hmem : k ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun i ↦ (A i).length) hmem]
  simp only [Function.update_self]
  have hrest : ∑ i ∈ (Finset.range (L + 1)).erase k, (Function.update A k l' i).length =
      ∑ i ∈ (Finset.range (L + 1)).erase k, (A i).length :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hrest]; omega

private lemma indep_insert_iff_rk_eq {M : Matroid α} {I : Finset α} {x : α} (hxI : x ∉ I) :
    M.Indep ((insert x I : Finset α) : Set α) ↔
      (M.eRk ((insert x I : Finset α) : Set α)).toNat = I.card + 1 := by
  have hfin : ((insert x I : Finset α) : Set α).Finite := (insert x I).finite_toSet
  have hlt : M.eRk ((insert x I : Finset α) : Set α) ≠ ⊤ :=
    (M.isRkFinite_of_finite hfin).eRk_lt_top.ne
  rw [M.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_insert_of_notMem hxI, ← ENat.natCast_inj, ENat.natCast_toNat hlt]

private lemma insert_eq_symmDiff_singleton {I : Finset α} {x : α} (hx : x ∉ I) :
    insert x I = I ∆ [x].toFinset := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_symmDiff, List.mem_toFinset, List.mem_singleton]
  constructor
  · rintro (rfl | hzI)
    · exact Or.inr ⟨rfl, hx⟩
    · exact Or.inl ⟨hzI, fun h ↦ hx (h ▸ hzI)⟩
  · rintro (⟨hzI, -⟩ | ⟨rfl, -⟩)
    · exact Or.inr hzI
    · exact Or.inl rfl

/-- Core blocking-flow DFS invariant on `st`. -/
private structure DfsInv (M₁ M₂ : Matroid α) (V : Finset α) (dist : α → Option ℕ) (L : ℕ)
    (I₀ : Finset α) (st : DfsState α) : Prop where
  hpot : LayerPot M₁ M₂ V dist L st.I
  hcard : st.I = I₀ ∨ I₀.card < st.I.card
  hA_nd : ∀ j ≤ L, (st.A j).Nodup
  hA_sub : ∀ j ≤ L, ∀ x ∈ st.A j, x ∈ V ∧ dist x = some j
  hA_par : ∀ j ≤ L, ∀ x ∈ st.A j, j % 2 = 0 ↔ x ∉ st.I
  hA_disj : ∀ j ≤ L, ∀ x ∈ st.A j, x ∉ st.stk
  hstk_len : st.stk.length ≤ L
  hstk_path : ∀ hne : st.stk ≠ [],
    let q := st.stk.reverse
    IsExchSource M₁ V st.I (q.head (List.reverse_ne_nil_iff.mpr hne)) ∧
    IsExchWalk M₁ M₂ V st.I q ∧
    ∀ i (hi : i < q.length), dist (q[i]'hi) = some i
  hdead : ∀ j ≤ L, ∀ x ∈ V, dist x = some j → x ∉ st.A j → x ∉ st.stk →
    ¬ (j % 2 = 0 ↔ x ∉ st.I) ∨
    (j = 0 ∧ ¬ IsExchSource M₁ V st.I x) ∨
    (j = L ∧ ¬ IsExchSink M₂ V st.I x) ∨
    (j < L ∧ ∀ v ∈ V, dist v = some (j + 1) → IsExchArc M₁ M₂ V st.I x v →
      v ∉ st.A (j + 1) ∧ v ∉ st.stk)

private lemma stk_par {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ} {L : ℕ}
    {I₀ : Finset α} {st : DfsState α} (hinv : DfsInv M₁ M₂ V dist L I₀ st)
    (hne : st.stk ≠ []) :
    ∀ i (hi : i < st.stk.reverse.length), i % 2 = 0 ↔ st.stk.reverse[i]'hi ∉ st.I := by
  obtain ⟨hsrc, hwalk, -⟩ := hinv.hstk_path hne
  intro i
  induction i with
  | zero =>
    intro hi
    rw [show st.stk.reverse[0]'hi = st.stk.reverse.head (List.reverse_ne_nil_iff.mpr hne) from
      (List.head_eq_getElem _).symm]
    exact ⟨fun _ ↦ (Finset.mem_sdiff.mp hsrc.1).2, fun _ ↦ rfl⟩
  | succ i ih =>
    intro hi
    have hi' : i < st.stk.reverse.length := Nat.lt_of_succ_lt hi
    have harc := List.isChain_iff_getElem.mp hwalk.2 i hi
    have hprev := ih hi'
    rcases harc with ⟨huI, hvVI, -⟩ | ⟨huVI, hvI, -⟩
    · have : i % 2 ≠ 0 := fun h0 ↦ hprev.mp h0 huI
      exact ⟨fun _ ↦ (Finset.mem_sdiff.mp hvVI).2, fun _ ↦ by omega⟩
    · have : i % 2 = 0 := hprev.mpr (Finset.mem_sdiff.mp huVI).2
      exact ⟨fun h0 ↦ by omega, fun hnot ↦ absurd hvI hnot⟩

private lemma stk_head_props {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ} {L : ℕ}
    {I₀ : Finset α} {st : DfsState α} (hinv : DfsInv M₁ M₂ V dist L I₀ st)
    {u : α} {rest : List α} (hstk : st.stk = u :: rest) :
    u ∈ V ∧ dist u = some rest.length ∧ (rest.length % 2 = 0 ↔ u ∉ st.I) ∧
    rest.length < L ∧
    (∀ v ∈ rest, ∃ i < rest.length, dist v = some i) := by
  have hne : st.stk ≠ [] := hstk ▸ List.cons_ne_nil u rest
  obtain ⟨-, hwalk, hdist⟩ := hinv.hstk_path hne
  have hlen : st.stk.reverse.length = rest.length + 1 := by simp [hstk]
  have hu_get : st.stk.reverse[rest.length]'(by omega) = u := by
    simp [hstk, List.getElem_append_right]
  have huV : u ∈ V := hwalk.1 u (List.mem_reverse.mpr (hstk ▸ List.mem_cons_self))
  have hdu : dist u = some rest.length := hu_get ▸ hdist rest.length (by omega)
  have hpar := stk_par hinv hne rest.length (by omega)
  rw [hu_get] at hpar
  have hlt : rest.length < L := by have := hinv.hstk_len; rw [hstk, List.length_cons] at this; omega
  refine ⟨huV, hdu, hpar, hlt, ?_⟩
  intro v hv
  have hvrev : v ∈ rest.reverse := List.mem_reverse.mpr hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvrev
  rw [List.length_reverse] at hi
  have hget : st.stk.reverse[i]'(by omega) = rest.reverse[i]'(by simp [hi]) := by
    simp [hstk, List.getElem_append_left (by simp [hi] : i < rest.reverse.length)]
  exact ⟨i, hi, hget ▸ hdist i (by omega)⟩

private lemma stk_extend_path {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ} {L : ℕ}
    {I₀ : Finset α} {st : DfsState α} (hinv : DfsInv M₁ M₂ V dist L I₀ st)
    {u w : α} {rest : List α} (hstk : st.stk = u :: rest)
    (hwV : w ∈ V) (hdw : dist w = some (rest.length + 1)) (harc : IsExchArc M₁ M₂ V st.I u w) :
    let q := (w :: u :: rest).reverse
    IsExchSource M₁ V st.I (q.head (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _))) ∧
    IsExchWalk M₁ M₂ V st.I q ∧
    ∀ i (hi : i < q.length), dist (q[i]'hi) = some i := by
  have hne : st.stk ≠ [] := hstk ▸ List.cons_ne_nil u rest
  obtain ⟨hsrc, hwalk, hdist⟩ := hinv.hstk_path hne
  have hqeq : (w :: u :: rest).reverse = st.stk.reverse ++ [w] := by simp [hstk]
  have hrev_ne : st.stk.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  have hlast : st.stk.reverse.getLast hrev_ne = u := by simp [hstk]
  refine ⟨?_, ?_, ?_⟩
  · have hhead : (w :: u :: rest).reverse.head
        (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)) = st.stk.reverse.head hrev_ne := by
      simp [hqeq, List.head_append_of_ne_nil hrev_ne]
    rw [hhead]; exact hsrc
  · refine ⟨fun z hz ↦ ?_, ?_⟩
    · rw [hqeq, List.mem_append, List.mem_singleton] at hz
      exact hz.elim (hwalk.1 z) (fun h ↦ h ▸ hwV)
    · rw [hqeq, List.isChain_append]
      refine ⟨hwalk.2, List.isChain_singleton w, fun x hx y hy ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast hrev_ne, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy; rwa [hlast]
  · intro i hi
    have hlen : st.stk.reverse.length = rest.length + 1 := by simp [hstk]
    by_cases hilt : i < st.stk.reverse.length
    · have hget : (w :: u :: rest).reverse[i]'hi = st.stk.reverse[i]'hilt := by
        simp only [hqeq, List.getElem_append_left hilt]
      rw [hget]; exact hdist i hilt
    · have hieq : i = rest.length + 1 := by
        rw [hqeq, List.length_append, List.length_singleton] at hi; omega
      have hget : (w :: u :: rest).reverse[i]'hi = w := by
        simp only [hqeq, hieq, ← hlen, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      rw [hget, hieq]; exact hdw

/-- One-step invariant and amortized query-potential preservation for `dfsStep`. -/
private theorem dfsStep_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {V : Finset α} (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    {dist : α → Option ℕ} {L : ℕ} (hLeven : L % 2 = 0) {I₀ : Finset α}
    (st : DfsState α) (hinv : DfsInv M₁ M₂ V dist L I₀ st)
    (hactive : ¬ (st.stk.isEmpty && (st.A 0).isEmpty) = true) :
    let st' := (dfsStep L st).eval oracle
    DfsInv M₁ M₂ V dist L I₀ st' ∧
    dfsPot L st' < dfsPot L st ∧
    (dfsStep L st).countQueries oracle + dfsPot L st' * (Nat.log 2 V.card + 1) ≤
      dfsPot L st * (Nat.log 2 V.card + 1) := by
  have hlog_pos : 1 ≤ Nat.log 2 V.card + 1 := Nat.succ_pos _
  have hA_len_le : ∀ j ≤ L, (st.A j).length ≤ V.card := fun j hj ↦ by
    rw [← List.toFinset_card_of_nodup (hinv.hA_nd j hj)]
    exact Finset.card_le_card fun z hz ↦ (hinv.hA_sub j hj z (List.mem_toFinset.mp hz)).1
  cases hstk : st.stk with
  | nil =>
    cases hA0 : st.A 0 with
    | nil =>
      exfalso; apply hactive; simp [hstk, hA0]
    | cons v₀ rest₀ =>
      have hv₀_mem0 : v₀ ∈ st.A 0 := hA0 ▸ List.mem_cons_self
      have ⟨hv₀V, hdv₀⟩ := hinv.hA_sub 0 (Nat.zero_le L) v₀ hv₀_mem0
      have hv₀_notI : v₀ ∉ st.I := (hinv.hA_par 0 (Nat.zero_le L) v₀ hv₀_mem0).mp rfl
      have hnd0 := List.nodup_cons.mp (hA0 ▸ hinv.hA_nd 0 (Nat.zero_le L))
      have hv₀_not_rest₀ : v₀ ∉ rest₀ := hnd0.1
      let A' := Function.update st.A 0 rest₀
      have hsum_drop :
          (∑ j ∈ Finset.range (L + 1), (A' j).length) + 1 =
            ∑ j ∈ Finset.range (L + 1), (st.A j).length := by
        have h1 := sum_update_length st.A L 0 (Nat.zero_le L) rest₀
        rw [hA0, List.length_cons] at h1; dsimp only [A']; omega
      have hA'_sub_A : ∀ j x, x ∈ A' j → x ∈ st.A j := by
        intro j x hx
        by_cases hj : j = 0
        · subst hj; simp only [A', Function.update_self] at hx
          rw [hA0]; exact List.mem_cons_of_mem v₀ hx
        · simp only [A', Function.update_of_ne hj] at hx; exact hx
      have hA'_nd : ∀ j ≤ L, (A' j).Nodup := fun j hj ↦ by
        by_cases hj0 : j = 0
        · subst hj0; simpa [A'] using hnd0.2
        · simpa [A', hj0] using hinv.hA_nd j hj
      have hr₁_val : (RankPairQuery.liftLeft (RankQuery.ask (insert v₀ st.I))).eval oracle =
          (M₁.eRk ((insert v₀ st.I : Finset α) : Set α)).toNat := by
        simp only [RankPairQuery.eval_liftLeft, RankQuery.eval_ask]; exact hM₁ _
      have hr₂_val : (RankPairQuery.liftRight (RankQuery.ask (insert v₀ st.I))).eval oracle =
          (M₂.eRk ((insert v₀ st.I : Finset α) : Set α)).toNat := by
        simp only [RankPairQuery.eval_liftRight, RankQuery.eval_ask]; exact hM₂ _
      have hsrc_iff : ((M₁.eRk ((insert v₀ st.I : Finset α) : Set α)).toNat == st.I.card + 1) =
          true ↔ IsExchSource M₁ V st.I v₀ := by
        rw [beq_iff_eq, ← indep_insert_iff_rk_eq (M := M₁) hv₀_notI]
        exact ⟨fun h ↦ ⟨Finset.mem_sdiff.mpr ⟨hv₀V, hv₀_notI⟩, h⟩, fun h ↦ h.2⟩
      have hsink_iff : ((M₂.eRk ((insert v₀ st.I : Finset α) : Set α)).toNat == st.I.card + 1) =
          true ↔ IsExchSink M₂ V st.I v₀ := by
        rw [beq_iff_eq, ← indep_insert_iff_rk_eq (M := M₂) hv₀_notI]
        exact ⟨fun h ↦ ⟨Finset.mem_sdiff.mpr ⟨hv₀V, hv₀_notI⟩, h⟩, fun h ↦ h.2⟩
      have hstep_eq : dfsStep L st = (do
          let r₁ ← RankPairQuery.liftLeft (RankQuery.ask (insert v₀ st.I))
          if r₁ == st.I.card + 1 then
            if L == 0 then do
              let r₂ ← RankPairQuery.liftRight (RankQuery.ask (insert v₀ st.I))
              if r₂ == st.I.card + 1 then
                pure { I := insert v₀ st.I, A := A', stk := [] }
              else
                pure { st with A := A' }
            else
              pure { st with A := A', stk := [v₀] }
          else
            pure { st with A := A' }) := by
        unfold dfsStep; rw [hstk, hA0]
      rw [hstep_eq]
      simp only [FreeM.eval_bind, FreeM.countQueries_bind, hr₁_val,
        RankPairQuery.countQueries_liftLeft, RankQuery.countQueries_ask]
      by_cases hr₁ : ((M₁.eRk ((insert v₀ st.I : Finset α) : Set α)).toNat == st.I.card + 1) = true
      · simp only [hr₁, ↓reduceIte]
        have hv₀_src : IsExchSource M₁ V st.I v₀ := hsrc_iff.mp hr₁
        by_cases hL0 : L = 0
        · simp only [show (L == 0) = true from beq_iff_eq.mpr hL0, ↓reduceIte,
            FreeM.eval_bind, FreeM.countQueries_bind, hr₂_val,
            RankPairQuery.countQueries_liftRight, RankQuery.countQueries_ask]
          by_cases hr₂ :
              ((M₂.eRk ((insert v₀ st.I : Finset α) : Set α)).toNat == st.I.card + 1) = true
          · -- Case `v₀ ∈ X₁`, `L = 0`, `v₀ ∈ X₂`: augment along `[v₀]`.
            simp only [hr₂, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
            have hv₀_sink : IsExchSink M₂ V st.I v₀ := hsink_iff.mp hr₂
            have hl : IsLayeredAugPath M₁ M₂ V dist L st.I [v₀] := by
              refine ⟨⟨List.cons_ne_nil v₀ [], hv₀_src, hv₀_sink,
                ⟨fun z hz ↦ List.mem_singleton.mp hz ▸ hv₀V, List.isChain_singleton v₀⟩⟩,
                by simp [hL0], fun i hi ↦ ?_⟩
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; simpa using hdv₀
            have haug := augment_preserves_layerPot hV₁ hV₂ hLeven hinv.hpot hl
            have hI'_eq : insert v₀ st.I = st.I ∆ [v₀].toFinset :=
              insert_eq_symmDiff_singleton hv₀_notI
            refine ⟨?_, ?_, ?_⟩
            · refine ⟨hI'_eq.symm ▸ haug.2.1, ?_, hA'_nd,
                fun j hj x hx ↦ hinv.hA_sub j hj x (hA'_sub_A j x hx),
                fun j hj x hx ↦ ?_, fun _ _ _ _ ↦ List.not_mem_nil, by simp,
                fun h ↦ absurd rfl h, ?_⟩
              · right; rcases hinv.hcard with rfl | hlt
                · rw [hI'_eq, haug.1]; omega
                · rw [hI'_eq, haug.1]; omega
              · have hxv₀ : x ≠ v₀ := by
                  have hj0 : j = 0 := by omega
                  subst hj0; simp only [A', Function.update_self] at hx
                  exact fun heq ↦ hv₀_not_rest₀ (heq ▸ hx)
                rw [Finset.mem_insert, not_or]
                have := hinv.hA_par j hj x (hA'_sub_A j x hx)
                exact ⟨fun h ↦ ⟨hxv₀, this.mp h⟩, fun h ↦ this.mpr h.2⟩
              · intro j hj x hxV hdx hxnotA' _
                by_cases hxv₀ : x = v₀
                · subst hxv₀; left
                  have hj0 : j = 0 := Option.some.inj (hdx.symm.trans hdv₀)
                  subst hj0; simp
                · have hxnotA : x ∉ st.A j := by
                    have hj0 : j = 0 := by omega
                    subst hj0; rw [hA0, List.mem_cons, not_or]
                    exact ⟨hxv₀, by simpa [A'] using hxnotA'⟩
                  have hd :=
                    hinv.hdead j hj x hxV hdx hxnotA (by rw [hstk]; exact List.not_mem_nil)
                  rcases hd with hpar | ⟨hj0, hnsrc⟩ | ⟨hjL, hnsink⟩ | ⟨hlt, _⟩
                  · left; rwa [Finset.mem_insert, not_or, and_iff_right hxv₀]
                  · right; left; exact ⟨hj0, fun hs ↦ hnsrc (haug.2.2.1 x (hI'_eq ▸ hs))⟩
                  · right; right; left
                    exact ⟨hjL, fun hs ↦ hnsink (haug.2.2.2.1 x (hI'_eq ▸ hs))⟩
                  · omega
            · unfold dfsPot; rw [hstk]; dsimp only; omega
            · unfold dfsPot; rw [hstk]; dsimp only
              have : 2 * (∑ j ∈ Finset.range (L + 1), (A' j).length) + 2 =
                  2 * (∑ j ∈ Finset.range (L + 1), (st.A j).length) := by omega
              nlinarith
          · -- Case `v₀ ∈ X₁`, `L = 0`, `v₀ ∉ X₂`: discard `v₀`.
            simp only [Bool.eq_false_iff.mpr hr₂, Bool.false_eq_true, ↓reduceIte,
              FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
            have hv₀_nsink : ¬ IsExchSink M₂ V st.I v₀ := fun hs ↦ hr₂ (hsink_iff.mpr hs)
            refine ⟨?_, ?_, ?_⟩
            · refine ⟨hinv.hpot, hinv.hcard, hA'_nd,
                fun j hj x hx ↦ hinv.hA_sub j hj x (hA'_sub_A j x hx),
                fun j hj x hx ↦ hinv.hA_par j hj x (hA'_sub_A j x hx),
                fun j hj x hx ↦ hinv.hA_disj j hj x (hA'_sub_A j x hx),
                hinv.hstk_len, hinv.hstk_path, ?_⟩
              intro j hj x hxV hdx hxnotA' hxnotstk
              by_cases hxv₀ : x = v₀
              · subst hxv₀; right; right; left; exact ⟨by omega, hv₀_nsink⟩
              · have hxnotA : x ∉ st.A j := by
                  have hj0 : j = 0 := by omega
                  subst hj0; rw [hA0, List.mem_cons, not_or]
                  exact ⟨hxv₀, by simpa [A'] using hxnotA'⟩
                rcases hinv.hdead j hj x hxV hdx hxnotA hxnotstk with h | h | h | ⟨hlt, _⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · omega
            · unfold dfsPot; rw [hstk]; dsimp only; omega
            · unfold dfsPot; rw [hstk]; dsimp only
              have : 2 * (∑ j ∈ Finset.range (L + 1), (A' j).length) + 2 =
                  2 * (∑ j ∈ Finset.range (L + 1), (st.A j).length) := by omega
              nlinarith
        · -- Case `v₀ ∈ X₁`, `L > 0`: push `[v₀]` onto `stk`.
          simp only [show (L == 0) = false from beq_false_of_ne hL0, Bool.false_eq_true,
            ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨hinv.hpot, hinv.hcard, hA'_nd,
              fun j hj x hx ↦ hinv.hA_sub j hj x (hA'_sub_A j x hx),
              fun j hj x hx ↦ hinv.hA_par j hj x (hA'_sub_A j x hx),
              fun j hj x hx hmem ↦ ?_, by simp; omega, ?_, ?_⟩
            · have hxv₀ : x = v₀ := List.mem_singleton.mp hmem
              subst hxv₀
              have h1 := (hinv.hA_sub j hj x (hA'_sub_A j x hx)).2
              have hj0 : j = 0 := Option.some.inj (h1.symm.trans hdv₀)
              subst hj0; exact hv₀_not_rest₀ (by simpa [A'] using hx)
            · intro _
              refine ⟨by simpa using hv₀_src,
                ⟨fun z hz ↦ by
                  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                    List.mem_singleton] at hz
                  exact hz ▸ hv₀V, by simp⟩,
                fun i hi ↦ ?_⟩
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; simpa using hdv₀
            · intro j hj x hxV hdx hxnotA' hxnotstk
              have hxv₀ : x ≠ v₀ := fun h ↦ hxnotstk (by simp [h])
              have hxnotA : x ∉ st.A j := by
                by_cases hj0 : j = 0
                · subst hj0; rw [hA0, List.mem_cons, not_or]
                  exact ⟨hxv₀, by simpa [A'] using hxnotA'⟩
                · simpa [A', hj0] using hxnotA'
              have hd := hinv.hdead j hj x hxV hdx hxnotA (by rw [hstk]; exact List.not_mem_nil)
              rcases hd with h | h | h | ⟨hlt, hno⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · right; right; right
                refine ⟨hlt, fun v hvV hdv harc ↦ ?_⟩
                have h1 := hno v hvV hdv harc
                refine ⟨fun hmem ↦ h1.1 (hA'_sub_A _ v hmem), fun hmem ↦ ?_⟩
                have hvv₀ : v = v₀ := List.mem_singleton.mp hmem
                subst hvv₀; rw [hdv₀] at hdv; have := Option.some.inj hdv; omega
          · unfold dfsPot; rw [hstk]; dsimp only [List.length_nil, List.length_singleton]; omega
          · unfold dfsPot; rw [hstk]; dsimp only [List.length_nil, List.length_singleton]
            have : 2 * (∑ j ∈ Finset.range (L + 1), (A' j).length) + 2 =
                2 * (∑ j ∈ Finset.range (L + 1), (st.A j).length) := by omega
            nlinarith
      · -- Case `v₀ ∉ X₁`: discard `v₀`.
        simp only [Bool.eq_false_iff.mpr hr₁, Bool.false_eq_true, ↓reduceIte,
          FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
        have hv₀_nsrc : ¬ IsExchSource M₁ V st.I v₀ := fun hs ↦ hr₁ (hsrc_iff.mpr hs)
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hinv.hpot, hinv.hcard, hA'_nd,
            fun j hj x hx ↦ hinv.hA_sub j hj x (hA'_sub_A j x hx),
            fun j hj x hx ↦ hinv.hA_par j hj x (hA'_sub_A j x hx),
            fun j hj x hx ↦ hinv.hA_disj j hj x (hA'_sub_A j x hx),
            hinv.hstk_len, hinv.hstk_path, ?_⟩
          intro j hj x hxV hdx hxnotA' hxnotstk
          by_cases hxv₀ : x = v₀
          · subst hxv₀; right; left
            exact ⟨Option.some.inj (hdx.symm.trans hdv₀), hv₀_nsrc⟩
          · have hxnotA : x ∉ st.A j := by
              by_cases hj0 : j = 0
              · subst hj0; rw [hA0, List.mem_cons, not_or]
                exact ⟨hxv₀, by simpa [A'] using hxnotA'⟩
              · simpa [A', hj0] using hxnotA'
            rcases hinv.hdead j hj x hxV hdx hxnotA hxnotstk with h | h | h | ⟨hlt, hno⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr ⟨hlt, fun v hvV hdv harc ↦
                ⟨fun hm ↦ (hno v hvV hdv harc).1 (hA'_sub_A _ v hm),
                 (hno v hvV hdv harc).2⟩⟩))
        · unfold dfsPot; rw [hstk]; dsimp only; omega
        · unfold dfsPot; rw [hstk]; dsimp only
          have : 2 * (∑ j ∈ Finset.range (L + 1), (A' j).length) + 2 =
              2 * (∑ j ∈ Finset.range (L + 1), (st.A j).length) := by omega
          nlinarith
  | cons u rest =>
    set j := rest.length
    obtain ⟨huV, hdu, hupar, hjL, hrest_dist⟩ := stk_head_props hinv hstk
    have hA_len_j1 : (st.A (j + 1)).length ≤ V.card := hA_len_le (j + 1) (by omega)
    have hlog_j1 : (if st.A (j + 1) = [] then 0 else Nat.log 2 (st.A (j + 1)).length + 1) ≤
        Nat.log 2 V.card + 1 := by
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.add_le_add_right (Nat.log_mono_right (b := 2) hA_len_j1) 1
    -- Helper: `rest` retains the prefix path invariant when popping `u`.
    have hpop_path : ∀ hne : rest ≠ [],
        let q := rest.reverse
        IsExchSource M₁ V st.I (q.head (List.reverse_ne_nil_iff.mpr hne)) ∧
        IsExchWalk M₁ M₂ V st.I q ∧
        ∀ i (hi : i < q.length), dist (q[i]'hi) = some i := by
      intro hne
      obtain ⟨hsrc, hwalk, hdist⟩ := hinv.hstk_path (hstk ▸ List.cons_ne_nil u rest)
      have hrev_eq : st.stk.reverse = rest.reverse ++ [u] := by simp [hstk]
      have hrev_ne : rest.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      refine ⟨?_, ?_, ?_⟩
      · have hhead : st.stk.reverse.head
            (List.reverse_ne_nil_iff.mpr (hstk ▸ List.cons_ne_nil u rest)) =
            rest.reverse.head hrev_ne := by
          simp [hstk, List.head_append_of_ne_nil hrev_ne]
        rwa [← hhead]
      · refine ⟨fun z hz ↦ hwalk.1 z (hrev_eq ▸ List.mem_append_left _ hz), ?_⟩
        have hc := hwalk.2; rw [hrev_eq, List.isChain_append] at hc; exact hc.1
      · intro i hi
        have hi' : i < st.stk.reverse.length := by rw [hrev_eq, List.length_append]; omega
        have hget : st.stk.reverse[i]'hi' = rest.reverse[i]'hi := by
          simp [hstk, List.getElem_append_left hi]
        rw [← hget]; exact hdist i hi'
    by_cases hjev : j % 2 = 0
    · -- Even layer `j`: search `M₂`-exchange in `st.A (j + 1)`.
      have hu_notI : u ∉ st.I := hupar.mp hjev
      have hfe := lemma_find_exchange_in hM₂ (S := st.I) (bs := st.A (j + 1)) (x := u)
        (fun _ ↦ (0 : ℕ)) hinv.hpot.hIind.indep_right (hV₂ ▸ Finset.mem_coe.mpr huV) hu_notI
      have hq_fe : (RankPairQuery.liftRight
          (findExchangeIn st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ)))).countQueries oracle ≤
            Nat.log 2 V.card + 1 := by
        rw [RankPairQuery.countQueries_liftRight]; exact le_trans hfe.2 hlog_j1
      have hstep_eq : dfsStep L st = (do
          let w? ← RankPairQuery.liftRight (findExchangeIn st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ)))
          match w? with
          | none => pure { st with stk := rest }
          | some w =>
            let A' := Function.update st.A (j + 1) ((st.A (j + 1)).erase w)
            pure { st with A := A', stk := w :: u :: rest }) := by
        unfold dfsStep; rw [hstk]
        simp only [show (rest.length % 2 == 0) = true from beq_iff_eq.mpr hjev, ↓reduceIte, j]
      rw [hstep_eq]
      simp only [FreeM.eval_bind, FreeM.countQueries_bind, RankPairQuery.eval_liftRight]
      cases hres : (findExchangeIn st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ))).eval
          (RankPairQuery.right oracle) with
      | none =>
        have hno_ex :
            ∀ b ∈ st.A (j + 1), ¬ M₂.Indep ((insert u (st.I.erase b) : Finset α) : Set α) := by
          simpa [hres] using hfe.1
        simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hinv.hpot, hinv.hcard, hinv.hA_nd, hinv.hA_sub, hinv.hA_par,
            fun k hk x hx hmr ↦ hinv.hA_disj k hk x hx (hstk ▸ List.mem_cons_of_mem u hmr),
            by dsimp only; omega, hpop_path, ?_⟩
          intro k hk x hxV hdx hxnotA hxnotrest
          by_cases hxu : x = u
          · subst hxu
            have hkj : k = j := Option.some.inj (hdx.symm.trans hdu)
            subst hkj
            right; right; right
            refine ⟨hjL, fun v hvV hdv harc ↦ ?_⟩
            refine ⟨fun hvA ↦ ?_, fun hvrest ↦ ?_⟩
            · rcases harc with ⟨huI, -, -⟩ | ⟨-, -, hind⟩
              · exact hu_notI huI
              · exact hno_ex v hvA hind
            · obtain ⟨i, hilt, hdi⟩ := hrest_dist v hvrest
              have := Option.some.inj (hdi.symm.trans hdv); omega
          · have hxnotstk : x ∉ st.stk := by
              rw [hstk, List.mem_cons, not_or]; exact ⟨hxu, hxnotrest⟩
            rcases hinv.hdead k hk x hxV hdx hxnotA hxnotstk with h | h | h | ⟨hlt, hno⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr ⟨hlt, fun v hvV hdv harc ↦
                ⟨(hno v hvV hdv harc).1, fun hmr ↦
                  (hno v hvV hdv harc).2 (hstk ▸ List.mem_cons_of_mem u hmr)⟩⟩))
        · unfold dfsPot; rw [hstk, List.length_cons]; dsimp only; omega
        · unfold dfsPot; rw [hstk, List.length_cons]; dsimp only
          have hq' : (RankPairQuery.liftRight
              (findExchangeIn st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ)))).countQueries oracle ≤
                Nat.log 2 V.card + 1 := hq_fe
          rw [RankPairQuery.countQueries_liftRight] at hq'
          have hgoal : (2 * ∑ x ∈ Finset.range (L + 1), (st.A x).length + rest.length) *
              (Nat.log 2 V.card + 1) + (Nat.log 2 V.card + 1) =
              (2 * ∑ x ∈ Finset.range (L + 1), (st.A x).length + (rest.length + 1)) *
              (Nat.log 2 V.card + 1) := by ring
          rw [RankPairQuery.countQueries_liftRight]; omega
      | some w =>
        have hw_spec :
            w ∈ st.A (j + 1) ∧ M₂.Indep ((insert u (st.I.erase w) : Finset α) : Set α) := by
          have := hfe.1; rw [hres] at this; exact ⟨this.1, this.2.1⟩
        have ⟨hwV, hdw⟩ := hinv.hA_sub (j + 1) (by omega) w hw_spec.1
        have hwI : w ∈ st.I := not_not.mp fun h ↦ by
          have := (hinv.hA_par (j + 1) (by omega) w hw_spec.1).mpr h; omega
        have harc : IsExchArc M₁ M₂ V st.I u w :=
          Or.inr ⟨Finset.mem_sdiff.mpr ⟨huV, hu_notI⟩, hwI, hw_spec.2⟩
        let A' := Function.update st.A (j + 1) ((st.A (j + 1)).erase w)
        have hlen_er : ((st.A (j + 1)).erase w).length + 1 = (st.A (j + 1)).length := by
          rw [List.length_erase_of_mem hw_spec.1]
          exact Nat.sub_add_cancel (List.length_pos_of_mem hw_spec.1)
        have hsum_drop :
            (∑ i ∈ Finset.range (L + 1), (A' i).length) + 1 =
              ∑ i ∈ Finset.range (L + 1), (st.A i).length := by
          have h1 := sum_update_length st.A L (j + 1) (by omega) ((st.A (j + 1)).erase w)
          dsimp only [A']; omega
        have hA'_sub_A : ∀ k x, x ∈ A' k → x ∈ st.A k := by
          intro k x hx
          by_cases hk : k = j + 1
          · subst hk; simp only [A', Function.update_self] at hx
            exact List.mem_of_mem_erase hx
          · simp only [A', Function.update_of_ne hk] at hx; exact hx
        have hA'_nd : ∀ k ≤ L, (A' k).Nodup := fun k hk ↦ by
          by_cases hkj : k = j + 1
          · subst hkj; simpa [A'] using (hinv.hA_nd (j + 1) (by omega)).erase w
          · simpa [A', hkj] using hinv.hA_nd k hk
        have hj1_lt_L : j + 1 < L := by omega
        simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hinv.hpot, hinv.hcard, hA'_nd,
            fun k hk x hx ↦ hinv.hA_sub k hk x (hA'_sub_A k x hx),
            fun k hk x hx ↦ hinv.hA_par k hk x (hA'_sub_A k x hx),
            fun k hk x hx hmem ↦ ?_, by simp; omega,
            fun _ ↦ stk_extend_path hinv hstk hwV hdw harc, ?_⟩
          · rcases List.mem_cons.mp hmem with rfl | hmem_old
            · have hk1 : k = j + 1 :=
                Option.some.inj ((hinv.hA_sub k hk x (hA'_sub_A k x hx)).2.symm.trans hdw)
              subst hk1
              exact (hinv.hA_nd (j + 1) (by omega)).not_mem_erase (by simpa [A'] using hx)
            · exact hinv.hA_disj k hk x (hA'_sub_A k x hx) (hstk ▸ hmem_old)
          · intro k hk x hxV hdx hxnotA' hxnotstk'
            have hxw : x ≠ w := fun h ↦ hxnotstk' (h ▸ List.mem_cons_self)
            have hxnotstk : x ∉ st.stk := fun hm ↦ hxnotstk' (List.mem_cons_of_mem w (hstk ▸ hm))
            have hxnotA : x ∉ st.A k := by
              by_cases hkj : k = j + 1
              · subst hkj; intro hm
                exact hxnotA' (by
                  simp only [Function.update_self]
                  exact (List.mem_erase_of_ne hxw).mpr hm)
              · simpa [A', hkj] using hxnotA'
            rcases hinv.hdead k hk x hxV hdx hxnotA hxnotstk with h | h | h | ⟨hlt, hno⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · refine Or.inr (Or.inr (Or.inr ⟨hlt, fun v hvV hdv harc' ↦ ?_⟩))
              have h1 := hno v hvV hdv harc'
              refine ⟨fun hm ↦ h1.1 (hA'_sub_A _ v hm), fun hm ↦ ?_⟩
              rcases List.mem_cons.mp hm with rfl | hm_old
              · have hk1 : k + 1 = j + 1 := Option.some.inj (hdv.symm.trans hdw)
                exact h1.1 (hk1 ▸ hw_spec.1)
              · exact h1.2 (hstk ▸ hm_old)
        · unfold dfsPot; rw [hstk]; dsimp only [List.length_cons]
          dsimp only [A'] at hsum_drop; omega
        · unfold dfsPot; rw [hstk]; dsimp only [List.length_cons]
          have hq' : (RankPairQuery.liftRight
              (findExchangeIn st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ)))).countQueries oracle ≤
                Nat.log 2 V.card + 1 := hq_fe
          rw [RankPairQuery.countQueries_liftRight] at hq' ⊢
          dsimp only [A'] at hsum_drop
          have hdrop : (2 * ∑ x ∈ Finset.range (L + 1), (A' x).length + (rest.length + 1 + 1)) + 1 =
              2 * ∑ x ∈ Finset.range (L + 1), (st.A x).length + (rest.length + 1) := by
            dsimp only [A']; omega
          dsimp only [A'] at hdrop
          nlinarith
    · -- Odd layer `j`: search `M₁`-exchange in `st.A (j + 1)`.
      have huI : u ∈ st.I := not_not.mp fun h ↦ hjev (hupar.mpr h)
      have hA_j1_E : ∀ b ∈ st.A (j + 1), b ∈ M₁.E := fun b hb ↦
        hV₁ ▸ Finset.mem_coe.mpr (hinv.hA_sub (j + 1) (by omega) b hb).1
      have hA_j1_notI : ∀ b ∈ st.A (j + 1), b ∉ st.I := fun b hb ↦
        (hinv.hA_par (j + 1) (by omega) b hb).mp (by omega)
      have hfe := lemma_find_exchange_out hM₁ (S := st.I) (bs := st.A (j + 1)) (x := u)
        (fun _ ↦ (0 : ℕ)) hinv.hpot.hIind.indep_left huI hA_j1_E hA_j1_notI
      have hq_fe : (findExchangeOut st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ))).countQueries
          (RankPairQuery.left oracle) ≤ Nat.log 2 V.card + 1 := le_trans hfe.2 hlog_j1
      have hstep_eq : dfsStep L st = (do
          let w? ← RankPairQuery.liftLeft
            (findExchangeOut st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ)))
          match w? with
          | none => pure { st with stk := rest }
          | some w =>
            let A' := Function.update st.A (j + 1) ((st.A (j + 1)).erase w)
            if j + 1 == L then do
              let r₂ ← RankPairQuery.liftRight (RankQuery.ask (insert w st.I))
              if r₂ == st.I.card + 1 then
                pure { I := st.I ∆ (w :: u :: rest).toFinset, A := A', stk := [] }
              else
                pure { st with A := A' }
            else
              pure { st with A := A', stk := w :: u :: rest }) := by
        unfold dfsStep; rw [hstk]
        simp only [show (rest.length % 2 == 0) = false from beq_false_of_ne hjev,
          Bool.false_eq_true, ↓reduceIte, j]
      rw [hstep_eq]
      simp only [FreeM.eval_bind, FreeM.countQueries_bind,
        RankPairQuery.eval_liftLeft, RankPairQuery.countQueries_liftLeft]
      cases hres : (findExchangeOut st.I (st.A (j + 1)) u (fun _ ↦ (0 : ℕ))).eval
          (RankPairQuery.left oracle) with
      | none =>
        have hno_ex :
            ∀ b ∈ st.A (j + 1), ¬ M₁.Indep ((insert b (st.I.erase u) : Finset α) : Set α) := by
          simpa [hres] using hfe.1
        simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hinv.hpot, hinv.hcard, hinv.hA_nd, hinv.hA_sub, hinv.hA_par,
            fun k hk x hx hmr ↦ hinv.hA_disj k hk x hx (hstk ▸ List.mem_cons_of_mem u hmr),
            by dsimp only; omega, hpop_path, ?_⟩
          intro k hk x hxV hdx hxnotA hxnotrest
          by_cases hxu : x = u
          · subst hxu
            have hkj : k = j := Option.some.inj (hdx.symm.trans hdu)
            subst hkj
            right; right; right
            refine ⟨hjL, fun v hvV hdv harc ↦ ?_⟩
            refine ⟨fun hvA ↦ ?_, fun hvrest ↦ ?_⟩
            · rcases harc with ⟨-, -, hind⟩ | ⟨huVI, -, -⟩
              · exact hno_ex v hvA hind
              · exact (Finset.mem_sdiff.mp huVI).2 huI
            · obtain ⟨i, hilt, hdi⟩ := hrest_dist v hvrest
              have := Option.some.inj (hdi.symm.trans hdv); omega
          · have hxnotstk : x ∉ st.stk := by
              rw [hstk, List.mem_cons, not_or]; exact ⟨hxu, hxnotrest⟩
            rcases hinv.hdead k hk x hxV hdx hxnotA hxnotstk with h | h | h | ⟨hlt, hno⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr ⟨hlt, fun v hvV hdv harc ↦
                ⟨(hno v hvV hdv harc).1, fun hmr ↦
                  (hno v hvV hdv harc).2 (hstk ▸ List.mem_cons_of_mem u hmr)⟩⟩))
        · unfold dfsPot; rw [hstk, List.length_cons]; dsimp only; omega
        · unfold dfsPot; rw [hstk, List.length_cons]; dsimp only
          have hdrop : (2 * ∑ x ∈ Finset.range (L + 1), (st.A x).length + rest.length) + 1 =
              2 * ∑ x ∈ Finset.range (L + 1), (st.A x).length + (rest.length + 1) := by omega
          nlinarith
      | some w =>
        have hw_spec :
            w ∈ st.A (j + 1) ∧ M₁.Indep ((insert w (st.I.erase u) : Finset α) : Set α) := by
          have := hfe.1; rw [hres] at this; exact ⟨this.1, this.2.1⟩
        have ⟨hwV, hdw⟩ := hinv.hA_sub (j + 1) (by omega) w hw_spec.1
        have hw_notI : w ∉ st.I := hA_j1_notI w hw_spec.1
        have harc : IsExchArc M₁ M₂ V st.I u w :=
          Or.inl ⟨huI, Finset.mem_sdiff.mpr ⟨hwV, hw_notI⟩, hw_spec.2⟩
        let A' := Function.update st.A (j + 1) ((st.A (j + 1)).erase w)
        have hlen_er : ((st.A (j + 1)).erase w).length + 1 = (st.A (j + 1)).length := by
          rw [List.length_erase_of_mem hw_spec.1]
          exact Nat.sub_add_cancel (List.length_pos_of_mem hw_spec.1)
        have hsum_drop :
            (∑ i ∈ Finset.range (L + 1), (A' i).length) + 1 =
              ∑ i ∈ Finset.range (L + 1), (st.A i).length := by
          have h1 := sum_update_length st.A L (j + 1) (by omega) ((st.A (j + 1)).erase w)
          dsimp only [A']; omega
        have hA'_sub_A : ∀ k x, x ∈ A' k → x ∈ st.A k := by
          intro k x hx
          by_cases hk : k = j + 1
          · subst hk; simp only [A', Function.update_self] at hx
            exact List.mem_of_mem_erase hx
          · simp only [A', Function.update_of_ne hk] at hx; exact hx
        have hA'_nd : ∀ k ≤ L, (A' k).Nodup := fun k hk ↦ by
          by_cases hkj : k = j + 1
          · subst hkj; simpa [A'] using (hinv.hA_nd (j + 1) (by omega)).erase w
          · simpa [A', hkj] using hinv.hA_nd k hk
        by_cases hjL_eq : j + 1 = L
        · -- Reached layer `L`: test whether `w ∈ X₂(st.I)`.
          have hr₂_val : (RankPairQuery.liftRight (RankQuery.ask (insert w st.I))).eval oracle =
              (M₂.eRk ((insert w st.I : Finset α) : Set α)).toNat := by
            simp only [RankPairQuery.eval_liftRight, RankQuery.eval_ask]; exact hM₂ _
          have hsink_iff : ((M₂.eRk ((insert w st.I : Finset α) : Set α)).toNat == st.I.card + 1) =
              true ↔ IsExchSink M₂ V st.I w := by
            rw [beq_iff_eq, ← indep_insert_iff_rk_eq (M := M₂) hw_notI]
            exact ⟨fun h ↦ ⟨Finset.mem_sdiff.mpr ⟨hwV, hw_notI⟩, h⟩, fun h ↦ h.2⟩
          simp only [show (j + 1 == L) = true from beq_iff_eq.mpr hjL_eq, ↓reduceIte,
            FreeM.eval_bind, FreeM.countQueries_bind, hr₂_val,
            RankPairQuery.countQueries_liftRight, RankQuery.countQueries_ask]
          by_cases hr₂ :
              ((M₂.eRk ((insert w st.I : Finset α) : Set α)).toNat == st.I.card + 1) = true
          · -- Augment along `p := (w :: u :: rest).reverse`!
            simp only [hr₂, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
            have hw_sink : IsExchSink M₂ V st.I w := hsink_iff.mp hr₂
            set p := (w :: u :: rest).reverse
            have hp_ext := stk_extend_path hinv hstk hwV hdw harc
            have hp_ne : p ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
            have hp_last : p.getLast hp_ne = w := by simp [p]
            have hl : IsLayeredAugPath M₁ M₂ V dist L st.I p :=
              ⟨⟨hp_ne, hp_ext.1, hp_last.symm ▸ hw_sink, hp_ext.2.1⟩,
               by simp [p, j, hjL_eq], hp_ext.2.2⟩
            have haug := augment_preserves_layerPot hV₁ hV₂ hLeven hinv.hpot hl
            have hfin_eq : (w :: u :: rest).toFinset = p.toFinset := by
              ext z; simp only [p, List.mem_toFinset, List.mem_reverse]
            set I' := st.I ∆ p.toFinset
            have hp_disj_A' : ∀ k ≤ L, ∀ x ∈ A' k, x ∉ p := by
              intro k hk x hx hxp
              have hmem : x ∈ w :: u :: rest := List.mem_reverse.mp hxp
              rcases List.mem_cons.mp hmem with rfl | hmem_stk
              · have hk1 : k = j + 1 :=
                  Option.some.inj ((hinv.hA_sub k hk x (hA'_sub_A k x hx)).2.symm.trans hdw)
                subst hk1
                exact (hinv.hA_nd (j + 1) (by omega)).not_mem_erase (by simpa [A'] using hx)
              · exact hinv.hA_disj k hk x (hA'_sub_A k x hx) (hstk ▸ hmem_stk)
            simp only [hfin_eq]
            refine ⟨?_, ?_, ?_⟩
            · refine ⟨haug.2.1, ?_, hA'_nd,
                fun k hk x hx ↦ hinv.hA_sub k hk x (hA'_sub_A k x hx),
                fun k hk x hx ↦ ?_, fun _ _ _ _ ↦ List.not_mem_nil, by simp,
                fun h ↦ absurd rfl h, ?_⟩
              · right; rcases hinv.hcard with rfl | hlt
                · rw [haug.1]; omega
                · rw [haug.1]; omega
              · have hxnotp : x ∉ p := hp_disj_A' k hk x hx
                have hiff_mem : x ∈ st.I ∆ p.toFinset ↔ x ∈ st.I := by
                  simp [Finset.mem_symmDiff, List.mem_toFinset, hxnotp]
                simpa [hiff_mem] using hinv.hA_par k hk x (hA'_sub_A k x hx)
              · intro k hk x hxV hdx hxnotA' _
                by_cases hxp : x ∈ p
                · -- Every vertex on `p` flipped parity in `I'`.
                  left
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxp
                  have hki : k = i := Option.some.inj (hdx.symm.trans (hl.hdist i hi))
                  subst hki
                  have hpar_old : k % 2 = 0 ↔ p[k]'hi ∉ st.I := by
                    by_cases hkl : k = j + 1
                    · have hget : p[k]'hi = w := by simp [p, hkl, j]
                      rw [hget]; exact ⟨fun _ ↦ hw_notI, fun _ ↦ by omega⟩
                    · have hi' : k < st.stk.reverse.length := by
                        rw [hstk, List.length_reverse, List.length_cons]; omega
                      have hget : p[k]'hi = st.stk.reverse[k]'hi' := by
                        have hqeq : p = st.stk.reverse ++ [w] := by simp [p, hstk]
                        simp only [hqeq, List.getElem_append_left hi']
                      rw [hget]; exact stk_par hinv (hstk ▸ List.cons_ne_nil u rest) k hi'
                  have hflip : p[k]'hi ∈ I' ↔ p[k]'hi ∉ st.I := by
                    simp [I', Finset.mem_symmDiff, List.mem_toFinset, List.getElem_mem hi]
                  tauto
                · -- `x ∉ p`: dead-end persistence via `augment_preserves_layerPot`!
                  have hxw : x ≠ w := fun h ↦ hxp (by simp [p, h])
                  have hxnotstk : x ∉ st.stk := fun hm ↦ hxp (by
                    rw [hstk] at hm; exact List.mem_reverse.mpr (List.mem_cons_of_mem w hm))
                  have hxnotA : x ∉ st.A k := by
                    by_cases hkj : k = j + 1
                    · subst hkj; intro hm
                      exact hxnotA' (by
                        simp only [Function.update_self]
                        exact (List.mem_erase_of_ne hxw).mpr hm)
                    · simpa [A', hkj] using hxnotA'
                  have hiff_mem : x ∈ st.I ∆ p.toFinset ↔ x ∈ st.I := by
                    simp [Finset.mem_symmDiff, List.mem_toFinset, hxp]
                  rcases hinv.hdead k hk x hxV hdx hxnotA hxnotstk with
                    hpar | ⟨hk0, hnsrc⟩ | ⟨hkL, hnsink⟩ | ⟨hlt, hno⟩
                  · left; simpa [hiff_mem] using hpar
                  · right; left; exact ⟨hk0, fun hs ↦ hnsrc (haug.2.2.1 x hs)⟩
                  · right; right; left; exact ⟨hkL, fun hs ↦ hnsink (haug.2.2.2.1 x hs)⟩
                  · right; right; right
                    refine ⟨hlt, fun v hvV hdv harc' ↦ ⟨fun hvA' ↦ ?_, List.not_mem_nil⟩⟩
                    have hdead_or := haug.2.2.2.2 x v k hlt hxp hdx hdv harc'
                    rcases hdead_or with harc_old | harc_p
                    · exact (hno v hvV hdv harc_old).1 (hA'_sub_A _ v hvA')
                    · have hk1_lt : k + 1 < p.length := hl.hlen.symm ▸ Nat.add_lt_add_right hlt 1
                      have hp_mem :
                          p[k + 1]'hk1_lt ∈ st.A (k + 1) ∨ p[k + 1]'hk1_lt ∈ st.stk := by
                        by_cases hk1L : k + 1 = L
                        · left
                          have hget : p[k + 1]'hk1_lt = w := by simp [p, hk1L, ← hjL_eq, j]
                          rw [hget, hk1L, ← hjL_eq]; exact hw_spec.1
                        · right
                          have hk1_stk : k + 1 < st.stk.reverse.length := by
                            rw [hstk, List.length_reverse, List.length_cons]; omega
                          have hget : p[k + 1]'hk1_lt = st.stk.reverse[k + 1]'hk1_stk := by
                            have hqeq : p = st.stk.reverse ++ [w] := by simp [p, hstk]
                            simp only [hqeq, List.getElem_append_left hk1_stk]
                          rw [hget]; exact List.mem_reverse.mp (List.getElem_mem hk1_stk)
                      have hpV : p[k + 1]'hk1_lt ∈ V :=
                        hl.hwalk.2.2.2.1 _ (List.getElem_mem hk1_lt)
                      have h1 := hno (p[k + 1]'hk1_lt) hpV (hl.hdist (k + 1) hk1_lt) harc_p
                      exact hp_mem.elim h1.1 h1.2
            · unfold dfsPot; rw [hstk]; dsimp only [List.length_nil, List.length_cons]
              dsimp only [A'] at hsum_drop; omega
            · unfold dfsPot; rw [hstk]; dsimp only [List.length_nil, List.length_cons]
              dsimp only [A'] at hsum_drop
              have hdrop : (2 * ∑ x ∈ Finset.range (L + 1), (A' x).length + 0) + 3 ≤
                  2 * ∑ x ∈ Finset.range (L + 1), (st.A x).length + (rest.length + 1) := by
                dsimp only [A']; omega
              dsimp only [A'] at hdrop
              nlinarith
          · -- `w ∉ X₂(st.I)`: discard `w`, keep `stk` unchanged.
            simp only [Bool.eq_false_iff.mpr hr₂, Bool.false_eq_true, ↓reduceIte,
              FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
            have hw_nsink : ¬ IsExchSink M₂ V st.I w := fun hs ↦ hr₂ (hsink_iff.mpr hs)
            refine ⟨?_, ?_, ?_⟩
            · refine ⟨hinv.hpot, hinv.hcard, hA'_nd,
                fun k hk x hx ↦ hinv.hA_sub k hk x (hA'_sub_A k x hx),
                fun k hk x hx ↦ hinv.hA_par k hk x (hA'_sub_A k x hx),
                fun k hk x hx ↦ hinv.hA_disj k hk x (hA'_sub_A k x hx),
                hinv.hstk_len, hinv.hstk_path, ?_⟩
              intro k hk x hxV hdx hxnotA' hxnotstk
              by_cases hxw : x = w
              · subst hxw; right; right; left
                have hkL : k = L := by
                  have := Option.some.inj (hdx.symm.trans hdw); omega
                exact ⟨hkL, hw_nsink⟩
              · have hxnotA : x ∉ st.A k := by
                  by_cases hkj : k = j + 1
                  · subst hkj; intro hm
                    exact hxnotA' (by
                      simp only [Function.update_self]
                      exact (List.mem_erase_of_ne hxw).mpr hm)
                  · simpa [A', hkj] using hxnotA'
                rcases hinv.hdead k hk x hxV hdx hxnotA hxnotstk with h | h | h | ⟨hlt, hno⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr ⟨hlt, fun v hvV hdv harc' ↦
                    ⟨fun hm ↦ (hno v hvV hdv harc').1 (hA'_sub_A _ v hm),
                     (hno v hvV hdv harc').2⟩⟩))
            · unfold dfsPot; rw [hstk]; dsimp only
              dsimp only [A'] at hsum_drop; omega
            · unfold dfsPot; rw [hstk]; dsimp only
              dsimp only [A'] at hsum_drop
              have hdrop : (2 * ∑ x ∈ Finset.range (L + 1), (A' x).length + (rest.length + 1)) + 2 =
                  2 * ∑ x ∈ Finset.range (L + 1), (st.A x).length + (rest.length + 1) := by
                dsimp only [A']; omega
              dsimp only [A'] at hdrop
              nlinarith
        · -- `j + 1 < L`: push `w` onto `stk`.
          simp only [show (j + 1 == L) = false from beq_false_of_ne hjL_eq, Bool.false_eq_true,
            ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨hinv.hpot, hinv.hcard, hA'_nd,
              fun k hk x hx ↦ hinv.hA_sub k hk x (hA'_sub_A k x hx),
              fun k hk x hx ↦ hinv.hA_par k hk x (hA'_sub_A k x hx),
              fun k hk x hx hmem ↦ ?_, by simp; omega,
              fun _ ↦ stk_extend_path hinv hstk hwV hdw harc, ?_⟩
            · rcases List.mem_cons.mp hmem with rfl | hmem_old
              · have hk1 : k = j + 1 :=
                  Option.some.inj ((hinv.hA_sub k hk x (hA'_sub_A k x hx)).2.symm.trans hdw)
                subst hk1
                exact (hinv.hA_nd (j + 1) (by omega)).not_mem_erase (by simpa [A'] using hx)
              · exact hinv.hA_disj k hk x (hA'_sub_A k x hx) (hstk ▸ hmem_old)
            · intro k hk x hxV hdx hxnotA' hxnotstk'
              have hxw : x ≠ w := fun h ↦ hxnotstk' (h ▸ List.mem_cons_self)
              have hxnotstk : x ∉ st.stk := fun hm ↦ hxnotstk' (List.mem_cons_of_mem w (hstk ▸ hm))
              have hxnotA : x ∉ st.A k := by
                by_cases hkj : k = j + 1
                · subst hkj; intro hm
                  exact hxnotA' (by
                    simp only [Function.update_self]
                    exact (List.mem_erase_of_ne hxw).mpr hm)
                · simpa [A', hkj] using hxnotA'
              rcases hinv.hdead k hk x hxV hdx hxnotA hxnotstk with h | h | h | ⟨hlt, hno⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · refine Or.inr (Or.inr (Or.inr ⟨hlt, fun v hvV hdv harc' ↦ ?_⟩))
                have h1 := hno v hvV hdv harc'
                refine ⟨fun hm ↦ h1.1 (hA'_sub_A _ v hm), fun hm ↦ ?_⟩
                rcases List.mem_cons.mp hm with rfl | hm_old
                · have hk1 : k + 1 = j + 1 := Option.some.inj (hdv.symm.trans hdw)
                  exact h1.1 (hk1 ▸ hw_spec.1)
                · exact h1.2 (hstk ▸ hm_old)
          · unfold dfsPot; rw [hstk]; dsimp only [List.length_cons]
            dsimp only [A'] at hsum_drop; omega
          · unfold dfsPot; rw [hstk]; dsimp only [List.length_cons]
            dsimp only [A'] at hsum_drop
            have hdrop :
                (2 * ∑ x ∈ Finset.range (L + 1), (A' x).length + (rest.length + 1 + 1)) + 1 =
                2 * ∑ x ∈ Finset.range (L + 1), (st.A x).length + (rest.length + 1) := by
              dsimp only [A']; omega
            dsimp only [A'] at hdrop
            nlinarith

private theorem dfsLoop_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {V : Finset α} (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    {dist : α → Option ℕ} {L : ℕ} (hLeven : L % 2 = 0) {I₀ : Finset α} :
    ∀ fuel : ℕ, ∀ st : DfsState α, DfsInv M₁ M₂ V dist L I₀ st → dfsPot L st < fuel →
      let stEnd := (dfsLoop L fuel st).eval oracle
      DfsInv M₁ M₂ V dist L I₀ stEnd ∧
      stEnd.stk = [] ∧ stEnd.A 0 = [] ∧
      (dfsLoop L fuel st).countQueries oracle ≤ dfsPot L st * (Nat.log 2 V.card + 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro st hinv hlt
    by_cases hdone : (st.stk.isEmpty && (st.A 0).isEmpty) = true
    · simp only [dfsLoop, hdone, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure]
      rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at hdone
      exact ⟨hinv, hdone.1, hdone.2, Nat.zero_le _⟩
    · simp only [dfsLoop, Bool.eq_false_iff.mpr hdone, Bool.false_eq_true, ↓reduceIte,
        FreeM.eval_bind, FreeM.countQueries_bind]
      obtain ⟨hinv', hpot_lt, hq_step⟩ := dfsStep_spec hM₁ hM₂ hV₁ hV₂ hLeven st hinv hdone
      obtain ⟨hinv_end, hstk_end, hA0_end, hq_rest⟩ := ih _ hinv' (by omega)
      exact ⟨hinv_end, hstk_end, hA0_end, by omega⟩

private lemma isExchAugWalk_length_odd {M₁ M₂ : Matroid α} {V I : Finset α} {p : List α}
    (hp : IsExchAugWalk M₁ M₂ V I p) : p.length % 2 = 1 := by
  obtain ⟨hne, hsrc, hsink, -, hchain⟩ := hp
  have hpar : ∀ i (hi : i < p.length), i % 2 = 0 ↔ p[i]'hi ∉ I := by
    intro i; induction i with
    | zero =>
      intro hi; rw [show p[0]'hi = p.head hne from (List.head_eq_getElem hne).symm]
      exact ⟨fun _ ↦ (Finset.mem_sdiff.mp hsrc.1).2, fun _ ↦ rfl⟩
    | succ i ih =>
      intro hi; have hi' : i < p.length := Nat.lt_of_succ_lt hi
      have harc := List.isChain_iff_getElem.mp hchain i hi
      have hprev := ih hi'
      rcases harc with ⟨huI, hvVI, -⟩ | ⟨huVI, hvI, -⟩
      · have : i % 2 ≠ 0 := fun h0 ↦ hprev.mp h0 huI
        exact ⟨fun _ ↦ (Finset.mem_sdiff.mp hvVI).2, fun _ ↦ by omega⟩
      · have : i % 2 = 0 := hprev.mpr (Finset.mem_sdiff.mp huVI).2
        exact ⟨fun h0 ↦ by omega, fun hnot ↦ absurd hvI hnot⟩
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hlast : p[p.length - 1]'(by omega) = p.getLast hne := (List.getLast_eq_getElem hne).symm
  have hnotI : p[p.length - 1]'(by omega) ∉ I := hlast ▸ (Finset.mem_sdiff.mp hsink.1).2
  have hev := (hpar (p.length - 1) (by omega)).mpr hnotI
  omega

private lemma isLayeredAugPath_of_length_eq {M₁ M₂ : Matroid α} {V : Finset α}
    {dist : α → Option ℕ} {L : ℕ} {I : Finset α} {p : List α}
    (hpot : LayerPot M₁ M₂ V dist L I) (hp : IsExchAugWalk M₁ M₂ V I p) (hlen : p.length = L + 1) :
    IsLayeredAugPath M₁ M₂ V dist L I p := by
  obtain ⟨hne, hsrc, hsink, -, hchain⟩ := id hp
  have hle : ∀ i (hi : i < p.length), ∃ d, dist (p[i]'hi) = some d ∧ d ≤ i := by
    intro i; induction i with
    | zero =>
      intro hi
      rw [show p[0]'hi = p.head hne from (List.head_eq_getElem hne).symm]
      exact ⟨0, hpot.hsrc _ hsrc, le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨d, hd, hdle⟩ := ih (Nat.lt_of_succ_lt hi)
      obtain ⟨d', hd', hd'le⟩ := hpot.harc _ _ d (List.isChain_iff_getElem.mp hchain i hi) hd
      exact ⟨d', hd', by omega⟩
  have hdiff : ∀ k i (hi : i + k < p.length) d,
      dist (p[i]'(by omega)) = some d →
      ∃ d', dist (p[i + k]'hi) = some d' ∧ d' ≤ d + k := by
    intro k; induction k with
    | zero => intro i hi d hd; exact ⟨d, hd, le_rfl⟩
    | succ k ih =>
      intro i hi d hd
      obtain ⟨dm, hdm, hdmle⟩ := ih i (by omega) d hd
      have harc := List.isChain_iff_getElem.mp hchain (i + k) hi
      obtain ⟨d', hd', hd'le⟩ := hpot.harc _ _ dm harc hdm
      exact ⟨d', hd', by omega⟩
  refine ⟨hp, hlen, fun i hi ↦ ?_⟩
  obtain ⟨di, hdi, hdile⟩ := hle i hi
  have hiL : i + (L - i) < p.length := by omega
  obtain ⟨dL, hdL, hdLle⟩ := hdiff (L - i) i hiL di hdi
  have hgetL : p[i + (L - i)]'hiL = p.getLast hne := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  have hLle : L ≤ dL := hpot.hsink (p.getLast hne) hsink dL (hgetL ▸ hdL)
  have hdieq : di = i := by omega
  rwa [hdieq] at hdi

private lemma no_layeredAugPath_of_done {M₁ M₂ : Matroid α} {V : Finset α}
    {dist : α → Option ℕ} {L : ℕ} {I₀ : Finset α} {st : DfsState α}
    (hinv : DfsInv M₁ M₂ V dist L I₀ st) (hstk : st.stk = []) (hA0 : st.A 0 = []) :
    ¬ ∃ p : List α, IsLayeredAugPath M₁ M₂ V dist L st.I p := by
  rintro ⟨p, hl⟩
  obtain ⟨⟨hne, hsrc, hsink, hwalk⟩, hlen, hdist⟩ := hl
  have hpar : ∀ i (hi : i < p.length), i % 2 = 0 ↔ p[i]'hi ∉ st.I := by
    intro i; induction i with
    | zero =>
      intro hi; rw [show p[0]'hi = p.head hne from (List.head_eq_getElem hne).symm]
      exact ⟨fun _ ↦ (Finset.mem_sdiff.mp hsrc.1).2, fun _ ↦ rfl⟩
    | succ i ih =>
      intro hi; have hi' : i < p.length := Nat.lt_of_succ_lt hi
      have harc := List.isChain_iff_getElem.mp hwalk.2 i hi
      have hprev := ih hi'
      rcases harc with ⟨huI, hvVI, -⟩ | ⟨huVI, hvI, -⟩
      · have : i % 2 ≠ 0 := fun h0 ↦ hprev.mp h0 huI
        exact ⟨fun _ ↦ (Finset.mem_sdiff.mp hvVI).2, fun _ ↦ by omega⟩
      · have : i % 2 = 0 := hprev.mpr (Finset.mem_sdiff.mp huVI).2
        exact ⟨fun h0 ↦ by omega, fun hnot ↦ absurd hvI hnot⟩
  have hall_dead : ∀ i (hi : i ≤ L), p[i]'(by omega) ∉ st.A i := by
    intro i; induction i with
    | zero => intro _; rw [hA0]; exact List.not_mem_nil
    | succ i ih =>
      intro hiL
      have hi' : i ≤ L := by omega
      have hpi_dead := ih hi'
      have hpiV : p[i]'(by omega) ∈ V := hwalk.1 _ (List.getElem_mem (by omega))
      have hd := hinv.hdead i hi' (p[i]'(by omega)) hpiV (hdist i (by omega)) hpi_dead
        (by rw [hstk]; exact List.not_mem_nil)
      rcases hd with hnp | ⟨hi0, hnsrc⟩ | ⟨hiL', -⟩ | ⟨-, hno⟩
      · exact absurd (hpar i (by omega)) hnp
      · subst hi0
        have hhead : p[0]'(by omega) = p.head hne := (List.head_eq_getElem hne).symm
        exact absurd (hhead ▸ hsrc) hnsrc
      · omega
      · have harc := List.isChain_iff_getElem.mp hwalk.2 i (by omega)
        have hpi1V : p[i + 1]'(by omega) ∈ V := hwalk.1 _ (List.getElem_mem (by omega))
        exact (hno (p[i + 1]'(by omega)) hpi1V (hdist (i + 1) (by omega)) harc).1
  have hpL_dead := hall_dead L le_rfl
  have hpLV : p[L]'(by omega) ∈ V := hwalk.1 _ (List.getElem_mem (by omega))
  have hdL := hinv.hdead L le_rfl (p[L]'(by omega)) hpLV (hdist L (by omega)) hpL_dead
    (by rw [hstk]; exact List.not_mem_nil)
  have hlast : p[L]'(by omega) = p.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
  rcases hdL with hnp | ⟨hL0, hnsrc⟩ | ⟨-, hnsink⟩ | ⟨hlt, -⟩
  · exact absurd (hpar L (by omega)) hnp
  · subst hL0
    have hhead : p[0]'(by omega) = p.head hne := (List.head_eq_getElem hne).symm
    exact absurd (hhead ▸ hsrc) hnsrc
  · exact absurd (hlast ▸ hsink) hnsink
  · omega

/-- **Specification of `blockingFlowProg`**: given a valid BFS distance labeling `dist` with even
minimum sink distance `L`, `blockingFlowProg` returns a common independent set `I' ⊆ V` preserving
`LayerPot`, strictly growing `|I|` whenever a length-`(L + 1)` augmenting walk existed, forcing
every remaining augmenting walk to have length `≥ L + 3`, and using at most
`2 * vs.length * (Nat.log 2 vs.length + 1)` rank queries. -/
theorem blockingFlowProg_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {vs : List α} {I : Finset α} {dist : α → Option ℕ} {L : ℕ}
    (hnd : vs.Nodup) (hV₁ : M₁.E = (vs.toFinset : Set α)) (hV₂ : M₂.E = (vs.toFinset : Set α))
    (hIV : I ⊆ vs.toFinset) (hI : IsCommonIndep M₁ M₂ I)
    (hb : BfsValid M₁ M₂ vs.toFinset I dist) (hLeven : L % 2 = 0)
    (hmin : ∀ t, IsExchSink M₂ vs.toFinset I t → ∀ k, dist t = some k → L ≤ k) :
    let I' := (blockingFlowProg vs dist L I).eval oracle
    I' ⊆ vs.toFinset ∧
    IsCommonIndep M₁ M₂ I' ∧
    (I' = I ∨ I.card < I'.card) ∧
    (∀ p : List α, IsExchAugWalk M₁ M₂ vs.toFinset I' p → L + 3 ≤ p.length) ∧
    (blockingFlowProg vs dist L I).countQueries oracle ≤
      2 * vs.length * (Nat.log 2 vs.length + 1) := by
  set V := vs.toFinset
  have hVcard : V.card = vs.length := List.toFinset_card_of_nodup hnd
  have hb' := bfsValid_iff.mp hb
  let st₀ : DfsState α :=
    { I := I
      A := fun j ↦ vs.filter (fun x ↦ decide (dist x = some j))
      stk := [] }
  have hinv₀ : DfsInv M₁ M₂ V dist L I st₀ := by
    refine ⟨LayerPot.of_bfsValid hIV hI hb hmin, Or.inl rfl,
      fun j _ ↦ hnd.filter _,
      fun j _ x hx ↦ ?_, fun j _ x hx ↦ ?_,
      fun _ _ _ _ ↦ List.not_mem_nil, Nat.zero_le L, fun h ↦ absurd rfl h, ?_⟩
    · simp only [st₀, List.mem_filter, decide_eq_true_eq] at hx
      exact ⟨List.mem_toFinset.mpr hx.1, hx.2⟩
    · simp only [st₀, List.mem_filter, decide_eq_true_eq] at hx
      exact (hb'.2.1 x j hx.2).2.1
    · intro j _ x hxV hdx hxnotA _
      exfalso; apply hxnotA
      simp only [st₀, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_toFinset.mp hxV, hdx⟩
  have hsum_le : (∑ j ∈ Finset.range (L + 1), (st₀.A j).length) ≤ vs.length := by
    have hdisj : Set.PairwiseDisjoint ((Finset.range (L + 1) : Finset ℕ) : Set ℕ)
        (fun j ↦ (st₀.A j).toFinset) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      have h1 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hxi)).2
      have h2 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hxj)).2
      exact hij (Option.some.inj (h1.symm.trans h2))
    have hsub : (Finset.range (L + 1)).biUnion (fun j ↦ (st₀.A j).toFinset) ⊆ V := by
      intro x hx
      obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
      exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hxj)).1
    calc ∑ j ∈ Finset.range (L + 1), (st₀.A j).length
        = ∑ j ∈ Finset.range (L + 1), (st₀.A j).toFinset.card :=
          Finset.sum_congr rfl fun j hj ↦
            (List.toFinset_card_of_nodup
              (hinv₀.hA_nd j (by have := Finset.mem_range.mp hj; omega))).symm
      _ = ((Finset.range (L + 1)).biUnion (fun j ↦ (st₀.A j).toFinset)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ V.card := Finset.card_le_card hsub
      _ = vs.length := hVcard
  have hpot₀ : dfsPot L st₀ ≤ 2 * vs.length := by
    unfold dfsPot; rw [show st₀.stk = [] from rfl, List.length_nil, add_zero]; omega
  obtain ⟨hinv_end, hstk_end, hA0_end, hq_end⟩ :=
    dfsLoop_spec hM₁ hM₂ hV₁ hV₂ hLeven (2 * vs.length + 1) st₀ hinv₀ (by omega)
  simp only [blockingFlowProg, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, add_zero]
  refine ⟨hinv_end.hpot.hIsub, hinv_end.hpot.hIind, hinv_end.hcard, ?_, ?_⟩
  · intro p hp
    have hge : L + 1 ≤ p.length := hinv_end.hpot.augWalk_length_ge hp
    have hodd : p.length % 2 = 1 := isExchAugWalk_length_odd hp
    have hne : p.length ≠ L + 1 := fun heq ↦
      no_layeredAugPath_of_done hinv_end hstk_end hA0_end
        ⟨p, isLayeredAugPath_of_length_eq hinv_end.hpot hp heq⟩
    omega
  · rw [hVcard] at hq_end
    exact le_trans hq_end (Nat.mul_le_mul_right _ hpot₀)

end BlockingFlowProof

section UnweightedMainProof

variable {α : Type} [DecidableEq α]

/-- Remaining blocking-flow phase potential from current set `I` with even augmenting-walk distance
lower bound `dLb` relative to optimal common independent set cardinality `r`. -/
private def phaseRem (r : ℕ) (I : Finset α) (dLb : ℕ) : ℕ :=
  let K := Nat.sqrt r + 1
  if dLb < 2 * K then (K - dLb / 2) + K
  else if dLb = 2 * K then K
  else r - I.card

private theorem unweightedMILoop_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {vs : List α} (hnd : vs.Nodup)
    (hV₁ : M₁.E = (vs.toFinset : Set α)) (hV₂ : M₂.E = (vs.toFinset : Set α))
    {Jopt : Finset α} (hJmax : IsMaxCommonIndep M₁ M₂ vs.toFinset Jopt) :
    ∀ fuel : ℕ, ∀ I : Finset α, ∀ dLb : ℕ,
      I ⊆ vs.toFinset → IsCommonIndep M₁ M₂ I →
      dLb % 2 = 0 →
      (∀ p : List α, IsExchAugWalk M₁ M₂ vs.toFinset I p → dLb + 1 ≤ p.length) →
      Jopt.card - I.card < fuel →
      let Iend := (unweightedMILoop vs fuel I).eval oracle
      IsMaxCommonIndep M₁ M₂ vs.toFinset Iend ∧
      Iend.card = Jopt.card ∧
      (unweightedMILoop vs fuel I).countQueries oracle ≤
        (6 * phaseRem Jopt.card I dLb + 4) * vs.length * (Nat.log 2 vs.length + 1) := by
  set V := vs.toFinset
  set r := Jopt.card
  set K := Nat.sqrt r + 1
  have hr_lt_KK : r < K * K := Nat.lt_succ_sqrt r
  have hI_le_r : ∀ I : Finset α, I ⊆ V → IsCommonIndep M₁ M₂ I → I.card ≤ r :=
    fun I hIV hI ↦ hJmax.2.2 I hIV hI
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro I dLb hIV hI hdeven hdlb hfuel
    have hbfs := unweightedBfsProg_spec hM₁ hM₂ hnd hV₁ hV₂ hI hIV
    set res := (unweightedBfsProg vs I).eval oracle
    simp only [unweightedMILoop, FreeM.eval_bind, FreeM.countQueries_bind]
    cases hmd : res.2.2.2 with
    | none =>
      have hno : ¬ ∃ p : List α, IsExchAugWalk M₁ M₂ V I p := by
        have := hbfs.2.2.2.2.2.1; rw [hmd] at this; exact this
      obtain ⟨U, -, heq⟩ := exists_separator_of_not_exists_exchAugWalk hIV hI hno
      have hmax : IsMaxCommonIndep M₁ M₂ V I :=
        isMaxCommonIndep_of_card_eq_eRk_add_eRk hIV hI heq
      have hcard_eq : I.card = r :=
        le_antisymm (hJmax.2.2 I hIV hI) (hmax.2.2 Jopt hJmax.1 hJmax.2.1)
      simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
      refine ⟨hmax, hcard_eq, ?_⟩
      have hq_bfs : (unweightedBfsProg vs I).countQueries oracle ≤
          4 * vs.length * (Nat.log 2 vs.length + 1) := hbfs.2.2.2.2.2.2
      exact le_trans hq_bfs (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by omega : 4 ≤ 6 * phaseRem r I dLb + 4)))
    | some d =>
      have hd_spec := hbfs.2.2.2.2.2.1
      rw [hmd] at hd_spec
      obtain ⟨hd_even, ⟨p₀, hp₀, hp₀_len⟩, -, hmin_d⟩ := hd_spec
      have hdlb_le_d : dLb ≤ d := by have := hdlb p₀ hp₀; omega
      have hbf := blockingFlowProg_spec hM₁ hM₂ hnd hV₁ hV₂ hIV hI hbfs.2.2.2.2.1 hd_even hmin_d
      set I' := (blockingFlowProg vs res.2.2.1 d I).eval oracle
      have hI'_gt : I.card < I'.card := by
        rcases hbf.2.2.1 with heq | hlt
        · exfalso; have := hbf.2.2.2.1 p₀ (heq ▸ hp₀); omega
        · exact hlt
      have hI'_le_r : I'.card ≤ r := hI_le_r I' hbf.1 hbf.2.1
      have hI_le : I.card ≤ r := hI_le_r I hIV hI
      have hrem_drop : phaseRem r I' (d + 2) + 1 ≤ phaseRem r I dLb := by
        unfold phaseRem
        change (if d + 2 < 2 * K then (K - (d + 2) / 2) + K
          else if d + 2 = 2 * K then K else r - I'.card) + 1 ≤
          if dLb < 2 * K then (K - dLb / 2) + K
          else if dLb = 2 * K then K else r - I.card
        by_cases h1 : d + 2 < 2 * K
        · have hlb : dLb < 2 * K := by omega
          simp only [h1, hlb, ↓reduceIte]; omega
        · by_cases h2 : d + 2 = 2 * K
          · have hlb : dLb < 2 * K := by omega
            simp only [h1, hlb, ↓reduceIte]; simp only [h2, ↓reduceIte]; omega
          · -- `2 * K ≤ d`: apply `cunningham_gap_bound` to `I` and `Jopt`!
            have h2K_le_d : 2 * K ≤ d := by omega
            have hgap := cunningham_gap_bound hV₁ hV₂ hIV hI hJmax.1 hJmax.2.1
              hbfs.2.2.2.2.1 (fun t ht k hk ↦ le_trans h2K_le_d (hmin_d t ht k hk))
            have hgap_lt : r - I.card < K := by
              by_contra hge; push Not at hge
              have hmul : K * K ≤ K * (r - I.card) := Nat.mul_le_mul_left K hge
              have : K * K ≤ r := le_trans (le_trans hmul hgap) hI_le
              omega
            simp only [h1, h2, ↓reduceIte]
            split_ifs <;> omega
      obtain ⟨hmax_end, hcard_end, hq_rec⟩ :=
        ih I' (d + 2) hbf.1 hbf.2.1 (by omega) hbf.2.2.2.1 (by omega)
      simp only [FreeM.eval_bind, FreeM.countQueries_bind]
      refine ⟨hmax_end, hcard_end, ?_⟩
      have hq1 : (unweightedBfsProg vs I).countQueries oracle ≤
          4 * vs.length * (Nat.log 2 vs.length + 1) := hbfs.2.2.2.2.2.2
      have hq2 : (blockingFlowProg vs res.2.2.1 d I).countQueries oracle ≤
          2 * vs.length * (Nat.log 2 vs.length + 1) := hbf.2.2.2.2
      have hcomb : (6 * phaseRem r I' (d + 2) + 4) * vs.length * (Nat.log 2 vs.length + 1) +
          6 * vs.length * (Nat.log 2 vs.length + 1) ≤
          (6 * phaseRem r I dLb + 4) * vs.length * (Nat.log 2 vs.length + 1) := by
        have hstep : 6 * phaseRem r I' (d + 2) + 4 + 6 ≤ 6 * phaseRem r I dLb + 4 := by omega
        calc (6 * phaseRem r I' (d + 2) + 4) * vs.length * (Nat.log 2 vs.length + 1) +
              6 * vs.length * (Nat.log 2 vs.length + 1)
            = (6 * phaseRem r I' (d + 2) + 4 + 6) * vs.length * (Nat.log 2 vs.length + 1) := by ring
          _ ≤ (6 * phaseRem r I dLb + 4) * vs.length * (Nat.log 2 vs.length + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep)
      have h42 : 4 * vs.length * (Nat.log 2 vs.length + 1) +
          2 * vs.length * (Nat.log 2 vs.length + 1) =
          6 * vs.length * (Nat.log 2 vs.length + 1) := by ring
      change (unweightedBfsProg vs I).countQueries oracle +
          ((blockingFlowProg vs res.2.2.1 d I).countQueries oracle +
            (unweightedMILoop vs fuel I').countQueries oracle) ≤ _
      omega

/-- **Unweighted Rank-Oracle Matroid Intersection Theorem (Chakrabarty et al. 2019, cited in
Section 2 of `arXiv:2212.00508`, `main.tex:303`)**: `unweightedMatroidIntersectionProg vs` returns
a maximum common independent set `I ⊆ vs.toFinset` of `(M₁, M₂)` using at most
`16 * vs.length * (Nat.sqrt I.card + 1) * (Nat.log 2 vs.length + 1)` rank queries. -/
theorem unweighted_matroid_intersection_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {vs : List α} (hnd : vs.Nodup)
    (hV₁ : M₁.E = (vs.toFinset : Set α)) (hV₂ : M₂.E = (vs.toFinset : Set α)) :
    let I := (unweightedMatroidIntersectionProg vs).eval oracle
    IsMaxCommonIndep M₁ M₂ vs.toFinset I ∧
    (unweightedMatroidIntersectionProg vs).countQueries oracle ≤
      16 * vs.length * (Nat.sqrt I.card + 1) * (Nat.log 2 vs.length + 1) := by
  obtain ⟨Jopt, -, -, hJmax, -⟩ := exists_commonIndep_card_eq_eRk_add_eRk M₁ M₂ vs.toFinset
  have hJle : Jopt.card ≤ vs.length := by
    rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_card hJmax.1
  obtain ⟨hmax, hcard, hq⟩ := unweightedMILoop_spec hM₁ hM₂ hnd hV₁ hV₂ hJmax (vs.length + 1) ∅ 0
    (Finset.empty_subset _) (isCommonIndep_empty M₁ M₂) rfl
    (fun p hp ↦ List.length_pos_iff.mpr hp.1) (by omega)
  refine ⟨hmax, ?_⟩
  have hrem0 : phaseRem Jopt.card (∅ : Finset α) 0 = 2 * (Nat.sqrt Jopt.card + 1) := by
    unfold phaseRem; simp; omega
  rw [hrem0] at hq
  rw [unweightedMatroidIntersectionProg, hcard]
  have h16 : 6 * (2 * (Nat.sqrt Jopt.card + 1)) + 4 ≤ 16 * (Nat.sqrt Jopt.card + 1) := by omega
  calc (unweightedMILoop vs (vs.length + 1) ∅).countQueries oracle
      ≤ (6 * (2 * (Nat.sqrt Jopt.card + 1)) + 4) * vs.length * (Nat.log 2 vs.length + 1) := hq
    _ ≤ (16 * (Nat.sqrt Jopt.card + 1)) * vs.length * (Nat.log 2 vs.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h16)
    _ = 16 * vs.length * (Nat.sqrt Jopt.card + 1) * (Nat.log 2 vs.length + 1) := by ring

end UnweightedMainProof

end Papers.arxiv_2212_00508
