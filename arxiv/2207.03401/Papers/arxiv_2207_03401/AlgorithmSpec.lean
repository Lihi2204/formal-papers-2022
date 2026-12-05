module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03401.Defs
public import Mathlib.Basic.Real.Basic
import Papers.arxiv_2207_03401.StronglyBiconnectedComponents
import Papers.arxiv_2207_03401.MinimalTwoEdgeConnected

/-!
# Algorithm 2.2 Specification, Correctness (Lemma 2.3), and Approximation Ratio (Theorem 2.5)

This file formalizes Algorithm 2.2 of
`arXiv:2207.03401` as a relational trace `Algo22Trace`, and establishes:

* **Lemma 2.3**: Every output of Algorithm 2.2 is a `2`-edge-strongly biconnected spanning
  subgraph of the input digraph `G`.
* **Theorem 2.5**: Let `i = bBridgeCount H` be the number of b-bridges in the initial minimal
  `2`-edge-connected spanning subgraph `H`. Then the output `G_out` has at most
  `i * (n - 1) + 5 * n` edges (and also at most `bBridgeCount G_mid * (n - 1) + 5 * n` edges),
  yielding the approximation ratio `(5 + i) / 2`.

## Main definitions

* `AugmentToBiconnected`: relational specification of the first while loop (lines 8–13).
* `AugmentForBridge`: relational specification of the inner while loop for one b-bridge
  (lines 16–20).
* `AugmentBBridges`: relational specification of the outer loop over b-bridges (lines 15–20).
* `Algo22Trace`: complete trace specification of Algorithm 2.2 (lines 1–21).

## Main results

* `Algo22Trace.output_isTwoEdgeStronglyBiconnected`: **Lemma 2.3**.
* `exists_algo22Trace`: every finite `2`-edge-strongly biconnected digraph admits a valid trace.
* `Algo22Trace.arcCount_le_mid_bBridgeCount`: edge bound in terms of `bBridgeCount G_mid`.
* `Algo22Trace.arcCount_le_bBridgeCount`: **Theorem 2.5** (`|E_{2e}| ≤ i * (n - 1) + 5 * n`).
* `Algo22Trace.approx_factor` and `Algo22Trace.approx_factor_real`: approximation ratio
  `(5 + i) / 2`.

## References

* Raed Jaberi, *Minimum 2-edge strongly biconnected spanning directed subgraph problem*,
  arXiv:2207.03401 (2022), Section 2.
-/

open TauCeti

namespace Papers.arxiv_2207_03401

public section

universe u

variable {V : Type u}

section Phase1

/-- Relational specification of lines 8–13 of Algorithm 2.2: starting from `cur`, repeatedly pick
an arc `(v, w) ∈ E(G) \ E(cur)` whose endpoints do not belong to the same strongly biconnected
component of `cur`, and add `(v, w)` until `cur.toSimpleGraphInclusive` is biconnected. -/
inductive AugmentToBiconnected (G : Digraph V) : Digraph V → Digraph V → Prop
  | done {cur : Digraph V} (hbc : IsBiconnected cur.toSimpleGraphInclusive) :
      AugmentToBiconnected G cur cur
  | step {cur final : Digraph V}
      (hnotbc : ¬ IsBiconnected cur.toSimpleGraphInclusive)
      {v w : V} (hG : G.Adj v w) (hnot : ¬ cur.Adj v w)
      (hnotSame : ¬ ∃ B : Set V, IsStronglyBiconnectedComponent cur B ∧ v ∈ B ∧ w ∈ B)
      (hrest : AugmentToBiconnected G (addEdge cur (v, w)) final) :
      AugmentToBiconnected G cur final

/-- Phase 1 only adds edges. -/
theorem AugmentToBiconnected.le {G cur final : Digraph V}
    (h : AugmentToBiconnected G cur final) : cur ≤ final := by
  induction h with
  | done _ => exact le_rfl
  | step _ _ _ _ _ ih => exact (le_addEdge _ _).trans ih

/-- Phase 1 stays inside the ambient digraph `G`. -/
theorem AugmentToBiconnected.le_ambient {G cur final : Digraph V}
    (h : AugmentToBiconnected G cur final) (hcur : cur ≤ G) : final ≤ G := by
  induction h with
  | done _ => exact hcur
  | step _ hG _ _ _ ih => exact ih (addEdge_le hcur hG)

/-- The output of Phase 1 has a biconnected underlying graph. -/
theorem AugmentToBiconnected.isBiconnected {G cur final : Digraph V}
    (h : AugmentToBiconnected G cur final) : IsBiconnected final.toSimpleGraphInclusive := by
  induction h with
  | done hbc => exact hbc
  | step _ _ _ _ _ ih => exact ih

/-- If `cur` already has a biconnected underlying graph, Phase 1 terminates immediately. -/
theorem AugmentToBiconnected.eq_of_isBiconnected {G cur final : Digraph V}
    (h : AugmentToBiconnected G cur final) (hbc : IsBiconnected cur.toSimpleGraphInclusive) :
    final = cur := by
  cases h with
  | done _ => rfl
  | step hnotbc _ _ _ _ => exact absurd hbc hnotbc

/-- Phase 1 adds at most `sbcCount cur - 1` edges (by Lemma 2.1). -/
theorem AugmentToBiconnected.arcCount_le_add_sbcCount [Finite V] {G cur final : Digraph V}
    (h : AugmentToBiconnected G cur final) (hsc : IsStronglyConnected cur) :
    arcCount final ≤ arcCount cur + (sbcCount cur - 1) := by
  induction h with
  | done _ => exact Nat.le_add_right _ _
  | @step cur final _ v w _ hnot hnotSame _ ih =>
    have hne : Nonempty V := ⟨v⟩
    have hsc' : IsStronglyConnected (addEdge cur (v, w)) := hsc.mono (le_addEdge cur (v, w))
    have hlt : sbcCount (addEdge cur (v, w)) < sbcCount cur := sbcCount_addEdge_lt hsc hnotSame
    have hpos : 1 ≤ sbcCount (addEdge cur (v, w)) := one_le_sbcCount hsc'
    have harc : arcCount (addEdge cur (v, w)) = arcCount cur + 1 :=
      arcCount_addEdge_of_not_adj hnot
    have hih := ih hsc'
    omega

/-- Phase 1 adds at most `|V| - 1` edges. -/
theorem AugmentToBiconnected.arcCount_le [Fintype V] {G cur final : Digraph V}
    (h : AugmentToBiconnected G cur final) (hsc : IsStronglyConnected cur) :
    arcCount final ≤ arcCount cur + (Fintype.card V - 1) := by
  have h1 := h.arcCount_le_add_sbcCount hsc
  have h2 : sbcCount cur ≤ Fintype.card V := sbcCount_le_card hsc
  omega

/-- Existence of a valid Phase 1 augmentation whenever `G` is strongly biconnected and `cur ≤ G`
is strongly connected. -/
theorem exists_augmentToBiconnected [Finite V] {G cur : Digraph V}
    (hG : IsStronglyBiconnected G) (hcur : cur ≤ G) (hsc : IsStronglyConnected cur) :
    ∃ final : Digraph V, AugmentToBiconnected G cur final := by
  classical
  have haux : ∀ k : ℕ, ∀ D : Digraph V, sbcCount D = k → D ≤ G → IsStronglyConnected D →
      ∃ final : Digraph V, AugmentToBiconnected G D final := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro D hk hDG hscD
      by_cases hbc : IsBiconnected D.toSimpleGraphInclusive
      · exact ⟨D, AugmentToBiconnected.done hbc⟩
      · obtain ⟨v, w, hGvw, hnotD, hnotSame⟩ := exists_cross_sbc_edge hG hscD hbc
        have hlt : sbcCount (addEdge D (v, w)) < k := hk ▸ sbcCount_addEdge_lt hscD hnotSame
        obtain ⟨final, hrest⟩ := ih (sbcCount (addEdge D (v, w))) hlt (addEdge D (v, w)) rfl
          (addEdge_le hDG hGvw) (hscD.mono (le_addEdge D (v, w)))
        exact ⟨final, AugmentToBiconnected.step hbc hGvw hnotD hnotSame hrest⟩
  exact haux (sbcCount cur) cur rfl hcur hsc

end Phase1

section Phase2

/-- Relational specification of lines 16–20 of Algorithm 2.2 for a single b-bridge `t`: while
`(cur \ {t}).toSimpleGraphInclusive` is not biconnected, pick an arc `(u, w) ∈ E(G) \ E(cur)`
whose endpoints do not belong to the same strongly biconnected component of `cur \ {t}`, and add
`(u, w)` to `cur`. -/
inductive AugmentForBridge (G : Digraph V) (t : V × V) : Digraph V → Digraph V → Prop
  | done {cur : Digraph V} (hbc : IsBiconnected (deleteEdge cur t).toSimpleGraphInclusive) :
      AugmentForBridge G t cur cur
  | step {cur final : Digraph V}
      (hnotbc : ¬ IsBiconnected (deleteEdge cur t).toSimpleGraphInclusive)
      {u w : V} (hG : G.Adj u w) (hnot : ¬ cur.Adj u w)
      (hnotSame : ¬ ∃ B : Set V,
        IsStronglyBiconnectedComponent (deleteEdge cur t) B ∧ u ∈ B ∧ w ∈ B)
      (hrest : AugmentForBridge G t (addEdge cur (u, w)) final) :
      AugmentForBridge G t cur final

/-- Augmenting for a b-bridge only adds edges. -/
theorem AugmentForBridge.le {G cur final : Digraph V} {t : V × V}
    (h : AugmentForBridge G t cur final) : cur ≤ final := by
  induction h with
  | done _ => exact le_rfl
  | step _ _ _ _ _ ih => exact (le_addEdge _ _).trans ih

/-- Augmenting for a b-bridge stays inside the ambient digraph `G`. -/
theorem AugmentForBridge.le_ambient {G cur final : Digraph V} {t : V × V}
    (h : AugmentForBridge G t cur final) (hcur : cur ≤ G) : final ≤ G := by
  induction h with
  | done _ => exact hcur
  | step _ hG _ _ _ ih => exact ih (addEdge_le hcur hG)

/-- After `AugmentForBridge G t cur final`, deleting `t` leaves a biconnected underlying graph. -/
theorem AugmentForBridge.isBiconnected_deleteEdge {G cur final : Digraph V} {t : V × V}
    (h : AugmentForBridge G t cur final) :
    IsBiconnected (deleteEdge final t).toSimpleGraphInclusive := by
  induction h with
  | done hbc => exact hbc
  | step _ _ _ _ _ ih => exact ih

/-- Augmenting for a b-bridge `t` present in `cur` adds at most `sbcCount (deleteEdge cur t) - 1`
edges (by Lemma 2.1 applied to `deleteEdge cur t`). -/
theorem AugmentForBridge.arcCount_le_add_sbcCount [Finite V] {G cur final : Digraph V}
    {t : V × V} (h : AugmentForBridge G t cur final) (ht : cur.Adj t.1 t.2)
    (hsc : IsStronglyConnected (deleteEdge cur t)) :
    arcCount final ≤ arcCount cur + (sbcCount (deleteEdge cur t) - 1) := by
  induction h with
  | done _ => exact Nat.le_add_right _ _
  | @step cur final _ u w _ hnot hnotSame _ ih =>
    have hne : Nonempty V := ⟨u⟩
    have hne_t : (u, w) ≠ t := by
      intro heq
      rw [← heq] at ht
      exact hnot ht
    have hcomm : deleteEdge (addEdge cur (u, w)) t = addEdge (deleteEdge cur t) (u, w) :=
      (addEdge_deleteEdge_comm cur hne_t).symm
    have hsc' : IsStronglyConnected (deleteEdge (addEdge cur (u, w)) t) := by
      rw [hcomm]
      exact hsc.mono (le_addEdge _ _)
    have hlt : sbcCount (deleteEdge (addEdge cur (u, w)) t) < sbcCount (deleteEdge cur t) := by
      rw [hcomm]
      exact sbcCount_addEdge_lt hsc hnotSame
    have hpos : 1 ≤ sbcCount (deleteEdge (addEdge cur (u, w)) t) := one_le_sbcCount hsc'
    have harc : arcCount (addEdge cur (u, w)) = arcCount cur + 1 :=
      arcCount_addEdge_of_not_adj hnot
    have ht' : (addEdge cur (u, w)).Adj t.1 t.2 := le_addEdge cur (u, w) ht
    have hih := ih ht' hsc'
    omega

/-- Augmenting for a single b-bridge `t` adds at most `|V| - 1` edges. -/
theorem AugmentForBridge.arcCount_le [Fintype V] {G cur final : Digraph V} {t : V × V}
    (h : AugmentForBridge G t cur final) (ht : cur.Adj t.1 t.2)
    (hsc : IsStronglyConnected (deleteEdge cur t)) :
    arcCount final ≤ arcCount cur + (Fintype.card V - 1) := by
  have h1 := h.arcCount_le_add_sbcCount ht hsc
  have h2 : sbcCount (deleteEdge cur t) ≤ Fintype.card V := sbcCount_le_card hsc
  omega

/-- Existence of a valid inner-loop augmentation for any edge `t` of `cur ≤ G` when `G` is
`2`-edge-strongly biconnected and `cur \ {t}` is strongly connected. -/
theorem exists_augmentForBridge [Finite V] {G cur : Digraph V} {t : V × V}
    (hG : IsTwoEdgeStronglyBiconnected G) (hcur : cur ≤ G) (ht : cur.Adj t.1 t.2)
    (hsc : IsStronglyConnected (deleteEdge cur t)) :
    ∃ final : Digraph V, AugmentForBridge G t cur final := by
  classical
  have hGt_sb : IsStronglyBiconnected (deleteEdge G t) :=
    hG.deleteEdge_isStronglyBiconnected (hcur ht)
  have haux : ∀ k : ℕ, ∀ D : Digraph V,
      sbcCount (deleteEdge D t) = k → D ≤ G → D.Adj t.1 t.2 →
      IsStronglyConnected (deleteEdge D t) →
      ∃ final : Digraph V, AugmentForBridge G t D final := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro D hk hDG htD hscD
      by_cases hbc : IsBiconnected (deleteEdge D t).toSimpleGraphInclusive
      · exact ⟨D, AugmentForBridge.done hbc⟩
      · obtain ⟨u, w, hGuw, hnotDel, hnotSame⟩ :=
          exists_cross_sbc_edge hGt_sb hscD hbc
        have hGuw' : G.Adj u w := ((deleteEdge_adj G t u w).mp hGuw).1
        have hne_t : (u, w) ≠ t := ((deleteEdge_adj G t u w).mp hGuw).2
        have hnotD : ¬ D.Adj u w := fun hD ↦ hnotDel ((deleteEdge_adj D t u w).mpr ⟨hD, hne_t⟩)
        have hcomm : deleteEdge (addEdge D (u, w)) t = addEdge (deleteEdge D t) (u, w) :=
          (addEdge_deleteEdge_comm D hne_t).symm
        have hlt : sbcCount (deleteEdge (addEdge D (u, w)) t) < k := by
          rw [hcomm, ← hk]
          exact sbcCount_addEdge_lt hscD hnotSame
        have hsc' : IsStronglyConnected (deleteEdge (addEdge D (u, w)) t) := by
          rw [hcomm]
          exact hscD.mono (le_addEdge _ _)
        obtain ⟨final, hrest⟩ := ih (sbcCount (deleteEdge (addEdge D (u, w)) t)) hlt
          (addEdge D (u, w)) rfl (addEdge_le hDG hGuw') (le_addEdge D (u, w) htD) hsc'
        exact ⟨final, AugmentForBridge.step hbc hGuw' hnotD hnotSame hrest⟩
  exact haux (sbcCount (deleteEdge cur t)) cur rfl hcur ht hsc

/-- Relational specification of lines 15–20 of Algorithm 2.2: iterate `AugmentForBridge` over a
list of b-bridges `ts`. -/
inductive AugmentBBridges (G : Digraph V) : List (V × V) → Digraph V → Digraph V → Prop
  | nil {cur : Digraph V} : AugmentBBridges G [] cur cur
  | cons {t : V × V} {ts : List (V × V)} {cur next final : Digraph V}
      (hstep : AugmentForBridge G t cur next)
      (hrest : AugmentBBridges G ts next final) :
      AugmentBBridges G (t :: ts) cur final

/-- Phase 2 only adds edges. -/
theorem AugmentBBridges.le {G cur final : Digraph V} {ts : List (V × V)}
    (h : AugmentBBridges G ts cur final) : cur ≤ final := by
  induction h with
  | nil => exact le_rfl
  | cons hstep _ ih => exact hstep.le.trans ih

/-- Phase 2 stays inside the ambient digraph `G`. -/
theorem AugmentBBridges.le_ambient {G cur final : Digraph V} {ts : List (V × V)}
    (h : AugmentBBridges G ts cur final) (hcur : cur ≤ G) : final ≤ G := by
  induction h with
  | nil => exact hcur
  | cons hstep _ ih => exact ih (hstep.le_ambient hcur)

/-- After `AugmentBBridges G ts cur final`, deleting any `t ∈ ts` from `final` leaves a biconnected
underlying graph. -/
theorem AugmentBBridges.isBiconnected_deleteEdge {G cur final : Digraph V} {ts : List (V × V)}
    (h : AugmentBBridges G ts cur final) {t : V × V} (ht : t ∈ ts) :
    IsBiconnected (deleteEdge final t).toSimpleGraphInclusive := by
  induction h with
  | nil => simp at ht
  | cons hstep hrest ih =>
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact isBiconnected_mono
        (Digraph.toSimpleGraphInclusive_mono (deleteEdge_mono hrest.le _))
        hstep.isBiconnected_deleteEdge
    · exact ih ht'

/-- Phase 2 adds at most `ts.length * (|V| - 1)` edges when `cur` is `2`-edge-connected and
contains every edge in `ts`. -/
theorem AugmentBBridges.arcCount_le [Fintype V] {G cur final : Digraph V} {ts : List (V × V)}
    (h : AugmentBBridges G ts cur final) (h2ec : IsTwoEdgeConnected cur)
    (hts : ∀ t ∈ ts, cur.Adj t.1 t.2) :
    arcCount final ≤ arcCount cur + ts.length * (Fintype.card V - 1) := by
  induction h with
  | nil => simp
  | @cons t ts cur next final hstep hrest ih =>
    have ht : cur.Adj t.1 t.2 := hts t (List.mem_cons_self ..)
    have hsc_t : IsStronglyConnected (deleteEdge cur t) :=
      ((isTwoEdgeConnected_iff cur).mp h2ec).2 t ht
    have h1 : arcCount next ≤ arcCount cur + (Fintype.card V - 1) :=
      hstep.arcCount_le ht hsc_t
    have h2ec' : IsTwoEdgeConnected next := h2ec.mono hstep.le
    have hts' : ∀ t' ∈ ts, next.Adj t'.1 t'.2 := fun t' ht' ↦
      hstep.le (hts t' (List.mem_cons_of_mem t ht'))
    have h2 := ih h2ec' hts'
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- Existence of a valid Phase 2 augmentation over any list of edges `ts` contained in a
`2`-edge-connected subgraph `cur ≤ G`. -/
theorem exists_augmentBBridges [Finite V] {G cur : Digraph V} {ts : List (V × V)}
    (hG : IsTwoEdgeStronglyBiconnected G) (hcur : cur ≤ G) (h2ec : IsTwoEdgeConnected cur)
    (hts : ∀ t ∈ ts, cur.Adj t.1 t.2) :
    ∃ final : Digraph V, AugmentBBridges G ts cur final := by
  induction ts generalizing cur with
  | nil => exact ⟨cur, AugmentBBridges.nil⟩
  | cons t ts ih =>
    have ht : cur.Adj t.1 t.2 := hts t (List.mem_cons_self ..)
    have hsc_t : IsStronglyConnected (deleteEdge cur t) :=
      ((isTwoEdgeConnected_iff cur).mp h2ec).2 t ht
    obtain ⟨next, hstep⟩ := exists_augmentForBridge hG hcur ht hsc_t
    have hnext_le : next ≤ G := hstep.le_ambient hcur
    have h2ec' : IsTwoEdgeConnected next := h2ec.mono hstep.le
    have hts' : ∀ t' ∈ ts, next.Adj t'.1 t'.2 := fun t' ht' ↦
      hstep.le (hts t' (List.mem_cons_of_mem t ht'))
    obtain ⟨final, hrest⟩ := ih hnext_le h2ec' hts'
    exact ⟨final, AugmentBBridges.cons hstep hrest⟩

end Phase2

section Algorithm22

/-- Complete relational trace of **Algorithm 2.2**
in `arXiv:2207.03401`:
* `H` is the minimal `2`-edge-connected spanning subgraph found in lines 1–2.
* If `H` is already `2`-edge-strongly biconnected (lines 3–4), output `G_out = H` (with
  `G_mid = H`).
* Otherwise (lines 5–21), augment `H` to `G_mid` via Phase 1 (`AugmentToBiconnected`), collect the
  b-bridges `bridges` of `G_mid` without duplicates (line 14), and augment `G_mid` to `G_out` via
  Phase 2 (`AugmentBBridges`). -/
inductive Algo22Trace (G : Digraph V) : Digraph V → Digraph V → Digraph V → Prop
  | already_valid {H : Digraph V}
      (hmin : IsMinimalTwoEdgeConnectedSubgraph G H)
      (h2sb : IsTwoEdgeStronglyBiconnected H) :
      Algo22Trace G H H H
  | augment {H G_mid G_out : Digraph V}
      (hmin : IsMinimalTwoEdgeConnectedSubgraph G H)
      (hnot : ¬ IsTwoEdgeStronglyBiconnected H)
      (hphase1 : AugmentToBiconnected G H G_mid)
      (bridges : List (V × V))
      (hnodup : bridges.Nodup)
      (hbridges : ∀ t : V × V, t ∈ bridges ↔ IsBBridge G_mid t)
      (hphase2 : AugmentBBridges G bridges G_mid G_out) :
      Algo22Trace G H G_mid G_out

/-- The output of Algorithm 2.2 is a spanning subgraph of `G`. -/
theorem Algo22Trace.output_le {G H G_mid G_out : Digraph V}
    (htrace : Algo22Trace G H G_mid G_out) : G_out ≤ G := by
  cases htrace with
  | already_valid hmin _ => exact hmin.le
  | augment hmin _ hphase1 _ _ _ hphase2 =>
    exact hphase2.le_ambient (hphase1.le_ambient hmin.le)

/-- **Lemma 2.3 (lines 298–303 of `arXiv:2207.03401`)**: The output `G_out` of Algorithm 2.2 on a
`2`-edge-strongly biconnected digraph `G` is `2`-edge-strongly biconnected. -/
theorem Algo22Trace.output_isTwoEdgeStronglyBiconnected {G H G_mid G_out : Digraph V}
    (hG : IsTwoEdgeStronglyBiconnected G) (htrace : Algo22Trace G H G_mid G_out) :
    IsTwoEdgeStronglyBiconnected G_out := by
  cases htrace with
  | already_valid _ h2sb => exact h2sb
  | augment hmin _ hphase1 bridges _ hbridges hphase2 =>
    have h2ec_H : IsTwoEdgeConnected H := hmin.isTwoEdgeConnected
    have hsc_H : IsStronglyConnected H := ((isTwoEdgeConnected_iff H).mp h2ec_H).1
    have hsb_mid : IsStronglyBiconnected G_mid :=
      (isStronglyBiconnected_iff G_mid).mpr ⟨hsc_H.mono hphase1.le, hphase1.isBiconnected⟩
    have hsb_out : IsStronglyBiconnected G_out := hsb_mid.mono hphase2.le
    have h2ec_out : IsTwoEdgeConnected G_out := h2ec_H.mono (hphase1.le.trans hphase2.le)
    refine (isTwoEdgeStronglyBiconnected_iff G_out).mpr ⟨hG.card_ge_three, hsb_out, fun e he ↦ ?_⟩
    have hsc_del : IsStronglyConnected (deleteEdge G_out e) :=
      ((isTwoEdgeConnected_iff G_out).mp h2ec_out).2 e he
    refine (isStronglyBiconnected_iff _).mpr ⟨hsc_del, ?_⟩
    by_cases hmid_e : G_mid.Adj e.1 e.2
    · by_cases hbb : IsBBridge G_mid e
      · exact hphase2.isBiconnected_deleteEdge ((hbridges e).mpr hbb)
      · have hsb_mid_del : IsStronglyBiconnected (deleteEdge G_mid e) := by
          by_contra hnot
          exact hbb ((isBBridge_iff G_mid e).mpr ⟨hmid_e, hnot⟩)
        exact isBiconnected_mono
          (Digraph.toSimpleGraphInclusive_mono (deleteEdge_mono hphase2.le e))
          hsb_mid_del.isBiconnected
    · exact isBiconnected_mono
        (Digraph.toSimpleGraphInclusive_mono (le_deleteEdge_of_not_adj hphase2.le hmid_e))
        hsb_mid.isBiconnected

/-- Every finite `2`-edge-strongly biconnected digraph admits a valid Algorithm 2.2 trace. -/
theorem exists_algo22Trace [Finite V] {G : Digraph V} (hG : IsTwoEdgeStronglyBiconnected G) :
    ∃ H G_mid G_out : Digraph V, Algo22Trace G H G_mid G_out := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨H, hmin⟩ :=
    exists_isMinimalKEdgeConnectedSubgraph
      ((isTwoEdgeConnected_iff_isKEdgeConnected_two G).mp hG.isTwoEdgeConnected)
  have hmin2 : IsMinimalTwoEdgeConnectedSubgraph G H :=
    (isMinimalTwoEdgeConnectedSubgraph_iff G H).mpr hmin
  by_cases h2sb : IsTwoEdgeStronglyBiconnected H
  · exact ⟨H, H, H, Algo22Trace.already_valid hmin2 h2sb⟩
  · have h2ec_H : IsTwoEdgeConnected H := hmin2.isTwoEdgeConnected
    have hsc_H : IsStronglyConnected H := ((isTwoEdgeConnected_iff H).mp h2ec_H).1
    obtain ⟨G_mid, hphase1⟩ := exists_augmentToBiconnected hG.isStronglyBiconnected hmin2.le hsc_H
    let Bfin : Finset (V × V) := Finset.univ.filter fun t ↦ IsBBridge G_mid t
    let bridges : List (V × V) := Bfin.toList
    have hnodup : bridges.Nodup := Finset.nodup_toList Bfin
    have hbridges : ∀ t : V × V, t ∈ bridges ↔ IsBBridge G_mid t := by
      intro t
      simp [bridges, Bfin]
    have hmid_le : G_mid ≤ G := hphase1.le_ambient hmin2.le
    have h2ec_mid : IsTwoEdgeConnected G_mid := h2ec_H.mono hphase1.le
    have hts : ∀ t ∈ bridges, G_mid.Adj t.1 t.2 := fun t ht ↦ ((hbridges t).mp ht).adj
    obtain ⟨G_out, hphase2⟩ := exists_augmentBBridges hG hmid_le h2ec_mid hts
    exact ⟨H, G_mid, G_out,
      Algo22Trace.augment hmin2 h2sb hphase1 bridges hnodup hbridges hphase2⟩

/-- The number of b-bridges of `G_mid` (after Phase 1) never exceeds the number of b-bridges of
the initial minimal `2`-edge-connected subgraph `H`:
* If `H` is already strongly biconnected, then `G_mid = H`.
* If `H` is not strongly biconnected, then every arc of `H` is a b-bridge of `H`, so
  `bBridgeCount H = arcCount H ≥ 2 * n`, whereas `bBridgeCount G_mid ≤ 2 * n - 3`. -/
theorem bBridgeCount_le_of_augmentToBiconnected [Fintype V] {G H G_mid : Digraph V}
    (hcard : 3 ≤ Fintype.card V)
    (hmin : IsMinimalTwoEdgeConnectedSubgraph G H)
    (hphase1 : AugmentToBiconnected G H G_mid) :
    bBridgeCount G_mid ≤ bBridgeCount H := by
  have h2ec_H : IsTwoEdgeConnected H := hmin.isTwoEdgeConnected
  have hsc_H : IsStronglyConnected H := ((isTwoEdgeConnected_iff H).mp h2ec_H).1
  by_cases hbc_H : IsBiconnected H.toSimpleGraphInclusive
  · rw [hphase1.eq_of_isBiconnected hbc_H]
  · have hnot_sb_H : ¬ IsStronglyBiconnected H := fun hsb ↦ hbc_H hsb.isBiconnected
    have hbb_eq_arc : bBridgeCount H = arcCount H := by
      rw [bBridgeCount_eq_ncard, arcCount_eq_ncard]
      congr 1
      ext e
      simp only [Set.mem_ofPred_eq, isBBridge_iff]
      refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun hsb_del ↦
        hnot_sb_H (hsb_del.mono (deleteEdge_le H e))⟩⟩
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hge : 2 * Fintype.card V ≤ bBridgeCount H := by
      rw [hbb_eq_arc]
      exact k_mul_card_le_arcCount_of_isKEdgeConnected
        ((isTwoEdgeConnected_iff_isKEdgeConnected_two H).mp h2ec_H)
    have hsb_mid : IsStronglyBiconnected G_mid :=
      (isStronglyBiconnected_iff G_mid).mpr ⟨hsc_H.mono hphase1.le, hphase1.isBiconnected⟩
    have h2ec_mid : IsTwoEdgeConnected G_mid := h2ec_H.mono hphase1.le
    have hle : bBridgeCount G_mid ≤ 2 * Fintype.card V - 3 :=
      bBridgeCount_le_two_mul_card_sub_three hsb_mid h2ec_mid hcard
    omega

/-- Edge-count upper bound for Algorithm 2.2 in terms of `bBridgeCount G_mid` (the number of
b-bridges processed in lines 14–20). -/
theorem Algo22Trace.arcCount_le_mid_bBridgeCount [Fintype V] {G H G_mid G_out : Digraph V}
    (htrace : Algo22Trace G H G_mid G_out) :
    arcCount G_out ≤ bBridgeCount G_mid * (Fintype.card V - 1) + 5 * Fintype.card V := by
  classical
  cases htrace with
  | already_valid hmin _ =>
    have hH := arcCount_le_four_mul_card_of_isMinimalTwoEdgeConnected hmin
    omega
  | augment hmin _ hphase1 bridges hnodup hbridges hphase2 =>
    have hH : arcCount H ≤ 4 * Fintype.card V :=
      arcCount_le_four_mul_card_of_isMinimalTwoEdgeConnected hmin
    have h2ec_H : IsTwoEdgeConnected H := hmin.isTwoEdgeConnected
    have hsc_H : IsStronglyConnected H := ((isTwoEdgeConnected_iff H).mp h2ec_H).1
    have hmid : arcCount G_mid ≤ arcCount H + (Fintype.card V - 1) :=
      hphase1.arcCount_le hsc_H
    have h2ec_mid : IsTwoEdgeConnected G_mid := h2ec_H.mono hphase1.le
    have hts : ∀ t ∈ bridges, G_mid.Adj t.1 t.2 := fun t ht ↦ ((hbridges t).mp ht).adj
    have hout : arcCount G_out ≤ arcCount G_mid + bridges.length * (Fintype.card V - 1) :=
      hphase2.arcCount_le h2ec_mid hts
    have hlen : bridges.length = bBridgeCount G_mid := by
      have hset : { t : V × V | IsBBridge G_mid t } = (bridges.toFinset : Set (V × V)) := by
        ext t
        simp [hbridges]
      rw [bBridgeCount_eq_ncard, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
    rw [hlen] at hout
    omega

/-- **Theorem 2.5 (lines 315–322 of `arXiv:2207.03401`)**: Let `i = bBridgeCount H` be the number
of b-bridges in `H`. Then the output `G_out` of Algorithm 2.2 satisfies
`arcCount G_out ≤ i * (n - 1) + 5 * n`. -/
theorem Algo22Trace.arcCount_le_bBridgeCount [Fintype V] {G H G_mid G_out : Digraph V}
    (hG : IsTwoEdgeStronglyBiconnected G) (htrace : Algo22Trace G H G_mid G_out) :
    arcCount G_out ≤ bBridgeCount H * (Fintype.card V - 1) + 5 * Fintype.card V := by
  have h1 := htrace.arcCount_le_mid_bBridgeCount
  have hcard : 3 ≤ Fintype.card V := by
    have h := hG.card_ge_three
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  have hbb : bBridgeCount G_mid ≤ bBridgeCount H := by
    cases htrace with
    | already_valid _ _ => exact le_rfl
    | augment hmin _ hphase1 _ _ _ _ =>
      exact bBridgeCount_le_of_augmentToBiconnected hcard hmin hphase1
  have hmul : bBridgeCount G_mid * (Fintype.card V - 1) ≤
      bBridgeCount H * (Fintype.card V - 1) :=
    Nat.mul_le_mul_right _ hbb
  omega

/-- **Approximation factor (line 314 of `arXiv:2207.03401`, integer form)**: For any optimal
M2ESBSS solution `H_opt` of `G`, `2 * |E(G_out)| ≤ (5 + bBridgeCount H) * |E(H_opt)|`. -/
theorem Algo22Trace.approx_factor [Finite V] {G H G_mid G_out H_opt : Digraph V}
    (hG : IsTwoEdgeStronglyBiconnected G)
    (htrace : Algo22Trace G H G_mid G_out)
    (hopt : IsOptimalM2ESBSS G H_opt) :
    2 * arcCount G_out ≤ (5 + bBridgeCount H) * arcCount H_opt := by
  let _ := Fintype.ofFinite V
  have hup := htrace.arcCount_le_bBridgeCount hG
  have hlow : 2 * Fintype.card V ≤ arcCount H_opt :=
    two_mul_card_le_arcCount_of_isOptimalM2ESBSS hopt
  have hsub : bBridgeCount H * (Fintype.card V - 1) ≤ bBridgeCount H * Fintype.card V :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hlin : arcCount G_out ≤ (5 + bBridgeCount H) * Fintype.card V := by
    have hadd : bBridgeCount H * Fintype.card V + 5 * Fintype.card V =
        (5 + bBridgeCount H) * Fintype.card V := by
      rw [Nat.add_comm 5, Nat.add_mul]
    omega
  calc 2 * arcCount G_out
      ≤ 2 * ((5 + bBridgeCount H) * Fintype.card V) := Nat.mul_le_mul_left 2 hlin
    _ = (5 + bBridgeCount H) * (2 * Fintype.card V) := Nat.mul_left_comm _ _ _
    _ ≤ (5 + bBridgeCount H) * arcCount H_opt := Nat.mul_le_mul_left _ hlow

/-- **Approximation factor (line 314 of `arXiv:2207.03401`, real ratio form)**: Algorithm 2.2
achieves approximation ratio `(5 + i) / 2` where `i = bBridgeCount H`. -/
theorem Algo22Trace.approx_factor_real [Finite V] {G H G_mid G_out H_opt : Digraph V}
    (hG : IsTwoEdgeStronglyBiconnected G)
    (htrace : Algo22Trace G H G_mid G_out)
    (hopt : IsOptimalM2ESBSS G H_opt) :
    (arcCount G_out : ℝ) / (arcCount H_opt : ℝ) ≤ (5 + (bBridgeCount H : ℝ)) / 2 := by
  let _ := Fintype.ofFinite V
  have hcard : 3 ≤ Fintype.card V := by
    have h := hG.card_ge_three
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  have hlow : 2 * Fintype.card V ≤ arcCount H_opt :=
    two_mul_card_le_arcCount_of_isOptimalM2ESBSS hopt
  have hpos : (0 : ℝ) < (arcCount H_opt : ℝ) := by
    exact_mod_cast (by omega : 0 < arcCount H_opt)
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  have hnat := htrace.approx_factor hG hopt
  have hreal : ((2 * arcCount G_out : ℕ) : ℝ) ≤
      (((5 + bBridgeCount H) * arcCount H_opt : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  rwa [mul_comm (arcCount G_out : ℝ) 2]

end Algorithm22

end

end Papers.arxiv_2207_03401
