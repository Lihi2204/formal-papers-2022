module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Flatt, Samuel Coward, Max Willsey,
   Zachary Tatlock, Pavel Panchekha, "Small Proofs from Congruence Closure", arXiv:2209.03398,
   https://arxiv.org/abs/2209.03398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03398.CGraph
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Exponential Proof-Size Bounds and First-Order Term Congruence Soundness

This module builds on `Papers.arxiv_2209_03398.CGraph` to establish:

1. Universal exponential upper bounds on minimal proof tree size (`treeSize ≤ 2 ^ |C| * |E \ C|`)
   and strict proof size (`strictSize < 2 ^ |C| * (|E \ C| + 1)`), used in the repaired ILP
   formulation of Section 3.2 (`Papers.arxiv_2209_03398.ILP`).
2. First-order term congruence closure soundness (`FirstOrder.Language.Term`,
   `main.tex:699-706, 953-973, 1007-1010`), proving that e-connectivity in a term-sound c-graph
   implies equality in the equational congruence closure and in every first-order `L.Structure`
   modeling the base equalities.

## Main definitions

* `Papers.arxiv_2209_03398.TermCongruenceClosure`: inductive equational congruence closure of
  a set of term equalities in `FirstOrder.Language.Term`.
* `Papers.arxiv_2209_03398.CGraph.TermSound`: soundness condition relating c-graph edges and
  congruence justifications to first-order terms.

## Main results

* `Papers.arxiv_2209_03398.CGraph.exists_proofTree_bounds`: universal exponential bounds
  `p.treeSize ≤ 2 ^ G.congEdges.card * G.dagSize` and
  `p.strictSize < 2 ^ G.congEdges.card * (G.dagSize + 1)`.
* `Papers.arxiv_2209_03398.CGraph.TermSound.termCongruenceClosure_of_eConnected`: syntactic
  soundness of c-graph proofs for congruence closure.
* `Papers.arxiv_2209_03398.CGraph.TermSound.realize_eq_of_eConnected`: semantic soundness in
  every `L.Structure` modeling the input equalities.
-/

public section

namespace Papers.arxiv_2209_03398

universe u v

namespace CGraph

variable {V : Type u} {E : Type v}

/-! ### Universal Exponential Bounds on Minimal Proof Tree Size and Strict Size -/

/-- A sequence of linked edges from `S` connecting `u` to `v`. -/
private inductive EdgeChain (G : CGraph V E) (S : Finset E) : V → V → List E → Prop
  | nil (u : V) : EdgeChain G S u u []
  | cons {u v w : V} {e : E} {es : List E} (he : e ∈ S) (hl : G.Links e u v)
      (rest : EdgeChain G S v w es) : EdgeChain G S u w (e :: es)

private theorem edgeChain_append {G : CGraph V E} {S : Finset E} {a b c : V} {l₁ l₂ : List E}
    (h₁ : EdgeChain G S a b l₁) (h₂ : EdgeChain G S b c l₂) : EdgeChain G S a c (l₁ ++ l₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons he hl _ ih => exact .cons he hl (ih h₂)

private theorem edgeChain_mem_shortcut {G : CGraph V E} {S : Finset E} {e : E}
    {u x a b : V} {l : List E} (hle : G.Links e u x) (hl : EdgeChain G S a b l) (he : e ∈ l) :
    ∃ l', EdgeChain G S u b l' ∧ l'.length ≤ l.length := by
  induction hl with
  | nil _ => simp at he
  | @cons a y b e' l' he' hl' hrest ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases hle.left_eq_or_eq hl' with rfl | rfl
      · exact ⟨e :: l', .cons he' hl' hrest, le_rfl⟩
      · exact ⟨l', hrest, Nat.le_succ _⟩
    · obtain ⟨l'', hch'', hlen''⟩ := ih hmem
      exact ⟨l'', hch'', hlen''.trans (Nat.le_succ _)⟩

/-- Any `EdgeChain` from `u` to `v` in `S` can be shortened to a `Nodup` `EdgeChain` in `S`. -/
private theorem exists_nodup_edgeChain {G : CGraph V E} {S : Finset E} {u v : V} {es : List E}
    (h : EdgeChain G S u v es) : ∃ es', EdgeChain G S u v es' ∧ es'.Nodup := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ l, EdgeChain G S u v l ∧ l.length = n
  have hex : ∃ n, P n := ⟨es.length, es, h, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ l', EdgeChain G S u v l' → l.length ≤ l'.length := fun l' hl' ↦
    hlen.symm ▸ Nat.find_min' hex ⟨l', hl', rfl⟩
  have hnd : ∀ {a b : V} {m : List E}, EdgeChain G S a b m →
      (∀ m', EdgeChain G S a b m' → m.length ≤ m'.length) → m.Nodup := by
    intro a b m hm
    induction hm with
    | nil _ => intro _; exact List.nodup_nil
    | @cons a y b e rest he hlink hrest ih =>
      intro hminm
      have hmin_rest : ∀ m', EdgeChain G S y b m' → rest.length ≤ m'.length := by
        intro m' hm'
        have := hminm (e :: m') (.cons he hlink hm')
        simp only [List.length_cons] at this
        omega
      refine List.nodup_cons.mpr ⟨?_, ih hmin_rest⟩
      intro hmem
      obtain ⟨l', hl', hlen'⟩ := edgeChain_mem_shortcut hlink hrest hmem
      have := hminm l' hl'
      simp only [List.length_cons] at this
      omega
  exact ⟨l, hl, hnd hl hmin⟩

/-- Turn a `Nodup` `EdgeChain` into a `ProofTree` with additive bounds on `treeSize` and
`strictSize`. -/
private theorem proofTree_of_nodup_edgeChain {G : CGraph V E}
    {S : Finset E} (ts ss : E → ℕ)
    (hstep : ∀ e ∈ S, ∀ a b, G.Links e a b →
      ∃ p : ProofTree G a b, p.treeSize ≤ ts e ∧ p.strictSize ≤ ss e)
    {u v : V} {es : List E} (hch : EdgeChain G S u v es) (hnd : es.Nodup) :
    ∃ p : ProofTree G u v, p.treeSize ≤ ∑ e ∈ S, ts e ∧ p.strictSize ≤ ∑ e ∈ S, ss e := by
  classical
  have hlist : ∀ {a b : V} {l : List E}, EdgeChain G S a b l →
      ∃ p : ProofTree G a b, p.treeSize ≤ (l.map ts).sum ∧ p.strictSize ≤ (l.map ss).sum := by
    intro a b l hl
    induction hl with
    | nil a => exact ⟨.refl a, by simp, by simp⟩
    | @cons a y b e rest he hlink _ ih =>
      obtain ⟨pe, hte, hse⟩ := hstep e he a y hlink
      obtain ⟨pr, htr, hsr⟩ := ih
      exact ⟨.trans pe pr,
        by simp only [ProofTree.treeSize_trans, List.map_cons, List.sum_cons]; omega,
        by simp only [ProofTree.strictSize_trans, List.map_cons, List.sum_cons]; omega⟩
  obtain ⟨p, htp, hsp⟩ := hlist hch
  have hsub : es.toFinset ⊆ S := by
    intro e he
    rw [List.mem_toFinset] at he
    clear htp hsp p hnd hstep
    induction hch with
    | nil _ => simp at he
    | cons he' _ _ ih =>
      rcases List.mem_cons.mp he with rfl | hmem
      · exact he'
      · exact ih hmem
  have hts_eq : (es.map ts).sum = ∑ e ∈ es.toFinset, ts e := by
    rw [← List.sum_toFinset ts hnd]
  have hss_eq : (es.map ss).sum = ∑ e ∈ es.toFinset, ss e := by
    rw [← List.sum_toFinset ss hnd]
  exact ⟨p,
    htp.trans (hts_eq ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)),
    hsp.trans (hss_eq ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _))⟩

private theorem edgeChain_of_proofTree_lt [DecidableEq E] {G : CGraph V E}
    (S : Finset E) {u v : V} (p : ProofTree G u v)
    (hS : ∀ e c₁ c₂, G.just e = .cong c₁ c₂ → e ∈ p.usedEdges → e ∈ S) :
    ∃ es, EdgeChain G (G.nonCongEdges ∪ S) u v es := by
  induction p with
  | refl u => exact ⟨[], .nil u⟩
  | eqEdge e hl hj =>
    exact ⟨[e], .cons (Finset.mem_union_left S (mem_nonCongEdges.mpr ⟨hl.edge_mem, hj⟩))
      hl (.nil _)⟩
  | congEdge e hl hj sub _ =>
    have heS : e ∈ S := hS e _ _ hj (by simp)
    exact ⟨[e], .cons (Finset.mem_union_right _ heS) hl (.nil _)⟩
  | trans p₁ p₂ ih₁ ih₂ =>
    obtain ⟨es₁, h₁⟩ := ih₁ (fun e c₁ c₂ hj hm ↦ hS e c₁ c₂ hj (by simp [hm]))
    obtain ⟨es₂, h₂⟩ := ih₂ (fun e c₁ c₂ hj hm ↦ hS e c₁ c₂ hj (by simp [hm]))
    exact ⟨es₁ ++ es₂, edgeChain_append h₁ h₂⟩

private theorem sum_union_nonCongEdges_step [DecidableEq E] {G : CGraph V E}
    {S : Finset E} (hS : S ⊆ G.congEdges) (f : E → ℕ) :
    ∑ e ∈ G.nonCongEdges ∪ S, (if e ∈ S then f e else 1) = G.dagSize + ∑ e ∈ S, f e := by
  have hdisj : Disjoint G.nonCongEdges S := by
    rw [Finset.disjoint_left]
    intro e henc heS
    have h1 := (mem_nonCongEdges.mp henc).2
    have h2 := (mem_congEdges.mp (hS heS)).2
    simp [h1] at h2
  rw [Finset.sum_union hdisj]
  congr 1
  · have h1 : ∀ e ∈ G.nonCongEdges, (if e ∈ S then f e else 1) = 1 := fun e he ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_left.mp hdisj he)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      dagSize_eq_card_nonCongEdges]
  · exact Finset.sum_congr rfl (fun e he ↦ ite_eq_left_iff.mpr fun h ↦ absurd he h)

/-- **Universal exponential bounds on minimal proofs**: whenever `u` and `v` are e-connected in `G`,
there is an acyclic proof tree of `u = v` with `treeSize ≤ 2 ^ |C| * |E \ C|` and
`strictSize < 2 ^ |C| * (|E \ C| + 1)`. -/
theorem exists_proofTree_bounds [DecidableEq E] {G : CGraph V E} {u v : V}
    (h : G.EConnected u v) :
    ∃ p : ProofTree G u v, p.IsAcyclic ∧
      p.treeSize ≤ 2 ^ G.congEdges.card * G.dagSize ∧
      p.strictSize < 2 ^ G.congEdges.card * (G.dagSize + 1) := by
  classical
  let VC : Finset E := G.congEdges.filter (fun e ↦ G.ValidEdge e)
  let rank : E → ℕ := fun e ↦
    match G.just e with
    | .eq => 0
    | .cong c₁ c₂ => (G.minStrictSize c₁ c₂).toNat
  have hprefix : ∀ k ≤ VC.card,
      ∃ S ⊆ VC, S.card = k ∧
        (∀ e ∈ S, ∀ e' ∈ VC, rank e' < rank e → e' ∈ S) ∧
        ∃ (ts ss : E → ℕ),
          (∀ e ∈ S, ∀ c₁ c₂, G.just e = .cong c₁ c₂ →
            ∃ sub : ProofTree G c₁ c₂, sub.treeSize ≤ ts e ∧ sub.strictSize + 1 ≤ ss e) ∧
          (∑ e ∈ S, ts e) ≤ (2 ^ k - 1) * G.dagSize ∧
          (∑ e ∈ S, ss e) ≤ (2 ^ k - 1) * (G.dagSize + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, Finset.empty_subset _, rfl, by simp, fun _ ↦ 0, fun _ ↦ 0, ?_, by simp, by simp⟩
      intro e he; simp at he
    | succ k ih =>
      intro hk
      obtain ⟨S, hSVC, hScard, hdown, ts, ss, htrees, hts_sum, hss_sum⟩ :=
        ih (Nat.le_of_succ_le hk)
      have hrem_ne : (VC \ S).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSVC]
        omega
      obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image (VC \ S) rank hrem_ne
      have he₀_VC : e₀ ∈ VC := (Finset.mem_sdiff.mp he₀_mem).1
      have he₀_notS : e₀ ∉ S := (Finset.mem_sdiff.mp he₀_mem).2
      have he₀_cong : e₀ ∈ G.congEdges := (Finset.mem_filter.mp he₀_VC).1
      have he₀_val : G.ValidEdge e₀ := (Finset.mem_filter.mp he₀_VC).2
      cases hje₀ : G.just e₀ with
      | eq =>
        have := (mem_congEdges.mp he₀_cong).2
        simp [hje₀] at this
      | cong c₁ c₂ =>
        have hconn₀ : G.EConnected c₁ c₂ :=
          ((G.validEdge_cong_iff hje₀).mp he₀_val).2.mono (G.eraseEdge_edgeSubset e₀)
        obtain ⟨p₀, ha₀, hp₀_eq⟩ := G.exists_proofTree_eq_minStrictSize hconn₀
        have hp₀_sub : ∀ e' a b, G.just e' = .cong a b → e' ∈ p₀.usedEdges → e' ∈ S := by
          intro e' a b hje' hme'
          obtain ⟨sub', _, _, hss', _⟩ := ProofTree.exists_smaller_of_mem_usedEdges hje' p₀ hme'
          have he'_edges : e' ∈ G.edges := p₀.usedEdges_subset hme'
          have he'_val : G.ValidEdge e' :=
            (ha₀.validEdge_of_mem_usedEdges hme').mono (withEdges_edgeSubset p₀.usedEdges_subset)
          have he'_VC : e' ∈ VC :=
            Finset.mem_filter.mpr ⟨mem_congEdges.mpr ⟨he'_edges, by simp [hje']⟩, he'_val⟩
          by_contra hnotS
          have hle_rank : rank e₀ ≤ rank e' :=
            he₀_min e' (Finset.mem_sdiff.mpr ⟨he'_VC, hnotS⟩)
          have hrank_e₀ : rank e₀ = p₀.strictSize := by
            simp only [rank, hje₀, ← hp₀_eq, ENat.toNat_natCast]
          have hrank_e' : rank e' ≤ sub'.strictSize := by
            simp only [rank, hje']
            exact ENat.toNat_le_of_le_natCast (G.minStrictSize_le sub')
          omega
        obtain ⟨es₀, hch₀⟩ := edgeChain_of_proofTree_lt S p₀ hp₀_sub
        obtain ⟨es₀', hch₀', hnd₀'⟩ := exists_nodup_edgeChain hch₀
        let ts_step : E → ℕ := fun e ↦ if e ∈ S then ts e else 1
        let ss_step : E → ℕ := fun e ↦ if e ∈ S then ss e else 1
        have hstep_ok : ∀ e ∈ G.nonCongEdges ∪ S, ∀ a b, G.Links e a b →
            ∃ q : ProofTree G a b, q.treeSize ≤ ts_step e ∧ q.strictSize ≤ ss_step e := by
          intro e he a b hlink
          by_cases heS : e ∈ S
          · have heCong : e ∈ G.congEdges := (Finset.mem_filter.mp (hSVC heS)).1
            cases hje : G.just e with
            | eq =>
              have := (mem_congEdges.mp heCong).2
              simp [hje] at this
            | cong d₁ d₂ =>
              obtain ⟨sub, htsub, hssub⟩ := htrees e heS d₁ d₂ hje
              exact ⟨.congEdge e hlink hje sub,
                by simpa [ts_step, heS] using htsub,
                by simpa [ss_step, heS] using hssub⟩
          · have henc : e ∈ G.nonCongEdges := (Finset.mem_union.mp he).resolve_right heS
            have hje : G.just e = .eq := (mem_nonCongEdges.mp henc).2
            exact ⟨.eqEdge e hlink hje, by simp [ts_step, heS], by simp [ss_step, heS]⟩
        obtain ⟨sub₀, hts₀, hss₀⟩ :=
          proofTree_of_nodup_edgeChain ts_step ss_step hstep_ok hch₀' hnd₀'
        have hScong : S ⊆ G.congEdges := hSVC.trans (Finset.filter_subset _ _)
        rw [sum_union_nonCongEdges_step hScong ts] at hts₀
        rw [sum_union_nonCongEdges_step hScong ss] at hss₀
        refine ⟨insert e₀ S, Finset.insert_subset he₀_VC hSVC,
          by rw [Finset.card_insert_of_notMem he₀_notS, hScard], ?_,
          Function.update ts e₀ sub₀.treeSize, Function.update ss e₀ (sub₀.strictSize + 1),
          ?_, ?_, ?_⟩
        · intro e he e' he' hlt
          rcases Finset.mem_insert.mp he with rfl | heS
          · by_contra hnot
            have hnotS : e' ∉ S := fun h ↦ hnot (Finset.mem_insert_of_mem h)
            have := he₀_min e' (Finset.mem_sdiff.mpr ⟨he', hnotS⟩)
            omega
          · exact Finset.mem_insert_of_mem (hdown e heS e' he' hlt)
        · intro e he d₁ d₂ hje
          rcases Finset.mem_insert.mp he with rfl | heS
          · rw [hje₀] at hje
            injection hje with hd₁ hd₂
            subst hd₁; subst hd₂
            exact ⟨sub₀, by simp, by simp⟩
          · have hne : e ≠ e₀ := fun h ↦ he₀_notS (h ▸ heS)
            obtain ⟨sub, h1, h2⟩ := htrees e heS d₁ d₂ hje
            exact ⟨sub, by simpa [Function.update_of_ne hne] using h1,
              by simpa [Function.update_of_ne hne] using h2⟩
        · rw [Finset.sum_insert he₀_notS, Function.update_self]
          have hcongr : ∑ e ∈ S, Function.update ts e₀ sub₀.treeSize e = ∑ e ∈ S, ts e :=
            Finset.sum_congr rfl fun e he ↦
              Function.update_of_ne (fun h : e = e₀ ↦ he₀_notS (h ▸ he)) _ _
          rw [hcongr]
          have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have h2 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
            rw [Nat.pow_succ]; omega
          rw [h2]
          nlinarith
        · rw [Finset.sum_insert he₀_notS, Function.update_self]
          have hcongr : ∑ e ∈ S, Function.update ss e₀ (sub₀.strictSize + 1) e = ∑ e ∈ S, ss e :=
            Finset.sum_congr rfl fun e he ↦
              Function.update_of_ne (fun h : e = e₀ ↦ he₀_notS (h ▸ he)) _ _
          rw [hcongr]
          have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have h2 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
            rw [Nat.pow_succ]; omega
          rw [h2]
          nlinarith
  obtain ⟨S, hSVC, hScard, _, ts, ss, htrees, hts_sum, hss_sum⟩ := hprefix VC.card le_rfl
  have hSVeq : S = VC := Finset.eq_of_subset_of_card_le hSVC hScard.ge
  obtain ⟨p_init, ha_init⟩ := h.exists_acyclic_proofTree
  have hinit_sub : ∀ e c₁ c₂, G.just e = .cong c₁ c₂ → e ∈ p_init.usedEdges → e ∈ S := by
    intro e c₁ c₂ hje hme
    have hve : G.ValidEdge e :=
      (ha_init.validEdge_of_mem_usedEdges hme).mono (withEdges_edgeSubset p_init.usedEdges_subset)
    rw [hSVeq]
    exact Finset.mem_filter.mpr
      ⟨mem_congEdges.mpr ⟨p_init.usedEdges_subset hme, by simp [hje]⟩, hve⟩
  obtain ⟨es, hch⟩ := edgeChain_of_proofTree_lt S p_init hinit_sub
  obtain ⟨es', hch', hnd'⟩ := exists_nodup_edgeChain hch
  let ts_step : E → ℕ := fun e ↦ if e ∈ S then ts e else 1
  let ss_step : E → ℕ := fun e ↦ if e ∈ S then ss e else 1
  have hstep_ok : ∀ e ∈ G.nonCongEdges ∪ S, ∀ a b, G.Links e a b →
      ∃ q : ProofTree G a b, q.treeSize ≤ ts_step e ∧ q.strictSize ≤ ss_step e := by
    intro e he a b hlink
    by_cases heS : e ∈ S
    · have heCong : e ∈ G.congEdges := (Finset.mem_filter.mp (hSVC heS)).1
      cases hje : G.just e with
      | eq =>
        have := (mem_congEdges.mp heCong).2
        simp [hje] at this
      | cong d₁ d₂ =>
        obtain ⟨sub, htsub, hssub⟩ := htrees e heS d₁ d₂ hje
        exact ⟨.congEdge e hlink hje sub,
          by simpa [ts_step, heS] using htsub,
          by simpa [ss_step, heS] using hssub⟩
    · have henc : e ∈ G.nonCongEdges := (Finset.mem_union.mp he).resolve_right heS
      have hje : G.just e = .eq := (mem_nonCongEdges.mp henc).2
      exact ⟨.eqEdge e hlink hje, by simp [ts_step, heS], by simp [ss_step, heS]⟩
  obtain ⟨p_raw, hts_raw, hss_raw⟩ :=
    proofTree_of_nodup_edgeChain ts_step ss_step hstep_ok hch' hnd'
  have hScong : S ⊆ G.congEdges := hSVC.trans (Finset.filter_subset _ _)
  rw [sum_union_nonCongEdges_step hScong ts] at hts_raw
  rw [sum_union_nonCongEdges_step hScong ss] at hss_raw
  obtain ⟨p, ha, htp, hsp, _, _⟩ := p_raw.exists_isAcyclic_le
  have hcard_le : S.card ≤ G.congEdges.card := Finset.card_le_card hScong
  have hpow_le : 2 ^ S.card ≤ 2 ^ G.congEdges.card := Nat.pow_le_pow_right (by omega) hcard_le
  have hpow_pos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  rw [← hScard] at hts_sum hss_sum
  refine ⟨p, ha, ?_, ?_⟩
  · calc p.treeSize ≤ p_raw.treeSize := htp
      _ ≤ G.dagSize + (2 ^ S.card - 1) * G.dagSize := by omega
      _ = 2 ^ S.card * G.dagSize := by
        have : (2 ^ S.card - 1) * G.dagSize + G.dagSize = 2 ^ S.card * G.dagSize := by
          cases h2 : 2 ^ S.card with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
      _ ≤ 2 ^ G.congEdges.card * G.dagSize := Nat.mul_le_mul_right _ hpow_le
  · have hlt_s : p.strictSize < 2 ^ S.card * (G.dagSize + 1) := by
      have hmul : (2 ^ S.card - 1) * (G.dagSize + 1) + (G.dagSize + 1) =
          2 ^ S.card * (G.dagSize + 1) := by
        cases h2 : 2 ^ S.card with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      omega
    exact lt_of_lt_of_le hlt_s (Nat.mul_le_mul_right _ hpow_le)

/-- Corollary: `minStrictSize` of any e-connected pair is strictly below
`2 ^ |C| * (|E \ C| + 1)`. -/
theorem minStrictSize_lt_exp_bound [DecidableEq E] {G : CGraph V E} {u v : V}
    (h : G.EConnected u v) :
    G.minStrictSize u v < ((2 ^ G.congEdges.card * (G.dagSize + 1) : ℕ) : ℕ∞) := by
  obtain ⟨p, _, _, hss⟩ := G.exists_proofTree_bounds h
  exact lt_of_le_of_lt (G.minStrictSize_le p) (ENat.natCast_lt_natCast.mpr hss)

/-- Corollary: `minTreeSize` of any e-connected pair is at most `2 ^ |C| * |E \ C|`. -/
theorem minTreeSize_le_exp_bound [DecidableEq E] {G : CGraph V E} {u v : V}
    (h : G.EConnected u v) :
    G.minTreeSize u v ≤ ((2 ^ G.congEdges.card * G.dagSize : ℕ) : ℕ∞) := by
  obtain ⟨p, _, hts, _⟩ := G.exists_proofTree_bounds h
  exact le_trans (G.minTreeSize_le p) (ENat.natCast_le_natCast.mpr hts)

end CGraph

/-! ### First-Order Term Congruence Closure Soundness -/

/-- The equational **congruence closure** of a set `A` of ground/open term equalities in a
first-order language `L` (`main.tex:699-706`). -/
inductive TermCongruenceClosure {L : FirstOrder.Language} {α : Type*}
    (A : Set (L.Term α × L.Term α)) : L.Term α → L.Term α → Prop
  /-- Every base equality `(t₁, t₂) ∈ A` holds in the congruence closure. -/
  | axiom_eq {t₁ t₂ : L.Term α} (h : (t₁, t₂) ∈ A) : TermCongruenceClosure A t₁ t₂
  /-- Reflexivity. -/
  | refl (t : L.Term α) : TermCongruenceClosure A t t
  /-- Symmetry. -/
  | symm {t₁ t₂ : L.Term α} (h : TermCongruenceClosure A t₁ t₂) : TermCongruenceClosure A t₂ t₁
  /-- Transitivity. -/
  | trans {t₁ t₂ t₃ : L.Term α} (h₁ : TermCongruenceClosure A t₁ t₂)
      (h₂ : TermCongruenceClosure A t₂ t₃) : TermCongruenceClosure A t₁ t₃
  /-- Congruence across function symbol application (`main.tex:699`). -/
  | cong {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term α)
      (h : ∀ i, TermCongruenceClosure A (ts₁ i) (ts₂ i)) :
      TermCongruenceClosure A (.func f ts₁) (.func f ts₂)

/-- Soundness of `TermCongruenceClosure` in every first-order `L.Structure` modeling `A`. -/
theorem TermCongruenceClosure.realize_eq {L : FirstOrder.Language} {α : Type*}
    {A : Set (L.Term α × L.Term α)} {M : Type*} [L.Structure M] {val : α → M}
    (hA : ∀ p ∈ A, p.1.realize val = p.2.realize val) {t₁ t₂ : L.Term α}
    (h : TermCongruenceClosure A t₁ t₂) : t₁.realize val = t₂.realize val := by
  induction h with
  | axiom_eq hp => exact hA _ hp
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong f ts₁ ts₂ _ ih =>
    simp only [FirstOrder.Language.Term.realize_func]
    congr 1
    funext i
    exact ih i

namespace CGraph

variable {V : Type u} {E : Type v}

/-- Term interpretation soundness for a c-graph (Definition 1, `main.tex:953-973`): each vertex
represents a first-order term `term v : L.Term α`, each non-congruence edge corresponds to an
input equality in `A`, and each congruence edge with `j(e) = (c₁ = c₂)` links two function
applications `f(ts₁)` and `f(ts₂)` that agree at all argument positions except one position `k`
holding `term c₁` and `term c₂`. -/
def TermSound (G : CGraph V E) {L : FirstOrder.Language} {α : Type*}
    (A : Set (L.Term α × L.Term α)) (term : V → L.Term α) : Prop :=
  (∀ e ∈ G.edges, G.just e = .eq →
      (term (G.fst e), term (G.snd e)) ∈ A ∨ (term (G.snd e), term (G.fst e)) ∈ A) ∧
  (∀ e ∈ G.edges, ∀ c₁ c₂, G.just e = .cong c₁ c₂ →
      ∃ (n : ℕ) (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term α) (k : Fin n),
        term (G.fst e) = .func f ts₁ ∧
        term (G.snd e) = .func f ts₂ ∧
        ((ts₁ k = term c₁ ∧ ts₂ k = term c₂) ∨ (ts₁ k = term c₂ ∧ ts₂ k = term c₁)) ∧
        ∀ i, i ≠ k → ts₁ i = ts₂ i)

/-- Characterization of `TermSound`. -/
theorem termSound_iff (G : CGraph V E) {L : FirstOrder.Language} {α : Type*}
    (A : Set (L.Term α × L.Term α)) (term : V → L.Term α) :
    G.TermSound A term ↔
      (∀ e ∈ G.edges, G.just e = .eq →
          (term (G.fst e), term (G.snd e)) ∈ A ∨ (term (G.snd e), term (G.fst e)) ∈ A) ∧
      (∀ e ∈ G.edges, ∀ c₁ c₂, G.just e = .cong c₁ c₂ →
          ∃ (n : ℕ) (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term α) (k : Fin n),
            term (G.fst e) = .func f ts₁ ∧
            term (G.snd e) = .func f ts₂ ∧
            ((ts₁ k = term c₁ ∧ ts₂ k = term c₂) ∨ (ts₁ k = term c₂ ∧ ts₂ k = term c₁)) ∧
            ∀ i, i ≠ k → ts₁ i = ts₂ i) :=
  Iff.rfl

/-- Every proof tree in a term-sound c-graph witnesses equality in `TermCongruenceClosure A`. -/
theorem TermSound.termCongruenceClosure_of_proofTree {G : CGraph V E}
    {L : FirstOrder.Language} {α : Type*} {A : Set (L.Term α × L.Term α)}
    {term : V → L.Term α} (hts : G.TermSound A term) {u v : V} (p : ProofTree G u v) :
    TermCongruenceClosure A (term u) (term v) := by
  induction p with
  | refl u => exact .refl (term u)
  | eqEdge e hl hj =>
    have hax := hts.1 e hl.edge_mem hj
    rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hax with h | h
      · exact .axiom_eq h
      · exact .symm (.axiom_eq h)
    · rcases hax with h | h
      · exact .symm (.axiom_eq h)
      · exact .axiom_eq h
  | congEdge e hl hj _ ih =>
    obtain ⟨n, f, ts₁, ts₂, k, h₁, h₂, hk, hother⟩ := hts.2 e hl.edge_mem _ _ hj
    have hcong : TermCongruenceClosure A (.func f ts₁) (.func f ts₂) := by
      refine .cong f ts₁ ts₂ fun i ↦ ?_
      by_cases hik : i = k
      · subst hik
        rcases hk with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
        · rw [hleft, hright]; exact ih
        · rw [hleft, hright]; exact .symm ih
      · rw [hother i hik]; exact .refl _
    rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h₁, h₂]; exact hcong
    · rw [h₁, h₂]; exact .symm hcong
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- **Soundness of c-graph proofs** (`main.tex:1007-1010`): if `u` and `v` are e-connected in a
term-sound c-graph `G`, then `term u` and `term v` are equal in the congruence closure of `A`. -/
theorem TermSound.termCongruenceClosure_of_eConnected [DecidableEq E] {G : CGraph V E}
    {L : FirstOrder.Language} {α : Type*} {A : Set (L.Term α × L.Term α)}
    {term : V → L.Term α} (hts : G.TermSound A term) {u v : V} (h : G.EConnected u v) :
    TermCongruenceClosure A (term u) (term v) := by
  obtain ⟨p, _⟩ := h.exists_acyclic_proofTree
  exact hts.termCongruenceClosure_of_proofTree p

/-- Semantic soundness: in any first-order `L.Structure` modeling `A`, e-connected vertices in a
term-sound c-graph evaluate to identical elements. -/
theorem TermSound.realize_eq_of_eConnected [DecidableEq E] {G : CGraph V E}
    {L : FirstOrder.Language} {α : Type*} {A : Set (L.Term α × L.Term α)}
    {term : V → L.Term α} (hts : G.TermSound A term)
    {M : Type*} [L.Structure M] {val : α → M}
    (hA : ∀ p ∈ A, p.1.realize val = p.2.realize val) {u v : V} (h : G.EConnected u v) :
    (term u).realize val = (term v).realize val :=
  (hts.termCongruenceClosure_of_eConnected h).realize_eq hA

end CGraph

end Papers.arxiv_2209_03398
