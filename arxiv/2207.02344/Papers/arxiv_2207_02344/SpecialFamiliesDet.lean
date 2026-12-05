module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Combinators
public import Papers.arxiv_2207_02344.Defs
public import Papers.arxiv_2207_02344.ExplicitSingleton
public import Papers.arxiv_2207_02344.MatchingLowerBound
public import Papers.arxiv_2207_02344.Singleton

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Deterministic Special Graph Families (Section 5 & Appendix B.3)

Deterministic non-adaptive upper and lower bounds for Overlapping-Product, Star, Clique, and
Matching graphs from Section 5 (`main.tex:521-642`) and Appendix B.3 (`main.tex:811-822`) of
Ron Kupfer and Noam Nisan, *"Finding a Hidden Edge"* (`arXiv:2207.02344`).

## Main definitions

* `detOverlappingProductAlg`: divide-and-conquer algorithm for Overlapping-Product graphs using
  `≤ n · ⌈log₂ n⌉` queries (Lemma `\label{thm:UDstar}`).
* `detCliqueAlg`: divide-and-conquer algorithm for Clique graphs using `ExplicitSingleton` in
  `≤ 40 · n` queries (Lemma `\label{thm:UDclique}`, Appendix B.3).
* `detMatchingAlg`: divide-and-conquer algorithm for Matching graphs using `singleEdgeKnownCenterOn`
  in `≤ 8 · n · (log₂ n)²` queries (`main.tex:608-625`).

## Main results

* `lemma_det_overlapping_product_upper`: Lemma `\label{thm:UDstar}` (`main.tex:530-551`).
* `lemma_det_star_upper`, `lemma_det_star_lower`: Star deterministic `n ⌈log₂ n⌉` upper bound and
  `n - 1` lower bound (`main.tex:555-567`).
* `lemma_det_clique_upper`, `lemma_det_clique_lower`: Lemma `\label{thm:UDclique}` (`O(n)` upper
  bound, `main.tex:571-573` & Appendix B.3) and `⌊n / 2⌋` lower bound (`main.tex:576-586`).
* `lemma_det_matching_upper`, `lemma_det_matching_lower`: Matching deterministic `O(n log₂² n)`
  upper bound (`main.tex:608-625`) and `⌊n / 2⌋` lower bound (`main.tex:629-639`).
-/

public section

namespace Papers.arxiv_2207_02344

section Helpers

/-- Exact equality `Nat.clog 2 n = Nat.ceil (Real.logb 2 n)` for `n ≥ 1`. -/
lemma nat_clog_two_eq_ceil_logb {n : ℕ} (hn : 1 ≤ n) :
    Nat.clog 2 n = Nat.ceil (Real.logb 2 (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have h1 : Real.logb 2 (n : ℝ) ≤ (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (n : ℝ))) := by
      calc (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
        _ ≤ (2 : ℝ) ^ ((Nat.ceil (Real.logb 2 (n : ℝ)) : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (n : ℝ))) := Real.rpow_natCast 2 _
    exact_mod_cast h2
  · rw [Nat.ceil_le]
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) n
    calc Real.logb 2 (n : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n)) :=
          Real.logb_le_logb_of_le (by norm_num) hn_pos hpow
      _ = (Nat.clog 2 n : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- Balanced bipartition of a finite set `S`: `S₁ ∪ S₂ = S`, `Disjoint S₁ S₂`,
`|S₁| = |S| / 2`, and `|S₂| = |S| - |S| / 2`. -/
private noncomputable def splitHalf {V : Type*} [DecidableEq V] (S : Finset V) :
    Finset V × Finset V :=
  let e : {x : V // x ∈ S} ≃ Fin S.card := Fintype.equivFin {x : V // x ∈ S} |>.trans
    (finCongr (Fintype.card_coe S))
  let S₁ : Finset V := S.attach.filter (fun x => (e x).1 < S.card / 2) |>.map
    ⟨Subtype.val, Subtype.val_injective⟩
  (S₁, S \ S₁)

private lemma splitHalf_spec {V : Type*} [DecidableEq V] (S : Finset V) :
    (splitHalf S).1 ∪ (splitHalf S).2 = S ∧ Disjoint (splitHalf S).1 (splitHalf S).2 ∧
    (splitHalf S).1.card = S.card / 2 ∧ (splitHalf S).2.card = S.card - S.card / 2 := by
  dsimp only [splitHalf]
  let e : {x : V // x ∈ S} ≃ Fin S.card :=
    (Fintype.equivFin {x : V // x ∈ S}).trans (finCongr (Fintype.card_coe S))
  let S₁ : Finset V := (S.attach.filter fun x => (e x).1 < S.card / 2).map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hS₁_sub : S₁ ⊆ S := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
    exact x.2
  have hcard1 : S₁.card = S.card / 2 := by
    rw [Finset.card_map]
    have hbij : (S.attach.filter fun x => (e x).1 < S.card / 2).card =
        (Finset.univ.filter fun i : Fin S.card => i.1 < S.card / 2).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ hEq; exact e.injective hEq
      · intro i hi
        refine ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, e.apply_symm_apply i⟩
        simpa using (Finset.mem_filter.mp hi).2
    rw [hbij]
    have hcard_lt : (Finset.univ.filter fun i : Fin S.card => i.1 < S.card / 2).card =
        (Finset.range (S.card / 2)).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ hEq; exact Fin.ext hEq
      · intro j hj
        have hlt : j < S.card / 2 := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hcard_lt, Finset.card_range]
  refine ⟨Finset.union_sdiff_of_subset hS₁_sub, Finset.disjoint_sdiff, hcard1, ?_⟩
  rw [Finset.card_sdiff_of_subset hS₁_sub, hcard1]

/-- Key `clog` halving inequality: for `k ≥ 2`, `Nat.clog 2 ((k + 1) / 2) + 1 ≤ Nat.clog 2 k`. -/
private lemma clog_half_add_one_le {k : ℕ} (hk : 2 ≤ k) :
    Nat.clog 2 ((k + 1) / 2) + 1 ≤ Nat.clog 2 k := by
  have ht_pos : 1 ≤ Nat.clog 2 k := by
    have : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hle : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have hhalf : (k + 1) / 2 ≤ 2 ^ (Nat.clog 2 k - 1) := by
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega
  have hclog : Nat.clog 2 ((k + 1) / 2) ≤ Nat.clog 2 k - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hhalf
  omega

/-- Auxiliary sum-type concatenator for deterministic algorithms with a custom combinator. -/
private noncomputable def concatThree {V α β γ δ : Type*}
    (a₁ : DetNonAdaptiveAlg V α) (a₂ : DetNonAdaptiveAlg V β) (a₃ : DetNonAdaptiveAlg V γ)
    (comb : α → β → γ → δ) : DetNonAdaptiveAlg V δ := by
  classical
  let idx := Fin a₁.numQueries ⊕ Fin a₂.numQueries ⊕ Fin a₃.numQueries
  let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  exact
    { numQueries := Fintype.card idx
      queries := fun k =>
        match e.symm k with
        | .inl i => a₁.queries i
        | .inr (.inl j) => a₂.queries j
        | .inr (.inr l) => a₃.queries l
      decode := fun ans =>
        comb
          (a₁.decode fun i => ans (e (.inl i)))
          (a₂.decode fun j => ans (e (.inr (.inl j))))
          (a₃.decode fun l => ans (e (.inr (.inr l)))) }

private lemma concatThree_numQueries {V α β γ δ : Type*}
    (a₁ : DetNonAdaptiveAlg V α) (a₂ : DetNonAdaptiveAlg V β) (a₃ : DetNonAdaptiveAlg V γ)
    (comb : α → β → γ → δ) :
    (concatThree a₁ a₂ a₃ comb).numQueries = a₁.numQueries + a₂.numQueries + a₃.numQueries := by
  classical
  change Fintype.card (Fin a₁.numQueries ⊕ Fin a₂.numQueries ⊕ Fin a₃.numQueries) = _
  simp [add_assoc]

private lemma concatThree_eval {V α β γ δ : Type*}
    (a₁ : DetNonAdaptiveAlg V α) (a₂ : DetNonAdaptiveAlg V β) (a₃ : DetNonAdaptiveAlg V γ)
    (comb : α → β → γ → δ) (G : SimpleGraph V) :
    (concatThree a₁ a₂ a₃ comb).eval G = comb (a₁.eval G) (a₂.eval G) (a₃.eval G) := by
  classical
  unfold concatThree
  simp only [DetNonAdaptiveAlg.eval_eq_decode]
  congr 1 <;> congr 1 <;> funext i <;>
    simp only [Equiv.symm_apply_apply, DetNonAdaptiveAlg.answers_apply]

/-- Specification for edge-finding restricted to the induced subgraph on `S`. -/
private def FindsEdgeOn {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (out : Option (Sym2 V)) : Prop :=
  (∀ e : Sym2 V, out = some e → e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∈ S) ∧
  ((∃ u ∈ S, ∃ v ∈ S, G.Adj u v) → out.isSome)

end Helpers

section OverlappingProduct

/-- Cross-edge detector for Overlapping-Product graphs when neither `S₁` nor `S₂` has an internal
edge (`main.tex:540-549`): asks `Q({v} ∪ S₂)` for `v ∈ S₁` and `Q({w} ∪ S₁)` for `w ∈ S₂`. -/
private noncomputable def overlappingCrossAlg {V : Type*} [DecidableEq V]
    (S₁ S₂ : Finset V) : DetNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical
  let idx := {v : V // v ∈ S₁} ⊕ {w : V // w ∈ S₂}
  let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  exact
    { numQueries := Fintype.card idx
      queries := fun k =>
        match e.symm k with
        | .inl v => insert v.1 S₂
        | .inr w => insert w.1 S₁
      decode := fun ans =>
        if h₁ : ∃ v : {v : V // v ∈ S₁}, ans (e (.inl v)) = true then
          if h₂ : ∃ w : {w : V // w ∈ S₂}, ans (e (.inr w)) = true then
            some s(h₁.choose.1, h₂.choose.1)
          else none
        else none }

private lemma overlappingCrossAlg_numQueries {V : Type*} [DecidableEq V] (S₁ S₂ : Finset V) :
    (overlappingCrossAlg S₁ S₂).numQueries = S₁.card + S₂.card := by
  classical
  change Fintype.card ({v : V // v ∈ S₁} ⊕ {w : V // w ∈ S₂}) = _
  simp

private lemma overlappingCrossAlg_correct {V : Type*} [DecidableEq V]
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    {G : SimpleGraph V} (hOP : IsOverlappingProductGraph G)
    (hno1 : ∀ x ∈ S₁, ∀ y ∈ S₁, ¬ G.Adj x y)
    (hno2 : ∀ x ∈ S₂, ∀ y ∈ S₂, ¬ G.Adj x y) :
    FindsEdgeOn G (S₁ ∪ S₂) ((overlappingCrossAlg S₁ S₂).eval G) := by
  classical
  rcases hOP with ⟨A, B, hG⟩
  let idx := {v : V // v ∈ S₁} ⊕ {w : V // w ∈ S₂}
  let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  have hans1 : ∀ v : {v : V // v ∈ S₁},
      isQuery G (insert v.1 S₂) = true ↔ ∃ u ∈ S₂, G.Adj v.1 u := by
    intro v
    rw [isQuery_eq_true_iff]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      rcases Finset.mem_insert.mp ha with rfl | ha2
      · rcases Finset.mem_insert.mp hb with rfl | hb2
        · exact (G.loopless.irrefl _ hab).elim
        · exact ⟨b, hb2, hab⟩
      · rcases Finset.mem_insert.mp hb with rfl | hb2
        · exact ⟨a, ha2, hab.symm⟩
        · exact (hno2 a ha2 b hb2 hab).elim
    · rintro ⟨u, hu2, hvu⟩
      exact ⟨v.1, Finset.mem_insert_self _ _, u, Finset.mem_insert_of_mem hu2, hvu⟩
  have hans2 : ∀ w : {w : V // w ∈ S₂},
      isQuery G (insert w.1 S₁) = true ↔ ∃ x ∈ S₁, G.Adj w.1 x := by
    intro w
    rw [isQuery_eq_true_iff]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact (G.loopless.irrefl _ hab).elim
        · exact ⟨b, hb1, hab⟩
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact ⟨a, ha1, hab.symm⟩
        · exact (hno1 a ha1 b hb1 hab).elim
    · rintro ⟨x, hx1, hwx⟩
      exact ⟨w.1, Finset.mem_insert_self _ _, x, Finset.mem_insert_of_mem hx1, hwx⟩
  have heval_eq : (overlappingCrossAlg S₁ S₂).eval G =
      if h₁ : ∃ v : {v : V // v ∈ S₁}, isQuery G (insert v.1 S₂) = true then
        if h₂ : ∃ w : {w : V // w ∈ S₂}, isQuery G (insert w.1 S₁) = true then
          some s(h₁.choose.1, h₂.choose.1)
        else none
      else none := by
    unfold overlappingCrossAlg
    rw [DetNonAdaptiveAlg.eval_mk]
    simp only [Equiv.symm_apply_apply]
  rw [heval_eq]
  refine ⟨?_, ?_⟩
  · intro edge hedge
    split_ifs at hedge with h₁ h₂
    injection hedge with hEq
    subst hEq
    set v := h₁.choose
    set w := h₂.choose
    obtain ⟨u, hu2, hvu⟩ := (hans1 v).mp h₁.choose_spec
    obtain ⟨x, hx1, hwx⟩ := (hans2 w).mp h₂.choose_spec
    have hvw_ne : v.1 ≠ w.1 := fun h => Finset.disjoint_left.mp hdisj v.2 (h ▸ w.2)
    have hvw_adj : G.Adj v.1 w.1 := by
      rw [hG] at hvu hwx ⊢
      refine ⟨hvw_ne, ?_⟩
      rcases hvu.2 with ⟨hvA, huB⟩ | ⟨hvB, huA⟩
      · by_cases hwB : w.1 ∈ B
        · exact Or.inl ⟨hvA, hwB⟩
        · rcases hwx.2 with ⟨hwA, _⟩ | ⟨hwB', _⟩
          · have huw_ne : u ≠ w.1 := fun h => hwB (h ▸ huB)
            exact (hno2 u hu2 w.1 w.2 ((hG u w.1).mpr ⟨huw_ne, Or.inr ⟨huB, hwA⟩⟩)).elim
          · exact (hwB hwB').elim
      · by_cases hwA : w.1 ∈ A
        · exact Or.inr ⟨hvB, hwA⟩
        · rcases hwx.2 with ⟨hwA', _⟩ | ⟨hwB, _⟩
          · exact (hwA hwA').elim
          · have huw_ne : u ≠ w.1 := fun h => hwA (h ▸ huA)
            exact (hno2 u hu2 w.1 w.2 ((hG u w.1).mpr ⟨huw_ne, Or.inl ⟨huA, hwB⟩⟩)).elim
    refine ⟨hvw_adj, fun z hz => ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Finset.mem_union_left S₂ v.2
    · exact Finset.mem_union_right S₁ w.2
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact (hno1 a ha1 b hb1 hab).elim
    · have h₁ : ∃ v : {v : V // v ∈ S₁}, isQuery G (insert v.1 S₂) = true :=
        ⟨⟨a, ha1⟩, (hans1 ⟨a, ha1⟩).mpr ⟨b, hb2, hab⟩⟩
      have h₂ : ∃ w : {w : V // w ∈ S₂}, isQuery G (insert w.1 S₁) = true :=
        ⟨⟨b, hb2⟩, (hans2 ⟨b, hb2⟩).mpr ⟨a, ha1, hab.symm⟩⟩
      simp [h₁, h₂]
    · have h₁ : ∃ v : {v : V // v ∈ S₁}, isQuery G (insert v.1 S₂) = true :=
        ⟨⟨b, hb1⟩, (hans1 ⟨b, hb1⟩).mpr ⟨a, ha2, hab.symm⟩⟩
      have h₂ : ∃ w : {w : V // w ∈ S₂}, isQuery G (insert w.1 S₁) = true :=
        ⟨⟨a, ha2⟩, (hans2 ⟨a, ha2⟩).mpr ⟨b, hb1, hab⟩⟩
      simp [h₁, h₂]
    · exact (hno2 a ha2 b hb2 hab).elim

/-- Recursive divide-and-conquer algorithm for Overlapping-Product graphs on subset `S`
(Lemma `\label{thm:UDstar}`, `main.tex:530-551`). -/
private noncomputable def detOverlappingProductAlgOn {V : Type*} [DecidableEq V] (S : Finset V) :
    DetNonAdaptiveAlg V (Option (Sym2 V)) :=
  if h : S.card ≤ 1 then
    ⟨0, Fin.elim0, fun _ => none⟩
  else
    let p := splitHalf S
    have hcard : p.1.card < S.card ∧ p.2.card < S.card := by
      have hs := splitHalf_spec S
      dsimp only [p]
      omega
    concatThree
      (detOverlappingProductAlgOn p.1)
      (detOverlappingProductAlgOn p.2)
      (overlappingCrossAlg p.1 p.2)
      (fun r₁ r₂ r₃ => match r₁ with
        | some e => some e
        | none => match r₂ with | some e => some e | none => r₃)
termination_by S.card
decreasing_by
  · exact hcard.1
  · exact hcard.2

/-- Unpacked cardinality and partition properties of `splitHalf S` when `S.card = k ≥ 2`. -/
private lemma splitHalf_card_bounds {V : Type*} [DecidableEq V] (S : Finset V) {k : ℕ}
    (hn : S.card = k) (hnot1 : ¬ S.card ≤ 1) :
    2 ≤ k ∧ (splitHalf S).1 ∪ (splitHalf S).2 = S ∧ Disjoint (splitHalf S).1 (splitHalf S).2 ∧
    (splitHalf S).1.card = k / 2 ∧ (splitHalf S).2.card = k - k / 2 ∧
    (splitHalf S).1.card < k ∧ (splitHalf S).2.card < k := by
  have hk2 : 2 ≤ k := by omega
  have hsp := splitHalf_spec S
  have hC1 : (splitHalf S).1.card = k / 2 := by rw [hsp.2.2.1, hn]
  have hC2 : (splitHalf S).2.card = k - k / 2 := by rw [hsp.2.2.2, hn]
  exact ⟨hk2, hsp.1, hsp.2.1, hC1, hC2, by omega, by omega⟩

private lemma detOverlappingProductAlgOn_spec {V : Type*} [DecidableEq V] (S : Finset V) :
    (detOverlappingProductAlgOn S).numQueries ≤ S.card * Nat.clog 2 S.card ∧
    ∀ G : SimpleGraph V, IsOverlappingProductGraph G →
      FindsEdgeOn G S ((detOverlappingProductAlgOn S).eval G) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    unfold detOverlappingProductAlgOn
    split_ifs with h1
    · refine ⟨Nat.zero_le _, fun G _ => ⟨fun _ h => (by cases h), ?_⟩⟩
      rintro ⟨u, hu, v, hv, huv⟩
      exact (huv.ne (Finset.card_le_one.mp h1 u hu v hv)).elim
    · dsimp only
      obtain ⟨hk2, hU, hD, hC1, hC2, hlt1, hlt2⟩ := splitHalf_card_bounds S hn h1
      set S₁ := (splitHalf S).1
      set S₂ := (splitHalf S).2
      have ⟨hih1, hih2⟩ := And.intro (ih S₁.card hlt1 S₁ rfl) (ih S₂.card hlt2 S₂ rfl)
      refine ⟨?_, fun G hOP => ?_⟩
      · rw [concatThree_numQueries, overlappingCrossAlg_numQueries]
        have hclog1 : Nat.clog 2 S₁.card ≤ Nat.clog 2 k - 1 := by
          have h1 : S₁.card ≤ (k + 1) / 2 := by omega
          have h2 : Nat.clog 2 S₁.card ≤ Nat.clog 2 ((k + 1) / 2) := Nat.clog_mono_right 2 h1
          have h3 := clog_half_add_one_le hk2
          omega
        have hclog2 : Nat.clog 2 S₂.card ≤ Nat.clog 2 k - 1 := by
          have h1 : S₂.card ≤ (k + 1) / 2 := by omega
          have h2 : Nat.clog 2 S₂.card ≤ Nat.clog 2 ((k + 1) / 2) := Nat.clog_mono_right 2 h1
          have h3 := clog_half_add_one_le hk2
          omega
        have ht_ge1 : 1 ≤ Nat.clog 2 k := by
          have : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
          omega
        calc (detOverlappingProductAlgOn S₁).numQueries +
              (detOverlappingProductAlgOn S₂).numQueries + (S₁.card + S₂.card)
            ≤ S₁.card * Nat.clog 2 S₁.card + S₂.card * Nat.clog 2 S₂.card +
                (S₁.card + S₂.card) := by
              omega
          _ ≤ S₁.card * (Nat.clog 2 k - 1) + S₂.card * (Nat.clog 2 k - 1) +
                (S₁.card + S₂.card) := by
              have ha := Nat.mul_le_mul_left S₁.card hclog1
              have hb := Nat.mul_le_mul_left S₂.card hclog2
              omega
          _ = (S₁.card + S₂.card) * (Nat.clog 2 k - 1 + 1) := by ring
          _ = k * Nat.clog 2 k := by
              rw [Nat.sub_add_cancel ht_ge1, show S₁.card + S₂.card = k by omega]
      · rw [concatThree_eval]
        have hf1 := hih1.2 G hOP
        have hf2 := hih2.2 G hOP
        cases hr1 : (detOverlappingProductAlgOn S₁).eval G with
        | some e =>
          rcases hf1.1 e hr1 with ⟨heG, hsub1⟩
          refine ⟨fun e' h => ?_, fun _ => by simp⟩
          injection h with hEq; subst hEq
          exact ⟨heG, fun w hw => hU ▸ Finset.mem_union_left S₂ (hsub1 w hw)⟩
        | none =>
          cases hr2 : (detOverlappingProductAlgOn S₂).eval G with
          | some e =>
            rcases hf2.1 e hr2 with ⟨heG, hsub2⟩
            refine ⟨fun e' h => ?_, fun _ => by simp⟩
            injection h with hEq; subst hEq
            exact ⟨heG, fun w hw => hU ▸ Finset.mem_union_right S₁ (hsub2 w hw)⟩
          | none =>
            have hno1 : ∀ x ∈ S₁, ∀ y ∈ S₁, ¬ G.Adj x y := by
              intro x hx y hy hxy
              have := hf1.2 ⟨x, hx, y, hy, hxy⟩
              rw [hr1] at this; simp at this
            have hno2 : ∀ x ∈ S₂, ∀ y ∈ S₂, ¬ G.Adj x y := by
              intro x hx y hy hxy
              have := hf2.2 ⟨x, hx, y, hy, hxy⟩
              rw [hr2] at this; simp at this
            simpa [hU] using overlappingCrossAlg_correct hD hOP hno1 hno2

/-- Deterministic non-adaptive algorithm for Overlapping-Product graphs (Lemma `\label{thm:UDstar}`,
`main.tex:530-551`). -/
noncomputable def detOverlappingProductAlg (V : Type*) [Fintype V] :
    DetNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical exact detOverlappingProductAlgOn (Finset.univ : Finset V)

/-- **Lemma `\label{thm:UDstar}`** (`main.tex:530-551`):
There exists a deterministic non-adaptive IS algorithm for Overlapping-Product graphs on `V`
(`n ≥ 1`) using at most `n · ⌈log₂ n⌉` queries. -/
theorem lemma_det_overlapping_product_upper (V : Type*) [Fintype V] (hn : 1 ≤ Fintype.card V) :
    (detOverlappingProductAlg V).numQueries ≤
      Fintype.card V * Nat.ceil (Real.logb 2 (Fintype.card V : ℝ)) ∧
    DetFindsEdge (detOverlappingProductAlg V) {G | IsOverlappingProductGraph G} := by
  classical
  have hspec := detOverlappingProductAlgOn_spec (Finset.univ : Finset V)
  refine ⟨?_, fun G hOP => ?_⟩
  · have hq := hspec.1
    rw [Finset.card_univ, nat_clog_two_eq_ceil_logb hn] at hq
    exact hq
  · have hfe := hspec.2 G hOP
    refine ⟨fun e he => (hfe.1 e he).1, fun hne => hfe.2 ?_⟩
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, he⟩

end OverlappingProduct

section StarDeterministic

/-- Deterministic Star upper bound (`n ⌈log₂ n⌉`), immediate corollary of
`lemma_det_overlapping_product_upper`. -/
theorem lemma_det_star_upper (V : Type*) [Fintype V] (hn : 1 ≤ Fintype.card V) :
    (detOverlappingProductAlg V).numQueries ≤
      Fintype.card V * Nat.ceil (Real.logb 2 (Fintype.card V : ℝ)) ∧
    DetFindsEdge (detOverlappingProductAlg V) {G | IsStarGraph G} := by
  have ⟨hq, hfe⟩ := lemma_det_overlapping_product_upper V hn
  exact ⟨hq, fun G hstar => hfe G (isOverlappingProductGraph_of_star hstar)⟩

/-- **Section 5.2, Lemma** (`main.tex:555-567`):
Any deterministic non-adaptive IS algorithm for edge finding in Star graphs on `V` requires at
least `|V| - 1` queries. -/
theorem lemma_det_star_lower {V : Type*} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (alg : DetNonAdaptiveAlg V (Option (Sym2 V))) (h : DetFindsEdge alg {G | IsStarGraph G}) :
    Fintype.card V - 1 ≤ alg.numQueries := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let U := {u : V // u ≠ v₀}
  have hcardU : Fintype.card U = Fintype.card V - 1 := by
    have h1 : Fintype.card U = (Finset.univ.erase v₀).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
         fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
  rw [← hcardU]
  let Q : Fin alg.numQueries → Finset U := fun i =>
    if v₀ ∈ alg.queries i then Finset.univ.filter (fun u : U => u.1 ∈ alg.queries i) else ∅
  let dec : (Fin alg.numQueries → Bool) → Option U := fun ans =>
    match alg.decode ans with
    | none => none
    | some e =>
      if h : ∃ u : U, e = s(v₀, u.1) then some h.choose else none
  let graphOf (E : Finset U) : SimpleGraph V :=
    starGraph v₀ (E.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hans : ∀ (E : Finset U) (i : Fin alg.numQueries),
      alg.answers (graphOf E) i = decide (∃ x ∈ E, x ∈ Q i) := by
    intro E i
    apply Bool.eq_iff_iff.mpr
    simp only [DetNonAdaptiveAlg.answers_apply, isQuery_eq_true_iff, decide_eq_true_eq, graphOf,
      starGraph_adj, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, b, hb, hab, ⟨rfl, u, huE, rfl⟩ | ⟨rfl, u, huE, rfl⟩⟩
      · refine ⟨u, huE, ?_⟩
        simp [Q, ha, hb]
      · refine ⟨u, huE, ?_⟩
        simp [Q, hb, ha]
    · rintro ⟨u, huE, huQ⟩
      by_cases hv : v₀ ∈ alg.queries i
      · simp only [Q, hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at huQ
        exact ⟨v₀, hv, u.1, huQ, u.2.symm, Or.inl ⟨rfl, u, huE, rfl⟩⟩
      · simp [Q, hv] at huQ
  refine katona_or_query_lower_bound Q dec ?_ ?_
  · intro E u hu
    have hans_fun : (fun i => decide (∃ x ∈ E, x ∈ Q i)) = alg.answers (graphOf E) :=
      funext fun i => (hans E i).symm
    rw [hans_fun] at hu
    have hfe := h (graphOf E) (isStarGraph_starGraph v₀ _)
    dsimp only [dec] at hu
    cases hdec : alg.decode (alg.answers (graphOf E)) with
    | none => rw [hdec] at hu; cases hu
    | some e =>
      rw [hdec] at hu
      dsimp only at hu
      split_ifs at hu with hex
      injection hu with hu_eq
      subst hu_eq
      have he_mem : e ∈ (graphOf E).edgeSet := hfe.1 e hdec
      rw [hex.choose_spec] at he_mem
      rcases he_mem.2 with ⟨_, hmem⟩ | ⟨hEq, _⟩
      · rcases Finset.mem_map.mp hmem with ⟨w, hwE, hEq⟩
        have hw : w = hex.choose := Subtype.ext hEq
        rwa [← hw]
      · exact (hex.choose.2 hEq).elim
  · intro E hE
    have hans_fun : (fun i => decide (∃ x ∈ E, x ∈ Q i)) = alg.answers (graphOf E) :=
      funext fun i => (hans E i).symm
    rw [hans_fun]
    rcases hE with ⟨u, huE⟩
    have hG_ne : (graphOf E).edgeSet.Nonempty :=
      ⟨s(v₀, u.1), u.2.symm, Or.inl ⟨rfl, Finset.mem_map.mpr ⟨u, huE, rfl⟩⟩⟩
    have hfe := h (graphOf E) (isStarGraph_starGraph v₀ _)
    rcases Option.isSome_iff_exists.mp (hfe.2 hG_ne) with ⟨e, he_dec⟩
    have he_mem : e ∈ (graphOf E).edgeSet := hfe.1 e he_dec
    have hex : ∃ w : U, e = s(v₀, w.1) := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases he_mem.2 with ⟨ha, hmem⟩ | ⟨hb, hmem⟩
        · rcases Finset.mem_map.mp hmem with ⟨w, _, hw⟩
          exact ⟨w, by dsimp only at ha hw; rw [ha, ← hw]; rfl⟩
        · rcases Finset.mem_map.mp hmem with ⟨w, _, hw⟩
          exact ⟨w, by dsimp only at hb hw; rw [hb, ← hw, Sym2.eq_swap]; rfl⟩
    change alg.decode (alg.answers (graphOf E)) = some e at he_dec
    dsimp only [dec]
    rw [he_dec]
    simp [hex]

end StarDeterministic

section CliqueDeterministic

/-- Chosen explicit singleton-with-empty base algorithm on `{v // v ∈ S}`. -/
private noncomputable def explicitSingletonBase {V : Type*} (S : Finset V) (hS : 2 ≤ S.card) :
    DetNonAdaptiveAlg {v : V // v ∈ S} (Option (Sym2 {v : V // v ∈ S})) :=
  (lemma_explicit_singleton_with_empty {v : V // v ∈ S} (by rwa [Fintype.card_coe])).choose

/-- Lifted explicit singleton-with-empty algorithm (`⌈4 log₂ |S|⌉ + 1` queries) on subset `S`. -/
private noncomputable def explicitSingletonWithEmptyOn {V : Type*} (S : Finset V)
    (hS : 2 ≤ S.card) : DetNonAdaptiveAlg V (Option (Sym2 V)) :=
  let base := explicitSingletonBase S hS
  { numQueries := base.numQueries
    queries := fun i => (base.queries i).map ⟨Subtype.val, Subtype.val_injective⟩
    decode := fun ans => (base.decode ans).map (Sym2.map Subtype.val) }

private lemma explicitSingletonWithEmptyOn_spec {V : Type*} (S : Finset V) (hS : 2 ≤ S.card) :
    (explicitSingletonWithEmptyOn S hS).numQueries ≤
      Nat.ceil (4 * Real.logb 2 (S.card : ℝ)) + 1 ∧
    ∀ G : SimpleGraph V,
      ((G.induce (S : Set V)).edgeSet = ∅ ∨ IsSingletonGraph (G.induce (S : Set V))) →
      FindsEdgeOn G S ((explicitSingletonWithEmptyOn S hS).eval G) := by
  have hspec :=
    (lemma_explicit_singleton_with_empty {v : V // v ∈ S} (by rwa [Fintype.card_coe])).choose_spec
  change (explicitSingletonBase S hS).numQueries ≤
      Nat.ceil (4 * Real.logb 2 (Fintype.card {v : V // v ∈ S} : ℝ)) + 1 ∧
    ∀ G : SimpleGraph {v : V // v ∈ S},
      (G.edgeSet = ∅ ∨ IsSingletonGraph G) →
      FindsEdge G ((explicitSingletonBase S hS).eval G) at hspec
  set base := explicitSingletonBase S hS
  refine ⟨by simpa [explicitSingletonWithEmptyOn, Fintype.card_coe] using hspec.1, fun G hle1 => ?_⟩
  have hans : (fun i => isQuery G ((base.queries i).map ⟨Subtype.val, Subtype.val_injective⟩)) =
      base.answers (G.induce (S : Set V)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [DetNonAdaptiveAlg.answers_apply, isQuery_eq_true_iff, Finset.mem_map,
      Function.Embedding.coeFn_mk, SimpleGraph.induce_adj]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩; exact ⟨a, ha, b, hb, hab⟩
    · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, hab⟩
  have heval : (explicitSingletonWithEmptyOn S hS).eval G =
      (base.eval (G.induce (S : Set V))).map (Sym2.map Subtype.val) := by
    unfold explicitSingletonWithEmptyOn
    rw [DetNonAdaptiveAlg.eval_mk, DetNonAdaptiveAlg.eval_eq_decode, hans]
  rw [heval]
  have hfe := hspec.2 (G.induce (S : Set V)) hle1
  rcases hle1 with h0 | hsing
  · have hnone : base.eval (G.induce (S : Set V)) = none := by
      cases hout : base.eval (G.induce (S : Set V)) with
      | none => rfl
      | some e =>
        have hm : e ∈ (G.induce (S : Set V)).edgeSet := hfe.1 e hout
        rw [h0] at hm; exact (Set.notMem_empty e hm).elim
    rw [hnone]
    refine ⟨fun _ h => (by cases h), ?_⟩
    rintro ⟨u, hu, v, hv, huv⟩
    have hm : s((⟨u, hu⟩ : {x // x ∈ S}), ⟨v, hv⟩) ∈ (G.induce (S : Set V)).edgeSet := huv
    rw [h0] at hm
    exact (Set.notMem_empty _ hm).elim
  · rcases hsing with ⟨e₀, he₀⟩
    have hne : (G.induce (S : Set V)).edgeSet.Nonempty := by
      rw [he₀]; exact Set.singleton_nonempty e₀
    rcases (findsEdge_iff_of_nonempty hne _).mp hfe with ⟨e₁, he₁, hdec⟩
    rw [hdec]
    refine ⟨fun e he => ?_, fun _ => by simp⟩
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    induction e₁ using Sym2.ind with
    | _ a b =>
      refine ⟨he₁, fun w hw => ?_⟩
      rcases Sym2.mem_map.mp hw with ⟨z, _, rfl⟩
      exact z.2

/-- Divide-and-conquer deterministic algorithm for Clique graphs on subset `S`
(Lemma `\label{thm:UDclique}`, Appendix B.3, `main.tex:816-821`). -/
private noncomputable def detCliqueAlgOn {V : Type*} [DecidableEq V] (S : Finset V) :
    DetNonAdaptiveAlg V (Option (Sym2 V)) :=
  if h : S.card ≤ 1 then
    ⟨0, Fin.elim0, fun _ => none⟩
  else
    let p := splitHalf S
    have hcard : p.1.card < S.card ∧ p.2.card < S.card := by
      have hs := splitHalf_spec S
      dsimp only [p]
      omega
    concatThree
      (detCliqueAlgOn p.1)
      (detCliqueAlgOn p.2)
      (explicitSingletonWithEmptyOn S (by omega))
      (fun r₁ r₂ r₃ => match r₁ with
        | some e => some e
        | none => match r₂ with | some e => some e | none => r₃)
termination_by S.card
decreasing_by
  · exact hcard.1
  · exact hcard.2

private lemma detCliqueAlgOn_spec {V : Type*} [DecidableEq V] (S : Finset V) :
    ((detCliqueAlgOn S).numQueries + if S.card ≤ 1 then 0 else 16 * Nat.clog 2 S.card + 24) ≤
      40 * S.card ∧
    ∀ G : SimpleGraph V, IsCliqueGraph G → FindsEdgeOn G S ((detCliqueAlgOn S).eval G) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    unfold detCliqueAlgOn
    by_cases h1 : S.card ≤ 1
    · have hk1 : k ≤ 1 := by omega
      simp only [h1, hk1, ↓reduceIte, ↓reduceDIte]
      refine ⟨by simp, fun G _ => ⟨fun _ h => (by cases h), ?_⟩⟩
      rintro ⟨u, hu, v, hv, huv⟩
      exact (huv.ne (Finset.card_le_one.mp h1 u hu v hv)).elim
    · have hk_not1 : ¬ k ≤ 1 := by omega
      simp only [h1, hk_not1, ↓reduceIte, ↓reduceDIte]
      obtain ⟨hk2, hU, hD, hC1, hC2, hlt1, hlt2⟩ := splitHalf_card_bounds S hn h1
      set S₁ := (splitHalf S).1
      set S₂ := (splitHalf S).2
      have ⟨hih1, hih2⟩ := And.intro (ih S₁.card hlt1 S₁ rfl) (ih S₂.card hlt2 S₂ rfl)
      have hexp := explicitSingletonWithEmptyOn_spec S (by omega)
      refine ⟨?_, fun G hCl => ?_⟩
      · rw [concatThree_numQueries]
        have hceil4 : Nat.ceil (4 * Real.logb 2 (S.card : ℝ)) ≤ 4 * Nat.clog 2 k := by
          rw [hn, nat_clog_two_eq_ceil_logb (by omega)]
          rw [Nat.ceil_le]
          have h1 : Real.logb 2 (k : ℝ) ≤ (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) := Nat.le_ceil _
          push_cast; linarith
        have h3_le : (explicitSingletonWithEmptyOn S (by omega)).numQueries ≤
            4 * Nat.clog 2 k + 1 := by
          have := hexp.1; omega
        by_cases hk4 : k ≤ 4
        · have ht_le : Nat.clog 2 k ≤ 2 :=
            (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
          have hq1 := hih1.1
          have hq2 := hih2.1
          have h12 : (detCliqueAlgOn S₁).numQueries ≤ 40 * S₁.card := by omega
          have h22 : (detCliqueAlgOn S₂).numQueries ≤ 40 * S₂.card := by omega
          have hclog2 : Nat.clog 2 2 = 1 :=
            le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num))
              ((Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num))
          -- Check small k ∈ {2, 3, 4} explicitly!
          interval_cases k
          · have hq1_0 : (detCliqueAlgOn S₁).numQueries = 0 := by
              have : S₁.card = 1 := by omega
              unfold detCliqueAlgOn; simp [this]
            have hq2_0 : (detCliqueAlgOn S₂).numQueries = 0 := by
              have : S₂.card = 1 := by omega
              unfold detCliqueAlgOn; simp [this]
            omega
          · have hq1_0 : (detCliqueAlgOn S₁).numQueries = 0 := by
              have : S₁.card = 1 := by omega
              unfold detCliqueAlgOn; simp [this]
            have ht3 : Nat.clog 2 3 = 2 := by
              apply le_antisymm
              · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
              · exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num)
            have ht2 : Nat.clog 2 S₂.card = 1 := by
              have : S₂.card = 2 := by omega
              rw [this, hclog2]
            have hS2_gt1 : ¬ S₂.card ≤ 1 := by omega
            simp only [hS2_gt1, ↓reduceIte, ht2] at hq2
            omega
          · have ht4 : Nat.clog 2 4 = 2 := by
              apply le_antisymm
              · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
              · exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num)
            have ht1 : Nat.clog 2 S₁.card = 1 := by
              have : S₁.card = 2 := by omega
              rw [this, hclog2]
            have ht2 : Nat.clog 2 S₂.card = 1 := by
              have : S₂.card = 2 := by omega
              rw [this, hclog2]
            have hS1_gt1 : ¬ S₁.card ≤ 1 := by omega
            have hS2_gt1 : ¬ S₂.card ≤ 1 := by omega
            simp only [hS1_gt1, ↓reduceIte, ht1] at hq1
            simp only [hS2_gt1, ↓reduceIte, ht2] at hq2
            omega
        · -- `k ≥ 5`: `Nat.clog 2 k ≥ 3`, `S₁.card ≥ 2`, `S₂.card ≥ 2`
          have ht_ge3 : 3 ≤ Nat.clog 2 k := by
            have : 2 < Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
            omega
          have hS1_gt1 : ¬ S₁.card ≤ 1 := by omega
          have hS2_gt1 : ¬ S₂.card ≤ 1 := by omega
          have hq1 := hih1.1
          have hq2 := hih2.1
          simp only [hS1_gt1, ↓reduceIte] at hq1
          simp only [hS2_gt1, ↓reduceIte] at hq2
          have hpow_lt : 2 ^ (Nat.clog 2 k - 1) < k :=
            (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
          have hpow_split : 2 ^ (Nat.clog 2 k - 1) = 2 * 2 ^ (Nat.clog 2 k - 2) := by
            conv_lhs => rw [show Nat.clog 2 k - 1 = (Nat.clog 2 k - 2) + 1 by omega]
            rw [pow_succ, mul_comm]
          have hcl2 : Nat.clog 2 k - 1 ≤ Nat.clog 2 S₂.card := by
            have hlt : Nat.clog 2 k - 2 < Nat.clog 2 S₂.card :=
              (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
            omega
          have hcl1 : Nat.clog 2 k - 2 ≤ Nat.clog 2 S₁.card := by
            have hpow2 : 2 ^ (Nat.clog 2 k - 2) = 2 * 2 ^ (Nat.clog 2 k - 3) := by
              conv_lhs => rw [show Nat.clog 2 k - 2 = (Nat.clog 2 k - 3) + 1 by omega]
              rw [pow_succ, mul_comm]
            have hlt : Nat.clog 2 k - 3 < Nat.clog 2 S₁.card :=
              (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
            omega
          omega
      · rw [concatThree_eval]
        have hf1 := hih1.2 G hCl
        have hf2 := hih2.2 G hCl
        cases hr1 : (detCliqueAlgOn S₁).eval G with
        | some e =>
          rcases hf1.1 e hr1 with ⟨heG, hsub1⟩
          refine ⟨fun e' h => ?_, fun _ => by simp⟩
          injection h with hEq; subst hEq
          exact ⟨heG, fun w hw => hU ▸ Finset.mem_union_left S₂ (hsub1 w hw)⟩
        | none =>
          cases hr2 : (detCliqueAlgOn S₂).eval G with
          | some e =>
            rcases hf2.1 e hr2 with ⟨heG, hsub2⟩
            refine ⟨fun e' h => ?_, fun _ => by simp⟩
            injection h with hEq; subst hEq
            exact ⟨heG, fun w hw => hU ▸ Finset.mem_union_right S₁ (hsub2 w hw)⟩
          | none =>
            have hno1 : ∀ x ∈ S₁, ∀ y ∈ S₁, ¬ G.Adj x y := by
              intro x hx y hy hxy
              have := hf1.2 ⟨x, hx, y, hy, hxy⟩; rw [hr1] at this; simp at this
            have hno2 : ∀ x ∈ S₂, ∀ y ∈ S₂, ¬ G.Adj x y := by
              intro x hx y hy hxy
              have := hf2.2 ⟨x, hx, y, hy, hxy⟩; rw [hr2] at this; simp at this
            -- Show `G.induce S` has at most 1 edge!
            have hle1 : (G.induce (S : Set V)).edgeSet = ∅ ∨
                IsSingletonGraph (G.induce (S : Set V)) := by
              rcases hCl with ⟨K, hG⟩
              have hsub1 : ∀ x ∈ S₁, ∀ y ∈ S₁, x ∈ K → y ∈ K → x = y := by
                intro x hx y hy hxK hyK
                by_contra hne
                exact hno1 x hx y hy ((hG x y).mpr ⟨hxK, hyK, hne⟩)
              have hsub2 : ∀ x ∈ S₂, ∀ y ∈ S₂, x ∈ K → y ∈ K → x = y := by
                intro x hx y hy hxK hyK
                by_contra hne
                exact hno2 x hx y hy ((hG x y).mpr ⟨hxK, hyK, hne⟩)
              rcases Set.eq_empty_or_nonempty (G.induce (S : Set V)).edgeSet with h0 | ⟨e₀, he₀⟩
              · exact Or.inl h0
              · right
                refine ⟨e₀, ?_⟩
                ext e'
                simp only [Set.mem_singleton_iff]
                constructor
                · intro he'
                  induction e₀ using Sym2.ind with
                  | _ a b =>
                    induction e' using Sym2.ind with
                    | _ c d =>
                      have hab : G.Adj a.1 b.1 := he₀
                      have hcd : G.Adj c.1 d.1 := he'
                      rcases (hG a.1 b.1).mp hab with ⟨haK, hbK, _⟩
                      rcases (hG c.1 d.1).mp hcd with ⟨hcK, hdK, _⟩
                      have haU : a.1 ∈ S₁ ∨ a.1 ∈ S₂ := Finset.mem_union.mp (by rw [hU]; exact a.2)
                      have hbU : b.1 ∈ S₁ ∨ b.1 ∈ S₂ := Finset.mem_union.mp (by rw [hU]; exact b.2)
                      have hcU : c.1 ∈ S₁ ∨ c.1 ∈ S₂ := Finset.mem_union.mp (by rw [hU]; exact c.2)
                      have hdU : d.1 ∈ S₁ ∨ d.1 ∈ S₂ := Finset.mem_union.mp (by rw [hU]; exact d.2)
                      rcases haU with ha1 | ha2 <;> rcases hbU with hb1 | hb2
                      · exact (hno1 a.1 ha1 b.1 hb1 hab).elim
                      · rcases hcU with hc1 | hc2 <;> rcases hdU with hd1 | hd2
                        · exact (hno1 c.1 hc1 d.1 hd1 hcd).elim
                        · have hca : c = a := Subtype.ext (hsub1 c.1 hc1 a.1 ha1 hcK haK)
                          have hdb : d = b := Subtype.ext (hsub2 d.1 hd2 b.1 hb2 hdK hbK)
                          rw [hca, hdb]
                        · have hcb : c = b := Subtype.ext (hsub2 c.1 hc2 b.1 hb2 hcK hbK)
                          have hda : d = a := Subtype.ext (hsub1 d.1 hd1 a.1 ha1 hdK haK)
                          rw [hcb, hda, Sym2.eq_swap]
                        · exact (hno2 c.1 hc2 d.1 hd2 hcd).elim
                      · rcases hcU with hc1 | hc2 <;> rcases hdU with hd1 | hd2
                        · exact (hno1 c.1 hc1 d.1 hd1 hcd).elim
                        · have hcb : c = b := Subtype.ext (hsub1 c.1 hc1 b.1 hb1 hcK hbK)
                          have hda : d = a := Subtype.ext (hsub2 d.1 hd2 a.1 ha2 hdK haK)
                          rw [hcb, hda, Sym2.eq_swap]
                        · have hca : c = a := Subtype.ext (hsub2 c.1 hc2 a.1 ha2 hcK haK)
                          have hdb : d = b := Subtype.ext (hsub1 d.1 hd1 b.1 hb1 hdK hbK)
                          rw [hca, hdb]
                        · exact (hno2 c.1 hc2 d.1 hd2 hcd).elim
                      · exact (hno2 a.1 ha2 b.1 hb2 hab).elim
                · intro hEq; rw [hEq]; exact he₀
            exact hexp.2 G hle1

/-- Deterministic linear-query algorithm for Clique graphs (Lemma `\label{thm:UDclique}`,
Appendix B.3, `main.tex:816-821`). -/
noncomputable def detCliqueAlg (V : Type*) [Fintype V] :
    DetNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical exact detCliqueAlgOn (Finset.univ : Finset V)

/-- **Lemma `\label{thm:UDclique}`** (`main.tex:571-573`, proved Appendix B.3 `main.tex:812-821`):
There exists a deterministic non-adaptive IS algorithm for Clique graphs using `O(n)` (`≤ 40 n`)
queries. -/
theorem lemma_det_clique_upper (V : Type*) [Fintype V] :
    (detCliqueAlg V).numQueries ≤ 40 * Fintype.card V ∧
    DetFindsEdge (detCliqueAlg V) {G | IsCliqueGraph G} := by
  classical
  have hspec := detCliqueAlgOn_spec (Finset.univ : Finset V)
  refine ⟨by
    change (detCliqueAlgOn (Finset.univ : Finset V)).numQueries ≤ 40 * Fintype.card V
    have := hspec.1; rw [Finset.card_univ] at this; omega, fun G hCl => ?_⟩
  have hfe := hspec.2 G hCl
  refine ⟨fun e he => (hfe.1 e he).1, fun hne => hfe.2 ?_⟩
  rcases hne with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, he⟩

/-- **Section 5.3, Lemma** (`main.tex:576-586`):
Any deterministic non-adaptive IS algorithm for edge finding in Clique graphs requires at least
`⌊|V| / 2⌋` queries. -/
theorem lemma_det_clique_lower {V : Type*} [Fintype V]
    (alg : DetNonAdaptiveAlg V (Option (Sym2 V))) (h : DetFindsEdge alg {G | IsCliqueGraph G}) :
    Fintype.card V / 2 ≤ alg.numQueries := by
  classical
  by_contra hlt
  push Not at hlt
  set n := Fintype.card V
  let zeroCount (C : Finset V) : ℕ :=
    (Finset.univ.filter fun i : Fin alg.numQueries => Disjoint (alg.queries i) C).card
  let goodSets : Finset (Finset V) :=
    Finset.univ.filter fun C : Finset V => n ≤ C.card + 2 * zeroCount C
  have huniv_good : Finset.univ ∈ goodSets := by
    simp only [goodSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_univ]
    omega
  obtain ⟨C, hC_good, hC_min⟩ :=
    Finset.exists_min_image goodSets Finset.card ⟨Finset.univ, huniv_good⟩
  have hC_ineq : n ≤ C.card + 2 * zeroCount C := (Finset.mem_filter.mp hC_good).2
  have hno_12 : ∀ i : Fin alg.numQueries,
      (alg.queries i ∩ C).card = 0 ∨ 3 ≤ (alg.queries i ∩ C).card := by
    intro i
    by_contra hbad
    push Not at hbad
    have hpos : 0 < (alg.queries i ∩ C).card := Nat.pos_of_ne_zero hbad.1
    have hle2 : (alg.queries i ∩ C).card ≤ 2 := by omega
    let C' := C \ (alg.queries i ∩ C)
    have hsub : alg.queries i ∩ C ⊆ C := Finset.inter_subset_right
    have hcardC' : C'.card + (alg.queries i ∩ C).card = C.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hdisj_i : Disjoint (alg.queries i) C' := by
      rw [Finset.disjoint_left]
      intro x hxQ hxC'
      exact (Finset.mem_sdiff.mp hxC').2 (Finset.mem_inter.mpr ⟨hxQ, (Finset.mem_sdiff.mp hxC').1⟩)
    have hnot_disj_i : ¬ Disjoint (alg.queries i) C := by
      rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
      intro hd
      exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    have hsub_zero : Finset.univ.filter (fun j : Fin alg.numQueries => Disjoint (alg.queries j) C) ⊂
        Finset.univ.filter (fun j : Fin alg.numQueries => Disjoint (alg.queries j) C') := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj_i⟩, ?_⟩
        simp [hnot_disj_i]
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hj).2.mono_right Finset.sdiff_subset
    have hzc : zeroCount C < zeroCount C' := Finset.card_lt_card hsub_zero
    have hC'_good : C' ∈ goodSets := by
      simp only [goodSets, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hle := hC_min C' hC'_good
    omega
  have hzc_le : zeroCount C ≤ alg.numQueries := by
    calc zeroCount C ≤ (Finset.univ : Finset (Fin alg.numQueries)).card := Finset.card_filter_le _ _
      _ = alg.numQueries := Fintype.card_fin _
  have hC_ge2 : 2 ≤ C.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hG_ne : (cliqueGraph C).edgeSet.Nonempty := ⟨s(a, b), ha, hb, hab⟩
  have hfe := h (cliqueGraph C) (isCliqueGraph_cliqueGraph C)
  rcases Option.isSome_iff_exists.mp (hfe.2 hG_ne) with ⟨e, he_dec⟩
  have he_mem : e ∈ (cliqueGraph C).edgeSet := hfe.1 e he_dec
  induction e using Sym2.ind with
  | _ u v =>
    have huC : u ∈ C := he_mem.1
    let C' := C.erase u
    have hans_eq : ∀ i : Fin alg.numQueries,
        isQuery (cliqueGraph C') (alg.queries i) = isQuery (cliqueGraph C) (alg.queries i) := by
      intro i
      apply Bool.eq_iff_iff.mpr
      simp only [isQuery_eq_true_iff, cliqueGraph_adj]
      rcases hno_12 i with h0 | h3
      · have hempty : alg.queries i ∩ C = ∅ := Finset.card_eq_zero.mp h0
        constructor
        · rintro ⟨x, hxQ, _, _, hxC', _, _⟩
          have : x ∈ alg.queries i ∩ C := Finset.mem_inter.mpr ⟨hxQ, Finset.mem_of_mem_erase hxC'⟩
          rw [hempty] at this; exact (Finset.notMem_empty _ this).elim
        · rintro ⟨x, hxQ, _, _, hxC, _, _⟩
          have : x ∈ alg.queries i ∩ C := Finset.mem_inter.mpr ⟨hxQ, hxC⟩
          rw [hempty] at this; exact (Finset.notMem_empty _ this).elim
      · have hge2 : 2 ≤ (alg.queries i ∩ C').card := by
          have hsub_er : (alg.queries i ∩ C).erase u ⊆ alg.queries i ∩ C' := by
            intro x hx
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_of_mem_erase hx)).1,
              Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,
                (Finset.mem_inter.mp (Finset.mem_of_mem_erase hx)).2⟩⟩
          have h1 : (alg.queries i ∩ C).card - 1 ≤ ((alg.queries i ∩ C).erase u).card :=
            Finset.pred_card_le_card_erase
          have h2 := Finset.card_le_card hsub_er
          omega
        obtain ⟨x, hx, y, hy, hxy⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (alg.queries i ∩ C').card)
        have htrue' : ∃ x ∈ alg.queries i, ∃ y ∈ alg.queries i, x ∈ C' ∧ y ∈ C' ∧ x ≠ y :=
          ⟨x, (Finset.mem_inter.mp hx).1, y, (Finset.mem_inter.mp hy).1,
            (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hy).2, hxy⟩
        have htrue : ∃ x ∈ alg.queries i, ∃ y ∈ alg.queries i, x ∈ C ∧ y ∈ C ∧ x ≠ y :=
          ⟨x, (Finset.mem_inter.mp hx).1, y, (Finset.mem_inter.mp hy).1,
            Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).2,
            Finset.mem_of_mem_erase (Finset.mem_inter.mp hy).2, hxy⟩
        exact ⟨fun _ => htrue, fun _ => htrue'⟩
    have heval_eq : alg.eval (cliqueGraph C') = some s(u, v) :=
      (alg.eval_eq_of_answers_eq hans_eq).trans he_dec
    have hfe' := h (cliqueGraph C') (isCliqueGraph_cliqueGraph C')
    have huC' : u ∈ C' := (hfe'.1 s(u, v) heval_eq).1
    exact Finset.notMem_erase u C huC'

end CliqueDeterministic

section MatchingDeterministic

/-- Divide-and-conquer deterministic algorithm for Matching graphs on subset `S`
(`main.tex:608-625`): solves `S₁` and `S₂` recursively, and runs `singleEdgeKnownCenterOn v S₂`
for every `v ∈ S₁`. -/
private noncomputable def detMatchingAlgOn {V : Type*} [DecidableEq V] (S : Finset V) :
    DetNonAdaptiveAlg V (Option (Sym2 V)) :=
  if h : S.card ≤ 1 then
    ⟨0, Fin.elim0, fun _ => none⟩
  else
    let p := splitHalf S
    have hcard : p.1.card < S.card ∧ p.2.card < S.card := by
      have hs := splitHalf_spec S
      dsimp only [p]
      omega
    have hdisj : Disjoint p.1 p.2 := (splitHalf_spec S).2.1
    let cross : DetNonAdaptiveAlg V (Option (Sym2 V)) :=
      combineDetAlgs fun v : {x : V // x ∈ p.1} =>
        have hv : v.1 ∉ p.2 := fun h2 => Finset.disjoint_left.mp hdisj v.2 h2
        singleEdgeToFinder (singleEdgeKnownCenterOn v.1 p.2 hv)
    combineDetAlgs ![detMatchingAlgOn p.1, detMatchingAlgOn p.2, cross]
termination_by S.card
decreasing_by
  · exact hcard.1
  · exact hcard.2

private lemma detMatchingAlgOn_spec {V : Type*} [DecidableEq V] (S : Finset V) :
    (detMatchingAlgOn S).numQueries ≤
      S.card * Nat.clog 2 S.card * (Nat.ceil (2 * Real.logb 2 (S.card : ℝ)) + 1) ∧
    (∀ G : SimpleGraph V, ∀ e : Sym2 V,
      (detMatchingAlgOn S).eval G = some e → e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∈ S) ∧
    (∀ G : SimpleGraph V, IsMatchingGraph G →
      (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) → ((detMatchingAlgOn S).eval G).isSome) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    unfold detMatchingAlgOn
    split_ifs with h1
    · refine ⟨Nat.zero_le _, fun _ _ h => (by cases h), fun G _ ⟨u, hu, v, hv, huv⟩ => ?_⟩
      exact (huv.ne (Finset.card_le_one.mp h1 u hu v hv)).elim
    · dsimp only
      obtain ⟨hk2, hU, hD, hC1, hC2, hlt1, hlt2⟩ := splitHalf_card_bounds S hn h1
      set S₁ := (splitHalf S).1
      set S₂ := (splitHalf S).2
      have ⟨hih1, hih2⟩ := And.intro (ih S₁.card hlt1 S₁ rfl) (ih S₂.card hlt2 S₂ rfl)
      let qB : ℕ := Nat.ceil (2 * Real.logb 2 (k : ℝ)) + 1
      let cross : DetNonAdaptiveAlg V (Option (Sym2 V)) :=
        combineDetAlgs fun v : {x : V // x ∈ S₁} =>
          have hv : v.1 ∉ S₂ := fun h2 => Finset.disjoint_left.mp hD v.2 h2
          singleEdgeToFinder (singleEdgeKnownCenterOn v.1 S₂ hv)
      have hcross_sound : ∀ G : SimpleGraph V, ∀ e : Sym2 V,
          cross.eval G = some e → e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∈ S := by
        intro G e he
        rcases combineDetAlgs_eval_spec
            (fun v : {x : V // x ∈ S₁} =>
              have hv : v.1 ∉ S₂ := fun h2 => Finset.disjoint_left.mp hD v.2 h2
              singleEdgeToFinder (singleEdgeKnownCenterOn v.1 S₂ hv)) G with
          ⟨hnone, _⟩ | ⟨v, heq, _⟩
        · rw [hnone] at he; cases he
        · have hv : v.1 ∉ S₂ := fun h2 => Finset.disjoint_left.mp hD v.2 h2
          have hve : (singleEdgeToFinder (singleEdgeKnownCenterOn v.1 S₂ hv)).eval G = some e := by
            simpa [cross] using heq.symm.trans he
          have hse : (singleEdgeKnownCenterOn v.1 S₂ hv).eval G = .edge e :=
            (singleEdgeToFinder_eval_eq_some_iff _ G e).mp hve
          have ⟨hset, _⟩ := (singleEdgeKnownCenterOn_eq_edge_iff G v.1 S₂ hv e).mp hse
          have hm : e ∈ {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ insert v.1 S₂} := by
            rw [hset]; exact Set.mem_singleton _
          refine ⟨hm.1, fun w hw => ?_⟩
          rcases Finset.mem_insert.mp (hm.2 w hw) with rfl | hw2
          · exact hU ▸ Finset.mem_union_left S₂ v.2
          · exact hU ▸ Finset.mem_union_right S₁ hw2
      refine ⟨?_, ?_, ?_⟩
      · -- Query bound
        rw [combineDetAlgs_numQueries, Fin.sum_univ_three]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hclog1 : Nat.clog 2 S₁.card ≤ Nat.clog 2 k - 1 := by
          have := clog_half_add_one_le hk2
          have hle : S₁.card ≤ (k + 1) / 2 := by omega
          have := Nat.clog_mono_right 2 hle
          omega
        have hclog2 : Nat.clog 2 S₂.card ≤ Nat.clog 2 k - 1 := by
          have := clog_half_add_one_le hk2
          have heq2 : S₂.card = (k + 1) / 2 := by omega
          rw [heq2]; omega
        have hqB_mono : ∀ m : ℕ, m ≤ k →
            Nat.ceil (2 * Real.logb 2 (m : ℝ)) + 1 ≤ qB := by
          intro m hm
          rcases eq_or_ne m 0 with rfl | hm0
          · simp [qB]
          · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
            have hle : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (k : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) hm_pos (by exact_mod_cast hm)
            have hceil : Nat.ceil (2 * Real.logb 2 (m : ℝ)) ≤
                Nat.ceil (2 * Real.logb 2 (k : ℝ)) :=
              Nat.ceil_mono (by linarith)
            dsimp only [qB]; omega
        have h1_le : (detMatchingAlgOn S₁).numQueries ≤ S₁.card * (Nat.clog 2 k - 1) * qB := by
          calc (detMatchingAlgOn S₁).numQueries
              ≤ S₁.card * Nat.clog 2 S₁.card * (Nat.ceil (2 * Real.logb 2 (S₁.card : ℝ)) + 1) :=
                hih1.1
            _ ≤ S₁.card * (Nat.clog 2 k - 1) * qB :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hclog1) (hqB_mono S₁.card (by omega))
        have h2_le : (detMatchingAlgOn S₂).numQueries ≤ S₂.card * (Nat.clog 2 k - 1) * qB := by
          calc (detMatchingAlgOn S₂).numQueries
              ≤ S₂.card * Nat.clog 2 S₂.card * (Nat.ceil (2 * Real.logb 2 (S₂.card : ℝ)) + 1) :=
                hih2.1
            _ ≤ S₂.card * (Nat.clog 2 k - 1) * qB :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hclog2) (hqB_mono S₂.card (by omega))
        have hcross_le : cross.numQueries ≤ S₁.card * qB := by
          dsimp only [cross]
          rw [combineDetAlgs_numQueries]
          calc ∑ v : {x : V // x ∈ S₁},
                (singleEdgeToFinder (singleEdgeKnownCenterOn v.1 S₂
                  (fun h2 => Finset.disjoint_left.mp hD v.2 h2))).numQueries
              ≤ ∑ _v : {x : V // x ∈ S₁}, qB := by
                refine Finset.sum_le_sum fun v _ => ?_
                rw [singleEdgeToFinder_numQueries, singleEdgeKnownCenterOn_numQueries]
                split_ifs with h0
                · exact Nat.zero_le _
                · exact hqB_mono (S₂.card + 1) (by omega)
            _ = S₁.card * qB := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        have hclog_pos : 1 ≤ Nat.clog 2 k := by
          have : 0 < Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
          omega
        have hsum_cards : S₁.card + S₂.card = k := by omega
        have hS1_le : S₁.card ≤ k := by omega
        calc (detMatchingAlgOn S₁).numQueries + (detMatchingAlgOn S₂).numQueries +
              cross.numQueries
            ≤ S₁.card * (Nat.clog 2 k - 1) * qB + S₂.card * (Nat.clog 2 k - 1) * qB +
              S₁.card * qB := by omega
          _ = (S₁.card + S₂.card) * (Nat.clog 2 k - 1) * qB + S₁.card * qB := by ring
          _ ≤ k * (Nat.clog 2 k - 1) * qB + k * qB := by
              rw [hsum_cards]
              exact Nat.add_le_add_left (Nat.mul_le_mul_right qB hS1_le) _
          _ = k * ((Nat.clog 2 k - 1) + 1) * qB := by ring
          _ = k * Nat.clog 2 k * qB := by rw [Nat.sub_add_cancel hclog_pos]
      · -- Soundness
        intro G e he
        rcases combineDetAlgs_eval_spec ![detMatchingAlgOn S₁, detMatchingAlgOn S₂, cross] G with
          ⟨hnone, _⟩ | ⟨i, heq, _⟩
        · rw [hnone] at he; cases he
        · have hie : (![detMatchingAlgOn S₁, detMatchingAlgOn S₂, cross] i).eval G = some e :=
            heq.symm.trans he
          fin_cases i
          · rcases hih1.2.1 G e hie with ⟨heG, hsub⟩
            exact ⟨heG, fun w hw => hU ▸ Finset.mem_union_left S₂ (hsub w hw)⟩
          · rcases hih2.2.1 G e hie with ⟨heG, hsub⟩
            exact ⟨heG, fun w hw => hU ▸ Finset.mem_union_right S₁ (hsub w hw)⟩
          · exact hcross_sound G e hie
      · -- Completeness on Matching graphs
        intro G hM ⟨u, hu, v, hv, huv⟩
        by_cases h1in : ∃ x ∈ S₁, ∃ y ∈ S₁, G.Adj x y
        · have hs1 : ((detMatchingAlgOn S₁).eval G).isSome := hih1.2.2 G hM h1in
          rcases combineDetAlgs_eval_spec ![detMatchingAlgOn S₁, detMatchingAlgOn S₂, cross] G with
            ⟨_, hall⟩ | ⟨_, heq, hs⟩
          · have h0 := hall 0
            simp only [Matrix.cons_val_zero] at h0
            rw [h0] at hs1; cases hs1
          · rw [heq]; exact hs
        · by_cases h2in : ∃ x ∈ S₂, ∃ y ∈ S₂, G.Adj x y
          · have hs2 : ((detMatchingAlgOn S₂).eval G).isSome := hih2.2.2 G hM h2in
            rcases combineDetAlgs_eval_spec ![detMatchingAlgOn S₁, detMatchingAlgOn S₂, cross] G
              with ⟨_, hall⟩ | ⟨_, heq, hs⟩
            · have h1' := hall 1
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
              rw [h1'] at hs2; cases hs2
            · rw [heq]; exact hs
          · push Not at h1in h2in
            have hcross_edge : ∃ a ∈ S₁, ∃ b ∈ S₂, G.Adj a b := by
              rcases Finset.mem_union.mp (hU.symm ▸ hu) with hu1 | hu2 <;>
                rcases Finset.mem_union.mp (hU.symm ▸ hv) with hv1 | hv2
              · exact (h1in u hu1 v hv1 huv).elim
              · exact ⟨u, hu1, v, hv2, huv⟩
              · exact ⟨v, hv1, u, hu2, huv.symm⟩
              · exact (h2in u hu2 v hv2 huv).elim
            rcases hcross_edge with ⟨a, ha1, b, hb2, hab⟩
            have ha2 : a ∉ S₂ := fun h2 => Finset.disjoint_left.mp hD ha1 h2
            have huniq : {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ insert a S₂} = {s(a, b)} := by
              ext e'
              simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
              induction e' using Sym2.ind with
              | _ x y =>
                constructor
                · rintro ⟨hxy, hsub⟩
                  have hx := Finset.mem_insert.mp (hsub x (Sym2.mem_mk_left x y))
                  have hy := Finset.mem_insert.mp (hsub y (Sym2.mem_mk_right x y))
                  rcases hx with hx | hx2 <;> rcases hy with hy | hy2
                  · rw [hx, hy] at hxy; exact (G.loopless.irrefl a hxy).elim
                  · rw [hx] at hxy ⊢
                    have hyb : y = b := hM a y b hxy hab
                    rw [hyb]
                  · rw [hy] at hxy ⊢
                    have hxb : x = b := hM a x b hxy.symm hab
                    rw [hxb, Sym2.eq_swap]
                  · exact (h2in x hx2 y hy2 hxy).elim
                · intro hEq
                  rw [hEq]
                  refine ⟨hab, fun w hw => ?_⟩
                  rcases Sym2.mem_iff.mp hw with rfl | rfl
                  · exact Finset.mem_insert_self w S₂
                  · exact Finset.mem_insert_of_mem hb2
            have hse : (singleEdgeKnownCenterOn a S₂ ha2).eval G = .edge s(a, b) :=
              (singleEdgeKnownCenterOn_eq_edge_iff G a S₂ ha2 s(a, b)).mpr ⟨huniq, h2in⟩
            have hfe : (singleEdgeToFinder (singleEdgeKnownCenterOn a S₂ ha2)).eval G =
                some s(a, b) :=
              (singleEdgeToFinder_eval_eq_some_iff _ G s(a, b)).mpr hse
            have hcross_some : (cross.eval G).isSome := by
              rcases combineDetAlgs_eval_spec
                  (fun v : {x : V // x ∈ S₁} =>
                    have hv : v.1 ∉ S₂ := fun h2 => Finset.disjoint_left.mp hD v.2 h2
                    singleEdgeToFinder (singleEdgeKnownCenterOn v.1 S₂ hv)) G with
                ⟨_, hall⟩ | ⟨_, heq, hs⟩
              · have ha_none := hall ⟨a, ha1⟩
                dsimp only at ha_none
                rw [ha_none] at hfe; cases hfe
              · change (combineDetAlgs _).eval G |>.isSome
                rw [heq]; exact hs
            rcases combineDetAlgs_eval_spec ![detMatchingAlgOn S₁, detMatchingAlgOn S₂, cross] G
              with ⟨_, hall⟩ | ⟨_, heq, hs⟩
            · have h2' : cross.eval G = none := hall 2
              rw [h2'] at hcross_some; cases hcross_some
            · rw [heq]; exact hs

/-- Deterministic `O(n log₂² n)`-query algorithm for Matching graphs (Section 5.4,
`main.tex:608-625`). -/
noncomputable def detMatchingAlg (V : Type*) [Fintype V] :
    DetNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical exact detMatchingAlgOn (Finset.univ : Finset V)

/-- **Section 5.4, Lemma** (`main.tex:608-625`):
For `|V| ≥ 2`, there exists a deterministic non-adaptive IS algorithm for Matching graphs using
`O(n log₂² n)` (`≤ 8 n (log₂ n)²`) queries. -/
theorem lemma_det_matching_upper (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    ((detMatchingAlg V).numQueries : ℝ) ≤
      8 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ∧
    DetFindsEdge (detMatchingAlg V) {G | IsMatchingGraph G} := by
  classical
  have hspec := detMatchingAlgOn_spec (Finset.univ : Finset V)
  set n := Fintype.card V
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    rw [nat_clog_two_eq_ceil_logb (by omega)]
    have hlt : (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) < Real.logb 2 (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  have hceil2_le : ((Nat.ceil (2 * Real.logb 2 (n : ℝ)) + 1 : ℕ) : ℝ) ≤
      4 * Real.logb 2 (n : ℝ) := by
    have hlt : (Nat.ceil (2 * Real.logb 2 (n : ℝ)) : ℝ) < 2 * Real.logb 2 (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    push_cast; linarith
  refine ⟨?_, fun G hM => ?_⟩
  · have hq : ((detMatchingAlg V).numQueries : ℝ) ≤
        (n : ℝ) * (Nat.clog 2 n : ℝ) * ((Nat.ceil (2 * Real.logb 2 (n : ℝ)) + 1 : ℕ) : ℝ) := by
      have h1 := hspec.1
      rw [Finset.card_univ] at h1
      exact_mod_cast h1
    have h1 : (Nat.clog 2 n : ℝ) * ((Nat.ceil (2 * Real.logb 2 (n : ℝ)) + 1 : ℕ) : ℝ) ≤
        (2 * Real.logb 2 (n : ℝ)) * (4 * Real.logb 2 (n : ℝ)) :=
      mul_le_mul hclog_le hceil2_le (by positivity) (by positivity)
    have h2 : (n : ℝ) * ((Nat.clog 2 n : ℝ) *
        ((Nat.ceil (2 * Real.logb 2 (n : ℝ)) + 1 : ℕ) : ℝ)) ≤
        (n : ℝ) * ((2 * Real.logb 2 (n : ℝ)) * (4 * Real.logb 2 (n : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  · refine ⟨fun e he => (hspec.2.1 G e he).1, fun hne => hspec.2.2 G hM ?_⟩
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, he⟩

/-- **Lemma `\label{lem:Lmatching}` (deterministic part)** (`main.tex:629-639`):
Any deterministic non-adaptive IS algorithm for edge finding in Matching graphs requires at least
`⌊|V| / 2⌋` queries (by reduction from `⌊|V| / 2⌋`-item witness finding via
`katona_or_query_lower_bound`). -/
theorem lemma_det_matching_lower {V : Type*} [Fintype V]
    (alg : DetNonAdaptiveAlg V (Option (Sym2 V))) (h : DetFindsEdge alg {G | IsMatchingGraph G}) :
    Fintype.card V / 2 ≤ alg.numQueries := by
  classical
  let U := Fin (Fintype.card V / 2)
  let Q : Fin alg.numQueries → Finset U := fun j =>
    Finset.univ.filter fun i =>
      (matchingPair V i).1 ∈ alg.queries j ∧ (matchingPair V i).2 ∈ alg.queries j
  let dec : (Fin alg.numQueries → Bool) → Option U := fun ans =>
    match alg.decode ans with
    | none => none
    | some e =>
      if hex : ∃ i : U, e = s((matchingPair V i).1, (matchingPair V i).2) then
        some hex.choose
      else none
  have hkat := katona_or_query_lower_bound Q dec
  rw [Fintype.card_fin] at hkat
  have hans : ∀ (E : Finset U) (j : Fin alg.numQueries),
      (∃ i ∈ E, i ∈ Q j) ↔ isQuery (matchingGraphOfPairs V E) (alg.queries j) = true := by
    intro E j
    have hnot : (¬ ∃ i ∈ E, i ∈ Q j) ↔
        isQuery (matchingGraphOfPairs V E) (alg.queries j) = false := by
      rw [isQuery_matchingGraphOfPairs_false_iff]
      simp only [Q, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and]
      exact ⟨fun h _ hi hE => h _ hE hi.1 hi.2, fun h _ hE h1 h2 => h ⟨h1, h2⟩ hE⟩
    constructor
    · intro hex
      by_contra hf
      exact (hnot.mpr (Bool.eq_false_iff.mpr hf)) hex
    · intro ht
      by_contra hnex
      rw [hnot.mp hnex] at ht
      cases ht
  refine hkat ?_ ?_
  · intro E i hi
    replace hi : dec (alg.answers (matchingGraphOfPairs V E)) = some i := by
      convert hi using 2
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact (hans E j).symm
    dsimp only [dec] at hi
    cases hdec : alg.decode (alg.answers (matchingGraphOfPairs V E)) with
    | none => rw [hdec] at hi; cases hi
    | some e =>
      rw [hdec] at hi
      dsimp only at hi
      split_ifs at hi with hex
      injection hi with hi_eq
      subst hi_eq
      have hfe := h (matchingGraphOfPairs V E) (isMatchingGraph_matchingGraphOfPairs V E)
      have he_mem : e ∈ (matchingGraphOfPairs V E).edgeSet := hfe.1 e hdec
      rw [hex.choose_spec] at he_mem
      rcases he_mem with ⟨j, hjE, hor⟩
      have hji : j = hex.choose := by
        by_contra hne
        have hd := matchingPair_disjoint V hne
        rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hd.1 h1.symm
        · exact hd.2.2.1 h1.symm
      rwa [← hji]
  · intro E hE
    suffices hgoal : (dec (alg.answers (matchingGraphOfPairs V E))).isSome by
      convert hgoal using 2
      congr 1
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact hans E j
    rcases hE with ⟨i, hiE⟩
    have hne : (matchingGraphOfPairs V E).edgeSet.Nonempty :=
      ⟨s((matchingPair V i).1, (matchingPair V i).2), i, hiE, Or.inl ⟨rfl, rfl⟩⟩
    have hfe := h (matchingGraphOfPairs V E) (isMatchingGraph_matchingGraphOfPairs V E)
    rcases Option.isSome_iff_exists.mp (hfe.2 hne) with ⟨e, hdec⟩
    have he_mem : e ∈ (matchingGraphOfPairs V E).edgeSet := hfe.1 e hdec
    have hex : ∃ j : U, e = s((matchingPair V j).1, (matchingPair V j).2) := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases he_mem with ⟨j, _, hor⟩
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨j, rfl⟩
        · exact ⟨j, Sym2.eq_swap⟩
    change alg.decode (alg.answers (matchingGraphOfPairs V E)) = some e at hdec
    dsimp only [dec]
    rw [hdec]
    simp [hex]

end MatchingDeterministic

end Papers.arxiv_2207_02344
