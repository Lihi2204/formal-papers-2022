/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zequn Lv, Ervin Győri, Zhen He, Nika Salia,
   Casey Tompkins, Xiutao Zhu, "The maximum number of copies of an even cycle in a planar
   graph", arXiv:2205.15810, https://arxiv.org/abs/2205.15810, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarExtremal.EdgeWeights
public import Papers.arxiv_2205_15810.ExtremalCycleWeight

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Structural Helpers for Equality Characterization of $\beta(k) = 1/k^k$

Provides cycle-subgraph edge/vertex counting, AM–GM equality characterization, residual-graph
budget saturation, and downward path-support induction for
`Papers.arxiv_2205_15810.weightedCopySum_cycleGraph_eq_inv_pow_iff` (Theorem 2, `\ref{thm1}`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15810

open SimpleGraph Finset

section EqualityHelpers

lemma uniform_am_gm_eq_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) = ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card ↔
      ∀ j ∈ s, f j = (∑ i ∈ s, f i) / (s.card : ℝ) := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  let w : ι → ℝ := fun _ ↦ 1 / (s.card : ℝ)
  have hw : ∀ i ∈ s, 0 < w i := fun _ _ ↦ by positivity
  have hw' : ∑ i ∈ s, w i = 1 := by
    simp [w, hc_pos.ne']
  have harith : (∑ i ∈ s, w i * f i) = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    simp [w, div_eq_mul_inv, Finset.sum_mul, mul_comm]
  have hgeom_pow : (∏ i ∈ s, f i ^ w i) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i hi), one_div_mul_cancel hc_pos.ne',
      Real.rpow_one]
  rw [← hgeom_pow, ← harith,
    pow_left_inj₀ (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) _)
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi).le (hf i hi)) hs.card_ne_zero]
  exact Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' s w f hw hw' hf

lemma mul_eq_mul_of_le_of_le {a b c d : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) (hc : 0 < c) (hd : 0 < d) (heq : c * d ≤ a * b) :
    a = c ∧ b = d := by
  refine ⟨le_antisymm hac ?_, le_antisymm hbd ?_⟩
  · by_contra hlt
    push Not at hlt
    have : a * b < c * d :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbd ha0) (mul_lt_mul_of_pos_right hlt hd)
    linarith
  · by_contra hlt
    push Not at hlt
    have : a * b < c * d :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hac hb0) (mul_lt_mul_of_pos_left hlt hc)
    linarith

lemma cycleGraph_card_edgeFinset {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).edgeFinset.card = k := by
  let _ : NeZero k := ⟨by omega⟩
  have himg : (cycleGraph k).edgeFinset =
      (Finset.univ : Finset (Fin k)).image (fun i ↦ s(i, i + 1)) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hab
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with h | h
      · exact ⟨a, by rw [← h]⟩
      · exact ⟨b, by rw [← h, Sym2.eq_swap]⟩
    · rintro ⟨i, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact TauCeti.cycleGraph_adj_add_one hk i
      · exact (TauCeti.cycleGraph_adj_add_one hk i).symm
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      rcases j with ⟨jval, hjval⟩
      have h2' : (⟨jval, hjval⟩ : Fin k) + 1 + 1 = ⟨jval, hjval⟩ := by rw [← h1, h2]
      have hval := congrArg Fin.val h2'
      simp only [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k)] at hval
      by_cases hlt1 : jval + 1 < k
      · rw [Nat.mod_eq_of_lt hlt1] at hval
        by_cases hlt2 : jval + 1 + 1 < k
        · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
        · have heq2 : jval + 1 + 1 = k := by omega
          rw [heq2, Nat.mod_self] at hval; omega
      · have heq1 : jval + 1 = k := by omega
        rw [heq1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k)] at hval
        omega

lemma subgraph_cycle_card_edgeFinset {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    (C : (⊤ : SimpleGraph V).Subgraph) (hC : Nonempty (cycleGraph k ≃g C.coe)) :
    (Set.toFinite C.edgeSet).toFinset.card = k := by
  obtain ⟨iso⟩ := hC
  have hbij : (cycleGraph k).edgeFinset.card = (Set.toFinite C.edgeSet).toFinset.card := by
    refine Finset.card_bij
      (fun e' _ ↦ Sym2.map (fun x : C.verts ↦ (x : V)) (Sym2.map iso e'))
      (fun e' he' ↦ ?_)
      (fun e₁ _ e₂ _ h ↦ ?_)
      (fun e he ↦ ?_)
    · rw [Set.Finite.mem_toFinset]
      induction e' using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset] at he'
      have hadj : C.Adj (iso a).1 (iso b).1 := (iso.map_rel_iff).mpr he'
      exact hadj
    · have h' : Sym2.map ((fun x : C.verts ↦ (x : V)) ∘ iso) e₁ =
          Sym2.map ((fun x : C.verts ↦ (x : V)) ∘ iso) e₂ := by
        simpa [Sym2.map_map] using h
      exact Sym2.map.injective (Subtype.val_injective.comp iso.injective) h'
    · rw [Set.Finite.mem_toFinset] at he
      induction e using Sym2.ind with | _ x y =>
      have hadj : C.Adj x y := he
      let x' : C.verts := ⟨x, C.edge_vert hadj⟩
      let y' : C.verts := ⟨y, C.edge_vert hadj.symm⟩
      refine ⟨s(iso.symm x', iso.symm y'), ?_, ?_⟩
      · rw [mem_edgeFinset]
        have hcoe : C.coe.Adj x' y' := hadj
        exact (iso.symm.map_rel_iff).mpr hcoe
      · simp [x', y']
  exact hbij.symm.trans (cycleGraph_card_edgeFinset hk)

lemma mem_verts_iff_exists_mem_edgeSet_of_iso_cycleGraph {V : Type*} {k : ℕ} (hk : 3 ≤ k)
    {H' : (⊤ : SimpleGraph V).Subgraph} (hiso : Nonempty (cycleGraph k ≃g H'.coe)) (v : V) :
    v ∈ H'.verts ↔ ∃ e ∈ H'.edgeSet, v ∈ e := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨iso⟩ := hiso
    let _ : NeZero k := ⟨by omega⟩
    let a : Fin k := iso.symm ⟨v, hv⟩
    have hadj : H'.coe.Adj (iso a) (iso (a + 1)) :=
      (iso.map_rel_iff).mpr (TauCeti.cycleGraph_adj_add_one hk a)
    have hv_eq : (iso a).1 = v := congrArg Subtype.val (iso.apply_symm_apply ⟨v, hv⟩)
    refine ⟨s(v, (iso (a + 1)).1), ?_, Sym2.mem_mk_left _ _⟩
    rw [← hv_eq]
    exact hadj
  · rintro ⟨e, he, hve⟩
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact H'.edge_vert he
    · exact H'.edge_vert he.symm

/-- Cyclic vertex sequence $v_0, v_1, \dots, v_{k-1}$ indexed by `Fin k`. -/
noncomputable def seqCycleVert {n k : ℕ} (hk : 3 ≤ k) (v₀ : Fin n)
    (v : Fin (k - 1) → Fin n) (r : Fin k) : Fin n :=
  if hr : r.val = 0 then v₀ else v ⟨r.val - 1, by omega⟩

lemma seqCycleVert_injective {n k : ℕ} (hk : 3 ≤ k) {v₀ : Fin n}
    {v : Fin (k - 1) → Fin n} (hvinj : Function.Injective v) (hvu : ∀ i, v i ≠ v₀) :
    Function.Injective (seqCycleVert hk v₀ v) := by
  intro r₁ r₂ h
  dsimp [seqCycleVert] at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (by omega)
  · exact absurd h.symm (hvu _)
  · exact absurd h (hvu _)
  · have hidx := hvinj h
    have hval := congrArg Fin.val hidx
    dsimp only at hval
    exact Fin.ext (by omega)

lemma seqCycleVert_zero {n k : ℕ} (hk : 3 ≤ k) (v₀ : Fin n)
    (v : Fin (k - 1) → Fin n) :
    seqCycleVert hk v₀ v ⟨0, by omega⟩ = v₀ := by
  simp [seqCycleVert]

lemma seqCycleVert_of_pos {n k : ℕ} (hk : 3 ≤ k) (v₀ : Fin n)
    (v : Fin (k - 1) → Fin n) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) :
    seqCycleVert hk v₀ v ⟨r, hrk⟩ = v ⟨r - 1, by omega⟩ := by
  have hr0 : r ≠ 0 := by omega
  simp [seqCycleVert, hr0]

lemma fin_add_one_eq_of_lt {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : ℕ} (hjk : j + 1 < k) :
    (⟨j, by omega⟩ : Fin k) + 1 = ⟨j + 1, hjk⟩ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k)]
  simp only
  exact Nat.mod_eq_of_lt hjk

lemma fin_add_one_eq_zero {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (⟨k - 1, by omega⟩ : Fin k) + 1 = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k)]
  simp only
  have : k - 1 + 1 = k := by omega
  rw [this, Nat.mod_self]

lemma seqCycleVert_step_eq_seqAt {n k : ℕ} [NeZero k] (hk : 3 ≤ k) (v₀ : Fin n)
    {v : Fin (k - 1) → Fin n} {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    s(seqCycleVert hk v₀ v ⟨j, by omega⟩, seqCycleVert hk v₀ v ((⟨j, by omega⟩ : Fin k) + 1)) =
      s(seqAt v v₀ (j - 1), seqAt v v₀ j) := by
  rw [seqCycleVert_of_pos hk v₀ v hj1 (by omega), seqAt_of_lt v v₀ (by omega : j - 1 < k - 1)]
  congr 1
  by_cases hjk2 : j < k - 1
  · rw [fin_add_one_eq_of_lt hk (by omega),
      seqCycleVert_of_pos hk v₀ v (by omega : 1 ≤ j + 1) (by omega),
      seqAt_of_lt v v₀ hjk2]
    congr 1
  · have hjk1 : j = k - 1 := by omega
    subst hjk1
    rw [fin_add_one_eq_zero hk, seqCycleVert_zero, seqAt_def]
    simp

/-- The $k$-cycle subgraph of $K_n$ spanned by the injective sequence `seqCycleVert hk v₀ v`. -/
noncomputable def cycleSubgraphOfSeq {n k : ℕ} [NeZero k] (hk : 3 ≤ k) {v₀ : Fin n}
    (v : Fin (k - 1) → Fin n) (hvinj : Function.Injective v) (hvu : ∀ i, v i ≠ v₀) :
    (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := Set.range (seqCycleVert hk v₀ v)
  Adj a b :=
    ∃ r : Fin k,
      (a = seqCycleVert hk v₀ v r ∧ b = seqCycleVert hk v₀ v (r + 1)) ∨
        (a = seqCycleVert hk v₀ v (r + 1) ∧ b = seqCycleVert hk v₀ v r)
  adj_sub := by
    rintro a b ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (seqCycleVert_injective hk hvinj hvu).ne
        (TauCeti.cycleGraph_adj_add_one hk r).ne
    · exact (seqCycleVert_injective hk hvinj hvu).ne
        (TauCeti.cycleGraph_adj_add_one hk r).ne.symm
  edge_vert := by
    rintro a b ⟨r, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact ⟨r, rfl⟩
    · exact ⟨r + 1, rfl⟩
  symm := ⟨by
    rintro a b ⟨r, h1 | h2⟩
    · exact ⟨r, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact ⟨r, Or.inl ⟨h2.2, h2.1⟩⟩⟩

lemma iso_cycleSubgraphOfSeq {n k : ℕ} [NeZero k] (hk : 3 ≤ k) {v₀ : Fin n}
    (v : Fin (k - 1) → Fin n) (hvinj : Function.Injective v) (hvu : ∀ i, v i ≠ v₀) :
    Nonempty (cycleGraph k ≃g (cycleSubgraphOfSeq hk v hvinj hvu).coe) := by
  let c := seqCycleVert hk v₀ v
  have hinj := seqCycleVert_injective hk hvinj hvu
  refine ⟨{ toEquiv := Equiv.ofInjective c hinj, map_rel_iff' := ?_ }⟩
  intro a b
  change (∃ r : Fin k, (c a = c r ∧ c b = c (r + 1)) ∨ (c a = c (r + 1) ∧ c b = c r)) ↔
    (cycleGraph k).Adj a b
  constructor
  · rintro ⟨r, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · rw [hinj ha, hinj hb]
      exact TauCeti.cycleGraph_adj_add_one hk r
    · rw [hinj ha, hinj hb]
      exact (TauCeti.cycleGraph_adj_add_one hk r).symm
  · intro hab
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with h | h
    · exact ⟨a, Or.inl ⟨rfl, by rw [h]⟩⟩
    · exact ⟨b, Or.inr ⟨by rw [h], rfl⟩⟩

lemma mem_edgeSet_cycleSubgraphOfSeq {n k : ℕ} [NeZero k] (hk : 3 ≤ k) {v₀ : Fin n}
    (v : Fin (k - 1) → Fin n) (hvinj : Function.Injective v) (hvu : ∀ i, v i ≠ v₀)
    (e : Sym2 (Fin n)) :
    e ∈ (cycleSubgraphOfSeq hk v hvinj hvu).edgeSet ↔
      ∃ r : Fin k, e = s(seqCycleVert hk v₀ v r, seqCycleVert hk v₀ v (r + 1)) := by
  induction e using Sym2.ind with | _ a b =>
  change (∃ r : Fin k, (a = seqCycleVert hk v₀ v r ∧ b = seqCycleVert hk v₀ v (r + 1)) ∨
    (a = seqCycleVert hk v₀ v (r + 1) ∧ b = seqCycleVert hk v₀ v r)) ↔
    ∃ r : Fin k, s(a, b) = s(seqCycleVert hk v₀ v r, seqCycleVert hk v₀ v (r + 1))
  constructor
  · rintro ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨r, rfl⟩
    · exact ⟨r, Sym2.eq_swap⟩
  · rintro ⟨r, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨r, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨r, Or.inr ⟨h1, h2⟩⟩

lemma greedy_budget_le_one_full {V : Type*} [Fintype V] {k : ℕ} (hk : 3 ≤ k)
    {w : Sym2 V → ℝ} (hw : IsProbabilityEdgeWeight (⊤ : SimpleGraph V) w)
    {v₁ v₀ : V} (hv₁₀ : v₁ ≠ v₀) {v : Fin (k - 1) → V}
    (hv0 : v ⟨0, by omega⟩ = v₁) (hvinj : Function.Injective v) (hvu : ∀ i, v i ≠ v₀)
    {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k - 1) :
    w s(v₀, v₁) +
      (∑ i ∈ Finset.Ico 1 (t + 1),
        weightedDegree (residualGraph v₁ v₀ v i) w (seqAt v v₀ (i - 1))) +
      totalEdgeWeight (residualGraph v₁ v₀ v (t + 1)) w ≤ 1 := by
  classical
  let E₀ : Finset (Sym2 V) := {s(v₀, v₁)}
  let E_star (i : ℕ) : Finset (Sym2 V) :=
    ((Finset.univ : Finset V).filter (fun u ↦
      (residualGraph v₁ v₀ v i).Adj (seqAt v v₀ (i - 1)) u)).image
      (fun u ↦ s(seqAt v v₀ (i - 1), u))
  let E_rem : Finset (Sym2 V) := (residualGraph v₁ v₀ v (t + 1)).edgeFinset
  have hE₀_sub : E₀ ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    rw [mem_edgeFinset]
    exact hv₁₀.symm
  have hE_star_sub : ∀ i ∈ Finset.Ico 1 (t + 1), E_star i ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro i _ e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    rw [mem_edgeFinset]
    exact (residualGraph v₁ v₀ v i).ne_of_adj (Finset.mem_filter.mp hu).2
  have hE_rem_sub : E_rem ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono (residualGraph_le_top v₁ v₀ v (t + 1)) he
  have hE_star_sum : ∀ i ∈ Finset.Ico 1 (t + 1),
      (E_star i).sum w = weightedDegree (residualGraph v₁ v₀ v i) w (seqAt v v₀ (i - 1)) := by
    intro i _
    rw [weightedDegree_def]
    dsimp only [E_star]
    refine Finset.sum_image fun u₁ _ u₂ _ h ↦ ?_
    rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h1, h2⟩
    · exact h'
    · exact h2.trans h1
  have hdisj_0_star : ∀ i ∈ Finset.Ico 1 (t + 1), Disjoint E₀ (E_star i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
    by_cases hi1 : i = 1
    · subst hi1
      have hadj1 := (Finset.mem_filter.mp hu).2
      rw [seqAt_of_lt v v₀ (by omega : 0 < k - 1), hv0] at hadj1 heq
      rw [residualGraph_one] at hadj1
      exact hadj1.2 (heq.trans Sym2.eq_swap)
    · rw [seqAt_of_lt v v₀ (by omega : i - 1 < k - 1)] at heq
      have hne0 : v ⟨i - 1, by omega⟩ ≠ v₀ := hvu _
      have hne1 : v ⟨i - 1, by omega⟩ ≠ v₁ := by
        rw [← hv0]
        exact hvinj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne0 h1
      · exact hne1 h1
  have hdisj_star_star : Set.Pairwise (↑(Finset.Ico 1 (t + 1)))
      (fun i j ↦ Disjoint (E_star i) (E_star j)) := by
    intro i hi j hj hij
    wlog hlt : i < j generalizing i j
    · exact (this hj hi hij.symm (by omega)).symm
    rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
    rw [Finset.disjoint_left]
    intro e hei hej
    rcases Finset.mem_image.mp hei with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hej with ⟨u₂, hu₂, heq⟩
    have hadj_j := (Finset.mem_filter.mp hu₂).2
    rw [seqAt_of_lt v v₀ (by omega : i - 1 < k - 1)] at heq
    rw [seqAt_of_lt v v₀ (by omega : j - 1 < k - 1)] at hadj_j heq
    have hdel_i : ∀ z : V, ¬(residualGraph v₁ v₀ v j).Adj (v ⟨i - 1, by omega⟩) z ∧
        ¬(residualGraph v₁ v₀ v j).Adj z (v ⟨i - 1, by omega⟩) := by
      intro z
      rw [residualGraph_def, deleteVerts_adj, deleteVerts_adj]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact ⟨fun h _ _ ↦ h ⟨⟨i - 1, by omega⟩, by dsimp; omega, rfl⟩,
        fun _ h _ ↦ h ⟨⟨i - 1, by omega⟩, by dsimp; omega, rfl⟩⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h1] at hadj_j
      exact (hdel_i u₂).1 hadj_j
    · rw [h2] at hadj_j
      exact (hdel_i _).2 hadj_j
  have hdisj_0_rem : Disjoint E₀ E_rem := by
    rw [Finset.disjoint_singleton_left, mem_edgeFinset]
    intro hadj
    rw [residualGraph_def, mem_edgeSet, deleteVerts_adj] at hadj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hadj
    exact hadj.2.1 ⟨⟨0, by omega⟩, by dsimp; omega, hv0⟩
  have hdisj_star_rem : ∀ i ∈ Finset.Ico 1 (t + 1), Disjoint (E_star i) E_rem := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.disjoint_left]
    intro e hei her
    rcases Finset.mem_image.mp hei with ⟨u, _, rfl⟩
    rw [seqAt_of_lt v v₀ (by omega : i - 1 < k - 1), mem_edgeFinset,
      residualGraph_def, mem_edgeSet, deleteVerts_adj] at her
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at her
    exact her.1 ⟨⟨i - 1, by omega⟩, by dsimp; omega, rfl⟩
  let U_stars := (Finset.Ico 1 (t + 1)).biUnion E_star
  have hdisj_0_U : Disjoint E₀ U_stars := by
    rw [Finset.disjoint_biUnion_right]
    exact hdisj_0_star
  have hdisj_U_rem : Disjoint U_stars E_rem := by
    rw [Finset.disjoint_biUnion_left]
    exact hdisj_star_rem
  have hsub_all : E₀ ∪ U_stars ∪ E_rem ⊆ (⊤ : SimpleGraph V).edgeFinset :=
    Finset.union_subset (Finset.union_subset hE₀_sub (Finset.biUnion_subset.mpr hE_star_sub))
      hE_rem_sub
  have hsum_union : (E₀ ∪ U_stars ∪ E_rem).sum w =
      w s(v₀, v₁) +
        (∑ i ∈ Finset.Ico 1 (t + 1),
          weightedDegree (residualGraph v₁ v₀ v i) w (seqAt v v₀ (i - 1))) +
        totalEdgeWeight (residualGraph v₁ v₀ v (t + 1)) w := by
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_0_rem, hdisj_U_rem⟩),
      Finset.sum_union hdisj_0_U, Finset.sum_singleton,
      Finset.sum_biUnion hdisj_star_star, Finset.sum_congr rfl hE_star_sum,
      totalEdgeWeight_eq_sum_edgeFinset]
  rw [← hsum_union]
  calc
    (E₀ ∪ U_stars ∪ E_rem).sum w ≤ (⊤ : SimpleGraph V).edgeFinset.sum w :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun e he _ ↦
        hw.1 e (mem_edgeFinset.mp he)
    _ = 1 := by
      rw [← totalEdgeWeight_eq_sum_edgeFinset, hw.2]

lemma pathWeightBetween_deleteEdge_endpoints' {V : Type*} [Fintype V]
    {k : ℕ} (hk : 3 ≤ k) (w : Sym2 V → ℝ) {v₁ v₀ : V} :
    pathWeightBetween (deleteEdge (⊤ : SimpleGraph V) s(v₁, v₀)) w k v₁ v₀ =
      pathWeightBetween (⊤ : SimpleGraph V) w k v₁ v₀ := by
  classical
  rw [pathWeightBetween_def, pathWeightBetween_def, validPathsBetween_def, validPathsBetween_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, deleteEdge_adj, top_adj]
  refine ⟨fun ⟨h2, hinj, h0, hk1, hadj⟩ ↦ ⟨h2, hinj, h0, hk1, fun i ↦ (hadj i).1⟩, ?_⟩
  rintro ⟨h2, hinj, ⟨hj0, hp0⟩, ⟨hjk1, hpk1⟩, hadj⟩
  refine ⟨h2, hinj, ⟨hj0, hp0⟩, ⟨hjk1, hpk1⟩, fun i ↦ ⟨hadj i, fun heq ↦ ?_⟩⟩
  rcases i with ⟨ival, hival⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · have hi0 := hinj (h1.trans hp0.symm)
    have hi1 := hinj (h2'.trans hpk1.symm)
    have hval0 : ival = 0 := Fin.mk.inj hi0
    have hval1 : ival + 1 = k - 1 := Fin.mk.inj hi1
    omega
  · have hi0 := hinj (h1.trans hpk1.symm)
    have hval : ival = k - 1 := Fin.mk.inj hi0
    omega

/-- In `G_{j+1}`, if every edge outside `CFin` has weight `0`, then any `(k - j)`-vertex path to
`v₀` starting at `u ≠ seqAt v v₀ j` has path weight `0`. -/
lemma no_path_in_residual_of_ne_seqAt {n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {w₀ : Sym2 (Fin n) → ℝ} {v₁ v₀ : Fin n} {v : Fin (k - 1) → Fin n}
    (hv0 : v ⟨0, by omega⟩ = v₁) (hvinj : Function.Injective v) (hvu : ∀ i, v i ≠ v₀)
    {j : ℕ} (hj1 : 1 ≤ j)
    (hG_j1_zero : ∀ e ∈ (residualGraph v₁ v₀ v (j + 1)).edgeSet,
      e ∉ (cycleSubgraphOfSeq hk v hvinj hvu).edgeSet → w₀ e = 0)
    {u : Fin n} (hu_ne : u ≠ seqAt v v₀ j) :
    pathWeightBetween (residualGraph v₁ v₀ v (j + 1)) w₀ (k - j) u v₀ = 0 := by
  classical
  let CFin := cycleSubgraphOfSeq hk v hvinj hvu
  let Gj1 := residualGraph v₁ v₀ v (j + 1)
  rw [pathWeightBetween_def, validPathsBetween_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨h2, hinj_p, ⟨h0_p, hp0_u⟩, ⟨hkj1_p, hpkj1_v₀⟩, hadj_p⟩
  by_contra hprod_ne
  have h_edge_pos : ∀ i : Fin (k - j - 1),
      w₀ s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩) ≠ 0 :=
    fun i hi0 ↦ hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
  have h_edge_r : ∀ i : Fin (k - j - 1),
      ∃ r : Fin k, j + 1 ≤ r.val ∧
        s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩) =
          s(seqCycleVert hk v₀ v r, seqCycleVert hk v₀ v (r + 1)) := by
    intro i
    have hadj_i := hadj_p i
    have hmemC : s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩) ∈ CFin.edgeSet := by
      by_contra hnotC
      exact h_edge_pos i (hG_j1_zero _ hadj_i hnotC)
    rcases (mem_edgeSet_cycleSubgraphOfSeq hk v hvinj hvu _).mp hmemC with ⟨r, heq_r⟩
    refine ⟨r, ?_, heq_r⟩
    by_contra hr_lt
    push Not at hr_lt
    by_cases hr0 : r.val = 0
    · have hr_fin : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr_fin, fin_add_one_eq_of_lt hk (by omega), seqCycleVert_zero,
        seqCycleVert_of_pos hk v₀ v (by omega) (by omega), hv0] at heq_r
      have hv₁_in : v₁ ∈ s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩) := by
        rw [heq_r]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hv₁_in with hv1 | hv1
      · have hadj1 := hadj_i
        rw [← hv1] at hadj1
        rw [residualGraph_def, deleteVerts_adj] at hadj1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hadj1
        exact hadj1.1 ⟨⟨0, by omega⟩, by dsimp; omega, hv0⟩
      · have hadj1 := hadj_i
        rw [← hv1] at hadj1
        rw [residualGraph_def, deleteVerts_adj] at hadj1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hadj1
        exact hadj1.2.1 ⟨⟨0, by omega⟩, by dsimp; omega, hv0⟩
    · have hr_eq : seqCycleVert hk v₀ v r = v ⟨r.val - 1, by omega⟩ := by
        have : r = ⟨r.val, r.isLt⟩ := Fin.ext rfl
        rw [this, seqCycleVert_of_pos hk v₀ v (by omega) r.isLt]
      rw [hr_eq] at heq_r
      have hvr_in : v ⟨r.val - 1, by omega⟩ ∈
          s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩) := by
        rw [heq_r]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hvr_in with hvr | hvr
      · have hadj1 := hadj_i
        rw [← hvr] at hadj1
        rw [residualGraph_def, deleteVerts_adj] at hadj1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hadj1
        exact hadj1.1 ⟨⟨r.val - 1, by omega⟩, by dsimp; omega, rfl⟩
      · have hadj1 := hadj_i
        rw [← hvr] at hadj1
        rw [residualGraph_def, deleteVerts_adj] at hadj1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hadj1
        exact hadj1.2.1 ⟨⟨r.val - 1, by omega⟩, by dsimp; omega, rfl⟩
  let idxSet : Finset (Fin k) :=
    Finset.univ.filter (fun r : Fin k ↦ r.val = 0 ∨ j + 1 ≤ r.val)
  let S_j : Finset (Fin n) := idxSet.image (seqCycleVert hk v₀ v)
  have hS_j_card : S_j.card = k - j := by
    rw [Finset.card_image_of_injective _ (seqCycleVert_injective hk hvinj hvu)]
    have hbij_idx : idxSet.card = (Finset.Ico 0 (k - j)).card := by
      refine Finset.card_bij
        (fun r _ ↦ if r.val = 0 then 0 else r.val - j)
        (fun r hr ↦ by
          rcases Finset.mem_filter.mp hr with ⟨_, hr0 | hrj⟩
          · simp [hr0]; omega
          · simp only [Finset.mem_Ico, zero_le, true_and]
            split_ifs with h0 <;> omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          rcases Finset.mem_filter.mp hr₁ with ⟨_, hr₁0 | hr₁j⟩ <;>
          rcases Finset.mem_filter.mp hr₂ with ⟨_, hr₂0 | hr₂j⟩
          · exact Fin.ext (by omega)
          · simp only [hr₁0, ↓reduceIte] at h
            split_ifs at h with h0 <;> omega
          · simp only [hr₂0, ↓reduceIte] at h
            split_ifs at h with h0 <;> omega
          · have h1 : r₁.val ≠ 0 := by omega
            have h2 : r₂.val ≠ 0 := by omega
            simp only [h1, h2, ↓reduceIte] at h
            exact Fin.ext (by omega))
        (fun s hs ↦ by
          rw [Finset.mem_Ico] at hs
          by_cases hs0 : s = 0
          · refine ⟨⟨0, by omega⟩, ?_, by simp [hs0]⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          · refine ⟨⟨s + j, by omega⟩, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp; omega)⟩
            · simp; omega)
    rw [hbij_idx, Nat.card_Ico, Nat.sub_zero]
  have hrange_sub : Finset.univ.image p ⊆ S_j := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases a with ⟨aval, haval⟩
    by_cases ha_last : aval = k - j - 1
    · have ha_eq : (⟨aval, haval⟩ : Fin (k - j)) = ⟨k - j - 1, hkj1_p⟩ := Fin.ext ha_last
      rw [ha_eq, hpkj1_v₀]
      refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, ?_, seqCycleVert_zero hk v₀ v⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    · obtain ⟨r, hrj, heq_r⟩ := h_edge_r ⟨aval, by omega⟩
      have hp_mem : p ⟨aval, haval⟩ ∈
          s(seqCycleVert hk v₀ v r, seqCycleVert hk v₀ v (r + 1)) := by
        rw [← heq_r]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hp_mem with h1 | h2
      · rw [h1]
        refine Finset.mem_image.mpr ⟨r, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hrj⟩
      · rw [h2]
        refine Finset.mem_image.mpr ⟨r + 1, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hrk1 : r.val = k - 1
        · left
          rw [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k), hrk1,
            show k - 1 + 1 = k by omega, Nat.mod_self]
        · right
          rw [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k),
            Nat.mod_eq_of_lt (by omega : r.val + 1 < k)]
          omega
  have hrange_eq : Finset.univ.image p = S_j := by
    refine Finset.eq_of_subset_of_card_le hrange_sub ?_
    rw [Finset.card_image_of_injective _ hinj_p, Finset.card_fin, hS_j_card]
  have hvj1_in : seqAt v v₀ j ∈ S_j := by
    rw [seqAt_of_lt v v₀ (by omega : j < k - 1)]
    refine Finset.mem_image.mpr ⟨⟨j + 1, by omega⟩, ?_,
      seqCycleVert_of_pos hk v₀ v (by omega) (by omega)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp)⟩
  rw [← hrange_eq] at hvj1_in
  rcases Finset.mem_image.mp hvj1_in with ⟨a, _, ha_eq⟩
  rcases a with ⟨aval, haval⟩
  have ha0 : aval = 0 := by
    by_contra ha_ne0
    have ha_last : aval ≠ k - j - 1 := by
      intro hlast
      have : (⟨aval, haval⟩ : Fin (k - j)) = ⟨k - j - 1, hkj1_p⟩ := Fin.ext hlast
      rw [this, hpkj1_v₀, seqAt_of_lt v v₀ (by omega : j < k - 1)] at ha_eq
      exact hvu _ ha_eq.symm
    obtain ⟨r₁, _, heq₁⟩ := h_edge_r ⟨aval - 1, by omega⟩
    obtain ⟨r₂, _, heq₂⟩ := h_edge_r ⟨aval, by omega⟩
    have hidx_a : (⟨aval - 1 + 1, by omega⟩ : Fin (k - j)) = ⟨aval, haval⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx_a, ha_eq] at heq₁
    rw [ha_eq] at heq₂
    have hmem₁ : seqAt v v₀ j ∈
        s(seqCycleVert hk v₀ v r₁, seqCycleVert hk v₀ v (r₁ + 1)) := by
      rw [← heq₁]; exact Sym2.mem_mk_right _ _
    have hmem₂ : seqAt v v₀ j ∈
        s(seqCycleVert hk v₀ v r₂, seqCycleVert hk v₀ v (r₂ + 1)) := by
      rw [← heq₂]; exact Sym2.mem_mk_left _ _
    have hc_j : seqCycleVert hk v₀ v ⟨j + 1, by omega⟩ = seqAt v v₀ j := by
      rw [seqCycleVert_of_pos hk v₀ v (by omega) (by omega),
        seqAt_of_lt v v₀ (by omega : j < k - 1)]
      congr 1
    have hr₁_eq : r₁ = ⟨j + 1, by omega⟩ := by
      rcases Sym2.mem_iff.mp hmem₁ with h1 | h2
      · exact seqCycleVert_injective hk hvinj hvu (h1.symm.trans hc_j.symm)
      · exfalso
        have hr1_eq := seqCycleVert_injective hk hvinj hvu (h2.symm.trans hc_j.symm)
        have hval := congrArg Fin.val hr1_eq
        rw [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k)] at hval
        simp only at hval
        by_cases hr1k : r₁.val + 1 < k
        · rw [Nat.mod_eq_of_lt hr1k] at hval; omega
        · have : r₁.val + 1 = k := by omega
          rw [this, Nat.mod_self] at hval; omega
    have hr₂_eq : r₂ = ⟨j + 1, by omega⟩ := by
      rcases Sym2.mem_iff.mp hmem₂ with h1 | h2
      · exact seqCycleVert_injective hk hvinj hvu (h1.symm.trans hc_j.symm)
      · exfalso
        have hr2_eq := seqCycleVert_injective hk hvinj hvu (h2.symm.trans hc_j.symm)
        have hval := congrArg Fin.val hr2_eq
        rw [Fin.val_add, Fin.val_one' k, Nat.mod_eq_of_lt (by omega : 1 < k)] at hval
        simp only at hval
        by_cases hr2k : r₂.val + 1 < k
        · rw [Nat.mod_eq_of_lt hr2k] at hval; omega
        · have : r₂.val + 1 = k := by omega
          rw [this, Nat.mod_self] at hval; omega
    rw [hr₁_eq] at heq₁
    rw [hr₂_eq] at heq₂
    have heq12 :
        s(p ⟨aval - 1, by omega⟩, seqAt v v₀ j) =
          s(seqAt v v₀ j, p ⟨aval + 1, by omega⟩) := heq₁.trans heq₂.symm
    rcases Sym2.eq_iff.mp heq12 with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hinj_eq := hinj_p (h1.trans ha_eq.symm)
      have hval : aval - 1 = aval := Fin.mk.inj hinj_eq
      omega
    · have hinj_eq := hinj_p h1
      have hval : aval - 1 = aval + 1 := Fin.mk.inj hinj_eq
      omega
  have ha_fin : (⟨aval, haval⟩ : Fin (k - j)) = ⟨0, h0_p⟩ := Fin.ext ha0
  rw [ha_fin, hp0_u] at ha_eq
  exact hu_ne ha_eq

end EqualityHelpers

end Papers.arxiv_2205_15810
