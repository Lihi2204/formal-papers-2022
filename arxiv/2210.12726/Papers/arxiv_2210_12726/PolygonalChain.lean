module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Ya-Qian Zheng, Xin-Bei Peng,
   "The statistical analysis for Sombor indices in a random polygonal chain networks",
   arXiv:2210.12726 (v1), https://arxiv.org/abs/2210.12726. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SomborIndex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic `l`-Polygonal Chains and Sombor Index Decompositions

This module formalizes the deterministic `l`-polygonal chain graph `polygonalChainGraph l n ω`
(`l ≥ 4`, `n ≥ 1`, attachment-type sequence `ω : Fin (n - 2) → Fin (l / 2)`) on the canonical
vertex type `Fin n × Fin l` (Section 1, Figures 1–2, and Section 3 of `arXiv:2210.12726v1`) and
establishes the exact linear-in-count Sombor index formula (`Theorem 2.4` and `Theorem 3.1`
deterministic backbone).

## Main declarations

* `Papers.arxiv_2210_12726.bridgeTarget`,
  `Papers.arxiv_2210_12726.polygonalChainGraph`: concrete `SimpleGraph (Fin n × Fin l)`
  realizing an `l`-polygonal chain of length `n` with attachment offsets `ω`.
* `Papers.arxiv_2210_12726.card_vertices_polygonalChainGraph`,
  `Papers.arxiv_2210_12726.card_edges_polygonalChainGraph`,
  `Papers.arxiv_2210_12726.degree_polygonalChainGraph_mem`: exact vertex count `n * l`, edge
  count `n * l + (n - 1)`, and `{2, 3}` vertex-degree classification.
* `Papers.arxiv_2210_12726.somborWeight22`, `Papers.arxiv_2210_12726.somborWeight23`,
  `Papers.arxiv_2210_12726.somborWeight33`, `Papers.arxiv_2210_12726.attachIncrement`,
  `Papers.arxiv_2210_12726.slopeCoeffA`, `Papers.arxiv_2210_12726.linearCoeffB`,
  `Papers.arxiv_2210_12726.constCoeffC`: exact Sombor edge weights and affine coefficients.
* `Papers.arxiv_2210_12726.shiftedSomborIndex_polygonalChainGraph_two`,
  `Papers.arxiv_2210_12726.shiftedSomborIndex_polygonalChainGraph_eq_sum`,
  `Papers.arxiv_2210_12726.shiftedSomborIndex_polygonalChainGraph`: exact closed-form Sombor
  index of any `l`-polygonal chain of length `n ≥ 2`.

## Source correspondence

`test.tex` (`arXiv:2210.12726v1`):
* Section 1 (`2.jpg`, `44.jpg`) & Section 2 (`defi`, line 149):
  `polygonalChainGraph`, `bridgeTarget`.
* Section 2 (`thm`, line 210) & Section 3 (`thm`, line 284):
  `shiftedSomborIndex_polygonalChainGraph_eq_sum`,
  `shiftedSomborIndex_polygonalChainGraph`.

## Formalization Notes

In `arXiv:2210.12726v1`, the general slope/intercept formulas in Corollaries 3.2 and 3.3 contain
sign/arithmetic slips when combining `SO_a(PC_2)`, `A_1`, and `A_2`; `slopeCoeffA`, `linearCoeffB`,
and `constCoeffC` state the exact formulas proved directly on `polygonalChainGraph`.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2210_12726

/-! ### 1. Concrete `l`-Polygonal Chain Graph -/

/-- Outgoing bridge attachment vertex on polygon `j` (`0 ≤ j < n - 1`) in an `l`-polygonal chain
(`l ≥ 4`): on polygon `0` the bridge attaches at vertex `0`, while on polygon `m + 1` it attaches
at vertex `ω(m) + 1 ∈ {1, ..., l / 2}` at cyclic distance `ω(m) + 1` from the incoming bridge
vertex `0`. -/
def bridgeTarget (l n : ℕ) (hl : 4 ≤ l) (ω : Fin (n - 2) → Fin (l / 2)) (j : ℕ) : Fin l :=
  match j with
  | 0 => ⟨0, by omega⟩
  | m + 1 =>
    if h : m < n - 2 then
      ⟨(ω ⟨m, h⟩).1 + 1, by omega⟩
    else
      ⟨1, by omega⟩

/-- Concrete `SimpleGraph (Fin n × Fin l)` representing an `l`-polygonal chain `PC_n` (`l ≥ 4`,
`n ≥ 1`) with `n` `l`-cycles `O_0, ..., O_{n-1}` joined sequentially by `n - 1` bridge edges
determined by `ω : Fin (n - 2) → Fin (l / 2)`. -/
def polygonalChainGraph (l n : ℕ) (hl : 4 ≤ l) (ω : Fin (n - 2) → Fin (l / 2)) :
    SimpleGraph (Fin n × Fin l) where
  Adj p q :=
    (p.1 = q.1 ∧ (cycleGraph l).Adj p.2 q.2) ∨
    (0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩ ∧
      q = (⟨p.1.1 - 1, by omega⟩, bridgeTarget l n hl ω (p.1.1 - 1))) ∨
    (∃ h : p.1.1 + 1 < n, p.2 = bridgeTarget l n hl ω p.1.1 ∧
      q = (⟨p.1.1 + 1, h⟩, ⟨0, by omega⟩))
  symm := ⟨by
    rintro p q (⟨hj, hadj⟩ | ⟨hp1, hp2, rfl⟩ | ⟨hp1, hp2, rfl⟩)
    · exact Or.inl ⟨hj.symm, hadj.symm⟩
    · refine Or.inr (Or.inr ⟨by dsimp; omega, rfl, Prod.ext ?_ hp2⟩)
      ext; dsimp; omega
    · refine Or.inr (Or.inl ⟨by dsimp; omega, rfl, Prod.ext ?_ hp2⟩)
      ext; dsimp⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨_, hadj⟩ | ⟨_, _, hq⟩ | ⟨_, _, hq⟩
    · exact (cycleGraph l).loopless.irrefl p.2 hadj
    · have := congrArg (fun x : Fin n × Fin l ↦ x.1.1) hq
      dsimp at this; omega
    · have := congrArg (fun x : Fin n × Fin l ↦ x.1.1) hq
      dsimp at this; omega⟩

noncomputable instance instDecidableRelPolygonalChainGraphAdj (l n : ℕ) (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) :
    DecidableRel (polygonalChainGraph l n hl ω).Adj :=
  Classical.decRel _

/-- Total number of vertices in `polygonalChainGraph l n hl ω` is `n * l`. -/
theorem card_vertices_polygonalChainGraph (l n : ℕ) :
    Fintype.card (Fin n × Fin l) = n * l := by
  simp

/-- For every `m`, `bridgeTarget l n hl ω (m + 1) ≠ 0`. -/
theorem bridgeTarget_succ_ne_zero (l n : ℕ) (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (m : ℕ) :
    bridgeTarget l n hl ω (m + 1) ≠ ⟨0, by omega⟩ := by
  dsimp [bridgeTarget]
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

private lemma bridgeTarget_zero (l n : ℕ) (hl : 4 ≤ l) (ω : Fin (n - 2) → Fin (l / 2)) :
    bridgeTarget l n hl ω 0 = ⟨0, by omega⟩ := rfl

private lemma bridgeTarget_succ (l n : ℕ) (hl : 4 ≤ l) (ω : Fin (n - 2) → Fin (l / 2)) (m : ℕ) :
    bridgeTarget l n hl ω (m + 1) =
      if h : m < n - 2 then ⟨(ω ⟨m, h⟩).1 + 1, by omega⟩ else ⟨1, by omega⟩ := rfl

private lemma not_hasInBridge_and_hasOutBridge (l n : ℕ) (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (p : Fin n × Fin l) :
    ¬ ((0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩) ∧
       (p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1)) := by
  rintro ⟨⟨_, hp2⟩, ⟨_, hp2'⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, p.1.1 = m + 1 := ⟨p.1.1 - 1, by omega⟩
  rw [hm] at hp2'
  exact bridgeTarget_succ_ne_zero l n hl ω m (hp2'.symm.trans hp2)

private lemma fin_sub_one_ne_add_one {m : ℕ} (x : Fin (m + 4)) : x - 1 ≠ x + 1 := by
  intro h
  have h2 : (2 : Fin (m + 4)) = 0 := by
    calc (2 : Fin (m + 4)) = (x + 1) - (x - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  have hv : (2 : Fin (m + 4)).val = (0 : Fin (m + 4)).val := congrArg Fin.val h2
  change 2 % (m + 4) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma mem_neighborFinset_polygonalChainGraph_iff (l n : ℕ) [NeZero l] (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (p q : Fin n × Fin l) :
    q ∈ (polygonalChainGraph l n hl ω).neighborFinset p ↔
      (p.1 = q.1 ∧ (q.2 = p.2 - 1 ∨ q.2 = p.2 + 1)) ∨
      (0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩ ∧
        q = (⟨p.1.1 - 1, by omega⟩, bridgeTarget l n hl ω (p.1.1 - 1))) ∨
      (∃ h : p.1.1 + 1 < n, p.2 = bridgeTarget l n hl ω p.1.1 ∧
        q = (⟨p.1.1 + 1, h⟩, ⟨0, by omega⟩)) := by
  have hadj : (cycleGraph l).Adj p.2 q.2 ↔ q.2 = p.2 - 1 ∨ q.2 = p.2 + 1 := by
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 4 := ⟨l - 4, by omega⟩
    rw [← SimpleGraph.mem_neighborFinset, cycleGraph_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [SimpleGraph.mem_neighborFinset]
  change (p.1 = q.1 ∧ (cycleGraph l).Adj p.2 q.2) ∨ _ ↔ _
  rw [hadj]

private lemma neighborFinset_polygonalChainGraph_in (l n : ℕ) [NeZero l] (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (p : Fin n × Fin l)
    (hin : 0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩) :
    (polygonalChainGraph l n hl ω).neighborFinset p =
      {(p.1, p.2 - 1), (p.1, p.2 + 1),
        (⟨p.1.1 - 1, by omega⟩, bridgeTarget l n hl ω (p.1.1 - 1))} := by
  have hout : ¬ (p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1) :=
    fun h ↦ not_hasInBridge_and_hasOutBridge l n hl ω p ⟨hin, h⟩
  ext q
  rw [mem_neighborFinset_polygonalChainGraph_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨hj, h2 | h2⟩ | ⟨_, _, rfl⟩ | ⟨h1, h2, _⟩)
    · exact Or.inl (Prod.ext hj.symm h2)
    · exact Or.inr (Or.inl (Prod.ext hj.symm h2))
    · exact Or.inr (Or.inr rfl)
    · exfalso; exact hout ⟨h1, h2⟩
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨hin.1, hin.2, rfl⟩)

private lemma neighborFinset_polygonalChainGraph_out (l n : ℕ) [NeZero l] (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (p : Fin n × Fin l)
    (hout : p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1) :
    (polygonalChainGraph l n hl ω).neighborFinset p =
      {(p.1, p.2 - 1), (p.1, p.2 + 1), (⟨p.1.1 + 1, hout.1⟩, ⟨0, by omega⟩)} := by
  have hin : ¬ (0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩) :=
    fun h ↦ not_hasInBridge_and_hasOutBridge l n hl ω p ⟨h, hout⟩
  ext q
  rw [mem_neighborFinset_polygonalChainGraph_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨hj, h2 | h2⟩ | ⟨h1, h2, _⟩ | ⟨_, _, rfl⟩)
    · exact Or.inl (Prod.ext hj.symm h2)
    · exact Or.inr (Or.inl (Prod.ext hj.symm h2))
    · exfalso; exact hin ⟨h1, h2⟩
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr (Or.inr ⟨hout.1, hout.2, rfl⟩)

private lemma neighborFinset_polygonalChainGraph_deg2 (l n : ℕ) [NeZero l] (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (p : Fin n × Fin l)
    (hin : ¬ (0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩))
    (hout : ¬ (p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1)) :
    (polygonalChainGraph l n hl ω).neighborFinset p =
      {(p.1, p.2 - 1), (p.1, p.2 + 1)} := by
  ext q
  rw [mem_neighborFinset_polygonalChainGraph_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨hj, h2 | h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact Or.inl (Prod.ext hj.symm h2)
    · exact Or.inr (Prod.ext hj.symm h2)
    · exfalso; exact hin ⟨h1, h2⟩
    · exfalso; exact hout ⟨h1, h2⟩
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩

/-- Exact degree formula for every vertex `p = (j, x)` of `polygonalChainGraph l n hl ω`:
`2` if `p` is neither an incoming nor an outgoing bridge endpoint, and `3` otherwise. -/
theorem degree_polygonalChainGraph (l n : ℕ) (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (p : Fin n × Fin l) :
    (polygonalChainGraph l n hl ω).degree p =
      if (0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩) ∨
         (p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1)
      then 3 else 2 := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 4 := ⟨l - 4, by omega⟩
  have hcyc : p.2 - 1 ≠ p.2 + 1 := fin_sub_one_ne_add_one p.2
  rw [SimpleGraph.degree]
  by_cases hin : 0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩
  · have hif : (0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩) ∨
        (p.1.1 + 1 < n ∧ p.2 = bridgeTarget (l' + 4) n hl ω p.1.1) := Or.inl hin
    simp only [hif, ↓reduceIte]
    rw [neighborFinset_polygonalChainGraph_in (l' + 4) n hl ω p hin,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      intro h; have := h.1; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hcyc (Fin.ext h)
      · omega
  · by_cases hout : p.1.1 + 1 < n ∧ p.2 = bridgeTarget (l' + 4) n hl ω p.1.1
    · have hif : (0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩) ∨
          (p.1.1 + 1 < n ∧ p.2 = bridgeTarget (l' + 4) n hl ω p.1.1) := Or.inr hout
      simp only [hif, ↓reduceIte]
      rw [neighborFinset_polygonalChainGraph_out (l' + 4) n hl ω p hout,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        intro h; have := h.1; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hcyc (Fin.ext h)
        · omega
    · have hif : ¬ ((0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩) ∨
          (p.1.1 + 1 < n ∧ p.2 = bridgeTarget (l' + 4) n hl ω p.1.1)) :=
        not_or.mpr ⟨hin, hout⟩
      simp only [hif, ↓reduceIte]
      rw [neighborFinset_polygonalChainGraph_deg2 (l' + 4) n hl ω p hin hout, Finset.card_pair]
      simp only [ne_eq, Prod.mk.injEq, true_and]
      exact hcyc

/-- Every vertex of `polygonalChainGraph l n hl ω` has degree `2` or `3`. -/
theorem degree_polygonalChainGraph_mem (l n : ℕ) (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (p : Fin n × Fin l) :
    (polygonalChainGraph l n hl ω).degree p = 2 ∨
      (polygonalChainGraph l n hl ω).degree p = 3 := by
  rw [degree_polygonalChainGraph]
  split_ifs <;> simp

/-- Total number of edges in `polygonalChainGraph l n hl ω` (`n ≥ 1`) is `n * l + (n - 1)`. -/
theorem card_edges_polygonalChainGraph (l n : ℕ) (hl : 4 ≤ l) (hn : 1 ≤ n)
    (ω : Fin (n - 2) → Fin (l / 2)) :
    (polygonalChainGraph l n hl ω).edgeFinset.card = n * l + (n - 1) := by
  have hhand := (polygonalChainGraph l n hl ω).sum_degrees_eq_twice_card_edges
  have hsum : ∑ p : Fin n × Fin l, (polygonalChainGraph l n hl ω).degree p =
      2 * (n * l + (n - 1)) := by
    simp_rw [degree_polygonalChainGraph]
    have hsplit : ∀ p : Fin n × Fin l,
        (if (0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩) ∨
            (p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1)
          then 3 else 2) =
        2 + (if 0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩ then 1 else 0) +
          (if p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1 then 1 else 0) := by
      intro p
      by_cases h1 : 0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩
      · have h2 : ¬ (p.1.1 + 1 < n ∧ (⟨0, by omega⟩ : Fin l) = bridgeTarget l n hl ω p.1.1) :=
          fun h ↦ not_hasInBridge_and_hasOutBridge l n hl ω p ⟨h1, ⟨h.1, h1.2.trans h.2⟩⟩
        simp only [h1, h2, and_self, or_false, ↓reduceIte]
      · by_cases h2 : p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1
        · have h1' : ¬ (0 < p.1.1 ∧ bridgeTarget l n hl ω p.1.1 = ⟨0, by omega⟩) :=
            fun h ↦ h1 ⟨h.1, h2.2.trans h.2⟩
          simp only [h1', h2, and_self, false_or, ↓reduceIte]
        · simp only [h1, h2, or_self, ↓reduceIte]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have hin_card : (Finset.univ.filter fun p : Fin n × Fin l ↦
        0 < p.1.1 ∧ p.2 = ⟨0, by omega⟩).card = n - 1 := by
      rw [← Finset.card_range (n - 1)]
      refine Finset.card_bij (fun (p : Fin n × Fin l) _ ↦ p.1.1 - 1) ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ h
        have hp₁' := (Finset.mem_filter.mp hp₁).2
        have hp₂' := (Finset.mem_filter.mp hp₂).2
        ext
        · omega
        · rw [hp₁'.2, hp₂'.2]
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        refine ⟨(⟨m + 1, by omega⟩, ⟨0, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, rfl⟩⟩, by dsimp⟩
    have hout_card : (Finset.univ.filter fun p : Fin n × Fin l ↦
        p.1.1 + 1 < n ∧ p.2 = bridgeTarget l n hl ω p.1.1).card = n - 1 := by
      rw [← Finset.card_range (n - 1)]
      refine Finset.card_bij (fun (p : Fin n × Fin l) _ ↦ p.1.1) ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ h
        have hp₁' := (Finset.mem_filter.mp hp₁).2
        have hp₂' := (Finset.mem_filter.mp hp₂).2
        ext
        · exact h
        · rw [hp₁'.2, hp₂'.2, h]
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        refine ⟨(⟨m, by omega⟩, bridgeTarget l n hl ω m),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, rfl⟩⟩, rfl⟩
    simp only [Finset.sum_boole, Nat.cast_id, hin_card, hout_card]
    omega
  omega

/-! ### 3. Edge-Type Weights and Affine Sombor Coefficients -/

/-- Sombor weight of a `(2, 2)`-edge: `√((2 - a)² + (2 - a)²) = √2 * |2 - a|`. -/
noncomputable def somborWeight22 (a : ℝ) : ℝ :=
  Real.sqrt 2 * |2 - a|

/-- Sombor weight of a `(2, 3)`-edge: `√((2 - a)² + (3 - a)²) = √(2a² - 10a + 13)`. -/
noncomputable def somborWeight23 (a : ℝ) : ℝ :=
  Real.sqrt (2 * a ^ 2 - 10 * a + 13)

/-- Sombor weight of a `(3, 3)`-edge: `√((3 - a)² + (3 - a)²) = √2 * |3 - a|`. -/
noncomputable def somborWeight33 (a : ℝ) : ℝ :=
  Real.sqrt 2 * |3 - a|

/-- Sombor index increment `A_{i+1}` when attaching a new `l`-cycle at offset `i : Fin (l / 2)`
(where `i = 0` corresponds to the ortho/adjacent attachment `PC_n^1` and `i ≠ 0` corresponds to
non-adjacent attachments `PC_n^2, ..., PC_n^k`). -/
noncomputable def attachIncrement (l : ℕ) (a : ℝ) (i : Fin (l / 2)) : ℝ :=
  if i.1 = 0 then
    ((l - 3 : ℕ) : ℝ) * somborWeight22 a + 2 * somborWeight23 a + 2 * somborWeight33 a
  else
    ((l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a + somborWeight33 a

/-- Exact slope coefficient `A(a) = A_1 - A_2 = √2 |2 - a| + √2 |3 - a| - 2 v_1`, independent of
the polygon size `l ≥ 4`. -/
noncomputable def slopeCoeffA (a : ℝ) : ℝ :=
  somborWeight22 a + somborWeight33 a - 2 * somborWeight23 a

/-- Exact linear-in-`n` coefficient `B(l, a) = A_2 = (l - 4) √2 |2 - a| + 4 v_1 + √2 |3 - a|`. -/
noncomputable def linearCoeffB (l : ℕ) (a : ℝ) : ℝ :=
  ((l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a + somborWeight33 a

/-- Exact constant intercept `C(a) = SO_a(PC_2) - 2 A_2 = 4 √2 |2 - a| - 4 v_1 - √2 |3 - a|`,
independent of the polygon size `l ≥ 4`. -/
noncomputable def constCoeffC (a : ℝ) : ℝ :=
  4 * somborWeight22 a - 4 * somborWeight23 a - somborWeight33 a

/-- Number of steps `m : Fin (n - 2)` choosing attachment type `i : Fin (l / 2)`. -/
def typeCount {k m : ℕ} (ω : Fin m → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun t : Fin m ↦ ω t = i).card

theorem somborWeight22_def (a : ℝ) : somborWeight22 a = Real.sqrt 2 * |2 - a| := by rfl

theorem somborWeight23_def (a : ℝ) : somborWeight23 a = Real.sqrt (2 * a ^ 2 - 10 * a + 13) := by
  rfl

theorem somborWeight33_def (a : ℝ) : somborWeight33 a = Real.sqrt 2 * |3 - a| := by rfl

theorem slopeCoeffA_def (a : ℝ) :
    slopeCoeffA a = somborWeight22 a + somborWeight33 a - 2 * somborWeight23 a := by rfl

theorem linearCoeffB_def (l : ℕ) (a : ℝ) :
    linearCoeffB l a = ((l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a +
      somborWeight33 a := by rfl

theorem constCoeffC_def (a : ℝ) :
    constCoeffC a = 4 * somborWeight22 a - 4 * somborWeight23 a - somborWeight33 a := by rfl

theorem typeCount_apply {k m : ℕ} (ω : Fin m → Fin k) (i : Fin k) :
    typeCount ω i = (Finset.univ.filter fun t : Fin m ↦ ω t = i).card := by rfl

/-! ### 4. Per-Polygon Ordered-Arc Decomposition -/

private noncomputable def degPairWeight (a : ℝ) (du dv : ℕ) : ℝ :=
  Real.sqrt (((du : ℝ) - a) ^ 2 + ((dv : ℝ) - a) ^ 2)

private lemma degPairWeight_two_two (a : ℝ) : degPairWeight a 2 2 = somborWeight22 a := by
  dsimp [degPairWeight, somborWeight22]
  have h2 : ((2 : ℝ) - a) ^ 2 + ((2 : ℝ) - a) ^ 2 = 2 * (2 - a) ^ 2 := by ring
  rw [h2, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]

private lemma degPairWeight_two_three (a : ℝ) : degPairWeight a 2 3 = somborWeight23 a := by
  dsimp [degPairWeight, somborWeight23]; congr 1; ring

private lemma degPairWeight_three_two (a : ℝ) : degPairWeight a 3 2 = somborWeight23 a := by
  dsimp [degPairWeight, somborWeight23]; congr 1; ring

private lemma degPairWeight_three_three (a : ℝ) : degPairWeight a 3 3 = somborWeight33 a := by
  dsimp [degPairWeight, somborWeight33]
  have h2 : ((3 : ℝ) - a) ^ 2 + ((3 : ℝ) - a) ^ 2 = 2 * (3 - a) ^ 2 := by ring
  rw [h2, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]

private noncomputable def boolPairWeight (a : ℝ) (b1 b2 : Bool) : ℝ :=
  match b1, b2 with
  | false, false => somborWeight22 a
  | false, true  => somborWeight23 a
  | true,  false => somborWeight23 a
  | true,  true  => somborWeight33 a

private lemma degPairWeight_if_eq_boolPairWeight (a : ℝ) (b1 b2 : Bool) :
    degPairWeight a (if b1 then 3 else 2) (if b2 then 3 else 2) = boolPairWeight a b1 b2 := by
  cases b1 <;> cases b2 <;> simp [boolPairWeight, degPairWeight_two_two, degPairWeight_two_three,
    degPairWeight_three_two, degPairWeight_three_three]

private lemma sum_boolPairWeight_endpoint {m : ℕ} (a : ℝ) :
    (∑ x : Fin (m + 4),
      (boolPairWeight a (decide (x = 0)) (decide (x - 1 = 0)) +
       boolPairWeight a (decide (x = 0)) (decide (x + 1 = 0)))) =
    ((2 * (m + 4) - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a := by
  have hshift : (∑ x : Fin (m + 4), boolPairWeight a (decide (x = 0)) (decide (x - 1 = 0))) =
      ∑ x : Fin (m + 4), boolPairWeight a (decide (x + 1 = 0)) (decide (x = 0)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin (m + 4))) _ _ fun x ↦ ?_
    change boolPairWeight a (decide (x = 0)) (decide (x - 1 = 0)) =
      boolPairWeight a (decide ((x - 1) + 1 = 0)) (decide (x - 1 = 0))
    rw [sub_add_cancel]
  rw [Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
  have hterm : ∀ x : Fin (m + 4),
      boolPairWeight a (decide (x + 1 = 0)) (decide (x = 0)) +
        boolPairWeight a (decide (x = 0)) (decide (x + 1 = 0)) =
      2 * somborWeight22 a +
        (if x = 0 then 2 * somborWeight23 a - 2 * somborWeight22 a else 0) +
        (if x = (-1 : Fin (m + 4)) then 2 * somborWeight23 a - 2 * somborWeight22 a else 0) := by
    intro x
    have h0ne : (0 : Fin (m + 4)) ≠ -1 := by simp [Fin.ext_iff, Fin.neg_def]
    have hplus : x + 1 = 0 ↔ x = -1 := add_eq_zero_iff_eq_neg
    by_cases hx0 : x = 0
    · subst hx0
      simp [boolPairWeight, h0ne]; ring
    · by_cases hx1 : x = -1
      · subst hx1
        have h1 : (-1 : Fin (m + 4)) + 1 = 0 := neg_add_cancel 1
        simp [boolPairWeight, hx0, h1]; ring
      · have h1 : ¬ (x + 1 = 0) := by rw [hplus]; exact hx1
        simp [boolPairWeight, hx0, hx1, h1]; ring
  have hcast : ((2 * (m + 4) - 4 : ℕ) : ℝ) = 2 * ((m + 4 : ℕ) : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  ring

private lemma sum_boolPairWeight_adj_pair {m : ℕ} (a : ℝ) :
    (∑ x : Fin (m + 4),
      (boolPairWeight a (decide (x = 0 ∨ x = 1)) (decide (x - 1 = 0 ∨ x - 1 = 1)) +
       boolPairWeight a (decide (x = 0 ∨ x = 1)) (decide (x + 1 = 0 ∨ x + 1 = 1)))) =
    2 * ((((m + 4) - 3 : ℕ) : ℝ) * somborWeight22 a +
      2 * somborWeight23 a + somborWeight33 a) := by
  have hshift : (∑ x : Fin (m + 4),
      boolPairWeight a (decide (x = 0 ∨ x = 1)) (decide (x - 1 = 0 ∨ x - 1 = 1))) =
      ∑ x : Fin (m + 4),
        boolPairWeight a (decide (x + 1 = 0 ∨ x + 1 = 1)) (decide (x = 0 ∨ x = 1)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin (m + 4))) _ _ fun x ↦ ?_
    change boolPairWeight a (decide (x = 0 ∨ x = 1)) (decide (x - 1 = 0 ∨ x - 1 = 1)) =
      boolPairWeight a (decide ((x - 1) + 1 = 0 ∨ (x - 1) + 1 = 1))
        (decide (x - 1 = 0 ∨ x - 1 = 1))
    rw [sub_add_cancel]
  rw [Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
  have h01 : (0 : Fin (m + 4)) ≠ 1 := by simp
  have h0m1 : (0 : Fin (m + 4)) ≠ -1 := by simp [Fin.ext_iff, Fin.neg_def]
  have h1m1 : (1 : Fin (m + 4)) ≠ -1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.neg_def] at hv
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hterm : ∀ x : Fin (m + 4),
      boolPairWeight a (decide (x + 1 = 0 ∨ x + 1 = 1)) (decide (x = 0 ∨ x = 1)) +
        boolPairWeight a (decide (x = 0 ∨ x = 1)) (decide (x + 1 = 0 ∨ x + 1 = 1)) =
      2 * somborWeight22 a +
        (if x = 0 then 2 * somborWeight33 a - 2 * somborWeight22 a else 0) +
        (if x = 1 then 2 * somborWeight23 a - 2 * somborWeight22 a else 0) +
        (if x = (-1 : Fin (m + 4)) then 2 * somborWeight23 a - 2 * somborWeight22 a else 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hp1 : (0 : Fin (m + 4)) + 1 = 1 := zero_add 1
      simp [boolPairWeight, h01, h0m1, hp1]; ring
    · by_cases hx1 : x = 1
      · subst hx1
        have hp0 : ¬ ((1 : Fin (m + 4)) + 1 = 0) := by
          rw [add_eq_zero_iff_eq_neg]; exact h1m1
        have hp1 : ¬ ((1 : Fin (m + 4)) + 1 = 1) := by simp
        simp [boolPairWeight, h1m1, hp0, hp1]; ring
      · by_cases hxm1 : x = -1
        · subst hxm1
          have hp0 : (-1 : Fin (m + 4)) + 1 = 0 := neg_add_cancel 1
          simp [boolPairWeight, hx0, hx1, hp0]; ring
        · have hp0 : ¬ (x + 1 = 0) := by rw [add_eq_zero_iff_eq_neg]; exact hxm1
          have hp1 : ¬ (x + 1 = 1) := by simpa using hx0
          simp [boolPairWeight, hx0, hx1, hxm1, hp0, hp1]; ring
  have hcast : (((m + 4) - 3 : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  ring

private lemma sum_boolPairWeight_nonadj_pair {m : ℕ} (a : ℝ) (b : Fin (m + 4))
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    (∑ x : Fin (m + 4),
      (boolPairWeight a (decide (x = 0 ∨ x = b)) (decide (x - 1 = 0 ∨ x - 1 = b)) +
       boolPairWeight a (decide (x = 0 ∨ x = b)) (decide (x + 1 = 0 ∨ x + 1 = b)))) =
    2 * ((((m + 4) - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a) := by
  have hshift : (∑ x : Fin (m + 4),
      boolPairWeight a (decide (x = 0 ∨ x = b)) (decide (x - 1 = 0 ∨ x - 1 = b))) =
      ∑ x : Fin (m + 4),
        boolPairWeight a (decide (x + 1 = 0 ∨ x + 1 = b)) (decide (x = 0 ∨ x = b)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin (m + 4))) _ _ fun x ↦ ?_
    change boolPairWeight a (decide (x = 0 ∨ x = b)) (decide (x - 1 = 0 ∨ x - 1 = b)) =
      boolPairWeight a (decide ((x - 1) + 1 = 0 ∨ (x - 1) + 1 = b))
        (decide (x - 1 = 0 ∨ x - 1 = b))
    rw [sub_add_cancel]
  rw [Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
  have h0m1 : (0 : Fin (m + 4)) ≠ -1 := by simp [Fin.ext_iff, Fin.neg_def]
  have hbm1_ne_b : b - 1 ≠ b := by simp [show (1 : Fin (m + 4)) ≠ 0 by simp]
  have hbm1_ne_0 : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hbm1_ne_m1 : b - 1 ≠ -1 := by
    intro h; apply hb0; exact sub_left_injective (b := (1 : Fin (m + 4))) (by simpa using h)
  have hterm : ∀ x : Fin (m + 4),
      boolPairWeight a (decide (x + 1 = 0 ∨ x + 1 = b)) (decide (x = 0 ∨ x = b)) +
        boolPairWeight a (decide (x = 0 ∨ x = b)) (decide (x + 1 = 0 ∨ x + 1 = b)) =
      2 * somborWeight22 a +
        (if x = 0 then 2 * somborWeight23 a - 2 * somborWeight22 a else 0) +
        (if x = b then 2 * somborWeight23 a - 2 * somborWeight22 a else 0) +
        (if x = (-1 : Fin (m + 4)) then 2 * somborWeight23 a - 2 * somborWeight22 a else 0) +
        (if x = b - 1 then 2 * somborWeight23 a - 2 * somborWeight22 a else 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      simp [boolPairWeight, hb0.symm, h0m1, hbm1_ne_0.symm, decide_eq_false hb1.symm]; ring
    · by_cases hxb : x = b
      · rw [hxb]
        have hp0 : ¬ (b + 1 = 0) := by rw [add_eq_zero_iff_eq_neg]; exact hbm1
        have hpb : ¬ (b + 1 = b) := by simp [show (1 : Fin (m + 4)) ≠ 0 by simp]
        simp [boolPairWeight, hb0, hbm1, hbm1_ne_b.symm, hp0, hpb]; ring
      · by_cases hxm1 : x = -1
        · subst hxm1
          have hp0 : (-1 : Fin (m + 4)) + 1 = 0 := neg_add_cancel 1
          simp [boolPairWeight, hx0, hxb, hbm1_ne_m1.symm, hp0]; ring
        · by_cases hxbm1 : x = b - 1
          · subst hxbm1
            have hpb : (b - 1) + 1 = b := sub_add_cancel b 1
            simp [boolPairWeight, hx0, hxb, hxm1, hpb]; ring
          · have hp0 : ¬ (x + 1 = 0) := by rw [add_eq_zero_iff_eq_neg]; exact hxm1
            have hpb : ¬ (x + 1 = b) := by
              intro h; apply hxbm1; exact eq_sub_of_add_eq h
            simp [boolPairWeight, hx0, hxb, hxm1, hxbm1, hp0, hpb]; ring
  have hcast : (((m + 4) - 4 : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  ring

private lemma degPairWeight_eq (a : ℝ) (du dv : ℕ) :
    degPairWeight a du dv = Real.sqrt (((du : ℝ) - a) ^ 2 + ((dv : ℝ) - a) ^ 2) := rfl

private lemma degPairWeight_ite_eq_boolPairWeight (a : ℝ) (P Q : Prop)
    [Decidable P] [Decidable Q] :
    degPairWeight a (if P then 3 else 2) (if Q then 3 else 2) =
      boolPairWeight a (decide P) (decide Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp [hP, hQ, boolPairWeight, degPairWeight_two_two, degPairWeight_two_three,
      degPairWeight_three_two, degPairWeight_three_three]

private lemma degPairWeight_two_ite_eq_boolPairWeight (a : ℝ) (Q : Prop) [Decidable Q] :
    degPairWeight a 2 (if Q then 3 else 2) = boolPairWeight a false (decide Q) := by
  by_cases hQ : Q <;>
    simp [hQ, boolPairWeight, degPairWeight_two_two, degPairWeight_two_three]

private lemma degPairWeight_three_ite_eq_boolPairWeight (a : ℝ) (Q : Prop) [Decidable Q] :
    degPairWeight a 3 (if Q then 3 else 2) = boolPairWeight a (decide True) (decide Q) := by
  by_cases hQ : Q <;>
    simp [hQ, boolPairWeight, degPairWeight_three_two, degPairWeight_three_three]

private lemma polygon_arc_sum_zero (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin (l / 2)) (a : ℝ) :
    (∑ x : Fin l, ∑ q ∈ (polygonalChainGraph l n hl ω).neighborFinset (⟨0, by omega⟩, x),
      degPairWeight a ((polygonalChainGraph l n hl ω).degree (⟨0, by omega⟩, x))
        ((polygonalChainGraph l n hl ω).degree q)) =
    ((2 * l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a + somborWeight33 a := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 4 := ⟨l - 4, by omega⟩
  have hdeg0 : ∀ x : Fin (l' + 4),
      (polygonalChainGraph (l' + 4) n hl ω).degree (⟨0, by omega⟩, x) =
        if x = 0 then 3 else 2 := by
    intro x
    rw [degree_polygonalChainGraph (l' + 4) n hl ω]
    by_cases hx0 : x = 0
    · subst hx0
      have h1 : (0 < 0 ∧ (0 : Fin (l' + 4)) = ⟨0, by omega⟩) ∨
          (0 + 1 < n ∧ (0 : Fin (l' + 4)) = bridgeTarget (l' + 4) n hl ω 0) :=
        Or.inr ⟨by omega, rfl⟩
      simp only [h1, ↓reduceIte]
    · have h1 : ¬ ((0 < 0 ∧ x = ⟨0, by omega⟩) ∨
          (0 + 1 < n ∧ x = bridgeTarget (l' + 4) n hl ω 0)) := by
        simp [hx0, bridgeTarget_zero]
      simp only [h1, hx0, ↓reduceIte]
  have hdeg_out : (polygonalChainGraph (l' + 4) n hl ω).degree
      (⟨0 + 1, by omega⟩, ⟨0, by omega⟩) = 3 := by
    rw [degree_polygonalChainGraph (l' + 4) n hl ω]
    simp [show 0 < 0 + 1 by omega]
  have hcyc : ∀ x : Fin (l' + 4), x - 1 ≠ x + 1 := fun x ↦ fin_sub_one_ne_add_one x
  have hterm : ∀ x : Fin (l' + 4),
      (∑ q ∈ (polygonalChainGraph (l' + 4) n hl ω).neighborFinset (⟨0, by omega⟩, x),
        degPairWeight a ((polygonalChainGraph (l' + 4) n hl ω).degree (⟨0, by omega⟩, x))
          ((polygonalChainGraph (l' + 4) n hl ω).degree q)) =
      (boolPairWeight a (decide (x = 0)) (decide (x - 1 = 0)) +
       boolPairWeight a (decide (x = 0)) (decide (x + 1 = 0))) +
      (if x = 0 then somborWeight33 a else 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hnb := neighborFinset_polygonalChainGraph_out (l' + 4) n hl ω
        (⟨0, by omega⟩, 0) ⟨by dsimp; omega, bridgeTarget_zero (l' + 4) n hl ω⟩
      rw [hnb, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [hdeg0, hdeg_out, ↓reduceIte, degPairWeight_three_ite_eq_boolPairWeight,
          degPairWeight_three_three]
        ac_rfl
      · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        intro h; have := h.1; dsimp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hcyc 0 (Fin.ext h)
        · dsimp at h; omega
    · have hnb := neighborFinset_polygonalChainGraph_deg2 (l' + 4) n hl ω
        (⟨0, by omega⟩, x) (by simp) (by simp [hx0, bridgeTarget_zero])
      rw [hnb, Finset.sum_pair (fun h ↦ hcyc x (congrArg Prod.snd h))]
      simp only [hdeg0, hx0, ↓reduceIte, decide_false,
        degPairWeight_two_ite_eq_boolPairWeight, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  rw [← Finset.sum_add_distrib, sum_boolPairWeight_endpoint]

private lemma polygon_arc_sum_last (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin (l / 2)) (a : ℝ) :
    (∑ x : Fin l, ∑ q ∈ (polygonalChainGraph l n hl ω).neighborFinset (⟨n - 1, by omega⟩, x),
      degPairWeight a ((polygonalChainGraph l n hl ω).degree (⟨n - 1, by omega⟩, x))
        ((polygonalChainGraph l n hl ω).degree q)) =
    ((2 * l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a + somborWeight33 a := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 4 := ⟨l - 4, by omega⟩
  have hdegl : ∀ x : Fin (l' + 4),
      (polygonalChainGraph (l' + 4) n hl ω).degree (⟨n - 1, by omega⟩, x) =
        if x = 0 then 3 else 2 := by
    intro x
    rw [degree_polygonalChainGraph (l' + 4) n hl ω]
    by_cases hx0 : x = 0
    · subst hx0
      have h1 : (0 < n - 1 ∧ (0 : Fin (l' + 4)) = ⟨0, by omega⟩) ∨
          (n - 1 + 1 < n ∧ (0 : Fin (l' + 4)) = bridgeTarget (l' + 4) n hl ω (n - 1)) :=
        Or.inl ⟨by omega, rfl⟩
      simp only [h1, ↓reduceIte]
    · have h1 : ¬ ((0 < n - 1 ∧ x = ⟨0, by omega⟩) ∨
          (n - 1 + 1 < n ∧ x = bridgeTarget (l' + 4) n hl ω (n - 1))) := by
        simp [hx0]; omega
      simp only [h1, hx0, ↓reduceIte]
  have hdeg_in : (polygonalChainGraph (l' + 4) n hl ω).degree
      (⟨n - 1 - 1, by omega⟩, bridgeTarget (l' + 4) n hl ω (n - 1 - 1)) = 3 := by
    rw [degree_polygonalChainGraph (l' + 4) n hl ω]
    simp [show n - 1 - 1 + 1 < n by omega]
  have hcyc : ∀ x : Fin (l' + 4), x - 1 ≠ x + 1 := fun x ↦ fin_sub_one_ne_add_one x
  have hterm : ∀ x : Fin (l' + 4),
      (∑ q ∈ (polygonalChainGraph (l' + 4) n hl ω).neighborFinset (⟨n - 1, by omega⟩, x),
        degPairWeight a ((polygonalChainGraph (l' + 4) n hl ω).degree (⟨n - 1, by omega⟩, x))
          ((polygonalChainGraph (l' + 4) n hl ω).degree q)) =
      (boolPairWeight a (decide (x = 0)) (decide (x - 1 = 0)) +
       boolPairWeight a (decide (x = 0)) (decide (x + 1 = 0))) +
      (if x = 0 then somborWeight33 a else 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hnb := neighborFinset_polygonalChainGraph_in (l' + 4) n hl ω
        (⟨n - 1, by omega⟩, 0) ⟨by dsimp; omega, rfl⟩
      rw [hnb, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [hdegl, hdeg_in, ↓reduceIte, degPairWeight_three_ite_eq_boolPairWeight,
          degPairWeight_three_three]
        ac_rfl
      · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        intro h; have := h.1; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hcyc 0 (Fin.ext h)
        · omega
    · have hnb := neighborFinset_polygonalChainGraph_deg2 (l' + 4) n hl ω
        (⟨n - 1, by omega⟩, x) (by simp [hx0]) (by simp; omega)
      rw [hnb, Finset.sum_pair (fun h ↦ hcyc x (congrArg Prod.snd h))]
      simp only [hdegl, hx0, ↓reduceIte, decide_false,
        degPairWeight_two_ite_eq_boolPairWeight, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  rw [← Finset.sum_add_distrib, sum_boolPairWeight_endpoint]

private lemma polygon_arc_sum_mid (l n : ℕ) (hl : 4 ≤ l)
    (ω : Fin (n - 2) → Fin (l / 2)) (a : ℝ) (m : Fin (n - 2)) :
    (∑ x : Fin l, ∑ q ∈ (polygonalChainGraph l n hl ω).neighborFinset (⟨m.1 + 1, by omega⟩, x),
      degPairWeight a ((polygonalChainGraph l n hl ω).degree (⟨m.1 + 1, by omega⟩, x))
        ((polygonalChainGraph l n hl ω).degree q)) =
    2 * attachIncrement l a (ω m) := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 4 := ⟨l - 4, by omega⟩
  let b : Fin (l' + 4) := bridgeTarget (l' + 4) n hl ω (m.1 + 1)
  have hb_eq : b = ⟨(ω m).1 + 1, by omega⟩ := by
    dsimp [b]; rw [bridgeTarget_succ]; simp only [m.2, ↓reduceDIte]
  have hb0 : b ≠ 0 := by rw [hb_eq]; simp [Fin.ext_iff]
  have hdegm : ∀ x : Fin (l' + 4),
      (polygonalChainGraph (l' + 4) n hl ω).degree (⟨m.1 + 1, by omega⟩, x) =
        if x = 0 ∨ x = b then 3 else 2 := by
    intro x
    rw [degree_polygonalChainGraph (l' + 4) n hl ω]
    by_cases hxb : x = 0 ∨ x = b
    · rcases hxb with rfl | rfl
      · have h1 : (0 < m.1 + 1 ∧ (0 : Fin (l' + 4)) = ⟨0, by omega⟩) ∨
            (m.1 + 1 + 1 < n ∧ (0 : Fin (l' + 4)) = bridgeTarget (l' + 4) n hl ω (m.1 + 1)) :=
          Or.inl ⟨by omega, rfl⟩
        simp only [h1, true_or, ↓reduceIte]
      · have h2 : m.1 + 1 + 1 < n := by omega
        have h1 : (0 < m.1 + 1 ∧ b = ⟨0, by omega⟩) ∨
            (m.1 + 1 + 1 < n ∧ b = bridgeTarget (l' + 4) n hl ω (m.1 + 1)) :=
          Or.inr ⟨h2, rfl⟩
        simp only [h1, or_true, ↓reduceIte]
    · have hx0 : x ≠ 0 := fun h ↦ hxb (Or.inl h)
      have hxb' : x ≠ bridgeTarget (l' + 4) n hl ω (m.1 + 1) := fun h ↦ hxb (Or.inr h)
      have h1 : ¬ ((0 < m.1 + 1 ∧ x = ⟨0, by omega⟩) ∨
          (m.1 + 1 + 1 < n ∧ x = bridgeTarget (l' + 4) n hl ω (m.1 + 1))) := by simp [hx0, hxb']
      simp only [h1, hxb, ↓reduceIte]
  have hdeg_in : (polygonalChainGraph (l' + 4) n hl ω).degree
      (⟨m.1 + 1 - 1, by omega⟩, bridgeTarget (l' + 4) n hl ω (m.1 + 1 - 1)) = 3 := by
    rw [degree_polygonalChainGraph (l' + 4) n hl ω]
    simp [show m.1 + 1 < n by omega]
  have hdeg_out : (polygonalChainGraph (l' + 4) n hl ω).degree
      (⟨m.1 + 1 + 1, by omega⟩, ⟨0, by omega⟩) = 3 := by
    rw [degree_polygonalChainGraph (l' + 4) n hl ω]
    simp [show 0 < m.1 + 1 + 1 by omega]
  have hcyc : ∀ x : Fin (l' + 4), x - 1 ≠ x + 1 := fun x ↦ fin_sub_one_ne_add_one x
  have hterm : ∀ x : Fin (l' + 4),
      (∑ q ∈ (polygonalChainGraph (l' + 4) n hl ω).neighborFinset (⟨m.1 + 1, by omega⟩, x),
        degPairWeight a ((polygonalChainGraph (l' + 4) n hl ω).degree (⟨m.1 + 1, by omega⟩, x))
          ((polygonalChainGraph (l' + 4) n hl ω).degree q)) =
      (boolPairWeight a (decide (x = 0 ∨ x = b)) (decide (x - 1 = 0 ∨ x - 1 = b)) +
       boolPairWeight a (decide (x = 0 ∨ x = b)) (decide (x + 1 = 0 ∨ x + 1 = b))) +
      (if x = 0 then somborWeight33 a else 0) +
      (if x = b then somborWeight33 a else 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hnb := neighborFinset_polygonalChainGraph_in (l' + 4) n hl ω
        (⟨m.1 + 1, by omega⟩, 0) ⟨by dsimp; omega, rfl⟩
      rw [hnb, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [hdegm, hdeg_in, hb0.symm, true_or, ↓reduceIte,
          degPairWeight_three_ite_eq_boolPairWeight, degPairWeight_three_three]
        ac_rfl
      · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        intro h; have := h.1; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hcyc 0 (Fin.ext h)
        · omega
    · by_cases hxb : x = b
      · rw [hxb]
        have hnb := neighborFinset_polygonalChainGraph_out (l' + 4) n hl ω
          (⟨m.1 + 1, by omega⟩, b) ⟨by dsimp; omega, rfl⟩
        rw [hnb, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · simp only [hdegm, hdeg_out, hb0, or_true, ↓reduceIte,
            degPairWeight_three_ite_eq_boolPairWeight, degPairWeight_three_three]
          ac_rfl
        · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
          intro h; have := h.1; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hcyc b (Fin.ext h)
          · omega
      · have hxb' : x ≠ bridgeTarget (l' + 4) n hl ω (m.1 + 1) := hxb
        have hnb := neighborFinset_polygonalChainGraph_deg2 (l' + 4) n hl ω
          (⟨m.1 + 1, by omega⟩, x) (by simp [hx0]) (by simp [hxb'])
        rw [hnb, Finset.sum_pair (fun h ↦ hcyc x (congrArg Prod.snd h))]
        simp only [hdegm, hx0, hxb, or_self, ↓reduceIte, decide_false,
          degPairWeight_two_ite_eq_boolPairWeight, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  rw [← Finset.sum_add_distrib]
  by_cases hω0 : (ω m).1 = 0
  · have hb1 : b = 1 := Fin.ext (by
      rw [hb_eq]; dsimp; rw [hω0]; simp [Nat.mod_eq_of_lt (by omega : 1 < l' + 4)])
    simp_rw [hb1]
    rw [sum_boolPairWeight_adj_pair]
    simp [attachIncrement, hω0]
    ring
  · have hb1 : b ≠ 1 := by
      rw [hb_eq]; intro h; apply hω0
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < l' + 4)] at hv
      omega
    have hbm1 : b ≠ -1 := by
      rw [hb_eq]; intro h; apply hω0
      have hv := congrArg Fin.val h
      simp [Fin.neg_def] at hv
      have hlt : (ω m).1 < (l' + 4) / 2 := (ω m).2
      omega
    rw [sum_boolPairWeight_nonadj_pair a b hb0 hb1 hbm1]
    simp [attachIncrement, hω0]
    ring

private lemma fin_sum_add_two : ∀ {k : ℕ} (f : Fin (k + 2) → ℝ),
    (∑ j : Fin (k + 2), f j) = f ⟨0, by omega⟩ + (∑ m : Fin k, f ⟨m.1 + 1, by omega⟩) +
      f ⟨k + 1, by omega⟩
  | 0, f => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
  | k + 1, f => by
    rw [Fin.sum_univ_succ, fin_sum_add_two (fun j : Fin (k + 2) ↦ f j.succ), Fin.sum_univ_succ]
    have hsum_eq : (∑ x : Fin k, f (Fin.succ ⟨x.1 + 1, by omega⟩)) =
        ∑ x : Fin k, f ⟨x.succ.1 + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
    have hlast_eq : f (Fin.succ ⟨k + 1, by omega⟩) = f ⟨k + 1 + 1, by omega⟩ := by
      congr 1
    rw [hsum_eq, hlast_eq]
    have h0 : (0 : Fin (k + 1 + 2)) = ⟨0, by omega⟩ := rfl
    have h1 : f (⟨0, by omega⟩ : Fin (k + 2)).succ = f ⟨(0 : Fin (k + 1)).1 + 1, by omega⟩ := rfl
    rw [h0, h1]
    ring

/-! ### 5. Main Deterministic Sombor Formulas (`Theorem 2.4` and `Theorem 3.1`) -/

/-- Exact general Sombor index of the unique two-polygon chain `PC_2` (`l ≥ 4`):
`SO_a(PC_2) = (2l - 4) √2 |2 - a| + 4 v_1 + √2 |3 - a|`. -/
theorem shiftedSomborIndex_polygonalChainGraph_two (l : ℕ) (hl : 4 ≤ l)
    (ω : Fin 0 → Fin (l / 2)) (a : ℝ) :
    (polygonalChainGraph l 2 hl ω).shiftedSomborIndex a =
      ((2 * l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a + somborWeight33 a := by
  rw [shiftedSomborIndex_eq_sum_neighborFinset, Fintype.sum_prod_type]
  simp_rw [← degPairWeight_eq]
  rw [fin_sum_add_two]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [polygon_arc_sum_zero l 2 hl le_rfl ω a, polygon_arc_sum_last l 2 hl le_rfl ω a]
  ring

/-- Multinomial linear representation (`Theorem 3.1`): for any `l ≥ 4`, `n ≥ 2`, and attachment
sequence `ω : Fin (n - 2) → Fin (l / 2)`,
`SO_a(PC_n(ω)) = ∑ i : Fin (l / 2), attachIncrement l a i * (typeCount ω i : ℝ) + SO_a(PC_2)`. -/
theorem shiftedSomborIndex_polygonalChainGraph_eq_sum (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin (l / 2)) (a : ℝ) :
    (polygonalChainGraph l n hl ω).shiftedSomborIndex a =
      (∑ i : Fin (l / 2), attachIncrement l a i * (typeCount ω i : ℝ)) +
        (((2 * l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a + somborWeight33 a) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [shiftedSomborIndex_eq_sum_neighborFinset, Fintype.sum_prod_type]
  simp_rw [← degPairWeight_eq]
  rw [fin_sum_add_two]
  have hzero := polygon_arc_sum_zero l (k + 2) hl (by omega) ω a
  have hlast : (∑ x : Fin l, ∑ q ∈ (polygonalChainGraph l (k + 2) hl ω).neighborFinset
      (⟨k + 1, by omega⟩, x),
    degPairWeight a ((polygonalChainGraph l (k + 2) hl ω).degree (⟨k + 1, by omega⟩, x))
      ((polygonalChainGraph l (k + 2) hl ω).degree q)) =
      ((2 * l - 4 : ℕ) : ℝ) * somborWeight22 a + 4 * somborWeight23 a + somborWeight33 a :=
    polygon_arc_sum_last l (k + 2) hl (by omega) ω a
  have hmid : ∀ m : Fin k,
      (∑ x : Fin l, ∑ q ∈ (polygonalChainGraph l (k + 2) hl ω).neighborFinset
          (⟨m.1 + 1, by omega⟩, x),
        degPairWeight a ((polygonalChainGraph l (k + 2) hl ω).degree (⟨m.1 + 1, by omega⟩, x))
          ((polygonalChainGraph l (k + 2) hl ω).degree q)) =
      2 * attachIncrement l a (ω ⟨m.1, by omega⟩) :=
    fun m ↦ polygon_arc_sum_mid l (k + 2) hl ω a ⟨m.1, by omega⟩
  rw [Finset.sum_congr rfl fun m _ ↦ hmid m, hzero, hlast, ← Finset.mul_sum]
  have hfiber : (∑ m : Fin k, attachIncrement l a (ω ⟨m.1, by omega⟩)) =
      ∑ i : Fin (l / 2), attachIncrement l a i * (typeCount ω i : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun m : Fin k ↦ ω ⟨m.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2],
      Finset.sum_const, nsmul_eq_mul, mul_comm, typeCount]
    congr 2
  rw [hfiber]
  ring

/-- Two-parameter reduction (`Theorem 2.4` and repaired `Corollaries 3.2–3.3`): for every `l ≥ 4`,
`n ≥ 2`, and attachment sequence `ω : Fin (n - 2) → Fin (l / 2)`,
`SO_a(PC_n(ω)) = slopeCoeffA a * X_1(ω) + linearCoeffB l a * n + constCoeffC a`,
where `X_1(ω) = typeCount ω ⟨0, _⟩` counts type-1 (adjacent) attachments. -/
theorem shiftedSomborIndex_polygonalChainGraph (l n : ℕ) (hl : 4 ≤ l) (hn : 2 ≤ n)
    (ω : Fin (n - 2) → Fin (l / 2)) (a : ℝ) :
    (polygonalChainGraph l n hl ω).shiftedSomborIndex a =
      slopeCoeffA a * (typeCount ω ⟨0, by omega⟩ : ℝ) +
        linearCoeffB l a * (n : ℝ) + constCoeffC a := by
  rw [shiftedSomborIndex_polygonalChainGraph_eq_sum l n hl hn ω a]
  let i₀ : Fin (l / 2) := ⟨0, by omega⟩
  have hsum_split : (∑ i : Fin (l / 2), attachIncrement l a i * (typeCount ω i : ℝ)) =
      attachIncrement l a i₀ * (typeCount ω i₀ : ℝ) +
        ∑ i ∈ Finset.univ.erase i₀, attachIncrement l a i * (typeCount ω i : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have herase_val : ∀ i ∈ Finset.univ.erase i₀, attachIncrement l a i = linearCoeffB l a := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hval : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    simp [attachIncrement, linearCoeffB, hval]
  have hcount_sum : (typeCount ω i₀ : ℝ) +
      (∑ i ∈ Finset.univ.erase i₀, (typeCount ω i : ℝ)) = ((n - 2 : ℕ) : ℝ) := by
    norm_cast
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ typeCount ω i) (Finset.mem_univ i₀)]
    simp only [typeCount, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hsum_split, Finset.sum_congr rfl fun i hi ↦ by rw [herase_val i hi], ← Finset.mul_sum]
  have herase_sum : (∑ i ∈ Finset.univ.erase i₀, (typeCount ω i : ℝ)) =
      ((n - 2 : ℕ) : ℝ) - (typeCount ω i₀ : ℝ) := by linarith
  rw [herase_sum]
  have hi₀_val : attachIncrement l a i₀ = slopeCoeffA a + linearCoeffB l a := by
    simp only [attachIncrement, slopeCoeffA, linearCoeffB, i₀, ↓reduceIte]
    have hl3 : ((l - 3 : ℕ) : ℝ) = ((l - 4 : ℕ) : ℝ) + 1 := by
      have : l - 3 = (l - 4) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hl3]
    ring
  have h2l : ((2 * l - 4 : ℕ) : ℝ) = 2 * ((l - 4 : ℕ) : ℝ) + 4 := by
    have : 2 * l - 4 = 2 * (l - 4) + 4 := by omega
    rw [this]; push_cast; ring
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hi₀_val, h2l, hn2]
  dsimp [slopeCoeffA, linearCoeffB, constCoeffC]
  ring

end Papers.arxiv_2210_12726
