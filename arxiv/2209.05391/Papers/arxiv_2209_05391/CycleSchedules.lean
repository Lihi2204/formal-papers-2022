module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v3,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.Graphs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cycle and Path Graph Edges and Parallel Schedules

This module formalizes the edge indexing, degree/weight characterizations, and constant-depth
parallel schedules for cycle graphs `cycleGraph k` and path graphs `pathGraph k` from Section 3.3
of `arXiv:2209.05391`.

## Main declarations

- `Papers.«arxiv-2209.05391».fin_one_mk`, `Papers.«arxiv-2209.05391».fin_add_nat_ne`, and the
  `zmod2_*` lemmas (`zmod2_eq_zero_or_one`, `zmod2_mul_eq_one_iff`, `zmod2_ne_zero_iff_eq_one`,
  `zmod2_add_three_eq_one`, `zmod2_add_three_eq_zero`): reusable `Fin` and `ZMod 2` helpers.
- `Papers.«arxiv-2209.05391».cycleEdge`, `Papers.«arxiv-2209.05391».cycleEdgeEquiv`,
  `Papers.«arxiv-2209.05391».incEdges_cycleGraph`,
  `Papers.«arxiv-2209.05391».card_edgeSet_cycleGraph`: canonical edge indexing and incidence on
  `cycleGraph k` (`k ≥ 3`).
- `Papers.«arxiv-2209.05391».pathEdge`, `Papers.«arxiv-2209.05391».pathFinEdge`,
  `Papers.«arxiv-2209.05391».card_edgeSet_pathGraph`: canonical edge indexing on `pathGraph k`.
- `Papers.«arxiv-2209.05391».cycleEvenSchedule`, `Papers.«arxiv-2209.05391».cycleOddSchedule`,
  `Papers.«arxiv-2209.05391».circuitPerm_cycleEvenSchedule`,
  `Papers.«arxiv-2209.05391».circuitPerm_cycleOddSchedule`: depth-`4` schedule for even cycles
  `cycleGraph (2 * m + 4)` and depth-`5` schedule for odd cycles `cycleGraph (2 * m + 3)`.

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 3.3 (`sec:graphs`, lines 533–554): cycle and path graph construction, 4-round even
    cycle schedule, and 5-round odd cycle schedule.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Finite modular arithmetic and `ZMod 2` helper lemmas -/

lemma fin_one_mk {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (⟨1, by omega⟩ : Fin n) = 1 :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])

lemma fin_add_nat_ne {k a b : ℕ} (hab : a < b) (hbk : b < k) (i : Fin k) :
    i + ⟨a, by omega⟩ ≠ i + ⟨b, by omega⟩ := by
  have : NeZero k := ⟨by omega⟩
  intro h
  have heq : (⟨a, by omega⟩ : Fin k) = ⟨b, by omega⟩ := add_left_cancel h
  have := congrArg Fin.val heq
  dsimp at this; omega

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_mul_eq_one_iff {a b : ZMod 2} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

lemma zmod2_ne_zero_iff_eq_one {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

lemma zmod2_add_three_eq_one {a b c : ZMod 2} (h : a + b + c = 1) :
    a = 1 ∨ b = 1 ∨ c = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> revert h <;> decide

lemma zmod2_add_three_eq_zero {a b c : ZMod 2} (h : a + b + c = 0) (ha : a = 1) :
    b = 1 ∨ c = 1 := by
  subst ha
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> revert h <;> decide

/-! ### Cycle and path edge indexing -/

section CycleAndPathEdges

/-- The canonical edge `{i, i + 1}` of `cycleGraph k` for `k ≥ 3`. -/
def cycleEdge (k : ℕ) (hk : 3 ≤ k) (i : Fin k) : (SimpleGraph.cycleGraph k).edgeSet :=
  have : NeZero k := ⟨by omega⟩
  ⟨s(i, i + ⟨1, by omega⟩), by
    rcases k with _ | _ | _ | k' <;> try omega
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]; right
    rw [fin_one_mk (by omega)]; exact add_sub_cancel_left i 1⟩

lemma cycleEdge_val (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    have : NeZero k := ⟨by omega⟩
    (cycleEdge k hk i).1 = s(i, i + 1) := by
  rcases k with _ | _ | _ | k' <;> try omega
  have h1 : (⟨1, by omega⟩ : Fin (k' + 3)) = 1 := fin_one_mk (by omega)
  simp [cycleEdge, h1]

lemma cycleEdge_injective (k : ℕ) (hk : 3 ≤ k) : Function.Injective (cycleEdge k hk) := by
  rcases k with _ | _ | _ | k' <;> try omega
  intro i j hij
  have h1 : (⟨1, by omega⟩ : Fin (k' + 3)) = 1 := fin_one_mk (by omega)
  have hsym : s(i, i + 1) = s(j, j + 1) := by
    simpa [cycleEdge, h1] using congrArg Subtype.val hij
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1', _⟩ | ⟨h1', h2'⟩
  · exact h1'
  · exfalso
    have h20 : (2 : Fin (k' + 3)) = 0 := by
      have hi1 : i + 1 = j := h2'
      have hj1 : j + 1 = i := h1'.symm
      calc (2 : Fin (k' + 3)) = 1 + 1 := rfl
        _ = (i + 1 - i) + (j + 1 - j) := by rw [add_sub_cancel_left, add_sub_cancel_left]
        _ = (j - i) + (i - j) := by rw [hi1, hj1]
        _ = 0 := by rw [sub_add_sub_cancel j i j, sub_self]
    have hv : ((2 : Fin (k' + 3)) : ℕ) = 0 := by rw [h20]; rfl
    have h2v : ((2 : Fin (k' + 3)) : ℕ) = 2 := by
      change (2 % (k' + 3)) = 2; exact Nat.mod_eq_of_lt (by omega)
    omega

lemma cycleEdge_surjective (k : ℕ) (hk : 3 ≤ k) : Function.Surjective (cycleEdge k hk) := by
  rcases k with _ | _ | _ | k' <;> try omega
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj] at he
  have h1 : (⟨1, by omega⟩ : Fin (k' + 3)) = 1 := fin_one_mk (by omega)
  rcases he with h | h
  · refine ⟨b, Subtype.ext ?_⟩
    have ha : a = b + 1 := eq_add_of_sub_eq' h
    subst ha; simp [cycleEdge, h1, Sym2.eq_swap]
  · refine ⟨a, Subtype.ext ?_⟩
    have hb : b = a + 1 := eq_add_of_sub_eq' h
    subst hb; simp [cycleEdge, h1]

/-- Canonical equivalence `Fin k ≃ (cycleGraph k).edgeSet` for `k ≥ 3`. -/
noncomputable def cycleEdgeEquiv (k : ℕ) (hk : 3 ≤ k) :
    Fin k ≃ (SimpleGraph.cycleGraph k).edgeSet :=
  Equiv.ofBijective (cycleEdge k hk) ⟨cycleEdge_injective k hk, cycleEdge_surjective k hk⟩

lemma cycleEdgeEquiv_apply (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    cycleEdgeEquiv k hk i = cycleEdge k hk i := by rfl

@[simp] lemma cycleEdgeEquiv_symm_cycleEdge (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    (cycleEdgeEquiv k hk).symm (cycleEdge k hk i) = i := by
  rw [← cycleEdgeEquiv_apply k hk i, Equiv.symm_apply_apply]

@[simp] lemma incEdges_cycleGraph (k : ℕ) (hk : 3 ≤ k) (v : Fin k) :
    have : NeZero k := ⟨by omega⟩
    incEdges (SimpleGraph.cycleGraph k) v = {cycleEdge k hk (v - 1), cycleEdge k hk v} := by
  rcases k with _ | _ | _ | k' <;> try omega
  have h1 : (⟨1, by omega⟩ : Fin (k' + 3)) = 1 := fin_one_mk (by omega)
  ext e
  simp only [mem_incEdges_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hv
    obtain ⟨i, rfl⟩ := cycleEdge_surjective (k' + 3) hk e
    simp only [cycleEdge, h1, Sym2.mem_iff] at hv
    rcases hv with h | h
    · exact Or.inr (congrArg (cycleEdge (k' + 3) hk) h.symm)
    · left; congr 1; rw [h, add_sub_cancel_right]
  · rintro (rfl | rfl)
    · simp [cycleEdge, h1, Sym2.mem_iff]
    · simp [cycleEdge, h1, Sym2.mem_iff]

lemma cycleEdge_ne_sub_one (k : ℕ) (hk : 3 ≤ k) (v : Fin k) :
    have : NeZero k := ⟨by omega⟩
    cycleEdge k hk (v - 1) ≠ cycleEdge k hk v := by
  dsimp only
  have : NeZero k := ⟨by omega⟩
  intro h
  have heq : v - 1 = v := cycleEdge_injective k hk h
  have h' : v - 1 + ⟨0, by omega⟩ = v - 1 + ⟨1, by omega⟩ := by
    calc v - 1 + ⟨0, by omega⟩ = v - 1 := by simp
      _ = v := heq
      _ = v - 1 + 1 := (sub_add_cancel v 1).symm
      _ = v - 1 + ⟨1, by omega⟩ := by rw [fin_one_mk (by omega)]
  exact fin_add_nat_ne (by omega) (by omega) (v - 1) h'

/-- Number of edges of `cycleGraph k` for `k ≥ 3` is `k`. -/
theorem card_edgeSet_cycleGraph (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card (SimpleGraph.cycleGraph k).edgeSet = k := by
  simpa using Fintype.card_congr (cycleEdgeEquiv k hk).symm

/-- Canonical edge `{i, i + 1}` of `pathGraph k` for `i + 1 < k`. -/
def pathEdge {k : ℕ} (i : ℕ) (hi : i + 1 < k) : (SimpleGraph.pathGraph k).edgeSet :=
  ⟨s(⟨i, by omega⟩, ⟨i + 1, hi⟩), by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; left; rfl⟩

lemma pathEdge_val {k : ℕ} (i : ℕ) (hi : i + 1 < k) :
    (pathEdge i hi).1 = s(⟨i, by omega⟩, ⟨i + 1, hi⟩) := by rfl

/-- Canonical edge `{i, i + 1}` of `pathGraph (n + 1)` indexed by `Fin n`. -/
def pathFinEdge {n : ℕ} (i : Fin n) : (SimpleGraph.pathGraph (n + 1)).edgeSet :=
  pathEdge i.1 (by omega)

lemma pathFinEdge_val {n : ℕ} (i : Fin n) :
    (pathFinEdge i).1 = s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) := by rfl

lemma pathFinEdge_bijective (n : ℕ) : Function.Bijective (@pathFinEdge n) := by
  constructor
  · intro i j hij
    have hsym := congrArg Subtype.val hij
    simp only [pathFinEdge, pathEdge, Sym2.eq_iff, Fin.ext_iff] at hsym
    rcases hsym with ⟨h, _⟩ | ⟨h1, h2⟩ <;> exact Fin.ext (by omega)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
    rcases he with h | h
    · refine ⟨⟨a.1, by omega⟩, Subtype.ext ?_⟩
      simp [pathFinEdge, pathEdge, h]
    · refine ⟨⟨b.1, by omega⟩, Subtype.ext ?_⟩
      simp [pathFinEdge, pathEdge, Sym2.eq_swap, h]

/-- Number of edges of `pathGraph k` is `k - 1`. -/
theorem card_edgeSet_pathGraph (k : ℕ) :
    Fintype.card (SimpleGraph.pathGraph k).edgeSet = k - 1 := by
  cases k with
  | zero =>
    rw [Nat.zero_sub, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨e, _⟩ ↦ by induction e using Sym2.ind with | _ a _ => exact a.elim0⟩
  | succ n =>
    rw [Nat.succ_sub_one]
    have h :=
      Fintype.card_congr (Equiv.ofBijective (@pathFinEdge n) (pathFinEdge_bijective n)).symm
    simpa using h

lemma hammingNorm_cycle_eq (k : ℕ) (hk : 3 ≤ k)
    (x : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2) :
    hammingNorm x =
      (Finset.univ.filter fun v : Fin k ↦ x (Sum.inl v) ≠ 0).card +
      (Finset.univ.filter fun i : Fin k ↦ x (Sum.inr (cycleEdge k hk i)) ≠ 0).card := by
  have hsplit :
      (Finset.univ.filter fun q : Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet ↦ x q ≠ 0) =
      (Finset.univ.filter fun v : Fin k ↦ x (Sum.inl v) ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter fun i : Fin k ↦ x (Sum.inr (cycleEdge k hk i)) ≠ 0).map
        ⟨fun i ↦ Sum.inr (cycleEdge k hk i),
          fun a b h ↦ cycleEdge_injective k hk (Sum.inr.inj h)⟩ := by
    ext q
    cases q with
    | inl v => simp
    | inr e =>
      obtain ⟨i, rfl⟩ := cycleEdge_surjective k hk e
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact Or.inr ⟨i, h, rfl⟩
      · rintro (⟨_, _, hv⟩ | ⟨a, ha, ha_eq⟩)
        · exact absurd hv Sum.inl_ne_inr
        · exact (cycleEdge_injective k hk (Sum.inr.inj ha_eq)) ▸ ha
  have hdisj : Disjoint
      ((Finset.univ.filter fun v : Fin k ↦ x (Sum.inl v) ≠ 0).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ.filter fun i : Fin k ↦ x (Sum.inr (cycleEdge k hk i)) ≠ 0).map
        ⟨fun i ↦ Sum.inr (cycleEdge k hk i),
          fun a b h ↦ cycleEdge_injective k hk (Sum.inr.inj h)⟩) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, hi⟩
    exact Sum.inr_ne_inl hi
  rw [hammingNorm, hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

lemma outputErrorWeight_cycle_eq (k : ℕ) (hk : 3 ≤ k)
    (y : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2) :
    outputErrorWeight (edgeOutputs (SimpleGraph.cycleGraph k)) y =
      (Finset.univ.filter fun i : Fin k ↦ y (Sum.inr (cycleEdge k hk i)) ≠ 0).card := by
  rw [outputErrorWeight_def]
  symm
  refine Finset.card_bij (fun i _ ↦ Sum.inr (cycleEdge k hk i))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by simp, hi⟩)
    (fun _ _ _ _ h ↦ cycleEdge_injective k hk (Sum.inr.inj h)) ?_
  intro q hq
  rw [Finset.mem_filter, mem_edgeOutputs_iff] at hq
  rcases hq with ⟨⟨e, rfl⟩, hnz⟩
  obtain ⟨i, rfl⟩ := cycleEdge_surjective k hk e
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnz⟩, rfl⟩

lemma cycleDetect_eval_vertex (k : ℕ) (hk : 3 ≤ k)
    (x : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2) (v : Fin k) :
    have : NeZero k := ⟨by omega⟩
    circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x (Sum.inl v) =
      x (Sum.inl v) + x (Sum.inr (cycleEdge k hk (v - 1))) + x (Sum.inr (cycleEdge k hk v)) := by
  dsimp only
  have : NeZero k := ⟨by omega⟩
  rw [circuitPerm_graphDetectGates_apply_inl, incEdges_cycleGraph k hk v,
    Finset.sum_pair (cycleEdge_ne_sub_one k hk v), add_assoc]

end CycleAndPathEdges

/-! ### Cycle round schedules (depth 4 for even cycles, depth 5 for odd cycles) -/

section CycleSchedulesSection

/-- First detect round on `cycleGraph k`, applying `CNOT (e_i, v_i)` in parallel. -/
def cycleDetectRound1 (k : ℕ) (hk : 3 ≤ k) :
    List (Gate (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet)) :=
  (List.finRange k).map fun i ↦ Gate.cnot (Sum.inr (cycleEdge k hk i)) (Sum.inl i) (by simp)

/-- Second detect round on `cycleGraph k`, applying `CNOT (e_i, v_{i + 1})` in parallel. -/
def cycleDetectRound2 (k : ℕ) (hk : 3 ≤ k) :
    List (Gate (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet)) :=
  have : NeZero k := ⟨by omega⟩
  (List.finRange k).map fun i ↦
    Gate.cnot (Sum.inr (cycleEdge k hk i)) (Sum.inl (i + 1)) (by simp)

/-- Correction Toffoli gate targeting edge `cycleEdge k hk i` of `cycleGraph k`. -/
noncomputable def cycleCorrectGate (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    Gate (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) :=
  edgeCorrectGate (SimpleGraph.cycleGraph k) (cycleEdge k hk i)

lemma cycle_detect_rounds_disjoint (k : ℕ) (hk : 3 ≤ k) :
    (cycleDetectRound1 k hk).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) ∧
    (cycleDetectRound2 k hk).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) := by
  have : NeZero k := ⟨by omega⟩
  have hnd : (List.finRange k).Nodup := List.nodup_finRange k
  constructor
  · refine List.pairwise_map.2 (hnd.imp fun {i j} hij ↦ ?_)
    have he : cycleEdge k hk i ≠ cycleEdge k hk j := fun h ↦ hij (cycleEdge_injective k hk h)
    simp [hij.symm, he.symm]
  · refine List.pairwise_map.2 (hnd.imp fun {i j} hij ↦ ?_)
    have he : cycleEdge k hk i ≠ cycleEdge k hk j := fun h ↦ hij (cycleEdge_injective k hk h)
    have h1 : i + 1 ≠ j + 1 := fun h ↦ hij (add_right_cancel h)
    simp [h1.symm, he.symm]

lemma pairwise_cycleCorrectGate_of_nodup_sep (k : ℕ) (hk : 3 ≤ k) (l : List (Fin k))
    (hl : have : NeZero k := ⟨by omega⟩
      l.Pairwise fun i j ↦ i ≠ j ∧ i + 1 ≠ j ∧ i ≠ j + 1) :
    (l.map (cycleCorrectGate k hk)).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) := by
  have : NeZero k := ⟨by omega⟩
  refine List.pairwise_map.2 (hl.imp fun {i j} ⟨hij, h1, h2⟩ ↦ ?_)
  have h1' : i + 1 ≠ j + 1 := fun h ↦ hij (add_right_cancel h)
  have he : cycleEdge k hk i ≠ cycleEdge k hk j := fun h ↦ hij (cycleEdge_injective k hk h)
  have hsup : ∀ a : Fin k, (cycleCorrectGate k hk a).support =
      {Sum.inl a, Sum.inl (a + 1), Sum.inr (cycleEdge k hk a)} := fun a ↦ by
    rw [cycleCorrectGate, edgeCorrectGate_support]
    have hsym : s((cycleEdge k hk a).1.out.1, (cycleEdge k hk a).1.out.2) = s(a, a + 1) := by
      simpa [cycleEdge_val k hk a] using Sym2.mk_fst_out_snd_out (cycleEdge k hk a).1
    rw [Sym2.eq_iff] at hsym
    ext q
    rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]; tauto
  rw [hsup i, hsup j]
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
    Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
    or_false, false_or, not_or]
  exact ⟨⟨hij, h2⟩, ⟨h1, h1'⟩, he⟩

/-- Explicit 4-round schedule for an even cycle `cycleGraph (2 * m + 4)` realizing
`graphCircuit (cycleGraph (2 * m + 4))`. -/
noncomputable def cycleEvenSchedule (m : ℕ) :
    ParallelSchedule (Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet) where
  rounds :=
    [ cycleDetectRound1 (2 * m + 4) (by omega),
      cycleDetectRound2 (2 * m + 4) (by omega),
      (List.finRange (m + 2)).map fun j ↦
        cycleCorrectGate (2 * m + 4) (by omega) ⟨2 * j.1 + 1, by omega⟩,
      (List.finRange (m + 2)).map fun j ↦
        cycleCorrectGate (2 * m + 4) (by omega) ⟨2 * j.1, by omega⟩ ]
  disjoint_rounds := by
    intro r hr
    have hdr := cycle_detect_rounds_disjoint (2 * m + 4) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hdr.1
    · exact hdr.2
    · rw [show ((List.finRange (m + 2)).map fun j ↦
          cycleCorrectGate (2 * m + 4) (by omega) ⟨2 * j.1 + 1, by omega⟩) =
          ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
            (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 4))).map
            (cycleCorrectGate (2 * m + 4) (by omega)) from by simp [Function.comp_def]]
      refine pairwise_cycleCorrectGate_of_nodup_sep _ (by omega) _ ?_
      rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 2)).imp fun {a b} hab ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      refine ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩
      · simp only [Fin.val_add, Fin.val_one]
        rcases lt_or_ge (2 * a.1 + 1 + 1) (2 * m + 4) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; dsimp; omega
        · rw [show 2 * a.1 + 1 + 1 = 2 * m + 4 by omega, Nat.mod_self]; dsimp; omega
      · simp only [Fin.val_add, Fin.val_one]
        rcases lt_or_ge (2 * b.1 + 1 + 1) (2 * m + 4) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; dsimp; omega
        · rw [show 2 * b.1 + 1 + 1 = 2 * m + 4 by omega, Nat.mod_self]; dsimp; omega
    · rw [show ((List.finRange (m + 2)).map fun j ↦
          cycleCorrectGate (2 * m + 4) (by omega) ⟨2 * j.1, by omega⟩) =
          ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
            (⟨2 * j.1, by omega⟩ : Fin (2 * m + 4))).map
            (cycleCorrectGate (2 * m + 4) (by omega)) from by simp [Function.comp_def]]
      refine pairwise_cycleCorrectGate_of_nodup_sep _ (by omega) _ ?_
      rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 2)).imp fun {a b} hab ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      refine ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩
      · simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : 2 * a.1 + 1 < 2 * m + 4)]
        dsimp; omega
      · simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : 2 * b.1 + 1 < 2 * m + 4)]
        dsimp; omega

@[simp] theorem cycleEvenSchedule_depth (m : ℕ) : (cycleEvenSchedule m).depth = 4 := by
  rw [ParallelSchedule.depth_def, cycleEvenSchedule]; rfl

theorem cycleEvenSchedule_toCircuit_length (m : ℕ) :
    (cycleEvenSchedule m).toCircuit.length = 3 * (2 * m + 4) := by
  rw [ParallelSchedule.toCircuit_def, cycleEvenSchedule]
  simp [cycleDetectRound1, cycleDetectRound2]
  omega

/-- Explicit 5-round schedule for an odd cycle `cycleGraph (2 * m + 3)` realizing
`graphCircuit (cycleGraph (2 * m + 3))`. -/
noncomputable def cycleOddSchedule (m : ℕ) :
    ParallelSchedule (Fin (2 * m + 3) ⊕ (SimpleGraph.cycleGraph (2 * m + 3)).edgeSet) where
  rounds :=
    [ cycleDetectRound1 (2 * m + 3) (by omega),
      cycleDetectRound2 (2 * m + 3) (by omega),
      (List.finRange (m + 1)).map fun j ↦
        cycleCorrectGate (2 * m + 3) (by omega) ⟨2 * j.1, by omega⟩,
      (List.finRange (m + 1)).map fun j ↦
        cycleCorrectGate (2 * m + 3) (by omega) ⟨2 * j.1 + 1, by omega⟩,
      [cycleCorrectGate (2 * m + 3) (by omega) ⟨2 * m + 2, by omega⟩] ]
  disjoint_rounds := by
    intro r hr
    have hdr := cycle_detect_rounds_disjoint (2 * m + 3) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hdr.1
    · exact hdr.2
    · rw [show ((List.finRange (m + 1)).map fun j ↦
          cycleCorrectGate (2 * m + 3) (by omega) ⟨2 * j.1, by omega⟩) =
          ((List.finRange (m + 1)).map fun j : Fin (m + 1) ↦
            (⟨2 * j.1, by omega⟩ : Fin (2 * m + 3))).map
            (cycleCorrectGate (2 * m + 3) (by omega)) from by simp [Function.comp_def]]
      refine pairwise_cycleCorrectGate_of_nodup_sep _ (by omega) _ ?_
      rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 1)).imp fun {a b} hab ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      refine ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩
      · simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : 2 * a.1 + 1 < 2 * m + 3)]
        dsimp; omega
      · simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : 2 * b.1 + 1 < 2 * m + 3)]
        dsimp; omega
    · rw [show ((List.finRange (m + 1)).map fun j ↦
          cycleCorrectGate (2 * m + 3) (by omega) ⟨2 * j.1 + 1, by omega⟩) =
          ((List.finRange (m + 1)).map fun j : Fin (m + 1) ↦
            (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 3))).map
            (cycleCorrectGate (2 * m + 3) (by omega)) from by simp [Function.comp_def]]
      refine pairwise_cycleCorrectGate_of_nodup_sep _ (by omega) _ ?_
      rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 1)).imp fun {a b} hab ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      refine ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩
      · simp only [Fin.val_add, Fin.val_one,
          Nat.mod_eq_of_lt (by omega : 2 * a.1 + 1 + 1 < 2 * m + 3)]
        dsimp; omega
      · simp only [Fin.val_add, Fin.val_one,
          Nat.mod_eq_of_lt (by omega : 2 * b.1 + 1 + 1 < 2 * m + 3)]
        dsimp; omega
    · simp

@[simp] theorem cycleOddSchedule_depth (m : ℕ) : (cycleOddSchedule m).depth = 5 := by
  rw [ParallelSchedule.depth_def, cycleOddSchedule]; rfl

private lemma cycleDetectRound1_apply_inr (k : ℕ) (hk : 3 ≤ k)
    (x : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2)
    (e : (SimpleGraph.cycleGraph k).edgeSet) :
    circuitPerm (cycleDetectRound1 k hk) x (Sum.inr e) = x (Sum.inr e) := by
  let l := List.finRange k
  change circuitPerm (l.map fun i ↦
      Gate.cnot (Sum.inr (cycleEdge k hk i)) (Sum.inl i) (by simp)) x (Sum.inr e) = x (Sum.inr e)
  clear_value l
  induction l generalizing x with
  | nil => simp
  | cons i is ih => simp [ih]

lemma cycleDetectRound12_perm (k : ℕ) (hk : 3 ≤ k)
    (x : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2) :
    circuitPerm (cycleDetectRound1 k hk ++ cycleDetectRound2 k hk) x =
      circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) x := by
  have : NeZero k := ⟨by omega⟩
  have hr1_inr : ∀ e, circuitPerm (cycleDetectRound1 k hk) x (Sum.inr e) = x (Sum.inr e) :=
    cycleDetectRound1_apply_inr k hk x
  have hr2_inr : ∀ z e, circuitPerm (cycleDetectRound2 k hk) z (Sum.inr e) = z (Sum.inr e) := by
    intro z e
    let l := List.finRange k
    change circuitPerm (l.map fun i ↦
      Gate.cnot (Sum.inr (cycleEdge k hk i)) (Sum.inl (i + 1)) (by simp)) z (Sum.inr e) =
      z (Sum.inr e)
    clear_value l
    induction l generalizing z with
    | nil => simp
    | cons i is ih => simp [ih]
  have hr1_inl : ∀ (l : List (Fin k)) (hl : l.Nodup) (z : _ → ZMod 2) (v : Fin k),
      circuitPerm (l.map fun i ↦ Gate.cnot (Sum.inr (cycleEdge k hk i)) (Sum.inl i) (by simp))
        z (Sum.inl v) =
        z (Sum.inl v) + if v ∈ l then z (Sum.inr (cycleEdge k hk v)) else 0 := by
    intro l hl z v
    induction l generalizing z with
    | nil => simp
    | cons i is ih =>
      have hnd := List.nodup_cons.1 hl
      simp only [List.map_cons, circuitPerm_cons_apply, ih hnd.2]
      have hze :
          (gatePerm (Gate.cnot (Sum.inr (cycleEdge k hk i)) (Sum.inl i) (by simp)) z)
            (Sum.inr (cycleEdge k hk v)) = z (Sum.inr (cycleEdge k hk v)) :=
        gatePerm_apply_of_ne_target _ z (by simp)
      rw [hze]
      by_cases hiv : i = v
      · subst hiv
        rw [gatePerm_cnot_apply_target]
        simp [hnd.1]
      · simp [Ne.symm hiv]
  have hr2_inl : ∀ (l : List (Fin k)) (hl : l.Nodup) (z : _ → ZMod 2) (v : Fin k),
      circuitPerm (l.map fun i ↦
          Gate.cnot (Sum.inr (cycleEdge k hk i)) (Sum.inl (i + 1)) (by simp))
        z (Sum.inl v) =
        z (Sum.inl v) +
          if v - 1 ∈ l then z (Sum.inr (cycleEdge k hk (v - 1))) else 0 := by
    intro l hl z v
    induction l generalizing z with
    | nil => simp
    | cons i is ih =>
      have hnd := List.nodup_cons.1 hl
      simp only [List.map_cons, circuitPerm_cons_apply, ih hnd.2]
      have hze :
          (gatePerm (Gate.cnot (Sum.inr (cycleEdge k hk i)) (Sum.inl (i + 1)) (by simp)) z)
            (Sum.inr (cycleEdge k hk (v - 1))) = z (Sum.inr (cycleEdge k hk (v - 1))) :=
        gatePerm_apply_of_ne_target _ z (by simp)
      rw [hze]
      by_cases hiv : i = v - 1
      · subst hiv
        have hsub : v - 1 + 1 = v := sub_add_cancel v 1
        have hgt :
            (gatePerm (Gate.cnot (Sum.inr (cycleEdge k hk (v - 1))) (Sum.inl (v - 1 + 1))
              (by simp)) z) (Sum.inl v) =
              z (Sum.inl v) + z (Sum.inr (cycleEdge k hk (v - 1))) := by
          simp [hsub]
        rw [hgt]
        simp [hnd.1]
      · have hne : i + 1 ≠ v := fun h ↦ hiv (eq_sub_of_add_eq h)
        simp [Ne.symm hiv, hne.symm]
  ext q
  rw [circuitPerm_append, Equiv.Perm.mul_apply]
  cases q with
  | inr e => rw [hr2_inr, hr1_inr, circuitPerm_graphDetectGates_apply_inr]
  | inl v =>
    rw [cycleDetectRound2, hr2_inl _ (List.nodup_finRange k), hr1_inr,
      cycleDetectRound1, hr1_inl _ (List.nodup_finRange k),
      circuitPerm_graphDetectGates_apply_inl, incEdges_cycleGraph k hk v,
      Finset.sum_pair (cycleEdge_ne_sub_one k hk v)]
    simp only [List.mem_finRange, ↓reduceIte]
    ring

lemma cycleCorrect_list_perm (k : ℕ) (hk : 3 ≤ k) (l : List (Fin k)) (hl : l.Nodup)
    (hl_mem : ∀ i : Fin k, i ∈ l) (y : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2) :
    circuitPerm (l.map (cycleCorrectGate k hk)) y =
      circuitPerm (graphCorrectGates (SimpleGraph.cycleGraph k)) y := by
  have : NeZero k := ⟨by omega⟩
  have aux_inl : ∀ (ls : List (Fin k)) (z : _ → ZMod 2) (v : Fin k),
      circuitPerm (ls.map (cycleCorrectGate k hk)) z (Sum.inl v) = z (Sum.inl v) := by
    intro ls z v
    induction ls generalizing z with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, circuitPerm_cons_apply, ih]
      exact gatePerm_apply_of_ne_target (cycleCorrectGate k hk i) z (by
        rw [cycleCorrectGate, edgeCorrectGate_target]; simp)
  have aux_inr : ∀ (ls : List (Fin k)) (hls : ls.Nodup) (z : _ → ZMod 2)
      (e : (SimpleGraph.cycleGraph k).edgeSet),
      circuitPerm (ls.map (cycleCorrectGate k hk)) z (Sum.inr e) =
        z (Sum.inr e) + if (cycleEdgeEquiv k hk).symm e ∈ ls then
          z (Sum.inl ((cycleEdgeEquiv k hk).symm e)) *
            z (Sum.inl ((cycleEdgeEquiv k hk).symm e + 1)) else 0 := by
    intro ls hls z e
    induction ls generalizing z with
    | nil => simp
    | cons i is ih =>
      have hnd := List.nodup_cons.1 hls
      simp only [List.map_cons, circuitPerm_cons_apply, ih hnd.2]
      have hz_inl : ∀ w, (gatePerm (cycleCorrectGate k hk i) z) (Sum.inl w) = z (Sum.inl w) :=
        fun w ↦ gatePerm_apply_of_ne_target (cycleCorrectGate k hk i) z (by
          rw [cycleCorrectGate, edgeCorrectGate_target]; simp)
      rw [hz_inl, hz_inl]
      by_cases he : (cycleEdgeEquiv k hk).symm e = i
      · subst he
        have heq : cycleEdge k hk ((cycleEdgeEquiv k hk).symm e) = e :=
          (cycleEdgeEquiv k hk).apply_symm_apply e
        simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1]
        have he' : e.1 = s((cycleEdgeEquiv k hk).symm e, (cycleEdgeEquiv k hk).symm e + 1) := by
          rw [← cycleEdge_val k hk ((cycleEdgeEquiv k hk).symm e)]
          exact (congrArg Subtype.val heq).symm
        have hsym : s(e.1.out.1, e.1.out.2) =
            s((cycleEdgeEquiv k hk).symm e, (cycleEdgeEquiv k hk).symm e + 1) := by
          rw [Sym2.mk_fst_out_snd_out, he']
        rw [Sym2.eq_iff] at hsym
        rw [cycleCorrectGate, heq, gatePerm_edgeCorrectGate_apply_target]
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        ring
      · have hne : cycleEdge k hk i ≠ e := fun h ↦
          he ((cycleEdgeEquiv k hk).injective (by rw [Equiv.apply_symm_apply]; exact h.symm))
        simp only [List.mem_cons, he, false_or]
        rw [gatePerm_apply_of_ne_target (cycleCorrectGate k hk i) z (by
          rw [cycleCorrectGate, edgeCorrectGate_target]; exact fun h ↦ hne (Sum.inr.inj h).symm)]
  ext q
  cases q with
  | inl v => rw [aux_inl, circuitPerm_graphCorrectGates_apply_inl]
  | inr e =>
    rw [aux_inr l hl y e, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hl_mem _)))]
    have he' : s((cycleEdgeEquiv k hk).symm e, (cycleEdgeEquiv k hk).symm e + 1) = e.1 := by
      rw [← cycleEdge_val k hk ((cycleEdgeEquiv k hk).symm e)]
      exact congrArg Subtype.val ((cycleEdgeEquiv k hk).apply_symm_apply e)
    exact (circuitPerm_graphCorrectGates_apply_inr_of_mk _ y e he').symm

theorem circuitPerm_cycleEvenSchedule (m : ℕ) :
    circuitPerm (cycleEvenSchedule m).toCircuit =
      circuitPerm (graphCircuit (SimpleGraph.cycleGraph (2 * m + 4))) := by
  let l : List (Fin (2 * m + 4)) :=
    ((List.finRange (m + 2)).map fun j ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 4))) ++
    ((List.finRange (m + 2)).map fun j ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * m + 4)))
  have hl_nodup : l.Nodup := by
    have h1 : ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
        (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 4))).Nodup :=
      (List.nodup_finRange _).map fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)
    have h2 : ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
        (⟨2 * j.1, by omega⟩ : Fin (2 * m + 4))).Nodup :=
      (List.nodup_finRange _).map fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)
    refine List.nodup_append.2 ⟨h1, h2, fun i hi j hj heq ↦ ?_⟩
    rw [List.mem_map] at hi hj
    rcases hi with ⟨a, _, rfl⟩
    rcases hj with ⟨b, _, rfl⟩
    have := congrArg Fin.val heq; dsimp at this; omega
  have hl_mem : ∀ i : Fin (2 * m + 4), i ∈ l := fun i ↦ by
    rcases Nat.even_or_odd i.1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine List.mem_append_right _ (List.mem_map.2 ⟨⟨r, by omega⟩, List.mem_finRange _,
        Fin.ext (by dsimp; omega)⟩)
    · refine List.mem_append_left _ (List.mem_map.2 ⟨⟨r, by omega⟩, List.mem_finRange _,
        Fin.ext (by dsimp; omega)⟩)
  have hsched : (cycleEvenSchedule m).toCircuit =
      (cycleDetectRound1 (2 * m + 4) (by omega) ++ cycleDetectRound2 (2 * m + 4) (by omega)) ++
      l.map (cycleCorrectGate (2 * m + 4) (by omega)) := by
    rw [ParallelSchedule.toCircuit_def]
    simp [cycleEvenSchedule, l, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  rw [hsched]
  ext x q
  rw [circuitPerm_append, Equiv.Perm.mul_apply, cycleDetectRound12_perm,
    cycleCorrect_list_perm _ _ l hl_nodup hl_mem, ← Equiv.Perm.mul_apply, ← circuitPerm_append,
    ← graphCircuit_def]

theorem circuitPerm_cycleOddSchedule (m : ℕ) :
    circuitPerm (cycleOddSchedule m).toCircuit =
      circuitPerm (graphCircuit (SimpleGraph.cycleGraph (2 * m + 3))) := by
  let l : List (Fin (2 * m + 3)) :=
    ((List.finRange (m + 1)).map fun j ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * m + 3))) ++
    ((List.finRange (m + 1)).map fun j ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 3))) ++
    [(⟨2 * m + 2, by omega⟩ : Fin (2 * m + 3))]
  have hl_nodup : l.Nodup := by
    have h1 : ((List.finRange (m + 1)).map fun j : Fin (m + 1) ↦
        (⟨2 * j.1, by omega⟩ : Fin (2 * m + 3))).Nodup :=
      (List.nodup_finRange _).map fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)
    have h2 : ((List.finRange (m + 1)).map fun j : Fin (m + 1) ↦
        (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 3))).Nodup :=
      (List.nodup_finRange _).map fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)
    have h12 : (((List.finRange (m + 1)).map fun j : Fin (m + 1) ↦
        (⟨2 * j.1, by omega⟩ : Fin (2 * m + 3))) ++
        ((List.finRange (m + 1)).map fun j : Fin (m + 1) ↦
          (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 3)))).Nodup := by
      refine List.nodup_append.2 ⟨h1, h2, fun i hi j hj heq ↦ ?_⟩
      rw [List.mem_map] at hi hj
      rcases hi with ⟨a, _, rfl⟩
      rcases hj with ⟨b, _, rfl⟩
      have := congrArg Fin.val heq; dsimp at this; omega
    refine List.nodup_append.2 ⟨h12, List.nodup_singleton _, fun i hi j hj heq ↦ ?_⟩
    simp only [List.mem_singleton] at hj
    subst hj heq
    rw [List.mem_append] at hi
    rcases hi with hi | hi <;> rw [List.mem_map] at hi <;> rcases hi with ⟨a, _, hval⟩
    · have := congrArg Fin.val hval; dsimp at this; omega
    · have := congrArg Fin.val hval; dsimp at this; omega
  have hl_mem : ∀ i : Fin (2 * m + 3), i ∈ l := fun i ↦ by
    by_cases hlast : i.1 = 2 * m + 2
    · exact List.mem_append_right _ (List.mem_singleton.2 (Fin.ext hlast))
    · rcases Nat.even_or_odd i.1 with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨⟨r, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩))
      · refine List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨⟨r, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩))
  have hsched : (cycleOddSchedule m).toCircuit =
      (cycleDetectRound1 (2 * m + 3) (by omega) ++ cycleDetectRound2 (2 * m + 3) (by omega)) ++
      l.map (cycleCorrectGate (2 * m + 3) (by omega)) := by
    rw [ParallelSchedule.toCircuit_def]
    simp [cycleOddSchedule, l, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  rw [hsched]
  ext x q
  rw [circuitPerm_append, Equiv.Perm.mul_apply, cycleDetectRound12_perm,
    cycleCorrect_list_perm _ _ l hl_nodup hl_mem, ← Equiv.Perm.mul_apply, ← circuitPerm_append,
    ← graphCircuit_def]

end CycleSchedulesSection

end Papers.arxiv_2209_05391
