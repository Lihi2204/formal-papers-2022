module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15496.Concentration

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Dual Complete Hypergraphs `K_n'` and `K_{n,r}'` (`arXiv:2203.15496`, Section 5)

This module formalizes Section 5 of `arXiv:2203.15496` unconditionally under standard Lean axioms,
in full generality for `K_{n,r}'` (`n ≥ r ≥ 2`, `main.tex:808–810`) and specialized at `r = 2`
for the dual complete graph `K_n'`:

- `completeUniformHypergraph`, `dualCompleteUniform` (`K_{n,r}'`, built via
  `MultiHypergraph.dual`), `dualCompleteGraph` (`K_n' = K_{n,2}'`).
- **Lemma 10**: `dualCompleteUniform_minEdges_and_step` and
  `dualComplete_minEdges_and_step` (`r = 2`), proving `|minedges(t)| ≥ r` and the exact edge
  counter increment rule at every step `t`.
- `dualCompleteUniform_sum_edgeCounters`: exact invariant `∑ c_e(t) = t + (r - 1) * p(t)`.
- `dualCompleteUniform_diff_implies_occ`: pairwise edge-counter difference reduction to
  occurrence fluctuations.
- **Theorem 4**: `dualComplete_counter_and_relError_uniform`,
  `dualComplete_counter_and_relError_balanced` (plus general `K_{n,r}'` versions and regular
  Count-Min comparison `dualCompleteUniform_cm_balanced_relError`).
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

section DualComplete

/-- The complete `r`-uniform hypergraph `K_{n,r}` on `Fin n`, whose edges are all `r`-element
subsets of `Fin n`. -/
def completeUniformHypergraph (n r : ℕ) : MultiHypergraph (Fin n) (Finset (Fin n)) where
  verts := Finset.univ
  edges := (Finset.univ : Finset (Fin n)).powersetCard r
  inc := fun S ↦ if S.card = r then S else ∅
  inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
  inc_eq_empty_of_notMem := fun S hS ↦ by
    have hne : S.card ≠ r := fun hc ↦ hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hc⟩)
    simp [hne]

/-- The dual complete hypergraph `K_{n,r}' = (K_{n,r}).dual` (`main.tex:748–755, 808`).
Its vertices are all `r`-element subsets of `Fin n` (each of degree `r`) and its edges are
`Fin n` (even at `n = r = 2`, the two parallel edges on the unique 2-element vertex remain
distinct!). -/
noncomputable def dualCompleteUniform (n r : ℕ) : MultiHypergraph (Finset (Fin n)) (Fin n) :=
  (completeUniformHypergraph n r).dual

/-- The dual of the complete graph `K_n' = K_{n,2}'` (`main.tex:752`). -/
noncomputable def dualCompleteGraph (n : ℕ) : MultiHypergraph (Finset (Fin n)) (Fin n) :=
  dualCompleteUniform n 2

theorem dualCompleteUniform_verts (n r : ℕ) :
    (dualCompleteUniform n r).verts = (Finset.univ : Finset (Fin n)).powersetCard r := by
  rfl

theorem dualCompleteUniform_edges (n r : ℕ) :
    (dualCompleteUniform n r).edges = Finset.univ := by
  rfl

theorem mem_dualCompleteUniform_verts_iff {n r : ℕ} {S : Finset (Fin n)} :
    S ∈ (dualCompleteUniform n r).verts ↔ S.card = r := by
  rw [dualCompleteUniform_verts, Finset.mem_powersetCard]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ S, h⟩⟩

theorem mem_dualCompleteUniform_inc_iff {n r : ℕ} {e : Fin n} {S : Finset (Fin n)} :
    S ∈ (dualCompleteUniform n r).inc e ↔ S.card = r ∧ e ∈ S := by
  dsimp only [dualCompleteUniform]
  rw [MultiHypergraph.dual_inc, MultiHypergraph.mem_incEdges_iff]
  dsimp only [completeUniformHypergraph]
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, he⟩
    simp only [hc, ↓reduceIte] at he
    exact ⟨hc, he⟩
  · rintro ⟨hc, he⟩
    refine ⟨⟨Finset.subset_univ S, hc⟩, ?_⟩
    simp only [hc, ↓reduceIte]
    exact he

theorem dualCompleteUniform_inc_nonempty {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (e : Fin n) :
    ((dualCompleteUniform n r).inc e).Nonempty := by
  have hcard_er : ((Finset.univ : Finset (Fin n)).erase e).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin]
  have hle : r - 1 ≤ ((Finset.univ : Finset (Fin n)).erase e).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  have heT : e ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
  refine ⟨insert e T, mem_dualCompleteUniform_inc_iff.mpr ⟨?_, Finset.mem_insert_self e T⟩⟩
  rw [Finset.card_insert_of_notMem heT, hTcard]
  omega

/-- Every vertex `S` of `K_{n,r}'` has degree `r`. -/
theorem dualCompleteUniform_degree {n r : ℕ} {S : Finset (Fin n)} (hS : S.card = r) :
    (dualCompleteUniform n r).degree S = r := by
  rw [MultiHypergraph.degree_def]
  have heq : (dualCompleteUniform n r).incEdges S = S := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff, dualCompleteUniform_edges,
      mem_dualCompleteUniform_inc_iff]
    exact ⟨fun h ↦ h.2.2, fun he ↦ ⟨Finset.mem_univ e, hS, he⟩⟩
  rw [heq, hS]

/-- Regular Count-Min comparison (`main.tex:805–810`): in the `N`-balanced model on `K_{n,r}'`,
regular Count-Min assigns every vertex counter `N * r`, hence every edge has counter `N * r` and
exact relative error `r - 1`. -/
theorem dualCompleteUniform_cm_balanced_counter {n r : ℕ} (N : ℕ)
    {s : UniformSeq (dualCompleteUniform n r).edges N}
    (hs : s ∈ balancedSeqs (dualCompleteUniform n r).edges N)
    {S : Finset (Fin n)} (hS : S.card = r) :
    cmHypergraphCounter (dualCompleteUniform n r) (seqToList s)
      (N * (dualCompleteUniform n r).edges.card) S = N * r := by
  rw [cm_balanced_counter_eq_mul_deg (dualCompleteUniform n r) hs,
    dualCompleteUniform_degree hS]

/-- Minimum edge counter `p(t) = min_{e : Fin n} c_e(t)` in `K_{n,r}'` (`main.tex:787`). -/
noncomputable def dualMinEdgeCounter (n r : ℕ) (seq : List (Fin n)) (t : ℕ) : ℕ :=
  if h : 0 < n then
    (Finset.univ : Finset (Fin n)).inf'
      ⟨⟨0, h⟩, Finset.mem_univ _⟩ (cuEdgeCounter (dualCompleteUniform n r) seq t)
  else 0

/-- Maximum edge counter `q(t) = max_{e : Fin n} c_e(t)` in `K_{n,r}'` (`main.tex:788`). -/
noncomputable def dualMaxEdgeCounter (n r : ℕ) (seq : List (Fin n)) (t : ℕ) : ℕ :=
  if h : 0 < n then
    (Finset.univ : Finset (Fin n)).sup'
      ⟨⟨0, h⟩, Finset.mem_univ _⟩ (cuEdgeCounter (dualCompleteUniform n r) seq t)
  else 0

/-- The set `minedges(t)` of edges achieving the minimum counter `p(t)` (`main.tex:761`). -/
noncomputable def dualMinEdges (n r : ℕ) (seq : List (Fin n)) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun e : Fin n ↦
    cuEdgeCounter (dualCompleteUniform n r) seq t e = dualMinEdgeCounter n r seq t

theorem dualMinEdgeCounter_le {n r : ℕ} (hn : 0 < n) (seq : List (Fin n)) (t : ℕ) (e : Fin n) :
    dualMinEdgeCounter n r seq t ≤ cuEdgeCounter (dualCompleteUniform n r) seq t e := by
  dsimp only [dualMinEdgeCounter]
  simp only [hn, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ e)

theorem le_dualMaxEdgeCounter {n r : ℕ} (hn : 0 < n) (seq : List (Fin n)) (t : ℕ) (e : Fin n) :
    cuEdgeCounter (dualCompleteUniform n r) seq t e ≤ dualMaxEdgeCounter n r seq t := by
  dsimp only [dualMaxEdgeCounter]
  simp only [hn, ↓reduceDIte]
  exact Finset.le_sup' _ (Finset.mem_univ e)

theorem exists_eq_dualMinEdgeCounter {n r : ℕ} (hn : 0 < n) (seq : List (Fin n)) (t : ℕ) :
    ∃ e : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e =
      dualMinEdgeCounter n r seq t := by
  dsimp only [dualMinEdgeCounter]
  simp only [hn, ↓reduceDIte]
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (cuEdgeCounter (dualCompleteUniform n r) seq t)
  exact ⟨e, he.symm⟩

theorem exists_eq_dualMaxEdgeCounter {n r : ℕ} (hn : 0 < n) (seq : List (Fin n)) (t : ℕ) :
    ∃ e : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e =
      dualMaxEdgeCounter n r seq t := by
  dsimp only [dualMaxEdgeCounter]
  simp only [hn, ↓reduceDIte]
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (cuEdgeCounter (dualCompleteUniform n r) seq t)
  exact ⟨e, he.symm⟩

theorem mem_dualMinEdges_iff {n r : ℕ} {seq : List (Fin n)} {t : ℕ} {e : Fin n} :
    e ∈ dualMinEdges n r seq t ↔
      cuEdgeCounter (dualCompleteUniform n r) seq t e = dualMinEdgeCounter n r seq t := by
  simp [dualMinEdges]

/-- **Consequence of Lemma 1 on `K_{n,r}'`**: at every step `t`, for every vertex `S ∈ V(K_{n,r}')`
(`|S| = r ≥ 1`), the vertex counter equals `max_{e ∈ S} c_e(t)`. -/
theorem dualCompleteUniform_vertex_eq_max_edge {n r : ℕ} (hr : 1 ≤ r) (seq : List (Fin n))
    (t : ℕ) {S : Finset (Fin n)} (hS : S.card = r) :
    ∃ e ∈ S, cuEdgeCounter (dualCompleteUniform n r) seq t e =
      cuCounter (dualCompleteUniform n r) seq t S := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀⟩ := hS_ne
  have hni : ∃ e ∈ (dualCompleteUniform n r).edges, S ∈ (dualCompleteUniform n r).inc e :=
    ⟨e₀, by rw [dualCompleteUniform_edges]; exact Finset.mem_univ e₀,
      mem_dualCompleteUniform_inc_iff.mpr ⟨hS, he₀⟩⟩
  obtain ⟨e, _, hinc, heq⟩ := exists_inc_edge_counter_eq (dualCompleteUniform n r) seq
    (fun x _ ↦ by rw [dualCompleteUniform_edges]; exact Finset.mem_univ x) t hni
  exact ⟨e, (mem_dualCompleteUniform_inc_iff.mp hinc).2, heq⟩

/-- Every vertex counter `c_S(t)` of `K_{n,r}'` lies in `[p(t), q(t)]`. -/
theorem dualMinEdgeCounter_le_vertex_le_max {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (seq : List (Fin n)) (t : ℕ) {S : Finset (Fin n)} (hS : S.card = r) :
    dualMinEdgeCounter n r seq t ≤ cuCounter (dualCompleteUniform n r) seq t S ∧
      cuCounter (dualCompleteUniform n r) seq t S ≤ dualMaxEdgeCounter n r seq t := by
  have hn : 0 < n := by omega
  obtain ⟨e, heS, heq⟩ := dualCompleteUniform_vertex_eq_max_edge hr seq t hS
  rw [← heq]
  exact ⟨dualMinEdgeCounter_le hn seq t e, le_dualMaxEdgeCounter hn seq t e⟩

/-- **Generalization of Lemma 10 (`\label{lem:complete}`, `main.tex:760–779, 808–810`)** to
`K_{n,r}'` for all `n ≥ r ≥ 2`:
1. `|minedges(t)| ≥ r` at every step `t`;
2. When `e = seq[t]` is processed:
   - `c_e(t + 1) = c_e(t) + 1`;
   - If `e ∈ minedges(t)` and `|minedges(t)| = r`, then every `e' ∈ minedges(t)` increases by `1`,
     every `e' ∉ minedges(t)` stays unchanged, and `p(t + 1) = p(t) + 1`;
   - Otherwise, `e` is the unique edge whose counter increases (by `1`), and `p(t + 1) = p(t)`. -/
theorem dualCompleteUniform_minEdges_and_step {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (seq : List (Fin n)) (t : ℕ) :
    r ≤ (dualMinEdges n r seq t).card ∧
    (∀ ht : t < seq.length,
      let e := seq[t]
      (e ∈ dualMinEdges n r seq t ∧ (dualMinEdges n r seq t).card = r →
        (∀ e' : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq (t + 1) e' =
          if e' ∈ dualMinEdges n r seq t
          then cuEdgeCounter (dualCompleteUniform n r) seq t e' + 1
          else cuEdgeCounter (dualCompleteUniform n r) seq t e') ∧
        dualMinEdgeCounter n r seq (t + 1) = dualMinEdgeCounter n r seq t + 1) ∧
      (¬ (e ∈ dualMinEdges n r seq t ∧ (dualMinEdges n r seq t).card = r) →
        (∀ e' : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq (t + 1) e' =
          if e' = e
          then cuEdgeCounter (dualCompleteUniform n r) seq t e' + 1
          else cuEdgeCounter (dualCompleteUniform n r) seq t e') ∧
        dualMinEdgeCounter n r seq (t + 1) = dualMinEdgeCounter n r seq t)) := by
  set H := dualCompleteUniform n r
  have hr1 : 1 ≤ r := by omega
  have hn : 0 < n := by omega
  -- Part 1: `r ≤ (dualMinEdges n r seq t).card`.
  have hmin_card : r ≤ (dualMinEdges n r seq t).card := by
    obtain ⟨e₀, he₀⟩ := exists_eq_dualMinEdgeCounter (r := r) hn seq t
    have hinc_ne := dualCompleteUniform_inc_nonempty hr1 hrn e₀
    obtain ⟨S₀, hS₀_inc, hS₀_eq⟩ := Finset.exists_mem_eq_inf' hinc_ne (cuCounter H seq t)
    have hS₀_card : S₀.card = r := (mem_dualCompleteUniform_inc_iff.mp hS₀_inc).1
    have hS₀_val : cuCounter H seq t S₀ = dualMinEdgeCounter n r seq t := by
      rw [← he₀, cuEdgeCounter_eq_inf' H seq t hinc_ne, hS₀_eq]
    have hsub : S₀ ⊆ dualMinEdges n r seq t := by
      intro x hx
      rw [mem_dualMinEdges_iff]
      apply le_antisymm
      · calc cuEdgeCounter H seq t x
            ≤ cuCounter H seq t S₀ :=
              cuEdgeCounter_le_cuCounter H seq t
                (mem_dualCompleteUniform_inc_iff.mpr ⟨hS₀_card, hx⟩)
          _ = dualMinEdgeCounter n r seq t := hS₀_val
      · exact dualMinEdgeCounter_le hn seq t x
    calc r = S₀.card := hS₀_card.symm
      _ ≤ (dualMinEdges n r seq t).card := Finset.card_le_card hsub
  refine ⟨hmin_card, fun ht ↦ ?_⟩
  set e := seq[t]
  -- Helper: `c_e(t + 1) = c_e(t) + 1`.
  have hce_succ : cuEdgeCounter H seq (t + 1) e = cuEdgeCounter H seq t e + 1 := by
    have hne := dualCompleteUniform_inc_nonempty hr1 hrn e
    rw [← Nat.cast_inj (R := ℕ∞), coe_cuEdgeCounter H seq (t + 1) hne,
      cuMarkedState_succ H ∅ seq ht, edgeMinMarked_cuStepMarked_self,
      ← coe_cuEdgeCounter H seq t hne, Nat.cast_add, Nat.cast_one]
  -- Helper: if `e' ≠ e` and there exists `S` of card `r` with `e' ∈ S`, `e ∉ S`, and
  -- `∀ x ∈ S, c_x(t) ≤ c_{e'}(t)`, then `c_{e'}(t + 1) = c_{e'}(t)`.
  have hno_inc : ∀ e' : Fin n,
      (∃ S : Finset (Fin n), S.card = r ∧ e' ∈ S ∧ e ∉ S ∧
        ∀ x ∈ S, cuEdgeCounter H seq t x ≤ cuEdgeCounter H seq t e') →
      cuEdgeCounter H seq (t + 1) e' = cuEdgeCounter H seq t e' := by
    intro e' ⟨S, hScard, he'S, heS, hSmax⟩
    have hS_inc : S ∈ H.inc e' := mem_dualCompleteUniform_inc_iff.mpr ⟨hScard, he'S⟩
    have hS_not_inc : S ∉ H.inc e := fun h ↦ heS (mem_dualCompleteUniform_inc_iff.mp h).2
    have hS_val : cuCounter H seq t S = cuEdgeCounter H seq t e' := by
      apply le_antisymm
      · obtain ⟨x, hxS, hxeq⟩ := dualCompleteUniform_vertex_eq_max_edge hr1 seq t hScard
        rw [← hxeq]
        exact hSmax x hxS
      · exact cuEdgeCounter_le_cuCounter H seq t hS_inc
    have hS_same : cuCounter H seq (t + 1) S = cuCounter H seq t S := by
      rw [← Nat.cast_inj (R := ℕ∞), coe_cuCounter, coe_cuCounter,
        cuMarkedState_succ H ∅ seq ht, cuStepMarked_of_notMem H _ hS_not_inc]
    apply le_antisymm
    · calc cuEdgeCounter H seq (t + 1) e'
          ≤ cuCounter H seq (t + 1) S := cuEdgeCounter_le_cuCounter H seq (t + 1) hS_inc
        _ = cuEdgeCounter H seq t e' := by rw [hS_same, hS_val]
    · have hne := dualCompleteUniform_inc_nonempty hr1 hrn e'
      rw [← Nat.cast_le (α := ℕ∞), coe_cuEdgeCounter H seq t hne,
        coe_cuEdgeCounter H seq (t + 1) hne]
      exact edgeMinMarked_mono (cuMarkedState_mono H ∅ seq (Nat.le_succ t)) e'
  -- Helper: if `c_{e'}(t) ≠ c_e(t)`, then `c_{e'}(t + 1) = c_{e'}(t)`.
  -- of `e'` has `c_S(t) = c_{e'}(t) ≠ c_e(t)`, so it is not incremented!).
  have hne_val : ∀ e' : Fin n, cuEdgeCounter H seq t e' ≠ cuEdgeCounter H seq t e →
      cuEdgeCounter H seq (t + 1) e' = cuEdgeCounter H seq t e' := by
    intro e' hne_c
    have hne' := dualCompleteUniform_inc_nonempty hr1 hrn e'
    have hne_e := dualCompleteUniform_inc_nonempty hr1 hrn e
    obtain ⟨S, hS_inc, hS_eq⟩ := Finset.exists_mem_eq_inf' hne' (cuCounter H seq t)
    have hS_val : cuCounter H seq t S = cuEdgeCounter H seq t e' := by
      rw [cuEdgeCounter_eq_inf' H seq t hne', hS_eq]
    have hS_not_min : ¬ (S ∈ H.inc e ∧
        cuMarkedState H ∅ seq t S = edgeMinMarked H (cuMarkedState H ∅ seq t) e) := by
      rintro ⟨_, hmin⟩
      apply hne_c
      rw [← hS_val, ← Nat.cast_inj (R := ℕ∞), coe_cuCounter, coe_cuEdgeCounter H seq t hne_e]
      exact hmin
    have hS_same : cuCounter H seq (t + 1) S = cuCounter H seq t S := by
      rw [← Nat.cast_inj (R := ℕ∞), coe_cuCounter, coe_cuCounter,
        cuMarkedState_succ H ∅ seq ht, cuStepMarked_of_not_min H _ hS_not_min]
    apply le_antisymm
    · calc cuEdgeCounter H seq (t + 1) e'
          ≤ cuCounter H seq (t + 1) S := cuEdgeCounter_le_cuCounter H seq (t + 1) hS_inc
        _ = cuEdgeCounter H seq t e' := by rw [hS_same, hS_val]
    · rw [← Nat.cast_le (α := ℕ∞), coe_cuEdgeCounter H seq t hne',
        coe_cuEdgeCounter H seq (t + 1) hne']
      exact edgeMinMarked_mono (cuMarkedState_mono H ∅ seq (Nat.le_succ t)) e'
  refine ⟨?_, ?_⟩
  · -- Case 1: `e ∈ minedges(t)` and `|minedges(t)| = r`.
    rintro ⟨he_min, hcard_r⟩
    set S₀ := dualMinEdges n r seq t
    have hce_p : cuEdgeCounter H seq t e = dualMinEdgeCounter n r seq t :=
      mem_dualMinEdges_iff.mp he_min
    have hstep_all : ∀ e' : Fin n, cuEdgeCounter H seq (t + 1) e' =
        if e' ∈ S₀ then cuEdgeCounter H seq t e' + 1 else cuEdgeCounter H seq t e' := by
      intro e'
      by_cases he' : e' ∈ S₀
      · simp only [he', ↓reduceIte]
        have hce'_p : cuEdgeCounter H seq t e' = dualMinEdgeCounter n r seq t :=
          mem_dualMinEdges_iff.mp he'
        have hS₀_inc_e' : S₀ ∈ H.inc e' := mem_dualCompleteUniform_inc_iff.mpr ⟨hcard_r, he'⟩
        have hS₀_inc_e : S₀ ∈ H.inc e := mem_dualCompleteUniform_inc_iff.mpr ⟨hcard_r, he_min⟩
        have hS₀_val : cuCounter H seq t S₀ = dualMinEdgeCounter n r seq t := by
          apply le_antisymm
          · obtain ⟨x, hxS₀, hxeq⟩ := dualCompleteUniform_vertex_eq_max_edge hr1 seq t hcard_r
            rw [← hxeq]
            exact (mem_dualMinEdges_iff.mp hxS₀).le
          · rw [← hce'_p]
            exact cuEdgeCounter_le_cuCounter H seq t hS₀_inc_e'
        have hS₀_min : cuMarkedState H ∅ seq t S₀ =
            edgeMinMarked H (cuMarkedState H ∅ seq t) e := by
          rw [← coe_cuCounter,
            ← coe_cuEdgeCounter H seq t (dualCompleteUniform_inc_nonempty hr1 hrn e),
            hS₀_val, hce_p]
        have hS₀_succ : cuCounter H seq (t + 1) S₀ = dualMinEdgeCounter n r seq t + 1 := by
          rw [← Nat.cast_inj (R := ℕ∞), coe_cuCounter, cuMarkedState_succ H ∅ seq ht,
            cuStepMarked_of_min H _ hS₀_inc_e hS₀_min, ← coe_cuCounter, hS₀_val,
            Nat.cast_add, Nat.cast_one]
        apply le_antisymm
        · calc cuEdgeCounter H seq (t + 1) e'
              ≤ cuCounter H seq (t + 1) S₀ := cuEdgeCounter_le_cuCounter H seq (t + 1) hS₀_inc_e'
            _ = cuEdgeCounter H seq t e' + 1 := by rw [hS₀_succ, hce'_p]
        · rw [cuEdgeCounter_eq_inf' H seq (t + 1) (dualCompleteUniform_inc_nonempty hr1 hrn e')]
          refine Finset.le_inf' _ _ fun S hS_inc ↦ ?_
          by_cases hSS₀ : S = S₀
          · rw [hSS₀, hS₀_succ, hce'_p]
          · have hScard : S.card = r := (mem_dualCompleteUniform_inc_iff.mp hS_inc).1
            have hnot_sub : ¬ S ⊆ S₀ := fun hsub ↦
              hSS₀ (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_r, hScard]))
            obtain ⟨x, hxS, hxnot⟩ := Finset.not_subset.mp hnot_sub
            have hx_gt : dualMinEdgeCounter n r seq t < cuEdgeCounter H seq t x := by
              have hle : dualMinEdgeCounter n r seq t ≤ cuEdgeCounter H seq t x :=
                dualMinEdgeCounter_le (r := r) hn seq t x
              have hne_x : cuEdgeCounter H seq t x ≠ dualMinEdgeCounter n r seq t :=
                fun h ↦ hxnot (mem_dualMinEdges_iff.mpr h)
              omega
            have hS_ge : cuEdgeCounter H seq t x ≤ cuCounter H seq (t + 1) S :=
              (cuEdgeCounter_le_cuCounter H seq t
                (mem_dualCompleteUniform_inc_iff.mpr ⟨hScard, hxS⟩)).trans
                (cuCounter_mono H seq (Nat.le_succ t) S)
            omega
      · simp only [he', ↓reduceIte]
        apply hne_val
        intro heq
        apply he'
        rw [mem_dualMinEdges_iff, heq, hce_p]
    refine ⟨hstep_all, ?_⟩
    apply le_antisymm
    · calc dualMinEdgeCounter n r seq (t + 1)
          ≤ cuEdgeCounter H seq (t + 1) e := dualMinEdgeCounter_le hn seq (t + 1) e
        _ = dualMinEdgeCounter n r seq t + 1 := by
            rw [hstep_all e]; simp only [he_min, ↓reduceIte, hce_p]
    · obtain ⟨e', he'⟩ := exists_eq_dualMinEdgeCounter (r := r) hn seq (t + 1)
      rw [← he']
      change dualMinEdgeCounter n r seq t + 1 ≤ cuEdgeCounter H seq (t + 1) e'
      rw [hstep_all e']
      split_ifs with hmem
      · rw [show cuEdgeCounter H seq t e' = dualMinEdgeCounter n r seq t from
          mem_dualMinEdges_iff.mp hmem]
      · have hle : dualMinEdgeCounter n r seq t ≤ cuEdgeCounter H seq t e' :=
          dualMinEdgeCounter_le (r := r) hn seq t e'
        have hne_p : cuEdgeCounter H seq t e' ≠ dualMinEdgeCounter n r seq t :=
          fun h ↦ hmem (mem_dualMinEdges_iff.mpr h)
        omega
  · -- Case 2: NOT (`e ∈ minedges(t) ∧ |minedges(t)| = r`).
    intro hnot_both
    have hstep_all : ∀ e' : Fin n, cuEdgeCounter H seq (t + 1) e' =
        if e' = e then cuEdgeCounter H seq t e' + 1 else cuEdgeCounter H seq t e' := by
      intro e'
      by_cases he'e : e' = e
      · subst he'e; simp [hce_succ]
      · simp only [he'e, ↓reduceIte]
        by_cases hval : cuEdgeCounter H seq t e' = cuEdgeCounter H seq t e
        · -- Construct `S` of size `r` containing `e'`, not containing `e`, with all `c_x ≤ c_{e'}`.
          let L : Finset (Fin n) := Finset.univ.filter fun x ↦
            cuEdgeCounter H seq t x ≤ cuEdgeCounter H seq t e'
          have hL_ge : r + 1 ≤ L.card := by
            by_cases he_min : e ∈ dualMinEdges n r seq t
            · have hgt : r + 1 ≤ (dualMinEdges n r seq t).card := by
                have hne_r : (dualMinEdges n r seq t).card ≠ r := fun h ↦ hnot_both ⟨he_min, h⟩
                omega
              have hsub : dualMinEdges n r seq t ⊆ L := fun x hx ↦ by
                simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [mem_dualMinEdges_iff.mp hx]
                exact dualMinEdgeCounter_le hn seq t e'
              exact hgt.trans (Finset.card_le_card hsub)
            · have hsub : insert e (dualMinEdges n r seq t) ⊆ L := by
                intro x hx
                simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [Finset.mem_insert] at hx
                rcases hx with rfl | hx
                · exact hval.symm.le
                · rw [mem_dualMinEdges_iff.mp hx]
                  exact dualMinEdgeCounter_le hn seq t e'
              have hcard_ins : (insert e (dualMinEdges n r seq t)).card =
                  (dualMinEdges n r seq t).card + 1 := Finset.card_insert_of_notMem he_min
              have := Finset.card_le_card hsub
              omega
          have he_in_L : e ∈ L := by simp [L, hval]
          have he'_in_L : e' ∈ L := by simp [L]
          have hcard_er : r - 1 ≤ ((L.erase e).erase e').card := by
            have h1 : (L.erase e).card = L.card - 1 := Finset.card_erase_of_mem he_in_L
            have he'_er : e' ∈ L.erase e := Finset.mem_erase.mpr ⟨he'e, he'_in_L⟩
            have h2 : ((L.erase e).erase e').card = (L.erase e).card - 1 :=
              Finset.card_erase_of_mem he'_er
            omega
          obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_er
          have he'_notT : e' ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
          have he_notT : e ∉ T := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTsub h))).1 rfl
          refine hno_inc e' ⟨insert e' T, ?_, Finset.mem_insert_self e' T, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem he'_notT, hTcard]; omega
          · intro hmem
            rw [Finset.mem_insert] at hmem
            rcases hmem with h1 | h2
            · exact he'e h1.symm
            · exact he_notT h2
          · intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hxT
            · exact le_rfl
            · have hxL : x ∈ L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hTsub hxT))
              exact (Finset.mem_filter.mp hxL).2
        · exact hne_val e' hval
    refine ⟨hstep_all, ?_⟩
    -- Some `e_min ∈ dualMinEdges n r seq t` is `≠ e`, so `p(t + 1) = p(t)`.
    have hex_other : ∃ e' ∈ dualMinEdges n r seq t, e' ≠ e := by
      have hcard_er : 0 < ((dualMinEdges n r seq t).erase e).card := by
        by_cases he_m : e ∈ dualMinEdges n r seq t
        · rw [Finset.card_erase_of_mem he_m]; omega
        · rw [Finset.erase_eq_of_notMem he_m]; omega
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hcard_er
      exact ⟨e', Finset.mem_of_mem_erase he', Finset.ne_of_mem_erase he'⟩
    obtain ⟨e', he'_min, he'_ne⟩ := hex_other
    apply le_antisymm
    · calc dualMinEdgeCounter n r seq (t + 1)
          ≤ cuEdgeCounter H seq (t + 1) e' := dualMinEdgeCounter_le hn seq (t + 1) e'
        _ = dualMinEdgeCounter n r seq t := by
            rw [hstep_all e']
            simp only [he'_ne, ↓reduceIte]
            exact mem_dualMinEdges_iff.mp he'_min
    · obtain ⟨x, hx⟩ := exists_eq_dualMinEdgeCounter (r := r) hn seq (t + 1)
      rw [← hx, hstep_all x]
      split_ifs
      · exact (dualMinEdgeCounter_le hn seq t x).trans (Nat.le_succ _)
      · exact dualMinEdgeCounter_le hn seq t x

/-- **Lemma 10 (`\label{lem:complete}`, `main.tex:760–779`)**: specialization of
`dualCompleteUniform_minEdges_and_step` to `K_n' = dualCompleteGraph n` (`n ≥ 2`). -/
theorem dualComplete_minEdges_and_step {n : ℕ} (hn : 2 ≤ n) (seq : List (Fin n)) (t : ℕ) :
    2 ≤ (dualMinEdges n 2 seq t).card ∧
    (∀ ht : t < seq.length,
      let e := seq[t]
      (e ∈ dualMinEdges n 2 seq t ∧ (dualMinEdges n 2 seq t).card = 2 →
        (∀ e' : Fin n, cuEdgeCounter (dualCompleteGraph n) seq (t + 1) e' =
          if e' ∈ dualMinEdges n 2 seq t
          then cuEdgeCounter (dualCompleteGraph n) seq t e' + 1
          else cuEdgeCounter (dualCompleteGraph n) seq t e') ∧
        dualMinEdgeCounter n 2 seq (t + 1) = dualMinEdgeCounter n 2 seq t + 1) ∧
      (¬ (e ∈ dualMinEdges n 2 seq t ∧ (dualMinEdges n 2 seq t).card = 2) →
        (∀ e' : Fin n, cuEdgeCounter (dualCompleteGraph n) seq (t + 1) e' =
          if e' = e
          then cuEdgeCounter (dualCompleteGraph n) seq t e' + 1
          else cuEdgeCounter (dualCompleteGraph n) seq t e') ∧
        dualMinEdgeCounter n 2 seq (t + 1) = dualMinEdgeCounter n 2 seq t)) :=
  dualCompleteUniform_minEdges_and_step le_rfl hn seq t

/-- Exact sum invariant for `K_{n,r}'` (`main.tex:789, 808`):
for `t ≤ seq.length`, `∑_{e : Fin n} c_e(t) = t + (r - 1) * p(t)`. -/
theorem dualCompleteUniform_sum_edgeCounters {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (seq : List (Fin n)) {t : ℕ} (ht : t ≤ seq.length) :
    ∑ e : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e =
      t + (r - 1) * dualMinEdgeCounter n r seq t := by
  have hn : 0 < n := by omega
  have hr1 : 1 ≤ r := by omega
  induction t with
  | zero =>
    have h0 : ∀ e : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq 0 e = 0 := fun e ↦ by
      rw [cuEdgeCounter_eq_inf' _ seq 0 (dualCompleteUniform_inc_nonempty hr1 hrn e)]
      apply le_antisymm
      · obtain ⟨S, hS⟩ := dualCompleteUniform_inc_nonempty hr1 hrn e
        exact (Finset.inf'_le _ hS).trans (by simp)
      · exact Nat.zero_le _
    have hp0 : dualMinEdgeCounter n r seq 0 = 0 := by
      obtain ⟨e, he⟩ := exists_eq_dualMinEdgeCounter (r := r) hn seq 0
      rw [← he, h0 e]
    simp [h0, hp0]
  | succ t ih =>
    have ht_lt : t < seq.length := by omega
    have ih' := ih (Nat.le_of_succ_le ht)
    obtain ⟨_, hstep⟩ := dualCompleteUniform_minEdges_and_step hr hrn seq t
    obtain ⟨hcase1, hcase2⟩ := hstep ht_lt
    by_cases hcond : seq[t] ∈ dualMinEdges n r seq t ∧ (dualMinEdges n r seq t).card = r
    · obtain ⟨hce, hp⟩ := hcase1 hcond
      have hsum : ∑ e' : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq (t + 1) e' =
          (∑ e' : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e') +
            (dualMinEdges n r seq t).card := by
        simp_rw [hce]
        have hite : ∀ e' : Fin n,
            (if e' ∈ dualMinEdges n r seq t
              then cuEdgeCounter (dualCompleteUniform n r) seq t e' + 1
              else cuEdgeCounter (dualCompleteUniform n r) seq t e') =
            cuEdgeCounter (dualCompleteUniform n r) seq t e' +
              if e' ∈ dualMinEdges n r seq t then 1 else 0 := fun e' ↦ by
          split_ifs <;> omega
        simp_rw [hite, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
        congr 1
        simp
      rw [hsum, ih', hcond.2, hp]
      have : r = 1 + (r - 1) := by omega
      rw [mul_add, mul_one]
      omega
    · obtain ⟨hce, hp⟩ := hcase2 hcond
      have hsum : ∑ e' : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq (t + 1) e' =
          (∑ e' : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e') + 1 := by
        simp_rw [hce]
        have hite : ∀ e' : Fin n,
            (if e' = seq[t]
              then cuEdgeCounter (dualCompleteUniform n r) seq t e' + 1
              else cuEdgeCounter (dualCompleteUniform n r) seq t e') =
            cuEdgeCounter (dualCompleteUniform n r) seq t e' +
              if e' = seq[t] then 1 else 0 := fun e' ↦ by
          split_ifs <;> omega
        simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsum, ih', hp]
      omega

/-- Sandwich inequality (`main.tex:789, 808`): for `n ≥ r ≥ 2` and `t ≤ seq.length`,
`(n - r + 1) * p(t) ≤ t ≤ (n - r + 1) * q(t)`. -/
theorem dualCompleteUniform_min_le_avg_le_max {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (seq : List (Fin n)) {t : ℕ} (ht : t ≤ seq.length) :
    (n - r + 1) * dualMinEdgeCounter n r seq t ≤ t ∧
      t ≤ (n - r + 1) * dualMaxEdgeCounter n r seq t := by
  have hn : 0 < n := by omega
  have hsum := dualCompleteUniform_sum_edgeCounters hr hrn seq ht
  have hmin_card := (dualCompleteUniform_minEdges_and_step hr hrn seq t).1
  have hlow : n * dualMinEdgeCounter n r seq t ≤
      ∑ e : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e := by
    calc n * dualMinEdgeCounter n r seq t
        = ∑ _e : Fin n, dualMinEdgeCounter n r seq t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ e : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e :=
          Finset.sum_le_sum fun e _ ↦ dualMinEdgeCounter_le hn seq t e
  set M := dualMinEdges n r seq t
  have hup : ∑ e : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e ≤
      M.card * dualMinEdgeCounter n r seq t + (n - M.card) * dualMaxEdgeCounter n r seq t := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
    have h1 : ∑ e ∈ Finset.univ.filter (· ∈ M),
          cuEdgeCounter (dualCompleteUniform n r) seq t e =
        M.card * dualMinEdgeCounter n r seq t := by
      have hfilt : Finset.univ.filter (· ∈ M) = M := by ext e; simp
      rw [hfilt]
      calc ∑ e ∈ M, cuEdgeCounter (dualCompleteUniform n r) seq t e
          = ∑ _e ∈ M, dualMinEdgeCounter n r seq t :=
            Finset.sum_congr rfl fun e he ↦ mem_dualMinEdges_iff.mp he
        _ = M.card * dualMinEdgeCounter n r seq t := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ e ∈ Finset.univ.filter (· ∉ M),
          cuEdgeCounter (dualCompleteUniform n r) seq t e ≤
        (n - M.card) * dualMaxEdgeCounter n r seq t := by
      have hcard_c : (Finset.univ.filter (· ∉ M)).card = n - M.card := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (· ∈ M)
        have hfilt : Finset.univ.filter (· ∈ M) = M := by ext e; simp
        rw [hfilt, Finset.card_univ, Fintype.card_fin] at hadd
        omega
      calc ∑ e ∈ Finset.univ.filter (· ∉ M), cuEdgeCounter (dualCompleteUniform n r) seq t e
          ≤ ∑ _e ∈ Finset.univ.filter (· ∉ M), dualMaxEdgeCounter n r seq t :=
            Finset.sum_le_sum fun e _ ↦ le_dualMaxEdgeCounter hn seq t e
        _ = (n - M.card) * dualMaxEdgeCounter n r seq t := by
            rw [Finset.sum_const, hcard_c, smul_eq_mul]
    exact add_le_add h1.le h2
  have hp_le_q : dualMinEdgeCounter n r seq t ≤ dualMaxEdgeCounter n r seq t := by
    obtain ⟨e, he⟩ := exists_eq_dualMinEdgeCounter (r := r) hn seq t
    rw [← he]
    exact le_dualMaxEdgeCounter hn seq t e
  have hM_le_n : M.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ M
  have hup2 : M.card * dualMinEdgeCounter n r seq t +
        (n - M.card) * dualMaxEdgeCounter n r seq t ≤
      (r - 1) * dualMinEdgeCounter n r seq t + (n - r + 1) * dualMaxEdgeCounter n r seq t := by
    set d := M.card - (r - 1)
    have hM_eq : M.card = (r - 1) + d := by omega
    have hnr_eq : n - r + 1 = d + (n - M.card) := by omega
    have hmul_le : d * dualMinEdgeCounter n r seq t ≤ d * dualMaxEdgeCounter n r seq t :=
      Nat.mul_le_mul_left d hp_le_q
    calc M.card * dualMinEdgeCounter n r seq t + (n - M.card) * dualMaxEdgeCounter n r seq t
        = ((r - 1) + d) * dualMinEdgeCounter n r seq t +
            (n - M.card) * dualMaxEdgeCounter n r seq t := by rw [hM_eq]
      _ = (r - 1) * dualMinEdgeCounter n r seq t +
            (d * dualMinEdgeCounter n r seq t +
              (n - M.card) * dualMaxEdgeCounter n r seq t) := by rw [add_mul, add_assoc]
      _ ≤ (r - 1) * dualMinEdgeCounter n r seq t +
            (d * dualMaxEdgeCounter n r seq t +
              (n - M.card) * dualMaxEdgeCounter n r seq t) :=
          Nat.add_le_add_left (Nat.add_le_add_right hmul_le _) _
      _ = (r - 1) * dualMinEdgeCounter n r seq t +
            (n - r + 1) * dualMaxEdgeCounter n r seq t := by rw [← add_mul, ← hnr_eq]
  constructor
  · have hlow2 : ((n - r + 1) + (r - 1)) * dualMinEdgeCounter n r seq t ≤
        ∑ e : Fin n, cuEdgeCounter (dualCompleteUniform n r) seq t e := by
      rwa [show (n - r + 1) + (r - 1) = n by omega]
    rw [add_mul] at hlow2
    omega
  · omega

/-- **Pairwise edge-counter difference bound (`main.tex:791–796`)**:
for any two edges `e₁, e₂ : Fin n`, `L ≤ seq.length`, and `M > 0`, if `c_{e₁}(t₀) ≥ c_{e₂}(t₀) + M`
for some `t₀ ≤ L`, then `∃ t ≤ L, |o_{e₁}(t) - t/n| ≥ M/4 ∨ |o_{e₂}(t) - t/n| ≥ M/4`. -/
theorem dualCompleteUniform_diff_implies_occ {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (seq : List (Fin n)) {L : ℕ} (hL : L ≤ seq.length) (e₁ e₂ : Fin n) {M : ℝ} (hM : 0 < M)
    (hdiff : ∃ t ≤ L,
      (cuEdgeCounter (dualCompleteUniform n r) seq t e₂ : ℝ) + M ≤
        (cuEdgeCounter (dualCompleteUniform n r) seq t e₁ : ℝ)) :
    ∃ t ≤ L,
      M / 4 ≤ |(occCount seq t e₁ : ℝ) - (t : ℝ) / (n : ℝ)| ∨
      M / 4 ≤ |(occCount seq t e₂ : ℝ) - (t : ℝ) / (n : ℝ)| := by
  classical
  set H := dualCompleteUniform n r
  have hn : 0 < n := by omega
  have hr1 : 1 ≤ r := by omega
  obtain ⟨t₀, ht₀L, hgap⟩ := hdiff
  have hlt_t₀ : cuEdgeCounter H seq t₀ e₂ < cuEdgeCounter H seq t₀ e₁ := by
    by_contra hle; push Not at hle
    have : (cuEdgeCounter H seq t₀ e₁ : ℝ) ≤ (cuEdgeCounter H seq t₀ e₂ : ℝ) := by
      exact_mod_cast hle
    linarith
  let T_le : Finset ℕ := (Finset.range (t₀ + 1)).filter fun t ↦
    cuEdgeCounter H seq t e₁ ≤ cuEdgeCounter H seq t e₂
  have h0_mem : 0 ∈ T_le := by
    simp only [T_le, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ t₀, ?_⟩
    have h0 : ∀ e : Fin n, cuEdgeCounter H seq 0 e = 0 := fun e ↦ by
      rw [cuEdgeCounter_eq_inf' H seq 0 (dualCompleteUniform_inc_nonempty hr1 hrn e)]
      apply le_antisymm
      · obtain ⟨S, hS⟩ := dualCompleteUniform_inc_nonempty hr1 hrn e
        exact (Finset.inf'_le _ hS).trans (by simp)
      · exact Nat.zero_le _
    rw [h0 e₁, h0 e₂]
  let t' := T_le.max' ⟨0, h0_mem⟩
  have ht'_mem : t' ∈ T_le := Finset.max'_mem T_le ⟨0, h0_mem⟩
  have ht'_le_t₀ : t' ≤ t₀ :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht'_mem).1)
  have ht'_le : cuEdgeCounter H seq t' e₁ ≤ cuEdgeCounter H seq t' e₂ :=
    (Finset.mem_filter.mp ht'_mem).2
  have hgt_after : ∀ s, t' < s → s ≤ t₀ →
      cuEdgeCounter H seq s e₂ < cuEdgeCounter H seq s e₁ := by
    intro s hs1 hs2
    by_contra hle; push Not at hle
    have hmem : s ∈ T_le :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs2), hle⟩
    have := Finset.le_max' T_le s hmem
    omega
  -- On `[t', t₀]`, `c_{e₁}` only increments when `seq[s] = e₁`, and `c_{e₂}` always increments
  -- whenever `seq[s] = e₂`.
  have hstep_e₁ : ∀ k, t' + k ≤ t₀ →
      cuEdgeCounter H seq (t' + k) e₁ + occCount seq t' e₁ ≤
        cuEdgeCounter H seq t' e₁ + occCount seq (t' + k) e₁ := by
    intro k
    induction k with
    | zero => intro _; rw [add_zero]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set s := t' + k
      have hs_len : s < seq.length := by omega
      have hs_gt : cuEdgeCounter H seq (s + 1) e₂ < cuEdgeCounter H seq (s + 1) e₁ :=
        hgt_after (s + 1) (by omega) (by omega)
      obtain ⟨_, hstep⟩ := dualCompleteUniform_minEdges_and_step hr hrn seq s
      obtain ⟨hcase1, hcase2⟩ := hstep hs_len
      change cuEdgeCounter H seq (s + 1) e₁ + occCount seq t' e₁ ≤
        cuEdgeCounter H seq t' e₁ + occCount seq (s + 1) e₁
      by_cases hcond : seq[s] ∈ dualMinEdges n r seq s ∧ (dualMinEdges n r seq s).card = r
      · obtain ⟨hce, _⟩ := hcase1 hcond
        have hce' : ∀ e' : Fin n, cuEdgeCounter H seq (s + 1) e' =
            if e' ∈ dualMinEdges n r seq s then cuEdgeCounter H seq s e' + 1
            else cuEdgeCounter H seq s e' := hce
        have he₁_not : e₁ ∉ dualMinEdges n r seq s := by
          intro he₁_m
          have h1 := hce' e₁
          have h2 := hce' e₂
          simp only [he₁_m, ↓reduceIte] at h1
          rw [show cuEdgeCounter H seq s e₁ = dualMinEdgeCounter n r seq s from
            mem_dualMinEdges_iff.mp he₁_m] at h1
          by_cases he₂_m : e₂ ∈ dualMinEdges n r seq s
          · simp only [he₂_m, ↓reduceIte] at h2
            rw [show cuEdgeCounter H seq s e₂ = dualMinEdgeCounter n r seq s from
              mem_dualMinEdges_iff.mp he₂_m] at h2
            omega
          · simp only [he₂_m, ↓reduceIte] at h2
            have hle_e₂ : dualMinEdgeCounter n r seq s ≤ cuEdgeCounter H seq s e₂ :=
              dualMinEdgeCounter_le (r := r) hn seq s e₂
            have hne_e₂ : cuEdgeCounter H seq s e₂ ≠ dualMinEdgeCounter n r seq s :=
              fun h ↦ he₂_m (mem_dualMinEdges_iff.mpr h)
            omega
        rw [hce' e₁]
        simp only [he₁_not, ↓reduceIte]
        have hocc_mono : occCount seq s e₁ ≤ occCount seq (s + 1) e₁ := by
          by_cases h : seq[s] = e₁
          · rw [occCount_succ_of_eq seq hs_len h]; omega
          · rw [occCount_succ_of_ne seq hs_len h]
        omega
      · obtain ⟨hce, _⟩ := hcase2 hcond
        have hce' : ∀ e' : Fin n, cuEdgeCounter H seq (s + 1) e' =
            if e' = seq[s] then cuEdgeCounter H seq s e' + 1
            else cuEdgeCounter H seq s e' := hce
        rw [hce' e₁]
        by_cases h : e₁ = seq[s]
        · rw [occCount_succ_of_eq seq hs_len h.symm]
          have hite : (if e₁ = seq[s] then cuEdgeCounter H seq s e₁ + 1
              else cuEdgeCounter H seq s e₁) = cuEdgeCounter H seq s e₁ + 1 :=
            ite_eq_left h
          rw [hite]
          omega
        · rw [occCount_succ_of_ne seq hs_len (Ne.symm h)]
          simp only [h, ↓reduceIte]
          omega
  have hstep_e₂ : ∀ k, t' + k ≤ t₀ →
      cuEdgeCounter H seq t' e₂ + occCount seq (t' + k) e₂ ≤
        cuEdgeCounter H seq (t' + k) e₂ + occCount seq t' e₂ := by
    intro k
    induction k with
    | zero => intro _; rw [add_zero]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set s := t' + k
      have hs_len : s < seq.length := by omega
      obtain ⟨_, hstep⟩ := dualCompleteUniform_minEdges_and_step hr hrn seq s
      obtain ⟨hcase1, hcase2⟩ := hstep hs_len
      change cuEdgeCounter H seq t' e₂ + occCount seq (s + 1) e₂ ≤
        cuEdgeCounter H seq (s + 1) e₂ + occCount seq t' e₂
      by_cases hcond : seq[s] ∈ dualMinEdges n r seq s ∧ (dualMinEdges n r seq s).card = r
      · obtain ⟨hce, _⟩ := hcase1 hcond
        have hce' : cuEdgeCounter H seq (s + 1) e₂ =
            if e₂ ∈ dualMinEdges n r seq s then cuEdgeCounter H seq s e₂ + 1
            else cuEdgeCounter H seq s e₂ := hce e₂
        rw [hce']
        by_cases h : seq[s] = e₂
        · have hm2 : e₂ ∈ dualMinEdges n r seq s := h ▸ hcond.1
          simp only [hm2, ↓reduceIte]
          rw [occCount_succ_of_eq seq hs_len h]; omega
        · rw [occCount_succ_of_ne seq hs_len h]
          split_ifs <;> omega
      · obtain ⟨hce, _⟩ := hcase2 hcond
        have hce' : cuEdgeCounter H seq (s + 1) e₂ =
            if e₂ = seq[s] then cuEdgeCounter H seq s e₂ + 1
            else cuEdgeCounter H seq s e₂ := hce e₂
        rw [hce']
        by_cases h : seq[s] = e₂
        · rw [occCount_succ_of_eq seq hs_len h]
          have hite : (if e₂ = seq[s] then cuEdgeCounter H seq s e₂ + 1
              else cuEdgeCounter H seq s e₂) = cuEdgeCounter H seq s e₂ + 1 := by
            split_ifs
            · rfl
            · exact False.elim (‹e₂ ≠ seq[s]› h.symm)
          rw [hite]
          omega
        · rw [occCount_succ_of_ne seq hs_len h]
          simp only [Ne.symm h, ↓reduceIte]
          omega
  have h1_nat := hstep_e₁ (t₀ - t') (by omega)
  have h2_nat := hstep_e₂ (t₀ - t') (by omega)
  rw [Nat.add_sub_of_le ht'_le_t₀] at h1_nat h2_nat
  have h1 : (cuEdgeCounter H seq t₀ e₁ : ℝ) + (occCount seq t' e₁ : ℝ) ≤
      (cuEdgeCounter H seq t' e₁ : ℝ) + (occCount seq t₀ e₁ : ℝ) := by exact_mod_cast h1_nat
  have h2 : (cuEdgeCounter H seq t' e₂ : ℝ) + (occCount seq t₀ e₂ : ℝ) ≤
      (cuEdgeCounter H seq t₀ e₂ : ℝ) + (occCount seq t' e₂ : ℝ) := by exact_mod_cast h2_nat
  have h3 : (cuEdgeCounter H seq t' e₁ : ℝ) ≤ (cuEdgeCounter H seq t' e₂ : ℝ) := by
    exact_mod_cast ht'_le
  have hsum4 : M ≤
      |(occCount seq t₀ e₁ : ℝ) - (t₀ : ℝ) / (n : ℝ)| +
      |(occCount seq t' e₁ : ℝ) - (t' : ℝ) / (n : ℝ)| +
      |(occCount seq t' e₂ : ℝ) - (t' : ℝ) / (n : ℝ)| +
      |(occCount seq t₀ e₂ : ℝ) - (t₀ : ℝ) / (n : ℝ)| := by
    have ha := le_abs_self ((occCount seq t₀ e₁ : ℝ) - (t₀ : ℝ) / (n : ℝ))
    have hb := neg_le_abs ((occCount seq t' e₁ : ℝ) - (t' : ℝ) / (n : ℝ))
    have hc := le_abs_self ((occCount seq t' e₂ : ℝ) - (t' : ℝ) / (n : ℝ))
    have hd := neg_le_abs ((occCount seq t₀ e₂ : ℝ) - (t₀ : ℝ) / (n : ℝ))
    linarith
  by_contra hnot
  push Not at hnot
  have h0 := hnot t₀ ht₀L
  have h' := hnot t' (ht'_le_t₀.trans ht₀L)
  linarith

/-- Exponential decay of `P_unif(q(Nn) - p(Nn) ≥ δ * N)` on `K_{n,r}'`. -/
theorem dualCompleteUniform_spread_exp_decay {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) :
    uniformModelProb (dualCompleteUniform n r) N (fun seq ↦
        δ * (N : ℝ) ≤
          (dualMaxEdgeCounter n r seq (N * (dualCompleteUniform n r).edges.card) : ℝ) -
            (dualMinEdgeCounter n r seq (N * (dualCompleteUniform n r).edges.card) : ℝ)) ≤
      (2 * (n : ℝ)) * Real.exp (-(2 * (δ / 4) ^ 2 / (n : ℝ)) * (N : ℝ)) := by
  classical
  set H := dualCompleteUniform n r
  have hn : 0 < n := by omega
  have hcardE : H.edges.card = n := by
    rw [dualCompleteUniform_edges, Finset.card_univ, Fintype.card_fin]
  have hm_pos : 0 < H.edges.card := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmono : uniformModelProb H N (fun seq ↦
        δ * (N : ℝ) ≤ (dualMaxEdgeCounter n r seq (N * H.edges.card) : ℝ) -
          (dualMinEdgeCounter n r seq (N * H.edges.card) : ℝ)) ≤
      finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦
        ∃ e ∈ (Finset.univ : Finset (Fin n)), ∃ t ≤ N * H.edges.card,
          ((δ / 4) * Real.sqrt N) * Real.sqrt N ≤
            |(occCount (seqToList s) t e : ℝ) - (t : ℝ) / (H.edges.card : ℝ)|) := by
    rw [uniformModelProb_eq_finsetProb]
    refine finsetProb_mono _ fun s _ hsp ↦ ?_
    obtain ⟨e₁, he₁⟩ := exists_eq_dualMaxEdgeCounter (r := r) hn (seqToList s) (N * H.edges.card)
    obtain ⟨e₂, he₂⟩ := exists_eq_dualMinEdgeCounter (r := r) hn (seqToList s) (N * H.edges.card)
    have hdiff : ∃ t ≤ N * H.edges.card,
        (cuEdgeCounter H (seqToList s) t e₂ : ℝ) + δ * (N : ℝ) ≤
          (cuEdgeCounter H (seqToList s) t e₁ : ℝ) :=
      ⟨N * H.edges.card, le_rfl, by rw [he₁, he₂]; linarith⟩
    have hlen : N * H.edges.card ≤ (seqToList s).length := by simp
    obtain ⟨t, ht, hor⟩ := dualCompleteUniform_diff_implies_occ hr hrn (seqToList s) hlen e₁ e₂
      (mul_pos hδ hNpos) hdiff
    have hsq : ((δ / 4) * Real.sqrt N) * Real.sqrt N = δ * (N : ℝ) / 4 := by
      rw [mul_assoc, Real.mul_self_sqrt hNpos.le]; ring
    have hcardE_r : (H.edges.card : ℝ) = (n : ℝ) := by exact_mod_cast hcardE
    rw [hsq]
    rcases hor with h1 | h2
    · exact ⟨e₁, Finset.mem_univ e₁, t, ht, by rwa [hcardE_r]⟩
    · exact ⟨e₂, Finset.mem_univ e₂, t, ht, by rwa [hcardE_r]⟩
  refine hmono.trans ((finsetProb_exists_le _ Finset.univ _).trans ?_)
  calc ∑ e : Fin n, finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦
          ∃ t ≤ N * H.edges.card, ((δ / 4) * Real.sqrt N) * Real.sqrt N ≤
            |(occCount (seqToList s) t e : ℝ) - (t : ℝ) / (H.edges.card : ℝ)|)
      ≤ ∑ _e : Fin n, 2 * Real.exp (-(2 * (δ / 4) ^ 2 / (n : ℝ)) * (N : ℝ)) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have hdh := doob_hoeffding_uniformModel H hm_pos hN
          (by rw [dualCompleteUniform_edges]; exact Finset.mem_univ e)
          (mul_pos (div_pos hδ (by norm_num : (0 : ℝ) < 4)) (Real.sqrt_pos.mpr hNpos))
        rw [uniformModelProb_eq_finsetProb] at hdh
        have hexp : -(2 * ((δ / 4) * Real.sqrt N) ^ 2 / (H.edges.card : ℝ)) =
            -(2 * (δ / 4) ^ 2 / (n : ℝ)) * (N : ℝ) := by
          rw [hcardE, mul_pow, Real.sq_sqrt hNpos.le]; ring
        rwa [hexp] at hdh
    _ = (2 * (n : ℝ)) * Real.exp (-(2 * (δ / 4) ^ 2 / (n : ℝ)) * (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Generalized Theorem 4 (`main.tex:808–810`) in the `N`-uniform model** on `K_{n,r}'`
(`n ≥ r ≥ 2`):
1. For every vertex `S ∈ V(K_{n,r}')`, `c_S^{(N)} / N → n / (n - r + 1)` in probability;
2. For every edge `e : Fin n`, `0 < o_e^{(N)}` and `|R_e^{(N)} - (r - 1) / (n - r + 1)| < ε`
   with probability `→ 1` as `N → ∞`. -/
theorem dualCompleteUniform_counter_and_relError_uniform {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ S ∈ (dualCompleteUniform n r).verts,
      Tendsto (fun N ↦ uniformModelProb (dualCompleteUniform n r) N (fun seq ↦
          ε ≤ |(cuCounter (dualCompleteUniform n r) seq
              (N * (dualCompleteUniform n r).edges.card) S : ℝ) / (N : ℝ) -
            (n : ℝ) / ((n - r + 1 : ℕ) : ℝ)|))
        atTop (𝓝 0)) ∧
    (∀ e : Fin n,
      Tendsto (fun N ↦ uniformModelProb (dualCompleteUniform n r) N (fun seq ↦
          occCount seq (N * (dualCompleteUniform n r).edges.card) e = 0 ∨
          ε ≤ |relError (dualCompleteUniform n r) seq
              (N * (dualCompleteUniform n r).edges.card) e -
            ((r - 1 : ℕ) : ℝ) / ((n - r + 1 : ℕ) : ℝ)|))
        atTop (𝓝 0)) := by
  set H := dualCompleteUniform n r
  have hn : 0 < n := by omega
  have hr1 : 1 ≤ r := by omega
  have hcardE : H.edges.card = n := by
    rw [dualCompleteUniform_edges, Finset.card_univ, Fintype.card_fin]
  have hm_pos : 0 < H.edges.card := by omega
  have hden_pos : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r + 1)
  have hnr : ((n - r + 1 : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : (n - r + 1) + (r - 1) = n)
  set c_star : ℝ := (n : ℝ) / ((n - r + 1 : ℕ) : ℝ)
  have hc_ge1 : 1 ≤ c_star := by
    dsimp only [c_star]
    rw [one_le_div hden_pos]
    exact_mod_cast (by omega : n - r + 1 ≤ n)
  have hspread_tend : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun N ↦ uniformModelProb H N (fun seq ↦
          δ * (N : ℝ) ≤ (dualMaxEdgeCounter n r seq (N * H.edges.card) : ℝ) -
            (dualMinEdgeCounter n r seq (N * H.edges.card) : ℝ))) atTop (𝓝 0) := by
    intro δ hδ
    have hle : ∀ᶠ N in atTop,
        uniformModelProb H N (fun seq ↦
          δ * (N : ℝ) ≤ (dualMaxEdgeCounter n r seq (N * H.edges.card) : ℝ) -
            (dualMinEdgeCounter n r seq (N * H.edges.card) : ℝ)) ≤
        (2 * (n : ℝ)) * Real.exp (-(2 * (δ / 4) ^ 2 / (n : ℝ)) * (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact dualCompleteUniform_spread_exp_decay hr hrn hδ hN
    have hc_neg : -(2 * (δ / 4) ^ 2 / (n : ℝ)) < 0 :=
      neg_neg_of_pos (div_pos (by positivity) (by exact_mod_cast hn))
    have h0 : Tendsto (fun N : ℕ ↦
        (2 * (n : ℝ)) * Real.exp (-(2 * (δ / 4) ^ 2 / (n : ℝ)) * (N : ℝ))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun N : ℕ ↦
          Real.exp (-(2 * (δ / 4) ^ 2 / (n : ℝ)) * (N : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg hc_neg tendsto_natCast_atTop_atTop)
      simpa only [mul_zero] using hexp.const_mul (2 * (n : ℝ))
    exact squeeze_zero' (Eventually.of_forall fun N ↦ uniformModelProb_nonneg H N _) hle h0
  -- Key sandwich: for any `x` with `p(Nn) ≤ x ≤ q(Nn)`, `|x - N * c_star| ≤ q(Nn) - p(Nn)`.
  have hsand : ∀ {N : ℕ} (s : UniformSeq H.edges N) (x : ℕ),
      dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) ≤ x →
      x ≤ dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) →
      |(x : ℝ) - (N : ℝ) * c_star| ≤
        (dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) -
          (dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) := by
    intro N s x hlo hhi
    have hlen : N * H.edges.card ≤ (seqToList s).length := by simp
    obtain ⟨hp_le, hq_ge⟩ := dualCompleteUniform_min_le_avg_le_max hr hrn (seqToList s) hlen
    have hp_r : (dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) ≤
        (N : ℝ) * c_star := by
      have h1 : (((n - r + 1 : ℕ) : ℝ)) *
          (dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) ≤
          (N : ℝ) * (n : ℝ) := by
        have h1' :
            (((n - r + 1) * dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℕ) : ℝ) ≤
              ((N * H.edges.card : ℕ) : ℝ) := by exact_mod_cast hp_le
        have hNcard : ((N * H.edges.card : ℕ) : ℝ) = (N : ℝ) * (n : ℝ) := by
          rw [Nat.cast_mul, hcardE]
        rw [hNcard, Nat.cast_mul] at h1'
        exact h1'
      dsimp only [c_star]
      rw [← mul_div_assoc, le_div_iff₀ hden_pos]
      linarith
    have hq_r : (N : ℝ) * c_star ≤
        (dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) := by
      have h1 : (N : ℝ) * (n : ℝ) ≤
          (((n - r + 1 : ℕ) : ℝ)) *
            (dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) := by
        have h1' : ((N * H.edges.card : ℕ) : ℝ) ≤
            (((n - r + 1) * dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℕ) : ℝ) := by
          exact_mod_cast hq_ge
        have hNcard : ((N * H.edges.card : ℕ) : ℝ) = (N : ℝ) * (n : ℝ) := by
          rw [Nat.cast_mul, hcardE]
        rw [hNcard, Nat.cast_mul] at h1'
        exact h1'
      dsimp only [c_star]
      rw [← mul_div_assoc, div_le_iff₀ hden_pos]
      linarith
    have hx_lo : (dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast hlo
    have hx_hi : (x : ℝ) ≤ (dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) := by
      exact_mod_cast hhi
    rw [abs_le]
    constructor <;> linarith
  constructor
  · -- Part 1: vertex counters `c_S^{(N)} / N → c_star`.
    intro S hS
    have hScard : S.card = r := mem_dualCompleteUniform_verts_iff.mp hS
    refine squeeze_zero' (Eventually.of_forall fun N ↦ uniformModelProb_nonneg H N _) ?_
      (hspread_tend hε)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb]
    refine finsetProb_mono _ fun s _ hdev ↦ ?_
    obtain ⟨hlo, hhi⟩ := dualMinEdgeCounter_le_vertex_le_max hr1 hrn (seqToList s)
      (N * H.edges.card) hScard
    have h1 := hsand s (cuCounter H (seqToList s) (N * H.edges.card) S) hlo hhi
    have hmul : ε * (N : ℝ) ≤
        |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) / (N : ℝ) - c_star| * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hdev hNpos.le
    have habs :
        |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) / (N : ℝ) - c_star| * (N : ℝ) =
        |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) - (N : ℝ) * c_star| := by
      calc _ = |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) / (N : ℝ) - c_star| *
                |(N : ℝ)| := by rw [abs_of_pos hNpos]
        _ = |((cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) / (N : ℝ) - c_star) *
                (N : ℝ)| := (abs_mul _ _).symm
        _ = |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) - (N : ℝ) * c_star| := by
            rw [sub_mul, div_mul_cancel₀ _ hNpos.ne', mul_comm c_star (N : ℝ)]
    linarith
  · -- Part 2: edge relative errors `R_e^{(N)} → (r - 1) / (n - r + 1) = c_star - 1`.
    intro e
    set δ : ℝ := min (1 / 2) (ε / (2 * (c_star + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : δ * (c_star + 1) ≤ ε / 2 := by
      have hle : δ ≤ ε / (2 * (c_star + 1)) := min_le_right _ _
      have hpos : 0 < 2 * (c_star + 1) := by linarith
      have := (le_div_iff₀ hpos).mp hle
      linarith
    have htend_o : Tendsto (fun N ↦ uniformModelProb H N (fun seq ↦
        δ * (N : ℝ) ≤ |(occCount seq (N * H.edges.card) e : ℝ) - (N : ℝ)|)) atTop (𝓝 0) := by
      have hle : ∀ᶠ N in atTop,
          uniformModelProb H N (fun seq ↦
            δ * (N : ℝ) ≤ |(occCount seq (N * H.edges.card) e : ℝ) - (N : ℝ)|) ≤
          2 * Real.exp (-(2 * δ ^ 2 / (n : ℝ)) * (N : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
        have hmono : uniformModelProb H N (fun seq ↦
              δ * (N : ℝ) ≤ |(occCount seq (N * H.edges.card) e : ℝ) - (N : ℝ)|) ≤
            uniformModelProb H N (fun seq ↦ ∃ t ≤ N * H.edges.card,
              (δ * Real.sqrt N) * Real.sqrt N ≤
                |(occCount seq t e : ℝ) - (t : ℝ) / (H.edges.card : ℝ)|) := by
          rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb]
          refine finsetProb_mono _ fun s _ h ↦ ⟨N * H.edges.card, le_rfl, ?_⟩
          have hsq : (δ * Real.sqrt N) * Real.sqrt N = δ * (N : ℝ) := by
            rw [mul_assoc, Real.mul_self_sqrt hNpos.le]
          have hdiv : ((N * H.edges.card : ℕ) : ℝ) / (H.edges.card : ℝ) = (N : ℝ) := by
            rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hm_pos.ne')]
          rwa [hsq, hdiv]
        have hdh := doob_hoeffding_uniformModel H hm_pos hN
          (by rw [dualCompleteUniform_edges]; exact Finset.mem_univ e)
          (mul_pos hδ_pos (Real.sqrt_pos.mpr hNpos))
        have hexp : -(2 * (δ * Real.sqrt N) ^ 2 / (H.edges.card : ℝ)) =
            -(2 * δ ^ 2 / (n : ℝ)) * (N : ℝ) := by
          rw [hcardE, mul_pow, Real.sq_sqrt hNpos.le]; ring
        rw [hexp] at hdh
        exact hmono.trans hdh
      have hc_neg : -(2 * δ ^ 2 / (n : ℝ)) < 0 :=
        neg_neg_of_pos (div_pos (by positivity) (by exact_mod_cast hn))
      have h0 : Tendsto (fun N : ℕ ↦ 2 * Real.exp (-(2 * δ ^ 2 / (n : ℝ)) * (N : ℝ)))
          atTop (𝓝 0) := by
        have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(2 * δ ^ 2 / (n : ℝ)) * (N : ℝ)))
            atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg hc_neg tendsto_natCast_atTop_atTop)
        simpa only [mul_zero] using hexp.const_mul 2
      exact squeeze_zero' (Eventually.of_forall fun N ↦ uniformModelProb_nonneg H N _) hle h0
    have hsum_tend : Tendsto (fun N ↦
        uniformModelProb H N (fun seq ↦
          δ * (N : ℝ) ≤ (dualMaxEdgeCounter n r seq (N * H.edges.card) : ℝ) -
            (dualMinEdgeCounter n r seq (N * H.edges.card) : ℝ)) +
        uniformModelProb H N (fun seq ↦
          δ * (N : ℝ) ≤ |(occCount seq (N * H.edges.card) e : ℝ) - (N : ℝ)|))
        atTop (𝓝 0) := by
      simpa only [add_zero] using (hspread_tend hδ_pos).add htend_o
    refine squeeze_zero' (Eventually.of_forall fun N ↦ uniformModelProb_nonneg H N _) ?_ hsum_tend
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb,
      uniformModelProb_eq_finsetProb]
    refine (finsetProb_mono _ fun s _ hbad ↦ ?_).trans (finsetProb_or_le _ _ _)
    by_contra hgood
    push Not at hgood
    rcases hgood with ⟨hsp, hoc⟩
    have hce_dev : |(cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) - (N : ℝ) * c_star| <
        δ * (N : ℝ) :=
      (hsand s (cuEdgeCounter H (seqToList s) (N * H.edges.card) e)
        (dualMinEdgeCounter_le hn _ _ e) (le_dualMaxEdgeCounter hn _ _ e)).trans_lt hsp
    have ho_lo : (1 / 2) * (N : ℝ) < (occCount (seqToList s) (N * H.edges.card) e : ℝ) := by
      have := (abs_lt.mp hoc).1; nlinarith
    have ho_pos : (0 : ℝ) < (occCount (seqToList s) (N * H.edges.card) e : ℝ) := by linarith
    rcases hbad with hzero | hrel
    · rw [hzero, Nat.cast_zero] at ho_pos; exact lt_irrefl 0 ho_pos
    · have htarget : ((r - 1 : ℕ) : ℝ) / ((n - r + 1 : ℕ) : ℝ) = c_star - 1 := by
        dsimp only [c_star]
        field_simp [hden_pos.ne']
        linarith
      rw [htarget, relError_eq_div] at hrel
      set ce : ℝ := (cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ)
      set oe : ℝ := (occCount (seqToList s) (N * H.edges.card) e : ℝ)
      have hdiff_eq : (ce - oe) / oe - (c_star - 1) = (ce - c_star * oe) / oe := by
        field_simp [ho_pos.ne']; ring
      rw [hdiff_eq, abs_div, abs_of_pos ho_pos, le_div_iff₀ ho_pos] at hrel
      have hnum : |ce - c_star * oe| < (δ * (c_star + 1)) * (N : ℝ) := by
        have htri : |ce - c_star * oe| ≤ |ce - (N : ℝ) * c_star| + c_star * |oe - (N : ℝ)| := by
          have heq : ce - c_star * oe = (ce - (N : ℝ) * c_star) - c_star * (oe - (N : ℝ)) := by
            ring
          rw [heq]
          calc |(ce - (N : ℝ) * c_star) - c_star * (oe - (N : ℝ))|
              ≤ |ce - (N : ℝ) * c_star| + |c_star * (oe - (N : ℝ))| := abs_sub _ _
            _ = |ce - (N : ℝ) * c_star| + c_star * |oe - (N : ℝ)| := by
                rw [abs_mul, abs_of_pos (by linarith : 0 < c_star)]
        have hc_pos : 0 < c_star := by linarith
        nlinarith
      nlinarith

/-- **Generalized Theorem 4 (`main.tex:808–810`) in the `N`-balanced model** on `K_{n,r}'`
(`n ≥ r ≥ 2`). -/
theorem dualCompleteUniform_counter_and_relError_balanced {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ S ∈ (dualCompleteUniform n r).verts,
      Tendsto (fun N ↦ balancedModelProb (dualCompleteUniform n r) N (fun seq ↦
          ε ≤ |(cuCounter (dualCompleteUniform n r) seq
              (N * (dualCompleteUniform n r).edges.card) S : ℝ) / (N : ℝ) -
            (n : ℝ) / ((n - r + 1 : ℕ) : ℝ)|))
        atTop (𝓝 0)) ∧
    (∀ e : Fin n,
      Tendsto (fun N ↦ balancedModelProb (dualCompleteUniform n r) N (fun seq ↦
          ε ≤ |relError (dualCompleteUniform n r) seq
              (N * (dualCompleteUniform n r).edges.card) e -
            ((r - 1 : ℕ) : ℝ) / ((n - r + 1 : ℕ) : ℝ)|))
        atTop (𝓝 0)) := by
  set H := dualCompleteUniform n r
  have hn : 0 < n := by omega
  have hr1 : 1 ≤ r := by omega
  have hcardE : H.edges.card = n := by
    rw [dualCompleteUniform_edges, Finset.card_univ, Fintype.card_fin]
  have hm_pos : 0 < H.edges.card := by omega
  have hden_pos : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r + 1)
  have hnr : ((n - r + 1 : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : (n - r + 1) + (r - 1) = n)
  set c_star : ℝ := (n : ℝ) / ((n - r + 1 : ℕ) : ℝ)
  have hspread_bal : Tendsto (fun N ↦ balancedModelProb H N (fun seq ↦
      ε * (N : ℝ) ≤ (dualMaxEdgeCounter n r seq (N * H.edges.card) : ℝ) -
        (dualMinEdgeCounter n r seq (N * H.edges.card) : ℝ))) atTop (𝓝 0) :=
    tendsto_balanced_of_exp_decay_uniform H hm_pos
      (fun N seq ↦ ε * (N : ℝ) ≤ (dualMaxEdgeCounter n r seq (N * H.edges.card) : ℝ) -
        (dualMinEdgeCounter n r seq (N * H.edges.card) : ℝ))
      (a := 2 * (n : ℝ)) (b := 2 * (ε / 4) ^ 2 / (n : ℝ))
      (div_pos (by positivity) (by exact_mod_cast hn))
      fun N hN ↦ dualCompleteUniform_spread_exp_decay hr hrn hε hN
  have hsand : ∀ {N : ℕ} (s : UniformSeq H.edges N) (x : ℕ),
      dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) ≤ x →
      x ≤ dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) →
      |(x : ℝ) - (N : ℝ) * c_star| ≤
        (dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) -
          (dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) := by
    intro N s x hlo hhi
    have hlen : N * H.edges.card ≤ (seqToList s).length := by simp
    obtain ⟨hp_le, hq_ge⟩ := dualCompleteUniform_min_le_avg_le_max hr hrn (seqToList s) hlen
    have hp_r : (dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) ≤
        (N : ℝ) * c_star := by
      have h1' : (((n - r + 1) * dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℕ) : ℝ) ≤
          ((N * H.edges.card : ℕ) : ℝ) := by exact_mod_cast hp_le
      have hNcard : ((N * H.edges.card : ℕ) : ℝ) = (N : ℝ) * (n : ℝ) := by
        rw [Nat.cast_mul, hcardE]
      rw [hNcard, Nat.cast_mul] at h1'
      dsimp only [c_star]; rw [← mul_div_assoc, le_div_iff₀ hden_pos]; linarith
    have hq_r : (N : ℝ) * c_star ≤
        (dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) := by
      have h1' : ((N * H.edges.card : ℕ) : ℝ) ≤
          (((n - r + 1) * dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℕ) : ℝ) := by
        exact_mod_cast hq_ge
      have hNcard : ((N * H.edges.card : ℕ) : ℝ) = (N : ℝ) * (n : ℝ) := by
        rw [Nat.cast_mul, hcardE]
      rw [hNcard, Nat.cast_mul] at h1'
      dsimp only [c_star]; rw [← mul_div_assoc, div_le_iff₀ hden_pos]; linarith
    have hx_lo : (dualMinEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast hlo
    have hx_hi : (x : ℝ) ≤ (dualMaxEdgeCounter n r (seqToList s) (N * H.edges.card) : ℝ) := by
      exact_mod_cast hhi
    rw [abs_le]; constructor <;> linarith
  constructor
  · intro S hS
    have hScard : S.card = r := mem_dualCompleteUniform_verts_iff.mp hS
    refine squeeze_zero' (Eventually.of_forall fun N ↦ balancedModelProb_nonneg H N _) ?_
      hspread_bal
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [balancedModelProb_eq_finsetProb, balancedModelProb_eq_finsetProb]
    refine finsetProb_mono _ fun s _ hdev ↦ ?_
    obtain ⟨hlo, hhi⟩ := dualMinEdgeCounter_le_vertex_le_max hr1 hrn (seqToList s)
      (N * H.edges.card) hScard
    have h1 := hsand s (cuCounter H (seqToList s) (N * H.edges.card) S) hlo hhi
    have hmul : ε * (N : ℝ) ≤
        |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) / (N : ℝ) - c_star| * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hdev hNpos.le
    have habs :
        |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) / (N : ℝ) - c_star| * (N : ℝ) =
        |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) - (N : ℝ) * c_star| := by
      calc _ = |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) / (N : ℝ) - c_star| *
                |(N : ℝ)| := by rw [abs_of_pos hNpos]
        _ = |((cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) / (N : ℝ) - c_star) *
                (N : ℝ)| := (abs_mul _ _).symm
        _ = |(cuCounter H (seqToList s) (N * H.edges.card) S : ℝ) - (N : ℝ) * c_star| := by
            rw [sub_mul, div_mul_cancel₀ _ hNpos.ne', mul_comm c_star (N : ℝ)]
    linarith
  · intro e
    refine squeeze_zero' (Eventually.of_forall fun N ↦ balancedModelProb_nonneg H N _) ?_
      hspread_bal
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [balancedModelProb_eq_finsetProb, balancedModelProb_eq_finsetProb]
    refine finsetProb_mono _ fun s hs hrel ↦ ?_
    have hocc : occCount (seqToList s) (N * H.edges.card) e = N :=
      occCount_of_mem_balancedSeqs hs (by rw [dualCompleteUniform_edges]; exact Finset.mem_univ e)
    have htarget : ((r - 1 : ℕ) : ℝ) / ((n - r + 1 : ℕ) : ℝ) = c_star - 1 := by
      dsimp only [c_star]; field_simp [hden_pos.ne']; linarith
    rw [relError_eq_div, hocc, htarget] at hrel
    have hsimp : ((cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) - (N : ℝ)) / (N : ℝ) -
        (c_star - 1) =
        (cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) / (N : ℝ) - c_star := by
      field_simp [hNpos.ne']; ring
    rw [hsimp] at hrel
    have h1 := hsand s (cuEdgeCounter H (seqToList s) (N * H.edges.card) e)
      (dualMinEdgeCounter_le hn _ _ e) (le_dualMaxEdgeCounter hn _ _ e)
    have hmul : ε * (N : ℝ) ≤
        |(cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) / (N : ℝ) - c_star| * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hrel hNpos.le
    have habs :
        |(cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) / (N : ℝ) - c_star| * (N : ℝ) =
        |(cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) - (N : ℝ) * c_star| := by
      calc _ = |(cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) / (N : ℝ) - c_star| *
                |(N : ℝ)| := by rw [abs_of_pos hNpos]
        _ = |((cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) / (N : ℝ) - c_star) *
                (N : ℝ)| := (abs_mul _ _).symm
        _ = |(cuEdgeCounter H (seqToList s) (N * H.edges.card) e : ℝ) - (N : ℝ) * c_star| := by
            rw [sub_mul, div_mul_cancel₀ _ hNpos.ne', mul_comm c_star (N : ℝ)]
    linarith

/-- **Theorem 4 (`\label{theo:dual_complete}`, `main.tex:782–802`) — `N`-uniform model**:
for any fixed `n ≥ 2`, in the `N`-uniform model on `K_n'`, every vertex `v ∈ V(K_n')` satisfies
`c_v^{(N)} / N → n / (n - 1)` in probability, and every edge `e ∈ E(K_n')` satisfies `0 < o_e^{(N)}`
and `R_e^{(N)} → 1 / (n - 1)` in probability as `N → ∞`. -/
theorem dualComplete_counter_and_relError_uniform {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (∀ v ∈ (dualCompleteGraph n).verts,
      Tendsto (fun N ↦ uniformModelProb (dualCompleteGraph n) N (fun seq ↦
          ε ≤ |(cuCounter (dualCompleteGraph n) seq (N * (dualCompleteGraph n).edges.card) v : ℝ) /
              (N : ℝ) - (n : ℝ) / ((n - 1 : ℕ) : ℝ)|))
        atTop (𝓝 0)) ∧
    (∀ e : Fin n,
      Tendsto (fun N ↦ uniformModelProb (dualCompleteGraph n) N (fun seq ↦
          occCount seq (N * (dualCompleteGraph n).edges.card) e = 0 ∨
          ε ≤ |relError (dualCompleteGraph n) seq (N * (dualCompleteGraph n).edges.card) e -
            1 / ((n - 1 : ℕ) : ℝ)|))
        atTop (𝓝 0)) := by
  have h := dualCompleteUniform_counter_and_relError_uniform (n := n) (r := 2) le_rfl hn hε
  have hsub : n - 2 + 1 = n - 1 := by omega
  simpa only [dualCompleteGraph, hsub, show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_one] using h

/-- **Theorem 4 (`\label{theo:dual_complete}`, `main.tex:782–802`) — `N`-balanced model**:
for any fixed `n ≥ 2`, in the `N`-balanced model on `K_n'`, every vertex `v ∈ V(K_n')` satisfies
`c_v^{(N)} / N → n / (n - 1)` in probability, and every edge `e ∈ E(K_n')` satisfies
`R_e^{(N)} → 1 / (n - 1)` in probability as `N → ∞`. -/
theorem dualComplete_counter_and_relError_balanced {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (∀ v ∈ (dualCompleteGraph n).verts,
      Tendsto (fun N ↦ balancedModelProb (dualCompleteGraph n) N (fun seq ↦
          ε ≤ |(cuCounter (dualCompleteGraph n) seq (N * (dualCompleteGraph n).edges.card) v : ℝ) /
              (N : ℝ) - (n : ℝ) / ((n - 1 : ℕ) : ℝ)|))
        atTop (𝓝 0)) ∧
    (∀ e : Fin n,
      Tendsto (fun N ↦ balancedModelProb (dualCompleteGraph n) N (fun seq ↦
          ε ≤ |relError (dualCompleteGraph n) seq (N * (dualCompleteGraph n).edges.card) e -
            1 / ((n - 1 : ℕ) : ℝ)|))
        atTop (𝓝 0)) := by
  have h := dualCompleteUniform_counter_and_relError_balanced (n := n) (r := 2) le_rfl hn hε
  have hsub : n - 2 + 1 = n - 1 := by omega
  simpa only [dualCompleteGraph, hsub, show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_one] using h

end DualComplete

end Papers.arxiv_2203_15496
