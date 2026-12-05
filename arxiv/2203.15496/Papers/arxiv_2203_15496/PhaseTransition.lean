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

public import CslibFrontier.DataStructure.CountMin.LinearHash
public import Papers.arxiv_2203_15496.DualComplete
public import Papers.arxiv_2203_15496.SubcriticalRegime

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supercritical Regime, Excess Bound, Count-Min Comparison, and Non-Vacuity (`arXiv:2203.15496`)

This module completes the formalization of Section 4 of `arXiv:2203.15496`, unconditionally under
standard Lean axioms:

- **Lemma 9 (`\label{lem:excess}`, `main.tex:711–718`)**: `sum_relError_ge_half_excess` (and
  `simpleGraph_sum_relError_ge_half_excess`) proves `∑_{e ∈ E} R_e^{(N)} ≥ (|E| - |V|) / 2` for
  every finite graph `G = (V, E)` and every `N`-balanced stream (`N ≥ 1`).
- **Theorem 3 (`\label{theo:supercrit}`, `main.tex:290–293`)** — Supercritical regime (`k = 2`,
  `λ > 1/2`, `N`-balanced model): `supercritical_avgRelError_balanced_det` and
  `supercritical_avgRelError_balanced` prove the existence of `f > 0` such that w.h.p. as
  `n → ∞` (uniformly over all `N ≥ 1`), `err_N(G_{n, ⌊λn⌋}) ≥ f`.
- **Section 4.1 regular Count-Min comparison (`main.tex:275–279`)**:
  `cm_balanced_relError_eq_min_deg_sub_one` proves `R̃_e^{(N)} = min_{v ∈ e} deg(v) - 1`, and
  `cm_random_edge_nonzero_error_tendsto` proves that for a random edge of `H^k_{n, ⌊λn⌋}`,
  `P(∀ v ∈ e, deg(v) ≥ 2) → (1 - exp (-k * λ))^k`.
- **Non-vacuity witnesses**: concrete, non-degenerate witnesses inhabiting the hypotheses of
  Theorems 1–4.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

/-! ### Lemma 9 and Theorem 3 -/

section SupercriticalRegime

/-- At every step `t ≤ seq.length` of a CU-process on a hypergraph with nonempty edges, at least
one vertex counter increases by `1`, so `∑_{v ∈ V} c_v(t) ≥ t`. -/
theorem le_sum_cuCounter {V E : Type*} (H : MultiHypergraph V E)
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) (seq : List E) (hseq : ∀ e ∈ seq, e ∈ H.edges) :
    ∀ t ≤ seq.length, t ≤ ∑ v ∈ H.verts, cuCounter H seq t v := by
  classical
  intro t
  induction t with
  | zero => intro _; exact Nat.zero_le _
  | succ t ih =>
    intro ht
    have ht_lt : t < seq.length := by omega
    have heH : seq[t] ∈ H.edges := hseq _ (List.getElem_mem ht_lt)
    obtain ⟨v₀, hv₀_inc, hv₀_min⟩ :=
      Finset.exists_mem_eq_inf' (hne seq[t] heH) (cuCounter H seq t)
    have hv₀_edgeMin :
        cuMarkedState H ∅ seq t v₀ = edgeMinMarked H (cuMarkedState H ∅ seq t) seq[t] := by
      refine le_antisymm ?_ (edgeMinMarked_le hv₀_inc)
      rw [le_edgeMinMarked_iff]
      intro u hu
      rw [← coe_cuCounter, ← coe_cuCounter]
      have hle : cuCounter H seq t v₀ ≤ cuCounter H seq t u := by
        rw [← hv₀_min]; exact Finset.inf'_le (cuCounter H seq t) hu
      exact_mod_cast hle
    have hv₀_V : v₀ ∈ H.verts := H.inc_subset_verts heH hv₀_inc
    have hv₀_succ : cuCounter H seq (t + 1) v₀ = cuCounter H seq t v₀ + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, Nat.cast_one, coe_cuCounter, coe_cuCounter,
        cuMarkedState_succ H ∅ seq ht_lt, cuStepMarked_of_min H _ hv₀_inc hv₀_edgeMin]
    have hrest : ∑ v ∈ H.verts.erase v₀, cuCounter H seq t v ≤
        ∑ v ∈ H.verts.erase v₀, cuCounter H seq (t + 1) v :=
      Finset.sum_le_sum fun v _ ↦ cuCounter_mono H seq (Nat.le_succ t) v
    have hsplit1 := (Finset.add_sum_erase H.verts (fun v ↦ cuCounter H seq t v) hv₀_V).symm
    have hsplit2 := (Finset.add_sum_erase H.verts (fun v ↦ cuCounter H seq (t + 1) v) hv₀_V).symm
    have hih := ih (Nat.le_of_succ_le ht)
    omega

private lemma cuCounter_eq_zero_of_isolated {V E : Type*} (H : MultiHypergraph V E)
    (seq : List E) (hseq : ∀ e ∈ seq, e ∈ H.edges) {v : V}
    (hiso : ∀ e ∈ H.edges, v ∉ H.inc e) : ∀ t ≤ seq.length, cuCounter H seq t v = 0 := by
  intro t
  induction t with
  | zero => intro _; exact cuCounter_zero H seq v
  | succ t ih =>
    intro ht
    have ht_lt : t < seq.length := by omega
    have heH : seq[t] ∈ H.edges := hseq _ (List.getElem_mem ht_lt)
    have hsame : cuCounter H seq (t + 1) v = cuCounter H seq t v := by
      rw [← Nat.cast_inj (R := ℕ∞), coe_cuCounter, coe_cuCounter,
        cuMarkedState_succ H ∅ seq ht_lt, cuStepMarked_of_notMem H _ (hiso _ heH)]
    rw [hsame, ih (Nat.le_of_succ_le ht)]

/-- **Lemma 9 (`\label{lem:excess}`, `main.tex:711–718`)**:
for any finite graph `G = (V, E)` (`∀ e ∈ G.edges, (G.inc e).card = 2`, allowing isolated
vertices), any `N ≥ 1`, and any `N`-balanced sequence `s ∈ balancedSeqs G.edges N`,
`∑_{e ∈ E} R_e^{(N)} ≥ (|E| - |V|) / 2`. -/
theorem sum_relError_ge_half_excess {V E : Type*} (G : MultiHypergraph V E)
    (h2 : ∀ e ∈ G.edges, (G.inc e).card = 2) {N : ℕ} (hN : 1 ≤ N)
    {s : UniformSeq G.edges N} (hs : s ∈ balancedSeqs G.edges N) :
    ((G.edges.card : ℝ) - (G.verts.card : ℝ)) / 2 ≤
      ∑ e ∈ G.edges, relError G (seqToList s) (N * G.edges.card) e := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hseq : ∀ e ∈ seqToList s, e ∈ G.edges := fun _ h ↦ mem_of_mem_seqToList s h
  have hne : ∀ e ∈ G.edges, (G.inc e).Nonempty := fun e he ↦
    Finset.card_pos.mp (by rw [h2 e he]; omega)
  let V_ni := G.verts.filter fun v ↦ ∃ e ∈ G.edges, v ∈ G.inc e
  have hsum_Vni : N * G.edges.card ≤
      ∑ v ∈ V_ni, cuCounter G (seqToList s) (N * G.edges.card) v := by
    have htot := le_sum_cuCounter G hne (seqToList s) hseq (N * G.edges.card)
      (by rw [length_seqToList])
    have heq : ∑ v ∈ V_ni, cuCounter G (seqToList s) (N * G.edges.card) v =
        ∑ v ∈ G.verts, cuCounter G (seqToList s) (N * G.edges.card) v := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hv_not ↦ ?_
      have hiso : ∀ e ∈ G.edges, v ∉ G.inc e := by
        intro e he hv_inc
        exact hv_not (Finset.mem_filter.mpr ⟨hv, e, he, hv_inc⟩)
      exact cuCounter_eq_zero_of_isolated G (seqToList s) hseq hiso (N * G.edges.card)
        (by rw [length_seqToList])
    rw [heq]; exact htot
  have hpick : ∀ v ∈ V_ni, ∃ e ∈ G.edges, v ∈ G.inc e ∧
      cuEdgeCounter G (seqToList s) (N * G.edges.card) e =
        cuCounter G (seqToList s) (N * G.edges.card) v := fun v hv ↦
    exists_inc_edge_counter_eq G (seqToList s) hseq (N * G.edges.card) (Finset.mem_filter.mp hv).2
  by_cases hVni_emp : V_ni = ∅
  · have hE_emp : G.edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨v, hv⟩ := hne e he
      have hv_in : v ∈ V_ni := Finset.mem_filter.mpr ⟨G.inc_subset_verts he hv, e, he, hv⟩
      rw [hVni_emp] at hv_in
      exact Finset.notMem_empty v hv_in
    have hEc : G.edges.card = 0 := by rw [hE_emp, Finset.card_empty]
    have hsum0 : ∑ e ∈ G.edges, relError G (seqToList s) (N * G.edges.card) e = 0 :=
      Finset.sum_eq_zero fun e he ↦ (Finset.notMem_empty e (hE_emp ▸ he)).elim
    have hlhs : ((G.edges.card : ℝ) - (G.verts.card : ℝ)) / 2 ≤ 0 := by
      rw [hEc, Nat.cast_zero, zero_sub]
      have : (0 : ℝ) ≤ (G.verts.card : ℝ) := Nat.cast_nonneg _
      linarith
    exact hlhs.trans hsum0.symm.le
  · obtain ⟨v_base, hv_base⟩ := Finset.nonempty_iff_ne_empty.mpr hVni_emp
    obtain ⟨e_base, _, _, _⟩ := hpick v_base hv_base
    let eOf : V → E := fun v ↦
      if h : v ∈ V_ni then Classical.choose (hpick v h) else e_base
    have heOf_spec : ∀ v (hv : v ∈ V_ni),
        eOf v ∈ G.edges ∧ v ∈ G.inc (eOf v) ∧
        cuEdgeCounter G (seqToList s) (N * G.edges.card) (eOf v) =
          cuCounter G (seqToList s) (N * G.edges.card) v := fun v hv ↦ by
      dsimp only [eOf]; simp only [hv, ↓reduceDIte]
      exact Classical.choose_spec (hpick v hv)
    have hrel_nn : ∀ e ∈ G.edges,
        0 ≤ relError G (seqToList s) (N * G.edges.card) e := by
      intro e he
      rw [relError_eq_div, occCount_of_mem_balancedSeqs hs he]
      refine div_nonneg ?_ hNpos.le
      have hocc_le : N ≤ cuEdgeCounter G (seqToList s) (N * G.edges.card) e := by
        calc N = occCount (seqToList s) (N * G.edges.card) e :=
              (occCount_of_mem_balancedSeqs hs he).symm
          _ ≤ cuEdgeCounter G (seqToList s) (N * G.edges.card) e :=
              occCount_le_cuEdgeCounter G (seqToList s) (N * G.edges.card) (hne e he)
      have : (N : ℝ) ≤ (cuEdgeCounter G (seqToList s) (N * G.edges.card) e : ℝ) := by
        exact_mod_cast hocc_le
      linarith
    have hstep1 : (G.edges.card : ℝ) - (G.verts.card : ℝ) ≤
        ∑ v ∈ V_ni, relError G (seqToList s) (N * G.edges.card) (eOf v) := by
      have hterm : ∀ v ∈ V_ni,
          relError G (seqToList s) (N * G.edges.card) (eOf v) =
          (cuCounter G (seqToList s) (N * G.edges.card) v : ℝ) / (N : ℝ) - 1 := by
        intro v hv
        obtain ⟨heG, _, hce⟩ := heOf_spec v hv
        rw [relError_eq_div, occCount_of_mem_balancedSeqs hs heG, hce]
        field_simp [hNpos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hsum_r : (N : ℝ) * (G.edges.card : ℝ) ≤
          ∑ v ∈ V_ni, (cuCounter G (seqToList s) (N * G.edges.card) v : ℝ) := by
        exact_mod_cast hsum_Vni
      have hdiv_ge : (G.edges.card : ℝ) ≤
          (∑ v ∈ V_ni, (cuCounter G (seqToList s) (N * G.edges.card) v : ℝ)) / (N : ℝ) :=
        (le_div_iff₀ hNpos).mpr (by linarith)
      have hVni_le : (V_ni.card : ℝ) ≤ (G.verts.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      linarith
    have hstep2 : ∑ v ∈ V_ni, relError G (seqToList s) (N * G.edges.card) (eOf v) ≤
        2 * ∑ e ∈ G.edges, relError G (seqToList s) (N * G.edges.card) e := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := G.edges) (g := eOf)
          (fun v hv ↦ (heOf_spec v hv).1),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have hconst : ∑ v ∈ V_ni.filter (fun v ↦ eOf v = e),
            relError G (seqToList s) (N * G.edges.card) (eOf v) =
          ((V_ni.filter (fun v ↦ eOf v = e)).card : ℝ) *
            relError G (seqToList s) (N * G.edges.card) e := by
        have h1 : ∀ v ∈ V_ni.filter (fun v ↦ eOf v = e),
            relError G (seqToList s) (N * G.edges.card) (eOf v) =
            relError G (seqToList s) (N * G.edges.card) e := fun v hv ↦ by
          rw [(Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have hsub : V_ni.filter (fun v ↦ eOf v = e) ⊆ G.inc e := fun v hv ↦ by
        have h := Finset.mem_filter.mp hv
        have := (heOf_spec v h.1).2.1
        rwa [h.2] at this
      have hcard_le : ((V_ni.filter (fun v ↦ eOf v = e)).card : ℝ) ≤ 2 := by
        have : (V_ni.filter (fun v ↦ eOf v = e)).card ≤ 2 :=
          (Finset.card_le_card hsub).trans (h2 e he).le
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hcard_le (hrel_nn e he)
    linarith

/-- SimpleGraph corollary of **Lemma 9 (`\label{lem:excess}`, `main.tex:711–718`)**. -/
theorem simpleGraph_sum_relError_ge_half_excess {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} (hN : 1 ≤ N)
    {s : UniformSeq G.toMultiHypergraph.edges N}
    (hs : s ∈ balancedSeqs G.toMultiHypergraph.edges N) :
    ((G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ)) / 2 ≤
      ∑ e ∈ G.edgeFinset,
        relError G.toMultiHypergraph (seqToList s) (N * G.edgeFinset.card) e := by
  have h2 : ∀ e ∈ G.toMultiHypergraph.edges, (G.toMultiHypergraph.inc e).card = 2 := by
    intro e he
    have he' : e ∈ G.edgeFinset := by rwa [SimpleGraph.toMultiHypergraph_edges] at he
    rw [SimpleGraph.toMultiHypergraph_inc_of_mem G he']
    rcases e with ⟨a, b⟩
    have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
    have hset : (s(a, b) : Sym2 V).toFinset = {a, b} := by ext x; simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hab.ne]
  have h := sum_relError_ge_half_excess G.toMultiHypergraph h2 hN hs
  simpa only [SimpleGraph.toMultiHypergraph_verts, SimpleGraph.toMultiHypergraph_edges,
    Finset.card_univ] using h

/-- Exact CU invariance on an isolated union of connected components `H'` of `H`. -/
private lemma cuCounter_isolated_component_eq {V E : Type*}
    (H H' : MultiHypergraph V E)
    (hinc : ∀ e ∈ H'.edges, H'.inc e = H.inc e)
    (hiso : ∀ e ∈ H.edges, e ∉ H'.edges → Disjoint (H.inc e) H'.verts)
    (seq : List E) (hseq : ∀ e ∈ seq, e ∈ H.edges) :
    ∀ v ∈ H'.verts,
      cuCounter H seq seq.length v =
        cuCounter H' (filterSeq H'.edges seq) (filterSeq H'.edges seq).length v := by
  classical
  have hgen : ∀ (L : List E), (∀ e ∈ L, e ∈ H.edges) →
      ∀ v ∈ H'.verts,
        cuMarkedState H ∅ L L.length v =
          cuMarkedState H' ∅ (filterSeq H'.edges L) (filterSeq H'.edges L).length v := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ v _
      simp only [List.length_nil, filterSeq_nil]
      rw [← coe_cuCounter, ← coe_cuCounter, cuCounter_zero, cuCounter_zero]
    | append_singleton L e ih =>
      intro hL v hv
      have hL' : ∀ e' ∈ L, e' ∈ H.edges := fun e' he' ↦ hL e' (List.mem_append_left _ he')
      have heH : e ∈ H.edges := hL e (List.mem_append_right _ (List.mem_singleton_self e))
      have hih := ih hL'
      have hlenL : (L ++ [e]).length = L.length + 1 := by simp
      have htakeL : ∀ u, cuMarkedState H ∅ (L ++ [e]) L.length u =
          cuMarkedState H ∅ L L.length u := by
        intro u
        have hstep : ∀ t ≤ L.length, ∀ w,
            cuMarkedState H ∅ (L ++ [e]) t w = cuMarkedState H ∅ L t w := by
          intro t
          induction t with
          | zero =>
            intro _ w
            rw [← coe_cuCounter, ← coe_cuCounter, cuCounter_zero, cuCounter_zero]
          | succ t iht =>
            intro ht w
            have h1 : t < L.length := by omega
            have h2 : t < (L ++ [e]).length := by simp; omega
            have hfun : cuMarkedState H ∅ (L ++ [e]) t = cuMarkedState H ∅ L t :=
              funext (iht (Nat.le_of_succ_le ht))
            rw [cuMarkedState_succ H ∅ _ h2, cuMarkedState_succ H ∅ _ h1,
              List.getElem_append_left h1, hfun]
        exact hstep L.length le_rfl u
      have hgetL : (L ++ [e])[L.length]'(by simp) = e := by simp
      rw [hlenL, cuMarkedState_succ H ∅ (L ++ [e]) (by simp), hgetL]
      have hstate_L : cuMarkedState H ∅ (L ++ [e]) L.length = cuMarkedState H ∅ L L.length :=
        funext htakeL
      rw [hstate_L]
      have hf_app : filterSeq H'.edges (L ++ [e]) =
          filterSeq H'.edges L ++ filterSeq H'.edges [e] := by
        simp only [filterSeq_eq_filter, List.filter_append]
      by_cases he' : e ∈ H'.edges
      · have hf_e : filterSeq H'.edges [e] = [e] := by
          rw [filterSeq_cons_of_mem he', filterSeq_nil]
        rw [hf_app, hf_e]
        set F := filterSeq H'.edges L
        have hlenF : (F ++ [e]).length = F.length + 1 := by simp
        have htakeF : ∀ u, cuMarkedState H' ∅ (F ++ [e]) F.length u =
            cuMarkedState H' ∅ F F.length u := by
          intro u
          have hstep : ∀ t ≤ F.length, ∀ w,
              cuMarkedState H' ∅ (F ++ [e]) t w = cuMarkedState H' ∅ F t w := by
            intro t
            induction t with
            | zero =>
              intro _ w
              rw [← coe_cuCounter, ← coe_cuCounter, cuCounter_zero, cuCounter_zero]
            | succ t iht =>
              intro ht w
              have h1 : t < F.length := by omega
              have h2 : t < (F ++ [e]).length := by simp; omega
              have hfun : cuMarkedState H' ∅ (F ++ [e]) t = cuMarkedState H' ∅ F t :=
                funext (iht (Nat.le_of_succ_le ht))
              rw [cuMarkedState_succ H' ∅ _ h2, cuMarkedState_succ H' ∅ _ h1,
                List.getElem_append_left h1, hfun]
          exact hstep F.length le_rfl u
        rw [hlenF, cuMarkedState_succ H' ∅ (F ++ [e]) (by simp),
          show (F ++ [e])[F.length]'(by simp) = e by simp,
          show cuMarkedState H' ∅ (F ++ [e]) F.length = cuMarkedState H' ∅ F F.length from
            funext htakeF]
        have hmin_eq : edgeMinMarked H (cuMarkedState H ∅ L L.length) e =
            edgeMinMarked H' (cuMarkedState H' ∅ F F.length) e := by
          refine le_antisymm ?_ ?_
          · rw [le_edgeMinMarked_iff]
            intro u hu
            have huV : u ∈ H'.verts := H'.inc_subset_verts he' hu
            rw [← hih u huV]
            exact edgeMinMarked_le (hinc e he' ▸ hu)
          · rw [le_edgeMinMarked_iff]
            intro u hu
            have hu' : u ∈ H'.inc e := (hinc e he').symm ▸ hu
            have huV : u ∈ H'.verts := H'.inc_subset_verts he' hu'
            rw [hih u huV]
            exact edgeMinMarked_le hu'
        have hcond :
            (v ∈ H.inc e ∧ cuMarkedState H ∅ L L.length v =
              edgeMinMarked H (cuMarkedState H ∅ L L.length) e) ↔
            (v ∈ H'.inc e ∧ cuMarkedState H' ∅ F F.length v =
              edgeMinMarked H' (cuMarkedState H' ∅ F F.length) e) := by
          rw [hinc e he', hih v hv, hmin_eq]
        by_cases hc : v ∈ H.inc e ∧ cuMarkedState H ∅ L L.length v =
            edgeMinMarked H (cuMarkedState H ∅ L L.length) e
        · have hc' := hcond.mp hc
          rw [cuStepMarked_of_min H _ hc.1 hc.2, cuStepMarked_of_min H' _ hc'.1 hc'.2, hih v hv]
        · have hc' : ¬ (v ∈ H'.inc e ∧ cuMarkedState H' ∅ F F.length v =
              edgeMinMarked H' (cuMarkedState H' ∅ F F.length) e) := fun h ↦ hc (hcond.mpr h)
          rw [cuStepMarked_of_not_min H _ hc, cuStepMarked_of_not_min H' _ hc', hih v hv]
      · have hf_e : filterSeq H'.edges [e] = [] := by
          rw [filterSeq_cons_of_notMem he', filterSeq_nil]
        rw [hf_app, hf_e, List.append_nil]
        have hv_ni : v ∉ H.inc e := Finset.disjoint_right.mp (hiso e heH he') hv
        rw [cuStepMarked_of_notMem H _ hv_ni, hih v hv]
  intro v hv
  rw [← Nat.cast_inj (R := ℕ∞), coe_cuCounter, coe_cuCounter]
  exact hgen seq hseq v hv

/-- **Theorem 3 (`\label{theo:supercrit}`, `main.tex:290–293`) — deterministic-stream form**:
for every `λ > 1/2`, there exists `f > 0` such that for every `ε > 0`, there exists `M₀` such that
for all `n ≥ M₀`, with probability at least `1 - ε` over `H ∈ G_{n, ⌊λn⌋}`, EVERY `N ≥ 1` and
EVERY `N`-balanced stream `s ∈ balancedSeqs H.edges N` satisfy `avgRelError H s (N * |E|) ≥ f`. -/
theorem supercritical_avgRelError_balanced_det {lam : ℝ} (hlam : 1 / 2 < lam) :
    ∃ f : ℝ, 0 < f ∧ ∀ {ε : ℝ}, 0 < ε → ∃ M₀ : ℕ, ∀ n ≥ M₀,
      1 - ε ≤ finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ ∀ (N : ℕ), 1 ≤ N → ∀ s ∈ balancedSeqs H.edges N,
          f ≤ avgRelError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card)) := by
  classical
  have hlam0 : 0 < lam := by linarith
  obtain ⟨δ, K, hδ_pos, hexcess⟩ := erGraph_supercritical_cyclic_excess hlam
  refine ⟨δ / (2 * lam), by positivity, fun {ε} hε ↦ ?_⟩
  obtain ⟨n₁, hn₁⟩ := hexcess hε
  refine ⟨max n₁ (Nat.ceil (1 / lam) + 2), fun n hn ↦ ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (by omega : 2 ≤ Nat.ceil (1 / lam) + 2).trans ((le_max_right _ _).trans hn)
    exact_mod_cast (by omega : 0 < n)
  have hM_pos : 1 ≤ Nat.floor (lam * (n : ℝ)) := by
    rw [Nat.one_le_iff_ne_zero]
    have hc : 1 / lam ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (1 / lam) ≤ n by
        have := (le_max_right n₁ _).trans hn; omega))
    have h1 : 1 ≤ lam * (n : ℝ) := by have := (div_le_iff₀ hlam0).mp hc; linarith
    have hfl := Nat.sub_one_lt_floor (lam * (n : ℝ))
    intro hz
    have : (Nat.floor (lam * (n : ℝ)) : ℝ) = 0 := by exact_mod_cast hz
    linarith
  set M := Nat.floor (lam * (n : ℝ))
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_le_lamn : (M : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
  refine (hn₁ n hn1).trans (finsetProb_mono _ fun H hH hexc N hN s hs ↦ ?_)
  have hH_card : H.edges.card = M := mem_erHypergraphs_iff.mp hH
  let Vc := nonTreeVerts H K
  let Ec := nonTreeEdges H K
  have hEc_sub_H : Ec ⊆ H.edges := fun e he ↦ (mem_nonTreeEdges_iff H K).mp he |>.1
  have hEc_sub_Vc : ∀ e ∈ Ec, e ⊆ Vc := fun e he ↦ (mem_nonTreeEdges_iff H K).mp he |>.2
  have hiso_Vc : ∀ e ∈ H.edges, e ∉ Ec → Disjoint e Vc := by
    intro e heH he_not
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    exact he_not ((mem_nonTreeEdges_iff_inter_nonempty H K heH).mpr
      (Finset.nonempty_iff_ne_empty.mpr hne))
  let Hc : MultiHypergraph (Fin n) (Finset (Fin n)) :=
    { verts := Vc
      edges := Ec
      inc := fun e ↦ if e ∈ Ec then e else ∅
      inc_subset_verts := fun e he ↦ by simp only [he, ↓reduceIte]; exact hEc_sub_Vc e he
      inc_eq_empty_of_notMem := fun e he ↦ by simp only [he, ↓reduceIte] }
  set L' := filterSeq Ec (seqToList s)
  have hcount_L' : ∀ e ∈ Ec, L'.count e = N := by
    intro e he
    have hocc := occCount_of_mem_balancedSeqs hs (hEc_sub_H he)
    rw [occCount_eq_count, List.take_of_length_le (by simp)] at hocc
    dsimp only [L']
    rw [filterSeq_eq_filter, List.count_filter]
    · exact hocc
    · exact decide_eq_true he
  have hlen_L' : L'.length = N * Ec.card := by
    have hmem_L' : ∀ e ∈ L', e ∈ Ec := fun e he ↦ (mem_filterSeq_iff.mp he).2
    have hsum_cnt : L'.length = ∑ e ∈ Ec, L'.count e := by
      have hgen : ∀ (L : List (Finset (Fin n))), (∀ e ∈ L, e ∈ Ec) →
          L.length = ∑ e ∈ Ec, L.count e := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a L ih =>
          intro hL
          have ha : a ∈ Ec := hL a List.mem_cons_self
          have hL' : ∀ e ∈ L, e ∈ Ec := fun e he ↦ hL e (List.mem_cons_of_mem _ he)
          have hcons : ∀ x ∈ Ec, (a :: L).count x = L.count x + if a = x then 1 else 0 :=
            fun x _ ↦ by simp [List.count_cons, beq_iff_eq]
          rw [List.length_cons, Finset.sum_congr rfl hcons, Finset.sum_add_distrib, ← ih hL']
          have h1 : (∑ x ∈ Ec, if a = x then 1 else 0) = 1 := by simp [ha]
          rw [h1]
      exact hgen L' hmem_L'
    rw [hsum_cnt, Finset.sum_congr rfl hcount_L', Finset.sum_const, smul_eq_mul, mul_comm]
  let s' : UniformSeq Ec N := fun i ↦
    ⟨L'[i.1]'(hlen_L'.symm ▸ i.2),
      (mem_filterSeq_iff.mp (List.getElem_mem (hlen_L'.symm ▸ i.2))).2⟩
  have hs'_list : seqToList s' = L' := by
    rw [seqToList_eq_map_finRange]
    refine List.ext_getElem (by simp [hlen_L']) fun i hi₁ hi₂ ↦ ?_
    simp [s']
  have hs'_bal : s' ∈ balancedSeqs Ec N := by
    rw [mem_balancedSeqs_iff]
    intro ⟨e, he⟩
    have hocc : occCount (seqToList s') (N * Ec.card) e =
        (Finset.univ.filter fun i : Fin (N * Ec.card) ↦ s' i = ⟨e, he⟩).card := by
      rw [occCount_seqToList_eq_card_filter s' le_rfl he]
      congr 1; ext i; simp
    rw [← hocc, hs'_list, occCount_eq_count, List.take_of_length_le hlen_L'.le, hcount_L' e he]
  have h2_Hc : ∀ e ∈ Hc.edges, (Hc.inc e).card = 2 := fun e he ↦ by
    have hincHc : Hc.inc e = e := by
      dsimp only [Hc]; exact ite_eq_left_iff.mpr fun h ↦ absurd he h
    rw [hincHc]; exact H.edge_card e (hEc_sub_H he)
  have hlem9 := sum_relError_ge_half_excess Hc h2_Hc hN hs'_bal
  have hrel_eq : ∀ e ∈ Ec,
      relError Hc (seqToList s') (N * Ec.card) e =
        relError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) e := by
    intro e he
    have heH : e ∈ H.edges := hEc_sub_H he
    rw [relError_eq_div, relError_eq_div, occCount_of_mem_balancedSeqs hs'_bal he,
      occCount_of_mem_balancedSeqs hs heH]
    congr 2
    have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e heH]; omega)
    have hincH : (uniformHypergraphToMulti H).inc e = e := uniformHypergraphToMulti_inc_of_mem H heH
    have hincHc : Hc.inc e = e := by
      dsimp only [Hc]; exact ite_eq_left_iff.mpr fun h ↦ absurd he h
    rw [cuEdgeCounter_eq_inf' Hc (seqToList s') _ (by rwa [hincHc]),
      cuEdgeCounter_eq_inf' (uniformHypergraphToMulti H) (seqToList s) _ (by rwa [hincH])]
    have hct_eq : ∀ v ∈ e,
        cuCounter Hc (seqToList s') (N * Ec.card) v =
          cuCounter (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) v := by
      intro v hv
      have h1 := cuCounter_isolated_component_eq (uniformHypergraphToMulti H) Hc
        (fun e' he' ↦ by
          have hinc' : Hc.inc e' = e' := by
            dsimp only [Hc]; exact ite_eq_left_iff.mpr fun h ↦ absurd he' h
          rw [hinc', uniformHypergraphToMulti_inc_of_mem H (hEc_sub_H he')])
        (fun e' he' hnot ↦ by
          have he'H : e' ∈ H.edges := (uniformHypergraphToMulti_edges H) ▸ he'
          rw [uniformHypergraphToMulti_inc_of_mem H he'H]; exact hiso_Vc e' he'H hnot)
        (seqToList s) (fun _ h ↦ (uniformHypergraphToMulti_edges H).symm ▸ mem_of_mem_seqToList s h)
        v (hEc_sub_Vc e he hv)
      rw [length_seqToList] at h1
      change cuCounter (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) v =
        cuCounter Hc L' L'.length v at h1
      rw [← hs'_list, length_seqToList] at h1
      exact h1.symm
    have hinf_eq : ∀ (s1 s2 : Finset (Fin n)) (hs1 : s1.Nonempty) (hs2 : s2.Nonempty)
        (f1 f2 : Fin n → ℕ), s1 = s2 → (∀ v ∈ s1, f1 v = f2 v) →
        s1.inf' hs1 f1 = s2.inf' hs2 f2 := by
      intro s1 s2 hs1 hs2 f1 f2 hseq' hf; subst hseq'
      exact Finset.inf'_congr hs1 rfl hf
    exact congrArg Nat.cast (hinf_eq _ _ _ _ _ _ (hincHc.trans hincH.symm)
      (fun v hv ↦ hct_eq v (hincHc ▸ hv)))
  have hrel_nn : ∀ e ∈ H.edges,
      0 ≤ relError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) e := by
    intro e heH
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [relError_eq_div, occCount_of_mem_balancedSeqs hs heH]
    refine div_nonneg ?_ hNpos.le
    have hincH : (uniformHypergraphToMulti H).inc e = e := uniformHypergraphToMulti_inc_of_mem H heH
    have he_ne : ((uniformHypergraphToMulti H).inc e).Nonempty := by
      rw [hincH]; exact Finset.card_pos.mp (by rw [H.edge_card e heH]; omega)
    have hocc_le : N ≤ cuEdgeCounter (uniformHypergraphToMulti H) (seqToList s)
        (N * H.edges.card) e := by
      calc N = occCount (seqToList s) (N * H.edges.card) e :=
            (occCount_of_mem_balancedSeqs hs heH).symm
        _ ≤ cuEdgeCounter (uniformHypergraphToMulti H) (seqToList s)
              (N * H.edges.card) e :=
            occCount_le_cuEdgeCounter (uniformHypergraphToMulti H) (seqToList s)
              (N * H.edges.card) he_ne
    have : (N : ℝ) ≤ (cuEdgeCounter (uniformHypergraphToMulti H) (seqToList s)
        (N * H.edges.card) e : ℝ) := by exact_mod_cast hocc_le
    linarith
  rw [avgRelError_eq_sum, uniformHypergraphToMulti_edges, one_div_mul_eq_div]
  have hsum_ge : ((Ec.card : ℝ) - (Vc.card : ℝ)) / 2 ≤
      ∑ e ∈ H.edges, relError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) e := by
    calc ((Ec.card : ℝ) - (Vc.card : ℝ)) / 2
        ≤ ∑ e ∈ Ec, relError Hc (seqToList s') (N * Ec.card) e := hlem9
      _ = ∑ e ∈ Ec, relError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) e :=
          Finset.sum_congr rfl (fun e he ↦ hrel_eq e he)
      _ ≤ ∑ e ∈ H.edges,
            relError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) e :=
          Finset.sum_le_sum_of_subset_of_nonneg hEc_sub_H (fun e he _ ↦ hrel_nn e he)
  have hH_r_pos : (0 : ℝ) < (H.edges.card : ℝ) := by rw [hH_card]; exact hM_r_pos
  rw [le_div_iff₀ hH_r_pos]
  have h1 : (δ / (2 * lam)) * (H.edges.card : ℝ) ≤ δ * (n : ℝ) / 2 := by
    rw [hH_card]
    have h2 : (δ / (2 * lam)) * (lam * (n : ℝ)) = δ * (n : ℝ) / 2 := by
      field_simp [hlam0.ne']
    calc (δ / (2 * lam)) * (M : ℝ)
        ≤ (δ / (2 * lam)) * (lam * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_le_lamn (by positivity)
      _ = δ * (n : ℝ) / 2 := h2
  linarith

/-- **Theorem 3 (`\label{theo:supercrit}`, `main.tex:290–293`)**:
for every `λ > 1/2`, there exists a positive constant `f > 0` such that for every `ε > 0`, there
exists `M₀` such that for all `n ≥ M₀` and all `N ≥ 1`, in the `N`-balanced model on
`G_{n, ⌊λn⌋}`, `P(err_N(G_{n, ⌊λn⌋}) ≥ f) ≥ 1 - ε`. -/
theorem supercritical_avgRelError_balanced {lam : ℝ} (hlam : 1 / 2 < lam) :
    ∃ f : ℝ, 0 < f ∧ ∀ {ε : ℝ}, 0 < ε → ∃ M₀ : ℕ, ∀ n ≥ M₀, ∀ N ≥ 1,
      1 - ε ≤ finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ balancedModelProb (uniformHypergraphToMulti H) N (fun seq ↦
          f ≤ avgRelError (uniformHypergraphToMulti H) seq (N * H.edges.card))) := by
  classical
  obtain ⟨f, hf, hdet⟩ := supercritical_avgRelError_balanced_det hlam
  refine ⟨f, hf, fun {ε} hε ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hdet hε
  refine ⟨M₀, fun n hn N hN ↦ ?_⟩
  set ℋ := erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))
  have h1 := hM₀ n hn
  rw [finsetProb_eq_div] at h1
  rw [finsetExpect_eq_div]
  refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun H _ ↦ ?_
  split_ifs with hgood
  · rw [Nat.cast_one, balancedModelProb_eq_finsetProb]
    have hprob1 : ∀ (E0 : Finset (Finset (Fin n))), E0 = H.edges →
        finsetProb (balancedSeqs E0 N) (fun s ↦
          f ≤ avgRelError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card)) = 1 := by
      rintro _ rfl
      rw [finsetProb_eq_div]
      have hfilt : @Finset.filter _ (fun s ↦
            f ≤ avgRelError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card))
          (Classical.decPred _) (balancedSeqs H.edges N) = balancedSeqs H.edges N := by
        ext s
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, hgood N hN s hs⟩⟩
      have hpos : (0 : ℝ) < ((balancedSeqs H.edges N).card : ℝ) := by
        exact_mod_cast (balancedSeqs_nonempty _ N).card_pos
      rw [hfilt, div_self hpos.ne']
    exact (hprob1 _ (uniformHypergraphToMulti_edges H)).symm.le
  · rw [Nat.cast_zero]
    exact balancedModelProb_nonneg _ N _

end SupercriticalRegime

/-! ### Section 4.1 Regular Count-Min comparison (`main.tex:275–279`) -/

section RegularCountMinComparison

/-- Regular Count-Min edge estimate `c̃_e(t) = min_{v ∈ e} c̃_v(t)`. -/
noncomputable def cmEdgeCounter {V E : Type*} (H : MultiHypergraph V E) (seq : List E)
    (t : ℕ) (e : E) : ℕ :=
  if h : (H.inc e).Nonempty then (H.inc e).inf' h (cmHypergraphCounter H seq t) else 0

/-- Regular Count-Min relative error `R̃_e(t) = (c̃_e(t) - o_e(t)) / o_e(t)`. -/
noncomputable def cmRelError {V E : Type*} (H : MultiHypergraph V E) (seq : List E)
    (t : ℕ) (e : E) : ℝ :=
  ((cmEdgeCounter H seq t e : ℝ) - (occCount seq t e : ℝ)) / (occCount seq t e : ℝ)

/-- **Section 4.1 remark (`main.tex:275–276`)**:
in the `N`-balanced model with regular Count-Min (`N ≥ 1`), for every edge `e` with nonempty
incidence set, `R̃_e^{(N)} = min_{v ∈ e} deg(v) - 1`. -/
theorem cm_balanced_relError_eq_min_deg_sub_one {V E : Type*} (H : MultiHypergraph V E)
    {N : ℕ} (hN : 1 ≤ N) {s : UniformSeq H.edges N} (hs : s ∈ balancedSeqs H.edges N)
    {e : E} (he : e ∈ H.edges) (hne : (H.inc e).Nonempty) :
    cmRelError H (seqToList s) (N * H.edges.card) e =
      (((H.inc e).inf' hne H.degree - 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  dsimp only [cmRelError, cmEdgeCounter]
  simp only [hne, ↓reduceDIte]
  rw [occCount_of_mem_balancedSeqs hs he]
  have hcm : (H.inc e).inf' hne (cmHypergraphCounter H (seqToList s) (N * H.edges.card)) =
      N * (H.inc e).inf' hne H.degree := by
    have hcongr : (H.inc e).inf' hne (cmHypergraphCounter H (seqToList s) (N * H.edges.card)) =
        (H.inc e).inf' hne (fun v ↦ N * H.degree v) :=
      Finset.inf'_congr hne rfl fun v _ ↦ cm_balanced_counter_eq_mul_deg H hs v
    rw [hcongr]
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hne H.degree
      rw [hmin]
      exact Finset.inf'_le (fun u ↦ N * H.degree u) hv
    · rw [Finset.le_inf'_iff]
      intro v hv
      exact Nat.mul_le_mul_left N (Finset.inf'_le H.degree hv)
  have h1_le : 1 ≤ (H.inc e).inf' hne H.degree := by
    rw [Finset.le_inf'_iff]
    intro v hv
    rw [MultiHypergraph.degree_def]
    exact Finset.card_pos.mpr ⟨e, MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩⟩
  rw [hcm, Nat.cast_mul, Nat.cast_sub h1_le, Nat.cast_one]
  field_simp [hNpos.ne']

/-- **Section 4.1 remark (`main.tex:277–278`)**:
for fixed `k ≥ 2` and `λ > 0`, for a uniformly random edge `e` in `H^k_{n, ⌊λn⌋}`, the
probability that every vertex `v ∈ e` has degree at least `2` (equivalently, regular Count-Min
relative error `R̃_e^{(N)} ≥ 1`) converges to `(1 - exp (-k * λ))^k`. -/
theorem cm_random_edge_nonzero_error_tendsto {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        finsetExpect (erHypergraphs k n (Nat.floor (lam * (n : ℝ))))
          (fun H ↦ finsetProb H.edges
            (fun e ↦ ∀ v ∈ e, 2 ≤ (uniformHypergraphToMulti H).degree v)))
      atTop (𝓝 ((1 - Real.exp (-(k : ℝ) * lam)) ^ k)) := by
  classical
  have hM_div : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ))
      atTop (𝓝 lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ lam - 1 / (n : ℝ)) (h := fun _ ↦ lam) ?_ tendsto_const_nhds ?_ ?_
    · simpa [sub_zero] using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hn_pos]
      have h1 : (lam - 1 / (n : ℝ)) * (n : ℝ) = lam * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith [Nat.sub_one_lt_floor (lam * (n : ℝ))]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hn_pos]
      exact Nat.floor_le (by positivity)
  have hev_dom : ∀ᶠ n : ℕ in atTop,
      k ≤ n ∧ 1 ≤ Nat.floor (lam * (n : ℝ)) ∧ Nat.floor (lam * (n : ℝ)) ≤ n.choose k := by
    have hM_pow : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ k)
        atTop (𝓝 0) := by
      have hle : ∀ᶠ n : ℕ in atTop,
          (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ k ≤ lam / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hn) hk
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ lam * (n : ℝ))
        rw [div_le_div_iff₀ (pow_pos hn_pos k) hn_pos]
        nlinarith [sq (n : ℝ)]
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hle
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hsub : Tendsto (fun n : ℕ ↦
        ((n.choose k : ℝ) - (Nat.floor (lam * (n : ℝ)) : ℝ)) / (n : ℝ) ^ k)
        atTop (𝓝 (1 / (k.factorial : ℝ))) := by
      simpa [sub_div, sub_zero] using (tendsto_choose_div_pow k).sub hM_pow
    have hpos := hsub.eventually
      (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / (k.factorial : ℝ)))
    filter_upwards [hpos, eventually_ge_atTop (max k (Nat.ceil (2 / lam) + 2))] with n hp hn
    have hk_le : k ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt : (Nat.floor (lam * (n : ℝ)) : ℝ) < (n.choose k : ℝ) := by
      have := (div_pos_iff_of_pos_right (pow_pos hn_pos k)).mp hp; linarith
    have hc : 2 / lam ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / lam) ≤ n by
        have := (le_max_right k _).trans hn; omega))
    have h2 : 2 ≤ lam * (n : ℝ) := by have := (div_le_iff₀ hlam).mp hc; linarith
    have hfl := Nat.sub_one_lt_floor (lam * (n : ℝ))
    refine ⟨hk_le, ?_, by exact_mod_cast hlt.le⟩
    rw [Nat.one_le_iff_ne_zero]
    intro hz
    have : (Nat.floor (lam * (n : ℝ)) : ℝ) = 0 := by exact_mod_cast hz
    linarith
  let ratioTerm : ℕ → ℕ → ℝ := fun j n ↦
    if j = 0 then 1
    else (((n - j).choose k).choose (Nat.floor (lam * (n : ℝ)) - 1) : ℝ) /
      ((n.choose k - 1).choose (Nat.floor (lam * (n : ℝ)) - 1) : ℝ)
  have hratio_tend : ∀ j ∈ Finset.range (k + 1),
      Tendsto (ratioTerm j) atTop (𝓝 ((Real.exp (-(k : ℝ) * lam)) ^ j)) := by
    intro j _
    by_cases hj0 : j = 0
    · subst hj0; simp [ratioTerm]
    · have h1 := tendsto_choose_ratio_hypergraph hk hlam j 1
      have h2 : Tendsto (fun n : ℕ ↦
          ((n.choose k : ℝ) / (n : ℝ) ^ k) / ((Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ)))
          atTop (𝓝 ((1 / (k.factorial : ℝ)) / lam)) :=
        (tendsto_choose_div_pow k).div hM_div hlam.ne'
      have hprod := h2.mul h1
      have hlim_eq : ((1 / (k.factorial : ℝ)) / lam) *
          (((k.factorial : ℝ) * lam) ^ 1 * Real.exp (-(k : ℝ) * lam * (j : ℝ))) =
          (Real.exp (-(k : ℝ) * lam)) ^ j := by
        have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        rw [pow_one, ← Real.exp_nat_mul]
        have hmul : (j : ℝ) * (-(k : ℝ) * lam) = -(k : ℝ) * lam * (j : ℝ) := by ring
        rw [hmul]
        field_simp [hkf, hlam.ne']
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [hev_dom] with n ⟨hkn, hM1, hMch⟩
      dsimp only [ratioTerm]
      simp only [hj0, ↓reduceIte, mul_one]
      set M := Nat.floor (lam * (n : ℝ))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hnk_pos : 1 ≤ n.choose k := Nat.choose_pos hkn
      have hch_id : (n.choose k) * (n.choose k - 1).choose (M - 1) =
          (n.choose k).choose M * M := by
        have h := Nat.add_one_mul_choose_eq (n.choose k - 1) (M - 1)
        rwa [Nat.sub_add_cancel hnk_pos, Nat.sub_add_cancel hM1] at h
      have hch_r : (n.choose k : ℝ) * ((n.choose k - 1).choose (M - 1) : ℝ) =
          ((n.choose k).choose M : ℝ) * (M : ℝ) := by exact_mod_cast hch_id
      have hden1 : ((n.choose k).choose M : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hMch).ne'
      have hden2 : ((n.choose k - 1).choose (M - 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : M - 1 ≤ n.choose k - 1)).ne'
      have hpow : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [hpow]
      have hrat : (n.choose k : ℝ) / (M : ℝ) =
          ((n.choose k).choose M : ℝ) / ((n.choose k - 1).choose (M - 1) : ℝ) := by
        rw [div_eq_div_iff hM_pos.ne' hden2]; linarith
      calc ((n.choose k : ℝ) / ((n : ℝ) * (n : ℝ) ^ (k - 1))) / ((M : ℝ) / (n : ℝ)) *
            ((((n - j).choose k).choose (M - 1) : ℝ) / ((n.choose k).choose M : ℝ) *
              (n : ℝ) ^ (k - 1))
          = ((n.choose k : ℝ) / (M : ℝ)) *
              ((((n - j).choose k).choose (M - 1) : ℝ) / ((n.choose k).choose M : ℝ)) := by
            field_simp [hn_pos.ne', hM_pos.ne', (pow_pos hn_pos (k - 1)).ne']
        _ = (((n.choose k).choose M : ℝ) / ((n.choose k - 1).choose (M - 1) : ℝ)) *
              ((((n - j).choose k).choose (M - 1) : ℝ) / ((n.choose k).choose M : ℝ)) := by
            rw [hrat]
        _ = (((n - j).choose k).choose (M - 1) : ℝ) / ((n.choose k - 1).choose (M - 1) : ℝ) := by
            field_simp [hden1, hden2]
  have hsum_tend : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j * ratioTerm j n)
      atTop (𝓝 ((1 - Real.exp (-(k : ℝ) * lam)) ^ k)) := by
    have hlim : ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ j * (Real.exp (-(k : ℝ) * lam)) ^ j =
        (1 - Real.exp (-(k : ℝ) * lam)) ^ k := by
      have hbin := add_pow (-Real.exp (-(k : ℝ) * lam)) (1 : ℝ) k
      rw [show -Real.exp (-(k : ℝ) * lam) + 1 = 1 - Real.exp (-(k : ℝ) * lam) by ring] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, show -Real.exp (-(k : ℝ) * lam) = (-1 : ℝ) * Real.exp (-(k : ℝ) * lam)
        by ring, mul_pow]
      ring
    rw [← hlim]
    exact tendsto_finsetSum (Finset.range (k + 1)) fun j hj ↦
      ((hratio_tend j hj).const_mul _).congr fun _ ↦ by ring
  refine hsum_tend.congr' ?_
  filter_upwards [hev_dom] with n ⟨hkn, hM1, hMch⟩
  set M := Nat.floor (lam * (n : ℝ))
  set ℋ := erHypergraphs k n M
  set AllE := (Finset.univ : Finset (Fin n)).powersetCard k
  have hAllE_card : AllE.card = n.choose k := by
    dsimp only [AllE]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hℋ_card : ℋ.card = (n.choose k).choose M := card_erHypergraphs k n M
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hℋ_pos : (0 : ℝ) < (ℋ.card : ℝ) := by rw [hℋ_card]; exact_mod_cast Nat.choose_pos hMch
  have hIE : ∀ e ∈ AllE,
      (∑ H ∈ ℋ, if e ∈ H.edges ∧ ∀ v ∈ e, 2 ≤ (uniformHypergraphToMulti H).degree v
        then (1 : ℝ) else 0) =
      ((n.choose k - 1).choose (M - 1) : ℝ) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j * ratioTerm j n := by
    intro e he_all
    have he_card : e.card = k := (Finset.mem_powersetCard.mp he_all).2
    -- Pointwise inclusion-exclusion over `S ⊆ e`.
    have hpt : ∀ H ∈ ℋ,
        (if e ∈ H.edges ∧ ∀ v ∈ e, 2 ≤ (uniformHypergraphToMulti H).degree v then (1 : ℝ) else 0) =
        ∑ S ∈ e.powerset, (-1 : ℝ) ^ S.card *
          (if e ∈ H.edges ∧ ∀ v ∈ S, ∀ e' ∈ H.edges, e' ≠ e → v ∉ e' then (1 : ℝ) else 0) := by
      intro H _
      by_cases heH : e ∈ H.edges
      · let B : Finset (Fin n) := e.filter fun v ↦ ∀ e' ∈ H.edges, e' ≠ e → v ∉ e'
        have hdeg_iff : (∀ v ∈ e, 2 ≤ (uniformHypergraphToMulti H).degree v) ↔ B = ∅ := by
          constructor
          · intro hall
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            have hv' := Finset.mem_filter.mp hv
            have hge2 := hall v hv'.1
            rw [MultiHypergraph.degree_def] at hge2
            have hsub1 : (uniformHypergraphToMulti H).incEdges v ⊆ {e} := by
              intro e' he'
              rw [MultiHypergraph.mem_incEdges_iff, uniformHypergraphToMulti_edges] at he'
              rw [uniformHypergraphToMulti_inc_of_mem H he'.1] at he'
              rw [Finset.mem_singleton]
              by_contra hne
              exact hv'.2 e' he'.1 hne he'.2
            have hle1 : ((uniformHypergraphToMulti H).incEdges v).card ≤ 1 :=
              (Finset.card_le_card hsub1).trans (by simp)
            omega
          · intro hB v hv
            have hv_not : v ∉ B := hB ▸ Finset.notMem_empty v
            have hex : ∃ e' ∈ H.edges, e' ≠ e ∧ v ∈ e' := by
              by_contra hnot
              push Not at hnot
              exact hv_not (Finset.mem_filter.mpr ⟨hv, hnot⟩)
            obtain ⟨e', he'H, hne, hv_e'⟩ := hex
            rw [MultiHypergraph.degree_def]
            have hsub2 : ({e, e'} : Finset (Finset (Fin n))) ⊆
                (uniformHypergraphToMulti H).incEdges v := by
              intro x hx
              rw [MultiHypergraph.mem_incEdges_iff, uniformHypergraphToMulti_edges]
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact ⟨heH, by rw [uniformHypergraphToMulti_inc_of_mem H heH]; exact hv⟩
              · rw [Finset.mem_singleton.mp hx]
                exact ⟨he'H, by rw [uniformHypergraphToMulti_inc_of_mem H he'H]; exact hv_e'⟩
            calc 2 = ({e, e'} : Finset (Finset (Fin n))).card := (Finset.card_pair hne.symm).symm
              _ ≤ ((uniformHypergraphToMulti H).incEdges v).card := Finset.card_le_card hsub2
        have hrhs : ∑ S ∈ e.powerset, (-1 : ℝ) ^ S.card *
              (if e ∈ H.edges ∧ ∀ v ∈ S, ∀ e' ∈ H.edges, e' ≠ e → v ∉ e' then (1 : ℝ) else 0) =
            ∑ S ∈ B.powerset, (-1 : ℝ) ^ S.card := by
          have hsub : B.powerset ⊆ e.powerset :=
            Finset.powerset_mono.mpr (Finset.filter_subset _ _)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hcond : ∀ v ∈ S, ∀ e' ∈ H.edges, e' ≠ e → v ∉ e' := fun v hv ↦
              (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hv)).2
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨heH, hcond⟩ h), mul_one]
          · intro S hSe hSB
            have hnot : ¬ (∀ v ∈ S, ∀ e' ∈ H.edges, e' ≠ e → v ∉ e') := by
              intro hall
              exact hSB (Finset.mem_powerset.mpr fun v hv ↦
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hSe hv, hall v hv⟩)
            simp only [heH, hnot, and_false, ↓reduceIte, mul_zero]
        rw [hrhs]
        by_cases hB : B = ∅
        · rw [hB, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨heH, hdeg_iff.mpr hB⟩ h)]
        · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
          have hnot_deg : ¬ ∀ v ∈ e, 2 ≤ (uniformHypergraphToMulti H).degree v :=
            fun h ↦ hB (hdeg_iff.mp h)
          simp only [heH, hnot_deg, and_false, ↓reduceIte]
          have hzero : ∑ S ∈ B.powerset, (-1 : ℝ) ^ S.card = 0 := by
            have hcard_sum : ∑ S ∈ B.powerset, (-1 : ℝ) ^ S.card =
                ∑ j ∈ Finset.range (B.card + 1), (B.card.choose j : ℝ) * (-1 : ℝ) ^ j := by
              rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (B.card + 1))
                (g := Finset.card)
                (fun S hS ↦ Finset.mem_range.mpr
                  (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hfilt : B.powerset.filter (fun S ↦ S.card = j) = B.powersetCard j := by
                ext S; simp [Finset.mem_powersetCard, Finset.mem_powerset]
              have hconst : ∀ S ∈ B.powerset.filter (fun S ↦ S.card = j),
                  (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ j := fun S hS ↦ by
                rw [(Finset.mem_filter.mp hS).2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfilt, Finset.card_powersetCard,
                nsmul_eq_mul]
            rw [hcard_sum]
            have hbin := add_pow (-1 : ℝ) (1 : ℝ) B.card
            rw [neg_add_cancel, zero_pow hB_ne.card_pos.ne'] at hbin
            rw [hbin]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
          exact hzero.symm
      · simp [heH]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    have hcount_S : ∀ S ∈ e.powerset,
        (∑ H ∈ ℋ, (-1 : ℝ) ^ S.card *
          (if e ∈ H.edges ∧ ∀ v ∈ S, ∀ e' ∈ H.edges, e' ≠ e → v ∉ e' then (1 : ℝ) else 0)) =
        (-1 : ℝ) ^ S.card * (((n.choose k - 1).choose (M - 1) : ℝ) * ratioTerm S.card n) := by
      intro S hS
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      by_cases hS0 : S = ∅
      · subst hS0
        simp only [Finset.card_empty, ratioTerm, ↓reduceIte, mul_one]
        have hcnt0 : (ℋ.filter fun H ↦ e ∈ H.edges ∧
            ∀ v ∈ (∅ : Finset (Fin n)), ∀ e' ∈ H.edges, e' ≠ e → v ∉ e').card =
            (n.choose k - 1).choose (M - 1) := by
          have hP : ((AllE.erase e).powersetCard (M - 1)).card =
              (n.choose k - 1).choose (M - 1) := by
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem he_all, hAllE_card]
          rw [← hP]
          refine Finset.card_bij (fun H _ ↦ H.edges.erase e)
            (fun H hH ↦ by
              have h := Finset.mem_filter.mp hH
              rw [Finset.mem_powersetCard]
              refine ⟨fun e' he' ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he').1,
                Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                  H.edge_card e' (Finset.mem_erase.mp he').2⟩⟩,
                by rw [Finset.card_erase_of_mem h.2.1, mem_erHypergraphs_iff.mp h.1]⟩)
            (fun H₁ h1 H₂ h2 heq ↦ by
              have h1' := (Finset.mem_filter.mp h1).2.1
              have h2' := (Finset.mem_filter.mp h2).2.1
              have hedges : H₁.edges = H₂.edges := by
                rw [← Finset.insert_erase h1', ← Finset.insert_erase h2', heq]
              cases H₁; cases H₂; simp only at hedges; congr 1)
            (fun E' hE' ↦ by
              rw [Finset.mem_powersetCard] at hE'
              have he_ni : e ∉ E' := fun hm ↦ (Finset.mem_erase.mp (hE'.1 hm)).1 rfl
              let H : TauCeti.UniformHypergraph k (Fin n) :=
                ⟨insert e E', fun e' he' ↦ by
                  rcases Finset.mem_insert.mp he' with rfl | hm
                  · exact he_card
                  · exact (Finset.mem_powersetCard.mp (Finset.mem_erase.mp (hE'.1 hm)).2).2⟩
              refine ⟨H, Finset.mem_filter.mpr ⟨mem_erHypergraphs_iff.mpr ?_,
                Finset.mem_insert_self _ _, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩,
                Finset.erase_insert he_ni⟩
              dsimp only [H]; rw [Finset.card_insert_of_notMem he_ni, hE'.2]; omega)
        exact_mod_cast hcnt0
      · have hSc_ne : S.card ≠ 0 := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)).ne'
        dsimp only [ratioTerm]
        simp only [hSc_ne, ↓reduceIte]
        have hden_ne : ((n.choose k - 1).choose (M - 1) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : M - 1 ≤ n.choose k - 1)).ne'
        rw [mul_div_cancel₀ _ hden_ne]
        have hcntS : (ℋ.filter fun H ↦ e ∈ H.edges ∧
            ∀ v ∈ S, ∀ e' ∈ H.edges, e' ≠ e → v ∉ e').card =
            ((n - S.card).choose k).choose (M - 1) := by
          let Pool := ((Finset.univ : Finset (Fin n)) \ S).powersetCard k
          have hPool_card : Pool.card = (n - S.card).choose k := by
            dsimp only [Pool]
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
          have hP : (Pool.powersetCard (M - 1)).card = ((n - S.card).choose k).choose (M - 1) := by
            rw [Finset.card_powersetCard, hPool_card]
          rw [← hP]
          obtain ⟨v₀, hv₀S⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
          have hv₀e : v₀ ∈ e := Finset.mem_powerset.mp hS hv₀S
          refine Finset.card_bij (fun H _ ↦ H.edges.erase e)
            (fun H hH ↦ by
              have h := Finset.mem_filter.mp hH
              rw [Finset.mem_powersetCard]
              refine ⟨fun e' he' ↦ Finset.mem_powersetCard.mpr ⟨fun x hx ↦
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS ↦
                  h.2.2 x hxS e' (Finset.mem_erase.mp he').2 (Finset.mem_erase.mp he').1 hx⟩,
                H.edge_card e' (Finset.mem_erase.mp he').2⟩,
                by rw [Finset.card_erase_of_mem h.2.1, mem_erHypergraphs_iff.mp h.1]⟩)
            (fun H₁ h1 H₂ h2 heq ↦ by
              have h1' := (Finset.mem_filter.mp h1).2.1
              have h2' := (Finset.mem_filter.mp h2).2.1
              have hedges : H₁.edges = H₂.edges := by
                rw [← Finset.insert_erase h1', ← Finset.insert_erase h2', heq]
              cases H₁; cases H₂; simp only at hedges; congr 1)
            (fun E' hE' ↦ by
              rw [Finset.mem_powersetCard] at hE'
              have he_ni : e ∉ E' := fun hm ↦
                (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (hE'.1 hm)).1 hv₀e)).2 hv₀S
              let H : TauCeti.UniformHypergraph k (Fin n) :=
                ⟨insert e E', fun e' he' ↦ by
                  rcases Finset.mem_insert.mp he' with rfl | hm
                  · exact he_card
                  · exact (Finset.mem_powersetCard.mp (hE'.1 hm)).2⟩
              refine ⟨H, Finset.mem_filter.mpr ⟨mem_erHypergraphs_iff.mpr ?_,
                Finset.mem_insert_self _ _, fun v hvS e' he' hne hv_e' ↦ ?_⟩,
                Finset.erase_insert he_ni⟩
              · dsimp only [H]; rw [Finset.card_insert_of_notMem he_ni, hE'.2]; omega
              · have he'_in : e' ∈ E' := (Finset.mem_insert.mp he').resolve_left hne
                exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (hE'.1 he'_in)).1 hv_e')).2
                  hvS)
        exact_mod_cast hcntS
    rw [Finset.sum_congr rfl hcount_S]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := Finset.card)
      (fun S hS ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by
          rw [← he_card]; exact Finset.card_le_card (Finset.mem_powerset.mp hS)))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt : e.powerset.filter (fun S ↦ S.card = j) = e.powersetCard j := by
      ext S; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    have hconst : ∀ S ∈ e.powerset.filter (fun S ↦ S.card = j),
        (-1 : ℝ) ^ S.card * (((n.choose k - 1).choose (M - 1) : ℝ) * ratioTerm S.card n) =
        (-1 : ℝ) ^ j * (((n.choose k - 1).choose (M - 1) : ℝ) * ratioTerm j n) := fun S hS ↦ by
      rw [(Finset.mem_filter.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfilt, Finset.card_powersetCard, he_card,
      nsmul_eq_mul]
    ring
  rw [finsetExpect_eq_div]
  have hH_rew : ∀ H ∈ ℋ,
      finsetProb H.edges (fun e ↦ ∀ v ∈ e, 2 ≤ (uniformHypergraphToMulti H).degree v) =
      (∑ e ∈ AllE, if e ∈ H.edges ∧ ∀ v ∈ e, 2 ≤ (uniformHypergraphToMulti H).degree v
        then (1 : ℝ) else 0) / (M : ℝ) := by
    intro H hH
    rw [finsetProb_eq_div, mem_erHypergraphs_iff.mp hH, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1
    have hsub : H.edges ⊆ AllE := fun e he ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, H.edge_card e he⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e he ↦ by simp [he]
    · intro e _ he; simp [he]
  rw [Finset.sum_congr rfl hH_rew, ← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl hIE,
    Finset.sum_const, hAllE_card, nsmul_eq_mul, div_div, hℋ_card]
  have hch_id : (n.choose k) * (n.choose k - 1).choose (M - 1) = (n.choose k).choose M * M := by
    have h := Nat.add_one_mul_choose_eq (n.choose k - 1) (M - 1)
    rwa [Nat.sub_add_cancel (Nat.choose_pos hkn), Nat.sub_add_cancel hM1] at h
  have hch_r : (n.choose k : ℝ) * ((n.choose k - 1).choose (M - 1) : ℝ) =
      ((n.choose k).choose M : ℝ) * (M : ℝ) := by exact_mod_cast hch_id
  have hden_ne : ((n.choose k).choose M : ℝ) * (M : ℝ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Nat.choose_pos hMch).ne') hM_pos.ne'
  rw [← mul_assoc, hch_r, mul_comm (M : ℝ) _, mul_div_cancel_left₀ _ hden_ne]

end RegularCountMinComparison

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

section NonVacuity

/-- Non-vacuity witness for **Theorem 1** (`countMin_cormode_muthukrishnan`) using concrete
two-universal binary-matrix hashes (`n = 4` bits, `w = 2^3 = 8` buckets, `k = 2` rows,
`ε = 1 / 2`, `δ = 1 / 4`). -/
theorem nonvacuity_theorem1 (s : List (Cslib.BitString 4 × ℕ)) (p : Cslib.BitString 4) :
    1 - (1 / 4 : ℝ) ≤
      (Finset.dens {seeds : Fin 2 → (Fin 3 → Cslib.BitString 4) |
        ((Cslib.DataStructure.CountMin.estimate
          (fun r ↦ Cslib.DataStructure.CountMin.indexedHash (n := 4) (m := 3) (seeds r))
          (Cslib.DataStructure.CountMin.run
            (fun r ↦ Cslib.DataStructure.CountMin.indexedHash (n := 4) (m := 3) (seeds r)) s)
          p : ℝ) -
          (Cslib.DataStructure.CountMin.frequency s p : ℝ)) ≤
          (1 / 2 : ℝ) * (Cslib.DataStructure.CountMin.mass s : ℝ)} : ℝ) := by
  have hk : Real.log (1 / (1 / 4 : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    push_cast; rw [he2]; nlinarith
  have hw : Real.exp 1 / (1 / 2 : ℝ) ≤ ((2 ^ 3 : ℕ) : ℝ) := by
    have he : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    norm_num; linarith
  exact countMin_cormode_muthukrishnan (ε := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num)
    (k := 2) (w := 2 ^ 3) hk hw
    (Cslib.DataStructure.CountMin.indexedHash (n := 4) (m := 3))
    (Cslib.DataStructure.CountMin.isTwoUniversal_indexedHash 4 3) s p

/-- Non-vacuity witness for **Theorem 2** (`subcritical_relError_balanced` and
`subcritical_relError_uniform`) at both `k = 2` (`λ = 1 / 4 < 1 / 2`) and `k = 3`
(`λ = peelabilityThreshold 3 / 2 < peelabilityThreshold 3`). -/
theorem nonvacuity_theorem2 :
    (∃ M₂ : ℕ, ∀ n ≥ M₂, ∀ N ≥ M₂,
      1 - (1 / 10 : ℝ) ≤ finsetExpect (erHypergraphs 2 n (Nat.floor ((1 / 4 : ℝ) * (n : ℝ))))
        (fun H ↦ finsetExpect H.edges (fun e ↦
          balancedModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ 1 / 10)))) ∧
    (∃ M₃ : ℕ, ∀ n ≥ M₃, ∀ N ≥ M₃,
      1 - (1 / 10 : ℝ) ≤ finsetExpect
        (erHypergraphs 3 n (Nat.floor ((peelabilityThreshold 3 / 2) * (n : ℝ))))
        (fun H ↦ finsetExpect H.edges (fun e ↦
          uniformModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            0 < occCount seq (N * H.edges.card) e ∧
            relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ 1 / 10)))) := by
  have h3_pos : 0 < peelabilityThreshold 3 := peelabilityThreshold_pos (by omega)
  refine ⟨subcritical_relError_balanced (k := 2) le_rfl (by norm_num)
      (by rw [peelabilityThreshold_two]; norm_num) (by norm_num),
    subcritical_relError_uniform (k := 3) (by omega) (by linarith) (by linarith) (by norm_num)⟩

/-- Non-vacuity witness for **Theorem 3** (`supercritical_avgRelError_balanced`) at
`λ = 1 > 1/2`. -/
theorem nonvacuity_theorem3 :
    ∃ f : ℝ, 0 < f ∧ ∃ M₀ : ℕ, ∀ n ≥ M₀, ∀ N ≥ 1,
      1 - (1 / 10 : ℝ) ≤ finsetExpect (erHypergraphs 2 n (Nat.floor ((1 : ℝ) * (n : ℝ))))
        (fun H ↦ balancedModelProb (uniformHypergraphToMulti H) N (fun seq ↦
          f ≤ avgRelError (uniformHypergraphToMulti H) seq (N * H.edges.card))) := by
  obtain ⟨f, hf, hmain⟩ := supercritical_avgRelError_balanced (lam := 1) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hmain (ε := 1 / 10) (by norm_num)
  exact ⟨f, hf, M₀, hM₀⟩

/-- Non-vacuity witness for **Theorem 4** (`dualComplete_counter_and_relError_balanced`) on
`K_3'` (`n = 3`, `r = 2`, target error `1 / 2`). -/
theorem nonvacuity_theorem4 :
    ∀ (e : Fin 3),
      Tendsto (fun N ↦ balancedModelProb (dualCompleteGraph 3) N (fun seq ↦
        (1 / 10 : ℝ) ≤ |relError (dualCompleteGraph 3) seq
          (N * (dualCompleteGraph 3).edges.card) e - 1 / 2|)) atTop (𝓝 0) := by
  intro e
  have h := (dualComplete_counter_and_relError_balanced (n := 3) (by omega) (ε := 1 / 10)
    (by norm_num)).2 e
  simpa using h

end NonVacuity

end Papers.arxiv_2203_15496
