/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v2),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.BadColorEvents

import Papers.arxiv_2210_01327.OutGraphProb
import PaperLib.Combinatorics.Graph.Degree
import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bridge-Free Structure, Parallel Pairs, and Vertex Bounds in $G_{k,q}(n)$

This module formalizes Claim  (bridge-freeness of minimal FFMS counterexamples),
the repaired non-trivial vertex-set bound $|T| \le 2(\ell' - 1)$ together with a counterexample to
the stronger bound $|T| \le \frac{3}{2}(\ell - 1)$ on multigraphs with $2$-cycles, and the w.h.p.
parallel-pair bound in $G_{k\text{-out}}(n)$ from Deepak Bal, Alan Frieze, and Paweł Prałat,
*Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v2`):

- `no_bridges_of_min_badColorEvent`: Claim  — a minimal $\ell \ge 1$
  witnessing $\mathcal{A}_\ell$ induces a bridgeless subgraph $G_S$.
- `parallelPairCount`, `parallelPairCount_def`, `parallelPairCount_le_log_whp`:
  count of parallel vertex pairs in $G_{k\text{-out}}(n)$ and its w.h.p. $\le \log n$ bound.
- `nonTrivialVerts`, `nonTrivialVerts_def`, `mem_nonTrivialVerts_iff`,
  `ncard_nonTrivialVerts_le_of_bridgeless`: non-isolated vertices of a bridgeless
  violation $G_S$ and repaired size bounds $|T| \le 2(\ell' - 1)$ and
  $2|T| \le 3(\ell' - 1) + \mathrm{parallelPairCount}$.
- `section3_eq3_counterexample`: concrete witness (`n = 14, k = 2, q = 13, \ell = 8`)
  satisfying all standing hypotheses with $|T| = 11 > 3(\ell - 1)/2 = 21/2$.

## Source correspondence

- `Rkout.tex` (Section 3 preamble, Claim ,
  lines 339–369).

## Formalization Notes

- Lines 349–368 (`Rkout.tex`) claim every non-trivial bridgeless component has at least $3$
  vertices, yielding $|T| \le \frac{3}{2}(\ell - 1)$ and $\mathcal{A}_\ell \subseteq
  \mathcal{B}_\ell$. In multigraphs $G_{k\text{-out}}$, parallel pairs form $2$-vertex
  bridgeless components (`section3_eq3_counterexample` at `n = 14, k = 2, q = 13, \ell = 8`
  has $|T| = 11 > 21/2$). We prove the repaired bound $|T| \le 2(\ell' - 1)$ together with
  $2|T| \le 3(\ell' - 1) + \mathrm{parallelPairCount}$ and $\mathrm{parallelPairCount} \le
  \log n$ w.h.p.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

/-! ### Claim 1 (`bridges`), Parallel Pairs, and Repaired Vertex-Set Bounds -/

section BridgesAndSize

private lemma componentCount_le_of_le_vertexSet_eq {α β : Type*} {G₁ G₂ : Graph α β}
    [Finite V(G₁)] (hle : G₁ ≤ G₂) (hV : V(G₁) = V(G₂)) :
    G₂.componentCount ≤ G₁.componentCount := by
  have _ : Finite G₁.toSimpleGraph.ConnectedComponent :=
    Finite.of_equiv _ G₁.connectedComponentEquiv
  let φ : G₁.toSimpleGraph.ConnectedComponent → G₂.toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (toSimpleGraphHomOfLE hle)
  have hsurj : Function.Surjective φ := fun C ↦ C.ind fun v ↦ by
    have hv1 : v.1 ∈ V(G₁) := by rw [hV]; exact v.2
    exact ⟨G₁.toSimpleGraph.connectedComponentMk ⟨v.1, hv1⟩, by
      dsimp [φ]
      exact congrArg G₂.toSimpleGraph.connectedComponentMk
        (Subtype.ext (coe_toSimpleGraphHomOfLE_apply hle _))⟩
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph]
  exact Nat.card_le_card_of_surjective φ hsurj

/-- **Claim 1**: if `ω ∉ badColorEvent n k q (ℓ - 1) hq` (`1 ≤ ℓ`), then any
colour subset `I` of size `ℓ` witnessing `badColorEvent n k q ℓ hq` induces a bridgeless subgraph
`G_S`. -/
theorem no_bridges_of_min_badColorEvent {n k q ℓ : ℕ} (hq : 0 < q) (hℓ : 1 ≤ ℓ)
    (ω : ColouredOutConfig n k) (hprev : ω ∉ badColorEvent n k q (ℓ - 1) hq)
    {I : Finset (Fin q)} (hI : I.card = ℓ)
    (hcomp : q - I.card + 2 ≤
      ((outGraph ω.1).restrict
        ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))).componentCount) :
    ∀ e ∈ E((outGraph ω.1).restrict
        ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))),
      ¬ ((outGraph ω.1).restrict
        ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))).IsBridge e := by
  intro e he hbr
  let c := colouredOutColoring hq ω e
  let E_I := (outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q))
  let H := (outGraph ω.1).restrict E_I
  change H.IsBridge e at hbr
  change q - I.card + 2 ≤ H.componentCount at hcomp
  have he_E : e ∈ E_I := by
    change e ∈ E(H) at he
    rwa [edgeSet_restrict, Set.inter_eq_right.mpr (colorEdges_subset_edgeSet _ _ _)] at he
  have hcI : c ∈ I := he_E.2
  let I' := I.erase c
  have hI'card : I'.card = ℓ - 1 := by rw [Finset.card_erase_of_mem hcI, hI]
  let E_I' := (outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I' : Set (Fin q))
  let H' := (outGraph ω.1).restrict E_I'
  have hsub_le : H' ≤ H.deleteEdges {e} := by
    refine ⟨by simp [H', H], fun f x y hf ↦ ?_⟩
    rw [restrict_isLink] at hf
    rw [deleteEdges_isLink, restrict_isLink]
    have hfI' : colouredOutColoring hq ω f ∈ I' := hf.1.2
    have hfc : colouredOutColoring hq ω f ≠ c := (Finset.mem_erase.mp hfI').1
    have hfe : f ≠ e := fun h ↦ hfc (congrArg (colouredOutColoring hq ω) h)
    exact ⟨⟨⟨hf.1.1, Finset.erase_subset _ _ hfI'⟩, hf.2⟩, hfe⟩
  have hV_eq : V(H') = V(H.deleteEdges {e}) := by simp [H', H]
  have _ : Finite V(H) := by rw [vertexSet_restrict]; exact finite_vertexSet_outGraph ω.1
  have _ : Finite V(H') := by rw [vertexSet_restrict]; exact finite_vertexSet_outGraph ω.1
  have _ : Finite V(H.deleteEdges {e}) := by
    rw [vertexSet_deleteEdges, vertexSet_restrict]; exact finite_vertexSet_outGraph ω.1
  have hdel := hbr.componentCount_deleteEdges
  have hmono := componentCount_le_of_le_vertexSet_eq hsub_le hV_eq
  have hI_le : I.card ≤ q := by simpa [Fintype.card_fin] using I.card_le_univ
  have hbad' : ω ∈ badColorEvent n k q (ℓ - 1) hq := by
    refine ⟨I', hI'card, ?_⟩
    change q - I'.card + 2 ≤ H'.componentCount
    omega
  exact hprev hbad'

/-- Number of unordered pairs `{u, v}` (`u < v`) joined by at least two parallel edges in
`outGraph S`. -/
noncomputable def parallelPairCount {n k : ℕ} (S : OutChoice n k) : ℕ :=
  {p : Fin n × Fin n | p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
    (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2}.ncard

/-- Unfolding characterization of `parallelPairCount`. -/
theorem parallelPairCount_def {n k : ℕ} (S : OutChoice n k) :
    parallelPairCount S = {p : Fin n × Fin n | p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
      (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2}.ncard := rfl

private lemma parallelPairCount_sum_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hn2 : 2 ≤ n) :
    (∑ S : OutChoice n k, (parallelPairCount S : ℝ)) / (Fintype.card (OutChoice n k) : ℝ) ≤
      (k : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 := by
  classical
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
  have hswap : ∑ S : OutChoice n k, (parallelPairCount S : ℝ) =
      ∑ p ∈ P, ((Finset.univ.filter fun S : OutChoice n k ↦
        p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1).card : ℝ) := by
    have h_inner : ∀ S : OutChoice n k, (parallelPairCount S : ℝ) =
        ∑ p ∈ P, if p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1 then (1 : ℝ) else 0 := fun S ↦ by
      have hset : {p : Fin n × Fin n | p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
            (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2} =
          ((Finset.univ.filter fun p : Fin n × Fin n ↦
            p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
              (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2 : Finset _) :
            Set _) := by ext p; simp
      rw [parallelPairCount_def, hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
      have hite : ∀ p : Fin n × Fin n,
          ((if p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
              (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2
            then 1 else 0 : ℕ) : ℝ) =
          if p ∈ P then (if p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1 then (1 : ℝ) else 0) else 0 := by
        intro p
        by_cases hlt : p.1 < p.2
        · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have hne : p.1 ≠ p.2 := hlt.ne
          have hiff : (∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
              (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2) ↔
              p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1 := by
            constructor
            · rintro ⟨e₁, e₂, hene, h1, h2⟩
              have hfst : ∀ e : Fin n × Fin k, (outGraph S).IsLink e p.1 p.2 →
                  (e.1 = p.1 ∧ outNeighbor S p.1 e.2 = p.2) ∨
                  (e.1 = p.2 ∧ outNeighbor S p.2 e.2 = p.1) := fun e h ↦ by
                rcases (outGraph_isLink S e p.1 p.2).mp h with ⟨ha, hb⟩ | ⟨hb, ha⟩
                · exact Or.inl ⟨ha.symm, ha ▸ hb.symm⟩
                · exact Or.inr ⟨hb.symm, hb ▸ ha.symm⟩
              rcases hfst e₁ h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
                rcases hfst e₂ h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
              · exact absurd (Prod.ext (h1a.trans h2a.symm)
                  (outNeighbor_injective S p.1 (h1b.trans h2b.symm))) hene
              · exact ⟨(outNeighbor_mem_iff_exists S p.1 p.2).mpr ⟨e₁.2, h1b⟩,
                  (outNeighbor_mem_iff_exists S p.2 p.1).mpr ⟨e₂.2, h2b⟩⟩
              · exact ⟨(outNeighbor_mem_iff_exists S p.1 p.2).mpr ⟨e₂.2, h2b⟩,
                  (outNeighbor_mem_iff_exists S p.2 p.1).mpr ⟨e₁.2, h1b⟩⟩
              · exact absurd (Prod.ext (h1a.trans h2a.symm)
                  (outNeighbor_injective S p.2 (h1b.trans h2b.symm))) hene
            · rintro ⟨h1, h2⟩
              obtain ⟨j₁, hj₁⟩ := (outNeighbor_mem_iff_exists S p.1 p.2).mp h1
              obtain ⟨j₂, hj₂⟩ := (outNeighbor_mem_iff_exists S p.2 p.1).mp h2
              exact ⟨(p.1, j₁), (p.2, j₂), fun h ↦ hne (congrArg Prod.fst h),
                (outGraph_isLink S _ p.1 p.2).mpr (Or.inl ⟨rfl, hj₁.symm⟩),
                (outGraph_isLink S _ p.1 p.2).mpr (Or.inr ⟨rfl, hj₂.symm⟩)⟩
          have h1 : (p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
                (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2) ↔
              (p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1) :=
            ⟨fun h ↦ hiff.mp h.2, fun h ↦ ⟨hlt, hiff.mpr h⟩⟩
          simp only [hpP, h1, ↓reduceIte, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        · have hpP : p ∉ P := fun h ↦ hlt (Finset.mem_filter.mp h).2
          have hnot : ¬ (p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
              (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2) :=
            fun h ↦ hlt h.1
          simp only [hpP, hnot, ↓reduceIte, Nat.cast_zero]
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    calc ∑ S : OutChoice n k, (parallelPairCount S : ℝ)
        = ∑ S : OutChoice n k, ∑ p ∈ P,
            if p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun S _ ↦ h_inner S
      _ = ∑ p ∈ P, ∑ S : OutChoice n k,
            if p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1 then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, ((Finset.univ.filter fun S : OutChoice n k ↦
            p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1).card : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum]; simp [Nat.cast_ite]
  rw [hswap, Finset.sum_div]
  have hterm : ∀ p ∈ P, ((Finset.univ.filter fun S : OutChoice n k ↦
        p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1).card : ℝ) / (Fintype.card (OutChoice n k) : ℝ) ≤
      ((k : ℝ) / ((n : ℝ) - 1)) ^ 2 := fun ⟨u, v⟩ hp ↦ by
    have huv : u ≠ v := (Finset.mem_filter.mp hp).2.ne
    let D : Finset (Fin n × Fin n) := {(u, v), (v, u)}
    have hD : D.card = 2 := Finset.card_pair (fun h ↦ huv (congrArg Prod.fst h))
    have heq : (Finset.univ.filter fun S : OutChoice n k ↦ v ∈ (S u).1 ∧ u ∈ (S v).1) =
        Finset.univ.filter fun S : OutChoice n k ↦ ∀ e ∈ D, e.2 ∈ (S e.1).1 := by
      ext S; simp [D]
    rw [heq, ← kOutProb_real_setOf hkn, ← hD]
    exact kOutProb_directed_edges_le hkn D (fun e he ↦ by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> [exact huv; exact huv.symm])
      (fun w ↦ (Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [D, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;> simp_all).trans hk)
  have hP_le : (P.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hc : P.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    exact_mod_cast (by simpa [sq] using hc)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  calc ∑ p ∈ P, ((Finset.univ.filter fun S : OutChoice n k ↦
          p.2 ∈ (S p.1).1 ∧ p.1 ∈ (S p.2).1).card : ℝ) / (Fintype.card (OutChoice n k) : ℝ)
      ≤ ∑ _p ∈ P, ((k : ℝ) / ((n : ℝ) - 1)) ^ 2 := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * ((k : ℝ) / ((n : ℝ) - 1)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * ((k : ℝ) / ((n : ℝ) - 1)) ^ 2 := by gcongr
    _ = (k : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 := by ring

/-- For every fixed `k ≥ 2`, w.h.p. in $G_{k\text{-out}}(n)$, `parallelPairCount S ≤ Real.log n`. -/
theorem parallelPairCount_le_log_whp (k : ℕ) (hk : 2 ≤ k) :
    Whp fun n ↦ (kOutProb n k).real {S | (parallelPairCount S : ℝ) ≤ Real.log n} := by
  classical
  apply Whp.of_one_sub_tendsto_zero
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend : Filter.Tendsto (fun n : ℕ ↦ (4 * (k : ℝ) ^ 2) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb (by omega)
    linarith [measureReal_le_one (μ := kOutProb n k)
      (s := {S | (parallelPairCount S : ℝ) ≤ Real.log n})]
  · filter_upwards [Filter.eventually_ge_atTop (max 2 (k + 1)), hlog.eventually_gt_atTop 0]
      with n hn hln
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hkn : k ≤ n - 1 := by have := le_trans (le_max_right _ _) hn; omega
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb hkn
    have hcompl : 1 - (kOutProb n k).real {S | (parallelPairCount S : ℝ) ≤ Real.log n} =
        (kOutProb n k).real {S | Real.log n < (parallelPairCount S : ℝ)} := by
      have hc : {S : OutChoice n k | Real.log n < (parallelPairCount S : ℝ)} =
          ({S | (parallelPairCount S : ℝ) ≤ Real.log n})ᶜ := by ext S; simp [not_le]
      rw [hc, measureReal_compl MeasurableSet.of_discrete]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [hcompl, kOutProb_real_setOf hkn]
    have hSpos : (0 : ℝ) < (Fintype.card (OutChoice n k) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_outChoice hkn))
    have hmarkov : ((Finset.univ.filter fun S : OutChoice n k ↦
          Real.log n < (parallelPairCount S : ℝ)).card : ℝ) * Real.log n ≤
        ∑ S : OutChoice n k, (parallelPairCount S : ℝ) := by
      calc ((Finset.univ.filter fun S : OutChoice n k ↦
              Real.log n < (parallelPairCount S : ℝ)).card : ℝ) * Real.log n
          = ∑ _S ∈ Finset.univ.filter (fun S : OutChoice n k ↦
              Real.log n < (parallelPairCount S : ℝ)), Real.log n := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ Finset.univ.filter (fun S : OutChoice n k ↦
              Real.log n < (parallelPairCount S : ℝ)), (parallelPairCount S : ℝ) :=
            Finset.sum_le_sum fun S hS ↦ (Finset.mem_filter.mp hS).2.le
        _ ≤ ∑ S : OutChoice n k, (parallelPairCount S : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun S ↦ Nat.cast_nonneg _
    have hsum := parallelPairCount_sum_le (by omega : 1 ≤ k) hkn hn2
    have hrat : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      rw [div_le_iff₀ (by linarith)]; linarith
    have hexp : (∑ S : OutChoice n k, (parallelPairCount S : ℝ)) /
        (Fintype.card (OutChoice n k) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      refine hsum.trans ?_
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have h0 : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := div_nonneg (Nat.cast_nonneg n) (by linarith)
      have hsq : ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 ≤ 4 := by nlinarith [hrat, h0]
      nlinarith [sq_nonneg (k : ℝ)]
    rw [div_le_div_iff₀ hSpos hln]
    calc ((Finset.univ.filter fun S : OutChoice n k ↦
            Real.log n < (parallelPairCount S : ℝ)).card : ℝ) * Real.log n
        ≤ ∑ S : OutChoice n k, (parallelPairCount S : ℝ) := hmarkov
      _ ≤ 4 * (k : ℝ) ^ 2 * (Fintype.card (OutChoice n k) : ℝ) :=
          (div_le_iff₀ hSpos).mp hexp

/-- Non-isolated vertices of a multigraph `H`: vertices incident with at least one edge of `H`. -/
def nonTrivialVerts {α β : Type*} (H : Graph α β) : Set α :=
  {v ∈ V(H) | ∃ e, H.Inc e v}

/-- Definitional unfolding of `nonTrivialVerts`. -/
theorem nonTrivialVerts_def {α β : Type*} (H : Graph α β) :
    nonTrivialVerts H = {v ∈ V(H) | ∃ e, H.Inc e v} := rfl

/-- Membership characterization of `nonTrivialVerts`. -/
@[simp, grind =]
theorem mem_nonTrivialVerts_iff {α β : Type*} (H : Graph α β) (v : α) :
    v ∈ nonTrivialVerts H ↔ ∃ e, H.Inc e v :=
  ⟨fun h ↦ h.2, fun ⟨e, he⟩ ↦ ⟨he.vertex_mem, e, he⟩⟩

private lemma walk_isTrail_of_isLink_cons {α β : Type*} {G : Graph α β} {u : α}
    (p : G.Walk u u) (hp : p.IsTrail) (hpos : 0 < p.length) : ¬ G.IsForest := by
  cases p with
  | nil => simp at hpos
  | @cons _ w _ e h q =>
    intro hF
    have hbr : G.IsBridge e := hF.isBridge h.edge_mem
    have he_not : e ∉ q.edges := ((Walk.isTrail_cons e h q).mp hp).2
    have hnot_re : e ∉ q.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
    exact hnot_re ((h.isBridge_iff_forall_walk_mem_edges.mp hbr) q.reverse)

private lemma mem_nonTrivialVerts_iff_exists_component {n k : ℕ} (S : OutChoice n k)
    {H : Graph (Fin n) (Fin n × Fin k)} (hHS : H ≤ outGraph S) (v : Fin n) :
    v ∈ nonTrivialVerts H ↔
      ∃ C : H.ConnectedComponent, v ∈ V(C.1) ∧ 2 ≤ V(C.1).ncard := by
  have _ : H.Loopless := ⟨fun e x hx ↦
    (instLooplessOutGraph S).not_isLoopAt e x (Graph.IsLoopAt.mono hHS hx)⟩
  have _ : Finite V(H) := Set.Finite.to_subtype
    ((Set.toFinite V(outGraph S)).subset hHS.vertexSet_mono)
  constructor
  · rintro ⟨hv, e, he⟩
    obtain ⟨y, hy⟩ := he
    have hne' : v ≠ y := hy.ne
    let C := H.connectedComponentOf v hv
    have hyC : y ∈ V(C.1) := (mem_vertexSet_connectedComponentOf_iff hv).mpr hy.reachable
    have hvC : v ∈ V(C.1) := mem_vertexSet_connectedComponentOf_self hv
    have hsub : ({v, y} : Set (Fin n)) ⊆ V(C.1) := fun z hz ↦ by
      rcases hz with rfl | rfl <;> assumption
    have h2 : 2 ≤ ({v, y} : Set (Fin n)).ncard := by
      rw [Set.ncard_pair hne']
    have hVfin : V(C.1).Finite := (Set.toFinite V(H)).subset C.property.le.vertexSet_mono
    exact ⟨C, hvC, h2.trans (Set.ncard_le_ncard hsub hVfin)⟩
  · rintro ⟨C, hvC, h2⟩
    have hVfin : Finite V(C.1) := Set.Finite.to_subtype
      ((Set.toFinite V(H)).subset C.property.le.vertexSet_mono)
    have hnot_sub : ¬ V(C.1).Subsingleton := fun hsub ↦ by
      have hsub' : V(C.1) ⊆ {v} := fun y hy ↦ hsub hy hvC
      have := (Set.ncard_le_ncard hsub').trans_eq (Set.ncard_singleton v)
      omega
    rw [Set.not_subsingleton_iff] at hnot_sub
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot_sub
    have hv_ne : ∃ w ∈ V(C.1), w ≠ v := by
      by_cases hxv : x = v
      · exact ⟨y, hy, fun h ↦ hxy (hxv.trans h.symm)⟩
      · exact ⟨x, hx, hxv⟩
    obtain ⟨w, hwC, hwv⟩ := hv_ne
    have hreach : C.1.Reachable v w :=
      (connected_iff_forall_reachable.mp C.property.connected).2 hvC hwC
    exact hreach.elim fun p ↦ by
      cases p with
      | nil => exact absurd rfl hwv
      | @cons _ z _ e h _ =>
        exact (mem_nonTrivialVerts_iff H v).mpr ⟨e, (Graph.IsLink.mono C.property.le h).inc_left⟩

/-- **Repaired structural bounds for Section 3 preamble**: for any bridgeless subgraph
`H ≤ outGraph S` on `V(H) = Set.univ`, the non-isolated vertex set `T := nonTrivialVerts H`
satisfies `T.ncard ≤ E(H).ncard ≤ k * T.ncard`, `T.ncard ≤ 2 * (n - H.componentCount)`, and
`2 * T.ncard ≤ 3 * (n - H.componentCount) + parallelPairCount S`. -/
theorem ncard_nonTrivialVerts_le_of_bridgeless {n k : ℕ} (S : OutChoice n k)
    {H : Graph (Fin n) (Fin n × Fin k)} (hHS : H ≤ outGraph S) (hV : V(H) = Set.univ)
    (hnb : ∀ e ∈ E(H), ¬ H.IsBridge e) :
    (nonTrivialVerts H).ncard ≤ E(H).ncard ∧
      E(H).ncard ≤ k * (nonTrivialVerts H).ncard ∧
      (nonTrivialVerts H).ncard ≤ 2 * (n - H.componentCount) ∧
      2 * (nonTrivialVerts H).ncard ≤ 3 * (n - H.componentCount) + parallelPairCount S ∧
      ∀ e ∈ E(H), e.1 ∈ nonTrivialVerts H ∧ outNeighbor S e.1 e.2 ∈ nonTrivialVerts H := by
  classical
  have _ : H.Loopless := ⟨fun e x hx ↦
    (instLooplessOutGraph S).not_isLoopAt e x (Graph.IsLoopAt.mono hHS hx)⟩
  have _ : Finite V(H) := by rw [hV]; infer_instance
  have _ : Finite E(H) := Set.Finite.to_subtype
    ((Set.toFinite E(outGraph S)).subset hHS.edgeSet_mono)
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let compV (C : H.ConnectedComponent) : Finset (Fin n) := Finset.univ.filter fun x ↦ x ∈ V(C.1)
  have hcompV_card (C : H.ConnectedComponent) : (compV C).card = V(C.1).ncard := by
    rw [show V(C.1) = (compV C : Set (Fin n)) from by ext x; simp [compV], Set.ncard_coe_finset]
  have hcompV_ge1 (C : H.ConnectedComponent) : 1 ≤ V(C.1).ncard := by
    rw [← hcompV_card]; obtain ⟨x, hx⟩ := C.property.nonempty
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let Cs : Finset H.ConnectedComponent := Finset.univ
  let Cs1 := Cs.filter fun C ↦ V(C.1).ncard = 1
  let CsGe2 := Cs.filter fun C ↦ 2 ≤ V(C.1).ncard
  let Cs2 := Cs.filter fun C ↦ V(C.1).ncard = 2
  let Cs3 := Cs.filter fun C ↦ 3 ≤ V(C.1).ncard
  have hCs_part : Cs = Cs1 ∪ CsGe2 := by
    ext C; simp only [Cs, Cs1, CsGe2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    rcases Nat.eq_or_lt_of_le (hcompV_ge1 C) with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr h1
  have hCs_disj : Disjoint Cs1 CsGe2 := Finset.disjoint_left.mpr fun C h1 h2 ↦ by
    simp only [Cs1, CsGe2, Finset.mem_filter] at h1 h2; omega
  have hGe2_part : CsGe2 = Cs2 ∪ Cs3 := by
    ext C; simp only [Cs, CsGe2, Cs2, Cs3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h
      rcases Nat.eq_or_lt_of_le h with h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr h2
    · rintro (h | h) <;> omega
  have hGe2_disj : Disjoint Cs2 Cs3 := Finset.disjoint_left.mpr fun C h1 h2 ↦ by
    simp only [Cs2, Cs3, Finset.mem_filter] at h1 h2; omega
  have hC_sum_n : ∑ C ∈ Cs, V(C.1).ncard = n := by
    have hpart : (Finset.univ : Finset (Fin n)).card = ∑ C ∈ Cs, (compV C).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x : Fin n ↦ H.connectedComponentOf x (hV ▸ Set.mem_univ x))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun C _ ↦ congrArg Finset.card ?_
      ext x; simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ hx ▸ mem_vertexSet_connectedComponentOf_self _,
        fun hx ↦ (C.eq_connectedComponentOf hx).symm⟩
    simp_rw [hcompV_card] at hpart
    simpa [Finset.card_univ, Fintype.card_fin] using hpart.symm
  let Tfin : Finset (Fin n) := Finset.univ.filter fun v ↦ v ∈ nonTrivialVerts H
  have hT_ncard : (nonTrivialVerts H).ncard = Tfin.card := by
    rw [show nonTrivialVerts H = (Tfin : Set (Fin n)) from by ext v; simp [Tfin],
      Set.ncard_coe_finset]
  have hT_sum : Tfin.card = ∑ C ∈ CsGe2, V(C.1).ncard := by
    have hdisj : (CsGe2 : Set H.ConnectedComponent).PairwiseDisjoint compV := by
      intro C₁ _ C₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
      rw [Finset.mem_filter] at hx1 hx2
      exact (C₁.eq_connectedComponentOf hx1.2).trans (C₂.eq_connectedComponentOf hx2.2).symm
    have hT_eq : Tfin = CsGe2.biUnion compV := by
      ext v; simp only [Tfin, CsGe2, Cs, compV, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      rw [mem_nonTrivialVerts_iff_exists_component S hHS v]
      exact ⟨fun ⟨C, h1, h2⟩ ↦ ⟨C, h2, h1⟩, fun ⟨C, h2, h1⟩ ↦ ⟨C, h1, h2⟩⟩
    rw [hT_eq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun C _ ↦ hcompV_card C
  have hCs_card : H.componentCount = Cs.card := by
    rw [componentCount_def, Finset.card_univ, Nat.card_eq_fintype_card]
  have h1_sum : ∑ C ∈ Cs1, V(C.1).ncard = Cs1.card := by
    rw [Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.mp hC).2, Finset.sum_const, smul_eq_mul,
      mul_one]
  have hn_split : n = Cs1.card + Tfin.card := by
    have hsum_eq : ∑ C ∈ Cs, V(C.1).ncard = Cs1.card + Tfin.card := by
      rw [hCs_part, Finset.sum_union hCs_disj, h1_sum, hT_sum]
    exact hC_sum_n.symm.trans hsum_eq
  have hc_split : H.componentCount = Cs1.card + CsGe2.card := by
    rw [hCs_card, hCs_part, Finset.card_union_of_disjoint hCs_disj]
  have hsub_eq : n - H.componentCount = Tfin.card - CsGe2.card := by omega
  have h2Ge2 : 2 * CsGe2.card ≤ Tfin.card := by
    rw [hT_sum, show 2 * CsGe2.card = ∑ _C ∈ CsGe2, 2 from by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]]
    exact Finset.sum_le_sum fun C hC ↦ (Finset.mem_filter.mp hC).2
  have hT_le_2 : (nonTrivialVerts H).ncard ≤ 2 * (n - H.componentCount) := by
    rw [hT_ncard, hsub_eq]; omega
  have hC_ge (C : H.ConnectedComponent) (h2 : 2 ≤ V(C.1).ncard) :
      V(C.1).ncard ≤ E(C.1).ncard := by
    have hVc : Finite V(C.1) := Set.Finite.to_subtype
      ((Set.toFinite V(H)).subset C.property.le.vertexSet_mono)
    have hEc : Finite E(C.1) := Set.Finite.to_subtype
      ((Set.toFinite E(H)).subset C.property.le.edgeSet_mono)
    have hle := @ncard_vertexSet_le_ncard_edgeSet_add_componentCount _ _ C.1 hVc hEc
    rw [componentCount_eq_one_iff.mpr C.property.connected] at hle
    by_contra hlt; push Not at hlt
    have heq : V(C.1).ncard = E(C.1).ncard + 1 := by omega
    have htree : C.1.IsTree := (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ C.1 hVc hEc).mpr
      ⟨C.property.connected, heq⟩
    have he_ne : E(C.1).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem, Set.ncard_empty] at heq; omega
    obtain ⟨e, heC⟩ := he_ne
    have hbrC : C.1.IsBridge e := htree.isForest.isBridge heC
    exact hnb e (C.property.le.edgeSet_mono heC)
      (hbrC.of_isClosedSubgraph C.property.isClosedSubgraph)
  have hT_le_E : (nonTrivialVerts H).ncard ≤ E(H).ncard := by
    rw [hT_ncard, hT_sum]
    let compE (C : H.ConnectedComponent) : Finset (Fin n × Fin k) :=
      Finset.univ.filter fun e ↦ e ∈ E(C.1)
    have hcompE_card (C : H.ConnectedComponent) : (compE C).card = E(C.1).ncard := by
      rw [show E(C.1) = (compE C : Set _) from by ext e; simp [compE], Set.ncard_coe_finset]
    have hE_disj : (CsGe2 : Set H.ConnectedComponent).PairwiseDisjoint compE := by
      intro C₁ _ C₂ _ hne
      refine Finset.disjoint_left.mpr fun e he1 he2 ↦ hne ?_
      rw [Finset.mem_filter] at he1 he2
      obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he1.2
      have hxy2 : C₂.1.IsLink e x y := (C₂.property.le.isLink_iff he2.2).mpr
        ((C₁.property.le.isLink_iff he1.2).mp hxy)
      exact (C₁.eq_connectedComponentOf hxy.left_mem).trans
        (C₂.eq_connectedComponentOf hxy2.left_mem).symm
    let Efin : Finset (Fin n × Fin k) := Finset.univ.filter fun e ↦ e ∈ E(H)
    have hE_ncard : E(H).ncard = Efin.card := by
      rw [show E(H) = (Efin : Set _) from by ext e; simp [Efin], Set.ncard_coe_finset]
    have hsub : CsGe2.biUnion compE ⊆ Efin := fun e he ↦ by
      obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C.property.le.edgeSet_mono (Finset.mem_filter.mp heC).2⟩
    calc ∑ C ∈ CsGe2, V(C.1).ncard
        ≤ ∑ C ∈ CsGe2, E(C.1).ncard :=
          Finset.sum_le_sum fun C hC ↦ hC_ge C (Finset.mem_filter.mp hC).2
      _ = ∑ C ∈ CsGe2, (compE C).card := Finset.sum_congr rfl fun C _ ↦ (hcompE_card C).symm
      _ = (CsGe2.biUnion compE).card := (Finset.card_biUnion hE_disj).symm
      _ ≤ Efin.card := Finset.card_le_card hsub
      _ = E(H).ncard := hE_ncard.symm
  have hCs2_le : Cs2.card ≤ parallelPairCount S := by
    have hset_par : {p : Fin n × Fin n | p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
          (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2} =
        ((Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
            (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2 : Finset _) :
          Set _) := by ext p; simp
    rw [parallelPairCount_def, hset_par, Set.ncard_coe_finset]
    let parPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
      p.1 < p.2 ∧ ∃ e₁ e₂ : Fin n × Fin k, e₁ ≠ e₂ ∧
        (outGraph S).IsLink e₁ p.1 p.2 ∧ (outGraph S).IsLink e₂ p.1 p.2
    have hpair_of (C : H.ConnectedComponent) (hC : C ∈ Cs2) :
        ∃ p : Fin n × Fin n, p ∈ parPairs ∧ p.1 ∈ V(C.1) ∧ p.2 ∈ V(C.1) := by
      have h2 : V(C.1).ncard = 2 := (Finset.mem_filter.mp hC).2
      have hcard2 : (compV C).card = 2 := by rw [hcompV_card, h2]
      obtain ⟨u, v, huv, hCeq⟩ := Finset.card_eq_two.mp hcard2
      have huC : u ∈ V(C.1) := (Finset.mem_filter.mp (hCeq ▸ Finset.mem_insert_self u {v})).2
      have hvC : v ∈ V(C.1) :=
        (Finset.mem_filter.mp (hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      have hVsub : ∀ w ∈ V(C.1), w = u ∨ w = v := fun w hw ↦ by
        have hw' : w ∈ compV C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        rw [hCeq] at hw'; simpa using hw'
      have hE2 : 2 ≤ E(C.1).ncard := by linarith [hC_ge C (by omega)]
      let EC : Finset (Fin n × Fin k) := Finset.univ.filter fun e ↦ e ∈ E(C.1)
      have hEC_card : 2 ≤ EC.card := by
        rw [show E(C.1) = (EC : Set _) from by ext e; simp [EC], Set.ncard_coe_finset] at hE2
        exact hE2
      obtain ⟨e₁, he1, e₂, he2, hene⟩ := Finset.one_lt_card.mp (by omega : 1 < EC.card)
      have hlink_uv : ∀ e ∈ EC, (outGraph S).IsLink e u v := fun e he ↦ by
        have heC : e ∈ E(C.1) := (Finset.mem_filter.mp he).2
        obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet heC
        have hxy_ne : x ≠ y := (Graph.IsLink.mono (C.property.le.trans hHS) hxy).ne
        rcases hVsub x hxy.left_mem with rfl | rfl <;>
          rcases hVsub y hxy.right_mem with rfl | rfl
        · exact absurd rfl hxy_ne
        · exact Graph.IsLink.mono (C.property.le.trans hHS) hxy
        · exact (Graph.IsLink.mono (C.property.le.trans hHS) hxy).symm
        · exact absurd rfl hxy_ne
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, e₁, e₂, hene,
          hlink_uv e₁ he1, hlink_uv e₂ he2⟩, huC, hvC⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, e₁, e₂, hene,
          (hlink_uv e₁ he1).symm, (hlink_uv e₂ he2).symm⟩, hvC, huC⟩
    let pick (C : H.ConnectedComponent) : Fin n × Fin n :=
      if h : C ∈ Cs2 then (hpair_of C h).choose else
        let v₀ := Classical.choose C.property.nonempty
        (v₀, v₀)
    have hpick_spec (C : H.ConnectedComponent) (hC : C ∈ Cs2) :
        pick C ∈ parPairs ∧ (pick C).1 ∈ V(C.1) ∧ (pick C).2 ∈ V(C.1) := by
      dsimp [pick]; rw [dite_eq_left hC]; exact (hpair_of C hC).choose_spec
    exact Finset.card_le_card_of_injOn pick (fun C hC ↦ (hpick_spec C hC).1)
      fun C₁ h1 C₂ h2 heq ↦
        (C₁.eq_connectedComponentOf (hpick_spec C₁ h1).2.1).trans
          (C₂.eq_connectedComponentOf (heq ▸ (hpick_spec C₂ h2).2.1)).symm
  have h2T_le_3 :
      2 * (nonTrivialVerts H).ncard ≤ 3 * (n - H.componentCount) + parallelPairCount S := by
    have hsum23 : 2 * Cs2.card + 3 * Cs3.card ≤ Tfin.card := by
      have h2_le : 2 * Cs2.card ≤ ∑ C ∈ Cs2, V(C.1).ncard := by
        rw [Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.mp hC).2, Finset.sum_const,
          smul_eq_mul, mul_comm]
      have h3_le : 3 * Cs3.card ≤ ∑ C ∈ Cs3, V(C.1).ncard := by
        rw [show 3 * Cs3.card = ∑ _C ∈ Cs3, 3 from by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]]
        exact Finset.sum_le_sum fun C hC ↦ (Finset.mem_filter.mp hC).2
      rw [hT_sum, hGe2_part, Finset.sum_union hGe2_disj]
      omega
    have hGe2_card : CsGe2.card = Cs2.card + Cs3.card := by
      rw [hGe2_part, Finset.card_union_of_disjoint hGe2_disj]
    rw [hT_ncard, hsub_eq, hGe2_card]
    omega
  have hmem_ends : ∀ e ∈ E(H),
      e.1 ∈ nonTrivialVerts H ∧ outNeighbor S e.1 e.2 ∈ nonTrivialVerts H := by
    intro e he
    have hl : H.IsLink e e.1 (outNeighbor S e.1 e.2) :=
      (hHS.isLink_iff he).mpr ((outGraph_isLink S e e.1 _).mpr (Or.inl ⟨rfl, rfl⟩))
    exact ⟨(mem_nonTrivialVerts_iff H _).mpr ⟨e, hl.inc_left⟩,
      (mem_nonTrivialVerts_iff H _).mpr ⟨e, hl.inc_right⟩⟩
  have hE_le_kT : E(H).ncard ≤ k * (nonTrivialVerts H).ncard := by
    let Efin : Finset (Fin n × Fin k) := Finset.univ.filter fun e ↦ e ∈ E(H)
    have hE_ncard : E(H).ncard = Efin.card := by
      rw [show E(H) = (Efin : Set _) from by ext e; simp [Efin], Set.ncard_coe_finset]
    have hsub : Efin ⊆ Tfin ×ˢ (Finset.univ : Finset (Fin k)) := fun e he ↦
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hmem_ends e (Finset.mem_filter.mp he).2).1⟩, Finset.mem_univ _⟩
    rw [hE_ncard, hT_ncard]
    calc Efin.card ≤ (Tfin ×ˢ (Finset.univ : Finset (Fin k))).card := Finset.card_le_card hsub
      _ = k * Tfin.card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact ⟨hT_le_E, hE_le_kT, hT_le_2, h2T_le_3, hmem_ends⟩

/-! ### Section 3 Preamble (`eq3`) Counterexample (`n = 14, k = 2, q = 13, ℓ = 8`) -/

private def eq3Neighbors (v : Fin 14) : Finset (Fin 14) :=
  match v.1 with
  | 0 => {1, 11}
  | 1 => {0, 12}
  | 2 => {3, 12}
  | 3 => {2, 13}
  | 4 => {5, 13}
  | 5 => {4, 11}
  | 6 => {7, 8}
  | 7 => {8, 9}
  | 8 => {9, 10}
  | 9 => {10, 6}
  | 10 => {6, 7}
  | 11 => {12, 6}
  | 12 => {13, 7}
  | _ => {11, 8}

private def eq3Nb (v : Fin 14) (j : Fin 2) : Fin 14 :=
  match v.1, j.1 with
  | 0, 0 => 1 | 0, _ => 11
  | 1, 0 => 0 | 1, _ => 12
  | 2, 0 => 3 | 2, _ => 12
  | 3, 0 => 2 | 3, _ => 13
  | 4, 0 => 5 | 4, _ => 13
  | 5, 0 => 4 | 5, _ => 11
  | 6, 0 => 7 | 6, _ => 8
  | 7, 0 => 8 | 7, _ => 9
  | 8, 0 => 9 | 8, _ => 10
  | 9, 0 => 6 | 9, _ => 10
  | 10, 0 => 6 | 10, _ => 7
  | 11, 0 => 6 | 11, _ => 12
  | 12, 0 => 7 | 12, _ => 13
  | _, 0 => 8 | _, _ => 11

private def eq3Out : OutChoice 14 2 :=
  fun v ↦ ⟨eq3Neighbors v, by fin_cases v <;> decide⟩

private lemma eq3Nb_lt (v : Fin 14) : eq3Nb v 0 < eq3Nb v 1 := by
  fin_cases v <;> decide

private lemma mem_eq3Out_iff (v y : Fin 14) :
    y ∈ (eq3Out v).1 ↔ y = eq3Nb v 0 ∨ y = eq3Nb v 1 := by
  fin_cases v <;> simp [eq3Out, eq3Neighbors, eq3Nb, or_comm]

private lemma outNeighbor_eq3Out (v : Fin 14) (j : Fin 2) :
    outNeighbor eq3Out v j = eq3Nb v j := by
  have hm0 : outNeighbor eq3Out v 0 = eq3Nb v 0 ∨ outNeighbor eq3Out v 0 = eq3Nb v 1 :=
    (mem_eq3Out_iff v _).mp (outNeighbor_mem eq3Out v 0)
  have hm1 : outNeighbor eq3Out v 1 = eq3Nb v 0 ∨ outNeighbor eq3Out v 1 = eq3Nb v 1 :=
    (mem_eq3Out_iff v _).mp (outNeighbor_mem eq3Out v 1)
  have hlt : (outNeighbor eq3Out v 0).1 < (outNeighbor eq3Out v 1).1 := by
    have hsm : ((eq3Out v).1.orderEmbOfFin
        ((Finset.mem_powersetCard.mp (eq3Out v).2).2)) 0 <
        ((eq3Out v).1.orderEmbOfFin
        ((Finset.mem_powersetCard.mp (eq3Out v).2).2)) 1 :=
      ((eq3Out v).1.orderEmbOfFin _).strictMono (by decide : (0 : Fin 2) < 1)
    exact hsm
  have hnb : (eq3Nb v 0).1 < (eq3Nb v 1).1 := eq3Nb_lt v
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · exfalso; rw [h0, h1] at hlt; omega
  · fin_cases j <;> assumption
  · exfalso; rw [h0, h1] at hlt; omega
  · exfalso; rw [h0, h1] at hlt; omega

private lemma eq3Out_isLink_iff (e : Fin 14 × Fin 2) (x y : Fin 14) :
    (outGraph eq3Out).IsLink e x y ↔
      (x = e.1 ∧ y = eq3Nb e.1 e.2) ∨ (y = e.1 ∧ x = eq3Nb e.1 e.2) := by
  rw [outGraph_isLink, outNeighbor_eq3Out]

private def eq3TokList : List ℕ :=
  [ 5,  0,  6,  1,  7,  2,  8,  3,  9,  4, 10, 13,
   18, 19, 20, 21, 22, 23, 11, 12, 24, 25,
   14, 15, 16, 17, 26, 27]

private def eq3EdgeToTok (e : Fin 14 × Fin 2) : Fin 28 :=
  ⟨eq3TokList.getD (2 * e.1.1 + e.2.1) 0, by
    fin_cases e <;> decide⟩

private def eq3TokToEdge (t : Fin 28) : Fin 14 × Fin 2 :=
  let idx := eq3TokList.idxOf t.1
  (⟨idx / 2, by fin_cases t <;> decide⟩, ⟨idx % 2, Nat.mod_lt _ (by decide)⟩)

private def eq3ColorAssign : ColorAssign 14 2 where
  toFun := eq3TokToEdge
  invFun := eq3EdgeToTok
  left_inv t := by fin_cases t <;> decide
  right_inv e := by fin_cases e <;> decide

private def eq3Phi (v : Fin 14) : Fin 7 :=
  if v.1 < 6 then ⟨v.1 / 2, by omega⟩
  else if v.1 < 11 then 3
  else ⟨v.1 - 7, by omega⟩

private def eq3Col (e : Fin 14 × Fin 2) : Fin 13 :=
  equitableColor 28 13 (by decide) (eq3EdgeToTok e)

private lemma eq3_all_edges_A_diff_phi :
    ∀ e : Fin 14 × Fin 2, (eq3Col e).1 < 5 →
      eq3Phi e.1 ≠ eq3Phi (eq3Nb e.1 e.2) := by
  decide

private lemma eq3_all_edges_B_same_phi :
    ∀ e : Fin 14 × Fin 2, 5 ≤ (eq3Col e).1 →
      eq3Phi e.1 = eq3Phi (eq3Nb e.1 e.2) := by
  decide

private def eq3QuotGraph (F : Finset (Fin 14 × Fin 2)) : Graph (Fin 7) (Fin 14 × Fin 2) where
  vertexSet := Set.univ
  IsLink e x y := e ∈ F ∧
    ((x = eq3Phi e.1 ∧ y = eq3Phi (eq3Nb e.1 e.2)) ∨
     (y = eq3Phi e.1 ∧ x = eq3Phi (eq3Nb e.1 e.2)))
  isLink_symm _ _ := ⟨fun _ _ ⟨he, h⟩ ↦ ⟨he, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y x' y' h₁ h₂ := by
    rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
    · exact Or.inr h2.symm
    · exact Or.inl h2.symm
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma eq3_reachable_of_step {m : ℕ} {G : Graph (Fin m) (Fin 14 × Fin 2)}
    (hV : V(G) = Set.univ) (rep next : Fin m → Fin m) (ed : Fin m → Fin 14 × Fin 2)
    (dist : Fin m → ℕ)
    (hstep : ∀ v : Fin m, v ≠ rep v →
      G.IsLink (ed v) v (next v) ∧ rep (next v) = rep v ∧ dist (next v) < dist v) :
    ∀ v : Fin m, G.Reachable v (rep v) := by
  intro v
  have hmain : ∀ k : ℕ, ∀ w : Fin m, dist w = k → G.Reachable w (rep w) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hwk
      by_cases hw : w = rep w
      · rw [← hw]; exact .refl (hV ▸ Set.mem_univ w)
      · obtain ⟨hl, hnr, hlt⟩ := hstep w hw
        have hr := ih (dist (next w)) (hwk ▸ hlt) (next w) rfl
        rw [hnr] at hr
        exact hl.reachable.trans hr
  exact hmain (dist v) v rfl

private lemma eq3_isForest_of_rep {m : ℕ} {G : Graph (Fin m) (Fin 14 × Fin 2)}
    (hV : V(G) = Set.univ) (F : Finset (Fin 14 × Fin 2)) (hE : E(G) = (F : Set _))
    (rep : Fin m → Fin m)
    (hreach : ∀ v : Fin m, G.Reachable v (rep v))
    (hcnt : (Finset.univ.image rep).card + F.card = m) :
    G.IsForest := by
  classical
  have _ : Finite V(G) := by rw [hV]; infer_instance
  have _ : Finite E(G) := by rw [hE]; infer_instance
  have _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let φ : Fin m → G.ConnectedComponent := fun r ↦ G.connectedComponentOf r (hV ▸ Set.mem_univ r)
  have hsurj : (Finset.univ.image rep).image φ = Finset.univ := by
    ext C; simp only [Finset.mem_image, Finset.mem_univ, iff_true, true_and]
    obtain ⟨v, hv⟩ := C.property.nonempty
    refine ⟨rep v, ⟨v, rfl⟩, ?_⟩
    have hCv : C = G.connectedComponentOf v (hV ▸ Set.mem_univ v) := C.eq_connectedComponentOf hv
    have hvr : G.connectedComponentOf v (hV ▸ Set.mem_univ v) =
        G.connectedComponentOf (rep v) (hV ▸ Set.mem_univ (rep v)) :=
      (connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr (hreach v)
    exact (hCv.trans hvr).symm
  have hcomp_le : G.componentCount ≤ (Finset.univ.image rep).card := by
    calc G.componentCount = (Finset.univ : Finset G.ConnectedComponent).card := by
          rw [Finset.card_univ, componentCount_def, Nat.card_eq_fintype_card]
      _ = ((Finset.univ.image rep).image φ).card := by rw [hsurj]
      _ ≤ (Finset.univ.image rep).card := Finset.card_image_le
  have hle := G.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rw [hV, Set.ncard_univ, Nat.card_fin, hE, Set.ncard_coe_finset] at hle
  have hcyc : G.cyclomaticNumber = 0 := by
    rw [cyclomaticNumber_def, hV, Set.ncard_univ, Nat.card_fin, hE, Set.ncard_coe_finset]
    omega
  exact cyclomaticNumber_eq_zero_iff_isForest.mp hcyc

private noncomputable def eq3ProjWalk (F_A F_B : Finset (Fin 14 × Fin 2))
    (hB : ∀ e ∈ F_B, eq3Phi e.1 = eq3Phi (eq3Nb e.1 e.2)) :
    ∀ {u v : Fin 14}, ((outGraph eq3Out).restrict ((F_A ∪ F_B : Finset _) : Set _)).Walk u v →
      (eq3QuotGraph F_A).Walk (eq3Phi u) (eq3Phi v)
  | _, _, .nil => .nil
  | _, _, .cons (x := x) (y := y) e h q => by
    by_cases heA : e ∈ F_A
    · have hl : (outGraph eq3Out).IsLink e x y := h.2
      have hl7 : (eq3QuotGraph F_A).IsLink e (eq3Phi x) (eq3Phi y) := by
        rcases (eq3Out_isLink_iff e x y).mp hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨heA, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨heA, Or.inr ⟨rfl, rfl⟩⟩
      exact .cons e hl7 (eq3ProjWalk F_A F_B hB q)
    · have heB : e ∈ F_B := by
        have he : e ∈ F_A ∪ F_B := h.1
        exact (Finset.mem_union.mp he).resolve_left heA
      have hphi : eq3Phi x = eq3Phi y := by
        rcases (eq3Out_isLink_iff e x y).mp h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hB e heB
        · exact (hB e heB).symm
      exact hphi ▸ eq3ProjWalk F_A F_B hB q

private lemma eq3ProjWalk_edges (F_A F_B : Finset (Fin 14 × Fin 2))
    (hB : ∀ e ∈ F_B, eq3Phi e.1 = eq3Phi (eq3Nb e.1 e.2))
    {u v : Fin 14} (p : ((outGraph eq3Out).restrict ((F_A ∪ F_B : Finset _) : Set _)).Walk u v) :
    (eq3ProjWalk F_A F_B hB p).edges = p.edges.filter (· ∈ F_A) := by
  induction p with
  | nil => simp [eq3ProjWalk]
  | @cons x y z e h q ih =>
    dsimp only [eq3ProjWalk]
    by_cases heA : e ∈ F_A
    · rw [dite_eq_left heA, Walk.edges_cons, Walk.edges_cons, ih]
      simp [heA]
    · rw [dite_eq_right heA]
      have hheB : e ∈ F_B := (Finset.mem_union.mp h.1).resolve_left heA
      have hphi : eq3Phi x = eq3Phi y := by
        rcases (eq3Out_isLink_iff e x y).mp h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hB e hheB
        · exact (hB e hheB).symm
      have hcast : ∀ {a b c : Fin 7} (hab : a = b) (r : (eq3QuotGraph F_A).Walk b c),
          (hab ▸ r).edges = r.edges := by rintro a _ c rfl r; rfl
      rw [hcast hphi _, ih, Walk.edges_cons]
      simp [heA]

private lemma eq3_quot_forest_union (F_A F_B : Finset (Fin 14 × Fin 2))
    (hB : ∀ e ∈ F_B, eq3Phi e.1 = eq3Phi (eq3Nb e.1 e.2))
    (hFA_for : (eq3QuotGraph F_A).IsForest)
    (hFB_for : ((outGraph eq3Out).restrict (F_B : Set _)).IsForest) :
    ((outGraph eq3Out).restrict ((F_A ∪ F_B : Finset _) : Set _)).IsForest := by
  classical
  let H := (outGraph eq3Out).restrict ((F_A ∪ F_B : Finset _) : Set _)
  let H_B := (outGraph eq3Out).restrict (F_B : Set _)
  rw [isForest_def]
  intro u c hc
  have htr := hc.isTrail
  have hpos : 0 < c.length := by
    cases c with | nil => exact (hc.ne_nil rfl).elim | cons _ _ _ => simp [Walk.length_cons]
  by_cases hallB : ∀ e ∈ c.edges, e ∈ F_B
  · have liftB : ∀ {a b : Fin 14} (p : H.Walk a b), (∀ e ∈ p.edges, e ∈ F_B) →
        ∃ pB : H_B.Walk a b, pB.edges = p.edges := by
      intro a b p hp
      induction p with
      | nil => exact ⟨.nil, by simp⟩
      | @cons x y z e h q ih =>
        have heB : e ∈ F_B := hp e (by simp)
        obtain ⟨qB, hqB⟩ := ih fun f hf ↦ hp f (by simp [hf])
        have hlkB : H_B.IsLink e x y := by rw [restrict_isLink]; exact ⟨heB, h.2⟩
        exact ⟨.cons e hlkB qB, by simp [hqB]⟩
    obtain ⟨cB, hcB⟩ := liftB c hallB
    have htr' : cB.IsTrail :=
      (Walk.isTrail_def _).mpr (by rw [hcB]; exact (Walk.isTrail_def _).mp htr)
    have hpos' : 0 < cB.length := by rw [← Walk.length_edges, hcB, Walk.length_edges]; exact hpos
    exact walk_isTrail_of_isLink_cons cB htr' hpos' hFB_for
  · push Not at hallB
    obtain ⟨e₀, he0_mem, he0_nB⟩ := hallB
    have he0_A : e₀ ∈ F_A := by
      have he0_E : e₀ ∈ E(H) := c.edges_subset_edgeSet he0_mem
      have he0_AB : e₀ ∈ F_A ∪ F_B := by
        simpa [H, edgeSet_restrict, edgeSet_outGraph] using he0_E
      exact (Finset.mem_union.mp he0_AB).resolve_right he0_nB
    let p7 := eq3ProjWalk F_A F_B hB c
    have hp7_tr : p7.IsTrail := by
      rw [Walk.isTrail_def, eq3ProjWalk_edges]
      exact List.Nodup.filter _ ((Walk.isTrail_def _).mp htr)
    have hp7_pos : 0 < p7.length := by
      rw [← Walk.length_edges, eq3ProjWalk_edges]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨he0_mem, decide_eq_true he0_A⟩)
    exact walk_isTrail_of_isLink_cons p7 hp7_tr hp7_pos hFA_for

private def eq3AAll : Finset (Fin 14 × Fin 2) :=
  {(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)}

private def eq3BEdge (b : Fin 8) : Fin 14 × Fin 2 :=
  match b.1 with
  | 0 => (0, 0)
  | 1 => (6, 1)
  | 2 => (2, 0)
  | 3 => (7, 1)
  | 4 => (4, 0)
  | 5 => (8, 1)
  | 6 => (9, 0)
  | _ => (10, 1)

private def eq3BMax (idx : Fin 8) : Finset (Fin 14 × Fin 2) :=
  match idx.1 with
  | 0 => ((Finset.univ : Finset (Fin 8)).erase 1).image eq3BEdge
  | 1 => ((Finset.univ : Finset (Fin 8)).erase 3).image eq3BEdge
  | 2 => ((Finset.univ : Finset (Fin 8)).erase 5).image eq3BEdge
  | 3 => ((Finset.univ : Finset (Fin 8)).erase 6).image eq3BEdge
  | 4 => ((Finset.univ : Finset (Fin 8)).erase 7).image eq3BEdge
  | 5 => ((Finset.univ : Finset (Fin 8)).erase 0).image
      (fun b ↦ if b = 1 then (1, 0) else eq3BEdge b)
  | 6 => ((Finset.univ : Finset (Fin 8)).erase 2).image
      (fun b ↦ if b = 3 then (3, 0) else eq3BEdge b)
  | _ => ((Finset.univ : Finset (Fin 8)).erase 4).image
      (fun b ↦ if b = 5 then (5, 0) else eq3BEdge b)

private def eq3Lbl7Max (x : Fin 7) : Fin 7 :=
  if x = 3 then 3 else 0

private def eq3Next7 (x : Fin 7) : Fin 7 :=
  match x.1 with
  | 4 => 0 | 5 => 0 | 1 => 5 | 6 => 1 | 2 => 6 | _ => x

private def eq3Edge7 (x : Fin 7) : Fin 14 × Fin 2 :=
  match x.1 with
  | 4 => (0, 1) | 5 => (1, 1) | 1 => (2, 1) | 6 => (3, 1) | 2 => (4, 1) | _ => (0, 1)

private def eq3Dist7 (x : Fin 7) : ℕ :=
  match x.1 with
  | 0 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 1 => 2 | 6 => 3 | 2 => 4 | _ => 0

private def eq3Lbl14Max (x : Fin 14) : Fin 14 :=
  if x.1 < 2 then 0
  else if x.1 < 4 then 2
  else if x.1 < 6 then 4
  else if x.1 < 11 then 6
  else x

private def eq3Next14 (idx : Fin 8) (x : Fin 14) : Fin 14 :=
  if x.1 = 1 then 0
  else if x.1 = 3 then 2
  else if x.1 = 5 then 4
  else if idx.1 = 0 ∨ idx.1 = 5 then
    match x.1 with | 9 => 6 | 7 => 9 | 10 => 7 | 8 => 10 | _ => x
  else if idx.1 = 1 ∨ idx.1 = 6 then
    match x.1 with | 8 => 6 | 10 => 8 | 7 => 10 | 9 => 6 | _ => x
  else if idx.1 = 2 ∨ idx.1 = 7 then
    match x.1 with | 8 => 6 | 9 => 6 | 7 => 9 | 10 => 7 | _ => x
  else if idx.1 = 3 then
    match x.1 with | 8 => 6 | 10 => 8 | 7 => 10 | 9 => 7 | _ => x
  else
    match x.1 with | 8 => 6 | 10 => 8 | 9 => 6 | 7 => 9 | _ => x

private def eq3Edge14 (idx : Fin 8) (x : Fin 14) : Fin 14 × Fin 2 :=
  if x.1 = 1 then (if idx.1 = 5 then (1, 0) else (0, 0))
  else if x.1 = 3 then (if idx.1 = 6 then (3, 0) else (2, 0))
  else if x.1 = 5 then (if idx.1 = 7 then (5, 0) else (4, 0))
  else if idx.1 = 0 ∨ idx.1 = 5 then
    match x.1 with | 9 => (9, 0) | 7 => (7, 1) | 10 => (10, 1) | 8 => (8, 1) | _ => (0, 0)
  else if idx.1 = 1 ∨ idx.1 = 6 then
    match x.1 with | 8 => (6, 1) | 10 => (8, 1) | 7 => (10, 1) | 9 => (9, 0) | _ => (0, 0)
  else if idx.1 = 2 ∨ idx.1 = 7 then
    match x.1 with | 8 => (6, 1) | 9 => (9, 0) | 7 => (7, 1) | 10 => (10, 1) | _ => (0, 0)
  else if idx.1 = 3 then
    match x.1 with | 8 => (6, 1) | 10 => (8, 1) | 7 => (10, 1) | 9 => (7, 1) | _ => (0, 0)
  else
    match x.1 with | 8 => (6, 1) | 10 => (8, 1) | 9 => (9, 0) | 7 => (7, 1) | _ => (0, 0)

private def eq3Dist14 (idx : Fin 8) (x : Fin 14) : ℕ :=
  if x.1 = 1 ∨ x.1 = 3 ∨ x.1 = 5 then 1
  else if idx.1 = 0 ∨ idx.1 = 5 then
    match x.1 with | 9 => 1 | 7 => 2 | 10 => 3 | 8 => 4 | _ => 0
  else if idx.1 = 1 ∨ idx.1 = 6 then
    match x.1 with | 8 => 1 | 10 => 2 | 7 => 3 | 9 => 1 | _ => 0
  else if idx.1 = 2 ∨ idx.1 = 7 then
    match x.1 with | 8 => 1 | 9 => 1 | 7 => 2 | 10 => 3 | _ => 0
  else if idx.1 = 3 then
    match x.1 with | 8 => 1 | 10 => 2 | 7 => 3 | 9 => 4 | _ => 0
  else
    match x.1 with | 8 => 1 | 10 => 2 | 9 => 1 | 7 => 2 | _ => 0

private lemma eq3AAll_ok :
    (∀ x : Fin 7, eq3Lbl7Max (eq3Lbl7Max x) = eq3Lbl7Max x) ∧
      (∀ x : Fin 7, x ≠ eq3Lbl7Max x →
        eq3Edge7 x ∈ eq3AAll ∧
        ((x = eq3Phi (eq3Edge7 x).1 ∧ eq3Next7 x = eq3Phi (eq3Nb (eq3Edge7 x).1 (eq3Edge7 x).2)) ∨
         (eq3Next7 x = eq3Phi (eq3Edge7 x).1 ∧ x = eq3Phi (eq3Nb (eq3Edge7 x).1 (eq3Edge7 x).2))) ∧
        eq3Lbl7Max (eq3Next7 x) = eq3Lbl7Max x ∧ eq3Dist7 (eq3Next7 x) < eq3Dist7 x) ∧
      (Finset.univ.image eq3Lbl7Max).card + eq3AAll.card = 7 := by
  decide

private lemma eq3BMax_ok (idx : Fin 8) :
    (∀ x : Fin 14, eq3Lbl14Max (eq3Lbl14Max x) = eq3Lbl14Max x) ∧
      (∀ x : Fin 14, x ≠ eq3Lbl14Max x →
        eq3Edge14 idx x ∈ eq3BMax idx ∧
        ((x = (eq3Edge14 idx x).1 ∧
            eq3Next14 idx x = eq3Nb (eq3Edge14 idx x).1 (eq3Edge14 idx x).2) ∨
         (eq3Next14 idx x = (eq3Edge14 idx x).1 ∧
            x = eq3Nb (eq3Edge14 idx x).1 (eq3Edge14 idx x).2)) ∧
        eq3Lbl14Max (eq3Next14 idx x) = eq3Lbl14Max x ∧
        eq3Dist14 idx (eq3Next14 idx x) < eq3Dist14 idx x) ∧
      (Finset.univ.image eq3Lbl14Max).card + (eq3BMax idx).card = 14 := by
  fin_cases idx <;> decide

private lemma eq3B_exists_max (B : Finset (Fin 8)) (hB : B.card ≤ 7) :
    ∃ (idx : Fin 8) (F_B : Finset (Fin 14 × Fin 2)),
      F_B ⊆ eq3BMax idx ∧ F_B.card = B.card ∧
      ∀ e ∈ F_B, ∃ h : 5 ≤ (eq3Col e).1, (⟨(eq3Col e).1 - 5, by omega⟩ : Fin 8) ∈ B := by
  classical
  have hmem_choice :
      (∃ c ∈ ({1, 3, 5, 6, 7} : Finset (Fin 8)), c ∉ B) ∨
      (∃ c ∈ ({0, 2, 4} : Finset (Fin 8)), c ∉ B) := by
    by_contra hnone
    push Not at hnone
    have huniv : Finset.univ ⊆ B := fun c _ ↦ by
      fin_cases c
      · exact hnone.2 0 (by simp)
      · exact hnone.1 1 (by simp)
      · exact hnone.2 2 (by simp)
      · exact hnone.1 3 (by simp)
      · exact hnone.2 4 (by simp)
      · exact hnone.1 5 (by simp)
      · exact hnone.1 6 (by simp)
      · exact hnone.1 7 (by simp)
    have h8 := (Finset.card_le_card huniv).trans hB
    rw [Finset.card_univ, Fintype.card_fin] at h8
    omega
  have hcol_def : ∀ b : Fin 8, (eq3Col (eq3BEdge b)).1 = b.1 + 5 := by decide
  have hinj_def : Function.Injective eq3BEdge := by
    intro a b hab; have h := congrArg eq3Col hab; rw [Fin.ext_iff, hcol_def, hcol_def] at h
    exact Fin.ext (by omega)
  rcases hmem_choice with ⟨c, hc, hcnot⟩ | ⟨c, hc, hcnot⟩
  · have hidx : ∃ idx : Fin 8, idx.1 < 5 ∧
        eq3BMax idx = ((Finset.univ : Finset (Fin 8)).erase c).image eq3BEdge := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
    obtain ⟨idx, _, hmax⟩ := hidx
    refine ⟨idx, B.image eq3BEdge, ?_, Finset.card_image_of_injective B hinj_def, ?_⟩
    · rw [hmax]
      refine Finset.image_subset_image fun b hb ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hcnot (h ▸ hb), Finset.mem_univ _⟩
    · intro e he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      have hcd := hcol_def b
      refine ⟨by omega, ?_⟩
      have heq : (⟨(eq3Col (eq3BEdge b)).1 - 5, by omega⟩ : Fin 8) = b :=
        Fin.ext (by dsimp; omega)
      rwa [heq]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · let f : Fin 8 → Fin 14 × Fin 2 := fun b ↦ if b = 1 then (1, 0) else eq3BEdge b
      have hf_col : ∀ b : Fin 8, (eq3Col (f b)).1 = b.1 + 5 := by decide
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        have h := congrArg eq3Col hab; rw [Fin.ext_iff, hf_col, hf_col] at h
        exact Fin.ext (by omega)
      refine ⟨5, B.image f, ?_, Finset.card_image_of_injective B hf_inj, fun e he ↦ ?_⟩
      · change B.image f ⊆ ((Finset.univ : Finset (Fin 8)).erase 0).image f
        exact Finset.image_subset_image fun b hb ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hcnot (h ▸ hb), Finset.mem_univ _⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
        have hcd := hf_col b
        refine ⟨by omega, ?_⟩
        have heq : (⟨(eq3Col (f b)).1 - 5, by omega⟩ : Fin 8) = b := Fin.ext (by dsimp; omega)
        rwa [heq]
    · let f : Fin 8 → Fin 14 × Fin 2 := fun b ↦ if b = 3 then (3, 0) else eq3BEdge b
      have hf_col : ∀ b : Fin 8, (eq3Col (f b)).1 = b.1 + 5 := by decide
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        have h := congrArg eq3Col hab; rw [Fin.ext_iff, hf_col, hf_col] at h
        exact Fin.ext (by omega)
      refine ⟨6, B.image f, ?_, Finset.card_image_of_injective B hf_inj, fun e he ↦ ?_⟩
      · change B.image f ⊆ ((Finset.univ : Finset (Fin 8)).erase 2).image f
        exact Finset.image_subset_image fun b hb ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hcnot (h ▸ hb), Finset.mem_univ _⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
        have hcd := hf_col b
        refine ⟨by omega, ?_⟩
        have heq : (⟨(eq3Col (f b)).1 - 5, by omega⟩ : Fin 8) = b := Fin.ext (by dsimp; omega)
        rwa [heq]
    · let f : Fin 8 → Fin 14 × Fin 2 := fun b ↦ if b = 5 then (5, 0) else eq3BEdge b
      have hf_col : ∀ b : Fin 8, (eq3Col (f b)).1 = b.1 + 5 := by decide
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        have h := congrArg eq3Col hab; rw [Fin.ext_iff, hf_col, hf_col] at h
        exact Fin.ext (by omega)
      refine ⟨7, B.image f, ?_, Finset.card_image_of_injective B hf_inj, fun e he ↦ ?_⟩
      · change B.image f ⊆ ((Finset.univ : Finset (Fin 8)).erase 4).image f
        exact Finset.image_subset_image fun b hb ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hcnot (h ▸ hb), Finset.mem_univ _⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
        have hcd := hf_col b
        refine ⟨by omega, ?_⟩
        have heq : (⟨(eq3Col (f b)).1 - 5, by omega⟩ : Fin 8) = b := Fin.ext (by dsimp; omega)
        rwa [heq]

/-- **Section 3 `eq3` counterexample** (`n = 14, k = 2, q = 13, ℓ = 8`): there exists a connected
$G_{2\text{-out}}(14)$ configuration with $q = 13$ equitable colours having no monochromatic
multi-edges, no two multi-edges in $\le 3$ colours, no $\mathcal{A}_j$ for $j < 8$, and a minimal
colour subset $I$ of size $8$ whose bridgeless subgraph $G_S$ has $|T| = 11 > 3(8 - 1)/2$. -/
theorem section3_eq3_counterexample :
    ∃ (ω : ColouredOutConfig 14 2) (I : Finset (Fin 13)),
      (outGraph ω.1).Connected ∧
      ¬ hasMonochromaticMultiEdge (by decide : 0 < 13) ω ∧
      ¬ hasTwoMultiEdgesInThreeColors (by decide : 0 < 13) ω ∧
      (∀ j < 8, ω ∉ badColorEvent 14 2 13 j (by decide)) ∧
      I.card = 8 ∧
      13 - I.card + 2 ≤
        ((outGraph ω.1).restrict ((outGraph ω.1).colorEdges
          (colouredOutColoring (by decide) ω) (I : Set (Fin 13)))).componentCount ∧
      (∀ e ∈ E((outGraph ω.1).restrict ((outGraph ω.1).colorEdges
          (colouredOutColoring (by decide) ω) (I : Set (Fin 13)))),
        ¬ ((outGraph ω.1).restrict ((outGraph ω.1).colorEdges
          (colouredOutColoring (by decide) ω) (I : Set (Fin 13)))).IsBridge e) ∧
      3 * (I.card - 1) < 2 * (nonTrivialVerts ((outGraph ω.1).restrict
        ((outGraph ω.1).colorEdges
          (colouredOutColoring (by decide) ω) (I : Set (Fin 13))))).ncard := by
  let ω : ColouredOutConfig 14 2 := (eq3Out, eq3ColorAssign)
  let I : Finset (Fin 13) := Finset.univ.filter fun c ↦ 5 ≤ c.1
  have hcol_eq : ∀ e : Fin 14 × Fin 2, colouredOutColoring (by decide : 0 < 13) ω e = eq3Col e :=
    fun _ ↦ rfl
  have hconn : (outGraph ω.1).Connected := by
    let next : Fin 14 → Fin 14 := fun v ↦ match v.1 with
      | 1 => 0 | 11 => 0 | 12 => 1 | 2 => 12 | 3 => 2
      | 13 => 12 | 4 => 13 | 5 => 4 | 6 => 11 | 7 => 6
      | 8 => 7 | 9 => 8 | 10 => 9 | _ => 0
    let ed : Fin 14 → Fin 14 × Fin 2 := fun v ↦ match v.1 with
      | 1 => (0, 0) | 11 => (0, 1) | 12 => (1, 1) | 2 => (2, 1) | 3 => (2, 0)
      | 13 => (12, 1) | 4 => (4, 1) | 5 => (4, 0) | 6 => (11, 0) | 7 => (6, 0)
      | 8 => (7, 0) | 9 => (8, 0) | 10 => (9, 1) | _ => (0, 0)
    let dist : Fin 14 → ℕ := fun v ↦ match v.1 with
      | 0 => 0 | 1 => 1 | 11 => 1 | 12 => 2 | 2 => 3 | 13 => 3
      | 6 => 2 | 3 => 4 | 4 => 4 | 7 => 3 | 5 => 5 | 8 => 4
      | 9 => 5 | 10 => 6 | _ => 0
    have hstep_dec : ∀ v : Fin 14, v ≠ 0 →
        ((v = (ed v).1 ∧ next v = eq3Nb (ed v).1 (ed v).2) ∨
         (next v = (ed v).1 ∧ v = eq3Nb (ed v).1 (ed v).2)) ∧
        dist (next v) < dist v := by decide
    have hreach0 := eq3_reachable_of_step (G := outGraph eq3Out) rfl (fun _ ↦ 0) next ed dist
      fun v hv ↦ by
        obtain ⟨h1, h2⟩ := hstep_dec v hv
        exact ⟨(eq3Out_isLink_iff (ed v) v (next v)).mpr h1, rfl, h2⟩
    rw [connected_iff_forall_reachable]
    exact ⟨⟨0, by simp⟩, fun x y _ _ ↦ (hreach0 x).trans (hreach0 y).symm⟩
  have hpar_all : ∀ x y : Fin 14, x < y →
      (y = eq3Nb x 0 ∨ y = eq3Nb x 1) ∧ (x = eq3Nb y 0 ∨ x = eq3Nb y 1) →
      (x, y) = (0, 1) ∨ (x, y) = (2, 3) ∨ (x, y) = (4, 5) := by decide
  have hpar_link : ∀ (e₁ e₂ : Fin 14 × Fin 2) (x y : Fin 14),
      e₁ ≠ e₂ → (outGraph eq3Out).IsLink e₁ x y → (outGraph eq3Out).IsLink e₂ x y →
      s(x, y) = s(0, 1) ∨ s(x, y) = s(2, 3) ∨ s(x, y) = s(4, 5) := by
    intro e₁ e₂ x y hene h1 h2
    have hne : x ≠ y := h1.ne
    have hmem : (∃ j₁ : Fin 2, eq3Nb x j₁ = y) ∧ (∃ j₂ : Fin 2, eq3Nb y j₂ = x) := by
      have hfst : ∀ e : Fin 14 × Fin 2, (outGraph eq3Out).IsLink e x y →
          (e.1 = x ∧ eq3Nb x e.2 = y) ∨ (e.1 = y ∧ eq3Nb y e.2 = x) := fun e h ↦ by
        rcases (eq3Out_isLink_iff e x y).mp h with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl ⟨ha.symm, ha ▸ hb.symm⟩
        · exact Or.inr ⟨hb.symm, hb ▸ ha.symm⟩
      rcases hfst e₁ h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hfst e₂ h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exfalso
        have hinj := outNeighbor_injective eq3Out x
        have heq_nb : outNeighbor eq3Out x e₁.2 = outNeighbor eq3Out x e₂.2 := by
          rw [outNeighbor_eq3Out, outNeighbor_eq3Out, h1b, ← h2b]
        exact hene (Prod.ext (h1a.trans h2a.symm) (hinj heq_nb))
      · exact ⟨⟨e₁.2, h1b⟩, ⟨e₂.2, h2b⟩⟩
      · exact ⟨⟨e₂.2, h2b⟩, ⟨e₁.2, h1b⟩⟩
      · exfalso
        have hinj := outNeighbor_injective eq3Out y
        have heq_nb : outNeighbor eq3Out y e₁.2 = outNeighbor eq3Out y e₂.2 := by
          rw [outNeighbor_eq3Out, outNeighbor_eq3Out, h1b, ← h2b]
        exact hene (Prod.ext (h1a.trans h2a.symm) (hinj heq_nb))
    have hpair : ∀ a b : Fin 14, a < b →
        (∃ j₁ : Fin 2, eq3Nb a j₁ = b) ∧ (∃ j₂ : Fin 2, eq3Nb b j₂ = a) →
        (a, b) = (0, 1) ∨ (a, b) = (2, 3) ∨ (a, b) = (4, 5) := fun a b hab ⟨⟨j₁, hj1⟩, ⟨j₂, hj2⟩⟩ ↦
      hpar_all a b hab ⟨by fin_cases j₁ <;> [exact Or.inl hj1.symm; exact Or.inr hj1.symm],
        by fin_cases j₂ <;> [exact Or.inl hj2.symm; exact Or.inr hj2.symm]⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases hpair x y hlt hmem with h | h | h <;>
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩ <;> simp
    · rcases hpair y x hlt hmem.symm with h | h | h <;>
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
  have hcol_par : ∀ (e : Fin 14 × Fin 2),
      ((e.1 = 0 ∧ eq3Nb 0 e.2 = 1) ∨ (e.1 = 1 ∧ eq3Nb 1 e.2 = 0)) →
      eq3Col e = 5 ∨ eq3Col e = 6 := by decide
  have hcol_par23 : ∀ (e : Fin 14 × Fin 2),
      ((e.1 = 2 ∧ eq3Nb 2 e.2 = 3) ∨ (e.1 = 3 ∧ eq3Nb 3 e.2 = 2)) →
      eq3Col e = 7 ∨ eq3Col e = 8 := by decide
  have hcol_par45 : ∀ (e : Fin 14 × Fin 2),
      ((e.1 = 4 ∧ eq3Nb 4 e.2 = 5) ∨ (e.1 = 5 ∧ eq3Nb 5 e.2 = 4)) →
      eq3Col e = 9 ∨ eq3Col e = 10 := by decide
  have hcol_link_01 : ∀ (e : Fin 14 × Fin 2) (a b : Fin 14),
      (outGraph eq3Out).IsLink e a b → s(a, b) = s(0, 1) → eq3Col e = 5 ∨ eq3Col e = 6 := by
    intro e a b hl hs
    rw [eq3Out_isLink_iff] at hl
    have hs' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := Sym2.eq_iff.mp hs
    apply hcol_par e
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h1 ▸ h2⟩
    · exact Or.inr ⟨h1, h1 ▸ h2⟩
    · exact Or.inr ⟨h2, h2 ▸ h1⟩
    · exact Or.inl ⟨h2, h2 ▸ h1⟩
  have hcol_link_23 : ∀ (e : Fin 14 × Fin 2) (a b : Fin 14),
      (outGraph eq3Out).IsLink e a b → s(a, b) = s(2, 3) → eq3Col e = 7 ∨ eq3Col e = 8 := by
    intro e a b hl hs
    rw [eq3Out_isLink_iff] at hl
    have hs' : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := Sym2.eq_iff.mp hs
    apply hcol_par23 e
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h1 ▸ h2⟩
    · exact Or.inr ⟨h1, h1 ▸ h2⟩
    · exact Or.inr ⟨h2, h2 ▸ h1⟩
    · exact Or.inl ⟨h2, h2 ▸ h1⟩
  have hcol_link_45 : ∀ (e : Fin 14 × Fin 2) (a b : Fin 14),
      (outGraph eq3Out).IsLink e a b → s(a, b) = s(4, 5) → eq3Col e = 9 ∨ eq3Col e = 10 := by
    intro e a b hl hs
    rw [eq3Out_isLink_iff] at hl
    have hs' : (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := Sym2.eq_iff.mp hs
    apply hcol_par45 e
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h1 ▸ h2⟩
    · exact Or.inr ⟨h1, h1 ▸ h2⟩
    · exact Or.inr ⟨h2, h2 ▸ h1⟩
    · exact Or.inl ⟨h2, h2 ▸ h1⟩
  have h01_ne : ∀ d₁ d₂ : Fin 14 × Fin 2, d₁ ≠ d₂ →
      ((d₁.1 = 0 ∧ eq3Nb 0 d₁.2 = 1) ∨ (d₁.1 = 1 ∧ eq3Nb 1 d₁.2 = 0)) →
      ((d₂.1 = 0 ∧ eq3Nb 0 d₂.2 = 1) ∨ (d₂.1 = 1 ∧ eq3Nb 1 d₂.2 = 0)) →
      eq3Col d₁ ≠ eq3Col d₂ := by decide
  have h23_ne : ∀ d₁ d₂ : Fin 14 × Fin 2, d₁ ≠ d₂ →
      ((d₁.1 = 2 ∧ eq3Nb 2 d₁.2 = 3) ∨ (d₁.1 = 3 ∧ eq3Nb 3 d₁.2 = 2)) →
      ((d₂.1 = 2 ∧ eq3Nb 2 d₂.2 = 3) ∨ (d₂.1 = 3 ∧ eq3Nb 3 d₂.2 = 2)) →
      eq3Col d₁ ≠ eq3Col d₂ := by decide
  have h45_ne : ∀ d₁ d₂ : Fin 14 × Fin 2, d₁ ≠ d₂ →
      ((d₁.1 = 4 ∧ eq3Nb 4 d₁.2 = 5) ∨ (d₁.1 = 5 ∧ eq3Nb 5 d₁.2 = 4)) →
      ((d₂.1 = 4 ∧ eq3Nb 4 d₂.2 = 5) ∨ (d₂.1 = 5 ∧ eq3Nb 5 d₂.2 = 4)) →
      eq3Col d₁ ≠ eq3Col d₂ := by decide
  have hno_mono : ¬ hasMonochromaticMultiEdge (by decide : 0 < 13) ω := by
    rintro ⟨e₁, e₂, x, y, hene, h1, h2, hceq⟩
    change eq3Col e₁ = eq3Col e₂ at hceq
    have hlink_cond : ∀ d a b, (outGraph eq3Out).IsLink d a b → s(a, b) = s(0, 1) →
        (d.1 = 0 ∧ eq3Nb 0 d.2 = 1) ∨ (d.1 = 1 ∧ eq3Nb 1 d.2 = 0) := fun d a b hl hs ↦ by
      rw [eq3Out_isLink_iff] at hl; have hs' := Sym2.eq_iff.mp hs
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h1 ▸ h2⟩
      · exact Or.inr ⟨h1, h1 ▸ h2⟩
      · exact Or.inr ⟨h2, h2 ▸ h1⟩
      · exact Or.inl ⟨h2, h2 ▸ h1⟩
    have hlink_cond23 : ∀ d a b, (outGraph eq3Out).IsLink d a b → s(a, b) = s(2, 3) →
        (d.1 = 2 ∧ eq3Nb 2 d.2 = 3) ∨ (d.1 = 3 ∧ eq3Nb 3 d.2 = 2) := fun d a b hl hs ↦ by
      rw [eq3Out_isLink_iff] at hl; have hs' := Sym2.eq_iff.mp hs
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h1 ▸ h2⟩
      · exact Or.inr ⟨h1, h1 ▸ h2⟩
      · exact Or.inr ⟨h2, h2 ▸ h1⟩
      · exact Or.inl ⟨h2, h2 ▸ h1⟩
    have hlink_cond45 : ∀ d a b, (outGraph eq3Out).IsLink d a b → s(a, b) = s(4, 5) →
        (d.1 = 4 ∧ eq3Nb 4 d.2 = 5) ∨ (d.1 = 5 ∧ eq3Nb 5 d.2 = 4) := fun d a b hl hs ↦ by
      rw [eq3Out_isLink_iff] at hl; have hs' := Sym2.eq_iff.mp hs
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h1 ▸ h2⟩
      · exact Or.inr ⟨h1, h1 ▸ h2⟩
      · exact Or.inr ⟨h2, h2 ▸ h1⟩
      · exact Or.inl ⟨h2, h2 ▸ h1⟩
    rcases hpar_link e₁ e₂ x y hene h1 h2 with hs | hs | hs
    · exact h01_ne e₁ e₂ hene (hlink_cond e₁ x y h1 hs) (hlink_cond e₂ x y h2 hs) hceq
    · exact h23_ne e₁ e₂ hene (hlink_cond23 e₁ x y h1 hs) (hlink_cond23 e₂ x y h2 hs) hceq
    · exact h45_ne e₁ e₂ hene (hlink_cond45 e₁ x y h1 hs) (hlink_cond45 e₂ x y h2 hs) hceq
  have hno_two3 : ¬ hasTwoMultiEdgesInThreeColors (by decide : 0 < 13) ω := by
    rintro ⟨e₁, e₂, e₃, e₄, x₁, y₁, x₂, y₂, J, h12, h34, hsym, hl1, hl2, hl3, hl4, hJc,
      hc1, hc2, hc3, hc4⟩
    have hdisj_cols : ∀ (d₁ d₂ : Fin 14 × Fin 2) (a b : Fin 14), d₁ ≠ d₂ →
        (outGraph eq3Out).IsLink d₁ a b → (outGraph eq3Out).IsLink d₂ a b →
        ∀ d₃ d₄ u v, d₃ ≠ d₄ → (outGraph eq3Out).IsLink d₃ u v →
        (outGraph eq3Out).IsLink d₄ u v → s(a, b) ≠ s(u, v) →
        Disjoint ({eq3Col d₁, eq3Col d₂} : Finset (Fin 13)) {eq3Col d₃, eq3Col d₄} := by
      intro d₁ d₂ a b hd12 h1 h2 d₃ d₄ u v hd34 h3 h4 hsab
      have hset (d e : Fin 14 × Fin 2) (p q : Fin 14) (hde : d ≠ e)
          (hdp : (outGraph eq3Out).IsLink d p q) (hep : (outGraph eq3Out).IsLink e p q) :
          (s(p, q) = s(0, 1) ∧ ({eq3Col d, eq3Col e} : Finset (Fin 13)) ⊆ {5, 6}) ∨
          (s(p, q) = s(2, 3) ∧ ({eq3Col d, eq3Col e} : Finset (Fin 13)) ⊆ {7, 8}) ∨
          (s(p, q) = s(4, 5) ∧ ({eq3Col d, eq3Col e} : Finset (Fin 13)) ⊆ {9, 10}) := by
        rcases hpar_link d e p q hde hdp hep with hs | hs | hs
        · refine Or.inl ⟨hs, fun c hc ↦ ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hc
          · rcases hcol_link_01 d p q hdp hs with h | h <;> simp [h]
          · rcases hcol_link_01 e p q hep hs with h | h <;> simp [Finset.mem_singleton.mp hc, h]
        · refine Or.inr (Or.inl ⟨hs, fun c hc ↦ ?_⟩)
          rcases Finset.mem_insert.mp hc with rfl | hc
          · rcases hcol_link_23 d p q hdp hs with h | h <;> simp [h]
          · rcases hcol_link_23 e p q hep hs with h | h <;> simp [Finset.mem_singleton.mp hc, h]
        · refine Or.inr (Or.inr ⟨hs, fun c hc ↦ ?_⟩)
          rcases Finset.mem_insert.mp hc with rfl | hc
          · rcases hcol_link_45 d p q hdp hs with h | h <;> simp [h]
          · rcases hcol_link_45 e p q hep hs with h | h <;> simp [Finset.mem_singleton.mp hc, h]
      rcases hset d₁ d₂ a b hd12 h1 h2 with ⟨ha, hsa⟩ | ⟨ha, hsa⟩ | ⟨ha, hsa⟩ <;>
        rcases hset d₃ d₄ u v hd34 h3 h4 with ⟨hu, hsu⟩ | ⟨hu, hsu⟩ | ⟨hu, hsu⟩
      · exact absurd (ha.trans hu.symm) hsab
      · exact (by decide : Disjoint ({5, 6} : Finset (Fin 13)) {7, 8}).mono hsa hsu
      · exact (by decide : Disjoint ({5, 6} : Finset (Fin 13)) {9, 10}).mono hsa hsu
      · exact (by decide : Disjoint ({7, 8} : Finset (Fin 13)) {5, 6}).mono hsa hsu
      · exact absurd (ha.trans hu.symm) hsab
      · exact (by decide : Disjoint ({7, 8} : Finset (Fin 13)) {9, 10}).mono hsa hsu
      · exact (by decide : Disjoint ({9, 10} : Finset (Fin 13)) {5, 6}).mono hsa hsu
      · exact (by decide : Disjoint ({9, 10} : Finset (Fin 13)) {7, 8}).mono hsa hsu
      · exact absurd (ha.trans hu.symm) hsab
    have hdisj := hdisj_cols e₁ e₂ x₁ y₁ h12 hl1 hl2 e₃ e₄ x₂ y₂ h34 hl3 hl4 hsym
    have hne12 : eq3Col e₁ ≠ eq3Col e₂ := fun h ↦ hno_mono ⟨e₁, e₂, x₁, y₁, h12, hl1, hl2, h⟩
    have hne34 : eq3Col e₃ ≠ eq3Col e₄ := fun h ↦ hno_mono ⟨e₃, e₄, x₂, y₂, h34, hl3, hl4, h⟩
    have hsub : ({eq3Col e₁, eq3Col e₂} : Finset (Fin 13)) ∪ {eq3Col e₃, eq3Col e₄} ⊆ J := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with (rfl | rfl) | (rfl | rfl) <;> [exact hc1; exact hc2; exact hc3; exact hc4]
    have h4 : 4 ≤ J.card := by
      calc 4 = ({eq3Col e₁, eq3Col e₂} : Finset (Fin 13)).card +
            ({eq3Col e₃, eq3Col e₄} : Finset (Fin 13)).card := by
            rw [Finset.card_pair hne12, Finset.card_pair hne34]
        _ = (({eq3Col e₁, eq3Col e₂} : Finset (Fin 13)) ∪ {eq3Col e₃, eq3Col e₄}).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ J.card := Finset.card_le_card hsub
    omega
  have hA_col : ∀ a : Fin 5, eq3Col (⟨a.1, by omega⟩, 1) = ⟨a.1, by omega⟩ := by
    intro a; fin_cases a <;> decide
  have hnot_bad : ∀ j < 8, ω ∉ badColorEvent 14 2 13 j (by decide) := by
    intro j hj ⟨J, hJc, hcomp⟩
    let E_J := (outGraph ω.1).colorEdges (colouredOutColoring (by decide) ω) (J : Set (Fin 13))
    let H_J := (outGraph ω.1).restrict E_J
    let A : Finset (Fin 5) := Finset.univ.filter fun c ↦ (⟨c.1, by omega⟩ : Fin 13) ∈ J
    let B : Finset (Fin 8) := Finset.univ.filter fun c ↦ (⟨c.1 + 5, by omega⟩ : Fin 13) ∈ J
    have hAB_card : A.card + B.card = J.card := by
      let J1 := J.filter fun c : Fin 13 ↦ c.1 < 5
      let J2 := J.filter fun c : Fin 13 ↦ 5 ≤ c.1
      have hA_eq : A.card = J1.card := Finset.card_bij (fun c _ ↦ ⟨c.1, by omega⟩)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, c.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun c hc ↦ ⟨⟨c.1, (Finset.mem_filter.mp hc).2⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).1⟩, rfl⟩)
      have hB_eq : B.card = J2.card := Finset.card_bij (fun c _ ↦ ⟨c.1 + 5, by omega⟩)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
        (fun c hc ↦ by
          have hc' := Finset.mem_filter.mp hc
          have hc_lt : c.1 < 13 := c.isLt
          have h5 : 5 ≤ c.1 := hc'.2
          have hsub : (⟨c.1 - 5 + 5, by omega⟩ : Fin 13) = c := Fin.ext (by dsimp; omega)
          refine ⟨⟨c.1 - 5, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          rw [hsub]; exact hc'.1)
      have hpart : J1.card + J2.card = J.card := by
        simpa [J1, J2, not_lt] using
          Finset.card_filter_add_card_filter_not (s := J) (p := fun c : Fin 13 ↦ c.1 < 5)
      omega
    let F_A : Finset (Fin 14 × Fin 2) := A.image fun a ↦ (⟨a.1, by omega⟩, 1)
    have hFA_sub : F_A ⊆ eq3AAll := fun e he ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      fin_cases a <;> simp [eq3AAll]
    have hFA_card : F_A.card = A.card :=
      Finset.card_image_of_injective A fun a b h ↦ Fin.ext (by
        have := congrArg (fun x : Fin 14 × Fin 2 ↦ x.1.1) h; exact this)
    have hFA_all_for : (eq3QuotGraph eq3AAll).IsForest := by
      refine eq3_isForest_of_rep (m := 7) (G := eq3QuotGraph eq3AAll) rfl eq3AAll ?_
        eq3Lbl7Max ?_ eq3AAll_ok.2.2
      · ext e
        change (∃ x y, e ∈ eq3AAll ∧ _) ↔ e ∈ eq3AAll
        exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ⟨eq3Phi e.1, eq3Phi (eq3Nb e.1 e.2),
          he, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact eq3_reachable_of_step rfl eq3Lbl7Max eq3Next7 eq3Edge7 eq3Dist7
          fun x hx ↦ ⟨⟨(eq3AAll_ok.2.1 x hx).1, (eq3AAll_ok.2.1 x hx).2.1⟩,
            (eq3AAll_ok.2.1 x hx).2.2.1, (eq3AAll_ok.2.1 x hx).2.2.2⟩
    have hFA_le : eq3QuotGraph F_A ≤ eq3QuotGraph eq3AAll :=
      ⟨Subset.rfl, fun _ _ _ ⟨he, h⟩ ↦ ⟨hFA_sub he, h⟩⟩
    have hFA_for : (eq3QuotGraph F_A).IsForest := hFA_all_for.anti hFA_le
    obtain ⟨idx, F_B, hFB_sub, hFB_card, hFB_mem⟩ := eq3B_exists_max B (by omega)
    have hFB_max_for : ((outGraph eq3Out).restrict (eq3BMax idx : Set _)).IsForest := by
      refine eq3_isForest_of_rep (m := 14)
        (G := (outGraph eq3Out).restrict (eq3BMax idx : Set _))
        (by simp) (eq3BMax idx) (by rw [edgeSet_restrict, edgeSet_outGraph, Set.univ_inter])
        eq3Lbl14Max ?_ (eq3BMax_ok idx).2.2
      exact eq3_reachable_of_step (by simp) eq3Lbl14Max (eq3Next14 idx) (eq3Edge14 idx)
        (eq3Dist14 idx) fun x hx ↦ by
          obtain ⟨he, hlk, hrep, hlt⟩ := (eq3BMax_ok idx).2.1 x hx
          refine ⟨?_, hrep, hlt⟩
          rw [restrict_isLink]
          exact ⟨he, (eq3Out_isLink_iff _ _ _).mpr hlk⟩
    have hFB_for : ((outGraph eq3Out).restrict (F_B : Set _)).IsForest :=
      hFB_max_for.anti (restrict_mono_right _ (by exact_mod_cast hFB_sub))
    have hFA_diff : ∀ e ∈ F_A, eq3Phi e.1 ≠ eq3Phi (eq3Nb e.1 e.2) := fun e he ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      exact eq3_all_edges_A_diff_phi _ (by rw [hA_col]; exact a.2)
    have hFB_same : ∀ e ∈ F_B, eq3Phi e.1 = eq3Phi (eq3Nb e.1 e.2) := fun e he ↦ by
      obtain ⟨h5, _⟩ := hFB_mem e he
      exact eq3_all_edges_B_same_phi e h5
    have hFAB_for : ((outGraph eq3Out).restrict ((F_A ∪ F_B : Finset _) : Set _)).IsForest :=
      eq3_quot_forest_union F_A F_B hFB_same hFA_for hFB_for
    have hsub_EJ : ((F_A ∪ F_B : Finset _) : Set _) ⊆ E_J := fun e he ↦ by
      refine ⟨by simp [edgeSet_outGraph], ?_⟩
      rw [hcol_eq]
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heA | heB
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp heA
        rw [hA_col]
        exact (Finset.mem_filter.mp ha).2
      · obtain ⟨h5, hcB⟩ := hFB_mem e heB
        have hc_lt : (eq3Col e).1 < 13 := (eq3Col e).isLt
        have heq : (⟨(eq3Col e).1 - 5 + 5, by omega⟩ : Fin 13) = eq3Col e :=
          Fin.ext (by dsimp; omega)
        have hmem := (Finset.mem_filter.mp hcB).2
        rwa [heq] at hmem
    let H_AB := (outGraph eq3Out).restrict ((F_A ∪ F_B : Finset _) : Set _)
    have _ : Finite V(H_AB) := by rw [vertexSet_restrict]; exact finite_vertexSet_outGraph eq3Out
    have _ : Finite V(H_J) := by rw [vertexSet_restrict]; exact finite_vertexSet_outGraph eq3Out
    have hident := hFAB_for.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    change V(H_AB).ncard = E(H_AB).ncard + H_AB.componentCount at hident
    rw [vertexSet_restrict, ncard_vertexSet_outGraph,
      edgeSet_restrict, edgeSet_outGraph, Set.univ_inter, Set.ncard_coe_finset] at hident
    have hcomp_le : H_J.componentCount ≤ H_AB.componentCount :=
      componentCount_le_of_le_vertexSet_eq (restrict_mono_right _ hsub_EJ)
        (by simp [H_J, H_AB])
    have hdisj_AB : Disjoint F_A F_B := Finset.disjoint_left.mpr fun e ha hb ↦
      hFA_diff e ha (hFB_same e hb)
    have hFAB_card : (F_A ∪ F_B).card = F_A.card + F_B.card :=
      Finset.card_union_of_disjoint hdisj_AB
    change 13 - J.card + 2 ≤ H_J.componentCount at hcomp
    omega
  have hIcard : I.card = 8 := by decide
  let E_I := (outGraph ω.1).colorEdges (colouredOutColoring (by decide) ω) (I : Set (Fin 13))
  let H_I := (outGraph ω.1).restrict E_I
  have hcomp_I : 13 - I.card + 2 ≤ H_I.componentCount := by
    let lblI : Fin 14 → Fin 14 := fun v ↦
      if v.1 < 6 then ⟨v.1 / 2, by omega⟩
      else if v.1 < 11 then 3
      else ⟨v.1 - 7, by omega⟩
    have hlbl_edge : ∀ e : Fin 14 × Fin 2, eq3Col e ∈ I →
        lblI e.1 = lblI (eq3Nb e.1 e.2) := by decide
    have himg7 : (Finset.univ.image lblI).card = 7 := by decide
    have hcomp_lift : ∀ x y : Fin 14, H_I.Reachable x y → lblI x = lblI y := by
      intro x y hr
      refine hr.elim fun p ↦ ?_
      clear hr
      induction p with
      | nil => rfl
      | @cons a b c e h _ ih =>
        rw [restrict_isLink, eq3Out_isLink_iff] at h
        have hcI : eq3Col e ∈ I := h.1.2
        have hconst := hlbl_edge e hcI
        rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hconst.trans ih
        · exact hconst.symm.trans ih
    have hV_I : V(H_I) = Set.univ := by simp [H_I]
    have _ : Finite V(H_I) := by rw [hV_I]; infer_instance
    have _ : Fintype H_I.ConnectedComponent := Fintype.ofFinite _
    let φ : H_I.ConnectedComponent → Fin 14 := fun C ↦
      lblI (Classical.choose C.property.nonempty)
    have himg_sub : Finset.univ.image lblI ⊆ Finset.univ.image φ := fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      let C := H_I.connectedComponentOf x (hV_I ▸ Set.mem_univ x)
      refine Finset.mem_image.mpr ⟨C, Finset.mem_univ _, ?_⟩
      have hxC := mem_vertexSet_connectedComponentOf_self (G := H_I) (hV_I ▸ Set.mem_univ x)
      have hrC : C.1.Reachable x (Classical.choose C.property.nonempty) :=
        (connected_iff_forall_reachable.mp C.property.connected).2 hxC
          (Classical.choose_spec C.property.nonempty)
      exact (hcomp_lift _ _ (hrC.mono C.property.le)).symm
    have hle : 7 ≤ H_I.componentCount := by
      calc 7 = (Finset.univ.image lblI).card := himg7.symm
        _ ≤ (Finset.univ.image φ).card := Finset.card_le_card himg_sub
        _ ≤ (Finset.univ : Finset H_I.ConnectedComponent).card := Finset.card_image_le
        _ = H_I.componentCount := by
            rw [Finset.card_univ, componentCount_def, Nat.card_eq_fintype_card]
    omega
  have hnb_I : ∀ e ∈ E(H_I), ¬ H_I.IsBridge e :=
    no_bridges_of_min_badColorEvent (by decide) (by decide) ω
      (hnot_bad 7 (by decide)) hIcard hcomp_I
  have hT_ge11 : 11 ≤ (nonTrivialVerts H_I).ncard := by
    have hv_edge : ∀ v : Fin 14, v.1 < 11 → ∃ e : Fin 14 × Fin 2, eq3Col e ∈ I ∧ e.1 = v := by
      decide
    let V11 : Finset (Fin 14) := Finset.univ.filter fun v ↦ v.1 < 11
    have hV11_card : V11.card = 11 := by decide
    have hsub : (V11 : Set (Fin 14)) ⊆ nonTrivialVerts H_I := fun v hv ↦ by
      obtain ⟨e, heI, rfl⟩ := hv_edge v (Finset.mem_filter.mp hv).2
      have hl : H_I.IsLink e e.1 (outNeighbor eq3Out e.1 e.2) := by
        rw [restrict_isLink]
        exact ⟨⟨by simp [edgeSet_outGraph], heI⟩,
          (outGraph_isLink eq3Out e e.1 _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      exact (mem_nonTrivialVerts_iff H_I _).mpr ⟨e, hl.inc_left⟩
    rw [← hV11_card, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨ω, I, hconn, hno_mono, hno_two3, hnot_bad, hIcard, hcomp_I, hnb_I, ?_⟩
  change 3 * (I.card - 1) < 2 * (nonTrivialVerts H_I).ncard
  omega

end BridgesAndSize

end Papers.arxiv_2210_01327
