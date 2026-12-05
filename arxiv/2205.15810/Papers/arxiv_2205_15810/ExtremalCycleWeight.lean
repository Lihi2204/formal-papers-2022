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
public import Papers.arxiv_2205_15810.CycleWeightBound
public import Papers.arxiv_2205_15810.PathWeights

import PaperLib.Combinatorics.Hypergraph.PatternLagrangian
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Extremal Cycle Weight Bound $\beta(k) = 1/k^k$ (Theorem 2 of `arXiv:2205.15810v1`)

Formalizes Section 3 of Lv, Győri, He, Salia, Tompkins, and Zhu (`arXiv:2205.15810v1`):
- Compactness existence of an optimal probability edge weighting on $K_n$;
- Lemma 2 (`\ref{lemma_main}`) for $k \ge 3$ (`eq_edgePathWeight_of_isMaximizer`), together with an
  explicit counterexample on $K_3$ showing that Lemma 2 fails for $k = 2$
  (`exists_counterexample_lemma_main_two`);
- The edge upper bound $w(e) \le 1/k$ (`weight_le_inv_k`);
- Case 1 and Case 2 of Theorem 2 (`\ref{thm1}`), proving $\beta(k) = 1/k^k$ for all $k \ge 3$
  (`weightedCopySum_cycleGraph_le_inv_pow`, `cycleWeightSup_eq_inv_pow`) and characterizing the
  unique extremal weightings supported on a single $k$-cycle
  (`weightedCopySum_cycleGraph_eq_inv_pow_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15810

open SimpleGraph Finset

section MaximizerExistence

/-- `w` maximizes `weightedCopySum (⊤ : SimpleGraph (Fin n)) · (cycleGraph k)` among all
probability edge weights on `K_n`. -/
def IsCycleWeightMaximizer (n k : ℕ) (w : Sym2 (Fin n) → ℝ) : Prop :=
  IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w ∧
    ∀ w' : Sym2 (Fin n) → ℝ, IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w' →
      weightedCopySum (⊤ : SimpleGraph (Fin n)) w' (cycleGraph k) ≤
        weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k)

/-- For every `n ≥ 2` and `k : ℕ`, the continuous multilinear objective
`w ↦ weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k)` attains its maximum on the
compact simplex of probability edge weights on `K_n`. -/
theorem exists_isCycleWeightMaximizer {n k : ℕ} (hn : 2 ≤ n) :
    ∃ w : Sym2 (Fin n) → ℝ, IsCycleWeightMaximizer n k w := by
  classical
  let K : SimpleGraph (Fin n) := ⊤
  let E : Finset (Sym2 (Fin n)) := K.edgeFinset
  have hE_pos : 0 < E.card := by
    refine Finset.card_pos.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    rw [mem_edgeFinset]
    change (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  let embedWeight (x : Fin E.card → ℝ) (e : Sym2 (Fin n)) : ℝ :=
    if he : e ∈ E then x (E.equivFin ⟨e, he⟩) else 0
  let Φ : (Fin E.card → ℝ) → ℝ := fun x ↦
    weightedCopySum K (embedWeight x) (cycleGraph k)
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ, embedWeight]
    simp only [weightedCopySum_def, subgraphEdgeProd_def]
    refine continuous_finsetSum _ fun H' _ ↦ continuous_finsetProd _ fun e _ ↦ ?_
    by_cases he : e ∈ E
    · simp only [he, dite_true]
      exact continuous_apply _
    · simp only [he, dite_false]
      exact continuous_const
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    (TauCeti.UniformPattern.isCompact_stdSimplexSet E.card).exists_isMaxOn
      (TauCeti.UniformPattern.nonempty_stdSimplexSet_iff.mpr hE_pos) hΦ_cont.continuousOn
  rw [TauCeti.UniformPattern.mem_stdSimplexSet_iff] at hxStar_mem
  refine ⟨embedWeight xStar, ⟨?_, ?_⟩, ?_⟩
  · intro e _
    dsimp [embedWeight]
    split_ifs with he
    · exact hxStar_mem.1 _
    · exact le_rfl
  · rw [totalEdgeWeight_eq_sum_edgeFinset]
    have hsum : (∑ e ∈ E, embedWeight xStar e) = ∑ i : Fin E.card, xStar i := by
      refine Finset.sum_bij (fun e he ↦ E.equivFin ⟨e, he⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ h ↦ by
          have := E.equivFin.injective h
          exact congrArg Subtype.val this)
        (fun i _ ↦ ⟨(E.equivFin.symm i).1, (E.equivFin.symm i).2, E.equivFin.apply_symm_apply i⟩)
        (fun e he ↦ dite_eq_left he)
    exact hsum.trans hxStar_mem.2
  · intro w' hw'
    let x' : Fin E.card → ℝ := fun i ↦ w' (E.equivFin.symm i).1
    have hx'_mem : x' ∈ TauCeti.UniformPattern.stdSimplexSet E.card := by
      rw [TauCeti.UniformPattern.mem_stdSimplexSet_iff]
      refine ⟨fun i ↦ hw'.1 _ (mem_edgeFinset.mp (E.equivFin.symm i).2), ?_⟩
      have hsum : (∑ i : Fin E.card, x' i) = ∑ e ∈ E, w' e := by
        refine Finset.sum_bij (fun i _ ↦ (E.equivFin.symm i).1)
          (fun i _ ↦ (E.equivFin.symm i).2)
          (fun i₁ _ i₂ _ h ↦ E.equivFin.symm.injective (Subtype.ext h))
          (fun e he ↦ ⟨E.equivFin ⟨e, he⟩, Finset.mem_univ _,
            congrArg Subtype.val (E.equivFin.symm_apply_apply ⟨e, he⟩)⟩)
          (fun _ _ ↦ rfl)
      rw [hsum, ← totalEdgeWeight_eq_sum_edgeFinset]
      exact hw'.2
    have hagree : weightedCopySum K (embedWeight x') (cycleGraph k) =
        weightedCopySum K w' (cycleGraph k) := by
      rw [weightedCopySum_def, weightedCopySum_def]
      refine Finset.sum_congr rfl fun H' _ ↦ ?_
      rw [subgraphEdgeProd_def, subgraphEdgeProd_def]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have heK : e ∈ E := by
        rw [mem_edgeFinset]
        exact H'.edgeSet_subset ((Set.Finite.mem_toFinset (Set.toFinite H'.edgeSet)).mp he)
      dsimp [embedWeight, x']
      rw [dite_eq_left heK, E.equivFin.symm_apply_apply]
    rw [← hagree]
    exact hxStar_max hx'_mem

end MaximizerExistence

section LemmaMain

private noncomputable def perturbTwoEdges {V : Type*} (w : Sym2 V → ℝ)
    (e₁ e₂ : Sym2 V) (c x : ℝ) (e : Sym2 V) : ℝ := by
  classical
  exact if e = e₁ then x else if e = e₂ then c - x else w e

private lemma isProbabilityEdgeWeight_perturbTwoEdges {V : Type*} [Finite V]
    {w : Sym2 V → ℝ} (hw : IsProbabilityEdgeWeight (⊤ : SimpleGraph V) w)
    {e₁ e₂ : Sym2 V} (he₁ : ¬e₁.IsDiag) (he₂ : ¬e₂.IsDiag) (hne : e₁ ≠ e₂)
    {x : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ w e₁ + w e₂) :
    IsProbabilityEdgeWeight (⊤ : SimpleGraph V) (perturbTwoEdges w e₁ e₂ (w e₁ + w e₂) x) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨?_, ?_⟩
  · intro e he
    unfold perturbTwoEdges
    split_ifs with h1 h2
    · exact hx0
    · linarith
    · exact hw.1 e he
  · rw [totalEdgeWeight_eq_sum_edgeFinset]
    have he₁_mem : e₁ ∈ (⊤ : SimpleGraph V).edgeFinset := by
      rw [mem_edgeFinset]
      induction e₁ using Sym2.ind
      simpa using he₁
    have he₂_mem : e₂ ∈ (⊤ : SimpleGraph V).edgeFinset := by
      rw [mem_edgeFinset]
      induction e₂ using Sym2.ind
      simpa using he₂
    have he₂_erase : e₂ ∈ (⊤ : SimpleGraph V).edgeFinset.erase e₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, he₂_mem⟩
    rw [← Finset.add_sum_erase _ _ he₁_mem, ← Finset.add_sum_erase _ _ he₂_erase]
    have hw_sum := hw.2
    rw [totalEdgeWeight_eq_sum_edgeFinset, ← Finset.add_sum_erase _ _ he₁_mem,
      ← Finset.add_sum_erase _ _ he₂_erase] at hw_sum
    have hrest :
        (∑ e ∈ ((⊤ : SimpleGraph V).edgeFinset.erase e₁).erase e₂,
          perturbTwoEdges w e₁ e₂ (w e₁ + w e₂) x e) =
        ∑ e ∈ ((⊤ : SimpleGraph V).edgeFinset.erase e₁).erase e₂, w e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
      have hne1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      unfold perturbTwoEdges
      rw [ite_eq_right hne1, ite_eq_right hne2]
    rw [hrest]
    unfold perturbTwoEdges
    rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
    linarith

private lemma subgraphEdgeProd_perturb_cases {V : Type*} [Finite V]
    {w : Sym2 V → ℝ} {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂)
    (hw₁ : w e₁ ≠ 0) (hw₂ : w e₂ ≠ 0) (c x : ℝ) (H' : (⊤ : SimpleGraph V).Subgraph) :
    (by classical
      let E := (Set.toFinite H'.edgeSet).toFinset
      exact subgraphEdgeProd (perturbTwoEdges w e₁ e₂ c x) H' =
        if e₁ ∈ E then
          if e₂ ∈ E then x * (c - x) * (subgraphEdgeProd w H' / (w e₁ * w e₂))
          else x * (subgraphEdgeProd w H' / w e₁)
        else
          if e₂ ∈ E then (c - x) * (subgraphEdgeProd w H' / w e₂)
          else subgraphEdgeProd w H') := by
  classical
  dsimp only
  set E := (Set.toFinite H'.edgeSet).toFinset
  by_cases h1 : e₁ ∈ E <;> by_cases h2 : e₂ ∈ E
  · simp only [h1, h2, ite_true]
    have h2' : e₂ ∈ E.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
    have hprod_p : subgraphEdgeProd (perturbTwoEdges w e₁ e₂ c x) H' =
        x * ((c - x) * ∏ e ∈ (E.erase e₁).erase e₂, w e) := by
      rw [subgraphEdgeProd_def, ← Finset.mul_prod_erase E _ h1,
        ← Finset.mul_prod_erase (E.erase e₁) _ h2']
      have hrest : (∏ e ∈ (E.erase e₁).erase e₂, perturbTwoEdges w e₁ e₂ c x e) =
          ∏ e ∈ (E.erase e₁).erase e₂, w e := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
        have hne1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        unfold perturbTwoEdges
        rw [ite_eq_right hne1, ite_eq_right hne2]
      rw [hrest]
      unfold perturbTwoEdges
      rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
    have hprod_w : subgraphEdgeProd w H' =
        w e₁ * (w e₂ * ∏ e ∈ (E.erase e₁).erase e₂, w e) := by
      rw [subgraphEdgeProd_def, ← Finset.mul_prod_erase E _ h1,
        ← Finset.mul_prod_erase (E.erase e₁) _ h2']
    rw [hprod_p, hprod_w]
    field_simp [hw₁, hw₂]
  · simp only [h1, h2, ite_true, ite_false]
    have hprod_p : subgraphEdgeProd (perturbTwoEdges w e₁ e₂ c x) H' =
        x * ∏ e ∈ E.erase e₁, w e := by
      rw [subgraphEdgeProd_def, ← Finset.mul_prod_erase E _ h1]
      have hrest : (∏ e ∈ E.erase e₁, perturbTwoEdges w e₁ e₂ c x e) =
          ∏ e ∈ E.erase e₁, w e := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne1 : e ≠ e₁ := (Finset.mem_erase.mp he).1
        have hne2 : e ≠ e₂ := fun heq ↦ h2 (heq ▸ (Finset.mem_erase.mp he).2)
        unfold perturbTwoEdges
        rw [ite_eq_right hne1, ite_eq_right hne2]
      rw [hrest]
      unfold perturbTwoEdges
      rw [ite_eq_left rfl]
    have hprod_w : subgraphEdgeProd w H' = w e₁ * ∏ e ∈ E.erase e₁, w e := by
      rw [subgraphEdgeProd_def, ← Finset.mul_prod_erase E _ h1]
    rw [hprod_p, hprod_w]
    field_simp [hw₁]
  · simp only [h1, h2, ite_false, ite_true]
    have hprod_p : subgraphEdgeProd (perturbTwoEdges w e₁ e₂ c x) H' =
        (c - x) * ∏ e ∈ E.erase e₂, w e := by
      rw [subgraphEdgeProd_def, ← Finset.mul_prod_erase E _ h2]
      have hrest : (∏ e ∈ E.erase e₂, perturbTwoEdges w e₁ e₂ c x e) =
          ∏ e ∈ E.erase e₂, w e := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
        have hne1 : e ≠ e₁ := fun heq ↦ h1 (heq ▸ (Finset.mem_erase.mp he).2)
        unfold perturbTwoEdges
        rw [ite_eq_right hne1, ite_eq_right hne2]
      rw [hrest]
      unfold perturbTwoEdges
      rw [ite_eq_right hne.symm, ite_eq_left rfl]
    have hprod_w : subgraphEdgeProd w H' = w e₂ * ∏ e ∈ E.erase e₂, w e := by
      rw [subgraphEdgeProd_def, ← Finset.mul_prod_erase E _ h2]
    rw [hprod_p, hprod_w]
    field_simp [hw₂]
  · simp only [h1, h2, ite_false]
    rw [subgraphEdgeProd_def, subgraphEdgeProd_def]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hne1 : e ≠ e₁ := fun heq ↦ h1 (heq ▸ he)
    have hne2 : e ≠ e₂ := fun heq ↦ h2 (heq ▸ he)
    unfold perturbTwoEdges
    rw [ite_eq_right hne1, ite_eq_right hne2]

/-- **Lemma 2 (`\ref{lemma_main}` in `arXiv:2205.15810v1`) for `3 ≤ k`**: if `w` maximizes
$\sum_{C_k \subseteq K_n} p_w(C_k)$ over probability edge weights on $K_n$, then any two distinct
edges $e_1, e_2$ with $w(e_1) > 0$ and $w(e_2) > 0$ satisfy $f(k, e_1) = f(k, e_2)$. -/
theorem eq_edgePathWeight_of_isMaximizer {n k : ℕ} (hk : 3 ≤ k)
    {w : Sym2 (Fin n) → ℝ} (hmax : IsCycleWeightMaximizer n k w)
    {e₁ e₂ : Sym2 (Fin n)} (he₁ : ¬e₁.IsDiag) (he₂ : ¬e₂.IsDiag) (hne : e₁ ≠ e₂)
    (hw₁ : 0 < w e₁) (hw₂ : 0 < w e₂) :
    edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₁ =
      edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₂ := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  let c := w e₁ + w e₂
  let 𝒞 := (Set.toFinite {G' : (⊤ : SimpleGraph (Fin n)).Subgraph |
    Nonempty (cycleGraph k ≃g G'.coe)}).toFinset
  let memE (H' : (⊤ : SimpleGraph (Fin n)).Subgraph) (e : Sym2 (Fin n)) : Prop :=
    e ∈ (Set.toFinite H'.edgeSet).toFinset
  let A := (𝒞.filter fun H' ↦ memE H' e₁ ∧ memE H' e₂).sum
    (fun H' ↦ subgraphEdgeProd w H' / (w e₁ * w e₂))
  let B₁ := (𝒞.filter fun H' ↦ memE H' e₁ ∧ ¬memE H' e₂).sum
    (fun H' ↦ subgraphEdgeProd w H' / w e₁)
  let B₂ := (𝒞.filter fun H' ↦ ¬memE H' e₁ ∧ memE H' e₂).sum
    (fun H' ↦ subgraphEdgeProd w H' / w e₂)
  let C := (𝒞.filter fun H' ↦ ¬memE H' e₁ ∧ ¬memE H' e₂).sum (subgraphEdgeProd w)
  have hA_nonneg : 0 ≤ A := by
    refine Finset.sum_nonneg fun H' _ ↦ div_nonneg ?_ (by positivity)
    rw [subgraphEdgeProd_def]
    exact Finset.prod_nonneg fun e he ↦
      hmax.1.1 e (H'.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he))
  have hquad : ∀ x : ℝ,
      weightedCopySum (⊤ : SimpleGraph (Fin n)) (perturbTwoEdges w e₁ e₂ c x) (cycleGraph k) =
        A * (x * (c - x)) + B₁ * x + B₂ * (c - x) + C := by
    intro x
    rw [weightedCopySum_def]
    have hsplit : ∀ f : (⊤ : SimpleGraph (Fin n)).Subgraph → ℝ,
        𝒞.sum f =
          (𝒞.filter fun H' ↦ memE H' e₁ ∧ memE H' e₂).sum f +
          (𝒞.filter fun H' ↦ memE H' e₁ ∧ ¬memE H' e₂).sum f +
          (𝒞.filter fun H' ↦ ¬memE H' e₁ ∧ memE H' e₂).sum f +
          (𝒞.filter fun H' ↦ ¬memE H' e₁ ∧ ¬memE H' e₂).sum f := by
      intro f
      have h1 := Finset.sum_filter_add_sum_filter_not 𝒞 (fun H' ↦ memE H' e₁) f
      have h2 := Finset.sum_filter_add_sum_filter_not
        (𝒞.filter fun H' ↦ memE H' e₁) (fun H' ↦ memE H' e₂) f
      have h3 := Finset.sum_filter_add_sum_filter_not
        (𝒞.filter fun H' ↦ ¬memE H' e₁) (fun H' ↦ memE H' e₂) f
      simp only [Finset.filter_filter] at h2 h3
      linarith
    rw [hsplit]
    have h1 : (𝒞.filter fun H' ↦ memE H' e₁ ∧ memE H' e₂).sum
        (subgraphEdgeProd (perturbTwoEdges w e₁ e₂ c x)) = A * (x * (c - x)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun H' hH' ↦ ?_
      rcases (Finset.mem_filter.mp hH').2 with ⟨he1, he2⟩
      have hp := subgraphEdgeProd_perturb_cases hne hw₁.ne' hw₂.ne' c x H'
      dsimp only at hp
      simp only [memE] at he1 he2
      rw [hp, ite_eq_left he1, ite_eq_left he2]
      ring
    have h2 : (𝒞.filter fun H' ↦ memE H' e₁ ∧ ¬memE H' e₂).sum
        (subgraphEdgeProd (perturbTwoEdges w e₁ e₂ c x)) = B₁ * x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun H' hH' ↦ ?_
      rcases (Finset.mem_filter.mp hH').2 with ⟨he1, he2⟩
      have hp := subgraphEdgeProd_perturb_cases hne hw₁.ne' hw₂.ne' c x H'
      dsimp only at hp
      simp only [memE] at he1 he2
      rw [hp, ite_eq_left he1, ite_eq_right he2]
      ring
    have h3 : (𝒞.filter fun H' ↦ ¬memE H' e₁ ∧ memE H' e₂).sum
        (subgraphEdgeProd (perturbTwoEdges w e₁ e₂ c x)) = B₂ * (c - x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun H' hH' ↦ ?_
      rcases (Finset.mem_filter.mp hH').2 with ⟨he1, he2⟩
      have hp := subgraphEdgeProd_perturb_cases hne hw₁.ne' hw₂.ne' c x H'
      dsimp only at hp
      simp only [memE] at he1 he2
      rw [hp, ite_eq_right he1, ite_eq_left he2]
      ring
    have h4 : (𝒞.filter fun H' ↦ ¬memE H' e₁ ∧ ¬memE H' e₂).sum
        (subgraphEdgeProd (perturbTwoEdges w e₁ e₂ c x)) = C := by
      refine Finset.sum_congr rfl fun H' hH' ↦ ?_
      rcases (Finset.mem_filter.mp hH').2 with ⟨he1, he2⟩
      have hp := subgraphEdgeProd_perturb_cases hne hw₁.ne' hw₂.ne' c x H'
      dsimp only at hp
      simp only [memE] at he1 he2
      rw [hp, ite_eq_right he1, ite_eq_right he2]
    rw [h1, h2, h3, h4]
  have hf₁ : w e₁ * (A * w e₂ + B₁) =
      w e₁ * edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₁ := by
    have hsum1 := sum_subgraphEdgeProd_mem_eq hk w he₁
    have hpart := Finset.sum_filter_add_sum_filter_not
      (𝒞.filter fun H' ↦ memE H' e₁) (fun H' ↦ memE H' e₂) (subgraphEdgeProd w)
    simp only [Finset.filter_filter] at hpart
    have ha : w e₁ * (A * w e₂) =
        (𝒞.filter fun H' ↦ memE H' e₁ ∧ memE H' e₂).sum (subgraphEdgeProd w) := by
      dsimp [A]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H' _ ↦ ?_
      field_simp [hw₁.ne', hw₂.ne']
    have hb : w e₁ * B₁ =
        (𝒞.filter fun H' ↦ memE H' e₁ ∧ ¬memE H' e₂).sum (subgraphEdgeProd w) := by
      dsimp [B₁]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H' _ ↦ ?_
      field_simp [hw₁.ne']
    rw [mul_add, ha, hb, hpart]
    convert hsum1
  have hf₂ : w e₂ * (A * w e₁ + B₂) =
      w e₂ * edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₂ := by
    have hsum2 := sum_subgraphEdgeProd_mem_eq hk w he₂
    have hpart := Finset.sum_filter_add_sum_filter_not
      (𝒞.filter fun H' ↦ memE H' e₂) (fun H' ↦ memE H' e₁) (subgraphEdgeProd w)
    simp only [Finset.filter_filter] at hpart
    have ha : w e₂ * (A * w e₁) =
        (𝒞.filter fun H' ↦ memE H' e₂ ∧ memE H' e₁).sum (subgraphEdgeProd w) := by
      have hcomm : (𝒞.filter fun H' ↦ memE H' e₁ ∧ memE H' e₂) =
          (𝒞.filter fun H' ↦ memE H' e₂ ∧ memE H' e₁) := by
        ext H'
        simp only [Finset.mem_filter, and_comm]
      dsimp [A]
      rw [← hcomm, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H' _ ↦ ?_
      field_simp [hw₁.ne', hw₂.ne']
    have hb : w e₂ * B₂ =
        (𝒞.filter fun H' ↦ memE H' e₂ ∧ ¬memE H' e₁).sum (subgraphEdgeProd w) := by
      have hcomm : (𝒞.filter fun H' ↦ ¬memE H' e₁ ∧ memE H' e₂) =
          (𝒞.filter fun H' ↦ memE H' e₂ ∧ ¬memE H' e₁) := by
        ext H'
        simp only [Finset.mem_filter, and_comm]
      dsimp [B₂]
      rw [← hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H' _ ↦ ?_
      field_simp [hw₂.ne']
    rw [mul_add, ha, hb, hpart]
    convert hsum2
  have hw_self : perturbTwoEdges w e₁ e₂ c (w e₁) = w := by
    ext e
    unfold perturbTwoEdges
    dsimp [c]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]; ring
    · rfl
  let D := A * (w e₂ - w e₁) + B₁ - B₂
  have hmax_step : ∀ δ : ℝ, 0 < δ → δ ≤ w e₁ → δ ≤ w e₂ → |D| ≤ A * δ := by
    intro δ hδ0 hδ1 hδ2
    have hprob_plus : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n))
        (perturbTwoEdges w e₁ e₂ c (w e₁ + δ)) :=
      isProbabilityEdgeWeight_perturbTwoEdges hmax.1 he₁ he₂ hne (by linarith) (by linarith)
    have hprob_minus : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n))
        (perturbTwoEdges w e₁ e₂ c (w e₁ - δ)) :=
      isProbabilityEdgeWeight_perturbTwoEdges hmax.1 he₁ he₂ hne (by linarith) (by linarith)
    have hle_plus :
        weightedCopySum (⊤ : SimpleGraph (Fin n)) (perturbTwoEdges w e₁ e₂ c (w e₁ + δ))
          (cycleGraph k) ≤
        weightedCopySum (⊤ : SimpleGraph (Fin n)) (perturbTwoEdges w e₁ e₂ c (w e₁))
          (cycleGraph k) := by
      have := hmax.2 _ hprob_plus
      rwa [hw_self]
    have hle_minus :
        weightedCopySum (⊤ : SimpleGraph (Fin n)) (perturbTwoEdges w e₁ e₂ c (w e₁ - δ))
          (cycleGraph k) ≤
        weightedCopySum (⊤ : SimpleGraph (Fin n)) (perturbTwoEdges w e₁ e₂ c (w e₁))
          (cycleGraph k) := by
      have := hmax.2 _ hprob_minus
      rwa [hw_self]
    rw [hquad (w e₁ + δ), hquad (w e₁)] at hle_plus
    rw [hquad (w e₁ - δ), hquad (w e₁)] at hle_minus
    have hdiff_plus : 0 ≤ δ * (A * δ - D) := by
      have : (A * (w e₁ * (c - w e₁)) + B₁ * w e₁ + B₂ * (c - w e₁) + C) -
          (A * ((w e₁ + δ) * (c - (w e₁ + δ))) + B₁ * (w e₁ + δ) + B₂ * (c - (w e₁ + δ)) + C) =
          δ * (A * δ - D) := by
        dsimp [c, D]; ring
      linarith
    have hdiff_minus : 0 ≤ δ * (A * δ + D) := by
      have : (A * (w e₁ * (c - w e₁)) + B₁ * w e₁ + B₂ * (c - w e₁) + C) -
          (A * ((w e₁ - δ) * (c - (w e₁ - δ))) + B₁ * (w e₁ - δ) + B₂ * (c - (w e₁ - δ)) + C) =
          δ * (A * δ + D) := by
        dsimp [c, D]; ring
      linarith
    have h1 : D ≤ A * δ := by nlinarith
    have h2 : -D ≤ A * δ := by nlinarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hD_zero : D = 0 := by
    by_contra hD_ne
    have hD_pos : 0 < |D| := abs_pos.mpr hD_ne
    let δ := min (min (w e₁) (w e₂)) (|D| / (2 * A + 2))
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min hw₁ hw₂) (div_pos hD_pos (by linarith))
    have hbound := hmax_step δ hδ_pos
      (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ_le : δ ≤ |D| / (2 * A + 2) := min_le_right _ _
    have hA_bound : A * δ ≤ A * (|D| / (2 * A + 2)) :=
      mul_le_mul_of_nonneg_left hδ_le hA_nonneg
    have hstrict : A * (|D| / (2 * A + 2)) < |D| := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hB_eq : A * w e₂ + B₁ = A * w e₁ + B₂ := by
    dsimp [D] at hD_zero
    linarith
  have h1_eq : A * w e₂ + B₁ = edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₁ :=
    mul_left_cancel₀ hw₁.ne' hf₁
  have h2_eq : A * w e₁ + B₂ = edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₂ :=
    mul_left_cancel₀ hw₂.ne' hf₂
  rw [← h1_eq, ← h2_eq, hB_eq]

/-- Counterexample to Lemma 2 (`\ref{lemma_main}` in `arXiv:2205.15810v1`) when `k = 2`: on `K_3`,
every probability edge weight `w` achieves
`weightedCopySum (⊤ : SimpleGraph (Fin 3)) w (cycleGraph 2) = 1`,
so `w` with `w(01) = 2/3`, `w(12) = 1/3`, `w(02) = 0` is a global maximizer with two positive-weight
edges having unequal `2`-vertex path weights `f(2, 0, 1) = 2/3 ≠ 1/3 = f(2, 1, 2)`. -/
theorem exists_counterexample_lemma_main_two :
    ∃ (w : Sym2 (Fin 3) → ℝ) (e₁ e₂ : Sym2 (Fin 3)),
      IsCycleWeightMaximizer 3 2 w ∧
      ¬e₁.IsDiag ∧ ¬e₂.IsDiag ∧ e₁ ≠ e₂ ∧
      0 < w e₁ ∧ 0 < w e₂ ∧
      edgePathWeight (⊤ : SimpleGraph (Fin 3)) w 2 e₁ ≠
        edgePathWeight (⊤ : SimpleGraph (Fin 3)) w 2 e₂ := by
  classical
  let e₁ : Sym2 (Fin 3) := s(0, 1)
  let e₂ : Sym2 (Fin 3) := s(1, 2)
  let w : Sym2 (Fin 3) → ℝ := fun e ↦
    if e = e₁ then 2 / 3 else if e = e₂ then 1 / 3 else 0
  have he₁_diag : ¬e₁.IsDiag := by decide
  have he₂_diag : ¬e₂.IsDiag := by decide
  have hne₁₂ : e₁ ≠ e₂ := by decide
  have hsum_eq_one : ∀ w' : Sym2 (Fin 3) → ℝ,
      IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin 3)) w' →
      weightedCopySum (⊤ : SimpleGraph (Fin 3)) w' (cycleGraph 2) = 1 := by
    intro w' hw'
    let 𝒞 := (Set.toFinite {G' : (⊤ : SimpleGraph (Fin 3)).Subgraph |
      Nonempty (cycleGraph 2 ≃g G'.coe)}).toFinset
    rw [weightedCopySum_def]
    have hbij : 𝒞.sum (subgraphEdgeProd w') =
        (⊤ : SimpleGraph (Fin 3)).edgeFinset.sum w' := by
      refine Finset.sum_bij
        (fun H' hH' ↦ by
          rw [Set.Finite.mem_toFinset] at hH'
          let e₀ := Classical.choice hH'
          exact s((e₀ 0).1, (e₀ 1).1))
        (fun H' hH' ↦ by
          rw [Set.Finite.mem_toFinset] at hH'
          let e₀ := Classical.choice hH'
          rw [mem_edgeFinset]
          exact Subtype.val_injective.ne (e₀.injective.ne (by decide)))
        (fun H₁ hH₁ H₂ hH₂ h ↦ by
          rw [Set.Finite.mem_toFinset] at hH₁ hH₂
          let e₁' := Classical.choice hH₁
          let e₂' := Classical.choice hH₂
          have hadj_cyc : (cycleGraph 2).Adj (0 : Fin 2) 1 := by
            rw [cycleGraph_adj']; left; decide
          have hunique : ∀ (H' : (⊤ : SimpleGraph (Fin 3)).Subgraph)
              (e₀ : cycleGraph 2 ≃g H'.coe) (ed : Sym2 (Fin 3)),
              ed ∈ H'.edgeSet ↔ ed = s((e₀ 0).1, (e₀ 1).1) := by
            intro H' e₀ ed
            constructor
            · intro hed
              rw [← H'.image_coe_edgeSet_coe] at hed
              rcases hed with ⟨ec, hec, rfl⟩
              have he_c : (e₀.symm.mapEdgeSet ⟨ec, hec⟩).1 ∈ (cycleGraph 2).edgeSet :=
                (e₀.symm.mapEdgeSet ⟨ec, hec⟩).2
              have hec_map : Sym2.map e₀ (e₀.symm.mapEdgeSet ⟨ec, hec⟩).1 = ec := by
                change Sym2.map e₀ (Sym2.map e₀.symm ec) = ec
                rw [Sym2.map_map]
                simp
              generalize (e₀.symm.mapEdgeSet ⟨ec, hec⟩).1 = x at he_c hec_map
              induction x using Sym2.ind with | _ a b =>
              have hab : a ≠ b := (cycleGraph 2).ne_of_adj he_c
              fin_cases a <;> fin_cases b
              · exact (hab rfl).elim
              · have hmap : Sym2.map Subtype.val (Sym2.map e₀ s(0, 1)) =
                    Sym2.map Subtype.val ec := congrArg (Sym2.map Subtype.val) hec_map
                exact hmap.symm
              · have hmap : Sym2.map Subtype.val (Sym2.map e₀ s(1, 0)) =
                    Sym2.map Subtype.val ec := congrArg (Sym2.map Subtype.val) hec_map
                rw [Sym2.eq_swap] at hmap
                exact hmap.symm
              · exact (hab rfl).elim
            · rintro rfl
              exact e₀.map_rel_iff.mpr hadj_cyc
          have hver_unique : ∀ (H' : (⊤ : SimpleGraph (Fin 3)).Subgraph)
              (e₀ : cycleGraph 2 ≃g H'.coe) (v : Fin 3),
              v ∈ H'.verts ↔ v = (e₀ 0).1 ∨ v = (e₀ 1).1 := by
            intro H' e₀ v
            constructor
            · intro hv
              obtain ⟨x, hx⟩ := e₀.surjective ⟨v, hv⟩
              fin_cases x
              · exact Or.inl (congrArg Subtype.val hx).symm
              · exact Or.inr (congrArg Subtype.val hx).symm
            · rintro (rfl | rfl)
              · exact (e₀ 0).2
              · exact (e₀ 1).2
          ext a b
          · rw [hver_unique H₁ e₁' a, hver_unique H₂ e₂' a]
            rcases Sym2.eq_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · rw [h0, h1]
            · rw [h0, h1, or_comm]
          · change s(a, b) ∈ H₁.edgeSet ↔ s(a, b) ∈ H₂.edgeSet
            rw [hunique H₁ e₁', hunique H₂ e₂', h])
        (fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
          rw [mem_edgeFinset] at he
          change u ≠ v at he
          let H' : (⊤ : SimpleGraph (Fin 3)).Subgraph :=
            { verts := {u, v}
              Adj := fun a b ↦ s(a, b) = s(u, v)
              adj_sub := fun hab ↦ by
                rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he
                · exact he.symm
              edge_vert := fun hab ↦ by
                rcases Sym2.eq_iff.mp hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
              symm := ⟨fun _ _ hab ↦ by rwa [Sym2.eq_swap]⟩ }
          let e₀ : cycleGraph 2 ≃g H'.coe :=
            { toFun := fun x ↦ if x = 0 then ⟨u, by simp [H']⟩ else ⟨v, by simp [H']⟩
              invFun := fun y ↦ if y.1 = u then 0 else 1
              left_inv := fun x ↦ by fin_cases x <;> simp [he.symm]
              right_inv := fun y ↦ by
                rcases y with ⟨z, hz⟩
                simp only [H', Set.mem_insert_iff, Set.mem_singleton_iff] at hz
                rcases hz with rfl | rfl <;> simp [he.symm]
              map_rel_iff' := by
                intro a b
                fin_cases a <;> fin_cases b
                · simp [H']
                · simp [H', cycleGraph_adj']
                · simp [H', cycleGraph_adj', Sym2.eq_swap]
                · simp [H'] }
          refine ⟨H', (Set.Finite.mem_toFinset _).mpr ⟨e₀⟩, ?_⟩
          generalize Classical.choice (show Nonempty (cycleGraph 2 ≃g H'.coe) from ⟨e₀⟩) = e'
          have h0 := (e' 0).2
          have h1 := (e' 1).2
          have hne01 : (e' 0).1 ≠ (e' 1).1 := Subtype.val_injective.ne (e'.injective.ne (by decide))
          simp only [H', Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
          dsimp only
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
          · exact (hne01 (h0.trans h1.symm)).elim
          · rw [h0, h1]
          · rw [h0, h1, Sym2.eq_swap]
          · exact (hne01 (h0.trans h1.symm)).elim)
        (fun H' hH' ↦ by
          rw [Set.Finite.mem_toFinset] at hH'
          let e₀ := Classical.choice hH'
          have hadj_cyc : (cycleGraph 2).Adj (0 : Fin 2) 1 := by
            rw [cycleGraph_adj']; left; decide
          have heset : (Set.toFinite H'.edgeSet).toFinset = {s((e₀ 0).1, (e₀ 1).1)} := by
            ext ed
            rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
            constructor
            · intro hed
              rw [← H'.image_coe_edgeSet_coe] at hed
              rcases hed with ⟨ec, hec, rfl⟩
              have he_c : (e₀.symm.mapEdgeSet ⟨ec, hec⟩).1 ∈ (cycleGraph 2).edgeSet :=
                (e₀.symm.mapEdgeSet ⟨ec, hec⟩).2
              have hec_map : Sym2.map e₀ (e₀.symm.mapEdgeSet ⟨ec, hec⟩).1 = ec := by
                change Sym2.map e₀ (Sym2.map e₀.symm ec) = ec
                rw [Sym2.map_map]
                simp
              generalize (e₀.symm.mapEdgeSet ⟨ec, hec⟩).1 = x at he_c hec_map
              induction x using Sym2.ind with | _ a b =>
              have hab : a ≠ b := (cycleGraph 2).ne_of_adj he_c
              fin_cases a <;> fin_cases b
              · exact (hab rfl).elim
              · exact (congrArg (Sym2.map Subtype.val) hec_map).symm
              · have hmap := congrArg (Sym2.map Subtype.val) hec_map
                rw [Sym2.eq_swap] at hmap
                exact hmap.symm
              · exact (hab rfl).elim
            · rintro rfl
              exact e₀.map_rel_iff.mpr hadj_cyc
          rw [subgraphEdgeProd_def, heset, Finset.prod_singleton])
    rw [hbij, ← totalEdgeWeight_eq_sum_edgeFinset]
    exact hw'.2
  have hw_prob : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin 3)) w := by
    refine ⟨fun e _ ↦ by dsimp [w]; split_ifs <;> norm_num, ?_⟩
    rw [totalEdgeWeight_eq_sum_edgeFinset]
    have hE3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
    rw [hE3]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [w, e₁, e₂]
    norm_num
  refine ⟨w, e₁, e₂, ⟨hw_prob, fun w' hw' ↦ by rw [hsum_eq_one w' hw', hsum_eq_one w hw_prob]⟩,
    he₁_diag, he₂_diag, hne₁₂, ?_, ?_, ?_⟩
  · dsimp [w, e₁]; norm_num
  · dsimp [w, e₁, e₂]; norm_num
  · change pathWeightBetween (⊤ : SimpleGraph (Fin 3)) w 2 0 1 ≠
      pathWeightBetween (⊤ : SimpleGraph (Fin 3)) w 2 1 2
    rw [pathWeightBetween_two (huv := by decide), pathWeightBetween_two (huv := by decide)]
    simp only [top_adj, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, ↓reduceIte,
      Fin.reduceEq]
    dsimp [w, e₁, e₂]
    norm_num

end LemmaMain

section MainBound

/-- Under a probability edge-weight maximizer `w` on `K_n` (`3 ≤ k`), every positive-weight
edge `e` satisfies `f(k, e) = k * ∑_{C_k ⊆ K_n} p_w(C_k)`. -/
lemma edgePathWeight_eq_k_mul_of_pos {n k : ℕ} (hk : 3 ≤ k)
    {w : Sym2 (Fin n) → ℝ} (hmax : IsCycleWeightMaximizer n k w)
    {e₀ : Sym2 (Fin n)} (he₀_edge : e₀ ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset)
    (hw₀ : 0 < w e₀) :
    edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₀ =
      (k : ℝ) * weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  have he₀_diag : ¬e₀.IsDiag := by
    rw [mem_edgeFinset] at he₀_edge
    simpa using he₀_edge
  have hsum := k_mul_weightedCopySum_eq_sum_edges hk w
  have hall_eq : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      w e * edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e =
        w e * edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₀ := by
    intro e he
    by_cases hwe : w e = 0
    · simp [hwe]
    · have hwe_pos : 0 < w e :=
        lt_of_le_of_ne (hmax.1.1 e (mem_edgeFinset.mp he)) (Ne.symm hwe)
      by_cases heq : e = e₀
      · subst heq; rfl
      · have he_diag : ¬e.IsDiag := by
          rw [mem_edgeFinset] at he
          simpa using he
        rw [eq_edgePathWeight_of_isMaximizer hk hmax he_diag he₀_diag heq hwe_pos hw₀]
  have hsum' : (k : ℝ) * weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) =
      ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
        w e * edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e := by
    convert hsum
  rw [hsum']
  symm
  calc
    (∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
        w e * edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e)
      = ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
          w e * edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₀ :=
        Finset.sum_congr rfl hall_eq
    _ = (∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, w e) *
          edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₀ := by
        rw [Finset.sum_mul]
    _ = edgePathWeight (⊤ : SimpleGraph (Fin n)) w k e₀ := by
        rw [← totalEdgeWeight_eq_sum_edgeFinset, hmax.1.2, one_mul]

/-- Under a probability edge-weight maximizer `w` on `K_n` (`3 ≤ k`) with positive cycle sum,
every edge satisfies `w(e) ≤ 1 / k`. -/
lemma weight_le_inv_k {n k : ℕ} (hk : 3 ≤ k)
    {w : Sym2 (Fin n) → ℝ} (hmax : IsCycleWeightMaximizer n k w)
    (hpos : 0 < weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k))
    {e : Sym2 (Fin n)} (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset) :
    w e ≤ 1 / (k : ℝ) := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  by_cases hwe : w e = 0
  · rw [hwe]; positivity
  · have hwe_pos : 0 < w e :=
      lt_of_le_of_ne (hmax.1.1 e (mem_edgeFinset.mp he)) (Ne.symm hwe)
    have he_diag : ¬e.IsDiag := by
      rw [mem_edgeFinset] at he
      simpa using he
    let 𝒞 := (Set.toFinite {G' : (⊤ : SimpleGraph (Fin n)).Subgraph |
      Nonempty (cycleGraph k ≃g G'.coe)}).toFinset
    have hle_total :
        (𝒞.filter fun H' ↦ e ∈ (Set.toFinite H'.edgeSet).toFinset).sum (subgraphEdgeProd w) ≤
          weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) := by
      rw [weightedCopySum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun H' _ _ ↦
        Finset.prod_nonneg fun e' he' ↦
          hmax.1.1 e' (H'.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he'))
    have hmem := sum_subgraphEdgeProd_mem_eq hk w he_diag
    rw [edgePathWeight_eq_k_mul_of_pos hk hmax he hwe_pos] at hmem
    have hmul_le : (w e * (k : ℝ)) * weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) ≤
        1 * weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) := by
      rw [mul_assoc, ← hmem]
      simpa [𝒞] using hle_total
    have hk_prod : w e * (k : ℝ) ≤ 1 := le_of_mul_le_mul_right hmul_le hpos
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
    exact hk_prod

private lemma pathWeightBetween_deleteEdge_endpoints {V : Type*} [Fintype V]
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

private lemma greedy_budget_le_one {V : Type*} [Fintype V] {k : ℕ} (hk : 3 ≤ k)
    {w : Sym2 V → ℝ} (hw : IsProbabilityEdgeWeight (⊤ : SimpleGraph V) w)
    {v₁ v₀ : V} (hv₁₀ : v₁ ≠ v₀) {v : Fin (k - 1) → V}
    (hv0 : v ⟨0, by omega⟩ = v₁) (hvinj : Function.Injective v) (hvu : ∀ i, v i ≠ v₀)
    {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k - 2) :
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
    have hadj := (Finset.mem_filter.mp hu).2
    rw [seqAt_of_lt v v₀ (by omega : i - 1 < k - 1)] at hadj heq
    by_cases hi1 : i = 1
    · subst hi1
      have hidx : (⟨1 - 1, by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [hidx, hv0] at hadj heq
      rw [residualGraph_one] at hadj
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv₁₀ h1
      · subst h2; exact hadj.2 rfl
    · have hne1 : v ⟨i - 1, by omega⟩ ≠ v₁ := by
        rw [← hv0]
        exact hvinj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have hne0 : v ⟨i - 1, by omega⟩ ≠ v₀ := hvu _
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
    rcases Finset.mem_image.mp hei with ⟨u₁, hu₁, rfl⟩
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
  have hsub_all : E₀ ∪ U_stars ∪ E_rem ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    refine Finset.union_subset (Finset.union_subset hE₀_sub ?_) hE_rem_sub
    exact Finset.biUnion_subset.mpr hE_star_sub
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
    (E₀ ∪ U_stars ∪ E_rem).sum w
      ≤ (⊤ : SimpleGraph V).edgeFinset.sum w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun e he _ ↦
          hw.1 e (mem_edgeFinset.mp he)
    _ = 1 := by rw [← totalEdgeWeight_eq_sum_edgeFinset]; exact hw.2

/-- **Core Case 1 / Case 2 bound of Theorem 2 (`\ref{thm1}` in `arXiv:2205.15810v1`)**:
for any `3 ≤ k ≤ n` and any probability edge-weight maximizer `w` on `K_n`,
$\sum_{C_k \subseteq K_n} p_w(C_k) \le 1/k^k$. -/
theorem weightedCopySum_cycleGraph_le_inv_pow_of_isMaximizer {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {w : Sym2 (Fin n) → ℝ} (hmax : IsCycleWeightMaximizer n k w) :
    weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) ≤ 1 / (k : ℝ) ^ k := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  by_cases hpos : weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) ≤ 0
  · exact hpos.trans (by positivity)
  push Not at hpos
  let w₀ : Sym2 (Fin n) → ℝ := fun e ↦ if e.IsDiag then 0 else w e
  have hw₀_all : ∀ e, 0 ≤ w₀ e := by
    intro e
    dsimp [w₀]
    split_ifs with hd
    · exact le_rfl
    · exact hmax.1.1 e (by simpa [edgeSet_top] using hd)
  have hw₀_edge : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, w₀ e = w e := by
    intro e he
    rw [mem_edgeFinset] at he
    exact ite_eq_right (by simpa [edgeSet_top] using he)
  have hw₀_prob : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w₀ := by
    refine ⟨fun e _ ↦ hw₀_all e, ?_⟩
    rw [totalEdgeWeight_eq_sum_edgeFinset, Finset.sum_congr rfl hw₀_edge,
      ← totalEdgeWeight_eq_sum_edgeFinset]
    exact hmax.1.2
  have hw₀_copy : weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k) =
      weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) := by
    rw [weightedCopySum_def, weightedCopySum_def]
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    rw [subgraphEdgeProd_def, subgraphEdgeProd_def]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have he_top : e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      mem_edgeFinset.mpr (H'.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he))
    exact hw₀_edge e he_top
  have hw₀_max : IsCycleWeightMaximizer n k w₀ :=
    ⟨hw₀_prob, fun w' hw' ↦ by rw [hw₀_copy]; exact hmax.2 w' hw'⟩
  rw [← hw₀_copy] at hpos ⊢
  have hE_nonempty : (⊤ : SimpleGraph (Fin n)).edgeFinset.Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    rw [mem_edgeFinset]
    change (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  obtain ⟨eMax, heMax_mem, heMax_max⟩ :=
    Finset.exists_max_image (⊤ : SimpleGraph (Fin n)).edgeFinset w₀ hE_nonempty
  have hw_eMax_pos : 0 < w₀ eMax := by
    by_contra hle
    have hzero : (⊤ : SimpleGraph (Fin n)).edgeFinset.sum w₀ ≤ 0 :=
      Finset.sum_nonpos fun e he ↦ le_trans (heMax_max e he) (not_lt.mp hle)
    rw [← totalEdgeWeight_eq_sum_edgeFinset, hw₀_prob.2] at hzero
    linarith
  induction eMax using Sym2.ind with | _ v₀ v₁ =>
  have hv₁₀ : v₁ ≠ v₀ := by
    rw [mem_edgeFinset] at heMax_mem
    exact Ne.symm (by simpa using heMax_mem)
  have hμ_eq : pathWeightBetween (⊤ : SimpleGraph (Fin n)) w₀ k v₁ v₀ =
      (k : ℝ) * weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k) := by
    have := edgePathWeight_eq_k_mul_of_pos hk hw₀_max heMax_mem hw_eMax_pos
    rwa [Sym2.eq_swap, edgePathWeight_mk] at this
  obtain ⟨v, hv0, hvinj, hvu, hgreedy⟩ :=
    exists_greedy_vertex_seq_pathWeight_le (V := Fin n) hk (by simpa using hkn)
      (fun e _ ↦ hw₀_all e) hv₁₀
  have hG₁_indep : ∀ v' : Fin (k - 1) → Fin n,
      residualGraph v₁ v₀ v' 1 = deleteEdge (⊤ : SimpleGraph (Fin n)) s(v₁, v₀) :=
    fun v' ↦ residualGraph_one v₁ v₀ v'
  let d (i : ℕ) : ℝ := weightedDegree (residualGraph v₁ v₀ v i) w₀ (seqAt v v₀ (i - 1))
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ weightedDegree_nonneg (fun e _ ↦ hw₀_all e) _
  have hμ_le_one_div :
      (k : ℝ) * weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k) ≤
        1 / (k : ℝ) ^ (k - 1) := by
    by_cases hcase1 : (∑ i ∈ Finset.Ico 1 (k - 1), d i) ≤ ((k : ℝ) - 2) / (k : ℝ)
    · -- Case 1: ∑_{i=1}^{k-2} d_{G_i}(v_i) ≤ (k - 2) / k
      have hstep := hgreedy (k - 1) (by omega) le_rfl
      rw [hG₁_indep v, pathWeightBetween_deleteEdge_endpoints hk w₀, hμ_eq] at hstep
      have hprod_le : (∏ i ∈ Finset.Ico 1 (k - 1), d i) ≤ 1 / (k : ℝ) ^ (k - 2) := by
        have hcard : (Finset.Ico 1 (k - 1)).card = k - 2 := by simp; omega
        have hcard_pos : 0 < (Finset.Ico 1 (k - 1)).card := by omega
        calc
          (∏ i ∈ Finset.Ico 1 (k - 1), d i)
            ≤ ((∑ i ∈ Finset.Ico 1 (k - 1), d i) / ((Finset.Ico 1 (k - 1)).card : ℝ)) ^
                (Finset.Ico 1 (k - 1)).card :=
              uniform_am_gm_finset (Finset.Ico 1 (k - 1)) (Finset.card_pos.mp hcard_pos)
                (fun i _ ↦ hd_nonneg i)
          _ ≤ (((k : ℝ) - 2) / (k : ℝ) / ((k - 2 : ℕ) : ℝ)) ^ (k - 2) := by
              rw [hcard]
              refine pow_le_pow_left₀
                (div_nonneg (Finset.sum_nonneg fun i _ ↦ hd_nonneg i) (by positivity)) ?_ _
              exact div_le_div_of_nonneg_right hcase1 (by positivity)
          _ = 1 / (k : ℝ) ^ (k - 2) := by
              have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
              have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
                have : (3 : ℝ) ≤ k := by exact_mod_cast hk
                linarith
              rw [hk2_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self hk2_ne, one_div_pow]
      have hlast_le :
          pathWeightBetween (residualGraph v₁ v₀ v (k - 1)) w₀ (k - (k - 1) + 1)
            (seqAt v v₀ ((k - 1) - 1)) v₀ ≤ 1 / (k : ℝ) := by
        have hr2 : k - (k - 1) + 1 = 2 := by omega
        rw [hr2, seqAt_of_lt v v₀ (by omega : (k - 1) - 1 < k - 1),
          pathWeightBetween_two (huv := hvu _)]
        split_ifs with hadj
        · apply weight_le_inv_k hk hw₀_max hpos
          rw [mem_edgeFinset]
          exact (residualGraph_le_top v₁ v₀ v (k - 1)) hadj
        · positivity
      calc
        (k : ℝ) * weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k)
          ≤ (∏ i ∈ Finset.Ico 1 (k - 1), d i) *
              pathWeightBetween (residualGraph v₁ v₀ v (k - 1)) w₀ (k - (k - 1) + 1)
                (seqAt v v₀ ((k - 1) - 1)) v₀ := hstep
        _ ≤ (1 / (k : ℝ) ^ (k - 2)) * (1 / (k : ℝ)) :=
              mul_le_mul hprod_le hlast_le
                (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
                (by positivity)
        _ = 1 / (k : ℝ) ^ (k - 1) := by
              rw [one_div_mul_one_div, ← pow_succ]
              congr 2
              omega
    · -- Case 2: ∑_{i=1}^{k-2} d_{G_i}(v_i) > (k - 2) / k
      push Not at hcase1
      let P_t (t : ℕ) : Prop :=
        1 ≤ t ∧ t ≤ k - 2 ∧ ((t : ℝ) / (k : ℝ)) < ∑ i ∈ Finset.Ico 1 (t + 1), d i
      have hex_t : ∃ t, P_t t := ⟨k - 2, by omega, le_rfl, by
        have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
        have hico : k - 2 + 1 = k - 1 := by omega
        rw [hk2_cast, hico]
        exact hcase1⟩
      let t := Nat.find hex_t
      have ht_spec : P_t t := Nat.find_spec hex_t
      rcases ht_spec with ⟨ht1, htk2, ht_gt⟩
      have ht_prev_le : (∑ i ∈ Finset.Ico 1 t, d i) ≤ ((t : ℝ) - 1) / (k : ℝ) := by
        by_cases ht_eq1 : t = 1
        · rw [ht_eq1]
          simp
        · have hnot := Nat.find_min hex_t (by omega : t - 1 < t)
          simp only [P_t, not_and, not_lt] at hnot
          have hle := hnot (by omega) (by omega)
          have hico : t - 1 + 1 = t := by omega
          have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
            simp [Nat.cast_sub (by omega : 1 ≤ t)]
          rwa [hico, ht1_cast] at hle
      have hprod_t_le : (∏ i ∈ Finset.Ico 1 t, d i) ≤ 1 / (k : ℝ) ^ (t - 1) := by
        by_cases ht_eq1 : t = 1
        · rw [ht_eq1]
          simp
        · have hcard : (Finset.Ico 1 t).card = t - 1 := by simp
          have hcard_pos : 0 < (Finset.Ico 1 t).card := by omega
          calc
            (∏ i ∈ Finset.Ico 1 t, d i)
              ≤ ((∑ i ∈ Finset.Ico 1 t, d i) / ((Finset.Ico 1 t).card : ℝ)) ^
                  (Finset.Ico 1 t).card :=
                uniform_am_gm_finset (Finset.Ico 1 t) (Finset.card_pos.mp hcard_pos)
                  (fun i _ ↦ hd_nonneg i)
            _ ≤ (((t : ℝ) - 1) / (k : ℝ) / ((t - 1 : ℕ) : ℝ)) ^ (t - 1) := by
                rw [hcard]
                refine pow_le_pow_left₀
                  (div_nonneg (Finset.sum_nonneg fun i _ ↦ hd_nonneg i) (by positivity)) ?_ _
                exact div_le_div_of_nonneg_right ht_prev_le (by positivity)
            _ = 1 / (k : ℝ) ^ (t - 1) := by
                have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
                  simp [Nat.cast_sub (by omega : 1 ≤ t)]
                have ht1_ne : (t : ℝ) - 1 ≠ 0 := by
                  have : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
                  linarith
                rw [ht1_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self ht1_ne, one_div_pow]
      have hbudget := greedy_budget_le_one hk hw₀_prob hv₁₀ hv0 hvinj hvu ht1 htk2
      have hrem_lt : w₀ s(v₀, v₁) + totalEdgeWeight (residualGraph v₁ v₀ v (t + 1)) w₀ <
          ((k : ℝ) - (t : ℝ)) / (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := by positivity
        have h1 : ((t : ℝ) / (k : ℝ)) + ((k : ℝ) - (t : ℝ)) / (k : ℝ) = 1 := by
          field_simp [hk_pos.ne']
          ring
        linarith
      have hft_le :
          pathWeightBetween (residualGraph v₁ v₀ v t) w₀ (k - t + 1) (seqAt v v₀ (t - 1)) v₀ ≤
            1 / (k : ℝ) ^ (k - t) := by
        have hkt2 : 2 ≤ k - t := by omega
        have hkt_succ : k - t + 1 = (k - t) + 1 := rfl
        rw [hkt_succ, pathWeightBetween_succ (residualGraph v₁ v₀ v t) w₀ hkt2]
        have hseq_t : seqAt v v₀ (t - 1) = v ⟨t - 1, by omega⟩ :=
          seqAt_of_lt v v₀ (by omega : t - 1 < k - 1)
        have hdel_eq : deleteVerts (residualGraph v₁ v₀ v t) {v ⟨t - 1, by omega⟩} =
            residualGraph v₁ v₀ v (t + 1) :=
          (residualGraph_succ v₁ v₀ v ht1 (by omega : t ≤ k - 1)).symm
        rw [hseq_t, hdel_eq]
        let Gt := residualGraph v₁ v₀ v t
        let Gt1 := residualGraph v₁ v₀ v (t + 1)
        have hGt1_nonneg : 0 ≤ totalEdgeWeight Gt1 w₀ := by
          rw [totalEdgeWeight_def]
          exact Finset.sum_nonneg fun e _ ↦ hw₀_all e
        have hsum_le :
            (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gt.Adj (v ⟨t - 1, by omega⟩) u),
              w₀ s(v ⟨t - 1, by omega⟩, u) * pathWeightBetween Gt1 w₀ (k - t) u v₀) ≤
            w₀ s(v₀, v₁) * pathWeightFrom Gt1 w₀ (k - t) v₀ := by
          have hfrom_univ : pathWeightFrom Gt1 w₀ (k - t) v₀ =
              ∑ u ∈ Finset.univ, pathWeightBetween Gt1 w₀ (k - t) u v₀ := by
            rw [pathWeightFrom_def]
            simp_rw [pathWeightBetween_symm Gt1 w₀ (k - t) v₀]
            have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
              (fun u ↦ pathWeightBetween Gt1 w₀ (k - t) u v₀) (Finset.mem_univ v₀)
            rw [pathWeightBetween_self Gt1 w₀ (k - t) v₀, add_zero] at hadd
            convert hadd
          rw [hfrom_univ, Finset.mul_sum]
          calc
            (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gt.Adj (v ⟨t - 1, by omega⟩) u),
                w₀ s(v ⟨t - 1, by omega⟩, u) * pathWeightBetween Gt1 w₀ (k - t) u v₀)
              ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gt.Adj (v ⟨t - 1, by omega⟩) u),
                  w₀ s(v₀, v₁) * pathWeightBetween Gt1 w₀ (k - t) u v₀ := by
                refine Finset.sum_le_sum fun u hu ↦ ?_
                have hadj_u : Gt.Adj (v ⟨t - 1, by omega⟩) u := (Finset.mem_filter.mp hu).2
                refine mul_le_mul_of_nonneg_right ?_
                  (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
                refine heMax_max s(v ⟨t - 1, by omega⟩, u) ?_
                rw [mem_edgeFinset]
                exact hadj_u.ne
            _ ≤ ∑ u ∈ Finset.univ, w₀ s(v₀, v₁) * pathWeightBetween Gt1 w₀ (k - t) u v₀ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
                  mul_nonneg (hw₀_all _) (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
        have hthm3 :
            pathWeightFrom Gt1 w₀ (k - t) v₀ ≤
              (totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ)) ^ (k - t - 1) := by
          have hsub1 : ((k - t - 1 : ℕ) : ℝ) = ((k - t : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k - t)]
            norm_num
          rw [hsub1]
          exact pathWeightFrom_le_pow hkt2 Gt1 (fun e _ ↦ hw₀_all e) v₀
        have hamgm :
            w₀ s(v₀, v₁) * (totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ)) ^ (k - t - 1) ≤
              ((w₀ s(v₀, v₁) + totalEdgeWeight Gt1 w₀) / ((k - t : ℕ) : ℝ)) ^ (k - t) := by
          have hraw := weighted_am_gm_two_pow (m := k - t - 1) (by omega)
            (a := w₀ s(v₀, v₁)) (b := totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ))
            (hw₀_all s(v₀, v₁)) (div_nonneg hGt1_nonneg (by positivity))
          have hkt1_pos : ((k - t - 1 : ℕ) : ℝ) ≠ 0 := by
            have : (1 : ℝ) ≤ ((k - t - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 1 ≤ k - t - 1 by omega)
            linarith
          have hnum : w₀ s(v₀, v₁) +
              ((k - t - 1 : ℕ) : ℝ) * (totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ)) =
              w₀ s(v₀, v₁) + totalEdgeWeight Gt1 w₀ := by
            rw [mul_div_cancel₀ _ hkt1_pos]
          have hden : ((k - t - 1 : ℕ) : ℝ) + 1 = ((k - t : ℕ) : ℝ) := by
            have h1 : ((k - t - 1 : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k - t), Nat.cast_sub (by omega : t ≤ k)]
              push_cast
              ring
            have h2 : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub (by omega : t ≤ k)
            linarith
          have hpow_eq : k - t - 1 + 1 = k - t := by omega
          rw [hnum, hden, hpow_eq] at hraw
          exact hraw
        calc
          ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gt.Adj (v ⟨t - 1, by omega⟩) u),
              w₀ s(v ⟨t - 1, by omega⟩, u) * pathWeightBetween Gt1 w₀ (k - t) u v₀
            ≤ w₀ s(v₀, v₁) * pathWeightFrom Gt1 w₀ (k - t) v₀ := hsum_le
          _ ≤ w₀ s(v₀, v₁) * (totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ)) ^ (k - t - 1) :=
                mul_le_mul_of_nonneg_left hthm3 (hw₀_all s(v₀, v₁))
          _ ≤ ((w₀ s(v₀, v₁) + totalEdgeWeight Gt1 w₀) / ((k - t : ℕ) : ℝ)) ^ (k - t) := hamgm
          _ ≤ (((k : ℝ) - (t : ℝ)) / (k : ℝ) / ((k - t : ℕ) : ℝ)) ^ (k - t) := by
                refine pow_le_pow_left₀
                  (div_nonneg (add_nonneg (hw₀_all _) hGt1_nonneg) (by positivity)) ?_ _
                exact div_le_div_of_nonneg_right hrem_lt.le (by positivity)
          _ = 1 / (k : ℝ) ^ (k - t) := by
                have hkt_cast : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) :=
                  Nat.cast_sub (by omega : t ≤ k)
                have hkt_ne : (k : ℝ) - (t : ℝ) ≠ 0 := by
                  have : (2 : ℝ) ≤ (k : ℝ) - (t : ℝ) := by
                    have : (t : ℝ) + 2 ≤ k := by exact_mod_cast (show t + 2 ≤ k by omega)
                    linarith
                  linarith
                rw [hkt_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self hkt_ne, one_div_pow]
      have hstep := hgreedy t ht1 (by omega)
      rw [hG₁_indep v, pathWeightBetween_deleteEdge_endpoints hk w₀, hμ_eq] at hstep
      calc
        (k : ℝ) * weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k)
          ≤ (∏ i ∈ Finset.Ico 1 t, d i) *
              pathWeightBetween (residualGraph v₁ v₀ v t) w₀ (k - t + 1) (seqAt v v₀ (t - 1)) v₀ :=
            hstep
        _ ≤ (1 / (k : ℝ) ^ (t - 1)) * (1 / (k : ℝ) ^ (k - t)) :=
              mul_le_mul hprod_t_le hft_le
                (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
                (by positivity)
        _ = 1 / (k : ℝ) ^ (k - 1) := by
              rw [one_div_mul_one_div, ← pow_add]
              congr 2
              omega
  have hk_pos : (0 : ℝ) < k := by positivity
  calc
    weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k)
      = ((k : ℝ) * weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k)) / (k : ℝ) := by
          field_simp [hk_pos.ne']
    _ ≤ (1 / (k : ℝ) ^ (k - 1)) / (k : ℝ) := div_le_div_of_nonneg_right hμ_le_one_div hk_pos.le
    _ = 1 / (k : ℝ) ^ k := by
          rw [div_div, ← pow_succ]
          congr 2
          omega

/-- **Theorem 2 (`\ref{thm1}` in `arXiv:2205.15810v1`) — upper bound for every finite vertex set**:
for every `k ≥ 3`, every finite vertex type `V`, and every probability edge weighting `w` on
`K_V`, $\sum_{C_k \subseteq K_V} p_w(C_k) \le 1/k^k$. -/
theorem weightedCopySum_cycleGraph_le_inv_pow {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {w : Sym2 V → ℝ} (hw : IsProbabilityEdgeWeight (⊤ : SimpleGraph V) w) :
    weightedCopySum (⊤ : SimpleGraph V) w (cycleGraph k) ≤ 1 / (k : ℝ) ^ k := by
  let _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  by_cases hkn : k ≤ n
  · let eV : V ≃ Fin n := Fintype.equivFin V
    let wFin : Sym2 (Fin n) → ℝ := fun e ↦ w (Sym2.map eV.symm e)
    have hwFin_prob : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) wFin := by
      refine ⟨fun e he ↦ hw.1 _ ?_, ?_⟩
      · induction e using Sym2.ind with | _ a b =>
        simp only [edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet] at he
        change ¬(Sym2.map eV.symm s(a, b)).IsDiag
        intro hd
        exact he (by simpa using hd)
      · classical
        rw [totalEdgeWeight_eq_sum_edgeFinset]
        have hsum : (∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, wFin e) =
            ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, w e := by
          refine Finset.sum_bij (fun e _ ↦ Sym2.map eV.symm e)
            (fun e he ↦ by
              induction e using Sym2.ind with | _ a b =>
              rw [mem_edgeFinset] at he ⊢
              exact eV.symm.injective.ne he)
            (fun e₁ _ e₂ _ h ↦ by
              have := congrArg (Sym2.map eV) h
              simpa [Sym2.map_map] using this)
            (fun e he ↦ by
              refine ⟨Sym2.map eV e, ?_, by simp [Sym2.map_map]⟩
              induction e using Sym2.ind with | _ u v =>
              rw [mem_edgeFinset] at he ⊢
              exact eV.injective.ne he)
            (fun _ _ ↦ rfl)
        rw [hsum, ← totalEdgeWeight_eq_sum_edgeFinset]
        exact hw.2
    obtain ⟨wMax, hmax⟩ := exists_isCycleWeightMaximizer (n := n) (k := k) (by omega)
    have htransfer : weightedCopySum (⊤ : SimpleGraph V) w (cycleGraph k) =
        weightedCopySum (⊤ : SimpleGraph (Fin n)) wFin (cycleGraph k) := by
      classical
      rw [weightedCopySum_def, weightedCopySum_def]
      let isoK : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin n)) :=
        { toEquiv := eV
          map_rel_iff' := eV.injective.ne_iff }
      refine Finset.sum_bij
        (fun H' _ ↦ Subgraph.map isoK.toHom H')
        (fun H' hH' ↦ by
          rw [Set.Finite.mem_toFinset] at hH' ⊢
          obtain ⟨e₀⟩ := hH'
          let embIso : H'.coe ≃g (Subgraph.map isoK.toHom H').coe :=
            { toFun := fun x ↦ ⟨isoK x.1, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨isoK.symm y.1, by
                rcases y.2 with ⟨z, hz, hzy⟩
                have : isoK.symm y.1 = z := by rw [← hzy]; exact isoK.symm_apply_apply z
                rwa [this]⟩
              left_inv := fun x ↦ Subtype.ext (isoK.symm_apply_apply x.1)
              right_inv := fun y ↦ Subtype.ext (isoK.apply_symm_apply y.1)
              map_rel_iff' := by
                intro a b
                simp only [Subgraph.coe_adj, Subgraph.map_adj]
                constructor
                · rintro ⟨x, y, hxy, hxa, hyb⟩
                  have hxa' : x = a.1 := isoK.injective hxa
                  have hyb' : y = b.1 := isoK.injective hyb
                  rwa [← hxa', ← hyb']
                · intro hab
                  exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
          exact ⟨e₀.trans embIso⟩)
        (fun H₁ _ H₂ _ h ↦ by
          ext a b
          · constructor
            · intro ha
              have : isoK a ∈ (Subgraph.map isoK.toHom H₁).verts := ⟨a, ha, rfl⟩
              rw [h] at this
              rcases this with ⟨x, hx, hxa⟩
              rwa [← isoK.injective hxa]
            · intro ha
              have : isoK a ∈ (Subgraph.map isoK.toHom H₂).verts := ⟨a, ha, rfl⟩
              rw [← h] at this
              rcases this with ⟨x, hx, hxa⟩
              rwa [← isoK.injective hxa]
          · constructor
            · intro hab
              have : (Subgraph.map isoK.toHom H₁).Adj (isoK a) (isoK b) := ⟨a, b, hab, rfl, rfl⟩
              rw [h] at this
              rcases this with ⟨x, y, hxy, hxa, hyb⟩
              rwa [← isoK.injective hxa, ← isoK.injective hyb]
            · intro hab
              have : (Subgraph.map isoK.toHom H₂).Adj (isoK a) (isoK b) := ⟨a, b, hab, rfl, rfl⟩
              rw [← h] at this
              rcases this with ⟨x, y, hxy, hxa, hyb⟩
              rwa [← isoK.injective hxa, ← isoK.injective hyb])
        (fun H'' hH'' ↦ by
          rw [Set.Finite.mem_toFinset] at hH''
          obtain ⟨e₀⟩ := hH''
          refine ⟨Subgraph.map isoK.symm.toHom H'', ?_, ?_⟩
          · rw [Set.Finite.mem_toFinset]
            let embIso : H''.coe ≃g (Subgraph.map isoK.symm.toHom H'').coe :=
              { toFun := fun x ↦ ⟨isoK.symm x.1, ⟨x.1, x.2, rfl⟩⟩
                invFun := fun y ↦ ⟨isoK y.1, by
                  rcases y.2 with ⟨z, hz, hzy⟩
                  have : isoK y.1 = z := by rw [← hzy]; exact isoK.apply_symm_apply z
                  rwa [this]⟩
                left_inv := fun x ↦ Subtype.ext (isoK.apply_symm_apply x.1)
                right_inv := fun y ↦ Subtype.ext (isoK.symm_apply_apply y.1)
                map_rel_iff' := by
                  intro a b
                  simp only [Subgraph.coe_adj, Subgraph.map_adj]
                  constructor
                  · rintro ⟨x, y, hxy, hxa, hyb⟩
                    have hxa' : x = a.1 := isoK.symm.injective hxa
                    have hyb' : y = b.1 := isoK.symm.injective hyb
                    rwa [← hxa', ← hyb']
                  · intro hab
                    exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
            exact ⟨e₀.trans embIso⟩
          · ext a b
            · simp only [Subgraph.map_verts, Set.mem_image]
              constructor
              · rintro ⟨x, ⟨z, hz, rfl⟩, hxa⟩
                change isoK (isoK.symm z) = a at hxa
                rw [isoK.apply_symm_apply] at hxa
                rwa [← hxa]
              · intro ha
                exact ⟨isoK.symm a, ⟨a, ha, rfl⟩, by simp⟩
            · simp only [Subgraph.map_adj]
              constructor
              · rintro ⟨x, y, ⟨u, v, huv, rfl, rfl⟩, hxa, hyb⟩
                change isoK (isoK.symm u) = a at hxa
                change isoK (isoK.symm v) = b at hyb
                rw [isoK.apply_symm_apply] at hxa hyb
                rwa [← hxa, ← hyb]
              · intro hab
                exact ⟨isoK.symm a, isoK.symm b, ⟨a, b, hab, rfl, rfl⟩,
                  by simp, by simp⟩)
        (fun H' _ ↦ by
          rw [subgraphEdgeProd_def, subgraphEdgeProd_def]
          refine Finset.prod_bij (fun e _ ↦ Sym2.map isoK e)
            (fun e he ↦ by
              rw [Set.Finite.mem_toFinset] at he ⊢
              rw [Subgraph.edgeSet_map]
              exact ⟨e, he, rfl⟩)
            (fun e₁ _ e₂ _ h ↦ by
              have := congrArg (Sym2.map isoK.symm) h
              simpa [Sym2.map_map] using this)
            (fun e' he' ↦ by
              rw [Set.Finite.mem_toFinset] at he'
              change e' ∈ (Subgraph.map isoK.toHom H').edgeSet at he'
              rw [Subgraph.edgeSet_map] at he'
              rcases he' with ⟨e, he, rfl⟩
              exact ⟨e, (Set.Finite.mem_toFinset _).mpr he, rfl⟩)
            (fun e _ ↦ by
              dsimp [wFin, isoK]
              simp [Sym2.map_map]))
    rw [htransfer]
    exact (hmax.2 wFin hwFin_prob).trans
      (weightedCopySum_cycleGraph_le_inv_pow_of_isMaximizer hk hkn hmax)
  · have hzero : weightedCopySum (⊤ : SimpleGraph V) w (cycleGraph k) = 0 := by
      classical
      rw [weightedCopySum_def]
      refine Finset.sum_eq_zero fun H' hH' ↦ ?_
      rw [Set.Finite.mem_toFinset] at hH'
      obtain ⟨e₀⟩ := hH'
      have hcard := Fintype.card_congr e₀.toEquiv
      rw [Fintype.card_fin] at hcard
      have hle : Fintype.card H'.verts ≤ n := Fintype.card_subtype_le _
      omega
    rw [hzero]
    positivity

/-- **Theorem 2 (`\ref{thm1}` in `arXiv:2205.15810v1`) — exact supremum**:
for every `k ≥ 3`, $\beta(k) = 1/k^k$. -/
theorem cycleWeightSup_eq_inv_pow {k : ℕ} (hk : 3 ≤ k) :
    cycleWeightSup k = 1 / (k : ℝ) ^ k :=
  le_antisymm
    (cycleWeightSup_le_of_forall fun _ _ hw ↦
      weightedCopySum_cycleGraph_le_inv_pow hk hw)
    (inv_pow_le_cycleWeightSup hk)

end MainBound

end Papers.arxiv_2205_15810
