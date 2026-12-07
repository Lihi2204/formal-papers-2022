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
public import Papers.arxiv_2205_15810.PathWeights

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle-to-Path Decomposition and Quadratic Edge-Perturbation Identities

Develops the exact cycle-to-path decomposition on $K_n$ for $k \ge 3$ (`\eqref{Equation_miu}` and
the edge-incidence decomposition used in Lemma 2 `\ref{lemma_main}`) for
`arXiv:2205.15810v2` (Lv, Győri, He, Salia, Tompkins, and Zhu).

## Main declarations

* `Papers.arxiv_2205_15810.edgePathWeight`: path weight $f_G(k, u, v)$ indexed by unordered
  pairs $e = s(u, v)$.
* `Papers.arxiv_2205_15810.k_mul_weightedCopySum_eq_sum_edges`: cycle-to-path identity
  $k \sum_{C_k \subseteq K_n} p_w(C_k) = \sum_{uv \in E(K_n)} w(uv) f(k, u, v)$ for $k \ge 3$.
* `Papers.arxiv_2205_15810.sum_subgraphEdgeProd_mem_eq`: edge-incidence cycle sum
  $\sum_{e_1 \in C_k \subseteq K_n} p_w(C_k) = w(e_1) f(k, u_1, v_1)$ for $k \ge 3$.
-/

@[expose] public section

namespace Papers.arxiv_2205_15810

open SimpleGraph Finset Function

section CyclePathDecomposition

variable {V : Type*}

/-- Path weight $f_G(k, u, v)$ indexed by an unordered pair $e = s(u, v)$, well-defined by
symmetry `pathWeightBetween_symm`. -/
noncomputable def edgePathWeight [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ)
    (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ pathWeightBetween G w k u v,
    fun u v ↦ pathWeightBetween_symm G w k u v⟩ e

@[simp]
lemma edgePathWeight_mk [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ) (u v : V) :
    edgePathWeight G w k s(u, v) = pathWeightBetween G w k u v := rfl

private lemma prod_copy_cycleGraph_top_eq [Finite V] {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (φ : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (w : Sym2 V → ℝ) :
    (∏ j ∈ Finset.univ, w s(φ j, φ (j + 1))) = subgraphEdgeProd w φ.toSubgraph := by
  classical
  rw [subgraphEdgeProd_def]
  refine Finset.prod_bij (fun j _ ↦ s(φ j, φ (j + 1)))
    (fun j _ ↦ by
      rw [Set.Finite.mem_toFinset]
      change s(φ j, φ (j + 1)) ∈ (Subgraph.map φ.toHom ⊤).edgeSet
      rw [Subgraph.edgeSet_map]
      exact ⟨s(j, j + 1), TauCeti.cycleGraph_adj_add_one hk j, rfl⟩)
    (fun j₁ j₂ _ _ h ↦ by
      have hinjφ : Function.Injective φ := φ.injective
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinjφ h1
      · have hj1 := hinjφ h1
        have hj2 := hinjφ h2
        have hstep : j₁ + (1 + 1) = j₁ + 0 := by rw [← add_assoc, hj2, ← hj1, add_zero]
        have h20 : (1 + 1 : Fin k) = 0 := add_left_cancel hstep
        have h1k : (1 : Fin k).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
        have hval : ((1 + 1 : Fin k) : ℕ) = 2 := by
          rw [Fin.val_add, h1k, Nat.mod_eq_of_lt (by omega : 2 < k)]
        rw [Fin.ext_iff, hval, Fin.val_zero] at h20
        omega)
    (fun e he ↦ by
      rw [Set.Finite.mem_toFinset] at he
      change e ∈ (Subgraph.map φ.toHom ⊤).edgeSet at he
      rw [Subgraph.edgeSet_map] at he
      rcases he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b =>
      have hadj : (cycleGraph k).Adj a b := by simpa using he'
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact ⟨a, Finset.mem_univ _, rfl⟩
      · exact ⟨b, Finset.mem_univ _, by simp [Sym2.eq_swap]⟩)
    (fun _ _ ↦ rfl)

private def isoToCopyTop {k : ℕ} {H' : (⊤ : SimpleGraph V).Subgraph}
    (ψ : cycleGraph k ≃g H'.coe) : Copy (cycleGraph k) (⊤ : SimpleGraph V) where
  toHom :=
    { toFun := fun x ↦ (ψ x).1
      map_rel' := fun hadj ↦
        Subtype.val_injective.ne (ψ.injective.ne ((cycleGraph k).ne_of_adj hadj)) }
  injective' := Subtype.val_injective.comp ψ.injective

private lemma isoToCopyTop_toSubgraph {k : ℕ} {H' : (⊤ : SimpleGraph V).Subgraph}
    (ψ : cycleGraph k ≃g H'.coe) : (isoToCopyTop ψ).toSubgraph = H' := by
  ext v w
  · constructor
    · rintro ⟨x, _, rfl⟩; exact (ψ x).2
    · intro hv
      obtain ⟨x, hx⟩ := ψ.surjective ⟨v, hv⟩
      exact ⟨x, trivial, congrArg Subtype.val hx⟩
  · simp only [Copy.toSubgraph, Subgraph.map_adj]
    constructor
    · rintro ⟨x, y, hadj, rfl, rfl⟩
      exact ψ.map_rel_iff.mpr hadj
    · intro hadj
      have hv : v ∈ H'.verts := H'.edge_vert hadj
      have hw : w ∈ H'.verts := H'.edge_vert hadj.symm
      obtain ⟨x, hx⟩ := ψ.surjective ⟨v, hv⟩
      obtain ⟨y, hy⟩ := ψ.surjective ⟨w, hw⟩
      have hadj' : H'.coe.Adj ⟨v, hv⟩ ⟨w, hw⟩ := hadj
      rw [← hx, ← hy] at hadj'
      exact ⟨x, y, ψ.map_rel_iff.mp hadj', congrArg Subtype.val hx, congrArg Subtype.val hy⟩

private def subgraphCoeIsoOfEq {G : SimpleGraph V} {H₁ H₂ : G.Subgraph} (h : H₁ = H₂) :
    H₁.coe ≃g H₂.coe where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by subst h; exact Iff.rfl

private lemma card_copy_fiber_eq [Fintype V] {k : ℕ} (hk : 3 ≤ k)
    {H' : (⊤ : SimpleGraph V).Subgraph} (hH' : Nonempty (cycleGraph k ≃g H'.coe)) :
    (by classical exact (Finset.univ.filter
      (fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦ φ.toSubgraph = H')).card) =
      2 * k := by
  classical
  have : Finite (cycleGraph k ≃g cycleGraph k) :=
    Finite.of_injective (fun σ : cycleGraph k ≃g cycleGraph k ↦ (σ : Fin k → Fin k))
      DFunLike.coe_injective
  let _ : Fintype (cycleGraph k ≃g cycleGraph k) := Fintype.ofFinite _
  obtain ⟨e₀⟩ := hH'
  let fiber := Finset.univ.filter
    (fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦ φ.toSubgraph = H')
  have hcard_eq : fiber.card = Fintype.card (cycleGraph k ≃g cycleGraph k) := by
    refine Finset.card_bij
      (fun φ hφ ↦ ((Copy.isoToSubgraph φ).trans
        (subgraphCoeIsoOfEq (Finset.mem_filter.mp hφ).2)).trans e₀.symm)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun φ₁ hφ₁ φ₂ hφ₂ h ↦ by
        ext x
        have hx := congrArg (fun σ : cycleGraph k ≃g cycleGraph k ↦ (e₀ (σ x)).1) h
        dsimp at hx
        have h1 := e₀.apply_symm_apply ((subgraphCoeIsoOfEq (Finset.mem_filter.mp hφ₁).2)
          ((Copy.isoToSubgraph φ₁) x))
        have h2 := e₀.apply_symm_apply ((subgraphCoeIsoOfEq (Finset.mem_filter.mp hφ₂).2)
          ((Copy.isoToSubgraph φ₂) x))
        exact (congrArg Subtype.val h1).symm.trans (hx.trans (congrArg Subtype.val h2)))
      (fun σ _ ↦ ?_)
    let ψ : cycleGraph k ≃g H'.coe := σ.trans e₀
    refine ⟨isoToCopyTop ψ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isoToCopyTop_toSubgraph ψ⟩, ?_⟩
    ext x
    have hx := e₀.symm_apply_apply (σ x)
    exact congrArg Fin.val hx
  rw [hcard_eq, Fintype.card_eq_nat_card, SimpleGraph.card_iso_cycleGraph (by omega)]

lemma two_mul_k_mul_weightedCopySum_eq_sum_copy [Fintype V] {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (w : Sym2 V → ℝ) :
    (2 * (k : ℝ)) * weightedCopySum (⊤ : SimpleGraph V) w (cycleGraph k) =
      (by classical
        exact ∑ φ ∈ (Finset.univ : Finset (Copy (cycleGraph k) (⊤ : SimpleGraph V))),
          ∏ j ∈ Finset.univ, w s(φ j, φ (j + 1))) := by
  classical
  let 𝒞 := (Set.toFinite {G' : (⊤ : SimpleGraph V).Subgraph |
    Nonempty (cycleGraph k ≃g G'.coe)}).toFinset
  rw [weightedCopySum_def, Finset.mul_sum]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦ φ.toSubgraph)
    (t := 𝒞)
    (fun φ _ ↦ by
      rw [Set.Finite.mem_toFinset]
      exact ⟨Copy.isoToSubgraph φ⟩)]
  refine Finset.sum_congr rfl fun H' hH' ↦ ?_
  have hH'_iso : Nonempty (cycleGraph k ≃g H'.coe) := by
    rwa [Set.Finite.mem_toFinset] at hH'
  have hcard_f := card_copy_fiber_eq hk hH'_iso
  rw [Finset.sum_congr rfl (fun φ hφ ↦ by
      rw [prod_copy_cycleGraph_top_eq hk φ w, (Finset.mem_filter.mp hφ).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  convert hcard_f

private lemma copy_cycleGraph_top_prod_split {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (φ : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (w : Sym2 V → ℝ) :
    (∏ j ∈ Finset.univ, w s(φ j, φ (j + 1))) =
      w s(φ ⟨0, by omega⟩, φ ⟨k - 1, by omega⟩) *
        ∏ i ∈ (Finset.univ : Finset (Fin (k - 1))),
          w s(φ ⟨i.val, by omega⟩, φ ⟨i.val + 1, by omega⟩) := by
  have hlast : (⟨k - 1, by omega⟩ : Fin k) + 1 = ⟨0, by omega⟩ := by
    ext
    have h1k : (1 : Fin k).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
    rw [Fin.val_add, h1k]
    dsimp
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq, Nat.mod_self]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k)),
    hlast, Sym2.eq_swap]
  congr 1
  let emb : Fin (k - 1) ≃ ↑(Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)) :=
    { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩⟩
      invFun := fun t ↦ ⟨t.1.val, by
        have ht : t.1 ≠ ⟨k - 1, by omega⟩ := (Finset.mem_erase.mp t.2).1
        have : t.1.val ≠ k - 1 := fun h ↦ ht (Fin.ext h)
        omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  rw [← Finset.prod_coe_sort (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)),
    ← Equiv.prod_comp emb]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsucc : (⟨i.val, by omega⟩ : Fin k) + 1 = ⟨i.val + 1, by omega⟩ := by
    ext
    have h1k : (1 : Fin k).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
    rw [Fin.val_add, h1k, Nat.mod_eq_of_lt (by omega : i.val + 1 < k)]
  change w s(φ ⟨i.val, by omega⟩, φ ((⟨i.val, by omega⟩ : Fin k) + 1)) = _
  rw [hsucc]

private lemma mem_validPathsBetween_iff [Fintype V] {G : SimpleGraph V} {j : ℕ} {u v : V}
    {p : Fin j → V} :
    p ∈ validPathsBetween G j u v ↔
      2 ≤ j ∧ Function.Injective p ∧ (∃ hj : 0 < j, p ⟨0, hj⟩ = u) ∧
      (∃ hj : j - 1 < j, p ⟨j - 1, hj⟩ = v) ∧
      ∀ i : Fin (j - 1), G.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := by
  classical
  rw [validPathsBetween_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Ordered-pair weighted $k$-path sum $\sum_{u \ne v} w(uv) f_{K_n}(k, u, v)$. -/
noncomputable def orderedPairPathSum [Fintype V] (k : ℕ) (w : Sym2 V → ℝ) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ.erase u,
    (w s(u, v) * pathWeightBetween (⊤ : SimpleGraph V) w k u v)

lemma sum_copy_cycleGraph_eq_sum_pairs [Fintype V] {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (w : Sym2 V → ℝ) :
    (by classical
      exact (Finset.univ : Finset (Copy (cycleGraph k) (⊤ : SimpleGraph V))).sum (fun φ ↦
        ∏ j ∈ Finset.univ, w s(φ j, φ (j + 1)))) =
      orderedPairPathSum k w := by
  classical
  unfold orderedPairPathSum
  let P := Finset.univ.sigma fun u : V ↦
    (Finset.univ.erase u).sigma fun v : V ↦
      validPathsBetween (⊤ : SimpleGraph V) k u v
  have hsumP : (∑ z ∈ P, w s(z.1, z.2.1) *
      ∏ i ∈ (Finset.univ : Finset (Fin (k - 1))),
        w s(z.2.2 ⟨i.val, by omega⟩, z.2.2 ⟨i.val + 1, by omega⟩)) =
      ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ.erase u,
        w s(u, v) * pathWeightBetween (⊤ : SimpleGraph V) w k u v := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, pathWeightBetween_def]
  rw [← hsumP]
  refine Finset.sum_bij
    (fun φ _ ↦ ⟨φ ⟨0, by omega⟩, ⟨φ ⟨k - 1, by omega⟩, (φ : Fin k → V)⟩⟩)
    (fun φ _ ↦ by
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_erase, mem_validPathsBetween_iff]
      refine ⟨Finset.mem_univ _, ⟨φ.injective.ne (fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega), Finset.mem_univ _⟩,
        by omega, φ.injective, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, fun i ↦ ?_⟩
      exact φ.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
    (fun φ₁ _ φ₂ _ h ↦ by
      ext j
      have hp : (φ₁ : Fin k → V) = (φ₂ : Fin k → V) :=
        eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
      exact congrFun hp j)
    (fun ⟨u, v, p⟩ hz ↦ by
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_erase, mem_validPathsBetween_iff]
        at hz
      rcases hz with ⟨_, ⟨hvu, _⟩, _, hinj, ⟨_, hp0⟩, ⟨_, hpk⟩, _⟩
      let φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) :=
        { toHom :=
            { toFun := p
              map_rel' := fun hadj ↦ hinj.ne ((cycleGraph k).ne_of_adj hadj) }
          injective' := hinj }
      refine ⟨φ, by convert Finset.mem_univ φ, ?_⟩
      exact Sigma.ext hp0 (heq_of_eq (Sigma.ext hpk (heq_of_eq rfl))))
    (fun φ _ ↦ copy_cycleGraph_top_prod_split hk φ w)

lemma sum_pairs_eq_two_mul_sum_edges [Fintype V] (k : ℕ) (w : Sym2 V → ℝ) :
    orderedPairPathSum k w =
      (by classical exact 2 * (⊤ : SimpleGraph V).edgeFinset.sum (fun e ↦
        w e * edgePathWeight (⊤ : SimpleGraph V) w k e)) := by
  classical
  unfold orderedPairPathSum
  let Pairs := Finset.univ.sigma fun u : V ↦ Finset.univ.erase u
  have hsigma : (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ.erase u,
      w s(u, v) * pathWeightBetween (⊤ : SimpleGraph V) w k u v) =
      ∑ p ∈ Pairs, w s(p.1, p.2) * edgePathWeight (⊤ : SimpleGraph V) w k s(p.1, p.2) := by
    rw [Finset.sum_sigma]; rfl
  rw [hsigma, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Σ _ : V, V ↦ s(p.1, p.2))
    (t := (⊤ : SimpleGraph V).edgeFinset)
    (fun p hp ↦ by
      rw [mem_edgeFinset]
      exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1.symm)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
  change u ≠ v at he
  have hfiber : Pairs.filter (fun p : Σ _ : V, V ↦ s(p.1, p.2) = s(u, v)) = {⟨u, v⟩, ⟨v, u⟩} := by
    ext ⟨a, b⟩
    simp only [Pairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
      true_and, Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq, Sym2.eq_iff]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨h1, heq_of_eq h2⟩
      · exact Or.inr ⟨h1, heq_of_eq h2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨he.symm, trivial⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨he, trivial⟩, Or.inr ⟨rfl, rfl⟩⟩
  rw [hfiber, Finset.sum_pair (fun h ↦ he (congrArg Sigma.fst h)), Sym2.eq_swap]
  ring

/-- Equation `\eqref{Equation_miu}` (in unreduced form) for `3 ≤ k`:
$k \sum_{C_k \subseteq K_n} p_w(C_k) = \sum_{uv \in E(K_n)} w(uv) f(k, u, v)$. -/
theorem k_mul_weightedCopySum_eq_sum_edges [Fintype V] {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (w : Sym2 V → ℝ) :
    (k : ℝ) * weightedCopySum (⊤ : SimpleGraph V) w (cycleGraph k) =
      (by classical exact (⊤ : SimpleGraph V).edgeFinset.sum (fun e ↦
        w e * edgePathWeight (⊤ : SimpleGraph V) w k e)) := by
  have h1 := two_mul_k_mul_weightedCopySum_eq_sum_copy hk w
  rw [sum_copy_cycleGraph_eq_sum_pairs hk w, sum_pairs_eq_two_mul_sum_edges k w] at h1
  linarith

private lemma card_aut_cycleGraph_fixing_edge {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (by classical
      have : Finite (cycleGraph k ≃g cycleGraph k) :=
        Finite.of_injective (fun σ : cycleGraph k ≃g cycleGraph k ↦ (σ : Fin k → Fin k))
          DFunLike.coe_injective
      let _ : Fintype (cycleGraph k ≃g cycleGraph k) := Fintype.ofFinite _
      exact (Finset.univ.filter fun σ : cycleGraph k ≃g cycleGraph k ↦
        s(σ ⟨k - 1, by omega⟩, σ ⟨0, by omega⟩) =
          s((⟨k - 1, by omega⟩ : Fin k), ⟨0, by omega⟩)).card) = 2 := by
  classical
  have : Finite (cycleGraph k ≃g cycleGraph k) :=
    Finite.of_injective (fun σ : cycleGraph k ≃g cycleGraph k ↦ (σ : Fin k → Fin k))
      DFunLike.coe_injective
  let _ : Fintype (cycleGraph k ≃g cycleGraph k) := Fintype.ofFinite _
  let σId : cycleGraph k ≃g cycleGraph k := .refl
  let σRev : cycleGraph k ≃g cycleGraph k :=
    { toFun := fun x ↦ ⟨k - 1 - x.val, by omega⟩
      invFun := fun x ↦ ⟨k - 1 - x.val, by omega⟩
      left_inv := fun x ↦ Fin.ext (by dsimp; omega)
      right_inv := fun x ↦ Fin.ext (by dsimp; omega)
      map_rel_iff' := by
        intro a b
        simp only [cycleGraph_adj']
        have h1 : (k - (k - 1 - b.val) + (k - 1 - a.val)) = k - a.val + b.val := by
          have := a.isLt; have := b.isLt; omega
        have h2 : (k - (k - 1 - a.val) + (k - 1 - b.val)) = k - b.val + a.val := by
          have := a.isLt; have := b.isLt; omega
        change ((k - (k - 1 - b.val) + (k - 1 - a.val)) % k = 1 ∨
          (k - (k - 1 - a.val) + (k - 1 - b.val)) % k = 1) ↔ _
        rw [h1, h2]
        exact or_comm }
  have hne_id_rev : σId ≠ σRev := by
    intro h
    have h0 := congrArg (fun σ : cycleGraph k ≃g cycleGraph k ↦ (σ ⟨0, by omega⟩).val) h
    simp [σId, σRev] at h0
    omega
  have hset : (Finset.univ.filter fun σ : cycleGraph k ≃g cycleGraph k ↦
      s(σ ⟨k - 1, by omega⟩, σ ⟨0, by omega⟩) =
        s((⟨k - 1, by omega⟩ : Fin k), ⟨0, by omega⟩)) = {σId, σRev} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · intro h
      have hagree : ∀ (τ : cycleGraph k ≃g cycleGraph k),
          τ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ →
          τ ⟨k - 1, by omega⟩ = σ ⟨k - 1, by omega⟩ → σ = τ := by
        intro τ h0 hk1
        have hall : ∀ m : ℕ, ∀ hm : m < k, σ ⟨m, hm⟩ = τ ⟨m, hm⟩ := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm
            rcases m with _ | _ | m
            · exact h0.symm
            · have hadj0 : (cycleGraph k).Adj (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ := by
                convert TauCeti.cycleGraph_adj_add_one hk (⟨0, by omega⟩ : Fin k) using 2
                have h1k : (1 : Fin k).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
                rw [Fin.val_add, h1k]; dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm
              have hadjk1 : (cycleGraph k).Adj (⟨0, by omega⟩ : Fin k) ⟨k - 1, by omega⟩ := by
                convert (TauCeti.cycleGraph_adj_add_one hk (⟨k - 1, by omega⟩ : Fin k)).symm using 2
                have h1k : (1 : Fin k).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
                rw [Fin.val_add, h1k]; dsimp
                have hk_eq : k - 1 + 1 = k := by omega
                rw [hk_eq, Nat.mod_self]
              have hσ_adj := σ.map_rel_iff.mpr hadj0
              have hτ_adj := τ.map_rel_iff.mpr hadj0
              rw [← h0] at hσ_adj
              have hne1 : σ ⟨1, hm⟩ ≠ τ ⟨k - 1, by omega⟩ := by
                rw [hk1]
                exact σ.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              have hne2 : τ ⟨1, hm⟩ ≠ τ ⟨k - 1, by omega⟩ :=
                τ.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hσ_adj with h1 | h1 <;>
                rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hτ_adj with h2 | h2
              · exact h1.trans h2.symm
              · have hk1_adj := τ.map_rel_iff.mpr hadjk1
                rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hk1_adj with hk_a | hk_b
                · exact (hne1 (h1.trans hk_a.symm)).elim
                · exact (hne2 (add_right_cancel (b := (1 : Fin k)) (hk_b.symm.trans h2)).symm).elim
              · have hk1_adj := τ.map_rel_iff.mpr hadjk1
                rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hk1_adj with hk_a | hk_b
                · exact (hne2 (h2.trans hk_a.symm)).elim
                · exact (hne1 (add_right_cancel (b := (1 : Fin k)) (hk_b.symm.trans h1)).symm).elim
              · exact add_right_cancel (b := (1 : Fin k)) (h1.symm.trans h2)
            · have hm_eq := ih m (by omega) (by omega)
              have hm1_eq := ih (m + 1) (by omega) (by omega)
              have hadj_prev : (cycleGraph k).Adj (⟨m + 1, by omega⟩ : Fin k) ⟨m, by omega⟩ := by
                convert (TauCeti.cycleGraph_adj_add_one hk (⟨m, by omega⟩ : Fin k)).symm using 2
                have h1k : (1 : Fin k).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
                rw [Fin.val_add, h1k]; dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm
              have hadj_next :
                  (cycleGraph k).Adj (⟨m + 1, by omega⟩ : Fin k) ⟨m + 2, hm⟩ := by
                convert TauCeti.cycleGraph_adj_add_one hk (⟨m + 1, by omega⟩ : Fin k) using 2
                have h1k : (1 : Fin k).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
                rw [Fin.val_add, h1k]; dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm
              have hσ_n := σ.map_rel_iff.mpr hadj_next
              have hτ_n := τ.map_rel_iff.mpr hadj_next
              have hτ_p := τ.map_rel_iff.mpr hadj_prev
              rw [hm1_eq] at hσ_n
              have hne1 : σ ⟨m + 2, hm⟩ ≠ τ ⟨m, by omega⟩ := by
                rw [← hm_eq]
                exact σ.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              have hne2 : τ ⟨m + 2, hm⟩ ≠ τ ⟨m, by omega⟩ :=
                τ.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hσ_n with h1 | h1 <;>
                rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hτ_n with h2 | h2
              · exact h1.trans h2.symm
              · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hτ_p with hp_a | hp_b
                · exact (hne1 (h1.trans hp_a.symm)).elim
                · exact (hne2 (add_right_cancel (b := (1 : Fin k)) (hp_b.symm.trans h2)).symm).elim
              · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hτ_p with hp_a | hp_b
                · exact (hne2 (h2.trans hp_a.symm)).elim
                · exact (hne1 (add_right_cancel (b := (1 : Fin k)) (hp_b.symm.trans h1)).symm).elim
              · exact add_right_cancel (b := (1 : Fin k)) (h1.symm.trans h2)
        ext ⟨m, hm⟩
        exact congrArg Fin.val (hall m hm)
      rcases h with ⟨hk1, h0⟩ | ⟨hk1, h0⟩
      · exact Or.inl (hagree σId h0.symm hk1.symm)
      · exact Or.inr (hagree σRev
          (by dsimp [σRev]; convert h0.symm using 2; ext; dsimp)
          (by dsimp [σRev]; convert hk1.symm using 2; omega))
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨by dsimp [σRev]; ext; dsimp; omega, by dsimp [σRev]⟩
  dsimp only
  rw [hset, Finset.card_pair hne_id_rev]

lemma sum_subgraphEdgeProd_mem_eq [Fintype V] {k : ℕ} [NeZero k] (hk : 3 ≤ k) (w : Sym2 V → ℝ)
    {e₁ : Sym2 V} (he₁ : ¬e₁.IsDiag) :
    (by classical exact ((Set.toFinite {G' : (⊤ : SimpleGraph V).Subgraph |
        Nonempty (cycleGraph k ≃g G'.coe)}).toFinset.filter
        (fun H' ↦ e₁ ∈ (Set.toFinite H'.edgeSet).toFinset)).sum (subgraphEdgeProd w)) =
      w e₁ * edgePathWeight (⊤ : SimpleGraph V) w k e₁ := by
  classical
  have : Finite (cycleGraph k ≃g cycleGraph k) :=
    Finite.of_injective (fun σ : cycleGraph k ≃g cycleGraph k ↦ (σ : Fin k → Fin k))
      DFunLike.coe_injective
  let _ : Fintype (cycleGraph k ≃g cycleGraph k) := Fintype.ofFinite _
  let 𝒞 := (Set.toFinite {G' : (⊤ : SimpleGraph V).Subgraph |
    Nonempty (cycleGraph k ≃g G'.coe)}).toFinset
  let S₁ := Finset.univ.filter fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦
    s(φ ⟨0, by omega⟩, φ ⟨k - 1, by omega⟩) = e₁
  have hpath_side : (∑ φ ∈ S₁, ∏ j ∈ Finset.univ, w s(φ j, φ (j + 1))) =
      2 * (w e₁ * edgePathWeight (⊤ : SimpleGraph V) w k e₁) := by
    induction e₁ using Sym2.ind with | _ u v =>
    change u ≠ v at he₁
    let S_uv := Finset.univ.filter fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦
      φ ⟨0, by omega⟩ = u ∧ φ ⟨k - 1, by omega⟩ = v
    let S_vu := Finset.univ.filter fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦
      φ ⟨0, by omega⟩ = v ∧ φ ⟨k - 1, by omega⟩ = u
    have hdisj : Disjoint S_uv S_vu := by
      rw [Finset.disjoint_left]
      intro φ h1 h2
      exact he₁ ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hunion : S₁ = S_uv ∪ S_vu := by
      ext φ
      simp only [S₁, S_uv, S_vu, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Sym2.eq_iff]
    have hbij_pair : ∀ a b : V, a ≠ b →
        (∑ φ ∈ Finset.univ.filter (fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦
          φ ⟨0, by omega⟩ = a ∧ φ ⟨k - 1, by omega⟩ = b),
          ∏ j ∈ Finset.univ, w s(φ j, φ (j + 1))) =
        w s(a, b) * pathWeightBetween (⊤ : SimpleGraph V) w k a b := by
      intro a b hab
      rw [pathWeightBetween_def, Finset.mul_sum]
      refine Finset.sum_bij (fun φ _ ↦ (φ : Fin k → V))
        (fun φ hφ ↦ by
          rcases (Finset.mem_filter.mp hφ).2 with ⟨h0, hk1⟩
          rw [mem_validPathsBetween_iff]
          refine ⟨by omega, φ.injective, ⟨by omega, h0⟩, ⟨by omega, hk1⟩,
            fun i ↦ φ.injective.ne (fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega)⟩)
        (fun φ₁ _ φ₂ _ h ↦ by ext j; exact congrFun h j)
        (fun p hp ↦ by
          rw [mem_validPathsBetween_iff] at hp
          rcases hp with ⟨_, hinj, ⟨_, hp0⟩, ⟨_, hpk⟩, _⟩
          let φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) :=
            { toHom :=
                { toFun := p
                  map_rel' := fun hadj ↦ hinj.ne ((cycleGraph k).ne_of_adj hadj) }
              injective' := hinj }
          refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0, hpk⟩, rfl⟩)
        (fun φ hφ ↦ by
          rcases (Finset.mem_filter.mp hφ).2 with ⟨h0, hk1⟩
          rw [copy_cycleGraph_top_prod_split hk φ w, h0, hk1])
    rw [hunion, Finset.sum_union hdisj, hbij_pair u v he₁, hbij_pair v u he₁.symm,
      edgePathWeight_mk, pathWeightBetween_symm (⊤ : SimpleGraph V) w k v u, Sym2.eq_swap]
    ring
  let T₁ := 𝒞.filter (fun H' ↦ e₁ ∈ (Set.toFinite H'.edgeSet).toFinset)
  have hsubgraph_side : (∑ φ ∈ S₁, ∏ j ∈ Finset.univ, w s(φ j, φ (j + 1))) =
      2 * ∑ H' ∈ T₁, subgraphEdgeProd w H' := by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
      (g := fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦ φ.toSubgraph)
      (t := T₁)
      (fun φ hφ ↦ by
        dsimp only [T₁]
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        refine ⟨⟨Copy.isoToSubgraph φ⟩, ?_⟩
        have hlast : (cycleGraph k).Adj (⟨k - 1, by omega⟩ : Fin k) ⟨0, by omega⟩ := by
          convert TauCeti.cycleGraph_adj_add_one hk (⟨k - 1, by omega⟩ : Fin k) using 2
          have h1k : (1 : Fin k).val = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
          rw [Fin.val_add, h1k]
          dsimp
          have hk_eq : k - 1 + 1 = k := by omega
          rw [hk_eq, Nat.mod_self]
        have he_mem : s(φ ⟨0, by omega⟩, φ ⟨k - 1, by omega⟩) ∈ φ.toSubgraph.edgeSet := by
          rw [Sym2.eq_swap]
          change s(φ ⟨k - 1, by omega⟩, φ ⟨0, by omega⟩) ∈ (Subgraph.map φ.toHom ⊤).edgeSet
          rw [Subgraph.edgeSet_map]
          exact ⟨s(⟨k - 1, by omega⟩, ⟨0, by omega⟩), hlast, rfl⟩
        rwa [← (Finset.mem_filter.mp hφ).2])]
    refine Finset.sum_congr rfl fun H' hH' ↦ ?_
    have hH'_mem : H' ∈ 𝒞 := (Finset.mem_filter.mp hH').1
    have he₁_H' : e₁ ∈ H'.edgeSet := by
      have := (Finset.mem_filter.mp hH').2
      rwa [Set.Finite.mem_toFinset] at this
    rw [Set.Finite.mem_toFinset] at hH'_mem
    obtain ⟨e₀⟩ := hH'_mem
    have hex_base : ∃ φ₀ : Copy (cycleGraph k) (⊤ : SimpleGraph V),
        φ₀.toSubgraph = H' ∧ s(φ₀ ⟨0, by omega⟩, φ₀ ⟨k - 1, by omega⟩) = e₁ := by
      rw [← H'.image_coe_edgeSet_coe] at he₁_H'
      rcases he₁_H' with ⟨e_coe, he_coe, rfl⟩
      have he_cyc : (e₀.symm.mapEdgeSet ⟨e_coe, he_coe⟩).1 ∈ (cycleGraph k).edgeSet :=
        (e₀.symm.mapEdgeSet ⟨e_coe, he_coe⟩).2
      have hec_map : Sym2.map e₀ (e₀.symm.mapEdgeSet ⟨e_coe, he_coe⟩).1 = e_coe := by
        change Sym2.map e₀ (Sym2.map e₀.symm e_coe) = e_coe
        rw [Sym2.map_map]
        simp
      generalize (e₀.symm.mapEdgeSet ⟨e_coe, he_coe⟩).1 = ec at he_cyc hec_map
      induction ec using Sym2.ind with | _ a b =>
      have hadj_ab : (cycleGraph k).Adj a b := by simpa using he_cyc
      have hmap_ab : Sym2.map Subtype.val (Sym2.map e₀ s(a, b)) =
          Sym2.map Subtype.val e_coe := congrArg (Sym2.map Subtype.val) hec_map
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ab with rfl | rfl
      · let rot : cycleGraph k ≃g cycleGraph k :=
          { toFun := fun j ↦ j + (a + 1)
            invFun := fun j ↦ j - (a + 1)
            left_inv := fun j ↦ add_sub_cancel_right j (a + 1)
            right_inv := fun j ↦ sub_add_cancel j (a + 1)
            map_rel_iff' := by
              intro x y
              simp only [cycleGraph_adj']
              have hsub1 : (x + (a + 1)) - (y + (a + 1)) = x - y := by abel
              have hsub2 : (y + (a + 1)) - (x + (a + 1)) = y - x := by abel
              dsimp
              rw [hsub1, hsub2] }
        let ψ := rot.trans e₀
        refine ⟨isoToCopyTop ψ, isoToCopyTop_toSubgraph ψ, ?_⟩
        have hk1 : (⟨k - 1, by omega⟩ : Fin k) + (a + 1) = a := by
          have hlast : (⟨k - 1, by omega⟩ : Fin k) + 1 = 0 := by
            ext
            have h1k : (1 : Fin k).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
            rw [Fin.val_add, h1k]; dsimp
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq, Nat.mod_self]
          calc (⟨k - 1, by omega⟩ : Fin k) + (a + 1)
            _ = ((⟨k - 1, by omega⟩ : Fin k) + 1) + a := by abel
            _ = 0 + a := by rw [hlast]
            _ = a := zero_add a
        have h0 : (⟨0, by omega⟩ : Fin k) + (a + 1) = a + 1 := zero_add (a + 1)
        change s((e₀ ((⟨0, by omega⟩ : Fin k) + (a + 1))).1,
          (e₀ ((⟨k - 1, by omega⟩ : Fin k) + (a + 1))).1) = _
        rw [h0, hk1, Sym2.eq_swap]
        exact hmap_ab
      · let rot : cycleGraph k ≃g cycleGraph k :=
          { toFun := fun j ↦ j + (b + 1)
            invFun := fun j ↦ j - (b + 1)
            left_inv := fun j ↦ add_sub_cancel_right j (b + 1)
            right_inv := fun j ↦ sub_add_cancel j (b + 1)
            map_rel_iff' := by
              intro x y
              simp only [cycleGraph_adj']
              have hsub1 : (x + (b + 1)) - (y + (b + 1)) = x - y := by abel
              have hsub2 : (y + (b + 1)) - (x + (b + 1)) = y - x := by abel
              dsimp
              rw [hsub1, hsub2] }
        let ψ := rot.trans e₀
        refine ⟨isoToCopyTop ψ, isoToCopyTop_toSubgraph ψ, ?_⟩
        have hk1 : (⟨k - 1, by omega⟩ : Fin k) + (b + 1) = b := by
          have hlast : (⟨k - 1, by omega⟩ : Fin k) + 1 = 0 := by
            ext
            have h1k : (1 : Fin k).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
            rw [Fin.val_add, h1k]; dsimp
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq, Nat.mod_self]
          calc (⟨k - 1, by omega⟩ : Fin k) + (b + 1)
            _ = ((⟨k - 1, by omega⟩ : Fin k) + 1) + b := by abel
            _ = 0 + b := by rw [hlast]
            _ = b := zero_add b
        have h0 : (⟨0, by omega⟩ : Fin k) + (b + 1) = b + 1 := zero_add (b + 1)
        change s((e₀ ((⟨0, by omega⟩ : Fin k) + (b + 1))).1,
          (e₀ ((⟨k - 1, by omega⟩ : Fin k) + (b + 1))).1) = _
        rw [h0, hk1]
        exact hmap_ab
    obtain ⟨φ₀, hφ₀_sub, hφ₀_edge⟩ := hex_base
    let fib := S₁.filter fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph V) ↦ φ.toSubgraph = H'
    have hterm : (∑ φ ∈ fib, ∏ j ∈ Finset.univ, w s(φ j, φ (j + 1))) =
        ∑ _φ ∈ fib, subgraphEdgeProd w H' := by
      refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      rw [prod_copy_cycleGraph_top_eq hk φ w, (Finset.mem_filter.mp hφ).2]
    let autFix := Finset.univ.filter fun σ : cycleGraph k ≃g cycleGraph k ↦
      s(σ ⟨k - 1, by omega⟩, σ ⟨0, by omega⟩) =
        s((⟨k - 1, by omega⟩ : Fin k), ⟨0, by omega⟩)
    have hfib_card : fib.card = autFix.card := by
      refine Finset.card_bij
        (fun φ hφ ↦ ((Copy.isoToSubgraph φ).trans
          (subgraphCoeIsoOfEq ((Finset.mem_filter.mp hφ).2.trans hφ₀_sub.symm))).trans
          (Copy.isoToSubgraph φ₀).symm)
        (fun φ hφ ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hφ_S₁ : s(φ ⟨0, by omega⟩, φ ⟨k - 1, by omega⟩) = e₁ :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2
          set σ := ((Copy.isoToSubgraph φ).trans
            (subgraphCoeIsoOfEq ((Finset.mem_filter.mp hφ).2.trans hφ₀_sub.symm))).trans
            (Copy.isoToSubgraph φ₀).symm
          have hσ_app : ∀ x : Fin k, φ₀ (σ x) = φ x := fun x ↦ by
            have := (Copy.isoToSubgraph φ₀).apply_symm_apply
              ((subgraphCoeIsoOfEq ((Finset.mem_filter.mp hφ).2.trans hφ₀_sub.symm))
                ((Copy.isoToSubgraph φ) x))
            exact congrArg Subtype.val this
          have hsym : s(φ₀ (σ ⟨k - 1, by omega⟩), φ₀ (σ ⟨0, by omega⟩)) =
              s(φ₀ ⟨k - 1, by omega⟩, φ₀ ⟨0, by omega⟩) := by
            rw [hσ_app, hσ_app, Sym2.eq_swap, hφ_S₁, Sym2.eq_swap, hφ₀_edge]
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [φ₀.injective h1, φ₀.injective h2]
          · rw [φ₀.injective h1, φ₀.injective h2, Sym2.eq_swap])
        (fun φ₁ hφ₁ φ₂ hφ₂ h ↦ by
          ext x
          have hx := congrArg (fun σ : cycleGraph k ≃g cycleGraph k ↦ φ₀ (σ x)) h
          dsimp at hx
          have h1 := (Copy.isoToSubgraph φ₀).apply_symm_apply
            ((subgraphCoeIsoOfEq ((Finset.mem_filter.mp hφ₁).2.trans hφ₀_sub.symm))
              ((Copy.isoToSubgraph φ₁) x))
          have h2 := (Copy.isoToSubgraph φ₀).apply_symm_apply
            ((subgraphCoeIsoOfEq ((Finset.mem_filter.mp hφ₂).2.trans hφ₀_sub.symm))
              ((Copy.isoToSubgraph φ₂) x))
          exact (congrArg Subtype.val h1).symm.trans (hx.trans (congrArg Subtype.val h2)))
        (fun σ hσ ↦ by
          refine ⟨φ₀.comp σ.toCopy, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · have hfix := (Finset.mem_filter.mp hσ).2
            rcases Sym2.eq_iff.mp hfix with ⟨hk1, h0⟩ | ⟨hk1, h0⟩
            · have h0' : σ 0 = ⟨0, by omega⟩ := h0
              dsimp [Copy.comp]; rw [h0', hk1, hφ₀_edge]
            · have h0' : σ 0 = ⟨k - 1, by omega⟩ := h0
              dsimp [Copy.comp]; rw [h0', hk1, Sym2.eq_swap, hφ₀_edge]
          · ext a b
            · constructor
              · rintro ⟨x, _, rfl⟩; rw [← hφ₀_sub]; exact ⟨σ x, trivial, rfl⟩
              · intro ha; rw [← hφ₀_sub] at ha
                rcases ha with ⟨y, _, rfl⟩
                exact ⟨σ.symm y, trivial, by simp⟩
            · simp only [Copy.comp, Copy.toSubgraph, Subgraph.map_adj, ← hφ₀_sub]
              constructor
              · rintro ⟨x, y, hadj, rfl, rfl⟩
                exact ⟨σ x, σ y, σ.map_rel_iff.mpr hadj, rfl, rfl⟩
              · rintro ⟨x, y, hadj, rfl, rfl⟩
                exact ⟨σ.symm x, σ.symm y, σ.symm.map_rel_iff.mpr hadj, by simp, by simp⟩
          · ext x
            have hx := (Copy.isoToSubgraph φ₀).symm_apply_apply (σ x)
            exact congrArg Fin.val hx)
    have hautFix_card : autFix.card = 2 := by
      convert card_aut_cycleGraph_fixing_edge hk
    rw [hterm, Finset.sum_const, hfib_card, hautFix_card, nsmul_eq_mul]
    ring
  linarith

end CyclePathDecomposition

end Papers.arxiv_2205_15810
