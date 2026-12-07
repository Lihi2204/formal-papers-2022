module

/- Source paper attribution (adapted work):
   Adapted from: Ralph Keusch, "Vertex-Coloring Graphs with 4-Edge-Weightings",
   arXiv:2202.02788, https://arxiv.org/abs/2202.02788 (Combinatorica, 2023,
   https://doi.org/10.1007/s00493-023-00027-6). Copyright (c) 2022-2023 Ralph Keusch,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Papers.arxiv_2202_02788.FlowLemma
import Papers.arxiv_2202_02788.ProvisionalWeighting
import Papers.arxiv_2202_02788.SingleVertexLemma

/-!
# Vertex-Coloring Graphs with 4-Edge-Weightings: Main Theorem

This module proves the main theorem of Ralph Keusch's "Vertex-Coloring Graphs with
4-Edge-Weightings" (arXiv:2202.02788; *Combinatorica* 2023): every finite simple graph without a
connected component isomorphic to $K_2$ admits a vertex-coloring $4$-edge-weighting
`ω : G.EdgeLabeling ℕ` taking values in `{1, 2, 3, 4}` such that adjacent vertices have distinct
weighted degrees.

The proof combines:
1. Reduction to connected finite graphs on at least `3` vertices
   (`SimpleGraph.hasVertexColoringWeighting_of_forall_connected_ge_three`) and selection of a
   non-cut vertex `v₀` (`SimpleGraph.Connected.exists_connected_induce_compl_singleton`) whose
   deletion leaves `H = G[V \ {v₀}]` connected;
2. A maximum cut `(S, T)` of `H` and the provisional `{1, 2, 3}`-weighting `μ` achieving even
   weighted degrees on `S` and odd weighted degrees on `T`
   (`Papers.arxiv_2202_02788.FourEdgeWeighting.exists_provisional_weighting`);
3. Greedy parity-preserving target color assignment `g` on `N(v₀)` followed (when `deg(v₀) > 1`)
   by the single-vertex adjustment lemma
   (`Papers.arxiv_2202_02788.FourEdgeWeighting.exists_singleVertex_adjustment`) on
   `G[N(v₀) ∪ {v₀}]`, and greedy extension of designated colors `f` to the remaining vertices
   `V \ (N(v₀) ∪ {v₀})`;
4. Construction of a same-side orientation `σ` of `k_i` backward same-side edges per vertex `v_i`
   in `H`, extraction of the symmetric `{-1, 0, 1}` cut-edge modification `δ` via the auxiliary
   network flow lemma (`Papers.arxiv_2202_02788.FourEdgeWeighting.exists_cutModification`), and
   unit increment on the undirected edges of `σ` to realize `ω.weightedDegree v = f v` for all
   `v ∈ V` with all edge weights in `{1, 2, 3, 4}`.

## Main declarations

- `Papers.arxiv_2202_02788.exists_fourEdgeWeighting`: explicit edge-labeling form of the main
  theorem (`∃ ω : G.EdgeLabeling ℕ, (∀ e, 1 ≤ ω e ∧ ω e ≤ 4) ∧ ∀ u v, G.Adj u v →
  ω.weightedDegree u ≠ ω.weightedDegree v`).
- `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four`: canonical
  `SimpleGraph.HasVertexColoringWeighting 4` formulation for finite graphs without isolated edges.
- `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four_iff_hasNoIsolatedEdge`: sharp necessary
  and sufficient characterization `G.HasVertexColoringWeighting 4 ↔ G.HasNoIsolatedEdge`.
- `Papers.arxiv_2202_02788.cycleGraph_five_fourEdgeWeighting_witness`,
  `Papers.arxiv_2202_02788.cycleGraph_five_sum_bot_witness`, and
  `Papers.arxiv_2202_02788.top_fin_two_sum_cycleGraph_five_not_fourEdgeWeighting`: concrete
  intended-domain witnesses and sharpness counterexample on `cycleGraph 5`, `cycleGraph 5 ⊕g ⊥`,
  and `K₂ ⊕g C₅`.

## Source correspondence

Corresponds to Keusch's paper (`arXiv:2202.02788v3`):
- Theorem 1 (Section 1; proof in Section 2): `Papers.arxiv_2202_02788.exists_fourEdgeWeighting`,
  `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four`, and
  `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four_iff_hasNoIsolatedEdge`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2202_02788

namespace FourEdgeWeighting

/-! ### 1. Greedy Even Shifts and Sequential Color Assignment -/

section GreedyShifts

private lemma exists_even_shift_notMem (base : ℕ) (forbidden : Finset ℕ) :
    ∃ k : ℕ, base + 2 * k ∉ forbidden := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective (fun k : ℕ ↦ base + 2 * k) := fun a b hab ↦ by
    dsimp only at hab; omega
  have hsub : (Finset.range (forbidden.card + 1)).image (fun k ↦ base + 2 * k) ⊆ forbidden := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact hall k
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
  omega

/-- Minimal `k : ℕ` such that `base + 2 * k ∉ forbidden`. -/
private noncomputable def minEvenShift (base : ℕ) (forbidden : Finset ℕ) : ℕ :=
  @Nat.find (fun k : ℕ ↦ base + 2 * k ∉ forbidden) (Classical.decPred _)
    (exists_even_shift_notMem base forbidden)

private lemma minEvenShift_notMem (base : ℕ) (forbidden : Finset ℕ) :
    base + 2 * minEvenShift base forbidden ∉ forbidden :=
  @Nat.find_spec (fun k : ℕ ↦ base + 2 * k ∉ forbidden) (Classical.decPred _)
    (exists_even_shift_notMem base forbidden)

private lemma minEvenShift_min {base : ℕ} {forbidden : Finset ℕ} {j : ℕ}
    (hj : j < minEvenShift base forbidden) :
    base + 2 * j ∈ forbidden := by
  by_contra hnot
  exact @Nat.find_min (fun k : ℕ ↦ base + 2 * k ∉ forbidden) (Classical.decPred _)
    (exists_even_shift_notMem base forbidden) j hj hnot

/-- If `k = minEvenShift base (prev.image val)`, then `prev` contains at least `k` elements whose
`val` has the same parity as `base`. -/
private lemma minEvenShift_le_card_sameParity {α : Type*} (base : ℕ)
    (prev : Finset α) (val : α → ℕ) :
    let _ : DecidableEq α := Classical.decEq α
    minEvenShift base (prev.image val) ≤
      (prev.filter (fun u ↦ val u % 2 = base % 2)).card := by
  classical
  intro _
  let k := minEvenShift base (prev.image val)
  have hhit : ∀ j ∈ Finset.range k,
      ∃ u ∈ prev.filter (fun u ↦ val u % 2 = base % 2), val u = base + 2 * j := by
    intro j hj
    have hmem : base + 2 * j ∈ prev.image val := minEvenShift_min (Finset.mem_range.mp hj)
    obtain ⟨u, hu, hval⟩ := Finset.mem_image.mp hmem
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, by omega⟩, hval⟩
  have hsub :
      (Finset.range k).image (fun j ↦ base + 2 * j) ⊆
        (prev.filter (fun u ↦ val u % 2 = base % 2)).image val := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u, hu, hval⟩ := hhit j hj
    exact Finset.mem_image.mpr ⟨u, hu, hval⟩
  have hinj : Function.Injective (fun j : ℕ ↦ base + 2 * j) := fun a b hab ↦ by
    dsimp only at hab; omega
  calc
    k = ((Finset.range k).image (fun j ↦ base + 2 * j)).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ ((prev.filter (fun u ↦ val u % 2 = base % 2)).image val).card :=
      Finset.card_le_card hsub
    _ ≤ (prev.filter (fun u ↦ val u % 2 = base % 2)).card :=
      Finset.card_image_le

/-- Sequential greedy even-shift assignment along `Fin n`: keeps `(fInit, kInit)` on `i < m` and
extends to `m ≤ i < n` by minimal even shifts `base i + 2 * k_i`. -/
private noncomputable def greedySeqPair {n : ℕ} (m : ℕ) (base : Fin n → ℕ)
    (adj : Fin n → Fin n → Prop) [∀ i j, Decidable (adj i j)]
    (fInit kInit : Fin n → ℕ) : Fin n → ℕ × ℕ
  | ⟨i, hi⟩ =>
    if i < m then
      (fInit ⟨i, hi⟩, kInit ⟨i, hi⟩)
    else
      let prevForbidden : Finset ℕ :=
        (Finset.univ.filter (fun j : Fin i ↦ adj ⟨i, hi⟩ ⟨j.1, j.2.trans hi⟩)).image
          (fun j ↦ (greedySeqPair m base adj fInit kInit ⟨j.1, j.2.trans hi⟩).1)
      let ki := minEvenShift (base ⟨i, hi⟩) prevForbidden
      (base ⟨i, hi⟩ + 2 * ki, ki)
termination_by idx => idx.1

private lemma greedySeqPair_of_lt {n m : ℕ} (base : Fin n → ℕ)
    (adj : Fin n → Fin n → Prop) [∀ i j, Decidable (adj i j)]
    (fInit kInit : Fin n → ℕ) (i : Fin n) (hi : i.1 < m) :
    greedySeqPair m base adj fInit kInit i = (fInit i, kInit i) := by
  rcases i with ⟨i, hlt⟩
  rw [greedySeqPair]
  simp [hi]

private lemma greedySeqPair_of_ge {n m : ℕ} (base : Fin n → ℕ)
    (adj : Fin n → Fin n → Prop) [∀ i j, Decidable (adj i j)]
    (fInit kInit : Fin n → ℕ) (i : Fin n) (hi : m ≤ i.1) :
    greedySeqPair m base adj fInit kInit i =
      (base i + 2 * minEvenShift (base i)
          ((Finset.univ.filter (fun j : Fin i.1 ↦ adj i ⟨j.1, j.2.trans i.2⟩)).image
            (fun j ↦ (greedySeqPair m base adj fInit kInit ⟨j.1, j.2.trans i.2⟩).1)),
        minEvenShift (base i)
          ((Finset.univ.filter (fun j : Fin i.1 ↦ adj i ⟨j.1, j.2.trans i.2⟩)).image
            (fun j ↦ (greedySeqPair m base adj fInit kInit ⟨j.1, j.2.trans i.2⟩).1))) := by
  rcases i with ⟨i, hlt⟩
  have hnot : ¬(i < m) := not_lt.mpr hi
  conv_lhs => rw [greedySeqPair]
  simp [hnot]

/-- Properties of `greedySeqPair` on any symmetric irreflexive adjacency relation `adj` whose base
parities match a `0`/`1` side indicator `sideT : Fin n → Bool`. -/
private lemma greedySeqPair_spec {n m : ℕ} (base : Fin n → ℕ)
    (adj : Fin n → Fin n → Prop) [∀ i j, Decidable (adj i j)]
    (hadj_symm : ∀ i j, adj i j → adj j i)
    (hadj_irrefl : ∀ i, ¬ adj i i)
    (sideT : Fin n → Bool)
    (hbase_par : ∀ i, base i % 2 = if sideT i then 1 else 0)
    (fInit kInit : Fin n → ℕ)
    (hfInit_eq : ∀ i : Fin n, i.1 < m → fInit i = base i + 2 * kInit i)
    (hfInit_proper : ∀ i j : Fin n, i.1 < m → j.1 < m → adj i j → fInit i ≠ fInit j)
    (hkInit_le : ∀ i : Fin n, i.1 < m →
      kInit i ≤ (Finset.univ.filter (fun j : Fin n ↦
        j.1 < i.1 ∧ adj i j ∧ sideT i = sideT j)).card) :
    let fk := greedySeqPair m base adj fInit kInit
    (∀ i : Fin n, i.1 < m → (fk i).1 = fInit i ∧ (fk i).2 = kInit i) ∧
    (∀ i : Fin n, (fk i).1 = base i + 2 * (fk i).2) ∧
    (∀ i j : Fin n, adj i j → (fk i).1 ≠ (fk j).1) ∧
    (∀ i : Fin n, (fk i).2 ≤ (Finset.univ.filter (fun j : Fin n ↦
      j.1 < i.1 ∧ adj i j ∧ sideT i = sideT j)).card) := by
  intro fk
  have hlt_eq : ∀ i : Fin n, i.1 < m → (fk i).1 = fInit i ∧ (fk i).2 = kInit i := by
    intro i hi
    have h := greedySeqPair_of_lt base adj fInit kInit i hi
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hge_eq : ∀ i : Fin n, m ≤ i.1 →
      let prevForbidden : Finset ℕ :=
        (Finset.univ.filter (fun j : Fin i.1 ↦ adj i ⟨j.1, j.2.trans i.2⟩)).image
          (fun j ↦ (fk ⟨j.1, j.2.trans i.2⟩).1)
      let ki := minEvenShift (base i) prevForbidden
      (fk i).1 = base i + 2 * ki ∧ (fk i).2 = ki := by
    intro i hi
    have h := greedySeqPair_of_ge base adj fInit kInit i hi
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hfeq : ∀ i : Fin n, (fk i).1 = base i + 2 * (fk i).2 := by
    intro i
    by_cases hi : i.1 < m
    · obtain ⟨hf, hk⟩ := hlt_eq i hi
      rw [hf, hk]
      exact hfInit_eq i hi
    · obtain ⟨hf, hk⟩ := hge_eq i (not_lt.mp hi)
      rw [hf, hk]
  have hfpar : ∀ i : Fin n, (fk i).1 % 2 = if sideT i then 1 else 0 := by
    intro i
    have h1 := hfeq i
    have h2 := hbase_par i
    omega
  have hnot_prev : ∀ i j : Fin n, m ≤ j.1 → i.1 < j.1 → adj i j → (fk i).1 ≠ (fk j).1 := by
    intro i j hj_ge hlt hadj heq
    obtain ⟨hfj, _⟩ := hge_eq j hj_ge
    let j_prev : Fin j.1 := ⟨i.1, hlt⟩
    have hmem : (fk i).1 ∈
        (Finset.univ.filter (fun q : Fin j.1 ↦ adj j ⟨q.1, q.2.trans j.2⟩)).image
          (fun q ↦ (fk ⟨q.1, q.2.trans j.2⟩).1) := by
      refine Finset.mem_image.mpr ⟨j_prev, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hadj_symm i j hadj
    have hnot := minEvenShift_notMem (base j)
      ((Finset.univ.filter (fun q : Fin j.1 ↦ adj j ⟨q.1, q.2.trans j.2⟩)).image
        (fun q ↦ (fk ⟨q.1, q.2.trans j.2⟩).1))
    rw [← hfj] at hnot
    exact hnot (heq ▸ hmem)
  have hproper : ∀ i j : Fin n, adj i j → (fk i).1 ≠ (fk j).1 := by
    intro i j hadj
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · rw [(hlt_eq i hi).1, (hlt_eq j hj).1]
      exact hfInit_proper i j hi hj hadj
    · exact hnot_prev i j (not_lt.mp hj) (lt_of_lt_of_le hi (not_lt.mp hj)) hadj
    · exact (hnot_prev j i (not_lt.mp hi) (lt_of_lt_of_le hj (not_lt.mp hi))
        (hadj_symm i j hadj)).symm
    · have hne : i ≠ j := fun h ↦ hadj_irrefl i (h ▸ hadj)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hnot_prev i j (not_lt.mp hj) hlt hadj
      · exact (hnot_prev j i (not_lt.mp hi) hgt (hadj_symm i j hadj)).symm
  have hkle : ∀ i : Fin n, (fk i).2 ≤
      (Finset.univ.filter (fun j : Fin n ↦
        j.1 < i.1 ∧ adj i j ∧ sideT i = sideT j)).card := by
    intro i
    by_cases hi : i.1 < m
    · rw [(hlt_eq i hi).2]
      exact hkInit_le i hi
    · obtain ⟨_, hki⟩ := hge_eq i (not_lt.mp hi)
      let prev : Finset (Fin i.1) :=
        Finset.univ.filter (fun j : Fin i.1 ↦ adj i ⟨j.1, j.2.trans i.2⟩)
      have hle1 : (fk i).2 ≤
          (prev.filter (fun j : Fin i.1 ↦
            (fk ⟨j.1, j.2.trans i.2⟩).1 % 2 = base i % 2)).card := by
        rw [hki]
        convert minEvenShift_le_card_sameParity (base i) prev
          (fun j : Fin i.1 ↦ (fk ⟨j.1, j.2.trans i.2⟩).1)
      have hbij :
          (Finset.univ.filter (fun j : Fin i.1 ↦
            adj i ⟨j.1, j.2.trans i.2⟩ ∧ sideT i = sideT ⟨j.1, j.2.trans i.2⟩)).card =
          (Finset.univ.filter (fun j : Fin n ↦
            j.1 < i.1 ∧ adj i j ∧ sideT i = sideT j)).card := by
        refine Finset.card_bij (fun j _ ↦ ⟨j.1, j.2.trans i.2⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨j.2, hj.1, hj.2⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext (congrArg (fun x : Fin n ↦ x.1) h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.1, hj.1⟩, by simp [hj.2.1, hj.2.2], rfl⟩
      rw [← hbij]
      refine hle1.trans (Finset.card_le_card fun j hj ↦ ?_)
      simp only [prev, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hpi := hbase_par i
      have hpj := hfpar ⟨j.1, j.2.trans i.2⟩
      cases hsi : sideT i <;> cases hsj : sideT ⟨j.1, j.2.trans i.2⟩ <;>
        simp_all
  exact ⟨hlt_eq, hfeq, hproper, hkle⟩

end GreedyShifts

/-! ### 2. Phase 2: Neighborhood Adjustment on `{v₀} ∪ N(v₀)` -/

section NeighborhoodPhase

variable {V : Type*}

/-- Enumeration of `W = ({v₀}ᶜ : Set V)` placing neighbors of `v₀` first (`0 .. m - 1`). -/
private lemma exists_neighborhood_first_equiv [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v₀ : V) :
    ∃ (m : ℕ) (_hm_le : m ≤ Fintype.card ({v₀}ᶜ : Set V))
      (enumW : Fin (Fintype.card ({v₀}ᶜ : Set V)) ≃ ({v₀}ᶜ : Set V)),
      (∀ i, G.Adj v₀ (enumW i).1 ↔ i.1 < m) := by
  classical
  let W := ({v₀}ᶜ : Set V)
  let N₀ : Finset W := Finset.univ.filter (fun x : W ↦ G.Adj v₀ x.1)
  let R₀ : Finset W := Finset.univ.filter (fun x : W ↦ ¬ G.Adj v₀ x.1)
  have hdisj : Disjoint N₀ R₀ := by
    rw [Finset.disjoint_left]
    intro x hxN hxR
    exact (Finset.mem_filter.mp hxR).2 (Finset.mem_filter.mp hxN).2
  have hunion : N₀ ∪ R₀ = Finset.univ := by
    ext x
    simp only [N₀, R₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  let m : ℕ := N₀.card
  let nW : ℕ := Fintype.card W
  have hm_le : m ≤ nW := by
    simpa [m, nW] using Finset.card_le_univ N₀
  let eN : Fin m ≃ N₀ := N₀.equivFin.symm
  let eR : Fin R₀.card ≃ R₀ := R₀.equivFin.symm
  have hm_add : m + R₀.card = nW := by
    have hcard_u := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hcard_u
    exact hcard_u.symm
  let sumNR : N₀ ⊕ R₀ ≃ W :=
    { toFun := fun s ↦ match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      invFun := fun x ↦
        if hx : x ∈ N₀ then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, by
          have hmem : x ∈ N₀ ∪ R₀ := hunion ▸ Finset.mem_univ x
          exact (Finset.mem_union.mp hmem).resolve_left hx⟩
      left_inv := fun s ↦ by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · have hnot : x ∉ N₀ := Finset.disjoint_right.mp hdisj hx
          simp [hnot]
      right_inv := fun x ↦ by by_cases hx : x ∈ N₀ <;> simp [hx] }
  let enumW : Fin nW ≃ W :=
    (finCongr hm_add.symm).trans
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr eN eR).trans sumNR))
  refine ⟨m, hm_le, enumW, fun i ↦ ?_⟩
  change G.Adj v₀
    (sumNR ((Equiv.sumCongr eN eR) (finSumFinEquiv.symm (finCongr hm_add.symm i)))).1 ↔
    i.1 < m
  rcases hs : finSumFinEquiv.symm (finCongr hm_add.symm i) with a | b
  · have happ := congrArg finSumFinEquiv hs
    rw [Equiv.apply_symm_apply] at happ
    have hval : i.1 = a.1 := by simpa [finSumFinEquiv_apply_left] using congrArg Fin.val happ
    simp only [Equiv.sumCongr_apply, Sum.map_inl, sumNR]
    exact ⟨fun _ ↦ hval ▸ a.2, fun _ ↦ (Finset.mem_filter.mp (eN a).2).2⟩
  · have happ := congrArg finSumFinEquiv hs
    rw [Equiv.apply_symm_apply] at happ
    have hval : i.1 = m + b.1 := by
      simpa [finSumFinEquiv_apply_right] using congrArg Fin.val happ
    simp only [Equiv.sumCongr_apply, Sum.map_inr, sumNR]
    exact ⟨fun hadj ↦ absurd hadj (Finset.mem_filter.mp (eR b).2).2,
      fun hlt ↦ absurd hlt (by omega)⟩

/-- Phase 2 of Keusch's proof: adjusts the provisional weighting `μ` on `G[N(v₀) ∪ {v₀}]` (handling
both `deg(v₀) = 1` and `deg(v₀) ≥ 2` via `exists_singleVertex_adjustment`) to produce `ω₁`,
designated color `f_v₀` at `v₀`, and designated colors/shifts `(fN, kN)` on `N(v₀)`. -/
private lemma exists_neighborhood_adjustment [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) (v₀ : V)
    (hH_conn : (G.induce ({v₀}ᶜ : Set V)).Connected)
    {S T : Finset ({v₀}ᶜ : Set V)}
    (hmax : (G.induce ({v₀}ᶜ : Set V)).IsMaxCut S T)
    (r : ({v₀}ᶜ : Set V)) (hr_adj : G.Adj v₀ r.1) (μ : G.EdgeLabeling ℕ)
    (hμ_v₀_other : ∀ w (hw : G.Adj v₀ w), w ≠ r.1 → μ.get v₀ w hw = 2)
    (hμ_v₀_r : 1 ≤ μ.get v₀ r.1 hr_adj ∧ μ.get v₀ r.1 hr_adj ≤ 2)
    (hμ_H_bounds : ∀ x y : ({v₀}ᶜ : Set V), ∀ hxy : G.Adj x.1 y.1,
      2 ≤ μ.get x.1 y.1 hxy ∧ μ.get x.1 y.1 hxy ≤ 3)
    (hμ_H_same : ∀ x y : ({v₀}ᶜ : Set V), ∀ hxy : G.Adj x.1 y.1,
      (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T) → μ.get x.1 y.1 hxy = 2)
    (hμ_parity : ∀ x : ({v₀}ᶜ : Set V), μ.weightedDegree x.1 % 2 = if x ∈ T then 1 else 0)
    (m : ℕ) (hm_le : m ≤ Fintype.card ({v₀}ᶜ : Set V))
    (enumW : Fin (Fintype.card ({v₀}ᶜ : Set V)) ≃ ({v₀}ᶜ : Set V))
    (henumW_lt_iff : ∀ i, G.Adj v₀ (enumW i).1 ↔ i.1 < m) :
    ∃ (ω₁ : G.EdgeLabeling ℕ) (f_v₀ : ℕ)
      (fN kN : Fin (Fintype.card ({v₀}ᶜ : Set V)) → ℕ),
      (∀ w (hw : G.Adj v₀ w), 1 ≤ ω₁.get v₀ w hw ∧ ω₁.get v₀ w hw ≤ 4) ∧
      (∀ x y : ({v₀}ᶜ : Set V), ∀ hxy : G.Adj x.1 y.1,
        2 ≤ ω₁.get x.1 y.1 hxy ∧ ω₁.get x.1 y.1 hxy ≤ 3) ∧
      ω₁.weightedDegree v₀ = f_v₀ ∧
      (∀ i, i.1 < m → f_v₀ ≠ fN i) ∧
      (∀ i j, i.1 < m → j.1 < m → G.Adj (enumW i).1 (enumW j).1 → fN i ≠ fN j) ∧
      (∀ i, i.1 < m → fN i = ω₁.weightedDegree (enumW i).1 + 2 * kN i) ∧
      (∀ x : ({v₀}ᶜ : Set V), ω₁.weightedDegree x.1 % 2 = if x ∈ T then 1 else 0) ∧
      (∀ i, i.1 < m →
        kN i ≤ (Finset.univ.filter (fun j : Fin (Fintype.card ({v₀}ᶜ : Set V)) ↦
          j.1 < i.1 ∧ G.Adj (enumW i).1 (enumW j).1 ∧
          decide (enumW i ∈ T) = decide (enumW j ∈ T))).card) := by
  let W := ({v₀}ᶜ : Set V)
  let nW := Fintype.card W
  let adjIdx (i j : Fin nW) : Prop := G.Adj (enumW i).1 (enumW j).1
  let sideT (i : Fin nW) : Bool := decide (enumW i ∈ T)
  let baseμ (i : Fin nW) : ℕ := μ.weightedDegree (enumW i).1
  have hbaseμ_par : ∀ i : Fin nW, baseμ i % 2 = if sideT i then 1 else 0 := by
    intro i
    dsimp only [baseμ, sideT]
    by_cases h : enumW i ∈ T <;> simp [h, hμ_parity (enumW i)]
  have hspec0 := greedySeqPair_spec (m := 0) baseμ adjIdx
    (fun _ _ h ↦ h.symm)
    (fun _ h ↦ G.loopless.irrefl _ h)
    sideT hbaseμ_par (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  let gkN := greedySeqPair 0 baseμ adjIdx (fun _ ↦ 0) (fun _ ↦ 0)
  let gInitIdx (i : Fin nW) : ℕ := (gkN i).1
  let kInitIdx (i : Fin nW) : ℕ := (gkN i).2
  have hgInit_eq : ∀ i : Fin nW, gInitIdx i = baseμ i + 2 * kInitIdx i := hspec0.2.1
  have hgInit_proper : ∀ i j : Fin nW, adjIdx i j → gInitIdx i ≠ gInitIdx j := hspec0.2.2.1
  have hkInit_le : ∀ i : Fin nW,
      kInitIdx i ≤ (Finset.univ.filter (fun j : Fin nW ↦
        j.1 < i.1 ∧ adjIdx i j ∧ sideT i = sideT j)).card := hspec0.2.2.2
  have hgInit_parity : ∀ i : Fin nW, gInitIdx i % 2 = if enumW i ∈ T then 1 else 0 := by
    intro i
    have h1 := hgInit_eq i
    have h2 := hμ_parity (enumW i)
    dsimp only [baseμ] at h1
    omega
  have hm_pos : 1 ≤ m := by
    have hlt : (enumW.symm r).1 < m :=
      (henumW_lt_iff (enumW.symm r)).mp ((enumW.apply_symm_apply r).symm ▸ hr_adj)
    omega
  by_cases hm1 : m = 1
  · -- Case `m = 1`: `r` is the unique neighbor of `v₀`.
    have huniq_v₀ : ∀ w : V, G.Adj v₀ w → w = r.1 := by
      intro w hw
      let wW : W := ⟨w, hw.ne'⟩
      have hiw : (enumW.symm wW).1 < 1 :=
        hm1 ▸ (henumW_lt_iff (enumW.symm wW)).mp ((enumW.apply_symm_apply wW).symm ▸ hw)
      have hir : (enumW.symm r).1 < 1 :=
        hm1 ▸ (henumW_lt_iff (enumW.symm r)).mp ((enumW.apply_symm_apply r).symm ▸ hr_adj)
      have hidx_eq : enumW.symm wW = enumW.symm r := Fin.ext (by omega)
      exact congrArg (fun z : W ↦ z.1) (enumW.symm.injective hidx_eq)
    have hwdeg_v₀ : μ.weightedDegree v₀ = μ.get v₀ r.1 hr_adj :=
      EdgeLabeling.weightedDegree_of_unique_adj μ hr_adj huniq_v₀
    have hcard_W : 2 ≤ Fintype.card W := by
      have hopt : Fintype.card (Option W) = Fintype.card V :=
        Fintype.card_congr
          { toFun := fun o ↦ match o with | none => v₀ | some y => y.1
            invFun := fun v ↦ if hv : v = v₀ then none else some ⟨v, hv⟩
            left_inv := fun o ↦ by
              cases o with
              | none => simp
              | some y => have hy : y.1 ≠ v₀ := y.2; simp [hy]
            right_inv := fun v ↦ by by_cases hv : v = v₀ <;> simp [hv] }
      rw [Fintype.card_option] at hopt
      omega
    have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨uH, huH_adj⟩ :=
      (hH_conn : (G.induce W).Connected).preconnected.exists_adj_of_nontrivial r
    have hr_gt : μ.weightedDegree v₀ < μ.weightedDegree r.1 := by
      have huH_ne : uH.1 ≠ v₀ := uH.2
      have hr_uH : G.Adj r.1 uH.1 := huH_adj
      rw [EdgeLabeling.weightedDegree_eq_sum_univ (ω := μ) (v := r.1)]
      have hpair_sub : ({v₀, uH.1} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle_sum := Finset.sum_le_sum_of_subset hpair_sub
        (f := fun w : V ↦ if h : G.Adj r.1 w then μ.get r.1 w h else 0)
      rw [Finset.sum_pair huH_ne.symm, dite_eq_left hr_adj.symm, dite_eq_left hr_uH] at hle_sum
      have hterm0 : μ.get r.1 v₀ hr_adj.symm = μ.weightedDegree v₀ := by
        rw [μ.get_comm, hwdeg_v₀]
      have hterm1 : 2 ≤ μ.get r.1 uH.1 hr_uH := (hμ_H_bounds r uH hr_uH).1
      omega
    refine ⟨μ, μ.weightedDegree v₀, fun i ↦ μ.weightedDegree (enumW i).1, fun _ ↦ 0,
      ?_, hμ_H_bounds, rfl, ?_, ?_, ?_, hμ_parity, ?_⟩
    · intro w hw
      have hwr : w = r.1 := huniq_v₀ w hw
      subst hwr
      exact ⟨hμ_v₀_r.1, hμ_v₀_r.2.trans (by omega)⟩
    · intro i hi
      dsimp only
      have hadj_i : G.Adj v₀ (enumW i).1 := (henumW_lt_iff i).mpr hi
      rw [huniq_v₀ _ hadj_i]
      exact ne_of_lt hr_gt
    · intro i j hi hj hadj
      have hij : i = j := Fin.ext (by omega)
      subst hij
      exact False.elim (G.loopless.irrefl _ hadj)
    · intro i _; simp
    · intro i _; exact Nat.zero_le _
  · -- General case `m ≥ 2`: apply `exists_singleVertex_adjustment` on `Uset = {v₀} ∪ N(v₀)`.
    have hm2 : 2 ≤ m := by omega
    have hm_le' : m ≤ nW := hm_le
    let idx₀ : Fin nW := ⟨0, by omega⟩
    let idx₁ : Fin nW := ⟨1, by omega⟩
    have hidx₀_lt : idx₀.1 < m := by change 0 < m; omega
    have hidx₁_lt : idx₁.1 < m := by change 1 < m; omega
    let Uset : Set V := {v : V | v = v₀ ∨ G.Adj v₀ v}
    let G₀ : SimpleGraph Uset := G.induce Uset
    let v₀U : Uset := ⟨v₀, Or.inl rfl⟩
    let u₁ : Uset := ⟨(enumW idx₀).1, Or.inr ((henumW_lt_iff idx₀).mpr hidx₀_lt)⟩
    let u₂ : Uset := ⟨(enumW idx₁).1, Or.inr ((henumW_lt_iff idx₁).mpr hidx₁_lt)⟩
    have hcard_U3 : 3 ≤ Fintype.card Uset := by
      have h01 : v₀U ≠ u₁ := fun h ↦
        (enumW idx₀).2 (congrArg (fun z : Uset ↦ z.1) h).symm
      have h02 : v₀U ≠ u₂ := fun h ↦
        (enumW idx₁).2 (congrArg (fun z : Uset ↦ z.1) h).symm
      have h12 : u₁ ≠ u₂ := fun h ↦ by
        have hW : enumW idx₀ = enumW idx₁ :=
          Subtype.ext (congrArg (fun z : Uset ↦ z.1) h)
        have hfin : idx₀.1 = idx₁.1 := congrArg Fin.val (enumW.injective hW)
        change (0 : ℕ) = 1 at hfin
        omega
      have hsub3 : ({v₀U, u₁, u₂} : Finset Uset) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub3
      rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_pair h12] at hle
      exact hle
    have hdeg_v₀U : G₀.degree v₀U = Fintype.card Uset - 1 := by
      have hsub : G₀.neighborFinset v₀U = Finset.univ.erase v₀U := by
        ext u
        simp only [G₀.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun hadj heq ↦ G₀.loopless.irrefl v₀U (heq ▸ hadj), fun hne ↦ ?_⟩
        have hval : u.1 ≠ v₀ := fun h ↦ hne (Subtype.ext h)
        exact u.2.resolve_left hval
      rw [← G₀.card_neighborFinset_eq_degree, hsub,
        Finset.card_erase_of_mem (Finset.mem_univ v₀U), Finset.card_univ]
    let gU (u : Uset) : ℕ :=
      if hu : u.1 = v₀ then μ.weightedDegree v₀
      else gInitIdx (enumW.symm ⟨u.1, hu⟩)
    have hgU_v₀ : gU v₀U = μ.weightedDegree v₀ := by simp [gU, v₀U]
    have hgU_enum : ∀ i : Fin nW, (hi : i.1 < m) →
        gU ⟨(enumW i).1, Or.inr ((henumW_lt_iff i).mpr hi)⟩ = gInitIdx i := by
      intro i _
      have hne : (enumW i).1 ≠ v₀ := (enumW i).2
      dsimp only [gU]
      rw [dite_eq_right hne]
      congr 1
      exact enumW.symm_apply_apply i
    have hgU_proper : ∀ ⦃u v : Uset⦄,
        u ∈ G₀.neighborFinset v₀U → v ∈ G₀.neighborFinset v₀U → G₀.Adj u v → gU u ≠ gU v := by
      intro u v hu hv hadj
      have hu_adj : G.Adj v₀ u.1 := (G₀.mem_neighborFinset _ _).mp hu
      have hv_adj : G.Adj v₀ v.1 := (G₀.mem_neighborFinset _ _).mp hv
      have hu_ne : u.1 ≠ v₀ := hu_adj.ne'
      have hv_ne : v.1 ≠ v₀ := hv_adj.ne'
      let iu := enumW.symm ⟨u.1, hu_ne⟩
      let iv := enumW.symm ⟨v.1, hv_ne⟩
      have hiu_eq : enumW iu = ⟨u.1, hu_ne⟩ := enumW.apply_symm_apply _
      have hiv_eq : enumW iv = ⟨v.1, hv_ne⟩ := enumW.apply_symm_apply _
      have hadj_idx : adjIdx iu iv := by
        dsimp only [adjIdx]
        rw [hiu_eq, hiv_eq]
        exact hadj
      dsimp only [gU]
      rw [dite_eq_right hu_ne, dite_eq_right hv_ne]
      exact hgInit_proper iu iv hadj_idx
    obtain ⟨h₀, hh₀_le2, hh₀_even, hh₀_odd, hh₀_wdeg_N, hh₀_col⟩ :=
      exists_singleVertex_adjustment hcard_U3 v₀U hdeg_v₀U gU hgU_proper
    classical
    let hExtRaw (u v : V) (hadj : G.Adj u v) : ℕ :=
      if hu : u ∈ Uset then
        if hv : v ∈ Uset then
          h₀.get ⟨u, hu⟩ ⟨v, hv⟩ hadj
        else 0
      else 0
    have hhExt_symm : ∀ u v (hadj : G.Adj u v), hExtRaw v u hadj.symm = hExtRaw u v hadj := by
      intro u v hadj
      by_cases hu : u ∈ Uset <;> by_cases hv : v ∈ Uset
      · simp only [hExtRaw, hu, hv, ↓reduceDIte]
        exact h₀.get_comm _ _ _
      · simp [hExtRaw, hu, hv]
      · simp [hExtRaw, hu, hv]
      · simp [hExtRaw, hu, hv]
    let hExt : G.EdgeLabeling ℕ := EdgeLabeling.mk hExtRaw hhExt_symm
    let ω₁ : G.EdgeLabeling ℕ :=
      EdgeLabeling.mk (fun u v hadj ↦ μ.get u v hadj + hExt.get u v hadj)
        (fun u v hadj ↦ by rw [μ.get_comm, hExt.get_comm])
    have hω₁_wdeg : ∀ v : V, ω₁.weightedDegree v = μ.weightedDegree v + hExt.weightedDegree v :=
      EdgeLabeling.weightedDegree_add μ hExt
    have hhExt_wdeg_U : ∀ u : Uset, hExt.weightedDegree u.1 = h₀.weightedDegree u := by
      intro u
      rw [EdgeLabeling.weightedDegree_def, EdgeLabeling.weightedDegree_def]
      have hsub_zero : ∀ w : (G.neighborFinset u.1),
          w.1 ∉ Uset → hExt.get u.1 w.1 ((G.mem_neighborFinset u.1 w.1).mp w.2) = 0 := by
        intro w hwU
        change hExtRaw u.1 w.1 _ = 0
        dsimp only [hExtRaw]
        rw [dite_eq_left u.2, dite_eq_right hwU]
      rw [← Finset.sum_filter_of_ne
        (p := fun w : {x : V // x ∈ G.neighborFinset u.1} ↦ w.1 ∈ Uset)
        (fun w _ hne ↦ by
          by_contra hwU
          exact hne (hsub_zero w hwU))]
      refine Finset.sum_bij
        (fun w hw ↦ ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩,
          (G₀.mem_neighborFinset u _).mpr ((G.mem_neighborFinset u.1 w.1).mp w.2)⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun w₁ _ w₂ _ h ↦ Subtype.ext (congrArg (fun z : Uset ↦ z.1)
          (congrArg (fun q : G₀.neighborFinset u ↦ q.1) h)))
        (fun z _ ↦ ⟨⟨z.1.1, (G.mem_neighborFinset u.1 z.1.1).mpr
          ((G₀.mem_neighborFinset u z.1).mp z.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, z.1.2⟩,
          Subtype.ext (Subtype.ext rfl)⟩)
        (fun w hw ↦ ?_)
      have hwU : w.1 ∈ Uset := (Finset.mem_filter.mp hw).2
      change hExtRaw u.1 w.1 _ = _
      dsimp only [hExtRaw]
      rw [dite_eq_left u.2, dite_eq_left hwU]
    have hhExt_wdeg_notU : ∀ v : V, v ∉ Uset → hExt.weightedDegree v = 0 := by
      intro v hv
      rw [EdgeLabeling.weightedDegree_def]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      change hExtRaw v w.1 _ = 0
      dsimp only [hExtRaw]
      exact dite_eq_right hv
    refine ⟨ω₁, gU v₀U + h₀.weightedDegree v₀U,
      fun i ↦ if hi : i.1 < m then
        gInitIdx i + h₀.weightedDegree ⟨(enumW i).1, Or.inr ((henumW_lt_iff i).mpr hi)⟩
      else 0,
      kInitIdx,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i _ ↦ hkInit_le i⟩
    · intro w hw
      have hwU : w ∈ Uset := Or.inr hw
      have hμ_ge1 : 1 ≤ μ.get v₀ w hw := by
        by_cases hwr : w = r.1
        · subst hwr; exact hμ_v₀_r.1
        · rw [hμ_v₀_other w hw hwr]; omega
      have hμ_le2 : μ.get v₀ w hw ≤ 2 := by
        by_cases hwr : w = r.1
        · subst hwr; exact hμ_v₀_r.2
        · rw [hμ_v₀_other w hw hwr]
      have hh_le2 : hExt.get v₀ w hw ≤ 2 := by
        have hw0 : G₀.Adj v₀U ⟨w, hwU⟩ := hw
        have heq : hExt.get v₀ w hw = h₀.get v₀U ⟨w, hwU⟩ hw0 := by
          change hExtRaw v₀ w hw = _
          dsimp only [hExtRaw]
          rw [dite_eq_left v₀U.2, dite_eq_left hwU]
        rw [heq]
        exact hh₀_le2 ⟨s(v₀U, ⟨w, hwU⟩), hw0⟩
      change 1 ≤ μ.get v₀ w hw + hExt.get v₀ w hw ∧ μ.get v₀ w hw + hExt.get v₀ w hw ≤ 4
      omega
    · intro x y hxy
      change 2 ≤ μ.get x.1 y.1 hxy + hExt.get x.1 y.1 hxy ∧
        μ.get x.1 y.1 hxy + hExt.get x.1 y.1 hxy ≤ 3
      have hμb := hμ_H_bounds x y hxy
      have hgU_mod : ∀ z : W, (hz : z.1 ∈ Uset) →
          gU ⟨z.1, hz⟩ % 2 = if z ∈ T then 1 else 0 := by
        intro z hz
        have hz_ne : z.1 ≠ v₀ := z.2
        dsimp only [gU]
        rw [dite_eq_right hz_ne]
        have hsub_z : (⟨z.1, hz_ne⟩ : W) = z := Subtype.ext rfl
        have hp := hgInit_parity (enumW.symm z)
        rw [enumW.apply_symm_apply z] at hp
        rwa [hsub_z]
      by_cases hxU : x.1 ∈ Uset
      · by_cases hyU : y.1 ∈ Uset
        · let ux : Uset := ⟨x.1, hxU⟩
          let uy : Uset := ⟨y.1, hyU⟩
          have hxy0 : G₀.Adj ux uy := hxy
          have hh_eq : hExt.get x.1 y.1 hxy = h₀.get ux uy hxy0 := by
            change hExtRaw x.1 y.1 hxy = _
            dsimp only [hExtRaw]
            rw [dite_eq_left hxU, dite_eq_left hyU]
          rw [hh_eq]
          have hux_ne : ux ≠ v₀U := fun h ↦ x.2 (congrArg (fun z : Uset ↦ z.1) h)
          have huy_ne : uy ≠ v₀U := fun h ↦ y.2 (congrArg (fun z : Uset ↦ z.1) h)
          have hpx : gU ux % 2 = if x ∈ T then 1 else 0 := hgU_mod x hxU
          have hpy : gU uy % 2 = if y ∈ T then 1 else 0 := hgU_mod y hyU
          rcases hmax.1.mem_or_mem x with hxS | hxT <;>
            rcases hmax.1.mem_or_mem y with hyS | hyT
          · have hμ2 := hμ_H_same x y hxy (Or.inl ⟨hxS, hyS⟩)
            have hxnotT : x ∉ T := Finset.disjoint_left.mp hmax.1.1 hxS
            have hynotT : y ∉ T := Finset.disjoint_left.mp hmax.1.1 hyS
            rw [ite_eq_right hxnotT] at hpx
            rw [ite_eq_right hynotT] at hpy
            have hh1 := hh₀_even hxy0 hux_ne huy_ne (Nat.even_iff.mpr (by omega))
            omega
          · have hxnotT : x ∉ T := Finset.disjoint_left.mp hmax.1.1 hxS
            rw [ite_eq_right hxnotT] at hpx
            rw [ite_eq_left hyT] at hpy
            have hh0 := hh₀_odd hxy0 hux_ne huy_ne (Nat.odd_iff.mpr (by omega))
            omega
          · have hynotT : y ∉ T := Finset.disjoint_left.mp hmax.1.1 hyS
            rw [ite_eq_left hxT] at hpx
            rw [ite_eq_right hynotT] at hpy
            have hh0 := hh₀_odd hxy0 hux_ne huy_ne (Nat.odd_iff.mpr (by omega))
            omega
          · have hμ2 := hμ_H_same x y hxy (Or.inr ⟨hxT, hyT⟩)
            rw [ite_eq_left hxT] at hpx
            rw [ite_eq_left hyT] at hpy
            have hh1 := hh₀_even hxy0 hux_ne huy_ne (Nat.even_iff.mpr (by omega))
            omega
        · have hh0 : hExt.get x.1 y.1 hxy = 0 := by
            change hExtRaw x.1 y.1 hxy = 0
            dsimp only [hExtRaw]
            rw [dite_eq_left hxU, dite_eq_right hyU]
          omega
      · have hh0 : hExt.get x.1 y.1 hxy = 0 := by
          change hExtRaw x.1 y.1 hxy = 0
          dsimp only [hExtRaw]
          exact dite_eq_right hxU
        omega
    · rw [hω₁_wdeg v₀, hgU_v₀, hhExt_wdeg_U v₀U]
    · intro i hi
      dsimp only
      rw [dite_eq_left hi]
      let ui : Uset := ⟨(enumW i).1, Or.inr ((henumW_lt_iff i).mpr hi)⟩
      have hadj_ui : G₀.Adj v₀U ui := (henumW_lt_iff i).mpr hi
      rw [← hgU_enum i hi]
      exact hh₀_col hadj_ui
    · intro i j hi hj hadj
      dsimp only
      rw [dite_eq_left hi, dite_eq_left hj, ← hgU_enum i hi, ← hgU_enum j hj]
      exact hh₀_col hadj
    · intro i hi
      dsimp only
      rw [dite_eq_left hi]
      have h1 := hgInit_eq i
      rw [hω₁_wdeg (enumW i).1, hhExt_wdeg_U ⟨(enumW i).1, Or.inr ((henumW_lt_iff i).mpr hi)⟩]
      dsimp only [baseμ] at h1
      omega
    · intro x
      rw [hω₁_wdeg x.1]
      by_cases hxU : x.1 ∈ Uset
      · let ux : Uset := ⟨x.1, hxU⟩
        have hux_N : ux ∈ G₀.neighborFinset v₀U :=
          (G₀.mem_neighborFinset v₀U ux).mpr (hxU.resolve_left x.2)
        have h02 := hh₀_wdeg_N ux hux_N
        rw [hhExt_wdeg_U ux]
        have hp := hμ_parity x
        rcases h02 with h0 | h2 <;> omega
      · rw [hhExt_wdeg_notU x.1 hxU, add_zero]
        exact hμ_parity x

end NeighborhoodPhase

/-! ### 3. Phase 3: Same-Side Orientation Construction -/

section OrientationPhase

variable {W : Type*}

/-- Constructs a same-side orientation `σ ⊆ W × W` of `H` from non-negative shift counts `kIdx`
bounded by earlier same-side neighbors along an enumeration `enumW : Fin n ≃ W`, realizing
out-degree `kIdx i` when `enumW i ∈ S` and in-degree `kIdx i` when `enumW i ∈ T`. -/
private lemma exists_sameSideOrientation_of_bounds [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {S T : Finset W} (hmax : H.IsMaxCut S T)
    {n : ℕ} (enumW : Fin n ≃ W) (kIdx : Fin n → ℕ)
    (hk_le : ∀ i : Fin n,
      kIdx i ≤ (Finset.univ.filter (fun j : Fin n ↦
        j.1 < i.1 ∧ H.Adj (enumW i) (enumW j) ∧
        decide (enumW i ∈ T) = decide (enumW j ∈ T))).card) :
    ∃ σ : Finset (W × W),
      IsSameSideOrientation H S T σ ∧
      (∀ i : Fin n, enumW i ∈ S → (σ.filter (fun p ↦ p.1 = enumW i)).card = kIdx i) ∧
      (∀ i : Fin n, enumW i ∈ T → (σ.filter (fun p ↦ p.2 = enumW i)).card = kIdx i) := by
  let sameSidePrev (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n ↦
      j.1 < i.1 ∧ H.Adj (enumW i) (enumW j) ∧
      decide (enumW i ∈ T) = decide (enumW j ∈ T))
  have hex_B : ∀ i : Fin n, ∃ B ⊆ sameSidePrev i, B.card = kIdx i :=
    fun i ↦ Finset.exists_subset_card_eq (hk_le i)
  choose B hB_sub hB_card using hex_B
  let piece (i : Fin n) : Finset (W × W) :=
    (B i).image (fun j ↦ if enumW i ∈ S then (enumW i, enumW j) else (enumW j, enumW i))
  let σ : Finset (W × W) := Finset.univ.biUnion piece
  have hsame_side_of_decide : ∀ i j : Fin n,
      decide (enumW i ∈ T) = decide (enumW j ∈ T) →
      (enumW i ∈ S → enumW j ∈ S) ∧ (enumW i ∈ T → enumW j ∈ T) := by
    intro i j hdec
    constructor
    · intro hiS
      have hinotT : enumW i ∉ T := Finset.disjoint_left.mp hmax.1.1 hiS
      have hjnotT : enumW j ∉ T := by simpa [hinotT] using hdec.symm
      exact (hmax.1.mem_or_mem (enumW j)).resolve_right hjnotT
    · intro hiT
      simpa [hiT] using hdec.symm
  have hpiece_mem_iff : ∀ (i : Fin n) (p : W × W),
      p ∈ piece i ↔
        (enumW i ∈ S ∧ p.1 = enumW i ∧ enumW.symm p.2 ∈ B i) ∨
        (enumW i ∈ T ∧ p.2 = enumW i ∧ enumW.symm p.1 ∈ B i) := by
    intro i p
    simp only [piece, Finset.mem_image]
    rcases hmax.1.mem_or_mem (enumW i) with hiS | hiT
    · have hi_notT : enumW i ∉ T := Finset.disjoint_left.mp hmax.1.1 hiS
      simp only [hiS, hi_notT, ↓reduceIte, true_and, false_and, or_false]
      exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨hp ▸ rfl, hp ▸ (enumW.symm_apply_apply j).symm ▸ hj⟩,
        fun ⟨hp1, hp2⟩ ↦ ⟨enumW.symm p.2, hp2, Prod.ext hp1.symm (enumW.apply_symm_apply p.2)⟩⟩
    · have hi_notS : enumW i ∉ S := Finset.disjoint_right.mp hmax.1.1 hiT
      simp only [hi_notS, hiT, ↓reduceIte, true_and, false_and, false_or]
      exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨hp ▸ rfl, hp ▸ (enumW.symm_apply_apply j).symm ▸ hj⟩,
        fun ⟨hp2, hp1⟩ ↦ ⟨enumW.symm p.1, hp1, Prod.ext (enumW.apply_symm_apply p.1) hp2.symm⟩⟩
  have hpiece_max_idx : ∀ (i : Fin n) {p : W × W}, p ∈ piece i →
      (enumW.symm p.1 < enumW.symm p.2 ∧ enumW.symm p.2 = i ∧ p.1 ∈ T ∧ p.2 ∈ T ∧
        H.Adj p.1 p.2) ∨
      (enumW.symm p.2 < enumW.symm p.1 ∧ enumW.symm p.1 = i ∧ p.1 ∈ S ∧ p.2 ∈ S ∧
        H.Adj p.1 p.2) := by
    intro i p hp
    rcases (hpiece_mem_iff i p).mp hp with ⟨hiS, hp1, hjB⟩ | ⟨hiT, hp2, hjB⟩
    · right
      have hj_ss := hB_sub i hjB
      simp only [sameSidePrev, Finset.mem_filter, Finset.mem_univ, true_and] at hj_ss
      have hp1_idx : enumW.symm p.1 = i := by rw [hp1]; exact enumW.symm_apply_apply i
      have hp2_S : p.2 ∈ S := by
        have hjS := (hsame_side_of_decide i (enumW.symm p.2) hj_ss.2.2).1 hiS
        rwa [enumW.apply_symm_apply] at hjS
      have hadj : H.Adj p.1 p.2 := by
        have h := hj_ss.2.1
        rwa [← hp1, enumW.apply_symm_apply] at h
      exact ⟨by rw [hp1_idx]; exact hj_ss.1, hp1_idx, hp1 ▸ hiS, hp2_S, hadj⟩
    · left
      have hj_ss := hB_sub i hjB
      simp only [sameSidePrev, Finset.mem_filter, Finset.mem_univ, true_and] at hj_ss
      have hp2_idx : enumW.symm p.2 = i := by rw [hp2]; exact enumW.symm_apply_apply i
      have hp1_T : p.1 ∈ T := by
        have hjT := (hsame_side_of_decide i (enumW.symm p.1) hj_ss.2.2).2 hiT
        rwa [enumW.apply_symm_apply] at hjT
      have hadj : H.Adj p.1 p.2 := by
        have h := hj_ss.2.1
        rw [← hp2, enumW.apply_symm_apply] at h
        exact h.symm
      exact ⟨by rw [hp2_idx]; exact hj_ss.1, hp2_idx, hp1_T, hp2 ▸ hiT, hadj⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    rcases hpiece_max_idx i hpi with ⟨hlt, _, hp1T, hp2T, hadj⟩ | ⟨hgt, _, hp1S, hp2S, hadj⟩
    · refine ⟨hadj, Or.inr ⟨hp1T, hp2T⟩, fun hswap ↦ ?_⟩
      obtain ⟨i', _, hpi'⟩ := Finset.mem_biUnion.mp hswap
      rcases hpiece_max_idx i' hpi' with ⟨hlt', _, _, _, _⟩ | ⟨_, _, hp2S, _, _⟩
      · exact lt_asymm hlt hlt'
      · exact Finset.disjoint_left.mp hmax.1.1 hp2S hp2T
    · refine ⟨hadj, Or.inl ⟨hp1S, hp2S⟩, fun hswap ↦ ?_⟩
      obtain ⟨i', _, hpi'⟩ := Finset.mem_biUnion.mp hswap
      rcases hpiece_max_idx i' hpi' with ⟨_, _, hp2T, _, _⟩ | ⟨hgt', _, _, _, _⟩
      · exact Finset.disjoint_left.mp hmax.1.1 hp2S hp2T
      · exact lt_asymm hgt hgt'
  · intro i hiS
    have hfilt : σ.filter (fun p ↦ p.1 = enumW i) = piece i := by
      ext p
      simp only [σ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i', hpi'⟩, hp1⟩
        rcases hpiece_max_idx i' hpi' with ⟨_, _, hp1T, _, _⟩ | ⟨_, hi'_eq, _, _, _⟩
        · exact False.elim (Finset.disjoint_left.mp hmax.1.1 hiS (hp1 ▸ hp1T))
        · have hii' : i' = i := by rw [← hi'_eq, hp1, enumW.symm_apply_apply]
          exact hii' ▸ hpi'
      · intro hpi
        refine ⟨⟨i, hpi⟩, ?_⟩
        rcases (hpiece_mem_iff i p).mp hpi with ⟨_, hp1, _⟩ | ⟨hiT, _, _⟩
        · exact hp1
        · exact False.elim (Finset.disjoint_left.mp hmax.1.1 hiS hiT)
    rw [hfilt]
    dsimp only [piece]
    rw [Finset.card_image_of_injective]
    · exact hB_card i
    · intro j₁ j₂ h
      simp only [hiS, ↓reduceIte, Prod.mk.injEq] at h
      exact enumW.injective h.2
  · intro i hiT
    have hfilt : σ.filter (fun p ↦ p.2 = enumW i) = piece i := by
      ext p
      simp only [σ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i', hpi'⟩, hp2⟩
        rcases hpiece_max_idx i' hpi' with ⟨_, hi'_eq, _, _, _⟩ | ⟨_, _, _, hp2S, _⟩
        · have hii' : i' = i := by rw [← hi'_eq, hp2, enumW.symm_apply_apply]
          exact hii' ▸ hpi'
        · exact False.elim (Finset.disjoint_left.mp hmax.1.1 (hp2 ▸ hp2S) hiT)
      · intro hpi
        refine ⟨⟨i, hpi⟩, ?_⟩
        rcases (hpiece_mem_iff i p).mp hpi with ⟨hiS, _, _⟩ | ⟨_, hp2, _⟩
        · exact False.elim (Finset.disjoint_left.mp hmax.1.1 hiS hiT)
        · exact hp2
    rw [hfilt]
    have hi_notS : enumW i ∉ S := Finset.disjoint_right.mp hmax.1.1 hiT
    dsimp only [piece]
    rw [Finset.card_image_of_injective]
    · exact hB_card i
    · intro j₁ j₂ h
      simp only [hi_notS, ↓reduceIte, Prod.mk.injEq] at h
      exact enumW.injective h.1

end OrientationPhase

/-! ### 4. Phase 4: Cut Modification and Connected-Case Assembly -/

section ConnectedCase

variable {V : Type*}

/-- Assembles the final `{1, 2, 3, 4}`-edge-weighting `ω` from `ω₁`, the flow-based cut-edge
modification `δ`, and the `+1` increment on the undirected edges of `σ`. -/
private lemma exists_final_weighting_of_cutModification [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v₀ : V)
    {S T : Finset ({v₀}ᶜ : Set V)}
    (hmax : (G.induce ({v₀}ᶜ : Set V)).IsMaxCut S T)
    (ω₁ : G.EdgeLabeling ℕ)
    (hω₁_v₀_bounds : ∀ w (hw : G.Adj v₀ w), 1 ≤ ω₁.get v₀ w hw ∧ ω₁.get v₀ w hw ≤ 4)
    (hω₁_H_bounds : ∀ x y : ({v₀}ᶜ : Set V), ∀ hxy : G.Adj x.1 y.1,
      2 ≤ ω₁.get x.1 y.1 hxy ∧ ω₁.get x.1 y.1 hxy ≤ 3)
    {σ : Finset (({v₀}ᶜ : Set V) × ({v₀}ᶜ : Set V))}
    (hσ : IsSameSideOrientation (G.induce ({v₀}ᶜ : Set V)) S T σ) :
    ∃ ω : G.EdgeLabeling ℕ,
      ω.IsKWeighting 4 ∧
      ω.weightedDegree v₀ = ω₁.weightedDegree v₀ ∧
      (∀ x ∈ S, ω.weightedDegree x.1 + 2 * (σ.filter fun p ↦ p.2 = x).card =
        ω₁.weightedDegree x.1 + 2 * (σ.filter fun p ↦ p.1 = x).card +
          2 * (σ.filter fun p ↦ p.2 = x).card) ∧
      (∀ x ∈ T, ω.weightedDegree x.1 + 2 * (σ.filter fun p ↦ p.1 = x).card =
        ω₁.weightedDegree x.1 + 2 * (σ.filter fun p ↦ p.2 = x).card +
          2 * (σ.filter fun p ↦ p.1 = x).card) := by
  let W := ({v₀}ᶜ : Set V)
  let H : SimpleGraph W := G.induce ({v₀}ᶜ : Set V)
  obtain ⟨δ, hδ_bounds, hδ_same, hδ_S, hδ_T⟩ := exists_cutModification hmax hσ
  let incF (x y : W) : ℤ := if (x, y) ∈ σ ∨ (y, x) ∈ σ then 1 else 0
  let ωRawZ (u v : V) (hadj : G.Adj u v) : ℤ :=
    (ω₁.get u v hadj : ℤ) +
      if hu : u = v₀ then 0
      else if hv : v = v₀ then 0
      else δ.get ⟨u, hu⟩ ⟨v, hv⟩ hadj + incF ⟨u, hu⟩ ⟨v, hv⟩
  have hωRawZ_symm : ∀ u v (hadj : G.Adj u v), ωRawZ v u hadj.symm = ωRawZ u v hadj := by
    intro u v hadj
    dsimp only [ωRawZ]
    rw [ω₁.get_comm]
    by_cases hu : u = v₀
    · have hv : v ≠ v₀ := hu ▸ hadj.ne'
      rw [dite_eq_right hv, dite_eq_left hu, dite_eq_left hu]
    · by_cases hv : v = v₀
      · rw [dite_eq_left hv, dite_eq_right hu, dite_eq_left hv]
      · rw [dite_eq_right hv, dite_eq_right hu, dite_eq_right hu, dite_eq_right hv]
        let x : W := ⟨u, hu⟩
        let y : W := ⟨v, hv⟩
        have hxy : H.Adj x y := hadj
        have hδc : δ.get y x hxy.symm = δ.get x y hxy := δ.get_comm x y hxy.symm
        have hinc : incF y x = incF x y := by simp only [incF, or_comm]
        change _ + (δ.get y x hxy.symm + incF y x) = _ + (δ.get x y hxy + incF x y)
        rw [hδc, hinc]
  have hωRawZ_bounds : ∀ u v (hadj : G.Adj u v), 1 ≤ ωRawZ u v hadj ∧ ωRawZ u v hadj ≤ 4 := by
    intro u v hadj
    dsimp only [ωRawZ]
    by_cases hu : u = v₀
    · subst hu
      have hb := hω₁_v₀_bounds v hadj
      rw [dite_eq_left rfl, add_zero]
      omega
    · by_cases hv : v = v₀
      · subst hv
        have hb := hω₁_v₀_bounds u hadj.symm
        rw [ω₁.get_comm] at hb
        rw [dite_eq_right hu, dite_eq_left rfl, add_zero]
        omega
      · rw [dite_eq_right hu, dite_eq_right hv]
        let x : W := ⟨u, hu⟩
        let y : W := ⟨v, hv⟩
        have hxy : H.Adj x y := hadj
        have hb1 := hω₁_H_bounds x y hadj
        change 1 ≤ (ω₁.get x.1 y.1 hadj : ℤ) + (δ.get x y hxy + incF x y) ∧
          (ω₁.get x.1 y.1 hadj : ℤ) + (δ.get x y hxy + incF x y) ≤ 4
        rcases hmax.1.mem_or_mem x with hxS | hxT <;>
          rcases hmax.1.mem_or_mem y with hyS | hyT
        · have hδ0 := hδ_same x y hxy (Or.inl ⟨hxS, hyS⟩)
          have hinc_b : 0 ≤ incF x y ∧ incF x y ≤ 1 := by
            dsimp only [incF]; split_ifs <;> omega
          omega
        · have hδb := hδ_bounds ⟨s(x, y), hxy⟩
          change -1 ≤ δ.get x y hxy ∧ δ.get x y hxy ≤ 1 at hδb
          have hinc0 : incF x y = 0 := by
            dsimp only [incF]
            refine ite_eq_right fun h ↦ ?_
            rcases h with hxyσ | hyxσ
            · rcases hσ.same_side hxyσ with ⟨_, hyS⟩ | ⟨hxT, _⟩
              · exact Finset.disjoint_left.mp hmax.1.1 hyS hyT
              · exact Finset.disjoint_left.mp hmax.1.1 hxS hxT
            · rcases hσ.same_side hyxσ with ⟨hyS, _⟩ | ⟨_, hxT⟩
              · exact Finset.disjoint_left.mp hmax.1.1 hyS hyT
              · exact Finset.disjoint_left.mp hmax.1.1 hxS hxT
          omega
        · have hδb := hδ_bounds ⟨s(x, y), hxy⟩
          change -1 ≤ δ.get x y hxy ∧ δ.get x y hxy ≤ 1 at hδb
          have hinc0 : incF x y = 0 := by
            dsimp only [incF]
            refine ite_eq_right fun h ↦ ?_
            rcases h with hxyσ | hyxσ
            · rcases hσ.same_side hxyσ with ⟨hxS, _⟩ | ⟨_, hyT⟩
              · exact Finset.disjoint_left.mp hmax.1.1 hxS hxT
              · exact Finset.disjoint_left.mp hmax.1.1 hyS hyT
            · rcases hσ.same_side hyxσ with ⟨_, hxS⟩ | ⟨hyT, _⟩
              · exact Finset.disjoint_left.mp hmax.1.1 hxS hxT
              · exact Finset.disjoint_left.mp hmax.1.1 hyS hyT
          omega
        · have hδ0 := hδ_same x y hxy (Or.inr ⟨hxT, hyT⟩)
          have hinc_b : 0 ≤ incF x y ∧ incF x y ≤ 1 := by
            dsimp only [incF]; split_ifs <;> omega
          omega
  let ω : G.EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun u v hadj ↦ (ωRawZ u v hadj).toNat)
      (fun u v hadj ↦ by rw [hωRawZ_symm])
  have hω_cast : ∀ u v (hadj : G.Adj u v), (ω.get u v hadj : ℤ) = ωRawZ u v hadj := by
    intro u v hadj
    simp only [ω, EdgeLabeling.get_mk]
    exact Int.toNat_of_nonneg (by have := (hωRawZ_bounds u v hadj).1; omega)
  have hincF_sum : ∀ x : W,
      (∑ y ∈ (H.neighborFinset x).attach, incF x y.1) =
        ((σ.filter fun p ↦ p.1 = x).card : ℤ) + ((σ.filter fun p ↦ p.2 = x).card : ℤ) := by
    intro x
    rw [Finset.sum_attach (H.neighborFinset x) (fun y ↦ incF x y)]
    have hsub : H.neighborFinset x ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ y : W, y ∉ H.neighborFinset x → incF x y = 0 := by
      intro y hy
      have hna : ¬ H.Adj x y := mt (H.mem_neighborFinset x y).mpr hy
      dsimp only [incF]
      refine ite_eq_right fun h ↦ ?_
      rcases h with h1 | h2
      · exact hna (hσ.adj h1)
      · exact hna (hσ.adj h2).symm
    rw [Finset.sum_subset hsub (fun y _ hy ↦ hzero y hy)]
    have hsplit_inc : ∀ y : W,
        incF x y = (if (x, y) ∈ σ then (1 : ℤ) else 0) + (if (y, x) ∈ σ then (1 : ℤ) else 0) := by
      intro y
      dsimp only [incF]
      by_cases h1 : (x, y) ∈ σ
      · have h2 : (y, x) ∉ σ := hσ.swap_notMem h1
        simp [h1, h2]
      · by_cases h2 : (y, x) ∈ σ <;> simp [h1, h2]
    simp_rw [hsplit_inc, Finset.sum_add_distrib]
    have hfst : (∑ y : W, if (x, y) ∈ σ then (1 : ℤ) else 0) =
        ((σ.filter fun p ↦ p.1 = x).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun y _ ↦ (x, y)) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨hy.2, rfl⟩
      · intro y₁ _ y₂ _ h
        exact congrArg Prod.snd h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hp.2.symm rfl⟩
        have heq : (x, p.2) = p := Prod.ext hp.2.symm rfl
        rw [heq]; exact hp.1
    have hsnd : (∑ y : W, if (y, x) ∈ σ then (1 : ℤ) else 0) =
        ((σ.filter fun p ↦ p.2 = x).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun y _ ↦ (y, x)) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨hy.2, rfl⟩
      · intro y₁ _ y₂ _ h
        exact congrArg Prod.fst h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hp.2.symm⟩
        have heq : (p.1, x) = p := Prod.ext rfl hp.2.symm
        rw [heq]; exact hp.1
    rw [hfst, hsnd]
  have hω_diff : ∀ x : W,
      (ω.weightedDegree x.1 : ℤ) =
        (ω₁.weightedDegree x.1 : ℤ) + δ.weightedDegree x +
          (∑ y ∈ (H.neighborFinset x).attach, incF x y.1) := by
    intro x
    have hx_ne : x.1 ≠ v₀ := x.2
    let equivV : Option W ≃ V :=
      { toFun := fun o ↦ match o with | none => v₀ | some y => y.1
        invFun := fun v ↦ if hv : v = v₀ then none else some ⟨v, hv⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some y =>
            have hy_ne : y.1 ≠ v₀ := y.2
            simp [hy_ne]
        right_inv := fun v ↦ by by_cases hv : v = v₀ <;> simp [hv] }
    have hω₁_sum : (ω₁.weightedDegree x.1 : ℤ) =
        ((if h : G.Adj x.1 v₀ then ω₁.get x.1 v₀ h else 0 : ℕ) : ℤ) +
          ∑ y : W, ((if h : G.Adj x.1 y.1 then ω₁.get x.1 y.1 h else 0 : ℕ) : ℤ) := by
      rw [EdgeLabeling.weightedDegree_eq_sum_univ, Nat.cast_sum, ← Equiv.sum_comp equivV,
        Fintype.sum_option]
      rfl
    have hω_sum : (ω.weightedDegree x.1 : ℤ) =
        ((if h : G.Adj x.1 v₀ then ω.get x.1 v₀ h else 0 : ℕ) : ℤ) +
          ∑ y : W, ((if h : G.Adj x.1 y.1 then ω.get x.1 y.1 h else 0 : ℕ) : ℤ) := by
      rw [EdgeLabeling.weightedDegree_eq_sum_univ, Nat.cast_sum, ← Equiv.sum_comp equivV,
        Fintype.sum_option]
      rfl
    have hterm_none :
        ((if h : G.Adj x.1 v₀ then ω.get x.1 v₀ h else 0 : ℕ) : ℤ) =
          ((if h : G.Adj x.1 v₀ then ω₁.get x.1 v₀ h else 0 : ℕ) : ℤ) := by
      by_cases hadj : G.Adj x.1 v₀
      · rw [dite_eq_left hadj, dite_eq_left hadj, hω_cast]
        dsimp only [ωRawZ]
        rw [dite_eq_right hx_ne, dite_eq_left rfl, add_zero]
      · rw [dite_eq_right hadj, dite_eq_right hadj]
    have hstep1 :
        (∑ y : W, ((if h : G.Adj x.1 y.1 then ω.get x.1 y.1 h else 0 : ℕ) : ℤ)) =
        (∑ y : W, ((if h : G.Adj x.1 y.1 then ω₁.get x.1 y.1 h else 0 : ℕ) : ℤ)) +
          ∑ y : W, if h : H.Adj x y then δ.get x y h + incF x y else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy_ne : y.1 ≠ v₀ := y.2
      by_cases hadj : G.Adj x.1 y.1
      · have hHadj : H.Adj x y := hadj
        rw [dite_eq_left hadj, dite_eq_left hadj, dite_eq_left hHadj, hω_cast]
        dsimp only [ωRawZ]
        rw [dite_eq_right hx_ne, dite_eq_right hy_ne]
      · have hHadj : ¬ H.Adj x y := hadj
        rw [dite_eq_right hadj, dite_eq_right hadj, dite_eq_right hHadj, add_zero]
    have hstep2 :
        (∑ y : W, if h : H.Adj x y then δ.get x y h + incF x y else 0) =
        δ.weightedDegree x + (∑ y ∈ (H.neighborFinset x).attach, incF x y.1) := by
      rw [EdgeLabeling.weightedDegree_def, ← Finset.sum_add_distrib]
      have hsub : H.neighborFinset x ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun y _ hy ↦
        dite_eq_right (mt (H.mem_neighborFinset x y).mpr hy))]
      rw [← Finset.sum_attach (H.neighborFinset x)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact dite_eq_left ((H.mem_neighborFinset x y.1).mp y.2)
    rw [hω_sum, hterm_none, hstep1, hstep2, ← add_assoc, ← add_assoc, ← hω₁_sum]
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · rw [EdgeLabeling.isKWeighting_iff]
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := he
      have hb := hωRawZ_bounds u v hadj
      have hZ := hω_cast u v hadj
      change 1 ≤ ω.get u v hadj ∧ ω.get u v hadj ≤ 4
      omega
  · refine EdgeLabeling.weightedDegree_congr_of_get fun w hw ↦ ?_
    have hZ : (ω.get v₀ w hw : ℤ) = (ω₁.get v₀ w hw : ℤ) := by
      rw [hω_cast]
      simp [ωRawZ]
    exact Int.ofNat.inj hZ
  · intro x hxS
    have h := hω_diff x
    rw [hδ_S x hxS, hincF_sum x] at h
    omega
  · intro x hxT
    have h := hω_diff x
    rw [hδ_T x hxT, hincF_sum x] at h
    omega

/-- Every finite connected simple graph on at least `3` vertices admits a vertex-coloring
`4`-edge-weighting. -/
private theorem hasVertexColoringWeighting_four_of_connected [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.HasVertexColoringWeighting 4 := by
  classical
  obtain ⟨v₀, hH_conn⟩ := hconn.exists_connected_induce_compl_singleton (by omega)
  let W := ({v₀}ᶜ : Set V)
  let H : SimpleGraph W := G.induce ({v₀}ᶜ : Set V)
  obtain ⟨S, T, hmax⟩ := H.exists_isMaxCut
  obtain ⟨r, hr_adj, μ, hμ_v₀_other, hμ_v₀_r, hμ_H_bounds, hμ_H_same, hμ_S_even, hμ_T_odd⟩ :=
    exists_provisional_weighting hconn hcard v₀ hH_conn hmax
  have hμ_parity : ∀ x : W, μ.weightedDegree x.1 % 2 = if x ∈ T then 1 else 0 := by
    intro x
    rcases hmax.1.mem_or_mem x with hxS | hxT
    · have hxnotT : x ∉ T := Finset.disjoint_left.mp hmax.1.1 hxS
      simp only [hxnotT, ↓reduceIte]
      exact Nat.even_iff.mp (hμ_S_even x hxS)
    · simp only [hxT, ↓reduceIte]
      exact Nat.odd_iff.mp (hμ_T_odd x hxT)
  obtain ⟨m, hm_le, enumW, henumW_lt_iff⟩ := exists_neighborhood_first_equiv G v₀
  obtain ⟨ω₁, f_v₀, fN, kN, hω₁_v₀_bounds, hω₁_H_bounds, hω₁_wdeg_v₀, hf_v₀_sep, hfN_proper,
    hfN_eq_add, hω₁_parity, hkN_le⟩ :=
    exists_neighborhood_adjustment hcard v₀ hH_conn hmax r hr_adj μ hμ_v₀_other hμ_v₀_r
      hμ_H_bounds hμ_H_same hμ_parity m hm_le enumW henumW_lt_iff
  let nW := Fintype.card W
  let adjIdx (i j : Fin nW) : Prop := G.Adj (enumW i).1 (enumW j).1
  let sideT (i : Fin nW) : Bool := decide (enumW i ∈ T)
  let baseω₁ (i : Fin nW) : ℕ := ω₁.weightedDegree (enumW i).1
  have hbaseω₁_par : ∀ i : Fin nW, baseω₁ i % 2 = if sideT i then 1 else 0 := by
    intro i
    dsimp only [baseω₁, sideT]
    by_cases h : enumW i ∈ T <;> simp [h, hω₁_parity (enumW i)]
  have hspecAll := greedySeqPair_spec (m := m) baseω₁ adjIdx
    (fun _ _ h ↦ h.symm)
    (fun _ h ↦ G.loopless.irrefl _ h)
    sideT hbaseω₁_par fN kN hfN_eq_add hfN_proper hkN_le
  let fkAll := greedySeqPair m baseω₁ adjIdx fN kN
  let fIdx (i : Fin nW) : ℕ := (fkAll i).1
  let kIdx (i : Fin nW) : ℕ := (fkAll i).2
  have hfk_lt : ∀ i : Fin nW, i.1 < m → fIdx i = fN i ∧ kIdx i = kN i := hspecAll.1
  have hfIdx_eq : ∀ i : Fin nW, fIdx i = ω₁.weightedDegree (enumW i).1 + 2 * kIdx i :=
    hspecAll.2.1
  have hfIdx_proper : ∀ i j : Fin nW, adjIdx i j → fIdx i ≠ fIdx j := hspecAll.2.2.1
  have hkIdx_le : ∀ i : Fin nW,
      kIdx i ≤ (Finset.univ.filter (fun j : Fin nW ↦
        j.1 < i.1 ∧ H.Adj (enumW i) (enumW j) ∧
        decide (enumW i ∈ T) = decide (enumW j ∈ T))).card := hspecAll.2.2.2
  obtain ⟨σ, hσ, hσ_out_S, hσ_in_T⟩ :=
    exists_sameSideOrientation_of_bounds hmax enumW kIdx hkIdx_le
  obtain ⟨ω, hω_K4, hω_v₀_eq, hω_S_eq, hω_T_eq⟩ :=
    exists_final_weighting_of_cutModification v₀ hmax ω₁ hω₁_v₀_bounds hω₁_H_bounds hσ
  have hω_wdeg_v₀ : ω.weightedDegree v₀ = f_v₀ := hω_v₀_eq.trans hω₁_wdeg_v₀
  have hω_wdeg_W : ∀ i : Fin nW, ω.weightedDegree (enumW i).1 = fIdx i := by
    intro i
    rcases hmax.1.mem_or_mem (enumW i) with hiS | hiT
    · have h1 := hω_S_eq (enumW i) hiS
      rw [hσ_out_S i hiS, ← hfIdx_eq i] at h1
      omega
    · have h1 := hω_T_eq (enumW i) hiT
      rw [hσ_in_T i hiT, ← hfIdx_eq i] at h1
      omega
  refine hasVertexColoringWeighting_iff.mpr ⟨ω, hω_K4, ?_⟩
  intro u v hadj
  by_cases hu : u = v₀
  · have hadj' : G.Adj v₀ v := hu ▸ hadj
    have hv : v ≠ v₀ := hadj'.ne'
    let iv := enumW.symm ⟨v, hv⟩
    have hiv_eq : enumW iv = ⟨v, hv⟩ := enumW.apply_symm_apply _
    have hiv_lt : iv.1 < m := (henumW_lt_iff iv).mp (hiv_eq.symm ▸ hadj')
    have hwv : ω.weightedDegree v = fIdx iv := by
      have h := hω_wdeg_W iv; rwa [hiv_eq] at h
    rw [hu, hω_wdeg_v₀, hwv, (hfk_lt iv hiv_lt).1]
    exact hf_v₀_sep iv hiv_lt
  · by_cases hv : v = v₀
    · have hadj' : G.Adj v₀ u := hv ▸ hadj.symm
      let iu := enumW.symm ⟨u, hu⟩
      have hiu_eq : enumW iu = ⟨u, hu⟩ := enumW.apply_symm_apply _
      have hiu_lt : iu.1 < m := (henumW_lt_iff iu).mp (hiu_eq.symm ▸ hadj')
      have hwu : ω.weightedDegree u = fIdx iu := by
        have h := hω_wdeg_W iu; rwa [hiu_eq] at h
      rw [hv, hwu, hω_wdeg_v₀, (hfk_lt iu hiu_lt).1]
      exact (hf_v₀_sep iu hiu_lt).symm
    · let iu := enumW.symm ⟨u, hu⟩
      let iv := enumW.symm ⟨v, hv⟩
      have hiu_eq : enumW iu = ⟨u, hu⟩ := enumW.apply_symm_apply _
      have hiv_eq : enumW iv = ⟨v, hv⟩ := enumW.apply_symm_apply _
      have hadj_idx : adjIdx iu iv := by
        dsimp only [adjIdx]; rw [hiu_eq, hiv_eq]; exact hadj
      have hwu : ω.weightedDegree u = fIdx iu := by
        have h := hω_wdeg_W iu; rwa [hiu_eq] at h
      have hwv : ω.weightedDegree v = fIdx iv := by
        have h := hω_wdeg_W iv; rwa [hiv_eq] at h
      rw [hwu, hwv]
      exact hfIdx_proper iu iv hadj_idx

end ConnectedCase

end FourEdgeWeighting

/-! ### 5. Headline Theorems -/

section MainTheorem

variable {V : Type*}

/-- **Keusch's 4-edge-weighting theorem** (`HasVertexColoringWeighting` form): every finite simple
graph without a connected component isomorphic to $K_2$ admits a vertex-coloring
$4$-edge-weighting. -/
theorem hasVertexColoringWeighting_four (G : SimpleGraph V) [Finite V]
    (hno : G.HasNoIsolatedEdge) :
    G.HasVertexColoringWeighting 4 :=
  G.hasVertexColoringWeighting_of_forall_connected_ge_three hno fun H _ hconn h3 ↦
    FourEdgeWeighting.hasVertexColoringWeighting_four_of_connected H hconn h3

/-- **Keusch's 4-edge-weighting theorem** (explicit `EdgeLabeling` form): for every finite simple
graph `G` without a connected component isomorphic to $K_2$, there exists an edge weighting
`ω : G.EdgeLabeling ℕ` taking values in `{1, 2, 3, 4}` such that any two adjacent vertices have
distinct weighted degrees. -/
theorem exists_fourEdgeWeighting (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hno : G.HasNoIsolatedEdge) :
    ∃ ω : G.EdgeLabeling ℕ,
      (∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ 4) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v := by
  simpa only [hasVertexColoringWeighting_iff, EdgeLabeling.isKWeighting_iff,
    EdgeLabeling.isVertexColoring_iff] using hasVertexColoringWeighting_four G hno

/-- Necessary and sufficient characterization: a finite simple graph admits a vertex-coloring
$4$-edge-weighting if and only if it has no connected component isomorphic to $K_2$. -/
theorem hasVertexColoringWeighting_four_iff_hasNoIsolatedEdge (G : SimpleGraph V) [Finite V] :
    G.HasVertexColoringWeighting 4 ↔ G.HasNoIsolatedEdge :=
  ⟨HasVertexColoringWeighting.hasNoIsolatedEdge, hasVertexColoringWeighting_four G⟩

end MainTheorem

/-! ### 6. Intended-Domain Witnesses & Sharpness -/

section Witnesses

/-- Concrete non-degenerate intended-domain witness on the sparse 5-cycle `cycleGraph 5`:
it is neither edgeless nor complete, has no isolated edge, admits no vertex-coloring
`2`-edge-weighting (showing `4` cannot be lowered to `2`), and satisfies both
`Papers.arxiv_2202_02788.hasVertexColoringWeighting_four` and
`Papers.arxiv_2202_02788.exists_fourEdgeWeighting`. -/
theorem cycleGraph_five_fourEdgeWeighting_witness :
    let G := cycleGraph 5
    G ≠ ⊥ ∧ G ≠ ⊤ ∧
    G.HasNoIsolatedEdge ∧
    ¬ G.HasVertexColoringWeighting 2 ∧
    G.HasVertexColoringWeighting 4 ∧
    ∃ ω : G.EdgeLabeling ℕ,
      (∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ 4) ∧
      ∀ ⦃u v : Fin 5⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v := by
  intro G
  have hne_bot : G ≠ ⊥ := fun h ↦ by
    simpa [h] using (by decide : G.Adj 0 1)
  have hne_top : G ≠ ⊤ := cycleGraph_eq_top_iff.not.mpr (by omega)
  have hno : G.HasNoIsolatedEdge := hasNoIsolatedEdge_cycleGraph (by omega)
  have hnot2 : ¬ G.HasVertexColoringWeighting 2 :=
    not_hasVertexColoringWeighting_cycleGraph_two_of_not_dvd (by omega) (by decide)
  exact ⟨hne_bot, hne_top, hno, hnot2,
    hasVertexColoringWeighting_four G hno, exists_fourEdgeWeighting G hno⟩

/-- Concrete disconnected intended-domain witness on `cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))`
(a $C_5$ component together with an isolated vertex): the graph is disconnected, neither edgeless
nor complete, has no isolated edge, admits no vertex-coloring `2`-edge-weighting, and admits a
vertex-coloring `4`-edge-weighting via
`Papers.arxiv_2202_02788.hasVertexColoringWeighting_four`. -/
theorem cycleGraph_five_sum_bot_witness :
    let G := cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))
    ¬ G.Connected ∧ G ≠ ⊥ ∧ G ≠ ⊤ ∧
    G.HasNoIsolatedEdge ∧
    ¬ G.HasVertexColoringWeighting 2 ∧
    G.HasVertexColoringWeighting 4 := by
  classical
  intro G
  have hnot_conn : ¬ G.Connected := not_connected_sum
  have hne_bot : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj (.inl 0) (.inl 1) := sum_adj_inl.mpr (by decide)
    rw [h] at hadj; exact hadj
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have : G.Adj (.inl 0) (.inr 0) := h ▸ by simp
    simp [G] at this
  have hno : G.HasNoIsolatedEdge := by
    rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
    rintro (u | u) (v | v) huv
    · rw [sum_adj_inl] at huv
      rcases (hasNoIsolatedEdge_iff_forall_adj_exists_other_adj _).mp
          (hasNoIsolatedEdge_cycleGraph (n := 5) (by omega)) u v huv with
        ⟨w, hne, hadj⟩ | ⟨w, hne, hadj⟩
      · exact Or.inl ⟨.inl w, by simpa using hne, sum_adj_inl.mpr hadj⟩
      · exact Or.inr ⟨.inl w, by simpa using hne, sum_adj_inl.mpr hadj⟩
    all_goals simp [G] at huv
  have hnot2 : ¬ G.HasVertexColoringWeighting 2 := by
    intro h2
    obtain ⟨ω, hω2, hωc⟩ := hasVertexColoringWeighting_iff.mp h2
    let ω' : (cycleGraph 5).EdgeLabeling ℕ := ω.pullback Embedding.sumInl.toHom
    have hω'2 : ω'.IsKWeighting 2 := fun e ↦ hω2 _
    have hwdeg_eq : ∀ v : Fin 5, ω'.weightedDegree v = ω.weightedDegree (.inl v) := fun v ↦ by
      rw [EdgeLabeling.weightedDegree_eq_sum_univ, EdgeLabeling.weightedDegree_eq_sum_univ,
        Fintype.sum_sum_type]
      have hzero : (∑ w : Fin 1,
          if h : G.Adj (.inl v) (.inr w) then ω.get (.inl v) (.inr w) h else 0) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ dite_eq_right (by simp [G])
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hadj : (cycleGraph 5).Adj v w
      · rw [dite_eq_left hadj, dite_eq_left (sum_adj_inl.mpr hadj)]
        exact EdgeLabeling.get_pullback v w hadj
      · rw [dite_eq_right hadj, dite_eq_right (by simpa [G] using hadj)]
    have hω'c : ω'.IsVertexColoring := fun u v huv ↦ by
      rw [hwdeg_eq u, hwdeg_eq v]
      exact hωc (sum_adj_inl.mpr huv)
    exact not_hasVertexColoringWeighting_cycleGraph_two_of_not_dvd (n := 5) (by omega)
      (by decide) (hasVertexColoringWeighting_iff.mpr ⟨ω', hω'2, hω'c⟩)
  exact ⟨hnot_conn, hne_bot, hne_top, hno, hnot2, hasVertexColoringWeighting_four G hno⟩

/-- Concrete sharpness counterexample on `(⊤ : SimpleGraph (Fin 2)) ⊕g cycleGraph 5`: although
the graph is neither edgeless nor complete, the $K_2$ component violates
`SimpleGraph.HasNoIsolatedEdge` and hence obstructs `SimpleGraph.HasVertexColoringWeighting 4`
via `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four_iff_hasNoIsolatedEdge`. -/
theorem top_fin_two_sum_cycleGraph_five_not_fourEdgeWeighting :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g cycleGraph 5
    G ≠ ⊥ ∧ G ≠ ⊤ ∧
    ¬ G.HasNoIsolatedEdge ∧
    ¬ G.HasVertexColoringWeighting 4 := by
  intro G
  have hne_bot : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj (.inl 0) (.inl 1) := sum_adj_inl.mpr (by decide)
    rw [h] at hadj; exact hadj
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have : G.Adj (.inl 0) (.inr 0) := h ▸ by simp
    simp [G] at this
  have hno : ¬ G.HasNoIsolatedEdge := by
    rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
    push Not
    refine ⟨.inl 0, .inl 1, sum_adj_inl.mpr (by decide), ?_, ?_⟩
    all_goals
      rintro (w | w) hne hadj
      · rw [sum_adj_inl] at hadj; fin_cases w <;> simp_all
      · simp [G] at hadj
  exact ⟨hne_bot, hne_top, hno,
    (hasVertexColoringWeighting_four_iff_hasNoIsolatedEdge G).not.mpr hno⟩

end Witnesses

end Papers.arxiv_2202_02788
