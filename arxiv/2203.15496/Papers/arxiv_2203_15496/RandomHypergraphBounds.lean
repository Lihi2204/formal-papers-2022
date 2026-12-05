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

public import Papers.arxiv_2203_15496.OrderedEmbeddings

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Lemma 7, Local Ball Tail Bound, and Size-Bias Transfer (`arXiv:2203.15496`)

This module proves the three probabilistic ingredients for the `k ≥ 3` subcritical proof of
Theorem 2 (`\label{theo:subcriti}`, Section 4.3 of `arXiv:2203.15496`), unconditionally under
standard Lean axioms:

- **Lemma 7 (`\label{lem:I}`, Molloy 2005 Lemma 3)**: `molloy_peeling_level_bounded`, proving
  that for `k ≥ 3`, `0 < λ < peelabilityThreshold k`, and `ε > 0`, there exist `R, n₀` such that
  a uniformly random vertex of `H^k_{n, ⌊λn⌋}` has peeling level at most `R` with probability at
  least `1 - ε` for all `n ≥ n₀`.
- **Uniform local ball size tail bound** (`ball_card_tail_le`):
  `E[|B_H(v, R)|] ≤ ∑_{r=0}^R (k(k-1)λ)^r`, giving uniform Markov control `P(|B_H(v, R)| > s) ≤ ε`.
- **Cauchy–Schwarz degree-bias transfer** (`prob_randomEdgeVertex_le_sqrt`): controls the
  probability of any vertex event under a uniformly random `(H, e ∈ H.edges, v ∈ e)` by
  `√(n / (kM) + 1) * √(P_{(H, v)}(A))`.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

/-! ### Exact subtree matching, disjointness, peeling, and Lemma 7 -/

section MolloyLemma

/-- Exact local subtree match in `H` rooted at `u` avoiding parent edge set `E_par`. -/
def MatchesSubtree {k D n : ℕ} (H : TauCeti.UniformHypergraph k (Fin n)) (u : Fin n)
    (E_par : Finset (Finset (Fin n))) {r : ℕ} (T : BoundedHypertree k D r)
    (φ : RawEmb n T) : Prop :=
  embEdges u φ ⊆ H.edges ∧
  Disjoint (embEdges u φ) E_par ∧
  ∀ e ∈ H.edges, e ∉ E_par → (e ∩ embInnerVerts u φ).Nonempty → e ∈ embEdges u φ

/-- Exact root neighborhood match `MatchesTree H u T φ` (`E_par = ∅`). -/
def MatchesTree {k D n r : ℕ} (H : TauCeti.UniformHypergraph k (Fin n)) (u : Fin n)
    (T : BoundedHypertree k D r) (φ : RawEmb n T) : Prop :=
  MatchesSubtree H u ∅ T φ

/-- Under `MatchesSubtree H u E_par (.node d ch) (.node vs sub)`, the non-parent edges of `H`
incident to `u` are precisely the `d` immediate child edges. -/
private lemma matchesSubtree_child_edges_eq {k D n r : ℕ} {hk : 2 ≤ k}
    {H : TauCeti.UniformHypergraph k (Fin n)} {u : Fin n} {E_par : Finset (Finset (Fin n))}
    {U : Finset (Fin n)} {d : Fin (D + 1)} {ch : Fin d.1 → Fin (k - 1) → BoundedHypertree k D r}
    {vs : Fin d.1 → Fin (k - 1) → Fin n}
    {sub : ∀ i j, RawEmb n (ch i j)}
    (hval : IsValidEmb hk U (.node vs sub)) (huU : u ∉ U)
    (hM : MatchesSubtree H u E_par (.node d ch) (.node vs sub)) :
    H.edges.filter (fun e ↦ e ∉ E_par ∧ u ∈ e) =
      Finset.univ.image fun i : Fin d.1 ↦ insert u (Finset.univ.image fun j ↦ vs i j) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨heH, he_npar, hu_e⟩
    have hu_in : u ∈ embInnerVerts u (.node vs sub) := Finset.mem_insert_self u _
    have he_emb : e ∈ embEdges u (.node vs sub) :=
      hM.2.2 e heH he_npar ⟨u, Finset.mem_inter.mpr ⟨hu_e, hu_in⟩⟩
    rw [mem_embEdges_node_iff] at he_emb
    rcases he_emb with ⟨i, rfl⟩ | ⟨i, j, he'⟩
    · exact ⟨i, rfl⟩
    · exfalso
      have hu_sub := edge_subset_insert_used_of_mem_embEdges he' hu_e
      rw [Finset.mem_insert] at hu_sub
      rcases hu_sub with heq | hu'
      · exact huU (heq ▸ hval.1.1 i j)
      · exact huU (Finset.sdiff_subset (embUsedVerts_subset_of_valid (hval.2.1 i j) hu'))
  · rintro ⟨i, rfl⟩
    have he_emb : insert u (Finset.univ.image fun j ↦ vs i j) ∈ embEdges u (.node vs sub) := by
      apply Finset.mem_union_left
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact ⟨hM.1 he_emb, Finset.disjoint_left.mp hM.2.1 he_emb, Finset.mem_insert_self u _⟩

/-- Passing `MatchesSubtree` down from a node to any child `(i, j)` with parent set `{e_i}`. -/
private lemma matchesSubtree_child {k D n r : ℕ} {hk : 2 ≤ k}
    {H : TauCeti.UniformHypergraph k (Fin n)} {u : Fin n} {E_par : Finset (Finset (Fin n))}
    {U : Finset (Fin n)} {d : Fin (D + 1)} {ch : Fin d.1 → Fin (k - 1) → BoundedHypertree k D r}
    {vs : Fin d.1 → Fin (k - 1) → Fin n}
    {sub : ∀ i j, RawEmb n (ch i j)}
    (hval : IsValidEmb hk U (.node vs sub)) (huU : u ∉ U)
    (hpar_disj : ∀ e ∈ E_par, Disjoint e U)
    (hM : MatchesSubtree H u E_par (.node d ch) (.node vs sub))
    (i : Fin d.1) (j : Fin (k - 1)) :
    let e_i := insert u (Finset.univ.image fun j' : Fin (k - 1) ↦ vs i j')
    MatchesSubtree H (vs i j) {e_i} (ch i j) (sub i j) ∧
      ∀ e ∈ ({e_i} : Finset (Finset (Fin n))), Disjoint e (U \ immVerts vs) := by
  intro e_i
  have hsub_edges : embEdges (vs i j) (sub i j) ⊆ embEdges u (.node vs sub) := by
    intro e he
    apply Finset.mem_union_right
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, j, he⟩
  have he_i_disj : Disjoint e_i (U \ immVerts vs) := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    rw [Finset.mem_sdiff] at hxU
    simp only [e_i, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨j', rfl⟩
    · exact huU hxU.1
    · exact hxU.2 (mem_immVerts_of_idx vs i j')
  have hbox_disj : ∀ p₁ p₂ : Fin d.1 × Fin (k - 1), p₁ ≠ p₂ →
      Disjoint (insert (vs p₁.1 p₁.2) (embUsedVerts (sub p₁.1 p₁.2)))
        (insert (vs p₂.1 p₂.2) (embUsedVerts (sub p₂.1 p₂.2))) := by
    intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_insert] at hx1 hx2
    have hmem_imm : ∀ p : Fin d.1 × Fin (k - 1), vs p.1 p.2 ∈ immVerts vs := fun p ↦
      mem_immVerts_of_idx vs p.1 p.2
    rcases hx1 with rfl | hx1 <;> rcases hx2 with hx2 | hx2
    · exact hne (hval.1.2.1 hx2)
    · exact (Finset.mem_sdiff.mp (embUsedVerts_subset_of_valid (hval.2.1 p₂.1 p₂.2) hx2)).2
        (hmem_imm p₁)
    · subst hx2
      exact (Finset.mem_sdiff.mp (embUsedVerts_subset_of_valid (hval.2.1 p₁.1 p₁.2) hx1)).2
        (hmem_imm p₂)
    · exact Finset.disjoint_left.mp (hval.2.2 p₁ p₂ hne) hx1 hx2
  refine ⟨⟨hsub_edges.trans hM.1, ?_, ?_⟩, fun e he ↦ by
    rw [Finset.mem_singleton.mp he]; exact he_i_disj⟩
  · rw [Finset.disjoint_singleton_right]
    intro hmem
    have hu_in := edge_subset_insert_used_of_mem_embEdges hmem (Finset.mem_insert_self u _)
    rw [Finset.mem_insert] at hu_in
    rcases hu_in with heq | hu'
    · exact huU (heq ▸ hval.1.1 i j)
    · exact huU (Finset.sdiff_subset (embUsedVerts_subset_of_valid (hval.2.1 i j) hu'))
  · intro e heH he_ne hne
    rw [Finset.mem_singleton] at he_ne
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_inter] at hw
    have hw_box : w ∈ insert (vs i j) (embUsedVerts (sub i j)) :=
      embInnerVerts_subset_insert_used (vs i j) (sub i j) hw.2
    have hw_U : w ∈ U := by
      rw [Finset.mem_insert] at hw_box
      rcases hw_box with rfl | hw'
      · exact hval.1.1 i j
      · exact Finset.sdiff_subset (embUsedVerts_subset_of_valid (hval.2.1 i j) hw')
    have he_npar : e ∉ E_par := fun hpar ↦ Finset.disjoint_left.mp (hpar_disj e hpar) hw.1 hw_U
    have hw_in_u : w ∈ embInnerVerts u (.node vs sub) := by
      apply Finset.mem_insert_of_mem
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, j, hw.2⟩
    have he_emb : e ∈ embEdges u (.node vs sub) :=
      hM.2.2 e heH he_npar ⟨w, Finset.mem_inter.mpr ⟨hw.1, hw_in_u⟩⟩
    rw [mem_embEdges_node_iff] at he_emb
    rcases he_emb with ⟨i', rfl⟩ | ⟨i', j', he'⟩
    · exfalso
      by_cases hi : i' = i
      · subst hi; exact he_ne rfl
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
        rcases hw.1 with rfl | ⟨j', hj'⟩
        · exact huU hw_U
        · subst hj'
          rw [Finset.mem_insert] at hw_box
          rcases hw_box with heq | hw'
          · exact hi (Prod.mk.inj (hval.1.2.1 heq)).1
          · exact (Finset.mem_sdiff.mp (embUsedVerts_subset_of_valid (hval.2.1 i j) hw')).2
              (mem_immVerts_of_idx vs i' j')
    · by_cases hp : (i', j') = (i, j)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact he'
      · exfalso
        exact Finset.disjoint_left.mp (hbox_disj (i', j') (i, j) hp)
          (edge_subset_insert_used_of_mem_embEdges he' hw.1) hw_box

/-- **Pairwise disjointness of exact subtree matches** across all `(T, φ)` of depth `r`. -/
private lemma matchesSubtree_unique {k D n : ℕ} {hk : 2 ≤ k}
    {H : TauCeti.UniformHypergraph k (Fin n)} :
    ∀ {r : ℕ} {u : Fin n} {E_par : Finset (Finset (Fin n))} {U₁ U₂ : Finset (Fin n)}
      {T₁ T₂ : BoundedHypertree k D r} {φ₁ : RawEmb n T₁} {φ₂ : RawEmb n T₂},
      IsValidEmb hk U₁ φ₁ → IsValidEmb hk U₂ φ₂ → u ∉ U₁ → u ∉ U₂ →
      (∀ e ∈ E_par, Disjoint e U₁ ∧ Disjoint e U₂) →
      MatchesSubtree H u E_par T₁ φ₁ → MatchesSubtree H u E_par T₂ φ₂ →
      (⟨T₁, φ₁⟩ : Σ T : BoundedHypertree k D r, RawEmb n T) = ⟨T₂, φ₂⟩
  | 0, _, _, _, _, .leaf, .leaf, .leaf, .leaf, _, _, _, _, _, _, _ => rfl
  | r + 1, u, E_par, U₁, U₂, .node d₁ ch₁, .node d₂ ch₂, .node vs₁ sub₁, .node vs₂ sub₂,
      hval₁, hval₂, hu₁, hu₂, hpar, hM₁, hM₂ => by
    have hE1 := matchesSubtree_child_edges_eq hval₁ hu₁ hM₁
    have hE2 := matchesSubtree_child_edges_eq hval₂ hu₂ hM₂
    have hEeq : (Finset.univ.image fun i : Fin d₁.1 ↦
          insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs₁ i j)) =
        (Finset.univ.image fun i : Fin d₂.1 ↦
          insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs₂ i j)) := hE1.symm.trans hE2
    have hinj1 : Function.Injective
        (fun i : Fin d₁.1 ↦ insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs₁ i j)) := by
      intro i₁ i₂ heq
      dsimp only at heq
      have h0 : vs₁ i₁ ⟨0, by omega⟩ ∈
          insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs₁ i₂ j) := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h0
      rcases h0 with h0 | ⟨j₂, hj₂⟩
      · exact False.elim (hu₁ (h0 ▸ hval₁.1.1 i₁ ⟨0, by omega⟩))
      · exact (Prod.mk.inj (hval₁.1.2.1 hj₂.symm)).1
    have hinj2 : Function.Injective
        (fun i : Fin d₂.1 ↦ insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs₂ i j)) := by
      intro i₁ i₂ heq
      dsimp only at heq
      have h0 : vs₂ i₁ ⟨0, by omega⟩ ∈
          insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs₂ i₂ j) := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h0
      rcases h0 with h0 | ⟨j₂, hj₂⟩
      · exact False.elim (hu₂ (h0 ▸ hval₂.1.1 i₁ ⟨0, by omega⟩))
      · exact (Prod.mk.inj (hval₂.1.2.1 hj₂.symm)).1
    have hd_eq : d₁ = d₂ := by
      have hc := congrArg Finset.card hEeq
      rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
      exact Fin.ext hc
    subst hd_eq
    -- Erase `u` from both sets of edges to recover the unordered family of `(k - 1)`-sets.
    have hrows_eq : (Finset.univ.image fun i : Fin d₁.1 ↦
          Finset.univ.image fun j : Fin (k - 1) ↦ vs₁ i j) =
        (Finset.univ.image fun i : Fin d₁.1 ↦
          Finset.univ.image fun j : Fin (k - 1) ↦ vs₂ i j) := by
      have her := congrArg (Finset.image fun e : Finset (Fin n) ↦ e.erase u) hEeq
      rw [Finset.image_image, Finset.image_image] at her
      have hclean1 : ∀ i : Fin d₁.1,
          (insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs₁ i j)).erase u =
          Finset.univ.image fun j : Fin (k - 1) ↦ vs₁ i j := fun i ↦
        Finset.erase_insert (by
          intro hm; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
          obtain ⟨j, hj⟩ := hm; exact hu₁ (hj ▸ hval₁.1.1 i j))
      have hclean2 : ∀ i : Fin d₁.1,
          (insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs₂ i j)).erase u =
          Finset.univ.image fun j : Fin (k - 1) ↦ vs₂ i j := fun i ↦
        Finset.erase_insert (by
          intro hm; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
          obtain ⟨j, hj⟩ := hm; exact hu₂ (hj ▸ hval₂.1.1 i j))
      simpa [Function.comp_def, hclean1, hclean2] using her
    -- Minimum element of row `i` is `vs i 0` (by `StrictMono (vs i)`).
    have hmin_eq : (fun i : Fin d₁.1 ↦ vs₁ i ⟨0, by omega⟩) =
        (fun i : Fin d₁.1 ↦ vs₂ i ⟨0, by omega⟩) := by
      refine strictMono_eq_of_image_eq hval₁.1.2.2.2 hval₂.1.2.2.2 ?_
      have hmin_of : ∀ (vs : Fin d₁.1 → Fin (k - 1) → Fin n), (∀ i, StrictMono (vs i)) →
          ∀ i : Fin d₁.1, (Finset.univ.image (vs i)).min'
            ⟨vs i ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ =
            vs i ⟨0, by omega⟩ := fun vs hsm i ↦ by
        refine le_antisymm
          (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          (Finset.le_min' _ _ _ fun x hx ↦ ?_)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hsm i).monotone (Nat.zero_le j.1)
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : (Finset.univ.image (vs₁ i)) ∈
            (Finset.univ.image fun i' : Fin d₁.1 ↦ Finset.univ.image (vs₂ i')) :=
          hrows_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hmem
        refine ⟨i₂, ?_⟩
        rw [← hmin_of vs₁ hval₁.1.2.2.1 i, ← hmin_of vs₂ hval₂.1.2.2.1 i₂]
        simp_rw [hi₂]
      · rintro ⟨i, rfl⟩
        have hmem : (Finset.univ.image (vs₂ i)) ∈
            (Finset.univ.image fun i' : Fin d₁.1 ↦ Finset.univ.image (vs₁ i')) :=
          hrows_eq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hmem
        refine ⟨i₁, ?_⟩
        rw [← hmin_of vs₁ hval₁.1.2.2.1 i₁, ← hmin_of vs₂ hval₂.1.2.2.1 i]
        simp_rw [hi₁]
    have hvs_eq : vs₁ = vs₂ := by
      funext i
      refine strictMono_eq_of_image_eq (hval₁.1.2.2.1 i) (hval₂.1.2.2.1 i) ?_
      have hmem : (Finset.univ.image (vs₁ i)) ∈
          (Finset.univ.image fun i' : Fin d₁.1 ↦ Finset.univ.image (vs₂ i')) :=
        hrows_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hmem
      have h0_mem : vs₁ i ⟨0, by omega⟩ ∈ Finset.univ.image (vs₂ i₂) :=
        hi₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [congrFun hmin_eq i] at h0_mem
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp h0_mem
      have hi_eq : i₂ = i := (Prod.mk.inj (hval₂.1.2.1 hj₂)).1
      subst hi_eq
      exact hi₂.symm
    subst hvs_eq
    have hch_sub : ∀ i j,
        (⟨ch₁ i j, sub₁ i j⟩ : Σ T : BoundedHypertree k D r, RawEmb n T) = ⟨ch₂ i j, sub₂ i j⟩ := by
      intro i j
      have hc1 := matchesSubtree_child hval₁ hu₁ (fun e he ↦ (hpar e he).1) hM₁ i j
      have hc2 := matchesSubtree_child hval₂ hu₂ (fun e he ↦ (hpar e he).2) hM₂ i j
      have hv_not1 : vs₁ i j ∉ U₁ \ immVerts vs₁ := fun hm ↦
        (Finset.mem_sdiff.mp hm).2 (mem_immVerts_of_idx vs₁ i j)
      have hv_not2 : vs₁ i j ∉ U₂ \ immVerts vs₁ := fun hm ↦
        (Finset.mem_sdiff.mp hm).2 (mem_immVerts_of_idx vs₁ i j)
      exact matchesSubtree_unique (hval₁.2.1 i j) (hval₂.2.1 i j) hv_not1 hv_not2
        (fun e he ↦ ⟨hc1.2 e he, hc2.2 e he⟩) hc1.1 hc2.1
    have hch_eq : ch₁ = ch₂ := by
      funext i j; exact congrArg Sigma.fst (hch_sub i j)
    subst hch_eq
    have hsub_eq : sub₁ = sub₂ := by
      funext i j
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hch_sub i j)).2
    subst hsub_eq
    rfl

/-- Exact count of `H ∈ erHypergraphs k n m` matching `(T, φ)` at root `u`:
`((n - bhtInner T).choose k).choose (m - bhtEdges T)`. -/
private lemma card_erHypergraphs_matchesTree {k D n m r : ℕ} {hk : 2 ≤ k} {u : Fin n}
    {T : BoundedHypertree k D r} {φ : RawEmb n T}
    (hval : IsValidEmb hk (Finset.univ.erase u) φ) (hm : bhtEdges T ≤ m) :
    (@Finset.filter _ (fun H ↦ MatchesTree H u T φ) (Classical.decPred _)
      (erHypergraphs k n m)).card = ((n - bhtInner T).choose k).choose (m - bhtEdges T) := by
  classical
  have hcards := validEmb_cards hval (Finset.notMem_erase u Finset.univ)
  let P_out : Finset (Finset (Finset (Fin n))) :=
    (((embInnerVerts u φ)ᶜ : Finset (Fin n)).powersetCard k).powersetCard (m - bhtEdges T)
  have hP_card : P_out.card = ((n - bhtInner T).choose k).choose (m - bhtEdges T) := by
    dsimp only [P_out]
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      hcards.2.1]
  rw [← hP_card]
  refine Finset.card_bij
    (fun H _ ↦ H.edges \ embEdges u φ)
    (fun H hH ↦ ?_)
    (fun H₁ h1 H₂ h2 heq ↦ ?_)
    (fun E_out hE_out ↦ ?_)
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hH
    have hcardH : H.edges.card = m := mem_erHypergraphs_iff.mp hH.1
    rw [Finset.mem_powersetCard]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · rw [Finset.mem_sdiff] at he
      rw [Finset.mem_powersetCard]
      refine ⟨fun v hv ↦ ?_, H.edge_card e he.1⟩
      rw [Finset.mem_compl]
      intro hv_in
      exact he.2 (hH.2.2.2 e he.1 (Finset.notMem_empty e) ⟨v, Finset.mem_inter.mpr ⟨hv, hv_in⟩⟩)
    · rw [Finset.card_sdiff_of_subset hH.2.1, hcardH, hcards.2.2.1]
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at h1 h2
    have he1 : H₁.edges = (H₁.edges \ embEdges u φ) ∪ embEdges u φ :=
      (Finset.sdiff_union_of_subset h1.2.1).symm
    have he2 : H₂.edges = (H₂.edges \ embEdges u φ) ∪ embEdges u φ :=
      (Finset.sdiff_union_of_subset h2.2.1).symm
    have hedges : H₁.edges = H₂.edges :=
      he1.trans ((congrArg (· ∪ embEdges u φ) heq).trans he2.symm)
    cases H₁; cases H₂
    simp only at hedges; congr 1
  · rw [Finset.mem_powersetCard] at hE_out
    have hdisj : Disjoint E_out (embEdges u φ) := by
      rw [Finset.disjoint_left]
      intro e he_out he_T
      have he_sub_c : e ⊆ (embInnerVerts u φ)ᶜ := (Finset.mem_powersetCard.mp (hE_out.1 he_out)).1
      obtain ⟨w, hw⟩ := hcards.2.2.2.2 e he_T
      rw [Finset.mem_inter] at hw
      exact Finset.mem_compl.mp (he_sub_c hw.1) hw.2
    let H : TauCeti.UniformHypergraph k (Fin n) :=
      ⟨E_out ∪ embEdges u φ, fun e he ↦ by
        rcases Finset.mem_union.mp he with h1 | h2
        · exact (Finset.mem_powersetCard.mp (hE_out.1 h1)).2
        · exact hcards.2.2.2.1 e h2⟩
    refine ⟨H, ?_, ?_⟩
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_erHypergraphs_iff]
      refine ⟨?_, Finset.subset_union_right, Finset.disjoint_empty_right _, fun e he _ hne ↦ ?_⟩
      · dsimp only [H]
        rw [Finset.card_union_of_disjoint hdisj, hE_out.2, hcards.2.2.1]; omega
      · dsimp only [H] at he
        rcases Finset.mem_union.mp he with h1 | h2
        · exfalso
          obtain ⟨v, hv⟩ := hne; rw [Finset.mem_inter] at hv
          exact Finset.mem_compl.mp ((Finset.mem_powersetCard.mp (hE_out.1 h1)).1 hv.1) hv.2
        · exact h2
    · dsimp only [H]; exact Finset.union_sdiff_cancel_right hdisj

/-- **Deterministic peeling implication**: if `(H, u)` matches a dying hypertree `T` of depth `r`
with at most one parent edge `E_par`, then `u` is peeled within the first `r` rounds. -/
private lemma not_mem_markedPeelIter_of_matchesSubtree {k D n : ℕ} {hk : 2 ≤ k}
    {H : TauCeti.UniformHypergraph k (Fin n)} :
    ∀ {r : ℕ} {u : Fin n} {E_par : Finset (Finset (Fin n))} {U : Finset (Fin n)}
      {T : BoundedHypertree k D r} {φ : RawEmb n T},
      IsValidEmb hk U φ → u ∉ U →
      E_par.card ≤ 1 → (∀ e ∈ E_par, Disjoint e U) →
      MatchesSubtree H u E_par T φ → bhtSurvives T = false →
      u ∉ (markedPeelIter (uniformHypergraphToMulti H) ∅ r).verts
  | 0, _, _, _, .leaf, .leaf, _, _, _, _, _, hdie => by simp [bhtSurvives] at hdie
  | r + 1, u, E_par, U, .node d ch, .node vs sub, hval, huU, hEpar_c, hpar_disj, hM, hdie => by
    have hdie' : ∀ i : Fin d.1, ∃ j : Fin (k - 1), bhtSurvives (ch i j) = false := by
      change decide (∃ i : Fin d.1, ∀ j : Fin (k - 1), bhtSurvives (ch i j) = true) = false at hdie
      have hnot := of_decide_eq_false hdie
      push Not at hnot
      intro i
      obtain ⟨j, hj⟩ := hnot i
      cases h : bhtSurvives (ch i j)
      · exact ⟨j, h⟩
      · exact absurd h hj
    intro hu_surv
    rw [markedPeelIter_succ, mem_markedPeelStep_verts_iff] at hu_surv
    have hdeg2 : 2 ≤ (markedPeelIter (uniformHypergraphToMulti H) ∅ r).degree u := by
      rcases hu_surv.2 with h0 | h2
      · simp at h0
      · exact h2
    have hsub_inc : (markedPeelIter (uniformHypergraphToMulti H) ∅ r).incEdges u ⊆ E_par := by
      intro e he_inc
      have hsubH := isSubhypergraph_markedPeelIter (uniformHypergraphToMulti H) ∅ r
      have he_r : e ∈ (markedPeelIter (uniformHypergraphToMulti H) ∅ r).edges :=
        (MultiHypergraph.mem_incEdges_iff.mp he_inc).1
      have hu_er : u ∈ (markedPeelIter (uniformHypergraphToMulti H) ∅ r).inc e :=
        (MultiHypergraph.mem_incEdges_iff.mp he_inc).2
      have heH : e ∈ H.edges := (uniformHypergraphToMulti_edges H) ▸ (hsubH.2.1 he_r)
      have hinc_eq : (markedPeelIter (uniformHypergraphToMulti H) ∅ r).inc e = e := by
        rw [hsubH.2.2 he_r, uniformHypergraphToMulti_inc_of_mem H heH]
      have hu_e : u ∈ e := hinc_eq ▸ hu_er
      by_contra he_npar
      have he_in_filt : e ∈ H.edges.filter (fun e' ↦ e' ∉ E_par ∧ u ∈ e') :=
        Finset.mem_filter.mpr ⟨heH, he_npar, hu_e⟩
      rw [matchesSubtree_child_edges_eq hval huU hM] at he_in_filt
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he_in_filt
      obtain ⟨j, hj_die⟩ := hdie' i
      have hch := matchesSubtree_child hval huU hpar_disj hM i j
      have hv_notU : vs i j ∉ U \ immVerts vs := fun hm ↦
        (Finset.mem_sdiff.mp hm).2 (mem_immVerts_of_idx vs i j)
      have hv_peeled := not_mem_markedPeelIter_of_matchesSubtree (hval.2.1 i j) hv_notU
        (by simp) hch.2 hch.1 hj_die
      have hv_in_e : vs i j ∈ (markedPeelIter (uniformHypergraphToMulti H) ∅ r).inc
          (insert u (Finset.univ.image fun j' ↦ vs i j')) := by
        rw [hinc_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact hv_peeled
        ((markedPeelIter (uniformHypergraphToMulti H) ∅ r).inc_subset_verts he_r hv_in_e)
    have hle : (markedPeelIter (uniformHypergraphToMulti H) ∅ r).degree u ≤ E_par.card :=
      Finset.card_le_card hsub_inc
    omega

/-- If `v ∉ (markedPeelIter H ∅ R).verts` and `v ∈ H.verts`, then `v` has peeling level `< R`. -/
private lemma exists_peelLevel_lt_of_notMem {V E : Type*} {H : MultiHypergraph V E} {v : V}
    {R : ℕ} (hv : v ∈ H.verts) (hnot : v ∉ (markedPeelIter H ∅ R).verts) :
    ∃ i ≤ R, hasPeelLevel H ∅ v i := by
  classical
  have hex : ∃ t, v ∉ (markedPeelIter H ∅ t).verts := ⟨R, hnot⟩
  set t₀ := Nat.find hex
  have ht₀_spec : v ∉ (markedPeelIter H ∅ t₀).verts := Nat.find_spec hex
  have ht₀_le : t₀ ≤ R := Nat.find_min' hex hnot
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have heq0 : t₀ = 0 := by omega
    rw [heq0, markedPeelIter_zero] at ht₀_spec
    exact ht₀_spec hv
  refine ⟨t₀ - 1, by omega, hasPeelLevel_iff.mpr ⟨?_, ?_⟩⟩
  · by_contra hnm
    exact Nat.find_min hex (show t₀ - 1 < t₀ by omega) hnm
  · rwa [Nat.sub_add_cancel ht₀_pos]

/-- **Lemma 7 (`\label{lem:I}`, Molloy 2005 Lemma 3, `main.tex:669–672`)**:
for `k ≥ 3`, `0 < λ < peelabilityThreshold k`, and `ε > 0`, there exist `I` and `n₀` such that
for every `n ≥ n₀`, a uniformly random vertex `v` in `H^k_{n, ⌊λn⌋}` has peeling level at most `I`
with probability at least `1 - ε`. -/
theorem molloy_peeling_level_bounded {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < peelabilityThreshold k) {ε : ℝ} (hε : 0 < ε) :
    ∃ I n₀ : ℕ, ∀ n ≥ n₀,
      1 - ε ≤ finsetExpect (erHypergraphs k n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ finsetProb (Finset.univ : Finset (Fin n))
          (fun v ↦ ∃ i ≤ I, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i)) := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨R, D, hgw⟩ := exists_R_D_gwDie_gt hk hlam0 hlam (half_pos hε)
  let _ : Fintype (BoundedHypertree k D R) := bhtFintype k D R
  let _ : DecidableEq (BoundedHypertree k D R) := bhtDecEq k D R
  set c : ℝ := (k : ℝ) * lam
  -- Convergence of the exact single-tree lower bound `p_n(T) → bhtGwWeight c T` for every `T`.
  have hterm_lim : ∀ T : BoundedHypertree k D R,
      Tendsto (fun n : ℕ ↦
        (((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) / (bhtSymFactor T : ℝ)) *
          ((((n - bhtInner T).choose k).choose (Nat.floor (lam * (n : ℝ)) - bhtEdges T) : ℝ) /
            ((n.choose k).choose (Nat.floor (lam * (n : ℝ))) : ℝ)))
        atTop (𝓝 (bhtGwWeight c T)) := by
    intro T
    have hdesc : Tendsto (fun n : ℕ ↦
        ((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) /
          (n : ℝ) ^ ((k - 1) * bhtEdges T)) atTop (𝓝 1) := by
      have hch := tendsto_choose_sub_div_pow ((k - 1) * bhtEdges T) 1
      have hmul := hch.mul_const (((((k - 1) * bhtEdges T).factorial) : ℝ))
      have hfpos : (0 : ℝ) < (((((k - 1) * bhtEdges T).factorial) : ℝ)) := by
        exact_mod_cast Nat.factorial_pos _
      have h1 : 1 / (((((k - 1) * bhtEdges T).factorial) : ℝ)) *
          (((((k - 1) * bhtEdges T).factorial) : ℝ)) = 1 := by field_simp [hfpos.ne']
      rw [h1] at hmul
      refine hmul.congr fun n ↦ ?_
      have hnat : ((n - 1).choose ((k - 1) * bhtEdges T)) * ((k - 1) * bhtEdges T).factorial =
          (n - 1).descFactorial ((k - 1) * bhtEdges T) := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      have hr : (((n - 1).choose ((k - 1) * bhtEdges T) : ℝ) *
          (((k - 1) * bhtEdges T).factorial : ℝ)) =
          ((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) := by exact_mod_cast hnat
      rw [div_mul_eq_mul_div, hr]
    have hratio := tendsto_choose_ratio_hypergraph hk2 hlam0 (bhtInner T) (bhtEdges T)
    have hcomb := (hdesc.div_const (bhtSymFactor T : ℝ)).mul hratio
    have hlim_eq : (1 / (bhtSymFactor T : ℝ)) *
        (((k.factorial : ℝ) * lam) ^ bhtEdges T * Real.exp (-(k : ℝ) * lam * (bhtInner T : ℝ))) =
        bhtGwWeight c T := by
      rw [bhtGwWeight_eq_closed hk1 c T]
      have hkf : (k.factorial : ℝ) * lam = c * ((k - 1).factorial : ℝ) := by
        have hnat : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
        have hr : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by exact_mod_cast hnat
        dsimp only [c]; rw [← hr]; ring
      rw [hkf]
      have hexp : -(k : ℝ) * lam * (bhtInner T : ℝ) = -c * (bhtInner T : ℝ) := by
        dsimp only [c]; ring
      rw [hexp]; ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ^ ((k - 1) * bhtEdges T) ≠ 0 :=
      (pow_pos (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) _).ne'
    have hsym_ne : (bhtSymFactor T : ℝ) ≠ 0 := by exact_mod_cast (bhtSymFactor_pos T).ne'
    field_simp [hn_ne, hsym_ne]
  let DieTrees := Finset.univ.filter fun T : BoundedHypertree k D R ↦ bhtSurvives T = false
  have hsum_lim : Tendsto (fun n : ℕ ↦
      ∑ T ∈ DieTrees,
        (((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) / (bhtSymFactor T : ℝ)) *
          ((((n - bhtInner T).choose k).choose (Nat.floor (lam * (n : ℝ)) - bhtEdges T) : ℝ) /
            ((n.choose k).choose (Nat.floor (lam * (n : ℝ))) : ℝ)))
      atTop (𝓝 (∑ T ∈ DieTrees, bhtGwWeight c T)) :=
    tendsto_finsetSum DieTrees fun T _ ↦ hterm_lim T
  have hgw_eq : ∑ T ∈ DieTrees, bhtGwWeight c T =
      ∑ T : BoundedHypertree k D R, if bhtSurvives T = false then bhtGwWeight c T else 0 := by
    dsimp only [DieTrees]
    rw [Finset.sum_filter]
  rw [hgw_eq] at hsum_lim
  have hev_lim := hsum_lim.eventually (Ioi_mem_nhds (by linarith : 1 - ε < _))
  -- Also ensure `n ≥ 1` and `bhtEdges T ≤ ⌊λ n⌋` for all `T ∈ DieTrees`.
  set Emax := DieTrees.sup bhtEdges
  have hev_dom : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ Emax ≤ Nat.floor (lam * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ((Emax : ℝ) / lam) + 2)] with n hn
    refine ⟨by omega, ?_⟩
    rw [Nat.le_floor_iff (by positivity)]
    have hc : (Emax : ℝ) / lam ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((Emax : ℝ) / lam) ≤ n))
    have := (div_le_iff₀ hlam0).mp hc
    linarith
  have hev := hev_lim.and hev_dom
  rw [Filter.eventually_atTop] at hev
  obtain ⟨n₀, hn₀⟩ := hev
  refine ⟨R, n₀, fun n hn ↦ ?_⟩
  obtain ⟨hsum_gt, hn1, hEmax⟩ := hn₀ n hn
  set M := Nat.floor (lam * (n : ℝ))
  -- For every fixed vertex `v`, `P_H(∃ i ≤ R, hasPeelLevel H ∅ v i) ≥ ∑_{T ∈ DieTrees} p_n(T)`.
  have hver_bound : ∀ v : Fin n,
      1 - ε ≤ finsetProb (erHypergraphs k n M)
        (fun H ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i) := by
    intro v
    have hdisj_card :
        ∑ T ∈ DieTrees,
          ∑ φ ∈ @Finset.filter (RawEmb n T) (IsValidEmb hk2 (Finset.univ.erase v))
            (Classical.decPred _) (@Finset.univ _ (rawEmbFintype T)),
          (@Finset.filter _ (fun H ↦ MatchesTree H v T φ) (Classical.decPred _)
            (erHypergraphs k n M)).card ≤
        (@Finset.filter _
          (fun H ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i)
          (Classical.decPred _) (erHypergraphs k n M)).card := by
      let S_ev : (T : BoundedHypertree k D R) → RawEmb n T →
          Finset (TauCeti.UniformHypergraph k (Fin n)) := fun T φ ↦
        @Finset.filter _ (fun H ↦ MatchesTree H v T φ) (Classical.decPred _) (erHypergraphs k n M)
      let Big := DieTrees.biUnion fun T ↦
        (@Finset.filter (RawEmb n T) (IsValidEmb hk2 (Finset.univ.erase v))
          (Classical.decPred _) (@Finset.univ _ (rawEmbFintype T))).biUnion fun φ ↦ S_ev T φ
      have hcard_big : Big.card =
          ∑ T ∈ DieTrees,
            ∑ φ ∈ @Finset.filter (RawEmb n T) (IsValidEmb hk2 (Finset.univ.erase v))
              (Classical.decPred _) (@Finset.univ _ (rawEmbFintype T)), (S_ev T φ).card := by
        dsimp only [Big]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun T _ ↦ Finset.card_biUnion fun φ₁ h1 φ₂ h2 hne ↦ ?_
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro H hH1 hH2
          have h1' := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp h1).2
          have h2' := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp h2).2
          have hM1 := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hH1).2
          have hM2 := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hH2).2
          have heq := matchesSubtree_unique h1' h2' (Finset.notMem_erase v _)
            (Finset.notMem_erase v _) (fun _ h ↦ absurd h (Finset.notMem_empty _)) hM1 hM2
          exact hne (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
        · intro T₁ _ T₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro H hH1 hH2
          obtain ⟨φ₁, h1, hM1'⟩ := Finset.mem_biUnion.mp hH1
          obtain ⟨φ₂, h2, hM2'⟩ := Finset.mem_biUnion.mp hH2
          have h1' := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp h1).2
          have h2' := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp h2).2
          have hM1 := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hM1').2
          have hM2 := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hM2').2
          have heq := matchesSubtree_unique h1' h2' (Finset.notMem_erase v _)
            (Finset.notMem_erase v _) (fun _ h ↦ absurd h (Finset.notMem_empty _)) hM1 hM2
          exact hne (congrArg Sigma.fst heq)
      rw [← hcard_big]
      refine Finset.card_le_card fun H hH ↦ ?_
      dsimp only [Big] at hH
      obtain ⟨T, hT, hH1⟩ := Finset.mem_biUnion.mp hH
      obtain ⟨φ, hφ, hH2⟩ := Finset.mem_biUnion.mp hH1
      have hT_die : bhtSurvives T = false := (Finset.mem_filter.mp hT).2
      have hφ_val : IsValidEmb hk2 (Finset.univ.erase v) φ :=
        ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hφ).2
      have hH_mem : H ∈ erHypergraphs k n M :=
        ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hH2).1
      have hM : MatchesTree H v T φ :=
        ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hH2).2
      have hnot := not_mem_markedPeelIter_of_matchesSubtree hφ_val (Finset.notMem_erase v _)
        (by simp) (fun _ h ↦ absurd h (Finset.notMem_empty _)) hM hT_die
      exact (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
        ⟨hH_mem, exists_peelLevel_lt_of_notMem (by simp) hnot⟩
    have hcard_eq_r :
        (∑ T ∈ DieTrees,
          (((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) / (bhtSymFactor T : ℝ)) *
            ((((n - bhtInner T).choose k).choose (M - bhtEdges T) : ℝ) /
              ((n.choose k).choose M : ℝ))) ≤
        finsetProb (erHypergraphs k n M)
          (fun H ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i) := by
      rw [finsetProb_eq_div, card_erHypergraphs]
      have hsum_cast :
          ∑ T ∈ DieTrees,
            (((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) / (bhtSymFactor T : ℝ)) *
              (((n - bhtInner T).choose k).choose (M - bhtEdges T) : ℝ) =
          ((∑ T ∈ DieTrees,
            ∑ φ ∈ @Finset.filter (RawEmb n T) (IsValidEmb hk2 (Finset.univ.erase v))
              (Classical.decPred _) (@Finset.univ _ (rawEmbFintype T)),
            (@Finset.filter _ (fun H ↦ MatchesTree H v T φ) (Classical.decPred _)
              (erHypergraphs k n M)).card : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hET : bhtEdges T ≤ M := (Finset.le_sup (f := bhtEdges) hT).trans hEmax
        have hinner : ∀ φ ∈ @Finset.filter (RawEmb n T) (IsValidEmb hk2 (Finset.univ.erase v))
            (Classical.decPred _) (@Finset.univ _ (rawEmbFintype T)),
            ((@Finset.filter _ (fun H ↦ MatchesTree H v T φ) (Classical.decPred _)
              (erHypergraphs k n M)).card : ℝ) =
            (((n - bhtInner T).choose k).choose (M - bhtEdges T) : ℝ) := fun φ hφ ↦ by
          have hval := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hφ).2
          exact_mod_cast card_erHypergraphs_matchesTree hval hET
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
        have hcnt := card_validEmb_mul_symFactor (n := n) hk2 T (Finset.univ.erase v)
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin] at hcnt
        have hcnt_r :
            ((@Finset.filter (RawEmb n T) (IsValidEmb hk2 (Finset.univ.erase v))
              (Classical.decPred _) (@Finset.univ _ (rawEmbFintype T))).card : ℝ) *
              (bhtSymFactor T : ℝ) =
            ((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) := by exact_mod_cast hcnt
        have hsym_ne : (bhtSymFactor T : ℝ) ≠ 0 := by exact_mod_cast (bhtSymFactor_pos T).ne'
        have hdiv : ((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) / (bhtSymFactor T : ℝ) =
            ((@Finset.filter (RawEmb n T) (IsValidEmb hk2 (Finset.univ.erase v))
              (Classical.decPred _) (@Finset.univ _ (rawEmbFintype T))).card : ℝ) := by
          rw [div_eq_iff hsym_ne]; exact hcnt_r.symm
        rw [hdiv]
      have hmul_div :
          ∑ T ∈ DieTrees,
            (((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) / (bhtSymFactor T : ℝ)) *
              ((((n - bhtInner T).choose k).choose (M - bhtEdges T) : ℝ) /
                ((n.choose k).choose M : ℝ)) =
          (∑ T ∈ DieTrees,
            (((n - 1).descFactorial ((k - 1) * bhtEdges T) : ℝ) / (bhtSymFactor T : ℝ)) *
              (((n - bhtInner T).choose k).choose (M - bhtEdges T) : ℝ)) /
            ((n.choose k).choose M : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul_div, hsum_cast]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      convert (Nat.cast_le (α := ℝ)).mpr hdisj_card
    exact hsum_gt.le.trans hcard_eq_r
  -- Average `hver_bound` over `v : Fin n` and swap the finite sums over `H` and `v`.
  have hswap : finsetExpect (erHypergraphs k n M)
      (fun H ↦ finsetProb (Finset.univ : Finset (Fin n))
        (fun v ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i)) =
      finsetExpect (Finset.univ : Finset (Fin n))
        (fun v ↦ finsetProb (erHypergraphs k n M)
          (fun H ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i)) := by
    rw [finsetExpect_eq_div, finsetExpect_eq_div]
    simp_rw [finsetProb_eq_div, ← Finset.sum_div, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [div_div, div_div, mul_comm]
  rw [hswap, finsetExpect_eq_div]
  have havg : (n : ℝ) * (1 - ε) ≤
      ∑ v : Fin n, finsetProb (erHypergraphs k n M)
        (fun H ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i) := by
    calc (n : ℝ) * (1 - ε)
        = ∑ _v : Fin n, (1 - ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun v _ ↦ hver_bound v
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Finset.card_univ, Fintype.card_fin, le_div_iff₀ hn_pos]
  linarith

end MolloyLemma

/-! ### Uniform local ball expectation and Markov tail bound -/

section LocalBallBound

/-- Simple edge-path of length `r` in `Fin n` (stored in reverse/snoc order for easy induction). -/
private inductive EdgePath (n : ℕ) : ℕ → Type
  | nil : EdgePath n 0
  | snoc {r : ℕ} (init : EdgePath n r) (e : Finset (Fin n)) (w : Fin n) : EdgePath n (r + 1)

private def edgePathEdges {n : ℕ} : ∀ {r}, EdgePath n r → Finset (Finset (Fin n))
  | 0, .nil => ∅
  | _ + 1, .snoc init e _ => insert e (edgePathEdges init)

private def edgePathEnd {n : ℕ} (v₀ : Fin n) : ∀ {r}, EdgePath n r → Fin n
  | 0, .nil => v₀
  | _ + 1, .snoc _ _ w => w

private def edgePathValid {n : ℕ} (k : ℕ) (v₀ : Fin n) : ∀ {r}, EdgePath n r → Prop
  | 0, .nil => True
  | _ + 1, .snoc init e w =>
      edgePathValid k v₀ init ∧ e.card = k ∧ edgePathEnd v₀ init ∈ e ∧ w ∈ e ∧
        w ≠ edgePathEnd v₀ init ∧ e ∉ edgePathEdges init

private def edgePathNilEquiv {n : ℕ} : EdgePath n 0 ≃ Unit where
  toFun | .nil => ()
  invFun _ := .nil
  left_inv | .nil => rfl
  right_inv | () => rfl

private def edgePathSnocEquiv {n r : ℕ} :
    EdgePath n (r + 1) ≃ EdgePath n r × Finset (Fin n) × Fin n where
  toFun | .snoc init e w => (init, e, w)
  invFun p := .snoc p.1 p.2.1 p.2.2
  left_inv | .snoc _ _ _ => rfl
  right_inv | (_, _, _) => rfl

@[instance_reducible]
private noncomputable def edgePathFintype (n : ℕ) : ∀ r, Fintype (EdgePath n r)
  | 0 => Fintype.ofEquiv Unit edgePathNilEquiv.symm
  | r + 1 =>
    let _ : Fintype (EdgePath n r) := edgePathFintype n r
    Fintype.ofEquiv _ edgePathSnocEquiv.symm

private lemma edgePath_card_edges {n k : ℕ} {v₀ : Fin n} :
    ∀ {r} {p : EdgePath n r}, edgePathValid k v₀ p →
      (edgePathEdges p).card = r ∧ ∀ e ∈ edgePathEdges p, e.card = k
  | 0, .nil, _ => by simp [edgePathEdges]
  | _ + 1, .snoc init e w, hvalid => by
    obtain ⟨hv, hcard, _, _, _, hnot⟩ := hvalid
    have ih := edgePath_card_edges hv
    refine ⟨by rw [edgePathEdges, Finset.card_insert_of_notMem hnot, ih.1], fun e' he' ↦ ?_⟩
    rcases Finset.mem_insert.mp he' with rfl | hmem
    · exact hcard
    · exact ih.2 e' hmem

/-- Upper bound on the number of valid `r`-edge simple paths from `v₀`. -/
private lemma card_valid_edgePaths_le {k n : ℕ} (hk : 1 ≤ k) (v₀ : Fin n) :
    ∀ r : ℕ, (@Finset.filter (EdgePath n r) (edgePathValid k v₀) (Classical.decPred _)
      (@Finset.univ _ (edgePathFintype n r))).card ≤
      ((n - 1).choose (k - 1) * (k - 1)) ^ r
  | 0 => by
    let _ : Fintype (EdgePath n 0) := edgePathFintype n 0
    have h1 : (@Finset.filter (EdgePath n 0) (edgePathValid k v₀) (Classical.decPred _)
        Finset.univ).card ≤ 1 := by
      calc _ ≤ (Finset.univ : Finset (EdgePath n 0)).card :=
            @Finset.card_filter_le _ _ _ (Classical.decPred _)
        _ = 1 := by
            rw [Finset.card_univ]
            exact (Fintype.card_congr edgePathNilEquiv).trans Fintype.card_unit
    simpa using h1
  | r + 1 => by
    classical
    let _ : Fintype (EdgePath n r) := edgePathFintype n r
    let _ : Fintype (EdgePath n (r + 1)) := edgePathFintype n (r + 1)
    let V_r := @Finset.filter (EdgePath n r) (edgePathValid k v₀) (Classical.decPred _) Finset.univ
    let S_next : EdgePath n r → Finset (EdgePath n (r + 1)) := fun p ↦
      ((Finset.univ.erase (edgePathEnd v₀ p)).powersetCard (k - 1)).biUnion fun s ↦
        s.image fun w ↦ EdgePath.snoc p (insert (edgePathEnd v₀ p) s) w
    have hsub : @Finset.filter (EdgePath n (r + 1)) (edgePathValid k v₀)
        (Classical.decPred _) Finset.univ ⊆ V_r.biUnion S_next := by
      intro p hp
      have hp' := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hp).2
      cases p with
      | snoc init e w =>
        obtain ⟨hv, hcard, hu_e, hw_e, hne, _⟩ := hp'
        rw [Finset.mem_biUnion]
        refine ⟨init,
          (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
        dsimp only [S_next]
        rw [Finset.mem_biUnion]
        refine ⟨e.erase (edgePathEnd v₀ init), ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨fun x hx ↦
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
          rw [Finset.card_erase_of_mem hu_e, hcard]
        · rw [Finset.mem_image]
          exact ⟨w, Finset.mem_erase.mpr ⟨hne, hw_e⟩, by rw [Finset.insert_erase hu_e]⟩
    have hS_le : ∀ p ∈ V_r, (S_next p).card ≤ (n - 1).choose (k - 1) * (k - 1) := by
      intro p _
      dsimp only [S_next]
      calc _ ≤ ∑ s ∈ (Finset.univ.erase (edgePathEnd v₀ p)).powersetCard (k - 1),
              (s.image fun w ↦ EdgePath.snoc p (insert (edgePathEnd v₀ p) s) w).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ (Finset.univ.erase (edgePathEnd v₀ p)).powersetCard (k - 1), (k - 1) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            exact Finset.card_image_le.trans (Finset.mem_powersetCard.mp hs).2.le
        _ = (n - 1).choose (k - 1) * (k - 1) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    calc (@Finset.filter (EdgePath n (r + 1)) (edgePathValid k v₀) (Classical.decPred _)
            Finset.univ).card
        ≤ (V_r.biUnion S_next).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ V_r, (S_next p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ V_r, ((n - 1).choose (k - 1) * (k - 1)) := Finset.sum_le_sum hS_le
      _ = V_r.card * ((n - 1).choose (k - 1) * (k - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((n - 1).choose (k - 1) * (k - 1)) ^ r * ((n - 1).choose (k - 1) * (k - 1)) :=
          Nat.mul_le_mul_right _ (card_valid_edgePaths_le hk v₀ r)
      _ = ((n - 1).choose (k - 1) * (k - 1)) ^ (r + 1) := by rw [pow_succ]

/-- Every vertex in `B_H(v₀, R)` is the endpoint of a valid simple edge-path of length `r ≤ R`. -/
private lemma exists_edgePath_of_mem_hgDistLe {k n : ℕ}
    (H : TauCeti.UniformHypergraph k (Fin n)) (v₀ : Fin n) :
    ∀ {r : ℕ} {w : Fin n},
      w ∈ hgDistLe (uniformHypergraphToMulti H) v₀ r →
      (∀ r' < r, w ∉ hgDistLe (uniformHypergraphToMulti H) v₀ r') →
      ∃ p : EdgePath n r, edgePathValid k v₀ p ∧ edgePathEdges p ⊆ H.edges ∧
        edgePathEnd v₀ p = w ∧
        (∀ e ∈ edgePathEdges p, ∃ x ∈ e, x ∈ hgDistLe (uniformHypergraphToMulti H) v₀ (r - 1))
  | 0, w, hw, _ => by
    have heq := (mem_hgDistLe_zero_iff.mp hw).2
    subst heq
    exact ⟨.nil, trivial, Finset.empty_subset _, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | r + 1, w, hw, hmin => by
    have hnot_r : w ∉ hgDistLe (uniformHypergraphToMulti H) v₀ r := hmin r (Nat.lt_succ_self r)
    rcases mem_hgDistLe_succ_iff.mp hw with hr | ⟨_, u, hu, hadj⟩
    · exact absurd hr hnot_r
    · obtain ⟨e, heH, hu_e, hw_e⟩ := (MultiHypergraph.adj_def _ u w).mp hadj
      rw [uniformHypergraphToMulti_edges] at heH
      rw [uniformHypergraphToMulti_inc_of_mem H heH] at hu_e hw_e
      have hu_min : ∀ r' < r, u ∉ hgDistLe (uniformHypergraphToMulti H) v₀ r' := fun r' hr' hur' ↦
        hmin (r' + 1) (Nat.succ_lt_succ hr') (mem_hgDistLe_succ_of_adj hur' hadj)
      obtain ⟨p, hp_val, hp_sub, hp_end, hp_prev⟩ :=
        exists_edgePath_of_mem_hgDistLe H v₀ hu hu_min
      have he_not : e ∉ edgePathEdges p := by
        intro he_in
        rcases r with _ | r'
        · cases p
          exact absurd he_in (Finset.notMem_empty _)
        · obtain ⟨x, hx_e, hx_ball⟩ := hp_prev e he_in
          have hadj_xw : (uniformHypergraphToMulti H).Adj x w :=
            (MultiHypergraph.adj_def _ x w).mpr ⟨e,
              by rw [uniformHypergraphToMulti_edges]; exact heH,
              by rw [uniformHypergraphToMulti_inc_of_mem H heH]; exact hx_e,
              by rw [uniformHypergraphToMulti_inc_of_mem H heH]; exact hw_e⟩
          exact hnot_r (mem_hgDistLe_succ_of_adj hx_ball hadj_xw)
      have hne_uw : w ≠ u := fun h ↦ hnot_r (h ▸ hu)
      refine ⟨.snoc p e w, ⟨hp_val, H.edge_card e heH, hp_end.symm ▸ hu_e, hw_e,
        hp_end.symm ▸ hne_uw, he_not⟩, Finset.insert_subset heH hp_sub, rfl, fun e' he' ↦ ?_⟩
      rcases Finset.mem_insert.mp he' with rfl | hmem
      · exact ⟨u, hu_e, hu⟩
      · obtain ⟨x, hx_e', hx_b⟩ := hp_prev e' hmem
        exact ⟨x, hx_e', hgDistLe_mono _ v₀ (Nat.sub_le r 1) hx_b⟩

/-- Hypergeometric inclusion probability bound: for any `r`-element set `E₀` of `k`-edges,
`P(E₀ ⊆ H.edges) ≤ (M / n.choose k)^r`. -/
private lemma prob_edges_subset_le {k n M : ℕ} (E₀ : Finset (Finset (Fin n)))
    (hcard : ∀ e ∈ E₀, e.card = k) (hMN : M ≤ n.choose k) :
    finsetProb (erHypergraphs k n M) (fun H ↦ E₀ ⊆ H.edges) ≤
      ((M : ℝ) / (n.choose k : ℝ)) ^ E₀.card := by
  classical
  rw [finsetProb_eq_div, card_erHypergraphs]
  have hfilt_dec :
      ∀ inst : DecidablePred (fun H : TauCeti.UniformHypergraph k (Fin n) ↦ E₀ ⊆ H.edges),
        @Finset.filter _ _ inst (erHypergraphs k n M) =
          (erHypergraphs k n M).filter (fun H ↦ E₀ ⊆ H.edges) := fun _ ↦ by
    ext H; simp [Finset.mem_filter]
  rw [hfilt_dec]
  by_cases hEM : E₀.card ≤ M
  · -- Exact count of `H ∈ erHypergraphs k n M` containing `E₀` is `(N - r).choose (M - r)`.
    set N := n.choose k
    set r := E₀.card
    have hrN : r ≤ N := hEM.trans hMN
    have hcnt : ((erHypergraphs k n M).filter fun H ↦ E₀ ⊆ H.edges).card =
        (N - r).choose (M - r) := by
      let All := (Finset.univ : Finset (Fin n)).powersetCard k
      have hE0_sub : E₀ ⊆ All := fun e he ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard e he⟩
      have hAll_card : All.card = N := by
        dsimp only [All, N]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hP_card : ((All \ E₀).powersetCard (M - r)).card = (N - r).choose (M - r) := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hE0_sub, hAll_card]
      rw [← hP_card]
      refine Finset.card_bij
        (fun H _ ↦ H.edges \ E₀)
        (fun H hH ↦ ?_)
        (fun H₁ h1 H₂ h2 heq ↦ ?_)
        (fun E_out hE_out ↦ ?_)
      · rw [Finset.mem_filter] at hH
        rw [Finset.mem_powersetCard]
        refine ⟨fun e he ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, H.edge_card e (Finset.mem_sdiff.mp he).1⟩,
            (Finset.mem_sdiff.mp he).2⟩, ?_⟩
        rw [Finset.card_sdiff_of_subset hH.2, mem_erHypergraphs_iff.mp hH.1]
      · rw [Finset.mem_filter] at h1 h2
        have h1e : H₁.edges = (H₁.edges \ E₀) ∪ E₀ := (Finset.sdiff_union_of_subset h1.2).symm
        have h2e : H₂.edges = (H₂.edges \ E₀) ∪ E₀ := (Finset.sdiff_union_of_subset h2.2).symm
        have hedges : H₁.edges = H₂.edges := h1e.trans ((congrArg (· ∪ E₀) heq).trans h2e.symm)
        cases H₁; cases H₂; simp only at hedges; congr 1
      · rw [Finset.mem_powersetCard] at hE_out
        have hdisj : Disjoint E_out E₀ := Disjoint.mono_left hE_out.1 disjoint_sdiff_self_left
        let H : TauCeti.UniformHypergraph k (Fin n) :=
          ⟨E_out ∪ E₀, fun e he ↦ by
            rcases Finset.mem_union.mp he with h1 | h2
            · exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (hE_out.1 h1)).1).2
            · exact hcard e h2⟩
        refine ⟨H, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_erHypergraphs_iff]
          refine ⟨?_, Finset.subset_union_right⟩
          dsimp only [H]; rw [Finset.card_union_of_disjoint hdisj, hE_out.2]; omega
        · dsimp only [H]; exact Finset.union_sdiff_cancel_right hdisj
    rw [hcnt]
    -- Elementary induction: `((N - r).choose (M - r) : ℝ) / (N.choose M : ℝ) ≤ (M / N)^r`.
    have hratio : ∀ (a b t : ℕ), t ≤ b → b ≤ a →
        (((a - t).choose (b - t) : ℝ) / (a.choose b : ℝ)) ≤ ((b : ℝ) / (a : ℝ)) ^ t := by
      intro a b t
      induction t generalizing a b with
      | zero =>
        intro _ hba
        have hp : (0 : ℝ) < (a.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hba
        simp [div_self hp.ne']
      | succ t ih =>
        intro htb hba
        have ha_pos : 1 ≤ a := by omega
        have hb_pos : 1 ≤ b := by omega
        have hstep : a * (a - 1).choose (b - 1) = a.choose b * b := by
          have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
          rwa [Nat.sub_add_cancel ha_pos, Nat.sub_add_cancel hb_pos] at h
        have hstep_r : (a : ℝ) * ((a - 1).choose (b - 1) : ℝ) = (a.choose b : ℝ) * (b : ℝ) := by
          exact_mod_cast hstep
        have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        have hch_ne : (a.choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hba).ne'
        have hch1_ne : ((a - 1).choose (b - 1) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : b - 1 ≤ a - 1)).ne'
        have hsplit : (((a - (t + 1)).choose (b - (t + 1)) : ℝ) / (a.choose b : ℝ)) =
            (((a - 1 - t).choose (b - 1 - t) : ℝ) / ((a - 1).choose (b - 1) : ℝ)) *
              ((b : ℝ) / (a : ℝ)) := by
          rw [Nat.sub_add_eq a t 1, Nat.sub_add_eq b t 1, Nat.sub_right_comm a t 1,
            Nat.sub_right_comm b t 1]
          have hr : ((a - 1).choose (b - 1) : ℝ) / (a.choose b : ℝ) = (b : ℝ) / (a : ℝ) := by
            rw [div_eq_div_iff hch_ne ha_ne]; linarith
          calc _ = (((a - 1 - t).choose (b - 1 - t) : ℝ) / ((a - 1).choose (b - 1) : ℝ)) *
                  (((a - 1).choose (b - 1) : ℝ) / (a.choose b : ℝ)) := by
                field_simp [hch_ne, hch1_ne]
            _ = _ := by rw [hr]
        rw [hsplit, pow_succ]
        have hih := ih (a - 1) (b - 1) (by omega) (by omega)
        have hfrac_le : ((b - 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ (b : ℝ) / (a : ℝ) := by
          by_cases ha1 : a = 1
          · subst ha1; have : b = 1 := by omega
            subst this; simp
          · have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
            have ha0_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
            rw [div_le_div_iff₀ ha1_pos ha0_pos, Nat.cast_sub hb_pos, Nat.cast_sub ha_pos,
              Nat.cast_one]
            have hba_r : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
            nlinarith
        have hpow_le : (((b - 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) ^ t ≤ ((b : ℝ) / (a : ℝ)) ^ t :=
          pow_le_pow_left₀ (by positivity) hfrac_le t
        exact mul_le_mul_of_nonneg_right (hih.trans hpow_le) (by positivity)
    exact hratio N M r hEM hMN
  · have hzero : ((erHypergraphs k n M).filter fun H ↦ E₀ ⊆ H.edges).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro H hH hsub
      have hcardH := mem_erHypergraphs_iff.mp hH
      have hle := Finset.card_le_card hsub
      omega
    rw [hzero, Nat.cast_zero, zero_div]
    positivity

/-- **Uniform expected local ball bound**: for `k ≥ 2`, `0 < λ`, `R`, `k ≤ n`, and
`⌊λ n⌋ ≤ n.choose k`, `E[|B_H(v₀, R)|] ≤ ∑_{r=0}^R (k * (k - 1) * λ)^r`. -/
theorem expect_ball_card_le {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (hMN : Nat.floor (lam * (n : ℝ)) ≤ n.choose k) (v₀ : Fin n) (R : ℕ) :
    finsetExpect (erHypergraphs k n (Nat.floor (lam * (n : ℝ))))
      (fun H ↦ ((hgDistLe (uniformHypergraphToMulti H) v₀ R).card : ℝ)) ≤
      ∑ r ∈ Finset.range (R + 1), ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * lam) ^ r := by
  classical
  set M := Nat.floor (lam * (n : ℝ))
  have hpoint : ∀ H ∈ erHypergraphs k n M,
      ((hgDistLe (uniformHypergraphToMulti H) v₀ R).card : ℝ) ≤
        ∑ r ∈ Finset.range (R + 1),
          ((@Finset.filter (EdgePath n r) (fun p ↦ edgePathValid k v₀ p ∧ edgePathEdges p ⊆ H.edges)
            (Classical.decPred _) (@Finset.univ _ (edgePathFintype n r))).card : ℝ) := by
    intro H _
    have hnat : (hgDistLe (uniformHypergraphToMulti H) v₀ R).card ≤
        ∑ r ∈ Finset.range (R + 1),
          (@Finset.filter (EdgePath n r) (fun p ↦ edgePathValid k v₀ p ∧ edgePathEdges p ⊆ H.edges)
            (Classical.decPred _) (@Finset.univ _ (edgePathFintype n r))).card := by
      let S_r : ℕ → Finset (Fin n) := fun r ↦
        (@Finset.filter (EdgePath n r) (fun p ↦ edgePathValid k v₀ p ∧ edgePathEdges p ⊆ H.edges)
          (Classical.decPred _) (@Finset.univ _ (edgePathFintype n r))).image (edgePathEnd v₀)
      have hsub : hgDistLe (uniformHypergraphToMulti H) v₀ R ⊆
          (Finset.range (R + 1)).biUnion S_r := by
        intro w hw
        have hex : ∃ r, w ∈ hgDistLe (uniformHypergraphToMulti H) v₀ r := ⟨R, hw⟩
        set r₀ := Nat.find hex
        have hr₀_mem : w ∈ hgDistLe (uniformHypergraphToMulti H) v₀ r₀ := Nat.find_spec hex
        have hr₀_le : r₀ ≤ R := Nat.find_min' hex hw
        have hr₀_min : ∀ r' < r₀, w ∉ hgDistLe (uniformHypergraphToMulti H) v₀ r' :=
          fun r' hr' ↦ Nat.find_min hex hr'
        obtain ⟨p, hp_val, hp_sub, hp_end, _⟩ :=
          exists_edgePath_of_mem_hgDistLe H v₀ hr₀_mem hr₀_min
        rw [Finset.mem_biUnion]
        refine ⟨r₀, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [S_r]
        rw [Finset.mem_image]
        let _ : Fintype (EdgePath n r₀) := edgePathFintype n r₀
        exact ⟨p, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
          ⟨Finset.mem_univ _, hp_val, hp_sub⟩, hp_end⟩
      calc (hgDistLe (uniformHypergraphToMulti H) v₀ R).card
          ≤ ((Finset.range (R + 1)).biUnion S_r).card := Finset.card_le_card hsub
        _ ≤ ∑ r ∈ Finset.range (R + 1), (S_r r).card := Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ Finset.card_image_le
    exact_mod_cast hnat
  have hexp_le : finsetExpect (erHypergraphs k n M)
      (fun H ↦ ((hgDistLe (uniformHypergraphToMulti H) v₀ R).card : ℝ)) ≤
      ∑ r ∈ Finset.range (R + 1),
        ∑ p ∈ @Finset.filter (EdgePath n r) (edgePathValid k v₀) (Classical.decPred _)
          (@Finset.univ _ (edgePathFintype n r)),
        finsetProb (erHypergraphs k n M) (fun H ↦ edgePathEdges p ⊆ H.edges) := by
    rw [finsetExpect_eq_div]
    calc (∑ H ∈ erHypergraphs k n M, ((hgDistLe (uniformHypergraphToMulti H) v₀ R).card : ℝ)) /
            ((erHypergraphs k n M).card : ℝ)
        ≤ (∑ H ∈ erHypergraphs k n M, ∑ r ∈ Finset.range (R + 1),
            ((@Finset.filter (EdgePath n r)
              (fun p ↦ edgePathValid k v₀ p ∧ edgePathEdges p ⊆ H.edges)
              (Classical.decPred _) (@Finset.univ _ (edgePathFintype n r))).card : ℝ)) /
            ((erHypergraphs k n M).card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) (Nat.cast_nonneg _)
      _ = _ := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          let _ : Fintype (EdgePath n r) := edgePathFintype n r
          have hrew : ∀ H ∈ erHypergraphs k n M,
              ((@Finset.filter (EdgePath n r)
                (fun p ↦ edgePathValid k v₀ p ∧ edgePathEdges p ⊆ H.edges)
                (Classical.decPred _) Finset.univ).card : ℝ) =
              ∑ p ∈ @Finset.filter (EdgePath n r) (edgePathValid k v₀) (Classical.decPred _)
                Finset.univ, if edgePathEdges p ⊆ H.edges then (1 : ℝ) else 0 := fun H _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext p; simp [Finset.mem_filter]
          rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [finsetProb_eq_div, Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine hexp_le.trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hterm_le : ∀ p ∈ @Finset.filter (EdgePath n r) (edgePathValid k v₀) (Classical.decPred _)
      (@Finset.univ _ (edgePathFintype n r)),
      finsetProb (erHypergraphs k n M) (fun H ↦ edgePathEdges p ⊆ H.edges) ≤
        ((M : ℝ) / (n.choose k : ℝ)) ^ r := fun p hp ↦ by
    have hp_val := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hp).2
    have hpe := edgePath_card_edges hp_val
    have hpr := prob_edges_subset_le (edgePathEdges p) hpe.2 hMN
    rwa [hpe.1] at hpr
  have hbase_le : (((n - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ)) *
      ((M : ℝ) / (n.choose k : ℝ)) ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) * lam := by
    have hch : n * (n - 1).choose (k - 1) = n.choose k * k := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    have hch_r : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * (k : ℝ) := by
      exact_mod_cast hch
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hfl : (M : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
    have hrat : ((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ) = (k : ℝ) / (n : ℝ) := by
      rw [div_eq_div_iff hnk_pos.ne' hn_pos.ne']; linarith
    calc (((n - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ)) * ((M : ℝ) / (n.choose k : ℝ))
        = (((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ)) * ((k - 1 : ℕ) : ℝ) * (M : ℝ) := by ring
      _ = ((k : ℝ) / (n : ℝ)) * ((k - 1 : ℕ) : ℝ) * (M : ℝ) := by rw [hrat]
      _ ≤ ((k : ℝ) / (n : ℝ)) * ((k - 1 : ℕ) : ℝ) * (lam * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hfl (by positivity)
      _ = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * lam := by field_simp [hn_pos.ne']
  calc ∑ p ∈ @Finset.filter (EdgePath n r) (edgePathValid k v₀) (Classical.decPred _)
          (@Finset.univ _ (edgePathFintype n r)),
        finsetProb (erHypergraphs k n M) (fun H ↦ edgePathEdges p ⊆ H.edges)
      ≤ ∑ _p ∈ @Finset.filter (EdgePath n r) (edgePathValid k v₀) (Classical.decPred _)
          (@Finset.univ _ (edgePathFintype n r)), ((M : ℝ) / (n.choose k : ℝ)) ^ r :=
        Finset.sum_le_sum hterm_le
    _ = ((@Finset.filter (EdgePath n r) (edgePathValid k v₀) (Classical.decPred _)
          (@Finset.univ _ (edgePathFintype n r))).card : ℝ) * ((M : ℝ) / (n.choose k : ℝ)) ^ r := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((((n - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ)) ^ r) *
          ((M : ℝ) / (n.choose k : ℝ)) ^ r := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_valid_edgePaths_le (by omega) v₀ r
    _ = ((((n - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ)) *
          ((M : ℝ) / (n.choose k : ℝ))) ^ r := (mul_pow _ _ r).symm
    _ ≤ ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * lam) ^ r :=
        pow_le_pow_left₀ (by positivity) hbase_le r

/-- **Uniform local ball size tail bound**: for any `k ≥ 2`, `0 < λ`, radius `R`, and `ε > 0`,
there exists `s` such that for all `n ≥ k` with `⌊λ n⌋ ≤ n.choose k`, the probability that
`|B_H(v, R)| > s` for a random vertex `v` in `H^k_{n, ⌊λn⌋}` is at most `ε`. -/
theorem ball_card_tail_le {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) (R : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, ∀ n : ℕ, k ≤ n → Nat.floor (lam * (n : ℝ)) ≤ n.choose k →
      finsetExpect (erHypergraphs k n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ finsetProb (Finset.univ : Finset (Fin n))
          (fun v ↦ s < (hgDistLe (uniformHypergraphToMulti H) v R).card)) ≤ ε := by
  classical
  set B : ℝ := ∑ r ∈ Finset.range (R + 1), ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * lam) ^ r
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun r _ ↦ by positivity
  refine ⟨Nat.ceil (B / ε) + 1, fun n hkn hMN ↦ ?_⟩
  set s := Nat.ceil (B / ε) + 1
  set M := Nat.floor (lam * (n : ℝ))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hB_div_s : B / (s : ℝ) ≤ ε := by
    rw [div_le_iff₀ hs_pos]
    have h1 : B / ε ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (B / ε)))
    have := (div_le_iff₀ hε).mp h1
    linarith
  have hswap : finsetExpect (erHypergraphs k n M)
      (fun H ↦ finsetProb (Finset.univ : Finset (Fin n))
        (fun v ↦ s < (hgDistLe (uniformHypergraphToMulti H) v R).card)) =
      finsetExpect (Finset.univ : Finset (Fin n))
        (fun v ↦ finsetProb (erHypergraphs k n M)
          (fun H ↦ s < (hgDistLe (uniformHypergraphToMulti H) v R).card)) := by
    rw [finsetExpect_eq_div, finsetExpect_eq_div]
    simp_rw [finsetProb_eq_div, ← Finset.sum_div, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [div_div, div_div, mul_comm]
  rw [hswap, finsetExpect_eq_div, Finset.card_univ, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ hn_pos]
  calc ∑ v : Fin n, finsetProb (erHypergraphs k n M)
          (fun H ↦ s < (hgDistLe (uniformHypergraphToMulti H) v R).card)
      ≤ ∑ _v : Fin n, ε := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hmark := finsetProb_markov (erHypergraphs k n M)
          (fun H ↦ ((hgDistLe (uniformHypergraphToMulti H) v R).card : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) hs_pos
        have hmono : finsetProb (erHypergraphs k n M)
            (fun H ↦ s < (hgDistLe (uniformHypergraphToMulti H) v R).card) ≤
            finsetProb (erHypergraphs k n M)
            (fun H ↦ (s : ℝ) ≤ ((hgDistLe (uniformHypergraphToMulti H) v R).card : ℝ)) :=
          finsetProb_mono _ fun H _ hlt ↦ by exact_mod_cast hlt.le
        have hexp := expect_ball_card_le hk hkn hlam hMN v R
        rw [finsetExpect_eq_div] at hexp
        have hdiv_eq : (∑ H ∈ erHypergraphs k n M,
              ((hgDistLe (uniformHypergraphToMulti H) v R).card : ℝ)) /
            ((s : ℝ) * ((erHypergraphs k n M).card : ℝ)) =
            ((∑ H ∈ erHypergraphs k n M,
              ((hgDistLe (uniformHypergraphToMulti H) v R).card : ℝ)) /
              ((erHypergraphs k n M).card : ℝ)) / (s : ℝ) := by ring
        rw [hdiv_eq] at hmark
        exact (hmono.trans hmark).trans ((div_le_div_of_nonneg_right hexp hs_pos.le).trans hB_div_s)
    _ = ε * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end LocalBallBound

/-! ### Degree second moment and Cauchy–Schwarz size-bias transfer (`main.tex:699`) -/

section DegreeBiasTransfer

/-- **Cauchy–Schwarz size-bias transfer**: for any vertex event `A H v`, the probability that a
uniformly random `(H, e ∈ H.edges, v ∈ e)` satisfies `A H v` is bounded by
`Real.sqrt ((n : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) * Real.sqrt (P_{(H, v)}(A H v))`. -/
theorem prob_randomEdgeVertex_le_sqrt {k n M : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hM : 1 ≤ M)
    (hMN : M ≤ n.choose k) (A : TauCeti.UniformHypergraph k (Fin n) → Fin n → Prop) :
    finsetExpect (erHypergraphs k n M)
      (fun H ↦ finsetExpect H.edges (fun e ↦ finsetProb e (fun v ↦ A H v))) ≤
    Real.sqrt ((n : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) *
      Real.sqrt (finsetExpect (erHypergraphs k n M)
        (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (fun v ↦ A H v))) := by
  classical
  set ℋ := erHypergraphs k n M
  have hℋ_pos : (0 : ℝ) < (ℋ.card : ℝ) := by
    rw [card_erHypergraphs]; exact_mod_cast Nat.choose_pos hMN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let deg : TauCeti.UniformHypergraph k (Fin n) → Fin n → ℕ := fun H v ↦
    (H.edges.filter fun e ↦ v ∈ e).card
  -- Step 1: rewrite the edge-vertex probability as
  -- `(1 / (|ℋ| * M * k)) * ∑_{H, v} deg H v * 1_{A H v}`.
  have hlhs_eq : finsetExpect ℋ
      (fun H ↦ finsetExpect H.edges (fun e ↦ finsetProb e (fun v ↦ A H v))) =
      (∑ p ∈ ℋ ×ˢ (Finset.univ : Finset (Fin n)),
        (deg p.1 p.2 : ℝ) * (if A p.1 p.2 then (1 : ℝ) else 0)) /
        ((ℋ.card : ℝ) * (M : ℝ) * (k : ℝ)) := by
    rw [finsetExpect_eq_div]
    have hH : ∀ H ∈ ℋ,
        finsetExpect H.edges (fun e ↦ finsetProb e (fun v ↦ A H v)) =
          (∑ v : Fin n, (deg H v : ℝ) * (if A H v then (1 : ℝ) else 0)) /
            ((M : ℝ) * (k : ℝ)) := by
      intro H hH
      have hcardH : H.edges.card = M := mem_erHypergraphs_iff.mp hH
      rw [finsetExpect_eq_div, hcardH]
      have he : ∀ e ∈ H.edges, finsetProb e (fun v ↦ A H v) =
          (∑ v ∈ e, if A H v then (1 : ℝ) else 0) / (k : ℝ) := fun e he ↦ by
        rw [finsetProb_eq_div, H.edge_card e he, Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_congr rfl he, ← Finset.sum_div, div_div, mul_comm (k : ℝ) (M : ℝ)]
      congr 1
      have hswap : ∑ e ∈ H.edges, ∑ v ∈ e, (if A H v then (1 : ℝ) else 0) =
          ∑ v : Fin n, (deg H v : ℝ) * (if A H v then (1 : ℝ) else 0) := by
        have h1 : ∀ e ∈ H.edges,
            ∑ v ∈ e, (if A H v then (1 : ℝ) else 0) =
              ∑ v : Fin n, if v ∈ e then (if A H v then (1 : ℝ) else 0) else 0 := fun e _ ↦ by
          symm
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext v; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact hswap
    rw [Finset.sum_congr rfl hH, ← Finset.sum_div, Finset.sum_product, div_div]
    ring
  -- Step 2: upper-bound `∑_{H, v} (deg H v)^2 ≤ |ℋ| * (k * M + (k * M)^2 / n)`.
  have hdeg2 : ∑ p ∈ ℋ ×ˢ (Finset.univ : Finset (Fin n)), (deg p.1 p.2 : ℝ) ^ 2 ≤
      (ℋ.card : ℝ) * ((k : ℝ) * (M : ℝ) + ((k : ℝ) * (M : ℝ)) ^ 2 / (n : ℝ)) := by
    rw [Finset.sum_product]
    have hsplit : ∀ H ∈ ℋ, ∀ v : Fin n,
        (deg H v : ℝ) ^ 2 = (deg H v : ℝ) +
          ((deg H v * (deg H v - 1) : ℕ) : ℝ) := fun H _ v ↦ by
      cases deg H v with
      | zero => simp
      | succ d => push_cast; ring
    have hsum_split : ∑ H ∈ ℋ, ∑ v : Fin n, (deg H v : ℝ) ^ 2 =
        (∑ H ∈ ℋ, ∑ v : Fin n, (deg H v : ℝ)) +
        (∑ H ∈ ℋ, ∑ v : Fin n, ((deg H v * (deg H v - 1) : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ hsplit H hH v
    rw [hsum_split]
    have hfirst : ∑ H ∈ ℋ, ∑ v : Fin n, (deg H v : ℝ) = (ℋ.card : ℝ) * ((k : ℝ) * (M : ℝ)) := by
      have hH : ∀ H ∈ ℋ, ∑ v : Fin n, (deg H v : ℝ) = (k : ℝ) * (M : ℝ) := fun H hH ↦ by
        have hnat : ∑ v : Fin n, deg H v = k * M := by
          dsimp only [deg]
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          have he : ∀ e ∈ H.edges, (∑ v : Fin n, if v ∈ e then 1 else 0) = k := fun e he ↦ by
            rw [← Finset.card_filter]
            have hf : (Finset.univ.filter fun v : Fin n ↦ v ∈ e) = e := by ext v; simp
            rw [hf, H.edge_card e he]
          rw [Finset.sum_congr rfl he, Finset.sum_const, smul_eq_mul,
            mem_erHypergraphs_iff.mp hH, mul_comm]
        exact_mod_cast hnat
      rw [Finset.sum_congr rfl hH, Finset.sum_const, nsmul_eq_mul]
    have hsecond : ∑ H ∈ ℋ, ∑ v : Fin n, ((deg H v * (deg H v - 1) : ℕ) : ℝ) ≤
        (ℋ.card : ℝ) * (((k : ℝ) * (M : ℝ)) ^ 2 / (n : ℝ)) := by
      rw [Finset.sum_comm]
      have hv_le : ∀ v : Fin n,
          ∑ H ∈ ℋ, ((deg H v * (deg H v - 1) : ℕ) : ℝ) ≤
            (ℋ.card : ℝ) * (((k : ℝ) * (M : ℝ)) / (n : ℝ)) ^ 2 := by
        intro v
        let IncV := ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun e ↦ v ∈ e
        have hIncV_card : IncV.card = (n - 1).choose (k - 1) := by
          have hbij : IncV.card = ((Finset.univ.erase v).powersetCard (k - 1)).card :=
            Finset.card_bij (fun e _ ↦ e.erase v)
              (fun e he ↦ by
                have h := Finset.mem_filter.mp he
                rw [Finset.mem_powersetCard]
                exact ⟨fun x hx ↦
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
                  by rw [Finset.card_erase_of_mem h.2, (Finset.mem_powersetCard.mp h.1).2]⟩)
              (fun e₁ h1 e₂ h2 heq ↦ by
                have hv1 := (Finset.mem_filter.mp h1).2
                have hv2 := (Finset.mem_filter.mp h2).2
                rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq])
              (fun s hs ↦ by
                have hs' := Finset.mem_powersetCard.mp hs
                have hv_ns : v ∉ s := fun h ↦ (Finset.mem_erase.mp (hs'.1 h)).1 rfl
                refine ⟨insert v s, Finset.mem_filter.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                    by rw [Finset.card_insert_of_notMem hv_ns, hs'.2]; omega⟩,
                    Finset.mem_insert_self v s⟩, Finset.erase_insert hv_ns⟩)
          rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, Fintype.card_fin]
        have hrew : ∀ H ∈ ℋ, ((deg H v * (deg H v - 1) : ℕ) : ℝ) =
            ∑ p ∈ IncV.offDiag,
              if ({p.1, p.2} : Finset (Finset (Fin n))) ⊆ H.edges then (1 : ℝ) else 0 := by
          intro H _
          have hsub : H.edges.filter (fun e ↦ v ∈ e) ⊆ IncV := fun e he ↦ by
            have h := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, H.edge_card e h.1⟩, h.2⟩
          have hoff : deg H v * (deg H v - 1) = (H.edges.filter (fun e ↦ v ∈ e)).offDiag.card := by
            rw [Finset.offDiag_card]
            dsimp only [deg]
            cases (H.edges.filter fun e ↦ v ∈ e).card with
            | zero => simp
            | succ d => simp [Nat.mul_succ]
          rw [hoff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext ⟨e₁, e₂⟩
          simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.insert_subset_iff,
            Finset.singleton_subset_iff]
          constructor
          · rintro ⟨h1, h2, hne⟩
            exact ⟨⟨hsub (Finset.mem_filter.mpr h1), hsub (Finset.mem_filter.mpr h2), hne⟩,
              h1.1, h2.1⟩
          · rintro ⟨⟨h1, h2, hne⟩, he1, he2⟩
            exact ⟨⟨he1, (Finset.mem_filter.mp h1).2⟩, ⟨he2, (Finset.mem_filter.mp h2).2⟩, hne⟩
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        have hpair_le : ∀ p ∈ IncV.offDiag,
            (∑ H ∈ ℋ, if ({p.1, p.2} : Finset (Finset (Fin n))) ⊆ H.edges then (1 : ℝ) else 0) ≤
              (ℋ.card : ℝ) * ((M : ℝ) / (n.choose k : ℝ)) ^ 2 := by
          intro p hp
          obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
          have hcard2 : ({p.1, p.2} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hne
          have hpr := prob_edges_subset_le (k := k) (n := n) (M := M) {p.1, p.2} (fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he
            · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp1).1).2
            · rw [Finset.mem_singleton.mp he]
              exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp2).1).2) hMN
          rw [hcard2, finsetProb_eq_div, Finset.card_filter, Nat.cast_sum] at hpr
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hpr
          have h1 := (div_le_iff₀ hℋ_pos).mp hpr
          linarith
        have hch : n * (n - 1).choose (k - 1) = n.choose k * k := by
          have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
        have hrat : ((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ) = (k : ℝ) / (n : ℝ) := by
          have hch_r : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * (k : ℝ) := by
            exact_mod_cast hch
          have hnk_ne : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
          rw [div_eq_div_iff hnk_ne hn_pos.ne']; linarith
        calc ∑ p ∈ IncV.offDiag, ∑ H ∈ ℋ,
              (if ({p.1, p.2} : Finset (Finset (Fin n))) ⊆ H.edges then (1 : ℝ) else 0)
            ≤ ∑ _p ∈ IncV.offDiag, (ℋ.card : ℝ) * ((M : ℝ) / (n.choose k : ℝ)) ^ 2 :=
              Finset.sum_le_sum hpair_le
          _ = (IncV.offDiag.card : ℝ) * ((ℋ.card : ℝ) * ((M : ℝ) / (n.choose k : ℝ)) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((n - 1).choose (k - 1) : ℝ) ^ 2) *
                ((ℋ.card : ℝ) * ((M : ℝ) / (n.choose k : ℝ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hoff_le : IncV.offDiag.card ≤ ((n - 1).choose (k - 1)) ^ 2 := by
                rw [Finset.offDiag_card, hIncV_card, sq]; exact Nat.sub_le _ _
              exact_mod_cast hoff_le
          _ = (ℋ.card : ℝ) * ((((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ)) * (M : ℝ)) ^ 2 := by
              ring
          _ = (ℋ.card : ℝ) * (((k : ℝ) * (M : ℝ)) / (n : ℝ)) ^ 2 := by rw [hrat]; ring
      calc ∑ v : Fin n, ∑ H ∈ ℋ, ((deg H v * (deg H v - 1) : ℕ) : ℝ)
          ≤ ∑ _v : Fin n, (ℋ.card : ℝ) * (((k : ℝ) * (M : ℝ)) / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun v _ ↦ hv_le v
        _ = (n : ℝ) * ((ℋ.card : ℝ) * (((k : ℝ) * (M : ℝ)) / (n : ℝ)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (ℋ.card : ℝ) * (((k : ℝ) * (M : ℝ)) ^ 2 / (n : ℝ)) := by
            field_simp [hn_pos.ne']
    linarith
  -- Step 3: apply Cauchy–Schwarz on `ℋ ×ˢ univ`.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (ℋ ×ˢ (Finset.univ : Finset (Fin n)))
    (fun p ↦ (deg p.1 p.2 : ℝ)) (fun p ↦ if A p.1 p.2 then (1 : ℝ) else 0)
  have hind_sq : ∑ p ∈ ℋ ×ˢ (Finset.univ : Finset (Fin n)),
      (if A p.1 p.2 then (1 : ℝ) else 0) ^ 2 =
      ((ℋ.card : ℝ) * (n : ℝ)) *
        finsetExpect ℋ (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (fun v ↦ A H v)) := by
    rw [Finset.sum_product, finsetExpect_eq_div]
    have hH : ∀ H ∈ ℋ,
        finsetProb (Finset.univ : Finset (Fin n)) (fun v ↦ A H v) =
          (∑ v : Fin n, (if A H v then (1 : ℝ) else 0) ^ 2) / (n : ℝ) := fun H _ ↦ by
      rw [finsetProb_eq_div, Finset.card_univ, Fintype.card_fin, Finset.card_filter, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hH, ← Finset.sum_div]
    field_simp [hℋ_pos.ne', hn_pos.ne']
  rw [hind_sq] at hcs
  have hsq_le : (finsetExpect ℋ
      (fun H ↦ finsetExpect H.edges (fun e ↦ finsetProb e (fun v ↦ A H v)))) ^ 2 ≤
      ((n : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) *
        finsetExpect ℋ (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (fun v ↦ A H v)) := by
    rw [hlhs_eq, div_pow]
    have hden_pos : (0 : ℝ) < ((ℋ.card : ℝ) * (M : ℝ) * (k : ℝ)) ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    have hright_nn : 0 ≤ ((ℋ.card : ℝ) * (n : ℝ)) *
        finsetExpect ℋ (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (fun v ↦ A H v)) := by
      refine mul_nonneg (by positivity) ?_
      rw [finsetExpect_eq_div]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ finsetProb_nonneg _ _) (Nat.cast_nonneg _)
    calc (∑ p ∈ ℋ ×ˢ (Finset.univ : Finset (Fin n)),
            (deg p.1 p.2 : ℝ) * (if A p.1 p.2 then (1 : ℝ) else 0)) ^ 2
        ≤ (∑ p ∈ ℋ ×ˢ (Finset.univ : Finset (Fin n)), (deg p.1 p.2 : ℝ) ^ 2) *
            (((ℋ.card : ℝ) * (n : ℝ)) *
              finsetExpect ℋ (fun H ↦
                finsetProb (Finset.univ : Finset (Fin n)) (fun v ↦ A H v))) := hcs
      _ ≤ ((ℋ.card : ℝ) * ((k : ℝ) * (M : ℝ) + ((k : ℝ) * (M : ℝ)) ^ 2 / (n : ℝ))) *
            (((ℋ.card : ℝ) * (n : ℝ)) *
              finsetExpect ℋ (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (fun v ↦ A H v))) :=
          mul_le_mul_of_nonneg_right hdeg2 hright_nn
      _ = ((n : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) *
            finsetExpect ℋ (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (fun v ↦ A H v)) *
            ((ℋ.card : ℝ) * (M : ℝ) * (k : ℝ)) ^ 2 := by
          field_simp [hn_pos.ne', hk_pos.ne', hM_pos.ne']
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ) / ((k : ℝ) * (M : ℝ)) + 1)]
  exact Real.le_sqrt_of_sq_le hsq_le

end DegreeBiasTransfer

end Papers.arxiv_2203_15496
