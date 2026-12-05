module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2204_07425.BipartiteGraph
public import Papers.arxiv_2204_07425.PolymatroidMinimizer
public import Papers.arxiv_2204_07425.GeometricScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General-Matrix Support Bridge and Extreme Hall Blockers

Formalizes the general nonnegative matrix bridge (`G(A) = G`), extreme subsets, extreme Hall
blockers, block marginal ratios, and min/max-cardinality maximum-deficiency extreme Hall blockers
from Section 4 (`matrixscaling_rev.tex:1177-1184, 1265-1300`, `arXiv:2204.07425v2`) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2204_07425

open Matrix

private lemma pos1 {α : Type*} : ∀ _ : α, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one

section GeneralMatrixBridge
variable {U V : Type*}

/-- Row-marginal vector `p = N_ℓ 1` after `ℓ` `(1, 1)`-Sinkhorn steps on `A`. -/
noncomputable def sinkhornRowMarginalMat [Fintype U] [Fintype V] (A : Matrix U V ℝ) (ℓ : ℕ)
    (u : U) : ℝ := ∑ v : V, (sinkhornPair A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 u v
/-- Definitional equality for `sinkhornRowMarginalMat`. -/
theorem sinkhornRowMarginalMat_def [Fintype U] [Fintype V] (A : Matrix U V ℝ) (ℓ : ℕ) :
    sinkhornRowMarginalMat A ℓ =
      fun u ↦ ∑ v : V, (sinkhornPair A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 u v := by
  rfl
/-- Evaluation of `sinkhornRowMarginalMat A ℓ u`. -/
@[simp, grind =] theorem sinkhornRowMarginalMat_apply [Fintype U] [Fintype V] (A : Matrix U V ℝ)
    (ℓ : ℕ) (u : U) :
    sinkhornRowMarginalMat A ℓ u = ∑ v : V, (sinkhornPair A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 u v := by
  rfl
/-- `sinkhornRowMarginal G ℓ` coincides with `sinkhornRowMarginalMat (biadjMatrix G) ℓ`. -/
theorem sinkhornRowMarginal_eq_sinkhornRowMarginalMat [Fintype U] [Fintype V]
    (G : SimpleGraph (U ⊕ V)) (ℓ : ℕ) :
    sinkhornRowMarginal G ℓ = sinkhornRowMarginalMat (biadjMatrix G) ℓ := by
  ext u; rw [sinkhornRowMarginal_apply, sinkhornRowMarginalMat_apply]
/-- Equivalence between `sinkhornPair`'s second component and `ℓ`-fold `(C ∘ R)` iteration. -/
theorem sinkhornRowMarginalMat_eq_iterate [Fintype U] [Fintype V] (A : Matrix U V ℝ) (ℓ : ℕ) :
    (sinkhornPair A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 = (colMargScale (fun _ ↦ 1) ∘
      rowMargScale (fun _ ↦ 1))^[ℓ] (colMargScale (fun _ ↦ 1) A) := by
  induction ℓ with
  | zero => exact sinkhornPair_zero_snd _ _ _
  | succ k ih => rw [sinkhornPair_succ_snd, sinkhornPair_fst, ih, Function.iterate_succ_apply']; rfl

/-- Positive entries of `biadjMatrix G` correspond to edges between `U` and `V`. -/
theorem biadjMatrix_pos_iff_adj {G : SimpleGraph (U ⊕ V)} {u : U} {v : V} :
    0 < biadjMatrix G u v ↔ G.Adj (Sum.inl u) (Sum.inr v) :=
  (biadjMatrix_nonneg G u v).lt_iff_ne'.trans biadjMatrix_ne_zero_iff
/-- Every row of `A` has positive sum when `G(A) = G` has no isolated vertex. -/
theorem row_pos_of_supportGraph [Fintype V] {G : SimpleGraph (U ⊕ V)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) (u : U) : 0 < ∑ v : V, A u v := by
  obtain ⟨_, hy⟩ := hiso (Sum.inl u)
  obtain ⟨v, rfl⟩ := hbip.mem_of_mem_adj (Set.mem_range_self u) hy
  exact ((hsupp u v).mpr hy).trans_le
    (Finset.single_le_sum (fun v' _ ↦ hA u v') (Finset.mem_univ v))
/-- Every column of `A` has positive sum when `G(A) = G` has no isolated vertex. -/
theorem col_pos_of_supportGraph [Fintype U] {G : SimpleGraph (U ⊕ V)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) (v : V) : 0 < ∑ u : U, A u v := by
  obtain ⟨_, hy⟩ := hiso (Sum.inr v)
  obtain ⟨u, rfl⟩ := hbip.mem_of_mem_adj' (Set.mem_range_self v) hy.symm
  exact ((hsupp u v).mpr hy.symm).trans_le
    (Finset.single_le_sum (fun u' _ ↦ hA u' v) (Finset.mem_univ u))
/-- Support-graph column neighborhood of `A` with `G(A) = G` equals `bipartiteBiUnion G`. -/
theorem neighborColFinset_eq_bipartiteBiUnion [Fintype V] {G : SimpleGraph (U ⊕ V)}
    {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) (X : Finset U) :
    neighborColFinset A X = bipartiteBiUnion G X := by
  ext v; simp only [mem_neighborColFinset_iff, mem_bipartiteBiUnion_iff]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [← (hA u v).lt_iff_ne', hsupp u v]
/-- Non-adjacent column set `nonadjColFinset A X` equals `nonadjColFinset (biadjMatrix G) X`. -/
theorem nonadjColFinset_eq_biadjMatrix [Fintype V] {G : SimpleGraph (U ⊕ V)} {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v))
    (X : Finset U) : nonadjColFinset A X = nonadjColFinset (biadjMatrix G) X := by
  ext v; simp only [mem_nonadjColFinset_iff_notMem_neighborColFinset,
    neighborColFinset_eq_bipartiteBiUnion hA hsupp,
    neighborColFinset_eq_bipartiteBiUnion (biadjMatrix_nonneg G)
      (fun _ _ ↦ biadjMatrix_pos_iff_adj)]
/-- Cardinality of `nonadjColFinset A X` equals `|V| - |Γ(X)|`. -/
theorem card_nonadjColFinset_eq [Fintype V] {G : SimpleGraph (U ⊕ V)} {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v))
    (X : Finset U) : (nonadjColFinset A X).card = Fintype.card V - (bipartiteBiUnion G X).card := by
  classical
  have hsum := sum_neighborColFinset_add_sum_nonadjColFinset A X (fun _ : V ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
  rw [neighborColFinset_eq_bipartiteBiUnion hA hsupp] at hsum; omega
/-- Support stability for `A` with `G(A) = G` coincides with that of `biadjMatrix G`. -/
theorem isSupportStable_iff_biadjMatrix {G : SimpleGraph (U ⊕ V)} {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v))
    {X : Finset U} {Y : Finset V} :
    IsSupportStable A X Y ↔ IsSupportStable (biadjMatrix G) X Y := by
  simp only [isSupportStable_iff, biadjMatrix_eq_zero_iff]
  exact forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ⟨fun h0 h ↦ ((hsupp u v).mpr h).ne' h0,
    fun hn ↦ le_antisymm (not_lt.mp ((hsupp u v).not.mpr hn)) (hA u v)⟩
/-- Extreme support stability depends only on the support graph `G(A) = G`. -/
theorem isExtremeStable_iff_biadjMatrix {G : SimpleGraph (U ⊕ V)} {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v))
    (r : U → ℝ) (c : V → ℝ) {X : Finset U} {Y : Finset V} :
    IsExtremeStable A r c X Y ↔ IsExtremeStable (biadjMatrix G) r c X Y := by
  have hset : stablePointSet A r c = stablePointSet (biadjMatrix G) r c := by
    ext z; simp only [mem_stablePointSet_iff, isSupportStable_iff_biadjMatrix hA hsupp]
  rw [isExtremeStable_iff, isExtremeStable_iff, isSupportStable_iff_biadjMatrix hA hsupp,
    convSupportStable_def, convSupportStable_def, hset]

private lemma extremeRowWeight_ones [Fintype U] [Fintype V] {A : Matrix U V ℝ}
    (k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1))) : extremeRowWeight A (fun _ ↦ 1)
    (fun _ ↦ 1) k = ((extremeRowBlock A (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) := by
  rw [extremeRowWeight_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
private lemma extremeColWeight_ones [Fintype U] [Fintype V] {A : Matrix U V ℝ}
    (k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1))) : extremeColWeight A (fun _ ↦ 1)
    (fun _ ↦ 1) k = ((extremeColBlock A (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) := by
  rw [extremeColWeight_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
/-- A bipartite graph without isolated nodes and `G(A) = G` has a positive matrix entry. -/
theorem exists_pos_entry_of_supportGraph [Nonempty U] {G : SimpleGraph (U ⊕ V)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) {A : Matrix U V ℝ}
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) : ∃ u : U, ∃ v : V, 0 < A u v := by
  obtain ⟨u⟩ := ‹Nonempty U›; obtain ⟨_, hy⟩ := hiso (Sum.inl u)
  obtain ⟨v, rfl⟩ := hbip.mem_of_mem_adj (Set.mem_range_self u) hy; exact ⟨u, v, (hsupp u v).mpr hy⟩

/-- Minimum positive entry of `biadjMatrix G` equals `1`. -/
theorem matrixPosMin_biadjMatrix_eq_one [Fintype U] [Fintype V] [Nonempty U]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) : matrixPosMin (biadjMatrix G) = 1 := by
  obtain ⟨u₀, v₀, h0⟩ :=
    exists_pos_entry_of_supportGraph hbip hiso (fun _ _ ↦ biadjMatrix_pos_iff_adj)
  obtain ⟨_, _, huv, heq⟩ := exists_eq_matrixPosMin ⟨u₀, v₀, h0⟩
  exact heq.symm.trans (biadjMatrix_apply_of_adj (biadjMatrix_pos_iff_adj.mp huv))
/-- Maximum entry of `biadjMatrix G` equals `1`. -/
theorem matrixMax_biadjMatrix_eq_one [Fintype U] [Fintype V] [Nonempty U]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) : matrixMax (biadjMatrix G) = 1 := by
  obtain ⟨u₀, v₀, h0⟩ :=
    exists_pos_entry_of_supportGraph hbip hiso (fun _ _ ↦ biadjMatrix_pos_iff_adj)
  have : Nonempty V := ⟨v₀⟩; obtain ⟨u, v, heq⟩ := exists_eq_matrixMax (biadjMatrix G)
  exact le_antisymm (heq ▸ biadjMatrix_le_one G u v) <| (biadjMatrix_apply_of_adj
    (biadjMatrix_pos_iff_adj.mp h0)).symm.trans_le (le_matrixMax (biadjMatrix G) u₀ v₀)

/-- A subset `X ⊆ U` is extreme if `X ⊔ (V \ Γ(X))` is extreme support-stable for `(1, 1)`. -/
def IsExtremeSubset [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) : Prop :=
  IsExtremeStable (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) X (nonadjColFinset (biadjMatrix G) X)
/-- Definitional equality for `IsExtremeSubset`. -/
theorem isExtremeSubset_def [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) :
    IsExtremeSubset G X = IsExtremeStable (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) X
      (nonadjColFinset (biadjMatrix G) X) := by
  rfl
/-- Characterization of `IsExtremeSubset`. -/
theorem isExtremeSubset_iff [Fintype V] {G : SimpleGraph (U ⊕ V)} {X : Finset U} :
    IsExtremeSubset G X ↔ IsExtremeStable (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) X
      (nonadjColFinset (biadjMatrix G) X) := Iff.rfl
/-- Equivalence between `IsExtremeSubset G X` and `IsExtremeStable A 1 1 X (nonadjColFinset A X)`.
-/
theorem isExtremeSubset_iff_isExtremeStable [Fintype V] {G : SimpleGraph (U ⊕ V)}
    {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) (X : Finset U) :
    IsExtremeSubset G X ↔ IsExtremeStable A (fun _ ↦ 1) (fun _ ↦ 1) X (nonadjColFinset A X) := by
  rw [isExtremeSubset_iff, nonadjColFinset_eq_biadjMatrix hA hsupp,
    isExtremeStable_iff_biadjMatrix hA hsupp]
/-- `IsExtremeSubset G X` holds iff `X` appears in `extremeRowSet A 1 1`. -/
theorem isExtremeSubset_iff_exists_extremeRowSet [Fintype U] [Fintype V] [Nonempty U]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) (X : Finset U) :
    IsExtremeSubset G X ↔ ∃ k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1) + 1),
      X = extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k := by
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  rw [isExtremeSubset_iff_isExtremeStable hA hsupp]
  refine ⟨fun hX ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hmem : stablePoint (fun _ ↦ 1) (fun _ ↦ 1) X (nonadjColFinset A X) ∈
        (extremePointFinset A (fun _ ↦ 1) (fun _ ↦ 1) : Set (ℝ × ℝ)) :=
      Finset.mem_coe.mpr (mem_extremePointFinset_iff.mpr (isExtremeStable_iff.mp hX).2)
    rw [← range_extremePointSeq hrow hcol pos1 pos1] at hmem; obtain ⟨k, hk⟩ := hmem
    exact ⟨k, (extreme_stable_injective pos1 pos1 hX (isExtremeStable_extremeRowSet_extremeColSet
      hrow hcol pos1 pos1 k) (hk.symm.trans (stablePoint_extremeRowSet_extremeColSet hrow hcol
      pos1 pos1 k).symm)).1⟩
  · subst hk; rw [← extremeColSet_eq_nonadjColFinset hrow hcol pos1 pos1 k]
    exact isExtremeStable_extremeRowSet_extremeColSet hrow hcol pos1 pos1 k

/-- A subset `X ⊆ U` is an extreme Hall blocker if it is both extreme and a Hall blocker. -/
def IsExtremeHallBlocker [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) : Prop :=
  IsExtremeSubset G X ∧ IsHallBlocker G X
/-- Definitional equality for `IsExtremeHallBlocker`. -/
theorem isExtremeHallBlocker_def [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) :
    IsExtremeHallBlocker G X = (IsExtremeSubset G X ∧ IsHallBlocker G X) := by
  rfl
/-- Characterization of `IsExtremeHallBlocker`. -/
theorem isExtremeHallBlocker_iff [Fintype V] {G : SimpleGraph (U ⊕ V)} {X : Finset U} :
    IsExtremeHallBlocker G X ↔ IsExtremeSubset G X ∧ IsHallBlocker G X := Iff.rfl
end GeneralMatrixBridge

section MainSection
variable {U V : Type*} [Fintype U] [Fintype V] [Nonempty U]
  {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
  (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y)
include hbip hiso

omit [Nonempty U] in
/-- Block formula for `optRowMarginal` on `A ≥ 0` with `G(A) = G`: `p*_u = |J_k| / |I_k|`. -/
theorem optRowMarginal_graphMatrix_eq {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v))
    (k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1))) {u : U}
    (hu : u ∈ extremeRowBlock A (fun _ ↦ 1) (fun _ ↦ 1) k) :
    optRowMarginal A (fun _ ↦ 1) (fun _ ↦ 1) u = ((extremeColBlock A (fun _ ↦ 1) (fun _ ↦ 1)
      k).card : ℝ) / ((extremeRowBlock A (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) := by
  rw [optRowMarginal_eq_of_mem (row_pos_of_supportGraph hbip hiso hA hsupp)
      (col_pos_of_supportGraph hbip hiso hA hsupp) pos1 pos1 hu,
    extremeColWeight_ones, extremeRowWeight_ones, mul_one]
omit [Nonempty U] in
/-- Block formula for `optRowMarginal` on `biadjMatrix G`: `p*_u = |J_k| / |I_k|`. -/
theorem optRowMarginal_biadjMatrix_eq
    (k : Fin (extremeCount (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1))) {u : U}
    (hu : u ∈ extremeRowBlock (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) k) :
    optRowMarginal (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) u = ((extremeColBlock (biadjMatrix G)
      (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) /
        ((extremeRowBlock (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) :=
  optRowMarginal_graphMatrix_eq hbip hiso (biadjMatrix_nonneg G)
    (fun _ _ ↦ biadjMatrix_pos_iff_adj) k hu
/-- The optimal block ratios `|J_k| / |I_k|` strictly decrease in `k` when `G(A) = G`. -/
theorem strictAnti_card_ratio_graphMatrix {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) :
    StrictAnti fun k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1)) ↦ ((extremeColBlock A
      (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) /
        ((extremeRowBlock A (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) := by
  intro k₁ k₂ hk
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  have hmono := dm_slope_strictMono hrow hcol pos1 pos1 hk
  dsimp only at hmono ⊢; simp only [extremeRowWeight_ones, extremeColWeight_ones] at hmono
  have hrpos (k) : (0 : ℝ) < (extremeRowBlock A (fun _ ↦ 1) (fun _ ↦ 1) k).card :=
    Nat.cast_pos.mpr (extremeRowBlock_nonempty hrow hcol pos1 pos1 k).card_pos
  have hcpos (k) : (0 : ℝ) < (extremeColBlock A (fun _ ↦ 1) (fun _ ↦ 1) k).card :=
    Nat.cast_pos.mpr (extremeColBlock_nonempty hrow hcol pos1 pos1 k).card_pos
  rw [div_lt_div_iff₀ (hcpos k₁) (hcpos k₂)] at hmono
  rw [div_lt_div_iff₀ (hrpos k₂) (hrpos k₁)]; linarith
/-- The optimal block ratios `|J_k| / |I_k|` strictly decrease in `k` for `biadjMatrix G`. -/
theorem strictAnti_card_ratio_biadjMatrix : StrictAnti fun k :
    Fin (extremeCount (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1)) ↦ ((extremeColBlock (biadjMatrix G)
      (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) /
        ((extremeRowBlock (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) :=
  strictAnti_card_ratio_graphMatrix hbip hiso (biadjMatrix_nonneg G)
    (fun _ _ ↦ biadjMatrix_pos_iff_adj)

omit [Fintype U] [Nonempty U] hbip hiso in
private lemma stablePoint_sum_mem_and_val {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) (X : Finset U) :
    stablePoint (fun _ ↦ 1) (fun _ ↦ 1) X (nonadjColFinset A X) ∈
        convSupportStable A (fun _ ↦ 1) (fun _ ↦ 1) ∧
      (stablePoint (fun _ ↦ 1) (fun _ ↦ 1) X (nonadjColFinset A X)).1 +
          (stablePoint (fun _ ↦ 1) (fun _ ↦ 1) X (nonadjColFinset A X)).2 =
        (X.card : ℝ) + (Fintype.card V : ℝ) - ((bipartiteBiUnion G X).card : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [convSupportStable_def]
    exact subset_convexHull ℝ _ (mem_stablePointSet_iff.mpr
      ⟨X, nonadjColFinset A X, isSupportStable_nonadjColFinset A X, rfl⟩)
  · simp only [stablePoint_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_nonadjColFinset_eq hA hsupp]; rw [Nat.cast_sub (Finset.card_le_univ _)]; ring

omit hbip hiso in
private lemma exists_max_sum_half {A : Matrix U V ℝ} (hrow : ∀ u : U, 0 < ∑ v : V, A u v)
    (hcol : ∀ v : V, 0 < ∑ u : U, A u v) :
    ∃ k₁ k₂ : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1) + 1),
      (∀ z ∈ convSupportStable A (fun _ ↦ 1) (fun _ ↦ 1), z.1 + z.2 ≤
        (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) k₁).1 +
          (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) k₁).2) ∧
      (∀ z ∈ convSupportStable A (fun _ ↦ 1) (fun _ ↦ 1), z.1 + z.2 ≤
        (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) k₂).1 +
          (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) k₂).2) ∧
      ∀ z ∈ convSupportStable A (fun _ ↦ 1) (fun _ ↦ 1),
        (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) k₁).1 +
          (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) k₁).2 ≤ z.1 + z.2 →
        (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) k₁).1 ≤ z.1 ∧
          z.1 ≤ (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) k₂).1 := by
  classical
  let r : U → ℝ := fun _ ↦ 1; let c : V → ℝ := fun _ ↦ 1; let ep := extremePointSeq A r c
  by_cases heq : ∃ j : Fin (extremeCount A r c), extremeCritParam A r c j = 1 / 2
  · obtain ⟨j, hj⟩ := heq
    dsimp only [r, c] at hj
    have hseg (z : ℝ × ℝ) (hz : z ∈ convSupportStable A r c) :=
      mem_segment_iff_eq_max_at_extremeCritParam hrow hcol pos1 pos1 j hz
    have h1 := (hseg _ (extremePoints_subset (mem_extremePointFinset_iff.mp
      (extremePointSeq_mem hrow hcol pos1 pos1 j.succ)).2)).2.mpr (right_mem_segment ℝ _ _)
    have hle : ∀ z ∈ convSupportStable A r c, z.1 + z.2 ≤ (ep j.castSucc).1 + (ep j.castSucc).2 :=
      fun z hz ↦ by have h0 := (hseg z hz).1; rw [hj] at h0; linarith
    rw [hj] at h1
    refine ⟨j.succ, j.castSucc, fun z hz ↦ by linarith [hle z hz], hle, fun z hz hge ↦ ?_⟩
    have h0 := (hseg z hz).1
    obtain ⟨a, b, ha, hb, hab, hs⟩ := (hseg z hz).2.mp (by rw [hj] at h0 ⊢; linarith)
    let x₀ := (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) j.castSucc).1
    let x₁ := (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) j.succ).1
    have hfst : a * x₀ + b * x₁ = z.1 := by
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hs
    have hanti : x₁ ≤ x₀ :=
      (strictAnti_fst_extremePointSeq hrow hcol pos1 pos1 (@Fin.castSucc_lt_succ _ j)).le
    have hx₁ : a * x₁ + b * x₁ = x₁ := by rw [← add_mul, hab, one_mul]
    have hx₀ : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hanti ha],
      by linarith [mul_le_mul_of_nonneg_left hanti hb]⟩
  · push Not at heq
    let T := Finset.univ.filter fun k : Fin (extremeCount A r c + 1) ↦
      ∀ h : k.1 < extremeCount A r c, 1 / 2 < extremeCritParam A r c ⟨k.1, h⟩
    have hT : T.Nonempty := ⟨Fin.last (extremeCount A r c),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ absurd h (lt_irrefl _)⟩⟩
    let i := T.min' hT
    have huniq : ∀ z ∈ convSupportStable A r c, z ≠ ep i →
        z.1 + z.2 < (ep i).1 + (ep i).2 := fun z hz hne ↦ by
      have hi_lt : i.1 < extremeCount A r c + 1 := i.2
      have hlt := unique_max_between_extremeCritParam hrow hcol pos1 pos1 (i := i) (lam := 1 / 2)
        (by norm_num) (fun h0 ↦ by
          have hnot : (⟨i.1 - 1, by omega⟩ : Fin (extremeCount A r c + 1)) ∉ T := fun hm ↦ by
            have hle_i : i ≤ ⟨i.1 - 1, by omega⟩ := T.min'_le _ hm
            have hlt_i : i.1 - 1 < i.1 := by omega
            exact hlt_i.not_ge (Fin.le_def.mp hle_i)
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hnot
          obtain ⟨_, hle⟩ := hnot; exact hle.lt_of_ne (heq _))
        (Finset.mem_filter.mp (T.min'_mem hT)).2 hz hne
      linarith
    have hle_all : ∀ z ∈ convSupportStable A r c, z.1 + z.2 ≤ (ep i).1 + (ep i).2 :=
      fun z hz ↦ (eq_or_ne z _).elim (· ▸ le_rfl) fun hne ↦ (huniq z hz hne).le
    refine ⟨i, i, hle_all, hle_all, fun z hz hge ↦ ?_⟩
    obtain rfl : z = ep i := by_contra fun hne ↦ (huniq z hz hne).not_ge hge
    exact ⟨le_rfl, le_rfl⟩

/-- For `A ≥ 0` with `G(A) = G`, extreme row sets include max-deficiency sets of min and max
cardinality among all max-deficiency sets. -/
theorem exists_extremeRowSet_isMaxDeficiencySet_min_max_card {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) :
    ∃ k₁ k₂ : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1) + 1),
      IsMaxDeficiencySet G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k₁) ∧
      IsMaxDeficiencySet G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k₂) ∧
      ∀ X' : Finset U, IsMaxDeficiencySet G X' →
        (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k₁).card ≤ X'.card ∧
          X'.card ≤ (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k₂).card := by
  let r : U → ℝ := fun _ ↦ 1; let c : V → ℝ := fun _ ↦ 1; let X_ := extremeRowSet A r c
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  obtain ⟨k₁, k₂, hk₁, hk₂, hbound⟩ := exists_max_sum_half hrow hcol
  have hval : ∀ k, (extremePointSeq A r c k).1 + (extremePointSeq A r c k).2 =
      ((X_ k).card : ℝ) + (Fintype.card V : ℝ) - ((bipartiteBiUnion G (X_ k)).card : ℝ) :=
    fun k ↦ by
      rw [← stablePoint_extremeRowSet_extremeColSet hrow hcol pos1 pos1 k,
        extremeColSet_eq_nonadjColFinset hrow hcol pos1 pos1 k]
      exact (stablePoint_sum_mem_and_val hA hsupp _).2
  have isMaxOf : ∀ {k}, (∀ z ∈ convSupportStable A r c, z.1 + z.2 ≤ (extremePointSeq A r c k).1 +
      (extremePointSeq A r c k).2) → IsMaxDeficiencySet G (X_ k) :=
    fun {k} hk ↦ isMaxDeficiencySet_iff.mpr fun X' ↦ by
      obtain ⟨hm_X, hv_X⟩ := stablePoint_sum_mem_and_val hA hsupp X'
      have hle := (hk _ hm_X).trans_eq (hval k); rw [hv_X] at hle
      exact_mod_cast (by linarith : (X'.card : ℝ) - ((bipartiteBiUnion G X').card : ℝ) ≤
        ((X_ k).card : ℝ) - ((bipartiteBiUnion G (X_ k)).card : ℝ))
  refine ⟨k₁, k₂, isMaxOf hk₁, isMaxOf hk₂, fun X' hX' ↦ ?_⟩
  obtain ⟨hz'_mem, hv_X'⟩ := stablePoint_sum_mem_and_val hA hsupp X'
  have hle : (extremePointSeq A r c k₁).1 + (extremePointSeq A r c k₁).2 ≤
      (stablePoint r c X' (nonadjColFinset A X')).1 +
        (stablePoint r c X' (nonadjColFinset A X')).2 := by
    rw [hval k₁, hv_X']
    have : ((X_ k₁).card : ℝ) - ((bipartiteBiUnion G (X_ k₁)).card : ℝ) ≤
        (X'.card : ℝ) - ((bipartiteBiUnion G X').card : ℝ) :=
      by exact_mod_cast isMaxDeficiencySet_iff.mp hX' _
    linarith
  have ⟨hb1, hb2⟩ := hbound _ hz'_mem hle
  rw [← stablePoint_extremeRowSet_extremeColSet hrow hcol pos1 pos1 k₁] at hb1
  rw [← stablePoint_extremeRowSet_extremeColSet hrow hcol pos1 pos1 k₂] at hb2
  simp only [stablePoint_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at hb1 hb2
  exact ⟨by exact_mod_cast hb1, by exact_mod_cast hb2⟩
/-- Some extreme row set `X_k` maximizes `|X| - |Γ(X)|` over all `X ⊆ U`. -/
theorem exists_extremeRowSet_isMaxDeficiencySet_graphMatrix {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) :
    ∃ k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1) + 1),
      IsMaxDeficiencySet G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k) :=
  let ⟨k₁, _, hmax₁, _, _⟩ :=
    exists_extremeRowSet_isMaxDeficiencySet_min_max_card hbip hiso hA hsupp
  ⟨k₁, hmax₁⟩
/-- Some extreme row set `X_k` of `biadjMatrix G` maximizes `|X| - |Γ(X)|` over all `X ⊆ U`. -/
theorem exists_extremeRowSet_isMaxDeficiencySet :
    ∃ k : Fin (extremeCount (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) + 1),
      IsMaxDeficiencySet G (extremeRowSet (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) k) :=
  exists_extremeRowSet_isMaxDeficiencySet_graphMatrix hbip hiso (biadjMatrix_nonneg G)
    (fun _ _ ↦ biadjMatrix_pos_iff_adj)

omit [Nonempty U] hiso in
/-- A balanced bipartite graph without a perfect matching has a nonempty left part. -/
theorem nonempty_of_no_perfectMatching (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) : Nonempty U := by
  have hnotHall := mt (hall_perfectMatching_iff hbip hcard).mpr hno; push Not at hnotHall
  obtain ⟨X, hX⟩ :=
    hnotHall; exact ⟨(Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hX)).choose⟩

omit [Nonempty U] hbip hiso in
private lemma fin_exists_lt_step {n : ℕ} {f : Fin (n + 1) → ℝ} {a b : Fin (n + 1)}
    (hab : a.1 ≤ b.1) (hlt : f a < f b) :
    ∃ j : Fin n, a.1 ≤ j.1 ∧ j.1 < b.1 ∧ f j.castSucc < f j.succ := by
  by_contra! hle
  have _hb : b.1 < n + 1 := b.isLt
  have hrev : ∀ k, a.1 ≤ k → ∀ hkb : k ≤ b.1, f ⟨k, by omega⟩ ≤ f a := fun k hak ↦ by
    induction k, hak using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ s has ih =>
      intro hsb
      have hs_lt : s < b.1 := by omega
      exact (hle ⟨s, by omega⟩ has hs_lt).trans (ih (by omega))
  exact hlt.not_ge (hrev b.1 hab le_rfl)

omit [Nonempty U] hbip hiso in
private lemma fin_chain_lt {n : ℕ} {f : Fin (n + 1) → ℝ} {a b : ℕ} (hab : a < b) (hb : b ≤ n)
    (h : ∀ i (hi : i < n), a ≤ i → i < b → f ⟨i, by omega⟩ < f ⟨i + 1, by omega⟩) :
    f ⟨a, by omega⟩ < f ⟨b, by omega⟩ := by
  revert hb h; induction b, hab using Nat.le_induction with
  | base => intro hb h; exact h a (by omega) le_rfl (Nat.lt_succ_self a)
  | succ s has ih =>
    intro hb h
    exact (ih (by omega) fun i hi hai his ↦ h i hi hai (Nat.lt_succ_of_lt his)).trans
      (h s (by omega) (Nat.le_of_succ_le has) (Nat.lt_succ_self s))

omit [Nonempty U] in
/-- If `|U| = |V|` and `G` has no perfect matching, every nontrivial extreme row set `X_k` is a
Hall blocker (`|Γ(X_k)| < |X_k|`). -/
theorem isHallBlocker_of_extremeRowSet_nontrivial (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v))
    {k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1) + 1)}
    (hne0 : extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k ≠ ∅)
    (hneu : extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k ≠ Finset.univ) :
    IsHallBlocker G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k) := by
  classical
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  let θ := extremeCount A (fun _ ↦ 1) (fun _ ↦ 1)
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun hz ↦
    hneu (by rw [(Fin.ext hz : k = 0), extremeRowSet_zero hrow hcol pos1 pos1])
  have hk_lt : k.1 < θ := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) fun heq ↦
    hne0 (by rw [(Fin.ext heq : k = Fin.last θ), extremeRowSet_last hrow hcol pos1 pos1])
  let g : Fin (θ + 1) → ℝ := fun j ↦
    (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) j).1 +
      (extremePointSeq A (fun _ ↦ 1) (fun _ ↦ 1) j).2
  have hg_card : ∀ j, g j = ((extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) j).card : ℝ) +
      (Fintype.card V : ℝ) -
      ((bipartiteBiUnion G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) j)).card : ℝ) := fun j ↦ by
    dsimp only [g]; rw [← stablePoint_extremeRowSet_extremeColSet hrow hcol pos1 pos1 j,
      extremeColSet_eq_nonadjColFinset hrow hcol pos1 pos1 j]
    exact (stablePoint_sum_mem_and_val hA hsupp _).2
  have hg0 : g 0 = (Fintype.card U : ℝ) := by
    dsimp only [g]; rw [extremePointSeq_zero hrow hcol pos1 pos1]; simp
  have hgL : g (Fin.last θ) = (Fintype.card U : ℝ) := by
    dsimp only [g]; rw [extremePointSeq_last hrow hcol pos1 pos1]; simp [hcard]
  obtain ⟨m, hm⟩ := exists_extremeRowSet_isMaxDeficiencySet_graphMatrix hbip hiso hA hsupp
  have hnotHall := mt (hall_perfectMatching_iff hbip hcard).mpr hno; push Not at hnotHall
  obtain ⟨X', hX'⟩ := hnotHall
  have hm_blk : (bipartiteBiUnion G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m)).card <
      (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m).card := by
    have h := isMaxDeficiencySet_iff.mp hm X'; omega
  have hgm_gt : (Fintype.card U : ℝ) < g m := by
    rw [hg_card m, ← hcard]
    exact_mod_cast (by omega : (Fintype.card U : ℤ) <
      ((extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m).card : ℤ) + Fintype.card U -
        (bipartiteBiUnion G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m)).card)
  have hg_step : ∀ j : Fin θ, g j.succ - g j.castSucc =
      extremeColWeight A (fun _ ↦ 1) (fun _ ↦ 1) j -
        extremeRowWeight A (fun _ ↦ 1) (fun _ ↦ 1) j := fun j ↦ by
    have hsr := Finset.sum_sdiff (strictAnti_extremeRowSet hrow hcol pos1 pos1
      (@Fin.castSucc_lt_succ _ j)).subset (f := fun _ : U ↦ (1 : ℝ))
    have hsc := Finset.sum_sdiff (strictMono_extremeColSet hrow hcol pos1 pos1
      (@Fin.castSucc_lt_succ _ j)).subset (f := fun _ : V ↦ (1 : ℝ))
    rw [← extremeRowBlock_def, ← extremeRowWeight_apply] at hsr
    rw [← extremeColBlock_def, ← extremeColWeight_apply] at hsc
    have h1 := stablePoint_extremeRowSet_extremeColSet hrow hcol pos1 pos1 j.castSucc
    have h2 := stablePoint_extremeRowSet_extremeColSet hrow hcol pos1 pos1 j.succ
    have h1a := congrArg Prod.fst h1; have h1b := congrArg Prod.snd h1
    have h2a := congrArg Prod.fst h2; have h2b := congrArg Prod.snd h2
    simp only [stablePoint_apply] at h1a h1b h2a h2b
    dsimp only [g]; linarith
  have hpos : ∀ j : Fin θ, g j.castSucc < g j.succ ↔
      extremeRowWeight A (fun _ ↦ 1) (fun _ ↦ 1) j /
        extremeColWeight A (fun _ ↦ 1) (fun _ ↦ 1) j < 1 := fun j ↦ by
    rw [div_lt_one (extremeColWeight_pos hrow hcol pos1 pos1 j)]; have := hg_step j; constructor <;>
      intro h <;> linarith
  have hneg : ∀ j : Fin θ, g j.succ < g j.castSucc ↔
      1 < extremeRowWeight A (fun _ ↦ 1) (fun _ ↦ 1) j /
        extremeColWeight A (fun _ ↦ 1) (fun _ ↦ 1) j := fun j ↦ by
    rw [one_lt_div (extremeColWeight_pos hrow hcol pos1 pos1 j)]; have := hg_step j; constructor <;>
      intro h <;> linarith
  have hgk_gt : (Fintype.card U : ℝ) < g k := by
    by_contra! hgk_le; rcases le_or_gt k.1 m.1 with hkm | hmk
    · obtain ⟨j, hkj, _, hj⟩ := fin_exists_lt_step hkm (hgk_le.trans_lt hgm_gt)
      have h0k := fin_chain_lt (f := g) hk_pos (Nat.lt_succ_iff.mp k.2) fun i hi _ hik ↦
        (hpos ⟨i, hi⟩).mpr <| (dm_slope_strictMono hrow hcol pos1 pos1
          (Fin.lt_def.mpr (by omega : i < j.1))).trans ((hpos j).mp hj)
      rw [show (⟨0, Nat.zero_lt_succ θ⟩ : Fin (θ + 1)) = 0 from Fin.ext rfl, hg0]
        at h0k; linarith
    · obtain ⟨j, _, hjk, hj⟩ := fin_exists_lt_step (f := fun t ↦ -g t) hmk.le (by linarith)
      have hkL := fin_chain_lt (f := fun t ↦ -g t) hk_lt le_rfl fun i hi hki _ ↦ by
        have hlt := (hneg ⟨i, hi⟩).mpr <| ((hneg j).mp (by linarith)).trans
          (dm_slope_strictMono hrow hcol pos1 pos1 (Fin.lt_def.mpr (by omega : j.1 < i)))
        change g ⟨i + 1, by omega⟩ < g ⟨i, by omega⟩ at hlt; linarith
      rw [show (⟨θ, Nat.lt_succ_self θ⟩ : Fin (θ + 1)) = Fin.last θ from Fin.ext rfl, hgL]
        at hkL; linarith
  have hgk_card := hg_card k; rw [hgk_card, ← hcard] at hgk_gt
  have hlt_R : ((bipartiteBiUnion G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k)).card : ℝ) <
      ((extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k).card : ℝ) := by linarith
  rw [isHallBlocker_iff]; exact Nat.cast_lt.mp hlt_R

omit [Nonempty U] in
/-- When `|U| = |V|` and `G` has no perfect matching, extreme Hall blockers are precisely the
nontrivial extreme subsets (`X ≠ ∅` and `X ≠ Finset.univ`). -/
theorem isExtremeHallBlocker_iff_nontrivial
    (hcard : Fintype.card U = Fintype.card V) (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching)
    (X : Finset U) : IsExtremeHallBlocker G X ↔ IsExtremeSubset G X ∧ X ≠ ∅ ∧ X ≠ Finset.univ := by
  refine ⟨fun ⟨hX, hblk⟩ ↦ ⟨hX, fun h0 ↦ ?_, fun hu ↦ ?_⟩, fun ⟨hX, hne0, hneu⟩ ↦ ⟨hX, ?_⟩⟩
  · rw [isHallBlocker_iff, h0, bipartiteBiUnion_empty] at hblk; simp at hblk
  · have huniv : bipartiteBiUnion G Finset.univ = Finset.univ := by
      ext v; simp only [mem_bipartiteBiUnion_iff, Finset.mem_univ, true_and, iff_true]
      obtain ⟨_, hy⟩ := hiso (Sum.inr v)
      obtain ⟨u, rfl⟩ := hbip.mem_of_mem_adj' (Set.mem_range_self v) hy.symm; exact ⟨u, hy.symm⟩
    rw [isHallBlocker_iff, hu, huniv, Finset.card_univ, Finset.card_univ, hcard] at hblk
    exact lt_irrefl _ hblk
  · have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
    obtain ⟨k, hk⟩ := (isExtremeSubset_iff_exists_extremeRowSet hbip hiso (biadjMatrix_nonneg G)
      (fun _ _ ↦ biadjMatrix_pos_iff_adj) X).mp hX
    subst hk; exact isHallBlocker_of_extremeRowSet_nontrivial hbip hiso hcard hno
      (biadjMatrix_nonneg G) (fun _ _ ↦ biadjMatrix_pos_iff_adj) hne0 hneu


end MainSection

end Papers.arxiv_2204_07425
