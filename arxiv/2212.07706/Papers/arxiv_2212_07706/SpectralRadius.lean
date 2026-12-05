/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellison, Bertrand Jouve, Lewi Stone,
   "Switching checkerboards in (0,1)-matrices", arXiv:2212.07706,
   https://arxiv.org/abs/2212.07706, DOI: https://doi.org/10.1016/j.laa.2023.10.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07706.DegreeDigraph

import PaperLib.Combinatorics.SpectralGraph.Nosal
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Spectral Radius Switching Bound, Eigenvector Order, and Sink Maximality

Formalization of the spectral radius extremality results from Section 3.1 (lines 648–685) of
Ellison, Jouve, and Stone, *Switching Checkerboards* (`arXiv:2212.07706`), built on the degree
realization switching digraph `orientedDegSeqDigraph` from
`Papers.arxiv_2212_07706.DegreeDigraph`:

1. **Positive-switch spectral radius lower bound**:
   `dotProduct_adjMatrix_mulVec_sub_of_isPosSwitchSeq` and
   `adjSpectralRadius_sub_ge_of_isPosSwitchSeq`.
2. **Perron eigenvector monotonicity at a spectral-radius maximizer**:
   `eigenvector_le_of_degree_lt_of_max_adjSpectralRadius` (valid for arbitrary `D : Fin n → ℕ`
   without assuming `Antitone D` or connectedness).
3. **Global spectral-radius maximality at a sink**: `exists_isSink_maximizes_adjSpectralRadius`,
   together with the sharpness witness `exists_not_antitone_no_sink_maximizes_adjSpectralRadius`
   and concrete `Fin 5` intended-domain witnesses (`spectralRadius_fin5_intended_domain_witness`
   and `completeBipartite_fin5_strict_local_min_witness`).

## Main declarations

* `Papers.arxiv_2212_07706.dotProduct_adjMatrix_mulVec_sub_of_isPosSwitchSeq`,
  `Papers.arxiv_2212_07706.adjSpectralRadius_sub_ge_of_isPosSwitchSeq`
* `Papers.arxiv_2212_07706.eigenvector_le_of_degree_lt_of_max_adjSpectralRadius`
* `Papers.arxiv_2212_07706.exists_isSink_maximizes_adjSpectralRadius`,
  `Papers.arxiv_2212_07706.exists_not_antitone_no_sink_maximizes_adjSpectralRadius`
* `Papers.arxiv_2212_07706.spectralRadius_fin5_intended_domain_witness`,
  `Papers.arxiv_2212_07706.completeBipartite_fin5_strict_local_min_witness`

## Source correspondence

Corresponds to `Chb_Arxiv.tex`, Section 3.1 (lines 648–685):

* `\label{lambda1 switch}` (Lemma 4, lines 650–659):
  `dotProduct_adjMatrix_mulVec_sub_of_isPosSwitchSeq`,
  `adjSpectralRadius_sub_ge_of_isPosSwitchSeq`.
* `\label{eigenvector order}` (Proposition 6, lines 663–674):
  `eigenvector_le_of_degree_lt_of_max_adjSpectralRadius`.
* `\label{max radius}` (Theorem 4, lines 678–684): `exists_isSink_maximizes_adjSpectralRadius`.

## Formalization Notes

* **Standing sorting convention (line 615)**: Proposition 5, Corollary 4, and Theorem 4 require the
  standing assumption `Antitone D`; `exists_not_antitone_no_sink_maximizes_adjSpectralRadius` shows
  on `Fin 5` with $\mathcal{D} = (1, 2, 1, 2, 2)$ that Theorem 4 fails without `Antitone D`. (See
  `Papers.arxiv_2212_07706.DegreeDigraph` for the Corollary 4 converse erratum.)
-/

@[expose] public section

namespace Papers.arxiv_2212_07706

open Finset Relation SimpleGraph
open scoped Matrix

/-! ### 5. Spectral-Radius Switching Bound, Eigenvector Order, and Sink Maximality -/

section SpectralRadiusExtremal

variable {n : ℕ}

private lemma dotProduct_adjMatrix_mulVec_sub_of_isPosSwitchSeq_aux
    {A B : SimpleGraph (Fin n)} {sw : List (Fin n × Fin n × Fin n × Fin n)}
    (hAB : IsPosSwitchSeq A sw B) (x : Fin n → ℝ) :
    ∀ [DecidableRel A.Adj] [DecidableRel B.Adj],
      x ⬝ᵥ (B.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (A.adjMatrix ℝ *ᵥ x) =
        2 * (sw.map fun p ↦ (x p.1 - x p.2.1) * (x p.2.2.1 - x p.2.2.2)).sum := by
  induction hAB with
  | nil C =>
    intro dC₁ dC₂
    have hd : dC₂ = dC₁ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
    subst hd
    simp
  | @cons C D i j k l sw _ _ hcan _ ih =>
    intro dC dD
    let dMid : DecidableRel (C.twoSwitch i j k l).Adj := Classical.decRel _
    have hstep := @SimpleGraph.dotProduct_adjMatrix_twoSwitch_mulVec_sub (Fin n) ℝ _ _ C dC i j k l
      hcan dMid x
    have htail := @ih dMid dD
    simp only [List.map_cons, List.sum_cons, mul_add]
    linarith

/-- Quadratic-form variation along a finite sequence of positive switches `sw`. -/
theorem dotProduct_adjMatrix_mulVec_sub_of_isPosSwitchSeq {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {sw : List (Fin n × Fin n × Fin n × Fin n)}
    (h : IsPosSwitchSeq G sw G') (x : Fin n → ℝ) :
    x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      2 * (sw.map fun p ↦ (x p.1 - x p.2.1) * (x p.2.2.1 - x p.2.2.2)).sum :=
  dotProduct_adjMatrix_mulVec_sub_of_isPosSwitchSeq_aux h x

/-- **Spectral-radius variation lower bound under positive switches**: if `G'` is obtained from
`G` by a sequence `sw` of positive switches and `x` is a normalized principal eigenvector of
`G.adjMatrix ℝ` for `G.adjSpectralRadius`, then
`G'.adjSpectralRadius - G.adjSpectralRadius ≥ 2 * ∑ p ∈ sw, (x i_p - x j_p)(x k_p - x l_p)`. -/
theorem adjSpectralRadius_sub_ge_of_isPosSwitchSeq {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {sw : List (Fin n × Fin n × Fin n × Fin n)}
    (h : IsPosSwitchSeq G sw G') {x : Fin n → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    2 * (sw.map fun p ↦ (x p.1 - x p.2.1) * (x p.2.2.1 - x p.2.2.2)).sum ≤
      G'.adjSpectralRadius - G.adjSpectralRadius := by
  have hG_ray : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hG'_ray : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) ≤ G'.adjSpectralRadius := by
    simpa [hx1] using G'.adjSpectralRadius_dotProduct_mulVec_le x
  have hdiff := dotProduct_adjMatrix_mulVec_sub_of_isPosSwitchSeq h x
  linarith

private lemma neighborFinset_sdiff_insert_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (hij : i ≠ j) :
    G.degree i - G.degree j ≤ (G.neighborFinset i \ insert j (G.neighborFinset j)).card := by
  let A := G.neighborFinset i
  let B := insert j (G.neighborFinset j)
  have hAB_le : (A ∩ B).card ≤ G.degree j := by
    by_cases hadj : G.Adj i j
    · have hi_mem : i ∈ G.neighborFinset j := (G.mem_neighborFinset j i).mpr hadj.symm
      have hi_not : i ∉ A := by simp [A]
      have hsub : A ∩ B ⊆ insert j ((G.neighborFinset j).erase i) := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwA, hwB⟩
        rcases Finset.mem_insert.mp hwB with rfl | hwN
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hwi ↦ hi_not (hwi ▸ hwA), hwN⟩)
      have hpos : 1 ≤ G.degree j := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨i, hi_mem⟩
      calc
        (A ∩ B).card ≤ (insert j ((G.neighborFinset j).erase i)).card := Finset.card_le_card hsub
        _ ≤ 1 + ((G.neighborFinset j).erase i).card := by
          have := Finset.card_insert_le j ((G.neighborFinset j).erase i)
          omega
        _ = 1 + (G.degree j - 1) := by
          rw [Finset.card_erase_of_mem hi_mem, G.card_neighborFinset_eq_degree]
        _ = G.degree j := by omega
    · have hj_not : j ∉ A := fun hmem ↦ hadj ((G.mem_neighborFinset i j).mp hmem)
      have hsub : A ∩ B ⊆ G.neighborFinset j := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwA, hwB⟩
        rcases Finset.mem_insert.mp hwB with rfl | hwN
        · exact absurd hwA hj_not
        · exact hwN
      exact (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree j)
  have hsdiff := Finset.card_sdiff_add_card_inter A B
  rw [G.card_neighborFinset_eq_degree i] at hsdiff
  dsimp only [A, B] at hsdiff hAB_le
  omega

private lemma rotateEdges_mem_degSeqGraphSet_swap {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ degSeqGraphSet D) {i j : Fin n} (hij : i ≠ j) {E : Finset (Fin n)}
    (hE_set : (E : Set (Fin n)) ⊆ G.neighborSet i \ insert j (G.neighborSet j))
    (hE_card : E.card = D i - D j) (hD_le : D j ≤ D i) :
    (G.rotateEdges j i (E : Set (Fin n))).comap (Equiv.swap i j) ∈ degSeqGraphSet D := by
  classical
  have hG_ncard : ∀ v, (G.neighborSet v).ncard = D v := mem_degSeqGraphSet_iff.mp hG
  let G' := G.rotateEdges j i (E : Set (Fin n))
  have hG'_j : (G'.neighborSet j).ncard = D i := by
    rw [G.rotateEdges_neighborSet_u j i (E : Set (Fin n)), Set.inter_eq_left.mpr hE_set]
    have hdisj : Disjoint (G.neighborSet j) (E : Set (Fin n)) := by
      rw [Set.disjoint_left]
      intro w hwj hwE
      exact (hE_set hwE).2 (Set.mem_insert_of_mem j hwj)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hG_ncard j,
      Set.ncard_coe_finset, hE_card]
    omega
  have hG'_i : (G'.neighborSet i).ncard = D j := by
    rw [G.rotateEdges_neighborSet_v j i (E : Set (Fin n)), Set.inter_eq_left.mpr hE_set]
    have hsub : (E : Set (Fin n)) ⊆ G.neighborSet i := fun w hw ↦ (hE_set hw).1
    rw [Set.ncard_sdiff hsub (Set.toFinite _), hG_ncard i, Set.ncard_coe_finset, hE_card]
    omega
  have hG'_other : ∀ w : Fin n, w ≠ i → w ≠ j → (G'.neighborSet w).ncard = D w := by
    intro w hwi hwj
    by_cases hwE : w ∈ E
    · have hmem := hE_set hwE
      have hset : G'.neighborSet w = insert j ((G.neighborSet w) \ {i}) := by
        ext z
        simp only [G', SimpleGraph.mem_neighborSet, SimpleGraph.rotateEdges_adj,
          Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe]
        constructor
        · rintro (⟨hwz, hndel⟩ | ⟨rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _⟩)
          · by_cases hzi : z = i
            · subst hzi
              exfalso
              exact hndel (Or.inr ⟨rfl, hwE, hmem.1, hwj, fun hc ↦ hmem.2 (Or.inr hc)⟩)
            · exact Or.inr ⟨hwz, hzi⟩
          · exact absurd rfl hwj
          · exact Or.inl rfl
        · rintro (rfl | ⟨hwz, hzi⟩)
          · exact Or.inr (Or.inr ⟨rfl, hwE, hmem.1, hwj, fun hc ↦ hmem.2 (Or.inr hc)⟩)
          · exact Or.inl ⟨hwz, fun hbad ↦ hbad.elim (fun ⟨hw_i, _⟩ ↦ hwi hw_i)
              (fun ⟨hz_i, _⟩ ↦ hzi hz_i)⟩
      rw [hset]
      have hj_not : j ∉ (G.neighborSet w) \ {i} := fun hc ↦ by
        rw [Set.mem_sdiff, SimpleGraph.mem_neighborSet, G.adj_comm] at hc
        exact hmem.2 (Or.inr hc.1)
      have hi_mem : i ∈ G.neighborSet w := by
        rw [SimpleGraph.mem_neighborSet, G.adj_comm]
        exact hmem.1
      have hpos : 1 ≤ D w := hG_ncard w ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hi_mem⟩
      rw [Set.ncard_insert_of_notMem hj_not (Set.toFinite _),
        Set.ncard_sdiff_singleton_of_mem hi_mem, hG_ncard w]
      omega
    · have hset : G'.neighborSet w = G.neighborSet w := by
        ext z
        simp only [G', SimpleGraph.mem_neighborSet, SimpleGraph.rotateEdges_adj, Finset.mem_coe]
        constructor
        · rintro (⟨hwz, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hw_E, _⟩)
          · exact hwz
          · exact absurd rfl hwj
          · exact absurd hw_E hwE
        · intro hwz
          exact Or.inl ⟨hwz, fun hbad ↦ hbad.elim (fun ⟨hw_i, _⟩ ↦ hwi hw_i)
            (fun ⟨_, hw_E, _⟩ ↦ hwE hw_E)⟩
      rw [hset, hG_ncard w]
  rw [mem_degSeqGraphSet_iff_degree]
  intro v
  rw [← (Iso.comap (Equiv.swap i j) G').degree_eq v, ← G'.ncard_neighborSet]
  change (G'.neighborSet (Equiv.swap i j v)).ncard = D v
  by_cases hvi : v = i
  · subst hvi; simpa [Equiv.swap_apply_left] using hG'_j
  · by_cases hvj : v = j
    · subst hvj; simpa [Equiv.swap_apply_right] using hG'_i
    · simp only [Equiv.swap_apply_of_ne_of_ne hvi hvj]
      exact hG'_other v hvi hvj

private lemma eq_zero_of_walk_of_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℝ} {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = r • x) {u v : V} (hu : x u = 0) (p : G.Walk u v) :
    x v = 0 := by
  have hstep : ∀ {a b : V}, G.Adj a b → x a = 0 → x b = 0 := fun {a b} hab ha ↦ by
    have hrow : ∑ w ∈ G.neighborFinset a, x w = 0 := by
      have hr := congrFun hx_eig a
      rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ha, mul_zero] at hr
      exact hr
    exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hx_nn w).mp hrow b
      ((G.mem_neighborFinset a b).mpr hab)
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hstep hadj hu)

private lemma eq_zero_of_reachable_of_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℝ} {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = r • x) {u v : V} (hu : x u = 0) (huv : G.Reachable u v) :
    x v = 0 :=
  huv.elim fun p ↦ eq_zero_of_walk_of_eq_zero hx_nn hx_eig hu p

private lemma adjSpectralRadius_connectedComponent_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j : V} {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    (hx_pos_j : 0 < x j) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    [Fintype (G.connectedComponentMk j).supp]
    [DecidableRel (G.induce (G.connectedComponentMk j).supp).Adj] :
    (G.induce (G.connectedComponentMk j).supp).adjSpectralRadius = G.adjSpectralRadius := by
  classical
  let C := G.connectedComponentMk j
  let y : C.supp → ℝ := fun v ↦ x v.1
  have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ hx_nn v.1
  have hj_mem : j ∈ C.supp := rfl
  have hy_ne : y ≠ 0 := Function.ne_iff.mpr ⟨⟨j, hj_mem⟩, hx_pos_j.ne'⟩
  have hy_eig : (G.induce C.supp).adjMatrix ℝ *ᵥ y = G.adjSpectralRadius • y := by
    ext v
    rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hbij : ∑ u ∈ (G.induce C.supp).neighborFinset v, y u =
        ∑ w ∈ G.neighborFinset v.1, x w := by
      refine Finset.sum_bij (fun u _ ↦ u.1)
        (fun u hu ↦ (G.mem_neighborFinset v.1 u.1).mpr
          ((G.induce C.supp).mem_neighborFinset v u |>.mp hu))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ?_)
        (fun _ _ ↦ rfl)
      have hadj : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw
      have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp v.2 hadj
      exact ⟨⟨w, hwC⟩, (G.induce C.supp).mem_neighborFinset v ⟨w, hwC⟩ |>.mpr hadj, rfl⟩
    rw [hbij]
    simpa [adjMatrix_mulVec_apply, y] using congrFun hx_eig v.1
  have hconn : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hy_nn hy_ne hy_eig).symm

/-- **Perron eigenvector monotonicity at a spectral-radius maximizer**: if `G ∈ degSeqGraphSet D`
maximizes `adjSpectralRadius` over `degSeqGraphSet D`, and `x` is any nonzero nonnegative
eigenvector of `G.adjMatrix ℝ` for `G.adjSpectralRadius`, then `D j < D i → x j ≤ x i`. (Holds
for arbitrary `D : Fin n → ℕ` without assuming `Antitone D` or connectedness of `G`.) -/
theorem eigenvector_le_of_degree_lt_of_max_adjSpectralRadius {D : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G ∈ degSeqGraphSet D)
    (hmax : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H ∈ degSeqGraphSet D → H.adjSpectralRadius ≤ G.adjSpectralRadius)
    {x : Fin n → ℝ} (hx_nn : ∀ k, 0 ≤ x k) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) {i j : Fin n} (hd : D j < D i) :
    x j ≤ x i := by
  classical
  by_contra! hxi_lt_xj
  have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hd
  have hxj_pos : 0 < x j := lt_of_le_of_lt (hx_nn i) hxi_lt_xj
  have hcard_ge : D i - D j ≤ (G.neighborFinset i \ insert j (G.neighborFinset j)).card := by
    have h1 := neighborFinset_sdiff_insert_card_ge G hij
    rwa [degree_eq_of_mem_degSeqGraphSet hG i, degree_eq_of_mem_degSeqGraphSet hG j] at h1
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcard_ge
  have hE_ne : E.Nonempty := Finset.card_pos.mp (hE_card ▸ Nat.sub_pos_of_lt hd)
  have hE_set : (E : Set (Fin n)) ⊆ G.neighborSet i \ insert j (G.neighborSet j) := by
    intro w hw
    simpa [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborFinset] using hE_sub hw
  let G' := G.rotateEdges j i (E : Set (Fin n))
  let G'' := G'.comap (Equiv.swap i j)
  have hG''_mem : G'' ∈ degSeqGraphSet D :=
    rotateEdges_mem_degSeqGraphSet_swap hG hij hE_set hE_card hd.le
  have hiso : G'' ≃g G' := Iso.comap (Equiv.swap i j) G'
  have hG''_le : G'.adjSpectralRadius ≤ G.adjSpectralRadius := by
    rw [← hiso.adjSpectralRadius_eq]
    exact hmax G'' hG''_mem
  have hTfin : (Finset.univ.filter fun w : Fin n ↦
      w ∈ (E : Set (Fin n)) ∩ (G.neighborSet i \ insert j (G.neighborSet j))) = E := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hE_set h⟩⟩
  have hquad := G.dotProduct_adjMatrix_rotateEdges_sub_mulVec_self j i (E : Set (Fin n)) x
  rw [hTfin] at hquad
  by_cases hsum_pos : 0 < ∑ w ∈ E, x w
  · have hpos : 0 < x ⬝ᵥ ((G'.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
      rw [hquad]
      exact mul_pos (mul_pos zero_lt_two (sub_pos.mpr hxi_lt_xj)) hsum_pos
    have hlt := adjSpectralRadius_lt_of_quad_sub_pos hx_ne hx_eig hpos
    linarith
  · have hsum0 : ∑ w ∈ E, x w = 0 :=
      le_antisymm (not_lt.mp hsum_pos) (Finset.sum_nonneg fun w _ ↦ hx_nn w)
    have hE0 : ∀ w ∈ E, x w = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hx_nn w).mp hsum0
    obtain ⟨k₀, hk₀E⟩ := hE_ne
    have hk₀_adj : G.Adj i k₀ := (hE_set hk₀E).1
    have hxi0 : x i = 0 :=
      eq_zero_of_walk_of_eq_zero hx_nn hx_eig (hE0 k₀ hk₀E) (Walk.cons hk₀_adj.symm .nil)
    have hn_reach : ¬ G.Reachable j i := fun hji ↦ by
      have hxj0 := eq_zero_of_reachable_of_eq_zero hx_nn hx_eig hxi0 hji.symm
      exact hxj_pos.ne' hxj0
    let C : Set (Fin n) := (G.connectedComponentMk j).supp
    have hC_rho : (G.induce C).adjSpectralRadius = G.adjSpectralRadius :=
      adjSpectralRadius_connectedComponent_eq G hx_nn hxj_pos hx_eig
    have hi_not_C : i ∉ C := fun hiC ↦ hn_reach (ConnectedComponent.exact hiC.symm)
    have hk₀_not_C : k₀ ∉ C := fun hk₀C ↦
      hn_reach ((ConnectedComponent.exact hk₀C.symm).trans hk₀_adj.symm.reachable)
    have hC_adj_G' : ∀ {a b : Fin n}, a ∈ C → b ∈ C → G.Adj a b → G'.Adj a b := by
      intro a b ha hb hab
      refine Or.inl ⟨hab, fun hbad ↦ hbad.elim ?_ ?_⟩
      · rintro ⟨rfl, _⟩; exact hi_not_C ha
      · rintro ⟨rfl, _⟩; exact hi_not_C hb
    have hk₀_adj_G' : G'.Adj j k₀ := by
      rw [← mem_neighborSet, G.rotateEdges_neighborSet_u]
      exact Or.inr ⟨hk₀E, hE_set hk₀E⟩
    let S : Set (Fin n) := insert k₀ C
    have hS_conn : (G'.induce S).Connected := by
      have hjS : j ∈ S := Or.inr rfl
      refine (connected_iff_exists_forall_reachable (G'.induce S)).mpr ⟨⟨j, hjS⟩, fun v ↦ ?_⟩
      rcases v with ⟨v, rfl | hvC⟩
      · exact Adj.reachable hk₀_adj_G'
      · have hreachC : (G.induce C).Reachable ⟨j, rfl⟩ ⟨v, hvC⟩ :=
          (G.connectedComponentMk j).reachable_toSimpleGraph rfl hvC
        let ι : G.induce C →g G'.induce S :=
          ⟨fun a ↦ ⟨a.1, Or.inr a.2⟩, fun {a b} hab ↦ hC_adj_G' a.2 b.2 hab⟩
        exact hreachC.map ι
    let T : Set ↥S := {u : ↥S | u.1 ∈ C}
    have hT_ne : T.Nonempty := ⟨⟨j, Or.inr rfl⟩, rfl⟩
    have hT_ne_univ : T ≠ Set.univ := fun huniv ↦ by
      have hk₀T : (⟨k₀, Or.inl rfl⟩ : ↥S) ∈ T := by rw [huniv]; trivial
      exact hk₀_not_C hk₀T
    let f : G.induce C →g (G'.induce S).induce T :=
      ⟨fun a ↦ ⟨⟨a.1, Or.inr a.2⟩, a.2⟩, fun {a b} hab ↦ hC_adj_G' a.2 b.2 hab⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Subtype.ext (congrArg (fun z : ↥T ↦ z.1.1) hab)
    have hle1 := f.adjSpectralRadius_le_of_injective hf_inj
    have hlt2 := hS_conn.adjSpectralRadius_induce_lt_of_ssubset hT_ne hT_ne_univ
    have hle3 := G'.adjSpectralRadius_induce_le S
    linarith

/-- **Sink maximality of spectral radius**: when `D : Fin n → ℕ` is antitone and
`degSeqGraphSet D` is nonempty, the global maximum of `adjSpectralRadius` over `degSeqGraphSet D`
is attained at a sink of `orientedDegSeqDigraph D`. -/
theorem exists_isSink_maximizes_adjSpectralRadius {D : Fin n → ℕ} (hD_anti : Antitone D)
    (hD_ne : (degSeqGraphSet D).Nonempty) :
    ∃ (S : SimpleGraph (Fin n)) (dS : DecidableRel S.Adj) (hS : S ∈ degSeqGraphSet D),
      (orientedDegSeqDigraph D).IsSink ⟨S, hS⟩ ∧
        ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          H ∈ degSeqGraphSet D → H.adjSpectralRadius ≤ @adjSpectralRadius _ _ S dS := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hEmpty | hNe
  · obtain ⟨S, hS⟩ := exists_isSink_orientedDegSeqDigraph hD_ne
    refine ⟨S.1, Classical.decRel S.1.Adj, S.2, hS, fun H _ _ ↦ ?_⟩
    rw [adjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty]
  · have : Nonempty (degSeqGraphSet D) := hD_ne.to_subtype
    let ρFun : degSeqGraphSet D → ℝ := fun G ↦ @adjSpectralRadius _ _ G.1 (Classical.decRel G.1.Adj)
    obtain ⟨Gmax, _, hGmax⟩ := Set.exists_max_image Set.univ ρFun (Set.toFinite _) Set.univ_nonempty
    have hmax_all : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H ∈ degSeqGraphSet D → H.adjSpectralRadius ≤ Gmax.1.adjSpectralRadius := by
      intro H dH hH
      have hle := hGmax ⟨H, hH⟩ (Set.mem_univ _)
      rwa [adjSpectralRadius_congr dH _, adjSpectralRadius_congr (Classical.decRel Gmax.1.Adj) _]
    obtain ⟨x, hx_nn, hx1, hx_eig⟩ := Gmax.1.exists_unit_nonneg_eigenvector_adjSpectralRadius
    let f : Fin n → ℕ ×ₗ ℝ := fun k ↦ toLex (D k, x k)
    let σ : Equiv.Perm (Fin n) := Tuple.sortDesc f
    have hf_anti : Antitone (f ∘ σ) := Tuple.antitone_sortDesc f
    have hDσ_anti : Antitone (D ∘ σ) := fun a b hab ↦ by
      have hlex : toLex (D (σ b), x (σ b)) ≤ toLex (D (σ a), x (σ a)) := hf_anti hab
      rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    have hDσ_eq : D ∘ σ = D :=
      Tuple.unique_antitone (σ := σ) (τ := Equiv.refl _) hDσ_anti hD_anti
    have hxσ_anti : Antitone (x ∘ σ) := fun a b hab ↦ by
      rcases eq_or_lt_of_le (hDσ_anti hab) with hDeq | hDlt
      · have hlex : toLex (D (σ b), x (σ b)) ≤ toLex (D (σ a), x (σ a)) := hf_anti hab
        rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨_, hxle⟩
        · exact absurd hDeq (ne_of_lt hlt)
        · exact hxle
      · exact eigenvector_le_of_degree_lt_of_max_adjSpectralRadius Gmax.2 hmax_all hx_nn
          (fun h0 ↦ by simp [h0] at hx1) hx_eig hDlt
    let G₀ : SimpleGraph (Fin n) := Gmax.1.comap σ
    have hG₀ : G₀ ∈ degSeqGraphSet D := by
      have hmem := (comap_mem_degSeqGraphSet_iff (G := Gmax.1) (D := D) σ).mpr Gmax.2
      rwa [hDσ_eq] at hmem
    have he : G₀ ≃g Gmax.1 := Iso.comap σ Gmax.1
    have hρ₀ : G₀.adjSpectralRadius = Gmax.1.adjSpectralRadius := he.adjSpectralRadius_eq
    let x₀ : Fin n → ℝ := x ∘ σ
    have hx₀_1 : x₀ ⬝ᵥ x₀ = 1 := by
      simpa [x₀, dotProduct] using (Equiv.sum_comp σ fun i ↦ x i * x i).trans hx1
    have hx₀_eig : G₀.adjMatrix ℝ *ᵥ x₀ = G₀.adjSpectralRadius • x₀ := by
      ext a
      rw [G₀.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hρ₀]
      have hbij : ∑ b ∈ G₀.neighborFinset a, x₀ b =
          ∑ w ∈ Gmax.1.neighborFinset (σ a), x w := by
        refine Finset.sum_bij (fun b _ ↦ σ b)
          (fun b hb ↦ (Gmax.1.mem_neighborFinset (σ a) (σ b)).mpr
            ((G₀.mem_neighborFinset a b).mp hb))
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun w hw ↦ ⟨σ.symm w, (G₀.mem_neighborFinset a (σ.symm w)).mpr (by
            simpa [G₀, Equiv.apply_symm_apply] using (Gmax.1.mem_neighborFinset (σ a) w).mp hw),
            Equiv.apply_symm_apply σ w⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      simpa [SimpleGraph.adjMatrix_mulVec_apply, x₀] using congrFun hx_eig (σ a)
    obtain ⟨S, hS_sink, hreach⟩ := exists_isSink_reflTransGen_orientedDegSeqDigraph ⟨G₀, hG₀⟩
    obtain ⟨sw, hsw⟩ := exists_isPosSwitchSeq_of_reflTransGen hreach
    have hsum_nn :
        0 ≤ (sw.map fun p ↦ (x₀ p.1 - x₀ p.2.1) * (x₀ p.2.2.1 - x₀ p.2.2.2)).sum := by
      refine List.sum_nonneg fun r hr ↦ ?_
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      obtain ⟨hp1, hp2⟩ := hsw.forall_lt p hp
      exact mul_nonneg (sub_nonneg.mpr (hxσ_anti hp1.le)) (sub_nonneg.mpr (hxσ_anti hp2.le))
    have hdiff := adjSpectralRadius_sub_ge_of_isPosSwitchSeq hsw hx₀_1 hx₀_eig
    refine ⟨S.1, Classical.decRel S.1.Adj, S.2, hS_sink, fun H dH hH ↦ ?_⟩
    exact (hmax_all H hH).trans (by linarith)

private lemma deg_one_unique_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u x y : V} (hu : G.degree u = 1) (hux : G.Adj u x) (huy : G.Adj u y) :
    x = y := by
  have hcard : (G.neighborFinset u).card = 1 := by
    rw [G.card_neighborFinset_eq_degree, hu]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have hx : x ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset u x).mpr hux
  have hy : y ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset u y).mpr huy
  exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

private lemma not_adj02_of_isSink_fin5_nonantitone {S : SimpleGraph (Fin 5)}
    (hS : S ∈ degSeqGraphSet ![1, 2, 1, 2, 2])
    (hS_sink : (orientedDegSeqDigraph ![1, 2, 1, 2, 2]).IsSink ⟨S, hS⟩) :
    ¬ S.Adj 0 2 := by
  let D : Fin 5 → ℕ := ![1, 2, 1, 2, 2]
  let Gmax : SimpleGraph (Fin 5) := fromEdgeSet {s((0 : Fin 5), 2), s(1, 3), s(3, 4), s(4, 1)}
  have hGmax_not_sink : ¬ (orientedDegSeqDigraph D).IsSink ⟨Gmax, by
      rw [mem_degSeqGraphSet_iff_degree]; intro v; fin_cases v <;> decide⟩ := by
    intro hsnk
    have hcan : Gmax.CanTwoSwitch 0 3 1 2 := by decide
    exact (isSink_orientedDegSeqDigraph_iff.mp hsnk) ⟨0, 3, 1, 2, by decide, by decide, hcan⟩
  intro hadj02
  classical
  have hdeg_S : ∀ v : Fin 5, S.degree v = D v := degree_eq_of_mem_degSeqGraphSet hS
  have h0_eq2 : ∀ x : Fin 5, S.Adj 0 x ↔ x = 2 := fun x ↦
    ⟨fun h0x ↦ deg_one_unique_neighbor (hdeg_S 0) h0x hadj02, fun hx ↦ hx ▸ hadj02⟩
  have h2_eq0 : ∀ x : Fin 5, S.Adj 2 x ↔ x = 0 := fun x ↦
    ⟨fun h2x ↦ deg_one_unique_neighbor (hdeg_S 2) h2x hadj02.symm, fun hx ↦ hx ▸ hadj02.symm⟩
  have hmem134 : ∀ w : Fin 5, w ≠ 0 → w ≠ 2 → w ∈ ({1, 3, 4} : Finset (Fin 5)) := by decide
  have hmem134_ne : ∀ a ∈ ({1, 3, 4} : Finset (Fin 5)), a ≠ 0 ∧ a ≠ 2 := by decide
  have hD134 : ∀ a ∈ ({1, 3, 4} : Finset (Fin 5)), D a = 2 := by decide
  have hcard134 :
      ∀ a ∈ ({1, 3, 4} : Finset (Fin 5)), (({1, 3, 4} : Finset (Fin 5)).erase a).card = 2 := by
    decide
  have hadj_134 : ∀ a ∈ ({1, 3, 4} : Finset (Fin 5)),
      ∀ b ∈ ({1, 3, 4} : Finset (Fin 5)), a ≠ b → S.Adj a b := by
    intro a ha b hb hab
    have hNa_sub : S.neighborFinset a ⊆ ({1, 3, 4} : Finset (Fin 5)).erase a := by
      intro w hw
      have haw : S.Adj a w := (S.mem_neighborFinset a w).mp hw
      have hw0 : w ≠ 0 := fun h0 ↦ by
        have ha2 : a = 2 := (h0_eq2 a).mp (h0 ▸ haw.symm)
        exact (hmem134_ne a ha).2 ha2
      have hw2 : w ≠ 2 := fun h2 ↦ by
        have ha0 : a = 0 := (h2_eq0 a).mp (h2 ▸ haw.symm)
        exact (hmem134_ne a ha).1 ha0
      exact Finset.mem_erase.mpr ⟨haw.ne.symm, hmem134 w hw0 hw2⟩
    have hcard_a : (S.neighborFinset a).card = 2 := by
      rw [S.card_neighborFinset_eq_degree, hdeg_S a, hD134 a ha]
    have hcard_er : (({1, 3, 4} : Finset (Fin 5)).erase a).card = 2 := hcard134 a ha
    have heq := Finset.eq_of_subset_of_card_le hNa_sub (by omega)
    rw [← S.mem_neighborFinset, heq, Finset.mem_erase]
    exact ⟨hab.symm, hb⟩
  have hGmax_adj : ∀ u v : Fin 5, Gmax.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u ∈ ({1, 3, 4} : Finset (Fin 5)) ∧ v ∈ ({1, 3, 4} : Finset (Fin 5)) ∧ u ≠ v) := by decide
  have hS_eq : S = Gmax := by
    ext u v
    rw [hGmax_adj u v]
    have h0' : ∀ x, S.Adj x 0 ↔ x = 2 := fun x ↦ (S.adj_comm x 0).trans (h0_eq2 x)
    have h2' : ∀ x, S.Adj x 2 ↔ x = 0 := fun x ↦ (S.adj_comm x 2).trans (h2_eq0 x)
    by_cases hu0 : u = 0
    · subst hu0; simp [h0_eq2]
    · by_cases hu2 : u = 2
      · subst hu2; simp [h2_eq0]
      · have hu134 := hmem134 u hu0 hu2
        by_cases hv0 : v = 0
        · subst hv0; simp [h0', hu0, hu2]
        · by_cases hv2 : v = 2
          · subst hv2; simp [h2', hu0, hu2]
          · have hv134 := hmem134 v hv0 hv2
            refine ⟨fun huv ↦ Or.inr (Or.inr ⟨hu134, hv134, huv.ne⟩), ?_⟩
            rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, huv⟩)
            · exact absurd h hu0
            · exact absurd h hu2
            · exact hadj_134 u hu134 v hv134 huv
  subst hS_eq
  exact hGmax_not_sink hS_sink

private lemma connected_fin5_of_not_adj02 {S : SimpleGraph (Fin 5)}
    (hS : S ∈ degSeqGraphSet ![1, 2, 1, 2, 2]) (hnot02 : ¬ S.Adj 0 2) :
    S.Connected := by
  classical
  let D : Fin 5 → ℕ := ![1, 2, 1, 2, 2]
  have hdeg_S : ∀ v : Fin 5, S.degree v = D v := degree_eq_of_mem_degSeqGraphSet hS
  have hD134 : ∀ x ∈ ({1, 3, 4} : Finset (Fin 5)), D x = 2 := by decide
  have hnot_134 : ∀ x ∈ ({1, 3, 4} : Finset (Fin 5)), x ∉ ({0, 2} : Finset (Fin 5)) := by decide
  have h0_nbr : ∃ a, S.Adj 0 a := by
    have hpos : 0 < (S.neighborFinset 0).card := by
      rw [S.card_neighborFinset_eq_degree, hdeg_S 0]; decide
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, (S.mem_neighborFinset 0 a).mp ha⟩
  have h2_nbr : ∃ c, S.Adj 2 c := by
    have hpos : 0 < (S.neighborFinset 2).card := by
      rw [S.card_neighborFinset_eq_degree, hdeg_S 2]; decide
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    exact ⟨c, (S.mem_neighborFinset 2 c).mp hc⟩
  obtain ⟨a, ha⟩ := h0_nbr
  obtain ⟨c, hc⟩ := h2_nbr
  have hmem134 : ∀ w : Fin 5, w ≠ 0 → w ≠ 2 → w ∈ ({1, 3, 4} : Finset (Fin 5)) := by decide
  have ha_mem : a ∈ ({1, 3, 4} : Finset (Fin 5)) :=
    hmem134 a ha.ne.symm (fun h ↦ hnot02 (h ▸ ha))
  have hc_mem : c ∈ ({1, 3, 4} : Finset (Fin 5)) :=
    hmem134 c (fun h ↦ hnot02 (h ▸ hc.symm)) hc.ne.symm
  have hac : a ≠ c := by
    intro heq; subst heq
    have hNa : ({0, 2} : Finset (Fin 5)) ⊆ S.neighborFinset a := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (S.mem_neighborFinset a 0).mpr ha.symm
      · exact (S.mem_neighborFinset a 2).mpr hc.symm
    have hNa_card : (S.neighborFinset a).card = 2 := by
      rw [S.card_neighborFinset_eq_degree, hdeg_S a, hD134 a ha_mem]
    have hNa_eq : S.neighborFinset a = {0, 2} :=
      (Finset.eq_of_subset_of_card_le hNa (by rw [Finset.card_pair (by decide), hNa_card])).symm
    have hrem : ∀ x ∈ ({1, 3, 4} : Finset (Fin 5)),
        ∃ y ∈ ({1, 3, 4} : Finset (Fin 5)), y ≠ x := by decide
    obtain ⟨b, hb_mem, hba⟩ := hrem a ha_mem
    have hNb_sub : S.neighborFinset b ⊆ (({1, 3, 4} : Finset (Fin 5)).erase a).erase b := by
      intro w hw
      have hbw := (S.mem_neighborFinset b w).mp hw
      have hw0 : w ≠ 0 := fun h0 ↦ hba (deg_one_unique_neighbor (hdeg_S 0) (h0 ▸ hbw.symm) ha)
      have hw2 : w ≠ 2 := fun h2 ↦ hba (deg_one_unique_neighbor (hdeg_S 2) (h2 ▸ hbw.symm) hc)
      have hwa : w ≠ a := fun hwa ↦ by
        have hbNa : b ∈ S.neighborFinset a := (S.mem_neighborFinset a b).mpr (hwa ▸ hbw.symm)
        exact hnot_134 b hb_mem (hNa_eq ▸ hbNa)
      exact Finset.mem_erase.mpr ⟨hbw.ne.symm, Finset.mem_erase.mpr ⟨hwa, hmem134 w hw0 hw2⟩⟩
    have hNb_card : (S.neighborFinset b).card = 2 := by
      rw [S.card_neighborFinset_eq_degree, hdeg_S b, hD134 b hb_mem]
    have h_le1 : ∀ x ∈ ({1, 3, 4} : Finset (Fin 5)), ∀ y ∈ ({1, 3, 4} : Finset (Fin 5)),
        y ≠ x → ((({1, 3, 4} : Finset (Fin 5)).erase x).erase y).card = 1 := by decide
    have hle := Finset.card_le_card hNb_sub
    rw [h_le1 a ha_mem b hb_mem hba, hNb_card] at hle
    omega
  have hthird : ∀ x ∈ ({1, 3, 4} : Finset (Fin 5)), ∀ y ∈ ({1, 3, 4} : Finset (Fin 5)),
      x ≠ y → ∃ z ∈ ({1, 3, 4} : Finset (Fin 5)), z ≠ x ∧ z ≠ y := by decide
  obtain ⟨b, hb_mem, hba, hbc⟩ := hthird a ha_mem c hc_mem hac
  have hsub_ac : ∀ x ∈ ({1, 3, 4} : Finset (Fin 5)), ∀ y ∈ ({1, 3, 4} : Finset (Fin 5)),
      ∀ z ∈ ({1, 3, 4} : Finset (Fin 5)), x ≠ y → z ≠ x → z ≠ y →
        ∀ w : Fin 5, w ≠ 0 → w ≠ 2 → w ≠ z → w = x ∨ w = y := by decide
  have hNb_sub : S.neighborFinset b ⊆ {a, c} := by
    intro w hw
    have hbw := (S.mem_neighborFinset b w).mp hw
    have hw0 : w ≠ 0 := fun h0 ↦ hba (deg_one_unique_neighbor (hdeg_S 0) (h0 ▸ hbw.symm) ha)
    have hw2 : w ≠ 2 := fun h2 ↦ hbc (deg_one_unique_neighbor (hdeg_S 2) (h2 ▸ hbw.symm) hc)
    rcases hsub_ac a ha_mem c hc_mem b hb_mem hac hba hbc w hw0 hw2 hbw.ne.symm with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hNb_card : (S.neighborFinset b).card = 2 := by
    rw [S.card_neighborFinset_eq_degree, hdeg_S b, hD134 b hb_mem]
  have hNb_eq : S.neighborFinset b = {a, c} :=
    Finset.eq_of_subset_of_card_le hNb_sub (by rw [Finset.card_pair hac, hNb_card])
  have hba_adj : S.Adj b a :=
    (S.mem_neighborFinset b a).mp (hNb_eq ▸ Finset.mem_insert_self a {c})
  have hbc_adj : S.Adj b c :=
    (S.mem_neighborFinset b c).mp (hNb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  refine (connected_iff_exists_forall_reachable S).mpr ⟨0, fun w ↦ ?_⟩
  have h0a : S.Reachable 0 a := ha.reachable
  have h0b : S.Reachable 0 b := h0a.trans hba_adj.symm.reachable
  have h0c : S.Reachable 0 c := h0b.trans hbc_adj.reachable
  have h02 : S.Reachable 0 2 := h0c.trans hc.symm.reachable
  have hcover : ∀ x ∈ ({1, 3, 4} : Finset (Fin 5)), ∀ y ∈ ({1, 3, 4} : Finset (Fin 5)),
      ∀ z ∈ ({1, 3, 4} : Finset (Fin 5)), x ≠ y → z ≠ x → z ≠ y →
        ∀ w : Fin 5, w = 0 ∨ w = 2 ∨ w = x ∨ w = y ∨ w = z := by decide
  rcases hcover a ha_mem c hc_mem b hb_mem hac hba hbc w with
    rfl | rfl | rfl | rfl | rfl
  · exact Reachable.rfl
  · exact h02
  · exact h0a
  · exact h0c
  · exact h0b

private lemma adjSpectralRadius_lt_two_of_connected_deg_le_two {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hle : ∀ v, G.degree v ≤ 2) (hlt : ∃ v₀, G.degree v₀ < 2) :
    G.adjSpectralRadius < 2 := by
  obtain ⟨y, hy_pos, _, hy_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  have hsum_eig : G.adjSpectralRadius * ∑ v : V, y v = ∑ v : V, (G.degree v : ℝ) * y v := by
    calc
      G.adjSpectralRadius * ∑ v : V, y v
          = ∑ v : V, (G.adjMatrix ℝ *ᵥ y) v := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ by
              simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hy_eig v).symm
      _ = ∑ v : V, ∑ u ∈ G.neighborFinset v, y u :=
            Finset.sum_congr rfl fun v _ ↦ G.adjMatrix_mulVec_apply v y
      _ = ∑ u : V, (G.degree u : ℝ) * y u := by
            simp_rw [neighborFinset_eq_filter, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hdeg_u : G.degree u = (Finset.univ.filter fun v ↦ G.Adj v u).card := by
              rw [← G.card_neighborFinset_eq_degree, neighborFinset_eq_filter]
              congr 1; ext v; simp only [G.adj_comm]
            rw [hdeg_u, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
  obtain ⟨v₀, hv₀⟩ := hlt
  have hsum_lt : ∑ v : V, (G.degree v : ℝ) * y v < 2 * ∑ v : V, y v := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle v) (hy_pos v).le
    · have hv₀_lt : (G.degree v₀ : ℝ) < 2 := by exact_mod_cast hv₀
      exact mul_lt_mul_of_pos_right hv₀_lt (hy_pos v₀)
  have hy_sum_pos : 0 < ∑ v : V, y v :=
    Finset.sum_pos (fun v _ ↦ hy_pos v) Finset.univ_nonempty
  exact lt_of_mul_lt_mul_right (hsum_eig ▸ hsum_lt) hy_sum_pos.le

/-- Sharpness of the standing `Antitone D` assumption for sink extremality: on `Fin 5` with the
non-antitone sequence `D = ![1, 2, 1, 2, 2]`, the unique maximizer `K₂ ⊔ K₃` of `adjSpectralRadius`
has an outgoing positive switch `(0, 3, 1, 2)` and every other realization has strictly smaller
spectral radius (`< 2`), so no sink maximizes `adjSpectralRadius`. -/
theorem exists_not_antitone_no_sink_maximizes_adjSpectralRadius :
    ∃ (D : Fin 5 → ℕ), ¬ Antitone D ∧ (degSeqGraphSet D).Nonempty ∧
      ∀ (S : SimpleGraph (Fin 5)) (dS : DecidableRel S.Adj) (hS : S ∈ degSeqGraphSet D),
        (orientedDegSeqDigraph D).IsSink ⟨S, hS⟩ →
          ∃ (H : SimpleGraph (Fin 5)) (dH : DecidableRel H.Adj),
            H ∈ degSeqGraphSet D ∧ @adjSpectralRadius _ _ S dS < @adjSpectralRadius _ _ H dH := by
  let D : Fin 5 → ℕ := ![1, 2, 1, 2, 2]
  let Gmax : SimpleGraph (Fin 5) := fromEdgeSet {s((0 : Fin 5), 2), s(1, 3), s(3, 4), s(4, 1)}
  have hD_not : ¬ Antitone D := fun hanti ↦ by
    have h01 : D 1 ≤ D 0 := hanti (by decide)
    simp [D] at h01
  have hGmax : Gmax ∈ degSeqGraphSet D := by
    rw [mem_degSeqGraphSet_iff_degree]; intro v; fin_cases v <;> decide
  have hGmax_rho : 2 ≤ Gmax.adjSpectralRadius := by
    let v : Fin 5 → ℝ := ![0, 1, 0, 1, 1]
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 1; norm_num [v] at this
    refine Gmax.le_adjSpectralRadius_of_dotProduct_mulVec hv_ne ?_
    have hvdot : v ⬝ᵥ v = 3 := by simp [dotProduct, Fin.sum_univ_five, v]; norm_num
    have hGdot : v ⬝ᵥ (Gmax.adjMatrix ℝ *ᵥ v) = 6 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, adjMatrix_apply, v, Gmax]
      norm_num
    linarith
  refine ⟨D, hD_not, ⟨Gmax, hGmax⟩, fun S dS hS hS_sink ↦ ?_⟩
  refine ⟨Gmax, inferInstance, hGmax, ?_⟩
  have hnot02 := not_adj02_of_isSink_fin5_nonantitone hS hS_sink
  have hconn := connected_fin5_of_not_adj02 hS hnot02
  have hS_lt := @adjSpectralRadius_lt_two_of_connected_deg_le_two (Fin 5) _ _ S dS hconn
    (fun v ↦ by rw [@degree_eq_of_mem_degSeqGraphSet _ D S dS hS v]; fin_cases v <;> decide)
    ⟨0, by rw [@degree_eq_of_mem_degSeqGraphSet _ D S dS hS 0]; decide⟩
  exact hS_lt.trans_le hGmax_rho

end SpectralRadiusExtremal

/-! ### 6. Concrete Intended-Domain Non-Vacuity & Strict Local Extremum Witnesses -/

section IntendedDomainWitnesses

private lemma adjSpectralRadius_le_two_of_forall_degree_le_two {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2) :
    G.adjSpectralRadius ≤ 2 := by
  obtain ⟨x, hx_nn, hx1, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨v₀, -, hv₀_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hx_ne
  have hv₀_pos : 0 < x v₀ :=
    lt_of_lt_of_le ((hx_nn w).lt_of_ne' hw) (hv₀_max w (Finset.mem_univ w))
  have hrow : G.adjSpectralRadius * x v₀ = ∑ u ∈ G.neighborFinset v₀, x u := by
    simpa [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] using
      (congrFun hx_eig v₀).symm
  have hsum_le : ∑ u ∈ G.neighborFinset v₀, x u ≤ 2 * x v₀ := by
    calc
      ∑ u ∈ G.neighborFinset v₀, x u ≤ ∑ _u ∈ G.neighborFinset v₀, x v₀ :=
        Finset.sum_le_sum fun u _ ↦ hv₀_max u (Finset.mem_univ u)
      _ = (G.degree v₀ : ℝ) * x v₀ := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ 2 * x v₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg v₀)) hv₀_pos.le
  exact le_of_mul_le_mul_right (hrow.le.trans hsum_le) hv₀_pos

private lemma twoSwitch_k3_k2_degrees_pair (S : SimpleGraph (Fin 5))
    (hS : S = fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)})
    {i j k l : Fin 5} (hcan : S.CanTwoSwitch i j k l) :
    ((i = 0 ∨ i = 1 ∨ i = 2) ∧ (l = 0 ∨ l = 1 ∨ l = 2) ∧ (j = 3 ∨ j = 4) ∧ (k = 3 ∨ k = 4)) ∨
    ((i = 3 ∨ i = 4) ∧ (l = 3 ∨ l = 4) ∧ (j = 0 ∨ j = 1 ∨ j = 2) ∧ (k = 0 ∨ k = 1 ∨ k = 2)) := by
  have hcomp : ∀ u v : Fin 5,
      (fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)}).Adj u v →
        ((u = 0 ∨ u = 1 ∨ u = 2) ∧ (v = 0 ∨ v = 1 ∨ v = 2)) ∨
        ((u = 3 ∨ u = 4) ∧ (v = 3 ∨ v = 4)) := by decide
  have hcomp_not : ∀ u v : Fin 5, u ≠ v →
      ¬ (fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)}).Adj u v →
      ¬ (((u = 0 ∨ u = 1 ∨ u = 2) ∧ (v = 0 ∨ v = 1 ∨ v = 2)) ∨
         ((u = 3 ∨ u = 4) ∧ (v = 3 ∨ v = 4))) := by decide
  subst hS
  rcases hcan with ⟨_, hik, _, _, _, _, hil_adj, hjk_adj, hnik, _⟩
  have h_il := hcomp i l hil_adj
  have h_jk := hcomp j k hjk_adj
  have hn_ik := hcomp_not i k hik hnik
  rcases h_il with ⟨hi3, hl3⟩ | ⟨hi2, hl2⟩ <;> rcases h_jk with ⟨hj3, hk3⟩ | ⟨hj2, hk2⟩
  · exact absurd (Or.inl ⟨hi3, hk3⟩) hn_ik
  · exact Or.inl ⟨hi3, hl3, hj2, hk2⟩
  · exact Or.inr ⟨hi2, hl2, hj3, hk3⟩
  · exact absurd (Or.inr ⟨hi2, hk2⟩) hn_ik

private lemma k3_k2_secondZagrebIndex :
    (fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)}).secondZagrebIndex = 13 := by
  let S : SimpleGraph (Fin 5) := fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)}
  change S.secondZagrebIndex = 13
  have hE : ∀ {inst : Fintype S.edgeSet},
      @SimpleGraph.edgeFinset _ S inst = {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)} := by
    intro inst
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [@mem_edgeFinset (Fin 5) S s(u, v) inst, mem_edgeSet]
      fin_cases u <;> fin_cases v <;> decide
  have hd0 : S.degree 0 = 2 := by decide
  have hd1 : S.degree 1 = 2 := by decide
  have hd2 : S.degree 2 = 2 := by decide
  have hd3 : S.degree 3 = 1 := by decide
  have hd4 : S.degree 4 = 1 := by decide
  rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Sym2.lift_mk]
  change (S.degree 0 : ℝ) * (S.degree 1 : ℝ) +
    ((S.degree 1 : ℝ) * (S.degree 2 : ℝ) +
      ((S.degree 0 : ℝ) * (S.degree 2 : ℝ) + (S.degree 3 : ℝ) * (S.degree 4 : ℝ))) = 13
  rw [hd0, hd1, hd2, hd3, hd4]
  norm_num

private lemma k3_k2_strict_local_max
    (hS : fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)} ∈
      degSeqGraphSet ![2, 2, 2, 1, 1]) :
    let D : Fin 5 → ℕ := ![2, 2, 2, 1, 1]
    let S : SimpleGraph (Fin 5) := fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)}
    ∀ (H : degSeqGraphSet D) (dS : DecidableRel S.Adj) (dH : DecidableRel H.1.Adj),
      (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj ⟨S, hS⟩ H →
        @secondZagrebIndex _ _ H.1 dH < @secondZagrebIndex _ _ S dS ∧
        @zagrebIndexZ2 _ _ H.1 dH < @zagrebIndexZ2 _ _ S dS := by
  intro D S H dS dH hadj
  have hadj' := hadj
  rw [toSimpleGraphInclusive_orientedDegSeqDigraph_adj] at hadj'
  rcases hadj' with ⟨i, j, k, l, hcan, hEq⟩
  have hsub := @secondZagrebIndex_sub_of_posGraphSwitchStep 5 D S H.1 dS dH hS i j k l hcan hEq
  have hpair := twoSwitch_k3_k2_degrees_pair S rfl hcan
  have hprod_neg : ((D i : ℝ) - (D j : ℝ)) * ((D k : ℝ) - (D l : ℝ)) = -1 := by
    rcases hpair with ⟨hi3, hl3, hj2, hk2⟩ | ⟨hi2, hl2, hj3, hk3⟩
    · have hDi : (D i : ℝ) = 2 := by rcases hi3 with rfl | rfl | rfl <;> norm_num [D]
      have hDj : (D j : ℝ) = 1 := by rcases hj2 with rfl | rfl <;> norm_num [D]
      have hDk : (D k : ℝ) = 1 := by rcases hk2 with rfl | rfl <;> norm_num [D]
      have hDl : (D l : ℝ) = 2 := by rcases hl3 with rfl | rfl | rfl <;> norm_num [D]
      rw [hDi, hDj, hDk, hDl]; norm_num
    · have hDi : (D i : ℝ) = 1 := by rcases hi2 with rfl | rfl <;> norm_num [D]
      have hDj : (D j : ℝ) = 2 := by rcases hj3 with rfl | rfl | rfl <;> norm_num [D]
      have hDk : (D k : ℝ) = 2 := by rcases hk3 with rfl | rfl | rfl <;> norm_num [D]
      have hDl : (D l : ℝ) = 1 := by rcases hl2 with rfl | rfl <;> norm_num [D]
      rw [hDi, hDj, hDk, hDl]; norm_num
  have hM2_lt : @secondZagrebIndex _ _ H.1 dH < @secondZagrebIndex _ _ S dS := by linarith
  exact ⟨hM2_lt, (@zagrebIndexZ2_lt_iff_of_degSeq_adj 5 D H ⟨S, hS⟩ dH dS hadj.symm).mpr hM2_lt⟩

/-- Joint intended-domain non-vacuity witness on `Fin 5` with heterogeneous antitone degree
sequence `D = ![2, 2, 2, 1, 1]`:
* `P` (connected `P₅`) and `S` (`K₃ ⊔ K₂`) are non-isomorphic members of `degSeqGraphSet D`;
* `P → S` is an arc of `orientedDegSeqDigraph D` strictly increasing `M₂` (`12 < 13`) and `Z₂`;
* `S` is a strict local maximum of `M₂` and `Z₂`, hence a sink of `orientedDegSeqDigraph D`;
* `S.adjSpectralRadius = 2` attains the global maximum of `adjSpectralRadius` over
  `degSeqGraphSet D`, while `P.adjSpectralRadius < 2`. -/
theorem spectralRadius_fin5_intended_domain_witness :
    let D : Fin 5 → ℕ := ![2, 2, 2, 1, 1]
    let P : SimpleGraph (Fin 5) := fromEdgeSet {s((0 : Fin 5), 1), s(0, 3), s(1, 2), s(2, 4)}
    let S : SimpleGraph (Fin 5) := fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)}
    ∃ (hP : P ∈ degSeqGraphSet D) (hS : S ∈ degSeqGraphSet D),
      Antitone D ∧ (∃ i j, D i ≠ D j) ∧ IsEmpty (P ≃g S) ∧
      (orientedDegSeqDigraph D).Adj ⟨P, hP⟩ ⟨S, hS⟩ ∧
      P.secondZagrebIndex = 12 ∧ S.secondZagrebIndex = 13 ∧
      P.secondZagrebIndex < S.secondZagrebIndex ∧ zagrebIndexZ2 P < zagrebIndexZ2 S ∧
      (orientedDegSeqDigraph D).IsSink ⟨S, hS⟩ ∧
      (∀ (H : degSeqGraphSet D) (dS : DecidableRel S.Adj) (dH : DecidableRel H.1.Adj),
        (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj ⟨S, hS⟩ H →
          @secondZagrebIndex _ _ H.1 dH < @secondZagrebIndex _ _ S dS ∧
          @zagrebIndexZ2 _ _ H.1 dH < @zagrebIndexZ2 _ _ S dS) ∧
      S.adjSpectralRadius = 2 ∧ P.adjSpectralRadius < S.adjSpectralRadius ∧
      ∀ (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj],
        H ∈ degSeqGraphSet D → H.adjSpectralRadius ≤ S.adjSpectralRadius := by
  let D : Fin 5 → ℕ := ![2, 2, 2, 1, 1]
  let P : SimpleGraph (Fin 5) := fromEdgeSet {s((0 : Fin 5), 1), s(0, 3), s(1, 2), s(2, 4)}
  let S : SimpleGraph (Fin 5) := fromEdgeSet {s((0 : Fin 5), 1), s(1, 2), s(0, 2), s(3, 4)}
  have hD : Antitone D := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D]
  have hhet : ∃ i j : Fin 5, D i ≠ D j := ⟨0, 3, by decide⟩
  have hP : P ∈ degSeqGraphSet D := by
    rw [mem_degSeqGraphSet_iff_degree]; intro v; fin_cases v <;> decide
  have hS : S ∈ degSeqGraphSet D := by
    rw [mem_degSeqGraphSet_iff_degree]; intro v; fin_cases v <;> decide
  have hnoniso : IsEmpty (P ≃g S) := ⟨fun e ↦ by
    have hP_conn : P.Connected := by
      refine (connected_iff_exists_forall_reachable P).mpr ⟨0, fun w ↦ ?_⟩
      have h01 : P.Adj 0 1 := by decide
      have h03 : P.Adj 0 3 := by decide
      have h12 : P.Adj 1 2 := by decide
      have h24 : P.Adj 2 4 := by decide
      fin_cases w
      · exact Reachable.rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h03.reachable
      · exact (h01.reachable.trans h12.reachable).trans h24.reachable
    have hS_conn : S.Connected := (e.connected_iff).mp hP_conn
    obtain ⟨w⟩ := hS_conn 0 3
    have hS_comp : ∀ a b : Fin 5, S.Adj a b →
        (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) := by decide
    have hbad : ∀ {u v : Fin 5}, S.Walk u v →
        (u = 0 ∨ u = 1 ∨ u = 2) → (v = 0 ∨ v = 1 ∨ v = 2) := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | cons hab _ ih => exact ih (hS_comp _ _ hab hu)
    rcases hbad w (.inl rfl) with h | h | h <;> cases h⟩
  have hPS_can : P.CanTwoSwitch 0 4 2 3 := by decide
  have hPS_eq : S = P.twoSwitch 0 4 2 3 := by
    ext u v; rw [twoSwitch_adj]; fin_cases u <;> fin_cases v <;> decide
  have hPS_step : PosGraphSwitchStep P S :=
    posGraphSwitchStep_iff.mpr ⟨0, 4, 2, 3, by decide, by decide, hPS_can, hPS_eq⟩
  have hPS_adj : (orientedDegSeqDigraph D).Adj ⟨P, hP⟩ ⟨S, hS⟩ :=
    (orientedDegSeqDigraph_adj ⟨P, hP⟩ ⟨S, hS⟩).mpr hPS_step
  have hS_M2 : S.secondZagrebIndex = 13 := k3_k2_secondZagrebIndex
  have hP_M2 : P.secondZagrebIndex = 12 := by
    have hsub := secondZagrebIndex_sub_of_posGraphSwitchStep hP hPS_can hPS_eq
    have hD0 : (D 0 : ℝ) = 2 := by simp [D]
    have hD4 : (D 4 : ℝ) = 1 := by simp [D]
    have hD2 : (D 2 : ℝ) = 2 := by simp [D]
    have hD3 : (D 3 : ℝ) = 1 := by simp [D]
    rw [hS_M2, hD0, hD4, hD2, hD3] at hsub
    linarith
  have hM2_lt : P.secondZagrebIndex < S.secondZagrebIndex := by linarith
  have hZ2_lt : zagrebIndexZ2 P < zagrebIndexZ2 S := by
    have hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj ⟨P, hP⟩ ⟨S, hS⟩ :=
      (toSimpleGraphInclusive_orientedDegSeqDigraph_adj D ⟨P, hP⟩ ⟨S, hS⟩).mpr
        hPS_step.adjTwoSwitch
    exact (@zagrebIndexZ2_lt_iff_of_degSeq_adj 5 D ⟨P, hP⟩ ⟨S, hS⟩ inferInstance inferInstance
      hadj).mpr hM2_lt
  have hS_strict := k3_k2_strict_local_max hS
  have hS_sink : (orientedDegSeqDigraph D).IsSink ⟨S, hS⟩ :=
    isSink_of_strict_local_max_secondZagrebIndex hD fun H dS dH hadj ↦ (hS_strict H dS dH hadj).1
  have hS_ge2 : 2 ≤ S.adjSpectralRadius := by
    let v : Fin 5 → ℝ := ![1, 1, 1, 0, 0]
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [v] at this
    refine S.le_adjSpectralRadius_of_dotProduct_mulVec hv_ne ?_
    have hvdot : v ⬝ᵥ v = 3 := by simp [dotProduct, Fin.sum_univ_five, v]; norm_num
    have hSdot : v ⬝ᵥ (S.adjMatrix ℝ *ᵥ v) = 6 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, adjMatrix_apply, v, S]
      norm_num
    linarith
  have hS_max : ∀ (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj],
      H ∈ degSeqGraphSet D → H.adjSpectralRadius ≤ S.adjSpectralRadius := by
    intro H _ hH
    have hH_le2 : H.adjSpectralRadius ≤ 2 :=
      adjSpectralRadius_le_two_of_forall_degree_le_two H fun v ↦ by
        rw [degree_eq_of_mem_degSeqGraphSet hH v]; fin_cases v <;> decide
    exact hH_le2.trans hS_ge2
  have hS_rho : S.adjSpectralRadius = 2 :=
    le_antisymm
      (adjSpectralRadius_le_two_of_forall_degree_le_two S fun v ↦ by
        rw [degree_eq_of_mem_degSeqGraphSet hS v]; fin_cases v <;> decide)
      hS_ge2
  have hP_rho_lt : P.adjSpectralRadius < S.adjSpectralRadius := by
    let e : P ≃g pathGraph 5 :=
      { toFun := ![1, 2, 3, 0, 4]
        invFun := ![3, 0, 1, 2, 4]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
    rw [e.adjSpectralRadius_eq, adjSpectralRadius_pathGraph (by norm_num), hS_rho,
      show Real.pi / (((5 : ℕ) : ℝ) + 1) = Real.pi / 6 by push_cast; ring, Real.cos_pi_div_six]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact ⟨hP, hS, hD, hhet, hnoniso, hPS_adj, hP_M2, hS_M2, hM2_lt, hZ2_lt, hS_sink, hS_strict,
    hS_rho, hP_rho_lt, hS_max⟩

private lemma twoSwitch_k2_3_degrees_pair (K : SimpleGraph (Fin 5))
    (hK : K = fromEdgeSet {s((0 : Fin 5), 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)})
    {i j k l : Fin 5} (hcan : K.CanTwoSwitch i j k l) :
    ((i = 0 ∨ i = 1) ∧ (l = 2 ∨ l = 3 ∨ l = 4) ∧ (j = 2 ∨ j = 3 ∨ j = 4) ∧
      (k = 0 ∨ k = 1)) ∨
    ((i = 2 ∨ i = 3 ∨ i = 4) ∧ (l = 0 ∨ l = 1) ∧ (j = 0 ∨ j = 1) ∧
      (k = 2 ∨ k = 3 ∨ k = 4)) := by
  have hcomp : ∀ u v : Fin 5,
      (fromEdgeSet {s((0 : Fin 5), 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)}).Adj u v →
        ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
        ((u = 2 ∨ u = 3 ∨ u = 4) ∧ (v = 0 ∨ v = 1)) := by decide
  have hcomp_not : ∀ u v : Fin 5, u ≠ v →
      ¬ (fromEdgeSet
          {s((0 : Fin 5), 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)}).Adj u v →
      ¬ (((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
         ((u = 2 ∨ u = 3 ∨ u = 4) ∧ (v = 0 ∨ v = 1))) := by decide
  subst hK
  rcases hcan with ⟨_, hik, _, _, _, _, hil_adj, hjk_adj, hnik, _⟩
  rcases hcomp i l hil_adj with ⟨hi01, hl234⟩ | ⟨hi234, hl01⟩ <;>
    rcases hcomp j k hjk_adj with ⟨hj01, hk234⟩ | ⟨hj234, hk01⟩
  · exact absurd (Or.inl ⟨hi01, hk234⟩) (hcomp_not i k hik hnik)
  · exact Or.inl ⟨hi01, hl234, hj234, hk01⟩
  · exact Or.inr ⟨hi234, hl01, hj01, hk234⟩
  · exact absurd (Or.inr ⟨hi234, hk01⟩) (hcomp_not i k hik hnik)

private lemma k2_3_secondZagrebIndex :
    (fromEdgeSet
        {s((0 : Fin 5), 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)}).secondZagrebIndex =
      36 := by
  let K : SimpleGraph (Fin 5) :=
    fromEdgeSet {s((0 : Fin 5), 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)}
  change K.secondZagrebIndex = 36
  have hE : ∀ {inst : Fintype K.edgeSet},
      @SimpleGraph.edgeFinset _ K inst =
        {s((0 : Fin 5), 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)} := by
    intro inst
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [@mem_edgeFinset (Fin 5) K s(u, v) inst, mem_edgeSet]
      fin_cases u <;> fin_cases v <;> decide
  have hd0 : K.degree 0 = 3 := by decide
  have hd1 : K.degree 1 = 3 := by decide
  have hd2 : K.degree 2 = 2 := by decide
  have hd3 : K.degree 3 = 2 := by decide
  have hd4 : K.degree 4 = 2 := by decide
  rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Sym2.lift_mk]
  change (K.degree 0 : ℝ) * (K.degree 2 : ℝ) +
    ((K.degree 0 : ℝ) * (K.degree 3 : ℝ) +
      ((K.degree 0 : ℝ) * (K.degree 4 : ℝ) +
        ((K.degree 1 : ℝ) * (K.degree 2 : ℝ) +
          ((K.degree 1 : ℝ) * (K.degree 3 : ℝ) + (K.degree 1 : ℝ) * (K.degree 4 : ℝ))))) = 36
  rw [hd0, hd1, hd2, hd3, hd4]
  norm_num

/-- Strict-local-minimum source witness on `Fin 5` with `D = ![3, 3, 2, 2, 2]`:
the complete bipartite graph `K_{2, 3}` is a strict local minimum of `M₂` (`36 < 37`) and `Z₂`,
hence a source of `orientedDegSeqDigraph D`. -/
theorem completeBipartite_fin5_strict_local_min_witness :
    let D : Fin 5 → ℕ := ![3, 3, 2, 2, 2]
    let K : SimpleGraph (Fin 5) :=
      fromEdgeSet {s((0 : Fin 5), 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)}
    ∃ hK : K ∈ degSeqGraphSet D, Antitone D ∧ K.secondZagrebIndex = 36 ∧
      (∀ (H : degSeqGraphSet D) (dK : DecidableRel K.Adj) (dH : DecidableRel H.1.Adj),
        (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj ⟨K, hK⟩ H →
          @secondZagrebIndex _ _ K dK < @secondZagrebIndex _ _ H.1 dH ∧
          @zagrebIndexZ2 _ _ K dK < @zagrebIndexZ2 _ _ H.1 dH) ∧
      (orientedDegSeqDigraph D).IsSource ⟨K, hK⟩ := by
  let D : Fin 5 → ℕ := ![3, 3, 2, 2, 2]
  let K : SimpleGraph (Fin 5) :=
    fromEdgeSet {s((0 : Fin 5), 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)}
  have hD : Antitone D := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D]
  have hK : K ∈ degSeqGraphSet D := by
    rw [mem_degSeqGraphSet_iff_degree]; intro v; fin_cases v <;> decide
  have hK_M2 : K.secondZagrebIndex = 36 := k2_3_secondZagrebIndex
  have hK_strict : ∀ (H : degSeqGraphSet D) (dK : DecidableRel K.Adj) (dH : DecidableRel H.1.Adj),
      (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj ⟨K, hK⟩ H →
        @secondZagrebIndex _ _ K dK < @secondZagrebIndex _ _ H.1 dH ∧
        @zagrebIndexZ2 _ _ K dK < @zagrebIndexZ2 _ _ H.1 dH := by
    intro H dK dH hadj
    have hadj' := hadj
    rw [toSimpleGraphInclusive_orientedDegSeqDigraph_adj] at hadj'
    rcases hadj' with ⟨i, j, k, l, hcan, hEq⟩
    have hsub := @secondZagrebIndex_sub_of_posGraphSwitchStep 5 D K H.1 dK dH hK i j k l hcan hEq
    have hpair := twoSwitch_k2_3_degrees_pair K rfl hcan
    have hprod_pos : ((D i : ℝ) - (D j : ℝ)) * ((D k : ℝ) - (D l : ℝ)) = 1 := by
      rcases hpair with ⟨hi2, hl3, hj3, hk2⟩ | ⟨hi3, hl2, hj2, hk3⟩
      · have hDi : (D i : ℝ) = 3 := by rcases hi2 with rfl | rfl <;> norm_num [D]
        have hDj : (D j : ℝ) = 2 := by rcases hj3 with rfl | rfl | rfl <;> norm_num [D]
        have hDk : (D k : ℝ) = 3 := by rcases hk2 with rfl | rfl <;> norm_num [D]
        have hDl : (D l : ℝ) = 2 := by rcases hl3 with rfl | rfl | rfl <;> norm_num [D]
        rw [hDi, hDj, hDk, hDl]; norm_num
      · have hDi : (D i : ℝ) = 2 := by rcases hi3 with rfl | rfl | rfl <;> norm_num [D]
        have hDj : (D j : ℝ) = 3 := by rcases hj2 with rfl | rfl <;> norm_num [D]
        have hDk : (D k : ℝ) = 2 := by rcases hk3 with rfl | rfl | rfl <;> norm_num [D]
        have hDl : (D l : ℝ) = 3 := by rcases hl2 with rfl | rfl <;> norm_num [D]
        rw [hDi, hDj, hDk, hDl]; norm_num
    have hM2_lt : @secondZagrebIndex _ _ K dK < @secondZagrebIndex _ _ H.1 dH := by linarith
    exact ⟨hM2_lt, (@zagrebIndexZ2_lt_iff_of_degSeq_adj 5 D ⟨K, hK⟩ H dK dH hadj).mpr hM2_lt⟩
  exact ⟨hK, hD, hK_M2, hK_strict,
    isSource_of_strict_local_min_secondZagrebIndex hD fun H dK dH hadj ↦ (hK_strict H dK dH hadj).1⟩

end IntendedDomainWitnesses

end Papers.arxiv_2212_07706
