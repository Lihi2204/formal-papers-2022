module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Illanes, Benjamin Vejnar, "The
   hyperspace of non-blockers of singletons, all the possible examples", arXiv:2212.07077,
   https://arxiv.org/abs/2212.07077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07077.ChainCompactum

import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.ConnectedComponents

/-!
# Characterization of Non-Blockers of Singletons and Main Theorem

This module completes the proof of the main theorem of Illanes and Vejnar (`arXiv:2212.07077`): for
every separable completely metrizable space `Z`, there exists a metric continuum `X` whose
hyperspace `nonBlockerSet X` of non-blockers of singletons is homeomorphic to `Z`.

1. **Four-case classification of non-blockers in `ChainSpace`**:
   - Case 1 (`notMem_nonBlockerSet_of_not_subset_qBaseSub`): any nonempty compact subset meeting a
     pseudo-arc piece outside `qBaseSub` blocks a point in an interior composant of that piece.
   - Case 2 (`notMem_nonBlockerSet_of_nontrivial`): any subset of `qBaseSub` containing at least two
     distinct points blocks points in the connecting two-ended chain `B_{U, V}`.
   - Case 3 (`notMem_nonBlockerSet_of_singleton_notMem_range`): any singleton `{qSub x}` with
     `x ∉ range e` blocks every point of the corresponding one-ended chain `A_{C_k}`.
   - Case 4 (`singleton_mem_nonBlockerSet`): every singleton `{qSub (e z₀)}` with `z₀ : Z`
     belongs to `nonBlockerSet (ChainSpace e he he0)`.
2. **Exact identification and main realization theorem**: `nonBlockerSet_chainSpace_eq` identifies
   `nonBlockerSet (ChainSpace e he he0)` with `{ {qSub (e z)} | z : Z }`, and `main_theorem`
   equips `ChainSpace` with a compatible metric and constructs `nonBlockerSet X ≃ₜ Z`.

## Main declarations

- `notMem_nonBlockerSet_of_not_subset_qBaseSub`, `notMem_nonBlockerSet_of_nontrivial`,
  `notMem_nonBlockerSet_of_singleton_notMem_range`, `singleton_mem_nonBlockerSet`.
- `nonBlockerSet_chainSpace_eq`.
- `main_theorem`.

## Source correspondence

- Specification file: `main.tex`
- Section 3 (Cases 1–4 and equality $NB(F_1(X)) = F_1(Z)$):
  `notMem_nonBlockerSet_of_not_subset_qBaseSub`, `notMem_nonBlockerSet_of_nontrivial`,
  `notMem_nonBlockerSet_of_singleton_notMem_range`, `singleton_mem_nonBlockerSet`,
  `nonBlockerSet_chainSpace_eq`.
- Section 1, Theorem 1.1: `main_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07077

open Set Topology TopologicalSpace

section NonBlockerClassification

private lemma interior_singleton_eq_empty {X : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [Nontrivial X] (a : X) :
    interior ({a} : Set X) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx_eq : x = a := interior_subset hx
  subst hx_eq
  have hopen : IsOpen ({x} : Set X) :=
    (subset_antisymm interior_subset (singleton_subset_iff.mpr hx)) ▸ isOpen_interior
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hopen⟩
  have huniv : ({x} : Set X) = univ :=
    (isClopen_iff.mp hclopen).resolve_left (singleton_ne_empty x)
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy (mem_singleton_iff.mp (huniv.symm ▸ mem_univ y))

private lemma not_mem_nonBlockerSet_of_piece
    {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    {e : Z → HilbertCube} {he : IsEmbedding e} {he0 : ∀ z : Z, e z 0 = 0}
    {ψ : PseudoArc → ChainSpace e he he0}
    (hψ_emb : IsEmbedding ψ)
    (hψ_int : IsOpen (range ψ \ {ψ pseudoArcLeftBase, ψ pseudoArcRightBase}))
    (hψ_ne_univ : range ψ ≠ univ)
    {B : NonemptyCompacts (ChainSpace e he he0)}
    (hs_range : ∃ s ∈ (B : Set (ChainSpace e he he0)), s ∈ range ψ) :
    B ∉ nonBlockerSet (ChainSpace e he he0) := by
  intro hB
  have hB_int : interior (B : Set (ChainSpace e he he0)) = ∅ :=
    interior_eq_empty_of_mem_nonBlockerSet hB
  let p := pseudoArcLeftBase
  let q := pseudoArcRightBase
  let W : Set (ChainSpace e he he0) := range ψ \ {ψ p, ψ q}
  have hW_ne : W.Nonempty := by
    obtain ⟨t', -, ht'p, ht'q⟩ := isIndecomposable_pseudoArc.exists_notMem_composant_pair
      p q univ_nonempty isOpen_univ
    have hne_p : t' ≠ p := fun h ↦ ht'p (h ▸ mem_composant_self p)
    have hne_q : t' ≠ q := fun h ↦ ht'q (h ▸ mem_composant_self q)
    refine ⟨ψ t', mem_range_self t', ?_⟩
    rintro (h1 | h2)
    · exact hne_p (hψ_emb.injective h1)
    · exact hne_q (hψ_emb.injective h2)
  have hWB_open : IsOpen (W \ (B : Set (ChainSpace e he he0))) :=
    hψ_int.inter B.isCompact.isClosed.isOpen_compl
  have hWB_ne : (W \ (B : Set (ChainSpace e he he0))).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_empty
    have hsub := interior_maximal h_empty hψ_int
    rw [hB_int] at hsub
    obtain ⟨x, hx⟩ := hW_ne
    exact hsub hx
  let U₀ : Set PseudoArc := ψ ⁻¹' (W \ (B : Set (ChainSpace e he he0)))
  have hU₀_open : IsOpen U₀ := hWB_open.preimage hψ_emb.continuous
  have hU₀_ne : U₀.Nonempty := by
    obtain ⟨y, hyW, hyB⟩ := hWB_ne
    obtain ⟨t, rfl⟩ := hyW.1
    exact ⟨t, hyW, hyB⟩
  obtain ⟨t₀, ht₀U₀, ht₀p, ht₀q⟩ :=
    isIndecomposable_pseudoArc.exists_notMem_composant_pair p q hU₀_ne hU₀_open
  have hF_cl : IsClosed (range ψ) := by
    rw [← image_univ]
    exact (isCompact_univ.image hψ_emb.continuous).isClosed
  have hcompl_ne : (range ψ)ᶜ.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h_empty
    exact hψ_ne_univ h_empty
  have hd_t₀ : DoesNotBlock B (ψ t₀) := (mem_nonBlockerSet_iff.mp hB).2 (ψ t₀) ht₀U₀.2
  obtain ⟨w, hw_compl, hw_union⟩ :=
    hd_t₀.dense.inter_open_nonempty (range ψ)ᶜ hF_cl.isOpen_compl hcompl_ne
  simp only [mem_iUnion, exists_prop] at hw_union
  obtain ⟨E, hE, ht₀E, hE_sub, hwE⟩ := hw_union
  have hnot_sub : ¬ E ⊆ W := fun hsub ↦ hw_compl (sdiff_subset (hsub hwE))
  obtain ⟨z, hzC, hz_fr⟩ := exists_mem_sdiff_connectedComponentIn_of_isClosed hE.isClosed
    hE.isConnected hψ_int hF_cl sdiff_subset ⟨ht₀E, ht₀U₀.1⟩ hnot_sub
  let D : Set (ChainSpace e he he0) := connectedComponentIn (E ∩ range ψ) (ψ t₀)
  let D₀ : Set PseudoArc := ψ ⁻¹' D
  have hD_cl : IsClosed D := (hE.isClosed.inter hF_cl).connectedComponentIn
  have hD_sub_range : D ⊆ range ψ := (connectedComponentIn_subset _ _).trans inter_subset_right
  have hD_img : ψ '' D₀ = D := image_preimage_eq_iff.mpr hD_sub_range
  have hD₀_cl : IsClosed D₀ := hD_cl.preimage hψ_emb.continuous
  have hD₀_conn : IsPreconnected D₀ :=
    hψ_emb.isInducing.isPreconnected_image.mp (hD_img.symm ▸ isPreconnected_connectedComponentIn)
  have ht₀D : t₀ ∈ D₀ := mem_connectedComponentIn ⟨ht₀E, mem_range_self t₀⟩
  have hD₀_cont : IsContinuum D₀ := ⟨⟨t₀, ht₀D⟩, hD₀_cl.isCompact, ⟨⟨t₀, ht₀D⟩, hD₀_conn⟩⟩
  have hD₀_ne_univ : D₀ ≠ univ := by
    obtain ⟨s, hsB, u₀, rfl⟩ := hs_range
    intro huniv
    have hu₀D : u₀ ∈ D₀ := huniv.symm ▸ mem_univ u₀
    have hu₀E : ψ u₀ ∈ E := (connectedComponentIn_subset _ _ hu₀D).1
    exact hE_sub hu₀E hsB
  rcases hz_fr with ⟨⟨b, rfl⟩, hzb⟩
  have hb_mem : ψ b ∈ ({ψ p, ψ q} : Set (ChainSpace e he he0)) := by
    by_contra hnot
    exact hzb ⟨mem_range_self b, hnot⟩
  rcases hb_mem with hbp | hbq
  · have hpD₀ : p ∈ D₀ := by
      change ψ p ∈ D
      exact hbp ▸ hzC
    exact ht₀p (mem_composant_of_isContinuum hD₀_cont hD₀_ne_univ hpD₀ ht₀D)
  · have hqD₀ : q ∈ D₀ := by
      change ψ q ∈ D
      exact hbq ▸ hzC
    exact ht₀q (mem_composant_of_isContinuum hD₀_cont hD₀_ne_univ hqD₀ ht₀D)

variable {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
  (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0)

/-- Case 1: Any nonempty compact subset `B` of `ChainSpace` not contained in `qBaseSub` blocks a
point in an interior composant of a piece meeting `B`. -/
theorem notMem_nonBlockerSet_of_not_subset_qBaseSub
    {B : NonemptyCompacts (ChainSpace e he he0)}
    (hnot : ¬ (B : Set (ChainSpace e he he0)) ⊆ qBaseSub e he he0) :
    B ∉ nonBlockerSet (ChainSpace e he he0) := by
  obtain ⟨s, hsB, hsQ⟩ := not_subset.mp hnot
  rcases mem_qBaseSub_or_exists_piece e he he0 s with hq | ⟨k, n, hpiece⟩ |
      ⟨U, V, hUV, n, hpiece⟩
  · exact False.elim (hsQ hq)
  · refine not_mem_nonBlockerSet_of_piece (isEmbedding_oneEndPieceMap e he he0 k n)
      (isOpen_oneEndPiece_interior e he he0 k n) ?_ ⟨s, hsB, hpiece⟩
    intro huniv
    have hmem : qSub e he he0 hilbertCubeZero ∈ range (oneEndPieceMap e he he0 k n) :=
      huniv.symm ▸ mem_univ _
    exact Set.disjoint_left.mp (oneEndChainSub_disjoint_qBaseSub e he he0 k)
      (range_oneEndPieceMap_subset_oneEndChainSub e he he0 k n hmem)
      (mem_range_self hilbertCubeZero)
  · refine not_mem_nonBlockerSet_of_piece (isEmbedding_twoEndPieceMap e he he0 U V hUV n)
      (isOpen_twoEndPiece_interior e he he0 U V hUV n) ?_ ⟨s, hsB, hpiece⟩
    intro huniv
    have hmem : qSub e he he0 hilbertCubeZero ∈ range (twoEndPieceMap e he he0 U V hUV n) :=
      huniv.symm ▸ mem_univ _
    exact Set.disjoint_left.mp (twoEndChainSub_disjoint_qBaseSub e he he0 U V)
      (range_twoEndPieceMap_subset_twoEndChainSub e he he0 U V hUV n hmem)
      (mem_range_self hilbertCubeZero)

/-- Case 2: Any subset `B` of `qBaseSub` with at least two distinct points blocks points on the
connecting two-ended chain `B_{U, V}`. -/
theorem notMem_nonBlockerSet_of_nontrivial
    {B : NonemptyCompacts (ChainSpace e he he0)}
    (hsub : (B : Set (ChainSpace e he he0)) ⊆ qBaseSub e he he0)
    (hnt : (B : Set (ChainSpace e he he0)).Nontrivial) :
    B ∉ nonBlockerSet (ChainSpace e he he0) := by
  intro hB
  obtain ⟨s₁, hs₁B, s₂, hs₂B, hs₁₂⟩ := hnt
  obtain ⟨x₁, rfl⟩ := hsub hs₁B
  obtain ⟨x₂, rfl⟩ := hsub hs₂B
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hs₁₂ (congrArg (qSub e he he0) h)
  obtain ⟨U, V, hx₁U, hx₂V, hUV⟩ := exists_cubeBox_pair_disjoint_closure hx₁₂
  let r : ChainSpace e he he0 := twoEndPieceMap e he he0 U V hUV 0 pseudoArcLeftBase
  have hr_notB : r ∉ (B : Set (ChainSpace e he he0)) := fun hrB ↦
    Set.disjoint_left.mp (twoEndChainSub_disjoint_qBaseSub e he he0 U V)
      (range_twoEndPieceMap_subset_twoEndChainSub e he he0 U V hUV 0 (mem_range_self _))
      (hsub hrB)
  let W₀ : Set (ChainSpace e he he0) :=
    chainVal e he he0 ⁻¹' openChainStrip (evenChainIdx 0)
  have hW₀_open : IsOpen W₀ :=
    (isOpen_openChainStrip (evenChainIdx 0)).preimage (continuous_chainVal e he he0)
  have hW₀_ne : W₀.Nonempty := by
    refine ⟨oneEndPieceMap e he he0 0 0 pseudoArcLeftBase, ?_⟩
    rw [mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff]
  have hd_r : DoesNotBlock B r := (mem_nonBlockerSet_iff.mp hB).2 r hr_notB
  obtain ⟨w, hwW₀, hw_union⟩ := hd_r.dense.inter_open_nonempty W₀ hW₀_open hW₀_ne
  simp only [mem_iUnion, exists_prop] at hw_union
  obtain ⟨E, hE, hrE, hE_sub, hwE⟩ := hw_union
  have hw_not_B : w ∉ twoEndChainSub e he he0 U V := by
    intro hw2
    rcases (mem_twoEndChainSub_iff e he he0 hUV).mp hw2 with ⟨n, y, rfl⟩
    rw [mem_preimage, chainVal_twoEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff] at hwW₀
    exact evenChainIdx_ne_oddChainIdx 0 U V hwW₀.symm
  have hinter : (E ∩ twoEndChainSub e he he0 U V).Nonempty :=
    ⟨r, hrE, range_twoEndPieceMap_subset_twoEndChainSub e he he0 U V hUV 0 (mem_range_self _)⟩
  have hcompl : (E ∩ (twoEndChainSub e he he0 U V)ᶜ).Nonempty := ⟨w, hwE, hw_not_B⟩
  rcases twoEndChainSub_escape e he he0 hUV hE hinter hcompl with hU_sub | hV_sub
  · have hs₁E : qSub e he he0 x₁ ∈ E := hU_sub (mem_image_of_mem _ (subset_closure hx₁U))
    exact hE_sub hs₁E hs₁B
  · have hs₂E : qSub e he he0 x₂ ∈ E := hV_sub (mem_image_of_mem _ (subset_closure hx₂V))
    exact hE_sub hs₂E hs₂B

/-- Case 3: Any singleton `{qSub x}` with `x ∉ range e` blocks every point of the corresponding
one-ended chain `A_{C_k}`. -/
theorem notMem_nonBlockerSet_of_singleton_notMem_range {x : HilbertCube} (hx : x ∉ range e) :
    ({qSub e he he0 x} : NonemptyCompacts (ChainSpace e he he0)) ∉
      nonBlockerSet (ChainSpace e he he0) := by
  intro hB
  let B : NonemptyCompacts (ChainSpace e he he0) := {qSub e he he0 x}
  have hx_iUnion : x ∈ ⋃ k : ℕ, chainCover e he he0 k := (chainCover_iUnion e he he0).symm ▸ hx
  obtain ⟨k, hxk⟩ := mem_iUnion.mp hx_iUnion
  let r : ChainSpace e he he0 := oneEndPieceMap e he he0 k 0 pseudoArcLeftBase
  have hr_notB : r ∉ (B : Set (ChainSpace e he he0)) := by
    intro hrB
    have hq_mem : r ∈ qBaseSub e he he0 := by
      have hreq : r = qSub e he he0 x := hrB
      exact hreq ▸ mem_range_self x
    exact Set.disjoint_left.mp (oneEndChainSub_disjoint_qBaseSub e he he0 k)
      (range_oneEndPieceMap_subset_oneEndChainSub e he he0 k 0 (mem_range_self _)) hq_mem
  let W₁ : Set (ChainSpace e he he0) :=
    chainVal e he he0 ⁻¹' openChainStrip (evenChainIdx (k + 1))
  have hW₁_open : IsOpen W₁ :=
    (isOpen_openChainStrip (evenChainIdx (k + 1))).preimage (continuous_chainVal e he he0)
  have hW₁_ne : W₁.Nonempty := by
    refine ⟨oneEndPieceMap e he he0 (k + 1) 0 pseudoArcLeftBase, ?_⟩
    rw [mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff]
  have hd_r : DoesNotBlock B r := (mem_nonBlockerSet_iff.mp hB).2 r hr_notB
  obtain ⟨w, hwW₁, hw_union⟩ := hd_r.dense.inter_open_nonempty W₁ hW₁_open hW₁_ne
  simp only [mem_iUnion, exists_prop] at hw_union
  obtain ⟨E, hE, hrE, hE_sub, hwE⟩ := hw_union
  have hw_not_A : w ∉ oneEndChainSub e he he0 k := by
    intro hw1
    rcases (mem_oneEndChainSub_iff e he he0).mp hw1 with ⟨n, y, rfl⟩
    rw [mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff] at hwW₁
    have hk_eq : k = k + 1 := evenChainIdx_injective hwW₁
    omega
  have hinter : (E ∩ oneEndChainSub e he he0 k).Nonempty :=
    ⟨r, hrE, range_oneEndPieceMap_subset_oneEndChainSub e he he0 k 0 (mem_range_self _)⟩
  have hcompl : (E ∩ (oneEndChainSub e he he0 k)ᶜ).Nonempty := ⟨w, hwE, hw_not_A⟩
  have hcov := oneEndChainSub_escape e he he0 hE hinter hcompl
  have hxE : qSub e he he0 x ∈ E := hcov (mem_image_of_mem _ hxk)
  exact hE_sub hxE (NonemptyCompacts.mem_singleton _ _ |>.mpr rfl)

private lemma exists_continuum_connecting_qSub (z₀ : Z) {w_q : HilbertCube} (hw_ne : w_q ≠ e z₀) :
    ∃ K : Set (ChainSpace e he he0), IsContinuum K ∧
      qSub e he he0 hilbertCubeOne ∈ K ∧ qSub e he he0 w_q ∈ K ∧
      K ⊆ (({qSub e he he0 (e z₀)} : NonemptyCompacts (ChainSpace e he he0)) :
        Set (ChainSpace e he he0))ᶜ := by
  let s := qSub e he he0 (e z₀)
  let z_ref := qSub e he he0 hilbertCubeOne
  have hz_ref_ne : z_ref ≠ s := fun h ↦
    hilbertCubeOne_notMem_range e he0 ⟨z₀, (qSub_injective e he he0 h).symm⟩
  by_cases hw1 : w_q = hilbertCubeOne
  · subst hw1
    refine ⟨{z_ref}, isContinuum_iff.mpr ⟨singleton_nonempty _, isCompact_singleton,
      isConnected_singleton⟩, mem_singleton z_ref, mem_singleton z_ref, fun x hx hxs ↦ ?_⟩
    have hxz : x = z_ref := mem_singleton_iff.mp hx
    have hxs' : x = s := hxs
    exact hz_ref_ne (hxz.symm.trans hxs')
  · have hsw : e z₀ ≠ w_q := hw_ne.symm
    have hs1 : e z₀ ≠ hilbertCubeOne := fun h ↦
      hilbertCubeOne_notMem_range e he0 ⟨z₀, h⟩
    obtain ⟨U, V, hwU, h1V, hUV, hsU, hsV⟩ :=
      exists_cubeBox_pair_disjoint_closure_avoiding hw1 hsw hs1
    refine ⟨closure (twoEndChainSub e he he0 U V),
      isContinuum_closure_twoEndChainSub e he he0 U V hUV,
      qSub_image_closure_right_subset_closure_twoEndChainSub e he he0 U V hUV
        (mem_image_of_mem _ (subset_closure h1V)),
      qSub_image_closure_left_subset_closure_twoEndChainSub e he he0 U V hUV
        (mem_image_of_mem _ (subset_closure hwU)),
      fun x hx hxs ↦ ?_⟩
    have hxs_eq : x = s := hxs
    subst hxs_eq
    rcases closure_twoEndChainSub_subset e he he0 U V hUV hx with hsB | ⟨q, hq, hqe⟩
    · exact Set.disjoint_left.mp (twoEndChainSub_disjoint_qBaseSub e he he0 U V) hsB
        (mem_range_self (e z₀))
    · have hq_eq : q = e z₀ := qSub_injective e he he0 hqe
      subst hq_eq
      rcases hq with hqU | hqV
      · exact hsU hqU
      · exact hsV hqV

/-- Case 4: Every singleton `{qSub (e z₀)}` (`z₀ : Z`) belongs to
`nonBlockerSet (ChainSpace e he he0)`. -/
theorem singleton_mem_nonBlockerSet (z₀ : Z) :
    ({qSub e he he0 (e z₀)} : NonemptyCompacts (ChainSpace e he he0)) ∈
      nonBlockerSet (ChainSpace e he he0) := by
  let s := qSub e he he0 (e z₀)
  let B : NonemptyCompacts (ChainSpace e he he0) := {s}
  have hB_ne : (B : Set (ChainSpace e he he0)) ≠ univ := by
    intro h
    obtain ⟨t, ht⟩ := exists_ne s
    have hmem : t ∈ (B : Set (ChainSpace e he he0)) := h.symm ▸ mem_univ t
    exact ht hmem
  have hB_int : interior (B : Set (ChainSpace e he he0)) = ∅ :=
    interior_singleton_eq_empty s
  let z_ref := qSub e he he0 hilbertCubeOne
  refine mem_nonBlockerSet_of_forall_isContinuum_connecting hB_ne hB_int z_ref fun w hw ↦ ?_
  have hws : w ≠ s := fun h ↦ hw (h ▸ mem_singleton s)
  rcases mem_qBaseSub_or_exists_piece e he he0 w with ⟨w_q, rfl⟩ | ⟨k, n, hpiece⟩ |
      ⟨U', V', hU'V', n', hpiece⟩
  · have hw_ne : w_q ≠ e z₀ := fun h ↦ hws (congrArg (qSub e he he0) h)
    exact exists_continuum_connecting_qSub e he he0 z₀ hw_ne
  · let K₁ := closure (oneEndChainSub e he he0 k)
    have hK₁ : IsContinuum K₁ := isContinuum_closure_oneEndChainSub e he he0 k
    have hwK₁ : w ∈ K₁ := subset_closure (range_oneEndPieceMap_subset_oneEndChainSub e he he0 k n
      hpiece)
    have hK₁_sub : K₁ ⊆ (B : Set (ChainSpace e he he0))ᶜ := by
      intro x hx hxs
      have hxs_eq : x = s := hxs
      subst hxs_eq
      dsimp only [K₁] at hx
      rw [closure_oneEndChainSub e he he0 k] at hx
      rcases hx with hsA | ⟨c, hc, hce⟩
      · exact Set.disjoint_left.mp (oneEndChainSub_disjoint_qBaseSub e he he0 k) hsA
          (mem_range_self (e z₀))
      · have hc_eq : c = e z₀ := qSub_injective e he he0 hce
        have hc_compl : c ∈ (range e)ᶜ :=
          (chainCover_iUnion e he he0) ▸ mem_iUnion.mpr ⟨k, hc⟩
        exact hc_compl ⟨z₀, hc_eq.symm⟩
    obtain ⟨w₁, hw₁⟩ := (chainCover_isContinuum e he he0 k).nonempty
    have hw₁_ne : w₁ ≠ e z₀ := fun h ↦ by
      have hw₁_compl : w₁ ∈ (range e)ᶜ :=
        (chainCover_iUnion e he he0) ▸ mem_iUnion.mpr ⟨k, hw₁⟩
      exact hw₁_compl ⟨z₀, h.symm⟩
    have hq₁K₁ : qSub e he he0 w₁ ∈ K₁ := by
      dsimp only [K₁]
      rw [closure_oneEndChainSub e he he0 k]
      exact Or.inr (mem_image_of_mem _ hw₁)
    obtain ⟨K₂, hK₂, hz_ref_K₂, hq₁K₂, hK₂_sub⟩ :=
      exists_continuum_connecting_qSub e he he0 z₀ hw₁_ne
    refine ⟨K₁ ∪ K₂, ⟨⟨w, Or.inl hwK₁⟩, hK₁.isCompact.union hK₂.isCompact,
      hK₁.isConnected.union ⟨qSub e he he0 w₁, hq₁K₁, hq₁K₂⟩ hK₂.isConnected⟩,
      Or.inr hz_ref_K₂, Or.inl hwK₁, union_subset hK₁_sub hK₂_sub⟩
  · by_cases hmemU : e z₀ ∈ closure U'.toSet
    · have hnotV : e z₀ ∉ closure V'.toSet := Set.disjoint_left.mp hU'V' hmemU
      let K₁ := closure (twoEndNegRaySub e he he0 U' V' (n' + 1))
      have hK₁ : IsContinuum K₁ :=
        isContinuum_closure_twoEndNegRaySub e he he0 U' V' hU'V' (n' + 1)
      have hwK₁ : w ∈ K₁ := by
        rcases hpiece with ⟨y, rfl⟩
        exact subset_closure (twoEndPieceMap_mem_twoEndNegRaySub e he he0 hU'V' (Int.lt_succ n') y)
      have hK₁_sub : K₁ ⊆ (B : Set (ChainSpace e he he0))ᶜ := by
        intro x hx hxs
        have hxs_eq : x = s := hxs
        subst hxs_eq
        dsimp only [K₁] at hx
        rw [closure_twoEndNegRaySub e he he0 U' V' hU'V' (n' + 1)] at hx
        rcases hx with hs_neg | ⟨c, hc, hce⟩
        · exact Set.disjoint_left.mp (twoEndChainSub_disjoint_qBaseSub e he he0 U' V')
            (twoEndNegRaySub_subset e he he0 U' V' (n' + 1) hs_neg) (mem_range_self (e z₀))
        · have hc_eq : c = e z₀ := qSub_injective e he he0 hce
          exact hnotV (hc_eq ▸ hc)
      obtain ⟨w₁, hw₁⟩ := V'.isContinuum_closure_toSet.nonempty
      have hw₁_ne : w₁ ≠ e z₀ := fun h ↦ hnotV (h ▸ hw₁)
      have hq₁K₁ : qSub e he he0 w₁ ∈ K₁ := by
        dsimp only [K₁]
        rw [closure_twoEndNegRaySub e he he0 U' V' hU'V' (n' + 1)]
        exact Or.inr (mem_image_of_mem _ hw₁)
      obtain ⟨K₂, hK₂, hz_ref_K₂, hq₁K₂, hK₂_sub⟩ :=
        exists_continuum_connecting_qSub e he he0 z₀ hw₁_ne
      refine ⟨K₁ ∪ K₂, ⟨⟨w, Or.inl hwK₁⟩, hK₁.isCompact.union hK₂.isCompact,
        hK₁.isConnected.union ⟨qSub e he he0 w₁, hq₁K₁, hq₁K₂⟩ hK₂.isConnected⟩,
        Or.inr hz_ref_K₂, Or.inl hwK₁, union_subset hK₁_sub hK₂_sub⟩
    · let K₁ := closure (twoEndPosRaySub e he he0 U' V' n')
      have hK₁ : IsContinuum K₁ :=
        isContinuum_closure_twoEndPosRaySub e he he0 U' V' hU'V' n'
      have hwK₁ : w ∈ K₁ := by
        rcases hpiece with ⟨y, rfl⟩
        exact subset_closure (twoEndPieceMap_mem_twoEndPosRaySub e he he0 hU'V' (le_refl n') y)
      have hK₁_sub : K₁ ⊆ (B : Set (ChainSpace e he he0))ᶜ := by
        intro x hx hxs
        have hxs_eq : x = s := hxs
        subst hxs_eq
        dsimp only [K₁] at hx
        rw [closure_twoEndPosRaySub e he he0 U' V' hU'V' n'] at hx
        rcases hx with hs_pos | ⟨c, hc, hce⟩
        · exact Set.disjoint_left.mp (twoEndChainSub_disjoint_qBaseSub e he he0 U' V')
            (twoEndPosRaySub_subset e he he0 U' V' n' hs_pos) (mem_range_self (e z₀))
        · have hc_eq : c = e z₀ := qSub_injective e he he0 hce
          exact hmemU (hc_eq ▸ hc)
      obtain ⟨w₁, hw₁⟩ := U'.isContinuum_closure_toSet.nonempty
      have hw₁_ne : w₁ ≠ e z₀ := fun h ↦ hmemU (h ▸ hw₁)
      have hq₁K₁ : qSub e he he0 w₁ ∈ K₁ := by
        dsimp only [K₁]
        rw [closure_twoEndPosRaySub e he he0 U' V' hU'V' n']
        exact Or.inr (mem_image_of_mem _ hw₁)
      obtain ⟨K₂, hK₂, hz_ref_K₂, hq₁K₂, hK₂_sub⟩ :=
        exists_continuum_connecting_qSub e he he0 z₀ hw₁_ne
      refine ⟨K₁ ∪ K₂, ⟨⟨w, Or.inl hwK₁⟩, hK₁.isCompact.union hK₂.isCompact,
        hK₁.isConnected.union ⟨qSub e he he0 w₁, hq₁K₁, hq₁K₂⟩ hK₂.isConnected⟩,
        Or.inr hz_ref_K₂, Or.inl hwK₁, union_subset hK₁_sub hK₂_sub⟩

/-- Characterization of `nonBlockerSet (ChainSpace e he he0)` as the image of `Z` under the
singleton map `z ↦ {qSub (e z)}`. -/
theorem nonBlockerSet_chainSpace_eq :
    nonBlockerSet (ChainSpace e he he0) =
      range (fun z : Z ↦ ({qSub e he he0 (e z)} : NonemptyCompacts (ChainSpace e he he0))) := by
  refine Subset.antisymm (fun B hB ↦ ?_) ?_
  · by_cases hsub : (B : Set (ChainSpace e he he0)) ⊆ qBaseSub e he he0
    · rcases B.nonempty.exists_eq_singleton_or_nontrivial with ⟨s, hs⟩ | hnt
      · have hsB : s ∈ (B : Set (ChainSpace e he he0)) := hs.symm ▸ mem_singleton s
        obtain ⟨x, rfl⟩ := hsub hsB
        have hBeq : B = ({qSub e he he0 x} : NonemptyCompacts (ChainSpace e he he0)) :=
          NonemptyCompacts.ext hs
        by_cases hx : x ∈ range e
        · obtain ⟨z, rfl⟩ := hx
          exact ⟨z, hBeq.symm⟩
        · exact False.elim
            (notMem_nonBlockerSet_of_singleton_notMem_range e he he0 hx (hBeq ▸ hB))
      · exact False.elim (notMem_nonBlockerSet_of_nontrivial e he he0 hsub hnt hB)
    · exact False.elim (notMem_nonBlockerSet_of_not_subset_qBaseSub e he he0 hsub hB)
  · rintro _ ⟨z, rfl⟩
    exact singleton_mem_nonBlockerSet e he he0 z

end NonBlockerClassification

section MainTheorem

/-- **Main Theorem (Illanes–Vejnar, Theorem 1.1)**: For every completely metrizable and separable
topological space `Z`, there exists a metric continuum `X` (nonempty, nontrivial, compact,
connected metric space) whose hyperspace `nonBlockerSet X` of non-blockers of singletons is
homeomorphic to `Z`. -/
theorem main_theorem (Z : Type*) [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    [SeparableSpace Z] :
    ∃ (X : Type) (_ : MetricSpace X),
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧ Nonempty (nonBlockerSet X ≃ₜ Z) := by
  obtain ⟨e, he, he0⟩ := exists_isEmbedding_hilbertCube_zeroSlice Z
  let X := ChainSpace e he he0
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  let mX : MetricSpace X := metrizableSpaceMetric X
  let f : Z → NonemptyCompacts X := fun z ↦ {qSub e he he0 (e z)}
  have hf_emb : IsEmbedding f :=
    NonemptyCompacts.isEmbedding_singleton.comp ((isEmbedding_qSub e he he0).comp he)
  have hhomeo : nonBlockerSet X ≃ₜ Z :=
    (hf_emb.toHomeomorph.trans
      (Homeomorph.setCongr (nonBlockerSet_chainSpace_eq e he he0).symm)).symm
  exact ⟨X, mX, instCompactSpaceChainSpace e he he0, instConnectedSpaceChainSpace e he he0,
    inferInstance, ⟨hhomeo⟩⟩

end MainTheorem

end Papers.arxiv_2212_07077
