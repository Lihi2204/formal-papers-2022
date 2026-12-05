module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, and Tianlong Ma,
   "A direct and elementary proof of the well-definedness of the interior and exterior polynomials
   of hypergraphs", arXiv:2201.12496 (v1), https://arxiv.org/abs/2201.12496. Original paper
   copyright (c) 2022 Xiaxia Guan, Xian'an Jin, and Tianlong Ma (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensor is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2201_12496.AdjacentSwap

import Papers.arxiv_2201_12496.ValenceTransfer

/-!
# Order-Independence of the Interior and Exterior Polynomials of Hypergraphs

This module completes the elementary proof of Theorem 1 from Section 3 of Xiaxia Guan, Xian'an
Jin, and Tianlong Ma, *"A direct and elementary proof of the well-definedness of the interior and
exterior polynomials of hypergraphs"* (`arXiv:2201.12496v1`), and provides the concrete witness
for the typographical discrepancies in Section 3 Case 3 (Table 3 and line 383).

## Main declarations

- `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.interiorPoly_eq`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.exteriorPoly_eq`: fiberwise invariance of Kálmán's
  ordered `interiorPoly` and `exteriorPoly` across an adjacent hyperedge transposition `(eh, eh1)`.
- `Papers.arxiv_2201_12496.interiorPoly_order_independent`,
  `Papers.arxiv_2201_12496.exteriorPoly_order_independent`: well-definedness (Theorem 1) — for
  any connected hypergraph `H` (`H.leviGraph.Connected`) and any linear orders
  `O₁ O₂ : LinearOrder E`, `@interiorPoly V E O₁ H = @interiorPoly V E O₂ H` and
  `@exteriorPoly V E O₁ H = @exteriorPoly V E O₂ H`.
- `Papers.arxiv_2201_12496.tableThreeCounterexampleHypergraph`,
  `Papers.arxiv_2201_12496.tableThreeCounterexample_spec`: connected `3`-vertex, `3`-edge witness
  on `Fin 3` satisfying Case 3 Subcase B (`eh` externally active in `(f, O)`) that refutes the
  four inverted `EA`/`EI` entries of Table 3 and the `f₁` summary typo on line 383 while
  confirming the paired identities `externalPassivity O f = externalPassivity O' fstar` and
  `externalPassivity O' f = externalPassivity O fstar`.

## Source correspondence

In `main.tex`:
- Section 3, fiber aggregation & adjacent-swap invariance (lines 184–190, 264–270, 385–390):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.interiorPoly_eq`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.exteriorPoly_eq`.
- Section 1 & Section 3, Theorem 1 (lines 74–76, 184–190, 388–390):
  `Papers.arxiv_2201_12496.interiorPoly_order_independent`,
  `Papers.arxiv_2201_12496.exteriorPoly_order_independent`.
- Section 3, Case 3 Table 3 & line 383 witness (lines 351–384):
  `Papers.arxiv_2201_12496.tableThreeCounterexampleHypergraph`,
  `Papers.arxiv_2201_12496.tableThreeCounterexample_spec`.
-/

@[expose] public section

open scoped Finset
open MultiHypergraph

namespace Papers.arxiv_2201_12496

/-! ### 1. Fiberwise summation and main order-independence theorem (Theorem 1) -/

section OrderIndependence
variable {V E : Type*}

private lemma elemTransfer_mem_fiber {eh eh1 : E} (f : E → ℕ)
    {a b : E} (hab : a = eh ∧ b = eh1 ∨ a = eh1 ∧ b = eh)
    {d : E} (hd0 : d ≠ eh) (hd1 : d ≠ eh1) :
    elemTransfer f a b d = f d := by
  have hda : d ≠ a := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hdb : d ≠ b := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  exact elemTransfer_apply_other hda hdb

private lemma eq_of_agree_off_pair_of_eq_left {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {eh eh1 : E} (heh : eh ∈ H.edges) (heh1 : eh1 ∈ H.edges) (hne_e : eh ≠ eh1)
    {f g : E → ℕ} (hf : H.IsHypertree f) (hg : H.IsHypertree g)
    (heq0 : f eh = g eh)
    (hagree : ∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = g d) :
    f = g := by
  classical
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  have hsum : ∑ d ∈ H.edges, f d = ∑ d ∈ H.edges, g d :=
    (IsHypertree.sum_edges_eq_card_verts_sub_one hV hf).trans
      (IsHypertree.sum_edges_eq_card_verts_sub_one hV hg).symm
  have he1_er : eh1 ∈ H.edges.erase eh := Finset.mem_erase.mpr ⟨hne_e.symm, heh1⟩
  have hs1 := Finset.add_sum_erase H.edges f heh
  have hs2 := Finset.add_sum_erase (H.edges.erase eh) f he1_er
  have hg1 := Finset.add_sum_erase H.edges g heh
  have hg2 := Finset.add_sum_erase (H.edges.erase eh) g he1_er
  have hrest : ∑ d ∈ (H.edges.erase eh).erase eh1, f d =
      ∑ d ∈ (H.edges.erase eh).erase eh1, g d :=
    Finset.sum_congr rfl fun d hd ↦ by
      rcases Finset.mem_erase.mp hd with ⟨hd1, hd'⟩
      rcases Finset.mem_erase.mp hd' with ⟨hd0, hdE⟩
      exact hagree d hdE hd0 hd1
  have heq1 : f eh1 = g eh1 := by omega
  ext d; by_cases hdE : d ∈ H.edges
  · by_cases hd0 : d = eh
    · exact hd0 ▸ heq0
    · by_cases hd1 : d = eh1
      · exact hd1 ▸ heq1
      · exact hagree d hdE hd0 hd1
  · rw [hf.apply_eq_zero_of_notMem hdE, hg.apply_eq_zero_of_notMem hdE]

private lemma fiber_sum_eq_of_adjacentSwap {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    (wO wO' : (E → ℕ) → Polynomial ℤ)
    (hCase1 : ∀ {f : E → ℕ}, H.IsHypertree f →
      ¬ H.IsHypertree (elemTransfer f eh1 eh) →
      ¬ H.IsHypertree (elemTransfer f eh eh1) → wO f = wO' f)
    (hCase2 : ∀ {f : E → ℕ}, H.IsHypertree f →
      H.IsHypertree (elemTransfer f eh1 eh) →
      H.IsHypertree (elemTransfer f eh eh1) → wO f = wO' f)
    (hCase3 : ∀ {f fstar : E → ℕ}, H.IsHypertree f → H.IsHypertree fstar →
      f eh < fstar eh → (∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = fstar d) →
      ¬ H.IsHypertree (elemTransfer f eh eh1) →
      H.IsHypertree (elemTransfer f eh1 eh) →
      ¬ H.IsHypertree (elemTransfer fstar eh1 eh) →
      H.IsHypertree (elemTransfer fstar eh eh1) →
      wO f + wO fstar = wO' f + wO' fstar) :
    ∑ f ∈ H.hypertrees, wO f = ∑ f ∈ H.hypertrees, wO' f := by
  classical
  let key : (E → ℕ) → (E → ℕ) := fun f d ↦
    if d ∈ H.edges ∧ d ≠ eh ∧ d ≠ eh1 then f d else 0
  let keys : Finset (E → ℕ) := H.hypertrees.image key
  have hsum_fib : ∀ (w : (E → ℕ) → Polynomial ℤ),
      ∑ f ∈ H.hypertrees, w f =
        ∑ k ∈ keys, ∑ f ∈ H.hypertrees with key f = k, w f := fun w ↦
    (Finset.sum_fiberwise_of_maps_to (t := keys) (g := key)
      (fun _ hf ↦ Finset.mem_image_of_mem key hf) w).symm
  rw [hsum_fib wO, hsum_fib wO']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  let F := H.hypertrees.filter (fun f ↦ key f = k)
  have hF_ne : F.Nonempty := by
    rcases Finset.mem_image.mp hk with ⟨f, hf, hkf⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨hf, hkf⟩⟩
  have hagree : ∀ f g, f ∈ F → g ∈ F → ∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = g d := by
    intro f g hfF hgF d hd hd0 hd1
    have h1 := congrFun (Finset.mem_filter.mp hfF).2 d
    have h2 := congrFun (Finset.mem_filter.mp hgF).2 d
    dsimp only [key] at h1 h2
    rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨hd, hd0, hd1⟩)] at h1 h2
    exact h1.trans h2.symm
  have hmem_transfer : ∀ {g : E → ℕ}, g ∈ F → ∀ {a b : E},
      (a = eh ∧ b = eh1 ∨ a = eh1 ∧ b = eh) →
      H.IsHypertree (elemTransfer g a b) → elemTransfer g a b ∈ F := by
    intro g hgF a b hab htr
    refine Finset.mem_filter.mpr ⟨mem_hypertrees_iff.mpr htr, ?_⟩
    ext d
    have hdk := congrFun (Finset.mem_filter.mp hgF).2 d
    dsimp only [key] at hdk ⊢
    by_cases h : d ∈ H.edges ∧ d ≠ eh ∧ d ≠ eh1
    · simp only [h, elemTransfer_mem_fiber g hab h.2.1 h.2.2] at hdk ⊢
      exact hdk
    · simp only [h, ↓reduceIte] at hdk ⊢
      exact hdk
  obtain ⟨fmin, hfmin_F, hfmin_le⟩ := Finset.exists_min_image F (fun g ↦ g eh) hF_ne
  obtain ⟨fmax, hfmax_F, hfmax_ge⟩ := Finset.exists_max_image F (fun g ↦ g eh) hF_ne
  have hfmin_ht : H.IsHypertree fmin := mem_hypertrees_iff.mp (Finset.mem_filter.mp hfmin_F).1
  have hfmax_ht : H.IsHypertree fmax := mem_hypertrees_iff.mp (Finset.mem_filter.mp hfmax_F).1
  have hnot_plus_max : ¬ H.IsHypertree (elemTransfer fmax eh1 eh) := by
    intro htr
    have hle := hfmax_ge _ (hmem_transfer hfmax_F (Or.inr ⟨rfl, rfl⟩) htr)
    rw [elemTransfer_apply_second hswap.ne.symm] at hle
    omega
  have hnot_minus_min : ¬ H.IsHypertree (elemTransfer fmin eh eh1) := by
    intro htr
    have hcv := (hfmin_ht.canTransferValence_iff_isHypertree
      hswap.mem_left hswap.mem_right hswap.ne).mpr htr
    have hpos : 1 ≤ fmin eh := hcv.one_le
    have hle := hfmin_le _ (hmem_transfer hfmin_F (Or.inl ⟨rfl, rfl⟩) htr)
    rw [elemTransfer_apply_first hswap.ne] at hle
    omega
  by_cases hminmax : fmin = fmax
  · have hF_sing : F = {fmin} := by
      ext g; rw [Finset.mem_singleton]
      refine ⟨fun hgF ↦ ?_, by rintro rfl; exact hfmin_F⟩
      have hge := hfmin_le g hgF
      have hle := hfmax_ge g hgF
      rw [← hminmax] at hle
      have hg_ht : H.IsHypertree g := mem_hypertrees_iff.mp (Finset.mem_filter.mp hgF).1
      exact eq_of_agree_off_pair_of_eq_left hconn hne hswap.mem_left hswap.mem_right hswap.ne
        hg_ht hfmin_ht (by omega) (hagree g fmin hgF hfmin_F)
    change ∑ f ∈ F, wO f = ∑ f ∈ F, wO' f
    rw [hF_sing, Finset.sum_singleton, Finset.sum_singleton]
    exact hCase1 hfmin_ht (hminmax ▸ hnot_plus_max) hnot_minus_min
  · have hlt_eh : fmin eh < fmax eh := by
      rcases eq_or_lt_of_le (hfmin_le fmax hfmax_F) with heq_eh | hlt_eh
      · exact False.elim (hminmax (eq_of_agree_off_pair_of_eq_left hconn hne hswap.mem_left
          hswap.mem_right hswap.ne hfmin_ht hfmax_ht heq_eh (hagree fmin fmax hfmin_F hfmax_F)))
      · exact hlt_eh
    have hpairs := canTransferValence_of_hypertree_pair_lt hconn hne hfmin_ht hfmax_ht
      hswap.mem_left hswap.mem_right hswap.ne hlt_eh (hagree fmin fmax hfmin_F hfmax_F)
    have hsplit : ∀ w : (E → ℕ) → Polynomial ℤ,
        ∑ f ∈ F, w f = (w fmin + w fmax) + ∑ f ∈ (F.erase fmin).erase fmax, w f :=
      fun w ↦ by
        have h1 := Finset.add_sum_erase F w hfmin_F
        have hfmax_er : fmax ∈ F.erase fmin := Finset.mem_erase.mpr ⟨Ne.symm hminmax, hfmax_F⟩
        have h2 := Finset.add_sum_erase (F.erase fmin) w hfmax_er
        rw [← h1, ← h2, ← add_assoc]
    change ∑ f ∈ F, wO f = ∑ f ∈ F, wO' f
    rw [hsplit wO, hsplit wO',
      hCase3 hfmin_ht hfmax_ht hlt_eh (hagree fmin fmax hfmin_F hfmax_F)
        hnot_minus_min hpairs.1.isHypertree_elemTransfer hnot_plus_max
        hpairs.2.isHypertree_elemTransfer]
    congr 1
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rcases Finset.mem_erase.mp hg with ⟨hgmax, hg'⟩
    rcases Finset.mem_erase.mp hg' with ⟨hgmin, hgF⟩
    have hg_ht : H.IsHypertree g := mem_hypertrees_iff.mp (Finset.mem_filter.mp hgF).1
    have hlt_min_g : fmin eh < g eh := by
      rcases eq_or_lt_of_le (hfmin_le g hgF) with heq_eh | hlt_g
      · exact False.elim (hgmin (eq_of_agree_off_pair_of_eq_left hconn hne hswap.mem_left
          hswap.mem_right hswap.ne hg_ht hfmin_ht heq_eh.symm (hagree g fmin hgF hfmin_F)))
      · exact hlt_g
    have hlt_g_max : g eh < fmax eh := by
      rcases eq_or_lt_of_le (hfmax_ge g hgF) with heq_eh | hlt_g
      · exact False.elim (hgmax (eq_of_agree_off_pair_of_eq_left hconn hne hswap.mem_left
          hswap.mem_right hswap.ne hg_ht hfmax_ht heq_eh (hagree g fmax hgF hfmax_F)))
      · exact hlt_g
    have hplus_g := (canTransferValence_of_hypertree_pair_lt hconn hne hg_ht hfmax_ht
      hswap.mem_left hswap.mem_right hswap.ne hlt_g_max (hagree g fmax hgF hfmax_F)).1
    have hminus_g := (canTransferValence_of_hypertree_pair_lt hconn hne hfmin_ht hg_ht
      hswap.mem_left hswap.mem_right hswap.ne hlt_min_g (hagree fmin g hfmin_F hgF)).2
    exact hCase2 hg_ht hplus_g.isHypertree_elemTransfer hminus_g.isHypertree_elemTransfer

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ d ∈ H.edges, (H.inc d).Nonempty`), an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1` preserves Kálmán's ordered interior polynomial
`H.interiorPoly`. -/
theorem IsAdjacentEdgeSwap.interiorPoly_eq {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1) :
    @MultiHypergraph.interiorPoly V E O H = @MultiHypergraph.interiorPoly V E O' H := by
  rw [@interiorPoly_def V E O, @interiorPoly_def V E O']
  exact fiber_sum_eq_of_adjacentSwap hconn hne hswap
    (fun f ↦ Polynomial.X ^ @internalPassivity V E O H f)
    (fun f ↦ Polynomial.X ^ @internalPassivity V E O' H f)
    (fun hf h1 h2 ↦ congrArg (Polynomial.X ^ ·) (hswap.passivity_eq_of_neither hf h1 h2).1)
    (fun hf h1 h2 ↦ congrArg (Polynomial.X ^ ·)
      (hswap.passivity_eq_of_both hconn hne hf h1 h2).1)
    (fun hf hfs hlt heq h1 h2 h3 h4 ↦
      hswap.pair_internalPassivity_sum_eq hconn hne hf hfs hlt heq h1 h2 h3 h4)

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ d ∈ H.edges, (H.inc d).Nonempty`), an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1` preserves Kálmán's ordered exterior polynomial
`H.exteriorPoly`. -/
theorem IsAdjacentEdgeSwap.exteriorPoly_eq {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1) :
    @MultiHypergraph.exteriorPoly V E O H = @MultiHypergraph.exteriorPoly V E O' H := by
  rw [@exteriorPoly_def V E O, @exteriorPoly_def V E O']
  exact fiber_sum_eq_of_adjacentSwap hconn hne hswap
    (fun f ↦ Polynomial.X ^ @externalPassivity V E O H f)
    (fun f ↦ Polynomial.X ^ @externalPassivity V E O' H f)
    (fun hf h1 h2 ↦ congrArg (Polynomial.X ^ ·) (hswap.passivity_eq_of_neither hf h1 h2).2)
    (fun hf h1 h2 ↦ congrArg (Polynomial.X ^ ·)
      (hswap.passivity_eq_of_both hconn hne hf h1 h2).2)
    (fun hf hfs hlt heq h1 h2 h3 h4 ↦
      hswap.pair_externalPassivity_sum_eq hconn hne hf hfs hlt heq h1 h2 h3 h4)

private noncomputable def invSet (H : MultiHypergraph V E) (O₁ O₂ : LinearOrder E) :
    Finset (E × E) :=
  @Finset.filter (E × E) (fun p ↦ O₁.lt p.1 p.2 ∧ O₂.lt p.2 p.1) (Classical.decPred _)
    (H.edges ×ˢ H.edges)

private lemma exists_adjacent_swap_of_invSet_nonempty {H : MultiHypergraph V E}
    {O₁ O₂ : LinearOrder E} (hI : (invSet H O₁ O₂).Nonempty) :
    ∃ (eh eh1 : E) (O' : LinearOrder E),
      IsAdjacentEdgeSwap H O₁ O' eh eh1 ∧ #(invSet H O' O₂) < #(invSet H O₁ O₂) := by
  classical
  let gap : E × E → ℕ := fun p ↦
    #(H.edges.filter fun x ↦ O₁.lt p.1 x ∧ O₁.lt x p.2)
  obtain ⟨⟨eh, eh1⟩, hmem, hmin⟩ := Finset.exists_min_image (invSet H O₁ O₂) gap hI
  have hmem' : (eh ∈ H.edges ∧ eh1 ∈ H.edges) ∧ O₁.lt eh eh1 ∧ O₂.lt eh1 eh := by
    simpa [invSet, Finset.mem_filter, Finset.mem_product] using hmem
  rcases hmem' with ⟨⟨heh, heh1⟩, hlt1, hlt2⟩
  have hno_between : ∀ x ∈ H.edges, ¬ (O₁.lt eh x ∧ O₁.lt x eh1) := fun x hx ⟨hx1, hx2⟩ ↦ by
    have hx_ne0 : x ≠ eh := @ne_of_gt _ O₁.toPreorder _ _ hx1
    have hx_ne1 : x ≠ eh1 := @ne_of_lt _ O₁.toPreorder _ _ hx2
    rcases @lt_or_gt_of_ne _ O₂ x eh hx_ne0 with hO₂ | hO₂
    · have hgap : gap (eh, x) < gap (eh, eh1) := Finset.card_lt_card
        ⟨fun y hy ↦ by
            simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.1, @lt_trans _ O₁.toPreorder _ _ _ hy.2.2 hx2⟩,
         fun hsub ↦ @lt_irrefl _ O₁.toPreorder x
            (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, hx1, hx2⟩))).2.2⟩
      have hxI : (eh, x) ∈ invSet H O₁ O₂ := by
        simpa [invSet, Finset.mem_filter, Finset.mem_product] using ⟨⟨heh, hx⟩, hx1, hO₂⟩
      exact absurd (hmin (eh, x) hxI) (not_le_of_gt hgap)
    · have hO₂' : O₂.lt eh1 x := @lt_trans _ O₂.toPreorder _ _ _ hlt2 hO₂
      have hgap : gap (x, eh1) < gap (eh, eh1) := Finset.card_lt_card
        ⟨fun y hy ↦ by
            simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, @lt_trans _ O₁.toPreorder _ _ _ hx1 hy.2.1, hy.2.2⟩,
         fun hsub ↦ @lt_irrefl _ O₁.toPreorder x
            (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, hx1, hx2⟩))).2.1⟩
      have hxI : (x, eh1) ∈ invSet H O₁ O₂ := by
        simpa [invSet, Finset.mem_filter, Finset.mem_product] using ⟨⟨hx, heh1⟩, hx2, hO₂'⟩
      exact absurd (hmin (x, eh1) hxI) (not_le_of_gt hgap)
  let σ : Equiv.Perm E := @Equiv.swap E (Classical.decEq E) eh eh1
  let O' : LinearOrder E := @LinearOrder.lift' E E O₁ σ σ.injective
  have hO'_lt : ∀ a b : E, O'.lt a b ↔ O₁.lt (σ a) (σ b) := fun _ _ ↦ Iff.rfl
  have hx_left : ∀ x ∈ H.edges, x ≠ eh → x ≠ eh1 →
      (O₁.lt eh x ↔ O₁.lt eh1 x) := fun x hx _ hx1 ↦
    ⟨fun h ↦ by
      rcases @lt_trichotomy _ O₁ eh1 x with h' | rfl | h'
      · exact h'
      · exact False.elim (hx1 rfl)
      · exact False.elim (hno_between x hx ⟨h, h'⟩),
     fun h ↦ @lt_trans _ O₁.toPreorder _ _ _ hlt1 h⟩
  have hx_right : ∀ x ∈ H.edges, x ≠ eh → x ≠ eh1 →
      (O₁.lt x eh ↔ O₁.lt x eh1) := fun x hx hx0 _ ↦
    ⟨fun h ↦ @lt_trans _ O₁.toPreorder _ _ _ h hlt1,
     fun h ↦ by
       rcases @lt_trichotomy _ O₁ x eh with h' | rfl | h'
       · exact h'
       · exact False.elim (hx0 rfl)
       · exact False.elim (hno_between x hx ⟨h', h⟩)⟩
  have hswap : IsAdjacentEdgeSwap H O₁ O' eh eh1 := by
    refine ⟨heh, heh1, hlt1, hno_between, ?_, fun a b ha hb hna hnb ↦ ?_⟩
    · rw [hO'_lt]; dsimp only [σ]
      rw [@Equiv.swap_apply_right E (Classical.decEq E),
        @Equiv.swap_apply_left E (Classical.decEq E)]
      exact hlt1
    · rw [hO'_lt]
      by_cases ha0 : a = eh
      · by_cases hb0 : b = eh
        · rw [ha0, hb0]; dsimp only [σ]
          rw [@Equiv.swap_apply_left E (Classical.decEq E)]
          exact ⟨fun h ↦ False.elim (@lt_irrefl _ O₁.toPreorder _ h),
            fun h ↦ False.elim (@lt_irrefl _ O₁.toPreorder _ h)⟩
        · have hb1 : b ≠ eh1 := fun h ↦ hna ⟨ha0, h⟩
          rw [ha0]; dsimp only [σ]
          rw [@Equiv.swap_apply_left E (Classical.decEq E),
            @Equiv.swap_apply_of_ne_of_ne E (Classical.decEq E) _ _ _ hb0 hb1]
          exact hx_left b hb hb0 hb1
      · by_cases ha1 : a = eh1
        · by_cases hb1 : b = eh1
          · rw [ha1, hb1]; dsimp only [σ]
            rw [@Equiv.swap_apply_right E (Classical.decEq E)]
            exact ⟨fun h ↦ False.elim (@lt_irrefl _ O₁.toPreorder _ h),
              fun h ↦ False.elim (@lt_irrefl _ O₁.toPreorder _ h)⟩
          · have hb0 : b ≠ eh := fun h ↦ hnb ⟨ha1, h⟩
            rw [ha1]; dsimp only [σ]
            rw [@Equiv.swap_apply_right E (Classical.decEq E),
              @Equiv.swap_apply_of_ne_of_ne E (Classical.decEq E) _ _ _ hb0 hb1]
            exact (hx_left b hb hb0 hb1).symm
        · by_cases hb0 : b = eh
          · rw [hb0]; dsimp only [σ]
            rw [@Equiv.swap_apply_of_ne_of_ne E (Classical.decEq E) _ _ _ ha0 ha1,
              @Equiv.swap_apply_left E (Classical.decEq E)]
            exact hx_right a ha ha0 ha1
          · by_cases hb1 : b = eh1
            · rw [hb1]; dsimp only [σ]
              rw [@Equiv.swap_apply_of_ne_of_ne E (Classical.decEq E) _ _ _ ha0 ha1,
                @Equiv.swap_apply_right E (Classical.decEq E)]
              exact (hx_right a ha ha0 ha1).symm
            · dsimp only [σ]
              rw [@Equiv.swap_apply_of_ne_of_ne E (Classical.decEq E) _ _ _ ha0 ha1,
                @Equiv.swap_apply_of_ne_of_ne E (Classical.decEq E) _ _ _ hb0 hb1]
  have hlt_card : #(invSet H O' O₂) < #(invSet H O₁ O₂) := by
    refine Finset.card_lt_card ⟨fun ⟨a, b⟩ hab ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [invSet, Finset.mem_filter, Finset.mem_product] at hab ⊢
      rcases hab with ⟨⟨ha, hb⟩, ho', ho2⟩
      have hna : ¬ (a = eh ∧ b = eh1) := by
        rintro ⟨rfl, rfl⟩; exact @lt_asymm _ O'.toPreorder _ _ hswap.lt' ho'
      have hnb : ¬ (a = eh1 ∧ b = eh) := by
        rintro ⟨rfl, rfl⟩; exact @lt_asymm _ O₂.toPreorder _ _ hlt2 ho2
      exact ⟨⟨ha, hb⟩, (hswap.lt_iff_of_ne ha hb hna hnb).mpr ho', ho2⟩
    · have hp : (eh, eh1) ∈ invSet H O' O₂ := hsub hmem
      simp only [invSet, Finset.mem_filter, Finset.mem_product] at hp
      exact @lt_asymm _ O'.toPreorder _ _ hswap.lt' hp.2.1
  exact ⟨eh, eh1, O', hswap, hlt_card⟩

private lemma poly_eq_of_invCount {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    (n : ℕ) : ∀ (O₁ O₂ : LinearOrder E), #(invSet H O₁ O₂) ≤ n →
      @MultiHypergraph.interiorPoly V E O₁ H = @MultiHypergraph.interiorPoly V E O₂ H ∧
      @MultiHypergraph.exteriorPoly V E O₁ H = @MultiHypergraph.exteriorPoly V E O₂ H := by
  induction n with
  | zero =>
    intro O₁ O₂ hn
    have h0 : invSet H O₁ O₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    have hagree : OrdersAgreeOnEdges H O₁ O₂ := fun a b ha hb ↦ by
      have hmem : ∀ {x y : E}, x ∈ H.edges → y ∈ H.edges →
          ¬ (O₁.lt x y ∧ O₂.lt y x) := fun {x y} hx hy hxy ↦ by
        have hp : (x, y) ∈ invSet H O₁ O₂ := by
          classical
          simpa [invSet, Finset.mem_filter, Finset.mem_product] using ⟨⟨hx, hy⟩, hxy.1, hxy.2⟩
        rw [h0] at hp; exact Finset.notMem_empty _ hp
      constructor
      · intro hlt1
        rcases @lt_trichotomy _ O₂ a b with h | rfl | h
        · exact h
        · exact False.elim (@lt_irrefl _ O₁.toPreorder a hlt1)
        · exact False.elim (hmem ha hb ⟨hlt1, h⟩)
      · intro hlt2
        rcases @lt_trichotomy _ O₁ a b with h | rfl | h
        · exact h
        · exact False.elim (@lt_irrefl _ O₂.toPreorder a hlt2)
        · exact False.elim (hmem hb ha ⟨h, hlt2⟩)
    exact ⟨interiorPoly_eq_of_ordersAgreeOnEdges hagree,
      exteriorPoly_eq_of_ordersAgreeOnEdges hagree⟩
  | succ n ih =>
    intro O₁ O₂ hn
    by_cases hI : (invSet H O₁ O₂).Nonempty
    · obtain ⟨eh, eh1, O', hswap, hlt_card⟩ := exists_adjacent_swap_of_invSet_nonempty hI
      have hrest := ih O' O₂ (by omega)
      exact ⟨(hswap.interiorPoly_eq hconn hne).trans hrest.1,
        (hswap.exteriorPoly_eq hconn hne).trans hrest.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero] at hI
      exact ih O₁ O₂ (by omega)

private lemma ordersAgreeOnEdges_of_verts_eq_empty_of_connected {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hV : H.verts = ∅) (O₁ O₂ : LinearOrder E) :
    OrdersAgreeOnEdges H O₁ O₂ := fun a b ha hb ↦ by
  have heq : a = b := by
    rcases hconn (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩) with ⟨w⟩
    by_contra hne
    have hadj := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp [hne]))
    cases hs : w.snd with
    | inl v => rw [hV] at v; exact Finset.notMem_empty v.1 v.2
    | inr e' => rw [hs] at hadj; exact H.not_leviGraph_adj_inr_inr ⟨a, ha⟩ e' hadj
  subst heq
  exact ⟨fun h ↦ False.elim (@lt_irrefl _ O₁.toPreorder a h),
    fun h ↦ False.elim (@lt_irrefl _ O₂.toPreorder a h)⟩

/-- **Order-independence of Kálmán's interior polynomial.** For any connected hypergraph `H`
(`H.leviGraph.Connected`) and any linear orders `O₁ O₂ : LinearOrder E`, the ordered interior
polynomial `H.interiorPoly` agrees under `O₁` and `O₂`. -/
theorem interiorPoly_order_independent {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (O₁ O₂ : LinearOrder E) :
    @MultiHypergraph.interiorPoly V E O₁ H = @MultiHypergraph.interiorPoly V E O₂ H := by
  by_cases hV : H.verts.Nonempty
  · exact (poly_eq_of_invCount hconn
      (fun _ he ↦ nonempty_inc_of_leviGraph_connected hV hconn he)
      #(invSet H O₁ O₂) O₁ O₂ le_rfl).1
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    exact interiorPoly_eq_of_ordersAgreeOnEdges
      (ordersAgreeOnEdges_of_verts_eq_empty_of_connected hconn hV O₁ O₂)

/-- **Order-independence of Kálmán's exterior polynomial.** For any connected hypergraph `H`
(`H.leviGraph.Connected`) and any linear orders `O₁ O₂ : LinearOrder E`, the ordered exterior
polynomial `H.exteriorPoly` agrees under `O₁` and `O₂`. -/
theorem exteriorPoly_order_independent {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (O₁ O₂ : LinearOrder E) :
    @MultiHypergraph.exteriorPoly V E O₁ H = @MultiHypergraph.exteriorPoly V E O₂ H := by
  by_cases hV : H.verts.Nonempty
  · exact (poly_eq_of_invCount hconn
      (fun _ he ↦ nonempty_inc_of_leviGraph_connected hV hconn he)
      #(invSet H O₁ O₂) O₁ O₂ le_rfl).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    exact exteriorPoly_eq_of_ordersAgreeOnEdges
      (ordersAgreeOnEdges_of_verts_eq_empty_of_connected hconn hV O₁ O₂)

end OrderIndependence

/-! ### 2. Concrete witness for Section 3 Case 3 external activity and Table 3 -/

section TableThreeWitness

/-- Connected `3`-vertex, `3`-edge multi-hypergraph `H₃` on `(Fin 3, Fin 3)` with
`inc 0 = {0, 1}` and `inc 1 = inc 2 = {0, 1, 2}`. -/
def tableThreeCounterexampleHypergraph : MultiHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := if e = 0 then {0, 1} else Finset.univ
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of the fields of `tableThreeCounterexampleHypergraph`. -/
lemma tableThreeCounterexampleHypergraph_def :
    tableThreeCounterexampleHypergraph.verts = Finset.univ ∧
      tableThreeCounterexampleHypergraph.edges = Finset.univ ∧
      ∀ e : Fin 3,
        tableThreeCounterexampleHypergraph.inc e = if e = 0 then {0, 1} else Finset.univ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex set of `tableThreeCounterexampleHypergraph` is `Finset.univ : Finset (Fin 3)`. -/
@[simp, grind =] lemma tableThreeCounterexampleHypergraph_verts :
    tableThreeCounterexampleHypergraph.verts = (Finset.univ : Finset (Fin 3)) := rfl

/-- The edge-index set of `tableThreeCounterexampleHypergraph` is
`Finset.univ : Finset (Fin 3)`. -/
@[simp, grind =] lemma tableThreeCounterexampleHypergraph_edges :
    tableThreeCounterexampleHypergraph.edges = (Finset.univ : Finset (Fin 3)) := rfl

/-- The incidence set of `e : Fin 3` in `tableThreeCounterexampleHypergraph` is `{0, 1}` when
`e = 0` and `Finset.univ` otherwise. -/
@[simp, grind =] lemma tableThreeCounterexampleHypergraph_inc (e : Fin 3) :
    tableThreeCounterexampleHypergraph.inc e = if e = 0 then {0, 1} else Finset.univ := rfl

private lemma tableThreeCounterexample_connected :
    tableThreeCounterexampleHypergraph.leviGraph.Connected := by
  have h01 : tableThreeCounterexampleHypergraph.leviGraph.Adj (Sum.inl ⟨0, Finset.mem_univ 0⟩)
      (Sum.inr ⟨1, Finset.mem_univ 1⟩) := by
    change (0 : Fin 3) ∈ tableThreeCounterexampleHypergraph.inc 1
    simp
  have h11 : tableThreeCounterexampleHypergraph.leviGraph.Adj (Sum.inl ⟨1, Finset.mem_univ 1⟩)
      (Sum.inr ⟨1, Finset.mem_univ 1⟩) := by
    change (1 : Fin 3) ∈ tableThreeCounterexampleHypergraph.inc 1
    simp
  have h21 : tableThreeCounterexampleHypergraph.leviGraph.Adj (Sum.inl ⟨2, Finset.mem_univ 2⟩)
      (Sum.inr ⟨1, Finset.mem_univ 1⟩) := by
    change (2 : Fin 3) ∈ tableThreeCounterexampleHypergraph.inc 1
    simp
  have h00 : tableThreeCounterexampleHypergraph.leviGraph.Adj (Sum.inl ⟨0, Finset.mem_univ 0⟩)
      (Sum.inr ⟨0, Finset.mem_univ 0⟩) := by
    change (0 : Fin 3) ∈ tableThreeCounterexampleHypergraph.inc 0
    simp
  have h02 : tableThreeCounterexampleHypergraph.leviGraph.Adj (Sum.inl ⟨0, Finset.mem_univ 0⟩)
      (Sum.inr ⟨2, Finset.mem_univ 2⟩) := by
    change (0 : Fin 3) ∈ tableThreeCounterexampleHypergraph.inc 2
    simp
  have hreach : ∀ z, tableThreeCounterexampleHypergraph.leviGraph.Reachable
      (Sum.inr ⟨1, Finset.mem_univ 1⟩) z := fun z ↦ by
    rcases z with ⟨v, _⟩ | ⟨e, _⟩
    · fin_cases v
      · exact h01.symm.reachable
      · exact h11.symm.reachable
      · exact h21.symm.reachable
    · fin_cases e
      · exact h01.symm.reachable.trans h00.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact h01.symm.reachable.trans h02.reachable
  have : Nonempty (tableThreeCounterexampleHypergraph.verts ⊕
      tableThreeCounterexampleHypergraph.edges) := ⟨Sum.inr ⟨1, Finset.mem_univ 1⟩⟩
  exact SimpleGraph.Connected.mk fun a b ↦ (hreach a).symm.trans (hreach b)

private lemma isHypertree_tableThreeCounterexample_iff (f : Fin 3 → ℕ) :
    tableThreeCounterexampleHypergraph.IsHypertree f ↔
      f 0 ≤ 1 ∧ f 0 + f 1 + f 2 = 2 := by
  have hV : tableThreeCounterexampleHypergraph.verts.Nonempty := ⟨0, Finset.mem_univ _⟩
  rw [tableThreeCounterexampleHypergraph.isHypertree_iff_polymatroid hV]
  have hsum : ∑ e ∈ tableThreeCounterexampleHypergraph.edges, f e = f 0 + f 1 + f 2 := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [tableThreeCounterexampleHypergraph_edges, hu]; simp [add_assoc]
  have hcV : #tableThreeCounterexampleHypergraph.verts = 3 := by
    rw [tableThreeCounterexampleHypergraph_verts]; decide
  constructor
  · rintro ⟨_, _, hpoly⟩
    have h0 := hpoly {0} (Finset.singleton_subset_iff.mpr (Finset.mem_univ 0))
      (Finset.singleton_nonempty 0)
    rw [Finset.sum_singleton, tableThreeCounterexampleHypergraph.edgeUnionCard_singleton] at h0
    have hc0 : #(tableThreeCounterexampleHypergraph.inc 0) = 2 := by
      rw [tableThreeCounterexampleHypergraph_inc]; decide
    omega
  · rintro ⟨hf0, hsum2⟩
    refine ⟨fun _ h ↦ False.elim (h (Finset.mem_univ _)), by omega, fun S _ hSne ↦ ?_⟩
    by_cases hS0 : S = {0}
    · subst hS0
      have hc0 : #(tableThreeCounterexampleHypergraph.inc 0) = 2 := by
        rw [tableThreeCounterexampleHypergraph_inc]; decide
      rw [Finset.sum_singleton, tableThreeCounterexampleHypergraph.edgeUnionCard_singleton, hc0]
      omega
    · have hex12 : 1 ∈ S ∨ 2 ∈ S := by
        by_contra hnone; push Not at hnone
        apply hS0; ext x; rw [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · fin_cases x
          · rfl
          · exact False.elim (hnone.1 hx)
          · exact False.elim (hnone.2 hx)
        · rcases hSne with ⟨y, hy⟩
          fin_cases y
          · exact hx ▸ hy
          · exact False.elim (hnone.1 hy)
          · exact False.elim (hnone.2 hy)
      have hcU : tableThreeCounterexampleHypergraph.edgeUnionCard S = 3 := by
        have hle := tableThreeCounterexampleHypergraph.edgeUnionCard_mono (Finset.subset_univ S)
        have huniv : tableThreeCounterexampleHypergraph.edgeUnionCard Finset.univ = 3 := by
          rw [edgeUnionCard_eq_card_biUnion]
          have hbi : (Finset.univ : Finset (Fin 3)).biUnion
              tableThreeCounterexampleHypergraph.inc = Finset.univ := by
            ext v
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            exact ⟨1, by rw [tableThreeCounterexampleHypergraph_inc]; simp⟩
          rw [hbi]; decide
        have hge : 3 ≤ tableThreeCounterexampleHypergraph.edgeUnionCard S := by
          rcases hex12 with h1 | h2
          · have hm := tableThreeCounterexampleHypergraph.edgeUnionCard_mono
              (Finset.singleton_subset_iff.mpr h1)
            have hc1 : tableThreeCounterexampleHypergraph.edgeUnionCard {1} = 3 := by
              rw [tableThreeCounterexampleHypergraph.edgeUnionCard_singleton,
                tableThreeCounterexampleHypergraph_inc]
              decide
            omega
          · have hm := tableThreeCounterexampleHypergraph.edgeUnionCard_mono
              (Finset.singleton_subset_iff.mpr h2)
            have hc2 : tableThreeCounterexampleHypergraph.edgeUnionCard {2} = 3 := by
              rw [tableThreeCounterexampleHypergraph.edgeUnionCard_singleton,
                tableThreeCounterexampleHypergraph_inc]
              decide
            omega
        omega
      have hle_sum : ∑ e ∈ S, f e ≤ f 0 + f 1 + f 2 :=
        hsum ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      omega

private lemma swap12_lt_iff (O : LinearOrder (Fin 3)) (a b : Fin 3) :
    (@LinearOrder.lift' (Fin 3) (Fin 3) O (Equiv.swap 1 2) (Equiv.swap 1 2).injective).lt a b ↔
      O.lt (Equiv.swap 1 2 a) (Equiv.swap 1 2 b) :=
  Iff.rfl

/-- **Concrete external-activity counterexample and pairing witness.** On
`tableThreeCounterexampleHypergraph` with standard order `O` (`0 < 1 < 2`) and swapped order `O'`
(`0 <' 2 <' 1`), setting `f = ![0, 0, 2]`, `f₁ = elemTransfer f 2 1`, and `fstar = ![0, 2, 0]`
simultaneously realizes `H.leviGraph.Connected`, `∀ e ∈ H.edges, (H.inc e).Nonempty`,
`IsAdjacentEdgeSwap H O O' 1 2`, hypertree membership for `f, f₁, fstar`, non-hypertree status for
`elemTransfer f 1 2` and `elemTransfer fstar 2 1`, external activity status for `1` and `2` across
`(f, O)`, `(f, O')`, `(fstar, O')`, and `(fstar, O)`, the separation
`externalPassivity O f ≠ externalPassivity O' f₁`, and the pairing identities
`externalPassivity O f = externalPassivity O' fstar` and
`externalPassivity O' f = externalPassivity O fstar`. -/
theorem tableThreeCounterexample_spec :
    let H := tableThreeCounterexampleHypergraph
    let O : LinearOrder (Fin 3) := inferInstance
    let O' : LinearOrder (Fin 3) :=
      @LinearOrder.lift' (Fin 3) (Fin 3) O (Equiv.swap 1 2) (Equiv.swap 1 2).injective
    let f : Fin 3 → ℕ := ![0, 0, 2]
    let f₁ : Fin 3 → ℕ := elemTransfer f 2 1
    let fstar : Fin 3 → ℕ := ![0, 2, 0]
    H.leviGraph.Connected ∧
      (∀ e ∈ H.edges, (H.inc e).Nonempty) ∧
      IsAdjacentEdgeSwap H O O' 1 2 ∧
      H.IsHypertree f ∧ H.IsHypertree f₁ ∧ H.IsHypertree fstar ∧
      ¬ H.IsHypertree (elemTransfer f 1 2) ∧
      ¬ H.IsHypertree (elemTransfer fstar 2 1) ∧
      @IsExternallyActive (Fin 3) (Fin 3) O H f 1 ∧
      @IsExternallyActive (Fin 3) (Fin 3) O H f 2 ∧
      ¬ @IsExternallyActive (Fin 3) (Fin 3) O' H f 1 ∧
      @IsExternallyActive (Fin 3) (Fin 3) O' H fstar 1 ∧
      ¬ @IsExternallyActive (Fin 3) (Fin 3) O H fstar 2 ∧
      @externalPassivity (Fin 3) (Fin 3) O H f ≠
        @externalPassivity (Fin 3) (Fin 3) O' H f₁ ∧
      @externalPassivity (Fin 3) (Fin 3) O H f =
        @externalPassivity (Fin 3) (Fin 3) O' H fstar ∧
      @externalPassivity (Fin 3) (Fin 3) O' H f =
        @externalPassivity (Fin 3) (Fin 3) O H fstar := by
  intro H O O' f f₁ fstar
  have hswap : IsAdjacentEdgeSwap H O O' 1 2 := by
    refine ⟨Finset.mem_univ 1, Finset.mem_univ 2, by decide, fun x _ ⟨h1, h2⟩ ↦ ?_,
      show O.lt 1 2 from by decide, fun a b _ _ h1 h2 ↦ ?_⟩
    · fin_cases x
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    · rw [swap12_lt_iff O]
      change (a < b ↔ Equiv.swap (1 : Fin 3) 2 a < Equiv.swap (1 : Fin 3) 2 b)
      fin_cases a <;> fin_cases b <;>
        first
        | exact False.elim (h1 ⟨rfl, rfl⟩)
        | exact False.elim (h2 ⟨rfl, rfl⟩)
        | exact ⟨fun h ↦ False.elim (by omega), fun h ↦ False.elim (by omega)⟩
        | decide
  have hf_ht : H.IsHypertree f := by
    rw [isHypertree_tableThreeCounterexample_iff]; decide
  have hf₁_eq : f₁ = ![0, 1, 1] := by
    ext i; fin_cases i
    · simp [f₁, elemTransfer_apply_other (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 1), f]
    · simp [f₁, f]
    · simp [f₁, elemTransfer_apply_first (by decide : (2 : Fin 3) ≠ 1), f]
  have hf₁_ht : H.IsHypertree f₁ := by
    rw [hf₁_eq, isHypertree_tableThreeCounterexample_iff]; decide
  have hfstar_ht : H.IsHypertree fstar := by
    rw [isHypertree_tableThreeCounterexample_iff]; decide
  have hf₂_not : ¬ H.IsHypertree (elemTransfer f 1 2) := by
    rw [isHypertree_tableThreeCounterexample_iff]
    intro ⟨_, hs⟩
    rw [elemTransfer_apply_other (by decide : (0 : Fin 3) ≠ 1) (by decide),
      elemTransfer_apply_first (by decide : (1 : Fin 3) ≠ 2),
      elemTransfer_apply_second (by decide : (1 : Fin 3) ≠ 2)] at hs
    have h0 : f 0 = 0 := rfl
    have h1 : f 1 = 0 := rfl
    have h2 : f 2 = 2 := rfl
    omega
  have hfstar_21_not : ¬ H.IsHypertree (elemTransfer fstar 2 1) := by
    rw [isHypertree_tableThreeCounterexample_iff]
    intro ⟨_, hs⟩
    rw [elemTransfer_apply_other (by decide : (0 : Fin 3) ≠ 2) (by decide),
      elemTransfer_apply_second (by decide : (2 : Fin 3) ≠ 1),
      elemTransfer_apply_first (by decide : (2 : Fin 3) ≠ 1)] at hs
    have h0 : fstar 0 = 0 := rfl
    have h1 : fstar 1 = 2 := rfl
    have h2 : fstar 2 = 0 := rfl
    omega
  have htr_12_star : H.IsHypertree (elemTransfer fstar 1 2) := by
    have heq : elemTransfer fstar 1 2 = f₁ := by
      rw [hf₁_eq]; ext i; fin_cases i
      · simp [elemTransfer_apply_other (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (0 : Fin 3) ≠ 2), fstar]
      · simp [elemTransfer_apply_first (by decide : (1 : Fin 3) ≠ 2), fstar]
      · simp [fstar]
    rw [heq]; exact hf₁_ht
  have htr_21_f1 : H.IsHypertree (elemTransfer f₁ 2 1) := by
    have heq : elemTransfer f₁ 2 1 = fstar := by
      rw [hf₁_eq]; ext i; fin_cases i
      · simp [elemTransfer_apply_other (by decide : (0 : Fin 3) ≠ 2)
          (by decide : (0 : Fin 3) ≠ 1), fstar]
      · simp [fstar]
      · simp [elemTransfer_apply_first (by decide : (2 : Fin 3) ≠ 1), fstar]
    rw [heq]; exact hfstar_ht
  have hf_supp : ∀ e', 1 ≤ f e' → e' = 2 := fun e' he' ↦ by
    fin_cases e'
    · simp [f] at he'
    · simp [f] at he'
    · rfl
  have hfstar_supp : ∀ e', 1 ≤ fstar e' → e' = 1 := fun e' he' ↦ by
    fin_cases e'
    · simp [fstar] at he'
    · rfl
    · simp [fstar] at he'
  have hf_ea1 : @IsExternallyActive (Fin 3) (Fin 3) O H f 1 := by
    rw [@isExternallyActive_iff (Fin 3) (Fin 3) O]
    refine ⟨(Finset.mem_univ (1 : Fin 3) : 1 ∈ H.edges), ?_⟩
    rintro ⟨_, e', _, hlt, hfe', _⟩
    obtain rfl := hf_supp e' hfe'
    exact absurd hlt (by decide)
  have hf_ea2 : @IsExternallyActive (Fin 3) (Fin 3) O H f 2 := by
    rw [@isExternallyActive_iff (Fin 3) (Fin 3) O]
    refine ⟨(Finset.mem_univ (2 : Fin 3) : 2 ∈ H.edges), ?_⟩
    rintro ⟨_, e', _, hlt, hfe', _⟩
    obtain rfl := hf_supp e' hfe'
    exact absurd hlt (by decide)
  have hf_not_ea1' : ¬ @IsExternallyActive (Fin 3) (Fin 3) O' H f 1 := by
    intro ha
    rw [@isExternallyActive_iff (Fin 3) (Fin 3) O'] at ha
    apply ha.2
    exact ⟨(Finset.mem_univ (1 : Fin 3) : 1 ∈ H.edges), 2,
      (Finset.mem_univ (2 : Fin 3) : 2 ∈ H.edges), show O.lt 1 2 from by decide,
      by simp [f], hf₁_ht⟩
  have hfstar_ea1' : @IsExternallyActive (Fin 3) (Fin 3) O' H fstar 1 := by
    rw [@isExternallyActive_iff (Fin 3) (Fin 3) O']
    refine ⟨(Finset.mem_univ (1 : Fin 3) : 1 ∈ H.edges), ?_⟩
    rintro ⟨_, e', _, hlt, hfe', _⟩
    obtain rfl := hfstar_supp e' hfe'
    exact absurd hlt (@lt_irrefl _ O'.toPreorder 1)
  have hfstar_not_ea2 : ¬ @IsExternallyActive (Fin 3) (Fin 3) O H fstar 2 := by
    intro ha
    rw [@isExternallyActive_iff (Fin 3) (Fin 3) O] at ha
    apply ha.2
    exact ⟨(Finset.mem_univ (2 : Fin 3) : 2 ∈ H.edges), 1,
      (Finset.mem_univ (1 : Fin 3) : 1 ∈ H.edges), by decide, by simp [fstar], htr_12_star⟩
  have hext_pass : ∀ (Ord : LinearOrder (Fin 3)) (g : Fin 3 → ℕ),
      @externalPassivity (Fin 3) (Fin 3) Ord H g =
        @Finset.card (Fin 3)
          (@Finset.filter (Fin 3) (@IsExternallyPassive (Fin 3) (Fin 3) Ord H g)
            (Classical.decPred _) H.edges) := fun Ord g ↦
    @externalPassivity_def (Fin 3) (Fin 3) Ord H g
  have hp_f_O : @externalPassivity (Fin 3) (Fin 3) O H f = 0 := by
    classical
    rw [hext_pass, Subsingleton.elim (Classical.decPred _) inferInstance,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e _ ⟨_, e', _, hlt, hfe', _⟩
    obtain rfl := hf_supp e' hfe'
    fin_cases e <;> exact absurd hlt (by decide)
  have hp_f_O' : @externalPassivity (Fin 3) (Fin 3) O' H f = 1 := by
    classical
    rw [hext_pass, Subsingleton.elim (Classical.decPred _) inferInstance]
    have hflt : H.edges.filter (@IsExternallyPassive (Fin 3) (Fin 3) O' H f) = {1} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, H,
        tableThreeCounterexampleHypergraph_edges]
      constructor
      · rintro ⟨_, _, e', _, hlt, hfe', _⟩
        obtain rfl := hf_supp e' hfe'
        rw [swap12_lt_iff O] at hlt
        fin_cases e
        · exact absurd hlt (by decide)
        · rfl
        · exact absurd hlt (by decide)
      · rintro rfl
        exact ⟨Finset.mem_univ 1, Finset.mem_univ 1, 2, Finset.mem_univ 2,
          show O.lt 1 2 from by decide, by simp [f], hf₁_ht⟩
    rw [hflt, Finset.card_singleton]
  have hp_f1_O' : @externalPassivity (Fin 3) (Fin 3) O' H f₁ = 1 := by
    classical
    rw [hext_pass, Subsingleton.elim (Classical.decPred _) inferInstance]
    have hflt : H.edges.filter (@IsExternallyPassive (Fin 3) (Fin 3) O' H f₁) = {1} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, H,
        tableThreeCounterexampleHypergraph_edges]
      constructor
      · rintro ⟨_, _, e', _, hlt, hfe', _⟩
        have he'12 : e' = 1 ∨ e' = 2 := by
          fin_cases e'
          · simp [hf₁_eq] at hfe'
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [swap12_lt_iff O] at hlt
        rcases he'12 with rfl | rfl
        · fin_cases e <;> exact absurd hlt (by decide)
        · fin_cases e
          · exact absurd hlt (by decide)
          · rfl
          · exact absurd hlt (by decide)
      · rintro rfl
        exact ⟨Finset.mem_univ 1, Finset.mem_univ 1, 2, Finset.mem_univ 2,
          show O.lt 1 2 from by decide, by simp [hf₁_eq], htr_21_f1⟩
    rw [hflt, Finset.card_singleton]
  have hp_fstar_O' : @externalPassivity (Fin 3) (Fin 3) O' H fstar = 0 := by
    classical
    rw [hext_pass, Subsingleton.elim (Classical.decPred _) inferInstance,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e _ ⟨_, e', _, hlt, hfe', _⟩
    obtain rfl := hfstar_supp e' hfe'
    rw [swap12_lt_iff O] at hlt
    fin_cases e <;> exact absurd hlt (by decide)
  have hp_fstar_O : @externalPassivity (Fin 3) (Fin 3) O H fstar = 1 := by
    classical
    rw [hext_pass, Subsingleton.elim (Classical.decPred _) inferInstance]
    have hflt : H.edges.filter (@IsExternallyPassive (Fin 3) (Fin 3) O H fstar) = {2} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, H,
        tableThreeCounterexampleHypergraph_edges]
      constructor
      · rintro ⟨_, _, e', _, hlt, hfe', _⟩
        obtain rfl := hfstar_supp e' hfe'
        fin_cases e
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · rfl
      · rintro rfl
        exact ⟨Finset.mem_univ 2, Finset.mem_univ 2, 1, Finset.mem_univ 1,
          by decide, by simp [fstar], htr_12_star⟩
    rw [hflt, Finset.card_singleton]
  exact ⟨tableThreeCounterexample_connected,
    fun e _ ↦ by
      dsimp only [H]
      rw [tableThreeCounterexampleHypergraph_inc]
      fin_cases e <;> simp,
    hswap, hf_ht, hf₁_ht, hfstar_ht, hf₂_not, hfstar_21_not, hf_ea1, hf_ea2, hf_not_ea1',
    hfstar_ea1', hfstar_not_ea2, by omega, by omega, by omega⟩

end TableThreeWitness

end Papers.arxiv_2201_12496
