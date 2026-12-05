module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stewart Fabila-Carrasco, Fernando
   Lledó, Olaf Post, "Isospectral graphs via spectral bracketing", arXiv:2207.03924,
   https://arxiv.org/abs/2207.03924, DOI: https://doi.org/10.1016/j.laa.2024.04.027. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03924.CompleteBipartite

/-!
# Edge Subdivision and Isospectral Subdivision Families

Formalizes Section 4.3 of Fabila-Carrasco, Lledó, and Post (2025):
the all-edge subdivision graph $S(G) = G.\text{oneSubdivision}$, its normalized Laplacian and
signless Laplacian spectra and isospectrality transfer, the concrete subdivided fuzzy-ball family
$S(\widehat{K}_5(A))$ vs $S(\widehat{K}_5(B))$ for $A = \{2, 3\}$ and $B = \{1, 4\}$
(Figure `\label{fig:final.ex}`), Example 4.7 $S(\widehat{K}_{2,5}(A))$ vs $S(\widehat{K}_{2,5}(B))$
for $A = \{4, 1\}$ and $B = \{2, 3\}$ (Figure `\label{fig:subdivision2.ex}`), and Kirchhoff
isospectrality of the associated equilateral metric graphs.

## Main declarations (`namespace Papers.arxiv_2207_03924`)

- `edgeSubdivision`, `degree_multiset_edgeSubdivision`,
  `edgeSubdivision_not_iso_and_isospectral`,
  `edgeSubdivision_equilateralMetricGraph_not_iso_and_isospectral`
- `subdivided_fuzzyBall_not_iso_and_isospectral`,
  `subdivided_fuzzyBall_equilateralMetricGraph_not_iso_and_isospectral`,
  `subdivided_fuzzyCompleteBipartite_not_iso_and_isospectral`,
  `subdivided_fuzzyCompleteBipartite_equilateralMetricGraph_not_iso_and_isospectral`
- `subdivided_fuzzyBall_five_two_spectrum_multiset`,
  `subdivided_fuzzyBall_five_two_example`
- `subdivided_fuzzyCompleteBipartite_two_five_example`

## Source correspondence

Corresponds to `main.tex` Section 4.3
(`\label{subsec:example2}`, Figure `\label{fig:final.ex}`, Example 4.7 with Figure
`\label{fig:subdivision2.ex}`, and the metric-graph corollary at lines 2797–2801).

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03924

open Finset Matrix SimpleGraph

section EdgeSubdivision

/-- All-edge subdivision graph `S(G)` obtained by subdividing every edge of `G` with a degree-`2`
midpoint vertex. -/
abbrev edgeSubdivision {V : Type*} (G : SimpleGraph V) : SimpleGraph (OneSubdivVertex G) :=
  G.oneSubdivision

lemma hasNoIsolatedVertices_edgeSubdivision {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : HasNoIsolatedVertices G) :
    HasNoIsolatedVertices (edgeSubdivision G) :=
  G.degree_pos_oneSubdivision hdeg

lemma card_edgeFinset_edgeSubdivision {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(edgeSubdivision G).edgeFinset = 2 * #G.edgeFinset := by
  have hsum := @SimpleGraph.sum_degrees_eq_twice_card_edges _ (edgeSubdivision G) _
    (SimpleGraph.instDecidableRelOneSubdivision G)
  have hcard_e : ∀ (instF : Fintype {e : Sym2 V // e ∈ G.edgeSet}),
      @Fintype.card {e : Sym2 V // e ∈ G.edgeSet} instF = #G.edgeFinset := by
    intro instF
    rw [← Finset.card_univ (α := {e : Sym2 V // e ∈ G.edgeSet})]
    exact Finset.card_bij (fun x _ ↦ x.1)
      (fun x _ ↦ G.mem_edgeFinset.mpr x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
  have hdeg_sum : ∑ x : OneSubdivVertex G, (edgeSubdivision G).degree x =
      (∑ v : V, G.degree v) + ∑ _e : {e : Sym2 V // e ∈ G.edgeSet}, 2 := by
    simp only [Fintype.sum_sum_type, G.degree_oneSubdivision_inl, G.degree_oneSubdivision_inr]
    congr 1
    exact Finset.sum_congr (by convert rfl) fun _ _ ↦ rfl
  rw [hdeg_sum, SimpleGraph.sum_degrees_eq_twice_card_edges G, Finset.sum_const,
    Finset.card_univ, hcard_e _, nsmul_eq_mul, mul_comm _ 2] at hsum
  simp only [Nat.cast_id] at hsum
  omega

/-- Degree multiset of `S(G)` equals `(Finset.univ.val.map fun v ↦ G.degree v) +
Multiset.replicate #E 2`. -/
theorem degree_multiset_edgeSubdivision {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.val.map fun x ↦ (edgeSubdivision G).degree x) =
      (Finset.univ.val.map fun v ↦ G.degree v) + Multiset.replicate #G.edgeFinset 2 := by
  have hcard_e : ∀ (instF : Fintype {e : Sym2 V // e ∈ G.edgeSet}),
      @Fintype.card {e : Sym2 V // e ∈ G.edgeSet} instF = #G.edgeFinset := by
    intro instF
    rw [← Finset.card_univ (α := {e : Sym2 V // e ∈ G.edgeSet})]
    exact Finset.card_bij (fun x _ ↦ x.1)
      (fun x _ ↦ G.mem_edgeFinset.mpr x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
  ext n
  simp only [Multiset.count_add, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_filter, Multiset.count_replicate, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr (M := ℕ) rfl fun v _ ↦ ?_
    simp [G.degree_oneSubdivision_inl]
  · simp only [G.degree_oneSubdivision_inr, eq_comm, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hcard_e _]
    simp only [SimpleGraph.edgeFinset_card]
    congr 2
    exact Subsingleton.elim _ _

lemma degreeList_edgeSubdivision_ne_of_degreeList_ne {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg_ne : degreeList G₁ ≠ degreeList G₂) (hedges : #G₁.edgeFinset = #G₂.edgeFinset) :
    degreeList (edgeSubdivision G₁) ≠ degreeList (edgeSubdivision G₂) := by
  intro heq
  have hm1 : (Finset.univ.val.map fun x ↦ (edgeSubdivision G₁).degree x) =
      (Finset.univ.val.map fun y ↦ (edgeSubdivision G₂).degree y) := by
    rw [← coe_degreeList, ← coe_degreeList, heq]
  rw [degree_multiset_edgeSubdivision, degree_multiset_edgeSubdivision, hedges] at hm1
  have hm2 : (Finset.univ.val.map fun v ↦ G₁.degree v) =
      (Finset.univ.val.map fun w ↦ G₂.degree w) :=
    add_right_cancel hm1
  rw [← coe_degreeList, ← coe_degreeList] at hm2
  have hs1 : (degreeList G₁).Pairwise (· ≤ ·) := by
    convert degreeList_pairwise_le G₁
  have hs2 : (degreeList G₂).Pairwise (· ≤ ·) := by
    convert degreeList_pairwise_le G₂
  exact hdeg_ne ((Multiset.coe_eq_coe.mp hm2).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs1 hs2)

/-- **General edge-subdivision isospectrality transfer**:
if `G₁` and `G₂` have no isolated vertices, distinct degree lists, equal edge counts, and equal
`signlessSpectrum`, then `S(G₁)` and `S(G₂)` are non-isomorphic and isospectral for both `\Delta`
and `\Delta^+`. -/
theorem edgeSubdivision_not_iso_and_isospectral {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg₁ : HasNoIsolatedVertices G₁) (hdeg₂ : HasNoIsolatedVertices G₂)
    (hdeg_ne : degreeList G₁ ≠ degreeList G₂)
    (hedges : #G₁.edgeFinset = #G₂.edgeFinset)
    (hsign : signlessSpectrum G₁ = signlessSpectrum G₂) :
    IsEmpty (edgeSubdivision G₁ ≃g edgeSubdivision G₂) ∧
      laplacianSpectrum (edgeSubdivision G₁) = laplacianSpectrum (edgeSubdivision G₂) ∧
      signlessSpectrum (edgeSubdivision G₁) = signlessSpectrum (edgeSubdivision G₂) := by
  have hqchar : G₁.normSignlessLapMatrix.charpoly = G₂.normSignlessLapMatrix.charpoly :=
    signlessSpectrum_eq_iff_charpoly_eq.mp hsign
  have hniso : IsEmpty (edgeSubdivision G₁ ≃g edgeSubdivision G₂) := ⟨fun φ ↦ by
    have hmult : (Finset.univ.val.map fun x ↦ (edgeSubdivision G₁).degree x) =
        (Finset.univ.val.map fun y ↦ (edgeSubdivision G₂).degree y) := by
      have huniv : (Finset.univ : Finset (OneSubdivVertex G₂)).val = Finset.univ.val.map φ := by
        have hm : (Finset.univ.map φ.toEquiv.toEmbedding :
            Finset (OneSubdivVertex G₂)) = Finset.univ :=
          Finset.eq_univ_of_forall fun w ↦ Finset.mem_map.mpr
            ⟨φ.symm w, Finset.mem_univ _, φ.apply_symm_apply w⟩
        exact (congrArg Finset.val hm).symm
      rw [huniv, Multiset.map_map]
      exact Multiset.map_congr rfl fun v _ ↦ (φ.degree_eq v).symm
    apply degreeList_edgeSubdivision_ne_of_degreeList_ne hdeg_ne hedges
    rw [degreeList_def, degreeList_def, hmult]⟩
  refine ⟨hniso, ?_, ?_⟩
  · exact laplacianSpectrum_eq_iff_charpoly_eq.mpr
      (charpoly_normLapMatrix_oneSubdivision_eq hdeg₁ hdeg₂ hqchar hedges)
  · exact signlessSpectrum_eq_iff_charpoly_eq.mpr
      (charpoly_normSignlessLapMatrix_oneSubdivision_eq hdeg₁ hdeg₂ hqchar hedges)

lemma connected_edgeSubdivision {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    (edgeSubdivision G).Connected := by
  have hreach_inl : ∀ u v : V, (edgeSubdivision G).Reachable (.inl u) (.inl v) := by
    intro u v
    obtain ⟨p⟩ := hG u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
        let e : {e : Sym2 V // e ∈ G.edgeSet} := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
        have h1 : (edgeSubdivision G).Adj (.inl a) (.inr e) := Sym2.mem_mk_left a b
        have h2 : (edgeSubdivision G).Adj (.inr e) (.inl b) := Sym2.mem_mk_right a b
        exact (h1.reachable.trans h2.reachable).trans ih
  have hreach_inr : ∀ e : {e : Sym2 V // e ∈ G.edgeSet},
      ∃ v : V, (edgeSubdivision G).Reachable (.inl v) (.inr e) := by
    rintro ⟨z, hz⟩
    induction z using Sym2.ind with | _ a b =>
    exact ⟨a, (show (edgeSubdivision G).Adj (.inl a) (.inr ⟨s(a, b), hz⟩) from
      Sym2.mem_mk_left a b).reachable⟩
  obtain ⟨v₀⟩ := hG.nonempty
  have : Nonempty (OneSubdivVertex G) := ⟨.inl v₀⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with u | e₁ <;> rcases y with v | e₂
  · exact hreach_inl u v
  · obtain ⟨w, hw⟩ := hreach_inr e₂
    exact (hreach_inl u w).trans hw
  · obtain ⟨u, hu⟩ := hreach_inr e₁
    exact hu.symm.trans (hreach_inl u v)
  · obtain ⟨u, hu⟩ := hreach_inr e₁
    obtain ⟨w, hw⟩ := hreach_inr e₂
    exact hu.symm.trans ((hreach_inl u w).trans hw)

/-- **Metric-graph corollary for edge subdivisions (`\label{subsec:example2}`, lines 2797–2801)**:
if `G₁` and `G₂` are connected with no isolated vertices, equal edge counts, equal
`signlessSpectrum`, and a degree `d ≠ 2` occurring with different vertex counts, then for every
`L > 0` the equilateral metric graphs `\overline{S(G_1)}` and `\overline{S(G_2)}` are
combinatorially, topologically, and isometrically non-isomorphic, yet Kirchhoff-isospectral. -/
theorem edgeSubdivision_equilateralMetricGraph_not_iso_and_isospectral {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hdeg₁ : HasNoIsolatedVertices G₁) (hdeg₂ : HasNoIsolatedVertices G₂)
    (hedges : #G₁.edgeFinset = #G₂.edgeFinset)
    (hsign : signlessSpectrum G₁ = signlessSpectrum G₂)
    {d : ℕ} (hd_ne2 : d ≠ 2)
    (hncard_ne : {v | G₁.degree v = d}.ncard ≠ {w | G₂.degree w = d}.ncard)
    (L : ℝ) (hL : 0 < L) :
    have _ : Nonempty (OneSubdivVertex G₁) := ⟨.inl hconn₁.nonempty.some⟩
    have _ : Nonempty (OneSubdivVertex G₂) := ⟨.inl hconn₂.nonempty.some⟩
    have _ : Fact ((edgeSubdivision G₁).toEquilateralMetricGraph L hL).IsPreconnected :=
      ⟨(connected_edgeSubdivision hconn₁).preconnected.toEquilateralMetricGraph_isPreconnected
        L hL⟩
    have _ : Fact ((edgeSubdivision G₂).toEquilateralMetricGraph L hL).IsPreconnected :=
      ⟨(connected_edgeSubdivision hconn₂).preconnected.toEquilateralMetricGraph_isPreconnected
        L hL⟩
    IsEmpty (MetricGraph.CombIso ((edgeSubdivision G₁).toEquilateralMetricGraph L hL)
        ((edgeSubdivision G₂).toEquilateralMetricGraph L hL)) ∧
      IsEmpty (((edgeSubdivision G₁).toEquilateralMetricGraph L hL).Point ≃ₜ
        ((edgeSubdivision G₂).toEquilateralMetricGraph L hL).Point) ∧
      IsEmpty (((edgeSubdivision G₁).toEquilateralMetricGraph L hL).Point ≃ᵢ
        ((edgeSubdivision G₂).toEquilateralMetricGraph L hL).Point) ∧
      ((edgeSubdivision G₁).toEquilateralMetricGraph L hL).schrodingerEigval ∅ 0 0 =
        ((edgeSubdivision G₂).toEquilateralMetricGraph L hL).schrodingerEigval ∅ 0 0 := by
  have hcount₁ : {x | (edgeSubdivision G₁).degree x = d}.ncard = {v | G₁.degree v = d}.ncard := by
    rw [show {x | (edgeSubdivision G₁).degree x = d} =
        ((Finset.univ.filter fun x ↦ (edgeSubdivision G₁).degree x = d) : Finset _) by ext; simp,
      show {v | G₁.degree v = d} =
        ((Finset.univ.filter fun v ↦ G₁.degree v = d) : Finset _) by ext; simp,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
    refine (Finset.card_bij
      (fun (v : V₁) (_ : v ∈ Finset.univ.filter fun v ↦ G₁.degree v = d) ↦
        (Sum.inl v : OneSubdivVertex G₁))
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          G₁.degree_oneSubdivision_inl] at hv ⊢
        exact hv)
      (fun _ _ _ _ h ↦ Sum.inl.inj h)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases x with v | e
        · rw [G₁.degree_oneSubdivision_inl] at hx
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        · rw [G₁.degree_oneSubdivision_inr] at hx
          exact absurd hx.symm hd_ne2)).symm
  have hcount₂ : {y | (edgeSubdivision G₂).degree y = d}.ncard = {w | G₂.degree w = d}.ncard := by
    rw [show {y | (edgeSubdivision G₂).degree y = d} =
        ((Finset.univ.filter fun y ↦ (edgeSubdivision G₂).degree y = d) : Finset _) by ext; simp,
      show {w | G₂.degree w = d} =
        ((Finset.univ.filter fun w ↦ G₂.degree w = d) : Finset _) by ext; simp,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
    refine (Finset.card_bij
      (fun (w : V₂) (_ : w ∈ Finset.univ.filter fun w ↦ G₂.degree w = d) ↦
        (Sum.inl w : OneSubdivVertex G₂))
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          G₂.degree_oneSubdivision_inl] at hw ⊢
        exact hw)
      (fun _ _ _ _ h ↦ Sum.inl.inj h)
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases y with w | e
        · rw [G₂.degree_oneSubdivision_inl] at hy
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · rw [G₂.degree_oneSubdivision_inr] at hy
          exact absurd hy.symm hd_ne2)).symm
  have hncardS_ne : {x | (edgeSubdivision G₁).degree x = d}.ncard ≠
      {y | (edgeSubdivision G₂).degree y = d}.ncard := by
    rw [hcount₁, hcount₂]; exact hncard_ne
  have hmsetS_ne : (Finset.univ.val.map fun x ↦ (edgeSubdivision G₁).degree x) ≠
      (Finset.univ.val.map fun y ↦ (edgeSubdivision G₂).degree y) := by
    intro hm
    have hc1 := congrArg (Multiset.count d) hm
    have hcnt₁ : Multiset.count d (Finset.univ.val.map fun x ↦ (edgeSubdivision G₁).degree x) =
        {x | (edgeSubdivision G₁).degree x = d}.ncard := by
      rw [show {x | (edgeSubdivision G₁).degree x = d} =
          ((Finset.univ.filter fun x ↦ (edgeSubdivision G₁).degree x = d) : Finset _) by ext; simp,
        Set.ncard_coe_finset, Multiset.count_map, ← Finset.filter_val, Finset.card_def]
      congr 1; ext x; simp [eq_comm]
    have hcnt₂ : Multiset.count d (Finset.univ.val.map fun y ↦ (edgeSubdivision G₂).degree y) =
        {y | (edgeSubdivision G₂).degree y = d}.ncard := by
      rw [show {y | (edgeSubdivision G₂).degree y = d} =
          ((Finset.univ.filter fun y ↦ (edgeSubdivision G₂).degree y = d) : Finset _) by ext; simp,
        Set.ncard_coe_finset, Multiset.count_map, ← Finset.filter_val, Finset.card_def]
      congr 1; ext y; simp [eq_comm]
    rw [hcnt₁, hcnt₂] at hc1
    exact hncardS_ne hc1
  have hqchar : G₁.normSignlessLapMatrix.charpoly = G₂.normSignlessLapMatrix.charpoly :=
    signlessSpectrum_eq_iff_charpoly_eq.mp hsign
  have hcharS : (edgeSubdivision G₁).normLapMatrix.charpoly =
      (edgeSubdivision G₂).normLapMatrix.charpoly :=
    charpoly_normLapMatrix_oneSubdivision_eq hdeg₁ hdeg₂ hqchar hedges
  have hedgesS : #(edgeSubdivision G₁).edgeFinset = #(edgeSubdivision G₂).edgeFinset := by
    rw [card_edgeFinset_edgeSubdivision, card_edgeFinset_edgeSubdivision, hedges]
  have : Nonempty (OneSubdivVertex G₁) := ⟨.inl hconn₁.nonempty.some⟩
  have : Nonempty (OneSubdivVertex G₂) := ⟨.inl hconn₂.nonempty.some⟩
  have : Fact ((edgeSubdivision G₁).toEquilateralMetricGraph L hL).IsPreconnected :=
    ⟨(connected_edgeSubdivision hconn₁).preconnected.toEquilateralMetricGraph_isPreconnected L hL⟩
  have : Fact ((edgeSubdivision G₂).toEquilateralMetricGraph L hL).IsPreconnected :=
    ⟨(connected_edgeSubdivision hconn₂).preconnected.toEquilateralMetricGraph_isPreconnected L hL⟩
  exact ⟨SimpleGraph.isEmpty_combIso_toEquilateralMetricGraph_of_degree_multiset_ne
      L L hL hL hmsetS_ne,
    MetricGraph.isEmpty_homeomorph_toEquilateralMetricGraph_of_ncard_degree_ne
      L L hL hL hd_ne2 hncardS_ne,
    MetricGraph.isEmpty_isometryEquiv_toEquilateralMetricGraph_of_ncard_degree_ne
      L L hL hL hd_ne2 hncardS_ne,
    SimpleGraph.schrodingerEigval_toEquilateralMetricGraph_eq
      (hasNoIsolatedVertices_edgeSubdivision G₁ hdeg₁)
      (hasNoIsolatedVertices_edgeSubdivision G₂ hdeg₂) hcharS hedgesS L hL⟩

/-! ### 4.3.1 Subdivided Fuzzy Ball and Fuzzy Complete Bipartite Families -/

/-- **Subdivided fuzzy-ball isospectrality theorem**: for distinct
`s`-partitions `A ≠ B` of `r`, `S(\widehat{K}_r(A))` and `S(\widehat{K}_r(B))` are non-isomorphic
and isospectral for both `\Delta` and `\Delta^+`. -/
theorem subdivided_fuzzyBall_not_iso_and_isospectral {r s : ℕ} {A B : SPartition r s}
    (hne : A ≠ B) :
    IsEmpty (edgeSubdivision (fuzzyBall r A) ≃g edgeSubdivision (fuzzyBall r B)) ∧
      laplacianSpectrum (edgeSubdivision (fuzzyBall r A)) =
        laplacianSpectrum (edgeSubdivision (fuzzyBall r B)) ∧
      signlessSpectrum (edgeSubdivision (fuzzyBall r A)) =
        signlessSpectrum (edgeSubdivision (fuzzyBall r B)) := by
  obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne
  have hr2 : 2 ≤ r := by omega
  have hdegA : HasNoIsolatedVertices (fuzzyBall r A) := hasNoIsolatedVertices_fuzzyBall hr2 A
  have hdegB : HasNoIsolatedVertices (fuzzyBall r B) := hasNoIsolatedVertices_fuzzyBall hr2 B
  have hedges : #(fuzzyBall r A).edgeFinset = #(fuzzyBall r B).edgeFinset :=
    (card_edgeFinset_fuzzyBall A).trans (card_edgeFinset_fuzzyBall B).symm
  obtain ⟨_, _, hsign⟩ := fuzzyBall_not_iso_and_isospectral hne
  exact edgeSubdivision_not_iso_and_isospectral hdegA hdegB (degreeList_fuzzyBall_ne_of_ne hne)
    hedges hsign

/-- **Metric-graph corollary for subdivided fuzzy balls**:
for distinct `s`-partitions `A ≠ B` of `r` and `L > 0`, the equilateral metric realizations
`\overline{S(\widehat{K}_r(A))}` and `\overline{S(\widehat{K}_r(B))}` are combinatorially,
topologically, and isometrically non-isomorphic, yet Kirchhoff-isospectral. -/
theorem subdivided_fuzzyBall_equilateralMetricGraph_not_iso_and_isospectral {r s : ℕ}
    {A B : SPartition r s} (hne : A ≠ B) (L : ℝ) (hL : 0 < L) :
    have _ : Fact ((edgeSubdivision (fuzzyBall r A)).toEquilateralMetricGraph L
        hL).IsPreconnected :=
      ⟨(connected_edgeSubdivision (connected_fuzzyBall
        (by obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne; omega) A)).preconnected
        |>.toEquilateralMetricGraph_isPreconnected L hL⟩
    have _ : Fact ((edgeSubdivision (fuzzyBall r B)).toEquilateralMetricGraph L
        hL).IsPreconnected :=
      ⟨(connected_edgeSubdivision (connected_fuzzyBall
        (by obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne; omega) B)).preconnected
        |>.toEquilateralMetricGraph_isPreconnected L hL⟩
    let SA := (edgeSubdivision (fuzzyBall r A)).toEquilateralMetricGraph L hL
    let SB := (edgeSubdivision (fuzzyBall r B)).toEquilateralMetricGraph L hL
    IsEmpty (MetricGraph.CombIso SA SB) ∧
      IsEmpty (SA.Point ≃ₜ SB.Point) ∧
      IsEmpty (SA.Point ≃ᵢ SB.Point) ∧
      SA.schrodingerEigval ∅ 0 0 = SB.schrodingerEigval ∅ 0 0 := by
  classical
  obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne
  have hr2 : 2 ≤ r := by omega
  have hconnA : (fuzzyBall r A).Connected := connected_fuzzyBall hr2 A
  have hconnB : (fuzzyBall r B).Connected := connected_fuzzyBall hr2 B
  have hdegA : HasNoIsolatedVertices (fuzzyBall r A) := hasNoIsolatedVertices_fuzzyBall hr2 A
  have hdegB : HasNoIsolatedVertices (fuzzyBall r B) := hasNoIsolatedVertices_fuzzyBall hr2 B
  have hedges : #(fuzzyBall r A).edgeFinset = #(fuzzyBall r B).edgeFinset :=
    (card_edgeFinset_fuzzyBall A).trans (card_edgeFinset_fuzzyBall B).symm
  obtain ⟨_, _, hsign⟩ := fuzzyBall_not_iso_and_isospectral hne
  obtain ⟨d, hd_ne2, hcount_ne⟩ := SPartition.exists_ne_two_count_ne_of_ne hne
  have hncard_ne : {v | (fuzzyBall r A).degree v = d}.ncard ≠
      {w | (fuzzyBall r B).degree w = d}.ncard := by
    have hcount_eq : ∀ {C : SPartition r s},
        {v | (fuzzyBall r C).degree v = d}.ncard =
          Multiset.count d (Multiset.replicate r r + C.multiset) := by
      intro C
      rw [show {v | (fuzzyBall r C).degree v = d} =
          ((Finset.univ.filter fun v ↦ (fuzzyBall r C).degree v = d) : Finset _) by ext; simp,
        ← degree_multiset_fuzzyBall, Set.ncard_coe_finset, Multiset.count_map,
        Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun _ _ ↦ eq_comm
    rw [hcount_eq, hcount_eq, Multiset.count_add d (Multiset.replicate r r) A.multiset,
      Multiset.count_add d (Multiset.replicate r r) B.multiset]
    omega
  exact edgeSubdivision_equilateralMetricGraph_not_iso_and_isospectral
    hconnA hconnB hdegA hdegB hedges hsign hd_ne2 hncard_ne L hL

/-- **Subdivided fuzzy complete bipartite isospectrality theorem**:
for `p ≥ 1` and distinct `s`-partitions `A ≠ B` of `r`, `S(\widehat{K}_{p,r}(A))` and
`S(\widehat{K}_{p,r}(B))` are non-isomorphic and isospectral for both `\Delta` and `\Delta^+`. -/
theorem subdivided_fuzzyCompleteBipartite_not_iso_and_isospectral {p r s : ℕ} (hp : 1 ≤ p)
    {A B : SPartition r s} (hne : A ≠ B) :
    IsEmpty (edgeSubdivision (fuzzyCompleteBipartite p r A) ≃g
        edgeSubdivision (fuzzyCompleteBipartite p r B)) ∧
      laplacianSpectrum (edgeSubdivision (fuzzyCompleteBipartite p r A)) =
        laplacianSpectrum (edgeSubdivision (fuzzyCompleteBipartite p r B)) ∧
      signlessSpectrum (edgeSubdivision (fuzzyCompleteBipartite p r A)) =
        signlessSpectrum (edgeSubdivision (fuzzyCompleteBipartite p r B)) := by
  obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne
  have hr1 : 1 ≤ r := by omega
  have hdegA : HasNoIsolatedVertices (fuzzyCompleteBipartite p r A) :=
    hasNoIsolatedVertices_fuzzyCompleteBipartite hr1 A
  have hdegB : HasNoIsolatedVertices (fuzzyCompleteBipartite p r B) :=
    hasNoIsolatedVertices_fuzzyCompleteBipartite hr1 B
  have hedges : #(fuzzyCompleteBipartite p r A).edgeFinset =
      #(fuzzyCompleteBipartite p r B).edgeFinset :=
    (card_edgeFinset_fuzzyCompleteBipartite p r A).trans
      (card_edgeFinset_fuzzyCompleteBipartite p r B).symm
  obtain ⟨_, _, hsign⟩ := fuzzyCompleteBipartite_not_iso_and_isospectral hp hne
  exact edgeSubdivision_not_iso_and_isospectral hdegA hdegB
    (degreeList_fuzzyCompleteBipartite_ne_of_ne p r hne) hedges hsign

/-- **Metric-graph corollary for subdivided fuzzy complete bipartite graphs**: for `p ≥ 1`,
distinct `s`-partitions `A ≠ B` of `r`, and `L > 0`,
the equilateral metric realizations `\overline{S(\widehat{K}_{p,r}(A))}` and
`\overline{S(\widehat{K}_{p,r}(B))}` are combinatorially, topologically, and isometrically
non-isomorphic, yet Kirchhoff-isospectral. -/
theorem subdivided_fuzzyCompleteBipartite_equilateralMetricGraph_not_iso_and_isospectral
    {p r s : ℕ} (hp : 1 ≤ p) {A B : SPartition r s} (hne : A ≠ B) (L : ℝ) (hL : 0 < L) :
    have _ : Fact ((edgeSubdivision (fuzzyCompleteBipartite p r A)).toEquilateralMetricGraph L
        hL).IsPreconnected :=
      ⟨(connected_edgeSubdivision (connected_fuzzyCompleteBipartite hp
        (by obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne; omega) A)).preconnected
        |>.toEquilateralMetricGraph_isPreconnected L hL⟩
    have _ : Fact ((edgeSubdivision (fuzzyCompleteBipartite p r B)).toEquilateralMetricGraph L
        hL).IsPreconnected :=
      ⟨(connected_edgeSubdivision (connected_fuzzyCompleteBipartite hp
        (by obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne; omega) B)).preconnected
        |>.toEquilateralMetricGraph_isPreconnected L hL⟩
    let SA := (edgeSubdivision (fuzzyCompleteBipartite p r A)).toEquilateralMetricGraph L hL
    let SB := (edgeSubdivision (fuzzyCompleteBipartite p r B)).toEquilateralMetricGraph L hL
    IsEmpty (MetricGraph.CombIso SA SB) ∧
      IsEmpty (SA.Point ≃ₜ SB.Point) ∧
      IsEmpty (SA.Point ≃ᵢ SB.Point) ∧
      SA.schrodingerEigval ∅ 0 0 = SB.schrodingerEigval ∅ 0 0 := by
  classical
  obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne
  have hr1 : 1 ≤ r := by omega
  have hconnA : (fuzzyCompleteBipartite p r A).Connected :=
    connected_fuzzyCompleteBipartite hp hr1 A
  have hconnB : (fuzzyCompleteBipartite p r B).Connected :=
    connected_fuzzyCompleteBipartite hp hr1 B
  have hdegA : HasNoIsolatedVertices (fuzzyCompleteBipartite p r A) :=
    hasNoIsolatedVertices_fuzzyCompleteBipartite hr1 A
  have hdegB : HasNoIsolatedVertices (fuzzyCompleteBipartite p r B) :=
    hasNoIsolatedVertices_fuzzyCompleteBipartite hr1 B
  have hedges : #(fuzzyCompleteBipartite p r A).edgeFinset =
      #(fuzzyCompleteBipartite p r B).edgeFinset :=
    (card_edgeFinset_fuzzyCompleteBipartite p r A).trans
      (card_edgeFinset_fuzzyCompleteBipartite p r B).symm
  obtain ⟨_, _, hsign⟩ := fuzzyCompleteBipartite_not_iso_and_isospectral hp hne
  obtain ⟨d, hd_ne2, hcount_ne⟩ := SPartition.exists_ne_two_count_ne_of_ne hne
  have hncard_ne : {v | (fuzzyCompleteBipartite p r A).degree v = d}.ncard ≠
      {w | (fuzzyCompleteBipartite p r B).degree w = d}.ncard := by
    have hcount_eq : ∀ {C : SPartition r s},
        {v | (fuzzyCompleteBipartite p r C).degree v = d}.ncard =
          Multiset.count d
            (Multiset.replicate p r + Multiset.replicate r (p + 1) + C.multiset) := by
      intro C
      rw [show {v | (fuzzyCompleteBipartite p r C).degree v = d} =
          ((Finset.univ.filter fun v ↦ (fuzzyCompleteBipartite p r C).degree v = d) : Finset _) by
          ext; simp,
        ← degree_multiset_fuzzyCompleteBipartite, Set.ncard_coe_finset, Multiset.count_map,
        ← Finset.filter_val, Finset.card_def]
      congr 1; ext v; simp [eq_comm]
    rw [hcount_eq, hcount_eq,
      Multiset.count_add d (Multiset.replicate p r + Multiset.replicate r (p + 1)) A.multiset,
      Multiset.count_add d (Multiset.replicate p r + Multiset.replicate r (p + 1)) B.multiset]
    omega
  exact edgeSubdivision_equilateralMetricGraph_not_iso_and_isospectral
    hconnA hconnB hdegA hdegB hedges hsign hd_ne2 hncard_ne L hL

/-! ### 4.3.2 Concrete Subdivision Families `S(\widehat{K}_5(A))` and `S(\widehat{K}_{2,5}(A))` -/

/-- Exact 22-element eigenvalue multiset of `S(\widehat{K}_5(A))` for any `2`-partition `A` of `5`
(Section 4.3, Figure `\label{fig:final.ex}` and spectral tables at lines 2441–2676):
`0`, `2`, `w_± = 1 ± (1/2)√((9 + √21)/5)`, `\widehat{w}_± = 1 ± (1/2)√((9 - √21)/5)` each of
multiplicity `1`, `z_± = 1 ± √(2/5)` each of multiplicity `4`, and `1` of multiplicity `8`. -/
theorem subdivided_fuzzyBall_five_two_spectrum_multiset (A : SPartition 5 2) :
    let wMinus := 1 - (1 / 2) * Real.sqrt ((1 / 5) * (9 + Real.sqrt 21))
    let wPlus := 1 + (1 / 2) * Real.sqrt ((1 / 5) * (9 + Real.sqrt 21))
    let wHatMinus := 1 - (1 / 2) * Real.sqrt ((1 / 5) * (9 - Real.sqrt 21))
    let wHatPlus := 1 + (1 / 2) * Real.sqrt ((1 / 5) * (9 - Real.sqrt 21))
    let zMinus := 1 - Real.sqrt (2 / 5)
    let zPlus := 1 + Real.sqrt (2 / 5)
    ((laplacianSpectrum (edgeSubdivision (fuzzyBall 5 A)) : List ℝ) : Multiset ℝ) =
      {(0 : ℝ), 2, wMinus, wPlus, wHatMinus, wHatPlus} +
        Multiset.replicate 4 zMinus + Multiset.replicate 4 zPlus + Multiset.replicate 8 1 := by
  intro wMinus wPlus wHatMinus wHatPlus zMinus zPlus
  have hdeg : HasNoIsolatedVertices (fuzzyBall 5 A) :=
    hasNoIsolatedVertices_fuzzyBall (by norm_num) A
  have hedge : #(fuzzyBall 5 A).edgeFinset = 15 := by
    rw [card_edgeFinset_fuzzyBall]
    decide
  have hord : graphOrder (fuzzyBall 5 A) = 7 := by
    rw [graphOrder_fuzzyBall]
  have hle : Fintype.card (Quotient (fuzzyBallSetoid 5 A)) ≤ #(fuzzyBall 5 A).edgeFinset := by
    rw [← graphOrder_def, hord, hedge]; norm_num
  have hroots_q : (fuzzyBall 5 A).normSignlessLapMatrix.charpoly.roots =
      {((9 - Real.sqrt 21) / 10 : ℝ), (9 + Real.sqrt 21) / 10, 2} +
        Multiset.replicate 4 (4 / 5 : ℝ) := by
    rw [← coe_signlessSpectrum_eq_roots_charpoly,
      fuzzyBall_signlessSpectrum_multiset (by norm_num) A,
      show Multiset.replicate 4 (4 / 5 : ℝ) = Multiset.replicate (3 + 1) (4 / 5 : ℝ) from rfl]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons]
    norm_num
    ext x
    simp only [Multiset.count_cons, Multiset.count_singleton]
    ring
  have hsq21_lt9 : Real.sqrt 21 < 9 := by
    rw [show (9 : ℝ) = Real.sqrt 81 by
      rw [show (81 : ℝ) = (9 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_id1 : Real.sqrt (((9 - Real.sqrt 21) / 10) / 2) =
      (1 / 2) * Real.sqrt ((1 / 5) * (9 - Real.sqrt 21)) := by
    have hnonneg : 0 ≤ (1 / 5 : ℝ) * (9 - Real.sqrt 21) := by linarith
    rw [show (((9 - Real.sqrt 21) / 10) / 2 : ℝ) =
        (1 / 2) ^ 2 * ((1 / 5) * (9 - Real.sqrt 21)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt_id2 : Real.sqrt (((9 + Real.sqrt 21) / 10) / 2) =
      (1 / 2) * Real.sqrt ((1 / 5) * (9 + Real.sqrt 21)) := by
    rw [show (((9 + Real.sqrt 21) / 10) / 2 : ℝ) =
        (1 / 2) ^ 2 * ((1 / 5) * (9 + Real.sqrt 21)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt_id3 : Real.sqrt ((4 / 5 : ℝ) / 2) = Real.sqrt (2 / 5) := by
    congr 1; norm_num
  rw [coe_laplacianSpectrum_eq_roots_charpoly,
    (fuzzyBall 5 A).roots_charpoly_normLapMatrix_oneSubdivision_of_le hdeg hle,
    hedge, ← graphOrder_def, hord, hroots_q]
  simp only [show 15 - 7 = 8 from rfl, Multiset.insert_eq_cons, Multiset.map_add,
    Multiset.map_cons, Multiset.map_singleton, Multiset.map_replicate,
    hsqrt_id1, hsqrt_id2, hsqrt_id3,
    show 1 - Real.sqrt ((2 : ℝ) / 2) = 0 by norm_num,
    show 1 + Real.sqrt ((2 : ℝ) / 2) = 2 by norm_num]
  change Multiset.replicate 8 (1 : ℝ) +
      (wHatMinus ::ₘ wMinus ::ₘ {(0 : ℝ)} + Multiset.replicate 4 zMinus) +
      (wHatPlus ::ₘ wPlus ::ₘ {(2 : ℝ)} + Multiset.replicate 4 zPlus) =
    (0 : ℝ) ::ₘ (2 : ℝ) ::ₘ wMinus ::ₘ wPlus ::ₘ wHatMinus ::ₘ {wHatPlus} +
      Multiset.replicate 4 zMinus + Multiset.replicate 4 zPlus + Multiset.replicate 8 1
  simp only [← Multiset.singleton_add]
  ac_rfl

/-- **Section 4.3 first example (`S(\widehat{K}_5(A))` vs `S(\widehat{K}_5(B))`, Figure
`\label{fig:final.ex}`)**: for `A = {2, 3}` and `B = {1, 4}`, `S(\widehat{K}_5(A))` and
`S(\widehat{K}_5(B))` have sorted degree lists `(2^(16), 3, 5, 5, 5, 5, 5)` and
`(1, 2^(15), 4, 5, 5, 5, 5, 5)`, and both discrete graphs and their equilateral metric
realizations are non-isomorphic and isospectral for `\Delta`, `\Delta^+`, and the Kirchhoff
Laplacian. -/
theorem subdivided_fuzzyBall_five_two_example (L : ℝ) (hL : 0 < L) :
    ∃ (A B : SPartition 5 2),
      A.multiset = {2, 3} ∧ B.multiset = {1, 4} ∧ A ≠ B ∧
      degreeList (edgeSubdivision (fuzzyBall 5 A)) = List.replicate 16 2 ++ [3, 5, 5, 5, 5, 5] ∧
      degreeList (edgeSubdivision (fuzzyBall 5 B)) =
        [1] ++ List.replicate 15 2 ++ [4, 5, 5, 5, 5, 5] ∧
      IsEmpty (edgeSubdivision (fuzzyBall 5 A) ≃g edgeSubdivision (fuzzyBall 5 B)) ∧
      laplacianSpectrum (edgeSubdivision (fuzzyBall 5 A)) =
        laplacianSpectrum (edgeSubdivision (fuzzyBall 5 B)) ∧
      signlessSpectrum (edgeSubdivision (fuzzyBall 5 A)) =
        signlessSpectrum (edgeSubdivision (fuzzyBall 5 B)) ∧
      have _ : Fact ((edgeSubdivision (fuzzyBall 5 A)).toEquilateralMetricGraph L
          hL).IsPreconnected :=
        ⟨(connected_edgeSubdivision (connected_fuzzyBall (by decide) A)).preconnected
          |>.toEquilateralMetricGraph_isPreconnected L hL⟩
      have _ : Fact ((edgeSubdivision (fuzzyBall 5 B)).toEquilateralMetricGraph L
          hL).IsPreconnected :=
        ⟨(connected_edgeSubdivision (connected_fuzzyBall (by decide) B)).preconnected
          |>.toEquilateralMetricGraph_isPreconnected L hL⟩
      let SA := (edgeSubdivision (fuzzyBall 5 A)).toEquilateralMetricGraph L hL
      let SB := (edgeSubdivision (fuzzyBall 5 B)).toEquilateralMetricGraph L hL
      IsEmpty (MetricGraph.CombIso SA SB) ∧
        IsEmpty (SA.Point ≃ₜ SB.Point) ∧
        IsEmpty (SA.Point ≃ᵢ SB.Point) ∧
        SA.schrodingerEigval ∅ 0 0 = SB.schrodingerEigval ∅ 0 0 := by
  let A : SPartition 5 2 := ⟨⟨({2, 3} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  let B : SPartition 5 2 := ⟨⟨({1, 4} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  have hA_mset : A.multiset = {2, 3} := rfl
  have hB_mset : B.multiset = {1, 4} := rfl
  have hne : A ≠ B := fun h ↦ by
    have : ({2, 3} : Multiset ℕ) = {1, 4} := congrArg SPartition.multiset h
    revert this; decide
  have hedgeA : #(fuzzyBall 5 A).edgeFinset = 15 := by
    rw [card_edgeFinset_fuzzyBall]; decide
  have hedgeB : #(fuzzyBall 5 B).edgeFinset = 15 := by
    rw [card_edgeFinset_fuzzyBall]; decide
  have hdegListA : degreeList (edgeSubdivision (fuzzyBall 5 A)) =
      List.replicate 16 2 ++ [3, 5, 5, 5, 5, 5] := by
    have hmset : ((degreeList (edgeSubdivision (fuzzyBall 5 A)) : List ℕ) : Multiset ℕ) =
        ((List.replicate 16 2 ++ [3, 5, 5, 5, 5, 5] : List ℕ) : Multiset ℕ) := by
      rw [coe_degreeList, degree_multiset_edgeSubdivision, degree_multiset_fuzzyBall,
        hedgeA, hA_mset]
      decide
    exact (Multiset.coe_eq_coe.mp hmset).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (by convert degreeList_pairwise_le (edgeSubdivision (fuzzyBall 5 A)))
      (by decide)
  have hdegListB : degreeList (edgeSubdivision (fuzzyBall 5 B)) =
      [1] ++ List.replicate 15 2 ++ [4, 5, 5, 5, 5, 5] := by
    have hmset : ((degreeList (edgeSubdivision (fuzzyBall 5 B)) : List ℕ) : Multiset ℕ) =
        (([1] ++ List.replicate 15 2 ++ [4, 5, 5, 5, 5, 5] : List ℕ) : Multiset ℕ) := by
      rw [coe_degreeList, degree_multiset_edgeSubdivision, degree_multiset_fuzzyBall,
        hedgeB, hB_mset]
      decide
    exact (Multiset.coe_eq_coe.mp hmset).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (by convert degreeList_pairwise_le (edgeSubdivision (fuzzyBall 5 B)))
      (by decide)
  obtain ⟨hniso, hlap, hsignS⟩ := subdivided_fuzzyBall_not_iso_and_isospectral hne
  obtain ⟨hcomb, hhomeo, hisom, hmetric⟩ :=
    subdivided_fuzzyBall_equilateralMetricGraph_not_iso_and_isospectral hne L hL
  exact ⟨A, B, hA_mset, hB_mset, hne, hdegListA, hdegListB, hniso, hlap, hsignS,
    hcomb, hhomeo, hisom, hmetric⟩

/-- **Example 4.7 (`S(\widehat{K}_{2,5}(A))` vs `S(\widehat{K}_{2,5}(B))`, Figure
`\label{fig:subdivision2.ex}`)**: for `A = {4, 1}` and `B = {2, 3}`, `S(\widehat{K}_{2,5}(A))`
and `S(\widehat{K}_{2,5}(B))` have sorted degree lists `(1, 2^(15), 3^(5), 4, 5, 5)` and
`(2^(16), 3^(6), 5, 5)`, and both discrete graphs and their equilateral metric realizations are
non-isomorphic and isospectral for `\Delta`, `\Delta^+`, and the Kirchhoff Laplacian. -/
theorem subdivided_fuzzyCompleteBipartite_two_five_example (L : ℝ) (hL : 0 < L) :
    ∃ (A B : SPartition 5 2),
      A.multiset = {4, 1} ∧ B.multiset = {2, 3} ∧ A ≠ B ∧
      degreeList (edgeSubdivision (fuzzyCompleteBipartite 2 5 A)) =
        [1] ++ List.replicate 15 2 ++ [3, 3, 3, 3, 3, 4, 5, 5] ∧
      degreeList (edgeSubdivision (fuzzyCompleteBipartite 2 5 B)) =
        List.replicate 16 2 ++ [3, 3, 3, 3, 3, 3, 5, 5] ∧
      IsEmpty (edgeSubdivision (fuzzyCompleteBipartite 2 5 A) ≃g
        edgeSubdivision (fuzzyCompleteBipartite 2 5 B)) ∧
      laplacianSpectrum (edgeSubdivision (fuzzyCompleteBipartite 2 5 A)) =
        laplacianSpectrum (edgeSubdivision (fuzzyCompleteBipartite 2 5 B)) ∧
      signlessSpectrum (edgeSubdivision (fuzzyCompleteBipartite 2 5 A)) =
        signlessSpectrum (edgeSubdivision (fuzzyCompleteBipartite 2 5 B)) ∧
      have _ : Fact ((edgeSubdivision (fuzzyCompleteBipartite 2 5 A)).toEquilateralMetricGraph L
          hL).IsPreconnected :=
        ⟨(connected_edgeSubdivision (connected_fuzzyCompleteBipartite (by decide) (by decide)
          A)).preconnected.toEquilateralMetricGraph_isPreconnected L hL⟩
      have _ : Fact ((edgeSubdivision (fuzzyCompleteBipartite 2 5 B)).toEquilateralMetricGraph L
          hL).IsPreconnected :=
        ⟨(connected_edgeSubdivision (connected_fuzzyCompleteBipartite (by decide) (by decide)
          B)).preconnected.toEquilateralMetricGraph_isPreconnected L hL⟩
      let SA := (edgeSubdivision (fuzzyCompleteBipartite 2 5 A)).toEquilateralMetricGraph L hL
      let SB := (edgeSubdivision (fuzzyCompleteBipartite 2 5 B)).toEquilateralMetricGraph L hL
      IsEmpty (MetricGraph.CombIso SA SB) ∧
        IsEmpty (SA.Point ≃ₜ SB.Point) ∧
        IsEmpty (SA.Point ≃ᵢ SB.Point) ∧
        SA.schrodingerEigval ∅ 0 0 = SB.schrodingerEigval ∅ 0 0 := by
  let A : SPartition 5 2 := ⟨⟨({4, 1} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  let B : SPartition 5 2 := ⟨⟨({2, 3} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  have hA_mset : A.multiset = {4, 1} := rfl
  have hB_mset : B.multiset = {2, 3} := rfl
  have hne : A ≠ B := fun h ↦ by
    have : ({4, 1} : Multiset ℕ) = {2, 3} := congrArg SPartition.multiset h
    revert this; decide
  have hedge_eq : ∀ C : SPartition 5 2, #(fuzzyCompleteBipartite 2 5 C).edgeFinset = 15 := by
    intro C
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (fuzzyCompleteBipartite 2 5 C)
    have hms : (∑ v, (fuzzyCompleteBipartite 2 5 C).degree v) =
        (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite 2 5 C).degree v).sum := by
      rw [Finset.sum_eq_multiset_sum]
    rw [hms, degree_multiset_fuzzyCompleteBipartite, Multiset.sum_add, Multiset.sum_add,
      Multiset.sum_replicate, Multiset.sum_replicate, C.sum_eq, smul_eq_mul, smul_eq_mul] at hsum
    omega
  have hdegListA : degreeList (edgeSubdivision (fuzzyCompleteBipartite 2 5 A)) =
      [1] ++ List.replicate 15 2 ++ [3, 3, 3, 3, 3, 4, 5, 5] := by
    have hmset : ((degreeList (edgeSubdivision (fuzzyCompleteBipartite 2 5 A)) : List ℕ) :
          Multiset ℕ) =
        (([1] ++ List.replicate 15 2 ++ [3, 3, 3, 3, 3, 4, 5, 5] : List ℕ) : Multiset ℕ) := by
      rw [coe_degreeList, degree_multiset_edgeSubdivision, degree_multiset_fuzzyCompleteBipartite,
        hedge_eq A, hA_mset]
      decide
    exact (Multiset.coe_eq_coe.mp hmset).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (by convert degreeList_pairwise_le (edgeSubdivision (fuzzyCompleteBipartite 2 5 A)))
      (by decide)
  have hdegListB : degreeList (edgeSubdivision (fuzzyCompleteBipartite 2 5 B)) =
      List.replicate 16 2 ++ [3, 3, 3, 3, 3, 3, 5, 5] := by
    have hmset : ((degreeList (edgeSubdivision (fuzzyCompleteBipartite 2 5 B)) : List ℕ) :
          Multiset ℕ) =
        ((List.replicate 16 2 ++ [3, 3, 3, 3, 3, 3, 5, 5] : List ℕ) : Multiset ℕ) := by
      rw [coe_degreeList, degree_multiset_edgeSubdivision, degree_multiset_fuzzyCompleteBipartite,
        hedge_eq B, hB_mset]
      decide
    exact (Multiset.coe_eq_coe.mp hmset).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (by convert degreeList_pairwise_le (edgeSubdivision (fuzzyCompleteBipartite 2 5 B)))
      (by decide)
  obtain ⟨hniso, hlap, hsignS⟩ :=
    subdivided_fuzzyCompleteBipartite_not_iso_and_isospectral (p := 2) (by decide) hne
  obtain ⟨hcomb, hhomeo, hisom, hmetric⟩ :=
    subdivided_fuzzyCompleteBipartite_equilateralMetricGraph_not_iso_and_isospectral
      (p := 2) (by decide) hne L hL
  exact ⟨A, B, hA_mset, hB_mset, hne, hdegListA, hdegListB, hniso, hlap, hsignS,
    hcomb, hhomeo, hisom, hmetric⟩

end EdgeSubdivision

end Papers.arxiv_2207_03924

end
