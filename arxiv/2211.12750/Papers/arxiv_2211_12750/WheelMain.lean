module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2211_12750.WheelSixIntervals

import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph

/-!
# Main Exchange Theorem for Graphic Matroids of Wheel Graphs

This module completes the wheel-graph section of Kristóf Bérczi, Bence Mátravölgyi, and Tamás
Schwarcz, *Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard
Lean axioms:

1. Identification of the paper's `graphicMatroid G` with the canonical `G.graphicMatroid` of
   `PaperLib.Optimization.Combinatorial.SpanningTree`
   (`graphicMatroid_eq_simpleGraph_graphicMatroid`).
2. **Theorem 7** (`weighted.tex`, ) on `wheelMatroid m` (`3 ≤ m`) combining
   same-orientation monotonicity, the `≤ 4` intervals bound, and the `≥ 6` intervals two-weight
   bound (`exists_isExchangeSeq_wheelMatroid`).
3. Isomorphism transport to arbitrary simple graphs satisfying `SimpleGraph.IsWheel G` on
   canonical `G.graphicMatroid`, proving
   `IsColoring G.graphicMatroid P ↔ IsBasisPair G.graphicMatroid P`, Theorem 7
   (`exists_isExchangeSeq_of_isWheel`), and the conjectures `WeightedHamidouneConjecture`,
   `HamidouneConjecture`, `WhiteConjecture`, and `GabowConjecture`.
4. Concrete sharpness and non-vacuity witnesses on `(SimpleGraph.wheelGraph 3).graphicMatroid`
   via `k4Coloring1` and `k4Coloring2`.

## Main declarations

- `Papers.arxiv_2211_12750.graphicMatroid_eq_simpleGraph_graphicMatroid`,
  `Papers.arxiv_2211_12750.wheelMatroid_eq_simpleGraph_graphicMatroid`: identification of
  `graphicMatroid G` with `SimpleGraph.graphicMatroid G`.
- `Papers.arxiv_2211_12750.exists_isExchangeSeq_wheelMatroid`,
  `Papers.arxiv_2211_12750.exists_isExchangeSeq_wheelMatroid_of_isBasisPair`: Theorem 7 on
  `wheelMatroid m` (`3 ≤ m`).
- `Papers.arxiv_2211_12750.isWheel_graphicMatroid_rank`,
  `Papers.arxiv_2211_12750.isColoring_graphicMatroid_iff_isBasisPair_of_isWheel`,
  `Papers.arxiv_2211_12750.exists_isExchangeSeq_of_isWheel`,
  `Papers.arxiv_2211_12750.exists_isExchangeSeq_of_isWheel_of_isBasisPair`: Theorem 7 for
  arbitrary `SimpleGraph.IsWheel G` on `G.graphicMatroid`.
- `Papers.arxiv_2211_12750.weightedHamidouneConjecture_graphicMatroid_of_isWheel`,
  `Papers.arxiv_2211_12750.hamidouneConjecture_graphicMatroid_of_isWheel`,
  `Papers.arxiv_2211_12750.whiteConjecture_graphicMatroid_of_isWheel`,
  `Papers.arxiv_2211_12750.gabowConjecture_graphicMatroid_of_isWheel`: verification of all four
  conjectures on graphic matroids of wheels.
- `Papers.arxiv_2211_12750.k4_wheelGraph_sharpness_witness`: non-vacuity and simultaneous
  sharpness of length, weight, and multiplicity bounds on
  `(SimpleGraph.wheelGraph 3).graphicMatroid`.

## Source correspondence

In `weighted.tex`:
- Section 4, Theorem 7 (, lines 520–527):
  `exists_isExchangeSeq_wheelMatroid`, `exists_isExchangeSeq_of_isWheel`.
- Section 1, Conjecture 1 (, lines 121–125, 144) specialized to wheels:
  `weightedHamidouneConjecture_graphicMatroid_of_isWheel`,
  `hamidouneConjecture_graphicMatroid_of_isWheel`,
  `whiteConjecture_graphicMatroid_of_isWheel`,
  `gabowConjecture_graphicMatroid_of_isWheel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped Graph Sym2 ENNReal

/-! ### 1. Equivalence of `graphicMatroid` with `SimpleGraph.graphicMatroid` -/

section GraphicMatroidBridge

private lemma restrict_ofSimpleGraph_eq {V : Type*} (G : SimpleGraph V) {I : Set (Sym2 V)}
    (hI : I ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict I = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet I) := by
  apply Graph.ext
  · simp
  · intro e x y
    simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink]
    constructor
    · rintro ⟨heI, rfl, hG⟩
      refine ⟨rfl, ?_⟩
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      exact ⟨heI, G.ne_of_adj (G.mem_edgeSet.mp hG)⟩
    · rintro ⟨rfl, hI'⟩
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at hI'
      exact ⟨hI'.1, rfl, hI hI'.1⟩

/-- The `Graph.cycleMatroid` realization `graphicMatroid G` coincides with the canonical
`G.graphicMatroid` of `SimpleGraph.graphicMatroid`. -/
theorem graphicMatroid_eq_simpleGraph_graphicMatroid {V : Type*} (G : SimpleGraph V) :
    graphicMatroid G = G.graphicMatroid := by
  rw [Matroid.ext_iff_indep]
  refine ⟨by rw [graphicMatroid_ground, SimpleGraph.graphicMatroid_ground], fun I hI ↦ ?_⟩
  rw [graphicMatroid_ground] at hI
  rw [graphicMatroid_indep_iff, SimpleGraph.graphicMatroid_indep_iff, and_iff_right hI,
    and_iff_right hI, restrict_ofSimpleGraph_eq G hI, Graph.isForest_ofSimpleGraph_iff]

/-- The canonical wheel matroid `wheelMatroid m` equals
`(SimpleGraph.wheelGraph m).graphicMatroid`. -/
theorem wheelMatroid_eq_simpleGraph_graphicMatroid (m : ℕ) :
    wheelMatroid m = (SimpleGraph.wheelGraph m).graphicMatroid :=
  graphicMatroid_eq_simpleGraph_graphicMatroid (SimpleGraph.wheelGraph m)

end GraphicMatroidBridge

/-! ### 2. Theorem 7 on the canonical wheel matroid `wheelMatroid m` -/

section WheelMatroidMain

/-- **Theorem 7** (`weighted.tex`, Theorem `\ref{thm:main1}`) on `wheelMatroid m` (`3 ≤ m`): for
any two colorings `P₁, P₂` of `wheelMatroid m` and any weight function `w` nonnegative on
`(wheelMatroid m).E`, there exists a valid symmetric exchange sequence transforming `P₁` into `P₂`
of length at most `m`, total weight at most `setWeight w (wheelMatroid m).E`, and using every edge
at most twice. -/
theorem exists_isExchangeSeq_wheelMatroid {m : ℕ} (hm : 3 ≤ m)
    {P₁ P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (h₁ : IsColoring (wheelMatroid m) P₁) (h₂ : IsColoring (wheelMatroid m) P₂)
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m) P₁ seq P₂ ∧
      seq.length ≤ m ∧
      seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  by_cases ho : wheelOrientationOf hm h₁ = wheelOrientationOf hm h₂
  · obtain ⟨seq, hmono⟩ :=
      exists_isStrictlyMonotoneSeq_of_haveSameWheelOrientation hm ⟨h₁, h₂, ho⟩
    have hlen : seq.length ≤ m := by
      simpa only [wheelMatroid_rank] using hmono.length_le_rank
    have hw_le : seqWeight w seq ≤ setWeight w (wheelMatroid m).E := by
      have hw' : ∀ e ∈ P₁.1 ∪ P₁.2, 0 ≤ w e := fun e he ↦ hw e (h₁.union_eq_ground ▸ he)
      simpa only [h₁.union_eq_ground] using hmono.seqWeight_le_setWeight_union hw'
    exact ⟨seq, hmono.isExchangeSeq, hlen, hw_le, hmono.elemUseCount_le_two⟩
  · by_cases hle4 : wheelIntervalCount hm (wheelRedSpokes m P₁) ≤ 4
    · exact exists_isExchangeSeq_wheelMatroid_of_intervalCount_le_four hm h₁ h₂ ho hle4 hw
    · obtain ⟨q, hq⟩ := even_wheelIntervalCount hm (wheelRedSpokes m P₁)
      have h6 : 6 ≤ wheelIntervalCount hm (wheelRedSpokes m P₁) := by omega
      obtain ⟨seq, hseq, hw₁, hw₂, huse⟩ :=
        exists_isExchangeSeq_wheelMatroid_two_weights_of_six_le hm h₁ h₂ ho h6
          hw (fun _ _ ↦ zero_le_one)
      have hlen : seq.length ≤ m := by
        rw [seqWeight_const_one, setWeight_const_one (wheelMatroid m).ground_finite,
          wheelMatroid_ground_ncard hm] at hw₂
        norm_cast at hw₂
        omega
      exact ⟨seq, hseq, hlen, hw₁, huse⟩

/-- Basis-pair form of Theorem 7 on `wheelMatroid m` (`3 ≤ m`). -/
theorem exists_isExchangeSeq_wheelMatroid_of_isBasisPair {m : ℕ} (hm : 3 ≤ m)
    {P₁ P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (h₁ : IsBasisPair (wheelMatroid m) P₁) (h₂ : IsBasisPair (wheelMatroid m) P₂)
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m) P₁ seq P₂ ∧
      seq.length ≤ m ∧
      seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 :=
  exists_isExchangeSeq_wheelMatroid hm
    ((isColoring_wheelMatroid_iff_isBasisPair hm).mpr h₁)
    ((isColoring_wheelMatroid_iff_isBasisPair hm).mpr h₂) hw

end WheelMatroidMain

/-! ### 3. Transport to arbitrary wheel simple graphs and conjectures -/

section ArbitraryWheelTransport

private lemma isColoring_map_iso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (iso : M.Iso N) {P : Set α × Set α} (hP : IsColoring M P) :
    IsColoring N (iso.image P.1, iso.image P.2) :=
  ⟨hP.isBasisPair.map_iso iso, by
    rw [← iso.image_union, hP.union_eq_ground, iso.image_ground]⟩

/-- For any wheel graph `G`, `G.graphicMatroid.rank` equals `Nat.card V - 1`. -/
theorem isWheel_graphicMatroid_rank {V : Type*} {G : SimpleGraph V} (hG : G.IsWheel) :
    G.graphicMatroid.rank = Nat.card V - 1 := by
  have : Finite V := hG.finite
  rw [← graphicMatroid_eq_simpleGraph_graphicMatroid G]
  exact graphicMatroid_rank_of_connected hG.connected

/-- On any wheel graph `G`, colorings of `G.graphicMatroid` coincide with disjoint basis pairs. -/
theorem isColoring_graphicMatroid_iff_isBasisPair_of_isWheel {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWheel) {P : Set (Sym2 V) × Set (Sym2 V)} :
    IsColoring G.graphicMatroid P ↔ IsBasisPair G.graphicMatroid P := by
  refine ⟨IsColoring.isBasisPair, fun hP ↦ ⟨hP, ?_⟩⟩
  obtain ⟨m, hm, ⟨e⟩⟩ := SimpleGraph.isWheel_iff.mp hG
  rw [← graphicMatroid_eq_simpleGraph_graphicMatroid G] at hP ⊢
  let iso : (graphicMatroid G).Iso (wheelMatroid m) := graphicMatroidIso e
  have hcol : IsColoring (wheelMatroid m) (iso.image P.1, iso.image P.2) :=
    (isColoring_wheelMatroid_iff_isBasisPair hm).mpr (hP.map_iso iso)
  have himg : iso.image (P.1 ∪ P.2) = iso.image (graphicMatroid G).E := by
    rw [iso.image_union, hcol.union_eq_ground, iso.image_ground]
  have hsym := congrArg iso.symm.image himg
  rwa [iso.symm_image_image hP.union_subset_ground, iso.symm_image_image Subset.rfl] at hsym

/-- **Theorem 7** (`weighted.tex`, Theorem `\ref{thm:main1}`) for arbitrary wheel simple graphs
`G` satisfying `SimpleGraph.IsWheel G`: any two colorings `P₁, P₂` of `G.graphicMatroid` are
connected by a valid symmetric exchange sequence of length at most `G.graphicMatroid.rank`
(`= Nat.card V - 1`), weight at most `setWeight w G.edgeSet`, using every edge at most twice. -/
theorem exists_isExchangeSeq_of_isWheel {V : Type*} {G : SimpleGraph V} (hG : G.IsWheel)
    {P₁ P₂ : Set (Sym2 V) × Set (Sym2 V)}
    (h₁ : IsColoring G.graphicMatroid P₁) (h₂ : IsColoring G.graphicMatroid P₂)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq G.graphicMatroid P₁ seq P₂ ∧
      seq.length ≤ G.graphicMatroid.rank ∧
      seq.length ≤ Nat.card V - 1 ∧
      seqWeight w seq ≤ setWeight w G.edgeSet ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  have : Finite V := hG.finite
  obtain ⟨m, hm, ⟨e⟩⟩ := SimpleGraph.isWheel_iff.mp hG
  rw [← graphicMatroid_eq_simpleGraph_graphicMatroid G] at h₁ h₂ ⊢
  let iso : (graphicMatroid G).Iso (wheelMatroid m) := graphicMatroidIso e
  have hwG : ∀ x ∈ (graphicMatroid G).E, 0 ≤ w x := by simpa [graphicMatroid_ground] using hw
  obtain ⟨seq₀, hseq₀, hlen₀, hw₀, huse₀⟩ := exists_isExchangeSeq_wheelMatroid hm
    (isColoring_map_iso iso h₁) (isColoring_map_iso iso h₂)
    (isoPullbackWeight_nonneg iso.symm hwG)
  have hseq := hseq₀.map_iso iso.symm
  have himg1 : (iso.symm.image (iso.image P₁.1), iso.symm.image (iso.image P₁.2)) = P₁ :=
    Prod.ext (iso.symm_image_image h₁.isBasisPair.subset_ground_fst)
      (iso.symm_image_image h₁.isBasisPair.subset_ground_snd)
  have himg2 : (iso.symm.image (iso.image P₂.1), iso.symm.image (iso.image P₂.2)) = P₂ :=
    Prod.ext (iso.symm_image_image h₂.isBasisPair.subset_ground_fst)
      (iso.symm_image_image h₂.isBasisPair.subset_ground_snd)
  rw [himg1, himg2] at hseq
  have hrank : (graphicMatroid G).rank = m := by
    rw [iso.rank_eq, wheelMatroid_rank]
  have hrank_card : (graphicMatroid G).rank = Nat.card V - 1 :=
    graphicMatroid_rank_of_connected hG.connected
  have hlen : (isoMapSeq iso.symm seq₀).length ≤ (graphicMatroid G).rank := by
    rw [hseq₀.length_isoMapSeq iso.symm, hrank]; exact hlen₀
  have hw_le : seqWeight w (isoMapSeq iso.symm seq₀) ≤ setWeight w G.edgeSet := by
    rw [hseq₀.seqWeight_isoMapSeq iso.symm w]
    have hE := setWeight_iso_image iso.symm w (X := (wheelMatroid m).E) Subset.rfl
    rw [iso.symm.image_ground, graphicMatroid_ground] at hE
    exact hE ▸ hw₀
  exact ⟨isoMapSeq iso.symm seq₀, hseq, hlen, hrank_card ▸ hlen, hw_le,
    hseq₀.elemUseCount_isoMapSeq_le iso.symm huse₀⟩

/-- Basis-pair form of Theorem 7 for arbitrary wheel simple graphs `G` on `G.graphicMatroid`. -/
theorem exists_isExchangeSeq_of_isWheel_of_isBasisPair {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWheel) {P₁ P₂ : Set (Sym2 V) × Set (Sym2 V)}
    (h₁ : IsBasisPair G.graphicMatroid P₁) (h₂ : IsBasisPair G.graphicMatroid P₂)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq G.graphicMatroid P₁ seq P₂ ∧
      seq.length ≤ G.graphicMatroid.rank ∧
      seq.length ≤ Nat.card V - 1 ∧
      seqWeight w seq ≤ setWeight w G.edgeSet ∧
      ∀ e, elemUseCount seq e ≤ 2 :=
  exists_isExchangeSeq_of_isWheel hG
    ((isColoring_graphicMatroid_iff_isBasisPair_of_isWheel hG).mpr h₁)
    ((isColoring_graphicMatroid_iff_isBasisPair_of_isWheel hG).mpr h₂) hw

/-- The Weighted Hamidoune Conjecture holds for the graphic matroid of every wheel graph. -/
theorem weightedHamidouneConjecture_graphicMatroid_of_isWheel {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWheel) : WeightedHamidouneConjecture G.graphicMatroid := by
  intro P₁ P₂ w h₁ h₂ _ hw
  have hcol₁ := (isColoring_graphicMatroid_iff_isBasisPair_of_isWheel hG).mpr h₁
  have hcol₂ := (isColoring_graphicMatroid_iff_isBasisPair_of_isWheel hG).mpr h₂
  have hwE : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ hw e (G.graphicMatroid_ground ▸ he)
  obtain ⟨seq, hseq, _, _, hw_le, _⟩ := exists_isExchangeSeq_of_isWheel hG hcol₁ hcol₂ hwE
  rw [hcol₁.union_eq_ground, G.graphicMatroid_ground]
  exact (weightedExchangeDist_le_of_isExchangeSeq w hseq).trans (ENNReal.ofReal_le_ofReal hw_le)

/-- Hamidoune's Conjecture holds for the graphic matroid of every wheel graph. -/
theorem hamidouneConjecture_graphicMatroid_of_isWheel {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWheel) : HamidouneConjecture G.graphicMatroid := by
  have : Finite V := hG.finite
  have : G.graphicMatroid.RankFinite := by
    rw [← graphicMatroid_eq_simpleGraph_graphicMatroid G]; infer_instance
  exact (weightedHamidouneConjecture_graphicMatroid_of_isWheel hG).hamidouneConjecture

/-- White's Conjecture holds for the graphic matroid of every wheel graph. -/
theorem whiteConjecture_graphicMatroid_of_isWheel {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWheel) : WhiteConjecture G.graphicMatroid :=
  (hamidouneConjecture_graphicMatroid_of_isWheel hG).whiteConjecture

/-- Gabow's Conjecture holds for the graphic matroid of every wheel graph. -/
theorem gabowConjecture_graphicMatroid_of_isWheel {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWheel) : GabowConjecture G.graphicMatroid := by
  have : Finite V := hG.finite
  have : G.graphicMatroid.RankFinite := by
    rw [← graphicMatroid_eq_simpleGraph_graphicMatroid G]; infer_instance
  exact (hamidouneConjecture_graphicMatroid_of_isWheel hG).gabowConjecture

/-- The Weighted Hamidoune Conjecture holds for `wheelMatroid m` (`3 ≤ m`). -/
theorem weightedHamidouneConjecture_wheelMatroid {m : ℕ} (hm : 3 ≤ m) :
    WeightedHamidouneConjecture (wheelMatroid m) := by
  rw [wheelMatroid_eq_simpleGraph_graphicMatroid]
  exact weightedHamidouneConjecture_graphicMatroid_of_isWheel (SimpleGraph.isWheel_wheelGraph hm)

/-- Hamidoune's Conjecture holds for `wheelMatroid m` (`3 ≤ m`). -/
theorem hamidouneConjecture_wheelMatroid {m : ℕ} (hm : 3 ≤ m) :
    HamidouneConjecture (wheelMatroid m) := by
  rw [wheelMatroid_eq_simpleGraph_graphicMatroid]
  exact hamidouneConjecture_graphicMatroid_of_isWheel (SimpleGraph.isWheel_wheelGraph hm)

/-- White's Conjecture holds for `wheelMatroid m` (`3 ≤ m`). -/
theorem whiteConjecture_wheelMatroid {m : ℕ} (hm : 3 ≤ m) :
    WhiteConjecture (wheelMatroid m) := by
  rw [wheelMatroid_eq_simpleGraph_graphicMatroid]
  exact whiteConjecture_graphicMatroid_of_isWheel (SimpleGraph.isWheel_wheelGraph hm)

/-- Gabow's Conjecture holds for `wheelMatroid m` (`3 ≤ m`). -/
theorem gabowConjecture_wheelMatroid {m : ℕ} (hm : 3 ≤ m) :
    GabowConjecture (wheelMatroid m) := by
  rw [wheelMatroid_eq_simpleGraph_graphicMatroid]
  exact gabowConjecture_graphicMatroid_of_isWheel (SimpleGraph.isWheel_wheelGraph hm)

end ArbitraryWheelTransport

/-! ### 4. Concrete non-vacuity and sharpness witness on `SimpleGraph.wheelGraph 3` -/

section K4SharpnessWitness

private lemma finsum_wheelMatroid3_eq (f : Sym2 (Option (Fin 3)) → ℕ) :
    (∑ᶠ x ∈ (wheelMatroid 3).E, f x) =
      (f (wheelSpoke 3 0) + f (wheelSpoke 3 1) + f (wheelSpoke 3 2)) +
        (f (wheelRimEdge (by decide : 3 ≤ 3) 0) +
          f (wheelRimEdge (by decide : 3 ≤ 3) 1) +
          f (wheelRimEdge (by decide : 3 ≤ 3) 2)) := by
  have hm : 3 ≤ 3 := by decide
  rw [wheelMatroid_ground, edgeSet_wheelGraph hm,
    finsum_mem_union (disjoint_range_wheelSpoke_wheelRimEdge hm)
      (Set.toFinite _) (Set.toFinite _)]
  rw [← Set.image_univ (f := wheelSpoke 3), ← Set.image_univ (f := wheelRimEdge hm),
    finsum_mem_image (wheelSpoke_injective 3).injOn,
    finsum_mem_image (wheelRimEdge_injective hm).injOn]
  have h1 : (∑ᶠ i ∈ (Set.univ : Set (Fin 3)), f (wheelSpoke 3 i)) =
      ∑ i : Fin 3, f (wheelSpoke 3 i) := by
    rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  have h2 : (∑ᶠ i ∈ (Set.univ : Set (Fin 3)), f (wheelRimEdge hm i)) =
      ∑ i : Fin 3, f (wheelRimEdge hm i) := by
    rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  rw [h1, h2, Fin.sum_univ_three, Fin.sum_univ_three]

private lemma k4_seq_length_ge_three
    {seq : List (Sym2 (Option (Fin 3)) × Sym2 (Option (Fin 3)))}
    (hseq : IsExchangeSeq (wheelMatroid 3) k4Coloring1 seq k4Coloring2) :
    3 ≤ seq.length := by
  have hm : 3 ≤ 3 := by decide
  have hsum := two_mul_length_eq_finsum_elemUseCount hseq
  rw [isColoring_k4Coloring1.union_eq_ground, finsum_wheelMatroid3_eq] at hsum
  have hs0 : wheelSpoke 3 0 ∈ k4Coloring1.1 ∩ k4Coloring2.2 := by
    refine ⟨?_, ?_⟩
    · change wheelSpoke 3 0 ∈ wheelTree hm .pos {(0 : Fin 3)}
      rw [wheelSpoke_mem_wheelTree_iff]; rfl
    · change wheelSpoke 3 0 ∈ wheelTree hm .neg (Set.univ \ {(1 : Fin 3)})
      rw [wheelSpoke_mem_wheelTree_iff]; simp
  have hs1 : wheelSpoke 3 1 ∈ k4Coloring1.2 ∩ k4Coloring2.1 := by
    refine ⟨?_, ?_⟩
    · change wheelSpoke 3 1 ∈ wheelTree hm .pos (Set.univ \ {(0 : Fin 3)})
      rw [wheelSpoke_mem_wheelTree_iff]; simp
    · change wheelSpoke 3 1 ∈ wheelTree hm .neg {(1 : Fin 3)}
      rw [wheelSpoke_mem_wheelTree_iff]; rfl
  have hwn1 : wheelNext hm 1 = 2 := Fin.ext (by simp)
  have hwn2 : wheelNext hm 2 = 0 := Fin.ext (by simp)
  have hr1 : wheelRimEdge hm 1 ∈ k4Coloring1.1 ∩ k4Coloring2.2 := by
    refine ⟨?_, ?_⟩
    · change wheelRimEdge hm 1 ∈ wheelTree hm .pos {(0 : Fin 3)}
      rw [wheelRimEdge_mem_wheelTree_pos_iff, hwn1]; decide
    · change wheelRimEdge hm 1 ∈ wheelTree hm .neg (Set.univ \ {(1 : Fin 3)})
      rw [wheelRimEdge_mem_wheelTree_neg_iff]; simp
  have hr2 : wheelRimEdge hm 2 ∈ k4Coloring1.2 ∩ k4Coloring2.1 := by
    refine ⟨?_, ?_⟩
    · change wheelRimEdge hm 2 ∈ wheelTree hm .pos (Set.univ \ {(0 : Fin 3)})
      rw [wheelRimEdge_mem_wheelTree_pos_iff, hwn2]; simp
    · change wheelRimEdge hm 2 ∈ wheelTree hm .neg {(1 : Fin 3)}
      rw [wheelRimEdge_mem_wheelTree_neg_iff]; decide
  have hc0 := hseq.one_le_elemUseCount (Or.inl hs0)
  have hc1 := hseq.one_le_elemUseCount (Or.inr hs1)
  have hcr1 := hseq.one_le_elemUseCount (Or.inl hr1)
  have hcr2 := hseq.one_le_elemUseCount (Or.inr hr2)
  rcases k4_elemUseCount_ge_two hseq with hred | hblue
  · change 2 ≤ elemUseCount seq (wheelRimEdge hm 0) at hred
    omega
  · change 2 ≤ elemUseCount seq (wheelSpoke 3 2) at hblue
    omega

/-- Concrete non-vacuity and sharpness witness on `(SimpleGraph.wheelGraph 3).graphicMatroid`:
`(SimpleGraph.wheelGraph 3).IsWheel` holds, `k4Coloring1` and `k4Coloring2` are colorings of
`(SimpleGraph.wheelGraph 3).graphicMatroid`, and Theorem 7 under unit weight `fun _ ↦ 1` yields
an exchange sequence `seq` achieving equality in all three bounds simultaneously
(`seq.length = 3`,
`seqWeight (fun _ ↦ 1) seq = setWeight (fun _ ↦ 1) (SimpleGraph.wheelGraph 3).edgeSet = 6`, and
some edge `e ∈ (SimpleGraph.wheelGraph 3).edgeSet` has `elemUseCount seq e = 2`). -/
theorem k4_wheelGraph_sharpness_witness :
    (SimpleGraph.wheelGraph 3).IsWheel ∧
      IsColoring (SimpleGraph.wheelGraph 3).graphicMatroid k4Coloring1 ∧
      IsColoring (SimpleGraph.wheelGraph 3).graphicMatroid k4Coloring2 ∧
      ∃ seq, IsExchangeSeq (SimpleGraph.wheelGraph 3).graphicMatroid k4Coloring1 seq k4Coloring2 ∧
        seq.length = (SimpleGraph.wheelGraph 3).graphicMatroid.rank ∧
        seq.length = 3 ∧
        seqWeight (fun _ ↦ (1 : ℝ)) seq =
          setWeight (fun _ ↦ (1 : ℝ)) (SimpleGraph.wheelGraph 3).edgeSet ∧
        setWeight (fun _ ↦ (1 : ℝ)) (SimpleGraph.wheelGraph 3).edgeSet = 6 ∧
        (∃ e ∈ (SimpleGraph.wheelGraph 3).edgeSet, elemUseCount seq e = 2) ∧
        ∀ e, elemUseCount seq e ≤ 2 := by
  have hW : (SimpleGraph.wheelGraph 3).IsWheel := SimpleGraph.isWheel_wheelGraph (by decide)
  have hc1 : IsColoring (SimpleGraph.wheelGraph 3).graphicMatroid k4Coloring1 := by
    rw [← wheelMatroid_eq_simpleGraph_graphicMatroid]; exact isColoring_k4Coloring1
  have hc2 : IsColoring (SimpleGraph.wheelGraph 3).graphicMatroid k4Coloring2 := by
    rw [← wheelMatroid_eq_simpleGraph_graphicMatroid]; exact isColoring_k4Coloring2
  obtain ⟨seq, hseq, hlen_rk, hlen_card, hw_le, huse⟩ :=
    exists_isExchangeSeq_of_isWheel hW hc1 hc2 (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
  have hseqW : IsExchangeSeq (wheelMatroid 3) k4Coloring1 seq k4Coloring2 := by
    rwa [wheelMatroid_eq_simpleGraph_graphicMatroid]
  have hge3 : 3 ≤ seq.length := k4_seq_length_ge_three hseqW
  have hcard : Nat.card (Option (Fin 3)) - 1 = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  have hlen3 : seq.length = 3 := by omega
  have hrk3 : (SimpleGraph.wheelGraph 3).graphicMatroid.rank = 3 := by
    rw [← wheelMatroid_eq_simpleGraph_graphicMatroid, wheelMatroid_rank]
  have hsetW : setWeight (fun _ ↦ (1 : ℝ)) (SimpleGraph.wheelGraph 3).edgeSet = 6 := by
    rw [setWeight_const_one (Set.toFinite _), ← wheelMatroid_ground 3,
      wheelMatroid_ground_ncard (by decide)]
    norm_num
  have hseqW_eq : seqWeight (fun _ ↦ (1 : ℝ)) seq =
      setWeight (fun _ ↦ (1 : ℝ)) (SimpleGraph.wheelGraph 3).edgeSet := by
    rw [seqWeight_const_one, hlen3, hsetW]
    norm_num
  have hex2 : ∃ e ∈ (SimpleGraph.wheelGraph 3).edgeSet, elemUseCount seq e = 2 := by
    rcases k4_elemUseCount_ge_two hseqW with hred | hblue
    · exact ⟨k4SharedRedEdge,
        wheelRimEdge_mem_edgeSet (by decide) 0, le_antisymm (huse _) hred⟩
    · exact ⟨k4SharedBlueEdge, wheelSpoke_mem_edgeSet 3 2, le_antisymm (huse _) hblue⟩
  exact ⟨hW, hc1, hc2, seq, hseq, hlen3.trans hrk3.symm, hlen3, hseqW_eq, hsetW, hex2, huse⟩

end K4SharpnessWitness

end Papers.arxiv_2211_12750
