module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Reem Mahmoud,
   "5‐Coloring reconfiguration of planar graphs with no short odd cycles", arXiv:2208.02228,
   https://arxiv.org/abs/2208.02228, DOI: https://doi.org/10.1002/jgt.23064. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2208_02228.Defs

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarSparsity
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.BlockDecomp
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarEmbed
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarExistence
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarOmit
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.RotationMap
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.ThomassenMinor
import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.PlanarLensGluing
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarity

/-!
# Planarity Equivalences and Connected-Component Plane Graph Restriction

Establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the bridge
between topological/Wagner planarity and combinatorial genus-`0` rotation systems (`IsPlanarMap`),
together with connected-component plane-graph restriction and edge-contraction lifting lemmas used
in the disconnected reduction of Corollary 2 of Cranston and Mahmoud,
*5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles* (`arXiv:2208.02228`):

- **Planarity equivalences**: `isWagnerPlanar_iff_exists_isPlanarMap` and
  `isTopologicallyPlanar_iff_exists_isPlanarMap`.
- **Connected-component restriction**: `connected_induce_supp`, `noShortOddCycles_induce`,
  `minDeg_le_minDeg_induce_connectedComponent`, `exists_isPlanarMap_induce_connectedComponent`,
  `faceLen_induce_connectedComponent`, `faceWalk_induce_connectedComponent`,
  `isGoodNeighbor_of_induce_connectedComponent`, and
  `noFiveCycle_contractEdge_of_induce_connectedComponent`.

## Source correspondence

Corresponds to `main7.tex` lines 161–173 (planar vs. plane graph
bridge) and lines 520–522 (connected-component reduction in the proof of Corollary 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph

section PlanarityEquivalence

universe u

variable {V : Type u}

private lemma isWagnerPlanar_of_isKuratowskiPlanar {W : Type u} (H : SimpleGraph W)
    (hH : H.IsKuratowskiPlanar) : H.IsWagnerPlanar := by
  rcases (isKuratowskiPlanar_iff H).mp hH with ⟨h5, h33⟩
  exact SimpleGraph.isWagnerPlanar_of_not_isTopologicalMinor h5 h33

private lemma isVertexConnected_three_of_maximal_isKuratowskiPlanar [Finite V] {M : SimpleGraph V}
    (h5 : 5 ≤ Nat.card V) (hMK : M.IsKuratowskiPlanar)
    (hmax : ∀ u v : V, u ≠ v → ¬ M.Adj u v →
      ¬ (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar) :
    M.IsVertexConnected 3 := by
  have h2 : M.IsVertexConnected 2 :=
    isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK (by omega) hmax
  by_contra hnot3
  rw [isVertexConnected_iff] at hnot3
  push Not at hnot3
  have hcard_enat : (3 : ENat) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast (show 4 ≤ Nat.card V by omega)
  obtain ⟨s, hs_lt, hdisc⟩ := hnot3 hcard_enat
  have hs_ge2 : (2 : ENat) ≤ s.encard := by
    by_contra hlt2
    push Not at hlt2
    exact hdisc ((isVertexConnected_iff.mp h2).2 hlt2)
  have hs_eq2 : s.encard = 2 := by
    have hfin : s.Finite := Set.toFinite s
    rw [← hfin.cast_ncard_eq] at hs_lt hs_ge2 ⊢
    have h1 : s.ncard < 3 := by exact_mod_cast hs_lt
    have h2' : 2 ≤ s.ncard := by exact_mod_cast hs_ge2
    exact_mod_cast (show s.ncard = 2 by omega)
  obtain ⟨x, y, hxy_ne, rfl⟩ := Set.encard_eq_two.mp hs_eq2
  obtain ⟨hxy_adj, A, B, hAne, hBne, hdisj, hxA, hyA, hxB, hyB, hcov, hnoedge⟩ :=
    adj_of_two_separator_of_maximal_isKuratowskiPlanar hMK (by omega) hmax hxy_ne hdisc
  have hcover_set : A ∪ B ∪ ({x, y} : Set V) = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases hcov v with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h1 := SimpleGraph.exists_straightLine_planarDrawing_of_isKuratowskiPlanar
    (fun H hH ↦ isWagnerPlanar_of_isKuratowskiPlanar H hH)
    (hMK.of_isTopologicalMinor (Copy.induce M (A ∪ {x, y})).isTopologicalMinor)
  have h2' := SimpleGraph.exists_straightLine_planarDrawing_of_isKuratowskiPlanar
    (fun H hH ↦ isWagnerPlanar_of_isKuratowskiPlanar H hH)
    (hMK.of_isTopologicalMinor (Copy.induce M (B ∪ {x, y})).isTopologicalMinor)
  obtain ⟨a, haA, b, hbB, htop⟩ := exists_isTopologicallyPlanar_sup_edge_of_two_separator
    hxy_adj hAne hBne hdisj hxA hyA hxB hyB hcover_set
    (fun a ha b hb hadj ↦ hnoedge hadj ha hb) h1 h2'
  have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj haA (h ▸ hbB)
  exact hmax a b hab_ne (fun hadj ↦ hnoedge hadj haA hbB) htop.isKuratowskiPlanar

/-- A finite simple graph is Wagner-planar if and only if it admits a combinatorial genus-`0`
rotation system (`IsPlanarMap`). -/
theorem isWagnerPlanar_iff_exists_isPlanarMap [Finite V] (G : SimpleGraph V) :
    G.IsWagnerPlanar ↔ ∃ R : G.RotationScheme, IsPlanarMap R := by
  refine ⟨fun hG ↦ ?_, fun ⟨R, hR⟩ ↦ hR.isWagnerPlanar⟩
  by_cases h4 : Nat.card V ≤ 4
  · let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let f : Copy G (completeGraph (Fin 4)) :=
      { toHom :=
          { toFun := fun v ↦ Fin.castLE h4 (e v)
            map_rel' := fun h ↦ (Fin.castLE_injective h4).ne (e.injective.ne h.ne) }
        injective' := (Fin.castLE_injective h4).comp e.injective }
    exact isPlanarMap_k4RotationScheme.exists_of_isMinor f.isMinor
  · have h5 : 5 ≤ Nat.card V := by omega
    obtain ⟨M, hGM, hMK, hmax⟩ := exists_maximal_isKuratowskiPlanar hG.isKuratowskiPlanar
    have h3 : M.IsVertexConnected 3 :=
      isVertexConnected_three_of_maximal_isKuratowskiPlanar h5 hMK hmax
    obtain ⟨RM, hRM⟩ := exists_isPlanarMap_of_threeConnected_isWagnerPlanar h3
      (isWagnerPlanar_of_isKuratowskiPlanar M hMK)
    exact hRM.exists_of_le hGM

/-- A finite simple graph is topologically planar if and only if it admits a combinatorial
genus-`0` rotation system (`IsPlanarMap`). -/
theorem isTopologicallyPlanar_iff_exists_isPlanarMap [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔ ∃ R : G.RotationScheme, IsPlanarMap R := by
  refine ⟨fun htop ↦ (isWagnerPlanar_iff_exists_isPlanarMap G).mp
    (isWagnerPlanar_of_isKuratowskiPlanar G htop.isKuratowskiPlanar), fun ⟨R, hR⟩ ↦ ?_⟩
  obtain ⟨ν, hD⟩ := SimpleGraph.exists_straightLine_planarDrawing_of_isKuratowskiPlanar
    (fun H hH ↦ isWagnerPlanar_of_isKuratowskiPlanar H hH)
    hR.isWagnerPlanar.isKuratowskiPlanar
  exact hD.isTopologicallyPlanar

end PlanarityEquivalence

section ConnectedComponentRestriction

variable {V : Type*}

private lemma mem_supp_of_adj {G : SimpleGraph V} (c : G.ConnectedComponent) {u w : V}
    (hu : u ∈ c.supp) (hadj : G.Adj u w) : w ∈ c.supp := by
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hu

/-- Every connected component of `G` has a nonempty vertex support. -/
theorem nonempty_connectedComponent_supp {G : SimpleGraph V} (c : G.ConnectedComponent) :
    Nonempty ↥c.supp :=
  c.nonempty_supp.to_subtype

/-- Inducing `G` on the vertex support of a connected component yields a connected graph. -/
theorem connected_induce_supp {G : SimpleGraph V} (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected :=
  connected_induce_connectedComponent c

/-- Every vertex in a connected component `c` has the same degree in `G.induce c.supp` as in `G`. -/
theorem ncard_neighborSet_induce_connectedComponent {G : SimpleGraph V}
    (c : G.ConnectedComponent) (v : ↥c.supp) :
    ((G.induce c.supp).neighborSet v).ncard = (G.neighborSet v.1).ncard := by
  have himg : Subtype.val '' ((G.induce c.supp).neighborSet v) = G.neighborSet v.1 := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, induce_adj]
    exact ⟨fun ⟨u, hadj, hval⟩ ↦ hval ▸ hadj,
      fun hadj ↦ ⟨⟨w, mem_supp_of_adj c v.2 hadj⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Induced subgraphs inherit `NoThreeCycle`. -/
theorem noThreeCycle_induce {G : SimpleGraph V} (h3 : NoThreeCycle G) (S : Set V) :
    NoThreeCycle (G.induce S) := by
  rw [noThreeCycle_iff] at h3 ⊢
  exact h3.comap ⟨Copy.induce G S⟩

/-- Induced subgraphs inherit `NoFiveCycle`. -/
theorem noFiveCycle_induce {G : SimpleGraph V} (h5 : NoFiveCycle G) (S : Set V) :
    NoFiveCycle (G.induce S) := by
  rw [noFiveCycle_iff_not_exists_vertices] at h5 ⊢
  rintro ⟨v₀, v₁, v₂, v₃, v₄, hnd, h01, h12, h23, h34, h40⟩
  have hnd' : [v₀.1, v₁.1, v₂.1, v₃.1, v₄.1].Nodup := by
    simpa using hnd.map Subtype.val_injective
  exact h5 ⟨v₀.1, v₁.1, v₂.1, v₃.1, v₄.1, hnd', h01, h12, h23, h34, h40⟩

/-- Induced subgraphs inherit `NoShortOddCycles`. -/
theorem noShortOddCycles_induce {G : SimpleGraph V} (hodd : NoShortOddCycles G) (S : Set V) :
    NoShortOddCycles (G.induce S) := by
  rw [noShortOddCycles_iff] at hodd ⊢
  exact ⟨noThreeCycle_induce hodd.1 S, noFiveCycle_induce hodd.2 S⟩

/-- Restricting a finite graph `G` to a connected component does not decrease `minDeg`. -/
theorem minDeg_le_minDeg_induce_connectedComponent [Finite V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) :
    minDeg G ≤ minDeg (G.induce c.supp) := by
  have _ : Nonempty ↥c.supp := nonempty_connectedComponent_supp c
  rw [le_minDeg_iff (G.induce c.supp) (minDeg G)]
  intro v
  rw [ncard_neighborSet_induce_connectedComponent c v]
  exact minDeg_le_ncard_neighborSet G v.1

/-- Restricting a finite genus-`0` rotation system `(G, R)` to a connected component `c` yields a
genus-`0` rotation system `RK` on `G.induce c.supp` preserving the cyclic neighbor order `rot`. -/
theorem exists_isPlanarMap_induce_connectedComponent [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (c : G.ConnectedComponent) :
    ∃ RK : (G.induce c.supp).RotationScheme, IsPlanarMap RK ∧
      ∀ d : (G.induce c.supp).Dart,
        (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd := by
  let K : Set V := c.supp
  obtain ⟨R₁, hP₁, hrot₁⟩ := exists_isPlanarMap_deleteEdges_outside hP K
  let E_out : Set (Sym2 V) := {e : Sym2 V | ∃ u ∈ e, u ∉ K}
  have hiso_compl : ∀ u : V, u ∉ K → ∀ w : V, ¬ (G.deleteEdges E_out).Adj u w := by
    intro u huK w hadj
    exact (deleteEdges_adj.mp hadj).2 ⟨u, Sym2.mem_mk_left u w, huK⟩
  obtain ⟨RA, hPA, hrotA⟩ := isPlanarMap_induce_of_isolated_compl hP₁ K hiso_compl
  have hEq : (G.deleteEdges E_out).induce K = G.induce K := by
    ext x y
    simp only [induce_adj, deleteEdges_adj, E_out, Set.mem_ofPred_eq, Sym2.mem_iff]
    refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, ?_⟩⟩
    rintro ⟨u, rfl | rfl, huK⟩
    · exact huK x.2
    · exact huK y.2
  let iso := isoOfEq hEq
  refine ⟨iso.mapRotationScheme RA, iso.isPlanarMap_mapRotationScheme.mpr hPA, fun d ↦ ?_⟩
  have hmap := Iso.mapRotationScheme_rot_apply iso RA (iso.symm.dartEquiv d)
  have hsymm : iso.dartEquiv (iso.symm.dartEquiv d) = d := by apply Dart.ext; rfl
  rw [hsymm] at hmap
  have hsnd_iso : ((iso.mapRotationScheme RA).rot d).snd.1 =
      (RA.rot (iso.symm.dartEquiv d)).snd.1 := by
    rw [hmap]; rfl
  rw [hsnd_iso, hrotA (iso.symm.dartEquiv d)]
  exact hrot₁ ⟨(d.fst.1, d.snd.1), (iso.symm.dartEquiv d).adj⟩ d.fst.2
    (fun u hadj ↦ mem_supp_of_adj c d.fst.2 hadj)

private abbrev compDartEmbed {G : SimpleGraph V} {K : Set V} (d : (G.induce K).Dart) : G.Dart :=
  ⟨(d.fst.1, d.snd.1), d.adj⟩

private lemma compDartEmbed_injective {G : SimpleGraph V} {K : Set V} :
    Function.Injective (compDartEmbed (G := G) (K := K)) := by
  intro d₁ d₂ h
  have hp := congrArg Dart.toProd h
  exact Dart.ext _ _ (Prod.ext (Subtype.ext (congrArg Prod.fst hp))
    (Subtype.ext (congrArg Prod.snd hp)))

private lemma compDartEmbed_rot {G : SimpleGraph V} {K : Set V} {R : G.RotationScheme}
    {RK : (G.induce K).RotationScheme}
    (hrot : ∀ d : (G.induce K).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    (d : (G.induce K).Dart) :
    compDartEmbed (RK.rot d) = R.rot (compDartEmbed d) := by
  apply Dart.ext
  refine Prod.ext ?_ (hrot d)
  change (RK.rot d).fst.1 = (R.rot (compDartEmbed d)).fst
  rw [RK.fst_rot d, R.fst_rot (compDartEmbed d)]

private lemma compDartEmbed_facePerm_pow {G : SimpleGraph V} {K : Set V} {R : G.RotationScheme}
    {RK : (G.induce K).RotationScheme}
    (hrot : ∀ d : (G.induce K).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    (n : ℕ) (d : (G.induce K).Dart) :
    compDartEmbed ((RK.facePerm ^ n) d) = (R.facePerm ^ n) (compDartEmbed d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
    exact compDartEmbed_rot hrot ((RK.facePerm ^ n) d).symm

private lemma compDartEmbed_facePerm_zpow {G : SimpleGraph V} {K : Set V} {R : G.RotationScheme}
    {RK : (G.induce K).RotationScheme}
    (hrot : ∀ d : (G.induce K).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    (k : ℤ) (d : (G.induce K).Dart) :
    compDartEmbed ((RK.facePerm ^ k) d) = (R.facePerm ^ k) (compDartEmbed d) := by
  cases k with
  | ofNat n => exact compDartEmbed_facePerm_pow hrot n d
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    apply (R.facePerm ^ (n + 1)).injective
    have h := compDartEmbed_facePerm_pow hrot (n + 1) ((RK.facePerm ^ (n + 1))⁻¹ d)
    have hK : (RK.facePerm ^ (n + 1)) ((RK.facePerm ^ (n + 1))⁻¹ d) = d :=
      (RK.facePerm ^ (n + 1)).apply_symm_apply d
    have hR : (R.facePerm ^ (n + 1)) ((R.facePerm ^ (n + 1))⁻¹ (compDartEmbed d)) =
        compDartEmbed d :=
      (R.facePerm ^ (n + 1)).apply_symm_apply (compDartEmbed d)
    exact h.symm.trans (by rw [hK, hR])

private lemma sameCycle_compDartEmbed_iff {G : SimpleGraph V} {K : Set V} {R : G.RotationScheme}
    {RK : (G.induce K).RotationScheme}
    (hrot : ∀ d : (G.induce K).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    (d₁ d₂ : (G.induce K).Dart) :
    R.facePerm.SameCycle (compDartEmbed d₁) (compDartEmbed d₂) ↔
      RK.facePerm.SameCycle d₁ d₂ := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, compDartEmbed_injective ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [compDartEmbed_facePerm_zpow hrot k d₁, hk]
  · rw [← compDartEmbed_facePerm_zpow hrot k d₁, hk]

/-- Under a rotation-preserving component restriction `RK`, face lengths in `RK` equal face lengths
in `R`. -/
theorem faceLen_induce_connectedComponent [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    {c : G.ConnectedComponent} {RK : (G.induce c.supp).RotationScheme}
    (hrot : ∀ d : (G.induce c.supp).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    (d : (G.induce c.supp).Dart) :
    R.faceLen ⟨(d.fst.1, d.snd.1), d.adj⟩ = RK.faceLen d := by
  have hfinG : R.HasFiniteFace (compDartEmbed d) := R.hasFiniteFace_of_finite _
  have hfinK : RK.HasFiniteFace d := RK.hasFiniteFace_of_finite d
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hpow : (R.facePerm ^ RK.faceLen d) (compDartEmbed d) = compDartEmbed d := by
      rw [← compDartEmbed_facePerm_pow hrot, RK.pow_faceLen_facePerm hfinK]
    exact R.pow_ne_self_of_lt_faceLen hfinG (RK.faceLen_pos hfinK) hlt hpow
  · by_contra hlt
    push Not at hlt
    have hpow : (RK.facePerm ^ R.faceLen (compDartEmbed d)) d = d := by
      apply compDartEmbed_injective (G := G)
      rw [compDartEmbed_facePerm_pow hrot, R.pow_faceLen_facePerm hfinG]
    exact RK.pow_ne_self_of_lt_faceLen hfinK (R.faceLen_pos hfinG) hlt hpow

/-- Under a rotation-preserving component restriction `RK`, the face walk in `R` is the image of
the face walk in `RK` under `Subtype.val`. -/
theorem faceWalk_induce_connectedComponent [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    {c : G.ConnectedComponent} {RK : (G.induce c.supp).RotationScheme}
    (hrot : ∀ d : (G.induce c.supp).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    (d : (G.induce c.supp).Dart) :
    R.faceWalk ⟨(d.fst.1, d.snd.1), d.adj⟩ = (RK.faceWalk d).map Subtype.val := by
  have hlen := faceLen_induce_connectedComponent hrot d
  apply List.ext_getElem
  · rw [R.length_faceWalk, List.length_map, RK.length_faceWalk]
    exact hlen
  · intro i hi1 hi2
    rw [R.getElem_faceWalk _ hi1, List.getElem_map]
    have hiK : i < (RK.faceWalk d).length := by simpa using hi2
    rw [RK.getElem_faceWalk d hiK, ← compDartEmbed_facePerm_pow hrot i d]

/-- An `RK`-`4`-face walk `[v, v₂, w', v₁]` lifts to the `R`-`4`-face walk
`[v.1, v₂.1, w'.1, v₁.1]`. -/
theorem fourFace_induce_connectedComponent [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    {c : G.ConnectedComponent} {RK : (G.induce c.supp).RotationScheme}
    (hrot : ∀ d : (G.induce c.supp).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    {d : (G.induce c.supp).Dart} {v v₂ w' v₁ : ↥c.supp}
    (hlen : RK.faceLen d = 4) (hwalk : RK.faceWalk d = [v, v₂, w', v₁]) :
    R.faceLen ⟨(d.fst.1, d.snd.1), d.adj⟩ = 4 ∧
      R.faceWalk ⟨(d.fst.1, d.snd.1), d.adj⟩ = [v.1, v₂.1, w'.1, v₁.1] :=
  ⟨(faceLen_induce_connectedComponent hrot d).trans hlen,
   by rw [faceWalk_induce_connectedComponent hrot d, hwalk]; rfl⟩

private lemma mem_levelOneSet_empty_induce_iff {G : SimpleGraph V} (c : G.ConnectedComponent)
    (u : ↥c.supp) :
    u ∈ levelOneSet (G.induce c.supp) ∅ ↔ u.1 ∈ levelOneSet G ∅ := by
  simp only [mem_levelOneSet_iff, Set.mem_empty_iff_false, not_false_eq_true, true_and,
    ncard_neighborSet_induce_connectedComponent c u]

private lemma mem_levelLeTwoSet_empty_induce_iff {G : SimpleGraph V} (c : G.ConnectedComponent)
    (u : ↥c.supp) :
    u ∈ levelLeTwoSet (G.induce c.supp) ∅ ↔ u.1 ∈ levelLeTwoSet G ∅ := by
  simp only [mem_levelLeTwoSet_iff, mem_levelOneSet_empty_induce_iff c u, mem_levelTwoSet_iff,
    Set.mem_empty_iff_false, not_false_eq_true, true_and]
  have himg : Subtype.val ''
      {w ∈ (G.induce c.supp).neighborSet u | w ∉ levelOneSet (G.induce c.supp) ∅} =
      {w ∈ G.neighborSet u.1 | w ∉ levelOneSet G ∅} := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, induce_adj]
    refine ⟨fun ⟨x, ⟨hadj, hx1⟩, hval⟩ ↦
        ⟨hval ▸ hadj, hval ▸ (mem_levelOneSet_empty_induce_iff c x).not.mp hx1⟩,
      fun ⟨hadj, hw1⟩ ↦ ?_⟩
    let x : ↥c.supp := ⟨w, mem_supp_of_adj c u.2 hadj⟩
    exact ⟨x, ⟨hadj, (mem_levelOneSet_empty_induce_iff c x).not.mpr hw1⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Any good neighbor relation `IsGoodNeighbor RK ∅ v v₃` inside a connected component lifts to
`IsGoodNeighbor R ∅ v.1 v₃.1` in `(G, R)`. -/
theorem isGoodNeighbor_of_induce_connectedComponent [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} {c : G.ConnectedComponent} {RK : (G.induce c.supp).RotationScheme}
    (hrot : ∀ d : (G.induce c.supp).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    {v v₃ : ↥c.supp} (hgood : IsGoodNeighbor RK ∅ v v₃) :
    IsGoodNeighbor R ∅ v.1 v₃.1 := by
  rw [isGoodNeighbor_iff] at hgood ⊢
  rcases hgood with ⟨hdeg, hv3, hadj, hlev, hflen⟩
  rw [ncard_neighborSet_induce_connectedComponent c v] at hdeg
  have hadjG : G.Adj v.1 v₃.1 := hadj
  refine ⟨hdeg, ?_, hadjG, (mem_levelLeTwoSet_empty_induce_iff c v₃).mp hlev, ?_⟩
  · rw [hasThreeDistinctFaces_iff] at hv3 ⊢
    intro e₁ e₂ he₁ he₂ hsc
    have h₁ : G.Adj v.1 e₁.snd := he₁ ▸ e₁.adj
    have h₂ : G.Adj v.1 e₂.snd := he₂ ▸ e₂.adj
    let d₁ : (G.induce c.supp).Dart := ⟨(v, ⟨e₁.snd, mem_supp_of_adj c v.2 h₁⟩), h₁⟩
    let d₂ : (G.induce c.supp).Dart := ⟨(v, ⟨e₂.snd, mem_supp_of_adj c v.2 h₂⟩), h₂⟩
    have hd₁_eq : compDartEmbed d₁ = e₁ := Dart.ext _ _ (Prod.ext he₁.symm rfl)
    have hd₂_eq : compDartEmbed d₂ = e₂ := Dart.ext _ _ (Prod.ext he₂.symm rfl)
    rw [← hd₁_eq, ← hd₂_eq] at hsc ⊢
    exact congrArg compDartEmbed
      (hv3 d₁ d₂ rfl rfl ((sameCycle_compDartEmbed_iff hrot d₁ d₂).mp hsc))
  · rw [oppositeFace_def, faceLength_mk] at hflen ⊢
    let d₀ : (G.induce c.supp).Dart := ⟨(v, v₃), hadj⟩
    have hrot2 : R.rot (R.rot ⟨(v.1, v₃.1), hadjG⟩) = compDartEmbed (RK.rot (RK.rot d₀)) := by
      change R.rot (R.rot (compDartEmbed d₀)) = compDartEmbed (RK.rot (RK.rot d₀))
      rw [← compDartEmbed_rot hrot d₀, ← compDartEmbed_rot hrot (RK.rot d₀)]
    rw [hrot2]
    exact (faceLen_induce_connectedComponent hrot (RK.rot (RK.rot d₀))).trans hflen

/-- Any good vertex `IsGoodVertex RK ∅ v` inside a connected component lifts to
`IsGoodVertex R ∅ v.1` in `(G, R)`. -/
theorem isGoodVertex_of_induce_connectedComponent [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} {c : G.ConnectedComponent} {RK : (G.induce c.supp).RotationScheme}
    (hrot : ∀ d : (G.induce c.supp).Dart,
      (RK.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd)
    {v : ↥c.supp} (hgood : IsGoodVertex RK ∅ v) :
    IsGoodVertex R ∅ v.1 := by
  rw [isGoodVertex_iff] at hgood ⊢
  obtain ⟨v₃, hv₃⟩ := hgood
  exact ⟨v₃.1, isGoodNeighbor_of_induce_connectedComponent hrot hv₃⟩

/-- Identifying two distinct vertices decreases `Nat.card` by `1`. -/
theorem natCard_quotient_edgeSetoid_add_one [Finite V] {u v : V} (hne : u ≠ v) :
    Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card V :=
  SimpleGraph.Adj.natCard_quotient_edgeSetoid_add_one (G := ⊤) hne

/-- If `G` has no `5`-cycles and identifying `v, w'` inside a connected component `c` creates no
`5`-cycles in `(G.induce c.supp).contractEdge s(v, w')`, then `G.contractEdge s(v.1, w'.1)` also
has no `5`-cycles. -/
theorem noFiveCycle_contractEdge_of_induce_connectedComponent {G : SimpleGraph V}
    (c : G.ConnectedComponent) {v w' : ↥c.supp}
    (h5G : NoFiveCycle G) (h5K : NoFiveCycle ((G.induce c.supp).contractEdge s(v, w'))) :
    NoFiveCycle (G.contractEdge s(v.1, w'.1)) := by
  let K : Set V := c.supp
  let πG := contractProj s(v.1, w'.1)
  let πK := contractProj s(v, w')
  let φ : Quotient (edgeSetoid s(v, w')) → Quotient (edgeSetoid s(v.1, w'.1)) :=
    Quotient.lift (fun x : ↥K ↦ πG x.1) fun a b hab ↦ by
      rcases edgeSetoid_rel_iff.mp hab with rfl | heq
      · rfl
      · refine contractProj_eq_iff.mpr (Or.inr ?_)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ hp
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep p₂
    refine contractProj_eq_iff.mpr ?_
    rcases contractProj_eq_iff.mp hp with hval | hsym
    · exact Or.inl (Subtype.ext hval)
    · refine Or.inr (Sym2.eq_iff.mpr ?_)
      rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
      · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
  let inK : Quotient (edgeSetoid s(v.1, w'.1)) → Prop :=
    Quotient.lift (fun u : V ↦ u ∈ K) fun a b hab ↦ propext <| by
      rcases edgeSetoid_rel_iff.mp hab with rfl | heq
      · exact Iff.rfl
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ ↦ w'.2, fun _ ↦ v.2⟩
        · exact ⟨fun _ ↦ v.2, fun _ ↦ w'.2⟩
  have hinK_adj : ∀ {q₁ q₂}, (G.contractEdge s(v.1, w'.1)).Adj q₁ q₂ → (inK q₁ ↔ inK q₂) := by
    intro q₁ q₂ hadj
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := contractEdge_adj_iff.mp hadj
    exact ⟨fun hx ↦ mem_supp_of_adj c hx hxy, fun hy ↦ mem_supp_of_adj c hy hxy.symm⟩
  have hrep_inK : ∀ {q}, inK q → ∃ p : Quotient (edgeSetoid s(v, w')), φ p = q := by
    intro q hq
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    exact ⟨πK ⟨u, hq⟩, rfl⟩
  have hadj_inK : ∀ {p₁ p₂}, (G.contractEdge s(v.1, w'.1)).Adj (φ p₁) (φ p₂) →
      ((G.induce K).contractEdge s(v, w')).Adj p₁ p₂ := by
    intro p₁ p₂ hadj
    obtain ⟨hne, x, y, hxy, hx, hy⟩ := contractEdge_adj_iff.mp hadj
    obtain ⟨u₁, rfl⟩ := Quotient.exists_rep p₁
    have hxK : x ∈ K := by
      change inK (contractProj s(v.1, w'.1) x)
      rw [hx]; exact u₁.2
    have hyK : y ∈ K := mem_supp_of_adj c hxK hxy
    let x' : ↥K := ⟨x, hxK⟩
    let y' : ↥K := ⟨y, hyK⟩
    exact contractEdge_adj_iff.mpr
      ⟨fun h ↦ hne (congrArg φ h), x', y', hxy, hφ_inj hx, hφ_inj hy⟩
  have hrep_out : ∀ {q}, ¬ inK q → ∃ u : V, u ∉ K ∧ πG u = q := by
    intro q hq
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    exact ⟨u, hq, rfl⟩
  have hlift_out : ∀ {a u : V}, u ∉ K → πG a = πG u → a = u := by
    intro a u huK hπ
    rcases contractProj_eq_iff.mp hπ with h | hsym
    · exact h
    · rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (huK w'.2).elim
      · exact (huK v.2).elim
  have hadj_out : ∀ {x y : V}, x ∉ K → y ∉ K →
      (G.contractEdge s(v.1, w'.1)).Adj (πG x) (πG y) → G.Adj x y := by
    intro x y hxK hyK hadj
    obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
    rwa [← hlift_out hxK ha, ← hlift_out hyK hb]
  rw [noFiveCycle_iff_not_exists_vertices] at h5G h5K ⊢
  rintro ⟨q₀, q₁, q₂, q₃, q₄, hnd, h01, h12, h23, h34, h40⟩
  by_cases hq₀ : inK q₀
  · have hq₁ : inK q₁ := (hinK_adj h01).mp hq₀
    have hq₂ : inK q₂ := (hinK_adj h12).mp hq₁
    have hq₃ : inK q₃ := (hinK_adj h23).mp hq₂
    have hq₄ : inK q₄ := (hinK_adj h34).mp hq₃
    obtain ⟨p₀, rfl⟩ := hrep_inK hq₀
    obtain ⟨p₁, rfl⟩ := hrep_inK hq₁
    obtain ⟨p₂, rfl⟩ := hrep_inK hq₂
    obtain ⟨p₃, rfl⟩ := hrep_inK hq₃
    obtain ⟨p₄, rfl⟩ := hrep_inK hq₄
    have hnd_p : [p₀, p₁, p₂, p₃, p₄].Nodup :=
      (List.nodup_map_iff hφ_inj).mp (by simpa using hnd)
    exact h5K ⟨p₀, p₁, p₂, p₃, p₄, hnd_p,
      hadj_inK h01, hadj_inK h12, hadj_inK h23, hadj_inK h34, hadj_inK h40⟩
  · have hq₁ : ¬ inK q₁ := fun h ↦ hq₀ ((hinK_adj h01).mpr h)
    have hq₂ : ¬ inK q₂ := fun h ↦ hq₁ ((hinK_adj h12).mpr h)
    have hq₃ : ¬ inK q₃ := fun h ↦ hq₂ ((hinK_adj h23).mpr h)
    have hq₄ : ¬ inK q₄ := fun h ↦ hq₃ ((hinK_adj h34).mpr h)
    obtain ⟨x₀, hx₀, rfl⟩ := hrep_out hq₀
    obtain ⟨x₁, hx₁, rfl⟩ := hrep_out hq₁
    obtain ⟨x₂, hx₂, rfl⟩ := hrep_out hq₂
    obtain ⟨x₃, hx₃, rfl⟩ := hrep_out hq₃
    obtain ⟨x₄, hx₄, rfl⟩ := hrep_out hq₄
    have hnd_x : [x₀, x₁, x₂, x₃, x₄].Nodup := by
      refine List.Nodup.of_map πG ?_
      simpa using hnd
    exact h5G ⟨x₀, x₁, x₂, x₃, x₄, hnd_x,
      hadj_out hx₀ hx₁ h01, hadj_out hx₁ hx₂ h12, hadj_out hx₂ hx₃ h23,
      hadj_out hx₃ hx₄ h34, hadj_out hx₄ hx₀ h40⟩

end ConnectedComponentRestriction

end Papers.arxiv_2208_02228
