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

public import Papers.arxiv_2208_02228.Defs
public import Papers.arxiv_2208_02228.PlanarEquiv
public import Papers.arxiv_2208_02228.RecoloringStep
public import Papers.arxiv_2208_02228.Examples
import Papers.arxiv_2208_02228.Discharging
import Papers.arxiv_2208_02228.SeparatingCycles
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarOmit

/-!
# Corollary 2 and the Main $4n^2$ Diameter Bound for 5-Coloring Reconfiguration

Formalizes Corollary 2 and the Main Theorem (`\begin{mainthm}`) of
Cranston and Mahmoud, *5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles*
(`arXiv:2208.02228`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Corollary 2**: `corollary_goodVertex_connected` and `corollary_goodVertex`, showing that every
  finite nonempty plane graph `(G, R)` with no `3`-cycles, no `5`-cycles, and $\delta(G) \ge 3$
  contains a good vertex `v` whose identification with its non-neighbor `w'` on an incident
  opposite `4`-face yields a smaller plane graph with no `3`-cycles and no `5`-cycles.
- **Main Theorem (strong induction on $|V(G)|$)**: `exists_recoloringSeq_le_four_mul_card`,
  recoloring each vertex at most `4 * Nat.card V` times, together with `isKMixing_five_*`,
  `recoloringGraph_ediam_le_*`, `recoloringGraph_diam_le_*`, and `main_theorem_*` for
  combinatorial plane graphs (`IsPlanarMap`), topologically planar graphs (`IsTopologicallyPlanar`),
  and Wagner-planar graphs (`IsWagnerPlanar`).
- **Joint intended-domain witnesses**: `cubeGraph_witness_corollary_goodVertex`,
  `cubeGraph_witness_mainTheorem`, and `subdividedCubeGraph_witness_keyLemma`.

## Source correspondence

Corresponds to `main7.tex`:
- Section 1 (`\begin{mainthm}`, lines 161–165): `main_theorem_isTopologicallyPlanar`,
  `main_theorem_isWagnerPlanar`, `recoloringGraph_diam_le_of_isTopologicallyPlanar`.
- Section 2 (Corollary 2, , lines 452–461 and proof lines 519–657):
  `corollary_goodVertex_connected`, `corollary_goodVertex`.
- Section 2 (`\begin{mainthm}`, lines 665–668 and proof lines 670–795):
  `exists_recoloringSeq_le_four_mul_card`, `main_theorem_isPlanarMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph

/-! ### 1. Corollary 2: Existence of a Reducible Good Pair -/

section CorollaryGoodVertex

private lemma fst_mem_faceWalk_of_face_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {d g : G.Dart} (hg : (⟦g⟧ : Face R) = ⟦d⟧) :
    g.fst ∈ R.faceWalk d := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin : R.HasFiniteFace d := R.hasFiniteFace_of_finite d
  obtain ⟨n, hn⟩ := (Quotient.exact hg).symm.exists_nat_pow_eq
  have hpow : (R.facePerm ^ (n % R.faceLen d)) d = g :=
    (R.pow_facePerm_mod_faceLen hfin n).trans hn
  have hi : n % R.faceLen d < (R.faceWalk d).length := by
    rw [R.length_faceWalk]; exact Nat.mod_lt n (R.faceLen_pos hfin)
  rw [← hpow, ← R.getElem_faceWalk d hi]
  exact List.getElem_mem hi

private lemma mem_faceWalk_of_dart_edge_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {d g : G.Dart} (hg : (⟦g⟧ : Face R) = ⟦d⟧) {u v : V}
    (he : g.edge = s(u, v)) : v ∈ R.faceWalk d := by
  have hmem : v ∈ g.edge := by rw [he]; simp
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  · exact fst_mem_faceWalk_of_face_eq R hg
  · have hg' : (⟦R.facePerm g⟧ : Face R) = ⟦d⟧ :=
      (Quotient.sound
        (show R.facePerm.SameCycle g (R.facePerm g) from ⟨(1 : ℤ), by rw [zpow_one]⟩)).symm.trans
        hg
    have hfst : (R.facePerm g).fst = g.snd := R.fst_facePerm g
    exact hfst ▸ fst_mem_faceWalk_of_face_eq R hg'

/-- Connected plane-graph case of Corollary 2: any connected finite nonempty
plane graph `(G, R)` with no `3`-cycles, no `5`-cycles, and $\delta(G) \ge 3$ contains a good
vertex `v` with good neighbor `v₃` and opposite `4`-face diagonal non-neighbor `w'`, such that
identifying `v` and `w'` yields a smaller plane graph `G.contractEdge s(v, w')` with no `3`-cycles
and no `5`-cycles. -/
theorem corollary_goodVertex_connected {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme} (hconn : G.Connected) (hP : IsPlanarMap R)
    (hodd : NoShortOddCycles G) (hmin : 3 ≤ minDeg G) :
    ∃ v v₁ v₂ v₃ w' : V, ∃ d : G.Dart,
      IsGoodVertex R ∅ v ∧ IsGoodNeighbor R ∅ v v₃ ∧
      [v, v₁, v₂, v₃, w'].Nodup ∧
      G.Adj v v₁ ∧ G.Adj v v₂ ∧ G.Adj v v₃ ∧
      G.Adj v₁ w' ∧ G.Adj v₂ w' ∧ ¬ G.Adj v w' ∧
      G.neighborSet v ⊆ {v₁, v₂, v₃} ∧
      d.fst = v ∧ R.faceLen d = 4 ∧ R.faceWalk d = [v, v₂, w', v₁] ∧
      (∀ hadj : G.Adj v v₃, (⟦d⟧ : Face R) = oppositeFace R hadj) ∧
      (∃ R' : (G.contractEdge s(v, w')).RotationScheme, IsPlanarMap R') ∧
      NoShortOddCycles (G.contractEdge s(v, w')) ∧
      Nat.card (Quotient (edgeSetoid s(v, w'))) + 1 = Nat.card V := by
  have h3 : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  by_cases hsep : ∃ (C : List V) (χ : G.Dart → Bool), IsJordanSeparatingSevenCycle R C χ
  · obtain ⟨C, χ, hJ, hnosep_in⟩ :=
      exists_innermost_jordanSeparatingSevenCycle hconn hP hodd hmin hsep
    have hconn_in := connected_induce_closedInteriorVertexSet hconn hJ
    have _ : Nonempty (closedInteriorVertexSet C χ) := hconn_in.nonempty
    obtain ⟨v_in, v₃_in, hv_not, hv3_not, hgood_in⟩ :=
      key_lemma_type2_of_no_jordanSeparatingSevenCycle hconn_in (noShortOddCycles_induce hodd _)
        hnosep_in (isTypeTwoPlaneGraph_interiorRotationScheme hP hodd hmin hJ)
    have hgood : IsGoodNeighbor R ∅ v_in.1 v₃_in.1 :=
      isGoodNeighbor_of_cin hP hodd hJ hv_not hv3_not hgood_in
    obtain ⟨v₁, v₂, w', hnd5, hv1, hv2, hv3, hw1, hw2, hnadj, hnb,
        d, hd_fst, hd_len, hd_walk, hd_opp⟩ :=
      exists_fourFace_nonneighbor_of_isGoodNeighbor R (by omega) h3 hgood
    have hne_vw' : v_in.1 ≠ w' := fun h ↦ by rw [h] at hnd5; simp at hnd5
    exact ⟨v_in.1, v₁, v₂, v₃_in.1, w', d, (isGoodVertex_iff R ∅ v_in.1).mpr ⟨v₃_in.1, hgood⟩,
      hgood, hnd5, hv1, hv2, hv3, hw1, hw2, hnadj, hnb, hd_fst, hd_len, hd_walk, hd_opp,
      exists_isPlanarMap_contractEdge_fourFace hP hne_vw' hnadj hd_len hd_walk,
      (noShortOddCycles_iff _).mpr ⟨noThreeCycle_contractEdge_fourFace hodd hv1 hw1 hne_vw',
        noFiveCycle_contractEdge_of_cin hP hodd hmin hJ hnosep_in hv_not hv3_not
          hnd5 hv1 hv2 hv3 hw1 hw2 hnb hd_fst hd_len hd_walk⟩,
      natCard_quotient_edgeSetoid_add_one hne_vw'⟩
  · obtain ⟨v, v₃, -, -, hgood⟩ := key_lemma_type1_of_no_jordanSeparatingSevenCycle
      hconn hodd hsep ((isTypeOnePlaneGraph_iff R).mpr ⟨hP, hmin⟩)
    obtain ⟨v₁, v₂, w', hnd5, hv1, hv2, hv3, hw1, hw2, hnadj, hnb,
        d, hd_fst, hd_len, hd_walk, hd_opp⟩ :=
      exists_fourFace_nonneighbor_of_isGoodNeighbor R (by omega) h3 hgood
    have hne_vw' : v ≠ w' := fun h ↦ by rw [h] at hnd5; simp at hnd5
    exact ⟨v, v₁, v₂, v₃, w', d, (isGoodVertex_iff R ∅ v).mpr ⟨v₃, hgood⟩,
      hgood, hnd5, hv1, hv2, hv3, hw1, hw2, hnadj, hnb, hd_fst, hd_len, hd_walk, hd_opp,
      exists_isPlanarMap_contractEdge_fourFace hP hne_vw' hnadj hd_len hd_walk,
      (noShortOddCycles_iff _).mpr ⟨noThreeCycle_contractEdge_fourFace hodd hv1 hw1 hne_vw',
        noFiveCycle_contractEdge_of_no_jordanSeparatingSevenCycle hP hodd hmin hsep
          hnd5 hv1 hv2 hv3 hw1 hw2 hnb hd_fst hd_len hd_walk⟩,
      natCard_quotient_edgeSetoid_add_one hne_vw'⟩

/-- **Corollary 2** (, `main7.tex` lines
452–461): any finite nonempty plane graph `(G, R)` with no `3`-cycles, no `5`-cycles, and
$\delta(G) \ge 3$ contains a good vertex `v` whose identification with its non-neighbor `w'` on its
opposite `4`-face produces a smaller plane graph `G.contractEdge s(v, w')` with no `3`-cycles and
no `5`-cycles. -/
theorem corollary_goodVertex {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme} (hP : IsPlanarMap R)
    (hodd : NoShortOddCycles G) (hmin : 3 ≤ minDeg G) :
    ∃ v v₁ v₂ v₃ w' : V, ∃ d : G.Dart,
      IsGoodVertex R ∅ v ∧ IsGoodNeighbor R ∅ v v₃ ∧
      [v, v₁, v₂, v₃, w'].Nodup ∧
      G.Adj v v₁ ∧ G.Adj v v₂ ∧ G.Adj v v₃ ∧
      G.Adj v₁ w' ∧ G.Adj v₂ w' ∧ ¬ G.Adj v w' ∧
      G.neighborSet v ⊆ {v₁, v₂, v₃} ∧
      d.fst = v ∧ R.faceLen d = 4 ∧ R.faceWalk d = [v, v₂, w', v₁] ∧
      (∀ hadj : G.Adj v v₃, (⟦d⟧ : Face R) = oppositeFace R hadj) ∧
      (∃ R' : (G.contractEdge s(v, w')).RotationScheme, IsPlanarMap R') ∧
      NoShortOddCycles (G.contractEdge s(v, w')) ∧
      Nat.card (Quotient (edgeSetoid s(v, w'))) + 1 = Nat.card V := by
  let c : G.ConnectedComponent := G.connectedComponentMk (Classical.arbitrary V)
  have _ : Nonempty c.supp := nonempty_connectedComponent_supp c
  obtain ⟨RK, hPK, hrot⟩ := exists_isPlanarMap_induce_connectedComponent hP c
  have hminK : 3 ≤ minDeg (G.induce c.supp) :=
    hmin.trans (minDeg_le_minDeg_induce_connectedComponent c)
  obtain ⟨v, v₁, v₂, v₃, w', dK, -, hgoodK, hnd5K, hv1K, hv2K, hv3K, hw1K, hw2K, hnadjK, hnbK,
      hdK_fst, hdK_len, hdK_walk, -, -, hoddKc, -⟩ :=
    corollary_goodVertex_connected (connected_induce_supp c) hPK
      (noShortOddCycles_induce hodd c.supp) hminK
  let d : G.Dart := ⟨(dK.fst.1, dK.snd.1), dK.adj⟩
  have hgood : IsGoodNeighbor R ∅ v.1 v₃.1 :=
    isGoodNeighbor_of_induce_connectedComponent hrot hgoodK
  have hnd5 : [v.1, v₁.1, v₂.1, v₃.1, w'.1].Nodup := hnd5K.map Subtype.val_injective
  have hv1 : G.Adj v.1 v₁.1 := hv1K
  have hv2 : G.Adj v.1 v₂.1 := hv2K
  have hv3 : G.Adj v.1 v₃.1 := hv3K
  have hw1 : G.Adj v₁.1 w'.1 := hw1K
  have hw2 : G.Adj v₂.1 w'.1 := hw2K
  have hnadj : ¬ G.Adj v.1 w'.1 := hnadjK
  have hne_vw' : v.1 ≠ w'.1 := fun h ↦ by rw [h] at hnd5; simp at hnd5
  have hnb : G.neighborSet v.1 ⊆ {v₁.1, v₂.1, v₃.1} := by
    intro y hy
    have hyc : y ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj hy).symm.trans
        ((ConnectedComponent.mem_supp_iff c v.1).mp v.2)
    rcases hnbK (show (⟨y, hyc⟩ : c.supp) ∈ (G.induce c.supp).neighborSet v from hy) with
        h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (congrArg Subtype.val h))
  obtain ⟨hd_len, hd_walk⟩ := fourFace_induce_connectedComponent hrot hdK_len hdK_walk
  have hd_fst : d.fst = v.1 := congrArg Subtype.val hdK_fst
  have hd_opp : ∀ hadj : G.Adj v.1 v₃.1, (⟦d⟧ : Face R) = oppositeFace R hadj := by
    intro hadj
    rcases (isGoodNeighbor_iff R ∅ v.1 v₃.1).mp hgood with ⟨hdeg, hv3f, -, -, -⟩
    refine (oppositeFace_unique_spec R hdeg hv3f hadj).2 (⟦d⟧ : Face R)
      ⟨(mem_faceVertexSet_iff R (⟦d⟧ : Face R) v.1).mpr ⟨d, rfl, hd_fst⟩, fun g hg he ↦ ?_⟩
    have hv3_walk : v₃.1 ∈ R.faceWalk d := mem_faceWalk_of_dart_edge_eq R hg he
    rw [hd_walk] at hv3_walk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv3_walk
    rcases hv3_walk with h | h | h | h <;> { rw [h] at hnd5; simp at hnd5 }
  exact ⟨v.1, v₁.1, v₂.1, v₃.1, w'.1, d, (isGoodVertex_iff R ∅ v.1).mpr ⟨v₃.1, hgood⟩, hgood,
    hnd5, hv1, hv2, hv3, hw1, hw2, hnadj, hnb, hd_fst, hd_len, hd_walk, hd_opp,
    exists_isPlanarMap_contractEdge_fourFace hP hne_vw' hnadj hd_len hd_walk,
    (noShortOddCycles_iff _).mpr ⟨noThreeCycle_contractEdge_fourFace hodd hv1 hw1 hne_vw',
      noFiveCycle_contractEdge_of_induce_connectedComponent c
        ((noShortOddCycles_iff G).mp hodd).2 ((noShortOddCycles_iff _).mp hoddKc).2⟩,
    natCard_quotient_edgeSetoid_add_one hne_vw'⟩

end CorollaryGoodVertex

/-! ### 2. Main Theorem: Recoloring Sequence Bound and Diameter `4n^2` -/

section MainTheoremProof

universe u

private lemma natCard_ne_sub_one {V : Type u} [Finite V] (v : V) :
    Nat.card {w : V | w ≠ v} = Nat.card V - 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hS : ({w : V | w ≠ v} : Set V) = Set.univ \ {v} := by ext w; simp
  rw [Nat.card_coe_set_eq, hS, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v), Set.ncard_univ]

private lemma exists_recoloringSeq_le_four_mul_card_aux (n : ℕ) :
    ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {R : G.RotationScheme},
      Nat.card V = n → IsPlanarMap R → NoShortOddCycles G →
      ∀ φA φB : G.Coloring (Fin 5),
        ∃ L : List (G.Coloring (Fin 5)),
          IsRecoloringSeqFrom φA φB L ∧ ∀ w : V, vertexRecolorCount L w ≤ 4 * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G R hn hP hodd φA φB
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : IsEmpty V := Finite.card_eq_zero_iff.mp hn
      have heq : φA = φB := by ext w; exact hemp.elim w
      subst heq
      exact ⟨[φA], IsRecoloringSeqFrom.refl φA, fun w ↦ hemp.elim w⟩
    · have hpos : 0 < Nat.card V := by omega
      have _ : Nonempty V := (Nat.card_pos_iff.mp hpos).1
      by_cases hn1 : n ≤ 1
      · classical
        let _ : Fintype V := Fintype.ofFinite V
        have hsub : Subsingleton V :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have hstep : ∃ v : V, ∀ w : V, w ≠ v → φA w = φB w :=
          ⟨v₀, fun w hw ↦ (hw (Subsingleton.elim w v₀)).elim⟩
        refine ⟨[φA, φB], ⟨isRecoloringSeq_cons_cons.mpr ⟨hstep, isRecoloringSeq_singleton G φB⟩,
          rfl, rfl⟩, fun w ↦ ?_⟩
        rw [vertexRecolorCount_cons_cons, vertexRecolorCount_singleton, add_zero]
        split_ifs <;> omega
      · by_cases hmin2 : minDeg G ≤ 2
        · obtain ⟨v, hv_deg⟩ := (minDeg_le_iff_exists G 2).mp hmin2
          let S : Set V := {w : V | w ≠ v}
          have hcardS : Nat.card S = n - 1 := (natCard_ne_sub_one v).trans (by rw [hn])
          obtain ⟨R', hP'⟩ := hP.exists_of_isMinor (isMinor_induce G S)
          have hodd' : NoShortOddCycles (G.induce S) := noShortOddCycles_induce hodd S
          obtain ⟨L', hL', hcnt'⟩ :=
            ih (n - 1) (by omega) hcardS hP' hodd' (φA.induce S) (φB.induce S)
          exact hn ▸ exists_recoloringSeq_of_ncard_neighborSet_le_two hv_deg φA φB hL'
            (hn ▸ hcnt')
        · have hmin3 : 3 ≤ minDeg G := by omega
          obtain ⟨v, v₁, v₂, v₃, w', _, _, hgood, hnd5, _, _, hv3, hw1, hw2, hnadj, hnb,
              -, -, -, -, hPc, hoddc, hcardc⟩ := corollary_goodVertex hP hodd hmin3
          obtain ⟨R', hP'⟩ := hPc
          have hne_vw' : v ≠ w' := fun h ↦ by rw [h] at hnd5; simp at hnd5
          have hlvl : ({u ∈ G.neighborSet v₃ | 4 ≤ (G.neighborSet u).ncard}).ncard ≤ 3 :=
            ncard_four_le_neighbors_le_three_of_mem_levelLeTwoSet
              ((isGoodNeighbor_iff R ∅ v v₃).mp hgood).2.2.2.1
          have hcard_c : Nat.card (Quotient (edgeSetoid s(v, w'))) = n - 1 := by omega
          have hrec : ∀ ψA ψB : (G.contractEdge s(v, w')).Coloring (Fin 5),
              ∃ L', IsRecoloringSeqFrom ψA ψB L' ∧
                ∀ q, vertexRecolorCount L' q ≤ 4 * (Nat.card V - 1) := fun ψA ψB ↦
            hn ▸ ih (n - 1) (by omega) hcard_c hP' hoddc ψA ψB
          exact hn ▸ exists_recoloringSeq_of_good_pair hnb hv3 hw1.symm hw2.symm hne_vw' hnadj
            hlvl hrec φA φB

/-- Every pair of proper `5`-colorings of a finite combinatorial plane graph `(G, R)` with no
`3`-cycles and no `5`-cycles is joined by a recoloring sequence recoloring each vertex at most
`4 * Nat.card V` times (`main7.tex` lines 671–674). -/
theorem exists_recoloringSeq_le_four_mul_card {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    (φA φB : G.Coloring (Fin 5)) :
    ∃ L : List (G.Coloring (Fin 5)),
      IsRecoloringSeqFrom φA φB L ∧ ∀ w : V, vertexRecolorCount L w ≤ 4 * Nat.card V :=
  exists_recoloringSeq_le_four_mul_card_aux (Nat.card V) rfl hP hodd φA φB

/-- Every finite combinatorial plane graph `(G, R)` with no `3`-cycles and no `5`-cycles is
`5`-colorable (proved directly via low-degree greedy extension and `corollary_goodVertex` diagonal
identification). -/
theorem colorable_five_of_isPlanarMap_of_noShortOddCycles {V : Type u} [Finite V]
    {G : SimpleGraph V} {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G) :
    G.Colorable 5 := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] {H : SimpleGraph W} {RH : H.RotationScheme},
      Nat.card W = n → IsPlanarMap RH → NoShortOddCycles H → H.Colorable 5 from
    h (Nat.card V) rfl hP hodd
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H RH hn hPH hoddH
    by_cases hn0 : n = 0
    · have hemp : IsEmpty W := Finite.card_eq_zero_iff.mp (hn.trans hn0)
      exact ⟨Coloring.mk (fun w ↦ hemp.elim w) fun {u _} _ ↦ hemp.elim u⟩
    · have hpos : 0 < Nat.card W := by omega
      have _ : Nonempty W := (Nat.card_pos_iff.mp hpos).1
      by_cases hmin2 : minDeg H ≤ 2
      · classical
        let _ : Fintype W := Fintype.ofFinite W
        obtain ⟨v, hv_deg⟩ := (minDeg_le_iff_exists H 2).mp hmin2
        let S : Set W := {w : W | w ≠ v}
        have hcardS : Nat.card S = n - 1 := (natCard_ne_sub_one v).trans (by rw [hn])
        obtain ⟨R', hP'⟩ := hPH.exists_of_isMinor (isMinor_induce H S)
        obtain ⟨ψ⟩ := ih (n - 1) (by omega) hcardS hP' (noShortOddCycles_induce hoddH S)
        let N : Finset S := Finset.univ.filter fun w ↦ H.Adj v w.1
        have hN_img : Subtype.val '' (N : Set S) = H.neighborSet v := by
          ext w
          refine ⟨?_, fun hadj ↦ ⟨⟨w, hadj.ne.symm⟩, ?_, rfl⟩⟩
          · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
            exact (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
          · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
        have hN_card : N.card < 5 := by
          have h1 : N.card = (H.neighborSet v).ncard := by
            rw [← hN_img, Set.ncard_image_of_injective _ Subtype.val_injective,
              Set.ncard_coe_finset]
          omega
        obtain ⟨c₀, hc₀⟩ := exists_free_color_of_card_le (S := N) ψ hN_card
        refine ⟨Coloring.mk (fun w ↦ if hw : w = v then c₀ else ψ ⟨w, hw⟩) fun {x y} hxy ↦ ?_⟩
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · exact (H.irrefl (hxv ▸ hyv ▸ hxy)).elim
        · subst hxv
          simp only [↓reduceDIte, hyv]
          exact fun hc ↦ hc₀ ⟨y, hyv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩) hc.symm
        · subst hyv
          simp only [hxv, ↓reduceDIte]
          exact fun hc ↦ hc₀ ⟨x, hxv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩) hc
        · simp only [hxv, hyv, ↓reduceDIte]
          exact ψ.valid hxy
      · have hmin3 : 3 ≤ minDeg H := by omega
        obtain ⟨v, _, _, _, w', _, _, _, hnd5, _, _, _, _, _, hnadj, _,
            -, -, -, -, ⟨R', hP'⟩, hoddc, hcardc⟩ := corollary_goodVertex hPH hoddH hmin3
        have hcard_c : Nat.card (Quotient (edgeSetoid s(v, w'))) = n - 1 := by omega
        obtain ⟨ψ⟩ := ih (n - 1) (by omega) hcard_c hP' hoddc
        exact ⟨((contractEdgeColoringEquiv hnadj).symm ψ).1⟩

/-- Every finite combinatorial plane graph `(G, R)` with no `3`-cycles and no `5`-cycles is
`5`-mixing (its `5`-coloring reconfiguration graph $\mathcal{C}_5(G)$ is connected). -/
theorem isKMixing_five_of_isPlanarMap {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G) :
    G.IsKMixing 5 :=
  { preconnected := fun φA φB ↦
      (exists_recoloringSeq_le_four_mul_card hP hodd φA φB).choose_spec.1.reachable
    nonempty := colorable_five_of_isPlanarMap_of_noShortOddCycles hP hodd }

/-- The `5`-coloring reconfiguration graph $\mathcal{C}_5(G)$ of any finite combinatorial plane
graph `(G, R)` with no `3`-cycles and no `5`-cycles has extended diameter at most
`4 * Nat.card V ^ 2`. -/
theorem recoloringGraph_ediam_le_of_isPlanarMap {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G) :
    (G.recoloringGraph (Fin 5)).ediam ≤ (4 * Nat.card V ^ 2 : ℕ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  calc (G.recoloringGraph (Fin 5)).ediam
      ≤ (Fintype.card V * (4 * Nat.card V) : ℕ) :=
        ediam_recoloringGraph_le_of_forall_vertexRecolorCount_le
          (exists_recoloringSeq_le_four_mul_card hP hodd)
    _ = (4 * Nat.card V ^ 2 : ℕ) := by
        rw [← Nat.card_eq_fintype_card (α := V)]
        exact congrArg Nat.cast (by ring)

/-- The `5`-coloring reconfiguration graph $\mathcal{C}_5(G)$ of any finite combinatorial plane
graph `(G, R)` with no `3`-cycles and no `5`-cycles has diameter at most `4 * Nat.card V ^ 2`. -/
theorem recoloringGraph_diam_le_of_isPlanarMap {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G) :
    (G.recoloringGraph (Fin 5)).diam ≤ 4 * Nat.card V ^ 2 :=
  ENat.toNat_le_of_le_natCast (recoloringGraph_ediam_le_of_isPlanarMap hP hodd)

/-- **Main Theorem (plane-graph formulation)** (`main7.tex` lines
665–668): for any finite combinatorial plane graph `(G, R)` with no `3`-cycles and no `5`-cycles,
$\mathcal{C}_5(G)$ is connected with extended diameter and diameter at most `4 * Nat.card V ^ 2`. -/
theorem main_theorem_isPlanarMap {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G) :
    G.IsKMixing 5 ∧
      (G.recoloringGraph (Fin 5)).ediam ≤ (4 * Nat.card V ^ 2 : ℕ) ∧
      (G.recoloringGraph (Fin 5)).diam ≤ 4 * Nat.card V ^ 2 :=
  ⟨isKMixing_five_of_isPlanarMap hP hodd, recoloringGraph_ediam_le_of_isPlanarMap hP hodd,
    recoloringGraph_diam_le_of_isPlanarMap hP hodd⟩

/-- Every pair of proper `5`-colorings of a finite topologically planar graph `G` with no
`3`-cycles and no `5`-cycles is joined by a recoloring sequence recoloring each vertex at most
`4 * Nat.card V` times. -/
theorem exists_recoloringSeq_le_four_mul_card_of_isTopologicallyPlanar {V : Type u} [Finite V]
    {G : SimpleGraph V} (hplan : G.IsTopologicallyPlanar) (hodd : NoShortOddCycles G)
    (φA φB : G.Coloring (Fin 5)) :
    ∃ L : List (G.Coloring (Fin 5)),
      IsRecoloringSeqFrom φA φB L ∧ ∀ w : V, vertexRecolorCount L w ≤ 4 * Nat.card V :=
  let ⟨_, hP⟩ := (isTopologicallyPlanar_iff_exists_isPlanarMap G).mp hplan
  exists_recoloringSeq_le_four_mul_card hP hodd φA φB

/-- Every finite topologically planar graph `G` with no `3`-cycles and no `5`-cycles is
`5`-mixing. -/
theorem isKMixing_five_of_isTopologicallyPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) (hodd : NoShortOddCycles G) : G.IsKMixing 5 :=
  let ⟨_, hP⟩ := (isTopologicallyPlanar_iff_exists_isPlanarMap G).mp hplan
  isKMixing_five_of_isPlanarMap hP hodd

/-- The `5`-coloring reconfiguration graph $\mathcal{C}_5(G)$ of any finite topologically planar
graph `G` with no `3`-cycles and no `5`-cycles has extended diameter at most
`4 * Nat.card V ^ 2`. -/
theorem recoloringGraph_ediam_le_of_isTopologicallyPlanar {V : Type u} [Finite V]
    {G : SimpleGraph V} (hplan : G.IsTopologicallyPlanar) (hodd : NoShortOddCycles G) :
    (G.recoloringGraph (Fin 5)).ediam ≤ (4 * Nat.card V ^ 2 : ℕ) :=
  let ⟨_, hP⟩ := (isTopologicallyPlanar_iff_exists_isPlanarMap G).mp hplan
  recoloringGraph_ediam_le_of_isPlanarMap hP hodd

/-- The `5`-coloring reconfiguration graph $\mathcal{C}_5(G)$ of any finite topologically planar
graph `G` with no `3`-cycles and no `5`-cycles has diameter at most `4 * Nat.card V ^ 2`. -/
theorem recoloringGraph_diam_le_of_isTopologicallyPlanar {V : Type u} [Finite V]
    {G : SimpleGraph V} (hplan : G.IsTopologicallyPlanar) (hodd : NoShortOddCycles G) :
    (G.recoloringGraph (Fin 5)).diam ≤ 4 * Nat.card V ^ 2 :=
  let ⟨_, hP⟩ := (isTopologicallyPlanar_iff_exists_isPlanarMap G).mp hplan
  recoloringGraph_diam_le_of_isPlanarMap hP hodd

/-- **Main Theorem (topological planar formulation)** (`main7.tex`
lines 161–165): for any finite topologically planar graph `G` with no `3`-cycles and no `5`-cycles,
$\mathcal{C}_5(G)$ is connected with extended diameter and diameter at most `4 * Nat.card V ^ 2`. -/
theorem main_theorem_isTopologicallyPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) (hodd : NoShortOddCycles G) :
    G.IsKMixing 5 ∧
      (G.recoloringGraph (Fin 5)).ediam ≤ (4 * Nat.card V ^ 2 : ℕ) ∧
      (G.recoloringGraph (Fin 5)).diam ≤ 4 * Nat.card V ^ 2 :=
  let ⟨_, hP⟩ := (isTopologicallyPlanar_iff_exists_isPlanarMap G).mp hplan
  main_theorem_isPlanarMap hP hodd

/-- **Main Theorem (Wagner-planar formulation)**: for any finite Wagner-planar graph `G` with no
`3`-cycles and no `5`-cycles, $\mathcal{C}_5(G)$ is connected with extended diameter and diameter
at most `4 * Nat.card V ^ 2`. -/
theorem main_theorem_isWagnerPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hplan : G.IsWagnerPlanar) (hodd : NoShortOddCycles G) :
    G.IsKMixing 5 ∧
      (G.recoloringGraph (Fin 5)).ediam ≤ (4 * Nat.card V ^ 2 : ℕ) ∧
      (G.recoloringGraph (Fin 5)).diam ≤ 4 * Nat.card V ^ 2 :=
  let ⟨_, hP⟩ := (isWagnerPlanar_iff_exists_isPlanarMap G).mp hplan
  main_theorem_isPlanarMap hP hodd

end MainTheoremProof

/-! ### 3. Joint Intended-Domain Instantiations on Cube and Subdivided Cube Witnesses -/

section JointWitnessChecks

/-- Intended-domain joint instantiation of `corollary_goodVertex` on the `8`-vertex cube plane
graph `(cubeGraph, cubeRotationScheme)`. -/
theorem cubeGraph_witness_corollary_goodVertex :
    ∃ v v₁ v₂ v₃ w' : Fin 8, ∃ d : cubeGraph.Dart,
      IsGoodVertex cubeRotationScheme ∅ v ∧ IsGoodNeighbor cubeRotationScheme ∅ v v₃ ∧
      [v, v₁, v₂, v₃, w'].Nodup ∧
      cubeGraph.Adj v v₁ ∧ cubeGraph.Adj v v₂ ∧ cubeGraph.Adj v v₃ ∧
      cubeGraph.Adj v₁ w' ∧ cubeGraph.Adj v₂ w' ∧ ¬ cubeGraph.Adj v w' ∧
      cubeGraph.neighborSet v ⊆ {v₁, v₂, v₃} ∧
      d.fst = v ∧ cubeRotationScheme.faceLen d = 4 ∧
      cubeRotationScheme.faceWalk d = [v, v₂, w', v₁] ∧
      (∀ hadj : cubeGraph.Adj v v₃, (⟦d⟧ : Face cubeRotationScheme) = oppositeFace _ hadj) ∧
      (∃ R' : (cubeGraph.contractEdge s(v, w')).RotationScheme, IsPlanarMap R') ∧
      NoShortOddCycles (cubeGraph.contractEdge s(v, w')) ∧
      Nat.card (Quotient (edgeSetoid s(v, w'))) + 1 = Nat.card (Fin 8) :=
  corollary_goodVertex isPlanarMap_cubeRotationScheme noShortOddCycles_cubeGraph
    three_le_minDeg_cubeGraph

/-- Intended-domain joint instantiation of `main_theorem_isTopologicallyPlanar` on `cubeGraph`. -/
theorem cubeGraph_witness_mainTheorem :
    Nontrivial (Fin 8) ∧
      cubeGraph.IsTopologicallyPlanar ∧
      NoShortOddCycles cubeGraph ∧
      cubeGraph.IsKMixing 5 ∧
      (cubeGraph.recoloringGraph (Fin 5)).ediam ≤ (4 * Nat.card (Fin 8) ^ 2 : ℕ) ∧
      (cubeGraph.recoloringGraph (Fin 5)).diam ≤ 4 * Nat.card (Fin 8) ^ 2 :=
  ⟨nontrivial_cubeGraph_verts, isTopologicallyPlanar_cubeGraph, noShortOddCycles_cubeGraph,
    main_theorem_isTopologicallyPlanar isTopologicallyPlanar_cubeGraph noShortOddCycles_cubeGraph⟩

/-- Intended-domain joint instantiation of `key_lemma_type2` on the `11`-vertex Type 2 plane graph
`(subdividedCubeGraph, subdividedCubeRotationScheme, subdividedCubeOuterFace)`. -/
theorem subdividedCubeGraph_witness_keyLemma :
    Nontrivial (Fin 11) ∧
      IsTypeTwoPlaneGraph subdividedCubeRotationScheme subdividedCubeOuterFace ∧
      ∃ v w : Fin 11,
        v ∉ faceVertexSet subdividedCubeRotationScheme subdividedCubeOuterFace ∧
        w ∉ faceVertexSet subdividedCubeRotationScheme subdividedCubeOuterFace ∧
        IsGoodNeighbor subdividedCubeRotationScheme
          (faceVertexSet subdividedCubeRotationScheme subdividedCubeOuterFace) v w :=
  ⟨nontrivial_subdividedCubeGraph_verts, isTypeTwoPlaneGraph_subdividedCubeRotationScheme,
    key_lemma_type2 connected_subdividedCubeGraph noShortOddCycles_subdividedCubeGraph
      not_exists_separatingSevenCycle_subdividedCubeGraph
      isTypeTwoPlaneGraph_subdividedCubeRotationScheme⟩

end JointWitnessChecks

end Papers.arxiv_2208_02228
