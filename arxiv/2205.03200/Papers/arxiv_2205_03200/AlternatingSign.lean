module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03200.Game

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.ChordDiagram
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.Combinatorics.RibbonGraph.Contraction
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Checkerboard Shadings and Alternating Sign Link Diagrams

This module formalizes checkerboard shadings, alternating subsets of regions, and alternating sign
link diagrams for `PlanarLinkDiagram` under standard Lean axioms.

## Main declarations

* `PlanarLinkDiagram.IsCheckerboardShading`,
  `PlanarLinkDiagram.exists_isCheckerboardShading`: checkerboard 2-colorings of `L.Region` and
  existence on every planar link diagram.
* `PlanarLinkDiagram.IsAlternatingSigning`, `PlanarLinkDiagram.IsAlternatingShadingSubset`,
  `PlanarLinkDiagram.IsAlternatingSignDiagram`: alternating `+`/`-` signings of the shaded or
  unshaded subset of regions and symmetry under shading complementation.
* `PlanarLinkDiagram.isAlternatingShadingSubset_false_iff_even_boundary`,
  `PlanarLinkDiagram.isAlternatingShadingSubset_true_iff_even_boundary`: characterization of
  alternating unshaded (respectively shaded) subsets via even boundary edge counts of the opposite
  subset on crossing-bearing faces.
* `PlanarLinkDiagram.regionIncidentEdges`,
  `PlanarLinkDiagram.isAlternatingShadingSubset_false_iff_of_isKnotDiagram`,
  `PlanarLinkDiagram.isAlternatingShadingSubset_true_iff_of_isKnotDiagram`: knot-diagram
  specialization for `1 ≤ n` crossings, together with `exists_counterexample_cor4_5_zero`
  exhibiting the `n = 0` crossingless unknot loop counterexample.
* `trefoilShading`, `trefoilPlanarDiagram_isCheckerboardShading`,
  `trefoilPlanarDiagram_isAlternatingShadingSubset_true`,
  `trefoilPlanarDiagram_isAlternatingSignDiagram`: benchmark verification on the right-handed
  trefoil diagram.

## Source correspondence

* `region_select2.tex`:
  * Checkerboard shading existence on planar link diagrams: `IsCheckerboardShading`,
    `exists_isCheckerboardShading`.
  * Alternating subsets and alternating sign diagrams: `IsAlternatingSigning`,
    `IsAlternatingShadingSubset`, `IsAlternatingSignDiagram`.
  * Even boundary characterization for alternating subsets:
    `isAlternatingShadingSubset_false_iff_even_boundary`,
    `isAlternatingShadingSubset_true_iff_even_boundary`.
  * Knot-diagram boundary degree specialization: `regionIncidentEdges`,
    `isAlternatingShadingSubset_false_iff_of_isKnotDiagram`,
    `isAlternatingShadingSubset_true_iff_of_isKnotDiagram`.

## Formalization Notes

* The `0`-crossing unknot (`PlanarLinkDiagram.ofLoops 1`, `IsKnotDiagram`) admits a checkerboard
  shading whose unshaded subset is vacuously alternating while its single shaded region has
  incident edge count `1` (odd), showing that the knot-diagram edge-count characterization
  requires at least one crossing (`exists_counterexample_cor4_5_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2205_03200

open Equiv Equiv.Perm Finset TauCeti

namespace PlanarLinkDiagram

/-! ### Private tree-gluing and monodromy-orbit helpers -/

section PrivateHelpers

private theorem subtypePerm_zpow_val {X : Type*} {P : X → Prop} (σ : Perm X)
    (hP : ∀ x, P (σ x) ↔ P x) (m : ℤ) (z : Subtype P) :
    ((σ.subtypePerm hP ^ m) z).1 = (σ ^ m) z.1 := by
  induction m using Int.induction_on generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, zpow_add, zpow_one, Perm.mul_apply]; exact ih _
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_add, zpow_neg_one,
      Perm.mul_apply, ih]
    exact congrArg (σ ^ (-k : ℤ)) (σ.injective (by
      change ((σ.subtypePerm hP) ((σ.subtypePerm hP)⁻¹ z)).1 = σ (σ⁻¹ z.1); simp))

private noncomputable def faceRep {n : ℕ} (D : PDCode n) (f : D.Face) : Fin (4 * n) :=
  (D.face_surjective f).choose
private theorem face_faceRep {n : ℕ} (D : PDCode n) (f : D.Face) : D.face (faceRep D f) = f :=
  (D.face_surjective f).choose_spec

private def walkParity {V : Type*} {G : SimpleGraph V} (val : Sym2 V → Bool) :
    ∀ {u v : V}, G.Walk u v → Bool
  | _, _, .nil => false
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ p => Bool.xor (val s(u, w)) (walkParity val p)

private theorem walkParity_nil {V : Type*} {G : SimpleGraph V} (val : Sym2 V → Bool) (u : V) :
    walkParity val (.nil : G.Walk u u) = false := rfl
private theorem walkParity_cons {V : Type*} {G : SimpleGraph V} (val : Sym2 V → Bool)
    {u v w : V} (hadj : G.Adj u v) (p : G.Walk v w) :
    walkParity val (.cons hadj p) = Bool.xor (val s(u, v)) (walkParity val p) := rfl

private theorem walkParity_append {V : Type*} {G : SimpleGraph V} (val : Sym2 V → Bool)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkParity val (p.append q) = Bool.xor (walkParity val p) (walkParity val q) := by
  induction p with | nil => simp [walkParity] | cons _ _ ih =>
    rw [SimpleGraph.Walk.cons_append, walkParity_cons, walkParity_cons, ih, Bool.xor_assoc]

private theorem walkParity_reverse {V : Type*} {G : SimpleGraph V} (val : Sym2 V → Bool)
    {u v : V} (p : G.Walk u v) : walkParity val p.reverse = walkParity val p := by
  induction p with | nil => rfl | @cons u v w hadj p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkParity_append, ih, walkParity_cons, walkParity_nil,
      Bool.xor_false, Sym2.eq_swap, Bool.xor_comm, walkParity_cons]

private theorem walkParity_closed_eq_false {V : Type*} {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (val : Sym2 V → Bool) {u : V} (c : G.Walk u u) : walkParity val c = false := by
  induction hm : c.length using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    subst hm; cases c with | nil => rfl | @cons _ v _ hadj p =>
    classical
    by_cases hp : p.IsPath
    · by_cases he : s(u, v) ∈ p.edges
      · have hlen := hp.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
        cases p with | nil => simp at hlen | @cons _ w _ hadj2 q => cases q with
        | nil =>
          rw [walkParity_cons, walkParity_cons, walkParity_nil, Bool.xor_false, Sym2.eq_swap]
          exact Bool.xor_self _
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlen; omega
      · exact absurd ((SimpleGraph.Walk.cons_isCycle_iff p hadj).mpr ⟨hp, he⟩) (hAcyc _)
    · have hp' : ¬ ∀ (w : V) (q : G.Walk w w), q.IsSubwalk p → q.Nil :=
        mt SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil.mpr hp
      push Not at hp'; obtain ⟨w, q, ⟨ru, rv, rfl⟩, hq_nil⟩ := hp'
      have hq_pos := SimpleGraph.Walk.not_nil_iff_lt_length.mp hq_nil
      let c' : G.Walk u u := .cons hadj (ru.append rv)
      simpa [c', walkParity_cons, walkParity_append, ih q.length (by
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]; omega) q rfl]
        using ih c'.length (by
          simp only [c', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]
          omega) c' rfl

private theorem exists_treeGluing {n : ℕ} (L : PlanarLinkDiagram n)
    (localVal : LocalFace L.code → Bool) :
    ∃ (globalReg : L.Region → Bool) (flipComp : DiagramComponent L.code → Bool),
      ∀ lf : LocalFace L.code, globalReg (L.regionOfLocal lf) =
        Bool.xor (flipComp (localFaceComponent L.code lf)) (localVal lf) := by
  classical
  let V := DiagramComponent L.code ⊕ L.Region
  let edgeVal (e : Sym2 V) : Bool := if h : ∃ lf : LocalFace L.code,
      s(Sum.inl (localFaceComponent L.code lf), Sum.inr (L.regionOfLocal lf)) = e
    then localVal h.choose else false
  have hedgeVal (lf : LocalFace L.code) :
      edgeVal s(Sum.inl (localFaceComponent L.code lf), Sum.inr (L.regionOfLocal lf)) =
        localVal lf := by
    have hex : ∃ lf' : LocalFace L.code,
        s(Sum.inl (localFaceComponent L.code lf'), Sum.inr (L.regionOfLocal lf')) =
          s(Sum.inl (localFaceComponent L.code lf), Sum.inr (L.regionOfLocal lf)) := ⟨lf, rfl⟩
    dsimp only [edgeVal]; split_ifs with h'; swap; · exact absurd hex h'
    rcases Sym2.eq_iff.mp h'.choose_spec with ⟨hc, hr⟩ | ⟨hc, _⟩
    · rw [L.injective_on_component h'.choose lf (Sum.inl.inj hc) (Sum.inr.inj hr)]
    · exact absurd hc Sum.inl_ne_inr
  let u₀ : V := Sum.inr L.nonempty_region.some
  let walkTo (u : V) : L.regionComponentGraph.Walk u₀ u :=
    (L.isTree_regionComponentGraph.connected u₀ u).some
  let pot (u : V) : Bool := walkParity edgeVal (walkTo u)
  refine ⟨fun r ↦ pot (.inr r), fun c ↦ pot (.inl c), fun lf ↦ ?_⟩
  let u : V := .inl (localFaceComponent L.code lf); let v : V := .inr (L.regionOfLocal lf)
  have hadj : L.regionComponentGraph.Adj u v := ⟨lf, rfl, rfl⟩
  have h0 := walkParity_closed_eq_false L.isTree_regionComponentGraph.isAcyclic edgeVal
    (((walkTo u).concat hadj).append (walkTo v).reverse)
  have happ := walkParity_append edgeVal ((walkTo u).concat hadj) (walkTo v).reverse
  have h0' := happ.symm.trans h0
  rw [SimpleGraph.Walk.concat_eq_append, walkParity_append, walkParity_cons, walkParity_nil,
    Bool.xor_false, walkParity_reverse, hedgeVal lf] at h0'
  change pot v = Bool.xor (pot u) (localVal lf)
  change Bool.xor (Bool.xor (pot u) (localVal lf)) (pot v) = false at h0'
  generalize pot u = a at h0' ⊢; generalize pot v = b at h0' ⊢
  generalize localVal lf = c at h0' ⊢; cases a <;> cases b <;> cases c <;> simp_all

private def monoMk {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    D.toPermutationTriple.MonodromyOrbit :=
  Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n))) h

private theorem monoMk_mem {n : ℕ} (D : PDCode n) {g : Perm (Fin (4 * n))}
    (hg : g ∈ D.toPermutationTriple.monodromyGroup) (h : Fin (4 * n)) :
    monoMk D (g h) = monoMk D h := Quotient.sound ⟨⟨g, hg⟩, rfl⟩
private theorem monoMk_crossingRotation {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    monoMk D (D.crossingRotation h) = monoMk D h :=
  monoMk_mem D D.crossingRotation_mem_monodromyGroup h
private theorem monoMk_crossingTurn {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    monoMk D (D.crossingTurn h) = monoMk D h := by
  rw [← D.crossingRotation_sq, sq, Perm.mul_apply, monoMk_crossingRotation, monoMk_crossingRotation]
private theorem monoMk_edgePair {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    monoMk D (D.edgePair.val h) = monoMk D h := monoMk_mem D D.edgePair_mem_monodromyGroup h
private theorem monoMk_facePerm {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    monoMk D (D.facePerm h) = monoMk D h := monoMk_mem D D.facePerm_mem_monodromyGroup h
private theorem monoMk_crossing {n : ℕ} (D : PDCode n) (v : Fin n) (s : Fin 4) :
    monoMk D (D.crossing v s) = monoMk D (D.crossing v 0) := by
  obtain ⟨k, hk⟩ := (D.crossingIndex_eq_iff_sameCycle_crossingRotation
    (D.crossing v 0) (D.crossing v s)).mp (by simp)
  rw [← hk]; exact monoMk_mem D (zpow_mem D.crossingRotation_mem_monodromyGroup k) _
private theorem monoMk_crossingIndex_zero {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    monoMk D (D.crossing (D.crossingIndex h) 0) = monoMk D h := by
  conv_rhs => rw [← D.crossing_crossingIndex_slotIndex h]
  exact (monoMk_crossing D (D.crossingIndex h) (D.slotIndex h)).symm

private abbrev OrbitCrossings {n : ℕ} (D : PDCode n) (o : D.toPermutationTriple.MonodromyOrbit) :
    Type := {v : Fin n // monoMk D (D.crossing v 0) = o}
private abbrev OrbitHalfEdges {n : ℕ} (D : PDCode n) (o : D.toPermutationTriple.MonodromyOrbit) :
    Type := {h : Fin (4 * n) // monoMk D h = o}
private noncomputable def orbitCrossingsEquiv {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    OrbitCrossings D o ≃ Fin (Fintype.card (OrbitCrossings D o)) := Fintype.equivFin _
private def orbitHalfEdgesProdEquiv {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    OrbitHalfEdges D o ≃ OrbitCrossings D o × Fin 4 where
  toFun h := (⟨D.crossingIndex h.1, (monoMk_crossingIndex_zero D h.1).trans h.2⟩, D.slotIndex h.1)
  invFun p := ⟨D.crossing p.1.1 p.2, (monoMk_crossing D p.1.1 p.2).trans p.1.2⟩
  left_inv h := Subtype.ext (D.crossing_crossingIndex_slotIndex h.1)
  right_inv p := Prod.ext (Subtype.ext (by simp)) (by simp)
private noncomputable def orbitHalfEdgesEquiv {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    OrbitHalfEdges D o ≃ Fin (4 * Fintype.card (OrbitCrossings D o)) :=
  (orbitHalfEdgesProdEquiv D o).trans (((orbitCrossingsEquiv D o).prodCongr (Equiv.refl _)).trans
    (PDCode.crossingSlotEquiv (Fintype.card (OrbitCrossings D o))))
private theorem orbitHalfEdgesEquiv_crossing {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit]
    (v : OrbitCrossings D o) (s : Fin 4) :
    orbitHalfEdgesEquiv D o ⟨D.crossing v.1 s, (monoMk_crossing D v.1 s).trans v.2⟩ =
      PDCode.crossingSlotEquiv (Fintype.card (OrbitCrossings D o))
        (orbitCrossingsEquiv D o v, s) := by simp [orbitHalfEdgesEquiv, orbitHalfEdgesProdEquiv]
private theorem card_orbitCrossings_pos {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    0 < Fintype.card (OrbitCrossings D o) := by
  obtain ⟨h, rfl⟩ := Quotient.mk_surjective o
  exact @Fintype.card_pos _ _ ⟨⟨D.crossingIndex h, monoMk_crossingIndex_zero D h⟩⟩
private theorem card_orbitHalfEdges {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    Fintype.card (OrbitHalfEdges D o) = 4 * Fintype.card (OrbitCrossings D o) := by
  simpa using Fintype.card_congr (orbitHalfEdgesEquiv D o)

private noncomputable def orbitCode {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    PDCode (Fintype.card (OrbitCrossings D o)) where
  halfEdge := 1
  edgePair := PerfectMatching.congr (orbitHalfEdgesEquiv D o)
    (PerfectMatching.mk (D.edgePair.val.subtypePerm fun h ↦ by simp [monoMk_edgePair])
      (fun ⟨h, _⟩ ↦ Subtype.ext (D.edgePair.apply_apply h))
      (fun ⟨h, _⟩ heq ↦ D.edgePair.apply_ne h (congrArg Subtype.val heq)))
  crossinglessComponentCount := 0
  overPair := fun _ ↦ false

private theorem orbitCode_edgePair_val {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    (orbitCode D o).edgePair.val = (orbitHalfEdgesEquiv D o).permCongr
      (D.edgePair.val.subtypePerm fun h ↦ by simp [monoMk_edgePair]) := by
  dsimp [orbitCode]; rw [PerfectMatching.congr_val, PerfectMatching.val_mk]

private theorem orbitCode_crossingRotation {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    (orbitCode D o).crossingRotation = (orbitHalfEdgesEquiv D o).permCongr
      (D.crossingRotation.subtypePerm fun h ↦ by simp [monoMk_crossingRotation]) := by
  let n_o := Fintype.card (OrbitCrossings D o); ext1 x
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n_o).surjective x
  rw [show (orbitCode D o).crossingRotation (PDCode.crossingSlotEquiv n_o (i, s)) =
      PDCode.crossingSlotEquiv n_o (i, s + 1) by
    simpa [orbitCode, PDCode.crossing_apply] using (orbitCode D o).crossingRotation_crossing i s,
    Equiv.permCongr_apply, Perm.subtypePerm_apply,
    show (orbitHalfEdgesEquiv D o).symm (PDCode.crossingSlotEquiv n_o (i, s)) =
      ⟨D.crossing ((orbitCrossingsEquiv D o).symm i).1 s,
        (monoMk_crossing D _ s).trans ((orbitCrossingsEquiv D o).symm i).2⟩ from
      Subtype.ext (by dsimp only [n_o]; simp [orbitHalfEdgesEquiv, orbitHalfEdgesProdEquiv])]
  have h2 := orbitHalfEdgesEquiv_crossing D o ((orbitCrossingsEquiv D o).symm i) (s + 1)
  simp only [Equiv.apply_symm_apply] at h2; rw [← h2]; apply congrArg (orbitHalfEdgesEquiv D o)
  exact Subtype.ext (D.crossingRotation_apply_crossing _ s).symm

private theorem orbitCode_facePerm {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    (orbitCode D o).facePerm = (orbitHalfEdgesEquiv D o).permCongr
      (D.facePerm.subtypePerm fun h ↦ by simp [monoMk_facePerm]) := by
  rw [PDCode.facePerm_def, orbitCode_edgePair_val, orbitCode_crossingRotation, ← permCongr_mul]
  congr 1; apply Equiv.ext; rintro ⟨h, hh⟩; apply Subtype.ext
  change (D.edgePair.val * D.crossingRotation) h = D.facePerm h; rw [PDCode.facePerm_apply]; rfl

private theorem orbitCode_isPretransitive {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    MulAction.IsPretransitive
      (Subgroup.closure {(orbitCode D o).crossingRotation, (orbitCode D o).edgePair.val})
      (Fin (4 * Fintype.card (OrbitCrossings D o))) := by
  let H_o := Subgroup.closure {(orbitCode D o).crossingRotation, (orbitCode D o).edgePair.val}
  have hmem_sub (g : Perm (Fin (4 * n))) (hg : g ∈ D.toPermutationTriple.monodromyGroup) :
      ∃ g' ∈ H_o, ∀ h : OrbitHalfEdges D o,
        ((orbitHalfEdgesEquiv D o).symm (g' (orbitHalfEdgesEquiv D o h))).1 = g h.1 := by
    rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
      PDCode.toPermutationTriple_σ1] at hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl
      · refine ⟨(orbitCode D o).crossingRotation, Subgroup.subset_closure (by simp), fun h ↦ ?_⟩
        rw [orbitCode_crossingRotation, permCongr_apply, symm_apply_apply, symm_apply_apply]; rfl
      · refine ⟨(orbitCode D o).edgePair.val, Subgroup.subset_closure (by simp), fun h ↦ ?_⟩
        rw [orbitCode_edgePair_val, permCongr_apply, symm_apply_apply, symm_apply_apply]; rfl
    | one => exact ⟨1, one_mem _, fun h ↦ by simp⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨a', ha', hfa⟩ := iha; obtain ⟨b', hb', hfb⟩ := ihb
      refine ⟨a' * b', mul_mem ha' hb', fun h ↦ ?_⟩
      let hb_orb := (orbitHalfEdgesEquiv D o).symm (b' (orbitHalfEdgesEquiv D o h))
      rw [Perm.mul_apply, show b' (orbitHalfEdgesEquiv D o h) = orbitHalfEdgesEquiv D o hb_orb
        from (Equiv.apply_symm_apply _ _).symm, hfa hb_orb, show hb_orb.1 = b h.1 from hfb h]
      rfl
    | inv a _ iha =>
      obtain ⟨a', ha', hfa⟩ := iha; refine ⟨a'⁻¹, inv_mem ha', fun h ↦ ?_⟩
      let ha_orb := (orbitHalfEdgesEquiv D o).symm (a'⁻¹ (orbitHalfEdgesEquiv D o h))
      have h1 := hfa ha_orb
      rw [show a' (orbitHalfEdgesEquiv D o ha_orb) = orbitHalfEdgesEquiv D o h by simp [ha_orb],
        symm_apply_apply] at h1
      rw [h1]; exact (Equiv.symm_apply_apply a ha_orb.1).symm
  refine ⟨fun x y ↦ ?_⟩
  let hx := (orbitHalfEdgesEquiv D o).symm x; let hy := (orbitHalfEdgesEquiv D o).symm y
  obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact (hy.2.trans hx.2.symm)
  obtain ⟨g', hg', hfg⟩ := hmem_sub g hg; refine ⟨⟨g', hg'⟩, ?_⟩
  apply (orbitHalfEdgesEquiv D o).symm.injective; apply Subtype.ext
  rw [Subgroup.smul_def, Perm.smul_def, show x = orbitHalfEdgesEquiv D o hx from
    ((orbitHalfEdgesEquiv D o).apply_symm_apply x).symm, hfg hx]
  exact hgx

private theorem orbitCode_isConnected {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    (orbitCode D o).toPermutationTriple.IsConnected := by
  refine PermutationTriple.isConnected_iff.mpr ⟨by have := card_orbitCrossings_pos D o; omega, ?_⟩
  rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
    PDCode.toPermutationTriple_σ1]
  exact orbitCode_isPretransitive D o

private theorem sum_card_orbitCrossings {n : ℕ} (D : PDCode n)
    [DecidableEq D.toPermutationTriple.MonodromyOrbit]
    [Fintype D.toPermutationTriple.MonodromyOrbit] :
    ∑ o : D.toPermutationTriple.MonodromyOrbit, Fintype.card (OrbitCrossings D o) = n := by
  let e : (Σ o : D.toPermutationTriple.MonodromyOrbit, OrbitCrossings D o) ≃ Fin n :=
    { toFun p := p.2.1
      invFun v := ⟨monoMk D (D.crossing v 0), ⟨v, rfl⟩⟩
      left_inv p := by rcases p with ⟨o, ⟨v, hv⟩⟩; subst hv; rfl
      right_inv _ := rfl }
  have hc := Fintype.card_congr e; rw [Fintype.card_sigma, Fintype.card_fin] at hc; exact hc

private theorem sum_faceCount_orbitCode {n : ℕ} (D : PDCode n)
    [DecidableEq D.toPermutationTriple.MonodromyOrbit]
    [Fintype D.toPermutationTriple.MonodromyOrbit] :
    ∑ o : D.toPermutationTriple.MonodromyOrbit, (orbitCode D o).faceCount = D.faceCount := by
  classical
  let f_sub (o : D.toPermutationTriple.MonodromyOrbit) : Perm (OrbitHalfEdges D o) :=
    D.facePerm.subtypePerm fun h ↦ by simp [monoMk_facePerm]
  have hsc_sub (o : D.toPermutationTriple.MonodromyOrbit) (x y : OrbitHalfEdges D o) :
      (f_sub o).SameCycle x y ↔ D.facePerm.SameCycle x.1 y.1 :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, by have hz := congrArg Subtype.val hk; rwa [subtypePerm_zpow_val] at hz⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext (by rw [subtypePerm_zpow_val]; exact hk)⟩⟩
  have hsigma : ∀ (o₁ o₂ : D.toPermutationTriple.MonodromyOrbit) (_ : o₁ = o₂)
      (a : OrbitHalfEdges D o₁) (b : OrbitHalfEdges D o₂), D.facePerm.SameCycle a.1 b.1 →
      (⟨o₁, Quotient.mk (SameCycle.setoid (f_sub o₁)) a⟩ :
        Σ o, Quotient (SameCycle.setoid (f_sub o))) = ⟨o₂, Quotient.mk _ b⟩ := by
    rintro o₁ o₂ rfl a b hab
    exact congrArg (Sigma.mk o₁) (Quotient.sound ((hsc_sub o₁ a b).mpr hab))
  let e : (Σ o : D.toPermutationTriple.MonodromyOrbit,
      Quotient (SameCycle.setoid (f_sub o))) ≃ D.Face :=
    { toFun p := Quotient.liftOn p.2 (fun x ↦ D.face x.1) fun a b hab ↦
        D.face_eq_face_iff.mpr ((hsc_sub p.1 a b).mp hab)
      invFun f := ⟨monoMk D (faceRep D f), Quotient.mk _ ⟨faceRep D f, rfl⟩⟩
      left_inv p := by
        rcases p with ⟨o, q⟩; induction q using Quotient.inductionOn with | _ x =>
          obtain ⟨k, hk⟩ := D.face_eq_face_iff.mp (face_faceRep D (D.face x.1)).symm
          have hmo : monoMk D (faceRep D (D.face x.1)) = o := by
            rw [← hk, monoMk_mem D (zpow_mem D.facePerm_mem_monodromyGroup k) x.1]; exact x.2
          exact hsigma _ o hmo ⟨_, rfl⟩ x ⟨-k, by
            rw [← hk, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩
      right_inv f := face_faceRep D f }
  have hc := Fintype.card_congr e; rw [Fintype.card_sigma] at hc
  simp only [PDCode.card_face_eq_faceCount] at hc; rw [← hc]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [PDCode.faceCount_def, orbitCode_facePerm, Equiv.orbitCount_permCongr, orbitCount_def,
    Nat.card_eq_fintype_card]

private theorem isPlanar_orbitCode {n : ℕ} {D : PDCode n} (hPlanar : D.IsPlanar)
    (o : D.toPermutationTriple.MonodromyOrbit) [DecidableEq D.toPermutationTriple.MonodromyOrbit] :
    (orbitCode D o).IsPlanar := by
  classical
  have hle : ∀ o' : D.toPermutationTriple.MonodromyOrbit,
      (orbitCode D o').faceCount ≤ Fintype.card (OrbitCrossings D o') + 2 := fun o' ↦ by
    have hb := (orbitCode D o').faceCount_le
    have := (orbitCode_isConnected D o').isPretransitive; have hpos := card_orbitCrossings_pos D o'
    have : Nonempty (Fin (4 * Fintype.card (OrbitCrossings D o'))) := ⟨⟨0, by omega⟩⟩
    rw [TauCeti.MulAction.card_orbitRelQuotient_eq_one] at hb; omega
  have hsum_eq : ∑ o' : D.toPermutationTriple.MonodromyOrbit, (orbitCode D o').faceCount =
      ∑ o' : D.toPermutationTriple.MonodromyOrbit, (Fintype.card (OrbitCrossings D o') + 2) := by
    rw [sum_faceCount_orbitCode, (D.isPlanar_iff_faceCount_eq).mp hPlanar, Finset.sum_add_distrib,
      sum_card_orbitCrossings, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      Nat.card_eq_fintype_card]
  exact (PDCode.isPlanar_iff_faceCount_eq_of_isConnected (orbitCode_isConnected D o)).mpr
    ((Finset.sum_eq_sum_iff_of_le (fun o' _ ↦ hle o')).mp hsum_eq o (Finset.mem_univ o))

end PrivateHelpers

/-! ### Checkerboard shadings -/

/-- A Boolean coloring `shaded : L.Region → Bool` is a **checkerboard shading** of `L` when every
pair of adjacent regions receives opposite colors. -/
def IsCheckerboardShading {n : ℕ} (L : PlanarLinkDiagram n) (shaded : L.Region → Bool) : Prop :=
  ∀ ⦃r₁ r₂ : L.Region⦄, L.RegionAdj r₁ r₂ → shaded r₁ ≠ shaded r₂

theorem isCheckerboardShading_def {n : ℕ} (L : PlanarLinkDiagram n) (shaded : L.Region → Bool) :
    L.IsCheckerboardShading shaded =
      (∀ ⦃r₁ r₂ : L.Region⦄, L.RegionAdj r₁ r₂ → shaded r₁ ≠ shaded r₂) := rfl

@[grind =]
theorem isCheckerboardShading_iff {n : ℕ} {L : PlanarLinkDiagram n} {shaded : L.Region → Bool} :
    L.IsCheckerboardShading shaded ↔
      ∀ ⦃r₁ r₂ : L.Region⦄, L.RegionAdj r₁ r₂ → shaded r₁ ≠ shaded r₂ := Iff.rfl

namespace IsCheckerboardShading

theorem ne_of_adj {n : ℕ} {L : PlanarLinkDiagram n} {shaded : L.Region → Bool}
    (h : L.IsCheckerboardShading shaded) {r₁ r₂ : L.Region} (hadj : L.RegionAdj r₁ r₂) :
    shaded r₁ ≠ shaded r₂ := h hadj

theorem eq_not_of_adj {n : ℕ} {L : PlanarLinkDiagram n} {shaded : L.Region → Bool}
    (h : L.IsCheckerboardShading shaded) {r₁ r₂ : L.Region} (hadj : L.RegionAdj r₁ r₂) :
    shaded r₂ = !shaded r₁ := by
  have hne := h hadj; cases h1 : shaded r₁ <;> cases h2 : shaded r₂ <;> simp_all

theorem flip {n : ℕ} {L : PlanarLinkDiagram n} {shaded : L.Region → Bool}
    (h : L.IsCheckerboardShading shaded) : L.IsCheckerboardShading (fun r ↦ !shaded r) := by
  intro r₁ r₂ hadj heq; exact h hadj (by cases h1 : shaded r₁ <;> cases h2 : shaded r₂ <;> simp_all)

theorem cornerRegion_succ {n : ℕ} {L : PlanarLinkDiagram n} {shaded : L.Region → Bool}
    (h : L.IsCheckerboardShading shaded) (v : Fin n) (s : Fin 4) :
    shaded (L.cornerRegion v (s + 1)) = !shaded (L.cornerRegion v s) :=
  h.eq_not_of_adj (L.regionAdj_cornerRegion_succ v s)

theorem cornerRegion_add_two {n : ℕ} {L : PlanarLinkDiagram n} {shaded : L.Region → Bool}
    (h : L.IsCheckerboardShading shaded) (v : Fin n) (s : Fin 4) :
    shaded (L.cornerRegion v (s + 2)) = shaded (L.cornerRegion v s) := by
  rw [show s + 2 = s + 1 + 1 by abel, h.cornerRegion_succ, h.cornerRegion_succ, Bool.not_not]

theorem not_regionAdj_cornerRegion_add_two {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (h : L.IsCheckerboardShading shaded) (v : Fin n) (s : Fin 4) :
    ¬ L.RegionAdj (L.cornerRegion v s) (L.cornerRegion v (s + 2)) :=
  fun hadj ↦ h hadj (h.cornerRegion_add_two v s).symm

end IsCheckerboardShading

/-- Every planar link diagram admits a checkerboard shading of its regions. -/
theorem exists_isCheckerboardShading {n : ℕ} (L : PlanarLinkDiagram n) :
    ∃ shaded : L.Region → Bool, L.IsCheckerboardShading shaded := by
  classical
  let D := L.code
  choose χ hχ_face hχ_edge using fun o ↦
    (orbitCode D o).exists_checkerboardColoring (isPlanar_orbitCode L.isPlanar o)
      (orbitCode_isPretransitive D o)
  have hχ_congr : ∀ (o₁ o₂ : D.toPermutationTriple.MonodromyOrbit) (_ : o₁ = o₂)
      (x : Fin (4 * n)) (hx₁ : monoMk D x = o₁) (hx₂ : monoMk D x = o₂),
      χ o₁ (orbitHalfEdgesEquiv D o₁ ⟨x, hx₁⟩) = χ o₂ (orbitHalfEdgesEquiv D o₂ ⟨x, hx₂⟩) := by
    rintro o₁ o₂ rfl x hx₁ hx₂; rfl
  let localVal : LocalFace D → Bool
    | .inl f => let h := faceRep D f
        decide (χ (monoMk D h) (orbitHalfEdgesEquiv D (monoMk D h) ⟨h, rfl⟩) = 1)
    | .inr (_, b) => b
  have hlocal_face (h : Fin (4 * n)) : localVal (.inl (D.face h)) =
      decide (χ (monoMk D h) (orbitHalfEdgesEquiv D (monoMk D h) ⟨h, rfl⟩) = 1) := by
    let h' := faceRep D (D.face h)
    obtain ⟨k, hk⟩ := D.face_eq_face_iff.mp (face_faceRep D (D.face h)).symm
    have hmo : monoMk D h' = monoMk D h := by
      dsimp only [h']; rw [← hk]; exact monoMk_mem D (zpow_mem D.facePerm_mem_monodromyGroup k) h
    obtain ⟨m, hm⟩ := ((show (orbitCode D (monoMk D h)).facePerm.SameCycle
        (orbitHalfEdgesEquiv D (monoMk D h) ⟨h, rfl⟩)
        (orbitHalfEdgesEquiv D (monoMk D h) ⟨h', hmo⟩) by
      rw [orbitCode_facePerm, sameCycle_permCongr]
      exact ⟨k, Subtype.ext (by rw [subtypePerm_zpow_val]; exact hk)⟩)).exists_nat_pow_eq
    have hχm : ∀ (z : Fin (4 * Fintype.card (OrbitCrossings D (monoMk D h)))) (j : ℕ),
        χ (monoMk D h) (((orbitCode D (monoMk D h)).facePerm ^ j) z) = χ (monoMk D h) z := by
      intro z j; induction j generalizing z with
      | zero => rfl | succ k ih => rw [pow_succ, Perm.mul_apply, ih, hχ_face]
    have hval := hχm (orbitHalfEdgesEquiv D (monoMk D h) ⟨h, rfl⟩) m
    rw [hm] at hval; dsimp only [localVal]; rw [hχ_congr _ _ hmo h' rfl hmo, hval]
  have hlocal_edge (h : Fin (4 * n)) :
      localVal (.inl (D.face (D.edgePair.val h))) = !(localVal (.inl (D.face h))) := by
    rw [hlocal_face, hlocal_face]
    have hmo : monoMk D (D.edgePair.val h) = monoMk D h := monoMk_edgePair D h
    have hep : (orbitCode D (monoMk D h)).edgePair.val
        (orbitHalfEdgesEquiv D (monoMk D h) ⟨h, rfl⟩) =
        orbitHalfEdgesEquiv D (monoMk D h) ⟨D.edgePair.val h, hmo⟩ := by
      rw [orbitCode_edgePair_val, permCongr_apply, symm_apply_apply]; rfl
    have hχe := hχ_edge (monoMk D h) (orbitHalfEdgesEquiv D (monoMk D h) ⟨h, rfl⟩)
    rw [hep] at hχe; rw [hχ_congr _ _ hmo (D.edgePair.val h) rfl hmo, hχe]
    generalize χ (monoMk D h) (orbitHalfEdgesEquiv D (monoMk D h) ⟨h, rfl⟩) = z
    fin_cases z <;> decide
  obtain ⟨shaded, flipComp, hglue⟩ := exists_treeGluing L localVal
  refine ⟨shaded, fun r₁ r₂ ⟨e, he⟩ ↦ ?_⟩; rcases e with e' | l
  · obtain ⟨h, rfl⟩ := D.edge_surjective e'; rw [edgeRegions_inl_edge, Sym2.eq_iff] at he
    have hcomp : localFaceComponent D (.inl (D.face h)) =
        localFaceComponent D (.inl (D.face (D.edgePair.val h))) := by
      simp only [localFaceComponent_inl_face, Sum.inl.injEq]; exact (monoMk_edgePair D h).symm
    have hg1 := hglue (.inl (D.face h)); have hg2 := hglue (.inl (D.face (D.edgePair.val h)))
    rw [← hcomp, hlocal_edge h] at hg2
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [hg1, hg2]
        cases flipComp (localFaceComponent D (.inl (D.face h))) <;>
          cases localVal (.inl (D.face h)) <;> decide
  · rw [edgeRegions_inr, Sym2.eq_iff] at he
    have hg1 := hglue (.inr (l, false)); have hg2 := hglue (.inr (l, true))
    simp only [localFaceComponent_inr] at hg1 hg2
    change shaded (L.regionOfLocal (.inr (l, false))) = Bool.xor (flipComp (.inr l)) false at hg1
    change shaded (L.regionOfLocal (.inr (l, true))) = Bool.xor (flipComp (.inr l)) true at hg2
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · rw [hg1, hg2]; cases flipComp (.inr l) <;> decide

/-! ### Alternating signings and alternating sign diagrams -/

/-- A `Bool`-valued signing `sign : L.Region → Bool` is an **alternating signing** of the
`target`-shaded regions (with `target = false` for unshaded regions and `target = true` for shaded
regions) when at every crossing the two opposite `target`-colored corner regions receive opposite
signs. -/
def IsAlternatingSigning {n : ℕ} (L : PlanarLinkDiagram n) (shaded : L.Region → Bool)
    (target : Bool) (sign : L.Region → Bool) : Prop :=
  ∀ (v : Fin n) (s : Fin 4), shaded (L.cornerRegion v s) = target →
    sign (L.cornerRegion v s) ≠ sign (L.cornerRegion v (s + 2))

theorem isAlternatingSigning_def {n : ℕ} (L : PlanarLinkDiagram n) (shaded : L.Region → Bool)
    (target : Bool) (sign : L.Region → Bool) : L.IsAlternatingSigning shaded target sign =
      (∀ (v : Fin n) (s : Fin 4), shaded (L.cornerRegion v s) = target →
        sign (L.cornerRegion v s) ≠ sign (L.cornerRegion v (s + 2))) := rfl

@[grind =]
theorem isAlternatingSigning_iff {n : ℕ} {L : PlanarLinkDiagram n} {shaded : L.Region → Bool}
    {target : Bool} {sign : L.Region → Bool} : L.IsAlternatingSigning shaded target sign ↔
      ∀ (v : Fin n) (s : Fin 4), shaded (L.cornerRegion v s) = target →
        sign (L.cornerRegion v s) ≠ sign (L.cornerRegion v (s + 2)) := Iff.rfl

/-- The `target`-shaded subset of regions of `L` is an **alternating subset of regions** when it
admits an alternating `+`/`-` signing. -/
def IsAlternatingShadingSubset {n : ℕ} (L : PlanarLinkDiagram n) (shaded : L.Region → Bool)
    (target : Bool) : Prop := ∃ sign : L.Region → Bool, L.IsAlternatingSigning shaded target sign

theorem isAlternatingShadingSubset_def {n : ℕ} (L : PlanarLinkDiagram n)
    (shaded : L.Region → Bool) (target : Bool) : L.IsAlternatingShadingSubset shaded target =
      ∃ sign : L.Region → Bool, L.IsAlternatingSigning shaded target sign := rfl

@[grind =]
theorem isAlternatingShadingSubset_iff {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} {target : Bool} : L.IsAlternatingShadingSubset shaded target ↔
      ∃ sign : L.Region → Bool, L.IsAlternatingSigning shaded target sign := Iff.rfl

/-- A planar link diagram is an **alternating sign diagram** when it admits a checkerboard shading
in which either the unshaded (`target = false`) or shaded (`target = true`) subset of regions is
alternating. -/
def IsAlternatingSignDiagram {n : ℕ} (L : PlanarLinkDiagram n) : Prop :=
  ∃ (shaded : L.Region → Bool) (target : Bool),
    L.IsCheckerboardShading shaded ∧ L.IsAlternatingShadingSubset shaded target

theorem isAlternatingSignDiagram_def {n : ℕ} (L : PlanarLinkDiagram n) :
    L.IsAlternatingSignDiagram = ∃ (shaded : L.Region → Bool) (target : Bool),
      L.IsCheckerboardShading shaded ∧ L.IsAlternatingShadingSubset shaded target := rfl

@[grind =]
theorem isAlternatingSignDiagram_iff {n : ℕ} {L : PlanarLinkDiagram n} :
    L.IsAlternatingSignDiagram ↔ ∃ (shaded : L.Region → Bool) (target : Bool),
      L.IsCheckerboardShading shaded ∧ L.IsAlternatingShadingSubset shaded target := Iff.rfl

theorem isAlternatingSigning_flip_iff {n : ℕ} (L : PlanarLinkDiagram n)
    (shaded : L.Region → Bool) (target : Bool) (sign : L.Region → Bool) :
    L.IsAlternatingSigning (fun r ↦ !shaded r) (!target) sign ↔
      L.IsAlternatingSigning shaded target sign := by
  simp only [isAlternatingSigning_iff]; constructor <;> intro h v s hs
  · exact h v s (by rw [hs])
  · exact h v s (by cases target <;> cases h1 : shaded (L.cornerRegion v s) <;> simp_all)

theorem isAlternatingShadingSubset_flip_iff {n : ℕ} (L : PlanarLinkDiagram n)
    (shaded : L.Region → Bool) (target : Bool) :
    L.IsAlternatingShadingSubset (fun r ↦ !shaded r) (!target) ↔
      L.IsAlternatingShadingSubset shaded target := by
  simp only [isAlternatingShadingSubset_iff, isAlternatingSigning_flip_iff]

/-! ### Boundary-degree characterization for alternating subsets -/

section AlternatingBoundaryCharacterization

private theorem fin4_add_three_add_one (t : Fin 4) : t + 3 + 1 = t := by fin_cases t <;> decide
private theorem fin4_add_one_add_two (t : Fin 4) : t + 1 + 2 = t + 3 := by fin_cases t <;> decide
private theorem fin4_add_two_add_one (t : Fin 4) : t + 2 + 1 = t + 3 := by fin_cases t <;> decide
private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
private theorem zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  fin_cases x <;> fin_cases y <;> decide
private theorem zmod2_eq_add_one_of_sub_add_one_eq_zero {a b : ZMod 2}
    (h : a - b + 1 = 0) : a = b + 1 := by
  fin_cases a <;> fin_cases b <;> first | exact rfl | exact absurd (congrArg ZMod.val h) (by decide)
private theorem zmod2_of_even {m : ℕ} (hm : Even m) : (m : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := hm; rw [Nat.cast_add, zmod2_add_self]

private theorem two_mul_orbitCount_add_card_support {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (hσ : Function.Involutive σ) :
    2 * orbitCount σ + σ.support.card = 2 * Fintype.card X := by
  have hct := σ.cycleType_of_pow_prime_eq_one (Equiv.ext fun x ↦ by simp [sq, hσ x] : σ ^ 2 = 1)
  have hsum := σ.sum_cycleType; rw [hct, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hle : σ.support.card ≤ Fintype.card X := σ.support.card_le_univ
  rw [σ.orbitCount_eq_card_parts_partition, σ.card_parts_partition, hct, Multiset.card_replicate]
  omega

private theorem even_card_face_of_isAlternatingShadingSubset_false {n : ℕ}
    {L : PlanarLinkDiagram n} {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded)
    (hAlt : L.IsAlternatingShadingSubset shaded false) (f : L.code.Face)
    (hf : shaded (L.regionOfLocal (.inl f)) = true) :
    Even (Fintype.card {h : Fin (4 * n) // L.code.face h = f}) := by
  classical
  obtain ⟨sign, hSign⟩ := hAlt; let D := L.code
  let u (h : Fin (4 * n)) : L.Region := L.regionOfLocal (.inl (D.face (D.crossingRotation h)))
  have hu_unshaded (h : {h : Fin (4 * n) // D.face h = f}) : shaded (u h.1) = false := by
    let v := D.crossingIndex h.1; let s := D.slotIndex h.1
    have hcr : D.crossing v s = h.1 := D.crossing_crossingIndex_slotIndex h.1
    have hu_eq : u h.1 = L.cornerRegion v (s + 1) := by
      dsimp only [u]; rw [← hcr, D.crossingRotation_apply_crossing, cornerRegion_def]
    have hf_eq : L.regionOfLocal (.inl f) = L.cornerRegion v s := by
      rw [← h.2, ← hcr, cornerRegion_def]
    rw [hu_eq, hSh.cornerRegion_succ, ← hf_eq, hf]; rfl
  have hu_flip (h : {h : Fin (4 * n) // D.face h = f}) :
      sign (u (D.facePerm h.1)) = !sign (u h.1) := by
    let h' := D.facePerm h.1; let w := D.crossingIndex h'; let t := D.slotIndex h'
    have hh' : D.crossing w t = h' := D.crossing_crossingIndex_slotIndex h'
    have hfp1 : u h' = L.cornerRegion w (t + 1) := by
      dsimp only [u]; rw [← hh', D.crossingRotation_apply_crossing, cornerRegion_def]
    have hfp3 : u h.1 = L.cornerRegion w (t + 3) := by
      have hstep : D.facePerm (D.crossing w (t + 3)) = D.crossingRotation h.1 := by
        rw [PDCode.facePerm_apply, D.crossingRotation_apply_crossing, fin4_add_three_add_one, hh']
        dsimp only [h']; rw [PDCode.facePerm_apply, D.edgePair.apply_apply]
      dsimp only [u]; rw [← hstep, D.face_facePerm, cornerRegion_def]
    have hsh : shaded (L.cornerRegion w (t + 1)) = false := by
      rw [← hfp1]; exact hu_unshaded ⟨h', (D.face_facePerm h.1).trans h.2⟩
    have hne := hSign w (t + 1) hsh; rw [fin4_add_one_add_two, ← hfp1, ← hfp3] at hne
    cases h1 : sign (u h') <;> cases h2 : sign (u h.1) <;> simp_all
  have hfp_inv (x : Fin (4 * n)) : D.facePerm (D.facePerm⁻¹ x) = x := by simp
  let F := {h : Fin (4 * n) // D.face h = f}
  let e : {h : F // sign (u h.1) = true} ≃ {h : F // sign (u h.1) = false} :=
    { toFun x := ⟨⟨D.facePerm x.1.1, (D.face_facePerm x.1.1).trans x.1.2⟩,
        by rw [hu_flip x.1, x.2]; rfl⟩
      invFun y := ⟨⟨D.facePerm⁻¹ y.1.1,
        by rw [← D.face_facePerm (D.facePerm⁻¹ y.1.1), hfp_inv, y.1.2]⟩, by
        have hfl := hu_flip ⟨D.facePerm⁻¹ y.1.1,
          by rw [← D.face_facePerm (D.facePerm⁻¹ y.1.1), hfp_inv, y.1.2]⟩
        have hfl' : sign (u y.1.1) = !sign (u (D.facePerm⁻¹ y.1.1)) := by simpa [hfp_inv] using hfl
        have hy := y.2; rw [hfl'] at hy; cases hs : sign (u (D.facePerm⁻¹ y.1.1)) <;> simp_all⟩
      left_inv x := Subtype.ext (Subtype.ext (by simp))
      right_inv y := Subtype.ext (Subtype.ext (by simp)) }
  have heq : Fintype.card {h : F // ¬ (sign (u h.1) = true)} =
      Fintype.card {h : F // sign (u h.1) = false} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun h ↦ by cases sign (u h.1) <;> simp)
  have hc := Fintype.card_congr (Equiv.sumCompl (fun h : F ↦ sign (u h.1) = true))
  rw [Fintype.card_sum, heq, ← Fintype.card_congr e, ← two_mul] at hc
  exact ⟨Fintype.card {h : F // sign (u h.1) = true}, by rw [hc.symm, two_mul]⟩

private theorem zmod2_potential_of_noncrossing {m : ℕ} (hm : 0 < m)
    {H : Type*} (ρ α : Perm H) (c : SpanningTreeContraction ρ α) (e : H ≃ Fin m)
    (he : e.permCongr c.rotation = finRotate m)
    (hnc : (e.permCongr c.matching).IsNoncrossingMatching) :
    ∃ s : H → ZMod 2,
      (∀ x : H, s ((α * ρ) x) = s x) ∧ (∀ x : H, c.matching x ≠ x → s (α x) = s x + 1) := by
  classical
  let τ : Perm (Fin m) := e.permCongr c.matching
  have hτ_inv : Function.Involutive τ := fun j ↦ by simp [τ, c.involutive_matching (e.symm j)]
  let g : Fin m → ZMod 2 := fun j ↦ if τ j = j then 0 else 1
  have hg_eq (j : Fin m) : g (τ j) = g j := by
    by_cases hj : τ j = j; · simp [g, hj]
    · have hτj : τ (τ j) ≠ τ j := fun h ↦ hj (τ.injective h); simp [g, hj, hτj]
  have hsum_zero {I : Finset (Fin m)} (hI : ∀ j ∈ I, τ j ∈ I) : ∑ j ∈ I, g j = 0 :=
    Finset.sum_involution (fun j _ ↦ τ j) (fun j _ ↦ by rw [hg_eq j, zmod2_add_self])
      (fun j _ hnz hfix ↦ hnz (by simp [g, hfix])) hI (fun j _ ↦ hτ_inv j)
  let W : Fin m → ZMod 2 := fun k ↦ ∑ j ∈ Finset.Iic k, g j
  have hW_rot (k : Fin m) : W (finRotate m k) = W k + g (finRotate m k) := by
    have hrc : (finRotate m k).val = if k.val = m - 1 then 0 else k.val + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨p, rfl⟩
      revert k; intro k; split_ifs with hx
      · rw [show k = Fin.last p from Fin.ext hx, finRotate_last]; rfl
      · exact congrArg Fin.val (finRotate_of_lt (by omega))
    by_cases hlast : k.val = m - 1
    · have huniv : Finset.Iic k = Finset.univ := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]; omega
      have hWk : W k = 0 := by dsimp [W]; rw [huniv]; exact hsum_zero fun _ _ ↦ Finset.mem_univ _
      rw [hWk, zero_add, show finRotate m k = ⟨0, hm⟩ from Fin.ext (by rw [hrc]; simp [hlast])]
      simp [W, show Finset.Iic (⟨0, hm⟩ : Fin m) = {⟨0, hm⟩} by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]
        omega]
    · have hrv : (finRotate m k).val = k.val + 1 := by rw [hrc]; simp [hlast]
      dsimp [W]
      rw [show Finset.Iic (finRotate m k) = insert (finRotate m k) (Finset.Iic k) by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_iff_val_le_val,
            hrv]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Iic, Fin.le_iff_val_le_val, hrv]; omega),
        add_comm]
  have hW_lt {b : Fin m} (hb : b < τ b) : W (τ b) = W b + g b := by
    have hIoo : ∑ j ∈ Finset.Ioo b (τ b), g j = 0 := hsum_zero fun x hx ↦
      Finset.mem_Ioo.mpr (hnc.apply_mem_Ioo hτ_inv (Finset.mem_Ioo.mp hx).1
        (Finset.mem_Ioo.mp hx).2)
    dsimp [W]
    rw [show Finset.Iic (τ b) = insert (τ b) (Finset.Iic b ∪ Finset.Ioo b (τ b)) by
        ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo,
          Fin.le_iff_val_le_val, Fin.lt_def, Fin.ext_iff]; have := Fin.lt_def.mp hb; omega,
      Finset.sum_insert (by simp [not_le_of_gt hb]),
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt_of_ge (Finset.mem_Iic.mp h1) (Finset.mem_Ioo.mp h2).1),
      hIoo, add_zero, hg_eq, add_comm]
  have hW_τ (b : Fin m) : W (τ b) = W b + g b := by
    rcases lt_trichotomy b (τ b) with hlt | heq | hgt
    · exact hW_lt hlt
    · rw [← heq, show g b = 0 by simp [g, heq.symm], add_zero]
    · have h := hW_lt (b := τ b) (by rwa [hτ_inv]); rw [hτ_inv, hg_eq] at h
      have h2 := congrArg (· + g b) h; rw [add_assoc, zmod2_add_self, add_zero] at h2; exact h2.symm
  refine ⟨fun x ↦ W (e x), fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hfp : e ((α * ρ) x) = τ (finRotate m (e x)) := by
      rw [← c.matching_mul_rotation, show e ((c.matching * c.rotation) x) =
          (e.permCongr (c.matching * c.rotation)) (e x) by
        rw [Equiv.permCongr_apply, e.symm_apply_apply], Equiv.permCongr_mul, he, Perm.mul_apply]
    dsimp only; rw [hfp, hW_τ, hW_rot, add_assoc, zmod2_add_self, add_zero]
  · have hma : c.matching x = α x := (c.matching_apply_eq_or x).resolve_left hx
    have hτne : τ (e x) ≠ e x := fun h0 ↦ hx (by simpa [τ] using congrArg e.symm h0)
    dsimp only; rw [show e (α x) = τ (e x) by simp [τ, ← hma], hW_τ]; simp [g, hτne]

private theorem zmod2_cotree_eq_zero {H : Type*} [Fintype H]
    (ρ α : Perm H) (hα_inv : Function.Involutive α) (hα_ne : ∀ x : H, α x ≠ x)
    (n_o : ℕ) (hcard : Fintype.card H = 2 * n_o) (horb_α : orbitCount α = n_o)
    (c : SpanningTreeContraction ρ α) {Δ : H → ZMod 2}
    (hΔ_cotree : ∀ {x : H}, c.matching x ≠ x → Δ x = 0) (hΔ_α : ∀ x : H, Δ (α x) = Δ x)
    (hΔ_closed : ∀ S : Finset H, (∀ x ∈ S, ρ x ∈ S) → ∑ x ∈ S, Δ x = 0) (h₀ : H) : Δ h₀ = 0 := by
  classical
  by_cases hh₀ : c.matching h₀ = h₀; swap; · exact hΔ_cotree hh₀
  let τ_t : Perm H := α * c.matching
  have hτ_apply (x : H) : τ_t x = if c.matching x = x then α x else x := by
    split_ifs with hx; · simp [τ_t, hx]
    · simp [τ_t, (c.matching_apply_eq_or x).resolve_left hx, hα_inv x]
  have hcm_α {x : H} (hx : c.matching x = x) : c.matching (α x) = α x :=
    (c.matching_apply_eq_or (α x)).resolve_right fun h ↦ by
      rw [hα_inv x] at h; have := congrArg c.matching h
      rw [c.involutive_matching, hx] at this; exact hα_ne x this
  have hτ_inv : Function.Involutive τ_t := fun x ↦ by
    by_cases hx : c.matching x = x
    · rw [show τ_t x = α x by simp [hτ_apply, hx],
        show τ_t (α x) = α (α x) by simp [hτ_apply, hcm_α hx], hα_inv x]
    · simp [hτ_apply, hx]
  have hτρ : τ_t * ρ = c.rotation := by
    have h := congrArg (τ_t * ·) (c.mul_matching_mul_rotation hα_inv).symm
    rwa [← mul_assoc, show τ_t * τ_t = 1 from Equiv.ext hτ_inv, one_mul] at h
  have horb_sum : orbitCount c.matching + orbitCount τ_t = 3 * n_o := by
    have hm := two_mul_orbitCount_add_card_support c.matching c.involutive_matching
    have ht := two_mul_orbitCount_add_card_support τ_t hτ_inv
    have hsupp : τ_t.support = Finset.univ \ c.matching.support := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_support, not_not,
        hτ_apply]
      split_ifs with hx <;> simp [hx, hα_ne x]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ c.matching.support)
    rw [← hsupp, Finset.card_univ, hcard] at hsum; rw [hcard] at hm ht; omega
  have horb_cm : orbitCount c.matching + 1 = n_o + orbitCount ρ := by
    have h := c.orbitCount_matching; rw [horb_α] at h; exact h
  have hsc_rot : ∀ x y : H, c.rotation.SameCycle x y :=
    orbitCount_le_one_iff.mp (by rw [c.orbitCount_rotation])
  let τ' : Perm H := swap h₀ (α h₀) * τ_t; have hne₀ : h₀ ≠ α h₀ := (hα_ne h₀).symm
  have hτh₀ : τ_t h₀ = α h₀ := by simp [hτ_apply, hh₀]
  have hταh₀ : τ_t (α h₀) = h₀ := by rw [← hτh₀, hτ_inv]
  have horb_τ' : orbitCount τ' = orbitCount τ_t + 1 :=
    orbitCount_swap_mul_of_sameCycle hne₀ (⟨1, hτh₀⟩ : τ_t.SameCycle h₀ (α h₀))
  have horb_τ'ρ : orbitCount (τ' * ρ) = 2 := by
    have h := orbitCount_swap_mul_of_sameCycle hne₀ (hsc_rot h₀ (α h₀))
    rw [c.orbitCount_rotation] at h
    rwa [show τ' * ρ = swap h₀ (α h₀) * c.rotation by rw [← hτρ]; dsimp [τ']; rw [mul_assoc]]
  let K := Subgroup.closure ({ρ, τ'} : Set (Perm H))
  have heuler := Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le ρ τ'
  rw [Nat.card_eq_fintype_card, hcard] at heuler
  have hnot_orb : α h₀ ∉ MulAction.orbit K h₀ := fun hmem ↦ by
    let mk : H → MulAction.orbitRel.Quotient K H := Quotient.mk _
    have hmk_eq : mk (α h₀) = mk h₀ := Quotient.sound hmem
    have hmk_K {g : Perm H} (hg : g ∈ K) (z : H) : mk (g z) = mk z := Quotient.sound ⟨⟨g, hg⟩, rfl⟩
    have hmk_rot (z : H) : mk (c.rotation z) = mk z := by
      have hr : c.rotation z = swap h₀ (α h₀) (τ' (ρ z)) := by
        rw [← show swap h₀ (α h₀) * τ' * ρ = c.rotation by
          rw [← hτρ]; dsimp [τ']; simp [← mul_assoc]]; rfl
      have hsw (y : H) : mk (swap h₀ (α h₀) y) = mk y := by
        rcases eq_or_ne y h₀ with rfl | h1; · rw [swap_apply_left, hmk_eq]
        rcases eq_or_ne y (α h₀) with rfl | h2; · rw [swap_apply_right, hmk_eq]
        · rw [swap_apply_of_ne_of_ne h1 h2]
      rw [hr, hsw, hmk_K (Subgroup.subset_closure (by simp)),
        hmk_K (Subgroup.subset_closure (by simp))]
    have hle1 : Nat.card (MulAction.orbitRel.Quotient K H) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr ⟨fun q1 q2 ↦ by
        induction q1 using Quotient.inductionOn with | _ x =>
        induction q2 using Quotient.inductionOn with | _ y =>
        obtain ⟨m, rfl⟩ := (hsc_rot x y).exists_nat_pow_eq
        exact (Nat.rec (motive := fun k ↦ mk ((c.rotation ^ k) x) = mk x) rfl
          (fun k ih ↦ by rw [pow_succ', Perm.mul_apply, hmk_rot, ih]) m).symm⟩
    dsimp [K] at hle1; omega
  let S : Finset H := Finset.univ.filter (fun x ↦ x ∈ MulAction.orbit K h₀)
  have hS_ρ : ∀ x ∈ S, ρ x ∈ S := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢; obtain ⟨g, hg⟩ := hx.2
    exact ⟨Finset.mem_univ _, ⟨⟨ρ, Subgroup.subset_closure (by simp)⟩ * g,
      by dsimp only at hg ⊢; rw [mul_smul, hg]; rfl⟩⟩
  have hΔ_τ (x : H) : Δ (τ_t x) = Δ x := by
    by_cases hx : c.matching x = x
    · rw [show τ_t x = α x by simp [hτ_apply, hx], hΔ_α]
    · rw [show τ_t x = x by simp [hτ_apply, hx]]
  let S' := S.erase h₀
  have hS'_τ {x : H} (hx : x ∈ S') : τ_t x ∈ S' := by
    obtain ⟨hxne, hxS⟩ := Finset.mem_erase.mp hx
    have hmem : x ∈ MulAction.orbit K h₀ := (Finset.mem_filter.mp hxS).2
    have hτne1 : τ_t x ≠ h₀ := fun h ↦ hnot_orb ((τ_t.injective (h.trans hταh₀.symm)) ▸ hmem)
    have hτne2 : τ_t x ≠ α h₀ := fun h ↦ hxne (τ_t.injective (h.trans hτh₀.symm))
    obtain ⟨g, hg⟩ := hmem
    exact Finset.mem_erase.mpr ⟨hτne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨⟨τ', Subgroup.subset_closure (by simp)⟩ * g,
        by dsimp only at hg ⊢; rw [mul_smul, hg]; exact swap_apply_of_ne_of_ne hτne1 hτne2⟩⟩⟩
  have hsum_S' : ∑ x ∈ S', Δ x = 0 :=
    Finset.sum_involution (fun x _ ↦ τ_t x) (fun x _ ↦ by rw [hΔ_τ x, zmod2_add_self])
      (fun x _ hnz hfix ↦ hnz (hΔ_cotree fun hc ↦ hα_ne x (by simpa [hτ_apply, hc] using hfix)))
      (fun x hx ↦ hS'_τ hx) (fun x _ ↦ hτ_inv x)
  have hmem₀ : h₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ h₀, MulAction.mem_orbit_self h₀⟩
  have hsplit := (Finset.add_sum_erase S Δ hmem₀).symm
  rw [hΔ_closed S hS_ρ, hsum_S', add_zero] at hsplit; exact hsplit.symm

private def shEdge {n : ℕ} (L : PlanarLinkDiagram n) (shaded : L.Region → Bool)
    (h : Fin (4 * n)) : Bool := shaded (L.regionOfLocal (.inl (L.code.face h)))

private theorem shEdge_facePerm {n : ℕ} (L : PlanarLinkDiagram n) (shaded : L.Region → Bool)
    (h : Fin (4 * n)) : shEdge L shaded (L.code.facePerm h) = shEdge L shaded h := by
  dsimp only [shEdge]; rw [L.code.face_facePerm]

private theorem shEdge_inv_facePerm {n : ℕ} (L : PlanarLinkDiagram n) (shaded : L.Region → Bool)
    (h : Fin (4 * n)) : shEdge L shaded (L.code.facePerm⁻¹ h) = shEdge L shaded h := by
  dsimp only [shEdge]; rw [← L.code.face_facePerm (L.code.facePerm⁻¹ h)]; simp

private theorem shEdge_crossingTurn {n : ℕ} (L : PlanarLinkDiagram n) {shaded : L.Region → Bool}
    (hSh : L.IsCheckerboardShading shaded) (h : Fin (4 * n)) :
    shEdge L shaded (L.code.crossingTurn h) = shEdge L shaded h := by
  let D := L.code; have hcr := D.crossing_crossingIndex_slotIndex h
  dsimp only [shEdge]
  rw [← hcr, D.crossingTurn_apply_crossing, ← cornerRegion_def, ← cornerRegion_def,
    hSh.cornerRegion_add_two]

private theorem shEdge_crossingRotation {n : ℕ} (L : PlanarLinkDiagram n) {shaded : L.Region → Bool}
    (hSh : L.IsCheckerboardShading shaded) (h : Fin (4 * n)) :
    shEdge L shaded (L.code.crossingRotation h) = !shEdge L shaded h := by
  let D := L.code; have hcr := D.crossing_crossingIndex_slotIndex h
  dsimp only [shEdge]
  rw [← hcr, D.crossingRotation_apply_crossing, ← cornerRegion_def, ← cornerRegion_def,
    hSh.cornerRegion_succ]

private theorem shEdge_edgePair {n : ℕ} (L : PlanarLinkDiagram n) {shaded : L.Region → Bool}
    (hSh : L.IsCheckerboardShading shaded) (h : Fin (4 * n)) :
    shEdge L shaded (L.code.edgePair.val h) = !shEdge L shaded h :=
  hSh.eq_not_of_adj ⟨.inl (L.code.edge h), L.edgeRegions_inl_edge h⟩

private theorem monoMk_inv_facePerm {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (h : Fin (4 * n)) :
    monoMk D (D.facePerm⁻¹ h) = o ↔ monoMk D h = o := by
  rw [monoMk_mem D (inv_mem D.facePerm_mem_monodromyGroup) h]

private theorem isPretransitive_shaded_halfEdges {n : ℕ} (L : PlanarLinkDiagram n)
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded)
    (o : L.code.toPermutationTriple.MonodromyOrbit) :
    let D := L.code; let H_sh := {h : Fin (4 * n) // monoMk D h = o ∧ shEdge L shaded h = true}
    let ρ_sh : Perm H_sh := D.facePerm⁻¹.subtypePerm fun h ↦ by
      rw [monoMk_inv_facePerm, shEdge_inv_facePerm]
    let α_sh : Perm H_sh := D.crossingTurn.subtypePerm fun h ↦ by
      rw [monoMk_crossingTurn D h, shEdge_crossingTurn L hSh h]
    MulAction.IsPretransitive (Subgroup.closure {ρ_sh, α_sh}) H_sh := by
  intro D H_sh ρ_sh α_sh; let r := D.crossingRotation; let α := D.edgePair.val
  let K₀ := Subgroup.closure ({D.facePerm⁻¹, D.crossingTurn} : Set (Perm (Fin (4 * n))))
  have hα_inv2 : α * α = 1 := Equiv.ext fun z ↦ D.edgePair.apply_apply z
  have hα_inv_eq : α⁻¹ = α := inv_eq_of_mul_eq_one_right hα_inv2
  have htt_inv : D.crossingTurn⁻¹ = D.crossingTurn := Equiv.ext fun z ↦ by
    rw [← Equiv.apply_eq_iff_eq D.crossingTurn]; simp [D.crossingTurn_apply_apply]
  have hconj_K₀ {k : Perm (Fin (4 * n))} (hk : k ∈ K₀) : α * k * α ∈ K₀ := by
    have hr4 : r * r * r * r = 1 := by
      ext1 z; have h1 := D.crossingTurn_apply_apply z; rw [← D.crossingRotation_sq, sq] at h1
      change (r * r * r * r) z = z; simpa [r, Perm.mul_apply] using h1
    have hr_inv : r⁻¹ = r * D.crossingTurn := (eq_inv_of_mul_eq_one_right
      (by rw [← D.crossingRotation_sq, sq]; simpa [← mul_assoc] using hr4)).symm
    induction hk using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl
      · have hfp_conj : α * D.facePerm⁻¹ * α = (D.crossingTurn * D.facePerm⁻¹)⁻¹ := by
          calc α * D.facePerm⁻¹ * α = α * (r⁻¹ * α⁻¹) * α := by
                rw [PDCode.facePerm_def, mul_inv_rev]
            _ = α * r⁻¹ * (α * α) := by simp only [hα_inv_eq, mul_assoc]
            _ = α * r * D.crossingTurn := by rw [hα_inv2, mul_one, hr_inv, mul_assoc]
            _ = D.facePerm * D.crossingTurn⁻¹ := by rw [PDCode.facePerm_def, htt_inv]
            _ = (D.crossingTurn * D.facePerm⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
        rw [hfp_conj]; exact inv_mem
          (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · have hct_conj : α * D.crossingTurn * α = D.facePerm * (D.crossingTurn * D.facePerm⁻¹) := by
          have hr_ct : r * D.crossingTurn * r⁻¹ = D.crossingTurn := by
            rw [← D.crossingRotation_sq, sq]; change r * (r * r) * r⁻¹ = r * r; group
          calc α * D.crossingTurn * α = α * (r * D.crossingTurn * r⁻¹) * α := by rw [hr_ct]
            _ = (α * r) * D.crossingTurn * (r⁻¹ * α⁻¹) := by simp only [hα_inv_eq, mul_assoc]
            _ = D.facePerm * (D.crossingTurn * D.facePerm⁻¹) := by
                  rw [PDCode.facePerm_def, mul_inv_rev, mul_assoc]
        have hfp_mem : D.facePerm ∈ K₀ := by
          simpa using inv_mem (Subgroup.subset_closure (Set.mem_insert D.facePerm⁻¹ _))
        rw [hct_conj]
        exact mul_mem hfp_mem
          (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    | one => simp [hα_inv2, one_mem]
    | mul a b _ _ iha ihb =>
      have hab : α * (a * b) * α = (α * a * α) * (α * b * α) := by
        calc α * (a * b) * α = α * a * (α * α) * b * α := by simp only [hα_inv2, mul_one, mul_assoc]
          _ = (α * a * α) * (α * b * α) := by simp only [mul_assoc]
      exact hab ▸ mul_mem iha ihb
    | inv a _ iha =>
      rw [show α * a⁻¹ * α = (α * a * α)⁻¹ by rw [mul_inv_rev, mul_inv_rev, hα_inv_eq, mul_assoc]]
      exact inv_mem iha
  have hsplit_g {g : Perm (Fin (4 * n))} (hg : g ∈ D.toPermutationTriple.monodromyGroup) :
      ∃ b : Bool, (∀ z, shEdge L shaded (g z) = Bool.xor b (shEdge L shaded z)) ∧
        (if b = true then α * g ∈ K₀ else g ∈ K₀) := by
    have hα_cancel (u v : Perm (Fin (4 * n))) : u * α * (α * v) = u * v := by
      rw [mul_assoc, ← mul_assoc α α v, hα_inv2, one_mul]
    rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
      PDCode.toPermutationTriple_σ1] at hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl
      · refine ⟨true, fun z ↦ by simp [D, shEdge_crossingRotation L hSh], ?_⟩
        have hfp : α * D.crossingRotation = (D.facePerm⁻¹)⁻¹ := by rw [inv_inv, PDCode.facePerm_def]
        simpa [hfp] using inv_mem (Subgroup.subset_closure (Set.mem_insert D.facePerm⁻¹ _))
      · refine ⟨true, fun z ↦ by simp [D, shEdge_edgePair L hSh], ?_⟩; simp [α, hα_inv2, one_mem]
    | one => exact ⟨false, fun z ↦ by simp, one_mem K₀⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨ba, ha_sh, ha_K⟩ := iha; obtain ⟨bb, hb_sh, hb_K⟩ := ihb
      refine ⟨Bool.xor ba bb, fun z ↦ by simp [ha_sh, hb_sh], ?_⟩
      cases ba <;> cases bb
      · simpa using mul_mem ha_K hb_K
      · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte] at ha_K hb_K ⊢
        rw [show α * (a * b) = (α * a * α) * (α * b) by rw [← mul_assoc α a b, hα_cancel]]
        exact mul_mem (hconj_K₀ ha_K) hb_K
      · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte] at ha_K hb_K ⊢; rw [← mul_assoc]
        exact mul_mem ha_K hb_K
      · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha_K hb_K ⊢
        rw [show a * b = (α * (α * a) * α) * (α * b) by
          rw [hα_cancel, ← mul_assoc α α a, hα_inv2, one_mul]]
        exact mul_mem (hconj_K₀ ha_K) hb_K
    | inv a _ iha =>
      obtain ⟨ba, ha_sh, ha_K⟩ := iha; refine ⟨ba, fun z ↦ ?_, ?_⟩
      · have hz : shEdge L shaded z = Bool.xor ba (shEdge L shaded (a⁻¹ z)) := by
          simpa using ha_sh (a⁻¹ z)
        cases ba <;> cases hsz : shEdge L shaded z <;> cases hsa : shEdge L shaded (a⁻¹ z) <;>
          simp only [hsz, hsa, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false]
            at hz ⊢ <;> exact absurd hz (by decide)
      · cases ba
        · simpa using inv_mem ha_K
        · simp only [↓reduceIte] at ha_K ⊢
          rw [show α * a⁻¹ = α * (α * a)⁻¹ * α by
            rw [mul_inv_rev, hα_inv_eq, mul_assoc, mul_assoc, hα_inv2, mul_one]]
          exact hconj_K₀ (inv_mem ha_K)
  have hK₀_sub {k : Perm (Fin (4 * n))} (hk : k ∈ K₀) :
      ∃ k' ∈ Subgroup.closure ({ρ_sh, α_sh} : Set (Perm H_sh)), ∀ x : H_sh, (k' x).1 = k x.1 := by
    induction hk using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl
      · exact ⟨ρ_sh, Subgroup.subset_closure (by simp), fun _ ↦ rfl⟩
      · exact ⟨α_sh, Subgroup.subset_closure (by simp), fun _ ↦ rfl⟩
    | one => exact ⟨1, one_mem _, fun _ ↦ rfl⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨a', ha', hfa⟩ := iha; obtain ⟨b', hb', hfb⟩ := ihb
      refine ⟨a' * b', mul_mem ha' hb', fun x ↦ ?_⟩
      rw [Perm.mul_apply, hfa (b' x), hfb x, Perm.mul_apply]
    | inv a _ iha =>
      obtain ⟨a', ha', hfa⟩ := iha; refine ⟨a'⁻¹, inv_mem ha', fun x ↦ ?_⟩
      have h1 := hfa (a'⁻¹ x); have h2 : a' (a'⁻¹ x) = x := Equiv.apply_symm_apply a' x
      rw [h2] at h1; rw [h1]; exact (Equiv.symm_apply_apply a (a'⁻¹ x).1).symm
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact (y.2.1.trans x.2.1.symm); change g x.1 = y.1 at hgx
  obtain ⟨b, hb_sh, hb_K⟩ := hsplit_g hg
  have hb_false : b = false := by
    have hsh := hb_sh x.1; rw [hgx, x.2.2, y.2.2] at hsh
    cases b
    · rfl
    · exact absurd hsh (by decide)
  subst hb_false; simp only [Bool.false_eq_true, ↓reduceIte] at hb_K
  obtain ⟨k', hk', hfk⟩ := hK₀_sub hb_K; exact ⟨⟨k', hk'⟩, Subtype.ext ((hfk x).trans hgx)⟩

private theorem even_boundary_orbit_zmod2 {n : ℕ} (L : PlanarLinkDiagram n)
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded)
    (hEven : ∀ f : L.code.Face, shaded (L.regionOfLocal (.inl f)) = true →
      Even (Fintype.card {h : Fin (4 * n) // L.code.face h = f}))
    (o : L.code.toPermutationTriple.MonodromyOrbit) :
    ∃ s : Fin (4 * n) → ZMod 2,
      (∀ h₁ h₂ : Fin (4 * n), monoMk L.code h₁ = o → L.code.face h₁ = L.code.face h₂ →
        shaded (L.regionOfLocal (.inl (L.code.face h₁))) = false → s h₁ = s h₂) ∧
      (∀ (v : Fin n) (t : Fin 4), monoMk L.code (L.code.crossing v t) = o →
        shaded (L.cornerRegion v t) = false →
        s (L.code.crossing v (t + 2)) = s (L.code.crossing v t) + 1) := by
  classical
  let D := L.code; let H_sh := {h : Fin (4 * n) // monoMk D h = o ∧ shEdge L shaded h = true}
  let H_un := {h : Fin (4 * n) // monoMk D h = o ∧ shEdge L shaded h = false}
  let n_o := Fintype.card (OrbitCrossings D o); have hn_pos : 0 < n_o := card_orbitCrossings_pos D o
  let e_edge : H_sh ≃ H_un :=
    { toFun x := ⟨D.edgePair.val x.1, (monoMk_edgePair D x.1).trans x.2.1,
        by rw [shEdge_edgePair L hSh, x.2.2]; rfl⟩
      invFun y := ⟨D.edgePair.val y.1, (monoMk_edgePair D y.1).trans y.2.1,
        by rw [shEdge_edgePair L hSh, y.2.2]; rfl⟩
      left_inv x := Subtype.ext (D.edgePair.apply_apply x.1)
      right_inv y := Subtype.ext (D.edgePair.apply_apply y.1) }
  let e_sum : H_sh ⊕ H_un ≃ OrbitHalfEdges D o :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun y ↦ ⟨y.1, y.2.1⟩)
      invFun z := if h : shEdge L shaded z.1 = true then .inl ⟨z.1, z.2, h⟩
        else .inr ⟨z.1, z.2, Bool.eq_false_iff.mpr h⟩
      left_inv u := by cases u with | inl x => simp [x.2.2] | inr y => simp [y.2.2]
      right_inv z := by by_cases h : shEdge L shaded z.1 = true <;> simp [h] }
  have hcard_sum := Fintype.card_congr e_sum
  rw [Fintype.card_sum, ← Fintype.card_congr e_edge, card_orbitHalfEdges D o] at hcard_sum
  have hcard_sh : Fintype.card H_sh = 2 * n_o := by omega
  let ρ_sh : Perm H_sh :=
    D.facePerm⁻¹.subtypePerm fun h ↦ by rw [monoMk_inv_facePerm, shEdge_inv_facePerm]
  let α_sh : Perm H_sh :=
    D.crossingTurn.subtypePerm fun h ↦ by rw [monoMk_crossingTurn D h, shEdge_crossingTurn L hSh h]
  have hα_inv : Function.Involutive α_sh := fun x ↦ Subtype.ext (D.crossingTurn_apply_apply x.1)
  have hα_ne (x : H_sh) : α_sh x ≠ x := fun h ↦
    D.isPerfectMatching_crossingTurn.apply_ne x.1 (congrArg Subtype.val h)
  have horb_α : orbitCount α_sh = n_o := by
    have ht := two_mul_orbitCount_add_card_support α_sh hα_inv
    rw [Finset.eq_univ_of_forall fun x ↦ mem_support.mpr (hα_ne x),
      Finset.card_univ, hcard_sh] at ht; omega
  have hconj_un : e_edge.permCongr (α_sh * ρ_sh) =
      (D.facePerm.subtypePerm fun h ↦ by simp [D, monoMk_facePerm, shEdge_facePerm]) := by
    apply Equiv.ext; rintro ⟨y, hy⟩; apply Subtype.ext
    change D.edgePair.val (D.crossingTurn (D.facePerm⁻¹ (D.edgePair.val y))) = D.facePerm y
    have hsq : D.crossingTurn = D.crossingRotation * D.crossingRotation := by
      rw [← D.crossingRotation_sq, sq]
    rw [PDCode.facePerm_def, mul_inv_rev, Perm.mul_apply, Perm.mul_apply,
      show (D.edgePair.val)⁻¹ (D.edgePair.val y) = y from by simp, hsq, Perm.mul_apply,
      show D.crossingRotation (D.crossingRotation⁻¹ y) = y from by simp]
  have horb_faces : orbitCount (α_sh * ρ_sh) + orbitCount ρ_sh = n_o + 2 := by
    let f_sh : Perm H_sh :=
      D.facePerm.subtypePerm fun h ↦ by simp [D, monoMk_facePerm, shEdge_facePerm]
    let f_un : Perm H_un :=
      D.facePerm.subtypePerm fun h ↦ by simp [D, monoMk_facePerm, shEdge_facePerm]
    let f_o : Perm (OrbitHalfEdges D o) := D.facePerm.subtypePerm fun h ↦ by simp [monoMk_facePerm]
    have hf_split : f_o = e_sum.permCongr (Perm.sumCongr f_sh f_un) := by
      ext z; rcases u : e_sum.symm z with x | y
      · rw [show z = e_sum (.inl x) by rw [← u, e_sum.apply_symm_apply], permCongr_apply,
          symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl]; rfl
      · rw [show z = e_sum (.inr y) by rw [← u, e_sum.apply_symm_apply], permCongr_apply,
          symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr]; rfl
    have hfc_o : orbitCount f_o = n_o + 2 := by
      have hp := (PDCode.isPlanar_iff_faceCount_eq_of_isConnected (orbitCode_isConnected D o)).mp
        (isPlanar_orbitCode L.isPlanar o)
      rwa [PDCode.faceCount_def, orbitCode_facePerm, Equiv.orbitCount_permCongr] at hp
    rw [hf_split, Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr] at hfc_o
    have hr1 : orbitCount ρ_sh = orbitCount f_sh := by
      have hrf : ρ_sh = f_sh⁻¹ := Equiv.ext fun _ ↦ rfl; rw [hrf, orbitCount_inv]
    have hr2 : orbitCount (α_sh * ρ_sh) = orbitCount f_un := by
      change orbitCount (α_sh * ρ_sh) = orbitCount (D.facePerm.subtypePerm _)
      rw [← hconj_un, Equiv.orbitCount_permCongr]
    omega
  have hne_sh : Nonempty H_sh := by
    obtain ⟨h₀, rfl⟩ := Quotient.mk_surjective o
    by_cases hs : shEdge L shaded h₀ = true; · exact ⟨⟨h₀, rfl, hs⟩⟩
    · exact ⟨⟨D.edgePair.val h₀, monoMk_edgePair D h₀,
        by rw [shEdge_edgePair L hSh, Bool.eq_false_iff.mpr hs]; rfl⟩⟩
  obtain ⟨c⟩ :=
    TauCeti.nonempty_spanningTreeContraction hα_inv (isPretransitive_shaded_halfEdges L hSh o)
  obtain ⟨e, he⟩ : ∃ e : H_sh ≃ Fin (2 * n_o), e.permCongr c.rotation = finRotate (2 * n_o) :=
    hcard_sh.ndrec (motive := fun m ↦ ∃ e : H_sh ≃ Fin m, e.permCongr c.rotation = finRotate m)
      (TauCeti.exists_equiv_permCongr_eq_finRotate (σ := c.rotation) c.orbitCount_rotation)
  have horb_c : orbitCount (α_sh * ρ_sh) + orbitCount ρ_sh + orbitCount α_sh = 2 * n_o + 2 := by
    rw [horb_α]; omega
  have hτ_nc : (e.permCongr c.matching).IsNoncrossingMatching :=
    (c.isNoncrossingMatching_permCongr_matching_iff e he).mpr horb_c
  obtain ⟨s_sh, hs_inv, hs_cotree⟩ :=
    zmod2_potential_of_noncrossing (by omega : 0 < 2 * n_o) ρ_sh α_sh c e he hτ_nc
  let Δ : H_sh → ZMod 2 := fun x ↦ s_sh (α_sh x) - s_sh x + 1
  have hΔ_cotree {x : H_sh} (hx : c.matching x ≠ x) : Δ x = 0 := by
    dsimp only [Δ]; rw [hs_cotree x hx, add_sub_cancel_left]; decide
  have hΔ_α (x : H_sh) : Δ (α_sh x) = Δ x := by
    dsimp only [Δ]
    rw [hα_inv x, zmod2_sub_eq_add, zmod2_sub_eq_add, add_comm (s_sh x) (s_sh (α_sh x))]
  have hΔ_closed (S : Finset H_sh) (hS : ∀ x ∈ S, ρ_sh x ∈ S) : ∑ x ∈ S, Δ x = 0 := by
    let ρinv : Perm H_sh := ρ_sh⁻¹
    have hS_inv : ∀ x ∈ S, ρinv x ∈ S := fun x hx ↦ by
      obtain ⟨k, hk⟩ := (show ρ_sh.SameCycle x (ρinv x) from ⟨-1, by simp [ρinv]⟩).exists_nat_pow_eq
      exact hk ▸ Nat.rec (motive := fun m ↦ (ρ_sh ^ m) x ∈ S) hx
        (fun _ ih ↦ by rw [pow_succ', Perm.mul_apply]; exact hS _ ih) k
    have hsum_diff : ∑ x ∈ S, (s_sh (ρinv x) - s_sh x) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Finset.sum_nbij ρinv hS_inv (fun _ _ _ _ h ↦ ρinv.injective h)
        (fun y hy ↦ ⟨ρ_sh y, hS y hy, Equiv.symm_apply_apply ρ_sh y⟩) (fun _ _ ↦ rfl)
    have hΔ_eq (x : H_sh) : Δ x = (s_sh (ρinv x) - s_sh x) + 1 := by
      dsimp only [Δ]; have hs := hs_inv (ρinv x)
      rw [Perm.mul_apply, show ρ_sh (ρinv x) = x from Equiv.apply_symm_apply ρ_sh x] at hs; rw [hs]
    have hS_even : Even S.card := by
      let q : H_sh → Quotient (SameCycle.setoid ρ_sh) := Quotient.mk _
      rw [Finset.card_eq_sum_card_fiberwise (f := q) (s := S) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.even_sum _ fun c _ ↦ ?_
      by_cases hne : (S.filter (fun x ↦ q x = c)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne; rw [Finset.mem_filter] at hx₀
        have hfib : S.filter (fun x ↦ q x = c) = Finset.univ.filter (fun x ↦ q x = c) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h ↦ h.2, fun hy ↦ ⟨?_, hy⟩⟩
          obtain ⟨k, hk⟩ := (Quotient.exact (hx₀.2.trans hy.symm)).exists_nat_pow_eq
          exact hk ▸ Nat.rec (motive := fun m ↦ (ρ_sh ^ m) x₀ ∈ S) hx₀.1
            (fun _ ih ↦ by rw [pow_succ', Perm.mul_apply]; exact hS _ ih) k
        rw [hfib]; let f₀ := D.face x₀.1
        have hf₀_sh : shaded (L.regionOfLocal (.inl f₀)) = true := x₀.2.2
        have hbij : (Finset.univ.filter (fun x : H_sh ↦ q x = c)).card =
            Fintype.card {h : Fin (4 * n) // D.face h = f₀} := by
          rw [← Fintype.card_coe]; refine Fintype.card_congr
            { toFun x := ⟨x.1.1, by
                obtain ⟨k, hk⟩ := Quotient.exact ((Finset.mem_filter.mp x.2).2.trans hx₀.2.symm)
                refine D.face_eq_face_iff.mpr (SameCycle.symm ⟨k, ?_⟩)
                have h1 := congrArg Subtype.val hk
                rw [subtypePerm_zpow_val, inv_zpow, ← zpow_neg] at h1
                have := congrArg (D.facePerm ^ k) h1
                rw [← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply] at this
                exact this.symm⟩
              invFun h := ⟨⟨h.1, (D.face_eq_face_iff.mp h.2).symm.elim fun k hk ↦ by
                  rw [← hk, monoMk_mem D (zpow_mem D.facePerm_mem_monodromyGroup k)]; exact x₀.2.1,
                by dsimp only [shEdge]; rw [h.2]; exact hf₀_sh⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [← hx₀.2]; obtain ⟨k, hk⟩ := D.face_eq_face_iff.mp h.2
                  refine Quotient.sound ⟨-k, Subtype.ext ?_⟩
                  rw [subtypePerm_zpow_val, zpow_neg, inv_zpow, inv_inv]; exact hk⟩⟩
              left_inv _ := Subtype.ext (Subtype.ext rfl)
              right_inv _ := Subtype.ext rfl }
        rw [hbij]; exact hEven f₀ hf₀_sh
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact ⟨0, rfl⟩
    rw [Finset.sum_congr rfl fun x _ ↦ hΔ_eq x, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, hsum_diff, zmod2_of_even hS_even, add_zero]
  have hs_α (x : H_sh) : s_sh (α_sh x) = s_sh x + 1 :=
    zmod2_eq_add_one_of_sub_add_one_eq_zero (zmod2_cotree_eq_zero ρ_sh α_sh hα_inv hα_ne
      n_o hcard_sh horb_α c hΔ_cotree hΔ_α hΔ_closed x)
  let s_un : H_un → ZMod 2 := fun y ↦ s_sh (e_edge.symm y)
  have hs_un_face (h h' : H_un) (hface : D.face h.1 = D.face h'.1) : s_un h = s_un h' := by
    obtain ⟨k, hk⟩ := (D.face_eq_face_iff.mp hface).exists_nat_pow_eq
    have hpow (m : ℕ) (y : H_un) : ∃ y' : H_un, y'.1 = (D.facePerm ^ m) y.1 ∧ s_un y' = s_un y := by
      induction m generalizing y with
      | zero => exact ⟨y, rfl, rfl⟩
      | succ j ih =>
        let y1 : H_un := ⟨D.facePerm y.1, (monoMk_facePerm D y.1).trans y.2.1,
          by rw [shEdge_facePerm, y.2.2]⟩
        obtain ⟨y', hy', hsy'⟩ := ih y1
        have hyy1 : (D.facePerm.subtypePerm (fun h ↦ by
          simp [D, monoMk_facePerm, shEdge_facePerm])) y = y1 := Subtype.ext rfl
        have hsy1 : s_un y1 = s_un y := by
          dsimp only [s_un]; rw [← hyy1, ← hconj_un, permCongr_apply, symm_apply_apply, hs_inv]
        exact ⟨y', by rw [pow_succ, Perm.mul_apply, hy'], hsy'.trans hsy1⟩
    obtain ⟨y', hy', hsy⟩ := hpow k h; rw [show h' = y' from Subtype.ext (hk.symm.trans hy'.symm)]
    exact hsy.symm
  let s_out (h : Fin (4 * n)) : ZMod 2 :=
    if hm : monoMk D h = o ∧ shEdge L shaded h = false then s_un ⟨h, hm⟩ else 0
  have hs_val (h : Fin (4 * n)) (hm : monoMk D h = o) (hs : shEdge L shaded h = false) :
      s_out h = s_un ⟨h, hm, hs⟩ := by
    dsimp only [s_out]; split_ifs with h'
    · rfl
    · exact absurd ⟨hm, hs⟩ h'
  refine ⟨s_out, fun h₁ h₂ hm1 hface hs1 ↦ ?_, fun v t h1 hs1 ↦ ?_⟩
  · obtain ⟨k, hk⟩ := D.face_eq_face_iff.mp hface
    have hm2 : monoMk D h₂ = o := by
      rw [← hk, monoMk_mem D (zpow_mem D.facePerm_mem_monodromyGroup k), hm1]
    have hs2 : shEdge L shaded h₂ = false := by dsimp only [shEdge]; rw [← hface]; exact hs1
    rw [hs_val h₁ hm1 hs1, hs_val h₂ hm2 hs2]; exact hs_un_face _ _ hface
  · have hmc (s : Fin 4) : monoMk D (D.crossing v s) = o := by
      rw [monoMk_crossing, ← monoMk_crossing D v t, h1]
    have hs2 : shEdge L shaded (D.crossing v (t + 2)) = false := by
      dsimp only [shEdge]; rw [← cornerRegion_def, hSh.cornerRegion_add_two, cornerRegion_def]
      exact hs1
    have hz1_sh : shEdge L shaded (D.crossing v (t + 1)) = true := by
      have hsc := hSh.cornerRegion_succ v t
      change shEdge L shaded (D.crossing v (t + 1)) = !shEdge L shaded (D.crossing v t) at hsc
      rw [hsc, show shEdge L shaded (D.crossing v t) = false from hs1]; rfl
    have hz2_sh : shEdge L shaded (D.crossing v (t + 3)) = true := by
      rw [← fin4_add_one_add_two t]; have htr := shEdge_crossingTurn L hSh (D.crossing v (t + 1))
      rw [D.crossingTurn_apply_crossing] at htr; exact htr.trans hz1_sh
    let z1 : H_sh := ⟨D.crossing v (t + 1), hmc _, hz1_sh⟩
    let z2 : H_sh := ⟨D.crossing v (t + 3), hmc _, hz2_sh⟩
    have hz_α : α_sh z1 = z2 := Subtype.ext (by
      change D.crossingTurn (D.crossing v (t + 1)) = D.crossing v (t + 3)
      rw [← fin4_add_one_add_two t, D.crossingTurn_apply_crossing])
    have heq1 := hs_un_face ⟨D.crossing v t, h1, hs1⟩ (e_edge z1) (by
      rw [← D.face_facePerm (D.crossing v t), PDCode.facePerm_apply,
        D.crossingRotation_apply_crossing]; rfl)
    have heq2 := hs_un_face ⟨D.crossing v (t + 2), hmc _, hs2⟩ (e_edge z2) (by
      rw [← D.face_facePerm (D.crossing v (t + 2)), PDCode.facePerm_apply,
        D.crossingRotation_apply_crossing, fin4_add_two_add_one]; rfl)
    rw [hs_val _ (hmc _) hs2, hs_val _ h1 hs1, heq1, heq2]; dsimp only [s_un]
    rw [e_edge.symm_apply_apply, e_edge.symm_apply_apply, ← hz_α, hs_α]

end AlternatingBoundaryCharacterization

/-- Given a checkerboard shading of `L`, the unshaded regions (`target = false`) form an
alternating subset if and only if every shaded crossing-bearing local face has an even number of
boundary half-edges (equivalently, edges). -/
theorem isAlternatingShadingSubset_false_iff_even_boundary {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded) :
    L.IsAlternatingShadingSubset shaded false ↔
      ∀ f : L.code.Face, shaded (L.regionOfLocal (.inl f)) = true →
        Even (Fintype.card {h : Fin (4 * n) // L.code.face h = f}) := by
  refine ⟨fun hAlt f hf ↦ even_card_face_of_isAlternatingShadingSubset_false hSh hAlt f hf,
    fun hEven ↦ ?_⟩
  classical
  let D := L.code; choose s_un hs_face hs_flip using fun o ↦ even_boundary_orbit_zmod2 L hSh hEven o
  let localVal : LocalFace D → Bool
    | .inl f => if shaded (L.regionOfLocal (.inl f)) = false then
        let h := faceRep D f; decide (s_un (monoMk D h) h = 1) else false
    | .inr _ => false
  have hlocal_un (h : Fin (4 * n)) (hs : shaded (L.regionOfLocal (.inl (D.face h))) = false) :
      localVal (.inl (D.face h)) = decide (s_un (monoMk D h) h = 1) := by
    let f := D.face h; let h' := faceRep D f; have hface : D.face h' = D.face h := face_faceRep D f
    obtain ⟨k, hk⟩ := D.face_eq_face_iff.mp hface
    have hmo : monoMk D h' = monoMk D h := by
      rw [← hk]; exact (monoMk_mem D (zpow_mem D.facePerm_mem_monodromyGroup k) h').symm
    dsimp only [localVal]; simp only [hs, ↓reduceIte]
    rw [hmo, hs_face (monoMk D h) h' h hmo hface (by rw [hface]; exact hs)]
  obtain ⟨sign, flipComp, hglue⟩ := exists_treeGluing L localVal; refine ⟨sign, fun v t ht ↦ ?_⟩
  have ht2 : shaded (L.cornerRegion v (t + 2)) = false := by rw [hSh.cornerRegion_add_two, ht]
  let lf1 : LocalFace D := .inl (D.face (D.crossing v t))
  let lf2 : LocalFace D := .inl (D.face (D.crossing v (t + 2))); let o := monoMk D (D.crossing v t)
  have hmo2 : monoMk D (D.crossing v (t + 2)) = o := by
    rw [monoMk_crossing, ← monoMk_crossing D v t]
  have hcomp1 : localFaceComponent D lf1 = .inl o := localFaceComponent_inl_face D _
  have hcomp2 : localFaceComponent D lf2 = .inl o := by
    change localFaceComponent D (.inl (D.face (D.crossing v (t + 2)))) = .inl o
    rw [localFaceComponent_inl_face]; exact congrArg Sum.inl hmo2
  have hg1 := hglue lf1; have hg2 := hglue lf2; rw [hcomp1] at hg1; rw [hcomp2] at hg2
  have hl2 := hlocal_un (D.crossing v (t + 2)) ht2; rw [hmo2] at hl2
  have hl21 : localVal lf2 = !(localVal lf1) := by
    rw [hlocal_un (D.crossing v t) ht, hl2, hs_flip o v t rfl ht]
    generalize s_un o (D.crossing v t) = z; fin_cases z <;> decide
  change sign (L.cornerRegion v t) = Bool.xor (flipComp (.inl o)) (localVal lf1) at hg1
  change sign (L.cornerRegion v (t + 2)) = Bool.xor (flipComp (.inl o)) (localVal lf2) at hg2
  rw [hg1, hg2, hl21]; cases flipComp (.inl o) <;> cases localVal lf1 <;> decide

/-- Given a checkerboard shading of `L`, the shaded regions (`target = true`) form an alternating
subset if and only if every unshaded crossing-bearing local face has an even number of boundary
half-edges. -/
theorem isAlternatingShadingSubset_true_iff_even_boundary {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded) :
    L.IsAlternatingShadingSubset shaded true ↔
      ∀ f : L.code.Face, shaded (L.regionOfLocal (.inl f)) = false →
        Even (Fintype.card {h : Fin (4 * n) // L.code.face h = f}) := by
  have h := isAlternatingShadingSubset_false_iff_even_boundary hSh.flip
  rw [show L.IsAlternatingShadingSubset (fun r ↦ !shaded r) false ↔
      L.IsAlternatingShadingSubset shaded true from
    isAlternatingShadingSubset_flip_iff L shaded true] at h
  simpa using h

/-! ### Knot-diagram edge-count specialization and the zero-crossing counterexample -/

/-- The finite set of diagram edges incident to region `r` in `L`. -/
noncomputable def regionIncidentEdges {n : ℕ} (L : PlanarLinkDiagram n) (r : L.Region) :
    Finset (DiagramEdge L.code) :=
  @Finset.filter (DiagramEdge L.code) (fun e ↦ L.EdgeIncidentRegion e r)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem regionIncidentEdges_def {n : ℕ} (L : PlanarLinkDiagram n) (r : L.Region) :
    L.regionIncidentEdges r = @Finset.filter (DiagramEdge L.code)
      (fun e ↦ L.EdgeIncidentRegion e r) (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp, grind =]
theorem mem_regionIncidentEdges {n : ℕ} {L : PlanarLinkDiagram n} {r : L.Region}
    {e : DiagramEdge L.code} : e ∈ L.regionIncidentEdges r ↔ L.EdgeIncidentRegion e r := by
  simp [regionIncidentEdges_def]

private theorem card_face_eq_card_regionIncidentEdges_of_isKnotDiagram {n : ℕ}
    {L : PlanarLinkDiagram n} (hKnot : L.IsKnotDiagram) (hn : 1 ≤ n) (f : L.code.Face) :
    Fintype.card {h : Fin (4 * n) // L.code.face h = f} =
      (L.regionIncidentEdges (L.regionOfLocal (.inl f))).card := by
  classical
  have hcc := (L.code.componentCount_eq_one_iff_of_pos hn).mp hKnot
  let eFR := L.faceEquivRegion_of_isKnotDiagram hKnot (by omega)
  have heFR_apply (f' : L.code.Face) : eFR f' = L.regionOfLocal (.inl f') := rfl
  let φ : {h : Fin (4 * n) // L.code.face h = f} →
      L.regionIncidentEdges (L.regionOfLocal (.inl f)) :=
    fun h ↦ ⟨.inl (L.code.edge h.1), mem_regionIncidentEdges.mpr (by
      rw [edgeIncidentRegion_def, edgeRegions_inl_edge, h.2]; exact Sym2.mem_mk_left _ _)⟩
  have hbij : Function.Bijective φ := ⟨fun h₁ h₂ heq ↦ by
      rcases (L.code.edge_eq_edge_iff h₁.1 h₂.1).mp (Sum.inl.inj (congrArg Subtype.val heq))
        with heq' | heq'
      · exact Subtype.ext heq'
      · exfalso; apply face_ne_face_edgePair_of_isPlanar_general L.isPlanar h₂.1
        rw [h₂.2, ← heq', h₁.2],
    fun ⟨e, he⟩ ↦ by
      rw [mem_regionIncidentEdges, edgeIncidentRegion_def] at he; rcases e with e' | l
      · obtain ⟨h₀, rfl⟩ := L.code.edge_surjective e'; rw [edgeRegions_inl_edge, Sym2.mem_iff] at he
        rcases he with he | he
        · exact ⟨⟨h₀, eFR.injective (by simpa [heFR_apply] using he.symm)⟩, rfl⟩
        · exact ⟨⟨L.code.edgePair.val h₀, eFR.injective (by simpa [heFR_apply] using he.symm)⟩,
            Subtype.ext (by simp [φ])⟩
      · exact Fin.elim0 (hcc.2 ▸ l)⟩
  rw [← Fintype.card_coe (L.regionIncidentEdges (L.regionOfLocal (.inl f)))]
  exact Fintype.card_congr (Equiv.ofBijective φ hbij)

/-- For a planar knot diagram with at least one crossing (`1 ≤ n`), the unshaded regions
(`target = false`) are alternating if and only if every shaded region is incident to an even number
of edges. -/
theorem isAlternatingShadingSubset_false_iff_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hn : 1 ≤ n)
    (hSh : L.IsCheckerboardShading shaded) :
    L.IsAlternatingShadingSubset shaded false ↔
      ∀ r : L.Region, shaded r = true → Even (L.regionIncidentEdges r).card := by
  rw [isAlternatingShadingSubset_false_iff_even_boundary hSh]
  let eFR := L.faceEquivRegion_of_isKnotDiagram hKnot (by omega)
  have heFR : ∀ f : L.code.Face, eFR f = L.regionOfLocal (.inl f) := fun _ ↦ rfl
  constructor
  · intro hf r hr; obtain ⟨f, rfl⟩ := eFR.surjective r
    have hcard := card_face_eq_card_regionIncidentEdges_of_isKnotDiagram hKnot hn f
    rw [← heFR f] at hcard; rw [heFR f] at hr; rw [← hcard]; exact hf f hr
  · intro hr f hf
    rw [card_face_eq_card_regionIncidentEdges_of_isKnotDiagram hKnot hn f]; exact hr _ hf

/-- For a planar knot diagram with at least one crossing (`1 ≤ n`), the shaded regions
(`target = true`) are alternating if and only if every unshaded region is incident to an even number
of edges. -/
theorem isAlternatingShadingSubset_true_iff_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hn : 1 ≤ n)
    (hSh : L.IsCheckerboardShading shaded) :
    L.IsAlternatingShadingSubset shaded true ↔
      ∀ r : L.Region, shaded r = false → Even (L.regionIncidentEdges r).card := by
  have h := isAlternatingShadingSubset_false_iff_of_isKnotDiagram hKnot hn hSh.flip
  rw [show L.IsAlternatingShadingSubset (fun r ↦ !shaded r) false ↔
      L.IsAlternatingShadingSubset shaded true from
    isAlternatingShadingSubset_flip_iff L shaded true] at h
  simpa using h

end PlanarLinkDiagram

/-- **Zero-crossing counterexample**: on the crossingless unknot diagram
`PlanarLinkDiagram.ofLoops 1`, the checkerboard shading `0 ↦ false`, `1 ↦ true` has a vacuously
alternating unshaded subset while the shaded region `1` is incident to `1` edge (odd). -/
theorem exists_counterexample_cor4_5_zero :
    ∃ (L : PlanarLinkDiagram 0) (shaded : L.Region → Bool),
      L.IsKnotDiagram ∧ L.IsCheckerboardShading shaded ∧
        L.IsAlternatingShadingSubset shaded false ∧
        ∃ r : L.Region, shaded r = true ∧ Odd (L.regionIncidentEdges r).card := by
  let L := PlanarLinkDiagram.ofLoops 1; let reg0 : L.Region := (0 : Fin 2)
  let reg1 : L.Region := (1 : Fin 2); let l₀ : Fin L.code.crossinglessComponentCount := (0 : Fin 1)
  let shaded : L.Region → Bool := fun r : Fin 2 ↦ decide (r = 1)
  have hKnot : L.IsKnotDiagram := by
    rw [PlanarLinkDiagram.isKnotDiagram_iff, PDCode.componentCount_eq,
      show L.code.crossingComponentCount = 0 from by
        have : IsEmpty (Fin (4 * 0)) := ⟨fun x ↦ x.elim0⟩
        rw [PDCode.crossingComponentCount_def, orbitCount_def, Nat.card_of_isEmpty], zero_add]; rfl
  have hl_uniq (l : Fin L.code.crossinglessComponentCount) : l = l₀ :=
    Fin.ext (by have := l.isLt; change l.val < 1 at this; change l.val = 0; omega)
  have hSh : L.IsCheckerboardShading shaded := by
    rintro r₁ r₂ ⟨e, he⟩; rcases e with e' | l
    · exact ((L.code.edge_surjective e').choose).elim0
    · obtain rfl := hl_uniq l; rw [PlanarLinkDiagram.edgeRegions_inr] at he
      change s(reg0, reg1) = s(r₁, r₂) at he
      rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hEdges : L.regionIncidentEdges reg1 = {.inr l₀} := by
    ext e; rw [PlanarLinkDiagram.mem_regionIncidentEdges, Finset.mem_singleton,
      PlanarLinkDiagram.edgeIncidentRegion_def]
    rcases e with e' | l
    · exact ((L.code.edge_surjective e').choose).elim0
    · rw [hl_uniq l, PlanarLinkDiagram.edgeRegions_inr]; change reg1 ∈ s(reg0, reg1) ↔ _
      rw [Sym2.mem_iff]; exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr rfl⟩
  refine ⟨L, shaded, hKnot, hSh, ⟨fun _ ↦ false, fun v ↦ v.elim0⟩, reg1, rfl, ?_⟩
  rw [hEdges, Finset.card_singleton]; exact odd_one

/-! ### Benchmark verification on the right-handed trefoil diagram -/

section TrefoilBenchmark

private theorem mod_two_crossingSlotEquiv (i : Fin 3) (s : Fin 4) :
    (PDCode.crossingSlotEquiv 3 (i, s)).val % 2 = s.val % 2 := by
  rw [PDCode.crossingSlotEquiv_apply_val]; omega

private theorem trefoil_facePerm_crossing (i : Fin 3) (s : Fin 4) :
    rightHandedTrefoilPDCode.toPDCode.facePerm (PDCode.crossingSlotEquiv 3 (i, s)) =
      PDCode.crossingSlotEquiv 3 (rightHandedTrefoilArcPair.val (i, s + 1)) := by
  rw [PDCode.facePerm_apply, show rightHandedTrefoilPDCode.toPDCode.crossingRotation
      (PDCode.crossingSlotEquiv 3 (i, s)) = PDCode.crossingSlotEquiv 3 (i, s + 1) by
    simpa [rightHandedTrefoilPDCode_halfEdge, PDCode.crossing_apply] using
      rightHandedTrefoilPDCode.toPDCode.crossingRotation_crossing i s,
    rightHandedTrefoilPDCode_edgePair_apply]

private theorem facePerm_parity_rightHandedTrefoil (h : Fin 12) :
    decide ((rightHandedTrefoilPDCode.toPDCode.facePerm h).val % 2 = 1) =
      decide (h.val % 2 = 1) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective h
  rw [trefoil_facePerm_crossing, mod_two_crossingSlotEquiv, mod_two_crossingSlotEquiv]
  fin_cases i <;> fin_cases s <;> simp

private theorem edgePair_parity_rightHandedTrefoil (h : Fin 12) :
    decide ((rightHandedTrefoilPDCode.toPDCode.edgePair.val h).val % 2 = 1) =
      !decide (h.val % 2 = 1) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective h
  rw [rightHandedTrefoilPDCode_edgePair_apply, mod_two_crossingSlotEquiv, mod_two_crossingSlotEquiv]
  fin_cases i <;> fin_cases s <;> simp

/-- Explicit checkerboard shading of `trefoilPlanarDiagram`, coloring the two triangular faces
`true` (shaded) and the three bigon faces `false` (unshaded). -/
noncomputable def trefoilShading (r : trefoilPlanarDiagram.Region) : Bool :=
  let eFR := trefoilPlanarDiagram.faceEquivRegion_of_isKnotDiagram
    trefoilPlanarDiagram_isKnotDiagram (by decide)
  decide ((trefoilPlanarDiagram.code.face_surjective (eFR.symm r)).choose.val % 2 = 1)

private theorem trefoilShading_regionOfLocal (h : Fin 12) :
    trefoilShading (trefoilPlanarDiagram.regionOfLocal (.inl (trefoilPlanarDiagram.code.face h))) =
      decide (h.val % 2 = 1) := by
  let eFR := trefoilPlanarDiagram.faceEquivRegion_of_isKnotDiagram
    trefoilPlanarDiagram_isKnotDiagram (by decide)
  change decide ((trefoilPlanarDiagram.code.face_surjective
    (eFR.symm (eFR (trefoilPlanarDiagram.code.face h)))).choose.val % 2 = 1) =
      decide (h.val % 2 = 1)
  rw [eFR.symm_apply_apply]
  let h' := (trefoilPlanarDiagram.code.face_surjective (trefoilPlanarDiagram.code.face h)).choose
  have hspec : trefoilPlanarDiagram.code.face h' = trefoilPlanarDiagram.code.face h :=
    (trefoilPlanarDiagram.code.face_surjective _).choose_spec
  obtain ⟨k, hk⟩ := (trefoilPlanarDiagram.code.face_eq_face_iff.mp hspec.symm).exists_nat_pow_eq
  change decide (h'.val % 2 = 1) = decide (h.val % 2 = 1); rw [← hk]; clear hspec hk h' eFR
  induction k generalizing h with | zero => rfl | succ k ih =>
    rw [pow_succ, Perm.mul_apply]
    exact (ih (trefoilPlanarDiagram.code.facePerm h)).trans (facePerm_parity_rightHandedTrefoil h)

/-- `trefoilShading` is a checkerboard shading of `trefoilPlanarDiagram`. -/
theorem trefoilPlanarDiagram_isCheckerboardShading :
    trefoilPlanarDiagram.IsCheckerboardShading trefoilShading := by
  rintro r₁ r₂ ⟨e, he⟩; rcases e with e' | l
  · obtain ⟨h, rfl⟩ := trefoilPlanarDiagram.code.edge_surjective e'
    rw [PlanarLinkDiagram.edgeRegions_inl_edge, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [trefoilShading_regionOfLocal, trefoilShading_regionOfLocal,
          show decide ((trefoilPlanarDiagram.code.edgePair.val h).val % 2 = 1) =
            !decide (h.val % 2 = 1) from edgePair_parity_rightHandedTrefoil h]
        cases decide (h.val % 2 = 1) <;> decide
  · exact Fin.elim0 (rightHandedTrefoilPDCode_crossinglessComponentCount ▸ l)

/-- Under `trefoilShading`, the two degree-`3` shaded regions form an alternating subset because all
three unshaded regions are bigons (even degree `2`). -/
theorem trefoilPlanarDiagram_isAlternatingShadingSubset_true :
    trefoilPlanarDiagram.IsAlternatingShadingSubset trefoilShading true := by
  rw [PlanarLinkDiagram.isAlternatingShadingSubset_true_iff_even_boundary
    trefoilPlanarDiagram_isCheckerboardShading]
  intro f hf; obtain ⟨h, rfl⟩ := trefoilPlanarDiagram.code.face_surjective f
  rw [trefoilShading_regionOfLocal] at hf
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective h
  rw [mod_two_crossingSlotEquiv] at hf
  let D := rightHandedTrefoilPDCode.toPDCode; let h₀ := PDCode.crossingSlotEquiv 3 (i, s)
  have hcyc : D.facePerm (D.facePerm h₀) = h₀ ∧ D.facePerm h₀ ≠ h₀ := by
    dsimp only [D, h₀]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases s <;> simp at hf <;> simp : s = 0 ∨ s = 2) with rfl | rfl <;>
      · rw [trefoil_facePerm_crossing]; simp only [show (0 : Fin 4) + 1 = 1 from rfl,
          show (2 : Fin 4) + 1 = 3 from rfl, rightHandedTrefoilArcPair_pairs]; constructor
        · rw [trefoil_facePerm_crossing]; simp only [show (0 : Fin 4) + 1 = 1 from rfl,
            show (2 : Fin 4) + 1 = 3 from rfl, rightHandedTrefoilArcPair_pairs]
        · intro heq; have := congrArg Fin.val heq
          simp only [PDCode.crossingSlotEquiv_apply_val] at this; omega
  have hpow : ∀ k : ℕ, (D.facePerm ^ k) h₀ = if k % 2 = 0 then h₀ else D.facePerm h₀ := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      split_ifs with h1 h2 h2 <;> [omega; simp; simp [hcyc.1]; omega]
  let e : {x : Fin 12 // D.face x = D.face h₀} ≃ Bool :=
    { toFun x := decide (x.1 ≠ h₀)
      invFun b := if b then ⟨D.facePerm h₀, D.face_facePerm h₀⟩ else ⟨h₀, rfl⟩
      left_inv x := by
        obtain ⟨k, hk⟩ := (D.face_eq_face_iff.mp x.2).symm.exists_nat_pow_eq
        rw [hpow k] at hk; apply Subtype.ext; split_ifs at hk <;> simp [hk.symm, hcyc.2]
      right_inv b := by cases b <;> simp [hcyc.2] }
  change Even (Fintype.card {x : Fin 12 // D.face x = D.face h₀})
  rw [Fintype.card_congr e, Fintype.card_bool]; exact ⟨1, rfl⟩

/-- `trefoilPlanarDiagram` is an alternating sign diagram. -/
theorem trefoilPlanarDiagram_isAlternatingSignDiagram :
    trefoilPlanarDiagram.IsAlternatingSignDiagram :=
  ⟨trefoilShading, true, trefoilPlanarDiagram_isCheckerboardShading,
    trefoilPlanarDiagram_isAlternatingShadingSubset_true⟩

end TrefoilBenchmark

end Papers.arxiv_2205_03200
