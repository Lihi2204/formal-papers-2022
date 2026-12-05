module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09800.PlaneFaces

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open

/-!
# Existence of Polygonal Face Decompositions and Equilateral-Triangle Witness

Construction of `MatchstickFaceDecomp G p` for every finite $2$-vertex-connected simple graph $G$
equipped with a matchstick drawing $p$ via outer-cycle existence and open-ear Jordan crosscut
splitting, together with the non-vacuity equilateral-triangle witness
`equilateralTriangleMatchstickFaceDecomp`.

## Main declarations

- `IsMatchstickDrawing.exists_faceDecomp`, `IsMatchstickDrawing.faceDecomp`.
- `equilateralTrianglePlacement`, `isMatchstickDrawing_completeGraph_fin3`,
  `isVertexConnected_two_completeGraph_fin3`, `equilateralTriangleMatchstickFaceDecomp`,
  `outerLength_and_faceExcess_equilateralTriangle`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Section 2.2 (`main.tex:181`): polygonal faces of 2-connected matchstick drawings.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function MeasureTheory Set SimpleGraph
open scoped unitInterval

section ExistenceAndWitness

variable {V : Type*}

private noncomputable abbrev νOf (p : V → EuclideanSpace ℝ (Fin 2)) : V → ℂ :=
  planeToComplexL2 ∘ p

private noncomputable abbrev γOf (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) :
    ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (νOf p u) (νOf p v) :=
  fun u v _ ↦ straightLineArc p u v

private lemma val_finRotate_eq_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k => rw [finRotate_apply, Fin.val_add]; simp

private lemma sym2_cycle_step_injective {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    Function.Injective (fun i : Fin C.length ↦
      s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)) := by
  intro i j heq
  have hn : 3 ≤ C.length := hC.2.1
  have hmod_i := val_finRotate_eq_mod hC.length_pos i
  have hmod_j := val_finRotate_eq_mod hC.length_pos j
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
  · exfalso
    have hi : i.1 = (j.1 + 1) % C.length :=
      ((List.Nodup.getElem_inj_iff hC.1).mp h1).trans hmod_j
    have hj : (i.1 + 1) % C.length = j.1 :=
      hmod_i.symm.trans ((List.Nodup.getElem_inj_iff hC.1).mp h2)
    by_cases hij1 : i.1 + 1 < C.length <;> by_cases hjj1 : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hij1] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
    · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
      rw [Nat.mod_eq_of_lt hij1] at hj; rw [hj_eq, Nat.mod_self] at hi; omega
    · have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
      rw [hi_eq, Nat.mod_self] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
    · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
      have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
      rw [hj_eq, Nat.mod_self] at hi; omega

private lemma ncard_cycleEdgeSet {H : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle H C) :
    (ChenYuPlanar.cycleEdgeSet C).ncard = C.length := by
  let f : Fin C.length → Sym2 V :=
    fun i ↦ s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)
  have hrange : range f = ChenYuPlanar.cycleEdgeSet C := by
    ext e
    refine ⟨fun ⟨i, he⟩ ↦ ⟨i.1, i.2, ?_⟩, fun ⟨k, hk, he⟩ ↦ ⟨⟨k, hk⟩, ?_⟩⟩
    · have hf : f i = s(C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos i]
      exact hf ▸ he.symm
    · have hf :
          f ⟨k, hk⟩ = s(C[k], C[(k + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos ⟨k, hk⟩]
      exact hf.symm ▸ he.symm
  rw [← hrange, Set.ncard_range_of_injective (sym2_cycle_step_injective hC), Nat.card_fin]

private lemma mem_closure_image_Ioo_endpoints {a b : ℂ} (γ : _root_.Path a b) :
    a ∈ closure (γ '' Ioo (0 : unitInterval) 1) ∧ b ∈ closure (γ '' Ioo (0 : unitInterval) 1) := by
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := 0)) ε hε
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr0 : 0 < r := lt_min (half_pos hδ) (by norm_num)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let t : unitInterval := ⟨r, ⟨hr0.le, hr1.le⟩⟩
    refine ⟨γ t, ⟨t, ⟨Subtype.mk_lt_mk.mpr hr0, Subtype.mk_lt_mk.mpr hr1⟩, rfl⟩, ?_⟩
    rw [_root_.dist_comm]
    simpa [γ.source] using hb (show dist t (0 : unitInterval) < δ by
      change |(t : ℝ) - ((0 : unitInterval) : ℝ)| < δ
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, abs_of_pos hr0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  · obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := 1)) ε hε
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr0 : 0 < r := lt_min (half_pos hδ) (by norm_num)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let t : unitInterval := ⟨1 - r, ⟨by linarith, by linarith⟩⟩
    refine ⟨γ t, ⟨t, ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩,
      rfl⟩, ?_⟩
    rw [_root_.dist_comm]
    simpa [γ.target] using hb (show dist t (1 : unitInterval) < δ by
      change |(t : ℝ) - ((1 : unitInterval) : ℝ)| < δ
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, show (t : ℝ) = 1 - r from rfl,
        show 1 - r - 1 = -r by ring, abs_neg, abs_of_pos hr0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))

private lemma path_eq_of_mem_endpoint_edge {G : SimpleGraph V} {a b : V} {P : G.Walk a b}
    (hP : P.IsPath) (he : s(a, b) ∈ P.edges) : P.support = [a, b] ∧ P.edges = [s(a, b)] := by
  cases P with
  | nil => simp at he
  | @cons _ w _ hstep q =>
    have hnd := hP.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with hEq | htail
    · have hbw : b = w := by
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hstep.ne rfl).elim
      subst hbw
      cases q with
      | nil => simp
      | cons _ r =>
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact (hnd.2.1 r.end_mem_support).elim
    · exact (hnd.1 (q.fst_mem_support_of_mem_edges htail)).elim

private lemma exists_cycle_walk_of_isSimpleCycle {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      c.toSubgraph.verts = {x | x ∈ C} ∧ c.toSubgraph.edgeSet = ChenYuPlanar.cycleEdgeSet C := by
  have hn := hC.2.1
  let a := C[0]'(by omega); let b := C[1]'(by omega)
  have hab : G.Adj a b := by
    simpa [a, b, Nat.mod_eq_of_lt (by omega : 1 < C.length)] using hC.2.2 0 (by omega)
  have hsab : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C :=
    ⟨0, by omega, by simp [a, b, Nat.mod_eq_of_lt (by omega : 1 < C.length)]⟩
  obtain ⟨P₁, P₂, hP₁, hP₂, _, hcovV, hcovE, hE₁₂⟩ :=
    hC.split_at (List.getElem_mem _) (List.getElem_mem _) hab.ne
  have hexQ : ∃ Q : G.Walk a b, Q.IsPath ∧ s(a, b) ∉ Q.edges ∧
      (∀ x, x ∈ C ↔ x ∈ Q.support) ∧
      (∀ e, e ∈ ChenYuPlanar.cycleEdgeSet C ↔ e = s(a, b) ∨ e ∈ Q.edges) := by
    rcases (hcovE s(a, b)).mp hsab with he1 | he2
    · obtain ⟨hsup1, hedg1⟩ := path_eq_of_mem_endpoint_edge hP₁ he1
      refine ⟨P₂, hP₂, hE₁₂ _ he1, fun x ↦ ?_, fun e ↦ ?_⟩
      · rw [hcovV, hsup1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (· ▸ P₂.start_mem_support)
          (· ▸ P₂.end_mem_support)) id, Or.inr⟩
      · rw [hcovE, hedg1]; simp [a, b]
    · obtain ⟨hsup2, hedg2⟩ := path_eq_of_mem_endpoint_edge hP₂ he2
      refine ⟨P₁, hP₁, fun h1 ↦ hE₁₂ _ h1 he2, fun x ↦ ?_, fun e ↦ ?_⟩
      · rw [hcovV, hsup2]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h ↦ h.elim id (fun h' ↦ h'.elim (· ▸ P₁.start_mem_support)
          (· ▸ P₁.end_mem_support)), Or.inl⟩
      · rw [hcovE, hedg2]; simp [a, b, or_comm]
  obtain ⟨Q, hQ, hsab_not, hQV, hQE⟩ := hexQ
  refine ⟨a, Walk.cons hab Q.reverse,
    (Walk.cons_isCycle_iff Q.reverse hab).mpr
      ⟨hQ.reverse, by rw [Walk.edges_reverse, List.mem_reverse]; exact hsab_not⟩, ?_, ?_⟩
  · ext x
    simp only [Walk.mem_verts_toSubgraph, Walk.support_cons, List.mem_cons, Walk.support_reverse,
      List.mem_reverse, mem_ofPred_eq, hQV]
    exact ⟨fun h ↦ h.elim (· ▸ Q.start_mem_support) id, Or.inr⟩
  · ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Walk.edges_reverse,
      List.mem_reverse, hQE]

private lemma ncard_setOf_mem_list {α : Type*} {L : List α} (hnd : L.Nodup) :
    ({x : α | x ∈ L}).ncard = L.length := by
  classical
  have hEq : {x : α | x ∈ L} = (L.toFinset : Set α) := by ext x; simp
  rw [hEq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

private lemma exists_mem_edges_of_endpoint {G : SimpleGraph V} {a b w : V} (P : G.Walk a b)
    (hab : a ≠ b) (hw : w = a ∨ w = b) : ∃ e ∈ P.edges, w ∈ e := by
  rcases hw with rfl | rfl
  · cases P with
    | nil => exact (hab rfl).elim
    | cons _ _ => exact ⟨_, List.mem_cons_self, Sym2.mem_mk_left _ _⟩
  · cases hrev : P.reverse with
    | nil =>
      have := congrArg Walk.length hrev
      rw [Walk.length_reverse] at this
      cases P with
      | nil => exact (hab rfl).elim
      | cons _ _ => simp at this
    | @cons _ x _ hstep q =>
      refine ⟨s(w, x), ?_, Sym2.mem_mk_left _ _⟩
      have hmem : s(w, x) ∈ P.reverse.edges := by rw [hrev]; exact List.mem_cons_self
      rwa [Walk.edges_reverse, List.mem_reverse] at hmem

private structure SubgraphFaceDecomp (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (C_out : List V) (H : G.Subgraph) where
  outer_verts : ∀ x ∈ C_out, x ∈ H.verts
  outer_edges : ChenYuPlanar.cycleEdgeSet C_out ⊆ H.edgeSet
  faces : Finset (List V)
  cyc_G : ∀ F ∈ faces, ChenYuPlanar.IsSimpleCycle G F
  cyc_edges : ∀ F ∈ faces, ChenYuPlanar.cycleEdgeSet F ⊆ H.edgeSet
  v_avoid :
    ∀ F ∈ faces, ∀ w ∈ H.verts,
      νOf p w ∉ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F)
  e_avoid :
    ∀ F ∈ faces, ∀ ⦃x y : V⦄ (hxy : G.Adj x y), H.Adj x y →
      Disjoint (TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F))
        (range (γOf G p hxy))
  disj :
    ∀ F₁ ∈ faces, ∀ F₂ ∈ faces, F₁ ≠ F₂ →
      Disjoint (TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₁))
        (TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₂))
  sub_outer :
    ∀ F ∈ faces,
      TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F) ⊆
        TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) C_out)
  cov_outer :
    TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) C_out) =
      ⋃ F ∈ faces, TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F)
  out_edge :
    ∀ (e : Sym2 V) [DecidablePred (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F)],
      e ∈ H.edgeSet → e ∈ ChenYuPlanar.cycleEdgeSet C_out →
        (faces.filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F)).card = 1
  int_edge :
    ∀ (e : Sym2 V) [DecidablePred (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F)],
      e ∈ H.edgeSet → e ∉ ChenYuPlanar.cycleEdgeSet C_out →
        (faces.filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F)).card = 2
  v_chain :
    ∀ v ∈ H.verts, ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, v ∈ e₁ → v ∈ e₂ →
      Relation.ReflTransGen
        (fun f₁ f₂ ↦ ∃ F ∈ faces, v ∈ F ∧ v ∈ f₁ ∧ v ∈ f₂ ∧
          f₁ ∈ ChenYuPlanar.cycleEdgeSet F ∧ f₂ ∈ ChenYuPlanar.cycleEdgeSet F) e₁ e₂
  f_conn :
    ∀ F₁ ∈ faces, ∀ F₂ ∈ faces,
      Relation.ReflTransGen
        (fun A B ↦ A ∈ faces ∧ B ∈ faces ∧
          ∃ e, e ∈ ChenYuPlanar.cycleEdgeSet A ∧ e ∈ ChenYuPlanar.cycleEdgeSet B) F₁ F₂
  euler : H.verts.ncard + faces.card = H.edgeSet.ncard + 1

private lemma mem_verts_of_cyc {G : SimpleGraph V} {H : G.Subgraph} {F : List V}
    (hF : ChenYuPlanar.IsSimpleCycle G F) (he : ChenYuPlanar.cycleEdgeSet F ⊆ H.edgeSet)
    {x : V} (hx : x ∈ F) : x ∈ H.verts := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have := hF.2.1
  exact H.edge_vert (Subgraph.mem_edgeSet.mp (he ⟨k, hk, rfl⟩))

private lemma subgraphFaceDecomp_adjoin_open [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} {C_out : List V} (hD : IsMatchstickDrawing G p)
    (hOut : ChenYuPlanar.IsOuterCycleDrawing G (νOf p) (γOf G p) C_out)
    {H : G.Subgraph} (S : SubgraphFaceDecomp G p C_out H)
    {u v : V} (Q : G.Walk u v) (hQ : Q.IsPath) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    (huv : u ≠ v) (hint : ∀ w ∈ Q.support, w ≠ u → w ≠ v → w ∉ H.verts)
    (hedge : ∀ e ∈ Q.edges, e ∉ H.edgeSet) :
    Nonempty (SubgraphFaceDecomp G p C_out (H ⊔ Q.toSubgraph)) := by
  classical
  have hPl : G.IsPlanarDrawing (νOf p) (γOf G p) := hD.isPlanarDrawing
  set U_Q : Set ℂ := walkPath (γOf G p) Q '' Ioo (0 : unitInterval) 1
  have hUQ_conn : IsConnected U_Q :=
    (isConnected_Ioo (by norm_num : (0 : unitInterval) < 1)).image _
      (walkPath (γOf G p) Q).continuous.continuousOn
  have hUQ_disj : ∀ F ∈ S.faces,
      Disjoint U_Q (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F) := by
    intro F hF
    refine disjoint_left.mpr fun z hz hzF ↦ ?_
    rcases (hPl.mem_walkPath_image_Ioo_iff hQ huv).mp hz with
      ⟨w, hw, hwu, hwv, rfl⟩ | ⟨a, b, hab, heQ, hzab⟩
    · have hwF : w ∈ F :=
        (ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hPl (S.cyc_G F hF)).mp hzF
      exact hint w hw hwu hwv (mem_verts_of_cyc (S.cyc_G F hF) (S.cyc_edges F hF) hwF)
    · have he_not : s(a, b) ∉ ChenYuPlanar.cycleEdgeSet F := fun hmem ↦
        hedge _ heQ (S.cyc_edges F hF hmem)
      exact disjoint_left.mp
        (ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hPl hab he_not) hzab hzF
  let m : unitInterval := ⟨1 / 2, by norm_num⟩
  have hm : m ∈ Ioo (0 : unitInterval) 1 :=
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  have hz₀_fh : walkPath (γOf G p) Q m ∈
      TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) C_out) :=
    hOut.walkPath_range_subset_filledHull Q (mem_range_self m)
  rw [S.cov_outer, mem_iUnion₂] at hz₀_fh
  obtain ⟨F₀, hF₀, hz₀_F₀⟩ := hz₀_fh
  have hJF₀ : TauCeti.IsJordanCurve (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) :=
    ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hPl (S.cyc_G F₀ hF₀)
  have hz₀_in : walkPath (γOf G p) Q m ∈
      TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) :=
    TauCeti.mem_jordanInside_iff.mpr
      ⟨hz₀_F₀, disjoint_left.mp (hUQ_disj F₀ hF₀) ⟨m, hm, rfl⟩⟩
  have hUQ_sub : U_Q ⊆ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) := by
    rcases hJF₀.subset_jordanInside_or_jordanOutside hUQ_conn.isPreconnected (hUQ_disj F₀ hF₀)
      with hin | hout
    · exact hin
    · exact (TauCeti.mem_jordanOutside_iff.mp (hout ⟨m, hm, rfl⟩) hz₀_F₀).elim
  obtain ⟨hu_cl, hv_cl⟩ := mem_closure_image_Ioo_endpoints (walkPath (γOf G p) Q)
  have hcl_sub : closure U_Q ⊆
      TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) := by
    rw [← hJF₀.closure_jordanInside]; exact closure_mono hUQ_sub
  have huF₀ : u ∈ F₀ := by
    rw [← ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hPl (S.cyc_G F₀ hF₀)]
    by_contra hnot
    exact S.v_avoid F₀ hF₀ u hu (TauCeti.mem_jordanInside_iff.mpr ⟨hcl_sub hu_cl, hnot⟩)
  have hvF₀ : v ∈ F₀ := by
    rw [← ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hPl (S.cyc_G F₀ hF₀)]
    by_contra hnot
    exact S.v_avoid F₀ hF₀ v hv (TauCeti.mem_jordanInside_iff.mpr ⟨hcl_sub hv_cl, hnot⟩)
  obtain ⟨P₁, P₂, hP₁, hP₂, hV₁₂, hcovV, hcovE, hE₁₂⟩ :=
    (S.cyc_G F₀ hF₀).split_at huF₀ hvF₀ huv
  have hV₁Q : ∀ x ∈ P₁.support, x ∈ Q.support → x = u ∨ x = v := fun x hx1 hxQ ↦ by
    by_contra hnot; push Not at hnot
    exact hint x hxQ hnot.1 hnot.2
      (mem_verts_of_cyc (S.cyc_G F₀ hF₀) (S.cyc_edges F₀ hF₀) ((hcovV x).mpr (.inl hx1)))
  have hVQ₂ : ∀ x ∈ Q.support, x ∈ P₂.support → x = u ∨ x = v := fun x hxQ hx2 ↦ by
    by_contra hnot; push Not at hnot
    exact hint x hxQ hnot.1 hnot.2
      (mem_verts_of_cyc (S.cyc_G F₀ hF₀) (S.cyc_edges F₀ hF₀) ((hcovV x).mpr (.inr hx2)))
  have hE₁Q : ∀ e ∈ P₁.edges, e ∉ Q.edges := fun e he1 heQ ↦
    hedge e heQ (S.cyc_edges F₀ hF₀ ((hcovE e).mpr (.inl he1)))
  have hEQ₂ : ∀ e ∈ Q.edges, e ∉ P₂.edges := fun e heQ he2 ↦
    hedge e heQ (S.cyc_edges F₀ hF₀ ((hcovE e).mpr (.inr he2)))
  have htriad : TauCeti.IsThetaTriad
      (walkPath (γOf G p) P₁) (walkPath (γOf G p) Q) (walkPath (γOf G p) P₂) :=
    ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths
      hPl huv hP₁ hQ hP₂ hV₁Q hVQ₂ hV₁₂ hE₁Q hEQ₂ hE₁₂
  obtain ⟨F₁, hF₁, hF₁V, hF₁E⟩ := ChenYuPlanar.IsSimpleCycle.of_two_paths huv hP₁ hQ hV₁Q hE₁Q
  obtain ⟨F₂, hF₂, hF₂V, hF₂E⟩ :=
    ChenYuPlanar.IsSimpleCycle.of_two_paths huv hP₂ hQ
      (fun x hx2 hxQ ↦ hVQ₂ x hxQ hx2) (fun e he2 heQ ↦ hEQ₂ e heQ he2)
  have hC₀_eq : ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀ =
      range (walkPath (γOf G p) P₁) ∪ range (walkPath (γOf G p) P₂) :=
    ChenYuPlanar.cycleCurve_eq_range_union hPl huv hcovE
  have hC₁_eq : ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₁ =
      range (walkPath (γOf G p) P₁) ∪ range (walkPath (γOf G p) Q) :=
    ChenYuPlanar.cycleCurve_eq_range_union hPl huv hF₁E
  have hC₂_eq : ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₂ =
      range (walkPath (γOf G p) P₂) ∪ range (walkPath (γOf G p) Q) :=
    ChenYuPlanar.cycleCurve_eq_range_union hPl huv hF₂E
  have hcross : U_Q ⊆
      TauCeti.filledHull (range (walkPath (γOf G p) P₁) ∪ range (walkPath (γOf G p) P₂)) \
        (range (walkPath (γOf G p) P₁) ∪ range (walkPath (γOf G p) P₂)) := by
    rwa [← hC₀_eq, ← TauCeti.jordanInside_def]
  have hfh_split : TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) =
      TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₁) ∪
        TauCeti.filledHull (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₂) := by
    rw [hC₀_eq, hC₁_eq, hC₂_eq]; exact htriad.filledHull_eq_union_of_crosscut hcross
  have hins_disj : Disjoint
      (TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₁))
      (TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₂)) := by
    rw [TauCeti.jordanInside_def, TauCeti.jordanInside_def, hC₁_eq, hC₂_eq]
    exact htriad.disjoint_inside_of_crosscut hcross
  have hins_sdiff :
      TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) \
        range (walkPath (γOf G p) Q) =
      TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₁) ∪
        TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₂) := by
    rw [TauCeti.jordanInside_def, TauCeti.jordanInside_def, TauCeti.jordanInside_def,
      hC₀_eq, hC₁_eq, hC₂_eq]
    exact htriad.inside_sdiff_range_eq_union_of_crosscut hcross
  have hF₁_in_sub : TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₁) ⊆
      TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) := fun z hz ↦ by
    have hmem : z ∈ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) \
        range (walkPath (γOf G p) Q) := by
      rw [hins_sdiff]; exact Or.inl hz
    exact hmem.1
  have hF₂_in_sub : TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₂) ⊆
      TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) := fun z hz ↦ by
    have hmem : z ∈ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) \
        range (walkPath (γOf G p) Q) := by
      rw [hins_sdiff]; exact Or.inr hz
    exact hmem.1
  have hJ₁_ne :=
    (ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hPl hF₁).jordanInside_nonempty
  have hJ₂_ne :=
    (ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hPl hF₂).jordanInside_nonempty
  have hF₁₂_ne : F₁ ≠ F₂ := fun hEq ↦ by
    obtain ⟨z, hz⟩ := hJ₁_ne; exact disjoint_left.mp hins_disj hz (hEq ▸ hz)
  have hF₁_not_er : F₁ ∉ S.faces.erase F₀ := fun hmem ↦ by
    obtain ⟨z, hz⟩ := hJ₁_ne
    exact disjoint_left.mp (S.disj F₁ (Finset.mem_erase.mp hmem).2 F₀ hF₀
      (Finset.mem_erase.mp hmem).1) hz (hF₁_in_sub hz)
  have hF₂_not_er : F₂ ∉ S.faces.erase F₀ := fun hmem ↦ by
    obtain ⟨z, hz⟩ := hJ₂_ne
    exact disjoint_left.mp (S.disj F₂ (Finset.mem_erase.mp hmem).2 F₀ hF₀
      (Finset.mem_erase.mp hmem).1) hz (hF₂_in_sub hz)
  let H' : G.Subgraph := H ⊔ Q.toSubgraph
  let faces' : Finset (List V) := insert F₁ (insert F₂ (S.faces.erase F₀))
  have hQ_range_disj_other : ∀ F ∈ S.faces.erase F₀,
      Disjoint (TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F))
        (range (walkPath (γOf G p) Q)) := by
    intro F hFer
    obtain ⟨hne, hF⟩ := Finset.mem_erase.mp hFer
    refine disjoint_left.mpr fun z hzF ⟨t, htz⟩ ↦ ?_
    subst htz
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : ℝ)) (b := 1) t.2 with
      ht0 | ht1 | ht
    · have ht' : t = 0 := Subtype.ext ht0
      rw [ht', (walkPath (γOf G p) Q).source] at hzF
      exact S.v_avoid F hF u hu hzF
    · have ht' : t = 1 := Subtype.ext ht1
      rw [ht', (walkPath (γOf G p) Q).target] at hzF
      exact S.v_avoid F hF v hv hzF
    · exact disjoint_left.mp (S.disj F hF F₀ hF₀ hne) hzF
        (hUQ_sub ⟨t, ⟨Subtype.mk_lt_mk.mpr ht.1, Subtype.mk_lt_mk.mpr ht.2⟩, rfl⟩)
  have hfilter_old : ∀ e ∈ H.edgeSet,
      (faces'.filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F)).card =
        (S.faces.filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F)).card := by
    intro e heH
    have he_notQ : e ∉ Q.edges := fun heQ ↦ hedge e heQ heH
    have hF₁_iff : e ∈ ChenYuPlanar.cycleEdgeSet F₁ ↔ e ∈ P₁.edges := by
      rw [hF₁E]; simp [he_notQ]
    have hF₂_iff : e ∈ ChenYuPlanar.cycleEdgeSet F₂ ↔ e ∈ P₂.edges := by
      rw [hF₂E]; simp [he_notQ]
    have her_eq : S.faces.filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F) =
        if e ∈ ChenYuPlanar.cycleEdgeSet F₀ then
          insert F₀ ((S.faces.erase F₀).filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F))
        else (S.faces.erase F₀).filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F) := by
      ext F; split_ifs with h0 <;> by_cases hEq : F = F₀
      · subst hEq; simp [hF₀, h0]
      · simp [Finset.mem_filter, Finset.mem_erase, hEq]
      · subst hEq; simp [h0]
      · simp [Finset.mem_filter, Finset.mem_erase, hEq]
    simp only [faces', Finset.filter_insert, hF₁_iff, hF₂_iff]
    by_cases he1 : e ∈ P₁.edges
    · have he2 : e ∉ P₂.edges := hE₁₂ e he1
      have he0 : e ∈ ChenYuPlanar.cycleEdgeSet F₀ := (hcovE e).mpr (.inl he1)
      simp only [he1, he2, ↓reduceIte, her_eq, he0]
      rw [Finset.card_insert_of_notMem (by simp [hF₁_not_er]),
        Finset.card_insert_of_notMem (by simp)]
    · by_cases he2 : e ∈ P₂.edges
      · have he0 : e ∈ ChenYuPlanar.cycleEdgeSet F₀ := (hcovE e).mpr (.inr he2)
        simp only [he1, he2, ↓reduceIte, her_eq, he0]
        rw [Finset.card_insert_of_notMem (by simp [hF₂_not_er]),
          Finset.card_insert_of_notMem (by simp)]
      · have he0 : e ∉ ChenYuPlanar.cycleEdgeSet F₀ := by rw [hcovE]; simp [he1, he2]
        simp only [he1, he2, ↓reduceIte, her_eq, he0]
  have hfilter_new : ∀ e ∈ Q.edges,
      (faces'.filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F)).card = 2 := by
    intro e heQ
    have he1 : e ∈ ChenYuPlanar.cycleEdgeSet F₁ := (hF₁E e).mpr (.inr heQ)
    have he2 : e ∈ ChenYuPlanar.cycleEdgeSet F₂ := (hF₂E e).mpr (.inr heQ)
    have her0 : (S.faces.erase F₀).filter (fun F ↦ e ∈ ChenYuPlanar.cycleEdgeSet F) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun F hFer heF ↦ hedge e heQ (S.cyc_edges F (Finset.mem_erase.mp hFer).2 heF)
    simp only [faces', Finset.filter_insert, he1, he2, ↓reduceIte, her0]
    exact Finset.card_pair hF₁₂_ne
  refine ⟨{
    outer_verts := fun x hx ↦ Or.inl (S.outer_verts x hx)
    outer_edges := S.outer_edges.trans (Subgraph.edgeSet_mono le_sup_left)
    faces := faces'
    cyc_G := fun F hF ↦ by
      simp only [faces', Finset.mem_insert, Finset.mem_erase] at hF
      rcases hF with rfl | rfl | ⟨_, hF⟩
      · exact hF₁
      · exact hF₂
      · exact S.cyc_G F hF
    cyc_edges := fun F hF e he ↦ by
      simp only [Subgraph.edgeSet_sup, Walk.mem_edges_toSubgraph, mem_union]
      simp only [faces', Finset.mem_insert, Finset.mem_erase] at hF
      rcases hF with rfl | rfl | ⟨_, hF⟩
      · exact ((hF₁E e).mp he).imp (fun h ↦ S.cyc_edges F₀ hF₀ ((hcovE e).mpr (.inl h))) id
      · exact ((hF₂E e).mp he).imp (fun h ↦ S.cyc_edges F₀ hF₀ ((hcovE e).mpr (.inr h))) id
      · exact Or.inl (S.cyc_edges F hF he)
    v_avoid := fun F hF w hw hz ↦ by
      simp only [Subgraph.verts_sup, Walk.mem_verts_toSubgraph, mem_union] at hw
      simp only [faces', Finset.mem_insert, Finset.mem_erase] at hF
      rcases hF with rfl | rfl | ⟨hne, hF⟩
      · have hz' : νOf p w ∈
            TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) \
              range (walkPath (γOf G p) Q) := by rw [hins_sdiff]; exact Or.inl hz
        exact hw.elim (fun hwH ↦ S.v_avoid F₀ hF₀ w hwH hz'.1)
          (fun hwQ ↦ hz'.2 (ChenYuPlanar.vertex_mem_range_walkPath hPl Q hwQ))
      · have hz' : νOf p w ∈
            TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) \
              range (walkPath (γOf G p) Q) := by rw [hins_sdiff]; exact Or.inr hz
        exact hw.elim (fun hwH ↦ S.v_avoid F₀ hF₀ w hwH hz'.1)
          (fun hwQ ↦ hz'.2 (ChenYuPlanar.vertex_mem_range_walkPath hPl Q hwQ))
      · exact hw.elim (fun hwH ↦ S.v_avoid F hF w hwH hz)
          (fun hwQ ↦ disjoint_left.mp (hQ_range_disj_other F (Finset.mem_erase.mpr ⟨hne, hF⟩))
            hz (ChenYuPlanar.vertex_mem_range_walkPath hPl Q hwQ))
    e_avoid := fun F hF x y hxy hxyH' ↦ by
      have hxy_or : H.Adj x y ∨ s(x, y) ∈ Q.edges := by
        rcases Subgraph.sup_adj.mp hxyH' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ((Walk.mem_edges_toSubgraph Q).mp (Subgraph.mem_edgeSet.mpr h2))
      have hsubQ : s(x, y) ∈ Q.edges →
          range (γOf G p hxy) ⊆ range (walkPath (γOf G p) Q) := fun hs z hz ↦
        (ChenYuPlanar.mem_range_walkPath_iff_edges hPl Q).mpr (.inr ⟨x, y, hxy, hs, hz⟩)
      simp only [faces', Finset.mem_insert, Finset.mem_erase] at hF
      rcases hF with rfl | rfl | ⟨hne, hF⟩
      · refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        have hz' : z ∈ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) \
            range (walkPath (γOf G p) Q) := by rw [hins_sdiff]; exact Or.inl hz1
        exact hxy_or.elim (fun hH ↦ disjoint_left.mp (S.e_avoid F₀ hF₀ hxy hH) hz'.1 hz2)
          (fun hQ' ↦ hz'.2 (hsubQ hQ' hz2))
      · refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        have hz' : z ∈ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (νOf p) (γOf G p) F₀) \
            range (walkPath (γOf G p) Q) := by rw [hins_sdiff]; exact Or.inr hz1
        exact hxy_or.elim (fun hH ↦ disjoint_left.mp (S.e_avoid F₀ hF₀ hxy hH) hz'.1 hz2)
          (fun hQ' ↦ hz'.2 (hsubQ hQ' hz2))
      · exact hxy_or.elim (fun hH ↦ S.e_avoid F hF hxy hH) fun hQ' ↦
          (hQ_range_disj_other F (Finset.mem_erase.mpr ⟨hne, hF⟩)).mono_right (hsubQ hQ')
    disj := fun A hA B hB hne ↦ by
      simp only [faces', Finset.mem_insert, Finset.mem_erase] at hA hB
      rcases hA with rfl | rfl | ⟨hA0, hA⟩ <;> rcases hB with rfl | rfl | ⟨hB0, hB⟩
      · exact (hne rfl).elim
      · exact hins_disj
      · exact (S.disj F₀ hF₀ B hB hB0.symm).mono_left hF₁_in_sub
      · exact hins_disj.symm
      · exact (hne rfl).elim
      · exact (S.disj F₀ hF₀ B hB hB0.symm).mono_left hF₂_in_sub
      · exact (S.disj A hA F₀ hF₀ hA0).mono_right hF₁_in_sub
      · exact (S.disj A hA F₀ hF₀ hA0).mono_right hF₂_in_sub
      · exact S.disj A hA B hB hne
    sub_outer := fun F hF ↦ by
      simp only [faces', Finset.mem_insert, Finset.mem_erase] at hF
      rcases hF with rfl | rfl | ⟨_, hF⟩
      · exact (hfh_split ▸ subset_union_left).trans (S.sub_outer F₀ hF₀)
      · exact (hfh_split ▸ subset_union_right).trans (S.sub_outer F₀ hF₀)
      · exact S.sub_outer F hF
    cov_outer := by
      rw [S.cov_outer]; ext z; simp only [faces', mem_iUnion, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨F, hF, hz⟩
        by_cases hEq : F = F₀
        · subst F; rcases hfh_split ▸ hz with h1 | h2
          · exact ⟨F₁, .inl rfl, h1⟩
          · exact ⟨F₂, .inr (.inl rfl), h2⟩
        · exact ⟨F, .inr (.inr ⟨hEq, hF⟩), hz⟩
      · rintro ⟨F, rfl | rfl | ⟨_, hF⟩, hz⟩
        · exact ⟨F₀, hF₀, hfh_split.symm ▸ .inl hz⟩
        · exact ⟨F₀, hF₀, hfh_split.symm ▸ .inr hz⟩
        · exact ⟨F, hF, hz⟩
    out_edge := fun e inst heH' heOut ↦ by
      have hconv : @Finset.filter _ _ inst faces' =
          @Finset.filter _ _ (Classical.decPred _) faces' :=
        @Finset.filter_congr _ _ _ inst (Classical.decPred _) faces' fun _ _ ↦ Iff.rfl
      rw [hconv, hfilter_old e (S.outer_edges heOut)]
      convert S.out_edge e (S.outer_edges heOut) heOut
    int_edge := fun e inst heH' heNot ↦ by
      have hconv : @Finset.filter _ _ inst faces' =
          @Finset.filter _ _ (Classical.decPred _) faces' :=
        @Finset.filter_congr _ _ _ inst (Classical.decPred _) faces' fun _ _ ↦ Iff.rfl
      rw [hconv]
      rcases (show e ∈ H.edgeSet ∨ e ∈ Q.edges by
        simpa [H', Subgraph.edgeSet_sup, Walk.mem_edges_toSubgraph] using heH') with heH | heQ
      · rw [hfilter_old e heH]; convert S.int_edge e heH heNot
      · exact hfilter_new e heQ
    v_chain := fun w hwH' e₁ he₁ e₂ he₂ hwe₁ hwe₂ ↦ by
      let Step' := fun f₁ f₂ : Sym2 V ↦ ∃ F ∈ faces', w ∈ F ∧ w ∈ f₁ ∧ w ∈ f₂ ∧
        f₁ ∈ ChenYuPlanar.cycleEdgeSet F ∧ f₂ ∈ ChenYuPlanar.cycleEdgeSet F
      have hF₁_mem : F₁ ∈ faces' := Finset.mem_insert_self _ _
      have hF₂_mem : F₂ ∈ faces' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hlift_step : ∀ {f₁ f₂ : Sym2 V},
          (∃ F ∈ S.faces, w ∈ F ∧ w ∈ f₁ ∧ w ∈ f₂ ∧
            f₁ ∈ ChenYuPlanar.cycleEdgeSet F ∧ f₂ ∈ ChenYuPlanar.cycleEdgeSet F) →
          Relation.ReflTransGen Step' f₁ f₂ := by
        rintro f₁ f₂ ⟨F, hF, hwF, hwf₁, hwf₂, hf₁, hf₂⟩
        by_cases hEq : F = F₀
        · subst F
          by_cases hwu : w = u ∨ w = v
          · obtain ⟨eQ, heQ, hweQ⟩ := exists_mem_edges_of_endpoint Q huv hwu
            have hw1 : w ∈ F₁ := (hF₁V w).mpr (.inr (by
              rcases hwu with rfl | rfl
              · exact Q.start_mem_support
              · exact Q.end_mem_support))
            have hw2 : w ∈ F₂ := (hF₂V w).mpr (.inr (by
              rcases hwu with rfl | rfl
              · exact Q.start_mem_support
              · exact Q.end_mem_support))
            have hlink : ∀ {f : Sym2 V}, w ∈ f → f ∈ ChenYuPlanar.cycleEdgeSet F₀ →
                Step' f eQ ∧ Step' eQ f := fun {f} hwf hf ↦ by
              rcases (hcovE f).mp hf with hp1 | hp2
              · exact ⟨⟨F₁, hF₁_mem, hw1, hwf, hweQ, (hF₁E f).mpr (.inl hp1),
                  (hF₁E eQ).mpr (.inr heQ)⟩,
                  ⟨F₁, hF₁_mem, hw1, hweQ, hwf, (hF₁E eQ).mpr (.inr heQ),
                  (hF₁E f).mpr (.inl hp1)⟩⟩
              · exact ⟨⟨F₂, hF₂_mem, hw2, hwf, hweQ, (hF₂E f).mpr (.inl hp2),
                  (hF₂E eQ).mpr (.inr heQ)⟩,
                  ⟨F₂, hF₂_mem, hw2, hweQ, hwf, (hF₂E eQ).mpr (.inr heQ),
                  (hF₂E f).mpr (.inl hp2)⟩⟩
            exact (Relation.ReflTransGen.single (hlink hwf₁ hf₁).1).trans
              (Relation.ReflTransGen.single (hlink hwf₂ hf₂).2)
          · push Not at hwu
            have hnotP₂_or_P₁ : ∀ {P : G.Walk u v} {f : Sym2 V},
                w ∉ P.support → w ∈ f → f ∉ P.edges := fun {P f} hnot hwf hf ↦
              Sym2.ind (fun x y hwf hf ↦ by
                rcases Sym2.mem_iff.mp hwf with rfl | rfl
                · exact hnot (P.fst_mem_support_of_mem_edges hf)
                · exact hnot (P.snd_mem_support_of_mem_edges hf)) f hwf hf
            rcases (hcovV w).mp hwF with hwP₁ | hwP₂
            · have hnot2 : w ∉ P₂.support := fun hw2 ↦
                (hV₁₂ w hwP₁ hw2).elim hwu.1 hwu.2
              have hf₁' : f₁ ∈ P₁.edges :=
                ((hcovE f₁).mp hf₁).resolve_right (hnotP₂_or_P₁ hnot2 hwf₁)
              have hf₂' : f₂ ∈ P₁.edges :=
                ((hcovE f₂).mp hf₂).resolve_right (hnotP₂_or_P₁ hnot2 hwf₂)
              exact Relation.ReflTransGen.single ⟨F₁, hF₁_mem, (hF₁V w).mpr (.inl hwP₁),
                hwf₁, hwf₂, (hF₁E f₁).mpr (.inl hf₁'), (hF₁E f₂).mpr (.inl hf₂')⟩
            · have hnot1 : w ∉ P₁.support := fun hw1 ↦
                (hV₁₂ w hw1 hwP₂).elim hwu.1 hwu.2
              have hf₁' : f₁ ∈ P₂.edges :=
                ((hcovE f₁).mp hf₁).resolve_left (hnotP₂_or_P₁ hnot1 hwf₁)
              have hf₂' : f₂ ∈ P₂.edges :=
                ((hcovE f₂).mp hf₂).resolve_left (hnotP₂_or_P₁ hnot1 hwf₂)
              exact Relation.ReflTransGen.single ⟨F₂, hF₂_mem, (hF₂V w).mpr (.inl hwP₂),
                hwf₁, hwf₂, (hF₂E f₁).mpr (.inl hf₁'), (hF₂E f₂).mpr (.inl hf₂')⟩
        · exact Relation.ReflTransGen.single
            ⟨F, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hEq, hF⟩)), hwF, hwf₁, hwf₂, hf₁, hf₂⟩
      have hlift : ∀ {g₁ g₂ : Sym2 V},
          Relation.ReflTransGen
            (fun f₁ f₂ ↦ ∃ F ∈ S.faces, w ∈ F ∧ w ∈ f₁ ∧ w ∈ f₂ ∧
              f₁ ∈ ChenYuPlanar.cycleEdgeSet F ∧ f₂ ∈ ChenYuPlanar.cycleEdgeSet F) g₁ g₂ →
          Relation.ReflTransGen Step' g₁ g₂ := fun hrel ↦ by
        induction hrel with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.trans (hlift_step hstep)
      have he_or : ∀ {e : Sym2 V}, e ∈ H'.edgeSet → e ∈ H.edgeSet ∨ e ∈ Q.edges := fun he ↦ by
        simpa [H', Subgraph.edgeSet_sup, Walk.mem_edges_toSubgraph] using he
      have hwQ_of_mem : ∀ {e : Sym2 V}, e ∈ Q.edges → w ∈ e → w ∈ Q.support := fun {e} ↦
        Sym2.ind (fun x y he hwe ↦ by
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact Q.fst_mem_support_of_mem_edges he
          · exact Q.snd_mem_support_of_mem_edges he) e
      have hwH_of_mem : ∀ {e : Sym2 V}, e ∈ H.edgeSet → w ∈ e → w ∈ H.verts := fun {e} ↦
        Sym2.ind (fun x y he hwe ↦ by
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact H.edge_vert (Subgraph.mem_edgeSet.mp he)
          · exact H.edge_vert (Subgraph.mem_edgeSet.mp he).symm) e
      by_cases hwH : w ∈ H.verts
      · have hto_H : ∀ {e : Sym2 V}, e ∈ H'.edgeSet → w ∈ e →
            ∃ eH ∈ H.edgeSet, w ∈ eH ∧
              Relation.ReflTransGen Step' e eH ∧ Relation.ReflTransGen Step' eH e := by
          intro e he hwe
          rcases he_or he with heH | heQ
          · exact ⟨e, heH, hwe, .refl, .refl⟩
          · have hwu : w = u ∨ w = v := by
              by_contra hnot; push Not at hnot
              exact hint w (hwQ_of_mem heQ hwe) hnot.1 hnot.2 hwH
            obtain ⟨eP, heP, hweP⟩ := exists_mem_edges_of_endpoint P₁ huv hwu
            have heP_H : eP ∈ H.edgeSet := S.cyc_edges F₀ hF₀ ((hcovE eP).mpr (.inl heP))
            have hw1 : w ∈ F₁ := (hF₁V w).mpr (.inr (hwQ_of_mem heQ hwe))
            exact ⟨eP, heP_H, hweP,
              .single ⟨F₁, hF₁_mem, hw1, hwe, hweP, (hF₁E e).mpr (.inr heQ),
                (hF₁E eP).mpr (.inl heP)⟩,
              .single ⟨F₁, hF₁_mem, hw1, hweP, hwe, (hF₁E eP).mpr (.inl heP),
                (hF₁E e).mpr (.inr heQ)⟩⟩
        obtain ⟨g₁, hg₁, hwg₁, hc₁, _⟩ := hto_H he₁ hwe₁
        obtain ⟨g₂, hg₂, hwg₂, _, hc₂⟩ := hto_H he₂ hwe₂
        exact (hc₁.trans (hlift (S.v_chain w hwH g₁ hg₁ g₂ hg₂ hwg₁ hwg₂))).trans hc₂
      · have he₁Q : e₁ ∈ Q.edges := (he_or he₁).resolve_left fun h ↦ hwH (hwH_of_mem h hwe₁)
        have he₂Q : e₂ ∈ Q.edges := (he_or he₂).resolve_left fun h ↦ hwH (hwH_of_mem h hwe₂)
        exact .single ⟨F₁, hF₁_mem, (hF₁V w).mpr (.inr (hwQ_of_mem he₁Q hwe₁)),
          hwe₁, hwe₂, (hF₁E e₁).mpr (.inr he₁Q), (hF₁E e₂).mpr (.inr he₂Q)⟩
    f_conn := fun A hA B hB ↦ by
      let FRel' := fun X Y : List V ↦ X ∈ faces' ∧ Y ∈ faces' ∧
        ∃ e, e ∈ ChenYuPlanar.cycleEdgeSet X ∧ e ∈ ChenYuPlanar.cycleEdgeSet Y
      have hF₁_mem : F₁ ∈ faces' := Finset.mem_insert_self _ _
      have hF₂_mem : F₂ ∈ faces' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      obtain ⟨eQ, heQ, _⟩ := exists_mem_edges_of_endpoint Q huv (.inl rfl)
      have h₁₂ : FRel' F₁ F₂ :=
        ⟨hF₁_mem, hF₂_mem, eQ, (hF₁E eQ).mpr (.inr heQ), (hF₂E eQ).mpr (.inr heQ)⟩
      have h₂₁ : FRel' F₂ F₁ :=
        ⟨hF₂_mem, hF₁_mem, eQ, (hF₂E eQ).mpr (.inr heQ), (hF₁E eQ).mpr (.inr heQ)⟩
      let φ : List V → List V := fun X ↦ if X = F₀ then F₁ else X
      have hφ_mem : ∀ X ∈ S.faces, φ X ∈ faces' := fun X hX ↦ by
        dsimp [φ]; split_ifs with hEq
        · exact hF₁_mem
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hEq, hX⟩))
      have hφ_step : ∀ {X Y : List V},
          (X ∈ S.faces ∧ Y ∈ S.faces ∧
            ∃ e, e ∈ ChenYuPlanar.cycleEdgeSet X ∧ e ∈ ChenYuPlanar.cycleEdgeSet Y) →
          Relation.ReflTransGen FRel' (φ X) (φ Y) := by
        rintro X Y ⟨hX, hY, e, heX, heY⟩
        dsimp [φ]
        split_ifs with hX0 hY0 hY0
        · exact .refl
        · subst hX0; have hYm := hφ_mem Y hY; simp only [φ, hY0, ↓reduceIte] at hYm
          rcases (hcovE e).mp heX with hp1 | hp2
          · exact Relation.ReflTransGen.single ⟨hF₁_mem, hYm, e, (hF₁E e).mpr (.inl hp1), heY⟩
          · exact (Relation.ReflTransGen.single h₁₂).trans
              (Relation.ReflTransGen.single ⟨hF₂_mem, hYm, e, (hF₂E e).mpr (.inl hp2), heY⟩)
        · subst hY0; have hXm := hφ_mem X hX; simp only [φ, hX0, ↓reduceIte] at hXm
          rcases (hcovE e).mp heY with hp1 | hp2
          · exact Relation.ReflTransGen.single ⟨hXm, hF₁_mem, e, heX, (hF₁E e).mpr (.inl hp1)⟩
          · exact (Relation.ReflTransGen.single
              ⟨hXm, hF₂_mem, e, heX, (hF₂E e).mpr (.inl hp2)⟩).trans
              (Relation.ReflTransGen.single h₂₁)
        · have hXm := hφ_mem X hX; simp only [φ, hX0, ↓reduceIte] at hXm
          have hYm := hφ_mem Y hY; simp only [φ, hY0, ↓reduceIte] at hYm
          exact .single ⟨hXm, hYm, e, heX, heY⟩
      have hφ_chain : ∀ X ∈ S.faces, ∀ Y ∈ S.faces,
          Relation.ReflTransGen FRel' (φ X) (φ Y) := fun X hX Y hY ↦ by
        have hrel := S.f_conn X hX Y hY
        clear hY
        induction hrel with
        | refl => exact .refl
        | tail _ hst ih => exact ih.trans (hφ_step hst)
      have hto_F₁ : ∀ X ∈ faces',
          Relation.ReflTransGen FRel' X F₁ ∧ Relation.ReflTransGen FRel' F₁ X := by
        intro X hX
        simp only [faces', Finset.mem_insert, Finset.mem_erase] at hX
        rcases hX with rfl | rfl | ⟨hne, hX⟩
        · exact ⟨.refl, .refl⟩
        · exact ⟨.single h₂₁, .single h₁₂⟩
        · have h1 := hφ_chain X hX F₀ hF₀
          have h2 := hφ_chain F₀ hF₀ X hX
          dsimp [φ] at h1 h2
          simp only [hne, ↓reduceIte] at h1 h2
          exact ⟨h1, h2⟩
      exact (hto_F₁ A hA).1.trans (hto_F₁ B hB).2
    euler := by
      have hfaces_card : faces'.card = S.faces.card + 1 := by
        dsimp [faces']
        rw [Finset.card_insert_of_notMem (by simp [hF₁₂_ne, hF₁_not_er]),
          Finset.card_insert_of_notMem hF₂_not_er]
        have her := Finset.card_erase_add_one hF₀
        omega
      have hQ_len_pos : 1 ≤ Q.length := by
        cases Q with
        | nil => exact (huv rfl).elim
        | cons _ _ => simp
      have hE_ncard : (H ⊔ Q.toSubgraph).edgeSet.ncard = H.edgeSet.ncard + Q.length := by
        have hEq : (H ⊔ Q.toSubgraph).edgeSet = H.edgeSet ∪ {e | e ∈ Q.edges} := by
          ext e; simp [Subgraph.edgeSet_sup]
        have hdj : Disjoint H.edgeSet {e | e ∈ Q.edges} :=
          disjoint_left.mpr fun e heH heQ ↦ hedge e heQ heH
        rw [hEq, Set.ncard_union_eq hdj, ncard_setOf_mem_list hQ.edges_nodup, Walk.length_edges]
      have hV_ncard : (H ⊔ Q.toSubgraph).verts.ncard + 1 = H.verts.ncard + Q.length := by
        let IQ : Set V := {w | w ∈ Q.support} \ ({u, v} : Set V)
        have hV_eq : (H ⊔ Q.toSubgraph).verts = H.verts ∪ IQ := by
          ext w
          simp only [Subgraph.verts_sup, Walk.mem_verts_toSubgraph, IQ, mem_union, mem_sdiff,
            mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro (hwH | hwQ)
            · exact .inl hwH
            · by_cases heq : w = u ∨ w = v
              · exact .inl (heq.elim (· ▸ hu) (· ▸ hv))
              · exact .inr ⟨hwQ, heq⟩
          · rintro (hwH | ⟨hwQ, _⟩) <;> [exact .inl hwH; exact .inr hwQ]
        have hdjV : Disjoint H.verts IQ :=
          disjoint_right.mpr fun w ⟨hwQ, hnot⟩ hwH ↦
            hint w hwQ (fun h ↦ hnot (.inl h)) (fun h ↦ hnot (.inr h)) hwH
        have huv_sub : ({u, v} : Set V) ⊆ {w | w ∈ Q.support} := by
          rintro w (rfl | rfl)
          · exact Q.start_mem_support
          · exact Q.end_mem_support
        have hQ_supp_ncard : ({w | w ∈ Q.support} : Set V).ncard = Q.length + 1 := by
          rw [ncard_setOf_mem_list hQ.support_nodup, Walk.length_support]
        have hIQ_add : IQ.ncard + 2 = Q.length + 1 := by
          have hu_split := Set.ncard_sdiff_add_ncard_of_subset huv_sub
          rw [Set.ncard_pair huv, hQ_supp_ncard] at hu_split
          exact hu_split
        rw [hV_eq, Set.ncard_union_eq hdjV]; omega
      have heu := S.euler; omega
  }⟩

/-- **Existence of polygonal face decomposition for 2-connected matchstick drawings**: every
finite $2$-vertex-connected simple graph `G` equipped with a matchstick drawing `p` admits a
`MatchstickFaceDecomp G p` (`main.tex:181`). -/
theorem IsMatchstickDrawing.exists_faceDecomp [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p)
    (h2 : G.IsVertexConnected 2) : Nonempty (MatchstickFaceDecomp G p) := by
  classical
  obtain ⟨C_out, hOut⟩ := ChenYuPlanar.exists_isOuterCycleDrawing h2 hD.isPlanarDrawing
  obtain ⟨u₀, c_out, hc_out, hV_init, hE_init⟩ := exists_cycle_walk_of_isSimpleCycle hOut.cycle
  obtain ⟨d, hd_open, hinit_eq⟩ := h2.exists_isOpen_earDecomposition_initial_eq c_out hc_out
  have hbase : Nonempty (SubgraphFaceDecomp G p C_out d.initial) := by
    rw [hinit_eq]
    refine ⟨{
      outer_verts := fun x hx ↦ by rw [hV_init]; exact hx
      outer_edges := fun e he ↦ by rw [hE_init]; exact he
      faces := {C_out}
      cyc_G := fun F hF ↦ by rw [Finset.mem_singleton.mp hF]; exact hOut.cycle
      cyc_edges := fun F hF e he ↦ by
        rw [Finset.mem_singleton.mp hF] at he
        rw [hE_init]; exact he
      v_avoid := fun F hF w hw hin ↦ by
        rw [Finset.mem_singleton.mp hF] at hin
        rw [hV_init] at hw
        exact (TauCeti.mem_jordanInside_iff.mp hin).2 (hOut.cycle.vertex_mem_cycleCurve hw)
      e_avoid := fun F hF x y hxy hxyH ↦ by
        rw [Finset.mem_singleton.mp hF]
        have heC : s(x, y) ∈ ChenYuPlanar.cycleEdgeSet C_out := by
          rw [← hE_init]; exact Subgraph.mem_edgeSet.mpr hxyH
        exact (TauCeti.disjoint_jordanInside_self _).mono_right
          (ChenYuPlanar.edge_range_subset_cycleCurve hxy heC)
      disj := fun F₁ h₁ F₂ h₂ hne ↦ by
        rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂] at hne; exact (hne rfl).elim
      sub_outer := fun F hF ↦ by rw [Finset.mem_singleton.mp hF]
      cov_outer := by simp
      out_edge := fun e inst _ heOut ↦ by
        have hconv : @Finset.filter _ _ inst {C_out} =
            @Finset.filter _ _ (Classical.decPred _) {C_out} :=
          @Finset.filter_congr _ _ _ inst (Classical.decPred _) {C_out} fun _ _ ↦ Iff.rfl
        simp only [hconv, Finset.filter_singleton, heOut, ↓reduceIte, Finset.card_singleton]
      int_edge := fun e _ heH heNot ↦ by rw [hE_init] at heH; exact (heNot heH).elim
      v_chain := fun v hv e₁ he₁ e₂ he₂ hve₁ hve₂ ↦ by
        rw [hV_init] at hv; rw [hE_init] at he₁ he₂
        exact .single ⟨C_out, Finset.mem_singleton_self _, hv, hve₁, hve₂, he₁, he₂⟩
      f_conn := fun F₁ h₁ F₂ h₂ ↦ by
        rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂]
      euler := by
        rw [hV_init, hE_init, ncard_setOf_mem_list hOut.cycle.1,
          ncard_cycleEdgeSet hOut.cycle, Finset.card_singleton]
    }⟩
  have htop : Nonempty (SubgraphFaceDecomp G p C_out (⊤ : G.Subgraph)) :=
    d.final_induction (P := fun H ↦ Nonempty (SubgraphFaceDecomp G p C_out H)) hbase
      fun i ⟨S⟩ ↦ by
      have hk := hd_open.earAt_kind_eq_open i
      cases he : d.earAt i with
      | closed _ _ _ _ => rw [he] at hk; simp at hk
      | «open» Q hQ hu hv huv hint hedge =>
        rw [SimpleGraph.Ear.adjoin_def, SimpleGraph.Ear.toSubgraph_open]
        exact subgraphFaceDecomp_adjoin_open hD hOut S Q hQ hu hv huv hint hedge
  obtain ⟨S⟩ := htop
  refine ⟨{
    matchstick := hD
    outerCycle := C_out
    outer_isOuterCycle := hOut
    innerFaces := S.faces
    inner_isSimpleCycle := S.cyc_G
    inner_open_vertex_notMem := fun C hC v ↦ by
      rw [hD.openEnclosedRegion_cyclePolygon (S.cyc_G C hC), mem_preimage]
      exact S.v_avoid C hC v trivial
    inner_open_disjoint_segment := fun C hC u v huv ↦ by
      rw [hD.openEnclosedRegion_cyclePolygon (S.cyc_G C hC)]
      refine disjoint_left.mpr fun x hx hseg ↦ ?_
      have hmem : planeToComplexL2 x ∈ range (γOf G p huv) := by
        rw [γOf, range_straightLineArc]; exact mem_image_of_mem _ hseg
      exact disjoint_left.mp (S.e_avoid C hC huv (Subgraph.top_adj.mpr huv)) hx hmem
    inner_open_pairwise_disjoint := fun C₁ h₁ C₂ h₂ hne ↦ by
      rw [hD.openEnclosedRegion_cyclePolygon (S.cyc_G C₁ h₁),
        hD.openEnclosedRegion_cyclePolygon (S.cyc_G C₂ h₂)]
      exact (S.disj C₁ h₁ C₂ h₂ hne).preimage planeToComplexL2
    inner_enclosed_subset_outer := fun C hC ↦ by
      rw [hD.enclosedRegion_cyclePolygon (S.cyc_G C hC), hD.enclosedRegion_cyclePolygon hOut.cycle]
      exact preimage_mono (S.sub_outer C hC)
    enclosed_eq_biUnion := by
      rw [hD.enclosedRegion_cyclePolygon hOut.cycle, S.cov_outer, preimage_iUnion₂]
      exact iUnion₂_congr fun C hC ↦ (hD.enclosedRegion_cyclePolygon (S.cyc_G C hC)).symm
    outer_edge_unique_inner := fun e _ heG heOut ↦
      S.out_edge e (by simpa using heG) heOut
    interior_edge_two_inner := fun e _ heG heNot ↦
      S.int_edge e (by simpa using heG) heNot
    vertex_innerFaces_chain := fun v e₁ e₂ he₁ he₂ hve₁ hve₂ ↦
      S.v_chain v trivial e₁ (by simpa using he₁) e₂ (by simpa using he₂) hve₁ hve₂
    innerFaces_connected := fun C₁ C₂ h₁ h₂ ↦ S.f_conn C₁ h₁ C₂ h₂
    euler_formula := by
      have heu := S.euler
      rwa [Subgraph.verts_top, Set.ncard_univ, Subgraph.edgeSet_top] at heu
  }⟩

/-- Chosen polygonal face decomposition of a finite $2$-connected matchstick drawing `(G, p)`. -/
noncomputable def IsMatchstickDrawing.faceDecomp [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p)
    (h2 : G.IsVertexConnected 2) : MatchstickFaceDecomp G p :=
  Classical.choice (hD.exists_faceDecomp h2)

/-- Standard unit-edge equilateral triangle vertex placement in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def equilateralTrianglePlacement : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]]

/-- Explicit unfolding of `equilateralTrianglePlacement`. -/
theorem equilateralTrianglePlacement_def :
    equilateralTrianglePlacement = ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]] := by rfl

/-- `equilateralTrianglePlacement` forms a penny (and hence matchstick) drawing of
`completeGraph (Fin 3)`. -/
theorem isMatchstickDrawing_completeGraph_fin3 :
    IsMatchstickDrawing (completeGraph (Fin 3)) equilateralTrianglePlacement := by
  have hdist : ∀ ⦃u v : Fin 3⦄, u ≠ v →
      Dist.dist (equilateralTrianglePlacement u) (equilateralTrianglePlacement v) = 1 := by
    intro u v huv
    have hsq : Dist.dist (equilateralTrianglePlacement u)
        (equilateralTrianglePlacement v) ^ 2 = 1 := by
      have h01 : Dist.dist (!₂[(0 : ℝ), 0]) (!₂[1, 0]) ^ 2 = 1 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two]
        simp
      have h02 : Dist.dist (!₂[(0 : ℝ), 0]) (!₂[1 / 2, Real.sqrt 3 / 2]) ^ 2 = 1 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two]
        simp [Real.dist_eq, div_pow]; norm_num
      have h12 : Dist.dist (!₂[(1 : ℝ), 0]) (!₂[1 / 2, Real.sqrt 3 / 2]) ^ 2 = 1 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two]
        simp [Real.dist_eq, div_pow]; norm_num
      rw [equilateralTrianglePlacement_def]
      fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · exact h01
      · exact h02
      · rw [_root_.dist_comm]; exact h01
      · exact (huv rfl).elim
      · exact h12
      · rw [_root_.dist_comm]; exact h02
      · rw [_root_.dist_comm]; exact h12
      · exact (huv rfl).elim
    nlinarith [dist_nonneg (x := equilateralTrianglePlacement u)
      (y := equilateralTrianglePlacement v)]
  exact (IsPennyDrawing.of_dist_eq_one_of_pairwise_one_le_dist
    (fun _ _ hadj ↦ hdist hadj) (fun _ _ huv ↦ (hdist huv).ge)).isMatchstickDrawing

/-- `completeGraph (Fin 3)` is $2$-vertex-connected. -/
theorem isVertexConnected_two_completeGraph_fin3 :
    (completeGraph (Fin 3)).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by norm_num, fun s _ x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact Reachable.refl _
  · exact Adj.reachable (Subtype.coe_ne_coe.mpr hxy)

/-- Non-vacuous concrete `MatchstickFaceDecomp` instantiated on `completeGraph (Fin 3)`. -/
noncomputable def equilateralTriangleMatchstickFaceDecomp :
    MatchstickFaceDecomp (completeGraph (Fin 3)) equilateralTrianglePlacement :=
  isMatchstickDrawing_completeGraph_fin3.faceDecomp isVertexConnected_two_completeGraph_fin3

/-- On `completeGraph (Fin 3)`, the outer boundary has length `3` and face excess `0`. -/
theorem outerLength_and_faceExcess_equilateralTriangle :
    equilateralTriangleMatchstickFaceDecomp.outerLength = 3 ∧
      equilateralTriangleMatchstickFaceDecomp.faceExcess = 0 := by
  have hid := equilateralTriangleMatchstickFaceDecomp.ncard_edgeSet_add_outerLength_add_faceExcess
  have hb := equilateralTriangleMatchstickFaceDecomp.three_le_outerLength
  have hn : Nat.card (Fin 3) = 3 := Nat.card_fin 3
  have he : (completeGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card']
    have hcard : ((completeGraph (Fin 3)).edgeSet.toFinset).card =
        (completeGraph (Fin 3)).edgeFinset.card := by
      congr 1
    rw [hcard]
    decide
  omega

end ExistenceAndWitness

end Papers.arxiv_2209_09800
