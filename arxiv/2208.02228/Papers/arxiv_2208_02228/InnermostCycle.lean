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
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarEmbed
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.InfiniteMap

/-!
# Jordan-Separating 7-Cycle Restriction $C_{\mathrm{in}}$ and Innermost Cycles

Formalizes the planar subgraph surgery $C_{\mathrm{in}}$ inside a Jordan-separating `7`-cycle `C`
and the existence of an innermost Jordan-separating `7`-cycle in Cranston and Mahmoud,
*5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles* (`arXiv:2208.02228`,
`main7.tex` lines 452–657, specifically lines 542–555), proved
under standard Lean axioms:

- **Jordan side sets**: `interiorVertexSet`, `exteriorVertexSet`, `closedInteriorVertexSet`.
- **Induced plane graph $(C_{\mathrm{in}}, R_{\mathrm{in}}, f_0)$**: connectedness, `rot`/`facePerm`
  lifting, `interiorOuterFace`, and `isTypeTwoPlaneGraph_interiorRotationScheme`.
- **Innermost separating `7`-cycle**: `exists_innermost_jordanSeparatingSevenCycle`.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph

section SideVertexSets

variable {V : Type*}

/-- Vertices strictly inside `C` under Jordan side coloring `χ`. -/
def interiorVertexSet {G : SimpleGraph V} (C : List V) (χ : G.Dart → Bool) : Set V :=
  {u | u ∉ C ∧ ∃ d : G.Dart, d.fst = u ∧ χ d = true}

@[simp] lemma mem_interiorVertexSet_iff {G : SimpleGraph V} (C : List V) (χ : G.Dart → Bool)
    (u : V) : u ∈ interiorVertexSet C χ ↔ u ∉ C ∧ ∃ d : G.Dart, d.fst = u ∧ χ d = true := Iff.rfl

/-- Vertices strictly outside `C` under Jordan side coloring `χ`. -/
def exteriorVertexSet {G : SimpleGraph V} (C : List V) (χ : G.Dart → Bool) : Set V :=
  {u | u ∉ C ∧ ∃ d : G.Dart, d.fst = u ∧ χ d = false}

@[simp] lemma mem_exteriorVertexSet_iff {G : SimpleGraph V} (C : List V) (χ : G.Dart → Bool)
    (u : V) : u ∈ exteriorVertexSet C χ ↔ u ∉ C ∧ ∃ d : G.Dart, d.fst = u ∧ χ d = false := Iff.rfl

/-- Vertices on or inside `C` under Jordan side coloring `χ`, inducing $C_{\mathrm{in}}$. -/
def closedInteriorVertexSet {G : SimpleGraph V} (C : List V) (χ : G.Dart → Bool) : Set V :=
  {u | u ∈ C} ∪ interiorVertexSet C χ

@[simp] lemma mem_closedInteriorVertexSet_iff {G : SimpleGraph V} (C : List V)
    (χ : G.Dart → Bool) (u : V) :
    u ∈ closedInteriorVertexSet C χ ↔ u ∈ C ∨ u ∈ interiorVertexSet C χ := Iff.rfl

/-- Every outgoing dart at a vertex of `interiorVertexSet C χ` has Jordan color `true`. -/
lemma cycleSide_eq_true_of_mem_interiorVertexSet {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hχ : IsCycleSide R C χ) {u : V}
    (hu : u ∈ interiorVertexSet C χ) {d : G.Dart} (hd : d.fst = u) : χ d = true := by
  rcases hu with ⟨huC, d₀, hd₀_fst, hd₀_col⟩
  exact (hχ.eq_of_fst_eq_of_not_mem (hd.trans hd₀_fst.symm) (hd ▸ huC)).trans hd₀_col

/-- Every outgoing dart at a vertex of `exteriorVertexSet C χ` has Jordan color `false`. -/
lemma cycleSide_eq_false_of_mem_exteriorVertexSet {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hχ : IsCycleSide R C χ) {u : V}
    (hu : u ∈ exteriorVertexSet C χ) {d : G.Dart} (hd : d.fst = u) : χ d = false := by
  rcases hu with ⟨huC, d₀, hd₀_fst, hd₀_col⟩
  exact (hχ.eq_of_fst_eq_of_not_mem (hd.trans hd₀_fst.symm) (hd ▸ huC)).trans hd₀_col

/-- `interiorVertexSet C χ` and `exteriorVertexSet C χ` are disjoint. -/
lemma not_mem_exteriorVertexSet_of_mem_interiorVertexSet {G : SimpleGraph V}
    {R : G.RotationScheme} {C : List V} {χ : G.Dart → Bool} (hχ : IsCycleSide R C χ) {u : V}
    (hu : u ∈ interiorVertexSet C χ) : u ∉ exteriorVertexSet C χ := fun ⟨_, _d, hd_fst, hd_col⟩ ↦
  Bool.noConfusion ((cycleSide_eq_true_of_mem_interiorVertexSet hχ hu hd_fst).symm.trans hd_col)

/-- Every neighbor of an interior vertex lies in `closedInteriorVertexSet C χ`. -/
lemma mem_closedInteriorVertexSet_of_adj {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hχ : IsCycleSide R C χ) {u v : V}
    (hu : u ∈ interiorVertexSet C χ) (hadj : G.Adj u v) : v ∈ closedInteriorVertexSet C χ := by
  by_cases hvC : v ∈ C
  · exact Or.inl hvC
  · exact Or.inr ⟨hvC, (⟨(u, v), hadj⟩ : G.Dart).symm, rfl,
      (hχ.2.1 _ fun hm ↦ hu.1 (mem_of_mem_cycleEdgeSet hm).1).trans
        (cycleSide_eq_true_of_mem_interiorVertexSet hχ hu rfl)⟩

/-- Every neighbor of an exterior vertex off `C` also lies in `exteriorVertexSet C χ`. -/
lemma mem_exteriorVertexSet_of_adj_of_not_mem {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hχ : IsCycleSide R C χ) {u v : V}
    (hu : u ∈ exteriorVertexSet C χ) (hadj : G.Adj u v) (hvC : v ∉ C) :
    v ∈ exteriorVertexSet C χ :=
  ⟨hvC, (⟨(u, v), hadj⟩ : G.Dart).symm, rfl,
    (hχ.2.1 _ fun hm ↦ hu.1 (mem_of_mem_cycleEdgeSet hm).1).trans
      (cycleSide_eq_false_of_mem_exteriorVertexSet hχ hu rfl)⟩

/-- Under $\delta(G) \ge 3$, the complement of `closedInteriorVertexSet C χ` is
`exteriorVertexSet C χ`. -/
lemma not_mem_closedInteriorVertexSet_iff [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} {C : List V} {χ : G.Dart → Bool} (hmin : 3 ≤ minDeg G)
    (hχ : IsCycleSide R C χ) (u : V) :
    u ∉ closedInteriorVertexSet C χ ↔ u ∈ exteriorVertexSet C χ := by
  refine ⟨fun hnot ↦ ?_, fun hex hc ↦
    hc.elim hex.1 (fun huI ↦ not_mem_exteriorVertexSet_of_mem_interiorVertexSet hχ huI hex)⟩
  have hdeg : 3 ≤ (G.neighborSet u).ncard := (le_minDeg_iff G 3).mp hmin u
  obtain ⟨w, hw⟩ : (G.neighborSet u).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  let d : G.Dart := ⟨(u, w), hw⟩
  exact (Bool.eq_false_or_eq_true (χ d)).elim
    (fun hcol ↦ (hnot (Or.inr ⟨fun h ↦ hnot (Or.inl h), d, rfl, hcol⟩)).elim)
    (fun hcol ↦ ⟨fun h ↦ hnot (Or.inl h), d, rfl, hcol⟩)

/-- Both `interiorVertexSet C χ` and `exteriorVertexSet C χ` are nonempty for a Jordan-separating
`7`-cycle. -/
lemma nonempty_interior_and_exterior_of_jordanSeparating {G : SimpleGraph V}
    {R : G.RotationScheme} {C : List V} {χ : G.Dart → Bool}
    (hJ : IsJordanSeparatingSevenCycle R C χ) :
    (interiorVertexSet C χ).Nonempty ∧ (exteriorVertexSet C χ).Nonempty := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with
    ⟨_, _, _, _, ⟨u, huC, du, hdu_fst, _, hdu_col⟩, ⟨w, hwC, dw, hdw_fst, _, hdw_col⟩⟩
  exact ⟨⟨u, huC, du, hdu_fst, hdu_col⟩, ⟨w, hwC, dw, hdw_fst, hdw_col⟩⟩

/-- At an interior vertex `x`, the degree in $C_{\mathrm{in}}$ equals the ambient degree in `G`. -/
lemma ncard_neighborSet_induce_closedInterior_eq {G : SimpleGraph V}
    {R : G.RotationScheme} {C : List V} {χ : G.Dart → Bool} (hχ : IsCycleSide R C χ)
    {x : closedInteriorVertexSet C χ} (hx : x.1 ∈ interiorVertexSet C χ) :
    ((G.induce (closedInteriorVertexSet C χ)).neighborSet x).ncard =
      (G.neighborSet x.1).ncard := by
  let e : (G.induce (closedInteriorVertexSet C χ)).neighborSet x ≃ G.neighborSet x.1 :=
    ⟨fun y ↦ ⟨y.1.1, y.2⟩, fun y ↦ ⟨⟨y.1, mem_closedInteriorVertexSet_of_adj hχ hx y.2⟩, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Set.ncard_def _).trans ((Nat.card_coe_set_eq _).symm.trans
    ((Nat.card_congr e).trans ((Nat.card_coe_set_eq _).trans (Set.ncard_def _).symm)))

end SideVertexSets

section ConnectednessAndPlanarSurgery

variable {V : Type*}

/-- Lifting characterization of `IsClosedSeqWalk` from an induced subgraph `G.induce S` to `G`. -/
lemma induce_isClosedSeqWalk_iff {G : SimpleGraph V} {S : Set V} {L : List S} :
    (G.induce S).IsClosedSeqWalk L ↔ G.IsClosedSeqWalk (L.map Subtype.val) := by
  have hstep : ∀ a b : S, (G.induce S).WalkStep a b ↔ G.WalkStep a.1 b.1 := fun _ _ ↦ by
    rw [walkStep_iff, walkStep_iff, Subtype.ext_iff]; rfl
  have hchain : ∀ M : List S,
      M.IsChain (G.induce S).WalkStep ↔ (M.map Subtype.val).IsChain G.WalkStep := fun M ↦ by
    induction M with
    | nil => simp
    | cons a t ih => cases t with
      | nil => simp
      | cons b _ =>
        simp only [List.map_cons, List.isChain_cons_cons]; exact and_congr (hstep a b) ih
  rw [isClosedSeqWalk_iff, isClosedSeqWalk_iff]
  refine ⟨fun ⟨hL, hc, hhl⟩ ↦ ⟨fun h ↦ hL (List.map_eq_nil_iff.mp h), (hchain L).mp hc, ?_⟩,
    fun ⟨hmap, hc, hhl⟩ ↦ ⟨by rintro rfl; exact hmap rfl, (hchain L).mpr hc, ?_⟩⟩
  · rw [List.head_map, List.getLast_map]; exact (hstep _ _).mp hhl
  · rw [List.head_map, List.getLast_map] at hhl; exact (hstep _ _).mpr hhl

private lemma induce_reachable_to_cycle_of_walk {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hχ : IsCycleSide R C χ) :
    ∀ {u w : V} (q : G.Walk u w) (hu : u ∈ interiorVertexSet C χ) (hw : w ∈ C),
      (∀ x ∈ q.support.dropLast, x ∉ C) →
      (G.induce (closedInteriorVertexSet C χ)).Reachable ⟨u, Or.inr hu⟩ ⟨w, Or.inl hw⟩
  | _, _, .nil, hu, hw, _ => (hu.1 hw).elim
  | u, w, .cons (v := b) hub r, hu, hw, hdrop => by
    cases r with
    | nil => exact Adj.reachable hub
    | cons hbc r' =>
      have hb_in : b ∈ interiorVertexSet C χ := (mem_closedInteriorVertexSet_of_adj hχ hu hub
        ).resolve_left (hdrop b (by simp [List.dropLast_cons_of_ne_nil]))
      exact (Adj.reachable (G := G.induce (closedInteriorVertexSet C χ))
        (u := ⟨u, Or.inr hu⟩) (v := ⟨b, Or.inr hb_in⟩) hub).trans
          (induce_reachable_to_cycle_of_walk hχ (.cons hbc r') hb_in hw fun x hx ↦
            hdrop x (by rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (by simp)]
                        exact List.mem_cons_of_mem _ hx))

/-- If `G` is connected and `(C, χ)` is a Jordan-separating `7`-cycle, $C_{\mathrm{in}}$ is
connected. -/
theorem connected_induce_closedInteriorVertexSet {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hconn : G.Connected)
    (hJ : IsJordanSeparatingSevenCycle R C χ) :
    (G.induce (closedInteriorVertexSet C χ)).Connected := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨hcl, _, hlen, hχ, _, _⟩
  let A := closedInteriorVertexSet C χ
  let c₀ : V := C[0]'(by omega)
  have hc₀ : c₀ ∈ C := List.getElem_mem _
  let C_in : List A := C.attach.map (fun z ↦ ⟨z.1, Or.inl z.2⟩)
  have hcl_in : (G.induce A).IsClosedSeqWalk C_in :=
    induce_isClosedSeqWalk_iff.mpr (by simpa [C_in, List.map_map, Function.comp_def] using hcl)
  have hmem_Cin : ∀ {v : V} (hv : v ∈ C), (⟨v, Or.inl hv⟩ : A) ∈ C_in := fun hv ↦
    List.mem_map.mpr ⟨⟨_, hv⟩, List.mem_attach _ _, rfl⟩
  have hreach_x0 : ∀ x : A, (G.induce A).Reachable x ⟨c₀, Or.inl hc₀⟩ := by
    rintro ⟨u, huC | huI⟩
    · exact reachable_of_mem_isClosedSeqWalk hcl_in (hmem_Cin huC) (hmem_Cin hc₀)
    · obtain ⟨p⟩ := hconn.preconnected u c₀
      obtain ⟨w, q, hwC, hdrop, -⟩ := exists_first_hit_walk (T := {v : V | v ∈ C}) p hc₀
      exact (induce_reachable_to_cycle_of_walk hχ q huI hwC hdrop).trans
        (reachable_of_mem_isClosedSeqWalk hcl_in (hmem_Cin hwC) (hmem_Cin hc₀))
  exact { preconnected := fun x y ↦ (hreach_x0 x).trans (hreach_x0 y).symm
          nonempty := ⟨⟨c₀, Or.inl hc₀⟩⟩ }

private lemma deleteEdgeDart_rot_of_both_mem {G : SimpleGraph V} (R : G.RotationScheme)
    {A : Set V} (d₁ : G.Dart) (hd₁_out : d₁.fst ∉ A ∨ d₁.snd ∉ A)
    (d : (G.deleteEdges {d₁.edge}).Dart) (hfst : d.fst ∈ A) (hsnd : d.snd ∈ A)
    (hrot_snd : (R.rot ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩).snd ∈ A) :
    ((R.deleteEdgeDart d₁).rot d).snd =
      (R.rot ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩).snd := by
  classical
  let d0 : G.Dart := ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩
  have hnot_both : ∀ g : G.Dart, g.fst ∈ A → g.snd ∈ A → g ≠ d₁ ∧ g ≠ d₁.symm := fun g hg1 hg2 ↦ by
    refine ⟨fun h ↦ by subst h; exact hd₁_out.elim (· hg1) (· hg2), fun h ↦ ?_⟩
    have hf : d₁.snd = g.fst := (congrArg (fun z : G.Dart ↦ z.fst) h).symm
    have hs : d₁.fst = g.snd := (congrArg (fun z : G.Dart ↦ z.snd) h).symm
    exact hd₁_out.elim (fun hc ↦ hc (hs ▸ hg2)) (fun hc ↦ hc (hf ▸ hg1))
  have hd0_ne := hnot_both d0 hfst hsnd
  have hrot_ne := hnot_both (R.rot d0) ((R.fst_rot d0).symm ▸ hfst) hrot_snd
  have hstep := congrArg (fun f ↦ f d.symm) (R.facePerm_deleteEdgeDart_eq d₁).2.2.2
  rw [RotationScheme.facePerm_apply, Dart.symm_symm] at hstep
  rw [congrArg (fun z : (G.deleteEdges {d₁.edge}).Dart ↦ z.snd) hstep]
  change (Equiv.swap d₁.symm (R.rot d₁.symm) (Equiv.swap d₁ (R.rot d₁) (R.facePerm d0.symm))).snd =
    (R.rot d0).snd
  rw [RotationScheme.facePerm_apply, Dart.symm_symm,
    Equiv.swap_apply_of_ne_of_ne hrot_ne.1 (fun h ↦ hd0_ne.1 (R.rot.injective h)),
    Equiv.swap_apply_of_ne_of_ne hrot_ne.2 (fun h ↦ hd0_ne.2 (R.rot.injective h))]

private lemma exists_induce_planarMap_rot [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (A : Set V) :
    ∃ RA : (G.induce A).RotationScheme, IsPlanarMap RA ∧
      ∀ d : (G.induce A).Dart, (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd ∈ A →
        (RA.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd := by
  classical
  suffices hstep : ∀ (n : ℕ) (H : SimpleGraph V) (RH : H.RotationScheme)
      (_hPH : IsPlanarMap RH) (hEq : H.induce A = G.induce A),
      {e ∈ H.edgeSet | ∃ u ∈ e, u ∉ A}.ncard = n →
      (∀ (d : H.Dart) (hf : d.fst ∈ A) (hs : d.snd ∈ A),
        (R.rot ⟨d.toProd, by
          have hadj : (H.induce A).Adj ⟨d.fst, hf⟩ ⟨d.snd, hs⟩ := d.adj
          rwa [hEq] at hadj⟩).snd ∈ A →
        (RH.rot d).snd = (R.rot ⟨d.toProd, by
          have hadj : (H.induce A).Adj ⟨d.fst, hf⟩ ⟨d.snd, hs⟩ := d.adj
          rwa [hEq] at hadj⟩).snd) →
      ∃ RA : (G.induce A).RotationScheme, IsPlanarMap RA ∧
        ∀ d : (G.induce A).Dart, (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd ∈ A →
          (RA.rot d).snd.1 = (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd by
    exact hstep _ G R hP rfl rfl (fun _ _ _ _ ↦ rfl)
  intro n; induction n with
  | zero =>
    intro H RH hPH hEq h0 hrotH
    have hiso : ∀ u : V, u ∉ A → ∀ w : V, ¬ H.Adj u w := fun u huA w hadj ↦ by
      have hpos : 0 < {e ∈ H.edgeSet | ∃ x ∈ e, x ∉ A}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, w), hadj, u, Sym2.mem_mk_left u w, huA⟩
      omega
    obtain ⟨RA, hPRA, hrotRA⟩ := isPlanarMap_induce_of_isolated_compl hPH A hiso
    let isoA := isoOfEq hEq
    refine ⟨isoA.mapRotationScheme RA, isoA.isPlanarMap_mapRotationScheme.mpr hPRA, fun d hrA ↦ ?_⟩
    have hmap := Iso.mapRotationScheme_rot_apply isoA RA (isoA.symm.dartEquiv d)
    have hsymm : isoA.dartEquiv (isoA.symm.dartEquiv d) = d := by apply Dart.ext; rfl
    rw [hsymm] at hmap
    change (RA.rot (isoA.symm.dartEquiv d)).snd.1 = _
    rw [hrotRA (isoA.symm.dartEquiv d)]; exact hrotH _ d.fst.2 d.snd.2 hrA
  | succ n ih =>
    intro H RH hPH hEq hn hrotH
    obtain ⟨e, heH, u₀, hu₀_e, hu₀A⟩ : {e ∈ H.edgeSet | ∃ u ∈ e, u ∉ A}.Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    let p := e.out
    have hp : s(p.1, p.2) = e := Quot.out_eq e
    let d₁ : H.Dart := ⟨(p.1, p.2), by rw [← mem_edgeSet, hp]; exact heH⟩
    have hd₁_out : d₁.fst ∉ A ∨ d₁.snd ∉ A := by
      rw [← hp, Sym2.mem_iff] at hu₀_e
      exact hu₀_e.elim (fun h ↦ h ▸ Or.inl hu₀A) (fun h ↦ h ▸ Or.inr hu₀A)
    let H' := H.deleteEdges {d₁.edge}
    have hEq' : H'.induce A = G.induce A := by
      rw [← hEq]; ext x y
      simp only [H', induce_adj, deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun he_eq ↦ ?_⟩⟩
      have hm : u₀ ∈ s(x.1, y.1) := (he_eq.trans hp).symm ▸ hu₀_e
      exact (Sym2.mem_iff.mp hm).elim (fun hx ↦ hu₀A (hx ▸ x.2)) (fun hy ↦ hu₀A (hy ▸ y.2))
    have hcard' : {e' ∈ H'.edgeSet | ∃ u ∈ e', u ∉ A}.ncard = n := by
      let S := {e' ∈ H.edgeSet | ∃ u ∈ e', u ∉ A}
      have hset : {e' ∈ H'.edgeSet | ∃ u ∈ e', u ∉ A} = S \ {e} := by
        ext e'; simp only [S, H', show d₁.edge = e from hp, edgeSet_deleteEdges, Set.mem_ofPred,
          Set.mem_sdiff, Set.mem_singleton_iff]; tauto
      rw [hset]
      have hmemS : e ∈ S := ⟨heH, u₀, hu₀_e, hu₀A⟩
      have hnc := Set.ncard_sdiff_singleton_add_one hmemS (Set.toFinite S)
      change S.ncard = n + 1 at hn; omega
    refine ih H' (RH.deleteEdgeDart d₁) (hPH.deleteEdgeDart d₁).1 hEq' hcard'
      fun d hdfst hdsnd hrA ↦ ?_
    have hrot_d := hrotH ⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩ hdfst hdsnd hrA
    exact (deleteEdgeDart_rot_of_both_mem RH d₁ hd₁_out d hdfst hdsnd (hrot_d ▸ hrA)).trans hrot_d

/-- The induced genus-`0` planar rotation system on $C_{\mathrm{in}}$. -/
noncomputable def interiorRotationScheme [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (C : List V) (χ : G.Dart → Bool) :
    (G.induce (closedInteriorVertexSet C χ)).RotationScheme :=
  (exists_induce_planarMap_rot hP (closedInteriorVertexSet C χ)).choose

/-- `interiorRotationScheme hP C χ` is a genus-`0` planar map. -/
theorem isPlanarMap_interiorRotationScheme [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (C : List V) (χ : G.Dart → Bool) :
    IsPlanarMap (interiorRotationScheme hP C χ) :=
  (exists_induce_planarMap_rot hP (closedInteriorVertexSet C χ)).choose_spec.1

/-- Whenever `(R.rot d.lift).snd` lies in `closedInteriorVertexSet C χ`, `interiorRotationScheme`
agrees with `R.rot` at `d`. -/
lemma interiorRotationScheme_rot_of_rot_snd_mem [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) {C : List V} {χ : G.Dart → Bool}
    (d : (G.induce (closedInteriorVertexSet C χ)).Dart)
    (hmem : (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd ∈ closedInteriorVertexSet C χ) :
    ((interiorRotationScheme hP C χ).rot d).snd.1 =
      (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd :=
  (exists_induce_planarMap_rot hP (closedInteriorVertexSet C χ)).choose_spec.2 d hmem

private lemma getElem_eq_of_eq {α : Type*} (L : List α) {i j : ℕ} {hi : i < L.length}
    {hj : j < L.length} (h : i = j) : L[i]'hi = L[j]'hj := by subst h; rfl

private lemma sevenCycle_get_pair {G : SimpleGraph V} {C : List V}
    (hcl : G.IsClosedSeqWalk C) (hnd : C.Nodup) (hlen : C.length = 7) (k : ℕ) :
    (C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega)),
     C[(k + 1) % 7]'(by rw [hlen]; exact Nat.mod_lt _ (by omega))) ∈ cycleOrderedPairs C ∧
    G.Adj (C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega)))
      (C[(k + 1) % 7]'(by rw [hlen]; exact Nat.mod_lt _ (by omega))) := by
  have hp : (C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega)),
      C[(k + 1) % 7]'(by rw [hlen]; exact Nat.mod_lt _ (by omega))) ∈ cycleOrderedPairs C :=
    ⟨k % 7, by rw [hlen]; exact Nat.mod_lt k (by omega), Prod.ext rfl
      (getElem_eq_of_eq C (by rw [hlen, Nat.add_mod (k % 7) 1 7, Nat.mod_mod, ← Nat.add_mod]))⟩
  exact ⟨hp, cycleEdgeSet_subset_edgeSet hcl hnd (by omega) ⟨_, hp, rfl⟩⟩

private lemma exists_fwd_bwd_darts_of_mem_sevenCycle {U : Type*} {H : SimpleGraph U}
    {L : List U} (hcl : H.IsClosedSeqWalk L) (hnd : L.Nodup) (hlen : L.length = 7)
    {u : U} (hu : u ∈ L) :
    ∃ d_fwd d_bwd : H.Dart,
      d_fwd.fst = u ∧ d_bwd.fst = u ∧ d_fwd.snd ∈ L ∧ d_bwd.snd ∈ L ∧
      d_fwd.toProd ∈ cycleOrderedPairs L ∧ d_bwd.symm.toProd ∈ cycleOrderedPairs L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hif : (i + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  have hpf : (L[i]'hi, L[(i + 1) % L.length]'hif) ∈ cycleOrderedPairs L := ⟨i, hi, rfl⟩
  let j := (i + 6) % 7
  have hj : j < L.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
  have hpb : (L[j]'hj, L[i]'hi) ∈ cycleOrderedPairs L :=
    ⟨j, hj, Prod.ext rfl (getElem_eq_of_eq L (by rw [hlen]; omega))⟩
  exact ⟨⟨(L[i]'hi, _), cycleEdgeSet_subset_edgeSet hcl hnd (by omega) ⟨_, hpf, rfl⟩⟩,
    ⟨(L[i]'hi, _), (cycleEdgeSet_subset_edgeSet hcl hnd (by omega) ⟨_, hpb, rfl⟩).symm⟩,
    rfl, rfl, List.getElem_mem _, List.getElem_mem _, hpf, hpb⟩

/-- The outer `7`-face `f₀` of $C_{\mathrm{in}}$, represented by `(C[0], C[6])`. -/
noncomputable def interiorOuterFace [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hP : IsPlanarMap R)
    (hJ : IsJordanSeparatingSevenCycle R C χ) :
    Face (interiorRotationScheme hP C χ) :=
  let h := (isJordanSeparatingSevenCycle_iff R C χ).mp hJ
  ⟦⟨(⟨C[0]'(by omega), Or.inl (List.getElem_mem _)⟩,
     ⟨C[6]'(by omega), Or.inl (List.getElem_mem _)⟩),
    (sevenCycle_get_pair h.1 h.2.1 h.2.2.1 6).2.symm⟩⟧

end ConnectednessAndPlanarSurgery

section InteriorFaceCorrespondenceAndInnermost

variable {V : Type*}

private lemma dart_snd_mem_closedInterior_iff {G : SimpleGraph V} {R : G.RotationScheme}
    {C : List V} {χ : G.Dart → Bool} (hodd : NoShortOddCycles G)
    (hJ : IsJordanSeparatingSevenCycle R C χ) {g : G.Dart}
    (hfst : g.fst ∈ closedInteriorVertexSet C χ) :
    g.snd ∈ closedInteriorVertexSet C χ ↔
      χ g = true ∨ g.symm.toProd ∈ cycleOrderedPairs C := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨hcl, hnd, hlen, hχ, _, _⟩
  refine ⟨fun hsnd ↦ ?_, ?_⟩
  · rcases hfst with hfC | hfI
    · rcases hsnd with hsC | hsI
      · exact ((dart_edge_mem_cycleEdgeSet_iff g).mp
          (sevenCycle_no_chord_of_noShortOddCycles hodd hcl hnd hlen hfC hsC g.adj)).imp
            (hχ.2.2.2 g) id
      · exact Or.inl ((hχ.2.1 g fun hm ↦ hsI.1 (mem_of_mem_cycleEdgeSet hm).2).symm.trans
          (cycleSide_eq_true_of_mem_interiorVertexSet hχ hsI rfl))
    · exact Or.inl (cycleSide_eq_true_of_mem_interiorVertexSet hχ hfI rfl)
  · rintro (hcol | hbwd)
    · by_cases hsC : g.snd ∈ C
      · exact Or.inl hsC
      · exact Or.inr ⟨hsC, g.symm, rfl,
          (hχ.2.1 g fun hm ↦ hsC (mem_of_mem_cycleEdgeSet hm).2).trans hcol⟩
    · exact Or.inl (mem_of_mem_cycleEdgeSet ⟨g.symm.toProd, hbwd, Sym2.eq_swap⟩).2

/-- On every dart `d` of $C_{\mathrm{in}}$ that is not a forward dart of `C`, `R_in.rot` agrees
with `R.rot`. -/
theorem interiorRotationScheme_rot_of_not_fwd [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    (d : (G.induce (closedInteriorVertexSet C χ)).Dart)
    (hnfwd : (d.fst.1, d.snd.1) ∉ cycleOrderedPairs C) :
    ((interiorRotationScheme hP C χ).rot d).snd.1 =
      (R.rot ⟨(d.fst.1, d.snd.1), d.adj⟩).snd := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨_, _, _, hχ, _, _⟩
  let g : G.Dart := ⟨(d.fst.1, d.snd.1), d.adj⟩
  have hrot_true : χ (R.rot g) = true := by
    by_cases he : g.edge ∈ cycleEdgeSet C
    · exact ((dart_edge_mem_cycleEdgeSet_iff g).mp he).elim (fun hf ↦ (hnfwd hf).elim)
        hχ.rot_eq_true_of_bwd
    · exact (hχ.rot_eq_of_not_mem he).trans
        (((dart_snd_mem_closedInterior_iff hodd hJ d.fst.2).mp d.snd.2).resolve_right
          fun hbwd ↦ he ⟨g.symm.toProd, hbwd, Sym2.eq_swap⟩)
  exact interiorRotationScheme_rot_of_rot_snd_mem hP d
    ((dart_snd_mem_closedInterior_iff hodd hJ ((R.fst_rot g).symm ▸ d.fst.2)).mpr
      (Or.inl hrot_true))

private lemma bwd_unique_of_nodup {C : List V} (hnd : C.Nodup) (_hlen : 1 ≤ C.length)
    {a b c : V} (ha : (a, c) ∈ cycleOrderedPairs C) (hb : (b, c) ∈ cycleOrderedPairs C) :
    a = b := by
  obtain ⟨i, hi, hp1⟩ := ha; obtain ⟨j, hj, hp2⟩ := hb
  have hmod : (i + 1) % C.length = (j + 1) % C.length := hnd.getElem_inj_iff.mp
    ((congrArg Prod.snd hp1).symm.trans (congrArg Prod.snd hp2))
  have hij : i = j := by
    by_cases hi1 : i + 1 < C.length <;> by_cases hj1 : j + 1 < C.length
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
    · rw [Nat.mod_eq_of_lt hi1, show j + 1 = C.length by omega, Nat.mod_self] at hmod; omega
    · rw [show i + 1 = C.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
    · omega
  subst hij; exact (congrArg Prod.fst hp1).trans (congrArg Prod.fst hp2).symm

/-- At every cycle vertex of `C`, `interiorRotationScheme.rot` maps the forward dart of `C`
directly to the backward dart of `C`. -/
theorem interiorRotationScheme_rot_fwd [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    {d_fwd d_bwd : (G.induce (closedInteriorVertexSet C χ)).Dart}
    (hfst : d_fwd.fst = d_bwd.fst)
    (hfwd : (d_fwd.fst.1, d_fwd.snd.1) ∈ cycleOrderedPairs C)
    (hbwd : (d_bwd.snd.1, d_bwd.fst.1) ∈ cycleOrderedPairs C) :
    (interiorRotationScheme hP C χ).rot d_fwd = d_bwd := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨_, hnd, hlen, hχ, _, _⟩
  let R_in := interiorRotationScheme hP C χ
  let d' := R_in.rot d_fwd
  have hd'_fst_f : d'.fst = d_fwd.fst := R_in.fst_rot d_fwd
  have hd'_fst : d'.fst = d_bwd.fst := hd'_fst_f.trans hfst
  by_contra hne
  have hd'_nbwd : (d'.snd.1, d'.fst.1) ∉ cycleOrderedPairs C := fun hb' ↦
    hne (Dart.ext _ _ (Prod.ext hd'_fst (Subtype.ext
      (bwd_unique_of_nodup hnd (by omega : 1 ≤ C.length) hb'
        (congrArg Subtype.val hd'_fst ▸ hbwd)))))
  let d'_G : G.Dart := ⟨(d'.fst.1, d'.snd.1), d'.adj⟩
  have hd'_true : χ d'_G = true :=
    ((dart_snd_mem_closedInterior_iff hodd hJ d'.fst.2).mp d'.snd.2).resolve_right hd'_nbwd
  let g : G.Dart := R.rot.symm d'_G
  have hg_rot : R.rot g = d'_G := R.rot.apply_symm_apply d'_G
  have hg_fst : g.fst = d'.fst.1 := R.fst_rot_symm d'_G
  have hg_nfwd : g.toProd ∉ cycleOrderedPairs C := fun hf ↦
    Bool.noConfusion ((hg_rot ▸ hχ.rot_eq_false_of_fwd hf).symm.trans hd'_true)
  have hg_snd : g.snd ∈ closedInteriorVertexSet C χ := by
    by_cases he : g.edge ∈ cycleEdgeSet C
    · exact Or.inl (mem_of_mem_cycleEdgeSet he).2
    · exact (dart_snd_mem_closedInterior_iff hodd hJ (hg_fst ▸ d'.fst.2)).mpr
        (Or.inl ((hχ.rot_eq_of_not_mem he).symm.trans (hg_rot ▸ hd'_true)))
  let g_in : (G.induce (closedInteriorVertexSet C χ)).Dart :=
    ⟨(⟨g.fst, hg_fst ▸ d'.fst.2⟩, ⟨g.snd, hg_snd⟩), g.adj⟩
  have hrot_gin : (R_in.rot g_in).snd.1 = d'.snd.1 := by
    rw [interiorRotationScheme_rot_of_not_fwd hP hodd hJ g_in hg_nfwd, hg_rot]
  have hgin_eq : g_in = d_fwd := R_in.rot.injective (Dart.ext _ _ (Prod.ext
    ((R_in.fst_rot g_in).trans (((Subtype.ext hg_fst).trans hd'_fst_f).trans
      (R_in.fst_rot d_fwd).symm)) (Subtype.ext hrot_gin)))
  have hp : g.toProd = (d_fwd.fst.1, d_fwd.snd.1) :=
    congrArg (fun z : (G.induce _).Dart ↦ (z.fst.1, z.snd.1)) hgin_eq
  exact hg_nfwd (hp ▸ hfwd)

/-- Characterization of darts belonging to `interiorOuterFace hP hJ` and its face length `7`. -/
theorem mem_interiorOuterFace_iff_and_faceLength [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ) :
    faceLength (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ) = 7 ∧
    ∀ d : (G.induce (closedInteriorVertexSet C χ)).Dart,
      ((⟦d⟧ : Face (interiorRotationScheme hP C χ)) = interiorOuterFace hP hJ ↔
        (d.snd.1, d.fst.1) ∈ cycleOrderedPairs C) := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨hcl, hnd, hlen, _, _, _⟩
  have _ : Finite (G.induce (closedInteriorVertexSet C χ)).Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  let c : ℕ → closedInteriorVertexSet C χ := fun k ↦
    ⟨C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega)), Or.inl (List.getElem_mem _)⟩
  let b : ℕ → (G.induce (closedInteriorVertexSet C χ)).Dart := fun k ↦
    ⟨(c (k + 1), c k), (sevenCycle_get_pair hcl hnd hlen k).2.symm⟩
  have hb_per : ∀ k : ℕ, b (k + 7) = b k := fun k ↦ by
    apply Dart.ext; ext <;> simp [b, c, Nat.add_right_comm _ 7 1, Nat.add_mod_right]
  have hb_step : ∀ k : ℕ, (interiorRotationScheme hP C χ).facePerm (b (k + 1)) = b k := fun k ↦
    interiorRotationScheme_rot_fwd hP hodd hJ rfl
      (sevenCycle_get_pair hcl hnd hlen (k + 1)).1 (sevenCycle_get_pair hcl hnd hlen k).1
  let b₀ := b 6
  have hb0_face : (⟦b₀⟧ : Face (interiorRotationScheme hP C χ)) = interiorOuterFace hP hJ := by
    apply congrArg Quotient.mk''; apply Dart.ext; ext <;> simp [b₀, b, c]
  have hpow : ∀ m ≤ 7, ((interiorRotationScheme hP C χ).facePerm ^ m) b₀ = b (6 + 7 - m) := by
    intro m hm; induction m with
    | zero => simp [b₀, hb_per 6]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
        show 6 + 7 - m = (6 + 7 - (m + 1)) + 1 by omega, hb_step]
  have hfin := (interiorRotationScheme hP C χ).hasFiniteFace_of_finite b₀
  have hflen : (interiorRotationScheme hP C χ).faceLen b₀ = 7 := by
    rcases lt_trichotomy ((interiorRotationScheme hP C χ).faceLen b₀) 7 with hlt | heq | hgt
    · have heq_b := (hpow _ (by omega)).symm.trans
        ((interiorRotationScheme hP C χ).pow_faceLen_facePerm hfin)
      have hm := hnd.getElem_inj_iff.mp (congrArg (fun z : (G.induce _).Dart ↦ z.fst.1) heq_b :
        (c (6 + 7 - (interiorRotationScheme hP C χ).faceLen b₀ + 1)).1 = (c 7).1)
      have hpos := (interiorRotationScheme hP C χ).faceLen_pos hfin; omega
    · exact heq
    · exact ((interiorRotationScheme hP C χ).pow_ne_self_of_lt_faceLen hfin
        (by omega) hgt (hpow 7 le_rfl)).elim
  refine ⟨by rw [← hb0_face, faceLength_mk, hflen], fun d ↦ ?_⟩
  rw [← hb0_face, Quotient.eq]
  refine ⟨fun hsc ↦ ?_, fun ⟨i, hi, hp⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hsc.symm.exists_nat_pow_eq
    have hlt7 : n % (interiorRotationScheme hP C χ).faceLen b₀ < 7 :=
      hflen ▸ Nat.mod_lt n ((interiorRotationScheme hP C χ).faceLen_pos hfin)
    rw [← ((interiorRotationScheme hP C χ).pow_facePerm_mod_faceLen hfin n).trans hn,
      hpow _ (by omega)]
    exact (sevenCycle_get_pair hcl hnd hlen _).1
  · have hd_eq : d = b i := Dart.ext _ _ (Prod.ext
      (Subtype.ext ((congrArg Prod.snd hp).trans (getElem_eq_of_eq C (by rw [hlen]))))
      (Subtype.ext ((congrArg Prod.fst hp).trans
        (getElem_eq_of_eq C (Nat.mod_eq_of_lt (hlen ▸ hi)).symm))))
    rw [hd_eq]; refine Equiv.Perm.SameCycle.symm ⟨((6 - i : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, hpow (6 - i) (by omega), show 6 + 7 - (6 - i) = i + 7 by omega, hb_per i]

/-- The vertex set of the outer `7`-face `interiorOuterFace hP hJ` is `{x | x.1 ∈ C}`. -/
theorem faceVertexSet_interiorOuterFace [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ) :
    faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ) =
      {x : closedInteriorVertexSet C χ | x.1 ∈ C} := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨hcl, hnd, hlen, _, _, _⟩
  have hmem_f0 := (mem_interiorOuterFace_iff_and_faceLength hP hodd hJ).2
  ext x; rw [mem_faceVertexSet_iff, Set.mem_ofPred]
  refine ⟨fun ⟨d, hdf, hfst⟩ ↦ hfst ▸ (mem_of_mem_cycleEdgeSet ⟨_, (hmem_f0 d).mp hdf, rfl⟩).2,
    fun hxC ↦ ?_⟩
  obtain ⟨_, db, _, hdb_fst, _, hdb_sndC, _, hdb_pair⟩ :=
    exists_fwd_bwd_darts_of_mem_sevenCycle hcl hnd hlen hxC
  have hadj : G.Adj x.1 db.snd := hdb_fst ▸ db.adj
  let d : (G.induce (closedInteriorVertexSet C χ)).Dart := ⟨(x, ⟨db.snd, Or.inl hdb_sndC⟩), hadj⟩
  exact ⟨d, (hmem_f0 d).mpr ((Prod.ext rfl hdb_fst : db.symm.toProd = (db.snd, x.1)) ▸ hdb_pair),
    rfl⟩

/-- Every vertex of $C_{\mathrm{in}}$ off `interiorOuterFace hP hJ` lies in
`interiorVertexSet C χ`. -/
lemma mem_interiorVertexSet_of_not_mem_interiorOuterFace [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    {x : closedInteriorVertexSet C χ}
    (hx : x ∉ faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ)) :
    x.1 ∈ interiorVertexSet C χ := by
  rw [faceVertexSet_interiorOuterFace hP hodd hJ, Set.mem_ofPred] at hx
  exact x.2.resolve_left hx

/-- On every dart `d` of $C_{\mathrm{in}}$ outside `interiorOuterFace hP hJ`, `R_in.facePerm`
lifts to `R.facePerm`, preserving `faceLen`, `faceWalk`, and `SameCycle`. -/
theorem interiorRotationScheme_facePerm_of_ne_outerFace [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    {d : (G.induce (closedInteriorVertexSet C χ)).Dart}
    (hne : (⟦d⟧ : Face (interiorRotationScheme hP C χ)) ≠ interiorOuterFace hP hJ) :
    let R_in := interiorRotationScheme hP C χ
    let d_G : G.Dart := ⟨(d.fst.1, d.snd.1), d.adj⟩
    (((R_in.facePerm d).fst.1, (R_in.facePerm d).snd.1) = (R.facePerm d_G).toProd) ∧
    R_in.faceLen d = R.faceLen d_G ∧
    (R_in.faceWalk d).map Subtype.val = R.faceWalk d_G ∧
    ∀ d₂ : (G.induce (closedInteriorVertexSet C χ)).Dart,
      (R_in.facePerm.SameCycle d d₂ ↔
        R.facePerm.SameCycle d_G ⟨(d₂.fst.1, d₂.snd.1), d₂.adj⟩) := by
  intro R_in d_G
  have _ : Finite (G.induce (closedInteriorVertexSet C χ)).Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hmem_f0 := (mem_interiorOuterFace_iff_and_faceLength hP hodd hJ).2
  have hstep : ∀ g : (G.induce (closedInteriorVertexSet C χ)).Dart,
      (⟦g⟧ : Face R_in) ≠ interiorOuterFace hP hJ →
      (((R_in.facePerm g).fst.1, (R_in.facePerm g).snd.1) =
        (R.facePerm ⟨(g.fst.1, g.snd.1), g.adj⟩).toProd) := fun g hg_ne ↦
    Prod.ext (by rw [R_in.fst_facePerm, R.fst_facePerm])
      (interiorRotationScheme_rot_of_not_fwd hP hodd hJ g.symm
        (fun hf ↦ hg_ne ((hmem_f0 g).mpr hf)))
  have hpow : ∀ k : ℕ, (((R_in.facePerm ^ k) d).fst.1, ((R_in.facePerm ^ k) d).snd.1) =
      ((R.facePerm ^ k) d_G).toProd := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      have hk_sc : R_in.facePerm.SameCycle d ((R_in.facePerm ^ k) d) :=
        ⟨(k : ℤ), by rw [zpow_natCast]⟩
      rw [hstep _ (fun heq ↦ hne ((Quotient.sound hk_sc).trans heq)),
        show (⟨(((R_in.facePerm ^ k) d).fst.1, ((R_in.facePerm ^ k) d).snd.1),
          ((R_in.facePerm ^ k) d).adj⟩ : G.Dart) = (R.facePerm ^ k) d_G from Dart.ext _ _ ih]
  have hpow_eq_iff : ∀ (k : ℕ) (d₂ : (G.induce (closedInteriorVertexSet C χ)).Dart),
      (R_in.facePerm ^ k) d = d₂ ↔
        (R.facePerm ^ k) d_G = ⟨(d₂.fst.1, d₂.snd.1), d₂.adj⟩ := fun k d₂ ↦
    ⟨fun h ↦ h ▸ Dart.ext _ _ (hpow k).symm, fun h ↦ by
      have hp := (hpow k).trans (congrArg Dart.toProd h)
      exact Dart.ext _ _ (Prod.ext (Subtype.ext (congrArg Prod.fst hp))
        (Subtype.ext (congrArg Prod.snd hp)))⟩
  have hfin_in := R_in.hasFiniteFace_of_finite d
  have hfin_G := R.hasFiniteFace_of_finite d_G
  have hflen : R_in.faceLen d = R.faceLen d_G := by
    rcases lt_trichotomy (R_in.faceLen d) (R.faceLen d_G) with hlt | heq | hgt
    · exact (R.pow_ne_self_of_lt_faceLen hfin_G (R_in.faceLen_pos hfin_in) hlt
        ((hpow_eq_iff _ d).mp (R_in.pow_faceLen_facePerm hfin_in))).elim
    · exact heq
    · exact (R_in.pow_ne_self_of_lt_faceLen hfin_in (R.faceLen_pos hfin_G) hgt
        ((hpow_eq_iff _ d).mpr (R.pow_faceLen_facePerm hfin_G))).elim
  have hwalk : (R_in.faceWalk d).map Subtype.val = R.faceWalk d_G :=
    List.ext_getElem (by simp [R_in.length_faceWalk, R.length_faceWalk, hflen]) fun i hi1 hi2 ↦ by
      rw [List.getElem_map, R_in.getElem_faceWalk d (by simpa using hi1),
        R.getElem_faceWalk d_G hi2]
      exact congrArg Prod.fst (hpow i)
  refine ⟨hstep d hne, hflen, hwalk, fun d₂ ↦ ⟨fun hsc ↦ ?_, fun hsc ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    exact ⟨(k : ℤ), by rw [zpow_natCast]; exact (hpow_eq_iff k d₂).mp hk⟩
  · obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    exact ⟨(k : ℤ), by rw [zpow_natCast]; exact (hpow_eq_iff k d₂).mpr hk⟩

/-- $(C_{\mathrm{in}}, R_{\mathrm{in}}, f_0)$ is a Type 2 plane graph. -/
theorem isTypeTwoPlaneGraph_interiorRotationScheme [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme} (hP : IsPlanarMap R)
    (hodd : NoShortOddCycles G) (hmin : 3 ≤ minDeg G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ) :
    IsTypeTwoPlaneGraph (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ) := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with
    ⟨hcl, hnd, hlen, hχ, ⟨u₀, hu₀C, du₀, hdu₀_fst, _, hdu₀_col⟩, _⟩
  let A := closedInteriorVertexSet C χ
  have _ : Nonempty A := ⟨⟨C[0]'(by omega), Or.inl (List.getElem_mem _)⟩⟩
  rw [isTypeTwoPlaneGraph_iff]
  refine ⟨isPlanarMap_interiorRotationScheme hP C χ, ?_,
    (mem_interiorOuterFace_iff_and_faceLength hP hodd hJ).1, ?_, ?_⟩
  · rw [le_minDeg_iff _ 2]; intro x
    rcases x.2 with hxC | hxI
    · obtain ⟨df, db, hdf_fst, hdb_fst, hdf_C, hdb_C, hpf, hpb⟩ :=
        exists_fwd_bwd_darts_of_mem_sevenCycle hcl hnd hlen hxC
      let y₁ : A := ⟨df.snd, Or.inl hdf_C⟩
      let y₂ : A := ⟨db.snd, Or.inl hdb_C⟩
      have hy_ne : y₁ ≠ y₂ := fun heq ↦ not_mem_cycleOrderedPairs_swap hnd (by omega) hpf
        ((Prod.ext (congrArg Subtype.val heq).symm (hdb_fst.trans hdf_fst.symm) :
          db.symm.toProd = (df.snd, df.fst)) ▸ hpb)
      have hadj1 : G.Adj x.1 df.snd := hdf_fst ▸ df.adj
      have hadj2 : G.Adj x.1 db.snd := hdb_fst ▸ db.adj
      have hsub : ({y₁, y₂} : Set A) ⊆ (G.induce A).neighborSet x := by
        rintro z (rfl | rfl)
        · exact hadj1
        · exact hadj2
      have hc2 : ({y₁, y₂} : Set A).ncard = 2 := by
        rw [Set.ncard_insert_of_notMem (by simp [hy_ne]), Set.ncard_singleton]
      exact hc2 ▸ Set.ncard_le_ncard hsub
    · have hdeg := ncard_neighborSet_induce_closedInterior_eq hχ hxI
      have h3 := (le_minDeg_iff G 3).mp hmin x.1; omega
  · refine ⟨Set.subset_univ _, fun hsub ↦ hu₀C ?_⟩
    have hmem := hsub (Set.mem_univ (⟨u₀, Or.inr ⟨hu₀C, du₀, hdu₀_fst, hdu₀_col⟩⟩ : A))
    rwa [faceVertexSet_interiorOuterFace hP hodd hJ, Set.mem_ofPred] at hmem
  · intro x hdeg2; by_contra hx_not
    have hdeg := ncard_neighborSet_induce_closedInterior_eq hχ
      (mem_interiorVertexSet_of_not_mem_interiorOuterFace hP hodd hJ hx_not)
    have h3 := (le_minDeg_iff G 3).mp hmin x.1; omega

private lemma cycleOrderedPairs_map_subtype {G : SimpleGraph V} {S : Set V} {C' : List S}
    {d : (G.induce S).Dart} :
    d.toProd ∈ cycleOrderedPairs C' ↔
      (d.fst.1, d.snd.1) ∈ cycleOrderedPairs (C'.map Subtype.val) := by
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨i, by simp [hi], Prod.ext ?_ ?_⟩
    · simpa [List.getElem_map] using congrArg (fun p : S × S ↦ p.1.1) hp
    · simpa [List.getElem_map] using congrArg (fun p : S × S ↦ p.2.1) hp
  · rintro ⟨i, hi, hp⟩
    have hi' : i < C'.length := by simpa using hi
    refine ⟨i, hi', Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · simpa [List.getElem_map] using congrArg Prod.fst hp
    · simpa [List.getElem_map] using congrArg Prod.snd hp

private lemma cycleEdgeSet_map_subtype {G : SimpleGraph V} {S : Set V} {C' : List S}
    {d : (G.induce S).Dart} :
    d.edge ∈ cycleEdgeSet C' ↔
      (⟨(d.fst.1, d.snd.1), d.adj⟩ : G.Dart).edge ∈ cycleEdgeSet (C'.map Subtype.val) := by
  rw [dart_edge_mem_cycleEdgeSet_iff, dart_edge_mem_cycleEdgeSet_iff]
  exact or_congr cycleOrderedPairs_map_subtype (cycleOrderedPairs_map_subtype (d := d.symm))

private lemma exists_hit_from_off_cycle {U : Type*} {H : SimpleGraph U} {RH : H.RotationScheme}
    {L : List U} {χ : H.Dart → Bool} (hχ : IsCycleSide RH L χ) :
    ∀ {z w : U} (q : H.Walk z w) {b : Bool},
      z ∉ L → w ∈ L → (∀ x ∈ q.support.dropLast, x ∉ L) →
      (∃ dz : H.Dart, dz.fst = z ∧ χ dz = b) →
      ∃ d : H.Dart, d.fst = w ∧ d.snd ∉ L ∧ χ d = b
  | _, _, .nil, _, hz, hw, _, _ => (hz hw).elim
  | z, w, .cons (v := y) hzy r, b, hz, hw, hdrop, ⟨dz, hdz_fst, hdz_col⟩ => by
    have hyz_col : χ ⟨(y, z), hzy.symm⟩ = b :=
      (hχ.2.1 ⟨(z, y), hzy⟩ fun hm ↦ hz (mem_of_mem_cycleEdgeSet hm).1).trans
        ((hχ.eq_of_fst_eq_of_not_mem hdz_fst.symm hz).trans hdz_col)
    cases r with
    | nil => exact ⟨⟨(w, z), hzy.symm⟩, rfl, hz, hyz_col⟩
    | cons hyx r' =>
      exact exists_hit_from_off_cycle hχ (.cons hyx r')
        (hdrop y (by simp [List.dropLast_cons_of_ne_nil])) hw
        (fun x hx ↦ hdrop x (by rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (by simp)]
                                exact List.mem_cons_of_mem _ hx))
        ⟨⟨(y, z), hzy.symm⟩, rfl, hyz_col⟩

private lemma exterior_walk_side_false {G : SimpleGraph V} {R : G.RotationScheme}
    {C L₁ : List V} {χ ψ : G.Dart → Bool} (hχ : IsCycleSide R C χ) (hψ : IsCycleSide R L₁ ψ)
    (hnot_L1 : ∀ z, z ∈ exteriorVertexSet C χ → z ∉ L₁)
    (hext_dart : ∀ g : G.Dart, g.fst ∈ C → g.snd ∈ exteriorVertexSet C χ → ψ g = false) :
    ∀ {z w : V} (q : G.Walk z w),
      z ∈ exteriorVertexSet C χ → w ∈ C → (∀ x ∈ q.support.dropLast, x ∉ C) →
      z ∈ exteriorVertexSet L₁ ψ
  | _, _, .nil, hz, hw, _ => (hz.1 hw).elim
  | z, w, .cons (v := b) hzb r, hz, hw, hdrop => by
    have hzL1 : z ∉ L₁ := hnot_L1 z hz
    have hnot_e : (⟨(z, b), hzb⟩ : G.Dart).edge ∉ cycleEdgeSet L₁ :=
      fun hm ↦ hzL1 (mem_of_mem_cycleEdgeSet hm).1
    cases r with
    | nil =>
      exact ⟨hzL1, ⟨(z, w), hzb⟩, rfl,
        ((hψ.2.1 _ hnot_e).symm.trans (hext_dart ⟨(w, z), hzb.symm⟩ hw hz))⟩
    | cons hbc r' =>
      have hb_ext : b ∈ exteriorVertexSet C χ := mem_exteriorVertexSet_of_adj_of_not_mem hχ hz hzb
        (hdrop b (by simp [List.dropLast_cons_of_ne_nil]))
      obtain ⟨hbL1, db, hdb_fst, hdb_col⟩ := exterior_walk_side_false hχ hψ hnot_L1 hext_dart
        (.cons hbc r') hb_ext hw (fun x hx ↦ hdrop x (by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (by simp)]
          exact List.mem_cons_of_mem _ hx))
      exact ⟨hzL1, ⟨(z, b), hzb⟩, rfl, (hψ.2.1 _ hnot_e).symm.trans
        ((hψ.eq_of_fst_eq_of_not_mem hdb_fst.symm hbL1).trans hdb_col)⟩

private lemma fst_pow_rot {G : SimpleGraph V} (R : G.RotationScheme) (m : ℕ) (d : G.Dart) :
    ((R.rot ^ m) d).fst = d.fst := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]

/-- If a finite connected short-odd-cycle-free plane graph `(G, R)` with $\delta(G) \ge 3$ contains
a Jordan-separating `7`-cycle, it contains an *innermost* Jordan-separating `7`-cycle `(C, χ)`
whose induced interior planar map $(C_{\mathrm{in}}, R_{\mathrm{in}})$ contains no
Jordan-separating `7`-cycles. -/
theorem exists_innermost_jordanSeparatingSevenCycle [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme}
    (hconn : G.Connected) (hP : IsPlanarMap R)
    (hodd : NoShortOddCycles G) (hmin : 3 ≤ minDeg G)
    (hex : ∃ (C : List V) (χ : G.Dart → Bool), IsJordanSeparatingSevenCycle R C χ) :
    ∃ (C : List V) (χ : G.Dart → Bool),
      IsJordanSeparatingSevenCycle R C χ ∧
      ¬ ∃ (C' : List (closedInteriorVertexSet C χ))
          (χ' : (G.induce (closedInteriorVertexSet C χ)).Dart → Bool),
        IsJordanSeparatingSevenCycle (interiorRotationScheme hP C χ) C' χ' := by
  classical
  have hex_k : ∃ k : ℕ, ∃ (C : List V) (χ : G.Dart → Bool),
      IsJordanSeparatingSevenCycle R C χ ∧ (interiorVertexSet C χ).ncard = k :=
    let ⟨C₀, χ₀, hJ₀⟩ := hex; ⟨_, C₀, χ₀, hJ₀, rfl⟩
  obtain ⟨C, χ, hJ, hcard_eq⟩ := Nat.find_spec hex_k
  have hmin_card : ∀ (C₁ : List V) (χ₁ : G.Dart → Bool),
      IsJordanSeparatingSevenCycle R C₁ χ₁ →
      (interiorVertexSet C χ).ncard ≤ (interiorVertexSet C₁ χ₁).ncard :=
    fun C₁ χ₁ hJ₁ ↦ hcard_eq ▸ Nat.find_min' hex_k ⟨C₁, χ₁, hJ₁, rfl⟩
  refine ⟨C, χ, hJ, fun ⟨C', χ', hJ'⟩ ↦ ?_⟩
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨hcl, hnd, hlen, hχ, _, _⟩
  let A := closedInteriorVertexSet C χ
  let Cin := G.induce A
  let R_in := interiorRotationScheme hP C χ
  let f₀ := interiorOuterFace hP hJ
  have _ : Finite Cin.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hconn_in : Cin.Connected := connected_induce_closedInteriorVertexSet hconn hJ
  have hmem_f0 := (mem_interiorOuterFace_iff_and_faceLength hP hodd hJ).2
  rcases (isJordanSeparatingSevenCycle_iff R_in C' χ').mp hJ' with
    ⟨hcl'_in, hnd'_in, hlen'_in, hχ'_in, htrue'_in, hfalse'_in⟩
  let L₀ : List V := C'.map Subtype.val
  obtain ⟨ψ₀, hψ₀⟩ := hP.exists_cycle_side (induce_isClosedSeqWalk_iff.mp hcl'_in)
    (hnd'_in.map Subtype.val_injective) (by simp [hlen'_in])
  have hnot_of_ext : ∀ {z : V}, z ∈ exteriorVertexSet C χ → ∀ ⦃M : List V⦄,
      (∀ x ∈ M, x ∈ A) → z ∉ M := fun hz _ hMA hzM ↦
    ((not_mem_closedInteriorVertexSet_iff hmin hχ _).mpr hz) (hMA _ hzM)
  have hrot_pow_ext : ∀ {L₁ : List V} {ψ : G.Dart → Bool},
      (∀ x ∈ L₁, x ∈ A) → IsCycleSide R L₁ ψ →
      ∀ {d_fwd d_bwd : G.Dart}, d_bwd.fst = d_fwd.fst →
      d_fwd.toProd ∈ cycleOrderedPairs C → d_bwd.symm.toProd ∈ cycleOrderedPairs C →
      (∀ g : G.Dart, g.fst = d_fwd.fst → g.snd ∈ exteriorVertexSet C χ →
        ψ g = ψ (R.rot d_fwd)) ∧ ψ d_bwd = ψ (R.rot d_fwd) := by
    intro L₁ ψ hL₁A hψ d_fwd d_bwd hfst hfwd hbwd
    obtain ⟨k₁, k₂, _, _, _, hk2_eq, hcol1, hcol2, _, hmid2, hcov⟩ :=
      hχ.rot_arc_colors hnd (by omega) hfst hfwd hbwd
    have hpow_m : ∀ m : ℕ, 1 ≤ m → m ≤ k₂ → ψ ((R.rot ^ m) d_fwd) = ψ (R.rot d_fwd) := by
      intro m hm1 hmle; induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · let gm := (R.rot ^ m) d_fwd
          have hgm_fst_f : gm.fst = d_fwd.fst := fst_pow_rot R m d_fwd
          have hgm_fstA : gm.fst ∈ A :=
            hgm_fst_f ▸ Or.inl (mem_of_mem_cycleEdgeSet ⟨_, hfwd, rfl⟩).1
          have hgm_nce : gm.edge ∉ cycleEdgeSet C := fun hce ↦
            (dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hnd hfst hgm_fst_f hfwd hbwd hce).elim
              (hmid2 m (by omega) (by omega)).2 (hmid2 m (by omega) (by omega)).1
          have hgm_notA : gm.snd ∉ A := fun hsA ↦
            ((dart_snd_mem_closedInterior_iff hodd hJ hgm_fstA).mp hsA).elim
              (fun hc ↦ Bool.noConfusion (hc.symm.trans (hcol2 m (by omega) (by omega))))
              (fun hb' ↦ hgm_nce ⟨gm.symm.toProd, hb', Sym2.eq_swap⟩)
          have hgm_nedge : gm.edge ∉ cycleEdgeSet L₁ := fun hm ↦
            hnot_of_ext ((not_mem_closedInteriorVertexSet_iff hmin hχ gm.snd).mp hgm_notA) hL₁A
              (mem_of_mem_cycleEdgeSet hm).2
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (hψ.rot_eq_of_not_mem hgm_nedge).trans (ih (by omega) (by omega))
    refine ⟨fun g hg_fst hg_ext ↦ ?_, hk2_eq ▸ hpow_m k₂ (by omega) le_rfl⟩
    rcases hcov g hg_fst with ⟨m, hm1, hmle, hmeq⟩ | ⟨m, hm1, hmle, hmeq⟩
    · have hcA : g.fst ∈ A := hg_fst ▸ Or.inl (mem_of_mem_cycleEdgeSet ⟨_, hfwd, rfl⟩).1
      exact (((not_mem_closedInteriorVertexSet_iff hmin hχ g.snd).mpr hg_ext)
        ((dart_snd_mem_closedInterior_iff hodd hJ hcA).mpr (Or.inl (hmeq ▸ hcol1 m hm1 hmle)))).elim
    · rw [← hmeq]; exact hpow_m m hm1 hmle
  have hψ₀_side_in : IsCycleSide R_in C' (fun d ↦ ψ₀ ⟨(d.fst.1, d.snd.1), d.adj⟩) := by
    refine ⟨fun d ↦ ?_, fun d hd ↦ hψ₀.2.1 _ (mt cycleEdgeSet_map_subtype.mpr hd),
      fun d hd ↦ hψ₀.2.2.1 _ (cycleEdgeSet_map_subtype.mp hd),
      fun d hd ↦ hψ₀.2.2.2 _ (cycleOrderedPairs_map_subtype.mp hd)⟩
    by_cases hdf : (⟦d⟧ : Face R_in) = f₀
    · have hfwd : (d.snd.1, d.fst.1) ∈ cycleOrderedPairs C := (hmem_f0 d).mp hdf
      have hd_sc : R_in.facePerm.SameCycle d (R_in.facePerm d) := ⟨(1 : ℤ), by rw [zpow_one]⟩
      have hbwd : ((R_in.facePerm d).snd.1, (R_in.facePerm d).fst.1) ∈ cycleOrderedPairs C :=
        (hmem_f0 (R_in.facePerm d)).mp ((Quotient.sound hd_sc).symm.trans hdf)
      exact ((hrot_pow_ext (L₁ := L₀) (fun _ hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2) hψ₀
        (d_fwd := ⟨(d.snd.1, d.fst.1), d.adj.symm⟩)
        (d_bwd := ⟨((R_in.facePerm d).fst.1, (R_in.facePerm d).snd.1), (R_in.facePerm d).adj⟩)
        (congrArg Subtype.val (R_in.fst_facePerm d)) hfwd hbwd).2).trans
          (hψ₀.1 ⟨(d.fst.1, d.snd.1), d.adj⟩)
    · have hd_eq : (⟨((R_in.facePerm d).fst.1, (R_in.facePerm d).snd.1),
          (R_in.facePerm d).adj⟩ : G.Dart) = R.facePerm ⟨(d.fst.1, d.snd.1), d.adj⟩ :=
        Dart.ext _ _ (interiorRotationScheme_facePerm_of_ne_outerFace hP hodd hJ hdf).1
      change ψ₀ ⟨((R_in.facePerm d).fst.1, (R_in.facePerm d).snd.1), (R_in.facePerm d).adj⟩ = _
      rw [hd_eq]; exact hψ₀.1 _
  have hχ'_eq : ∀ d : Cin.Dart, χ' d = ψ₀ ⟨(d.fst.1, d.snd.1), d.adj⟩ :=
    fun d ↦ congrFun (IsCycleSide.unique_of_connected hconn_in hcl'_in hnd'_in
      (by omega : 3 ≤ C'.length) hχ'_in hψ₀_side_in) d
  let b₀_in : Cin.Dart :=
    ⟨(⟨C[0]'(by omega), Or.inl (List.getElem_mem _)⟩,
      ⟨C[6]'(by omega), Or.inl (List.getElem_mem _)⟩),
      (sevenCycle_get_pair hcl hnd hlen 6).2.symm⟩
  have hb0_f0 : (⟦b₀_in⟧ : Face R_in) = f₀ :=
    (hmem_f0 b₀_in).mpr (sevenCycle_get_pair hcl hnd hlen 6).1
  have horient : ∃ (C₁ : List A) (χ₁ : Cin.Dart → Bool) (ψ : G.Dart → Bool),
      IsJordanSeparatingSevenCycle R_in C₁ χ₁ ∧ IsCycleSide R (C₁.map Subtype.val) ψ ∧
      (∀ d : Cin.Dart, χ₁ d = ψ ⟨(d.fst.1, d.snd.1), d.adj⟩) ∧
      (∀ d : Cin.Dart, (⟦d⟧ : Face R_in) = f₀ → χ₁ d = false) := by
    have hconst_f0 : ∀ d : Cin.Dart, (⟦d⟧ : Face R_in) = f₀ → χ' d = χ' b₀_in := fun d hdf ↦ by
      obtain ⟨k, hk⟩ := (Quotient.exact (hb0_f0.trans hdf.symm)).exists_nat_pow_eq
      rw [← hk]; clear hk hdf d
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hχ'_in.1, ih]
    rcases Bool.eq_false_or_eq_true (χ' b₀_in) with hb0_true | hb0_false
    · rcases htrue'_in with ⟨u, hu, du, hdu1, hdu2, hdu3⟩
      rcases hfalse'_in with ⟨w, hw, dw, hdw1, hdw2, hdw3⟩
      exact ⟨C'.reverse, fun d ↦ !χ' d, fun g ↦ !ψ₀ g,
        (isJordanSeparatingSevenCycle_iff _ _ _).mpr ⟨hcl'_in.reverse,
          List.nodup_reverse.mpr hnd'_in, by simp [hlen'_in], hχ'_in.reverse,
          ⟨w, by simpa using hw, dw, hdw1, by rwa [cycleEdgeSet_reverse], by simp [hdw3]⟩,
          ⟨u, by simpa using hu, du, hdu1, by rwa [cycleEdgeSet_reverse], by simp [hdu3]⟩⟩,
        by rw [List.map_reverse]; exact hψ₀.reverse,
        fun d ↦ by simp [hχ'_eq d], fun d hdf ↦ by simp [hconst_f0 d hdf, hb0_true]⟩
    · exact ⟨C', χ', ψ₀, hJ', hψ₀, hχ'_eq, fun d hdf ↦ (hconst_f0 d hdf).trans hb0_false⟩
  obtain ⟨C₁, χ₁, ψ, hJ₁_in, hψ, hχ₁_eq, hf0_false⟩ := horient
  rcases (isJordanSeparatingSevenCycle_iff R_in C₁ χ₁).mp hJ₁_in with
    ⟨hcl₁_in, hnd₁_in, hlen₁_in, hχ₁_in, htrue₁_in, hfalse₁_in⟩
  let L₁ : List V := C₁.map Subtype.val
  have hcl_L1 : G.IsClosedSeqWalk L₁ := induce_isClosedSeqWalk_iff.mp hcl₁_in
  have hnd_L1 : L₁.Nodup := hnd₁_in.map Subtype.val_injective
  have hlen_L1 : L₁.length = 7 := by simp [L₁, hlen₁_in]
  have hL1A : ∀ x ∈ L₁, x ∈ A := fun _ hx ↦ by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
  have hψ_bwd_false : ∀ g : G.Dart, g.symm.toProd ∈ cycleOrderedPairs C → ψ g = false :=
    fun g hbwd ↦ by
      let g_in : Cin.Dart :=
        ⟨(⟨g.fst, Or.inl (mem_of_mem_cycleEdgeSet ⟨g.symm.toProd, hbwd, rfl⟩).2⟩,
          ⟨g.snd, Or.inl (mem_of_mem_cycleEdgeSet ⟨g.symm.toProd, hbwd, rfl⟩).1⟩), g.adj⟩
      exact (hχ₁_eq g_in).symm.trans (hf0_false g_in ((hmem_f0 g_in).mpr hbwd))
  have hψ_ext_dart : ∀ g : G.Dart, g.fst ∈ C → g.snd ∈ exteriorVertexSet C χ → ψ g = false :=
    fun g hgC hg_ext ↦ by
      obtain ⟨df, db, hdf_fst, hdb_fst, _, _, hpf, hpb⟩ :=
        exists_fwd_bwd_darts_of_mem_sevenCycle hcl hnd hlen hgC
      have hstep := hrot_pow_ext hL1A hψ (hdb_fst.trans hdf_fst.symm) hpf hpb
      exact (hstep.1 g hdf_fst.symm hg_ext).trans (hstep.2.symm.trans (hψ_bwd_false db hpb))
  have hext_sub : exteriorVertexSet C χ ⊆ exteriorVertexSet L₁ ψ := fun z hz ↦ by
    obtain ⟨p⟩ := hconn.preconnected z (C[0]'(by omega))
    obtain ⟨w, q, hwC, hdrop, -⟩ :=
      exists_first_hit_walk (T := {v : V | v ∈ C}) p (List.getElem_mem _)
    exact exterior_walk_side_false hχ hψ (fun _ hy ↦ hnot_of_ext hy hL1A) hψ_ext_dart
      q hz hwC hdrop
  have hint_sub : interiorVertexSet L₁ ψ ⊆ interiorVertexSet C χ := fun u hu ↦ by
    have huA : u ∈ A := by
      by_contra hnotA
      exact not_mem_exteriorVertexSet_of_mem_interiorVertexSet hψ hu
        (hext_sub ((not_mem_closedInteriorVertexSet_iff hmin hχ u).mp hnotA))
    rcases huA with huC | huI
    · obtain ⟨_, db, _, hdb_fst, _, _, _, hpb⟩ :=
        exists_fwd_bwd_darts_of_mem_sevenCycle hcl hnd hlen huC
      exact False.elim (Bool.noConfusion
        ((cycleSide_eq_true_of_mem_interiorVertexSet hψ hu hdb_fst).symm.trans
          (hψ_bwd_false db hpb)))
    · exact huI
  have hJ_L1 : IsJordanSeparatingSevenCycle R L₁ ψ := by
    rw [isJordanSeparatingSevenCycle_iff]
    rcases htrue₁_in with ⟨u_in, hu_notC1, du_in, hdu_fst, hdu_ne, hdu_col⟩
    have hu_notL1 : u_in.1 ∉ L₁ := fun hm ↦ by
      obtain ⟨y, hy, hy_eq⟩ := List.mem_map.mp hm; exact hu_notC1 (Subtype.ext hy_eq ▸ hy)
    obtain ⟨z₀, hz₀_ext⟩ := (nonempty_interior_and_exterior_of_jordanSeparating hJ).2
    obtain ⟨hz₀_notL1, dz₀, hdz₀_fst, hdz₀_col⟩ := hext_sub hz₀_ext
    exact ⟨hcl_L1, hnd_L1, hlen_L1, hψ,
      ⟨u_in.1, hu_notL1, ⟨(du_in.fst.1, du_in.snd.1), du_in.adj⟩,
        congrArg Subtype.val hdu_fst, mt cycleEdgeSet_map_subtype.mpr hdu_ne,
        (hχ₁_eq du_in).symm.trans hdu_col⟩,
      ⟨z₀, hz₀_notL1, dz₀, hdz₀_fst,
        fun hm ↦ hz₀_notL1 (hdz₀_fst ▸ (mem_of_mem_cycleEdgeSet hm).1), hdz₀_col⟩⟩
  have hex_strict : ∃ y ∈ C₁, y.1 ∈ interiorVertexSet C χ := by
    by_contra hall
    have hsub_C : L₁.toFinset ⊆ C.toFinset := fun x hx ↦ by
      obtain ⟨y, hyC1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr (y.2.resolve_right (fun hyI ↦ hall ⟨y, hyC1, hyI⟩))
    have hfinset_eq : L₁.toFinset = C.toFinset := Finset.eq_of_subset_of_card_le hsub_C (by
      rw [List.toFinset_card_of_nodup hnd_L1, List.toFinset_card_of_nodup hnd, hlen_L1, hlen])
    have hmem_C1_iff : ∀ y : A, y ∈ C₁ ↔ y.1 ∈ C := fun y ↦
      ⟨fun hy ↦ List.mem_toFinset.mp (hfinset_eq ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hy)),
       fun hyC ↦ by
         obtain ⟨y', hy', hy_eq⟩ :=
           List.mem_map.mp (List.mem_toFinset.mp (hfinset_eq.symm ▸ List.mem_toFinset.mpr hyC))
         exact Subtype.ext hy_eq ▸ hy'⟩
    rcases hfalse₁_in with ⟨z_in, hz_notC1, dz_in, hdz_fst, -, hdz_col⟩
    obtain ⟨p_in⟩ := hconn_in.preconnected z_in (C₁[0]'(by omega))
    obtain ⟨w_in, q_in, hw_C1, hdrop_in, -⟩ :=
      exists_first_hit_walk (T := {y : A | y ∈ C₁}) p_in (List.getElem_mem _)
    obtain ⟨d_hit, hdhit_fst, hdhit_snd_notC1, hdhit_col⟩ :=
      exists_hit_from_off_cycle hχ₁_in q_in hz_notC1 hw_C1 hdrop_in ⟨dz_in, hdz_fst, hdz_col⟩
    obtain ⟨df₁, db₁, hdf1_fst, hdb1_fst, hdf1_C1, hdb1_C1, hpf1, hpb1⟩ :=
      exists_fwd_bwd_darts_of_mem_sevenCycle hcl₁_in hnd₁_in hlen₁_in hw_C1
    have hdf1_C : (df₁.fst.1, df₁.snd.1) ∈ cycleOrderedPairs C := by
      have he_C := sevenCycle_no_chord_of_noShortOddCycles hodd hcl hnd hlen
        ((hmem_C1_iff _).mp (hdf1_fst ▸ hw_C1)) ((hmem_C1_iff _).mp hdf1_C1) df₁.adj
      exact ((dart_edge_mem_cycleEdgeSet_iff ⟨(df₁.fst.1, df₁.snd.1), df₁.adj⟩).mp he_C).elim id
        fun hb ↦ False.elim (Bool.noConfusion
          ((hχ₁_in.2.2.2 df₁ hpf1).symm.trans (hf0_false df₁ ((hmem_f0 df₁).mpr hb))))
    have hdb1_C : (db₁.snd.1, db₁.fst.1) ∈ cycleOrderedPairs C := by
      have he_C := sevenCycle_no_chord_of_noShortOddCycles hodd hcl hnd hlen
        ((hmem_C1_iff _).mp (hdb1_fst ▸ hw_C1)) ((hmem_C1_iff _).mp hdb1_C1) db₁.adj
      refine ((dart_edge_mem_cycleEdgeSet_iff ⟨(db₁.fst.1, db₁.snd.1), db₁.adj⟩).mp he_C).elim
        (fun ⟨j1, hj1, hpj1⟩ ↦ ?_) id
      obtain ⟨j2, hj2, hpj2⟩ := hdf1_C
      have hj_eq : j1 = j2 := hnd.getElem_inj_iff.mp ((congrArg Prod.fst hpj1).symm.trans
        ((congrArg Subtype.val (hdb1_fst.trans hdf1_fst.symm)).trans (congrArg Prod.fst hpj2)))
      subst hj_eq
      have hswap : db₁.symm.toProd = (df₁.snd, df₁.fst) := Prod.ext
        (Subtype.ext ((congrArg Prod.snd hpj1).trans (congrArg Prod.snd hpj2).symm))
        (hdb1_fst.trans hdf1_fst.symm)
      exact (not_mem_cycleOrderedPairs_swap hnd₁_in (by omega) hpf1 (hswap ▸ hpb1)).elim
    have hrot_f1_b1 : R_in.rot df₁ = db₁ :=
      interiorRotationScheme_rot_fwd hP hodd hJ (hdf1_fst.trans hdb1_fst.symm) hdf1_C hdb1_C
    obtain ⟨k₁, k₂, _, _, _, _, hcol1, _, _, hmid2, hcov⟩ :=
      hχ₁_in.rot_arc_colors hnd₁_in (by omega) (hdb1_fst.trans hdf1_fst.symm) hpf1 hpb1
    have hk2_one : k₂ = 1 := by
      by_contra hne1; exact (hmid2 1 le_rfl (by omega)).1 (by rw [pow_one]; exact hrot_f1_b1)
    rcases hcov d_hit (hdhit_fst.trans hdf1_fst.symm) with ⟨m, hm1, hmle, hmeq⟩ | ⟨m, _, hmle, hmeq⟩
    · exact Bool.noConfusion ((hmeq ▸ hcol1 m hm1 hmle).symm.trans hdhit_col)
    · rw [show m = 1 by omega, pow_one, hrot_f1_b1] at hmeq
      exact hdhit_snd_notC1 (hmeq ▸ hdb1_C1)
  obtain ⟨y₀, hy₀_C1, hy₀_I⟩ := hex_strict
  have hssub : interiorVertexSet L₁ ψ ⊂ interiorVertexSet C χ :=
    ⟨hint_sub, fun hsup ↦ (hsup hy₀_I).1 (List.mem_map_of_mem hy₀_C1)⟩
  have hlt_card := Set.ncard_lt_ncard hssub (Set.toFinite _)
  have hle_card := hmin_card L₁ ψ hJ_L1; omega

end InteriorFaceCorrespondenceAndInnermost

end Papers.arxiv_2208_02228
