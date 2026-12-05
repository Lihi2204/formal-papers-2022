module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Lehner, "A note on classes of
   subgraphs of locally finite graphs", arXiv:2205.12824 (v1), https://arxiv.org/abs/2205.12824.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2205_12824.Compactness

import PaperLib.Combinatorics.LocalGraphTopology.PlanarTree

/-!
# Characterization of Graph Classes Admitting Locally Finite Universal Graphs

Formalizes Lehner's characterization of classes of connected locally finite countable graphs
admitting a connected locally finite (strongly) containing graph, together with positive
corollaries for bounded-degree and growth-bounded classes and non-existence corollaries for trees,
locally finite graphs, and planar graphs (`arXiv:2205.12824v1`).

## Main declarations

- `Papers.arxiv_2205_12824.exists_countableGraph_containsClass_iff`,
  `Papers.arxiv_2205_12824.exists_countableGraph_stronglyContainsClass_iff`
- `Papers.arxiv_2205_12824.exists_locallyFinite_containsClass_tfae`,
  `Papers.arxiv_2205_12824.exists_countableGraph_locallyFinite_containsClass_tfae`
- `Papers.arxiv_2205_12824.exists_locallyFinite_stronglyContains_of_countable_growth_bound`,
  `Papers.arxiv_2205_12824.exists_locallyFinite_stronglyContains_boundedDegreeClass`,
  `Papers.arxiv_2205_12824.exists_locallyFinite_stronglyContains_iUnion_boundedDegreeClass`,
  `Papers.arxiv_2205_12824.exists_locallyFinite_stronglyContains_polyGrowthClass`
- `Papers.arxiv_2205_12824.exists_locallyFinite_containsClass_of_isClosedBallClass_tfae`,
  `Papers.arxiv_2205_12824.exists_locallyFinite_containsClass_iff_isSigmaCompact`
- `Papers.arxiv_2205_12824.universal_locallyFinite_closed_tfae`
- `Papers.arxiv_2205_12824.treeClass`, `Papers.arxiv_2205_12824.isIsoClosed_treeClass`,
  `isClosedBallClass_treeClass`, `hasSubdivInfRegTree_ballTree_treeClass`,
  `Papers.arxiv_2205_12824.not_exists_locallyFinite_contains_treeClass`
- `Papers.arxiv_2205_12824.not_exists_locallyFinite_contains_locallyFiniteClass`,
  `Papers.arxiv_2205_12824.not_exists_isUniversalFor_locallyFiniteClass`
- `Papers.arxiv_2205_12824.not_exists_locallyFinite_contains_planarLocallyFiniteClass`

## Source correspondence

Corresponds to `arXiv:2205.12824v1`:
- `\label{thm:universal}` (lines 88–96): `universal_locallyFinite_closed_tfae`.
- `\label{thm:universal-notclosed}` (lines 198–234):
  `Papers.arxiv_2205_12824.exists_locallyFinite_containsClass_tfae`,
  `Papers.arxiv_2205_12824.exists_countableGraph_locallyFinite_containsClass_tfae`.
- `\label{cor:universal}` (lines 237–244):
  `Papers.arxiv_2205_12824.exists_locallyFinite_stronglyContains_boundedDegreeClass`.
- `\label{cor:universal-all}` (lines 247–254):
  `Papers.arxiv_2205_12824.exists_locallyFinite_stronglyContains_iUnion_boundedDegreeClass`.
- `\label{cor:universal-poly}` and growth-bound remark (lines 256–267):
  `Papers.arxiv_2205_12824.exists_locallyFinite_stronglyContains_polyGrowthClass`,
  `Papers.arxiv_2205_12824.exists_locallyFinite_stronglyContains_of_countable_growth_bound`.
- `\label{thm:universal-closed}` (lines 288–311):
  `Papers.arxiv_2205_12824.exists_locallyFinite_containsClass_of_isClosedBallClass_tfae`,
  `Papers.arxiv_2205_12824.exists_locallyFinite_containsClass_iff_isSigmaCompact`.
- Unlabelled de Bruijn corollary (lines 315–320):
  `Papers.arxiv_2205_12824.not_exists_isUniversalFor_locallyFiniteClass`,
  `Papers.arxiv_2205_12824.not_exists_locallyFinite_contains_locallyFiniteClass`.
- Unlabelled planar non-universality corollary (lines 324–326):
  `Papers.arxiv_2205_12824.not_exists_locallyFinite_contains_planarLocallyFiniteClass`.
-/

@[expose] public section

namespace Papers.arxiv_2205_12824

open SimpleGraph
open RootedCountableClass (ballClass_ballClass ballClass_zero rootBallClass)

/-! ### Carrier Equivalences Between `CountableGraph` and Connected Locally Finite Graphs -/

section CarrierEquiv

/-- A graph class `𝒢` is contained in a connected locally finite `SimpleGraph` in any universe
`Type u` if and only if it is contained in a locally finite `CountableGraph`. -/
theorem exists_countableGraph_containsClass_iff.{u} {𝒢 : Set CountableGraph} :
    (∃ H : CountableGraph, H.IsLocallyFinite ∧ ContainsClass H.graph 𝒢) ↔
      ∃ (V : Type u) (H : SimpleGraph V),
        H.Connected ∧ H.IsLocallyFinite ∧ ContainsClass H 𝒢 := by
  refine ⟨fun ⟨H, hlf, hcont⟩ ↦ ?_, fun ⟨V, H, hconn, hlf, hcont⟩ ↦ ?_⟩
  · let e : H.graph ≃g H.graph.comap ULift.down := ⟨Equiv.ulift.symm, fun {_ _} ↦ Iff.rfl⟩
    exact ⟨ULift.{u} H.verts, H.graph.comap ULift.down,
      { preconnected := fun a b ↦ by simpa [e] using (H.connected a.down b.down).map e.toHom
        nonempty := ⟨ULift.up H.connected.nonempty.some⟩ },
      e.isLocallyFinite_iff.mp hlf, hcont.of_isContained e.toCopy.isContained⟩
  · have _ : Countable V := hconn.countable_of_isLocallyFinite hlf
    let e := CountableGraph.ofCountableIso H hconn
    exact ⟨CountableGraph.ofCountable H hconn, e.isLocallyFinite_iff.mp hlf,
      hcont.of_isContained e.toCopy.isContained⟩

/-- A graph class `𝒢` is strongly contained in a connected locally finite `SimpleGraph` in any
universe `Type u` if and only if it is strongly contained in a locally finite `CountableGraph`. -/
theorem exists_countableGraph_stronglyContainsClass_iff.{u} {𝒢 : Set CountableGraph} :
    (∃ H : CountableGraph, H.IsLocallyFinite ∧ StronglyContainsClass H.graph 𝒢) ↔
      ∃ (V : Type u) (H : SimpleGraph V),
        H.Connected ∧ H.IsLocallyFinite ∧ StronglyContainsClass H 𝒢 := by
  refine ⟨fun ⟨H, hlf, hcont⟩ ↦ ?_, fun ⟨V, H, hconn, hlf, hcont⟩ ↦ ?_⟩
  · let e : H.graph ≃g H.graph.comap ULift.down := ⟨Equiv.ulift.symm, fun {_ _} ↦ Iff.rfl⟩
    exact ⟨ULift.{u} H.verts, H.graph.comap ULift.down,
      { preconnected := fun a b ↦ by simpa [e] using (H.connected a.down b.down).map e.toHom
        nonempty := ⟨ULift.up H.connected.nonempty.some⟩ },
      e.isLocallyFinite_iff.mp hlf, hcont.of_isIndContained e.toEmbedding.isIndContained⟩
  · have _ : Countable V := hconn.countable_of_isLocallyFinite hlf
    let e := CountableGraph.ofCountableIso H hconn
    exact ⟨CountableGraph.ofCountable H hconn, e.isLocallyFinite_iff.mp hlf,
      hcont.of_isIndContained e.toEmbedding.isIndContained⟩

end CarrierEquiv

/-! ### Ball-Tree Gluing Construction and Non-Closed Characterization -/

section BallTreeGluing

private lemma ballTree_level_finite_of_isLocallyFinite {ℋ : Set RootedCountableClass}
    (hlf : (ballTree ℋ).IsLocallyFinite) (r : ℕ) : {p : ballTreeVerts ℋ | p.1.2 = r}.Finite := by
  induction r with
  | zero =>
    refine Set.Subsingleton.finite fun p hp q hq ↦ Subtype.ext (Prod.ext ?_ (hp.trans hq.symm))
    have hp0 := ballTreeVerts_ballClass_self p; have hq0 := ballTreeVerts_ballClass_self q
    rw [hp, ballClass_zero] at hp0; rw [hq, ballClass_zero] at hq0; exact hp0.symm.trans hq0
  | succ r ih =>
    refine (ih.biUnion fun p _ ↦ hlf p).subset fun q hq ↦ ?_
    have hq' : q.1.2 = r + 1 := hq
    exact Set.mem_iUnion₂.mpr ⟨ballTreeParent q, by simp [hq'], ballTree_adj_parent (by omega)⟩

private lemma ballTree_sublevel_finite_of_isLocallyFinite {ℋ : Set RootedCountableClass}
    (hlf : (ballTree ℋ).IsLocallyFinite) (r : ℕ) : {p : ballTreeVerts ℋ | p.1.2 ≤ r}.Finite :=
  ((Set.finite_Iic r).biUnion fun k _ ↦ ballTree_level_finite_of_isLocallyFinite hlf k).subset
    fun _ hp ↦ Set.mem_biUnion hp rfl

private lemma ballTree_isLocallyFinite_of_ball_encard_le {ℋ : Set RootedCountableClass}
    {f : ℕ → ℕ}
    (hbdd : ∀ c ∈ ℋ, ∀ r : ℕ, ∃ x : RootedCountableGraph,
      RootedCountableClass.mk x = c ∧ (x.graph.closedBallSet x.root r).encard ≤ (f r : ℕ∞)) :
    (ballTree ℋ).IsLocallyFinite := by
  intro p
  let C : Set (ballTreeVerts ℋ) := {q | q.1.2 = p.1.2 + 1}
  have himgFin : ((fun q : ballTreeVerts ℋ ↦ q.1.1) '' C).Finite := by
    refine (finite_rootedCountableClass_card_le (f (p.1.2 + 1))).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c, hcℋ, hcball⟩ := q.2; obtain ⟨x, rfl, hcard⟩ := hbdd c hcℋ (p.1.2 + 1)
    have hfinBall := Set.finite_of_encard_le_coe hcard
    let e := x.closedBallPointedIso (p.1.2 + 1)
    have hfinV : (x.closedBall (p.1.2 + 1)).verts.Finite := by
      have _ := hfinBall.to_subtype
      have _ : Finite (x.closedBall (p.1.2 + 1)).verts := Finite.of_equiv _ e.toIso.toEquiv.symm
      exact Set.toFinite _
    have hncard : (x.closedBall (p.1.2 + 1)).verts.ncard ≤ f (p.1.2 + 1) := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr e.toIso.toEquiv, Nat.card_coe_set_eq]
      exact Nat.cast_le.mp (hfinBall.cast_ncard_eq.symm ▸ hcard)
    exact ⟨x.closedBall (p.1.2 + 1),
      by dsimp only; rw [← hcball, hq, RootedCountableClass.ballClass_mk], hfinV, hncard⟩
  have hCfin : C.Finite := himgFin.of_finite_image fun _ h1 _ h2 heq ↦
    Subtype.ext (Prod.ext heq (h1.trans h2.symm))
  refine (hCfin.insert (ballTreeParent p)).subset fun q hq ↦ ?_
  rcases ballTree_adj.mp hq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inr h1.symm
  · exact Or.inl (eq_ballTreeParent_of_adj_of_lt hq (by omega))

private lemma edist_map_pointedIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : PointedIso G v H w) (x y : V) : H.edist (e x) (e y) = G.edist x y :=
  le_antisymm (e.toIso.toHom.edist_le x y)
    (by simpa using e.symm.toIso.toHom.edist_le (e x) (e y))

section GlueConstruction

variable {ℋ : Set RootedCountableClass}

private noncomputable def bRep (p : ballTreeVerts ℋ) : RootedCountableGraph :=
  (RootedCountableClass.exists_rep p.1.1).choose
private lemma bRep_mk (p : ballTreeVerts ℋ) : RootedCountableClass.mk (bRep p) = p.1.1 :=
  (RootedCountableClass.exists_rep p.1.1).choose_spec
private lemma bRep_edist_le (p : ballTreeVerts ℋ) (u : (bRep p).verts) :
    (bRep p).graph.edist (bRep p).root u ≤ p.1.2 := by
  obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp
    (show RootedCountableClass.mk ((bRep p).closedBall p.1.2) = RootedCountableClass.mk (bRep p) by
      rw [← RootedCountableClass.ballClass_mk, bRep_mk]; exact ballTreeVerts_ballClass_self p)
  let φ := ((bRep p).closedBallPointedIso p.1.2).symm.trans e
  have h2 := edist_map_pointedIso φ.symm (bRep p).root u
  rw [φ.symm.map_root] at h2; rw [← h2]
  change ((bRep p).graph.closedBallGraph (bRep p).root p.1.2).edist
    ((bRep p).graph.closedBallRoot (bRep p).root p.1.2) (φ.symm u) ≤ p.1.2
  rw [edist_closedBallGraph_root]; exact (φ.symm u).2
private lemma bRep_dist_le (p : ballTreeVerts ℋ) (u : (bRep p).verts) :
    (bRep p).graph.dist (bRep p).root u ≤ p.1.2 :=
  Nat.cast_le.mp (((bRep p).connected (bRep p).root u).coe_dist_eq_edist.symm ▸ bRep_edist_le p u)
private lemma bRep_verts_finite (hℋlf : ∀ c ∈ ℋ, c.IsLocallyFinite) (p : ballTreeVerts ℋ) :
    (bRep p).verts.Finite := by
  obtain ⟨c, hcℋ, hcball⟩ := p.2
  obtain ⟨x, hxmk, hxfin⟩ := RootedCountableClass.ballClass_finite_rep (hℋlf c hcℋ) p.1.2
  obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp ((bRep_mk p).trans (hcball.symm.trans hxmk.symm))
  have _ : Finite x.verts := hxfin.to_subtype
  have _ : Finite (bRep p).verts := Finite.of_equiv _ e.toIso.toEquiv.symm
  exact Set.toFinite _
private lemma iterParent_val (m : ℕ) (p : ballTreeVerts ℋ) :
    (ballTreeParent^[m] p).1 = (p.1.1.ballClass (p.1.2 - m), p.1.2 - m) := by
  induction m generalizing p with
  | zero => simp [ballTreeVerts_ballClass_self p]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (ballTreeParent p), ballTreeParent_val]
    have hsub : p.1.2 - 1 - m = p.1.2 - (m + 1) := by omega
    refine Prod.ext ?_ hsub
    rw [ballClass_ballClass p.1.1 (by omega : p.1.2 - 1 - m ≤ p.1.2 - 1), hsub]
private lemma iterParent_depth (m : ℕ) (p : ballTreeVerts ℋ) :
    (ballTreeParent^[m] p).1.2 = p.1.2 - m := congrArg Prod.snd (iterParent_val m p)
private lemma ballTreeParent_eq_self_of_depth_zero {p : ballTreeVerts ℋ} (h0 : p.1.2 = 0) :
    ballTreeParent p = p := Subtype.ext <| Prod.ext
  (by rw [ballTreeParent_val, h0, Nat.zero_sub]; simpa [h0] using ballTreeVerts_ballClass_self p)
  (by simp [h0])
private noncomputable def stepIso (p : ballTreeVerts ℋ) :
    PointedIso (bRep (ballTreeParent p)).graph (bRep (ballTreeParent p)).root
      ((bRep p).ballGraph (p.1.2 - 1)) ((bRep p).ballRoot (p.1.2 - 1)) :=
  (RootedCountableClass.mk_eq_iff.mp
    (show RootedCountableClass.mk (bRep (ballTreeParent p)) =
        RootedCountableClass.mk ((bRep p).closedBall (p.1.2 - 1)) by
      rw [← RootedCountableClass.ballClass_mk, bRep_mk, bRep_mk, ballTreeParent_val])).some.trans
    ((bRep p).closedBallPointedIso _)
private noncomputable def stepEmb (p : ballTreeVerts ℋ) :
    PointedEmbedding (bRep (ballTreeParent p)).graph (bRep (ballTreeParent p)).root
      (bRep p).graph (bRep p).root :=
  (⟨Embedding.induce _, rfl⟩ :
    PointedEmbedding ((bRep p).ballGraph (p.1.2 - 1)) ((bRep p).ballRoot (p.1.2 - 1))
      (bRep p).graph (bRep p).root).comp (stepIso p).toPointedEmbedding
private lemma stepEmb_edist (p : ballTreeVerts ℋ) (u : (bRep (ballTreeParent p)).verts) :
    (bRep p).graph.edist (bRep p).root (stepEmb p u) =
      (bRep (ballTreeParent p)).graph.edist (bRep (ballTreeParent p)).root u := by
  change (bRep p).graph.edist (bRep p).root (stepIso p u).1 = _
  rw [← edist_closedBallGraph_root (bRep p).graph (bRep p).root (p.1.2 - 1) (stepIso p u)]
  have h2 := edist_map_pointedIso (stepIso p) (bRep (ballTreeParent p)).root u
  rw [(stepIso p).map_root] at h2; exact h2
private lemma range_stepEmb (p : ballTreeVerts ℋ) :
    Set.range (stepEmb p) = (bRep p).graph.closedBallSet (bRep p).root (p.1.2 - 1) := by
  ext w; refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (stepIso p u).2, fun hw ↦ ⟨(stepIso p).symm ⟨w, hw⟩, ?_⟩⟩
  change (stepIso p ((stepIso p).symm ⟨w, hw⟩)).1 = w; rw [(stepIso p).apply_symm_apply]
private noncomputable def iterEmb :
    ∀ (m : ℕ) (p : ballTreeVerts ℋ),
      PointedEmbedding (bRep (ballTreeParent^[m] p)).graph (bRep (ballTreeParent^[m] p)).root
        (bRep p).graph (bRep p).root
  | 0, _ => PointedEmbedding.refl _ _
  | m + 1, p => (stepEmb p).comp (iterEmb m (ballTreeParent p))
private lemma iterEmb_edist (m : ℕ) (p : ballTreeVerts ℋ)
    (u : (bRep (ballTreeParent^[m] p)).verts) :
    (bRep p).graph.edist (bRep p).root (iterEmb m p u) =
      (bRep (ballTreeParent^[m] p)).graph.edist (bRep (ballTreeParent^[m] p)).root u := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    change (bRep p).graph.edist (bRep p).root (stepEmb p (iterEmb m (ballTreeParent p) u)) = _
    rw [stepEmb_edist, ih (ballTreeParent p) u]; rfl
private lemma range_iterEmb (m : ℕ) (p : ballTreeVerts ℋ) :
    Set.range (iterEmb m p) = (bRep p).graph.closedBallSet (bRep p).root (p.1.2 - m) := by
  induction m generalizing p with
  | zero =>
    ext w; simp only [iterEmb, Nat.sub_zero, Set.mem_range, mem_closedBallSet]
    exact ⟨fun _ ↦ bRep_edist_le p w, fun _ ↦ ⟨w, rfl⟩⟩
  | succ m ih =>
    ext w; refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [← hu, mem_closedBallSet, iterEmb_edist]
      have h := bRep_edist_le (ballTreeParent^[m + 1] p) u; rw [iterParent_depth] at h; exact h
    · obtain ⟨y, rfl⟩ := (range_stepEmb p).symm ▸ closedBallSet_mono _ _ (by omega) hw
      have hy : y ∈ (bRep (ballTreeParent p)).graph.closedBallSet
          (bRep (ballTreeParent p)).root ((ballTreeParent p).1.2 - m) := by
        rw [mem_closedBallSet, ← stepEmb_edist p y, ballTreeParent_val]
        simpa [Nat.sub_sub, add_comm] using hw
      obtain ⟨u, rfl⟩ := (ih (ballTreeParent p)).symm ▸ hy; exact ⟨u, rfl⟩
private lemma mem_range_iterEmb_of_dist_le (p : ballTreeVerts ℋ) (u : (bRep p).verts) {d : ℕ}
    (hd : d ≤ p.1.2) (hu : (bRep p).graph.dist (bRep p).root u ≤ d) :
    u ∈ Set.range (iterEmb (p.1.2 - d) p) := by
  rw [range_iterEmb, mem_closedBallSet, show p.1.2 - (p.1.2 - d) = d by omega,
    ← ((bRep p).connected _ _).coe_dist_eq_edist]
  exact Nat.cast_le.mpr hu
private abbrev GlueVert (ℋ : Set RootedCountableClass) : Type :=
  {x : Σ p : ballTreeVerts ℋ, (bRep p).verts //
    (bRep x.1).graph.edist (bRep x.1).root x.2 = x.1.1.2}
private noncomputable def glueIncl (p : ballTreeVerts ℋ) (u : (bRep p).verts) : GlueVert ℋ :=
  let d := (bRep p).graph.dist (bRep p).root u; let m := p.1.2 - d
  have hdl := bRep_dist_le p u
  have hmem := mem_range_iterEmb_of_dist_le p u hdl le_rfl
  ⟨⟨ballTreeParent^[m] p, hmem.choose⟩, by
    rw [← iterEmb_edist m p hmem.choose, hmem.choose_spec, iterParent_depth m p,
      show p.1.2 - m = d by omega, ((bRep p).connected (bRep p).root u).coe_dist_eq_edist]⟩
private lemma glueIncl_spec (p : ballTreeVerts ℋ) (u : (bRep p).verts) :
    let d := (bRep p).graph.dist (bRep p).root u; let m := p.1.2 - d
    (glueIncl p u).1.1 = ballTreeParent^[m] p ∧
      (glueIncl p u).1.1.1.2 = d ∧ iterEmb m p (glueIncl p u).1.2 = u :=
  have hdl := bRep_dist_le p u
  ⟨rfl, by change (ballTreeParent^[p.1.2 - _] p).1.2 = _; rw [iterParent_depth]; omega,
    (mem_range_iterEmb_of_dist_le p u hdl le_rfl).choose_spec⟩
private lemma glueIncl_eq_of_iterEmb (p : ballTreeVerts ℋ) (k : ℕ) (hk : k ≤ p.1.2)
    (v : (bRep (ballTreeParent^[k] p)).verts)
    (hv : (bRep (ballTreeParent^[k] p)).graph.edist (bRep (ballTreeParent^[k] p)).root v =
      (ballTreeParent^[k] p).1.2) :
    glueIncl p (iterEmb k p v) = ⟨⟨ballTreeParent^[k] p, v⟩, hv⟩ := by
  let u := iterEmb k p v
  have hd : (bRep p).graph.dist (bRep p).root u = p.1.2 - k := Nat.cast_injective <| by
    rw [((bRep p).connected _ _).coe_dist_eq_edist, iterEmb_edist, hv, iterParent_depth]
  have hcast : ∀ {m : ℕ}, m = k → ∀ (w : (bRep (ballTreeParent^[m] p)).verts),
      iterEmb m p w = iterEmb k p v → (⟨ballTreeParent^[m] p, w⟩ : Σ q, (bRep q).verts) =
        ⟨ballTreeParent^[k] p, v⟩ := by
    rintro _ rfl w hw; exact congrArg (Sigma.mk _) ((iterEmb _ p).injective hw)
  exact Subtype.ext (hcast (by omega) (glueIncl p u).1.2 (glueIncl_spec p u).2.2)
private lemma glueIncl_self (x : GlueVert ℋ) : glueIncl x.1.1 x.1.2 = x :=
  glueIncl_eq_of_iterEmb x.1.1 0 (Nat.zero_le _) x.1.2 x.2
private lemma glueIncl_injective (p : ballTreeVerts ℋ) : Function.Injective (glueIncl p) := by
  intro u₁ u₂ h
  have h1 := glueIncl_spec p u₁; have h2 := glueIncl_spec p u₂
  have hd : (bRep p).graph.dist (bRep p).root u₁ = (bRep p).graph.dist (bRep p).root u₂ := by
    rw [← h1.2.1, ← h2.2.1, h]
  have hcast : ∀ {m₁ m₂ : ℕ}, m₁ = m₂ →
      ∀ (w₁ : (bRep (ballTreeParent^[m₁] p)).verts) (w₂ : (bRep (ballTreeParent^[m₂] p)).verts),
      (⟨ballTreeParent^[m₁] p, w₁⟩ : Σ q, (bRep q).verts) = ⟨ballTreeParent^[m₂] p, w₂⟩ →
      iterEmb m₁ p w₁ = iterEmb m₂ p w₂ := by
    rintro _ _ rfl w₁ w₂ heq; exact congrArg (iterEmb _ p) (eq_of_heq (Sigma.mk.inj heq).2)
  rw [← h1.2.2, ← h2.2.2]; exact hcast (by omega) _ _ (congrArg Subtype.val h)
private lemma glueIncl_stepEmb (p : ballTreeVerts ℋ) (v : (bRep (ballTreeParent p)).verts) :
    glueIncl p (stepEmb p v) = glueIncl (ballTreeParent p) v := by
  by_cases h0 : p.1.2 = 0
  · have hp : ballTreeParent p = p := ballTreeParent_eq_self_of_depth_zero h0
    have hv : v = (bRep (ballTreeParent p)).root := by
      have hed := bRep_edist_le (ballTreeParent p) v
      rw [show (ballTreeParent p).1.2 = 0 by rw [hp, h0]] at hed
      exact ((bRep (ballTreeParent p)).graph.edist_eq_zero_iff.mp (le_zero_iff.mp hed)).symm
    subst hv; rw [(stepEmb p).map_root]; generalize ballTreeParent p = q at hp; subst hp; rfl
  · let x := glueIncl (ballTreeParent p) v
    set m' := (ballTreeParent p).1.2 -
      (bRep (ballTreeParent p)).graph.dist (bRep (ballTreeParent p)).root v
    have hstep : stepEmb p v = iterEmb (m' + 1) p x.1.2 := by
      change stepEmb p v = stepEmb p (iterEmb m' (ballTreeParent p) x.1.2)
      rw [(glueIncl_spec (ballTreeParent p) v).2.2]
    rw [hstep]
    exact glueIncl_eq_of_iterEmb p (m' + 1) (by simp only [m', ballTreeParent_val]; omega) x.1.2 x.2
private lemma glueIncl_iterEmb (k : ℕ) (p : ballTreeVerts ℋ)
    (v : (bRep (ballTreeParent^[k] p)).verts) :
    glueIncl p (iterEmb k p v) = glueIncl (ballTreeParent^[k] p) v := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    change glueIncl p (stepEmb p (iterEmb k (ballTreeParent p) v)) = _
    rw [glueIncl_stepEmb, ih (ballTreeParent p) v]; rfl
private noncomputable def glueRoot (hne : ℋ.Nonempty) : GlueVert ℋ :=
  ⟨⟨ballTreeRoot hne, (bRep (ballTreeRoot hne)).root⟩, by simp⟩
private lemma glueIncl_root (hne : ℋ.Nonempty) (p : ballTreeVerts ℋ) :
    glueIncl p (bRep p).root = glueRoot hne := by
  have hp : ballTreeParent^[p.1.2] p = ballTreeRoot hne :=
    eq_ballTreeRoot_of_depth_zero hne (by rw [iterParent_depth]; omega)
  have heq := glueIncl_eq_of_iterEmb p p.1.2 le_rfl (bRep (ballTreeParent^[p.1.2] p)).root
    (by simp [iterParent_depth])
  rw [(iterEmb p.1.2 p).map_root] at heq; rw [heq]
  exact Subtype.ext ((fun {q₁ q₂ : ballTreeVerts ℋ} (hq : q₁ = q₂) ↦ by
    subst hq; rfl : ∀ {q₁ q₂ : ballTreeVerts ℋ}, q₁ = q₂ →
      (⟨q₁, (bRep q₁).root⟩ : Σ q, (bRep q).verts) = ⟨q₂, (bRep q₂).root⟩) hp)
private noncomputable def glueGraph (ℋ : Set RootedCountableClass) : SimpleGraph (GlueVert ℋ) where
  Adj x y := ∃ (q : ballTreeVerts ℋ) (u v : (bRep q).verts),
    glueIncl q u = x ∧ glueIncl q v = y ∧ (bRep q).graph.Adj u v
  symm := ⟨fun _ _ ⟨q, u, v, hu, hv, hadj⟩ ↦ ⟨q, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨q, u, _, hu, hv, hadj⟩ ↦
    (bRep q).graph.loopless.irrefl u ((glueIncl_injective q (hu.trans hv.symm)) ▸ hadj)⟩
private lemma glueGraph_adj_glueIncl_iff (q : ballTreeVerts ℋ) (u v : (bRep q).verts) :
    (glueGraph ℋ).Adj (glueIncl q u) (glueIncl q v) ↔ (bRep q).graph.Adj u v := by
  refine ⟨?_, fun hadj ↦ ⟨q, u, v, rfl, rfl, hadj⟩⟩
  have hdir : ∀ {q₁ q₂ : ballTreeVerts ℋ} {u₁ v₁ : (bRep q₁).verts} {u₂ v₂ : (bRep q₂).verts},
      glueIncl q₁ u₁ = glueIncl q₂ u₂ → glueIncl q₁ v₁ = glueIncl q₂ v₂ →
      (glueIncl q₁ u₁).1.1.1.2 ≤ (glueIncl q₁ v₁).1.1.1.2 →
      (bRep q₂).graph.Adj u₂ v₂ → (bRep q₁).graph.Adj u₁ v₁ := by
    intro q₁ q₂ u₁ v₁ u₂ v₂ hu hv hle hadj
    let dv := (glueIncl q₁ v₁).1.1.1.2
    have hdv1 : (bRep q₁).graph.dist (bRep q₁).root v₁ = dv := (glueIncl_spec q₁ v₁).2.1.symm
    have hdv2 : (bRep q₂).graph.dist (bRep q₂).root v₂ = dv := by
      rw [← (glueIncl_spec q₂ v₂).2.1, ← hv]
    have hdu1 : (bRep q₁).graph.dist (bRep q₁).root u₁ ≤ dv := (glueIncl_spec q₁ u₁).2.1 ▸ hle
    have hdu2 : (bRep q₂).graph.dist (bRep q₂).root u₂ ≤ dv := by
      rw [← (glueIncl_spec q₂ u₂).2.1, ← hu]; exact hle
    let k₁ := q₁.1.2 - dv; let k₂ := q₂.1.2 - dv
    have hp_eq : ballTreeParent^[k₁] q₁ = ballTreeParent^[k₂] q₂ := by
      have ha : (glueIncl q₁ v₁).1.1 = ballTreeParent^[k₁] q₁ := by
        simpa [k₁, hdv1] using (glueIncl_spec q₁ v₁).1
      have hb : (glueIncl q₂ v₂).1.1 = ballTreeParent^[k₂] q₂ := by
        simpa [k₂, hdv2] using (glueIncl_spec q₂ v₂).1
      rw [← ha, ← hb, hv]
    obtain ⟨a₁, ha₁⟩ := mem_range_iterEmb_of_dist_le q₁ u₁ (hdv1 ▸ bRep_dist_le q₁ v₁) hdu1
    obtain ⟨b₁, hb₁⟩ := mem_range_iterEmb_of_dist_le q₁ v₁ (hdv1 ▸ bRep_dist_le q₁ v₁) hdv1.le
    obtain ⟨a₂, ha₂⟩ := mem_range_iterEmb_of_dist_le q₂ u₂ (hdv2 ▸ bRep_dist_le q₂ v₂) hdu2
    obtain ⟨b₂, hb₂⟩ := mem_range_iterEmb_of_dist_le q₂ v₂ (hdv2 ▸ bRep_dist_le q₂ v₂) hdv2.le
    rw [← ha₁, ← hb₁, (iterEmb k₁ q₁).map_adj_iff]
    rw [← ha₂, ← hb₂, (iterEmb k₂ q₂).map_adj_iff] at hadj
    have hstep : ∀ {p₁ p₂ : ballTreeVerts ℋ}, p₁ = p₂ →
        ∀ (x₁ y₁ : (bRep p₁).verts) (x₂ y₂ : (bRep p₂).verts),
        glueIncl p₁ x₁ = glueIncl p₂ x₂ → glueIncl p₁ y₁ = glueIncl p₂ y₂ →
        (bRep p₂).graph.Adj x₂ y₂ → (bRep p₁).graph.Adj x₁ y₁ := by
      rintro _ _ rfl x₁ y₁ x₂ y₂ hx hy hxy
      rwa [glueIncl_injective _ hx, glueIncl_injective _ hy]
    exact hstep hp_eq a₁ b₁ a₂ b₂
      (by rw [← glueIncl_iterEmb, ha₁, ← glueIncl_iterEmb, ha₂, hu])
      (by rw [← glueIncl_iterEmb, hb₁, ← glueIncl_iterEmb, hb₂, hv]) hadj
  rintro ⟨q', u', v', hu', hv', hadj⟩
  rcases le_total (glueIncl q u).1.1.1.2 (glueIncl q v).1.1.1.2 with hle | hle
  · exact hdir hu'.symm hv'.symm hle hadj
  · exact (hdir hv'.symm hu'.symm hle hadj.symm).symm
private noncomputable def glueInclEmb (hne : ℋ.Nonempty) (q : ballTreeVerts ℋ) :
    PointedEmbedding (bRep q).graph (bRep q).root (glueGraph ℋ) (glueRoot hne) where
  toEmbedding := ⟨⟨glueIncl q, glueIncl_injective q⟩, fun {u v} ↦ glueGraph_adj_glueIncl_iff q u v⟩
  map_root' := glueIncl_root hne q
private lemma glueGraph_connected (hne : ℋ.Nonempty) : (glueGraph ℋ).Connected := by
  have hreach : ∀ x : GlueVert ℋ, (glueGraph ℋ).Reachable (glueRoot hne) x := fun x ↦ by
    have h1 := ((bRep x.1.1).connected (bRep x.1.1).root x.1.2).map
      (glueInclEmb hne x.1.1).toPointedCopy.toCopy.toHom
    change (glueGraph ℋ).Reachable (glueIncl x.1.1 (bRep x.1.1).root) (glueIncl x.1.1 x.1.2) at h1
    rwa [glueIncl_root hne, glueIncl_self] at h1
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨glueRoot hne⟩ }
private lemma glueGraph_isLocallyFinite (hℋlf : ∀ c ∈ ℋ, c.IsLocallyFinite)
    (hTlf : (ballTree ℋ).IsLocallyFinite) : (glueGraph ℋ).IsLocallyFinite := by
  intro x; let r := x.1.1.1.2 + 1
  have hsub : (glueGraph ℋ).neighborSet x ⊆ {y : GlueVert ℋ | y.1.1.1.2 ≤ r} := by
    rintro y ⟨q, u, v, hu, hv, hadj⟩
    have hx : (bRep q).graph.edist (bRep q).root u = (x.1.1.1.2 : ℕ∞) := by
      rw [← hu, (glueIncl_spec q u).2.1, ((bRep q).connected _ _).coe_dist_eq_edist]
    have hy : (bRep q).graph.edist (bRep q).root v = (y.1.1.1.2 : ℕ∞) := by
      rw [← hv, (glueIncl_spec q v).2.1, ((bRep q).connected _ _).coe_dist_eq_edist]
    exact Nat.cast_le.mp <| hy ▸ ((bRep q).graph.edist_triangle.trans <| by
      rw [hx, edist_eq_one_iff_adj.mpr hadj]; simp [r])
  let P : Set (ballTreeVerts ℋ) := {p | p.1.2 ≤ r}
  have _ : Finite P := (ballTree_sublevel_finite_of_isLocallyFinite hTlf r).to_subtype
  have _ : ∀ p : P, Finite (bRep p.1).verts := fun p ↦ (bRep_verts_finite hℋlf p.1).to_subtype
  have _ : Finite {y : GlueVert ℋ // y.1.1.1.2 ≤ r} :=
    Finite.of_injective (fun y ↦ (⟨⟨y.1.1.1, y.2⟩, y.1.1.2⟩ : Σ p : P, (bRep p.1).verts))
      fun _ _ h ↦ Subtype.ext <| Subtype.ext <|
        Sigma.ext (congrArg (fun z : Σ p : P, (bRep p.1).verts ↦ z.1.1) h) (Sigma.mk.inj_iff.mp h).2
  exact (Set.toFinite _).subset hsub
private lemma glueGraph_rootedStronglyContains (hne : ℋ.Nonempty)
    (hℋlf : ∀ c ∈ ℋ, c.IsLocallyFinite) (hTlf : (ballTree ℋ).IsLocallyFinite) :
    RootedStronglyContainsClass (glueGraph ℋ) (glueRoot hne) ℋ := by
  intro c hc x hx
  have hxlf : x.IsLocallyFinite := by
    rw [← RootedCountableClass.isLocallyFinite_mk, hx]; exact hℋlf c hc
  refine exists_pointedEmbedding_of_forall_closedBall x.connected hxlf
    (glueGraph_isLocallyFinite hℋlf hTlf) fun r ↦ ?_
  let q : ballTreeVerts ℋ := ⟨(c.ballClass r, r), ⟨c, hc, rfl⟩⟩
  obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp
    (show RootedCountableClass.mk (x.closedBall r) = RootedCountableClass.mk (bRep q) by
      rw [bRep_mk, ← RootedCountableClass.ballClass_mk, hx])
  exact ⟨(glueInclEmb hne q).comp ((x.closedBallPointedIso r).symm.trans e).toPointedEmbedding⟩
private lemma exists_rooted_locallyFinite_stronglyContains {ℋ : Set RootedCountableClass}
    (hℋlf : ∀ c ∈ ℋ, c.IsLocallyFinite) (hTlf : (ballTree ℋ).IsLocallyFinite) :
    ∃ (V : Type) (H : SimpleGraph V) (v : V),
      H.Connected ∧ H.IsLocallyFinite ∧ RootedStronglyContainsClass H v ℋ := by
  by_cases hne : ℋ.Nonempty
  · exact ⟨GlueVert ℋ, glueGraph ℋ, glueRoot hne, glueGraph_connected hne,
      glueGraph_isLocallyFinite hℋlf hTlf, glueGraph_rootedStronglyContains hne hℋlf hTlf⟩
  · exact ⟨Unit, ⊥, (), ⟨fun _ _ ↦ Reachable.refl _⟩, IsLocallyFinite.of_finite _,
      fun c hc ↦ absurd ⟨c, hc⟩ hne⟩

end GlueConstruction

section SpineGluing

private def spineGraph {V : ℕ → Type} (H : ∀ i, SimpleGraph (V i)) (v : ∀ i, V i) :
    SimpleGraph (Σ i : ℕ, V i) where
  Adj x y :=
    (∃ h : x.1 = y.1, (H x.1).Adj x.2 (h ▸ y.2)) ∨
    (x.1 + 1 = y.1 ∧ x.2 = v x.1 ∧ y.2 = v y.1) ∨
    (y.1 + 1 = x.1 ∧ y.2 = v y.1 ∧ x.2 = v x.1)
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ (⟨h, hab⟩ | h | h)
    · dsimp only at h; subst h; exact Or.inl ⟨rfl, hab.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    rintro ⟨i, a⟩ (⟨_, haa⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact (H i).loopless.irrefl a haa
    · omega
    · omega⟩
private def spineComponentEmb {V : ℕ → Type} (H : ∀ i, SimpleGraph (V i)) (v : ∀ i, V i)
    (i : ℕ) : H i ↪g spineGraph H v where
  toFun a := ⟨i, a⟩
  inj' _ _ h := by simpa using h
  map_rel_iff' {a b} := by
    change (spineGraph H v).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (H i).Adj a b
    refine ⟨?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · dsimp only at h; omega
    · dsimp only at h; omega
private lemma spineGraph_connected {V : ℕ → Type} (H : ∀ i, SimpleGraph (V i)) (v : ∀ i, V i)
    (hconn : ∀ i, (H i).Connected) : (spineGraph H v).Connected := by
  have hroot : ∀ i : ℕ, (spineGraph H v).Reachable ⟨0, v 0⟩ ⟨i, v i⟩ := fun i ↦ by
    induction i with
    | zero => exact Reachable.refl _
    | succ i ih => exact ih.trans (Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  have hreach : ∀ x : Σ i : ℕ, V i, (spineGraph H v).Reachable ⟨0, v 0⟩ x := fun ⟨i, a⟩ ↦
    (hroot i).trans (((hconn i) (v i) a).map (spineComponentEmb H v i).toHom)
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨⟨0, v 0⟩⟩ }
private lemma spineGraph_isLocallyFinite {V : ℕ → Type} (H : ∀ i, SimpleGraph (V i))
    (v : ∀ i, V i) (hlf : ∀ i, (H i).IsLocallyFinite) : (spineGraph H v).IsLocallyFinite := by
  rintro ⟨i, a⟩
  let S : Set (Σ j : ℕ, V j) :=
    ((fun b ↦ (⟨i, b⟩ : Σ j : ℕ, V j)) '' (H i).neighborSet a) ∪
      {⟨i + 1, v (i + 1)⟩, ⟨i - 1, v (i - 1)⟩}
  have hSfin : S.Finite := ((hlf i a).image _).union ((Set.finite_singleton _).insert _)
  refine hSfin.subset ?_
  rintro ⟨j, b⟩ (⟨h, hadj⟩ | ⟨h, _, hb⟩ | ⟨h, hb, _⟩)
  · dsimp only at h; subst h; exact Or.inl ⟨b, hadj, rfl⟩
  · dsimp only at h hb; subst h; rw [hb]; exact Or.inr (Or.inl rfl)
  · dsimp only at h hb; have hj : j = i - 1 := by omega
    subst hj; rw [hb]; exact Or.inr (Or.inr rfl)

end SpineGluing

/-- Characterization of classes of connected locally finite graphs admitting a connected locally
finite (strongly) containing graph via countable locally finite ball-tree decompositions of
`toRootedClass 𝒢`. -/
theorem exists_locallyFinite_containsClass_tfae {𝒢 : Set CountableGraph}
    (h𝒢 : ∀ G ∈ 𝒢, G.IsLocallyFinite) :
    List.TFAE
      [ ∃ (V : Type) (H : SimpleGraph V),
          H.Connected ∧ H.IsLocallyFinite ∧ StronglyContainsClass H 𝒢,
        ∃ (V : Type) (H : SimpleGraph V),
          H.Connected ∧ H.IsLocallyFinite ∧ ContainsClass H 𝒢,
        ∃ ℋ : ℕ → Set RootedCountableClass,
          toRootedClass 𝒢 = ⋃ i : ℕ, ℋ i ∧ ∀ i : ℕ, (ballTree (ℋ i)).IsLocallyFinite ] := by
  tfae_have 1 → 2 := fun ⟨V, H, hconn, hlf, hstrong⟩ ↦ ⟨V, H, hconn, hlf, hstrong.containsClass⟩
  tfae_have 2 → 3 := by
    rintro ⟨V, H, hconn, hlf, hcont⟩
    have _ : Countable V := hconn.countable_of_isLocallyFinite hlf
    have _ : Nonempty V := hconn.nonempty
    obtain ⟨v, hv_surj⟩ := exists_surjective_nat V
    let ℋ : ℕ → Set RootedCountableClass := fun i ↦
      toRootedClass 𝒢 ∩ {c | ∃ x : RootedCountableGraph,
        RootedCountableClass.mk x = c ∧ Nonempty (PointedCopy x.graph x.root H (v i))}
    refine ⟨ℋ, Set.Subset.antisymm ?_ (Set.iUnion_subset fun _ ↦ Set.inter_subset_left), fun i ↦ ?_⟩
    · rintro c ⟨G, hG, u, rfl⟩
      obtain ⟨f⟩ := hcont G hG; obtain ⟨i, hi⟩ := hv_surj (f u)
      exact Set.mem_iUnion.mpr ⟨i, ⟨G, hG, u, rfl⟩, ⟨G, u⟩, rfl, ⟨⟨f, hi.symm⟩⟩⟩
    · refine ballTree_isLocallyFinite_of_ball_encard_le
        (f := fun r ↦ (H.closedBallSet (v i) r).ncard) fun c ⟨_, x, hxmk, ⟨f⟩⟩ r ↦ ⟨x, hxmk, ?_⟩
      calc (x.graph.closedBallSet x.root r).encard
          = (f '' x.graph.closedBallSet x.root r).encard := (f.injective.encard_image _).symm
        _ ≤ (H.closedBallSet (v i) r).encard :=
            Set.encard_le_encard (f.mapsTo_closedBallSet r).image_subset
        _ = ((H.closedBallSet (v i) r).ncard : ℕ∞) :=
            (hlf.finite_closedBallSet (v i) r).cast_ncard_eq.symm
  tfae_have 3 → 1 := by
    rintro ⟨ℋ, hcov, hTlf⟩
    have hℋlf : ∀ i, ∀ c ∈ ℋ i, c.IsLocallyFinite := fun i c hc ↦
      toRootedClass_subset_locallyFinite h𝒢 c (hcov.symm ▸ Set.mem_iUnion.mpr ⟨i, hc⟩)
    let piece (i : ℕ) := exists_rooted_locallyFinite_stronglyContains (hℋlf i) (hTlf i)
    let V (i : ℕ) : Type := (piece i).choose
    let H (i : ℕ) : SimpleGraph (V i) := (piece i).choose_spec.choose
    let v (i : ℕ) : V i := (piece i).choose_spec.choose_spec.choose
    have hconn (i : ℕ) : (H i).Connected := (piece i).choose_spec.choose_spec.choose_spec.1
    have hlf (i : ℕ) : (H i).IsLocallyFinite := (piece i).choose_spec.choose_spec.choose_spec.2.1
    have hstr (i : ℕ) : RootedStronglyContainsClass (H i) (v i) (ℋ i) :=
      (piece i).choose_spec.choose_spec.choose_spec.2.2
    refine ⟨Σ i : ℕ, V i, spineGraph H v, spineGraph_connected H v hconn,
      spineGraph_isLocallyFinite H v hlf, fun G hG ↦ ?_⟩
    obtain ⟨u⟩ := G.connected.nonempty
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ mk_mem_toRootedClass_of_mem hG u)
    obtain ⟨f⟩ := hstr i _ hi ⟨G, u⟩ rfl
    exact ⟨(spineComponentEmb H v i).comp f.toEmbedding⟩
  tfae_finish

/-- `CountableGraph` formulation of `exists_locallyFinite_containsClass_tfae`. -/
theorem exists_countableGraph_locallyFinite_containsClass_tfae {𝒢 : Set CountableGraph}
    (h𝒢 : ∀ G ∈ 𝒢, G.IsLocallyFinite) :
    List.TFAE
      [ ∃ H : CountableGraph, H.IsLocallyFinite ∧ StronglyContainsClass H.graph 𝒢,
        ∃ H : CountableGraph, H.IsLocallyFinite ∧ ContainsClass H.graph 𝒢,
        ∃ ℋ : ℕ → Set RootedCountableClass,
          toRootedClass 𝒢 = ⋃ i : ℕ, ℋ i ∧ ∀ i : ℕ, (ballTree (ℋ i)).IsLocallyFinite ] := by
  have h := exists_locallyFinite_containsClass_tfae h𝒢
  tfae_have 1 ↔ 2 := by
    rw [exists_countableGraph_stronglyContainsClass_iff.{0},
      exists_countableGraph_containsClass_iff.{0}]
    exact h.out 1 2
  tfae_have 2 ↔ 3 := by rw [exists_countableGraph_containsClass_iff.{0}]; exact h.out 2 3
  tfae_finish

end BallTreeGluing

/-! ### Corollaries for Bounded-Degree and Growth-Bounded Classes -/

section GrowthCorollaries

/-- Countable growth-bound criterion: if there is a countable family `f : ℕ → ℕ → ℕ` such that
every rooted graph `(G, v)` with `G ∈ 𝒢` has `|B_G(v, r)| ≤ f i r` for some `i` and all `r`, then
some locally finite `CountableGraph` strongly contains `𝒢`. -/
theorem exists_locallyFinite_stronglyContains_of_countable_growth_bound
    {𝒢 : Set CountableGraph} (f : ℕ → ℕ → ℕ)
    (hbdd : ∀ G ∈ 𝒢, ∀ v : G.verts,
      ∃ i : ℕ, ∀ r : ℕ, (G.graph.closedBallSet v r).encard ≤ (f i r : ℕ∞)) :
    ∃ H : CountableGraph, H.IsLocallyFinite ∧ StronglyContainsClass H.graph 𝒢 := by
  have h𝒢lf : ∀ G ∈ 𝒢, G.IsLocallyFinite := fun G hG v ↦ by
    obtain ⟨i, hi⟩ := hbdd G hG v
    exact (Set.finite_of_encard_le_coe (hi 1)).subset fun w hw ↦ (edist_eq_one_iff_adj.mpr hw).le
  let ℋ : ℕ → Set RootedCountableClass := fun i ↦
    toRootedClass 𝒢 ∩ {c | ∃ x : RootedCountableGraph,
      RootedCountableClass.mk x = c ∧
      ∀ r : ℕ, (x.graph.closedBallSet x.root r).encard ≤ (f i r : ℕ∞)}
  apply ((exists_countableGraph_locallyFinite_containsClass_tfae h𝒢lf).out 1 3).mpr
  refine ⟨ℋ, Set.Subset.antisymm ?_ (Set.iUnion_subset fun _ ↦ Set.inter_subset_left), fun i ↦
    ballTree_isLocallyFinite_of_ball_encard_le (f := f i)
      fun c ⟨_, x, hxmk, hxb⟩ r ↦ ⟨x, hxmk, hxb r⟩⟩
  rintro c ⟨G, hG, v, rfl⟩; obtain ⟨i, hi⟩ := hbdd G hG v
  exact Set.mem_iUnion.mpr ⟨i, ⟨G, hG, v, rfl⟩, ⟨G, v⟩, rfl, hi⟩

/-- For every `d : ℕ`, there is a connected locally finite countable graph strongly containing
`boundedDegreeClass d`. -/
theorem exists_locallyFinite_stronglyContains_boundedDegreeClass (d : ℕ) :
    ∃ H : CountableGraph, H.IsLocallyFinite ∧
      StronglyContainsClass H.graph (boundedDegreeClass d) := by
  refine exists_locallyFinite_stronglyContains_of_countable_growth_bound
    (fun _ r ↦ (d + 1) ^ r) fun G hG v ↦ ⟨0, fun r ↦ ?_⟩
  obtain ⟨hfin, hncard⟩ := ncard_closedBallSet_le_of_degree_le (fun u ↦ (hG u).le) v r
  rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr hncard

/-- There is a connected locally finite countable graph strongly containing
`⋃ d : ℕ, boundedDegreeClass d`. -/
theorem exists_locallyFinite_stronglyContains_iUnion_boundedDegreeClass :
    ∃ H : CountableGraph, H.IsLocallyFinite ∧
      StronglyContainsClass H.graph (⋃ d : ℕ, boundedDegreeClass d) := by
  refine exists_locallyFinite_stronglyContains_of_countable_growth_bound
    (fun d r ↦ (d + 1) ^ r) fun G hG v ↦ ?_
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hG
  refine ⟨d, fun r ↦ ?_⟩
  obtain ⟨hfin, hncard⟩ := ncard_closedBallSet_le_of_degree_le (fun u ↦ (hd u).le) v r
  rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr hncard

/-- There is a connected locally finite countable graph strongly containing `polyGrowthClass`. -/
theorem exists_locallyFinite_stronglyContains_polyGrowthClass :
    ∃ H : CountableGraph, H.IsLocallyFinite ∧ StronglyContainsClass H.graph polyGrowthClass := by
  refine exists_locallyFinite_stronglyContains_of_countable_growth_bound
    (fun i r ↦ (Nat.unpair i).1 * (r + 1) ^ (Nat.unpair i).2) fun G hG v ↦ ?_
  obtain ⟨a, b, v₀, hab⟩ := hasPolyGrowth_iff_exists_mul_pow.mp hG
  let k := G.graph.dist v₀ v
  have hk : G.graph.edist v₀ v = (k : ℕ∞) := (G.connected v₀ v).coe_dist_eq_edist.symm
  refine ⟨Nat.pair (a * (k + 1) ^ b) b, fun r ↦ ?_⟩
  rw [Nat.unpair_pair]
  have hsub : G.graph.closedBallSet v r ⊆ G.graph.closedBallSet v₀ (r + k) := fun w hw ↦ by
    rw [mem_closedBallSet] at hw ⊢
    calc G.graph.edist v₀ w ≤ G.graph.edist v₀ v + G.graph.edist v w := G.graph.edist_triangle
      _ ≤ (k : ℕ∞) + (r : ℕ∞) := add_le_add hk.le hw
      _ = ((r + k : ℕ) : ℕ∞) := by push_cast; ring
  calc (G.graph.closedBallSet v r).encard
      ≤ (G.graph.closedBallSet v₀ (r + k)).encard := Set.encard_le_encard hsub
    _ ≤ ((a * (r + k + 1) ^ b : ℕ) : ℕ∞) := hab (r + k)
    _ ≤ ((a * (k + 1) ^ b * (r + 1) ^ b : ℕ) : ℕ∞) := by
        refine Nat.cast_le.mpr ?_; rw [mul_assoc, ← mul_pow]
        exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by nlinarith) b)

end GrowthCorollaries

/-! ### Closed Graph Classes and Main Characterization -/

section ClosedClasses

private lemma ballTreeVerts_closure_eq {ℋ : Set RootedCountableClass}
    (hℋlf : ∀ c ∈ ℋ, c.IsLocallyFinite) :
    ballTreeVerts (Subtype.val '' closure (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass)) =
      ballTreeVerts ℋ := by
  refine Set.Subset.antisymm ?_ fun ⟨B, r⟩ ⟨c, hcℋ, hcball⟩ ↦
    ⟨c, ⟨⟨c, hℋlf c hcℋ⟩, subset_closure hcℋ, rfl⟩, hcball⟩
  rintro ⟨B, r⟩ ⟨c, ⟨x, hxcl, rfl⟩, hcball⟩
  have hmem : x.1 ∈ closure ℋ := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hxcl ε hε; exact ⟨y.1, hy, hdist⟩
  obtain ⟨g, hgℋ, hgball⟩ := mem_closure_iff_forall_ballClass.mp hmem r
  exact ⟨g, hgℋ, hgball.trans hcball⟩

private lemma ballTree_isLocallyFinite_of_ballTreeVerts_eq {ℋ₁ ℋ₂ : Set RootedCountableClass}
    (heq : ballTreeVerts ℋ₁ = ballTreeVerts ℋ₂) (hlf : (ballTree ℋ₁).IsLocallyFinite) :
    (ballTree ℋ₂).IsLocallyFinite :=
  (Iso.isLocallyFinite_iff (⟨⟨fun p ↦ ⟨p.1, heq ▸ p.2⟩, fun p ↦ ⟨p.1, heq.symm ▸ p.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩ : ballTree ℋ₁ ≃g ballTree ℋ₂)).mp hlf

/-- Closed-class characterization: for a ball-closed class `𝒢` of connected locally finite graphs,
containment in a connected locally finite graph, $\sigma$-compactness of
`Subtype.val ⁻¹' toRootedClass 𝒢`, and absence of a subdivision of $T_\infty$ in
`ballTree (toRootedClass 𝒢)` are equivalent. -/
theorem exists_locallyFinite_containsClass_of_isClosedBallClass_tfae {𝒢 : Set CountableGraph}
    (hcl : IsClosedBallClass 𝒢) :
    List.TFAE
      [ ∃ (V : Type) (H : SimpleGraph V),
          H.Connected ∧ H.IsLocallyFinite ∧ ContainsClass H 𝒢,
        IsSigmaCompact (Subtype.val ⁻¹' toRootedClass 𝒢 : Set LocallyFiniteRootedClass),
        ¬ HasSubdivInfRegTree (ballTree (toRootedClass 𝒢)) ] := by
  have hclR : IsClosedRootedClass (toRootedClass 𝒢) :=
    (isClosedBallClass_iff_isClosedRootedClass hcl.isIsoClosed hcl.1).mp hcl
  tfae_have 2 ↔ 3 := isSigmaCompact_iff_not_hasSubdivInfRegTree hclR
  tfae_have 1 → 2 := by
    intro h1
    obtain ⟨ℋ, hcov, hTlf⟩ := ((exists_locallyFinite_containsClass_tfae hcl.1).out 2 3).mp h1
    let K : ℕ → Set LocallyFiniteRootedClass := fun i ↦ closure (Subtype.val ⁻¹' ℋ i)
    have hℋsub : ∀ i, ℋ i ⊆ toRootedClass 𝒢 := fun i c hc ↦ hcov.symm ▸ Set.mem_iUnion.mpr ⟨i, hc⟩
    refine ⟨K, fun i ↦ ?_, Set.Subset.antisymm
      (Set.iUnion_subset fun i ↦ closure_minimal (Set.preimage_mono (hℋsub i)) hclR.2)
      fun x hx ↦ ?_⟩
    · have hclKi : IsClosedRootedClass (Subtype.val '' K i) :=
        ⟨fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2,
          (Subtype.val_injective.preimage_image (K i)).symm ▸ isClosed_closure⟩
      have hTlf' := ballTree_isLocallyFinite_of_ballTreeVerts_eq
        (ballTreeVerts_closure_eq fun c hc ↦ hclR.1 c (hℋsub i hc)).symm (hTlf i)
      simpa [Subtype.val_injective.preimage_image] using
        (isCompact_iff_isLocallyFinite_ballTree hclKi).mpr hTlf'
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ (hx : x.1 ∈ toRootedClass 𝒢))
      exact Set.mem_iUnion.mpr ⟨i, subset_closure hi⟩
  tfae_have 2 → 1 := by
    rintro ⟨K, hKcomp, hKcov⟩
    apply ((exists_locallyFinite_containsClass_tfae hcl.1).out 2 3).mpr
    refine ⟨fun i ↦ Subtype.val '' K i, ?_, fun i ↦ ?_⟩
    · have himg : Subtype.val '' (Subtype.val ⁻¹' toRootedClass 𝒢 : Set LocallyFiniteRootedClass) =
          toRootedClass 𝒢 := Set.image_preimage_eq_iff.mpr fun c hc ↦ ⟨⟨c, hclR.1 c hc⟩, rfl⟩
      rw [← himg, ← hKcov, Set.image_iUnion]
    · have hclKi : IsClosedRootedClass (Subtype.val '' K i) :=
        ⟨fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2,
          (Subtype.val_injective.preimage_image (K i)).symm ▸ (hKcomp i).isClosed⟩
      exact (isCompact_iff_isLocallyFinite_ballTree hclKi).mp
        ((Subtype.val_injective.preimage_image (K i)).symm ▸ hKcomp i)
  tfae_finish

/-- Ambient-space $\sigma$-compactness equivalence for closed classes: `𝒢` is contained in a
connected locally finite graph if and only if `toRootedClass 𝒢` is $\sigma$-compact in
`RootedCountableClass`. -/
theorem exists_locallyFinite_containsClass_iff_isSigmaCompact {𝒢 : Set CountableGraph}
    (hcl : IsClosedBallClass 𝒢) :
    (∃ (V : Type) (H : SimpleGraph V),
        H.Connected ∧ H.IsLocallyFinite ∧ ContainsClass H 𝒢) ↔
      IsSigmaCompact (toRootedClass 𝒢) := by
  rw [isSigmaCompact_iff_isSigmaCompact_subtype (toRootedClass_subset_locallyFinite hcl.1)]
  exact (exists_locallyFinite_containsClass_of_isClosedBallClass_tfae hcl).out 1 2

/-- Main characterization for closed graph classes: for a ball-closed class `𝒢` of connected
locally finite graphs, strong containment in a connected locally finite graph, containment in a
connected locally finite graph, and absence of a subdivision of $T_\infty$ in
`ballTree (toRootedClass 𝒢)` are equivalent. -/
theorem universal_locallyFinite_closed_tfae {𝒢 : Set CountableGraph}
    (hcl : IsClosedBallClass 𝒢) :
    List.TFAE
      [ ∃ (V : Type) (H : SimpleGraph V),
          H.Connected ∧ H.IsLocallyFinite ∧ StronglyContainsClass H 𝒢,
        ∃ (V : Type) (H : SimpleGraph V),
          H.Connected ∧ H.IsLocallyFinite ∧ ContainsClass H 𝒢,
        ¬ HasSubdivInfRegTree (ballTree (toRootedClass 𝒢)) ] := by
  have h1 := exists_locallyFinite_containsClass_tfae hcl.1
  have h2 := exists_locallyFinite_containsClass_of_isClosedBallClass_tfae hcl
  tfae_have 1 ↔ 2 := h1.out 1 2
  tfae_have 2 ↔ 3 := h2.out 1 3
  tfae_finish

end ClosedClasses

/-! ### Non-Universality of Trees, $\mathcal{G}_\infty$ (de Bruijn), and Planar Graphs -/

section NonUniversality

/-- The class of all connected, locally finite countable trees. -/
def treeClass : Set CountableGraph := {G | G.graph.IsTree ∧ G.IsLocallyFinite}
theorem treeClass_def : treeClass = {G | G.graph.IsTree ∧ G.IsLocallyFinite} := rfl
@[simp, grind =] theorem mem_treeClass_iff {G : CountableGraph} :
    G ∈ treeClass ↔ G.graph.IsTree ∧ G.IsLocallyFinite := Iff.rfl

/-- `treeClass` is isomorphism-closed. -/
theorem isIsoClosed_treeClass : IsIsoClosed treeClass := fun _ H ⟨hT, hlf⟩ ⟨e⟩ ↦
  ⟨⟨H.connected, hT.isAcyclic.comap e.symm.toHom e.symm.injective⟩, e.isLocallyFinite_iff.mp hlf⟩

private def liftWalkClosedBall {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s),
      (G.induce s).Walk ⟨a, hp a (Walk.start_mem_support p)⟩ ⟨b, hp b (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    .cons (induce_adj.mpr hadj) (liftWalkClosedBall q fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))
private lemma liftWalkClosedBall_map {V : Type*} {G : SimpleGraph V} {s : Set V} {a b : V}
    (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s) :
    (liftWalkClosedBall p hp).map (Embedding.induce (G := G) s).toHom = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [liftWalkClosedBall, Walk.map_cons, ih]; rfl
private lemma edist_le_length_support {V : Type*} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hx : x ∈ p.support) : G.edist a x ≤ p.length := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; simp [hx]
  | @cons a c b hadj q ih =>
    rcases List.mem_cons.mp hx with rfl | hxq
    · simp
    · calc G.edist a x ≤ G.edist a c + G.edist c x := G.edist_triangle
        _ ≤ 1 + q.length := add_le_add (edist_eq_one_iff_adj.mpr hadj).le (ih hxq)
        _ = (Walk.cons hadj q).length := by
          rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

/-- `treeClass` is ball-closed. -/
theorem isClosedBallClass_treeClass : IsClosedBallClass treeClass := by
  refine ⟨fun _ h ↦ h.2, fun G hlf hnot ↦ ?_⟩
  have hnotAcyc : ¬ G.graph.IsAcyclic := fun hAcyc ↦ hnot ⟨⟨G.connected, hAcyc⟩, hlf⟩
  rw [IsAcyclic] at hnotAcyc; push Not at hnotAcyc; obtain ⟨v, c, hc⟩ := hnotAcyc
  refine ⟨v, c.length, fun ⟨H, ⟨hHT, _⟩, w, ⟨e⟩⟩ ↦ ?_⟩
  have hsupp : ∀ x ∈ c.support, x ∈ G.graph.closedBallSet v c.length :=
    fun x hx ↦ edist_le_length_support c hx
  have hcBall : (liftWalkClosedBall c hsupp).IsCycle := by
    rw [← liftWalkClosedBall_map c hsupp] at hc; exact Walk.IsCycle.of_map hc
  exact ((hHT.isAcyclic.comap (Embedding.induce (G := H.graph) _).toHom Subtype.val_injective).comap
    e.toIso.toHom e.toIso.injective) (liftWalkClosedBall c hsupp) hcBall

private def branchVerts : List ℕ → Set (List ℕ)
  | [] => {[]}
  | n :: xs => branchVerts xs ∪ {w | ∃ k ≤ n, w = k :: xs}
private lemma nil_mem_branchVerts : ∀ xs : List ℕ, [] ∈ branchVerts xs
  | [] => Set.mem_singleton [] | _ :: xs => Or.inl (nil_mem_branchVerts xs)
private lemma self_mem_branchVerts : ∀ xs : List ℕ, xs ∈ branchVerts xs
  | [] => Set.mem_singleton [] | n :: _ => Or.inr ⟨n, le_rfl, rfl⟩
private lemma length_le_of_mem_branchVerts :
    ∀ {xs w : List ℕ}, w ∈ branchVerts xs → w.length ≤ xs.length
  | [], _, hw => by simp [branchVerts] at hw; simp [hw]
  | _ :: _, _, Or.inl hw => (length_le_of_mem_branchVerts hw).trans (Nat.le_succ _)
  | _ :: _, _, Or.inr ⟨_, _, rfl⟩ => le_rfl
private lemma tail_mem_branchVerts :
    ∀ {xs w : List ℕ}, w ∈ branchVerts xs → w.tail ∈ branchVerts xs
  | [], _, hw => by simp [branchVerts] at hw; simp [hw, branchVerts]
  | _ :: _, _, Or.inl hw => Or.inl (tail_mem_branchVerts hw)
  | _ :: xs, _, Or.inr ⟨_, _, rfl⟩ => Or.inl (self_mem_branchVerts xs)
private lemma branchVerts_finite : ∀ xs : List ℕ, (branchVerts xs).Finite
  | [] => Set.finite_singleton []
  | n :: xs => (branchVerts_finite xs).union <|
      ((Set.finite_Iic n).image (fun k : ℕ ↦ k :: xs)).subset fun _ ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩
private lemma branchVerts_ncard_cons (n : ℕ) (xs : List ℕ) :
    (branchVerts (n :: xs)).ncard = (branchVerts xs).ncard + (n + 1) := by
  let L : Set (List ℕ) := {w | ∃ k ≤ n, w = k :: xs}
  have hLeq : L = (fun k : ℕ ↦ k :: xs) '' Set.Iic n := by ext w; simp [L, eq_comm]
  have hLfin : L.Finite := hLeq ▸ (Set.finite_Iic n).image _
  have hdisj : Disjoint (branchVerts xs) L := Set.disjoint_left.mpr fun w hw ⟨k, _, hwk⟩ ↦ by
    have := length_le_of_mem_branchVerts hw; rw [hwk, List.length_cons] at this; omega
  rw [branchVerts, Set.ncard_union_eq hdisj (branchVerts_finite xs) hLfin, hLeq,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
    show (Set.Iic n : Set ℕ) = ↑(Finset.range (n + 1)) by ext k; simp,
    Set.ncard_coe_finset, Finset.card_range]
private abbrev branchGraph (xs : List ℕ) : SimpleGraph (branchVerts xs) :=
  infRegTree.induce (branchVerts xs)
private def branchWalkToNil (xs : List ℕ) :
    ∀ (w : List ℕ) (hw : w ∈ branchVerts xs),
      (branchGraph xs).Walk ⟨w, hw⟩ ⟨[], nil_mem_branchVerts xs⟩
  | [], _ => Walk.nil
  | a :: t, hw =>
    Walk.cons (induce_adj.mpr (Or.inl ⟨a, rfl⟩)) (branchWalkToNil xs t (tail_mem_branchVerts hw))
private lemma branchWalkToNil_length (xs : List ℕ) :
    ∀ (w : List ℕ) (hw : w ∈ branchVerts xs), (branchWalkToNil xs w hw).length = w.length
  | [], _ => rfl
  | _ :: t, hw => congrArg Nat.succ (branchWalkToNil_length xs t (tail_mem_branchVerts hw))
private lemma infRegTree_length_le_walk_length {a b : List ℕ} (p : infRegTree.Walk a b) :
    b.length ≤ a.length + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    rw [Walk.length_cons]; rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ih ⊢ <;> omega
private lemma branchGraph_edist_nil (xs : List ℕ) (w : branchVerts xs) :
    (branchGraph xs).edist ⟨[], nil_mem_branchVerts xs⟩ w = w.1.length := by
  have hle : (branchGraph xs).edist ⟨[], nil_mem_branchVerts xs⟩ w ≤ w.1.length := by
    have h := (branchWalkToNil xs w.1 w.2).reverse.edist_le
    rwa [Walk.length_reverse, branchWalkToNil_length] at h
  refine le_antisymm hle ?_
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  have hlen := infRegTree_length_le_walk_length
    (p.map (Embedding.induce (G := infRegTree) (branchVerts xs)).toHom)
  simp only [Walk.length_map] at hlen; rw [← hp]; exact Nat.cast_le.mpr (by simpa using hlen)
private lemma branchGraph_isTree (xs : List ℕ) : (branchGraph xs).IsTree :=
  ⟨{ preconnected := fun a b ↦
       (branchWalkToNil xs a.1 a.2).reachable.trans (branchWalkToNil xs b.1 b.2).reachable.symm
     nonempty := ⟨⟨[], nil_mem_branchVerts xs⟩⟩ },
   infRegTree_isTree.isAcyclic.comap
     (Embedding.induce (G := infRegTree) (branchVerts xs)).toHom Subtype.val_injective⟩
private noncomputable def branchRootedGraph (xs : List ℕ) : RootedCountableGraph :=
  have _ : Countable (branchVerts xs) := (branchVerts_finite xs).countable.to_subtype
  RootedCountableGraph.ofCountable (branchGraph xs) (branchGraph_isTree xs).connected
    ⟨[], nil_mem_branchVerts xs⟩
private noncomputable def branchIso (xs : List ℕ) :
    PointedIso (branchGraph xs) ⟨[], nil_mem_branchVerts xs⟩
      (branchRootedGraph xs).graph (branchRootedGraph xs).root :=
  have _ : Countable (branchVerts xs) := (branchVerts_finite xs).countable.to_subtype
  RootedCountableGraph.ofCountablePointedIso (branchGraph xs) (branchGraph_isTree xs).connected
    ⟨[], nil_mem_branchVerts xs⟩
private lemma branchRootedGraph_mem_treeClass (xs : List ℕ) :
    (branchRootedGraph xs).toCountableGraph ∈ treeClass := by
  have _ : Finite (branchVerts xs) := (branchVerts_finite xs).to_subtype
  let e := branchIso xs
  exact ⟨⟨(branchRootedGraph xs).connected,
      (branchGraph_isTree xs).isAcyclic.comap e.symm.toIso.toHom e.symm.toIso.injective⟩,
    e.toIso.isLocallyFinite_iff.mp (IsLocallyFinite.of_finite _)⟩
private lemma branchRootedGraph_ballClass_eq {xs ys : List ℕ} {r : ℕ}
    (hsub : branchVerts ys ⊆ branchVerts xs)
    (hmem : ∀ u : branchVerts xs,
      u ∈ (branchGraph xs).closedBallSet ⟨[], nil_mem_branchVerts xs⟩ r ↔ u.1 ∈ branchVerts ys) :
    (RootedCountableClass.mk (branchRootedGraph xs)).ballClass r =
      RootedCountableClass.mk (branchRootedGraph ys) := by
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
  let hballIso : PointedIso
      ((branchGraph xs).closedBallGraph ⟨[], nil_mem_branchVerts xs⟩ r)
      ((branchGraph xs).closedBallRoot ⟨[], nil_mem_branchVerts xs⟩ r)
      (branchGraph ys) ⟨[], nil_mem_branchVerts ys⟩ :=
    ⟨{ toEquiv := ⟨fun u ↦ ⟨u.1.1, (hmem u.1).mp u.2⟩,
         fun u ↦ ⟨⟨u.1, hsub u.2⟩, (hmem ⟨u.1, hsub u.2⟩).mpr u.2⟩,
         fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
       map_rel_iff' := fun {_ _} ↦ Iff.rfl }, Subtype.ext rfl⟩
  exact ⟨((branchRootedGraph xs).closedBallPointedIso r).trans
    (((branchIso xs).symm.restrictClosedBall r).trans (hballIso.trans (branchIso ys)))⟩
private lemma branchRootedGraph_ballClass_self (xs : List ℕ) :
    (RootedCountableClass.mk (branchRootedGraph xs)).ballClass xs.length =
      RootedCountableClass.mk (branchRootedGraph xs) :=
  branchRootedGraph_ballClass_eq Set.Subset.rfl fun u ↦ by
    rw [mem_closedBallSet, branchGraph_edist_nil, Nat.cast_le]
    exact ⟨fun _ ↦ u.2, fun _ ↦ length_le_of_mem_branchVerts u.2⟩
private lemma branchRootedGraph_ballClass_cons (n : ℕ) (xs : List ℕ) :
    (RootedCountableClass.mk (branchRootedGraph (n :: xs))).ballClass xs.length =
      RootedCountableClass.mk (branchRootedGraph xs) :=
  branchRootedGraph_ballClass_eq (fun _ ↦ Or.inl) fun u ↦ by
    rw [mem_closedBallSet, branchGraph_edist_nil, Nat.cast_le]
    refine ⟨fun hlen ↦ ?_, fun hu ↦ length_le_of_mem_branchVerts hu⟩
    rcases u.2 with hu | ⟨_, _, hwk⟩
    · exact hu
    · rw [hwk, List.length_cons] at hlen; omega
private lemma branchRootedGraph_injective :
    Function.Injective (fun xs : List ℕ ↦
      (RootedCountableClass.mk (branchRootedGraph xs), xs.length)) := by
  suffices h : ∀ (L : ℕ) (xs ys : List ℕ), xs.length = L → ys.length = L →
      RootedCountableClass.mk (branchRootedGraph xs) =
        RootedCountableClass.mk (branchRootedGraph ys) → xs = ys from
    fun xs ys heq ↦ h xs.length xs ys rfl (congrArg Prod.snd heq).symm (congrArg Prod.fst heq)
  intro L; induction L with
  | zero => intro xs ys hx hy _; rw [List.length_eq_zero_iff.mp hx, List.length_eq_zero_iff.mp hy]
  | succ L ih =>
    intro xs ys hx hy hmk
    rcases xs with _ | ⟨n₁, t₁⟩; · simp at hx
    rcases ys with _ | ⟨n₂, t₂⟩; · simp at hy
    have ht₁ : t₁.length = L := by simpa using hx
    have ht₂ : t₂.length = L := by simpa using hy
    have ht : t₁ = t₂ := ih t₁ t₂ ht₁ ht₂ (by
      rw [← branchRootedGraph_ballClass_cons n₁ t₁, ← branchRootedGraph_ballClass_cons n₂ t₂,
        ht₁.trans ht₂.symm, hmk])
    subst ht; obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp hmk
    have _ : Finite (branchVerts (n₁ :: t₁)) := (branchVerts_finite _).to_subtype
    have _ : Finite (branchVerts (n₂ :: t₁)) := (branchVerts_finite _).to_subtype
    have hcard : (branchVerts (n₁ :: t₁)).ncard = (branchVerts (n₂ :: t₁)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr
        ((branchIso (n₁ :: t₁)).trans (e.trans (branchIso (n₂ :: t₁)).symm)).toIso.toEquiv
    rw [branchVerts_ncard_cons, branchVerts_ncard_cons] at hcard
    exact congrArg (· :: t₁) (by omega)

/-- The ball tree of `treeClass` contains a copy (hence a subdivision) of $T_\infty$. -/
theorem hasSubdivInfRegTree_ballTree_treeClass :
    HasSubdivInfRegTree (ballTree (toRootedClass treeClass)) := by
  let f : List ℕ → ballTreeVerts (toRootedClass treeClass) := fun xs ↦
    ⟨(RootedCountableClass.mk (branchRootedGraph xs), xs.length),
      ⟨RootedCountableClass.mk (branchRootedGraph xs),
        mk_mem_toRootedClass_of_mem (branchRootedGraph_mem_treeClass xs) _,
        branchRootedGraph_ballClass_self xs⟩⟩
  refine Copy.isTopologicalMinor ⟨⟨f, ?_⟩, fun xs ys h ↦
    branchRootedGraph_injective (congrArg Subtype.val h)⟩
  rintro xs ys (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact ballTree_adj.mpr (Or.inr ⟨rfl, branchRootedGraph_ballClass_cons n ys⟩)
  · exact ballTree_adj.mpr (Or.inl ⟨rfl, branchRootedGraph_ballClass_cons n xs⟩)

/-- No connected locally finite graph contains the class of all connected locally finite trees. -/
theorem not_exists_locallyFinite_contains_treeClass :
    ¬ ∃ (V : Type) (H : SimpleGraph V),
      H.Connected ∧ H.IsLocallyFinite ∧ ContainsClass H treeClass :=
  ((exists_locallyFinite_containsClass_of_isClosedBallClass_tfae
    isClosedBallClass_treeClass).out 1 3).not.mpr
    (not_not.mpr hasSubdivInfRegTree_ballTree_treeClass)

/-- No connected locally finite graph contains $\mathcal{G}_\infty$ (de Bruijn's theorem). -/
theorem not_exists_locallyFinite_contains_locallyFiniteClass :
    ¬ ∃ (V : Type) (H : SimpleGraph V),
      H.Connected ∧ H.IsLocallyFinite ∧ ContainsClass H locallyFiniteClass :=
  fun ⟨V, H, hconn, hlf, hcont⟩ ↦
    not_exists_locallyFinite_contains_treeClass
      ⟨V, H, hconn, hlf, hcont.mono (fun _ h ↦ (mem_treeClass_iff.mp h).2)⟩

/-- De Bruijn's theorem: $\mathcal{G}_\infty$ contains no universal element. -/
theorem not_exists_isUniversalFor_locallyFiniteClass :
    ¬ ∃ H : CountableGraph, IsUniversalFor H locallyFiniteClass :=
  fun ⟨H, hHlf, hcont⟩ ↦
    not_exists_locallyFinite_contains_locallyFiniteClass
      ⟨H.verts, H.graph, H.connected, hHlf, hcont⟩

/-- There is no connected locally finite graph containing the class of all locally finite,
connected, topologically planar graphs. -/
theorem not_exists_locallyFinite_contains_planarLocallyFiniteClass :
    ¬ ∃ (V : Type) (H : SimpleGraph V),
      H.Connected ∧ H.IsLocallyFinite ∧ ContainsClass H planarLocallyFiniteClass :=
  fun ⟨V, H, hconn, hlf, hcont⟩ ↦
    not_exists_locallyFinite_contains_treeClass
      ⟨V, H, hconn, hlf, hcont.mono fun _ h ↦
        ⟨(mem_treeClass_iff.mp h).2, (mem_treeClass_iff.mp h).1.isTopologicallyPlanar
          (mem_treeClass_iff.mp h).2⟩⟩

end NonUniversality

end Papers.arxiv_2205_12824
