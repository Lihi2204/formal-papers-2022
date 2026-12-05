module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.Independence

/-!
# Edge Swaps and Cross-Cut Generating Edges (Lemma 4.12)

Single-edge swaps `swapEdge` on simple graphs, conic-decomposition preservation under reciprocal
edge swaps, generating-edge crossing results (`exists_crossing_of_not_mem_span`), rigidity-span
escapes for cyclic induced subgraphs of $H$, and Lemma 4.12 (`exists_swap_isMinimallyRigidGraph`)
of Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks Infinitesimal Rigidity*
(`arXiv:2207.03310v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».swapEdge`: single-edge swap
  $(G \setminus \{e_{\mathrm{out}}\}) \cup \{e_{\mathrm{in}}\}$ on simple undirected graphs.
* `Papers.«arxiv-2207.03310».isConicDecomposition_swapEdge`: simultaneous reciprocal swaps between
  $G$ and $H$ preserve `IsConicDecomposition C G H`.
* `Papers.«arxiv-2207.03310».exists_swap_isMinimallyRigidGraph`: Lemma 4.12.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - Lemma 4.12 (`\label{lem: Existence swap}`, L692–696 & L744–782):
    `exists_swap_isMinimallyRigidGraph`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2207_03310

section SwapAndSpanHelpers

private lemma isIndependentIn_ofUnion_mono {V : Type*} [Fintype V] {G' G H' H : SimpleGraph V}
    {d : ℕ} (hG : G' ≤ G) (hH : H' ≤ H)
    (h₂ : (ConicGraph.ofUnion G H).IsIndependentIn d) :
    (ConicGraph.ofUnion G' H').IsIndependentIn d := by
  classical
  rw [ConicGraph.isIndependentIn_def] at h₂ ⊢
  intro Γ₁ p hloop₁ hconic₁ hp
  let C₁ := ConicGraph.ofUnion G' H'
  let C₂ := ConicGraph.ofUnion G H
  have hle_double : C₁.doubleGraph ≤ C₂.doubleGraph := by
    simp only [C₁, C₂, ConicGraph.ofUnion_doubleGraph]
    exact inf_le_inf hG hH
  have hle_sup : C₁.simpleGraph ⊔ C₁.doubleGraph ≤ C₂.simpleGraph ⊔ C₂.doubleGraph := by
    intro u w huw
    simp only [C₁, C₂, ConicGraph.ofUnion_simpleGraph, ConicGraph.ofUnion_doubleGraph,
      SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.inf_adj] at huw ⊢
    by_cases hg : G.Adj u w <;> by_cases hh : H.Adj u w
    · exact .inr ⟨hg, hh⟩
    · exact .inl (.inl ⟨hg, hh⟩)
    · exact .inl (.inr ⟨hh, hg⟩)
    · exact huw.elim (fun h ↦ h.elim (fun ha ↦ (hg (hG ha.1)).elim)
        (fun hb ↦ (hh (hH hb.1)).elim)) fun ⟨ha, _⟩ ↦ (hg (hG ha)).elim
  let Γ₂ : Digraph V :=
    ⟨fun u w ↦ Γ₁.Adj u w ∨ C₂.doubleGraph.Adj u w ∨
      (C₂.simpleGraph.Adj u w ∧ ¬ C₁.simpleGraph.Adj u w ∧ ¬ C₁.doubleGraph.Adj u w ∧
        WellOrderingRel u w)⟩
  have hΓ₁_le : Γ₁ ≤ Γ₂ := fun _ _ h ↦ .inl h
  have hloop₂ : Γ₂.IsLoopless := by
    intro v hv
    rcases hv with h1 | h2 | ⟨h3, _⟩
    · exact hloop₁ v h1
    · exact C₂.doubleGraph.loopless.irrefl v h2
    · exact C₂.simpleGraph.loopless.irrefl v h3
  have hdisj₂ : ∀ u w : V, ¬ (C₂.simpleGraph.Adj u w ∧ C₂.doubleGraph.Adj u w) :=
    fun u w ⟨hs, hd⟩ ↦ SimpleGraph.disjoint_left.mp C₂.disjoint u w hs hd
  have hincl₁ : ∀ u w : V, (C₁.simpleGraph.Adj u w ∨ C₁.doubleGraph.Adj u w) ↔
      Γ₁.Adj u w ∨ Γ₁.Adj w u := by
    intro u w
    have hsup := toConicGraph_sup_eq_inclusive Γ₁
    rw [hconic₁] at hsup
    have hadj := congrFun (congrFun (congrArg SimpleGraph.Adj hsup) u) w
    simp only [SimpleGraph.sup_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    rw [hadj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim hloop₁.ne_of_adj fun h' ↦ (hloop₁.ne_of_adj h').symm, h⟩⟩
  have hdouble₁ : ∀ u w : V, C₁.doubleGraph.Adj u w ↔ Γ₁.Adj u w ∧ Γ₁.Adj w u := by
    intro u w
    have hs := toConicGraph_doubleGraph Γ₁
    rw [hconic₁] at hs
    have hadj := congrFun (congrFun (congrArg SimpleGraph.Adj hs) u) w
    simp only [Digraph.toSimpleGraphStrict] at hadj
    rw [hadj]
    exact ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨hloop₁.ne_of_adj h1, h1, h2⟩⟩
  have hstrict₂ : Γ₂.toSimpleGraphStrict = C₂.doubleGraph := by
    ext u w
    simp only [Digraph.toSimpleGraphStrict, Γ₂]
    refine ⟨fun ⟨hne, h12, h21⟩ ↦ ?_, fun hd ↦ ⟨hd.ne, .inr (.inl hd), .inr (.inl hd.symm)⟩⟩
    rcases h12 with g12 | d12 | ⟨s12, ncs12, ncd12, w12⟩
    · rcases h21 with g21 | d21 | ⟨_, ncs21, ncd21, _⟩
      · exact hle_double ((hdouble₁ u w).mpr ⟨g12, g21⟩)
      · exact d21.symm
      · exfalso
        have hor : C₁.simpleGraph.Adj w u ∨ C₁.doubleGraph.Adj w u :=
          (hincl₁ w u).mpr (.inr g12)
        exact hor.elim ncs21 ncd21
    · exact d12
    · rcases h21 with g21 | d21 | ⟨_, _, _, w21⟩
      · exfalso
        have hor : C₁.simpleGraph.Adj u w ∨ C₁.doubleGraph.Adj u w :=
          (hincl₁ u w).mpr (.inr g21)
        exact hor.elim ncs12 ncd12
      · exact d21.symm
      · exact (asymm w12 w21).elim
  have hincl₂ : Γ₂.toSimpleGraphInclusive = C₂.simpleGraph ⊔ C₂.doubleGraph := by
    ext u w
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.sup_adj, Γ₂]
    refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hor ↦ ?_⟩
    · rcases hor with (g12 | d12 | ⟨s12, _⟩) | (g21 | d21 | ⟨s21, _⟩)
      · exact hle_sup ((hincl₁ u w).mpr (.inl g12))
      · exact .inr d12
      · exact .inl s12
      · exact hle_sup ((hincl₁ u w).mpr (.inr g21))
      · exact .inr d21.symm
      · exact .inl s21.symm
    · rcases hor with hs | hd
      · refine ⟨hs.ne, ?_⟩
        by_cases hc : C₁.simpleGraph.Adj u w ∨ C₁.doubleGraph.Adj u w
        · rcases (hincl₁ u w).mp hc with g12 | g21
          · exact .inl (.inl g12)
          · exact .inr (.inl g21)
        · push Not at hc
          rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
          · exact .inl (.inr (.inr ⟨hs, hc.1, hc.2, hlt⟩))
          · exact (hs.ne rfl).elim
          · exact .inr (.inr (.inr ⟨hs.symm, fun h ↦ hc.1 h.symm, fun h ↦ hc.2 h.symm, hgt⟩))
      · exact ⟨hd.ne, .inl (.inr (.inl hd))⟩
  have hconic₂ : toConicGraph Γ₂ = C₂ := by
    ext u w
    · simp only [toConicGraph_simpleGraph, hstrict₂, hincl₂, SimpleGraph.sdiff_adj,
        SimpleGraph.sup_adj]
      exact ⟨fun ⟨hor, hnd⟩ ↦ hor.resolve_right hnd,
        fun hs ↦ ⟨.inl hs, fun hd ↦ hdisj₂ u w ⟨hs, hd⟩⟩⟩
    · simp [hstrict₂]
  have hli₂ := h₂ Γ₂ p hloop₂ hconic₂ hp
  let emb : {e : V × V // Γ₁.Adj e.1 e.2} → {e : V × V // Γ₂.Adj e.1 e.2} :=
    fun e ↦ ⟨e.1, hΓ₁_le e.2⟩
  have hemb_inj : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun a : {e : V × V // Γ₂.Adj e.1 e.2} ↦ a.1) h)
  have hrow_eq : (conicRigidityMatrix Γ₁ p).row = (conicRigidityMatrix Γ₂ p).row ∘ emb := by
    ext e (zi | z)
    · simp only [Matrix.row_apply, Function.comp_apply, conicRigidityMatrix_apply_inl,
        conicEuclideanBlock_apply]; rfl
    · simp only [Matrix.row_apply, Function.comp_apply, conicRigidityMatrix_apply_inr,
        conicBiasBlock_apply]; rfl
  rw [hrow_eq]
  exact hli₂.comp emb hemb_inj

/-- Single-edge swap $(G \setminus \{e_{\mathrm{out}}\}) \cup \{e_{\mathrm{in}}\}$ on simple
undirected graphs, given `¬ eIn.IsDiag`. -/
def swapEdge {V : Type*} (G : SimpleGraph V) (eOut eIn : Sym2 V) (he : ¬ eIn.IsDiag) :
    SimpleGraph V where
  Adj u w := (G.Adj u w ∧ s(u, w) ≠ eOut) ∨ s(u, w) = eIn
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨ha, hne⟩ ↦ .inl ⟨ha.symm, by rwa [Sym2.eq_swap]⟩)
    (fun heq ↦ .inr (Sym2.eq_swap.trans heq))⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨ha, _⟩ ↦ G.loopless.irrefl x ha)
    (fun heq ↦ he (heq ▸ Sym2.diag_isDiag x))⟩

/-- Definitional equation for `swapEdge` adjacency. -/
@[simp]
theorem swapEdge_adj {V : Type*} (G : SimpleGraph V) (eOut eIn : Sym2 V) (he : ¬ eIn.IsDiag)
    (u w : V) :
    (swapEdge G eOut eIn he).Adj u w ↔ (G.Adj u w ∧ s(u, w) ≠ eOut) ∨ s(u, w) = eIn := by rfl

/-- Edge set of `swapEdge G eOut eIn he` as `insert eIn (G.edgeSet \ {eOut})`. -/
theorem swapEdge_edgeSet {V : Type*} (G : SimpleGraph V) {eOut eIn : Sym2 V} (he : ¬ eIn.IsDiag) :
    (swapEdge G eOut eIn he).edgeSet = insert eIn (G.edgeSet \ {eOut}) := by
  ext e
  induction e using Sym2.inductionOn with | _ u w =>
  simp only [SimpleGraph.mem_edgeSet, swapEdge_adj, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  tauto

/-- A single-edge swap removes `eOut ∈ G` and inserts `eIn ∉ G`, preserving edge cardinality. -/
theorem natCard_edgeSet_swapEdge {V : Type*} [Finite V] (G : SimpleGraph V) {eOut eIn : Sym2 V}
    (he : ¬ eIn.IsDiag) (heOut : eOut ∈ G.edgeSet) (heIn : eIn ∉ G.edgeSet) :
    Nat.card (swapEdge G eOut eIn he).edgeSet = Nat.card G.edgeSet := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : DecidableRel (swapEdge G eOut eIn he).Adj := Classical.decRel _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeSet]
  have hfin : (swapEdge G eOut eIn he).edgeFinset = insert eIn (G.edgeFinset.erase eOut) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase,
      swapEdge_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  have heIn_not : eIn ∉ G.edgeFinset.erase eOut := by
    rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
    exact fun h ↦ heIn h.2
  rw [hfin, Finset.card_insert_of_notMem heIn_not,
    Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr heOut)]

/-- Simultaneously swapping an edge `s(w, z) ∈ G \ H` into `H` and an edge `s(u, v) ∈ H \ G` into
`G` preserves `IsConicDecomposition C G H`. -/
theorem isConicDecomposition_swapEdge {V : Type*} {C : ConicGraph V} {G H : SimpleGraph V}
    (hdec : IsConicDecomposition C G H) {u v w z : V} (huv_H : H.Adj u v) (huv_nG : ¬ G.Adj u v)
    (hwz_G : G.Adj w z) (hwz_nH : ¬ H.Adj w z) :
    IsConicDecomposition C
      (swapEdge G s(w, z) s(u, v) (mt Sym2.mk_isDiag_iff.mp huv_H.ne))
      (swapEdge H s(u, v) s(w, z) (mt Sym2.mk_isDiag_iff.mp hwz_G.ne)) := by
  rw [isConicDecomposition_iff] at hdec ⊢
  rw [← hdec]
  have he_ne : s(w, z) ≠ s(u, v) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv_nG hwz_G
    · exact huv_nG hwz_G.symm
  have hxG_of : ∀ x y : V, s(x, y) = s(w, z) → G.Adj x y ∧ ¬ H.Adj x y := by
    intro x y he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hwz_G, hwz_nH⟩
    · exact ⟨hwz_G.symm, fun h ↦ hwz_nH h.symm⟩
  have hxH_of : ∀ x y : V, s(x, y) = s(u, v) → H.Adj x y ∧ ¬ G.Adj x y := by
    intro x y he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huv_H, huv_nG⟩
    · exact ⟨huv_H.symm, fun h ↦ huv_nG h.symm⟩
  ext x y
  · simp only [ConicGraph.ofUnion_simpleGraph, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
      swapEdge_adj]
    by_cases h1 : s(x, y) = s(w, z) <;> by_cases h2 : s(x, y) = s(u, v)
    · exact (he_ne (h1.symm.trans h2)).elim
    · have ⟨hGxy, hHxy⟩ := hxG_of x y h1
      simp only [h1, hGxy, hHxy]
      tauto
    · have ⟨hHxy, hGxy⟩ := hxH_of x y h2
      simp only [h2, hGxy, hHxy]
      tauto
    · simp only [h1, h2]
      tauto
  · simp only [ConicGraph.ofUnion_doubleGraph, SimpleGraph.inf_adj, swapEdge_adj]
    by_cases h1 : s(x, y) = s(w, z) <;> by_cases h2 : s(x, y) = s(u, v)
    · exact (he_ne (h1.symm.trans h2)).elim
    · have ⟨hGxy, hHxy⟩ := hxG_of x y h1
      simp only [h1, hGxy, hHxy]
      tauto
    · have ⟨hHxy, hGxy⟩ := hxH_of x y h2
      simp only [h2, hGxy, hHxy]
      tauto
    · simp only [h1, h2]
      tauto

/-- For a rigid graph $G$ in $\mathbb{R}^d$ and any generic configuration $x$, every complete-graph
edge row `undirectedRigidityRow x s(u, w)` lies in the span of the edge rows of $G$. -/
lemma undirectedRigidityRow_mem_span_of_isRigidGraph {V : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} (hrig : G.IsRigidGraph d) {x : V → EuclideanSpace ℝ (Fin d)}
    (hx : EuclideanGeometry.IsGenericConfig x) {u w : V} (hne : u ≠ w) :
    EuclideanGeometry.undirectedRigidityRow x s(u, w) ∈
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x '' G.edgeSet) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S_G := Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x '' G.edgeSet)
  let S_top := Submodule.span ℝ
    (EuclideanGeometry.undirectedRigidityRow x '' (⊤ : SimpleGraph V).edgeSet)
  have hle : S_G ≤ S_top := Submodule.span_mono (Set.image_mono (SimpleGraph.edgeSet_mono le_top))
  have _ : Module.Finite ℝ S_top :=
    FiniteDimensional.span_of_finite ℝ ((Set.toFinite (⊤ : SimpleGraph V).edgeSet).image _)
  have heq : S_G = S_top := by
    by_cases hV : d ≤ Fintype.card V
    · refine Submodule.eq_of_le_of_finrank_le hle ?_
      have hG_rk : Module.finrank ℝ S_G = G.rigidityRank d := by
        rw [SimpleGraph.rigidityRank_def, G.rigidityMatroid_eq_vectorMatroid hx,
          Matroid.vectorMatroid_rank_eq_finrank]
      have htop_rk : Module.finrank ℝ S_top = (⊤ : SimpleGraph V).rigidityRank d := by
        rw [SimpleGraph.rigidityRank_def,
          (⊤ : SimpleGraph V).rigidityMatroid_eq_vectorMatroid hx,
          Matroid.vectorMatroid_rank_eq_finrank]
      rw [hG_rk, htop_rk]
      have h1 := (SimpleGraph.isRigidGraph_iff_rigidityRank hV).mp hrig
      have h2 := (⊤ : SimpleGraph V).rigidityRank_add_choose_le_of_le hV
      omega
    · have htop : G = ⊤ := (SimpleGraph.isRigidGraph_iff_eq_top_of_card_le (by omega)).mp hrig
      subst htop; rfl
  change EuclideanGeometry.undirectedRigidityRow x s(u, w) ∈ S_G
  rw [heq]
  exact Submodule.subset_span ⟨s(u, w), (⊤ : SimpleGraph V).mem_edgeSet.mpr hne, rfl⟩

/-- If an edge row `s(u, v)` with endpoints in $U$ is not in the span of the edge rows of
`G.induce U`, then its unique expansion on a minimally rigid graph $G$ has a non-zero coefficient
on an edge crossing `∂U` ($w \in U$, $z \notin U$), and `¬ G.Adj u v`. -/
lemma exists_crossing_of_not_mem_span {V : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsMinimallyRigidGraph d)
    {x : V → EuclideanSpace ℝ (Fin d)} (hx : EuclideanGeometry.IsGenericConfig x) (U : Finset V)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (hnot : EuclideanGeometry.undirectedRigidityRow x s(u, v) ∉
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
        {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U})) :
    ∃ (w z : V) (hwz : G.Adj w z) (c : G.edgeSet → ℝ),
      w ∈ U ∧ z ∉ U ∧ ¬ G.Adj u v ∧
        EuclideanGeometry.undirectedRigidityRow x s(u, v) =
          ∑ e : G.edgeSet, c e • EuclideanGeometry.undirectedRigidityRow x e.1 ∧
        c ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩ ≠ 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hnG : ¬ G.Adj u v := fun huv ↦
    hnot (Submodule.subset_span ⟨s(u, v), ⟨G.mem_edgeSet.mpr huv, fun y hy ↦ by
      rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption⟩, rfl⟩)
  have hmem := undirectedRigidityRow_mem_span_of_isRigidGraph hG.isRigidGraph hx hne
  have hG_ind : G.IsRigidityIndep d := by
    by_cases hV : d ≤ Fintype.card V
    · exact (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep hV).mp hG |>.2
    · have htop : G = ⊤ :=
        (SimpleGraph.isRigidGraph_iff_eq_top_of_card_le (by omega)).mp hG.isRigidGraph
      exact htop ▸ (⊤ : SimpleGraph V).isRigidityIndep_of_card_le (by omega)
  have hli_set : LinearIndepOn ℝ (EuclideanGeometry.undirectedRigidityRow x) G.edgeSet :=
    ((G.rigidityMatroid_indep_iff_of_isGenericConfig hx).mp hG_ind).2
  have hli : LinearIndependent ℝ fun e : G.edgeSet ↦
      EuclideanGeometry.undirectedRigidityRow x e.1 := hli_set
  have hspan_eq :
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x '' G.edgeSet) =
        Submodule.span ℝ (Set.range fun e : G.edgeSet ↦
          EuclideanGeometry.undirectedRigidityRow x e.1) := by
    congr 1; ext y; simp
  rw [hspan_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨φ, hφ⟩ := hmem
  let c : G.edgeSet → ℝ := fun e ↦ φ e
  have hsum : EuclideanGeometry.undirectedRigidityRow x s(u, v) =
      ∑ e : G.edgeSet, c e • EuclideanGeometry.undirectedRigidityRow x e.1 := by
    rw [← hφ, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hex_cross : ∃ (e : G.edgeSet), c e ≠ 0 ∧ ∃ w z : V, e.1 = s(w, z) ∧ w ∈ U ∧ z ∉ U := by
    by_contra hno
    have hno' : ∀ e : G.edgeSet, c e ≠ 0 →
        (∀ y ∈ e.1, y ∈ U) ∨ (∀ y ∈ e.1, y ∉ U) := by
      intro e hce
      by_cases h1 : ∀ y ∈ e.1, y ∈ U
      · exact .inl h1
      · refine .inr fun y hy hyU ↦ ?_
        push Not at h1
        obtain ⟨z, hz, hzU⟩ := h1
        have hne_yz : y ≠ z := fun heq ↦ hzU (heq ▸ hyU)
        obtain ⟨e₀, he₀⟩ := e
        induction e₀ using Sym2.inductionOn with | _ a b =>
        have heq : s(a, b) = s(y, z) := by
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact (hne_yz rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hne_yz rfl).elim
        exact hno ⟨⟨s(a, b), he₀⟩, hce, y, z, heq, hyU, hzU⟩
    have hkill : ∀ g : V → EuclideanSpace ℝ (Fin d),
        (∑ e : G.edgeSet, if ¬ ∀ y ∈ e.1, y ∈ U then
          c e • EuclideanGeometry.undirectedRigidityRow x e.1 else 0) g = 0 := by
      intro g
      let g_out : V → EuclideanSpace ℝ (Fin d) := fun y ↦ if y ∈ U then 0 else g y
      have hval := congrArg (fun f : (V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ ↦ f g_out) hsum
      have hrhs : EuclideanGeometry.undirectedRigidityRow x s(u, v) g_out = 0 := by
        rw [EuclideanGeometry.undirectedRigidityRow_mk]
        simp [g_out, hu, hv]
      rw [hrhs] at hval
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hval ⊢
      rw [hval]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hc0 : c e = 0
      · split_ifs <;> simp [hc0]
      · rcases hno' e hc0 with hin | hout
        · have hne_not : ¬ (¬ ∀ y ∈ e.1, y ∈ U) := not_not.mpr hin
          rw [ite_eq_right hne_not, LinearMap.zero_apply]
          obtain ⟨e₀, _⟩ := e
          induction e₀ using Sym2.inductionOn with | _ a b =>
          rw [EuclideanGeometry.undirectedRigidityRow_mk]
          simp [g_out, hin a (by simp), hin b (by simp)]
        · have hnot_in : ¬ ∀ y ∈ e.1, y ∈ U := by
            intro hin
            obtain ⟨e₀, _⟩ := e
            induction e₀ using Sym2.inductionOn with | _ a b =>
            exact hout a (by simp) (hin a (by simp))
          rw [ite_eq_left hnot_in, LinearMap.smul_apply, smul_eq_mul]
          obtain ⟨e₀, _⟩ := e
          induction e₀ using Sym2.inductionOn with | _ a b =>
          rw [EuclideanGeometry.undirectedRigidityRow_mk,
            EuclideanGeometry.undirectedRigidityRow_mk]
          simp [g_out, hout a (by simp), hout b (by simp)]
    have hsum_zero : (∑ e : G.edgeSet, if ¬ ∀ y ∈ e.1, y ∈ U then
        c e • EuclideanGeometry.undirectedRigidityRow x e.1 else 0) = 0 :=
      LinearMap.ext hkill
    have hcoef_zero : ∀ e : G.edgeSet, (if ¬ ∀ y ∈ e.1, y ∈ U then c e else 0) = 0 := by
      have hrew : (∑ e : G.edgeSet, if ¬ ∀ y ∈ e.1, y ∈ U then
          c e • EuclideanGeometry.undirectedRigidityRow x e.1 else 0) =
          ∑ e : G.edgeSet, (if ¬ ∀ y ∈ e.1, y ∈ U then c e else 0) •
            EuclideanGeometry.undirectedRigidityRow x e.1 :=
        Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      rw [hrew] at hsum_zero
      exact Fintype.linearIndependent_iff.mp hli _ hsum_zero
    apply hnot
    rw [hsum]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    by_cases hin : ∀ y ∈ e.1, y ∈ U
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.1, ⟨e.2, hin⟩, rfl⟩)
    · have hc0 := hcoef_zero e
      rw [ite_eq_left hin] at hc0
      simp [hc0]
  obtain ⟨e, hce, w, z, heq, hw, hz⟩ := hex_cross
  have hwz : G.Adj w z := G.mem_edgeSet.mp (heq ▸ e.2)
  have he_eq : e = ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩ := Subtype.ext heq
  exact ⟨w, z, hwz, c, hw, hz, hnG, hsum, he_eq ▸ hce⟩

/-- Replacing an edge `eOut` having non-zero coordinate in the expansion of `eIn` preserves
`IsMinimallyRigidGraph`. -/
lemma isMinimallyRigidGraph_swapEdge {V : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsMinimallyRigidGraph d)
    {x : V → EuclideanSpace ℝ (Fin d)} (hx : EuclideanGeometry.IsGenericConfig x)
    {eOut eIn : Sym2 V} (heOut : eOut ∈ G.edgeSet) (heIn : eIn ∉ G.edgeSet) (hdiag : ¬ eIn.IsDiag)
    {c : G.edgeSet → ℝ}
    (hsum : EuclideanGeometry.undirectedRigidityRow x eIn =
      ∑ e : G.edgeSet, c e • EuclideanGeometry.undirectedRigidityRow x e.1)
    (hc_ne : c ⟨eOut, heOut⟩ ≠ 0) :
    (swapEdge G eOut eIn hdiag).IsMinimallyRigidGraph d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hG_ind : G.IsRigidityIndep d := by
    by_cases hV : d ≤ Fintype.card V
    · exact (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep hV).mp hG |>.2
    · exact (SimpleGraph.isRigidGraph_iff_eq_top_of_card_le (by omega)).mp hG.isRigidGraph ▸
        (⊤ : SimpleGraph V).isRigidityIndep_of_card_le (by omega)
  have hli_G : LinearIndepOn ℝ (EuclideanGeometry.undirectedRigidityRow x) G.edgeSet :=
    ((G.rigidityMatroid_indep_iff_of_isGenericConfig hx).mp hG_ind).2
  have hsub_ind :
      LinearIndepOn ℝ (EuclideanGeometry.undirectedRigidityRow x) (G.edgeSet \ {eOut}) :=
    hli_G.mono Set.sdiff_subset
  have hnot_mem : EuclideanGeometry.undirectedRigidityRow x eIn ∉
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x '' (G.edgeSet \ {eOut})) := by
    intro hmem
    have hspan_eq :
        Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x '' (G.edgeSet \ {eOut})) =
          Submodule.span ℝ (Set.range fun e : {e : G.edgeSet // e.1 ≠ eOut} ↦
            EuclideanGeometry.undirectedRigidityRow x e.1.1) := by
      congr 1
      ext y
      constructor
      · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
        exact ⟨⟨⟨a, ha⟩, hne⟩, rfl⟩
      · rintro ⟨⟨⟨a, ha⟩, hne⟩, rfl⟩
        exact ⟨a, ⟨ha, hne⟩, rfl⟩
    rw [hspan_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨φ, hφ⟩ := hmem
    let c' : G.edgeSet → ℝ := fun e ↦ if h : e.1 ≠ eOut then φ ⟨e, h⟩ else 0
    have hsum' : EuclideanGeometry.undirectedRigidityRow x eIn =
        ∑ e : G.edgeSet, c' e • EuclideanGeometry.undirectedRigidityRow x e.1 := by
      rw [← hφ, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hbij : ∑ i : {e : G.edgeSet // e.1 ≠ eOut},
            φ i • EuclideanGeometry.undirectedRigidityRow x i.1.1 =
          ∑ e ∈ Finset.univ.filter fun e : G.edgeSet ↦ e.1 ≠ eOut,
            c' e • EuclideanGeometry.undirectedRigidityRow x e.1 :=
        Finset.sum_bij (fun i _ ↦ i.1)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ by simp [c', i.2])
      rw [hbij]
      have hss := Finset.sum_subset (f := fun e : G.edgeSet ↦
          c' e • EuclideanGeometry.undirectedRigidityRow x e.1)
        (Finset.filter_subset (fun e : G.edgeSet ↦ e.1 ≠ eOut) Finset.univ) fun e _ hnot ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        have hc0 : c' e = 0 := dite_eq_right (not_not.mpr hnot)
        simp [hc0]
      exact hss
    have hdiff :
        ∑ e : G.edgeSet, (c e - c' e) • EuclideanGeometry.undirectedRigidityRow x e.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hsum, ← hsum', sub_self]
    have heq_c := Fintype.linearIndependent_iff.mp (hli_G : LinearIndependent ℝ _) _ hdiff
      ⟨eOut, heOut⟩
    have hc'0 : c' ⟨eOut, heOut⟩ = 0 := dite_eq_right (not_not.mpr rfl)
    exact hc_ne (sub_eq_zero.mp heq_c |>.trans hc'0)
  have heIn_diff : eIn ∉ G.edgeSet \ {eOut} := fun h ↦ heIn h.1
  have hli_swap : LinearIndepOn ℝ (EuclideanGeometry.undirectedRigidityRow x)
      (swapEdge G eOut eIn hdiag).edgeSet := by
    rw [swapEdge_edgeSet]
    exact (linearIndepOn_insert heIn_diff).mpr ⟨hsub_ind, hnot_mem⟩
  have hswap_ind : (swapEdge G eOut eIn hdiag).IsRigidityIndep d := by
    rw [SimpleGraph.isRigidityIndep_def,
      (swapEdge G eOut eIn hdiag).rigidityMatroid_indep_iff_of_isGenericConfig hx]
    exact ⟨Set.Subset.rfl, hli_swap⟩
  have hcard_eq : Nat.card (swapEdge G eOut eIn hdiag).edgeSet =
      euclideanMaxRank (Fintype.card V) d := by
    rw [natCard_edgeSet_swapEdge G hdiag heOut heIn]
    exact (isMinimallyRigidGraph_iff_isRigidityIndep_and_card_edgeSet G d).mp hG |>.2
  exact (isMinimallyRigidGraph_iff_isRigidityIndep_and_card_edgeSet
    (swapEdge G eOut eIn hdiag) d).mpr ⟨hswap_ind, hcard_eq⟩

private def biasDiffVec {V : Type*} [DecidableEq V] (u w : V) : V → ℝ :=
  fun z ↦ (if z = w then 1 else 0) - (if z = u then 1 else 0)

private lemma biasDiffVec_self {V : Type*} [DecidableEq V] (u : V) :
    biasDiffVec u u = 0 := by
  ext z; simp [biasDiffVec]

private lemma biasDiffVec_add {V : Type*} [DecidableEq V] (u v w : V) :
    biasDiffVec u v + biasDiffVec v w = biasDiffVec u w := by
  ext z; simp only [Pi.add_apply, biasDiffVec]; ring

private lemma biasDiffVec_neg {V : Type*} [DecidableEq V] (u w : V) :
    -biasDiffVec u w = biasDiffVec w u := by
  ext z; simp only [Pi.neg_apply, biasDiffVec]; ring

/-- If $G \cup H$ is independent in $\mathbb{R}^d$, $x$ is generic, and $H|_U$ is connected and
contains a cycle, then at least one edge of $H|_U$ has rigidity row outside
$\mathrm{span}(\{\text{row}(e) \mid e \in G|_U\})$. -/
lemma exists_not_mem_span_of_connected_not_acyclic {V : Type*} [Fintype V] {d : ℕ}
    {G H : SimpleGraph V} (hC : (ConicGraph.ofUnion G H).IsIndependentIn d)
    {x : V → EuclideanSpace ℝ (Fin d)} (hx : EuclideanGeometry.IsGenericConfig x)
    (U : Finset V) (hconn : (H.induce (U : Set V)).Connected)
    (hnacyc : ¬ (H.induce (U : Set V)).IsAcyclic) :
    ∃ u v : V, u ∈ U ∧ v ∈ U ∧ H.Adj u v ∧
      EuclideanGeometry.undirectedRigidityRow x s(u, v) ∉
        Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
          {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U}) := by
  classical
  let HU := H.induce (U : Set V)
  obtain ⟨T_U, hT_le, hT_tree⟩ := hconn.exists_isTree_le
  have hT_ne : T_U ≠ HU := fun heq ↦
    hnacyc (by change HU.IsAcyclic; rw [← heq]; exact hT_tree.isAcyclic)
  have hex_extra : ∃ u₀ v₀ : U, HU.Adj u₀ v₀ ∧ ¬ T_U.Adj u₀ v₀ := by
    by_contra hno; push Not at hno
    apply hT_ne; ext a b
    exact ⟨fun h ↦ @hT_le a b h, fun h ↦ hno a b h⟩
  obtain ⟨u₀, v₀, huv₀, hnT₀⟩ := hex_extra
  have hu₀_ne : u₀.1 ≠ v₀.1 := fun heq ↦ huv₀.ne (Subtype.ext heq)
  let G_U : SimpleGraph V :=
    { Adj := fun u w ↦ G.Adj u w ∧ u ∈ U ∧ w ∈ U
      symm := ⟨fun _ _ ⟨h, hu, hw⟩ ↦ ⟨h.symm, hw, hu⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ ↦ G.loopless.irrefl x h⟩ }
  let H_extra : SimpleGraph V :=
    { Adj := fun u w ↦ ∃ (hu : u ∈ U) (hw : w ∈ U),
        T_U.Adj ⟨u, hu⟩ ⟨w, hw⟩ ∨ s(u, w) = s(u₀.1, v₀.1)
      symm := ⟨fun _ _ ⟨hu, hw, hor⟩ ↦ ⟨hw, hu, hor.elim (fun h ↦ .inl h.symm)
        (fun h ↦ .inr (Sym2.eq_swap.trans h))⟩⟩
      loopless := ⟨fun x ⟨hx, _, hor⟩ ↦ hor.elim (T_U.loopless.irrefl ⟨x, hx⟩)
        (fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hu₀_ne (h1.symm.trans h2)
          · exact hu₀_ne (h2.symm.trans h1))⟩ }
  have hG_U_le : G_U ≤ G := fun _ _ h ↦ h.1
  have hH_ex_le : H_extra ≤ H := by
    rintro u w ⟨hu, hw, hT | heq⟩
    · exact @hT_le ⟨u, hu⟩ ⟨w, hw⟩ hT
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv₀
      · exact huv₀.symm
  have hC_sub_ind : (ConicGraph.ofUnion G_U H_extra).IsIndependentIn d :=
    isIndependentIn_ofUnion_mono hG_U_le hH_ex_le hC
  let DG : Digraph V := ⟨fun u w ↦ G_U.Adj u w ∧ WellOrderingRel u w⟩
  let DH : Digraph V := ⟨fun u w ↦ H_extra.Adj u w ∧ WellOrderingRel w u⟩
  let Γ : Digraph V := DG ⊔ DH
  have hDG_loop : DG.IsLoopless := fun u ⟨h, _⟩ ↦ G_U.loopless.irrefl u h
  have hDH_loop : DH.IsLoopless := fun u ⟨h, _⟩ ↦ H_extra.loopless.irrefl u h
  have hΓ_loop : Γ.IsLoopless := fun u h ↦ h.elim (hDG_loop u) (hDH_loop u)
  have hconic : toConicGraph Γ = ConicGraph.ofUnion G_U H_extra := by
    have hstrict : Γ.toSimpleGraphStrict = G_U ⊓ H_extra := by
      ext u w
      simp only [Digraph.toSimpleGraphStrict, Γ, DG, DH, Digraph.sup_adj, SimpleGraph.inf_adj]
      refine ⟨fun ⟨_, h12, h21⟩ ↦ ?_, fun ⟨hg, hh⟩ ↦ ?_⟩
      · rcases h12 with ⟨hg1, o1⟩ | ⟨hh1, o1⟩
        · rcases h21 with ⟨hg2, o2⟩ | ⟨hh2, o2⟩
          · exact (asymm o1 o2).elim
          · exact ⟨hg1, hh2.symm⟩
        · rcases h21 with ⟨hg2, o2⟩ | ⟨hh2, o2⟩
          · exact ⟨hg2.symm, hh1⟩
          · exact (asymm o1 o2).elim
      · rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
        · exact ⟨hg.ne, .inl ⟨hg, hlt⟩, .inr ⟨hh.symm, hlt⟩⟩
        · exact (hg.ne rfl).elim
        · exact ⟨hg.ne, .inr ⟨hh, hgt⟩, .inl ⟨hg.symm, hgt⟩⟩
    have hincl : Γ.toSimpleGraphInclusive = G_U ⊔ H_extra := by
      ext u w
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.sup_adj,
        Γ, DG, DH, Digraph.sup_adj]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hor ↦ ?_⟩
      · rcases hor with (⟨hg, _⟩ | ⟨hh, _⟩) | (⟨hg, _⟩ | ⟨hh, _⟩)
        · exact .inl hg
        · exact .inr hh
        · exact .inl hg.symm
        · exact .inr hh.symm
      · refine ⟨hor.elim SimpleGraph.Adj.ne SimpleGraph.Adj.ne, ?_⟩
        rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
        · rcases hor with hg | hh
          · exact .inl (.inl ⟨hg, hlt⟩)
          · exact .inr (.inr ⟨hh.symm, hlt⟩)
        · exact ((hor.elim SimpleGraph.Adj.ne SimpleGraph.Adj.ne) rfl).elim
        · rcases hor with hg | hh
          · exact .inr (.inl ⟨hg.symm, hgt⟩)
          · exact .inl (.inr ⟨hh, hgt⟩)
    ext u w
    · simp only [toConicGraph_simpleGraph, hstrict, hincl, SimpleGraph.sdiff_adj,
        SimpleGraph.sup_adj, ConicGraph.ofUnion_simpleGraph]
      exact ⟨fun ⟨hor, hnand⟩ ↦ hor.elim (fun hg ↦ .inl ⟨hg, fun hh ↦ hnand ⟨hg, hh⟩⟩)
          (fun hh ↦ .inr ⟨hh, fun hg ↦ hnand ⟨hg, hh⟩⟩),
        fun hor ↦ hor.elim (fun ⟨hg, hnh⟩ ↦ ⟨.inl hg, fun ⟨_, hh⟩ ↦ hnh hh⟩)
          (fun ⟨hh, hng⟩ ↦ ⟨.inr hh, fun ⟨hg, _⟩ ↦ hng hg⟩)⟩
    · simp only [toConicGraph_doubleGraph, hstrict, ConicGraph.ofUnion_doubleGraph]
  let p : V → EuclideanSpace ℝ (Fin d) × ℝ := fun v ↦ (x v, 0)
  have hp : IsGenericConicConfig p :=
    isGenericConicConfig_iff.mpr (by convert hx; ext v i; simp [spatialPos_apply, p])
  have hli_Γ := (ConicGraph.isIndependentIn_def _ d).mp hC_sub_ind Γ p hΓ_loop hconic hp
  by_contra hall
  push Not at hall
  let _ : DecidableRel G_U.Adj := Classical.decRel _
  let _ : DecidableRel H_extra.Adj := Classical.decRel _
  let _ : DecidableRel T_U.Adj := Classical.decRel _
  let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
  let _ : Fintype G_U.edgeSet := Subtype.fintype _
  let _ : Fintype H_extra.edgeSet := Subtype.fintype _
  let _ : Fintype T_U.edgeSet := Subtype.fintype _
  let coordMap : ((V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) →ₗ[ℝ] (V × Fin d → ℝ) :=
    { toFun := fun f zi ↦ f (Pi.single zi.1 (EuclideanSpace.single zi.2 (1 : ℝ)))
      map_add' := fun f₁ f₂ ↦ by ext zi; simp
      map_smul' := fun r f ↦ by ext zi; simp }
  have hcoord_row : ∀ u w : V,
      coordMap (EuclideanGeometry.undirectedRigidityRow x s(u, w)) =
        fun zi ↦ (if zi.1 = u then x u zi.2 - x w zi.2 else 0) +
          (if zi.1 = w then x w zi.2 - x u zi.2 else 0) := by
    intro u w
    ext ⟨y, k⟩
    simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanGeometry.undirectedRigidityRow_mk, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.sub_apply]
    have hvec : ∀ (a : V) (j : Fin d),
        ((Pi.single y (EuclideanSpace.single k (1 : ℝ)) :
          V → EuclideanSpace ℝ (Fin d)) a).ofLp j =
          if a = y then if j = k then 1 else 0 else 0 := by
      intro a j
      by_cases ha : a = y
      · subst ha; rw [Pi.single_eq_same, ite_eq_left rfl, PiLp.single_apply]
      · rw [Pi.single_eq_of_ne ha, ite_eq_right ha]; rfl
    rw [Finset.sum_eq_single k]
    · simp only [hvec, ↓reduceIte]
      by_cases hyu : y = u <;> by_cases hyw : y = w
      · subst hyu; rw [← hyw]; simp
      · subst hyu; simp [hyw, Ne.symm hyw]
      · subst hyw; simp [hyu, Ne.symm hyu]
      · simp [ite_eq_right hyu, ite_eq_right hyw, ite_eq_right (Ne.symm hyu),
          ite_eq_right (Ne.symm hyw)]
    · intro j _ hj
      simp [hvec, ite_eq_right hj]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  let W_E : Submodule ℝ (V × Fin d → ℝ) :=
    Submodule.span ℝ (Set.range fun e : G_U.edgeSet ↦
      coordMap (EuclideanGeometry.undirectedRigidityRow x e.1))
  let T_dir := {e : U × U // T_U.Adj e.1 e.2 ∧ WellOrderingRel e.1.1 e.2.1}
  let _ : Fintype T_dir := Subtype.fintype _
  let W_B : Submodule ℝ (V → ℝ) :=
    Submodule.span ℝ (Set.range fun e : T_dir ↦ biasDiffVec e.1.1.1 e.1.2.1)
  have hmem_E : ∀ u w : V, u ∈ U → w ∈ U → H.Adj u w →
      coordMap (EuclideanGeometry.undirectedRigidityRow x s(u, w)) ∈ W_E := by
    intro u w hu hw hadj
    have hsp := hall u w hu hw hadj
    have hsub : Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
        {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U}) ≤ Submodule.comap coordMap W_E := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, ⟨heG, heU⟩, rfl⟩
      have heGU : e ∈ G_U.edgeSet := by
        induction e using Sym2.inductionOn with | _ a b =>
        exact G_U.mem_edgeSet.mpr ⟨G.mem_edgeSet.mp heG, heU a (by simp), heU b (by simp)⟩
      exact Submodule.subset_span ⟨⟨e, heGU⟩, rfl⟩
    exact hsub hsp
  have hmem_B_pair : ∀ a b : U, biasDiffVec a.1 b.1 ∈ W_B := by
    intro a b
    obtain ⟨walk⟩ := hT_tree.connected a b
    induction walk with
    | nil => rw [biasDiffVec_self]; exact Submodule.zero_mem _
    | @cons p q r hpq _ ih =>
      rw [← biasDiffVec_add p.1 q.1 r.1]
      refine Submodule.add_mem _ ?_ ih
      rcases trichotomous_of WellOrderingRel p.1 q.1 with hlt | heq | hgt
      · exact Submodule.subset_span ⟨⟨(p, q), hpq, hlt⟩, rfl⟩
      · exact (hpq.ne (Subtype.ext heq)).elim
      · rw [← biasDiffVec_neg q.1 p.1]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(q, p), hpq.symm, hgt⟩, rfl⟩)
  let splitEquiv : ((V × Fin d) ⊕ V → ℝ) ≃ₗ[ℝ] ((V × Fin d → ℝ) × (V → ℝ)) :=
    { toFun := fun f ↦ (fun zi ↦ f (.inl zi), fun z ↦ f (.inr z))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p x ↦ Sum.elim p.1 p.2 x
      left_inv := fun f ↦ by ext (zi | z) <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  have hmem_prod : ∀ a : {e : V × V // Γ.Adj e.1 e.2},
      splitEquiv ((conicRigidityMatrix Γ p).row a) ∈ W_E.prod W_B := by
    intro ⟨⟨u, w⟩, hadj⟩
    have hE : (splitEquiv ((conicRigidityMatrix Γ p).row ⟨(u, w), hadj⟩)).1 ∈ W_E := by
      have heq_row : (splitEquiv ((conicRigidityMatrix Γ p).row ⟨(u, w), hadj⟩)).1 =
          coordMap (EuclideanGeometry.undirectedRigidityRow x s(u, w)) := by
        rw [hcoord_row]
        ext zi
        change (conicRigidityMatrix Γ p).row ⟨(u, w), hadj⟩ (.inl zi) = _
        rw [Matrix.row_apply, conicRigidityMatrix_apply_inl, conicEuclideanBlock_apply]
      rw [heq_row]
      rcases hadj with ⟨hg, _⟩ | ⟨hh, _⟩
      · exact Submodule.subset_span ⟨⟨s(u, w), G_U.mem_edgeSet.mpr hg⟩, rfl⟩
      · rcases hh with ⟨hu, hw, hT | heq⟩
        · exact hmem_E u w hu hw (@hT_le ⟨u, hu⟩ ⟨w, hw⟩ hT)
        · have hadj_H : H.Adj u w := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv₀
            · exact huv₀.symm
          exact hmem_E u w hu hw hadj_H
    have hB : (splitEquiv ((conicRigidityMatrix Γ p).row ⟨(u, w), hadj⟩)).2 ∈ W_B := by
      have heq_row : (splitEquiv ((conicRigidityMatrix Γ p).row ⟨(u, w), hadj⟩)).2 =
          ‖x u - x w‖ • biasDiffVec u w := by
        ext z
        change (conicRigidityMatrix Γ p).row ⟨(u, w), hadj⟩ (.inr z) = _
        rw [Matrix.row_apply, conicRigidityMatrix_apply_inr, conicBiasBlock_apply]
        rfl
      rw [heq_row]
      refine Submodule.smul_mem _ _ ?_
      rcases hadj with ⟨⟨_, hu, hw⟩, _⟩ | ⟨⟨hu, hw, _⟩, _⟩
      · exact hmem_B_pair ⟨u, hu⟩ ⟨w, hw⟩
      · exact hmem_B_pair ⟨u, hu⟩ ⟨w, hw⟩
    exact Submodule.mem_prod.mpr ⟨hE, hB⟩
  have hli_sub : LinearIndependent ℝ fun a : {e : V × V // Γ.Adj e.1 e.2} ↦
      (⟨splitEquiv ((conicRigidityMatrix Γ p).row a), hmem_prod a⟩ : ↥(W_E.prod W_B)) :=
    ((hli_Γ.map' splitEquiv.toLinearMap splitEquiv.ker).of_comp (W_E.prod W_B).subtype)
  have hcard_le_finrank : Fintype.card {e : V × V // Γ.Adj e.1 e.2} ≤
      Module.finrank ℝ ↥(W_E.prod W_B) := hli_sub.fintype_card_le_finrank
  let prodEquiv : ↥(W_E.prod W_B) ≃ₗ[ℝ] (↥W_E × ↥W_B) :=
    { toFun := fun v ↦ (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ ⟨(v.1.1, v.2.1), ⟨v.1.2, v.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfinrank_prod : Module.finrank ℝ ↥(W_E.prod W_B) =
      Module.finrank ℝ W_E + Module.finrank ℝ W_B := by
    rw [prodEquiv.finrank_eq, Module.finrank_prod]
  have hfinrank_E : Module.finrank ℝ W_E ≤ Fintype.card G_U.edgeSet := by
    change Set.finrank ℝ (Set.range fun e : G_U.edgeSet ↦
      coordMap (EuclideanGeometry.undirectedRigidityRow x e.1)) ≤ Fintype.card G_U.edgeSet
    exact finrank_range_le_card _
  have hfinrank_B : Module.finrank ℝ W_B ≤ Fintype.card T_dir := by
    change Set.finrank ℝ (Set.range fun e : T_dir ↦ biasDiffVec e.1.1.1 e.1.2.1) ≤
      Fintype.card T_dir
    exact finrank_range_le_card _
  have hT_dir_le : Fintype.card T_dir ≤ Fintype.card T_U.edgeSet := by
    refine Fintype.card_le_of_injective
      (fun e : T_dir ↦ ⟨s(e.1.1, e.1.2), T_U.mem_edgeSet.mpr e.2.1⟩) ?_
    rintro ⟨⟨a₁, b₁⟩, ha₁, ho₁⟩ ⟨⟨a₂, b₂⟩, ha₂, ho₂⟩ heq
    have hsym := Subtype.mk.inj heq
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (asymm ho₁ ho₂).elim
  have hmap_inj : ∀ e₁ e₂ : Sym2 U, Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ →
      e₁ = e₂ := by
    intro e₁ e₂ h
    induction e₁ using Sym2.inductionOn with | _ a₁ b₁ =>
    induction e₂ using Sym2.inductionOn with | _ a₂ b₂ =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext h1, Subtype.ext h2]
    · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
  have hH_ge : Fintype.card T_U.edgeSet + 1 ≤ Fintype.card H_extra.edgeSet := by
    let toH : Option T_U.edgeSet → H_extra.edgeSet
      | none => ⟨s(u₀.1, v₀.1), H_extra.mem_edgeSet.mpr ⟨u₀.2, v₀.2, .inr rfl⟩⟩
      | some e =>
        ⟨Sym2.map Subtype.val e.1, by
          obtain ⟨e₀, he₀⟩ := e
          induction e₀ using Sym2.inductionOn with | _ a b =>
          exact H_extra.mem_edgeSet.mpr ⟨a.2, b.2, .inl (T_U.mem_edgeSet.mp he₀)⟩⟩
    have hinj : Function.Injective toH := by
      intro x₁ x₂ heq
      rcases x₁ with _ | e₁ <;> rcases x₂ with _ | e₂
      · rfl
      · exfalso
        have hval := congrArg (fun a : H_extra.edgeSet ↦ a.1) heq
        change Sym2.map Subtype.val s(u₀, v₀) = Sym2.map Subtype.val e₂.1 at hval
        exact hnT₀ (T_U.mem_edgeSet.mp ((hmap_inj _ _ hval) ▸ e₂.2))
      · exfalso
        have hval := congrArg (fun a : H_extra.edgeSet ↦ a.1) heq
        change Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val s(u₀, v₀) at hval
        exact hnT₀ (T_U.mem_edgeSet.mp ((hmap_inj _ _ hval).symm ▸ e₁.2))
      · have hval := congrArg (fun a : H_extra.edgeSet ↦ a.1) heq
        change Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val e₂.1 at hval
        exact congrArg some (Subtype.ext (hmap_inj _ _ hval))
    simpa [Fintype.card_option] using Fintype.card_le_of_injective toH hinj
  have hdec : IsConicDecomposition (toConicGraph Γ) G_U H_extra :=
    isConicDecomposition_iff.mpr hconic.symm
  have hcard_Γ : Fintype.card {e : V × V // Γ.Adj e.1 e.2} =
      Fintype.card G_U.edgeSet + Fintype.card H_extra.edgeSet := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_arcs_eq_edgeCount_toConicGraph hΓ_loop, hdec.edgeCount_eq]
  omega

end SwapAndSpanHelpers

section Lemma412

/-- Lemma 4.12 (`\label{lem: Existence swap}`, `article.tex` L692–696 & L744–782): if $G$ and
$G \cup H$ are both minimally rigid in $\mathbb{R}^d$ and the restriction $H|_U$ to $U \subseteq V$
is connected and contains a cycle, then there exist $uv \in E_H$ with $u, v \in U$ (and
$uv \notin E_G$) and $wz \in E_G$ with $w \in U$, $z \notin U$ such that replacing $wz$ by $uv$ in
$G$ yields a minimally rigid graph in $\mathbb{R}^d$. -/
theorem exists_swap_isMinimallyRigidGraph {V : Type*} [Fintype V] {d : ℕ}
    {G H : SimpleGraph V} (hG : G.IsMinimallyRigidGraph d)
    (hC : (ConicGraph.ofUnion G H).IsMinimallyRigidIn d)
    (U : Finset V) (hconn : (H.induce (U : Set V)).Connected)
    (hnacyc : ¬ (H.induce (U : Set V)).IsAcyclic) :
    ∃ (u v w z : V) (hdiag : ¬ s(u, v).IsDiag),
      u ∈ U ∧ v ∈ U ∧ w ∈ U ∧ z ∉ U ∧
      H.Adj u v ∧ G.Adj w z ∧ ¬ G.Adj u v ∧
      (swapEdge G s(w, z) s(u, v) hdiag).IsMinimallyRigidGraph d := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : Fintype G.edgeSet := Subtype.fintype _
  obtain ⟨x, hx⟩ := EuclideanGeometry.exists_isGenericConfig V d
  obtain ⟨u, v, hu, hv, hadjH, hnot⟩ :=
    exists_not_mem_span_of_connected_not_acyclic (ConicGraph.isMinimallyRigidIn_iff.mp hC).1 hx U
      hconn hnacyc
  obtain ⟨w, z, hwz, c, hw, hz, hnG, hsum, hc_ne⟩ :=
    exists_crossing_of_not_mem_span hG hx U hu hv hadjH.ne hnot
  have hdiag : ¬ s(u, v).IsDiag := mt Sym2.mk_isDiag_iff.mp hadjH.ne
  refine ⟨u, v, w, z, hdiag, hu, hv, hw, hz, hadjH, hwz, hnG, ?_⟩
  exact isMinimallyRigidGraph_swapEdge hG hx (G.mem_edgeSet.mpr hwz)
    (by simpa using hnG) hdiag hsum hc_ne

end Lemma412

end Papers.arxiv_2207_03310
