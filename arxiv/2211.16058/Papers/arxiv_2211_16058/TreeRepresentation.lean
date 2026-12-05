module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16058.GraphLimit

/-!
# Finite-Tree Measurability, Tree Representation, and Null Preservation

Measurability of the finite-tree vertex sets `A'` and `B'` (`mesAtag`), measurable mass-transfer
tree representation bounds (`TreeRep_ennreal`, `TreeRep`), and null preservation under component
reachability (`Jnull`) for Etkind & Lev, *Functions tiling simultaneously with two arithmetic
progressions*, Section 7 (Subsections 7.7–7.8).

## Main declarations

- Finite-tree vertex sets & measurability: `finiteTreeVertsLeft`, `finiteTreeVertsRight`,
  `totalJumpLeft_subset_finiteTreeVertsLeft`, `totalJumpRight_subset_finiteTreeVertsRight`,
  `mem_finiteTreeVertsLeft_iff_exists_mem_totalJumpSet`,
  `mem_finiteTreeVertsRight_iff_exists_mem_totalJumpSet`, `mesAtag`.
- Component vertex counts & mass-transfer tree representation: `compLeftCount`,
  `compRightCount`, `compLeftCount_add_compRightCount_eq`, `compCount_doubleCount`,
  `le_compCount_of_mem_totalJumpSet`, `massPair`, `massPair_measurable`, `massPair_lintegral_eq`,
  `massPair_eq_zero_of_notMem_finiteTreeVerts`, `massPair_comp_invariant`,
  `massPair_at_mem_totalJumpSet`, `lintegral_massPair_liminf_le`, `TreeRep_ennreal`, `TreeRep`.
- Null preservation: `Jnull`, `volume_finiteTreeVertsLeft_eq_iff_right`.

## Source correspondence

- : `finiteTreeVertsLeft`, `finiteTreeVertsRight`, `mesAtag`
- : `compLeftCount`, `compRightCount`, `TreeRep_ennreal`, `TreeRep`
- : `Jnull`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2211_16058

section TreeRepresentation

private lemma circle_subset_ne_top {γ : ℝ} [Fact (0 < γ)] (S : Set (AddCircle γ)) :
    volume S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((measure_mono (Set.subset_univ S)).trans_eq (AddCircle.measure_univ γ))

/-- The subset `A' ⊆ inducedLeftVerts α Ω` of active left vertices whose connected component in
`inducedGraph α β Ω` is a finite tree. -/
def finiteTreeVertsLeft (α β : ℝ) (Ω : Set ℝ) : Set (AddCircle α) :=
  {a ∈ inducedLeftVerts α Ω |
    ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp.Finite ∧
    ((inducedGraph α β Ω).connectedComponentMk (.inl a)).toSimpleGraph.IsTree}

theorem finiteTreeVertsLeft_def (α β : ℝ) (Ω : Set ℝ) :
    finiteTreeVertsLeft α β Ω =
      {a ∈ inducedLeftVerts α Ω |
        ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp.Finite ∧
        ((inducedGraph α β Ω).connectedComponentMk (.inl a)).toSimpleGraph.IsTree} := rfl

@[simp, grind =]
theorem mem_finiteTreeVertsLeft_iff {α β : ℝ} {Ω : Set ℝ} {a : AddCircle α} :
    a ∈ finiteTreeVertsLeft α β Ω ↔
      a ∈ inducedLeftVerts α Ω ∧
        ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp.Finite ∧
        ((inducedGraph α β Ω).connectedComponentMk (.inl a)).toSimpleGraph.IsTree := Iff.rfl

theorem finiteTreeVertsLeft_subset (α β : ℝ) (Ω : Set ℝ) :
    finiteTreeVertsLeft α β Ω ⊆ inducedLeftVerts α Ω := fun _ ha ↦ ha.1

/-- The subset `B' ⊆ inducedRightVerts β Ω` of active right vertices whose connected component in
`inducedGraph α β Ω` is a finite tree. -/
def finiteTreeVertsRight (α β : ℝ) (Ω : Set ℝ) : Set (AddCircle β) :=
  {b ∈ inducedRightVerts β Ω |
    ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp.Finite ∧
    ((inducedGraph α β Ω).connectedComponentMk (.inr b)).toSimpleGraph.IsTree}

theorem finiteTreeVertsRight_def (α β : ℝ) (Ω : Set ℝ) :
    finiteTreeVertsRight α β Ω =
      {b ∈ inducedRightVerts β Ω |
        ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp.Finite ∧
        ((inducedGraph α β Ω).connectedComponentMk (.inr b)).toSimpleGraph.IsTree} := rfl

@[simp, grind =]
theorem mem_finiteTreeVertsRight_iff {α β : ℝ} {Ω : Set ℝ} {b : AddCircle β} :
    b ∈ finiteTreeVertsRight α β Ω ↔
      b ∈ inducedRightVerts β Ω ∧
        ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp.Finite ∧
        ((inducedGraph α β Ω).connectedComponentMk (.inr b)).toSimpleGraph.IsTree := Iff.rfl

theorem finiteTreeVertsRight_subset (α β : ℝ) (Ω : Set ℝ) :
    finiteTreeVertsRight α β Ω ⊆ inducedRightVerts β Ω := fun _ hb ↦ hb.1

theorem totalJumpLeft_subset_finiteTreeVertsLeft {α β : ℝ} (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) :
    totalJumpLeft α β Ω ⊆ finiteTreeVertsLeft α β Ω := fun a ha ↦
  let hv := (JRep hirr hfin).2 (.inl a) (totalJumpSet_eq_union α β Ω ▸ Or.inl ⟨a, ha, rfl⟩)
  ⟨totalJumpLeft_subset α β Ω ha, hv.1, hv.2⟩

theorem totalJumpRight_subset_finiteTreeVertsRight {α β : ℝ} (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) :
    totalJumpRight α β Ω ⊆ finiteTreeVertsRight α β Ω := fun b hb ↦
  let hv := (JRep hirr hfin).2 (.inr b) (totalJumpSet_eq_union α β Ω ▸ Or.inr ⟨b, hb, rfl⟩)
  ⟨totalJumpRight_subset α β Ω hb, hv.1, hv.2⟩

private lemma finiteTree_vert_iff_totalJump {α β : ℝ} (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) {u : AddCircle α ⊕ AddCircle β}
    (hu : u ∈ activeVerts α β Ω) :
    (((inducedGraph α β Ω).connectedComponentMk u).supp.Finite ∧
      ((inducedGraph α β Ω).connectedComponentMk u).toSimpleGraph.IsTree) ↔
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk u).supp, v ∈ totalJumpSet α β Ω := by
  refine ⟨fun ⟨hc_fin, hc_tree⟩ ↦ ?_, fun ⟨v, hv_supp, hv_tot⟩ ↦ ?_⟩
  · obtain ⟨⟨v, ⟨hv_supp, hv_tot⟩, _⟩, -⟩ := (JRep hirr hfin).1 _ hc_fin hc_tree
      ⟨u, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, by rwa [← activeVerts_def]⟩
    exact ⟨v, hv_supp, hv_tot⟩
  · have hft := (JRep hirr hfin).2 v hv_tot
    rwa [(SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv_supp] at hft

theorem mem_finiteTreeVertsLeft_iff_exists_mem_totalJumpSet {α β : ℝ} (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) {a : AddCircle α} :
    a ∈ finiteTreeVertsLeft α β Ω ↔
      a ∈ inducedLeftVerts α Ω ∧
        ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp,
          v ∈ totalJumpSet α β Ω :=
  ⟨fun h ↦ ⟨h.1, (finiteTree_vert_iff_totalJump hirr hfin
      (mem_activeVerts_inl_iff.mpr h.1)).mp h.2⟩,
    fun h ↦ ⟨h.1, (finiteTree_vert_iff_totalJump hirr hfin
      (mem_activeVerts_inl_iff.mpr h.1)).mpr h.2⟩⟩

theorem mem_finiteTreeVertsRight_iff_exists_mem_totalJumpSet {α β : ℝ}
    (hirr : Irrational (α / β)) {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) {b : AddCircle β} :
    b ∈ finiteTreeVertsRight α β Ω ↔
      b ∈ inducedRightVerts β Ω ∧
        ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp,
          v ∈ totalJumpSet α β Ω :=
  ⟨fun h ↦ ⟨h.1, (finiteTree_vert_iff_totalJump hirr hfin
      (mem_activeVerts_inr_iff.mpr h.1)).mp h.2⟩,
    fun h ↦ ⟨h.1, (finiteTree_vert_iff_totalJump hirr hfin
      (mem_activeVerts_inr_iff.mpr h.1)).mpr h.2⟩⟩

private def stepLeft (α β : ℝ) (Ω : Set ℝ) (T : Set (AddCircle β)) : Set (AddCircle α) :=
  ((↑) : ℝ → AddCircle α) '' (Ω ∩ ((↑) : ℝ → AddCircle β) ⁻¹' T)

private def stepRight (α β : ℝ) (Ω : Set ℝ) (S : Set (AddCircle α)) : Set (AddCircle β) :=
  stepLeft β α Ω S

private lemma stepLeft_adj {α β : ℝ} {Ω : Set ℝ} {T : Set (AddCircle β)} {a : AddCircle α} :
    a ∈ stepLeft α β Ω T ↔ ∃ b ∈ T, (inducedGraph α β Ω).Adj (.inl a) (.inr b) := by
  simp only [stepLeft, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage,
    inducedGraph_adj_inl_inr]
  exact ⟨fun ⟨x, ⟨hx, hxb⟩, hxa⟩ ↦ ⟨(x : AddCircle β), hxb, x, hx, hxa, rfl⟩,
    fun ⟨_, hb, x, hx, hxa, hxb⟩ ↦ ⟨x, ⟨hx, hxb.symm ▸ hb⟩, hxa⟩⟩

private lemma stepRight_adj {α β : ℝ} {Ω : Set ℝ} {S : Set (AddCircle α)} {b : AddCircle β} :
    b ∈ stepRight α β Ω S ↔ ∃ a ∈ S, (inducedGraph α β Ω).Adj (.inr b) (.inl a) := by
  simp only [stepRight, stepLeft_adj, inducedGraph_adj_inl_inr, inducedGraph_adj_inr_inl]
  exact ⟨fun ⟨a, ha, x, hx, hxb, hxa⟩ ↦ ⟨a, ha, x, hx, hxa, hxb⟩,
    fun ⟨a, ha, x, hx, hxa, hxb⟩ ↦ ⟨a, ha, x, hx, hxb, hxa⟩⟩

private def compReachLeft (α β : ℝ) (Ω : Set ℝ)
    (JL : Set (AddCircle α)) (JR : Set (AddCircle β)) : Set (AddCircle α) :=
  ⋃ n : ℕ, (stepLeft α β Ω ∘ stepRight α β Ω)^[n] JL ∪
    (stepLeft α β Ω ∘ stepRight α β Ω)^[n] (stepLeft α β Ω JR)

private def compReachRight (α β : ℝ) (Ω : Set ℝ)
    (JL : Set (AddCircle α)) (JR : Set (AddCircle β)) : Set (AddCircle β) :=
  compReachLeft β α Ω JR JL

private lemma stepLeft_comp_iterate {X Y : Type*} (f : Y → X) (g : X → Y) (n : ℕ) (y : Y) :
    f ((g ∘ f)^[n] y) = (f ∘ g)^[n] (f y) := by
  induction n generalizing y with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', Function.comp_apply, ih]

private lemma mem_compReach_step {γ δ : ℝ} {Ω : Set ℝ}
    {JL : Set (AddCircle γ)} {JR : Set (AddCircle δ)}
    {b : AddCircle δ} (hb : b ∈ compReachLeft δ γ Ω JR JL) {a : AddCircle γ}
    (hstep : a ∈ stepLeft γ δ Ω {b}) : a ∈ compReachLeft γ δ Ω JL JR := by
  have hmono : ∀ {S T : Set (AddCircle δ)}, S ⊆ T → stepLeft γ δ Ω S ⊆ stepLeft γ δ Ω T :=
    fun h _ ha ↦ let ⟨b', hb', hba⟩ := stepLeft_adj.mp ha; stepLeft_adj.mpr ⟨b', h hb', hba⟩
  obtain ⟨n, hn1 | hn2⟩ := Set.mem_iUnion.mp hb
  · refine Set.mem_iUnion.mpr ⟨n, Or.inr ?_⟩
    exact stepLeft_comp_iterate (stepLeft γ δ Ω) (stepRight γ δ Ω) n JR ▸
      hmono (Set.singleton_subset_iff.mpr hn1) hstep
  · refine Set.mem_iUnion.mpr ⟨n + 1, Or.inl ?_⟩
    rw [Function.iterate_succ_apply]
    exact stepLeft_comp_iterate (stepLeft γ δ Ω) (stepRight γ δ Ω) n (stepRight γ δ Ω JL) ▸
      hmono (Set.singleton_subset_iff.mpr hn2) hstep

private lemma mem_compReach_iff_aux {α β : ℝ} {Ω : Set ℝ}
    {JL : Set (AddCircle α)} {JR : Set (AddCircle β)}
    {u v : AddCircle α ⊕ AddCircle β} (w : (inducedGraph α β Ω).Walk u v)
    (hv : v ∈ Sum.inl '' JL ∪ Sum.inr '' JR) :
    (∀ a, u = .inl a → a ∈ compReachLeft α β Ω JL JR) ∧
    (∀ b, u = .inr b → b ∈ compReachRight α β Ω JL JR) := by
  induction w with
  | nil =>
    refine ⟨?_, ?_⟩ <;> [rintro a rfl; rintro b rfl] <;> refine Set.mem_iUnion.mpr ⟨0, Or.inl ?_⟩
    · rcases hv with ⟨a', ha', h⟩ | ⟨_, _, h⟩
      · simpa using (Sum.inl.inj h) ▸ ha'
      · exact False.elim (Sum.inr_ne_inl h)
    · rcases hv with ⟨_, _, h⟩ | ⟨b', hb', h⟩
      · exact False.elim (Sum.inl_ne_inr h)
      · simpa using (Sum.inr.inj h) ▸ hb'
  | @cons u₁ u₂ v hadj r ih =>
    have ih' := ih hv
    refine ⟨?_, ?_⟩
    · rintro a rfl; rcases u₂ with a' | b'
      · exact False.elim ((inducedGraph_adj_inl_inl α β Ω a a').mp hadj)
      · exact mem_compReach_step (ih'.2 b' rfl) (stepLeft_adj.mpr ⟨b', rfl, hadj⟩)
    · rintro b rfl; rcases u₂ with a' | b'
      · exact mem_compReach_step (ih'.1 a' rfl) (stepLeft_adj.mpr (by
          rcases (inducedGraph_adj_inr_inl α β Ω b a').mp hadj with ⟨x, hx, hxa, hxb⟩
          exact ⟨a', rfl, (inducedGraph_adj_inl_inr β α Ω b a').mpr ⟨x, hx, hxb, hxa⟩⟩))
      · exact False.elim ((inducedGraph_adj_inr_inr α β Ω b b').mp hadj)

private lemma mem_compReachLeft_iff {α β : ℝ} {Ω : Set ℝ}
    {JL : Set (AddCircle α)} {JR : Set (AddCircle β)} {a : AddCircle α} :
    a ∈ compReachLeft α β Ω JL JR ↔
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp,
        v ∈ Sum.inl '' JL ∪ Sum.inr '' JR := by
  refine ⟨fun ha ↦ ?_, fun ⟨v, hv_supp, hv⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    have hiter : ∀ k (S : Set (AddCircle α)) x,
        x ∈ (stepLeft α β Ω ∘ stepRight α β Ω)^[k] S →
          ∃ s ∈ S, (inducedGraph α β Ω).Reachable (.inl x) (.inl s) := fun k S x hx ↦ by
      induction k generalizing x with
      | zero => exact ⟨x, hx, SimpleGraph.Reachable.refl _⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.comp_apply] at hx
        obtain ⟨b, hb, hxb⟩ := stepLeft_adj.mp hx
        obtain ⟨y, hy, hby⟩ := stepRight_adj.mp hb
        obtain ⟨s, hs, hys⟩ := ih y hy
        exact ⟨s, hs, (hxb.reachable.trans hby.reachable).trans hys⟩
    rcases hn with hn1 | hn2
    · obtain ⟨a₀, ha₀, hreach⟩ := hiter n JL a hn1
      exact ⟨.inl a₀, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.sound hreach.symm), Or.inl ⟨a₀, ha₀, rfl⟩⟩
    · obtain ⟨a₀, ha₀, hreach⟩ := hiter n (stepLeft α β Ω JR) a hn2
      obtain ⟨b₀, hb₀, hba⟩ := stepLeft_adj.mp ha₀
      exact ⟨.inr b₀, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.sound (hreach.trans hba.reachable).symm),
        Or.inr ⟨b₀, hb₀, rfl⟩⟩
  · obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.reachable_of_mem_supp _
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem hv_supp
    exact (mem_compReach_iff_aux w hv).1 a rfl

private def swapInducedGraphHom (α β : ℝ) (Ω : Set ℝ) :
    inducedGraph α β Ω →g inducedGraph β α Ω where
  toFun := Sum.swap
  map_rel' {x y} hxy := by
    rcases x with a | b <;> rcases y with a' | b'
    · exact False.elim ((inducedGraph_adj_inl_inl α β Ω a a').mp hxy)
    · rcases (inducedGraph_adj_inl_inr α β Ω a b').mp hxy with ⟨z, hz, hza, hzb⟩
      exact (inducedGraph_adj_inr_inl β α Ω a b').mpr ⟨z, hz, hzb, hza⟩
    · rcases (inducedGraph_adj_inr_inl α β Ω b a').mp hxy with ⟨z, hz, hza, hzb⟩
      exact (inducedGraph_adj_inl_inr β α Ω b a').mpr ⟨z, hz, hzb, hza⟩
    · exact False.elim ((inducedGraph_adj_inr_inr α β Ω b b').mp hxy)

private lemma mem_compReachRight_iff {α β : ℝ} {Ω : Set ℝ}
    {JL : Set (AddCircle α)} {JR : Set (AddCircle β)} {b : AddCircle β} :
    b ∈ compReachRight α β Ω JL JR ↔
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp,
        v ∈ Sum.inl '' JL ∪ Sum.inr '' JR := by
  rw [compReachRight, mem_compReachLeft_iff]
  refine ⟨fun ⟨w, hw_supp, hw_mem⟩ ↦ ?_, fun ⟨v, hv_supp, hv_mem⟩ ↦ ?_⟩
  · have hw_reach := SimpleGraph.ConnectedComponent.reachable_of_mem_supp _
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem hw_supp
    refine ⟨Sum.swap w, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      (SimpleGraph.ConnectedComponent.sound (hw_reach.map (swapInducedGraphHom β α Ω)).symm), ?_⟩
    rcases hw_mem with ⟨b', hb', rfl⟩ | ⟨a', ha', rfl⟩
    · exact Or.inr ⟨b', hb', rfl⟩
    · exact Or.inl ⟨a', ha', rfl⟩
  · have hv_reach := SimpleGraph.ConnectedComponent.reachable_of_mem_supp _
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem hv_supp
    refine ⟨Sum.swap v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      (SimpleGraph.ConnectedComponent.sound (hv_reach.map (swapInducedGraphHom α β Ω)).symm), ?_⟩
    rcases hv_mem with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact Or.inr ⟨a', ha', rfl⟩
    · exact Or.inl ⟨b', hb', rfl⟩

private lemma compReachLeft_subset_inducedLeftVerts {α β : ℝ} {Ω : Set ℝ}
    {JL : Set (AddCircle α)} (hJL : JL ⊆ inducedLeftVerts α Ω) (JR : Set (AddCircle β)) :
    compReachLeft α β Ω JL JR ⊆ inducedLeftVerts α Ω := fun _ ha ↦ by
  obtain ⟨n, hn1 | hn2⟩ := Set.mem_iUnion.mp ha
  · cases n with
    | zero => exact hJL hn1
    | succ m =>
      rw [Function.iterate_succ_apply', Function.comp_apply] at hn1
      exact let ⟨x, hx, hxa⟩ := hn1; ⟨x, hx.1, hxa⟩
  · cases n with
    | zero => exact let ⟨x, hx, hxa⟩ := hn2; ⟨x, hx.1, hxa⟩
    | succ m =>
      rw [Function.iterate_succ_apply', Function.comp_apply] at hn2
      exact let ⟨x, hx, hxa⟩ := hn2; ⟨x, hx.1, hxa⟩

private lemma measurableSet_stepLeft {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) {T : Set (AddCircle β)} (hT : MeasurableSet T) :
    MeasurableSet (stepLeft α β Ω T) :=
  let _ : Fact (0 < α) := ⟨hα⟩; let _ : Fact (0 < β) := ⟨hβ⟩
  AddCircle.measurableSet_coe_image (hΩ.inter (hT.preimage AddCircle.measurable_mk'))

private lemma measurableSet_compReachLeft {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) {JL : Set (AddCircle α)} {JR : Set (AddCircle β)}
    (hJL : MeasurableSet JL) (hJR : MeasurableSet JR) :
    MeasurableSet (compReachLeft α β Ω JL JR) := by
  have hiter : ∀ {S : Set (AddCircle α)}, MeasurableSet S → ∀ n : ℕ,
      MeasurableSet ((stepLeft α β Ω ∘ stepRight α β Ω)^[n] S) := fun hS n ↦ by
    induction n with
    | zero => exact hS
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.comp_apply]
      exact measurableSet_stepLeft hα hβ hΩ (measurableSet_stepLeft hβ hα hΩ ih)
  exact MeasurableSet.iUnion fun n ↦
    (hiter hJL n).union (hiter (measurableSet_stepLeft hα hβ hΩ hJR) n)

private lemma finiteTreeVertsLeft_eq_compReachLeft {α β : ℝ} (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) :
    finiteTreeVertsLeft α β Ω =
      compReachLeft α β Ω (totalJumpLeft α β Ω) (totalJumpRight α β Ω) := by
  ext a
  rw [mem_finiteTreeVertsLeft_iff_exists_mem_totalJumpSet hirr hfin,
    mem_compReachLeft_iff, totalJumpSet_eq_union]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨compReachLeft_subset_inducedLeftVerts
    (totalJumpLeft_subset α β Ω) (totalJumpRight α β Ω) (mem_compReachLeft_iff.mpr hv), hv⟩⟩

private lemma finiteTreeVertsRight_eq_compReachRight {α β : ℝ} (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) :
    finiteTreeVertsRight α β Ω =
      compReachRight α β Ω (totalJumpLeft α β Ω) (totalJumpRight α β Ω) := by
  ext b
  rw [mem_finiteTreeVertsRight_iff_exists_mem_totalJumpSet hirr hfin,
    mem_compReachRight_iff, totalJumpSet_eq_union]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨compReachLeft_subset_inducedLeftVerts
    (totalJumpRight_subset α β Ω) (totalJumpLeft α β Ω) (mem_compReachRight_iff.mpr hv), hv⟩⟩

/-- If `0 < α`, `0 < β`, `Irrational (α / β)`, and `Ω ⊆ ℝ` is Borel measurable with
`FiniteDegrees α β Ω`, then the finite-tree vertex sets `finiteTreeVertsLeft α β Ω` and
`finiteTreeVertsRight α β Ω` are Borel measurable. -/
theorem mesAtag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω) :
    MeasurableSet (finiteTreeVertsLeft α β Ω) ∧ MeasurableSet (finiteTreeVertsRight α β Ω) :=
  ⟨finiteTreeVertsLeft_eq_compReachLeft hirr hfin ▸
      measurableSet_compReachLeft hα hβ hΩ (measurableSet_totalJumpLeft hα hβ hΩ)
        (measurableSet_totalJumpRight hα hβ hΩ),
    finiteTreeVertsRight_eq_compReachRight hirr hfin ▸
      measurableSet_compReachLeft hβ hα hΩ (measurableSet_totalJumpRight hα hβ hΩ)
        (measurableSet_totalJumpLeft hα hβ hΩ)⟩

/-- Cardinality of the `AddCircle α`-side vertex set of the connected component of `v` in
`inducedGraph α β Ω`. -/
noncomputable def compLeftCount (α β : ℝ) (Ω : Set ℝ)
    (v : AddCircle α ⊕ AddCircle β) : ℕ :=
  {a : AddCircle α | Sum.inl a ∈ ((inducedGraph α β Ω).connectedComponentMk v).supp}.ncard

theorem compLeftCount_def (α β : ℝ) (Ω : Set ℝ) (v : AddCircle α ⊕ AddCircle β) :
    compLeftCount α β Ω v =
      {a : AddCircle α |
        Sum.inl a ∈ ((inducedGraph α β Ω).connectedComponentMk v).supp}.ncard := rfl

/-- Cardinality of the `AddCircle β`-side vertex set of the connected component of `v` in
`inducedGraph α β Ω`. -/
noncomputable def compRightCount (α β : ℝ) (Ω : Set ℝ)
    (v : AddCircle α ⊕ AddCircle β) : ℕ :=
  {b : AddCircle β | Sum.inr b ∈ ((inducedGraph α β Ω).connectedComponentMk v).supp}.ncard

theorem compRightCount_def (α β : ℝ) (Ω : Set ℝ) (v : AddCircle α ⊕ AddCircle β) :
    compRightCount α β Ω v =
      {b : AddCircle β |
        Sum.inr b ∈ ((inducedGraph α β Ω).connectedComponentMk v).supp}.ncard := rfl

/-- On a finite connected component, `compLeftCount + compRightCount = c.supp.ncard`. -/
theorem compLeftCount_add_compRightCount_eq {α β : ℝ} {Ω : Set ℝ}
    {v : AddCircle α ⊕ AddCircle β}
    (hc_fin : ((inducedGraph α β Ω).connectedComponentMk v).supp.Finite) :
    compLeftCount α β Ω v + compRightCount α β Ω v =
      ((inducedGraph α β Ω).connectedComponentMk v).supp.ncard := by
  let c := (inducedGraph α β Ω).connectedComponentMk v
  let SA : Set (AddCircle α) := {a | Sum.inl a ∈ c.supp}
  let SB : Set (AddCircle β) := {b | Sum.inr b ∈ c.supp}
  have hunion : Sum.inl '' SA ∪ Sum.inr '' SB = c.supp := by ext (a | b) <;> simp [SA, SB]
  have hdisj : Disjoint (Sum.inl '' SA) (Sum.inr '' SB) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact Sum.inr_ne_inl h
  rw [compLeftCount_def, compRightCount_def]
  change SA.ncard + SB.ncard = c.supp.ncard
  rw [← hunion, Set.ncard_union_eq hdisj ((hc_fin.preimage Sum.inl_injective.injOn).image _)
      ((hc_fin.preimage Sum.inr_injective.injOn).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Double-counting relation on the connected component of a jump-set vertex. -/
theorem compCount_doubleCount {α β : ℝ} (hirr : Irrational (α / β)) {Ω : Set ℝ}
    (hfin : FiniteDegrees α β Ω) {p q : ℕ} {w : ℝ → ℂ}
    (hwA : ∀ a ∈ inducedLeftVerts α Ω,
      (∑' y : {y ∈ Ω | (y : AddCircle α) = a}, w y.1) = (p : ℂ))
    (hwB : ∀ b ∈ inducedRightVerts β Ω,
      (∑' y : {y ∈ Ω | (y : AddCircle β) = b}, w y.1) = (q : ℂ))
    {v : AddCircle α ⊕ AddCircle β} (hv : v ∈ totalJumpSet α β Ω) :
    0 < compLeftCount α β Ω v ∧ 0 < compRightCount α β Ω v ∧
      compLeftCount α β Ω v * p = compRightCount α β Ω v * q := by
  have hc_ft := (JRep hirr hfin).2 v hv
  have hv_act : v ∈ activeVerts α β Ω := by
    rw [totalJumpSet_eq_union] at hv
    rcases hv with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact mem_activeVerts_inl_iff.mpr (totalJumpLeft_subset α β Ω ha)
    · exact mem_activeVerts_inr_iff.mpr (totalJumpRight_subset α β Ω hb)
  obtain ⟨hA_fin, hB_fin, hA_ne, hB_ne, hmul⟩ := DoubleCount hirr hfin hwA hwB hc_ft.1
    ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, by rwa [← activeVerts_def]⟩
  exact ⟨(Set.ncard_pos hA_fin).mpr hA_ne, (Set.ncard_pos hB_fin).mpr hB_ne, by exact_mod_cast hmul⟩

/-- Component vertex counts are lower-bounded by coprime tiling levels `q` and `p`. -/
theorem le_compCount_of_mem_totalJumpSet {α β : ℝ} (hirr : Irrational (α / β)) {Ω : Set ℝ}
    (hfin : FiniteDegrees α β Ω) {p q : ℕ} (hcop : Nat.Coprime p q)
    {w : ℝ → ℂ}
    (hwA : ∀ a ∈ inducedLeftVerts α Ω,
      (∑' y : {y ∈ Ω | (y : AddCircle α) = a}, w y.1) = (p : ℂ))
    (hwB : ∀ b ∈ inducedRightVerts β Ω,
      (∑' y : {y ∈ Ω | (y : AddCircle β) = b}, w y.1) = (q : ℂ))
    {v : AddCircle α ⊕ AddCircle β} (hv : v ∈ totalJumpSet α β Ω) :
    q ≤ compLeftCount α β Ω v ∧ p ≤ compRightCount α β Ω v := by
  obtain ⟨hL_pos, hR_pos, hmul⟩ := compCount_doubleCount hirr hfin hwA hwB hv
  exact ⟨Nat.le_of_dvd hL_pos
      (hcop.symm.dvd_of_dvd_mul_right ⟨compRightCount α β Ω v, by linarith⟩),
    Nat.le_of_dvd hR_pos (hcop.dvd_of_dvd_mul_right ⟨compLeftCount α β Ω v, by linarith⟩)⟩

/-- Mass remaining on the outgoing side after removing leaf set `K`. -/
noncomputable def stepMassOut {γ : ℝ} (K : Set (AddCircle γ))
    (ψ : AddCircle γ → ℝ≥0∞) (a : AddCircle γ) : ℝ≥0∞ :=
  Kᶜ.indicator ψ a

theorem stepMassOut_def {γ : ℝ} (K : Set (AddCircle γ)) (ψ : AddCircle γ → ℝ≥0∞)
    (a : AddCircle γ) : stepMassOut K ψ a = Kᶜ.indicator ψ a := rfl

/-- Mass arriving on the incoming side by transporting leaf mass along `Ωn`. -/
noncomputable def stepMassIn (γ δ : ℝ) (Ωn : Set ℝ) (K : Set (AddCircle γ))
    (ψ : AddCircle γ → ℝ≥0∞) (φ : AddCircle δ → ℝ≥0∞) (b : AddCircle δ) : ℝ≥0∞ :=
  φ b + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ)
    ((Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K).indicator fun x ↦ ψ (x : AddCircle γ)) b

theorem stepMassIn_def (γ δ : ℝ) (Ωn : Set ℝ) (K : Set (AddCircle γ))
    (ψ : AddCircle γ → ℝ≥0∞) (φ : AddCircle δ → ℝ≥0∞) (b : AddCircle δ) :
    stepMassIn γ δ Ωn K ψ φ b =
      φ b + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ)
        ((Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K).indicator fun x ↦ ψ (x : AddCircle γ)) b := rfl

/-- Iterated measurable mass-transport functions `(φ_n, ψ_n)` along leaf removal. -/
noncomputable def massPair (α β : ℝ) (Ω : Set ℝ) (cA cB : ℝ≥0∞) :
    ℕ → (AddCircle α → ℝ≥0∞) × (AddCircle β → ℝ≥0∞)
  | 0 => ((finiteTreeVertsLeft α β Ω).indicator fun _ ↦ cA,
      (finiteTreeVertsRight α β Ω).indicator fun _ ↦ cB)
  | n + 1 =>
    if Even n then
      (stepMassOut (finiteTreeVertsLeft α β Ω ∩
          inducedLeftLeaves α (iterRemoveLeaves α β Ω n)) (massPair α β Ω cA cB n).1,
        stepMassIn α β (iterRemoveLeaves α β Ω n)
          (finiteTreeVertsLeft α β Ω ∩ inducedLeftLeaves α (iterRemoveLeaves α β Ω n))
          (massPair α β Ω cA cB n).1 (massPair α β Ω cA cB n).2)
    else
      (stepMassIn β α (iterRemoveLeaves α β Ω n)
          (finiteTreeVertsRight α β Ω ∩ inducedRightLeaves β (iterRemoveLeaves α β Ω n))
          (massPair α β Ω cA cB n).2 (massPair α β Ω cA cB n).1,
        stepMassOut (finiteTreeVertsRight α β Ω ∩
          inducedRightLeaves β (iterRemoveLeaves α β Ω n)) (massPair α β Ω cA cB n).2)

/-- Measurability of the iterated mass-transport functions `massPair`. -/
theorem massPair_measurable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω) (cA cB : ℝ≥0∞) (n : ℕ) :
    Measurable (massPair α β Ω cA cB n).1 ∧ Measurable (massPair α β Ω cA cB n).2 := by
  let _ : Fact (0 < α) := ⟨hα⟩; let _ : Fact (0 < β) := ⟨hβ⟩
  have ⟨hmA', hmB'⟩ := mesAtag hα hβ hirr hΩ hfin
  induction n with
  | zero =>
    exact ⟨measurable_const.indicator hmA', measurable_const.indicator hmB'⟩
  | succ m ih =>
    have hmΩm := measurableSet_iterRemoveLeaves hα hβ hΩ m
    by_cases hm : Even m
    · simp only [massPair, hm, ↓reduceIte]
      have hmK := hmA'.inter (measurableSet_inducedLeftLeaves hα hmΩm)
      refine ⟨ih.1.indicator hmK.compl, ih.2.add (AddCircle.measurable_automorphize_ennreal ?_)⟩
      exact (ih.1.comp AddCircle.measurable_mk').indicator
        (hmΩm.inter (hmK.preimage AddCircle.measurable_mk'))
    · simp only [massPair, hm, ↓reduceIte]
      have hmK := hmB'.inter (measurableSet_inducedRightLeaves hβ hmΩm)
      refine ⟨ih.1.add (AddCircle.measurable_automorphize_ennreal ?_), ih.2.indicator hmK.compl⟩
      exact (ih.2.comp AddCircle.measurable_mk').indicator
        (hmΩm.inter (hmK.preimage AddCircle.measurable_mk'))

private lemma coe_add_mul_eq (x : ℝ) (k : ℤ) (p : ℝ) :
    ((x + (k : ℝ) * p : ℝ) : AddCircle p) = (x : AddCircle p) := by
  rw [AddCircle.coe_add, add_eq_left, QuotientAddGroup.eq_zero_iff]
  exact ⟨k, by simp [zsmul_eq_mul]⟩

private lemma exists_add_mul_of_coe_eq {x y p : ℝ} (h : (x : AddCircle p) = y) :
    ∃ k : ℤ, x + (k : ℝ) * p = y := by
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h.symm
  dsimp only at hk; rw [zsmul_eq_mul] at hk
  exact ⟨k, by linarith⟩

private lemma stepMass_lintegral_add {γ δ : ℝ} [Fact (0 < γ)] [Fact (0 < δ)] {Ωn : Set ℝ}
    {K : Set (AddCircle γ)} (hmΩ : MeasurableSet Ωn) (hmK : MeasurableSet K)
    (hK : K ⊆ inducedLeftLeaves γ Ωn) {ψ : AddCircle γ → ℝ≥0∞} {φ : AddCircle δ → ℝ≥0∞}
    (hmψ : Measurable ψ) (hmφ : Measurable φ) :
    (∫⁻ a, stepMassOut K ψ a) + (∫⁻ b, stepMassIn γ δ Ωn K ψ φ b) =
      (∫⁻ a, ψ a) + ∫⁻ b, φ b := by
  have hγ : 0 < γ := Fact.out
  let g : ℝ → ℝ≥0∞ := (Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K).indicator fun x ↦ ψ (x : AddCircle γ)
  have hmg : Measurable g :=
    (hmψ.comp AddCircle.measurable_mk').indicator
      (hmΩ.inter (hmK.preimage AddCircle.measurable_mk'))
  have hpt : ∀ a : AddCircle γ, stepMassOut K ψ a +
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) g a = ψ a := fun a ↦ by
    by_cases ha : a ∈ K
    · simp only [stepMassOut, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ha), zero_add]
      obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp (hK ha).2
      have hx₀_mem : x₀ ∈ {x ∈ Ωn | (x : AddCircle γ) = a} := hx₀ ▸ rfl
      rw [← hx₀_mem.2, AddCircle.automorphize_coe_eq_tsum_add_mul, tsum_eq_single (0 : ℤ)]
      · simp only [Int.cast_zero, zero_mul, add_zero]; dsimp only [g]
        have hmem_g : x₀ ∈ Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K :=
          ⟨hx₀_mem.1, show (x₀ : AddCircle γ) ∈ K from hx₀_mem.2.symm ▸ ha⟩
        rw [Set.indicator_of_mem hmem_g, hx₀_mem.2]
      · intro k hk
        have hne : x₀ + (k : ℝ) * γ ≠ x₀ := fun h ↦ by
          rcases mul_eq_zero.mp (by linarith : (k : ℝ) * γ = 0) with h0 | h0
          · exact hk (Int.cast_eq_zero.mp h0)
          · exact hγ.ne' h0
        have hnot : x₀ + (k : ℝ) * γ ∉ Ωn := fun hmem ↦ hne <| by
          have hmem' : x₀ + (k : ℝ) * γ ∈ {x ∈ Ωn | (x : AddCircle γ) = a} :=
            ⟨hmem, hx₀_mem.2 ▸ coe_add_mul_eq x₀ k γ⟩
          rwa [hx₀, Set.mem_singleton_iff] at hmem'
        have hnot_g : x₀ + (k : ℝ) * γ ∉ Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K := fun h ↦ hnot h.1
        dsimp only [g]; rw [Set.indicator_of_notMem hnot_g]
    · simp only [stepMassOut, Set.indicator_of_mem (Set.mem_compl ha)]
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective a
      rw [AddCircle.automorphize_coe_eq_tsum_add_mul]
      have hz : ∀ k : ℤ, g (x₀ + (k : ℝ) * γ) = 0 := fun k ↦ by
        have hnot_g : x₀ + (k : ℝ) * γ ∉ Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K :=
          fun h ↦ ha (by simpa [coe_add_mul_eq] using h.2)
        dsimp only [g]; exact Set.indicator_of_notMem hnot_g _
      simp [hz]
  have hL : (∫⁻ a, stepMassOut K ψ a) + (∫⁻ x, g x) = ∫⁻ a, ψ a := by
    rw [← AddCircle.lintegral_automorphize_eq (p := γ) hmg.aemeasurable]
    have hm_out : Measurable (stepMassOut K ψ) := hmψ.indicator hmK.compl
    rw [← lintegral_add_left hm_out]
    exact lintegral_congr hpt
  have hR : (∫⁻ b, stepMassIn γ δ Ωn K ψ φ b) = (∫⁻ b, φ b) + ∫⁻ x, g x := by
    simp only [stepMassIn]
    rw [lintegral_add_left hmφ, AddCircle.lintegral_automorphize_eq (p := δ) hmg.aemeasurable]
  calc
    (∫⁻ a, stepMassOut K ψ a) + (∫⁻ b, stepMassIn γ δ Ωn K ψ φ b)
        = (∫⁻ a, stepMassOut K ψ a) + ((∫⁻ b, φ b) + ∫⁻ x, g x) := by rw [hR]
    _ = ((∫⁻ a, stepMassOut K ψ a) + ∫⁻ x, g x) + ∫⁻ b, φ b := by
      rw [add_comm (∫⁻ b, φ b) (∫⁻ x, g x), ← add_assoc]
    _ = (∫⁻ a, ψ a) + ∫⁻ b, φ b := by rw [hL]

/-- Global L¹ mass conservation of `massPair` at every step `n`. -/
theorem massPair_lintegral_eq {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω) (cA cB : ℝ≥0∞) (n : ℕ) :
    (∫⁻ a, (massPair α β Ω cA cB n).1 a) + (∫⁻ b, (massPair α β Ω cA cB n).2 b) =
      cA * volume (finiteTreeVertsLeft α β Ω) + cB * volume (finiteTreeVertsRight α β Ω) := by
  have hα : 0 < α := Fact.out; have hβ : 0 < β := Fact.out
  have ⟨hmA', hmB'⟩ := mesAtag hα hβ hirr hΩ hfin
  induction n with
  | zero =>
    dsimp only [massPair]
    rw [lintegral_indicator hmA', lintegral_indicator hmB',
      setLIntegral_const, setLIntegral_const]
  | succ m ih =>
    have hmΩm := measurableSet_iterRemoveLeaves hα hβ hΩ m
    have ⟨hm1, hm2⟩ := massPair_measurable hα hβ hirr hΩ hfin cA cB m
    by_cases hm : Even m
    · simp only [massPair, hm, ↓reduceIte]
      rw [stepMass_lintegral_add hmΩm (hmA'.inter (measurableSet_inducedLeftLeaves hα hmΩm))
        Set.inter_subset_right hm1 hm2, ih]
    · simp only [massPair, hm, ↓reduceIte]
      rw [add_comm (∫⁻ a, _), stepMass_lintegral_add hmΩm
        (hmB'.inter (measurableSet_inducedRightLeaves hβ hmΩm)) Set.inter_subset_right hm2 hm1,
        add_comm (∫⁻ b, _), ih]

private lemma stepMassIn_eq_zero_of_notMem {γ δ : ℝ} [Fact (0 < δ)] {Ωn : Set ℝ}
    {K : Set (AddCircle γ)} {ψ : AddCircle γ → ℝ≥0∞} {φ : AddCircle δ → ℝ≥0∞}
    {P : AddCircle δ → Prop} {b : AddCircle δ} (hb : ¬ P b) (hφ : φ b = 0)
    (hstep : ∀ x ∈ Ωn, (x : AddCircle δ) = b → (x : AddCircle γ) ∈ K → P b) :
    stepMassIn γ δ Ωn K ψ φ b = 0 := by
  simp only [stepMassIn, hφ, zero_add]
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [AddCircle.automorphize_coe_eq_tsum_add_mul]
  have hz : ∀ k : ℤ,
      ((Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K).indicator fun x ↦ ψ (x : AddCircle γ))
        (x₀ + (k : ℝ) * δ) = 0 := fun k ↦ by
    apply Set.indicator_of_notMem
    rintro ⟨hx, hxK⟩
    exact hb (hstep _ hx (coe_add_mul_eq x₀ k δ) hxK)
  simp [hz]

/-- Every vertex outside `finiteTreeVertsLeft` / `finiteTreeVertsRight` always carries zero mass. -/
theorem massPair_eq_zero_of_notMem_finiteTreeVerts {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hirr : Irrational (α / β)) {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) (cA cB : ℝ≥0∞) (n : ℕ) :
    (∀ a ∉ finiteTreeVertsLeft α β Ω, (massPair α β Ω cA cB n).1 a = 0) ∧
      (∀ b ∉ finiteTreeVertsRight α β Ω, (massPair α β Ω cA cB n).2 b = 0) := by
  induction n with
  | zero =>
    dsimp only [massPair]
    exact ⟨fun a ha ↦ Set.indicator_of_notMem ha _, fun b hb ↦ Set.indicator_of_notMem hb _⟩
  | succ m ih =>
    have hΩm := iterRemoveLeaves_subset α β Ω m
    by_cases hm : Even m
    · simp only [massPair, hm, ↓reduceIte]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · by_cases haK :
            a ∈ finiteTreeVertsLeft α β Ω ∩ inducedLeftLeaves α (iterRemoveLeaves α β Ω m)
        · exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr haK) _
        · rw [stepMassOut, Set.indicator_of_mem (Set.mem_compl haK)]; exact ih.1 a ha
      · refine stepMassIn_eq_zero_of_notMem hb (ih.2 b hb) fun x hx hxb hxK ↦ ?_
        obtain ⟨v, hv_s, hv_t⟩ :=
          (mem_finiteTreeVertsLeft_iff_exists_mem_totalJumpSet hirr hfin).mp hxK.1 |>.2
        have hreach : (inducedGraph α β Ω).connectedComponentMk (.inl (x : AddCircle α)) =
            (inducedGraph α β Ω).connectedComponentMk (.inr b) :=
          SimpleGraph.ConnectedComponent.sound
            ((inducedGraph_adj_inl_inr α β Ω _ _).mpr ⟨x, hΩm hx, rfl, hxb⟩).reachable
        exact (mem_finiteTreeVertsRight_iff_exists_mem_totalJumpSet hirr hfin).mpr
          ⟨⟨x, hΩm hx, hxb⟩, v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
            (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv_s).trans hreach), hv_t⟩
    · simp only [massPair, hm, ↓reduceIte]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · refine stepMassIn_eq_zero_of_notMem ha (ih.1 a ha) fun x hx hxa hxK ↦ ?_
        obtain ⟨v, hv_s, hv_t⟩ :=
          (mem_finiteTreeVertsRight_iff_exists_mem_totalJumpSet hirr hfin).mp hxK.1 |>.2
        have hreach : (inducedGraph α β Ω).connectedComponentMk (.inr (x : AddCircle β)) =
            (inducedGraph α β Ω).connectedComponentMk (.inl a) :=
          SimpleGraph.ConnectedComponent.sound
            ((inducedGraph_adj_inl_inr α β Ω _ _).mpr ⟨x, hΩm hx, hxa, rfl⟩).symm.reachable
        exact (mem_finiteTreeVertsLeft_iff_exists_mem_totalJumpSet hirr hfin).mpr
          ⟨⟨x, hΩm hx, hxa⟩, v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
            (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv_s).trans hreach), hv_t⟩
      · by_cases hbK :
            b ∈ finiteTreeVertsRight α β Ω ∩ inducedRightLeaves β (iterRemoveLeaves α β Ω m)
        · exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hbK) _
        · rw [stepMassOut, Set.indicator_of_mem (Set.mem_compl hbK)]; exact ih.2 b hb

private lemma stepMass_sum_eq {γ δ : ℝ} (hδ : 0 < δ) {Ω Ωn : Set ℝ} (hΩn : Ωn ⊆ Ω)
    (hfin_γ : ∀ a : AddCircle γ, {x ∈ Ω | (x : AddCircle γ) = a}.Finite)
    (SA : Finset (AddCircle γ)) (SB : Finset (AddCircle δ))
    {K : Set (AddCircle γ)} (hK : K ⊆ inducedLeftLeaves γ Ωn)
    (ψ : AddCircle γ → ℝ≥0∞) (φ : AddCircle δ → ℝ≥0∞)
    (hmap_in : ∀ x ∈ Ωn, (x : AddCircle δ) ∈ SB → (x : AddCircle γ) ∈ K →
      (x : AddCircle γ) ∈ SA)
    (hmap_out : ∀ a ∈ SA, a ∈ K → ∀ x ∈ Ωn, (x : AddCircle γ) = a →
      (x : AddCircle δ) ∈ SB) :
    ∑ a ∈ SA, stepMassOut K ψ a + ∑ b ∈ SB, stepMassIn γ δ Ωn K ψ φ b =
      ∑ a ∈ SA, ψ a + ∑ b ∈ SB, φ b := by
  classical
  let _ : Fact (0 < δ) := ⟨hδ⟩
  let E : Set ℝ := {x : ℝ | x ∈ Ωn ∧ (x : AddCircle γ) ∈ SA ∧ (x : AddCircle γ) ∈ K}
  have hE_sub : E ⊆ ⋃ a ∈ SA, {x ∈ Ω | (x : AddCircle γ) = a} := fun x hx ↦
    Set.mem_biUnion hx.2.1 ⟨hΩn hx.1, rfl⟩
  have hE_fin : E.Finite := (SA.finite_toSet.biUnion fun a _ ↦ hfin_γ a).subset hE_sub
  have hsum_B : ∀ b ∈ SB, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ)
      ((Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K).indicator fun x ↦ ψ (x : AddCircle γ)) b =
      ∑ x ∈ (hE_fin.toFinset.filter fun x : ℝ ↦ (x : AddCircle δ) = b),
        ψ ((x : ℝ) : AddCircle γ) := fun b hb ↦ by
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [AddCircle.automorphize_coe_eq_tsum_add_mul]
    let f : ℤ → ℝ := fun k ↦ x₀ + (k : ℝ) * δ
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
      have : ((k₁ : ℝ) - (k₂ : ℝ)) * δ = 0 := by linarith
      rcases mul_eq_zero.mp this with hk | hd
      · exact Int.cast_injective (sub_eq_zero.mp hk)
      · exact False.elim (hδ.ne' hd)
    let Eb : Finset ℝ := hE_fin.toFinset.filter fun x : ℝ ↦ (x : AddCircle δ) = x₀
    have htsum : (∑' k : ℤ, ((Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K).indicator
        fun x ↦ ψ (x : AddCircle γ)) (f k)) = ∑ k ∈ Eb.preimage f hf_inj.injOn,
        ψ ((f k : ℝ) : AddCircle γ) := by
      rw [tsum_eq_sum (s := Eb.preimage f hf_inj.injOn)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkE := (Finset.mem_filter.mp (Finset.mem_preimage.mp hk)).1
        have hfk : f k ∈ Ωn ∧ (f k : AddCircle γ) ∈ SA ∧ (f k : AddCircle γ) ∈ K :=
          hE_fin.mem_toFinset.mp hkE
        have hmem : f k ∈ Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K := ⟨hfk.1, hfk.2.2⟩
        exact Set.indicator_of_mem hmem _
      · intro k hk
        rw [Finset.mem_preimage, Finset.mem_filter, hE_fin.mem_toFinset] at hk
        have hnot : f k ∉ Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K := fun h ↦ hk (by
          have hcoe : ((f k : ℝ) : AddCircle δ) = x₀ := coe_add_mul_eq x₀ k δ
          exact ⟨⟨h.1, hmap_in _ h.1 (hcoe.symm ▸ hb) h.2, h.2⟩, hcoe⟩)
        exact Set.indicator_of_notMem hnot _
    rw [htsum]
    refine Finset.sum_preimage f Eb hf_inj.injOn (fun x : ℝ ↦ ψ ((x : ℝ) : AddCircle γ))
      fun x hx hnot ↦ False.elim (hnot ?_)
    obtain ⟨k, hk⟩ := exists_add_mul_of_coe_eq (Finset.mem_filter.mp hx).2.symm
    exact ⟨k, hk⟩
  have htrans : ∑ b ∈ SB, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ)
      ((Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K).indicator fun x ↦ ψ (x : AddCircle γ)) b =
      ∑ a ∈ SA with a ∈ K, ψ a := calc
    ∑ b ∈ SB, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ)
        ((Ωn ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' K).indicator fun x ↦ ψ (x : AddCircle γ)) b
        = ∑ b ∈ SB, ∑ x ∈ (hE_fin.toFinset.filter fun x : ℝ ↦ (x : AddCircle δ) = b),
            ψ ((x : ℝ) : AddCircle γ) := Finset.sum_congr rfl hsum_B
    _ = ∑ x ∈ hE_fin.toFinset, ψ ((x : ℝ) : AddCircle γ) :=
      Finset.sum_fiberwise_of_maps_to (fun x hx ↦
        let hE := hE_fin.mem_toFinset.mp hx; hmap_out _ hE.2.1 hE.2.2 x hE.1 rfl) _
    _ = ∑ a ∈ SA.filter (· ∈ K), ∑ x ∈ (hE_fin.toFinset.filter fun x : ℝ ↦ (x : AddCircle γ) = a),
          ψ ((x : ℝ) : AddCircle γ) :=
      (Finset.sum_fiberwise_of_maps_to (fun x hx ↦
        let hE := hE_fin.mem_toFinset.mp hx; Finset.mem_filter.mpr ⟨hE.2.1, hE.2.2⟩) _).symm
    _ = ∑ a ∈ SA with a ∈ K, ψ a := Finset.sum_congr rfl fun a ha ↦ by
      have ha' := Finset.mem_filter.mp ha
      obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp (hK ha'.2).2
      have hx₀_mem : x₀ ∈ {x ∈ Ωn | (x : AddCircle γ) = a} := hx₀ ▸ rfl
      have hfib : (hE_fin.toFinset.filter fun x : ℝ ↦ (x : AddCircle γ) = a) =
          ({x₀} : Finset ℝ) := by
        ext x; rw [Finset.mem_filter, hE_fin.mem_toFinset, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hx_n, _, _⟩, hxa⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨hx₀_mem.1, hx₀_mem.2 ▸ ha'.1,
          hx₀_mem.2 ▸ ha'.2⟩, hx₀_mem.2⟩⟩
        have hmem : x ∈ {y ∈ Ωn | (y : AddCircle γ) = a} := ⟨hx_n, hxa⟩
        rwa [hx₀, Set.mem_singleton_iff] at hmem
      rw [hfib, Finset.sum_singleton, hx₀_mem.2]
  have hsplit : ∑ a ∈ SA, stepMassOut K ψ a + ∑ a ∈ SA with a ∈ K, ψ a = ∑ a ∈ SA, ψ a := by
    rw [← Finset.sum_filter_add_sum_filter_not SA (· ∈ K)]
    have h0 : ∑ a ∈ SA with a ∈ K, stepMassOut K ψ a = 0 :=
      Finset.sum_eq_zero fun a ha ↦
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_filter.mp ha).2) _
    have h1 : ∑ a ∈ SA with a ∉ K, stepMassOut K ψ a = ∑ a ∈ SA with a ∉ K, ψ a :=
      Finset.sum_congr rfl fun a ha ↦
        Set.indicator_of_mem (Set.mem_compl (Finset.mem_filter.mp ha).2) _
    rw [h0, zero_add, h1, add_comm]
    exact Finset.sum_filter_add_sum_filter_not SA (fun x ↦ x ∈ K) ψ
  simp only [stepMassIn, Finset.sum_add_distrib, htrans]
  calc
    ∑ a ∈ SA, stepMassOut K ψ a + (∑ b ∈ SB, φ b + ∑ a ∈ SA with a ∈ K, ψ a)
        = (∑ a ∈ SA, stepMassOut K ψ a + ∑ a ∈ SA with a ∈ K, ψ a) + ∑ b ∈ SB, φ b := by
      rw [add_comm (∑ b ∈ SB, φ b), ← add_assoc]
    _ = ∑ a ∈ SA, ψ a + ∑ b ∈ SB, φ b := by rw [hsplit]

/-- Componentwise mass conservation and concentration at the unique jump representative. -/
theorem massPair_comp_invariant {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω)
    (cA cB : ℝ≥0∞) {c : (inducedGraph α β Ω).ConnectedComponent} (hc_fin : c.supp.Finite)
    (hc_tree : c.toSimpleGraph.IsTree) (hc_vert : ∃ u ∈ c.supp, u ∈ activeVerts α β Ω) :
    let SA : Set (AddCircle α) := {a | Sum.inl a ∈ c.supp}
    let SB : Set (AddCircle β) := {b | Sum.inr b ∈ c.supp}
    ∃ (hSA : SA.Finite) (hSB : SB.Finite),
      (∀ n, ∑ a ∈ hSA.toFinset, (massPair α β Ω cA cB n).1 a +
            ∑ b ∈ hSB.toFinset, (massPair α β Ω cA cB n).2 b =
          cA * (SA.ncard : ℝ≥0∞) + cB * (SB.ncard : ℝ≥0∞)) ∧
      (∀ v k, v ∈ c.supp → v ∈ jumpSet α β Ω k → ∀ n ≥ k + 1,
        (∀ a ∈ SA, .inl a ≠ v → (massPair α β Ω cA cB n).1 a = 0) ∧
        (∀ b ∈ SB, .inr b ≠ v → (massPair α β Ω cA cB n).2 b = 0) ∧
        (match v with
          | .inl a => (massPair α β Ω cA cB n).1 a
          | .inr b => (massPair α β Ω cA cB n).2 b) =
          cA * (SA.ncard : ℝ≥0∞) + cB * (SB.ncard : ℝ≥0∞)) := by
  classical
  let SA : Set (AddCircle α) := {a | Sum.inl a ∈ c.supp}
  let SB : Set (AddCircle β) := {b | Sum.inr b ∈ c.supp}
  have hSA : SA.Finite := hc_fin.preimage Sum.inl_injective.injOn
  have hSB : SB.Finite := hc_fin.preimage Sum.inr_injective.injOn
  have hSA_tree : SA ⊆ finiteTreeVertsLeft α β Ω := fun a ha ↦ by
    have hmk : (inducedGraph α β Ω).connectedComponentMk (.inl a) = c :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ha
    exact ⟨mem_activeVerts_inl_iff.mp (mem_supp_subset_activeVerts hc_vert ha),
      hmk ▸ hc_fin, hmk ▸ hc_tree⟩
  have hSB_tree : SB ⊆ finiteTreeVertsRight α β Ω := fun b hb ↦ by
    have hmk : (inducedGraph α β Ω).connectedComponentMk (.inr b) = c :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb
    exact ⟨mem_activeVerts_inr_iff.mp (mem_supp_subset_activeVerts hc_vert hb),
      hmk ▸ hc_fin, hmk ▸ hc_tree⟩
  have hsum : ∀ n, ∑ a ∈ hSA.toFinset, (massPair α β Ω cA cB n).1 a +
      ∑ b ∈ hSB.toFinset, (massPair α β Ω cA cB n).2 b =
        cA * (SA.ncard : ℝ≥0∞) + cB * (SB.ncard : ℝ≥0∞) := fun n ↦ by
    induction n with
    | zero =>
      have hL0 : ∑ a ∈ hSA.toFinset, (massPair α β Ω cA cB 0).1 a = cA * (SA.ncard : ℝ≥0∞) := by
        dsimp only [massPair]
        rw [Finset.sum_congr rfl fun a ha ↦
            Set.indicator_of_mem (hSA_tree (hSA.mem_toFinset.mp ha)) _,
          Finset.sum_const, nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card SA hSA]
      have hR0 : ∑ b ∈ hSB.toFinset, (massPair α β Ω cA cB 0).2 b = cB * (SB.ncard : ℝ≥0∞) := by
        dsimp only [massPair]
        rw [Finset.sum_congr rfl fun b hb ↦
            Set.indicator_of_mem (hSB_tree (hSB.mem_toFinset.mp hb)) _,
          Finset.sum_const, nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card SB hSB]
      rw [hL0, hR0]
    | succ m ih =>
      let Ωm := iterRemoveLeaves α β Ω m
      have hΩm := iterRemoveLeaves_subset α β Ω m
      by_cases hm : Even m
      · simp only [massPair, hm, ↓reduceIte]
        rw [stepMass_sum_eq hβ hΩm hfin.1 hSA.toFinset hSB.toFinset Set.inter_subset_right _ _
          (fun x hx hxB _ ↦ hSA.mem_toFinset.mpr (c.mem_supp_of_adj_mem_supp
            (hSB.mem_toFinset.mp hxB) ((inducedGraph_adj_inr_inl α β Ω _ _).mpr
              ⟨x, hΩm hx, rfl, rfl⟩)))
          (fun a ha _ x hx hxa ↦ hSB.mem_toFinset.mpr (c.mem_supp_of_adj_mem_supp
            (hSA.mem_toFinset.mp ha) ((inducedGraph_adj_inl_inr α β Ω _ _).mpr
              ⟨x, hΩm hx, hxa, rfl⟩))), ih]
      · simp only [massPair, hm, ↓reduceIte]
        rw [add_comm (∑ a ∈ hSA.toFinset, _),
          stepMass_sum_eq hα hΩm hfin.2 hSB.toFinset hSA.toFinset
            (K := finiteTreeVertsRight α β Ω ∩ inducedRightLeaves β Ωm)
            (fun _ hb ↦ hb.2) _ _
          (fun x hx hxA _ ↦ hSB.mem_toFinset.mpr (c.mem_supp_of_adj_mem_supp
            (hSA.mem_toFinset.mp hxA) ((inducedGraph_adj_inl_inr α β Ω _ _).mpr
              ⟨x, hΩm hx, rfl, rfl⟩)))
          (fun b hb _ x hx hxb ↦ hSA.mem_toFinset.mpr (c.mem_supp_of_adj_mem_supp
            (hSB.mem_toFinset.mp hb) ((inducedGraph_adj_inr_inl α β Ω _ _).mpr
              ⟨x, hΩm hx, rfl, hxb⟩))), add_comm, ih]
  let _ : Fact (0 < α) := ⟨hα⟩
  let _ : Fact (0 < β) := ⟨hβ⟩
  have hstay_zero : ∀ u j, (match u with
      | .inl a => (massPair α β Ω cA cB j).1 a
      | .inr b => (massPair α β Ω cA cB j).2 b) = 0 →
      u ∉ activeVerts α β (iterRemoveLeaves α β Ω j) →
      ∀ n ≥ j, (match u with
        | .inl a => (massPair α β Ω cA cB n).1 a
        | .inr b => (massPair α β Ω cA cB n).2 b) = 0 := fun u j hj hu_not n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact hj
    | succ m hm ih_m =>
      have hu_m : u ∉ activeVerts α β (iterRemoveLeaves α β Ω m) :=
        fun h ↦ hu_not (activeVerts_iterRemoveLeaves_antitone α β Ω hm h)
      rcases u with a | b <;> by_cases he : Even m
      · simp only [massPair, he, ↓reduceIte, stepMassOut] at *
        by_cases haK :
            a ∈ finiteTreeVertsLeft α β Ω ∩ inducedLeftLeaves α (iterRemoveLeaves α β Ω m)
        · exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr haK) _
        · rw [Set.indicator_of_mem (Set.mem_compl haK)]; exact ih_m
      · simp only [massPair, he, ↓reduceIte] at *
        exact stepMassIn_eq_zero_of_notMem (P := fun a ↦ Sum.inl a ∈
          activeVerts α β (iterRemoveLeaves α β Ω m)) hu_m ih_m
          fun x hx hxa _ ↦ (mem_activeVerts_inl_iff (α := α) (β := β)).mpr ⟨x, hx, hxa⟩
      · simp only [massPair, he, ↓reduceIte] at *
        exact stepMassIn_eq_zero_of_notMem (P := fun b ↦ Sum.inr b ∈
          activeVerts α β (iterRemoveLeaves α β Ω m)) hu_m ih_m
          fun x hx hxb _ ↦ (mem_activeVerts_inr_iff (α := α) (β := β)).mpr ⟨x, hx, hxb⟩
      · simp only [massPair, he, ↓reduceIte, stepMassOut] at *
        by_cases hbK :
            b ∈ finiteTreeVertsRight α β Ω ∩ inducedRightLeaves β (iterRemoveLeaves α β Ω m)
        · exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hbK) _
        · rw [Set.indicator_of_mem (Set.mem_compl hbK)]; exact ih_m
  refine ⟨hSA, hSB, hsum, fun v k hv_supp hv_J n hn ↦ ?_⟩
  have ⟨⟨v₀, ⟨_, _⟩, hv_uniq⟩, _, hexh⟩ :=
    (JRep hirr hfin).1 c hc_fin hc_tree (by rwa [← activeVerts_def])
  obtain ⟨_, hSk1⟩ := hexh v k hv_supp hv_J
  have hkill : ∀ u ∈ c.supp, u ≠ v → (match u with
      | .inl a => (massPair α β Ω cA cB n).1 a
      | .inr b => (massPair α β Ω cA cB n).2 b) = 0 := fun u hu_supp hne ↦ by
    have hne_tot : u ∉ totalJumpSet α β Ω := fun h ↦ hne <|
      (hv_uniq u ⟨hu_supp, h⟩).trans
        (hv_uniq v ⟨hv_supp, mem_totalJumpSet_iff.mpr ⟨k, hv_J⟩⟩).symm
    have hex_out : ∃ m, u ∉ activeVerts α β (iterRemoveLeaves α β Ω m) := by
      refine ⟨k + 1, fun h ↦ ?_⟩
      have hmem : u ∈ c.supp ∩ (Sum.inl '' inducedLeftVerts α (iterRemoveLeaves α β Ω (k + 1)) ∪
          Sum.inr '' inducedRightVerts β (iterRemoveLeaves α β Ω (k + 1))) := ⟨hu_supp, h⟩
      rw [hSk1] at hmem; exact hmem
    let m₁ := Nat.find hex_out
    have hm₁_pos : 1 ≤ m₁ := by
      by_contra h0
      have hm1_0 : m₁ = 0 := by omega
      have hu0 : u ∉ activeVerts α β Ω := by
        have hspec := Nat.find_spec hex_out
        change u ∉ activeVerts α β (iterRemoveLeaves α β Ω m₁) at hspec
        rwa [hm1_0, iterRemoveLeaves_zero] at hspec
      exact hu0 (mem_supp_subset_activeVerts hc_vert hu_supp)
    let j := m₁ - 1
    have hj_succ : j + 1 = m₁ := Nat.sub_add_cancel hm₁_pos
    have hu_j : u ∈ activeVerts α β (iterRemoveLeaves α β Ω j) := by
      by_contra hnot
      exact Nat.find_min hex_out (by omega : j < m₁) hnot
    have hu_j1 : u ∉ activeVerts α β (iterRemoveLeaves α β Ω (j + 1)) :=
      hj_succ.symm ▸ Nat.find_spec hex_out
    rw [activeVerts_iterRemoveLeaves_succ] at hu_j1
    have hu_rem : u ∈ removedLeaves α β Ω j := by
      by_contra hnot
      exact hu_j1 ⟨hu_j, fun hor ↦ hor.elim hnot fun hJ ↦
        hne_tot (mem_totalJumpSet_iff.mpr ⟨j, hJ⟩)⟩
    have hj_le : j + 1 ≤ k + 1 := by
      have : m₁ ≤ k + 1 := Nat.find_min' hex_out fun h ↦ by
        have hmem : u ∈ c.supp ∩ (Sum.inl '' inducedLeftVerts α (iterRemoveLeaves α β Ω (k + 1)) ∪
            Sum.inr '' inducedRightVerts β (iterRemoveLeaves α β Ω (k + 1))) := ⟨hu_supp, h⟩
        rw [hSk1] at hmem; exact hmem
      omega
    have hj1_zero : (match u with
        | .inl a => (massPair α β Ω cA cB (j + 1)).1 a
        | .inr b => (massPair α β Ω cA cB (j + 1)).2 b) = 0 := by
      rcases u with a | b <;> by_cases he : Even j
      · rw [removedLeaves_even he] at hu_rem; rcases hu_rem with ⟨a', ha', ha_eq⟩
        have ha'₁ := Sum.inl.inj ha_eq; subst ha'₁
        have hmemK : a' ∈ finiteTreeVertsLeft α β Ω ∩
            inducedLeftLeaves α (iterRemoveLeaves α β Ω j) := ⟨hSA_tree hu_supp, ha'⟩
        dsimp only; simp only [massPair, he, ↓reduceIte, stepMassOut]
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmemK)]
      · rw [removedLeaves_odd (Nat.not_even_iff_odd.mp he)] at hu_rem
        rcases hu_rem with ⟨_, _, h⟩; exact False.elim (Sum.inr_ne_inl h)
      · rw [removedLeaves_even he] at hu_rem
        rcases hu_rem with ⟨_, _, h⟩; exact False.elim (Sum.inl_ne_inr h)
      · rw [removedLeaves_odd (Nat.not_even_iff_odd.mp he)] at hu_rem
        rcases hu_rem with ⟨b', hb', hb_eq⟩; have hb'₁ := Sum.inr.inj hb_eq; subst hb'₁
        have hmemK : b' ∈ finiteTreeVertsRight α β Ω ∩
            inducedRightLeaves β (iterRemoveLeaves α β Ω j) := ⟨hSB_tree hu_supp, hb'⟩
        dsimp only; simp only [massPair, he, ↓reduceIte, stepMassOut]
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmemK)]
    exact hstay_zero u (j + 1) hj1_zero (hj_succ.symm ▸ Nat.find_spec hex_out) n (hj_le.trans hn)
  have hL0 : ∀ a ∈ SA, Sum.inl a ≠ v → (massPair α β Ω cA cB n).1 a = 0 :=
    fun a ha ↦ hkill (.inl a) ha
  have hR0 : ∀ b ∈ SB, Sum.inr b ≠ v → (massPair α β Ω cA cB n).2 b = 0 :=
    fun b hb ↦ hkill (.inr b) hb
  refine ⟨hL0, hR0, ?_⟩
  have hsum_n := hsum n
  rcases v with a₀ | b₀
  · have hR_sum0 := Finset.sum_eq_zero fun b hb ↦ hR0 b (hSB.mem_toFinset.mp hb) Sum.inr_ne_inl
    have hL_sum := Finset.sum_eq_single a₀
      (fun a ha hne ↦ hL0 a (hSA.mem_toFinset.mp ha) (fun h ↦ hne (Sum.inl.inj h)))
      (fun ha ↦ False.elim (ha (hSA.mem_toFinset.mpr hv_supp)))
    rwa [hR_sum0, add_zero, hL_sum] at hsum_n
  · have hL_sum0 := Finset.sum_eq_zero fun a ha ↦ hL0 a (hSA.mem_toFinset.mp ha) Sum.inl_ne_inr
    have hR_sum := Finset.sum_eq_single b₀
      (fun b hb hne ↦ hR0 b (hSB.mem_toFinset.mp hb) (fun h ↦ hne (Sum.inr.inj h)))
      (fun hb ↦ False.elim (hb (hSB.mem_toFinset.mpr hv_supp)))
    rwa [hL_sum0, zero_add, hR_sum] at hsum_n

/-- Once `n ≥ c.supp.ncard`, the mass at `v ∈ totalJumpSet α β Ω` equals the full component mass. -/
theorem massPair_at_mem_totalJumpSet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω)
    (cA cB : ℝ≥0∞) {v : AddCircle α ⊕ AddCircle β} (hv : v ∈ totalJumpSet α β Ω) :
    ∀ n ≥ ((inducedGraph α β Ω).connectedComponentMk v).supp.ncard,
      (match v with
        | .inl a => (massPair α β Ω cA cB n).1 a
        | .inr b => (massPair α β Ω cA cB n).2 b) =
        cA * (compLeftCount α β Ω v : ℝ≥0∞) + cB * (compRightCount α β Ω v : ℝ≥0∞) := by
  obtain ⟨k, hkJ⟩ := mem_totalJumpSet_iff.mp hv
  let c := (inducedGraph α β Ω).connectedComponentMk v
  have hc_ft := (JRep hirr hfin).2 v hv
  have hv_act : v ∈ activeVerts α β Ω := by
    rw [totalJumpSet_eq_union] at hv
    rcases hv with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact mem_activeVerts_inl_iff.mpr (totalJumpLeft_subset α β Ω ha)
    · exact mem_activeVerts_inr_iff.mpr (totalJumpRight_subset α β Ω hb)
  have ⟨_, _, hexh⟩ := (JRep hirr hfin).1 c hc_ft.1 hc_ft.2
    ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, by rwa [← activeVerts_def]⟩
  have hk1_le := (hexh v k SimpleGraph.ConnectedComponent.connectedComponentMk_mem hkJ).1
  obtain ⟨_, _, _, hspec⟩ := massPair_comp_invariant hα hβ hirr hfin cA cB hc_ft.1 hc_ft.2
    ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hv_act⟩
  intro n hn
  have hres := (hspec v k SimpleGraph.ConnectedComponent.connectedComponentMk_mem hkJ n
    (hk1_le.trans hn)).2.2
  rw [← compLeftCount_def, ← compRightCount_def] at hres
  rcases v with a | b <;> exact hres

/-- Liminf integral bound comparing total jump-set mass against `cA * m(A') + cB * m(B')`. -/
theorem lintegral_massPair_liminf_le {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hirr : Irrational (α / β)) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω)
    (cA cB : ℝ≥0∞) :
    (∫⁻ a in totalJumpLeft α β Ω,
        (cA * (compLeftCount α β Ω (.inl a) : ℝ≥0∞) +
          cB * (compRightCount α β Ω (.inl a) : ℝ≥0∞))) +
      (∫⁻ b in totalJumpRight α β Ω,
        (cA * (compLeftCount α β Ω (.inr b) : ℝ≥0∞) +
          cB * (compRightCount α β Ω (.inr b) : ℝ≥0∞))) ≤
      cA * volume (finiteTreeVertsLeft α β Ω) + cB * volume (finiteTreeVertsRight α β Ω) := by
  have hα : 0 < α := Fact.out; have hβ : 0 < β := Fact.out
  have hmeas := massPair_measurable hα hβ hirr hΩ hfin cA cB
  let FL : ℕ → AddCircle α → ℝ≥0∞ := fun N a ↦ ⨅ n : ℕ, (massPair α β Ω cA cB (N + n)).1 a
  let FR : ℕ → AddCircle β → ℝ≥0∞ := fun N b ↦ ⨅ n : ℕ, (massPair α β Ω cA cB (N + n)).2 b
  have hmFL : ∀ N, Measurable (FL N) := fun N ↦ Measurable.iInf fun n ↦ (hmeas (N + n)).1
  have hmFR : ∀ N, Measurable (FR N) := fun N ↦ Measurable.iInf fun n ↦ (hmeas (N + n)).2
  have hmonoL : Monotone FL := fun N M hNM a ↦ le_iInf fun n ↦
    iInf_le_of_le ((M - N) + n) (by rw [show N + ((M - N) + n) = M + n by omega])
  have hmonoR : Monotone FR := fun N M hNM b ↦ le_iInf fun n ↦
    iInf_le_of_le ((M - N) + n) (by rw [show N + ((M - N) + n) = M + n by omega])
  have hsup_le : (∫⁻ a, ⨆ N : ℕ, FL N a) + (∫⁻ b, ⨆ N : ℕ, FR N b) ≤
      cA * volume (finiteTreeVertsLeft α β Ω) + cB * volume (finiteTreeVertsRight α β Ω) := by
    rw [lintegral_iSup hmFL hmonoL, lintegral_iSup hmFR hmonoR, ENNReal.iSup_add]
    refine iSup_le fun N₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun N₂ ↦ ?_
    let N := max N₁ N₂
    have hL_le : ∫⁻ a, FL N₁ a ≤ ∫⁻ a, (massPair α β Ω cA cB N).1 a :=
      lintegral_mono fun a ↦ (hmonoL (le_max_left N₁ N₂) a).trans
        (by simpa using iInf_le (fun n ↦ (massPair α β Ω cA cB (N + n)).1 a) 0)
    have hR_le : ∫⁻ b, FR N₂ b ≤ ∫⁻ b, (massPair α β Ω cA cB N).2 b :=
      lintegral_mono fun b ↦ (hmonoR (le_max_right N₁ N₂) b).trans
        (by simpa using iInf_le (fun n ↦ (massPair α β Ω cA cB (N + n)).2 b) 0)
    exact (add_le_add hL_le hR_le).trans_eq (massPair_lintegral_eq hirr hΩ hfin cA cB N)
  have hL_ind : (totalJumpLeft α β Ω).indicator (fun a ↦
        cA * (compLeftCount α β Ω (.inl a) : ℝ≥0∞) +
          cB * (compRightCount α β Ω (.inl a) : ℝ≥0∞)) ≤
      fun a ↦ ⨆ N : ℕ, FL N a := fun a ↦ by
    by_cases ha : a ∈ totalJumpLeft α β Ω
    · rw [Set.indicator_of_mem ha]
      let N₀ := ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp.ncard
      exact le_iSup_of_le N₀ (le_iInf fun n ↦ (massPair_at_mem_totalJumpSet hα hβ hirr hfin cA cB
        (totalJumpSet_eq_union α β Ω ▸ Or.inl ⟨a, ha, rfl⟩) (N₀ + n) (by omega)).ge)
    · simp [Set.indicator_of_notMem ha]
  have hR_ind : (totalJumpRight α β Ω).indicator (fun b ↦
        cA * (compLeftCount α β Ω (.inr b) : ℝ≥0∞) +
          cB * (compRightCount α β Ω (.inr b) : ℝ≥0∞)) ≤
      fun b ↦ ⨆ N : ℕ, FR N b := fun b ↦ by
    by_cases hb : b ∈ totalJumpRight α β Ω
    · rw [Set.indicator_of_mem hb]
      let N₀ := ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp.ncard
      exact le_iSup_of_le N₀ (le_iInf fun n ↦ (massPair_at_mem_totalJumpSet hα hβ hirr hfin cA cB
        (totalJumpSet_eq_union α β Ω ▸ Or.inr ⟨b, hb, rfl⟩) (N₀ + n) (by omega)).ge)
    · simp [Set.indicator_of_notMem hb]
  rw [← lintegral_indicator (measurableSet_totalJumpLeft hα hβ hΩ),
    ← lintegral_indicator (measurableSet_totalJumpRight hα hβ hΩ)]
  exact (add_le_add (lintegral_mono hL_ind) (lintegral_mono hR_ind)).trans hsup_le

/-- Extended-nonnegative-real form of the tree representation bound: under rational independence
`Irrational (α / β)`, measurable `Ω ⊆ ℝ` with `FiniteDegrees α β Ω`, coprime `p, q`, and fiber
weight sums `p` and `q`, one has `q * (m(J_A) + m(J_B)) ≤ m(A')` and
`p * (m(J_A) + m(J_B)) ≤ m(B')`. -/
theorem TreeRep_ennreal {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω) {p q : ℕ}
    (hcop : Nat.Coprime p q) {w : ℝ → ℂ}
    (hwA : ∀ a ∈ inducedLeftVerts α Ω,
      (∑' y : {y ∈ Ω | (y : AddCircle α) = a}, w y.1) = (p : ℂ))
    (hwB : ∀ b ∈ inducedRightVerts β Ω,
      (∑' y : {y ∈ Ω | (y : AddCircle β) = b}, w y.1) = (q : ℂ)) :
    (q : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω)) ≤
        volume (finiteTreeVertsLeft α β Ω) ∧
      (p : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω)) ≤
        volume (finiteTreeVertsRight α β Ω) := by
  have hα : 0 < α := Fact.out; have hβ : 0 < β := Fact.out
  have hmJL := measurableSet_totalJumpLeft hα hβ hΩ
  have hmJR := measurableSet_totalJumpRight hα hβ hΩ
  have hside : ∀ {cA cB : ℝ≥0∞} {k : ℕ},
      (∀ v ∈ totalJumpSet α β Ω,
        (k : ℝ≥0∞) ≤ cA * (compLeftCount α β Ω v : ℝ≥0∞) +
          cB * (compRightCount α β Ω v : ℝ≥0∞)) →
      (k : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω)) ≤
        cA * volume (finiteTreeVertsLeft α β Ω) + cB * volume (finiteTreeVertsRight α β Ω) := by
    intro cA cB k hle
    rw [mul_add, ← setLIntegral_const (totalJumpLeft α β Ω) (k : ℝ≥0∞),
      ← setLIntegral_const (totalJumpRight α β Ω) (k : ℝ≥0∞)]
    exact (add_le_add
      (setLIntegral_mono_ae' hmJL (ae_of_all _ fun a ha ↦
        hle (.inl a) (totalJumpSet_eq_union α β Ω ▸ Or.inl ⟨a, ha, rfl⟩)))
      (setLIntegral_mono_ae' hmJR (ae_of_all _ fun b hb ↦
        hle (.inr b) (totalJumpSet_eq_union α β Ω ▸ Or.inr ⟨b, hb, rfl⟩)))).trans
      (lintegral_massPair_liminf_le hirr hΩ hfin cA cB)
  refine ⟨?_, ?_⟩
  · simpa using hside (cA := 1) (cB := 0) (k := q) fun v hv ↦ by
      simpa using (le_compCount_of_mem_totalJumpSet hirr hfin hcop hwA hwB hv).1
  · simpa using hside (cA := 0) (cB := 1) (k := p) fun v hv ↦ by
      simpa using (le_compCount_of_mem_totalJumpSet hirr hfin hcop hwA hwB hv).2

/-- Tree representation bound on the total jump measure: for `0 < α`, `0 < β` with
`Irrational (α / β)`, measurable `Ω ⊆ ℝ` with `FiniteDegrees α β Ω`, positive coprime `p, q`, and
fiber weight sums `p` and `q`, `m(totalJumpLeft) + m(totalJumpRight) ≤ min (α / q) (β / p)`. -/
theorem TreeRep {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) {w : ℝ → ℂ}
    (hwA : ∀ a ∈ inducedLeftVerts α Ω,
      (∑' y : {y ∈ Ω | (y : AddCircle α) = a}, w y.1) = (p : ℂ))
    (hwB : ∀ b ∈ inducedRightVerts β Ω,
      (∑' y : {y ∈ Ω | (y : AddCircle β) = b}, w y.1) = (q : ℂ)) :
    (volume (totalJumpLeft α β Ω)).toReal + (volume (totalJumpRight α β Ω)).toReal ≤
      min (α / (q : ℝ)) (β / (p : ℝ)) := by
  obtain ⟨hL_enn, hR_enn⟩ := TreeRep_ennreal hirr hΩ hfin hcop hwA hwB
  have hα : (0 : ℝ) < α := Fact.out; have hβ : (0 : ℝ) < β := Fact.out
  have h1 : (volume (totalJumpLeft α β Ω)).toReal + (volume (totalJumpRight α β Ω)).toReal ≤
      α / (q : ℝ) := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hL_enn.trans ((measure_mono (Set.subset_univ _)).trans_eq (AddCircle.measure_univ α)))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add (circle_subset_ne_top _)
      (circle_subset_ne_top _), ENNReal.toReal_ofReal hα.le] at hto
    exact (le_div_iff₀' (Nat.cast_pos.mpr hq)).mpr hto
  have h2 : (volume (totalJumpLeft α β Ω)).toReal + (volume (totalJumpRight α β Ω)).toReal ≤
      β / (p : ℝ) := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hR_enn.trans ((measure_mono (Set.subset_univ _)).trans_eq (AddCircle.measure_univ β)))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add (circle_subset_ne_top _)
      (circle_subset_ne_top _), ENNReal.toReal_ofReal hβ.le] at hto
    exact (le_div_iff₀' (Nat.cast_pos.mpr hp)).mpr hto
  exact le_min h1 h2

private lemma volume_stepLeft_eq_zero_of_eq_zero {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    {Ω : Set ℝ} {N : Set (AddCircle β)} (hN : volume N = 0) : volume (stepLeft α β Ω N) = 0 :=
  measure_mono_null (fun _ ha ↦ ha) (le_antisymm ((AddCircle.measure_coe_image_le (p := α) _).trans
    ((measure_mono_null Set.inter_subset_right
      (AddCircle.volume_preimage_coe_eq_zero_iff.mpr hN)).le)) bot_le)

private lemma volume_compReachLeft_sdiff_eq_zero {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    {Ω : Set ℝ} {JL₀ JL : Set (AddCircle α)} {JR₀ JR : Set (AddCircle β)}
    (hJL : volume (JL \ JL₀) = 0) (hJR : volume (JR \ JR₀) = 0) :
    volume (compReachLeft α β Ω JL JR \ compReachLeft α β Ω JL₀ JR₀) = 0 := by
  have hstep_sdiff : ∀ {γ δ : ℝ} [Fact (0 < γ)] [Fact (0 < δ)] {T₀ T : Set (AddCircle δ)},
      volume (T \ T₀) = 0 → volume (stepLeft γ δ Ω T \ stepLeft γ δ Ω T₀) = 0 := by
    intro γ δ _ _ T₀ T hT
    refine measure_mono_null (fun a ⟨ha, ha₀⟩ ↦ ?_) (volume_stepLeft_eq_zero_of_eq_zero (Ω := Ω) hT)
    obtain ⟨x, ⟨hxΩ, hxT⟩, hxa⟩ := ha
    exact ⟨x, ⟨hxΩ, hxT, fun hx₀ ↦ ha₀ ⟨x, ⟨hxΩ, hx₀⟩, hxa⟩⟩, hxa⟩
  have hiter_sdiff : ∀ n {S₀ S : Set (AddCircle α)}, volume (S \ S₀) = 0 →
      volume ((stepLeft α β Ω ∘ stepRight α β Ω)^[n] S \
        (stepLeft α β Ω ∘ stepRight α β Ω)^[n] S₀) = 0 := fun n S₀ S hS ↦ by
    induction n with
    | zero => exact hS
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.comp_apply,
        Function.comp_apply]
      exact hstep_sdiff (hstep_sdiff (γ := β) (δ := α) ih)
  have hunion_sub : compReachLeft α β Ω JL JR \ compReachLeft α β Ω JL₀ JR₀ ⊆
      ⋃ n : ℕ, ((stepLeft α β Ω ∘ stepRight α β Ω)^[n] JL \
          (stepLeft α β Ω ∘ stepRight α β Ω)^[n] JL₀) ∪
        ((stepLeft α β Ω ∘ stepRight α β Ω)^[n] (stepLeft α β Ω JR) \
          (stepLeft α β Ω ∘ stepRight α β Ω)^[n] (stepLeft α β Ω JR₀)) := fun a ⟨ha, ha₀⟩ ↦ by
    obtain ⟨n, hn1 | hn2⟩ := Set.mem_iUnion.mp ha
    · exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hn1, fun h ↦ ha₀ (Set.mem_iUnion.mpr ⟨n, Or.inl h⟩)⟩⟩
    · exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hn2, fun h ↦ ha₀ (Set.mem_iUnion.mpr ⟨n, Or.inr h⟩)⟩⟩
  exact measure_mono_null hunion_sub (measure_iUnion_null fun n ↦
    measure_union_null (hiter_sdiff n hJL) (hiter_sdiff n (hstep_sdiff hJR)))

/-- Null preservation under component reachability: if `0 < α`, `0 < β`, `Irrational (α / β)`,
`Ω ⊆ ℝ` is Borel measurable with `FiniteDegrees α β Ω`, and `JL₀ ⊆ totalJumpLeft α β Ω` and
`JR₀ ⊆ totalJumpRight α β Ω` have null complements, then the subsets `V₀A ⊆ inducedLeftVerts α Ω`
and `V₀B ⊆ inducedRightVerts β Ω` of vertices whose connected component in `inducedGraph α β Ω`
intersects `Sum.inl '' JL₀ ∪ Sum.inr '' JR₀` are null-measurable subsets of
`finiteTreeVertsLeft α β Ω` and `finiteTreeVertsRight α β Ω` with null complements. -/
theorem Jnull {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω)
    {JL₀ : Set (AddCircle α)} {JR₀ : Set (AddCircle β)}
    (hJL₀_sub : JL₀ ⊆ totalJumpLeft α β Ω) (hJR₀_sub : JR₀ ⊆ totalJumpRight α β Ω)
    (hJL₀_null : volume (totalJumpLeft α β Ω \ JL₀) = 0)
    (hJR₀_null : volume (totalJumpRight α β Ω \ JR₀) = 0) :
    let V₀A : Set (AddCircle α) := {a ∈ inducedLeftVerts α Ω |
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp,
        v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀}
    let V₀B : Set (AddCircle β) := {b ∈ inducedRightVerts β Ω |
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp,
        v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀}
    NullMeasurableSet V₀A volume ∧ NullMeasurableSet V₀B volume ∧
      V₀A ⊆ finiteTreeVertsLeft α β Ω ∧ V₀B ⊆ finiteTreeVertsRight α β Ω ∧
      volume (finiteTreeVertsLeft α β Ω \ V₀A) = 0 ∧
      volume (finiteTreeVertsRight α β Ω \ V₀B) = 0 := by
  have hα : 0 < α := Fact.out; have hβ : 0 < β := Fact.out
  have ⟨hmA', hmB'⟩ := mesAtag hα hβ hirr hΩ hfin
  have hsub_tot : Sum.inl '' JL₀ ∪ Sum.inr '' JR₀ ⊆ totalJumpSet α β Ω := by
    rw [totalJumpSet_eq_union]
    exact Set.union_subset_union (Set.image_mono hJL₀_sub) (Set.image_mono hJR₀_sub)
  have hsubA : compReachLeft α β Ω JL₀ JR₀ ⊆ finiteTreeVertsLeft α β Ω := fun a ha ↦
    let ⟨v, hv_s, hv_m⟩ := mem_compReachLeft_iff.mp ha
    (finiteTreeVertsLeft_eq_compReachLeft hirr hfin) ▸
      mem_compReachLeft_iff.mpr ⟨v, hv_s, totalJumpSet_eq_union α β Ω ▸ hsub_tot hv_m⟩
  have hsubB : compReachRight α β Ω JL₀ JR₀ ⊆ finiteTreeVertsRight α β Ω := fun b hb ↦
    let ⟨v, hv_s, hv_m⟩ := mem_compReachRight_iff.mp hb
    (finiteTreeVertsRight_eq_compReachRight hirr hfin) ▸
      mem_compReachRight_iff.mpr ⟨v, hv_s, totalJumpSet_eq_union α β Ω ▸ hsub_tot hv_m⟩
  have heqA : {a ∈ inducedLeftVerts α Ω |
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp,
        v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀} = compReachLeft α β Ω JL₀ JR₀ := by
    ext a; rw [mem_compReachLeft_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hsubA (mem_compReachLeft_iff.mpr h)).1, h⟩⟩
  have heqB : {b ∈ inducedRightVerts β Ω |
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp,
        v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀} = compReachRight α β Ω JL₀ JR₀ := by
    ext b; rw [mem_compReachRight_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hsubB (mem_compReachRight_iff.mpr h)).1, h⟩⟩
  have hnA : volume (finiteTreeVertsLeft α β Ω \ compReachLeft α β Ω JL₀ JR₀) = 0 := by
    rw [finiteTreeVertsLeft_eq_compReachLeft hirr hfin]
    exact volume_compReachLeft_sdiff_eq_zero hJL₀_null hJR₀_null
  have hnB : volume (finiteTreeVertsRight α β Ω \ compReachRight α β Ω JL₀ JR₀) = 0 := by
    rw [finiteTreeVertsRight_eq_compReachRight hirr hfin]
    exact volume_compReachLeft_sdiff_eq_zero (α := β) (β := α) hJR₀_null hJL₀_null
  exact ⟨heqA ▸ Set.sdiff_sdiff_cancel_left hsubA ▸
      hmA'.nullMeasurableSet.diff (NullMeasurableSet.of_null hnA),
    heqB ▸ Set.sdiff_sdiff_cancel_left hsubB ▸
      hmB'.nullMeasurableSet.diff (NullMeasurableSet.of_null hnB),
    heqA ▸ hsubA, heqB ▸ hsubB, heqA ▸ hnA, heqB ▸ hnB⟩

/-- Full measure of `A'` in `A` is equivalent to full measure of `B'` in `B`. -/
theorem volume_finiteTreeVertsLeft_eq_iff_right {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    {Ω : Set ℝ} :
    volume (inducedLeftVerts α Ω \ finiteTreeVertsLeft α β Ω) = 0 ↔
      volume (inducedRightVerts β Ω \ finiteTreeVertsRight α β Ω) = 0 := by
  have hsubR : inducedRightVerts β Ω \ finiteTreeVertsRight α β Ω ⊆
      stepRight α β Ω (inducedLeftVerts α Ω \ finiteTreeVertsLeft α β Ω) := by
    rintro b ⟨⟨x, hxΩ, rfl⟩, hb_not⟩
    refine ⟨x, ⟨hxΩ, ⟨x, hxΩ, rfl⟩, fun ha' ↦ hb_not ⟨⟨x, hxΩ, rfl⟩, ?_⟩⟩, rfl⟩
    exact (SimpleGraph.ConnectedComponent.sound ((inducedGraph_adj_inl_inr α β Ω _ _).mpr
      ⟨x, hxΩ, rfl, rfl⟩).symm.reachable) ▸ ha'.2
  have hsubL : inducedLeftVerts α Ω \ finiteTreeVertsLeft α β Ω ⊆
      stepLeft α β Ω (inducedRightVerts β Ω \ finiteTreeVertsRight α β Ω) := by
    rintro a ⟨⟨x, hxΩ, rfl⟩, ha_not⟩
    refine ⟨x, ⟨hxΩ, ⟨x, hxΩ, rfl⟩, fun hb' ↦ ha_not ⟨⟨x, hxΩ, rfl⟩, ?_⟩⟩, rfl⟩
    exact (SimpleGraph.ConnectedComponent.sound ((inducedGraph_adj_inl_inr α β Ω _ _).mpr
      ⟨x, hxΩ, rfl, rfl⟩).reachable) ▸ hb'.2
  exact ⟨fun h ↦ measure_mono_null hsubR (volume_stepLeft_eq_zero_of_eq_zero (α := β) (β := α) h),
    fun h ↦ measure_mono_null hsubL (volume_stepLeft_eq_zero_of_eq_zero h)⟩

end TreeRepresentation

end Papers.arxiv_2211_16058
