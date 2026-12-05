module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dixon, "Basic Elements of Logical
   Graphs", arXiv:2208.03194, https://arxiv.org/abs/2208.03194. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03194.MILL
public import Papers.arxiv_2208_03194.Operations

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint

/-!
# Translating MILL Formulas to Logical Graphs and Conclusion-Clique Decomposition

Formalizes the formula-to-graph translation (Equations (14)–(17), `paper.md:347-350`),
the Section 1 Equation (4) graphical collapse (`paper.md:19-24`), and Section 6's
conclusion-clique decomposition and round-trip theorem (Equations (18)–(21), `paper.md:355-375`)
on strongly well-formed (`IsStrongLogicalGraph`) graphs from Lucas Dixon, "Basic Elements of
Logical Graphs" (`arXiv:2208.03194`).

## Main definitions

- `toGraph`: translation `⟦·⟧_G : Formula L → LabelledGraph V L` (`paper.md:347-350`).
- `LabelledGraph.sameAssumptions`: equivalence relation on conclusions sharing the same direct
  incoming edges.
- `LabelledGraph.conclusionCliques`: partition `R_G` of `C_G` into conclusion cliques
  (`paper.md:361,382`).
- `toFormulaClique`: Section 6's recursive conclusion-clique translation `⟦·⟧_F`
  (`paper.md:367-368`).

## Main results

- `toGraph_isLogicalGraph`: every MILL formula translates to a logical graph.
- `intro_eq4_toGraph_alphaEquiv`: the four interderivable formulas of Equation (4)
  (`paper.md:19-24`) translate to vertex alpha-equivalent logical graphs.
- `strongWF_conclusions_disjoint_or_sameAssumptions`: on any `IsStrongLogicalGraph`, two
  conclusions have either identical assumptions or disjoint full assumption graphs (`paper.md:355`).
- `strongWF_clique_decomposition`: Equation (18) (`paper.md:357-361`) on `IsStrongLogicalGraph`.
- `toGraph_toFormulaClique`: Equation (21) (`paper.md:375`) on `IsStrongLogicalGraph`.
-/

namespace Papers.arxiv_2208_03194

public section

universe u v

/-! ### Equations (14)–(17): Formula-to-Graph Translation `⟦·⟧_G` -/

/-- Section 6, Equations (14)–(17) (`paper.md:347-350`): translates a MILL formula into a
labelled directed graph over any `VertexNameSpace V`. -/
public noncomputable def toGraph {V : Type u} {L : Type v} [VertexNameSpace V] :
    Formula L → LabelledGraph V L
  | .atom l => LabelledGraph.singleton l
  | .one => LabelledGraph.empty
  | .tensor A B => (toGraph A).add (toGraph B)
  | .lolli A B => (toGraph A).implies (toGraph B)

@[simp]
public theorem toGraph_atom {V : Type u} {L : Type v} [VertexNameSpace V] (l : L) :
    toGraph (V := V) (.atom l) = LabelledGraph.singleton l := by rfl

@[simp]
public theorem toGraph_one {V : Type u} {L : Type v} [VertexNameSpace V] :
    toGraph (V := V) (.one : Formula L) = LabelledGraph.empty := by rfl

@[simp]
public theorem toGraph_tensor {V : Type u} {L : Type v} [VertexNameSpace V] (A B : Formula L) :
    toGraph (V := V) (.tensor A B) = (toGraph A).add (toGraph B) := by rfl

@[simp]
public theorem toGraph_lolli {V : Type u} {L : Type v} [VertexNameSpace V] (A B : Formula L) :
    toGraph (V := V) (.lolli A B) = (toGraph A).implies (toGraph B) := by rfl

/-- Every MILL formula translates via `toGraph` into a logical graph (strict and well-formed). -/
public theorem toGraph_isLogicalGraph {V : Type u} {L : Type v} [VertexNameSpace V]
    (F : Formula L) : (toGraph (V := V) F).IsLogicalGraph := by
  induction F with
  | atom l => exact (LabelledGraph.singleton_isStrongLogicalGraph l).isLogicalGraph
  | one => exact LabelledGraph.empty_isStrongLogicalGraph.isLogicalGraph
  | tensor A B ihA ihB => exact LabelledGraph.add_isLogicalGraph ihA ihB
  | lolli A B ihA ihB => exact LabelledGraph.implies_isLogicalGraph ihA ihB

/-- Every translated MILL formula is strict (acyclic). -/
public theorem toGraph_isStrict {V : Type u} {L : Type v} [VertexNameSpace V]
    (F : Formula L) : (toGraph (V := V) F).IsStrict :=
  (LabelledGraph.isLogicalGraph_iff.mp (toGraph_isLogicalGraph F)).1

/-- The vertex set of `toGraph F` is nonempty iff `F` contains at least one atom. -/
public theorem toGraph_verts_nonempty_iff {V : Type u} {L : Type v} [VertexNameSpace V]
    (F : Formula L) : (toGraph (V := V) F).verts.Nonempty ↔ F.hasAtom = true := by
  induction F with
  | atom l =>
      simp only [toGraph_atom, LabelledGraph.singleton_verts, Finset.singleton_nonempty,
        Formula.hasAtom_atom]
  | one =>
      simp only [toGraph_one, LabelledGraph.empty_verts, Finset.not_nonempty_empty,
        Formula.hasAtom_one, Bool.false_eq_true]
  | tensor A B ihA ihB =>
      simp only [toGraph_tensor, Formula.hasAtom_tensor, Bool.or_eq_true, ← ihA, ← ihB]
      constructor
      · rintro ⟨y, hy⟩
        rw [LabelledGraph.mem_add_verts] at hy
        rcases hy with ⟨u, hu, _⟩ | ⟨w, hw, _⟩
        · exact Or.inl ⟨u, hu⟩
        · exact Or.inr ⟨w, hw⟩
      · rintro (⟨u, hu⟩ | ⟨w, hw⟩)
        · exact ⟨VertexNameSpace.inl u, LabelledGraph.mem_add_verts.mpr (Or.inl ⟨u, hu, rfl⟩)⟩
        · exact ⟨VertexNameSpace.inr w, LabelledGraph.mem_add_verts.mpr (Or.inr ⟨w, hw, rfl⟩)⟩
  | lolli A B ihA ihB =>
      simp only [toGraph_lolli, Formula.hasAtom_lolli, Bool.or_eq_true, ← ihA, ← ihB,
        LabelledGraph.implies_verts]
      constructor
      · rintro ⟨y, hy⟩
        rw [LabelledGraph.mem_add_verts] at hy
        rcases hy with ⟨u, hu, _⟩ | ⟨w, hw, _⟩
        · exact Or.inl ⟨u, hu⟩
        · exact Or.inr ⟨w, hw⟩
      · rintro (⟨u, hu⟩ | ⟨w, hw⟩)
        · exact ⟨VertexNameSpace.inl u, LabelledGraph.mem_add_verts.mpr (Or.inl ⟨u, hu, rfl⟩)⟩
        · exact ⟨VertexNameSpace.inr w, LabelledGraph.mem_add_verts.mpr (Or.inr ⟨w, hw, rfl⟩)⟩

/-- If `F` has no atoms, `toGraph F = empty`. -/
public theorem toGraph_eq_empty_of_hasAtom_false {V : Type u} {L : Type v} [VertexNameSpace V]
    {F : Formula L} (h : F.hasAtom = false) : toGraph (V := V) F = LabelledGraph.empty := by
  have hempty : (toGraph (V := V) F).verts = ∅ := by
    by_contra hne
    have hne' := (toGraph_verts_nonempty_iff (V := V) F).mp (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [h] at hne'
    cases hne'
  apply LabelledGraph.ext_label_edges
  · funext x
    rw [LabelledGraph.empty_label]
    apply LabelledGraph.label_eq_none_of_notMem
    rw [hempty]
    exact Finset.notMem_empty x
  · ext x y
    simp only [LabelledGraph.empty_adj, iff_false]
    intro hadj
    have hx := ((toGraph (V := V) F).edges_mem hadj).1
    rw [hempty] at hx
    exact Finset.notMem_empty x hx

/-- If `F` has at least one atom, `(toGraph F).conclusions` is nonempty. -/
public theorem toGraph_conclusions_nonempty {V : Type u} {L : Type v} [VertexNameSpace V]
    {F : Formula L} (h : F.hasAtom = true) : (toGraph (V := V) F).conclusions.Nonempty :=
  (toGraph_isStrict F).conclusions_nonempty ((toGraph_verts_nonempty_iff F).mpr h)

/-- `toGraph` translates `ValidUnit` formulas identically (up to alpha-equivalence) to their
unit-stripped form `F.stripOne`. -/
public theorem toGraph_stripOne_isAlphaEquiv {V : Type u} {L : Type v} [VertexNameSpace V]
    {F : Formula L} (hV : F.ValidUnit) :
    IsAlphaEquiv (toGraph (V := V) F) (toGraph (V := V) F.stripOne) := by
  induction F with
  | atom l => exact .refl _
  | one => exact .refl _
  | tensor A B ihA ihB =>
      cases hAa : A.hasAtom <;> cases hAb : B.hasAtom
      · rw [Formula.stripOne_tensor_ff hAa hAb, toGraph_tensor, toGraph_one,
          toGraph_eq_empty_of_hasAtom_false hAa, toGraph_eq_empty_of_hasAtom_false hAb]
        exact LabelledGraph.eq9_empty_add LabelledGraph.empty
      · rw [Formula.stripOne_tensor_ft hAa hAb, toGraph_tensor,
          toGraph_eq_empty_of_hasAtom_false hAa]
        exact (LabelledGraph.eq9_empty_add (toGraph B)).trans (ihB hV.2)
      · rw [Formula.stripOne_tensor_tf hAa hAb, toGraph_tensor,
          toGraph_eq_empty_of_hasAtom_false hAb]
        exact (LabelledGraph.add_empty (toGraph A)).trans (ihA hV.1)
      · rw [Formula.stripOne_tensor_tt hAa hAb, toGraph_tensor, toGraph_tensor]
        exact LabelledGraph.add_congr (ihA hV.1) (ihB hV.2)
  | lolli A B ihA ihB =>
      cases hAa : A.hasAtom <;> cases hAb : B.hasAtom
      · rw [Formula.stripOne_lolli_ff hAa hAb, toGraph_lolli, toGraph_one,
          toGraph_eq_empty_of_hasAtom_false hAa, toGraph_eq_empty_of_hasAtom_false hAb]
        exact LabelledGraph.empty_implies LabelledGraph.empty
      · rw [Formula.stripOne_lolli_ft hAa hAb, toGraph_lolli,
          toGraph_eq_empty_of_hasAtom_false hAa]
        exact (LabelledGraph.empty_implies (toGraph B)).trans (ihB hV.2.1)
      · exact absurd (hV.2.2 hAa) (by rw [hAb]; decide)
      · rw [Formula.stripOne_lolli_tt hAa hAb, toGraph_lolli, toGraph_lolli]
        exact LabelledGraph.implies_congr (ihA hV.1) (ihB hV.2.1)

/-- `toGraph` absorbs commutativity of `⊗`. -/
public theorem toGraph_tensor_comm {V : Type u} {L : Type v} [VertexNameSpace V]
    (A B : Formula L) :
    IsAlphaEquiv (toGraph (V := V) (.tensor A B)) (toGraph (V := V) (.tensor B A)) :=
  LabelledGraph.eq10_add_comm (toGraph A) (toGraph B)

/-- `toGraph` absorbs associativity of `⊗`. -/
public theorem toGraph_tensor_assoc {V : Type u} {L : Type v} [VertexNameSpace V]
    (A B C : Formula L) :
    IsAlphaEquiv (toGraph (V := V) (.tensor (.tensor A B) C))
      (toGraph (V := V) (.tensor A (.tensor B C))) :=
  LabelledGraph.eq11_add_assoc (toGraph A) (toGraph B) (toGraph C)

/-- `toGraph` absorbs currying `(A ⊗ B) ⊸ C ≃ A ⊸ (B ⊸ C)` whenever `C` contains an atom. -/
public theorem toGraph_curry {V : Type u} {L : Type v} [VertexNameSpace V]
    (A B : Formula L) {C : Formula L} (hC : C.hasAtom = true) :
    IsAlphaEquiv (toGraph (V := V) (.lolli (.tensor A B) C))
      (toGraph (V := V) (.lolli A (.lolli B C))) :=
  LabelledGraph.implies_assoc_curry (toGraph_conclusions_nonempty hC)

/-- Section 1, Equation (4) (`paper.md:19-24,37-39`): all four interderivable formulas
`(p₁ ⊗ p₂) ⊸ q`, `(p₂ ⊗ p₁) ⊸ q`, `p₂ ⊸ (p₁ ⊸ q)`, and `p₁ ⊸ (p₂ ⊸ q)` collapse to the
same logical graph up to vertex alpha-equivalence whenever `q` contains an atom. -/
public theorem intro_eq4_toGraph_alphaEquiv {V : Type u} {L : Type v} [VertexNameSpace V]
    (p₁ p₂ : Formula L) {q : Formula L} (hq : q.hasAtom = true) :
    IsAlphaEquiv (toGraph (V := V) (.lolli (.tensor p₁ p₂) q))
      (toGraph (V := V) (.lolli (.tensor p₂ p₁) q)) ∧
    IsAlphaEquiv (toGraph (V := V) (.lolli (.tensor p₂ p₁) q))
      (toGraph (V := V) (.lolli p₂ (.lolli p₁ q))) ∧
    IsAlphaEquiv (toGraph (V := V) (.lolli p₂ (.lolli p₁ q)))
      (toGraph (V := V) (.lolli p₁ (.lolli p₂ q))) := by
  have h12 : IsAlphaEquiv (toGraph (V := V) (.lolli (.tensor p₁ p₂) q))
      (toGraph (V := V) (.lolli (.tensor p₂ p₁) q)) :=
    LabelledGraph.implies_congr (toGraph_tensor_comm p₁ p₂) (.refl _)
  have h23 := toGraph_curry (V := V) p₂ p₁ hq
  have h14 := toGraph_curry (V := V) p₁ p₂ hq
  exact ⟨h12, h23, h23.symm.trans (h12.symm.trans h14)⟩

/-! ### Section 6: Conclusion-Clique Decomposition on `IsStrongLogicalGraph` -/

namespace LabelledGraph

variable {V : Type u} {L : Type v}

/-- Two vertices share the same direct assumptions in `G`. -/
public def sameAssumptions (G : LabelledGraph V L) (v w : V) : Prop :=
  ∀ u, G.edges.Adj u v ↔ G.edges.Adj u w

/-- Two vertices with the same direct assumptions have identical full assumption graphs. -/
public theorem fullAssumptionGraph_eq_of_sameAssumptions {G : LabelledGraph V L} {v₁ v₂ : V}
    (h : G.sameAssumptions v₁ v₂) :
    G.fullAssumptionGraph v₁ = G.fullAssumptionGraph v₂ := by
  have hset : ∀ u, Relation.TransGen G.edges.Adj u v₁ ↔ Relation.TransGen G.edges.Adj u v₂ := by
    intro u
    constructor
    · intro hu
      cases hu with
      | single h1 => exact .single ((h u).mp h1)
      | tail h1 h2 => exact h1.tail ((h _).mp h2)
    · intro hu
      cases hu with
      | single h1 => exact .single ((h u).mpr h1)
      | tail h1 h2 => exact h1.tail ((h _).mpr h2)
  have hverts : ∀ u, u ∈ (G.fullAssumptionGraph v₁).verts ↔
      u ∈ (G.fullAssumptionGraph v₂).verts := by
    intro u
    rw [mem_fullAssumptionGraph_verts, mem_fullAssumptionGraph_verts, hset u]
  apply ext_label_edges
  · funext u
    by_cases hu : u ∈ (G.fullAssumptionGraph v₁).verts
    · rw [fullAssumptionGraph_label_of_mem hu, fullAssumptionGraph_label_of_mem ((hverts u).mp hu)]
    · rw [label_eq_none_of_notMem hu, label_eq_none_of_notMem (mt (hverts u).mpr hu)]
  · ext x y
    rw [fullAssumptionGraph_adj, fullAssumptionGraph_adj, hverts x, hverts y]

/-- Section 6 key structural theorem (`paper.md:355`, under `IsStrongLogicalGraph`): in any
strongly well-formed logical graph, any two conclusions `v₁, v₂ ∈ C_G` either share the exact
same direct assumptions (hence identical full assumption graphs `A(G, v₁) = A(G, v₂)`) or have
completely disjoint full assumption graphs. -/
public theorem strongWF_conclusions_disjoint_or_sameAssumptions {G : LabelledGraph V L}
    (hG : G.IsStrongLogicalGraph) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ G.conclusions) (hv₂ : v₂ ∈ G.conclusions) :
    G.sameAssumptions v₁ v₂ ∨
      Disjoint (G.fullAssumptionGraph v₁).verts (G.fullAssumptionGraph v₂).verts := by
  have hstrict := (isStrongLogicalGraph_iff.mp hG).1
  have hwf := isWellFormed_iff.mp (isStrongWellFormed_iff.mp (isStrongLogicalGraph_iff.mp hG).2).1
  have hinwf :=
    isInWellFormed_iff.mp (isStrongWellFormed_iff.mp (isStrongLogicalGraph_iff.mp hG).2).2
  by_cases hsame : G.sameAssumptions v₁ v₂
  · exact Or.inl hsame
  · right
    rw [Finset.disjoint_left]
    intro w₀ hw₁ hw₂
    -- Among all vertices reaching both `v₁` and `v₂`, pick one maximal in `TransGen G.edges.Adj`
    -- (i.e., minimal in the well-founded reverse relation `fun y x => G.edges.Adj x y`).
    have hwf_rev := hstrict.wellFounded_revAdj
    have hP : ∃ w, Relation.TransGen G.edges.Adj w v₁ ∧ Relation.TransGen G.edges.Adj w v₂ :=
      ⟨w₀, (mem_fullAssumptionGraph_verts.mp hw₁).2, (mem_fullAssumptionGraph_verts.mp hw₂).2⟩
    let S : Set V := {w | Relation.TransGen G.edges.Adj w v₁ ∧ Relation.TransGen G.edges.Adj w v₂}
    have hS : S.Nonempty := hP
    let w := hwf_rev.min S hS
    have hw_mem : w ∈ S := hwf_rev.min_mem S hS
    have hw_max : ∀ y, G.edges.Adj w y → y ∉ S := fun y hwy hy => hwf_rev.not_lt_min S hy hwy
    rcases hw_mem with ⟨hwv₁, hwv₂⟩
    have hv₁_no : ∀ z, ¬ G.edges.Adj v₁ z := (isConclusion_iff.mp (mem_conclusions.mp hv₁)).2
    have hv₂_no : ∀ z, ¬ G.edges.Adj v₂ z := (isConclusion_iff.mp (mem_conclusions.mp hv₂)).2
    -- Extract first steps `w → y₁ →* v₁` and `w → y₂ →* v₂`
    have hstep₁ : ∃ y₁, G.edges.Adj w y₁ ∧ Relation.ReflTransGen G.edges.Adj y₁ v₁ := by
      cases hwv₁ using Relation.TransGen.head_induction_on with
      | single h => exact ⟨v₁, h, .refl⟩
      | head h1 h2 => exact ⟨_, h1, h2.to_reflTransGen⟩
    have hstep₂ : ∃ y₂, G.edges.Adj w y₂ ∧ Relation.ReflTransGen G.edges.Adj y₂ v₂ := by
      cases hwv₂ using Relation.TransGen.head_induction_on with
      | single h => exact ⟨v₂, h, .refl⟩
      | head h1 h2 => exact ⟨_, h1, h2.to_reflTransGen⟩
    obtain ⟨y₁, hwy₁, hy₁v₁⟩ := hstep₁
    obtain ⟨y₂, hwy₂, hy₂v₂⟩ := hstep₂
    have hout : ∀ z, G.edges.Adj y₁ z ↔ G.edges.Adj y₂ z := hwf w y₁ y₂ hwy₁ hwy₂
    by_cases hy₁_out : ∃ z, G.edges.Adj y₁ z
    · -- `y₁` has an outgoing edge, so `y₁ ≠ v₁` and `y₂ ≠ v₂`; hence `y₁ ∈ S`, contradicting max!
      have hy₁_ne : y₁ ≠ v₁ := by
        rintro rfl
        obtain ⟨z, hz⟩ := hy₁_out
        exact hv₁_no z hz
      have hy₂_ne : y₂ ≠ v₂ := by
        rintro rfl
        obtain ⟨z, hz⟩ := hy₁_out
        exact hv₂_no z ((hout z).mp hz)
      have hy₁v₁_tr : Relation.TransGen G.edges.Adj y₁ v₁ := by
        cases hy₁v₁ using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim (hy₁_ne rfl)
        | head hab hbv => exact Relation.TransGen.head' hab hbv
      have hy₂v₂_tr : Relation.TransGen G.edges.Adj y₂ v₂ := by
        cases hy₂v₂ using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim (hy₂_ne rfl)
        | head hab hbv => exact Relation.TransGen.head' hab hbv
      have hy₁v₂_tr : Relation.TransGen G.edges.Adj y₁ v₂ := by
        cases hy₂v₂_tr using Relation.TransGen.head_induction_on with
        | single h => exact .single ((hout v₂).mpr h)
        | head h1 h2 => exact .head ((hout _).mpr h1) h2
      exact hw_max y₁ hwy₁ ⟨hy₁v₁_tr, hy₁v₂_tr⟩
    · -- Neither `y₁` nor `y₂` has outgoing edges, so `y₁ = v₁` and `y₂ = v₂`
      push Not at hy₁_out
      have hy₁_eq : y₁ = v₁ := by
        cases hy₁v₁ using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hab _ => exact False.elim (hy₁_out _ hab)
      have hy₂_eq : y₂ = v₂ := by
        cases hy₂v₂ using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hab _ => exact False.elim (hy₁_out _ ((hout _).mpr hab))
      subst y₁; subst y₂
      apply hsame
      intro u
      constructor
      · intro huv₁
        exact (hinwf v₁ w u hwy₁ huv₁ v₂).mp hwy₂
      · intro huv₂
        exact (hinwf v₂ w u hwy₂ huv₂ v₁).mp hwy₁

/-- Finite list of conclusion cliques `R_G`: partitions `G.conclusions` into nonempty pairwise
disjoint `Finset V` classes of vertices sharing identical direct assumptions
(`paper.md:361,382`). -/
public noncomputable def conclusionCliques (G : LabelledGraph V L) : List (Finset V) := by
  classical
  let classOf : V → Finset V := fun v => G.conclusions.filter (fun w => G.sameAssumptions v w)
  exact (G.conclusions.image classOf).toList

/-- Every clique in `G.conclusionCliques` is a nonempty subset of `G.conclusions`, all its
elements share the same direct assumptions, and the cliques partition `G.conclusions`. -/
public theorem conclusionCliques_spec (G : LabelledGraph V L) :
    (G.conclusionCliques).Nodup ∧
    (∀ K ∈ G.conclusionCliques, K.Nonempty ∧ K ⊆ G.conclusions ∧
      ∀ v ∈ K, ∀ w ∈ K, G.sameAssumptions v w) ∧
    (∀ K₁ ∈ G.conclusionCliques, ∀ K₂ ∈ G.conclusionCliques, K₁ ≠ K₂ → Disjoint K₁ K₂) ∧
    (∀ v ∈ G.conclusions, ∃ K ∈ G.conclusionCliques, v ∈ K) := by
  classical
  let classOf : V → Finset V := fun v => G.conclusions.filter (fun w => G.sameAssumptions v w)
  have hmem_cl : ∀ K, K ∈ G.conclusionCliques ↔ ∃ v ∈ G.conclusions, classOf v = K := by
    intro K
    simp only [conclusionCliques, Finset.mem_toList, Finset.mem_image, classOf]
  refine ⟨Finset.nodup_toList _, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨v, hv, rfl⟩ := (hmem_cl K).mp hK
    refine ⟨⟨v, Finset.mem_filter.mpr ⟨hv, fun _ => Iff.rfl⟩⟩,
      fun w hw => (Finset.mem_filter.mp hw).1, ?_⟩
    intro a ha b hb u
    have hva := (Finset.mem_filter.mp ha).2 u
    have hvb := (Finset.mem_filter.mp hb).2 u
    exact hva.symm.trans hvb
  · intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨v₁, hv₁, rfl⟩ := (hmem_cl K₁).mp hK₁
    obtain ⟨v₂, hv₂, rfl⟩ := (hmem_cl K₂).mp hK₂
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have h12 : G.sameAssumptions v₁ v₂ := fun u =>
      ((Finset.mem_filter.mp hx₁).2 u).trans ((Finset.mem_filter.mp hx₂).2 u).symm
    ext w
    simp only [classOf, Finset.mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun h u => (h12 u).symm.trans (h u), fun h u => (h12 u).trans (h u)⟩
  · intro v hv
    exact ⟨classOf v, (hmem_cl _).mpr ⟨v, hv, rfl⟩,
      Finset.mem_filter.mpr ⟨hv, fun _ => Iff.rfl⟩⟩

/-- For a nonempty conclusion clique `K`, the clique component `A(G, K) → (K / G)` from
Equation (18) (`paper.md:357-361`). -/
public noncomputable def cliqueComponent [VertexNameSpace V] (G : LabelledGraph V L)
    (K : Finset V) : LabelledGraph V L := by
  classical
  exact if hK : K.Nonempty then
    (G.fullAssumptionGraph hK.choose).implies (G.induce K)
  else empty

/-- Section 6, Equation (18) (`paper.md:357-362`): every strongly well-formed logical graph `G`
decomposes up to vertex alpha-equivalence as the disjoint sum over conclusion cliques `K ∈ R_G`
of `A(G, K) → (K / G)`. -/
public theorem strongWF_clique_decomposition [VertexNameSpace V] {G : LabelledGraph V L}
    (hG : G.IsStrongLogicalGraph) :
    IsAlphaEquiv G (addList (G.conclusionCliques.map G.cliqueComponent)) := by
  classical
  have hstrict := (isStrongLogicalGraph_iff.mp hG).1
  have hlg := hG.isLogicalGraph
  obtain ⟨hnodup, hKspec, hKdisj, hKcov⟩ := G.conclusionCliques_spec
  -- Define the vertex block `B(K) = A(G, K).verts ∪ K` for each clique `K`
  let rep : (K : Finset V) → K.Nonempty → V := fun _ hK => hK.choose
  let block : Finset V → Finset V := fun K =>
    if hK : K.Nonempty then (G.fullAssumptionGraph (rep K hK)).verts ∪ K else ∅
  -- Prove that each `G.induce (block K)` is alpha-equivalent to `G.cliqueComponent K`
  have hblock_equiv : ∀ K ∈ G.conclusionCliques,
      IsAlphaEquiv (G.induce (block K)) (G.cliqueComponent K) := by
    intro K hK
    obtain ⟨hKne, hKsub, hKsame⟩ := hKspec K hK
    let v₀ := rep K hKne
    have hv₀_K : v₀ ∈ K := hKne.choose_spec
    have hv₀_C : v₀ ∈ G.conclusions := hKsub hv₀_K
    have hdisj_AK : Disjoint (G.fullAssumptionGraph v₀).verts K := by
      rw [Finset.disjoint_left]
      intro u huA huK
      have hu_tr := (mem_fullAssumptionGraph_verts.mp huA).2
      have hu_C := hKsub huK
      cases hu_tr using Relation.TransGen.head_induction_on with
      | single h => exact (isConclusion_iff.mp (mem_conclusions.mp hu_C)).2 v₀ h
      | head h _ => exact (isConclusion_iff.mp (mem_conclusions.mp hu_C)).2 _ h
    -- Build `AlphaEquiv (G.induce (block K)) ((G.fullAssumptionGraph v₀).impliesSum (G.induce K))`
    have hcomp_eq : G.cliqueComponent K = (G.fullAssumptionGraph v₀).implies (G.induce K) := by
      simp only [cliqueComponent, hKne, ↓reduceDIte, rep, v₀]
    rw [hcomp_eq]
    have hAK_verts : ∀ x, x ∈ (G.induce (block K)).verts ↔
        x ∈ (G.fullAssumptionGraph v₀).verts ∨ x ∈ (G.induce K).verts := by
      intro x
      simp only [block, hKne, ↓reduceDIte, mem_induce_verts, Finset.mem_union,
        mem_fullAssumptionGraph_verts]
      constructor
      · rintro ⟨hxG, ⟨_, htr⟩ | hxK⟩
        · exact Or.inl ⟨hxG, htr⟩
        · exact Or.inr ⟨hxG, hxK⟩
      · rintro (⟨hxG, htr⟩ | ⟨hxG, hxK⟩)
        · exact ⟨hxG, Or.inl ⟨hxG, htr⟩⟩
        · exact ⟨hxG, Or.inr hxK⟩
    have hK_conc : ∀ w, w ∈ (G.induce K).conclusions ↔ w ∈ K := by
      intro w
      simp only [mem_conclusions, isConclusion_iff, mem_induce_verts, induce_adj]
      constructor
      · exact fun h => h.1.2
      · intro hw
        refine ⟨⟨G.conclusions_subset_verts (hKsub hw), hw⟩, fun z hz => ?_⟩
        exact (isConclusion_iff.mp (mem_conclusions.mp (hKsub hw))).2 z hz.2.2
    let toF : {x // x ∈ (G.induce (block K)).verts} →
        {y // y ∈ ((G.fullAssumptionGraph v₀).impliesSum (G.induce K)).verts} :=
      fun ⟨x, hx⟩ =>
        if hA : x ∈ (G.fullAssumptionGraph v₀).verts then
          ⟨.inl x, by rw [impliesSum_verts]; exact Finset.inl_mem_disjSum.mpr hA⟩
        else
          ⟨.inr x, by
            rw [impliesSum_verts]
            exact Finset.inr_mem_disjSum.mpr ((hAK_verts x).mp hx |>.resolve_left hA)⟩
    let invF : {y // y ∈ ((G.fullAssumptionGraph v₀).impliesSum (G.induce K)).verts} →
        {x // x ∈ (G.induce (block K)).verts} :=
      fun ⟨y, hy⟩ => match y with
        | .inl x =>
            ⟨x, (hAK_verts x).mpr (Or.inl (Finset.inl_mem_disjSum.mp (impliesSum_verts _ _ ▸ hy)))⟩
        | .inr x =>
            ⟨x, (hAK_verts x).mpr (Or.inr (Finset.inr_mem_disjSum.mp (impliesSum_verts _ _ ▸ hy)))⟩
    have eSum : AlphaEquiv (G.induce (block K))
        ((G.fullAssumptionGraph v₀).impliesSum (G.induce K)) :=
      { toEquiv :=
          { toFun := toF
            invFun := invF
            left_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              by_cases hA : x ∈ (G.fullAssumptionGraph v₀).verts <;>
                simp only [toF, invF, hA, ↓reduceDIte]
            right_inv := fun ⟨y, hy⟩ => by
              rw [impliesSum_verts] at hy
              cases y with
              | inl x =>
                  have hxA : x ∈ (G.fullAssumptionGraph v₀).verts := Finset.inl_mem_disjSum.mp hy
                  apply Subtype.ext
                  simp only [toF, invF, hxA, ↓reduceDIte]
              | inr x =>
                  have hxK : x ∈ (G.induce K).verts := Finset.inr_mem_disjSum.mp hy
                  have hxnotA : x ∉ (G.fullAssumptionGraph v₀).verts :=
                    Finset.disjoint_right.mp hdisj_AK (mem_induce_verts.mp hxK).2
                  apply Subtype.ext
                  simp only [toF, invF, hxnotA, ↓reduceDIte] }
        map_label := fun ⟨x, hx⟩ => by
          have hx_blk : x ∈ block K := (mem_induce_verts.mp hx).2
          rw [induce_label_of_mem hx_blk]
          dsimp only [Equiv.coe_fn_mk, toF]
          split_ifs with hA
          · rw [impliesSum_label_inl, fullAssumptionGraph_label_of_mem hA]
          · rw [impliesSum_label_inr]
            have hxK : x ∈ K := (mem_induce_verts.mp ((hAK_verts x).mp hx |>.resolve_left hA)).2
            exact induce_label_of_mem hxK
        map_adj := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
          have hx_blk := (mem_induce_verts.mp hx).2
          have hy_blk := (mem_induce_verts.mp hy).2
          simp only [induce_adj, hx_blk, hy_blk, true_and]
          dsimp only [Equiv.coe_fn_mk, toF]
          split_ifs with hxA hyA hyA
          · simp only [impliesSum_adj_inl_inl, fullAssumptionGraph_adj, hxA, hyA, true_and]
          · have hyK : y ∈ K := (mem_induce_verts.mp ((hAK_verts y).mp hy |>.resolve_left hyA)).2
            rw [impliesSum_adj_inl_inr, conclusions_fullAssumptionGraph hlg hv₀_C x, hK_conc y]
            simp only [hyK, and_true]
            exact hKsame v₀ hv₀_K y hyK x
          · have hxK : x ∈ K := (mem_induce_verts.mp ((hAK_verts x).mp hx |>.resolve_left hxA)).2
            exact iff_of_false (impliesSum_adj_inr_inl _ _ x y)
              ((isConclusion_iff.mp (mem_conclusions.mp (hKsub hxK))).2 y)
          · have hxK : x ∈ K := (mem_induce_verts.mp ((hAK_verts x).mp hx |>.resolve_left hxA)).2
            rw [impliesSum_adj_inr_inr]
            exact iff_of_false
              (fun h => (isConclusion_iff.mp (mem_conclusions.mp (hKsub hxK))).2 y
                (induce_adj.mp h).2.2)
              ((isConclusion_iff.mp (mem_conclusions.mp (hKsub hxK))).2 y) }
    exact IsAlphaEquiv.of_equiv (eSum.trans (impliesAlphaEquivSum _ _))
  -- Prove that distinct cliques have pairwise disjoint blocks and no cross-edges, covering `G`
  have hblocks_disj : ∀ K₁ ∈ G.conclusionCliques, ∀ K₂ ∈ G.conclusionCliques, K₁ ≠ K₂ →
      Disjoint (block K₁) (block K₂) := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨hK₁ne, hK₁sub, hK₁same⟩ := hKspec K₁ hK₁
    obtain ⟨hK₂ne, hK₂sub, _⟩ := hKspec K₂ hK₂
    have hv₁C : rep K₁ hK₁ne ∈ G.conclusions := hK₁sub hK₁ne.choose_spec
    have hv₂C : rep K₂ hK₂ne ∈ G.conclusions := hK₂sub hK₂ne.choose_spec
    have hnotSame : ¬ G.sameAssumptions (rep K₁ hK₁ne) (rep K₂ hK₂ne) := by
      intro hsame
      have hdisjK := hKdisj K₁ hK₁ K₂ hK₂ hne
      have hmem2 : rep K₂ hK₂ne ∈ K₁ := by
        obtain ⟨v, hv, hK₁eq⟩ : ∃ v ∈ G.conclusions,
            G.conclusions.filter (fun w => G.sameAssumptions v w) = K₁ := by
          simpa only [conclusionCliques, Finset.mem_toList, Finset.mem_image] using hK₁
        rw [← hK₁eq]
        refine Finset.mem_filter.mpr ⟨hv₂C, fun u => ?_⟩
        have h1 : rep K₁ hK₁ne ∈ G.conclusions.filter (fun w => G.sameAssumptions v w) := by
          rw [hK₁eq]; exact hK₁ne.choose_spec
        exact ((Finset.mem_filter.mp h1).2 u).trans (hsame u)
      exact Finset.disjoint_left.mp hdisjK hmem2 hK₂ne.choose_spec
    have hdisjA := (strongWF_conclusions_disjoint_or_sameAssumptions hG hv₁C hv₂C).resolve_left
      hnotSame
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [block, hK₁ne, hK₂ne, ↓reduceDIte, Finset.mem_union] at hx₁ hx₂
    rcases hx₁ with hx₁A | hx₁K <;> rcases hx₂ with hx₂A | hx₂K
    · exact Finset.disjoint_left.mp hdisjA hx₁A hx₂A
    · have htr := (mem_fullAssumptionGraph_verts.mp hx₁A).2
      have hxC := hK₂sub hx₂K
      cases htr using Relation.TransGen.head_induction_on with
      | single h => exact (isConclusion_iff.mp (mem_conclusions.mp hxC)).2 _ h
      | head h _ => exact (isConclusion_iff.mp (mem_conclusions.mp hxC)).2 _ h
    · have htr := (mem_fullAssumptionGraph_verts.mp hx₂A).2
      have hxC := hK₁sub hx₁K
      cases htr using Relation.TransGen.head_induction_on with
      | single h => exact (isConclusion_iff.mp (mem_conclusions.mp hxC)).2 _ h
      | head h _ => exact (isConclusion_iff.mp (mem_conclusions.mp hxC)).2 _ h
    · exact Finset.disjoint_left.mp (hKdisj K₁ hK₁ K₂ hK₂ hne) hx₁K hx₂K
  have hblocks_cover : ∀ x ∈ G.verts, ∃ K ∈ G.conclusionCliques, x ∈ block K := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hstrict.exists_path_to_conclusion hx
    obtain ⟨K, hK, hcK⟩ := hKcov c hc
    obtain ⟨hKne, _, hKsame⟩ := hKspec K hK
    refine ⟨K, hK, ?_⟩
    simp only [block, hKne, ↓reduceDIte, Finset.mem_union, mem_fullAssumptionGraph_verts]
    cases hxc with
    | refl => exact Or.inr hcK
    | tail h1 h2 =>
        left
        have htr : Relation.TransGen G.edges.Adj x c := Relation.TransGen.tail' h1 h2
        have htr' : Relation.TransGen G.edges.Adj x (rep K hKne) := by
          cases htr with
          | single hs => exact .single ((hKsame c hcK _ hKne.choose_spec x).mp hs)
          | tail h1' h2' => exact h1'.tail ((hKsame c hcK _ hKne.choose_spec _).mp h2')
        exact ⟨hx, htr'⟩
  have hblocks_closed : ∀ K ∈ G.conclusionCliques, ∀ x y, G.edges.Adj x y →
      (x ∈ block K ↔ y ∈ block K) := by
    intro K hK x y hxy
    obtain ⟨hKne, hKsub, hKsame⟩ := hKspec K hK
    have hback : y ∈ block K → x ∈ block K := by
      intro hy
      simp only [block, hKne, ↓reduceDIte, Finset.mem_union, mem_fullAssumptionGraph_verts] at hy ⊢
      left
      rcases hy with ⟨_, hytr⟩ | hyK
      · exact ⟨(G.edges_mem hxy).1, .head hxy hytr⟩
      · exact ⟨(G.edges_mem hxy).1, .single ((hKsame y hyK _ hKne.choose_spec x).mp hxy)⟩
    refine ⟨fun hx => ?_, hback⟩
    obtain ⟨K₂, hK₂, hyK₂⟩ := hblocks_cover y (G.edges_mem hxy).2
    have hxK₂ : x ∈ block K₂ := by
      obtain ⟨hK₂ne, _, hK₂same⟩ := hKspec K₂ hK₂
      simp only [block, hK₂ne, ↓reduceDIte, Finset.mem_union,
        mem_fullAssumptionGraph_verts] at hyK₂ ⊢
      left
      rcases hyK₂ with ⟨_, hytr⟩ | hyK₂'
      · exact ⟨(G.edges_mem hxy).1, .head hxy hytr⟩
      · exact ⟨(G.edges_mem hxy).1, .single ((hK₂same y hyK₂' _ hK₂ne.choose_spec x).mp hxy)⟩
    by_cases hKK₂ : K = K₂
    · rwa [hKK₂]
    · exact False.elim (Finset.disjoint_left.mp (hblocks_disj K hK K₂ hK₂ hKK₂) hx hxK₂)
  -- General partition lemma: inducing on a list of pairwise disjoint edge-closed blocks
  have hpart : ∀ (Ks : List (Finset V)), Ks.Nodup →
      (∀ K ∈ Ks, K ∈ G.conclusionCliques) →
      IsAlphaEquiv (G.induce (Ks.foldr (fun K acc => block K ∪ acc) ∅))
        (addList (Ks.map fun K => G.induce (block K))) := by
    intro Ks
    induction Ks with
    | nil =>
        intro _ _
        have hempty : G.induce ∅ = empty := by
          apply ext_label_edges
          · funext x; rw [induce_label_of_notMem (Finset.notMem_empty x), empty_label]
          · ext x y; simp only [induce_adj, Finset.notMem_empty, false_and, empty_adj]
        simp only [List.foldr_nil, List.map_nil, addList_nil, hempty]
        exact .refl empty
    | cons K Ks ih =>
        intro hnd hsub
        rw [List.nodup_cons] at hnd
        have hKmem : K ∈ G.conclusionCliques := hsub K List.mem_cons_self
        have hKsmem : ∀ K' ∈ Ks, K' ∈ G.conclusionCliques :=
          fun K' hK' => hsub K' (List.mem_cons_of_mem K hK')
        let U := Ks.foldr (fun K' acc => block K' ∪ acc) ∅
        have hU_mem : ∀ x, x ∈ U ↔ ∃ K' ∈ Ks, x ∈ block K' := by
          have hfold : ∀ (Ms : List (Finset V)) (x : V),
              x ∈ Ms.foldr (fun K' acc => block K' ∪ acc) ∅ ↔ ∃ K' ∈ Ms, x ∈ block K' := by
            intro Ms x
            induction Ms with
            | nil => simp only [List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and,
                exists_false]
            | cons A As iha =>
                simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
                exact or_congr_right iha
          exact hfold Ks
        have hdisj_KU : Disjoint (block K) U := by
          rw [Finset.disjoint_left]
          intro x hxK hxU
          obtain ⟨K', hK', hxK'⟩ := (hU_mem x).mp hxU
          have hne : K ≠ K' := fun h => hnd.1 (h ▸ hK')
          exact Finset.disjoint_left.mp (hblocks_disj K hKmem K' (hKsmem K' hK') hne) hxK hxK'
        have hstep : IsAlphaEquiv (G.induce (block K ∪ U))
            ((G.induce (block K)).add (G.induce U)) := by
          let toF : {x // x ∈ (G.induce (block K ∪ U)).verts} →
              {y // y ∈ ((G.induce (block K)).addSum (G.induce U)).verts} :=
            fun ⟨x, hx⟩ =>
              if hxK : x ∈ block K then
                ⟨.inl x, by
                  rw [addSum_verts]
                  exact Finset.inl_mem_disjSum.mpr
                    (mem_induce_verts.mpr ⟨(mem_induce_verts.mp hx).1, hxK⟩)⟩
              else
                ⟨.inr x, by
                  rw [addSum_verts]
                  exact Finset.inr_mem_disjSum.mpr
                    (mem_induce_verts.mpr ⟨(mem_induce_verts.mp hx).1,
                      (Finset.mem_union.mp (mem_induce_verts.mp hx).2).resolve_left hxK⟩)⟩
          let invF : {y // y ∈ ((G.induce (block K)).addSum (G.induce U)).verts} →
              {x // x ∈ (G.induce (block K ∪ U)).verts} :=
            fun ⟨y, hy⟩ => match y with
              | .inl x =>
                  have hx := mem_induce_verts.mp (Finset.inl_mem_disjSum.mp (addSum_verts _ _ ▸ hy))
                  ⟨x, mem_induce_verts.mpr ⟨hx.1, Finset.mem_union_left U hx.2⟩⟩
              | .inr x =>
                  have hx := mem_induce_verts.mp (Finset.inr_mem_disjSum.mp (addSum_verts _ _ ▸ hy))
                  ⟨x, mem_induce_verts.mpr ⟨hx.1, Finset.mem_union_right (block K) hx.2⟩⟩
          have eSum : AlphaEquiv (G.induce (block K ∪ U))
              ((G.induce (block K)).addSum (G.induce U)) :=
            { toEquiv :=
                { toFun := toF
                  invFun := invF
                  left_inv := fun ⟨x, _⟩ => by
                    apply Subtype.ext
                    by_cases hxK : x ∈ block K <;> simp only [toF, invF, hxK, ↓reduceDIte]
                  right_inv := fun ⟨y, hy⟩ => by
                    rw [addSum_verts] at hy
                    cases y with
                    | inl x =>
                        have hx := (mem_induce_verts.mp (Finset.inl_mem_disjSum.mp hy)).2
                        apply Subtype.ext; simp only [toF, invF, hx, ↓reduceDIte]
                    | inr x =>
                        have hx := (mem_induce_verts.mp (Finset.inr_mem_disjSum.mp hy)).2
                        have hnot : x ∉ block K := Finset.disjoint_right.mp hdisj_KU hx
                        apply Subtype.ext; simp only [toF, invF, hnot, ↓reduceDIte] }
              map_label := fun ⟨x, hx⟩ => by
                have hxKU := (mem_induce_verts.mp hx).2
                rw [induce_label_of_mem hxKU]
                dsimp only [Equiv.coe_fn_mk, toF]
                split_ifs with hxK
                · rw [addSum_label_inl, induce_label_of_mem hxK]
                · rw [addSum_label_inr,
                    induce_label_of_mem ((Finset.mem_union.mp hxKU).resolve_left hxK)]
              map_adj := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
                have hxKU := (mem_induce_verts.mp hx).2
                have hyKU := (mem_induce_verts.mp hy).2
                simp only [induce_adj, hxKU, hyKU, true_and]
                dsimp only [Equiv.coe_fn_mk, toF]
                split_ifs with hxK hyK hyK
                · simp only [addSum_adj_inl_inl, induce_adj, hxK, hyK, true_and]
                · exact iff_of_false (addSum_adj_inl_inr _ _ x y)
                    (fun h => hyK ((hblocks_closed K hKmem x y h).mp hxK))
                · exact iff_of_false (addSum_adj_inr_inl _ _ x y)
                    (fun h => hxK ((hblocks_closed K hKmem x y h).mpr hyK))
                · have hxU := (Finset.mem_union.mp hxKU).resolve_left hxK
                  have hyU := (Finset.mem_union.mp hyKU).resolve_left hyK
                  simp only [addSum_adj_inr_inr, induce_adj, hxU, hyU, true_and] }
          exact IsAlphaEquiv.of_equiv (eSum.trans (addAlphaEquivSum _ _))
        have ih' := ih hnd.2 hKsmem
        simp only [List.foldr_cons, List.map_cons]
        exact hstep.trans ((add_congr (.refl _) ih').trans (addList_cons_isAlphaEquiv _ _).symm)
  have hfull_eq : G = G.induce (G.conclusionCliques.foldr (fun K acc => block K ∪ acc) ∅) := by
    have hfold : ∀ x, x ∈ G.conclusionCliques.foldr (fun K acc => block K ∪ acc) ∅ ↔
        ∃ K ∈ G.conclusionCliques, x ∈ block K := by
      intro x
      induction G.conclusionCliques with
      | nil => simp only [List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and,
          exists_false]
      | cons A As iha =>
          simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
          exact or_congr_right iha
    apply ext_label_edges
    · funext x
      by_cases hx : x ∈ G.verts
      · exact (induce_label_of_mem ((hfold x).mpr (hblocks_cover x hx))).symm
      · by_cases hxf : x ∈ G.conclusionCliques.foldr (fun K acc => block K ∪ acc) ∅
        · rw [induce_label_of_mem hxf]
        · rw [induce_label_of_notMem hxf, G.label_eq_none_of_notMem hx]
    · ext x y
      rw [induce_adj]
      constructor
      · intro hxy
        exact ⟨(hfold x).mpr (hblocks_cover x (G.edges_mem hxy).1),
          (hfold y).mpr (hblocks_cover y (G.edges_mem hxy).2), hxy⟩
      · exact fun h => h.2.2
  have h1 := hpart G.conclusionCliques hnodup (fun _ h => h)
  rw [← hfull_eq] at h1
  have h2 : List.Forall₂ IsAlphaEquiv
      (G.conclusionCliques.map fun K => G.induce (block K))
      (G.conclusionCliques.map G.cliqueComponent) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun K hK => hblock_equiv K hK
  exact h1.trans (addList_congr h2)

end LabelledGraph

/-! ### Equations (19)–(21): Conclusion-Clique Translation `⟦·⟧_F` on `IsStrongLogicalGraph` -/

/-- Tensor product of a list of MILL formulas (returning `.one` for `[]` and `A` for `[A]`). -/
public def tensorList {L : Type v} : List (Formula L) → Formula L
  | [] => .one
  | [A] => A
  | A :: As => .tensor A (tensorList As)

@[simp]
public theorem tensorList_nil {L : Type v} : (tensorList [] : Formula L) = .one := by rfl

@[simp]
public theorem tensorList_singleton {L : Type v} (A : Formula L) :
    tensorList [A] = A := by rfl

@[simp]
public theorem tensorList_cons_cons {L : Type v} (A B : Formula L) (Cs : List (Formula L)) :
    tensorList (A :: B :: Cs) = .tensor A (tensorList (B :: Cs)) := by rfl

/-- `tensorList (A :: As)` is always MILL-equivalent to `A ⊗ tensorList As`. -/
public theorem millEquiv_tensorList_cons {L : Type v} (A : Formula L) (As : List (Formula L)) :
    MillEquiv (tensorList (A :: As)) (.tensor A (tensorList As)) := by
  cases As with
  | nil => exact (millEquiv_tensor_one A).symm
  | cons B Bs => exact .refl _

/-- `tensorList` respects `MillEquiv` pointwise along two lists. -/
public theorem tensorList_congr {L : Type v} {As Bs : List (Formula L)}
    (h : List.Forall₂ MillEquiv As Bs) : MillEquiv (tensorList As) (tensorList Bs) := by
  induction h with
  | nil => exact .refl .one
  | cons hhead _ ih =>
      exact (millEquiv_tensorList_cons _ _).trans
        ((MillEquiv.tensor hhead ih).trans (millEquiv_tensorList_cons _ _).symm)

/-- `tensorList` is invariant under list permutations modulo `MillEquiv`. -/
public theorem tensorList_perm {L : Type v} {As Bs : List (Formula L)}
    (h : As.Perm Bs) : MillEquiv (tensorList As) (tensorList Bs) := by
  induction h with
  | nil => exact .refl .one
  | cons x _ ih =>
      exact (millEquiv_tensorList_cons x _).trans
        ((MillEquiv.tensor (.refl x) ih).trans (millEquiv_tensorList_cons x _).symm)
  | swap x y l =>
      have h1 := (millEquiv_tensorList_cons y (x :: l)).trans
        (MillEquiv.tensor (.refl y) (millEquiv_tensorList_cons x l))
      have h2 := (millEquiv_tensorList_cons x (y :: l)).trans
        (MillEquiv.tensor (.refl x) (millEquiv_tensorList_cons y l))
      have hmid : MillEquiv (.tensor y (.tensor x (tensorList l)))
          (.tensor x (.tensor y (tensorList l))) :=
        (millEquiv_tensor_assoc y x (tensorList l)).symm.trans
          ((MillEquiv.tensor (millEquiv_tensor_comm y x) (.refl _)).trans
            (millEquiv_tensor_assoc x y (tensorList l)))
      exact h1.trans (hmid.trans h2.symm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `tensorList (As ++ Bs) ⇔ tensorList As ⊗ tensorList Bs`. -/
public theorem millEquiv_tensorList_append {L : Type v} (As Bs : List (Formula L)) :
    MillEquiv (tensorList (As ++ Bs)) (.tensor (tensorList As) (tensorList Bs)) := by
  induction As with
  | nil => exact (millEquiv_one_tensor (tensorList Bs)).symm
  | cons A As ih =>
      exact (millEquiv_tensorList_cons A (As ++ Bs)).trans
        ((MillEquiv.tensor (.refl A) ih).trans
          ((millEquiv_tensor_assoc A (tensorList As) (tensorList Bs)).symm.trans
            (MillEquiv.tensor (millEquiv_tensorList_cons A As).symm (.refl _))))

/-- `tensorList` of nonempty `OneFree` formulas is `OneFree`. -/
public theorem tensorList_oneFree {L : Type v} {As : List (Formula L)}
    (hne : As ≠ []) (h : ∀ A ∈ As, A.OneFree) : (tensorList As).OneFree := by
  match As with
  | [] => exact False.elim (hne rfl)
  | [A] => exact h A List.mem_cons_self
  | A :: B :: Cs =>
      exact ⟨h A List.mem_cons_self,
        tensorList_oneFree (List.cons_ne_nil B Cs) (fun X hX => h X (List.mem_cons_of_mem A hX))⟩

/-- `toGraph (tensorList As)` is vertex alpha-equivalent to `addList (As.map toGraph)`. -/
public theorem toGraph_tensorList {V : Type u} {L : Type v} [VertexNameSpace V]
    (As : List (Formula L)) :
    IsAlphaEquiv (toGraph (V := V) (tensorList As))
      (LabelledGraph.addList (As.map (toGraph (V := V)))) := by
  induction As with
  | nil =>
      simp only [tensorList_nil, toGraph_one, List.map_nil, LabelledGraph.addList_nil]
      exact .refl LabelledGraph.empty
  | cons A As ih =>
      have h1 : IsAlphaEquiv (toGraph (V := V) (tensorList (A :: As)))
          ((toGraph (V := V) A).add (toGraph (V := V) (tensorList As))) := by
        cases As with
        | nil =>
            simp only [tensorList_singleton, tensorList_nil, toGraph_one]
            exact (LabelledGraph.add_empty (toGraph A)).symm
        | cons B Bs =>
            change IsAlphaEquiv (toGraph (.tensor A (tensorList (B :: Bs)))) _
            simp only [toGraph_tensor]
            exact .refl _
      exact h1.trans ((LabelledGraph.add_congr (.refl _) ih).trans
        (LabelledGraph.addList_cons_isAlphaEquiv (toGraph A) (As.map toGraph)).symm)

/-- Translate an edgeless set of vertices `K ⊆ G.verts` into the tensor of their atomic labels. -/
public noncomputable def edgelessToFormula {V : Type u} {L : Type v}
    (G : LabelledGraph V L) (K : Finset V) : Formula L := by
  classical
  exact tensorList (K.toList.filterMap (fun v => (G.label v).map Formula.atom))

/-- `toGraph (edgelessToFormula G K)` is alpha-equivalent to `G.induce K` whenever `K ⊆ G.verts`
and `G.induce K` has no edges (in particular when `K ⊆ G.conclusions`). -/
public theorem toGraph_edgelessToFormula {V : Type u} {L : Type v} [VertexNameSpace V]
    {G : LabelledGraph V L} {K : Finset V}
    (hKsub : K ⊆ G.verts) (hedgeless : ∀ u ∈ K, ∀ w ∈ K, ¬ G.edges.Adj u w) :
    IsAlphaEquiv (toGraph (V := V) (edgelessToFormula G K)) (G.induce K) := by
  classical
  have haux : ∀ (xs : List V), xs.Nodup → (∀ x ∈ xs, x ∈ G.verts) →
      (∀ u ∈ xs, ∀ w ∈ xs, ¬ G.edges.Adj u w) →
      IsAlphaEquiv (toGraph (V :=
        V) (tensorList (xs.filterMap (fun v => (G.label v).map Formula.atom))))
        (G.induce xs.toFinset) := by
    intro xs
    induction xs with
    | nil =>
        intro _ _ _
        have hempty : G.induce ∅ = LabelledGraph.empty := by
          apply LabelledGraph.ext_label_edges
          · funext x
            rw [LabelledGraph.induce_label_of_notMem (Finset.notMem_empty x),
              LabelledGraph.empty_label]
          · ext x y
            simp only [LabelledGraph.induce_adj, Finset.notMem_empty, false_and,
              LabelledGraph.empty_adj]
        simp only [List.filterMap_nil, tensorList_nil, toGraph_one, List.toFinset_nil, hempty]
        exact .refl LabelledGraph.empty
    | cons x xs ih =>
        intro hnd hsub hno
        rw [List.nodup_cons] at hnd
        obtain ⟨l, hl⟩ := G.exists_label_of_mem (hsub x List.mem_cons_self)
        have hxs_sub : ∀ a ∈ xs, a ∈ G.verts := fun a ha => hsub a (List.mem_cons_of_mem x ha)
        have hxs_no : ∀ u ∈ xs, ∀ w ∈ xs, ¬ G.edges.Adj u w :=
          fun u hu w hw => hno u (List.mem_cons_of_mem x hu) w (List.mem_cons_of_mem x hw)
        have hih := ih hnd.2 hxs_sub hxs_no
        have hstep1 : IsAlphaEquiv
            (toGraph (V := V)
              (tensorList ((x :: xs).filterMap (fun v => (G.label v).map Formula.atom))))
            ((LabelledGraph.singleton l).add (G.induce xs.toFinset)) := by
          simp only [List.filterMap_cons, hl, Option.map_some]
          have h1 := toGraph_tensorList (V := V)
            (.atom l :: xs.filterMap (fun v => (G.label v).map Formula.atom))
          have h2 := LabelledGraph.addList_cons_isAlphaEquiv
            (LabelledGraph.singleton (V := V) l)
            ((xs.filterMap (fun v => (G.label v).map Formula.atom)).map (toGraph (V := V)))
          have h3 := (toGraph_tensorList (V := V)
            (xs.filterMap (fun v => (G.label v).map Formula.atom))).symm.trans hih
          exact h1.trans (h2.trans (LabelledGraph.add_congr (.refl _) h3))
        have hstep2 : IsAlphaEquiv ((LabelledGraph.singleton (V := V) l).add (G.induce xs.toFinset))
            (G.induce (x :: xs).toFinset) := by
          have hdisj : x ∉ xs.toFinset := by
            rw [List.mem_toFinset]; exact hnd.1
          let toF : {y // y ∈ ((LabelledGraph.singleton (V := V) l).addSum
              (G.induce xs.toFinset)).verts} → {z // z ∈ (G.induce (x :: xs).toFinset).verts} :=
            fun ⟨y, hy⟩ => match y with
              | .inl _ => ⟨x, LabelledGraph.mem_induce_verts.mpr
                  ⟨hsub x List.mem_cons_self, List.mem_toFinset.mpr List.mem_cons_self⟩⟩
              | .inr z =>
                  have hz := LabelledGraph.mem_induce_verts.mp
                    (Finset.inr_mem_disjSum.mp (LabelledGraph.addSum_verts _ _ ▸ hy))
                  ⟨z, LabelledGraph.mem_induce_verts.mpr
                    ⟨hz.1, List.mem_toFinset.mpr
                      (List.mem_cons_of_mem x (List.mem_toFinset.mp hz.2))⟩⟩
          let invF : {z // z ∈ (G.induce (x :: xs).toFinset).verts} →
              {y // y ∈ ((LabelledGraph.singleton (V := V) l).addSum
                (G.induce xs.toFinset)).verts} :=
            fun ⟨z, hz⟩ =>
              if hzx : z = x then
                ⟨.inl VertexNameSpace.base, by
                  rw [LabelledGraph.addSum_verts]
                  exact Finset.inl_mem_disjSum.mpr
                    (by rw [LabelledGraph.singleton_verts]; exact Finset.mem_singleton_self _)⟩
              else
                have hz' : z ∈ xs.toFinset := by
                  have hmem := List.mem_toFinset.mp (LabelledGraph.mem_induce_verts.mp hz).2
                  exact List.mem_toFinset.mpr ((List.mem_cons.mp hmem).resolve_left hzx)
                ⟨.inr z, by
                  rw [LabelledGraph.addSum_verts]
                  exact Finset.inr_mem_disjSum.mpr
                    (LabelledGraph.mem_induce_verts.mpr
                      ⟨(LabelledGraph.mem_induce_verts.mp hz).1, hz'⟩)⟩
          let eSum : AlphaEquiv ((LabelledGraph.singleton (V := V) l).addSum (G.induce xs.toFinset))
              (G.induce (x :: xs).toFinset) :=
            { toEquiv :=
                { toFun := toF
                  invFun := invF
                  left_inv := fun ⟨y, hy⟩ => by
                    rw [LabelledGraph.addSum_verts] at hy
                    cases y with
                    | inl a =>
                        have ha : a = VertexNameSpace.base := by
                          have hmem := Finset.inl_mem_disjSum.mp hy
                          simpa only [LabelledGraph.singleton_verts,
                            Finset.mem_singleton] using hmem
                        subst ha
                        apply Subtype.ext; simp only [toF, invF, ↓reduceDIte]
                    | inr z =>
                        have hz := (LabelledGraph.mem_induce_verts.mp
                          (Finset.inr_mem_disjSum.mp hy)).2
                        have hne : z ≠ x := fun h => hdisj (h ▸ hz)
                        apply Subtype.ext; simp only [toF, invF, hne, ↓reduceDIte]
                  right_inv := fun ⟨z, hz⟩ => by
                    by_cases hzx : z = x
                    · have hinv : invF ⟨z, hz⟩ = ⟨.inl VertexNameSpace.base, by
                          rw [LabelledGraph.addSum_verts]
                          exact Finset.inl_mem_disjSum.mpr (by
                            rw [LabelledGraph.singleton_verts]; exact Finset.mem_singleton_self _)⟩
                              := by
                        simp only [invF, hzx, ↓reduceDIte]
                      change toF (invF ⟨z, hz⟩) = ⟨z, hz⟩
                      rw [hinv]
                      exact Subtype.ext hzx.symm
                    · have hz' : z ∈ xs.toFinset := by
                        have hmem := List.mem_toFinset.mp (LabelledGraph.mem_induce_verts.mp hz).2
                        exact List.mem_toFinset.mpr ((List.mem_cons.mp hmem).resolve_left hzx)
                      have hinv : invF ⟨z, hz⟩ = ⟨.inr z, by
                          rw [LabelledGraph.addSum_verts]
                          exact Finset.inr_mem_disjSum.mpr (LabelledGraph.mem_induce_verts.mpr
                            ⟨(LabelledGraph.mem_induce_verts.mp hz).1, hz'⟩)⟩ := by
                        simp only [invF, hzx, ↓reduceDIte]
                      change toF (invF ⟨z, hz⟩) = ⟨z, hz⟩
                      rw [hinv] }
              map_label := fun ⟨y, hy⟩ => by
                rw [LabelledGraph.addSum_verts] at hy
                dsimp only [Equiv.coe_fn_mk, toF]
                cases y with
                | inl a =>
                    have ha : a = VertexNameSpace.base := by
                      have hmem := Finset.inl_mem_disjSum.mp hy
                      simpa only [LabelledGraph.singleton_verts, Finset.mem_singleton] using hmem
                    subst ha
                    rw [LabelledGraph.induce_label_of_mem
                        (List.mem_toFinset.mpr List.mem_cons_self),
                      LabelledGraph.addSum_label_inl, LabelledGraph.singleton_label_base, hl]
                | inr z =>
                    have hz := (LabelledGraph.mem_induce_verts.mp (Finset.inr_mem_disjSum.mp hy)).2
                    rw [LabelledGraph.induce_label_of_mem
                      (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hz))),
                      LabelledGraph.addSum_label_inr, LabelledGraph.induce_label_of_mem hz]
              map_adj := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => by
                dsimp only [Equiv.coe_fn_mk, toF]
                cases y₁ with
                | inl a =>
                    cases y₂ with
                    | inl b =>
                        rw [LabelledGraph.addSum_adj_inl_inl]
                        simp only [LabelledGraph.induce_adj, LabelledGraph.singleton_adj, iff_false]
                        intro h
                        exact hno x List.mem_cons_self x List.mem_cons_self h.2.2
                    | inr z =>
                        have hz := List.mem_toFinset.mp (LabelledGraph.mem_induce_verts.mp
                          (Finset.inr_mem_disjSum.mp (LabelledGraph.addSum_verts _ _ ▸ hy₂))).2
                        refine iff_of_false (fun h => hno x List.mem_cons_self z
                          (List.mem_cons_of_mem x hz) (LabelledGraph.induce_adj.mp h).2.2)
                          (LabelledGraph.addSum_adj_inl_inr _ _ a z)
                | inr z₁ =>
                    cases y₂ with
                    | inl b =>
                        have hz := List.mem_toFinset.mp (LabelledGraph.mem_induce_verts.mp
                          (Finset.inr_mem_disjSum.mp (LabelledGraph.addSum_verts _ _ ▸ hy₁))).2
                        refine iff_of_false (fun h => hno z₁ (List.mem_cons_of_mem x hz) x
                          List.mem_cons_self (LabelledGraph.induce_adj.mp h).2.2)
                          (LabelledGraph.addSum_adj_inr_inl _ _ z₁ b)
                    | inr z₂ =>
                        have hz₁ := (LabelledGraph.mem_induce_verts.mp
                          (Finset.inr_mem_disjSum.mp (LabelledGraph.addSum_verts _ _ ▸ hy₁))).2
                        have hz₂ := (LabelledGraph.mem_induce_verts.mp
                          (Finset.inr_mem_disjSum.mp (LabelledGraph.addSum_verts _ _ ▸ hy₂))).2
                        rw [LabelledGraph.addSum_adj_inr_inr]
                        simp only [LabelledGraph.induce_adj, hz₁, hz₂, true_and,
                          List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hz₁)),
                          List.mem_toFinset.mpr
                            (List.mem_cons_of_mem x (List.mem_toFinset.mp hz₂))] }
          exact IsAlphaEquiv.of_equiv ((LabelledGraph.addAlphaEquivSum _ _).symm.trans eSum)
        exact hstep1.trans hstep2
  have h := haux K.toList (Finset.nodup_toList K)
    (fun x hx => hKsub (Finset.mem_toList.mp hx))
    (fun u hu w hw => hedgeless u (Finset.mem_toList.mp hu) w (Finset.mem_toList.mp hw))
  simpa only [edgelessToFormula, Finset.toList_toFinset] using h

/-- Auxiliary recursive definition of Section 6's conclusion-clique translation `⟦·⟧_F`
(`paper.md:367-368`) indexed by a fuel bound `n ≥ G.verts.card`. -/
public noncomputable def toFormulaCliqueAux {V : Type u} {L : Type v} :
    ℕ → LabelledGraph V L → Formula L
  | 0, _ => .one
  | n + 1, G => by
      classical
      exact
        if G.verts = ∅ then .one
        else
          tensorList <| G.conclusionCliques.map fun K =>
            if hK : K.Nonempty then
              let A := G.fullAssumptionGraph hK.choose
              if A.verts = ∅ then edgelessToFormula G K
              else .lolli (toFormulaCliqueAux n A) (edgelessToFormula G K)
            else .one

/-- Section 6, Equations (19)–(20) (`paper.md:367-368`): translates any strongly well-formed
logical graph `G` into a MILL formula via recursive conclusion-clique decomposition. -/
public noncomputable def toFormulaClique {V : Type u} {L : Type v}
    (G : LabelledGraph V L) : Formula L :=
  toFormulaCliqueAux G.verts.card G

/-- On a nonempty strong logical graph, `toFormulaCliqueAux n G` is `1`-free whenever
`G.verts.card ≤ n`. -/
public theorem toFormulaCliqueAux_oneFree {V : Type u} {L : Type v} :
    ∀ (n : ℕ) {G : LabelledGraph V L},
      G.IsStrongLogicalGraph → G.verts.card ≤ n → G.verts.Nonempty →
      (toFormulaCliqueAux n G).OneFree
  | 0, G, _, hle, hne => by
      have hpos : 0 < G.verts.card := Finset.card_pos.mpr hne
      omega
  | n + 1, G, hG, hle, hne => by
      classical
      have hne' : G.verts ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      simp only [toFormulaCliqueAux, hne', ↓reduceIte]
      have hstrict := (LabelledGraph.isStrongLogicalGraph_iff.mp hG).1
      obtain ⟨_, hKspec, _, hKcov⟩ := G.conclusionCliques_spec
      obtain ⟨c, hc⟩ := hstrict.conclusions_nonempty hne
      obtain ⟨K₀, hK₀, _⟩ := hKcov c hc
      have hcl_ne : G.conclusionCliques ≠ [] := fun h => by rw [h] at hK₀; cases hK₀
      apply tensorList_oneFree
        (by simp only [ne_eq, List.map_eq_nil_iff, hcl_ne, not_false_eq_true])
      intro F hF
      rw [List.mem_map] at hF
      obtain ⟨K, hK, rfl⟩ := hF
      obtain ⟨hKne, hKsub, _⟩ := hKspec K hK
      simp only [hKne, ↓reduceDIte]
      have hedgeless_oneFree : (edgelessToFormula G K).OneFree := by
        unfold edgelessToFormula
        have hlist_ne : K.toList.filterMap (fun v => (G.label v).map Formula.atom) ≠ [] := by
          obtain ⟨v, hv⟩ := hKne
          obtain ⟨l, hl⟩ := G.exists_label_of_mem (G.conclusions_subset_verts (hKsub hv))
          intro hemp
          have hmem : Formula.atom l ∈ K.toList.filterMap (fun v => (G.label v).map Formula.atom) :=
            List.mem_filterMap.mpr ⟨v, Finset.mem_toList.mpr hv, by simp only [hl, Option.map_some]⟩
          rw [hemp] at hmem
          cases hmem
        apply tensorList_oneFree hlist_ne
        intro X hX
        rw [List.mem_filterMap] at hX
        obtain ⟨v, _, hv⟩ := hX
        cases hlv : G.label v with
        | none => rw [hlv] at hv; cases hv
        | some l =>
            rw [hlv, Option.map_some] at hv
            have hXeq : X = Formula.atom l := (Option.some.inj hv).symm
            rw [hXeq]
            trivial
      split_ifs with hAempty
      · exact hedgeless_oneFree
      · have hAne : (G.fullAssumptionGraph hKne.choose).verts.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hAempty
        have hAcard : (G.fullAssumptionGraph hKne.choose).verts.card ≤ n := by
          have hlt := G.fullAssumptionGraph_card_lt hstrict
            (G.conclusions_subset_verts (hKsub hKne.choose_spec))
          omega
        have hAslg : (G.fullAssumptionGraph hKne.choose).IsStrongLogicalGraph :=
          G.fullAssumptionGraph_isStrongLogicalGraph hKne.choose hG
        exact ⟨toFormulaCliqueAux_oneFree n hAslg hAcard hAne, hedgeless_oneFree⟩

/-- `toFormulaClique G` always satisfies `ValidUnit` for any strong logical graph `G`. -/
public theorem toFormulaClique_validUnit {V : Type u} {L : Type v} {G : LabelledGraph V L}
    (hG : G.IsStrongLogicalGraph) : (toFormulaClique G).ValidUnit := by
  by_cases hne : G.verts.Nonempty
  · exact (toFormulaCliqueAux_oneFree G.verts.card hG le_rfl hne).validUnit
  · have hemp : G.verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    unfold toFormulaClique
    rw [hemp, Finset.card_empty]
    trivial

/-- Auxiliary round-trip theorem: `toGraph (toFormulaCliqueAux n G) ≃ G` for any strong logical
graph `G` with `G.verts.card ≤ n`. -/
private theorem toGraph_toFormulaCliqueAux {V : Type u} {L : Type v} [VertexNameSpace V] :
    ∀ (n : ℕ) {G : LabelledGraph V L},
      G.IsStrongLogicalGraph → G.verts.card ≤ n →
      IsAlphaEquiv (toGraph (V := V) (toFormulaCliqueAux n G)) G
  | 0, G, _, hle => by
      have hemp : G.verts = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      have hGempty : G = LabelledGraph.empty := by
        apply LabelledGraph.ext_label_edges
        · funext x
          rw [LabelledGraph.label_eq_none_of_notMem (by rw [hemp]; exact Finset.notMem_empty x),
            LabelledGraph.empty_label]
        · ext x y
          simp only [LabelledGraph.empty_adj, iff_false]
          intro h
          have hx := (G.edges_mem h).1
          rw [hemp] at hx
          exact Finset.notMem_empty x hx
      rw [hGempty]
      exact .refl LabelledGraph.empty
  | n + 1, G, hG, hle => by
      classical
      by_cases hemp : G.verts = ∅
      · have hGempty : G = LabelledGraph.empty := by
          apply LabelledGraph.ext_label_edges
          · funext x
            rw [LabelledGraph.label_eq_none_of_notMem (by rw [hemp]; exact Finset.notMem_empty x),
              LabelledGraph.empty_label]
          · ext x y
            simp only [LabelledGraph.empty_adj, iff_false]
            intro h
            have hx := (G.edges_mem h).1
            rw [hemp] at hx
            exact Finset.notMem_empty x hx
        simp only [toFormulaCliqueAux, hemp, ↓reduceIte, toGraph_one]
        rw [hGempty]
        exact .refl LabelledGraph.empty
      · simp only [toFormulaCliqueAux, hemp, ↓reduceIte]
        have hstrict := (LabelledGraph.isStrongLogicalGraph_iff.mp hG).1
        obtain ⟨_, hKspec, _, _⟩ := G.conclusionCliques_spec
        have hdecomp := G.strongWF_clique_decomposition hG
        have hlist := toGraph_tensorList (V := V) (G.conclusionCliques.map fun K =>
          if hK : K.Nonempty then
            let A := G.fullAssumptionGraph hK.choose
            if A.verts = ∅ then edgelessToFormula G K
            else .lolli (toFormulaCliqueAux n A) (edgelessToFormula G K)
          else .one)
        refine hlist.trans ((LabelledGraph.addList_congr ?_).trans hdecomp.symm)
        rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro K hK
        obtain ⟨hKne, hKsub, _⟩ := hKspec K hK
        have hKverts : K ⊆ G.verts := hKsub.trans G.conclusions_subset_verts
        have hKno : ∀ u ∈ K, ∀ w ∈ K, ¬ G.edges.Adj u w := fun u hu w _ =>
          (LabelledGraph.isConclusion_iff.mp (LabelledGraph.mem_conclusions.mp (hKsub hu))).2 w
        have hedgeless := toGraph_edgelessToFormula (V := V) hKverts hKno
        dsimp only [Function.comp_apply, LabelledGraph.cliqueComponent]
        split_ifs with hAempty
        · have hAeq : G.fullAssumptionGraph hKne.choose = LabelledGraph.empty := by
            apply LabelledGraph.ext_label_edges
            · funext x
              rw [LabelledGraph.label_eq_none_of_notMem
                (by rw [hAempty]; exact Finset.notMem_empty x), LabelledGraph.empty_label]
            · ext x y
              simp only [LabelledGraph.empty_adj, iff_false]
              intro h
              have hx := ((G.fullAssumptionGraph hKne.choose).edges_mem h).1
              rw [hAempty] at hx
              exact Finset.notMem_empty x hx
          rw [hAeq]
          exact hedgeless.trans (LabelledGraph.empty_implies (G.induce K)).symm
        · have hAcard : (G.fullAssumptionGraph hKne.choose).verts.card ≤ n := by
            have hlt := G.fullAssumptionGraph_card_lt hstrict
              (G.conclusions_subset_verts (hKsub hKne.choose_spec))
            omega
          have hAslg : (G.fullAssumptionGraph hKne.choose).IsStrongLogicalGraph :=
            G.fullAssumptionGraph_isStrongLogicalGraph hKne.choose hG
          exact LabelledGraph.implies_congr (toGraph_toFormulaCliqueAux n hAslg hAcard) hedgeless

/-- Section 6, Equation (21) (`paper.md:375`) on strongly well-formed logical graphs:
`⟦⟦G⟧_F⟧_G ≃ G` modulo vertex alpha-equivalence. -/
public theorem toGraph_toFormulaClique {V : Type u} {L : Type v} [VertexNameSpace V]
    {G : LabelledGraph V L} (hG : G.IsStrongLogicalGraph) :
    IsAlphaEquiv (toGraph (V := V) (toFormulaClique G)) G :=
  toGraph_toFormulaCliqueAux G.verts.card hG le_rfl

end

end Papers.arxiv_2208_03194
