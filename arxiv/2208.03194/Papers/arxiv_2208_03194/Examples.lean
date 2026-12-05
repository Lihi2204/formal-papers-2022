module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dixon, "Basic Elements of Logical
   Graphs", arXiv:2208.03194, https://arxiv.org/abs/2208.03194. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03194.NormalForm

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Counterexamples, Sharp Boundaries, and Figure 1 Verifications

Documents and proves (strictly under standard Lean axioms) the exact boundaries of Section 6 in
Lucas Dixon, "Basic Elements of Logical Graphs" (`arXiv:2208.03194`,
`paper.md`), together with concrete verifications of Figure 1's
Graphs `A` and `B` (`paper.md:386`):

## Main results

1. **`graphN_isLogicalGraph_not_clique_decomposable`**:
   `G_N = ⟦a ⊸ (b ⊗ (c ⊸ d))⟧_G` satisfies repaired Definition 1 (`IsLogicalGraph`) and
   `IsMillGraph`, yet fails `IsStrongLogicalGraph` and cannot be expressed in the conclusion-clique
   form of Equation (18) (`paper.md:361`), while `toFormulaFull` round-trips it faithfully.
2. **`graphC6_isLogicalGraph_not_in_toGraph_range`**:
   the oriented 6-cycle `G_6` satisfies repaired Definition 1 (`IsLogicalGraph`), yet is not vertex
   alpha-equivalent to `⟦F⟧_G` for *any* MILL formula `F` (with or without `1`), refuting
   Equation (21) on general one-way well-formed logical graphs.
3. **`no_left_inverse_toGraph_with_one`**:
   no alpha-equivalence-invariant decoder can invert `toGraph` modulo `MillEquiv` across
   unrestricted MILL formulas containing `1` (witnessed by `a ⊸ 1` vs `a`).
4. **`toGraph_curry_one_not_alphaEquiv`**:
   `(a ⊗ b) ⊸ 1 ⇔ a ⊸ (b ⊸ 1)` in MILL, yet their graphs under Equations (14)–(17) have different
   edge sets (0 edges vs ≥ 1 edge) and are not vertex alpha-equivalent.
5. **`figure1_graphA_verified` and `figure1_graphB_verified`**:
   both graphs of Figure 1 (`paper.md:386`) satisfy `IsStrongLogicalGraph`, `IsMillGraph`,
   Equation (21), and Equation (22) under both `toFormulaClique` and `toFormulaFull`.
-/

namespace Papers.arxiv_2208_03194

public section

universe u u₁ u₂ v

/-! ### Counterexample 1: `G_N = ⟦a ⊸ (b ⊗ (c ⊸ d))⟧_G` and Equation (18) -/

/-- The MILL formula `a ⊸ (b ⊗ (c ⊸ d))` whose logical graph satisfies one-way `(WF_→)` but lies
outside the strongly well-formed conclusion-clique fragment of Section 6 (`paper.md:355-362`). -/
@[expose]
public def formulaN : Formula String :=
  .lolli (.atom "a") (.tensor (.atom "b") (.lolli (.atom "c") (.atom "d")))

/-- Logical graph `G_N = ⟦a ⊸ (b ⊗ (c ⊸ d))⟧_G` on `ℕ`. -/
public noncomputable def graphN : LabelledGraph ℕ String :=
  toGraph (V := ℕ) formulaN

/-- Explicit 4-vertex model of `G_N`: vertices `0:"a", 1:"b", 2:"c", 3:"d"`,
edges `0→1, 0→3, 2→3`. -/
public def graphN4 : LabelledGraph (Fin 4) String where
  verts := Finset.univ
  label
    | 0 => some "a"
    | 1 => some "b"
    | 2 => some "c"
    | 3 => some "d"
  edges := ⟨fun x y => (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 3) ∨ (x = 2 ∧ y = 3)⟩
  mem_verts_iff := fun x => by fin_cases x <;> simp
  edges_mem := fun {x y} _ => ⟨Finset.mem_univ x, Finset.mem_univ y⟩

/-- Helper property satisfied by every Equation (18) sum `∑ (H_i → K_i)` with nonempty edgeless
`K_i`: any two direct assumptions of the same conclusion have identical outgoing neighborhoods. -/
private def IsConclusionInWF {V : Type u} {L : Type v} (G : LabelledGraph V L) : Prop :=
  ∀ c ∈ G.conclusions, ∀ x y, G.edges.Adj x c → G.edges.Adj y c →
    ∀ z, G.edges.Adj x z ↔ G.edges.Adj y z

private theorem IsAlphaEquiv.isConclusionInWF {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L} (hα : IsAlphaEquiv G₁ G₂)
    (h : IsConclusionInWF G₁) : IsConclusionInWF G₂ := by
  obtain ⟨e⟩ := isAlphaEquiv_iff.mp hα
  intro c hc x y hxc hyc z
  have hcV := G₂.conclusions_subset_verts hc
  have hxV := (G₂.edges_mem hxc).1
  have hyV := (G₂.edges_mem hyc).1
  let c' := e.toEquiv.symm ⟨c, hcV⟩
  let x' := e.toEquiv.symm ⟨x, hxV⟩
  let y' := e.toEquiv.symm ⟨y, hyV⟩
  have hce : (e.toEquiv c').val = c := congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
  have hxe : (e.toEquiv x').val = x := congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
  have hye : (e.toEquiv y').val = y := congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
  have hc' : c'.val ∈ G₁.conclusions := by
    have hm := LabelledGraph.map_conclusions_alphaEquiv e c'
    rw [hce] at hm; exact hm.mp hc
  have hx'c' : G₁.edges.Adj x'.val c'.val := by
    have hm := e.map_adj x' c'
    rw [hxe, hce] at hm; exact hm.mp hxc
  have hy'c' : G₁.edges.Adj y'.val c'.val := by
    have hm := e.map_adj y' c'
    rw [hye, hce] at hm; exact hm.mp hyc
  by_cases hzV : z ∈ G₂.verts
  · let z' := e.toEquiv.symm ⟨z, hzV⟩
    have hze : (e.toEquiv z').val = z := congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
    have h1 := e.map_adj x' z'
    have h2 := e.map_adj y' z'
    rw [hxe, hze] at h1
    rw [hye, hze] at h2
    rw [h1, h2]
    exact h c'.val hc' x'.val y'.val hx'c' hy'c' z'.val
  · exact iff_of_false (fun hadj => hzV (G₂.edges_mem hadj).2)
      (fun hadj => hzV (G₂.edges_mem hadj).2)

private theorem isConclusionInWF_implies_of_edgeless {V : Type u} {L : Type v} [VertexNameSpace V]
    {H K : LabelledGraph V L} (hKne : K.verts.Nonempty) (hKedg : K.edges = ⊥) :
    IsConclusionInWF (H.implies K) := by
  have hKconc : K.conclusions = K.verts := by
    ext w
    simp only [LabelledGraph.mem_conclusions, LabelledGraph.isConclusion_iff, hKedg,
      Digraph.bot_adj, not_false_eq_true, implies_true, and_true]
  have hKcne : K.conclusions.Nonempty := hKconc ▸ hKne
  intro c hc x y hxc hyc z
  rw [LabelledGraph.mem_conclusions_implies_of_nonempty hKcne] at hc
  obtain ⟨k, _, rfl⟩ := hc
  rw [LabelledGraph.implies_adj] at hxc hyc
  have hx : ∃ u ∈ H.conclusions, VertexNameSpace.inl u = x := by
    rcases hxc with ⟨_, v, _, hv, _⟩ | ⟨a, b, _, _, hab⟩ | ⟨u, hu, _, _, hux, _⟩
    · exact False.elim (VertexNameSpace.disjoint v k hv)
    · rw [hKedg] at hab; exact False.elim hab
    · exact ⟨u, hu, hux⟩
  have hy : ∃ v ∈ H.conclusions, VertexNameSpace.inl v = y := by
    rcases hyc with ⟨_, w, _, hw, _⟩ | ⟨a, b, _, _, hab⟩ | ⟨v, hv, _, _, hvy, _⟩
    · exact False.elim (VertexNameSpace.disjoint w k hw)
    · rw [hKedg] at hab; exact False.elim hab
    · exact ⟨v, hv, hvy⟩
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have hout : ∀ a ∈ H.conclusions, (H.implies K).edges.Adj (VertexNameSpace.inl a) z ↔
      ∃ w ∈ K.conclusions, VertexNameSpace.inr w = z := by
    intro a ha
    rw [LabelledGraph.implies_adj]
    constructor
    · rintro (⟨p, q, hp, _, hpq⟩ | ⟨p, _, hp, _, _⟩ | ⟨_, _, w, hw, _, hwz⟩)
      · exact False.elim ((LabelledGraph.isConclusion_iff.mp
          (LabelledGraph.mem_conclusions.mp ha)).2 q (VertexNameSpace.inl.injective hp ▸ hpq))
      · exact False.elim (VertexNameSpace.disjoint a p hp.symm)
      · exact ⟨w, hw, hwz⟩
    · rintro ⟨w, hw, rfl⟩
      exact Or.inr (Or.inr ⟨a, ha, w, hw, rfl, rfl⟩)
  rw [hout u hu, hout v hv]

private theorem isConclusionInWF_add {V : Type u} {L : Type v} [VertexNameSpace V]
    {G₁ G₂ : LabelledGraph V L} (h₁ : IsConclusionInWF G₁) (h₂ : IsConclusionInWF G₂) :
    IsConclusionInWF (G₁.add G₂) := by
  intro c hc x y hxc hyc z
  rw [LabelledGraph.mem_conclusions_add] at hc
  rcases hc with ⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩
  · rw [LabelledGraph.add_adj] at hxc hyc
    rcases hxc with ⟨a₁, b₁, rfl, hb₁, h1⟩ | ⟨_, b₁, _, hb₁, _⟩
    · rcases hyc with ⟨a₂, b₂, rfl, hb₂, h2⟩ | ⟨_, b₂, _, hb₂, _⟩
      · rw [VertexNameSpace.inl.injective hb₁] at h1
        rw [VertexNameSpace.inl.injective hb₂] at h2
        rw [LabelledGraph.add_adj, LabelledGraph.add_adj]
        constructor
        · rintro (⟨p, q, hp, rfl, hpq⟩ | ⟨p, _, hp, _, _⟩)
          · exact Or.inl ⟨a₂, q, rfl, rfl,
              (h₁ c₁ hc₁ a₁ a₂ h1 h2 q).mp (VertexNameSpace.inl.injective hp ▸ hpq)⟩
          · exact False.elim (VertexNameSpace.disjoint a₁ p hp.symm)
        · rintro (⟨p, q, hp, rfl, hpq⟩ | ⟨p, _, hp, _, _⟩)
          · exact Or.inl ⟨a₁, q, rfl, rfl,
              (h₁ c₁ hc₁ a₁ a₂ h1 h2 q).mpr (VertexNameSpace.inl.injective hp ▸ hpq)⟩
          · exact False.elim (VertexNameSpace.disjoint a₂ p hp.symm)
      · exact False.elim (VertexNameSpace.disjoint c₁ b₂ hb₂.symm)
    · exact False.elim (VertexNameSpace.disjoint c₁ b₁ hb₁.symm)
  · rw [LabelledGraph.add_adj] at hxc hyc
    rcases hxc with ⟨_, b₁, _, hb₁, _⟩ | ⟨a₁, b₁, rfl, hb₁, h1⟩
    · exact False.elim (VertexNameSpace.disjoint b₁ c₂ hb₁)
    · rcases hyc with ⟨_, b₂, _, hb₂, _⟩ | ⟨a₂, b₂, rfl, hb₂, h2⟩
      · exact False.elim (VertexNameSpace.disjoint b₂ c₂ hb₂)
      · rw [VertexNameSpace.inr.injective hb₁] at h1
        rw [VertexNameSpace.inr.injective hb₂] at h2
        rw [LabelledGraph.add_adj, LabelledGraph.add_adj]
        constructor
        · rintro (⟨p, _, hp, _, _⟩ | ⟨p, q, hp, rfl, hpq⟩)
          · exact False.elim (VertexNameSpace.disjoint p a₁ hp)
          · exact Or.inr ⟨a₂, q, rfl, rfl,
              (h₂ c₂ hc₂ a₁ a₂ h1 h2 q).mp (VertexNameSpace.inr.injective hp ▸ hpq)⟩
        · rintro (⟨p, _, hp, _, _⟩ | ⟨p, q, hp, rfl, hpq⟩)
          · exact False.elim (VertexNameSpace.disjoint p a₂ hp)
          · exact Or.inr ⟨a₁, q, rfl, rfl,
              (h₂ c₂ hc₂ a₁ a₂ h1 h2 q).mpr (VertexNameSpace.inr.injective hp ▸ hpq)⟩

private theorem isConclusionInWF_addList {V : Type u} {L : Type v} [VertexNameSpace V]
    {Gs : List (LabelledGraph V L)} (h : ∀ G ∈ Gs, IsConclusionInWF G) :
    IsConclusionInWF (LabelledGraph.addList Gs) := by
  induction Gs with
  | nil =>
      intro c hc
      rw [LabelledGraph.addList_nil, LabelledGraph.conclusions_empty] at hc
      exact False.elim (Finset.notMem_empty c hc)
  | cons G Gs ih =>
      exact (LabelledGraph.addList_cons_isAlphaEquiv G Gs).symm.isConclusionInWF
        (isConclusionInWF_add (h G List.mem_cons_self)
          (ih fun K hK => h K (List.mem_cons_of_mem G hK)))

/-- `graphN = ⟦a ⊸ (b ⊗ (c ⊸ d))⟧_G` is vertex alpha-equivalent to the 4-vertex model `graphN4`. -/
public theorem graphN_isAlphaEquiv_graphN4 : IsAlphaEquiv graphN graphN4 := by
  -- Build `graphN` on `ℕ`: `inl 0` is "a", `inr (inl 0)` is "b",
  -- `inr (inr (inl 0))` is "c", `inr (inr (inr 0))` is "d".
  let v0 : ℕ := VertexNameSpace.inl (VertexNameSpace.base (V := ℕ))
  let v1 : ℕ := VertexNameSpace.inr (VertexNameSpace.inl (VertexNameSpace.base (V := ℕ)))
  let v2 : ℕ := VertexNameSpace.inr (VertexNameSpace.inr
    (VertexNameSpace.inl (VertexNameSpace.base (V := ℕ))))
  let v3 : ℕ := VertexNameSpace.inr (VertexNameSpace.inr
    (VertexNameSpace.inr (VertexNameSpace.base (V := ℕ))))
  have hv_vals : v0 = 1 ∧ v1 = 4 ∧ v2 = 10 ∧ v3 = 14 := by decide
  have hmem : ∀ x, x ∈ graphN.verts ↔ x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 := by
    intro x
    simp only [graphN, formulaN, toGraph_lolli, toGraph_tensor, toGraph_atom,
      LabelledGraph.implies_verts, LabelledGraph.mem_add_verts, LabelledGraph.singleton_verts,
      Finset.mem_singleton, exists_eq_left, v0, v1, v2, v3]
    constructor
    · rintro (rfl | ⟨y, rfl | ⟨z, rfl | rfl, rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨_, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨_, Or.inr ⟨_, Or.inl rfl, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, Or.inr ⟨_, Or.inr rfl, rfl⟩, rfl⟩
  have hlab0 : graphN.label v0 = some "a" := by
    simp only [graphN, formulaN, toGraph_lolli, toGraph_atom, LabelledGraph.implies_label,
      LabelledGraph.add_label_inl, LabelledGraph.singleton_label_base, v0]
  have hlab1 : graphN.label v1 = some "b" := by
    simp only [graphN, formulaN, toGraph_lolli, toGraph_tensor, toGraph_atom,
      LabelledGraph.implies_label, LabelledGraph.add_label_inr, LabelledGraph.add_label_inl,
      LabelledGraph.singleton_label_base, v1]
  have hlab2 : graphN.label v2 = some "c" := by
    simp only [graphN, formulaN, toGraph_lolli, toGraph_tensor, toGraph_atom,
      LabelledGraph.implies_label, LabelledGraph.add_label_inr, LabelledGraph.add_label_inl,
      LabelledGraph.singleton_label_base, v2]
  have hlab3 : graphN.label v3 = some "d" := by
    simp only [graphN, formulaN, toGraph_lolli, toGraph_tensor, toGraph_atom,
      LabelledGraph.implies_label, LabelledGraph.add_label_inr,
      LabelledGraph.singleton_label_base, v3]
  have hcd_conc : ∀ w, w ∈ (toGraph (V := ℕ) (.lolli (.atom "c") (.atom "d"))).conclusions ↔
      w = VertexNameSpace.inr (VertexNameSpace.base (V := ℕ)) := by
    intro w
    simp only [toGraph_lolli, toGraph_atom]
    rw [LabelledGraph.mem_conclusions_implies_of_nonempty
      (by simp only [LabelledGraph.conclusions_singleton, Finset.singleton_nonempty])]
    simp only [LabelledGraph.conclusions_singleton, Finset.mem_singleton, exists_eq_left, eq_comm]
  have hbcd_conc : ∀ w,
      w ∈ (toGraph (V := ℕ) (.tensor (.atom "b") (.lolli (.atom "c") (.atom "d")))).conclusions ↔
      w = VertexNameSpace.inl (VertexNameSpace.base (V := ℕ)) ∨
        w = VertexNameSpace.inr (VertexNameSpace.inr (VertexNameSpace.base (V := ℕ))) := by
    intro w
    simp only [toGraph_tensor, toGraph_atom, LabelledGraph.mem_conclusions_add,
      LabelledGraph.conclusions_singleton, Finset.mem_singleton, exists_eq_left, hcd_conc, eq_comm]
  have hadj : ∀ x y, graphN.edges.Adj x y ↔
      (x = v0 ∧ y = v1) ∨ (x = v0 ∧ y = v3) ∨ (x = v2 ∧ y = v3) := by
    intro x y
    unfold graphN
    dsimp only [formulaN]
    rw [toGraph_lolli, LabelledGraph.implies_adj]
    simp only [hbcd_conc]
    simp only [toGraph_atom, LabelledGraph.singleton_adj, and_false, exists_false, false_or,
      LabelledGraph.conclusions_singleton, Finset.mem_singleton, exists_eq_left,
      toGraph_tensor, LabelledGraph.add_adj, toGraph_lolli, LabelledGraph.implies_adj]
    constructor
    · rintro (⟨u, w, rfl, rfl, ⟨a, b, rfl, rfl, rfl, rfl⟩⟩ | ⟨z, rfl | rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr ⟨_, Or.inl rfl, rfl, rfl⟩
      · exact Or.inr ⟨_, Or.inr rfl, rfl, rfl⟩
      · exact Or.inl ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, rfl, rfl⟩⟩
  let toF : {x // x ∈ graphN.verts} → {i : Fin 4 // i ∈ graphN4.verts} :=
    fun ⟨x, _⟩ =>
      if x = v0 then ⟨0, Finset.mem_univ 0⟩
      else if x = v1 then ⟨1, Finset.mem_univ 1⟩
      else if x = v2 then ⟨2, Finset.mem_univ 2⟩
      else ⟨3, Finset.mem_univ 3⟩
  let invF : {i : Fin 4 // i ∈ graphN4.verts} → {x // x ∈ graphN.verts} :=
    fun ⟨i, _⟩ => match i with
      | 0 => ⟨v0, (hmem v0).mpr (Or.inl rfl)⟩
      | 1 => ⟨v1, (hmem v1).mpr (Or.inr (Or.inl rfl))⟩
      | 2 => ⟨v2, (hmem v2).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      | 3 => ⟨v3, (hmem v3).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have htoF0 : ∀ h, (toF ⟨v0, h⟩).val = 0 := fun _ => by simp [toF]
  have htoF1 : ∀ h, (toF ⟨v1, h⟩).val = 1 := fun _ => by
    simp [toF, hv_vals.1, hv_vals.2.1]
  have htoF2 : ∀ h, (toF ⟨v2, h⟩).val = 2 := fun _ => by
    simp [toF, hv_vals.1, hv_vals.2.1, hv_vals.2.2.1]
  have htoF3 : ∀ h, (toF ⟨v3, h⟩).val = 3 := fun _ => by
    simp [toF, hv_vals.1, hv_vals.2.1, hv_vals.2.2.1, hv_vals.2.2.2]
  refine IsAlphaEquiv.of_equiv
    { toEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            rcases (hmem x).mp hx with rfl | rfl | rfl | rfl <;>
              simp [toF, invF, hv_vals.1, hv_vals.2.1, hv_vals.2.2.1, hv_vals.2.2.2]
          right_inv := fun ⟨i, _⟩ => by
            apply Subtype.ext
            fin_cases i <;>
              simp [toF, invF, hv_vals.1, hv_vals.2.1, hv_vals.2.2.1, hv_vals.2.2.2] }
      map_label := fun ⟨x, hx⟩ => by
        dsimp only [Equiv.coe_fn_mk]
        rcases (hmem x).mp hx with rfl | rfl | rfl | rfl
        · rw [htoF0 hx, hlab0]; rfl
        · rw [htoF1 hx, hlab1]; rfl
        · rw [htoF2 hx, hlab2]; rfl
        · rw [htoF3 hx, hlab3]; rfl
      map_adj := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        dsimp only [Equiv.coe_fn_mk]
        rw [hadj]
        rcases (hmem x).mp hx with rfl | rfl | rfl | rfl <;>
          rcases (hmem y).mp hy with rfl | rfl | rfl | rfl <;>
          simp [toF, graphN4, hv_vals.1, hv_vals.2.1, hv_vals.2.2.1, hv_vals.2.2.2] }

/-- Formalization Note disproof 1 (`paper.md:355-362`, Eq (18)): `G_N = ⟦a ⊸ (b ⊗ (c ⊸ d))⟧_G`
satisfies repaired Definition 1 (`IsLogicalGraph`) and `IsMillGraph`, yet fails
`IsStrongLogicalGraph` and is NOT alpha-equivalent to any Equation (18) conclusion-clique sum
`∑ (H_i → K_i)` with nonempty edgeless `K_i`. Meanwhile `toFormulaFull` round-trips `G_N`
faithfully (Equations (21)–(22)). -/
public theorem graphN_isLogicalGraph_not_clique_decomposable :
    graphN.IsLogicalGraph ∧ IsMillGraph graphN ∧ ¬ graphN.IsStrongLogicalGraph ∧
      (¬ ∃ (Ls : List (LabelledGraph ℕ String × LabelledGraph ℕ String)),
        (∀ p ∈ Ls, p.2.verts.Nonempty ∧ p.2.edges = ⊥) ∧
        IsAlphaEquiv graphN (LabelledGraph.addList (Ls.map fun p => p.1.implies p.2))) ∧
      IsAlphaEquiv (toGraph (V := ℕ) (toFormulaFull graphN)) graphN ∧
      MillEquiv (toFormulaFull graphN) formulaN := by
  have hlg : graphN.IsLogicalGraph := toGraph_isLogicalGraph formulaN
  have hmill : IsMillGraph graphN := IsMillGraph.of_validUnit (F := formulaN) (by trivial) (.refl _)
  have hnotCIWF : ¬ IsConclusionInWF graphN4 := by
    intro h
    have hc3 : (3 : Fin 4) ∈ graphN4.conclusions := by
      rw [LabelledGraph.mem_conclusions, LabelledGraph.isConclusion_iff]
      refine ⟨Finset.mem_univ 3, fun w hw => ?_⟩
      dsimp only [graphN4] at hw
      omega
    have h03 : graphN4.edges.Adj 0 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have h23 : graphN4.edges.Adj 2 3 := Or.inr (Or.inr ⟨rfl, rfl⟩)
    have h01 : graphN4.edges.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h21 : graphN4.edges.Adj 2 1 := (h 3 hc3 0 2 h03 h23 1).mp h01
    dsimp only [graphN4] at h21
    omega
  have hnotStrong : ¬ graphN.IsStrongLogicalGraph := by
    intro hs
    have hs4 := graphN_isAlphaEquiv_graphN4.isStrongLogicalGraph hs
    have hin := LabelledGraph.isInWellFormed_iff.mp
      (LabelledGraph.isStrongWellFormed_iff.mp
        (LabelledGraph.isStrongLogicalGraph_iff.mp hs4).2).2
    have h21 := (hin 3 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) 1).mp
      (Or.inl ⟨rfl, rfl⟩)
    dsimp only [graphN4] at h21
    omega
  have hnotDecomp : ¬ ∃ (Ls : List (LabelledGraph ℕ String × LabelledGraph ℕ String)),
      (∀ p ∈ Ls, p.2.verts.Nonempty ∧ p.2.edges = ⊥) ∧
      IsAlphaEquiv graphN (LabelledGraph.addList (Ls.map fun p => p.1.implies p.2)) := by
    rintro ⟨Ls, hLs, hα⟩
    have hciwf : IsConclusionInWF (LabelledGraph.addList (Ls.map fun p => p.1.implies p.2)) := by
      apply isConclusionInWF_addList
      intro G hG
      rw [List.mem_map] at hG
      obtain ⟨p, hp, rfl⟩ := hG
      exact isConclusionInWF_implies_of_edgeless (hLs p hp).1 (hLs p hp).2
    exact hnotCIWF ((hα.symm.trans graphN_isAlphaEquiv_graphN4).isConclusionInWF hciwf)
  exact ⟨hlg, hmill, hnotStrong, hnotDecomp, toGraph_toFormulaFull hmill,
    toFormulaFull_toGraph_equiv (V := ℕ) (F := formulaN) (by trivial)⟩

/-! ### Counterexample 2: Oriented 6-Cycle `G_6` Refutes Equation (21) Under One-Way `(WF_→)` -/

/-- Oriented 6-cycle `G_6` on `Fin 6`: sources `0, 1, 2` and sinks `3, 4, 5`, with edges
`0→3, 0→4, 1→4, 1→5, 2→5, 2→3`. Satisfies strictness and one-way `(WF_→)` (`IsLogicalGraph`). -/
public def graphC6 : LabelledGraph (Fin 6) String where
  verts := Finset.univ
  label
    | 0 => some "a"
    | 1 => some "b"
    | 2 => some "c"
    | 3 => some "x"
    | 4 => some "y"
    | 5 => some "z"
  edges := ⟨fun x y =>
    (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 1 ∧ y = 4) ∨
    (x = 1 ∧ y = 5) ∨ (x = 2 ∧ y = 5) ∨ (x = 2 ∧ y = 3)⟩
  mem_verts_iff := fun x => by fin_cases x <;> simp
  edges_mem := fun {x y} _ => ⟨Finset.mem_univ x, Finset.mem_univ y⟩

/-- Structural trichotomy for `toGraph F` on EVERY MILL formula `F` (including unrestricted `1`):
`toGraph F` either has `≤ 1` vertex, is disconnected (`≥ 2` connected components), or contains a
vertex adjacent to EVERY conclusion of `toGraph F`. -/
public theorem toGraph_trichotomy {L : Type v} (F : Formula L) :
    (toGraph (V := ℕ) F).verts.card ≤ 1 ∨
    2 ≤ (toGraph (V := ℕ) F).connectedComponents.length ∨
    ∃ u ∈ (toGraph (V := ℕ) F).verts,
      ∀ c ∈ (toGraph (V := ℕ) F).conclusions, (toGraph (V := ℕ) F).edges.Adj u c := by
  have htrans : ∀ {G₁ G₂ : LabelledGraph ℕ L}, IsAlphaEquiv G₁ G₂ →
      (G₁.verts.card ≤ 1 ∨ 2 ≤ G₁.connectedComponents.length ∨
        ∃ u ∈ G₁.verts, ∀ c ∈ G₁.conclusions, G₁.edges.Adj u c) →
      (G₂.verts.card ≤ 1 ∨ 2 ≤ G₂.connectedComponents.length ∨
        ∃ u ∈ G₂.verts, ∀ c ∈ G₂.conclusions, G₂.edges.Adj u c) := by
    intro G₁ G₂ hα h
    rcases h with h1 | h2 | ⟨u, hu, hall⟩
    · exact Or.inl (hα.card_verts ▸ h1)
    · exact Or.inr (Or.inl (hα.connectedComponents_length_eq ▸ h2))
    · right; right
      obtain ⟨e⟩ := isAlphaEquiv_iff.mp hα
      refine ⟨(e.toEquiv ⟨u, hu⟩).val, (e.toEquiv ⟨u, hu⟩).property, fun c hc => ?_⟩
      have hcV := G₂.conclusions_subset_verts hc
      let c' := e.toEquiv.symm ⟨c, hcV⟩
      have hce : (e.toEquiv c').val = c := congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
      have hc' : c'.val ∈ G₁.conclusions := by
        have hm := LabelledGraph.map_conclusions_alphaEquiv e c'
        rw [hce] at hm; exact hm.mp hc
      have hm := e.map_adj ⟨u, hu⟩ c'
      rw [hce] at hm
      exact hm.mpr (hall c'.val hc')
  induction F with
  | atom l =>
      left
      simp only [toGraph_atom, LabelledGraph.singleton_verts, Finset.card_singleton, le_refl]
  | one =>
      left
      simp only [toGraph_one, LabelledGraph.empty_verts, Finset.card_empty, Nat.zero_le]
  | tensor A B ihA ihB =>
      rw [toGraph_tensor]
      by_cases hA : (toGraph (V := ℕ) A).verts.Nonempty
      · by_cases hB : (toGraph (V := ℕ) B).verts.Nonempty
        · right; left
          have hα : IsAlphaEquiv ((toGraph (V := ℕ) A).add (toGraph (V := ℕ) B))
              ((toGraph (V := ℕ) A).addSum (toGraph (V := ℕ) B)) :=
            (IsAlphaEquiv.of_equiv ((toGraph (V := ℕ) A).addAlphaEquivSum _)).symm
          rw [hα.connectedComponents_length_eq]
          have hL : 1 ≤ (toGraph (V := ℕ) A).connectedComponents.length := by
            obtain ⟨x, hx⟩ := hA
            obtain ⟨C, hC, _⟩ := (toGraph (V := ℕ) A).connectedComponents_spec.2.2.2.1 x hx
            exact List.length_pos_of_mem hC
          have hR : 1 ≤ (toGraph (V := ℕ) B).connectedComponents.length := by
            obtain ⟨y, hy⟩ := hB
            obtain ⟨C, hC, _⟩ := (toGraph (V := ℕ) B).connectedComponents_spec.2.2.2.1 y hy
            exact List.length_pos_of_mem hC
          -- Use `toGraph_shape_of_not_lolli`-style component separation via `sameComp`
          obtain ⟨a, ha⟩ := hA
          obtain ⟨b, hb⟩ := hB
          obtain ⟨Ca, hCa, haCa⟩ := ((toGraph (V := ℕ) A).addSum
            (toGraph (V := ℕ) B)).connectedComponents_spec.2.2.2.1 (.inl a)
            (by rw [LabelledGraph.addSum_verts]; exact Finset.inl_mem_disjSum.mpr ha)
          obtain ⟨Cb, hCb, hbCb⟩ := ((toGraph (V := ℕ) A).addSum
            (toGraph (V := ℕ) B)).connectedComponents_spec.2.2.2.1 (.inr b)
            (by rw [LabelledGraph.addSum_verts]; exact Finset.inr_mem_disjSum.mpr hb)
          have hne : Ca ≠ Cb := by
            intro heq
            subst heq
            have hsc : ((toGraph (V := ℕ) A).addSum (toGraph (V := ℕ) B)).sameComp
                (.inl a) (.inr b) :=
              ((toGraph (V := ℕ) A).addSum (toGraph (V := ℕ) B)).connectedComponents_spec.2.1
                Ca hCa |>.2.2 (.inl a) haCa (.inr b) hbCb
            have hpres : ∀ x y : ℕ ⊕ ℕ,
                Relation.EqvGen ((toGraph (V := ℕ) A).addSum (toGraph (V := ℕ) B)).edges.Adj x y →
                x.isLeft = y.isLeft := by
              intro x y hxy
              induction hxy with
              | @rel p q hpq =>
                  cases p <;> cases q
                  · rfl
                  · exact False.elim (LabelledGraph.addSum_adj_inl_inr _ _ _ _ hpq)
                  · exact False.elim (LabelledGraph.addSum_adj_inr_inl _ _ _ _ hpq)
                  · rfl
              | refl _ => rfl
              | symm _ _ _ ih => exact ih.symm
              | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
            have habs := hpres (.inl a) (.inr b) hsc
            simp at habs
          cases hcs : ((toGraph (V := ℕ) A).addSum (toGraph (V := ℕ) B)).connectedComponents with
          | nil => rw [hcs] at hCa; cases hCa
          | cons X rest =>
              cases rest with
              | nil =>
                  rw [hcs, List.mem_singleton] at hCa hCb
                  exact False.elim (hne (hCa.trans hCb.symm))
              | cons Y ys => simp
        · have hBemp : toGraph (V := ℕ) B = LabelledGraph.empty := by
            have hv := Finset.not_nonempty_iff_eq_empty.mp hB
            apply LabelledGraph.ext_label_edges
            · funext x
              rw [LabelledGraph.label_eq_none_of_notMem (by rw [hv]; exact Finset.notMem_empty x),
                LabelledGraph.empty_label]
            · ext x y
              simp only [LabelledGraph.empty_adj, iff_false]
              intro h; have hx := ((toGraph (V := ℕ) B).edges_mem h).1
              rw [hv] at hx; exact Finset.notMem_empty x hx
          rw [hBemp]
          exact htrans (LabelledGraph.add_empty (toGraph (V := ℕ) A)).symm ihA
      · have hAemp : toGraph (V := ℕ) A = LabelledGraph.empty := by
          have hv := Finset.not_nonempty_iff_eq_empty.mp hA
          apply LabelledGraph.ext_label_edges
          · funext x
            rw [LabelledGraph.label_eq_none_of_notMem (by rw [hv]; exact Finset.notMem_empty x),
              LabelledGraph.empty_label]
          · ext x y
            simp only [LabelledGraph.empty_adj, iff_false]
            intro h; have hx := ((toGraph (V := ℕ) A).edges_mem h).1
            rw [hv] at hx; exact Finset.notMem_empty x hx
        rw [hAemp]
        exact htrans (LabelledGraph.eq9_empty_add (toGraph (V := ℕ) B)).symm ihB
  | lolli A B ihA ihB =>
      rw [toGraph_lolli]
      by_cases hA : (toGraph (V := ℕ) A).verts.Nonempty
      · by_cases hB : (toGraph (V := ℕ) B).verts.Nonempty
        · right; right
          have hAst := (LabelledGraph.isLogicalGraph_iff.mp (toGraph_isLogicalGraph (V := ℕ) A)).1
          have hBst := (LabelledGraph.isLogicalGraph_iff.mp (toGraph_isLogicalGraph (V := ℕ) B)).1
          obtain ⟨u, hu⟩ := hAst.conclusions_nonempty hA
          have hBconc := hBst.conclusions_nonempty hB
          refine ⟨VertexNameSpace.inl u,
            by rw [LabelledGraph.implies_verts, LabelledGraph.mem_add_verts]
               exact Or.inl ⟨u, (toGraph (V := ℕ) A).conclusions_subset_verts hu, rfl⟩,
            fun c hc => ?_⟩
          rw [LabelledGraph.mem_conclusions_implies_of_nonempty hBconc] at hc
          obtain ⟨k, hk, rfl⟩ := hc
          exact LabelledGraph.implies_adj.mpr (Or.inr (Or.inr ⟨u, hu, k, hk, rfl, rfl⟩))
        · have hBemp : toGraph (V := ℕ) B = LabelledGraph.empty := by
            have hv := Finset.not_nonempty_iff_eq_empty.mp hB
            apply LabelledGraph.ext_label_edges
            · funext x
              rw [LabelledGraph.label_eq_none_of_notMem (by rw [hv]; exact Finset.notMem_empty x),
                LabelledGraph.empty_label]
            · ext x y
              simp only [LabelledGraph.empty_adj, iff_false]
              intro h; have hx := ((toGraph (V := ℕ) B).edges_mem h).1
              rw [hv] at hx; exact Finset.notMem_empty x hx
          rw [hBemp]
          exact htrans (LabelledGraph.implies_empty (toGraph (V := ℕ) A)).symm ihA
      · have hAemp : toGraph (V := ℕ) A = LabelledGraph.empty := by
          have hv := Finset.not_nonempty_iff_eq_empty.mp hA
          apply LabelledGraph.ext_label_edges
          · funext x
            rw [LabelledGraph.label_eq_none_of_notMem (by rw [hv]; exact Finset.notMem_empty x),
              LabelledGraph.empty_label]
          · ext x y
            simp only [LabelledGraph.empty_adj, iff_false]
            intro h; have hx := ((toGraph (V := ℕ) A).edges_mem h).1
            rw [hv] at hx; exact Finset.notMem_empty x hx
        rw [hAemp]
        exact htrans (LabelledGraph.empty_implies (toGraph (V := ℕ) B)).symm ihB

/-- Formalization Note disproof 2 (`paper.md:375`, Eq (21)): the oriented 6-cycle `graphC6`
satisfies repaired Definition 1 (`IsLogicalGraph`), yet is not vertex alpha-equivalent to
`⟦F⟧_G` for ANY MILL formula `F` (with or without `1`), refuting Equation (21) on arbitrary
one-way well-formed logical graphs. -/
public theorem graphC6_isLogicalGraph_not_in_toGraph_range :
    graphC6.IsLogicalGraph ∧
      ∀ (F : Formula String), ¬ IsAlphaEquiv (toGraph (V := ℕ) F) graphC6 := by
  have hstrict : graphC6.IsStrict := by
    rw [LabelledGraph.isStrict_iff_acyclic]
    have hstep : ∀ x y : Fin 6, graphC6.edges.Adj x y → x.val < 3 ∧ 3 ≤ y.val := by
      intro x y h
      dsimp only [graphC6] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        omega
    have htr : ∀ x y : Fin 6, Relation.TransGen graphC6.edges.Adj x y → x.val < 3 ∧ 3 ≤ y.val := by
      intro x y h
      induction h with
      | single h1 => exact hstep _ _ h1
      | tail _ h2 ih => exact ⟨ih.1, (hstep _ _ h2).2⟩
    exact ⟨fun x hx => by have := htr x x hx; omega⟩
  have hwf : graphC6.IsWellFormed := by
    rw [LabelledGraph.isWellFormed_iff]
    intro x y z hxy hxz w
    have hy3 : 3 ≤ y.val := by
      dsimp only [graphC6] at hxy
      rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hz3 : 3 ≤ z.val := by
      dsimp only [graphC6] at hxz
      rcases hxz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    refine iff_of_false (fun h => ?_) (fun h => ?_) <;>
      (dsimp only [graphC6] at h
       rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  refine ⟨LabelledGraph.isLogicalGraph_iff.mpr ⟨hstrict, hwf⟩, fun F hα => ?_⟩
  have htri := toGraph_trichotomy F
  rcases htri with hcard | hcomp | ⟨u, hu, hall⟩
  · have h6 : graphC6.verts.card = 6 := by decide
    rw [hα.card_verts, h6] at hcard
    omega
  · -- `graphC6` is connected: every vertex is in the same undirected component as `0`.
    have h03 : graphC6.sameComp 0 3 := Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)
    have h04 : graphC6.sameComp 0 4 := Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h14 : graphC6.sameComp 1 4 := Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h15 : graphC6.sameComp 1 5 :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have h23 : graphC6.sameComp 2 3 :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    have hall0 : ∀ x : Fin 6, graphC6.sameComp 0 x := fun x => by
      fin_cases x
      · exact Relation.EqvGen.refl 0
      · exact Relation.EqvGen.trans _ 4 _ h04 (Relation.EqvGen.symm _ _ h14)
      · exact Relation.EqvGen.trans _ 3 _ h03 (Relation.EqvGen.symm _ _ h23)
      · exact h03
      · exact h04
      · exact Relation.EqvGen.trans _ 1 _
          (Relation.EqvGen.trans _ 4 _ h04 (Relation.EqvGen.symm _ _ h14)) h15
    have hlen1 : graphC6.connectedComponents.length ≤ 1 := by
      obtain ⟨hnd, hspec, hdisj, _, _⟩ := graphC6.connectedComponents_spec
      cases hcs : graphC6.connectedComponents with
      | nil => simp
      | cons A rest =>
          cases rest with
          | nil => simp
          | cons B bs =>
              have hA : A ∈ graphC6.connectedComponents := by rw [hcs]; exact List.mem_cons_self
              have hB : B ∈ graphC6.connectedComponents := by
                rw [hcs]; exact List.mem_cons_of_mem A List.mem_cons_self
              rw [hcs, List.nodup_cons] at hnd
              have hne : A ≠ B := fun h => hnd.1 (h ▸ List.mem_cons_self)
              obtain ⟨⟨a, ha⟩, _, _⟩ := hspec A hA
              obtain ⟨⟨b, hb⟩, _, _⟩ := hspec B hB
              have hab : graphC6.sameComp a b :=
                Relation.EqvGen.trans _ 0 _ (Relation.EqvGen.symm _ _ (hall0 a)) (hall0 b)
              have hbA : b ∈ A := by
                obtain ⟨x, _, hx⟩ := (LabelledGraph.mem_connectedComponents_iff graphC6 A).mp hA
                exact (hx b).mpr ⟨Finset.mem_univ b,
                  Relation.EqvGen.trans _ a _ ((hx a).mp ha).2 hab⟩
              exact False.elim (Finset.disjoint_left.mp (hdisj A hA B hB hne) hbA hb)
    rw [hα.connectedComponents_length_eq] at hcomp
    omega
  · obtain ⟨e⟩ := isAlphaEquiv_iff.mp hα
    let u' := (e.toEquiv ⟨u, hu⟩).val
    have hconc345 : ∀ k : Fin 6, 3 ≤ k.val → k ∈ graphC6.conclusions := by
      intro k hk
      rw [LabelledGraph.mem_conclusions, LabelledGraph.isConclusion_iff]
      refine ⟨Finset.mem_univ k, fun w hw => ?_⟩
      dsimp only [graphC6] at hw
      rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hu_adj : ∀ k : Fin 6, 3 ≤ k.val → graphC6.edges.Adj u' k := by
      intro k hk
      let k' := e.toEquiv.symm ⟨k, Finset.mem_univ k⟩
      have hke : (e.toEquiv k').val = k := congr_arg Subtype.val (e.toEquiv.apply_symm_apply _)
      have hk' : k'.val ∈ (toGraph (V := ℕ) F).conclusions := by
        have hm := LabelledGraph.map_conclusions_alphaEquiv e k'
        rw [hke] at hm; exact hm.mp (hconc345 k hk)
      have hm := e.map_adj ⟨u, hu⟩ k'
      rw [hke] at hm
      exact hm.mpr (hall k'.val hk')
    have h3 := hu_adj 3 (by decide)
    have h4 := hu_adj 4 (by decide)
    have h5 := hu_adj 5 (by decide)
    simp only [graphC6, Fin.reduceEq, and_true, and_false, or_false, false_or] at h3 h4 h5
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> omega

/-! ### Counterexamples 3 & 4: Unrestricted Unit `1` Breaks Equation (22) and Currying -/

/-- Under Equations (14), (16), (17) (`paper.md:347-350`), `⟦a ⊸ 1⟧_G ≃ ⟦a⟧_G`. -/
public theorem toGraph_atom_lolli_one_alphaEquiv {V : Type u} {L : Type v} [VertexNameSpace V]
    (a : L) :
    IsAlphaEquiv (toGraph (V := V) (.lolli (.atom a) .one)) (toGraph (V := V) (.atom a)) := by
  rw [toGraph_lolli, toGraph_one]
  exact LabelledGraph.implies_empty (toGraph (V := V) (.atom a))

/-- Formalization Note disproof 3 (`paper.md:376`, Eq (22)): with unrestricted unit `1`, NO
alpha-equivalence-invariant decoder can invert `toGraph` modulo `MillEquiv` on all MILL formulas
(witnessed by `a ⊸ 1` vs `a`, whose graphs are alpha-equivalent while their `ℤ`-weights differ). -/
public theorem no_left_inverse_toGraph_with_one {V : Type u} {L : Type v}
    [VertexNameSpace V] [Nonempty L]
    (decode : LabelledGraph V L → Formula L)
    (hinv : ∀ G H, IsAlphaEquiv G H → MillEquiv (decode G) (decode H)) :
    ¬ ∀ F : Formula L, MillEquiv (decode (toGraph (V := V) F)) F := by
  intro hall
  obtain ⟨a⟩ := ‹Nonempty L›
  have h1 := hall (.lolli (.atom a) .one)
  have h2 := hall (.atom a)
  have h3 := hinv _ _ (toGraph_atom_lolli_one_alphaEquiv (V := V) a)
  exact not_millEquiv_atom_lolli_one a (h1.symm.trans (h3.trans h2))

/-- Formalization Note disproof 4 (`paper.md:347-350`): `(a ⊗ b) ⊸ 1 ⇔ a ⊸ (b ⊸ 1)` in MILL, yet
their logical graphs under Equations (14)–(17) have 0 edges vs ≥ 1 edge and are NOT vertex
alpha-equivalent. -/
public theorem toGraph_curry_one_not_alphaEquiv {V : Type u} {L : Type v} [VertexNameSpace V]
    (a b : L) :
    MillEquiv (.lolli (.tensor (.atom a) (.atom b)) .one)
      (.lolli (.atom a) (.lolli (.atom b) .one)) ∧
    ¬ IsAlphaEquiv (toGraph (V := V) (.lolli (.tensor (.atom a) (.atom b)) .one))
      (toGraph (V := V) (.lolli (.atom a) (.lolli (.atom b) .one))) := by
  refine ⟨millEquiv_curry (.atom a) (.atom b) .one, fun hα => ?_⟩
  obtain ⟨e⟩ := isAlphaEquiv_iff.mp hα
  -- RHS has an edge `inl base → inr (inl base)`
  let xR : V := VertexNameSpace.inl VertexNameSpace.base
  let yR : V := VertexNameSpace.inr (VertexNameSpace.inl VertexNameSpace.base)
  have hyR_conc : VertexNameSpace.inl VertexNameSpace.base ∈
      (toGraph (V := V) (.lolli (.atom b) .one)).conclusions := by
    rw [toGraph_lolli, toGraph_one, LabelledGraph.implies_empty_eq_add,
      LabelledGraph.mem_conclusions_add]
    exact Or.inl ⟨VertexNameSpace.base, by simp [toGraph_atom], rfl⟩
  have hadjR : (toGraph (V := V) (.lolli (.atom a) (.lolli (.atom b) .one))).edges.Adj xR yR := by
    rw [toGraph_lolli, LabelledGraph.implies_adj]
    exact Or.inr (Or.inr ⟨VertexNameSpace.base, by simp [toGraph_atom],
      VertexNameSpace.inl VertexNameSpace.base, hyR_conc, rfl, rfl⟩)
  have hxRV := ((toGraph (V := V) (.lolli (.atom a) (.lolli (.atom b) .one))).edges_mem hadjR).1
  have hyRV := ((toGraph (V := V) (.lolli (.atom a) (.lolli (.atom b) .one))).edges_mem hadjR).2
  let xL := e.toEquiv.symm ⟨xR, hxRV⟩
  let yL := e.toEquiv.symm ⟨yR, hyRV⟩
  have hadjL : (toGraph (V := V) (.lolli (.tensor (.atom a) (.atom b)) .one)).edges.Adj
      xL.val yL.val := by
    have hm := e.map_adj xL yL
    have hx := congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨xR, hxRV⟩)
    have hy := congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨yR, hyRV⟩)
    rw [hx, hy] at hm
    exact hm.mp hadjR
  -- LHS has NO edges at all
  have hno : ∀ u w,
      ¬ (toGraph (V := V) (.lolli (.tensor (.atom a) (.atom b)) .one)).edges.Adj u w :=
    fun u w h => by
      rw [toGraph_lolli, toGraph_one, LabelledGraph.implies_empty_eq_add, LabelledGraph.add_adj]
        at h
      simp only [toGraph_tensor, LabelledGraph.add_adj, toGraph_atom, LabelledGraph.singleton_adj,
        LabelledGraph.empty_adj, and_false, exists_false, or_self] at h
  exact hno xL.val yL.val hadjL

/-! ### Figure 1 Verification (`paper.md:386`) and Joint Non-Vacuity Witnesses -/

/-- `H → K` is a strongly well-formed logical graph whenever `H` is strongly well-formed and `K`
is edgeless (`K.edges = ⊥`). -/
public theorem LabelledGraph.implies_isStrongLogicalGraph_of_edgeless {V : Type u} {L : Type v}
    [VertexNameSpace V] {H K : LabelledGraph V L} (hH : H.IsStrongLogicalGraph)
    (hKedg : K.edges = ⊥) : (H.implies K).IsStrongLogicalGraph := by
  have hKst : K.IsStrict := by
    rw [isStrict_iff_acyclic]
    refine ⟨fun _ hx => ?_⟩
    cases hx with
    | single h => rw [hKedg] at h; exact h
    | tail _ h => rw [hKedg] at h; exact h
  have hKwf : K.IsWellFormed := by
    rw [isWellFormed_iff]; intro _ _ _ h; rw [hKedg] at h; exact False.elim h
  have hHlg : H.IsLogicalGraph :=
    isLogicalGraph_iff.mpr ⟨(isStrongLogicalGraph_iff.mp hH).1,
      (isStrongWellFormed_iff.mp (isStrongLogicalGraph_iff.mp hH).2).1⟩
  have hlg := implies_isLogicalGraph hHlg (isLogicalGraph_iff.mpr ⟨hKst, hKwf⟩)
  rw [isStrongLogicalGraph_iff, isStrongWellFormed_iff, isInWellFormed_iff]
  refine ⟨(isLogicalGraph_iff.mp hlg).1, (isLogicalGraph_iff.mp hlg).2, ?_⟩
  intro x y z hyx hzx w
  rw [implies_adj] at hyx hzx
  rcases hyx with ⟨a₁, b₁, rfl, rfl, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨a₁, ha₁, b₁, hb₁, rfl, rfl⟩
  · rcases hzx with ⟨a₂, b₂, rfl, hb₂, h2⟩ | ⟨_, b₂, _, hb₂, _⟩ | ⟨_, _, _, _, _, hb₂⟩
    · rw [VertexNameSpace.inl.injective hb₂] at h2
      have hHin := isInWellFormed_iff.mp
        (isStrongWellFormed_iff.mp (isStrongLogicalGraph_iff.mp hH).2).2
      have hsame := hHin b₁ a₁ a₂ h1 h2
      have ha₁_notC : a₁ ∉ H.conclusions := fun hc =>
        (isConclusion_iff.mp (mem_conclusions.mp hc)).2 b₁ h1
      have ha₂_notC : a₂ ∉ H.conclusions := fun hc =>
        (isConclusion_iff.mp (mem_conclusions.mp hc)).2 b₁ h2
      rw [implies_adj, implies_adj]
      constructor
      · rintro (⟨p, q, hp, rfl, hpq⟩ | ⟨p, _, hp, _, _⟩ | ⟨p, hpC, _, _, hp, _⟩)
        · exact Or.inl ⟨a₂, q, rfl, rfl, (hsame q).mp (VertexNameSpace.inl.injective hp ▸ hpq)⟩
        · exact False.elim (VertexNameSpace.disjoint a₁ p hp.symm)
        · exact False.elim (ha₁_notC (VertexNameSpace.inl.injective hp ▸ hpC))
      · rintro (⟨p, q, hp, rfl, hpq⟩ | ⟨p, _, hp, _, _⟩ | ⟨p, hpC, _, _, hp, _⟩)
        · exact Or.inl ⟨a₁, q, rfl, rfl, (hsame q).mpr (VertexNameSpace.inl.injective hp ▸ hpq)⟩
        · exact False.elim (VertexNameSpace.disjoint a₂ p hp.symm)
        · exact False.elim (ha₂_notC (VertexNameSpace.inl.injective hp ▸ hpC))
    · exact False.elim (VertexNameSpace.disjoint b₁ b₂ hb₂.symm)
    · exact False.elim (VertexNameSpace.disjoint b₁ _ hb₂.symm)
  · rw [hKedg] at h1; exact False.elim h1
  · rcases hzx with ⟨_, b₂, _, hb₂, _⟩ | ⟨_, _, _, _, h2⟩ | ⟨a₂, ha₂, _, _, rfl, _⟩
    · exact False.elim (VertexNameSpace.disjoint b₂ b₁ hb₂)
    · rw [hKedg] at h2; exact False.elim h2
    · have hout : ∀ a ∈ H.conclusions, (H.implies K).edges.Adj (VertexNameSpace.inl a) w ↔
          ∃ k ∈ K.conclusions, VertexNameSpace.inr k = w := by
        intro a ha
        rw [implies_adj]
        constructor
        · rintro (⟨p, q, hp, _, hpq⟩ | ⟨p, _, hp, _, _⟩ | ⟨_, _, k, hk, _, hkw⟩)
          · exact False.elim ((isConclusion_iff.mp (mem_conclusions.mp ha)).2 q
              (VertexNameSpace.inl.injective hp ▸ hpq))
          · exact False.elim (VertexNameSpace.disjoint a p hp.symm)
          · exact ⟨k, hk, hkw⟩
        · rintro ⟨k, hk, rfl⟩
          exact Or.inr (Or.inr ⟨a, ha, k, hk, rfl, rfl⟩)
      rw [hout a₁ ha₁, hout a₂ ha₂]

/-- Figure 1, Graph `A` (`paper.md:386`): `(f ⊸ g) ⊗ (((a ⊸ (b ⊗ c)) ⊗ d) ⊸ e)`. -/
@[expose]
public def formulaFig1A : Formula String :=
  .tensor (.lolli (.atom "f") (.atom "g"))
    (.lolli (.tensor (.lolli (.atom "a") (.tensor (.atom "b") (.atom "c"))) (.atom "d"))
      (.atom "e"))

/-- Figure 1, Graph `B` (`paper.md:386`): `(a ⊗ b) ⊸ (b ⊗ c)`. -/
@[expose]
public def formulaFig1B : Formula String :=
  .lolli (.tensor (.atom "a") (.atom "b")) (.tensor (.atom "b") (.atom "c"))

/-- Figure 1 Graph `A` (`paper.md:386`) is strongly well-formed and satisfies Equations (21)–(22)
under both `toFormulaClique` and `toFormulaFull`. -/
public theorem figure1_graphA_verified :
    let G := toGraph (V := ℕ) formulaFig1A
    G.IsStrongLogicalGraph ∧ IsMillGraph G ∧
      IsAlphaEquiv (toGraph (V := ℕ) (toFormulaClique G)) G ∧
      MillEquiv (toFormulaClique G) formulaFig1A ∧
      IsAlphaEquiv (toGraph (V := ℕ) (toFormulaFull G)) G ∧
      MillEquiv (toFormulaFull G) formulaFig1A := by
  have hsing : ∀ l : String, (toGraph (V := ℕ) (.atom l)).edges = ⊥ := fun l => by
    ext x y; simp only [toGraph_atom, LabelledGraph.singleton_adj, Digraph.bot_adj]
  have hbc : (toGraph (V := ℕ) (.tensor (.atom "b") (.atom "c"))).edges = ⊥ := by
    ext x y
    simp only [toGraph_tensor, toGraph_atom, LabelledGraph.add_adj, LabelledGraph.singleton_adj,
      and_false, exists_false, or_self, Digraph.bot_adj]
  have hfg : (toGraph (V := ℕ) (.lolli (.atom "f") (.atom "g"))).IsStrongLogicalGraph := by
    rw [toGraph_lolli, toGraph_atom]
    exact LabelledGraph.implies_isStrongLogicalGraph_of_edgeless
      (LabelledGraph.singleton_isStrongLogicalGraph "f") (hsing "g")
  have habc : (toGraph (V := ℕ)
      (.lolli (.atom "a") (.tensor (.atom "b") (.atom "c")))).IsStrongLogicalGraph := by
    rw [toGraph_lolli, toGraph_atom]
    exact LabelledGraph.implies_isStrongLogicalGraph_of_edgeless
      (LabelledGraph.singleton_isStrongLogicalGraph "a") hbc
  have hleft : (toGraph (V := ℕ)
      (.tensor (.lolli (.atom "a") (.tensor (.atom "b") (.atom "c")))
        (.atom "d"))).IsStrongLogicalGraph := by
    rw [toGraph_tensor, toGraph_atom]
    exact LabelledGraph.add_isStrongLogicalGraph habc
      (LabelledGraph.singleton_isStrongLogicalGraph "d")
  have hright : (toGraph (V := ℕ)
      (.lolli (.tensor (.lolli (.atom "a") (.tensor (.atom "b") (.atom "c"))) (.atom "d"))
        (.atom "e"))).IsStrongLogicalGraph := by
    rw [toGraph_lolli]
    exact LabelledGraph.implies_isStrongLogicalGraph_of_edgeless hleft (hsing "e")
  have hS : (toGraph (V := ℕ) formulaFig1A).IsStrongLogicalGraph := by
    dsimp only [formulaFig1A]
    rw [toGraph_tensor]
    exact LabelledGraph.add_isStrongLogicalGraph hfg hright
  have hV : formulaFig1A.ValidUnit := by trivial
  exact ⟨hS, hS.isMillGraph, toGraph_toFormulaClique hS, toFormulaClique_toGraph_equiv hV hS,
    toGraph_toFormulaFull hS.isMillGraph, toFormulaFull_toGraph_equiv hV⟩

/-- Figure 1 Graph `B` (`paper.md:386`) is strongly well-formed and satisfies Equations (21)–(22)
under both `toFormulaClique` and `toFormulaFull`. -/
public theorem figure1_graphB_verified :
    let G := toGraph (V := ℕ) formulaFig1B
    G.IsStrongLogicalGraph ∧ IsMillGraph G ∧
      IsAlphaEquiv (toGraph (V := ℕ) (toFormulaClique G)) G ∧
      MillEquiv (toFormulaClique G) formulaFig1B ∧
      IsAlphaEquiv (toGraph (V := ℕ) (toFormulaFull G)) G ∧
      MillEquiv (toFormulaFull G) formulaFig1B := by
  have hbc : (toGraph (V := ℕ) (.tensor (.atom "b") (.atom "c"))).edges = ⊥ := by
    ext x y
    simp only [toGraph_tensor, toGraph_atom, LabelledGraph.add_adj, LabelledGraph.singleton_adj,
      and_false, exists_false, or_self, Digraph.bot_adj]
  have hab : (toGraph (V := ℕ) (.tensor (.atom "a") (.atom "b"))).IsStrongLogicalGraph := by
    rw [toGraph_tensor, toGraph_atom, toGraph_atom]
    exact LabelledGraph.add_isStrongLogicalGraph
      (LabelledGraph.singleton_isStrongLogicalGraph "a")
      (LabelledGraph.singleton_isStrongLogicalGraph "b")
  have hS : (toGraph (V := ℕ) formulaFig1B).IsStrongLogicalGraph := by
    dsimp only [formulaFig1B]
    rw [toGraph_lolli]
    exact LabelledGraph.implies_isStrongLogicalGraph_of_edgeless hab hbc
  have hV : formulaFig1B.ValidUnit := by trivial
  exact ⟨hS, hS.isMillGraph, toGraph_toFormulaClique hS, toFormulaClique_toGraph_equiv hV hS,
    toGraph_toFormulaFull hS.isMillGraph, toFormulaFull_toGraph_equiv hV⟩

end

end Papers.arxiv_2208_03194
