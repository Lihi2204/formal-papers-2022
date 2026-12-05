module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_05124.Defs
public import Papers.arxiv_2210_05124.Monodromy
public import Papers.arxiv_2210_05124.SimplexPairing
public import Papers.arxiv_2210_05124.VineyardUpdates

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Connected.Basic

/-!
# Compatible Cellular Sheaves and Stratification 1-Complexes

Formalization of Section 6 of Hickok (`arXiv:2210.05124v2`, lines 724–868), proved under standard
Lean axioms (the running monodromy example `\label{ex:sheaf}`, and
unreduced-chain counterexample live in `CompatibleSheafExample`):

1. **Topological 1-complex of a stratification**: `SheafGraphEdge`,
   `SheafGraphCell`, `SheafGraphSpace`, `sheafGraphCellComplex` verifying all 8 fields of
   `CellComplex`, `finite_faces_of_compactSpace`, and exact `facePreorder` characterizations.
2. **Compatible cellular sheaves**: `stratumIdx`,
   `IsCompatibleCellularSheaf`, `mkCompatibleCellularSheafOfChains`, and
   `mkCompatibleCellularSheaf`.
3. **Edge-value constancy and sections**:
   `evalBirthDeathEntry_compatibleSheaf_edge` and `globalSection_pdBundle_of_compatibleSheaf`.

## Main declarations
- `Papers.arxiv_2210_05124.SheafGraphEdge`, `Papers.arxiv_2210_05124.SheafGraphCell`,
  `Papers.arxiv_2210_05124.SheafGraphSpace`, `Papers.arxiv_2210_05124.sheafGraphCellComplex`,
  `Papers.arxiv_2210_05124.finite_faces_of_compactSpace`.
- `Papers.arxiv_2210_05124.stratumIdx`,
  `Papers.arxiv_2210_05124.IsCompatibleCellularSheaf`,
  `Papers.arxiv_2210_05124.mkCompatibleCellularSheafOfChains`,
  `Papers.arxiv_2210_05124.mkCompatibleCellularSheaf`.
- `Papers.arxiv_2210_05124.evalBirthDeathEntry_compatibleSheaf_edge`,
  `Papers.arxiv_2210_05124.pdSectionOfCompatibleSection`,
  `Papers.arxiv_2210_05124.globalSection_pdBundle_of_compatibleSheaf`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`, lines 724–868)
- `\label{def:sheaf}`: `SheafGraphEdge`, `SheafGraphCell`, `SheafGraphSpace`,
  `sheafGraphCellComplex`, `IsCompatibleCellularSheaf`, `mkCompatibleCellularSheaf`.
- `\label{lem:f_edge}`, `\label{prop:discrete_secs}`:
  `evalBirthDeathEntry_compatibleSheaf_edge`, `globalSection_pdBundle_of_compatibleSheaf`.

## Formalization notes
Unreduced adjacent-transposition chains in `\eqref{eq:bijection_def}` and Definition 6.1 fail
Lemma 6.3 on `A_{12} \subseteq \overline{Q_2}`; see
`IsReducedTranspositionChain`, `CompatibleSheafExample`, and `Papers/arxiv_2210_05124/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2210_05124

open CategoryTheory Set Topology
open scoped ContDiff Manifold

/-! ### 1. Topological 1-Complex of a Manifold Stratification -/

section SheafGraphComplex

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {n : ℕ}

/-- Oriented edge `e_{β, α}` in the stratification graph `G`, witnessing that `β ≠ α` and
`β.1 ⊆ closure α.1`. -/
abbrev SheafGraphEdge (S : ManifoldStratification I B n) : Type _ :=
  {e : S.Stratum × S.Stratum // e.1 ≠ e.2 ∧ e.1.1 ⊆ closure e.2.1}

/-- Cells of the stratification 1-complex `G`: vertices `inl α` (`0`-cells) and edges
`inr e` (`1`-cells). -/
inductive SheafGraphCell (S : ManifoldStratification I B n) : Type _
  | inl (α : S.Stratum) : SheafGraphCell S
  | inr (e : SheafGraphEdge S) : SheafGraphCell S

/-- Combinatorial face relation `c₁ ≤ c₂` on `SheafGraphCell S`: `v_α ≤ v_α`,
`v_{e.1.1}, v_{e.1.2} ≤ e`, and `e ≤ e`. -/
@[expose] def sheafGraphCellLe (S : ManifoldStratification I B n) :
    SheafGraphCell S → SheafGraphCell S → Prop
  | .inl β, .inl γ => β = γ
  | .inl β, .inr e => β = e.1.1 ∨ β = e.1.2
  | .inr _, .inl _ => False
  | .inr e₁, .inr e₂ => e₁ = e₂

/-- Face preorder on `SheafGraphCell S`, agreeing with
`(sheafGraphCellComplex S hfin).facePreorder`. -/
@[instance_reducible] instance instPreorderSheafGraphCell
    (S : ManifoldStratification I B n) : Preorder (SheafGraphCell S) where
  le := sheafGraphCellLe S
  le_refl c := by cases c <;> simp only [sheafGraphCellLe]
  le_trans c₁ c₂ c₃ h₁ h₂ := by
    cases c₁ with
    | inl β =>
      cases c₂ with
      | inl γ =>
        cases c₃ with
        | inl δ => exact h₁.trans h₂
        | inr e₃ => exact h₁ ▸ h₂
      | inr e₂ =>
        cases c₃ with
        | inl δ => exact False.elim h₂
        | inr e₃ => exact h₂ ▸ h₁
    | inr e₁ =>
      cases c₂ with
      | inl γ => exact False.elim h₁
      | inr e₂ =>
        cases c₃ with
        | inl δ => exact False.elim h₂
        | inr e₃ => exact h₁.trans h₂

@[simp] lemma sheafGraphCell_inl_le_inl_iff {S : ManifoldStratification I B n}
    (β γ : S.Stratum) : (SheafGraphCell.inl β : SheafGraphCell S) ≤ .inl γ ↔ β = γ := Iff.rfl

@[simp] lemma sheafGraphCell_inl_le_inr_iff {S : ManifoldStratification I B n}
    (β : S.Stratum) (e : SheafGraphEdge S) :
    (SheafGraphCell.inl β : SheafGraphCell S) ≤ .inr e ↔ β = e.1.1 ∨ β = e.1.2 := Iff.rfl

@[simp] lemma sheafGraphCell_inr_le_inr_iff {S : ManifoldStratification I B n}
    (e₁ e₂ : SheafGraphEdge S) :
    (SheafGraphCell.inr e₁ : SheafGraphCell S) ≤ .inr e₂ ↔ e₁ = e₂ := Iff.rfl

@[simp] lemma not_sheafGraphCell_inr_le_inl {S : ManifoldStratification I B n}
    (e : SheafGraphEdge S) (γ : S.Stratum) :
    ¬ ((SheafGraphCell.inr e : SheafGraphCell S) ≤ .inl γ) := id

lemma sheafGraphCell_edge_left_le {S : ManifoldStratification I B n} (e : SheafGraphEdge S) :
    (SheafGraphCell.inl e.1.1 : SheafGraphCell S) ≤ .inr e := Or.inl rfl

lemma sheafGraphCell_edge_right_le {S : ManifoldStratification I B n} (e : SheafGraphEdge S) :
    (SheafGraphCell.inl e.1.2 : SheafGraphCell S) ≤ .inr e := Or.inr rfl

/-- Canonical normal-form map collapsing edge endpoints `(e, 0)` and `(e, 1)` to vertices. -/
noncomputable def sheafGraphCanon (S : ManifoldStratification I B n) :
    S.Stratum ⊕ (SheafGraphEdge S × Set.Icc (0 : ℝ) 1) →
      S.Stratum ⊕ (SheafGraphEdge S × Set.Ioo (0 : ℝ) 1)
  | .inl α => .inl α
  | .inr (e, t) =>
      if h0 : t.1 = 0 then .inl e.1.1
      else if h1 : t.1 = 1 then .inl e.1.2
      else .inr (e, ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩)

/-- Quotient setoid on `S.Stratum ⊕ (SheafGraphEdge S × [0, 1])` identifying edge endpoints. -/
noncomputable def sheafGraphSetoid (S : ManifoldStratification I B n) :
    Setoid (S.Stratum ⊕ (SheafGraphEdge S × Set.Icc (0 : ℝ) 1)) :=
  Setoid.ker (sheafGraphCanon S)

/-- Topological 1-complex `G` associated to a stratification `S`, obtained as the quotient of
`S.Stratum ⊔ (SheafGraphEdge S × [0, 1])` identifying `(e, 0) ~ e.1.1` and `(e, 1) ~ e.1.2`. -/
@[expose] def SheafGraphSpace (S : ManifoldStratification I B n) : Type _ :=
  Quotient (sheafGraphSetoid S)

noncomputable instance instTopologicalSpaceSheafGraphSpace (S : ManifoldStratification I B n) :
    TopologicalSpace (SheafGraphSpace S) :=
  TopologicalSpace.coinduced (Quotient.mk (sheafGraphSetoid S))
    (@instTopologicalSpaceSum _ _ ⊥ (@instTopologicalSpaceProd _ _ ⊥ inferInstance))

/-- Vertex embedding `v_α ↦ G` in `SheafGraphSpace S`. -/
noncomputable def graphVertex (S : ManifoldStratification I B n) (α : S.Stratum) :
    SheafGraphSpace S :=
  Quotient.mk (sheafGraphSetoid S) (.inl α)

/-- Edge characteristic map `[0, 1] → G` along `e : SheafGraphEdge S`. -/
noncomputable def graphEdgeMap (S : ManifoldStratification I B n) (e : SheafGraphEdge S)
    (t : Set.Icc (0 : ℝ) 1) : SheafGraphSpace S :=
  Quotient.mk (sheafGraphSetoid S) (.inr (e, t))

private noncomputable def sheafGraphToNorm (S : ManifoldStratification I B n) :
    SheafGraphSpace S → S.Stratum ⊕ (SheafGraphEdge S × Set.Ioo (0 : ℝ) 1) :=
  Quotient.lift (sheafGraphCanon S) fun _ _ h ↦ h

private lemma sheafGraphToNorm_vertex (S : ManifoldStratification I B n) (α : S.Stratum) :
    sheafGraphToNorm S (graphVertex S α) = .inl α := rfl

private lemma sheafGraphToNorm_edgeMap (S : ManifoldStratification I B n) (e : SheafGraphEdge S)
    (t : Set.Ioo (0 : ℝ) 1) :
    sheafGraphToNorm S (graphEdgeMap S e ⟨t.1, t.2.1.le, t.2.2.le⟩) = .inr (e, t) := by
  change sheafGraphCanon S (.inr (e, ⟨t.1, t.2.1.le, t.2.2.le⟩)) = .inr (e, t)
  dsimp only [sheafGraphCanon]
  rw [dite_eq_right (ne_of_gt t.2.1), dite_eq_right (ne_of_lt t.2.2)]

private lemma sheafGraphToNorm_edgeMap_eq_inl_iff {S : ManifoldStratification I B n}
    {e : SheafGraphEdge S} {t : Set.Icc (0 : ℝ) 1} {α : S.Stratum} :
    sheafGraphToNorm S (graphEdgeMap S e t) = .inl α ↔
      (t.1 = 0 ∧ e.1.1 = α) ∨ (t.1 = 1 ∧ e.1.2 = α) := by
  change sheafGraphCanon S (.inr (e, t)) = .inl α ↔ _
  dsimp only [sheafGraphCanon]
  by_cases h0 : t.1 = 0
  · rw [dite_eq_left h0, Sum.inl.injEq]; simp [h0]
  · by_cases h1 : t.1 = 1
    · rw [dite_eq_right h0, dite_eq_left h1, Sum.inl.injEq]; simp [h1]
    · rw [dite_eq_right h0, dite_eq_right h1]; simp [h0, h1]

private lemma sheafGraphToNorm_edgeMap_eq_inr_iff {S : ManifoldStratification I B n}
    {e₁ e₂ : SheafGraphEdge S} {t₁ : Set.Ioo (0 : ℝ) 1} {t₂ : Set.Icc (0 : ℝ) 1} :
    sheafGraphToNorm S (graphEdgeMap S e₂ t₂) = .inr (e₁, t₁) ↔ e₂ = e₁ ∧ t₂.1 = t₁.1 := by
  change sheafGraphCanon S (.inr (e₂, t₂)) = .inr (e₁, t₁) ↔ _
  dsimp only [sheafGraphCanon]
  by_cases h0 : t₂.1 = 0
  · rw [dite_eq_left h0]
    simp only [reduceCtorEq, false_iff, not_and, h0]
    exact fun _ heq ↦ (ne_of_lt t₁.2.1) heq
  · by_cases h1 : t₂.1 = 1
    · rw [dite_eq_right h0, dite_eq_left h1]
      simp only [reduceCtorEq, false_iff, not_and, h1]
      exact fun _ heq ↦ (ne_of_gt t₁.2.2) heq
    · rw [dite_eq_right h0, dite_eq_right h1, Sum.inr.injEq, Prod.mk.injEq]
      exact and_congr_right fun _ ↦ Subtype.ext_iff

/-- Left endpoint identity `e(0) = v_{e.1.1}`. -/
@[simp] theorem graphEdgeMap_zero (S : ManifoldStratification I B n) (e : SheafGraphEdge S) :
    graphEdgeMap S e ⟨0, le_rfl, zero_le_one⟩ = graphVertex S e.1.1 :=
  Quotient.sound (by
    change sheafGraphCanon S (.inr (e, ⟨0, le_rfl, zero_le_one⟩)) = sheafGraphCanon S (.inl e.1.1)
    dsimp only [sheafGraphCanon]
    rw [dite_eq_left rfl])

/-- Right endpoint identity `e(1) = v_{e.1.2}`. -/
@[simp] theorem graphEdgeMap_one (S : ManifoldStratification I B n) (e : SheafGraphEdge S) :
    graphEdgeMap S e ⟨1, zero_le_one, le_rfl⟩ = graphVertex S e.1.2 :=
  Quotient.sound (by
    change sheafGraphCanon S (.inr (e, ⟨1, zero_le_one, le_rfl⟩)) = sheafGraphCanon S (.inl e.1.2)
    dsimp only [sheafGraphCanon]
    rw [dite_eq_right one_ne_zero, dite_eq_left rfl])

theorem graphVertex_injective (S : ManifoldStratification I B n) :
    Function.Injective (graphVertex S) := fun α₁ α₂ h ↦ by
  have := congrArg (sheafGraphToNorm S) h
  simpa only [sheafGraphToNorm_vertex, Sum.inl.injEq] using this

theorem graphEdgeMap_injective (S : ManifoldStratification I B n) (e : SheafGraphEdge S) :
    Function.Injective (graphEdgeMap S e) := by
  intro t₁ t₂ h
  have h1 := congrArg (sheafGraphToNorm S) h
  by_cases h0 : t₁.1 = 0
  · have hq := sheafGraphToNorm_edgeMap_eq_inl_iff.mp
      (h1.symm.trans (sheafGraphToNorm_edgeMap_eq_inl_iff.mpr (Or.inl ⟨h0, rfl⟩)))
    rcases hq with ⟨h2, _⟩ | ⟨h2, he⟩
    · exact Subtype.ext (h0.trans h2.symm)
    · exact (e.2.1 he.symm).elim
  · by_cases h11 : t₁.1 = 1
    · have hq := sheafGraphToNorm_edgeMap_eq_inl_iff.mp
        (h1.symm.trans (sheafGraphToNorm_edgeMap_eq_inl_iff.mpr (Or.inr ⟨h11, rfl⟩)))
      rcases hq with ⟨h2, he⟩ | ⟨h2, _⟩
      · exact (e.2.1 he).elim
      · exact Subtype.ext (h11.trans h2.symm)
    · let t₁' : Set.Ioo (0 : ℝ) 1 :=
        ⟨t₁.1, lt_of_le_of_ne t₁.2.1 (Ne.symm h0), lt_of_le_of_ne t₁.2.2 h11⟩
      have heq₁ : t₁ = ⟨t₁'.1, t₁'.2.1.le, t₁'.2.2.le⟩ := Subtype.ext rfl
      rw [heq₁, sheafGraphToNorm_edgeMap] at h1
      exact Subtype.ext (sheafGraphToNorm_edgeMap_eq_inr_iff.mp h1.symm).2.symm

private lemma isOpen_preTopology_iff (S : ManifoldStratification I B n)
    (W : Set (S.Stratum ⊕ (SheafGraphEdge S × Set.Icc (0 : ℝ) 1))) :
    @IsOpen _ (@instTopologicalSpaceSum _ _ ⊥
      (@instTopologicalSpaceProd _ _ ⊥ inferInstance)) W ↔
      ∀ e : SheafGraphEdge S, IsOpen {t : Set.Icc (0 : ℝ) 1 | Sum.inr (e, t) ∈ W} := by
  let _ : TopologicalSpace S.Stratum := ⊥
  let _ : TopologicalSpace (SheafGraphEdge S) := ⊥
  have hdisc₁ : DiscreteTopology S.Stratum := ⟨rfl⟩
  have hdisc₂ : DiscreteTopology (SheafGraphEdge S) := ⟨rfl⟩
  rw [isOpen_sum_iff]
  refine ⟨fun ⟨_, h2⟩ e ↦ ?_, fun h ↦ ⟨isOpen_discrete _, ?_⟩⟩
  · exact h2.preimage (continuous_const.prodMk continuous_id)
  · have heq : Sum.inr ⁻¹' W =
        ⋃ e : SheafGraphEdge S, ({e} : Set (SheafGraphEdge S)) ×ˢ
          {t : Set.Icc (0 : ℝ) 1 | Sum.inr (e, t) ∈ W} := by
      ext ⟨e, t⟩; simp
    rw [heq]
    exact isOpen_iUnion fun e ↦ (isOpen_discrete _).prod (h e)

private lemma isOpen_sheafGraphSpace_iff (S : ManifoldStratification I B n)
    (U : Set (SheafGraphSpace S)) :
    IsOpen U ↔ ∀ e : SheafGraphEdge S, IsOpen {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e t ∈ U} :=
  (isOpen_coinduced
    (t := @instTopologicalSpaceSum _ _ ⊥ (@instTopologicalSpaceProd _ _ ⊥ inferInstance))
    (f := Quotient.mk (sheafGraphSetoid S))).trans (isOpen_preTopology_iff S _)

private lemma isClosed_sheafGraphSpace_iff (S : ManifoldStratification I B n)
    (F : Set (SheafGraphSpace S)) :
    IsClosed F ↔
      ∀ e : SheafGraphEdge S, IsClosed {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e t ∈ F} := by
  rw [← isOpen_compl_iff, isOpen_sheafGraphSpace_iff]
  exact forall_congr' fun _ ↦ by
    rw [← isOpen_compl_iff]; rfl

private theorem continuous_graphEdgeMap (S : ManifoldStratification I B n) (e : SheafGraphEdge S) :
    Continuous (graphEdgeMap S e) := by
  rw [continuous_def]
  intro U hU
  exact (isOpen_sheafGraphSpace_iff S U).mp hU e

private noncomputable def sheafGraphCellDim (S : ManifoldStratification I B n) :
    SheafGraphCell S → ℕ
  | .inl _ => 0
  | .inr _ => 1

private noncomputable def sheafGraphCellSet (S : ManifoldStratification I B n) :
    SheafGraphCell S → Set (SheafGraphSpace S)
  | .inl α => {graphVertex S α}
  | .inr e => Set.range fun t : Set.Ioo (0 : ℝ) 1 ↦ graphEdgeMap S e ⟨t.1, t.2.1.le, t.2.2.le⟩

private lemma pairwise_disjoint_sheafGraphCell (S : ManifoldStratification I B n) :
    Pairwise fun c₁ c₂ : SheafGraphCell S ↦
      Disjoint (sheafGraphCellSet S c₁) (sheafGraphCellSet S c₂) := by
  intro c₁ c₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases c₁ with α₁ | e₁ <;> rcases c₂ with α₂ | e₂
  · unfold sheafGraphCellSet at hx₁ hx₂
    rw [Set.mem_singleton_iff] at hx₁ hx₂
    exact hne (congrArg SheafGraphCell.inl (graphVertex_injective S (hx₁.symm.trans hx₂)))
  · unfold sheafGraphCellSet at hx₁ hx₂
    rw [Set.mem_singleton_iff] at hx₁; subst hx₁
    rcases hx₂ with ⟨t, ht⟩
    have hq := congrArg (sheafGraphToNorm S) ht
    rw [sheafGraphToNorm_edgeMap, sheafGraphToNorm_vertex] at hq
    cases hq
  · unfold sheafGraphCellSet at hx₁ hx₂
    rw [Set.mem_singleton_iff] at hx₂; subst hx₂
    rcases hx₁ with ⟨t, ht⟩
    have hq := congrArg (sheafGraphToNorm S) ht
    rw [sheafGraphToNorm_edgeMap, sheafGraphToNorm_vertex] at hq
    cases hq
  · unfold sheafGraphCellSet at hx₁ hx₂
    rcases hx₁ with ⟨t₁, ht₁⟩; rcases hx₂ with ⟨t₂, ht₂⟩
    have hq := congrArg (sheafGraphToNorm S) (ht₁.trans ht₂.symm)
    rw [sheafGraphToNorm_edgeMap, sheafGraphToNorm_edgeMap, Sum.inr.injEq, Prod.mk.injEq] at hq
    exact hne (congrArg SheafGraphCell.inr hq.1)

private lemma iUnion_sheafGraphCell (S : ManifoldStratification I B n) :
    (⋃ c : SheafGraphCell S, sheafGraphCellSet S c) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  induction x using Quotient.inductionOn with
  | h p =>
    rcases p with α | ⟨e, t⟩
    · exact Set.mem_iUnion.mpr ⟨.inl α, rfl⟩
    · by_cases h0 : t.1 = 0
      · have h0' : t = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0
        rw [h0']
        exact Set.mem_iUnion.mpr ⟨.inl e.1.1, graphEdgeMap_zero S e⟩
      · by_cases h1 : t.1 = 1
        · have h1' : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext h1
          rw [h1']
          exact Set.mem_iUnion.mpr ⟨.inl e.1.2, graphEdgeMap_one S e⟩
        · refine Set.mem_iUnion.mpr ⟨.inr e,
            ⟨⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩, rfl⟩⟩

private noncomputable def iooZeroOneHomeomorphReal : Set.Ioo (0 : ℝ) 1 ≃ₜ (Fin 1 → ℝ) :=
  let h1 : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (-1 : ℝ) 1 :=
    { toFun := fun t ↦ ⟨2 * t.1 - 1, by linarith [t.2.1], by linarith [t.2.2]⟩
      invFun := fun u ↦ ⟨(u.1 + 1) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩
      left_inv := fun t ↦ Subtype.ext (by ring)
      right_inv := fun u ↦ Subtype.ext (by ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h2 : Set.Ioo (-1 : ℝ) 1 ≃ₜ Metric.ball (0 : ℝ) 1 :=
    { toFun := fun u ↦ ⟨u.1, by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact u.2⟩
      invFun := fun u ↦ ⟨u.1, by
        have hu := u.2; rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hu; exact hu⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  h1.trans <| h2.trans <| (Homeomorph.unitBall (E := ℝ)).symm.trans
    (Homeomorph.funUnique (Fin 1) ℝ).symm

private lemma norm_euclideanSpace_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs]

private noncomputable def closedBallFin1HomeomorphIcc :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨(x.1 0 + 1) / 2, by
    have hx := mem_closedBall_zero_iff.mp x.2
    rw [norm_euclideanSpace_fin1, abs_le] at hx
    exact ⟨by linarith, by linarith⟩⟩
  invFun t := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * t.1 - 1), by
    rw [mem_closedBall_zero_iff, norm_euclideanSpace_fin1, abs_le]
    exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
  left_inv x := Subtype.ext (PiLp.ext fun i ↦ by fin_cases i; dsimp; ring)
  right_inv t := Subtype.ext (by dsimp; ring)
  continuous_toFun := by
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    exact ((hc.comp continuous_subtype_val).add continuous_const |>.div_const 2).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    exact (hc.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _

private lemma closedBallFin1HomeomorphIcc_image_ball :
    (Subtype.val ∘ closedBallFin1HomeomorphIcc) ''
        {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 |
          x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1} =
      Set.Ioo (0 : ℝ) 1 := by
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Set.mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, norm_euclideanSpace_fin1, abs_lt] at hx
    exact ⟨by change 0 < (x.1 0 + 1) / 2; linarith,
      by change (x.1 0 + 1) / 2 < 1; linarith⟩
  · rintro ⟨hr0, hr1⟩
    let t : Set.Icc (0 : ℝ) 1 := ⟨r, hr0.le, hr1.le⟩
    refine ⟨closedBallFin1HomeomorphIcc.symm t, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_euclideanSpace_fin1, abs_lt]
      exact ⟨by dsimp [closedBallFin1HomeomorphIcc, t]; linarith,
        by dsimp [closedBallFin1HomeomorphIcc, t]; linarith⟩
    · exact congrArg Subtype.val (closedBallFin1HomeomorphIcc.apply_symm_apply t)

private noncomputable def sheafGraphEdgeOpenHomeomorph (S : ManifoldStratification I B n)
    (e : SheafGraphEdge S) : Set.Ioo (0 : ℝ) 1 ≃ₜ sheafGraphCellSet S (.inr e) :=
  let toEquiv : Set.Ioo (0 : ℝ) 1 ≃ sheafGraphCellSet S (.inr e) :=
    Equiv.ofBijective
      (fun t ↦ ⟨graphEdgeMap S e ⟨t.1, t.2.1.le, t.2.2.le⟩, ⟨t, rfl⟩⟩)
      ⟨fun t₁ t₂ h ↦ by
         have := congrArg (sheafGraphToNorm S ∘ Subtype.val) h
         simpa only [Function.comp_apply, sheafGraphToNorm_edgeMap, Sum.inr.injEq,
           Prod.mk.injEq, true_and] using this,
       fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
  have hcont : Continuous toEquiv :=
    ((continuous_graphEdgeMap S e).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hopen : IsOpenMap toEquiv := by
    intro V hV
    let U : Set (SheafGraphSpace S) :=
      (fun t : Set.Ioo (0 : ℝ) 1 ↦ graphEdgeMap S e ⟨t.1, t.2.1.le, t.2.2.le⟩) '' V
    have hU : IsOpen U := by
      rw [isOpen_sheafGraphSpace_iff]
      intro e'
      by_cases he : e' = e
      · subst he
        have hV_open : IsOpen ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' V) :=
          isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap V hV
        have hpre : {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e' t ∈ U} =
            (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
              ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' V) := by
          ext t
          simp only [Set.mem_ofPred_eq, U, Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨s, hsV, hst⟩
            have hinj := graphEdgeMap_injective S e' hst
            exact ⟨s, hsV, congrArg Subtype.val hinj⟩
          · rintro ⟨s, hsV, hst⟩
            exact ⟨s, hsV, congrArg (graphEdgeMap S e') (Subtype.ext hst)⟩
        rw [hpre]
        exact hV_open.preimage continuous_subtype_val
      · have hempty : {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e' t ∈ U} = ∅ := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨s, _, hst⟩
          have hq := congrArg (sheafGraphToNorm S) hst
          rw [sheafGraphToNorm_edgeMap] at hq
          exact he (sheafGraphToNorm_edgeMap_eq_inr_iff.mp hq.symm).1
        rw [hempty]
        exact isOpen_empty
    have himg : toEquiv '' V = (Subtype.val : sheafGraphCellSet S (.inr e) → _) ⁻¹' U := by
      ext ⟨x, hx⟩
      simp only [Set.mem_image, Set.mem_preimage, U, toEquiv, Subtype.ext_iff]
      rfl
    rw [himg]
    exact hU.preimage continuous_subtype_val
  toEquiv.toHomeomorphOfContinuousOpen hcont hopen

private lemma isClosed_graphVertex_singleton (S : ManifoldStratification I B n) (α : S.Stratum) :
    IsClosed ({graphVertex S α} : Set (SheafGraphSpace S)) := by
  rw [isClosed_sheafGraphSpace_iff]
  intro e
  have hsub : {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e t = graphVertex S α} ⊆
      ({⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩} : Set (Set.Icc (0 : ℝ) 1)) := by
    intro t ht
    have hq := sheafGraphToNorm_edgeMap_eq_inl_iff.mp
      ((congrArg (sheafGraphToNorm S) ht).trans (sheafGraphToNorm_vertex S α))
    rcases hq with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext h1)
  exact (Set.Finite.subset (Set.toFinite _) hsub).isClosed

private lemma closure_sheafGraphCell_inl (S : ManifoldStratification I B n) (α : S.Stratum) :
    closure (sheafGraphCellSet S (.inl α)) = {graphVertex S α} :=
  (isClosed_graphVertex_singleton S α).closure_eq

private lemma closure_sheafGraphCell_inr (S : ManifoldStratification I B n) (e : SheafGraphEdge S) :
    closure (sheafGraphCellSet S (.inr e)) = Set.range (graphEdgeMap S e) := by
  have hcl : IsClosed (Set.range (graphEdgeMap S e)) := by
    rw [isClosed_sheafGraphSpace_iff]
    intro e'
    by_cases he : e' = e
    · subst he
      have huniv : {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e' t ∈ Set.range (graphEdgeMap S e')} =
          Set.univ := Set.eq_univ_of_forall fun t ↦ ⟨t, rfl⟩
      rw [huniv]
      exact isClosed_univ
    · have hsub : {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e' t ∈ Set.range (graphEdgeMap S e)} ⊆
          ({⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩} : Set (Set.Icc (0 : ℝ) 1)) := by
        rintro t ⟨t', ht'⟩
        by_cases h0 : t.1 = 0
        · exact Or.inl (Subtype.ext h0)
        · by_cases h1 : t.1 = 1
          · exact Or.inr (Subtype.ext h1)
          · exfalso
            let t₀ : Set.Ioo (0 : ℝ) 1 :=
              ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
            have ht_eq : t = ⟨t₀.1, t₀.2.1.le, t₀.2.2.le⟩ := Subtype.ext rfl
            have hq := congrArg (sheafGraphToNorm S) ht'
            rw [ht_eq, sheafGraphToNorm_edgeMap] at hq
            exact he (sheafGraphToNorm_edgeMap_eq_inr_iff.mp hq).1.symm
      exact (Set.Finite.subset (Set.toFinite _) hsub).isClosed
  refine le_antisymm (closure_minimal (fun _ ⟨t, ht⟩ ↦ ⟨⟨t.1, t.2.1.le, t.2.2.le⟩, ht⟩) hcl) ?_
  rintro _ ⟨t, rfl⟩
  have ht_cl : (t : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact t.2
  let A : Set (Set.Icc (0 : ℝ) 1) :=
    Set.range fun s : Set.Ioo (0 : ℝ) 1 ↦ ⟨s.1, s.2.1.le, s.2.2.le⟩
  have hIcc_cl : t ∈ closure A := by
    rw [mem_closure_iff]
    intro W hW htW
    obtain ⟨V, hV_open, hVW⟩ := isOpen_induced_iff.mp hW
    have htV : t.1 ∈ V := by rw [← hVW] at htW; exact htW
    obtain ⟨y, hyV, hyIoo⟩ := mem_closure_iff.mp ht_cl V hV_open htV
    exact ⟨⟨y, hyIoo.1.le, hyIoo.2.le⟩,
      by rw [← hVW]; exact hyV, ⟨⟨y, hyIoo⟩, rfl⟩⟩
  have him := image_closure_subset_closure_image (continuous_graphEdgeMap S e) ⟨t, hIcc_cl, rfl⟩
  have hA : graphEdgeMap S e '' A = sheafGraphCellSet S (.inr e) := by
    ext x
    simp only [A, sheafGraphCellSet, Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨t, ⟨s, hst⟩, ht⟩ ↦ ⟨s, hst ▸ ht⟩,
      fun ⟨s, hs⟩ ↦ ⟨⟨s.1, s.2.1.le, s.2.2.le⟩, ⟨s, rfl⟩, hs⟩⟩
  rwa [hA] at him

private noncomputable def sheafGraphEdgeClosedHomeomorph (S : ManifoldStratification I B n)
    (e : SheafGraphEdge S) :
    Set.Icc (0 : ℝ) 1 ≃ₜ closure (sheafGraphCellSet S (.inr e)) :=
  let toEquiv : Set.Icc (0 : ℝ) 1 ≃ closure (sheafGraphCellSet S (.inr e)) :=
    Equiv.ofBijective
      (fun t ↦ ⟨graphEdgeMap S e t,
        (closure_sheafGraphCell_inr S e).symm ▸ ⟨t, rfl⟩⟩)
      ⟨fun _ _ h ↦ graphEdgeMap_injective S e (congrArg Subtype.val h),
       fun ⟨_, hx⟩ ↦ by
         rw [closure_sheafGraphCell_inr] at hx
         rcases hx with ⟨t, rfl⟩
         exact ⟨t, rfl⟩⟩
  have hcont : Continuous toEquiv := (continuous_graphEdgeMap S e).subtype_mk _
  have hclosed : IsClosedMap toEquiv := by
    intro F hF
    let KF : Set (SheafGraphSpace S) := graphEdgeMap S e '' F
    have hKF : IsClosed KF := by
      rw [isClosed_sheafGraphSpace_iff]
      intro e'
      by_cases he : e' = e
      · subst he
        have hpre : {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e' t ∈ KF} = F := by
          ext t; simp [KF, (graphEdgeMap_injective S e').eq_iff]
        rw [hpre]
        exact hF
      · have hsub : {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e' t ∈ KF} ⊆
            ({⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩} : Set (Set.Icc (0 : ℝ) 1)) := by
          rintro t ⟨t', _, ht'⟩
          by_cases h0 : t.1 = 0
          · exact Or.inl (Subtype.ext h0)
          · by_cases h1 : t.1 = 1
            · exact Or.inr (Subtype.ext h1)
            · exfalso
              let t₀ : Set.Ioo (0 : ℝ) 1 :=
                ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
              have ht_eq : t = ⟨t₀.1, t₀.2.1.le, t₀.2.2.le⟩ := Subtype.ext rfl
              have hq := congrArg (sheafGraphToNorm S) ht'
              rw [ht_eq, sheafGraphToNorm_edgeMap] at hq
              exact he (sheafGraphToNorm_edgeMap_eq_inr_iff.mp hq).1.symm
        exact (Set.Finite.subset (Set.toFinite _) hsub).isClosed
    have himg : toEquiv '' F =
        (Subtype.val : closure (sheafGraphCellSet S (.inr e)) → _) ⁻¹' KF := by
      ext ⟨x, hx⟩
      simp only [Set.mem_image, Set.mem_preimage, KF, toEquiv, Subtype.ext_iff]
      rfl
    rw [himg]
    exact hKF.preimage continuous_subtype_val
  toEquiv.toHomeomorphOfContinuousClosed hcont hclosed

private lemma frontier_sheafGraphCell (S : ManifoldStratification I B n)
    (c₁ c₂ : SheafGraphCell S)
    (hne : (closure (sheafGraphCellSet S c₂) ∩ sheafGraphCellSet S c₁).Nonempty) :
    sheafGraphCellSet S c₁ ⊆ closure (sheafGraphCellSet S c₂) := by
  rcases hne with ⟨x, hx₂, hx₁⟩
  rcases c₂ with γ | e₂
  · rw [closure_sheafGraphCell_inl] at hx₂ ⊢
    rw [Set.mem_singleton_iff] at hx₂
    rcases c₁ with β | e₁
    · rw [sheafGraphCellSet] at hx₁ ⊢; rw [Set.mem_singleton_iff] at hx₁
      exact fun _ hy ↦ hy.trans (hx₁.symm.trans hx₂)
    · rw [sheafGraphCellSet] at hx₁; rcases hx₁ with ⟨t, ht⟩
      have hq := congrArg (sheafGraphToNorm S) (ht.trans hx₂)
      rw [sheafGraphToNorm_edgeMap, sheafGraphToNorm_vertex] at hq
      cases hq
  · rcases c₁ with β | e₁
    · rw [sheafGraphCellSet] at hx₁ ⊢; rw [Set.mem_singleton_iff] at hx₁
      intro _ hy; exact (hy.trans hx₁.symm) ▸ hx₂
    · rw [closure_sheafGraphCell_inr] at hx₂ ⊢; rw [sheafGraphCellSet] at hx₁ ⊢
      rcases hx₂ with ⟨t₂, ht₂⟩
      rcases hx₁ with ⟨t₁, ht₁⟩
      have hq := congrArg (sheafGraphToNorm S) (ht₁.trans ht₂.symm)
      rw [sheafGraphToNorm_edgeMap] at hq
      rcases sheafGraphToNorm_edgeMap_eq_inr_iff.mp hq.symm with ⟨rfl, _⟩
      rintro _ ⟨s, rfl⟩
      exact ⟨⟨s.1, s.2.1.le, s.2.2.le⟩, rfl⟩

private lemma finite_cofaces_stratum (S : ManifoldStratification I B n) (α : S.Stratum) :
    {β : S.Stratum | α.1 ⊆ closure β.1}.Finite := by
  obtain ⟨p, hp⟩ := (S.isConnected_of_mem_strata α.2).nonempty
  obtain ⟨W, hW, hfin⟩ := S.locallyFinite_closure_strata p
  exact hfin.subset fun β hsub ↦ ⟨p, hsub hp, mem_of_mem_nhds hW⟩

private noncomputable def starOpen (S : ManifoldStratification I B n) (α : S.Stratum) :
    Set (SheafGraphSpace S) :=
  {x | match sheafGraphToNorm S x with
    | .inl γ => γ = α
    | .inr (e, t) => (e.1.1 = α ∧ t.1 < 1 / 2) ∨ (e.1.2 = α ∧ 1 / 2 < t.1)}

private lemma mem_starOpen_vertex (S : ManifoldStratification I B n) (α : S.Stratum) :
    graphVertex S α ∈ starOpen S α := by
  simp [starOpen, sheafGraphToNorm_vertex]

private lemma isOpen_starOpen (S : ManifoldStratification I B n) (α : S.Stratum) :
    IsOpen (starOpen S α) := by
  rw [isOpen_sheafGraphSpace_iff]
  intro e
  have hsub : {t : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e t ∈ starOpen S α} =
      if e.1.1 = α then {t : Set.Icc (0 : ℝ) 1 | t.1 < 1 / 2}
      else if e.1.2 = α then {t : Set.Icc (0 : ℝ) 1 | 1 / 2 < t.1}
      else ∅ := by
    ext t
    change (match sheafGraphCanon S (.inr (e, t)) with
      | .inl γ => γ = α
      | .inr (e', s) => (e'.1.1 = α ∧ s.1 < 1 / 2) ∨ (e'.1.2 = α ∧ 1 / 2 < s.1)) ↔ _
    dsimp only [sheafGraphCanon]
    by_cases h0 : t.1 = 0
    · rw [dite_eq_left h0]
      by_cases h1 : e.1.1 = α
      · simp [h0, h1]
      · by_cases h2 : e.1.2 = α
        · simp [h0, h1, h2]
        · simp [h1, h2]
    · by_cases ht1 : t.1 = 1
      · rw [dite_eq_right h0, dite_eq_left ht1]
        by_cases h1 : e.1.1 = α
        · have hne : e.1.2 ≠ α := h1 ▸ e.2.1.symm
          simp [ht1, h1, hne]; norm_num
        · by_cases h2 : e.1.2 = α
          · simp [ht1, h1, h2]; norm_num
          · simp [h1, h2]
      · rw [dite_eq_right h0, dite_eq_right ht1]
        by_cases h1 : e.1.1 = α
        · have hne : e.1.2 ≠ α := h1 ▸ e.2.1.symm
          simp [h1, hne]
        · by_cases h2 : e.1.2 = α
          · simp [h1, h2]
          · simp [h1, h2]
  rw [hsub]
  split_ifs
  · exact isOpen_Iio.preimage continuous_subtype_val
  · exact isOpen_Ioi.preimage continuous_subtype_val
  · exact isOpen_empty

private lemma locallyFinite_sheafGraphCell (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite) :
    LocallyFinite (sheafGraphCellSet S) := by
  intro x
  induction x using Quotient.inductionOn with
  | h p =>
    have vertex_nbhd : ∀ α : S.Stratum, ∃ U ∈ 𝓝 (graphVertex S α),
        {c : SheafGraphCell S | (sheafGraphCellSet S c ∩ U).Nonempty}.Finite := by
      intro α
      refine ⟨starOpen S α, (isOpen_starOpen S α).mem_nhds (mem_starOpen_vertex S α), ?_⟩
      let S_in : Set (SheafGraphEdge S) := {e | e.1.2 = α}
      let S_out : Set (SheafGraphEdge S) := {e | e.1.1 = α}
      have hfin_in' : S_in.Finite := by
        refine Set.Finite.of_finite_image (f := fun e : SheafGraphEdge S ↦ e.1.1)
          ((hfin α).subset ?_) ?_
        · rintro _ ⟨e, he, rfl⟩; exact he ▸ e.2.2
        · intro e₁ he₁ e₂ he₂ h; exact Subtype.ext (Prod.ext h (he₁.trans he₂.symm))
      have hfin_out : S_out.Finite := by
        refine Set.Finite.of_finite_image (f := fun e : SheafGraphEdge S ↦ e.1.2)
          ((finite_cofaces_stratum S α).subset ?_) ?_
        · rintro _ ⟨e, he, rfl⟩; exact he ▸ e.2.2
        · intro e₁ he₁ e₂ he₂ h; exact Subtype.ext (Prod.ext (he₁.trans he₂.symm) h)
      have hsub : {c : SheafGraphCell S | (sheafGraphCellSet S c ∩ starOpen S α).Nonempty} ⊆
          {.inl α} ∪ (SheafGraphCell.inr '' (S_in ∪ S_out)) := by
        rintro (γ | e) ⟨y, hy_cell, hy_star⟩
        · unfold sheafGraphCellSet at hy_cell; rw [Set.mem_singleton_iff] at hy_cell
          subst hy_cell
          unfold starOpen at hy_star; simp only [Set.mem_ofPred_eq] at hy_star
          rw [sheafGraphToNorm_vertex] at hy_star
          exact Or.inl (by simp [hy_star])
        · unfold sheafGraphCellSet at hy_cell; rcases hy_cell with ⟨t, rfl⟩
          unfold starOpen at hy_star; simp only [Set.mem_ofPred_eq] at hy_star
          rw [sheafGraphToNorm_edgeMap] at hy_star
          rcases hy_star with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inr ⟨e, Or.inr h1, rfl⟩
          · exact Or.inr ⟨e, Or.inl h2, rfl⟩
      exact ((Set.finite_singleton _).union ((hfin_in'.union hfin_out).image _)).subset hsub
    rcases p with α | ⟨e, t⟩
    · exact vertex_nbhd α
    · by_cases h0 : t.1 = 0
      · have h0' : t = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0
        rw [show Quotient.mk (sheafGraphSetoid S) (.inr (e, t)) = graphVertex S e.1.1 from
          h0' ▸ graphEdgeMap_zero S e]
        exact vertex_nbhd e.1.1
      · by_cases h1 : t.1 = 1
        · have h1' : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext h1
          rw [show Quotient.mk (sheafGraphSetoid S) (.inr (e, t)) = graphVertex S e.1.2 from
            h1' ▸ graphEdgeMap_one S e]
          exact vertex_nbhd e.1.2
        · let t₀ : Set.Ioo (0 : ℝ) 1 :=
            ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
          have hx_mem : Quotient.mk (sheafGraphSetoid S) (.inr (e, t)) ∈
              sheafGraphCellSet S (.inr e) := ⟨t₀, rfl⟩
          have hopen : IsOpen (sheafGraphCellSet S (.inr e)) := by
            rw [isOpen_sheafGraphSpace_iff]
            intro e'
            by_cases he : e' = e
            · subst he
              have heq : {s : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e' s ∈
                  sheafGraphCellSet S (.inr e')} =
                  (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ioo 0 1 := by
                ext s
                simp only [Set.mem_ofPred_eq, sheafGraphCellSet, Set.mem_range, Set.mem_preimage,
                  Set.mem_Ioo]
                exact ⟨fun ⟨s', hs'⟩ ↦ by
                    have := Subtype.ext_iff.mp (graphEdgeMap_injective S e' hs')
                    exact this ▸ s'.2,
                  fun hs ↦ ⟨⟨s.1, hs⟩, rfl⟩⟩
              rw [heq]
              exact isOpen_Ioo.preimage continuous_subtype_val
            · have hempty : {s : Set.Icc (0 : ℝ) 1 | graphEdgeMap S e' s ∈
                  sheafGraphCellSet S (.inr e)} = ∅ := by
                ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨s', hs'⟩
                have hq := congrArg (sheafGraphToNorm S) hs'
                rw [sheafGraphToNorm_edgeMap] at hq
                exact he (sheafGraphToNorm_edgeMap_eq_inr_iff.mp hq.symm).1
              rw [hempty]
              exact isOpen_empty
          refine ⟨sheafGraphCellSet S (.inr e), hopen.mem_nhds hx_mem, ?_⟩
          refine (Set.finite_singleton (.inr e)).subset fun c hc ↦ ?_
          by_contra hc_ne
          exact Set.not_disjoint_iff_nonempty_inter.mpr hc
            (pairwise_disjoint_sheafGraphCell S hc_ne)

/-- On any compact base manifold `B`, every stratum has finitely many boundary faces. -/
theorem finite_faces_of_compactSpace [CompactSpace B] (S : ManifoldStratification I B n)
    (α : S.Stratum) : {β : S.Stratum | β.1 ⊆ closure α.1}.Finite := by
  have hfin : Finite S.Stratum := by
    have h := S.locallyFinite_closure_strata.finite_nonempty_inter_compact isCompact_univ
    have huniv : {Y : S.Stratum | (closure Y.1 ∩ Set.univ).Nonempty} = Set.univ :=
      Set.eq_univ_of_forall fun β ↦ by
        obtain ⟨p, hp⟩ := (S.isConnected_of_mem_strata β.2).nonempty
        exact ⟨p, subset_closure hp, trivial⟩
    rw [huniv] at h
    exact Set.finite_univ_iff.mp h
  exact Set.toFinite _

/-- The topological 1-complex `CellComplex (SheafGraphSpace S) (SheafGraphCell S)` attached to
a stratification `S` with finitely many faces per stratum (`\label{def:sheaf}`, part 1). -/
noncomputable def sheafGraphCellComplex (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite) :
    CellComplex (SheafGraphSpace S) (SheafGraphCell S) where
  dim := sheafGraphCellDim S
  cell := sheafGraphCellSet S
  pairwise_disjoint := pairwise_disjoint_sheafGraphCell S
  iUnion_cell := iUnion_sheafGraphCell S
  nonempty_homeomorph c := by
    rcases c with α | e
    · have : Subsingleton (sheafGraphCellSet S (.inl α)) :=
        ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
      let x₀ : sheafGraphCellSet S (.inl α) := ⟨graphVertex S α, rfl⟩
      let eqv : sheafGraphCellSet S (.inl α) ≃ (Fin 0 → ℝ) :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ x₀
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      exact ⟨eqv.toHomeomorphOfDiscrete⟩
    · exact ⟨(sheafGraphEdgeOpenHomeomorph S e).symm.trans iooZeroOneHomeomorphReal⟩
  characteristic_map c := by
    rcases c with α | e
    · have : Subsingleton (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
        ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      have : Subsingleton (closure (sheafGraphCellSet S (.inl α))) := by
        rw [closure_sheafGraphCell_inl]
        exact ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
      let x₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      let y₀ : closure (sheafGraphCellSet S (.inl α)) :=
        ⟨graphVertex S α, subset_closure rfl⟩
      let eqv : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 ≃
          closure (sheafGraphCellSet S (.inl α)) :=
        { toFun := fun _ ↦ y₀
          invFun := fun _ ↦ x₀
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      let φ := eqv.toHomeomorphOfDiscrete
      refine ⟨φ, ?_⟩
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
      constructor
      · rintro ⟨x, _, rfl⟩
        change graphVertex S α ∈ sheafGraphCellSet S (.inl α)
        rfl
      · intro hy
        refine ⟨x₀, Metric.mem_ball_self zero_lt_one, ?_⟩
        exact hy.symm
    · let φ := closedBallFin1HomeomorphIcc.trans (sheafGraphEdgeClosedHomeomorph S e)
      refine ⟨φ, ?_⟩
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, sheafGraphCellSet,
        Set.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hball : (closedBallFin1HomeomorphIcc x).1 ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [← closedBallFin1HomeomorphIcc_image_ball]
          exact ⟨x, hx, rfl⟩
        exact ⟨⟨(closedBallFin1HomeomorphIcc x).1, hball⟩, rfl⟩
      · rintro ⟨t, rfl⟩
        have ht_im : t.1 ∈ (Subtype.val ∘ closedBallFin1HomeomorphIcc) ''
            {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 |
              x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1} := by
          rw [closedBallFin1HomeomorphIcc_image_ball]; exact t.2
        rcases ht_im with ⟨x, hx, hxt⟩
        refine ⟨x, hx, congrArg (graphEdgeMap S e) (Subtype.ext hxt)⟩
  frontier_axiom := frontier_sheafGraphCell S
  locallyFinite_cell := locallyFinite_sheafGraphCell S hfin

theorem sheafGraphCellComplex_dim_inl (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite) (α : S.Stratum) :
    (sheafGraphCellComplex S hfin).dim (.inl α) = 0 := by
  rw [sheafGraphCellComplex]; rfl

theorem sheafGraphCellComplex_dim_inr (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite)
    (e : SheafGraphEdge S) :
    (sheafGraphCellComplex S hfin).dim (.inr e) = 1 := by
  rw [sheafGraphCellComplex]; rfl

theorem sheafGraphCellComplex_cell_inl (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite) (α : S.Stratum) :
    (sheafGraphCellComplex S hfin).cell (.inl α) = {graphVertex S α} := by
  rw [sheafGraphCellComplex]; rfl

theorem sheafGraphCellComplex_cell_inr (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite)
    (e : SheafGraphEdge S) :
    (sheafGraphCellComplex S hfin).cell (.inr e) =
      Set.range fun t : Set.Ioo (0 : ℝ) 1 ↦ graphEdgeMap S e ⟨t.1, t.2.1.le, t.2.2.le⟩ := by
  rw [sheafGraphCellComplex]; rfl

/-- Exact characterization `v_β ≤ v_γ ↔ β = γ` in `facePreorder`. -/
@[simp] theorem facePreorder_inl_le_inl_iff (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite) (β γ : S.Stratum) :
    (sheafGraphCellComplex S hfin).facePreorder.le (.inl β) (.inl γ) ↔ β = γ := by
  change (sheafGraphCellComplex S hfin).cell (.inl β) ⊆
      closure ((sheafGraphCellComplex S hfin).cell (.inl γ)) ↔ β = γ
  rw [sheafGraphCellComplex_cell_inl, sheafGraphCellComplex_cell_inl]
  change {graphVertex S β} ⊆ closure (sheafGraphCellSet S (.inl γ)) ↔ β = γ
  rw [closure_sheafGraphCell_inl, Set.singleton_subset_singleton]
  exact (graphVertex_injective S).eq_iff

/-- Exact characterization `v_β ≤ e ↔ β = e.1.1 ∨ β = e.1.2` in `facePreorder`. -/
@[simp] theorem facePreorder_inl_le_inr_iff (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite)
    (β : S.Stratum) (e : SheafGraphEdge S) :
    (sheafGraphCellComplex S hfin).facePreorder.le (.inl β) (.inr e) ↔
      β = e.1.1 ∨ β = e.1.2 := by
  change (sheafGraphCellComplex S hfin).cell (.inl β) ⊆
      closure ((sheafGraphCellComplex S hfin).cell (.inr e)) ↔ _
  rw [sheafGraphCellComplex_cell_inl, sheafGraphCellComplex_cell_inr]
  change {graphVertex S β} ⊆ closure (sheafGraphCellSet S (.inr e)) ↔ _
  rw [closure_sheafGraphCell_inr, Set.singleton_subset_iff]
  constructor
  · rintro ⟨t, ht⟩
    have hq := sheafGraphToNorm_edgeMap_eq_inl_iff.mp
      ((congrArg (sheafGraphToNorm S) ht).trans (sheafGraphToNorm_vertex S β))
    exact hq.imp (fun h ↦ h.2.symm) (fun h ↦ h.2.symm)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, le_rfl, zero_le_one⟩, graphEdgeMap_zero S e⟩
    · exact ⟨⟨1, zero_le_one, le_rfl⟩, graphEdgeMap_one S e⟩

/-- Exact characterization `e₁ ≤ e₂ ↔ e₁ = e₂` in `facePreorder`. -/
@[simp] theorem facePreorder_inr_le_inr_iff (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite)
    (e₁ e₂ : SheafGraphEdge S) :
    (sheafGraphCellComplex S hfin).facePreorder.le (.inr e₁) (.inr e₂) ↔ e₁ = e₂ := by
  change (sheafGraphCellComplex S hfin).cell (.inr e₁) ⊆
      closure ((sheafGraphCellComplex S hfin).cell (.inr e₂)) ↔ e₁ = e₂
  rw [sheafGraphCellComplex_cell_inr, sheafGraphCellComplex_cell_inr]
  change sheafGraphCellSet S (.inr e₁) ⊆ closure (sheafGraphCellSet S (.inr e₂)) ↔ e₁ = e₂
  refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ subset_closure⟩
  have h1 := hsub ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  rw [closure_sheafGraphCell_inr] at h1
  rcases h1 with ⟨t₂, ht₂⟩
  have hq := congrArg (sheafGraphToNorm S) ht₂.symm
  rw [sheafGraphToNorm_edgeMap] at hq
  exact (sheafGraphToNorm_edgeMap_eq_inr_iff.mp hq.symm).1.symm

/-- No edge cell is a face of a vertex cell: `¬ (e ≤ v_γ)` in `facePreorder`. -/
@[simp] theorem not_facePreorder_inr_le_inl (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite)
    (e : SheafGraphEdge S) (γ : S.Stratum) :
    ¬ (sheafGraphCellComplex S hfin).facePreorder.le (.inr e) (.inl γ) := by
  intro hsub
  change (sheafGraphCellComplex S hfin).cell (.inr e) ⊆
      closure ((sheafGraphCellComplex S hfin).cell (.inl γ)) at hsub
  rw [sheafGraphCellComplex_cell_inr, sheafGraphCellComplex_cell_inl] at hsub
  change sheafGraphCellSet S (.inr e) ⊆ closure (sheafGraphCellSet S (.inl γ)) at hsub
  rw [closure_sheafGraphCell_inl] at hsub
  have hmem := hsub ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  have hq := congrArg (sheafGraphToNorm S) hmem
  rw [sheafGraphToNorm_edgeMap, sheafGraphToNorm_vertex] at hq
  cases hq

/-- The topological `facePreorder` of `sheafGraphCellComplex S hfin` coincides with the
combinatorial preorder `instPreorderSheafGraphCell S`. -/
theorem facePreorder_sheafGraphCellComplex_eq (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite) :
    (sheafGraphCellComplex S hfin).facePreorder = instPreorderSheafGraphCell S := by
  ext c₁ c₂
  rcases c₁ with β | e₁ <;> rcases c₂ with γ | e₂
  · exact (facePreorder_inl_le_inl_iff S hfin β γ).trans
      (sheafGraphCell_inl_le_inl_iff β γ).symm
  · exact (facePreorder_inl_le_inr_iff S hfin β e₂).trans
      (sheafGraphCell_inl_le_inr_iff β e₂).symm
  · exact iff_of_false (not_facePreorder_inr_le_inl S hfin e₁ γ)
      (not_sheafGraphCell_inr_le_inl e₁ γ)
  · exact (facePreorder_inr_le_inr_iff S hfin e₁ e₂).trans
      (sheafGraphCell_inr_le_inr_iff e₁ e₂).symm

theorem sheafGraphEdge_left_le (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite)
    (e : SheafGraphEdge S) :
    (sheafGraphCellComplex S hfin).facePreorder.le (.inl e.1.1) (.inr e) :=
  (facePreorder_inl_le_inr_iff S hfin e.1.1 e).mpr (Or.inl rfl)

theorem sheafGraphEdge_right_le (S : ManifoldStratification I B n)
    (hfin : ∀ α : S.Stratum, {β : S.Stratum | β.1 ⊆ closure α.1}.Finite)
    (e : SheafGraphEdge S) :
    (sheafGraphCellComplex S hfin).facePreorder.le (.inl e.1.2) (.inr e) :=
  (facePreorder_inl_le_inr_iff S hfin e.1.2 e).mpr (Or.inr rfl)

end SheafGraphComplex

/-! ### 2. Compatible Cellular Sheaves -/

section CompatibleCellularSheaf

variable {V : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}
  {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {n : ℕ}

/-- Canonical stratum-level simplex indexing `idx_α : Face K ≃ Fin N` for `α : S.Stratum`,
chosen via any representative `y ∈ α.1`. -/
noncomputable def stratumIdx (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (S : ManifoldStratification I B n) (α : S.Stratum) :
    TauCeti.SetLike.Face K ≃ Fin N :=
  inducedSimplexIndexing idx₀ (fun σ ↦ f σ (S.isConnected_of_mem_strata α.2).nonempty.some)

theorem stratumIdx_eq_induced (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} {S : ManifoldStratification I B n}
    (hconst : ∀ α : S.Stratum, ∃ prec_α, ∀ y ∈ α.1, simplexOrder K (fun σ ↦ f σ y) = prec_α)
    {α : S.Stratum} {y : B} (hy : y ∈ α.1) :
    stratumIdx idx₀ f S α = inducedSimplexIndexing idx₀ (fun σ ↦ f σ y) := by
  rcases hconst α with ⟨prec_α, hprec⟩
  exact inducedSimplexIndexing_eq_of_simplexOrder_eq idx₀
    ((hprec _ (S.isConnected_of_mem_strata α.2).nonempty.some_mem).trans (hprec y hy).symm)

theorem isFaceCompatibleOrder_stratumIdx {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) {f : Finset V → B → ℝ}
    (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) {S : ManifoldStratification I B n}
    (α : S.Stratum) :
    IsFaceCompatibleOrder K (stratumIdx idx₀ f S α) :=
  isFaceCompatibleOrder_induced hidx₀ (hf _)

theorem isCompatibleSimplexIndexing_stratumIdx {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) {f : Finset V → B → ℝ}
    (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) {S : ManifoldStratification I B n}
    (hconst : ∀ α : S.Stratum, ∃ prec_α, ∀ y ∈ α.1, simplexOrder K (fun σ ↦ f σ y) = prec_α)
    {α : S.Stratum} {y : B} (hy : y ∈ α.1) :
    IsCompatibleSimplexIndexing K (fun σ ↦ f σ y) (stratumIdx idx₀ f S α) := by
  rw [stratumIdx_eq_induced idx₀ hconst hy]
  exact isCompatibleSimplexIndexing_induced hidx₀ (hf y)

/-- Compatibility predicate for a `Set`-valued cellular sheaf `F` on `SheafGraphCell S`
associated to `(f, q)` (`\label{def:sheaf}`, `theory.tex:755-774`). -/
@[expose] def IsCompatibleCellularSheaf (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (f : Finset V → B → ℝ)
    (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n) (F : SetCellularSheaf (SheafGraphCell S)) : Prop :=
  (∀ α : S.Stratum, F.stalk (.inl α) =
    {e : BirthDeathEntry K //
      e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf α) q}) ∧
  (∀ e : SheafGraphEdge S, F.stalk (.inr e) =
    {x : BirthDeathEntry K //
      x ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.2) q}) ∧
  (∀ (e : SheafGraphEdge S) (h_right : (SheafGraphCell.inl e.1.2 : SheafGraphCell S) ≤ .inr e)
      (x : F.stalk (.inl e.1.2)),
    HEq (F.restrict h_right x) x) ∧
  (∀ (e : SheafGraphEdge S) (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell S) ≤ .inr e),
    ∃ c : TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2),
      IsReducedTranspositionChain (idx_start := stratumIdx idx₀ f S e.1.1) c ∧
      ∀ (x : F.stalk (.inl e.1.1))
        (x' : {x' : BirthDeathEntry K //
          x' ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.1) q}),
        HEq x x' → HEq (F.restrict h_left x) (chainUpdateEquiv q c x'))

theorem isCompatibleCellularSheaf_iff (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (f : Finset V → B → ℝ)
    (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n) (F : SetCellularSheaf (SheafGraphCell S)) :
    IsCompatibleCellularSheaf idx₀ hidx₀ f hf q S F ↔
      (∀ α : S.Stratum, F.stalk (.inl α) =
        {e : BirthDeathEntry K //
          e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf α) q}) ∧
      (∀ e : SheafGraphEdge S, F.stalk (.inr e) =
        {x : BirthDeathEntry K //
          x ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.2) q}) ∧
      (∀ (e : SheafGraphEdge S)
          (h_right : (SheafGraphCell.inl e.1.2 : SheafGraphCell S) ≤ .inr e)
          (x : F.stalk (.inl e.1.2)),
        HEq (F.restrict h_right x) x) ∧
      (∀ (e : SheafGraphEdge S)
          (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell S) ≤ .inr e),
        ∃ c : TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2),
          IsReducedTranspositionChain (idx_start := stratumIdx idx₀ f S e.1.1) c ∧
          ∀ (x : F.stalk (.inl e.1.1))
            (x' : {x' : BirthDeathEntry K //
              x' ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.1) q}),
            HEq x x' → HEq (F.restrict h_left x) (chainUpdateEquiv q c x')) :=
  Iff.rfl

private abbrev sheafCellTarget {S : ManifoldStratification I B n} :
    SheafGraphCell S → S.Stratum
  | .inl α => α
  | .inr e => e.1.2

private noncomputable def sheafRestrictOfChains
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} (hidx₀ : IsFaceCompatibleOrder K idx₀)
    {f : Finset V → B → ℝ} (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    {S : ManifoldStratification I B n}
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    {c₁ c₂ : SheafGraphCell S} (h : c₁ ≤ c₂) :
    {e : BirthDeathEntry K //
      e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf (sheafCellTarget c₁)) q} →
    {e : BirthDeathEntry K //
      e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf (sheafCellTarget c₂)) q} :=
  match c₁, c₂ with
  | .inl β, .inl γ => fun x ↦
      have hβγ : β = γ := (sheafGraphCell_inl_le_inl_iff β γ).mp h
      ⟨x.1, hβγ ▸ x.2⟩
  | .inr e₁, .inr e₂ => fun x ↦
      have he : e₁ = e₂ := (sheafGraphCell_inr_le_inr_iff e₁ e₂).mp h
      ⟨x.1, he ▸ x.2⟩
  | .inr e, .inl γ => fun _ ↦ False.elim (not_sheafGraphCell_inr_le_inl e γ h)
  | .inl β, .inr e => fun x ↦
      if h2 : β = e.1.2 then ⟨x.1, h2 ▸ x.2⟩
      else
        have h1 : β = e.1.1 :=
          ((sheafGraphCell_inl_le_inr_iff β e).mp h).resolve_right h2
        chainUpdateEquiv q (chains e) ⟨x.1, h1 ▸ x.2⟩

private lemma sheafRestrictOfChains_refl
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} (hidx₀ : IsFaceCompatibleOrder K idx₀)
    {f : Finset V → B → ℝ} (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    {S : ManifoldStratification I B n}
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    (c : SheafGraphCell S)
    (x : {e : BirthDeathEntry K //
      e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf (sheafCellTarget c)) q}) :
    sheafRestrictOfChains hidx₀ hf q chains (le_refl c) x = x := by
  rcases c with α | e
  · rfl
  · exact Subtype.ext rfl

private lemma sheafGraphCell_trans_eq_cases {S : ManifoldStratification I B n}
    {c₁ c₂ c₃ : SheafGraphCell S} (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₃) : c₁ = c₂ ∨ c₂ = c₃ := by
  rcases c₁ with α | e₁ <;> rcases c₂ with β | e₂ <;> rcases c₃ with γ | e₃
  · exact Or.inl (congrArg SheafGraphCell.inl ((sheafGraphCell_inl_le_inl_iff α β).mp h₁))
  · exact Or.inl (congrArg SheafGraphCell.inl ((sheafGraphCell_inl_le_inl_iff α β).mp h₁))
  · exact False.elim (not_sheafGraphCell_inr_le_inl e₂ γ h₂)
  · exact Or.inr (congrArg SheafGraphCell.inr ((sheafGraphCell_inr_le_inr_iff e₂ e₃).mp h₂))
  · exact False.elim (not_sheafGraphCell_inr_le_inl e₁ β h₁)
  · exact False.elim (not_sheafGraphCell_inr_le_inl e₁ β h₁)
  · exact False.elim (not_sheafGraphCell_inr_le_inl e₂ γ h₂)
  · exact Or.inl (congrArg SheafGraphCell.inr ((sheafGraphCell_inr_le_inr_iff e₁ e₂).mp h₁))

/-- Construct a compatible cellular sheaf from an explicit edge assignment `chains` of
`TranspositionChain`s. -/
noncomputable def mkCompatibleCellularSheafOfChains
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n)
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2)) :
    SetCellularSheaf (SheafGraphCell S) where
  stalk c := {e : BirthDeathEntry K //
    e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf (sheafCellTarget c)) q}
  restrict h := sheafRestrictOfChains hidx₀ hf q chains h
  restrict_refl := sheafRestrictOfChains_refl hidx₀ hf q chains
  restrict_trans {c₁ c₂ c₃} h₁ h₂ x := by
    rcases sheafGraphCell_trans_eq_cases h₁ h₂ with rfl | rfl
    · have h1r : h₁ = le_refl c₁ := Subsingleton.elim _ _
      have h2r : h₁.trans h₂ = h₂ := Subsingleton.elim _ _
      rw [h1r, sheafRestrictOfChains_refl, h2r]
    · have h2r : h₂ = le_refl c₂ := Subsingleton.elim _ _
      have h1r : h₁.trans h₂ = h₁ := Subsingleton.elim _ _
      rw [h2r, sheafRestrictOfChains_refl, h1r]

@[simp] theorem mkCompatibleCellularSheafOfChains_stalk_inl
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n)
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    (α : S.Stratum) :
    (mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).stalk (.inl α) =
      {e : BirthDeathEntry K //
        e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf α) q} := by
  rw [mkCompatibleCellularSheafOfChains]

@[simp] theorem mkCompatibleCellularSheafOfChains_stalk_inr
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n)
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    (e : SheafGraphEdge S) :
    (mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).stalk (.inr e) =
      {x : BirthDeathEntry K //
        x ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.2) q} := by
  rw [mkCompatibleCellularSheafOfChains]

theorem mkCompatibleCellularSheafOfChains_restrict_right_heq
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n)
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    (e : SheafGraphEdge S)
    (h_right : (SheafGraphCell.inl e.1.2 : SheafGraphCell S) ≤ .inr e)
    (x : (mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).stalk (.inl e.1.2)) :
    HEq ((mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).restrict h_right x) x := by
  revert x
  rw [mkCompatibleCellularSheafOfChains]
  dsimp only
  intro x
  change HEq (sheafRestrictOfChains hidx₀ hf q chains h_right x) x
  refine heq_of_eq (Subtype.ext ?_)
  dsimp only [sheafRestrictOfChains]
  rw [dite_eq_left rfl]

@[simp] theorem mkCompatibleCellularSheafOfChains_restrict_right
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n)
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    (e : SheafGraphEdge S)
    (h_right : (SheafGraphCell.inl e.1.2 : SheafGraphCell S) ≤ .inr e)
    (x : (mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).stalk (.inl e.1.2)) :
    cast (mkCompatibleCellularSheafOfChains_stalk_inr idx₀ hidx₀ f hf q S chains e)
        ((mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).restrict h_right x) =
      cast (mkCompatibleCellularSheafOfChains_stalk_inl idx₀ hidx₀ f hf q S chains e.1.2) x :=
  eq_of_heq <| (cast_heq _ _).trans <|
    (mkCompatibleCellularSheafOfChains_restrict_right_heq
      idx₀ hidx₀ f hf q S chains e h_right x).trans (cast_heq _ _).symm

theorem mkCompatibleCellularSheafOfChains_restrict_left_heq
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n)
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    (e : SheafGraphEdge S)
    (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell S) ≤ .inr e)
    (x : (mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).stalk (.inl e.1.1))
    (x' : {x' : BirthDeathEntry K //
      x' ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.1) q})
    (hx : HEq x x') :
    HEq ((mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).restrict h_left x)
      (chainUpdateEquiv q (chains e) x') := by
  revert x hx
  rw [mkCompatibleCellularSheafOfChains]
  dsimp only
  intro x hx
  obtain rfl : x = x' := eq_of_heq hx
  change HEq (sheafRestrictOfChains hidx₀ hf q chains h_left x) (chainUpdateEquiv q (chains e) x)
  refine heq_of_eq (Subtype.ext ?_)
  dsimp only [sheafRestrictOfChains]
  rw [dite_eq_right e.2.1]

@[simp] theorem mkCompatibleCellularSheafOfChains_restrict_left
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n)
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    (e : SheafGraphEdge S)
    (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell S) ≤ .inr e)
    (x : (mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).stalk (.inl e.1.1)) :
    cast (mkCompatibleCellularSheafOfChains_stalk_inr idx₀ hidx₀ f hf q S chains e)
        ((mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains).restrict h_left x) =
      chainUpdateEquiv q (chains e)
        (cast (mkCompatibleCellularSheafOfChains_stalk_inl idx₀ hidx₀ f hf q S chains e.1.1) x) :=
  eq_of_heq <| (cast_heq _ _).trans <|
    mkCompatibleCellularSheafOfChains_restrict_left_heq idx₀ hidx₀ f hf q S chains e h_left x _
      (cast_heq _ _).symm

theorem isCompatibleCellularSheaf_mkCompatibleCellularSheafOfChains
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n)
    (chains : ∀ e : SheafGraphEdge S,
      TranspositionChain K (stratumIdx idx₀ f S e.1.1) (stratumIdx idx₀ f S e.1.2))
    (hred : ∀ e : SheafGraphEdge S,
      IsReducedTranspositionChain (idx_start := stratumIdx idx₀ f S e.1.1) (chains e)) :
    IsCompatibleCellularSheaf idx₀ hidx₀ f hf q S
      (mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S chains) :=
  ⟨fun α ↦ mkCompatibleCellularSheafOfChains_stalk_inl idx₀ hidx₀ f hf q S chains α,
    fun e ↦ mkCompatibleCellularSheafOfChains_stalk_inr idx₀ hidx₀ f hf q S chains e,
    fun e h_right x ↦ mkCompatibleCellularSheafOfChains_restrict_right_heq
      idx₀ hidx₀ f hf q S chains e h_right x,
    fun e h_left ↦ ⟨chains e, hred e, fun x x' hxx' ↦
      mkCompatibleCellularSheafOfChains_restrict_left_heq
        idx₀ hidx₀ f hf q S chains e h_left x x' hxx'⟩⟩

/-- Canonical compatible cellular sheaf constructed from `exists_reducedTranspositionChain`. -/
noncomputable def mkCompatibleCellularSheaf
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n) : SetCellularSheaf (SheafGraphCell S) :=
  mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S fun e ↦
    (exists_reducedTranspositionChain
      (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.1)
      (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.2)).choose

theorem isCompatibleCellularSheaf_mkCompatibleCellularSheaf
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (q : ℕ)
    (S : ManifoldStratification I B n) :
    IsCompatibleCellularSheaf idx₀ hidx₀ f hf q S
      (mkCompatibleCellularSheaf idx₀ hidx₀ f hf q S) :=
  isCompatibleCellularSheaf_mkCompatibleCellularSheafOfChains idx₀ hidx₀ f hf q S _ fun e ↦
    (exists_reducedTranspositionChain
      (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.1)
      (isFaceCompatibleOrder_stratumIdx hidx₀ hf e.1.2)).choose_spec

end CompatibleCellularSheaf

/-! ### 3. Edge Value Preservation and PD Sections -/

section SectionsOfCompatibleSheaf

variable {V : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}
  {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {n : ℕ}

/-- Lemma 6.3 (`\label{lem:f_edge}`, `theory.tex:828-837`):
Along any edge `e_{β, α}` (`β.1 ⊆ closure α.1`), evaluating a stalk element at `p ∈ β.1` agrees
with evaluating its image under `F_{v_β ≤ e_{β, α}}`. -/
theorem evalBirthDeathEntry_compatibleSheaf_edge
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {hidx₀ : IsFaceCompatibleOrder K idx₀}
    {f : Finset V → B → ℝ} {hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)}
    (hcont : IsContinuousFiltration K f) {q : ℕ} {S : ManifoldStratification I B n}
    (hconst : ∀ α : S.Stratum, ∃ prec_α, ∀ y ∈ α.1, simplexOrder K (fun σ ↦ f σ y) = prec_α)
    {F : SetCellularSheaf (SheafGraphCell S)}
    (hF : IsCompatibleCellularSheaf idx₀ hidx₀ f hf q S F)
    (e : SheafGraphEdge S)
    (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell S) ≤ .inr e)
    {p : B} (hp : p ∈ e.1.1.1) (x : F.stalk (.inl e.1.1)) :
    evalBirthDeathEntry (fun σ ↦ f σ p) (cast (hF.2.1 e) (F.restrict h_left x)).1 =
      evalBirthDeathEntry (fun σ ↦ f σ p) (cast (hF.1 e.1.1) x).1 := by
  obtain ⟨c, hred, hc⟩ := hF.2.2.2 e h_left
  let x' := cast (hF.1 e.1.1) x
  have hcast_eq : cast (hF.2.1 e) (F.restrict h_left x) = chainUpdateEquiv q c x' :=
    eq_of_heq ((cast_heq (hF.2.1 e) (F.restrict h_left x)).trans
      (hc x x' (cast_heq (hF.1 e.1.1) x).symm))
  rw [hcast_eq]
  refine evalBirthDeathEntry_chainUpdateEquiv_of_reduced q c hred (fun σ ↦ f σ p) ?_ x'
  intro σ τ hlt_β hlt_α
  have hle_p : f σ.1 p ≤ f τ.1 p := by
    rw [stratumIdx_eq_induced idx₀ hconst hp, inducedSimplexIndexing_lt_iff] at hlt_β
    exact hlt_β.elim le_of_lt (fun h ↦ h.1.le)
  have hle_alpha : ∀ y ∈ e.1.2.1, f τ.1 y ≤ f σ.1 y := fun y hy ↦ by
    rw [stratumIdx_eq_induced idx₀ hconst hy, inducedSimplexIndexing_lt_iff] at hlt_α
    exact hlt_α.elim le_of_lt (fun h ↦ h.1.le)
  have hcl : e.1.2.1 ⊆ {y : B | f τ.1 y ≤ f σ.1 y} := hle_alpha
  have hclosed : IsClosed {y : B | f τ.1 y ≤ f σ.1 y} :=
    isClosed_le (hcont τ.1 τ.2) (hcont σ.1 σ.2)
  have hge_p : f τ.1 p ≤ f σ.1 p := (closure_minimal hcl hclosed) (e.2.2 hp)
  exact le_antisymm hle_p hge_p

private noncomputable def stratumOf (S : ManifoldStratification I B n) (p : B) : S.Stratum :=
  (S.existsUnique_stratum p).choose

private lemma mem_stratumOf (S : ManifoldStratification I B n) (p : B) : p ∈ (stratumOf S p).1 :=
  (S.existsUnique_stratum p).choose_spec.1

private lemma stratumOf_eq_of_mem (S : ManifoldStratification I B n) {p : B} {α : S.Stratum}
    (hp : p ∈ α.1) : stratumOf S p = α :=
  ((S.existsUnique_stratum p).choose_spec.2 α hp).symm

private lemma cast_stalk_val_congr {S : ManifoldStratification I B n}
    {F : SetCellularSheaf (SheafGraphCell S)}
    {T : S.Stratum → Set (BirthDeathEntry K)}
    (h : ∀ α : S.Stratum, F.stalk (.inl α) = {e : BirthDeathEntry K // e ∈ T α})
    (s : F.GlobalSection) {α₁ α₂ : S.Stratum} (heq : α₁ = α₂) :
    (cast (h α₁) (s.val (.inl α₁))).1 = (cast (h α₂) (s.val (.inl α₂))).1 := by
  subst heq; rfl

/-- Global section of the PD bundle induced by a global section `s_bar` of a compatible cellular
sheaf. -/
noncomputable def pdSectionOfCompatibleSection
    (hK : K.faces.Finite) {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    {hidx₀ : IsFaceCompatibleOrder K idx₀} {f : Finset V → B → ℝ}
    {hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)} (hcont : IsContinuousFiltration K f)
    {q : ℕ} {S : ManifoldStratification I B n}
    (hconst : ∀ α : S.Stratum, ∃ prec_α, ∀ y ∈ α.1, simplexOrder K (fun σ ↦ f σ y) = prec_α)
    {F : SetCellularSheaf (SheafGraphCell S)}
    (hF : IsCompatibleCellularSheaf idx₀ hidx₀ f hf q S F)
    (s_bar : F.GlobalSection) :
    GlobalSection (FiberedFiltration.ofConst K hK f hf) q where
  toFun p :=
    let α := stratumOf S p
    let e_α := (cast (hF.1 α) (s_bar.val (.inl α))).1
    let z := evalBirthDeathEntry (fun σ ↦ f σ p) e_α
    ⟨(p, z), by
      change z ∈ persistenceDiagramSet hK (hf p) q
      rw [persistenceDiagramSet_eq_union_image_birthDeathTemplate hK (hf p)
        (isCompatibleSimplexIndexing_stratumIdx hidx₀ hf hconst (mem_stratumOf S p)) q]
      exact Or.inr ⟨e_α, (cast (hF.1 α) (s_bar.val (.inl α))).2, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_id.prodMk ?_) _
    refine S.continuous_of_continuousOn_closure fun α ↦ ?_
    let e_α := (cast (hF.1 α) (s_bar.val (.inl α))).1
    let g_α : B → EReal × EReal := fun p ↦ evalBirthDeathEntry (fun σ ↦ f σ p) e_α
    have hg_cont : Continuous g_α := by
      rcases e_α with ⟨σ_b, _ | σ_d⟩
      · change Continuous fun p ↦ ((f σ_b.1 p : EReal), (⊤ : EReal))
        exact (continuous_coe_real_ereal.comp (hcont σ_b.1 σ_b.2)).prodMk continuous_const
      · change Continuous fun p ↦ ((f σ_b.1 p : EReal), (f σ_d.1 p : EReal))
        exact (continuous_coe_real_ereal.comp (hcont σ_b.1 σ_b.2)).prodMk
          (continuous_coe_real_ereal.comp (hcont σ_d.1 σ_d.2))
    refine hg_cont.continuousOn.congr fun p hp_cl ↦ ?_
    let β := stratumOf S p
    have hpβ : p ∈ β.1 := mem_stratumOf S p
    have hβ_sub : β.1 ⊆ closure α.1 := S.frontier_axiom α.2 β.2 ⟨p, hpβ, hp_cl⟩
    by_cases hβα : β = α
    · exact congrArg (evalBirthDeathEntry (fun σ ↦ f σ p))
        (cast_stalk_val_congr hF.1 s_bar hβα)
    · let e : SheafGraphEdge S := ⟨(β, α), hβα, hβ_sub⟩
      have h_left := sheafGraphCell_edge_left_le e
      have h_right := sheafGraphCell_edge_right_le e
      have hcompat_eq : (cast (hF.2.1 e) (F.restrict h_left (s_bar.val (.inl β)))).1 = e_α := by
        have hs_eq : F.restrict h_left (s_bar.val (.inl β)) =
            F.restrict h_right (s_bar.val (.inl α)) := by
          rw [← s_bar.compat h_left, ← s_bar.compat h_right]
        have hheq : HEq (cast (hF.2.1 e) (F.restrict h_left (s_bar.val (.inl β))))
            (cast (hF.1 α) (s_bar.val (.inl α))) := by
          refine (cast_heq _ _).trans ?_
          rw [hs_eq]
          exact (hF.2.2.1 e h_right (s_bar.val (.inl α))).trans (cast_heq _ _).symm
        exact congrArg Subtype.val (eq_of_heq hheq)
      change evalBirthDeathEntry (fun σ ↦ f σ p) (cast (hF.1 β) (s_bar.val (.inl β))).1 =
        evalBirthDeathEntry (fun σ ↦ f σ p) e_α
      rw [← hcompat_eq]
      exact (evalBirthDeathEntry_compatibleSheaf_edge hcont hconst hF e h_left hpβ
        (s_bar.val (.inl β))).symm
  proj_apply _ := rfl

theorem pdSectionOfCompatibleSection_apply
    (hK : K.faces.Finite) {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    {hidx₀ : IsFaceCompatibleOrder K idx₀} {f : Finset V → B → ℝ}
    {hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)} (hcont : IsContinuousFiltration K f)
    {q : ℕ} {S : ManifoldStratification I B n}
    (hconst : ∀ α : S.Stratum, ∃ prec_α, ∀ y ∈ α.1, simplexOrder K (fun σ ↦ f σ y) = prec_α)
    {F : SetCellularSheaf (SheafGraphCell S)}
    (hF : IsCompatibleCellularSheaf idx₀ hidx₀ f hf q S F)
    (s_bar : F.GlobalSection) {p₀ : B} {α₀ : S.Stratum} (hp₀ : p₀ ∈ α₀.1) :
    (pdSectionOfCompatibleSection hK hcont hconst hF s_bar p₀).1 =
      (p₀, evalBirthDeathEntry (fun σ ↦ f σ p₀) (cast (hF.1 α₀) (s_bar.val (.inl α₀))).1) := by
  dsimp [pdSectionOfCompatibleSection]
  exact congrArg (fun u ↦ (p₀, evalBirthDeathEntry (fun σ ↦ f σ p₀) u))
    (cast_stalk_val_congr hF.1 s_bar (stratumOf_eq_of_mem S hp₀))

/-- Proposition 6.4 (`\label{prop:discrete_secs}`, `theory.tex:840-867`): every global section of
a compatible cellular sheaf yields a global section of the PD bundle passing through the evaluated
stalk entry at `p₀ ∈ α₀.1`. -/
theorem globalSection_pdBundle_of_compatibleSheaf
    (hK : K.faces.Finite) {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    {hidx₀ : IsFaceCompatibleOrder K idx₀} {f : Finset V → B → ℝ}
    {hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)} (hcont : IsContinuousFiltration K f)
    {q : ℕ} {S : ManifoldStratification I B n}
    (hconst : ∀ α : S.Stratum, ∃ prec_α, ∀ y ∈ α.1, simplexOrder K (fun σ ↦ f σ y) = prec_α)
    {F : SetCellularSheaf (SheafGraphCell S)}
    (hF : IsCompatibleCellularSheaf idx₀ hidx₀ f hf q S F)
    (s_bar : F.GlobalSection) (p₀ : B) {α₀ : S.Stratum} (hp₀ : p₀ ∈ α₀.1)
    {z₀ : EReal × EReal}
    (hz₀ : z₀ = evalBirthDeathEntry (fun σ ↦ f σ p₀) (cast (hF.1 α₀) (s_bar.val (.inl α₀))).1) :
    ∃ s : GlobalSection (FiberedFiltration.ofConst K hK f hf) q, (s p₀).1 = (p₀, z₀) :=
  ⟨pdSectionOfCompatibleSection hK hcont hconst hF s_bar,
    (pdSectionOfCompatibleSection_apply hK hcont hconst hF s_bar hp₀).trans (by rw [hz₀])⟩

end SectionsOfCompatibleSheaf

end Papers.arxiv_2210_05124

end
