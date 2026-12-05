module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean English, Alexandr Kostochka, Dara
   Zirlin, "Saturation for the 3-uniform loose 3-cycle", arXiv:2202.07149,
   https://arxiv.org/abs/2202.07149, DOI: https://doi.org/10.1016/j.disc.2023.113504. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07149.GarbageSets

/-!
# Edge Classification, Helpfulness, and Half-Helpfulness

Formalizes the Section 6.2 classification of `(M, L, L)` edges into mutually exclusive needy, rich,
and reasonable edges, together with helpfulness (`IsHelpful`), `donorCount`, and half-helpfulness
(`IsHalfHelpful`).

## Main declarations

- `Papers.arxiv_2202_07149.suppCount`, `oneFlatTwoCount`, `IsRichPair`, `IsRichVertex`,
  `IsExceptionalWithException`, `IsExceptionalEdge`, `IsNeedyVertex`, `IsMLLEdge`,
  `IsNeedyWithRecipient`, `IsNeedyEdge`, `IsRichWithRecipient`, `IsRichEdge`, `IsReasonableEdge`,
  `richCount`, `reasCount`, `isMLLEdge_tripartition`
- `Papers.arxiv_2202_07149.IsHelpful`, `donorCount`, `IsHalfHelpful`, `isHelpful_iff_nat`,
  `isHalfHelpful_iff_nat`, `degree_ge_eight_isHelpful`, `IsHelpful.isHalfHelpful`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 6.2 (lines 870–911, ,
  ): `IsRichPair`..`IsHalfHelpful`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Edge Classification and Helpfulness Counts -/

section DischargingClassification

variable {V : Type*}

/-- `supp(v)`: the number of `(M, M, v)` edges incident to a vertex `v` (edges `e ∈ G.incEdges v`
with `2 ≤ #(e ∩ nonLowVertices G l)`). -/
def suppCount [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) : ℕ :=
  #((G.incEdges v).filter fun e ↦ 2 ≤ #(e ∩ nonLowVertices G l))

/-- Definitional unfolding of `suppCount G l v`. -/
lemma suppCount_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    suppCount G l v = #((G.incEdges v).filter fun e ↦ 2 ≤ #(e ∩ nonLowVertices G l)) := by rfl

/-- For a low vertex `v`, `v` is supported iff `1 ≤ suppCount G l v`. -/
lemma isSupported_iff_one_le_suppCount [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {v : V} (hv : v ∈ lowVertices G l) :
    IsSupported G l v ↔ 1 ≤ suppCount G l v := by
  rw [isSupported_iff, suppCount_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  simp only [hv, true_and, Finset.Nonempty, mem_filter, mem_incEdges_iff, and_assoc]

/-- `flat(v)`: the number of edges incident to `v` containing a `1`-flat `2`-vertex distinct from
`v`. -/
noncomputable def oneFlatTwoCount [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : ℕ := by
  classical
  exact #((G.incEdges v).filter fun e ↦ ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t)

/-- Definitional unfolding of `oneFlatTwoCount G l v`. -/
lemma oneFlatTwoCount_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    oneFlatTwoCount G l v = by
      classical
      exact #((G.incEdges v).filter fun e ↦
        ∃ t ∈ e, t ≠ v ∧ G.degree t = 2 ∧ IsKFlat G l 1 t) := by
  rfl

/-- `oneFlatTwoCount G l v ≤ G.degree v`. -/
lemma oneFlatTwoCount_le_degree [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : oneFlatTwoCount G l v ≤ G.degree v := by
  classical
  rw [oneFlatTwoCount_def, degree_def]
  exact card_filter_le _ _

/-- A pair `(h, u)` with `h ∈ M` and `u ∈ L` is **rich** if `3 ≤ G.codegree {h, u}`. -/
def IsRichPair [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (h u : V) : Prop :=
  h ∈ nonLowVertices G l ∧ u ∈ lowVertices G l ∧ 3 ≤ G.codegree {h, u}

/-- Definitional unfolding of `IsRichPair G l h u`. -/
lemma isRichPair_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (h u : V) :
    IsRichPair G l h u =
      (h ∈ nonLowVertices G l ∧ u ∈ lowVertices G l ∧ 3 ≤ G.codegree {h, u}) := by
  rfl

/-- Logical characterization of `IsRichPair G l h u`. -/
@[simp, grind =] lemma isRichPair_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {h u : V} :
    IsRichPair G l h u ↔
      h ∈ nonLowVertices G l ∧ u ∈ lowVertices G l ∧ 3 ≤ G.codegree {h, u} :=
  Iff.rfl

/-- A low vertex `u ∈ L` is **rich** if there exists `h ∈ M` such that `(h, u)` is a rich pair. -/
def IsRichVertex [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (u : V) : Prop :=
  ∃ h : V, IsRichPair G l h u

/-- Definitional unfolding of `IsRichVertex G l u`. -/
lemma isRichVertex_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (u : V) :
    IsRichVertex G l u = ∃ h : V, IsRichPair G l h u := by rfl

/-- Logical characterization of `IsRichVertex G l u`. -/
@[simp, grind =] lemma isRichVertex_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {u : V} :
    IsRichVertex G l u ↔ ∃ h : V, IsRichPair G l h u := Iff.rfl

/-- An edge `e ∈ G.edges` is **exceptional with exception `v`** if `e = {h, v, u}` with `h ∈ M`,
`v, u ∈ L`, `v ≠ u`, `d(u) = 4`, `d(hv) = 2`, `d(v) ≥ 4`, `(h, u)` rich, and `flat(u) = 2`. -/
def IsExceptionalWithException [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (v : V) : Prop :=
  e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
    v ∈ lowVertices G l ∧ v ≠ u ∧ e = {h, v, u} ∧
      G.degree u = 4 ∧ G.codegree {h, v} = 2 ∧ 4 ≤ G.degree v ∧
      IsRichPair G l h u ∧ oneFlatTwoCount G l u = 2

/-- Definitional unfolding of `IsExceptionalWithException G l e v`. -/
lemma isExceptionalWithException_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (e : Finset V) (v : V) :
    IsExceptionalWithException G l e v =
      (e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
        v ∈ lowVertices G l ∧ v ≠ u ∧ e = {h, v, u} ∧
          G.degree u = 4 ∧ G.codegree {h, v} = 2 ∧ 4 ≤ G.degree v ∧
          IsRichPair G l h u ∧ oneFlatTwoCount G l u = 2) := by
  rfl

/-- Logical characterization of `IsExceptionalWithException G l e v`. -/
@[simp, grind =] lemma isExceptionalWithException_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {e : Finset V} {v : V} :
    IsExceptionalWithException G l e v ↔
      e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
        v ∈ lowVertices G l ∧ v ≠ u ∧ e = {h, v, u} ∧
          G.degree u = 4 ∧ G.codegree {h, v} = 2 ∧ 4 ≤ G.degree v ∧
          IsRichPair G l h u ∧ oneFlatTwoCount G l u = 2 :=
  Iff.rfl

/-- An edge `e` is **exceptional** if it is exceptional with some exception `v`. -/
def IsExceptionalEdge [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) : Prop :=
  ∃ v : V, IsExceptionalWithException G l e v

/-- Definitional unfolding of `IsExceptionalEdge G l e`. -/
lemma isExceptionalEdge_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) :
    IsExceptionalEdge G l e = ∃ v : V, IsExceptionalWithException G l e v := by rfl

/-- Logical characterization of `IsExceptionalEdge G l e`. -/
@[simp, grind =] lemma isExceptionalEdge_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {e : Finset V} :
    IsExceptionalEdge G l e ↔ ∃ v : V, IsExceptionalWithException G l e v := Iff.rfl

/-- A vertex `v` is **needy** if `v ∈ L` and `v` is either a `2`-vertex or a `1`-flat `3`-vertex. -/
def IsNeedyVertex [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) : Prop :=
  v ∈ lowVertices G l ∧ (G.degree v = 2 ∨ (G.degree v = 3 ∧ IsKFlat G l 1 v))

/-- Definitional unfolding of `IsNeedyVertex G l v`. -/
lemma isNeedyVertex_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    IsNeedyVertex G l v =
      (v ∈ lowVertices G l ∧ (G.degree v = 2 ∨ (G.degree v = 3 ∧ IsKFlat G l 1 v))) := by
  rfl

/-- Logical characterization of `IsNeedyVertex G l v`. -/
@[simp, grind =] lemma isNeedyVertex_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {v : V} :
    IsNeedyVertex G l v ↔
      v ∈ lowVertices G l ∧ (G.degree v = 2 ∨ (G.degree v = 3 ∧ IsKFlat G l 1 v)) :=
  Iff.rfl

/-- An edge `e ∈ G.edges` is an **`(M, L, L)` edge** if `e = {h, u, v}` with `h ∈ M`, `u, v ∈ L`,
and `u ≠ v`. -/
def IsMLLEdge [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (e : Finset V) :
    Prop :=
  e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l, ∃ v ∈ lowVertices G l,
    u ≠ v ∧ e = {h, u, v}

/-- Definitional unfolding of `IsMLLEdge G l e`. -/
lemma isMLLEdge_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (e : Finset V) :
    IsMLLEdge G l e =
      (e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l, ∃ v ∈ lowVertices G l,
        u ≠ v ∧ e = {h, u, v}) := by
  rfl

/-- Logical characterization of `IsMLLEdge G l e`. -/
@[simp, grind =] lemma isMLLEdge_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {e : Finset V} :
    IsMLLEdge G l e ↔
      e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l, ∃ v ∈ lowVertices G l,
        u ≠ v ∧ e = {h, u, v} :=
  Iff.rfl

private lemma mll_triple_eq [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {h₁ h₂ u₁ u₂ v₁ v₂ : V} (hh1 : h₁ ∈ nonLowVertices G l) (hh2 : h₂ ∈ nonLowVertices G l)
    (hu1 : u₁ ∈ lowVertices G l) (hu2 : u₂ ∈ lowVertices G l)
    (hv1 : v₁ ∈ lowVertices G l) (hv2 : v₂ ∈ lowVertices G l)
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (heq : ({h₁, u₁, v₁} : Finset V) = {h₂, u₂, v₂}) :
    h₁ = h₂ ∧ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) := by
  have hdisj := disjoint_lowVertices_nonLowVertices G l
  have hmemh1 : h₁ ∈ ({h₂, u₂, v₂} : Finset V) := heq ▸ by simp
  have hh12 : h₁ = h₂ := by
    simp only [mem_insert, mem_singleton] at hmemh1
    rcases hmemh1 with rfl | rfl | rfl
    · rfl
    · exact absurd hh1 (disjoint_left.mp hdisj hu2)
    · exact absurd hh1 (disjoint_left.mp hdisj hv2)
  subst hh12
  have hmemu1 : u₁ ∈ ({h₁, u₂, v₂} : Finset V) := heq ▸ by simp
  have hmemv1 : v₁ ∈ ({h₁, u₂, v₂} : Finset V) := heq ▸ by simp
  simp only [mem_insert, mem_singleton] at hmemu1 hmemv1
  refine ⟨rfl, ?_⟩
  rcases hmemu1 with rfl | rfl | rfl
  · exact absurd hh1 (disjoint_left.mp hdisj hu1)
  · rcases hmemv1 with rfl | rfl | rfl
    · exact absurd hh1 (disjoint_left.mp hdisj hv1)
    · exact absurd rfl h1
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases hmemv1 with rfl | rfl | rfl
    · exact absurd hh1 (disjoint_left.mp hdisj hv1)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl h1

/-- An `(M, L, L)` edge `e = {h, u, v}` is **needy with recipient `v`** if `v` is needy and `u`
is not needy. -/
def IsNeedyWithRecipient [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (v : V) : Prop :=
  e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
    v ∈ lowVertices G l ∧ u ≠ v ∧ e = {h, u, v} ∧ IsNeedyVertex G l v ∧ ¬ IsNeedyVertex G l u

/-- Definitional unfolding of `IsNeedyWithRecipient G l e v`. -/
lemma isNeedyWithRecipient_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (v : V) :
    IsNeedyWithRecipient G l e v =
      (e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
        v ∈ lowVertices G l ∧ u ≠ v ∧ e = {h, u, v} ∧
          IsNeedyVertex G l v ∧ ¬ IsNeedyVertex G l u) := by
  rfl

/-- Logical characterization of `IsNeedyWithRecipient G l e v`. -/
@[simp, grind =] lemma isNeedyWithRecipient_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {e : Finset V} {v : V} :
    IsNeedyWithRecipient G l e v ↔
      e ∈ G.edges ∧ ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
        v ∈ lowVertices G l ∧ u ≠ v ∧ e = {h, u, v} ∧
          IsNeedyVertex G l v ∧ ¬ IsNeedyVertex G l u :=
  Iff.rfl

/-- The recipient of a needy edge is unique. -/
theorem IsNeedyWithRecipient.unique [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {e : Finset V} {v₁ v₂ : V}
    (h₁ : IsNeedyWithRecipient G l e v₁) (h₂ : IsNeedyWithRecipient G l e v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨_, h1, hh1, u1, hu1, hv1, hne1, he1, hnv1, _⟩
  rcases h₂ with ⟨_, h2, hh2, u2, hu2, hv2, hne2, he2, _, hnu2⟩
  rcases mll_triple_eq hh1 hh2 hu1 hu2 hv1 hv2 hne1 hne2 (he1.symm.trans he2) with
    ⟨_, ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  · exact absurd hnv1 hnu2

/-- An edge `e` is **needy** if it is needy with some recipient `v`. -/
def IsNeedyEdge [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) : Prop :=
  ∃ v : V, IsNeedyWithRecipient G l e v

/-- Definitional unfolding of `IsNeedyEdge G l e`. -/
lemma isNeedyEdge_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) :
    IsNeedyEdge G l e = ∃ v : V, IsNeedyWithRecipient G l e v := by rfl

/-- Logical characterization of `IsNeedyEdge G l e`. -/
@[simp, grind =] lemma isNeedyEdge_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {e : Finset V} :
    IsNeedyEdge G l e ↔ ∃ v : V, IsNeedyWithRecipient G l e v := Iff.rfl

/-- Every needy edge is an `(M, L, L)` edge. -/
lemma IsNeedyEdge.isMLLEdge [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {e : Finset V} (h : IsNeedyEdge G l e) : IsMLLEdge G l e := by
  rcases h with ⟨v, he, h0, hh0, u, hu, hv, huv, rfl, _, _⟩
  exact ⟨he, h0, hh0, u, hu, v, hv, huv, rfl⟩

/-- A non-needy, non-exceptional `(M, L, L)` edge `e = {h, u, v}` is **rich with recipient `v`** if
`d(v) ≤ 7`, `v` is unsupported, `(h, v)` is not rich, and at least one of `(h, u)` rich,
`d(u) ≥ 3 ∧ u` supported, or `d(u) ≥ 8` holds. -/
def IsRichWithRecipient [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (v : V) : Prop :=
  e ∈ G.edges ∧ ¬ IsNeedyEdge G l e ∧ ¬ IsExceptionalEdge G l e ∧
    ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
      v ∈ lowVertices G l ∧ u ≠ v ∧ e = {h, u, v} ∧
      G.degree v ≤ 7 ∧ IsUnsupported G l v ∧ ¬ IsRichPair G l h v ∧
      (IsRichPair G l h u ∨ (3 ≤ G.degree u ∧ IsSupported G l u) ∨ 8 ≤ G.degree u)

/-- Definitional unfolding of `IsRichWithRecipient G l e v`. -/
lemma isRichWithRecipient_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (v : V) :
    IsRichWithRecipient G l e v =
      (e ∈ G.edges ∧ ¬ IsNeedyEdge G l e ∧ ¬ IsExceptionalEdge G l e ∧
        ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
          v ∈ lowVertices G l ∧ u ≠ v ∧ e = {h, u, v} ∧
          G.degree v ≤ 7 ∧ IsUnsupported G l v ∧ ¬ IsRichPair G l h v ∧
          (IsRichPair G l h u ∨ (3 ≤ G.degree u ∧ IsSupported G l u) ∨ 8 ≤ G.degree u)) := by
  rfl

/-- Logical characterization of `IsRichWithRecipient G l e v`. -/
@[simp, grind =] lemma isRichWithRecipient_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {e : Finset V} {v : V} :
    IsRichWithRecipient G l e v ↔
      e ∈ G.edges ∧ ¬ IsNeedyEdge G l e ∧ ¬ IsExceptionalEdge G l e ∧
        ∃ h ∈ nonLowVertices G l, ∃ u ∈ lowVertices G l,
          v ∈ lowVertices G l ∧ u ≠ v ∧ e = {h, u, v} ∧
          G.degree v ≤ 7 ∧ IsUnsupported G l v ∧ ¬ IsRichPair G l h v ∧
          (IsRichPair G l h u ∨ (3 ≤ G.degree u ∧ IsSupported G l u) ∨ 8 ≤ G.degree u) :=
  Iff.rfl

/-- The recipient of a rich edge is unique. -/
theorem IsRichWithRecipient.unique [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {e : Finset V} {v₁ v₂ : V}
    (h₁ : IsRichWithRecipient G l e v₁) (h₂ : IsRichWithRecipient G l e v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨_, _, _, h1, hh1, u1, hu1, hv1, hne1, he1, _, _, _, hcond1⟩
  rcases h₂ with ⟨_, _, _, h2, hh2, u2, hu2, hv2, hne2, he2, hd2, huns2, hnr2, _⟩
  rcases mll_triple_eq hh1 hh2 hu1 hu2 hv1 hv2 hne1 hne2 (he1.symm.trans he2) with
    ⟨rfl, ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  · rcases hcond1 with hrich | ⟨_, hsupp⟩ | hge8
    · exact absurd hrich hnr2
    · exact absurd hsupp (isUnsupported_iff.mp huns2).2
    · omega

/-- An edge `e` is **rich** if it is rich with some recipient `v`. -/
def IsRichEdge [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (e : Finset V) :
    Prop :=
  ∃ v : V, IsRichWithRecipient G l e v

/-- Definitional unfolding of `IsRichEdge G l e`. -/
lemma isRichEdge_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) :
    IsRichEdge G l e = ∃ v : V, IsRichWithRecipient G l e v := by rfl

/-- Logical characterization of `IsRichEdge G l e`. -/
@[simp, grind =] lemma isRichEdge_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {e : Finset V} :
    IsRichEdge G l e ↔ ∃ v : V, IsRichWithRecipient G l e v := Iff.rfl

/-- Every rich edge is an `(M, L, L)` edge. -/
lemma IsRichEdge.isMLLEdge [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {e : Finset V} (h : IsRichEdge G l e) : IsMLLEdge G l e := by
  rcases h with ⟨v, he, _, _, h0, hh0, u, hu, hv, huv, rfl, _⟩
  exact ⟨he, h0, hh0, u, hu, v, hv, huv, rfl⟩

/-- An `(M, L, L)` edge is **reasonable** if it is neither needy nor rich. -/
def IsReasonableEdge [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) : Prop :=
  IsMLLEdge G l e ∧ ¬ IsNeedyEdge G l e ∧ ¬ IsRichEdge G l e

/-- Definitional unfolding of `IsReasonableEdge G l e`. -/
lemma isReasonableEdge_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) :
    IsReasonableEdge G l e = (IsMLLEdge G l e ∧ ¬ IsNeedyEdge G l e ∧ ¬ IsRichEdge G l e) := by
  rfl

/-- Logical characterization of `IsReasonableEdge G l e`. -/
@[simp, grind =] lemma isReasonableEdge_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {e : Finset V} :
    IsReasonableEdge G l e ↔ IsMLLEdge G l e ∧ ¬ IsNeedyEdge G l e ∧ ¬ IsRichEdge G l e :=
  Iff.rfl

/-- Needy, rich, and reasonable edges are mutually exclusive and partition `IsMLLEdge G l`. -/
theorem isMLLEdge_tripartition [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {e : Finset V} (h : IsMLLEdge G l e) :
    (IsNeedyEdge G l e ∨ IsRichEdge G l e ∨ IsReasonableEdge G l e) ∧
      ¬ (IsNeedyEdge G l e ∧ IsRichEdge G l e) ∧
      ¬ (IsNeedyEdge G l e ∧ IsReasonableEdge G l e) ∧
      ¬ (IsRichEdge G l e ∧ IsReasonableEdge G l e) := by
  refine ⟨?_, fun ⟨hn, hr⟩ ↦ let ⟨_, _, hnn, _⟩ := hr; hnn hn,
    fun ⟨hn, hreas⟩ ↦ hreas.2.1 hn, fun ⟨hr, hreas⟩ ↦ hreas.2.2 hr⟩
  by_cases hn : IsNeedyEdge G l e
  · exact Or.inl hn
  · by_cases hr : IsRichEdge G l e
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨h, hn, hr⟩)

/-- `rich(v)`: the number of rich edges in which `v` is the recipient. -/
noncomputable def richCount [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : ℕ := by
  classical
  exact #((G.incEdges v).filter fun e ↦ IsRichWithRecipient G l e v)

/-- Definitional unfolding of `richCount G l v`. -/
lemma richCount_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    richCount G l v = by
      classical
      exact #((G.incEdges v).filter fun e ↦ IsRichWithRecipient G l e v) := by
  rfl

/-- `reas(v)`: the number of reasonable edges containing `v`. -/
noncomputable def reasCount [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : ℕ := by
  classical
  exact #((G.incEdges v).filter fun e ↦ IsReasonableEdge G l e)

/-- Definitional unfolding of `reasCount G l v`. -/
lemma reasCount_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    reasCount G l v = by
      classical
      exact #((G.incEdges v).filter fun e ↦ IsReasonableEdge G l e) := by
  rfl

/-- A low vertex `v ∈ L` with `3 ≤ G.degree v` is **helpful** if
`d(v) + 2 supp(v) + rich(v) + (1/2) reas(v) ≥ (1/2) flat(v) + 4`. -/
def IsHelpful [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) : Prop :=
  v ∈ lowVertices G l ∧ 3 ≤ G.degree v ∧
    ((oneFlatTwoCount G l v : ℝ) / 2 + 4 ≤
      (G.degree v : ℝ) + 2 * (suppCount G l v : ℝ) + (richCount G l v : ℝ) +
        (reasCount G l v : ℝ) / 2)

/-- Definitional unfolding of `IsHelpful G l v`. -/
lemma isHelpful_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    IsHelpful G l v =
      (v ∈ lowVertices G l ∧ 3 ≤ G.degree v ∧
        ((oneFlatTwoCount G l v : ℝ) / 2 + 4 ≤
          (G.degree v : ℝ) + 2 * (suppCount G l v : ℝ) + (richCount G l v : ℝ) +
            (reasCount G l v : ℝ) / 2)) := by
  rfl

/-- Logical characterization of `IsHelpful G l v`. -/
@[simp, grind =] lemma isHelpful_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {v : V} :
    IsHelpful G l v ↔
      v ∈ lowVertices G l ∧ 3 ≤ G.degree v ∧
        ((oneFlatTwoCount G l v : ℝ) / 2 + 4 ≤
          (G.degree v : ℝ) + 2 * (suppCount G l v : ℝ) + (richCount G l v : ℝ) +
            (reasCount G l v : ℝ) / 2) :=
  Iff.rfl

/-- Natural-number characterization of `IsHelpful G l v` cleared of denominators. -/
theorem isHelpful_iff_nat [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    IsHelpful G l v ↔
      v ∈ lowVertices G l ∧ 3 ≤ G.degree v ∧
        8 + oneFlatTwoCount G l v ≤
          2 * G.degree v + 4 * suppCount G l v + 2 * richCount G l v + reasCount G l v := by
  rw [isHelpful_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hiff : ((8 + oneFlatTwoCount G l v : ℕ) : ℝ) ≤
      ((2 * G.degree v + 4 * suppCount G l v + 2 * richCount G l v + reasCount G l v : ℕ) : ℝ) ↔
      8 + oneFlatTwoCount G l v ≤
        2 * G.degree v + 4 * suppCount G l v + 2 * richCount G l v + reasCount G l v := by
    exact_mod_cast Iff.rfl
  rw [← hiff]
  push_cast
  constructor <;> intro h <;> linarith

/-- Every low vertex of degree at least `8` is helpful. -/
theorem degree_ge_eight_isHelpful [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {v : V} (hvL : v ∈ lowVertices G l) (hd : 8 ≤ G.degree v) : IsHelpful G l v := by
  rw [isHelpful_iff_nat]
  have hflat := oneFlatTwoCount_le_degree G l v
  exact ⟨hvL, by omega, by omega⟩

/-- `donor(v)`: the number of edges incident to `v` containing a `1`-flat `2`-vertex `t ≠ v`
whose third vertex `w` is either in `M` or is a non-helpful vertex in `L`. -/
noncomputable def donorCount [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : ℕ := by
  classical
  exact #((G.incEdges v).filter fun e ↦
    ∃ t ∈ e, ∃ w ∈ e, t ≠ v ∧ w ≠ v ∧ t ≠ w ∧ G.degree t = 2 ∧ IsKFlat G l 1 t ∧
      (w ∈ nonLowVertices G l ∨ (w ∈ lowVertices G l ∧ ¬ IsHelpful G l w)))

/-- Definitional unfolding of `donorCount G l v`. -/
lemma donorCount_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    donorCount G l v = by
      classical
      exact #((G.incEdges v).filter fun e ↦
        ∃ t ∈ e, ∃ w ∈ e, t ≠ v ∧ w ≠ v ∧ t ≠ w ∧ G.degree t = 2 ∧ IsKFlat G l 1 t ∧
          (w ∈ nonLowVertices G l ∨ (w ∈ lowVertices G l ∧ ¬ IsHelpful G l w))) := by
  rfl

/-- `donorCount G l v ≤ oneFlatTwoCount G l v`. -/
lemma donorCount_le_oneFlatTwoCount [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (v : V) : donorCount G l v ≤ oneFlatTwoCount G l v := by
  classical
  rw [donorCount_def, oneFlatTwoCount_def]
  refine card_le_card fun e he ↦ ?_
  rcases mem_filter.mp he with ⟨heinc, t, ht, _, _, htv, _, _, htd, htf, _⟩
  exact mem_filter.mpr ⟨heinc, t, ht, htv, htd, htf⟩

/-- A low vertex `v ∈ L` with `3 ≤ G.degree v` is **half-helpful** if
`d(v) + 2 supp(v) + rich(v) + (1/2) reas(v) ≥ (1/2) donor(v) + 4`. -/
def IsHalfHelpful [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) : Prop :=
  v ∈ lowVertices G l ∧ 3 ≤ G.degree v ∧
    ((donorCount G l v : ℝ) / 2 + 4 ≤
      (G.degree v : ℝ) + 2 * (suppCount G l v : ℝ) + (richCount G l v : ℝ) +
        (reasCount G l v : ℝ) / 2)

/-- Definitional unfolding of `IsHalfHelpful G l v`. -/
lemma isHalfHelpful_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    IsHalfHelpful G l v =
      (v ∈ lowVertices G l ∧ 3 ≤ G.degree v ∧
        ((donorCount G l v : ℝ) / 2 + 4 ≤
          (G.degree v : ℝ) + 2 * (suppCount G l v : ℝ) + (richCount G l v : ℝ) +
            (reasCount G l v : ℝ) / 2)) := by
  rfl

/-- Logical characterization of `IsHalfHelpful G l v`. -/
@[simp, grind =] lemma isHalfHelpful_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {v : V} :
    IsHalfHelpful G l v ↔
      v ∈ lowVertices G l ∧ 3 ≤ G.degree v ∧
        ((donorCount G l v : ℝ) / 2 + 4 ≤
          (G.degree v : ℝ) + 2 * (suppCount G l v : ℝ) + (richCount G l v : ℝ) +
            (reasCount G l v : ℝ) / 2) :=
  Iff.rfl

/-- Natural-number characterization of `IsHalfHelpful G l v` cleared of denominators. -/
theorem isHalfHelpful_iff_nat [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {v : V} :
    IsHalfHelpful G l v ↔
      v ∈ lowVertices G l ∧ 3 ≤ G.degree v ∧
        8 + donorCount G l v ≤
          2 * G.degree v + 4 * suppCount G l v + 2 * richCount G l v + reasCount G l v := by
  rw [isHalfHelpful_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hiff : ((8 + donorCount G l v : ℕ) : ℝ) ≤
      ((2 * G.degree v + 4 * suppCount G l v + 2 * richCount G l v + reasCount G l v : ℕ) : ℝ) ↔
      8 + donorCount G l v ≤
        2 * G.degree v + 4 * suppCount G l v + 2 * richCount G l v + reasCount G l v := by
    exact_mod_cast Iff.rfl
  rw [← hiff]
  push_cast
  constructor <;> intro h <;> linarith

/-- Every helpful vertex is half-helpful. -/
lemma IsHelpful.isHalfHelpful [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {v : V} (hv : IsHelpful G l v) : IsHalfHelpful G l v := by
  rw [isHelpful_iff_nat] at hv
  rw [isHalfHelpful_iff_nat]
  have hle := donorCount_le_oneFlatTwoCount G l v
  exact ⟨hv.1, hv.2.1, by omega⟩

end DischargingClassification

end Papers.arxiv_2202_07149
