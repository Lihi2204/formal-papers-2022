module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Goorevitch, Ron Holzman, "Rainbow
   triangles in families of triangles", arXiv:2209.15493, https://arxiv.org/abs/2209.15493.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Sym

import Mathlib.Data.Finset.Card

/-!
# Definitions, Rainbow Triangles, and Basic Structural Lemmas

Core definitions and foundational lemmas for Goorevitch and Holzman, *Rainbow triangles in families
of triangles* (`arXiv:2209.15493`, Sections 1 and 2).

## Main declarations

* `Papers.arxiv_2209_15493.IsRainbowSet`: general rainbow subset predicate for an indexed family
  of sets (`∃ σ : R → ι, Injective σ ∧ ∀ e, e.1 ∈ F (σ e)`).
* `Papers.arxiv_2209_15493.triangleEdgeSet`: the set of three unordered non-diagonal pairs
  (edges) spanned by a triangle `t : Finset V`.
* `Papers.arxiv_2209_15493.IsTriangleFamily`,
  `Papers.arxiv_2209_15493.HasRainbowTriangle`,
  `Papers.arxiv_2209_15493.IsRainbowTriangleFree`: distinct-triangle families and rainbow
  triangle freeness, bridged to `IsRainbowSet` via `hasRainbowTriangle_iff_isRainbowSet`.
* `Papers.arxiv_2209_15493.IsTriangleMultiset`,
  `Papers.arxiv_2209_15493.HasMultisetRainbowTriangle`,
  `Papers.arxiv_2209_15493.IsMultisetRainbowTriangleFree`: multiset triangle families allowing
  repetitions, bridged to `IsRainbowSet` via `hasMultisetRainbowTriangle_iff_isRainbowSet` and
  `hasMultisetRainbowTriangle_iff_exists_isRainbowSet`.
* `Papers.arxiv_2209_15493.unionGraph`: the simple graph formed by the union of edge sets of a
  triangle family, with `card_inter_le_one_and_two_le_card_sdiff` and `eq_of_shared_edges`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.15493`):
* Section 1 (`main.tex:69-71`): `IsRainbowSet`, `triangleEdgeSet`, `HasRainbowTriangle`,
  `HasMultisetRainbowTriangle`.
* Section 2 proof preliminaries (`main.tex:112-115`): `unionGraph`,
  `card_inter_le_one_and_two_le_card_sdiff`, `eq_of_shared_edges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_15493

open Finset

/-! ### Rainbow sets and triangles -/

/-- A subset `R` of `⋃ i, F i` is *rainbow* with respect to an indexed family `F : ι → Set α` if
there exists an injection `σ : R → ι` such that `e ∈ F (σ e)` for every `e ∈ R`. -/
def IsRainbowSet {α ι : Type*} (F : ι → Set α) (R : Set α) : Prop :=
  ∃ σ : R → ι, Function.Injective σ ∧ ∀ e : R, e.1 ∈ F (σ e)

theorem isRainbowSet_def {α ι : Type*} (F : ι → Set α) (R : Set α) :
    IsRainbowSet F R = ∃ σ : R → ι, Function.Injective σ ∧ ∀ e : R, e.1 ∈ F (σ e) := by
  unfold IsRainbowSet; rfl

@[simp]
theorem isRainbowSet_iff {α ι : Type*} (F : ι → Set α) (R : Set α) :
    IsRainbowSet F R ↔ ∃ σ : R → ι, Function.Injective σ ∧ ∀ e : R, e.1 ∈ F (σ e) := Iff.rfl

/-- Any rainbow set with respect to `F` is contained in the union `⋃ i, F i`. -/
theorem IsRainbowSet.subset_iUnion {α ι : Type*} {F : ι → Set α} {R : Set α}
    (hR : IsRainbowSet F R) : R ⊆ ⋃ i, F i := by
  obtain ⟨σ, _, hσ⟩ := hR
  intro x hx
  exact Set.mem_iUnion.mpr ⟨σ ⟨x, hx⟩, hσ ⟨x, hx⟩⟩

/-- The set of edges (unordered non-diagonal pairs in `Sym2 V`) contained in a vertex subset
`t : Finset V`. When `#t = 3`, this is the 3-edge set of the triangle `t`. -/
def triangleEdgeSet {V : Type*} (t : Finset V) : Set (Sym2 V) :=
  {e : Sym2 V | ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t}

theorem triangleEdgeSet_def {V : Type*} (t : Finset V) :
    triangleEdgeSet t = {e : Sym2 V | ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t} := by
  unfold triangleEdgeSet; rfl

@[simp]
theorem mem_triangleEdgeSet_iff {V : Type*} {t : Finset V} {e : Sym2 V} :
    e ∈ triangleEdgeSet t ↔ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ t := Iff.rfl

theorem mk_mem_triangleEdgeSet_iff {V : Type*} {t : Finset V} {u v : V} :
    s(u, v) ∈ triangleEdgeSet t ↔ u ≠ v ∧ u ∈ t ∧ v ∈ t := by
  simp only [mem_triangleEdgeSet_iff, Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp,
    forall_eq]

/-- A `Finset (Finset V)` is a family of triangles on `V` if every member has cardinality `3`. -/
def IsTriangleFamily {V : Type*} (𝒯 : Finset (Finset V)) : Prop :=
  ∀ t ∈ 𝒯, t.card = 3

theorem isTriangleFamily_def {V : Type*} (𝒯 : Finset (Finset V)) :
    IsTriangleFamily 𝒯 = ∀ t ∈ 𝒯, t.card = 3 := by
  unfold IsTriangleFamily; rfl

@[simp]
theorem isTriangleFamily_iff {V : Type*} (𝒯 : Finset (Finset V)) :
    IsTriangleFamily 𝒯 ↔ ∀ t ∈ 𝒯, t.card = 3 := Iff.rfl

/-- A set `𝒯` of triangles on `V` has a *rainbow triangle* if there exist three distinct vertices
`a, b, c : V` and three distinct triangles `t₁, t₂, t₃ ∈ 𝒯` covering `{a, b}`, `{a, c}`, and
`{b, c}` respectively. -/
def HasRainbowTriangle {V : Type*} (𝒯 : Finset (Finset V)) : Prop :=
  ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ t₁ ∈ 𝒯, ∃ t₂ ∈ 𝒯, ∃ t₃ ∈ 𝒯,
      t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
      a ∈ t₁ ∧ b ∈ t₁ ∧ a ∈ t₂ ∧ c ∈ t₂ ∧ b ∈ t₃ ∧ c ∈ t₃

theorem hasRainbowTriangle_def {V : Type*} (𝒯 : Finset (Finset V)) :
    HasRainbowTriangle 𝒯 =
      (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∃ t₁ ∈ 𝒯, ∃ t₂ ∈ 𝒯, ∃ t₃ ∈ 𝒯,
          t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
          a ∈ t₁ ∧ b ∈ t₁ ∧ a ∈ t₂ ∧ c ∈ t₂ ∧ b ∈ t₃ ∧ c ∈ t₃) := by
  unfold HasRainbowTriangle; rfl

private lemma sym2_ne_of_distinct {V : Type*} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    s(a, b) ≠ s(a, c) ∧ s(a, b) ≠ s(b, c) ∧ s(a, c) ≠ s(b, c) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [Sym2.eq_iff] at h
  · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hbc h2
    · exact hac h1
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab h1
    · exact hbc h2.symm

/-- Equivalence between `HasRainbowTriangle 𝒯` and the existence of a triangle edge set that is
rainbow with respect to `{t ↦ triangleEdgeSet t | t ∈ 𝒯}`. -/
theorem hasRainbowTriangle_iff_isRainbowSet {V : Type*} (𝒯 : Finset (Finset V)) :
    HasRainbowTriangle 𝒯 ↔
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        IsRainbowSet (fun t : {t : Finset V // t ∈ 𝒯} ↦ triangleEdgeSet t.1)
          ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by
  classical
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23,
      ha1, hb1, ha2, hc2, hb3, hc3⟩
    refine ⟨a, b, c, hab, hac, hbc, ?_⟩
    let R : Set (Sym2 V) := {s(a, b), s(a, c), s(b, c)}
    let σ : R → {t : Finset V // t ∈ 𝒯} := fun e ↦
      if e.1 = s(a, b) then ⟨t₁, ht₁⟩
      else if e.1 = s(a, c) then ⟨t₂, ht₂⟩
      else ⟨t₃, ht₃⟩
    obtain ⟨hne_ab_ac, hne_ab_bc, hne_ac_bc⟩ := sym2_ne_of_distinct hab hac hbc
    refine ⟨σ, ?_, ?_⟩
    · intro ⟨e, he⟩ ⟨f, hf⟩ hσ
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
      · rfl
      · exfalso
        have h : t₁ = t₂ := by simpa [σ, hne_ab_ac.symm] using congrArg Subtype.val hσ
        exact h12 h
      · exfalso
        have h : t₁ = t₃ := by
          simpa [σ, hne_ab_bc.symm, hne_ac_bc.symm] using congrArg Subtype.val hσ
        exact h13 h
      · exfalso
        have h : t₂ = t₁ := by simpa [σ, hne_ab_ac.symm] using congrArg Subtype.val hσ
        exact h12 h.symm
      · rfl
      · exfalso
        have h : t₂ = t₃ := by
          simpa [σ, hne_ab_ac.symm, hne_ab_bc.symm, hne_ac_bc.symm] using
            congrArg Subtype.val hσ
        exact h23 h
      · exfalso
        have h : t₃ = t₁ := by
          simpa [σ, hne_ab_bc.symm, hne_ac_bc.symm] using congrArg Subtype.val hσ
        exact h13 h.symm
      · exfalso
        have h : t₃ = t₂ := by
          simpa [σ, hne_ab_ac.symm, hne_ab_bc.symm, hne_ac_bc.symm] using
            congrArg Subtype.val hσ
        exact h23 h.symm
      · rfl
    · intro ⟨e, he⟩
      rcases he with rfl | rfl | rfl
      · simpa [σ] using ⟨hab, ha1, hb1⟩
      · simpa [σ, hne_ab_ac.symm] using ⟨hac, ha2, hc2⟩
      · simpa [σ, hne_ab_bc.symm, hne_ac_bc.symm] using ⟨hbc, hb3, hc3⟩
  · rintro ⟨a, b, c, hab, hac, hbc, σ, hσinj, hσmem⟩
    have h1 : s(a, b) ∈ ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by simp
    have h2 : s(a, c) ∈ ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by simp
    have h3 : s(b, c) ∈ ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by simp
    obtain ⟨hne_ab_ac, hne_ab_bc, hne_ac_bc⟩ := sym2_ne_of_distinct hab hac hbc
    let e₁ : {t : Finset V // t ∈ 𝒯} := σ ⟨s(a, b), h1⟩
    let e₂ : {t : Finset V // t ∈ 𝒯} := σ ⟨s(a, c), h2⟩
    let e₃ : {t : Finset V // t ∈ 𝒯} := σ ⟨s(b, c), h3⟩
    have hm₁ := mk_mem_triangleEdgeSet_iff.mp (hσmem ⟨s(a, b), h1⟩)
    have hm₂ := mk_mem_triangleEdgeSet_iff.mp (hσmem ⟨s(a, c), h2⟩)
    have hm₃ := mk_mem_triangleEdgeSet_iff.mp (hσmem ⟨s(b, c), h3⟩)
    refine ⟨a, b, c, hab, hac, hbc, e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2, ?_, ?_, ?_,
      hm₁.2.1, hm₁.2.2, hm₂.2.1, hm₂.2.2, hm₃.2.1, hm₃.2.2⟩
    · intro heq
      have hsub : (⟨s(a, b), h1⟩ : ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V))) =
          ⟨s(a, c), h2⟩ := hσinj (Subtype.ext heq)
      exact hne_ab_ac (congrArg Subtype.val hsub)
    · intro heq
      have hsub : (⟨s(a, b), h1⟩ : ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V))) =
          ⟨s(b, c), h3⟩ := hσinj (Subtype.ext heq)
      exact hne_ab_bc (congrArg Subtype.val hsub)
    · intro heq
      have hsub : (⟨s(a, c), h2⟩ : ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V))) =
          ⟨s(b, c), h3⟩ := hσinj (Subtype.ext heq)
      exact hne_ac_bc (congrArg Subtype.val hsub)

/-- A family `𝒯` of distinct triangles is *rainbow-triangle-free* if it contains no rainbow
triangle. -/
def IsRainbowTriangleFree {V : Type*} (𝒯 : Finset (Finset V)) : Prop :=
  ¬ HasRainbowTriangle 𝒯

theorem isRainbowTriangleFree_def {V : Type*} (𝒯 : Finset (Finset V)) :
    IsRainbowTriangleFree 𝒯 = ¬ HasRainbowTriangle 𝒯 := by
  unfold IsRainbowTriangleFree; rfl

@[simp]
theorem isRainbowTriangleFree_iff {V : Type*} (𝒯 : Finset (Finset V)) :
    IsRainbowTriangleFree 𝒯 ↔ ¬ HasRainbowTriangle 𝒯 := Iff.rfl

/-- A `Multiset (Finset V)` is a family of (not necessarily distinct) triangles on `V` if every
member has cardinality `3`. -/
def IsTriangleMultiset {V : Type*} (𝒯 : Multiset (Finset V)) : Prop :=
  ∀ t ∈ 𝒯, t.card = 3

theorem isTriangleMultiset_def {V : Type*} (𝒯 : Multiset (Finset V)) :
    IsTriangleMultiset 𝒯 = ∀ t ∈ 𝒯, t.card = 3 := by
  unfold IsTriangleMultiset; rfl

@[simp]
theorem isTriangleMultiset_iff {V : Type*} (𝒯 : Multiset (Finset V)) :
    IsTriangleMultiset 𝒯 ↔ ∀ t ∈ 𝒯, t.card = 3 := Iff.rfl

/-- A multiset `𝒯` of triangles on `V` has a *rainbow triangle* if there exist three distinct
vertices `a, b, c : V` and a 3-element sub-multiset `{t₁, t₂, t₃} ≤ 𝒯` such that `{a, b} ⊆ t₁`,
`{a, c} ⊆ t₂`, and `{b, c} ⊆ t₃`. Repeated copies of the same triangle act as distinct colors. -/
def HasMultisetRainbowTriangle {V : Type*} (𝒯 : Multiset (Finset V)) : Prop :=
  ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ t₁ t₂ t₃ : Finset V, ({t₁, t₂, t₃} : Multiset (Finset V)) ≤ 𝒯 ∧
      a ∈ t₁ ∧ b ∈ t₁ ∧ a ∈ t₂ ∧ c ∈ t₂ ∧ b ∈ t₃ ∧ c ∈ t₃

theorem hasMultisetRainbowTriangle_def {V : Type*} (𝒯 : Multiset (Finset V)) :
    HasMultisetRainbowTriangle 𝒯 =
      (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∃ t₁ t₂ t₃ : Finset V, ({t₁, t₂, t₃} : Multiset (Finset V)) ≤ 𝒯 ∧
          a ∈ t₁ ∧ b ∈ t₁ ∧ a ∈ t₂ ∧ c ∈ t₂ ∧ b ∈ t₃ ∧ c ∈ t₃) := by
  unfold HasMultisetRainbowTriangle; rfl

/-- Every finite multiset `𝒯` arises as `Finset.univ.val.map F` for an indexed family
`F : Fin 𝒯.card → Finset V`. -/
theorem exists_fin_card_map_eq {V : Type*} (𝒯 : Multiset (Finset V)) :
    ∃ F : Fin 𝒯.card → Finset V, Finset.univ.val.map F = 𝒯 := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep 𝒯
  have h𝒯 : 𝒯 = Multiset.ofList l := hl.symm
  subst h𝒯
  have hlen : l.length = (Multiset.ofList l).card := (Multiset.coe_card l).symm
  refine ⟨fun i ↦ l[i.1]'(by omega), ?_⟩
  have hfin : (Finset.univ : Finset (Fin (Multiset.ofList l).card)).val.map
      (fun i : Fin (Multiset.ofList l).card ↦ l[i.1]'(by omega)) =
      Multiset.ofList ((List.finRange (Multiset.ofList l).card).map
        (fun i : Fin (Multiset.ofList l).card ↦ l[i.1]'(by omega))) := rfl
  rw [hfin]
  have hlist : (List.finRange (Multiset.ofList l).card).map
      (fun i : Fin (Multiset.ofList l).card ↦ l[i.1]'(by omega)) = l := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_map, List.length_finRange, hlen]
    · intro i hi1 hi2
      simp
  exact congrArg Multiset.ofList hlist

/-- Equivalence between `HasMultisetRainbowTriangle` on an indexed multiset `Finset.univ.val.map F`
and having a rainbow triangle with respect to `i ↦ triangleEdgeSet (F i)`. -/
theorem hasMultisetRainbowTriangle_iff_isRainbowSet {V ι : Type*} [Fintype ι]
    (F : ι → Finset V) :
    HasMultisetRainbowTriangle (Finset.univ.val.map F) ↔
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        IsRainbowSet (fun i : ι ↦ triangleEdgeSet (F i))
          ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by
  classical
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, t₁, t₂, t₃, hle, ha1, hb1, ha2, hc2, hb3, hc3⟩
    refine ⟨a, b, c, hab, hac, hbc, ?_⟩
    have hmem₁ : t₁ ∈ Finset.univ.val.map F :=
      Multiset.mem_of_le hle (by simp [Multiset.insert_eq_cons])
    rcases Multiset.mem_map.mp hmem₁ with ⟨i₁, _, hi₁⟩
    have hsplit₁ : Finset.univ.val = i₁ ::ₘ (Finset.univ.erase i₁).val :=
      (Multiset.cons_erase (Finset.mem_univ i₁)).symm
    have hle₁ : ({t₂, t₃} : Multiset (Finset V)) ≤ (Finset.univ.erase i₁).val.map F := by
      have h1 : t₁ ::ₘ ({t₂, t₃} : Multiset (Finset V)) ≤
          t₁ ::ₘ (Finset.univ.erase i₁).val.map F := by
        calc t₁ ::ₘ ({t₂, t₃} : Multiset (Finset V))
            = ({t₁, t₂, t₃} : Multiset (Finset V)) := rfl
          _ ≤ Finset.univ.val.map F := hle
          _ = (i₁ ::ₘ (Finset.univ.erase i₁).val).map F := by rw [hsplit₁]
          _ = t₁ ::ₘ (Finset.univ.erase i₁).val.map F := by rw [Multiset.map_cons, hi₁]
      exact (Multiset.cons_le_cons_iff t₁).mp h1
    have hmem₂ : t₂ ∈ (Finset.univ.erase i₁).val.map F :=
      Multiset.mem_of_le hle₁ (by simp [Multiset.insert_eq_cons])
    rcases Multiset.mem_map.mp hmem₂ with ⟨i₂, hi₂_mem, hi₂⟩
    have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_mem).1.symm
    have hsplit₂ : (Finset.univ.erase i₁).val =
        i₂ ::ₘ ((Finset.univ.erase i₁).erase i₂).val :=
      (Multiset.cons_erase hi₂_mem).symm
    have hle₂ : ({t₃} : Multiset (Finset V)) ≤
        ((Finset.univ.erase i₁).erase i₂).val.map F := by
      have h2 : t₂ ::ₘ ({t₃} : Multiset (Finset V)) ≤
          t₂ ::ₘ ((Finset.univ.erase i₁).erase i₂).val.map F := by
        calc t₂ ::ₘ ({t₃} : Multiset (Finset V))
            = ({t₂, t₃} : Multiset (Finset V)) := rfl
          _ ≤ (Finset.univ.erase i₁).val.map F := hle₁
          _ = (i₂ ::ₘ ((Finset.univ.erase i₁).erase i₂).val).map F := by rw [hsplit₂]
          _ = t₂ ::ₘ ((Finset.univ.erase i₁).erase i₂).val.map F := by
            rw [Multiset.map_cons, hi₂]
      exact (Multiset.cons_le_cons_iff t₂).mp h2
    have hmem₃ : t₃ ∈ ((Finset.univ.erase i₁).erase i₂).val.map F :=
      Multiset.mem_of_le hle₂ (by simp)
    rcases Multiset.mem_map.mp hmem₃ with ⟨i₃, hi₃_mem, hi₃⟩
    have h23 : i₂ ≠ i₃ := (Finset.mem_erase.mp hi₃_mem).1.symm
    have h13 : i₁ ≠ i₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃_mem).2).1.symm
    let R : Set (Sym2 V) := {s(a, b), s(a, c), s(b, c)}
    let σ : R → ι := fun e ↦
      if e.1 = s(a, b) then i₁ else if e.1 = s(a, c) then i₂ else i₃
    obtain ⟨hne_ab_ac, hne_ab_bc, hne_ac_bc⟩ := sym2_ne_of_distinct hab hac hbc
    refine ⟨σ, ?_, ?_⟩
    · intro ⟨e, he⟩ ⟨f, hf⟩ hσ
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
      · rfl
      · exfalso; simp only [σ, ↓reduceIte, hne_ab_ac.symm] at hσ; exact h12 hσ
      · exfalso
        simp only [σ, ↓reduceIte, hne_ab_bc.symm, hne_ac_bc.symm] at hσ; exact h13 hσ
      · exfalso; simp only [σ, ↓reduceIte, hne_ab_ac.symm] at hσ; exact h12 hσ.symm
      · rfl
      · exfalso
        simp only [σ, ↓reduceIte, hne_ab_ac.symm, hne_ab_bc.symm, hne_ac_bc.symm] at hσ
        exact h23 hσ
      · exfalso
        simp only [σ, ↓reduceIte, hne_ab_bc.symm, hne_ac_bc.symm] at hσ
        exact h13 hσ.symm
      · exfalso
        simp only [σ, ↓reduceIte, hne_ab_ac.symm, hne_ab_bc.symm, hne_ac_bc.symm] at hσ
        exact h23 hσ.symm
      · rfl
    · intro ⟨e, he⟩
      rcases he with rfl | rfl | rfl
      · simpa [σ, hi₁] using ⟨hab, ha1, hb1⟩
      · simpa [σ, hne_ab_ac.symm, hi₂] using ⟨hac, ha2, hc2⟩
      · simpa [σ, hne_ab_bc.symm, hne_ac_bc.symm, hi₃] using ⟨hbc, hb3, hc3⟩
  · rintro ⟨a, b, c, hab, hac, hbc, σ, hσinj, hσmem⟩
    have h1 : s(a, b) ∈ ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by simp
    have h2 : s(a, c) ∈ ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by simp
    have h3 : s(b, c) ∈ ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by simp
    obtain ⟨hne_ab_ac, hne_ab_bc, hne_ac_bc⟩ := sym2_ne_of_distinct hab hac hbc
    let i₁ := σ ⟨s(a, b), h1⟩
    let i₂ := σ ⟨s(a, c), h2⟩
    let i₃ := σ ⟨s(b, c), h3⟩
    have hi12 : i₁ ≠ i₂ := fun h ↦ hne_ab_ac (congrArg Subtype.val (hσinj h))
    have hi13 : i₁ ≠ i₃ := fun h ↦ hne_ab_bc (congrArg Subtype.val (hσinj h))
    have hi23 : i₂ ≠ i₃ := fun h ↦ hne_ac_bc (congrArg Subtype.val (hσinj h))
    have hsub : ({i₁, i₂, i₃} : Finset ι).val ≤ (Finset.univ : Finset ι).val :=
      Finset.val_le_iff_val_subset.mpr (by intro x _; exact Finset.mem_univ x)
    have hval_eq : ({i₁, i₂, i₃} : Finset ι).val = ({i₁, i₂, i₃} : Multiset ι) := by
      have hi1_not : i₁ ∉ ({i₂, i₃} : Finset ι) := by simp [hi12, hi13]
      have hi2_not : i₂ ∉ ({i₃} : Finset ι) := by simp [hi23]
      rw [Finset.insert_val_of_notMem hi1_not, Finset.insert_val_of_notMem hi2_not]
      rfl
    have hle : ({F i₁, F i₂, F i₃} : Multiset (Finset V)) ≤ Finset.univ.val.map F := by
      have hmap := Multiset.map_le_map (f := F) (hval_eq ▸ hsub)
      simpa [Multiset.insert_eq_cons] using hmap
    have hm₁ := mk_mem_triangleEdgeSet_iff.mp (hσmem ⟨s(a, b), h1⟩)
    have hm₂ := mk_mem_triangleEdgeSet_iff.mp (hσmem ⟨s(a, c), h2⟩)
    have hm₃ := mk_mem_triangleEdgeSet_iff.mp (hσmem ⟨s(b, c), h3⟩)
    exact ⟨a, b, c, hab, hac, hbc, F i₁, F i₂, F i₃, hle,
      hm₁.2.1, hm₁.2.2, hm₂.2.1, hm₂.2.2, hm₃.2.1, hm₃.2.2⟩

/-- Equivalence between `HasMultisetRainbowTriangle 𝒯` and existence of an indexing
`F : Fin 𝒯.card → Finset V` presenting `𝒯` with a rainbow triangle in `IsRainbowSet`. -/
theorem hasMultisetRainbowTriangle_iff_exists_isRainbowSet {V : Type*}
    (𝒯 : Multiset (Finset V)) :
    HasMultisetRainbowTriangle 𝒯 ↔
      ∃ F : Fin 𝒯.card → Finset V, Finset.univ.val.map F = 𝒯 ∧
        ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          IsRainbowSet (fun i : Fin 𝒯.card ↦ triangleEdgeSet (F i))
            ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := exists_fin_card_map_eq 𝒯
    refine ⟨F, hF, (hasMultisetRainbowTriangle_iff_isRainbowSet F).mp ?_⟩
    simpa [hF] using h
  · rintro ⟨F, hF, h⟩
    rw [← hF]
    exact (hasMultisetRainbowTriangle_iff_isRainbowSet F).mpr h

/-- For a set of distinct triangles `𝒯`, the multiset rainbow-triangle predicate on `𝒯.val` agrees
with `HasRainbowTriangle 𝒯`. -/
@[simp]
theorem hasMultisetRainbowTriangle_val_iff {V : Type*} (𝒯 : Finset (Finset V)) :
    HasMultisetRainbowTriangle 𝒯.val ↔ HasRainbowTriangle 𝒯 := by
  classical
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, t₁, t₂, t₃, hle, ha1, hb1, ha2, hc2, hb3, hc3⟩
    have hmem : ∀ t, t ∈ ({t₁, t₂, t₃} : Multiset (Finset V)) → t ∈ 𝒯 := fun t ht ↦
      Finset.mem_def.mpr (Multiset.mem_of_le hle ht)
    have hnodup : ({t₁, t₂, t₃} : Multiset (Finset V)).Nodup :=
      Multiset.nodup_of_le hle 𝒯.nodup
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, not_or] at hnodup
    exact ⟨a, b, c, hab, hac, hbc,
      t₁, hmem t₁ (by simp), t₂, hmem t₂ (by simp), t₃, hmem t₃ (by simp),
      hnodup.1.1, hnodup.1.2, hnodup.2.1, ha1, hb1, ha2, hc2, hb3, hc3⟩
  · rintro ⟨a, b, c, hab, hac, hbc, t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23,
      ha1, hb1, ha2, hc2, hb3, hc3⟩
    have hsub : ({t₁, t₂, t₃} : Finset (Finset V)).val ≤ 𝒯.val := by
      refine (Multiset.le_iff_subset ({t₁, t₂, t₃} : Finset (Finset V)).nodup).mpr ?_
      intro t ht
      simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> assumption
    have hval_eq :
        ({t₁, t₂, t₃} : Finset (Finset V)).val = ({t₁, t₂, t₃} : Multiset (Finset V)) := by
      have h1_not : t₁ ∉ ({t₂, t₃} : Finset (Finset V)) := by simp [h12, h13]
      have h2_not : t₂ ∉ ({t₃} : Finset (Finset V)) := by simp [h23]
      rw [Finset.insert_val_of_notMem h1_not, Finset.insert_val_of_notMem h2_not]
      rfl
    exact ⟨a, b, c, hab, hac, hbc, t₁, t₂, t₃, hval_eq ▸ hsub,
      ha1, hb1, ha2, hc2, hb3, hc3⟩

/-- A multiset `𝒯` of triangles is *rainbow-triangle-free* if it contains no rainbow triangle. -/
def IsMultisetRainbowTriangleFree {V : Type*} (𝒯 : Multiset (Finset V)) : Prop :=
  ¬ HasMultisetRainbowTriangle 𝒯

theorem isMultisetRainbowTriangleFree_def {V : Type*} (𝒯 : Multiset (Finset V)) :
    IsMultisetRainbowTriangleFree 𝒯 = ¬ HasMultisetRainbowTriangle 𝒯 := by
  unfold IsMultisetRainbowTriangleFree; rfl

@[simp]
theorem isMultisetRainbowTriangleFree_iff {V : Type*} (𝒯 : Multiset (Finset V)) :
    IsMultisetRainbowTriangleFree 𝒯 ↔ ¬ HasMultisetRainbowTriangle 𝒯 := Iff.rfl

theorem isMultisetRainbowTriangleFree_val_iff {V : Type*} (𝒯 : Finset (Finset V)) :
    IsMultisetRainbowTriangleFree 𝒯.val ↔ IsRainbowTriangleFree 𝒯 := by
  simp [IsMultisetRainbowTriangleFree, IsRainbowTriangleFree]

/-! ### Union graph and basic structural lemmas -/

/-- The simple graph on `V` whose edge set is the union of the edge sets of all triangles in
`𝒯 : Finset (Finset V)`. -/
def unionGraph {V : Type*} (𝒯 : Finset (Finset V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ t ∈ 𝒯, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨t, ht, hu, hv⟩ := h.2; ⟨t, ht, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem unionGraph_adj {V : Type*} (𝒯 : Finset (Finset V)) {u v : V} :
    (unionGraph 𝒯).Adj u v ↔ u ≠ v ∧ ∃ t ∈ 𝒯, u ∈ t ∧ v ∈ t := Iff.rfl

/-- Each triangle `t ∈ 𝒯` forms a 3-clique in `unionGraph 𝒯`. -/
theorem unionGraph_isNClique_of_mem {V : Type*} {𝒯 : Finset (Finset V)} (h𝒯 : IsTriangleFamily 𝒯)
    {t : Finset V} (ht : t ∈ 𝒯) : (unionGraph 𝒯).IsNClique 3 t := by
  refine ⟨fun u hu v hv huv ↦ ?_, h𝒯 t ht⟩
  exact ⟨huv, t, ht, hu, hv⟩

/-- If `A : Finset V` is independent in `unionGraph 𝒯` and `t ∈ 𝒯` has cardinality `3`, then
`#(t ∩ A) ≤ 1` and `2 ≤ #(t \ A)`. -/
theorem card_inter_le_one_and_two_le_card_sdiff {V : Type*} [DecidableEq V]
    {𝒯 : Finset (Finset V)} {A : Finset V} (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    {t : Finset V} (ht : t ∈ 𝒯) (ht_card : t.card = 3) :
    (t ∩ A).card ≤ 1 ∧ 2 ≤ (t \ A).card := by
  have hle : (t ∩ A).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    rw [Finset.mem_inter] at hu hv
    by_contra huv
    exact hA hu.2 hv.2 huv ⟨huv, t, ht, hu.1, hv.1⟩
  have hpart := Finset.card_sdiff_add_card_inter t A
  omega

/-- If `𝒯` is a rainbow-triangle-free family of triangles, then every triangle `t ∈ 𝒯` shares at
most one edge with other triangles in `𝒯`. -/
theorem eq_of_shared_edges {V : Type*} {𝒯 : Finset (Finset V)} (h𝒯 : IsTriangleFamily 𝒯)
    (hfree : IsRainbowTriangleFree 𝒯) {t t₁ t₂ : Finset V} (ht : t ∈ 𝒯) (ht₁ : t₁ ∈ 𝒯)
    (ht₂ : t₂ ∈ 𝒯) (hnt₁ : t₁ ≠ t) (hnt₂ : t₂ ≠ t) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ triangleEdgeSet t) (he₂ : e₂ ∈ triangleEdgeSet t)
    (he₁' : e₁ ∈ triangleEdgeSet t₁) (he₂' : e₂ ∈ triangleEdgeSet t₂) : e₁ = e₂ := by
  classical
  by_contra hne
  induction e₁ using Sym2.ind with | _ x₁ y₁ =>
  induction e₂ using Sym2.ind with | _ x₂ y₂ =>
  rw [mk_mem_triangleEdgeSet_iff] at he₁ he₂ he₁' he₂'
  rcases he₁ with ⟨hxy₁, hx₁t, hy₁t⟩
  rcases he₂ with ⟨hxy₂, hx₂t, hy₂t⟩
  have hsub₁ : ({x₁, y₁} : Finset V) ⊆ t :=
    Finset.insert_subset hx₁t (Finset.singleton_subset_iff.mpr hy₁t)
  have hsub₂ : ({x₂, y₂} : Finset V) ⊆ t :=
    Finset.insert_subset hx₂t (Finset.singleton_subset_iff.mpr hy₂t)
  have hcard₁ : ({x₁, y₁} : Finset V).card = 2 := Finset.card_pair hxy₁
  have hcard₂ : ({x₂, y₂} : Finset V).card = 2 := Finset.card_pair hxy₂
  have hinter : ({x₁, y₁} ∩ {x₂, y₂} : Finset V).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hunion : ({x₁, y₁} ∪ {x₂, y₂} : Finset V).card = 4 := by
      have := Finset.card_union_add_card_inter ({x₁, y₁} : Finset V) {x₂, y₂}
      rw [hempty, Finset.card_empty, hcard₁, hcard₂] at this
      omega
    have hle := Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
    rw [hunion, h𝒯 t ht] at hle
    omega
  obtain ⟨b, hb⟩ := hinter
  rw [Finset.mem_inter] at hb
  let a : V := if b = x₁ then y₁ else x₁
  let c : V := if b = x₂ then y₂ else x₂
  have hab : a ≠ b := by
    dsimp only [a]
    by_cases h : b = x₁
    · simp [h, hxy₁.symm]
    · simp [h, Ne.symm h]
  have hbc : b ≠ c := by
    dsimp only [c]
    by_cases h : b = x₂
    · simp [h, hxy₂]
    · simp [h]
  have ha₁ : a ∈ t₁ ∧ b ∈ t₁ := by
    rcases Finset.mem_insert.mp hb.1 with hbx | hby
    · simp [a, hbx, he₁'.2.1, he₁'.2.2]
    · have hby' : b = y₁ := Finset.mem_singleton.mp hby
      subst hby'
      simp [a, hxy₁.symm, he₁'.2.1, he₁'.2.2]
  have hc₂ : b ∈ t₂ ∧ c ∈ t₂ := by
    rcases Finset.mem_insert.mp hb.2 with hbx | hby
    · simp [c, hbx, he₂'.2.1, he₂'.2.2]
    · have hby' : b = y₂ := Finset.mem_singleton.mp hby
      subst hby'
      simp [c, hxy₂.symm, he₂'.2.1, he₂'.2.2]
  have hat : a ∈ t := by
    dsimp only [a]; split_ifs <;> assumption
  have hbt : b ∈ t := hsub₁ hb.1
  have hct : c ∈ t := by
    dsimp only [c]; split_ifs <;> assumption
  have he₁_eq : s(x₁, y₁) = s(a, b) := by
    dsimp only [a]
    rcases Finset.mem_insert.mp hb.1 with rfl | hby
    · simp [Sym2.eq_swap]
    · have hby' : b = y₁ := Finset.mem_singleton.mp hby
      subst hby'
      simp [hxy₁.symm]
  have he₂_eq : s(x₂, y₂) = s(b, c) := by
    dsimp only [c]
    rcases Finset.mem_insert.mp hb.2 with rfl | hby
    · simp
    · have hby' : b = y₂ := Finset.mem_singleton.mp hby
      subst hby'
      simp [hxy₂.symm, Sym2.eq_swap]
  have hac : a ≠ c := by
    intro hac_eq
    apply hne
    rw [he₁_eq, he₂_eq, hac_eq, Sym2.eq_swap]
  have h12 : t₁ ≠ t₂ := by
    rintro rfl
    have hsub : ({a, b, c} : Finset V) ⊆ t₁ :=
      Finset.insert_subset ha₁.1
        (Finset.insert_subset ha₁.2 (Finset.singleton_subset_iff.mpr hc₂.2))
    have hcard3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    have ht_sub : ({a, b, c} : Finset V) = t := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hat
          (Finset.insert_subset hbt (Finset.singleton_subset_iff.mpr hct))
      · rw [hcard3, h𝒯 t ht]
    have ht₁_eq : ({a, b, c} : Finset V) = t₁ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, h𝒯 t₁ ht₁])
    exact hnt₁ (ht₁_eq.symm.trans ht_sub)
  exact hfree ⟨a, b, c, hab, hac, hbc, t₁, ht₁, t, ht, t₂, ht₂,
    hnt₁, h12, hnt₂.symm, ha₁.1, ha₁.2, hat, hct, hc₂.1, hc₂.2⟩

/-! ### Negative benchmark examples -/

/-- Three distinct triangles on `Fin 4` form a triangle family with a rainbow triangle on
`{1, 2, 3}`, showing `¬ IsRainbowTriangleFree` and that `8 * |𝒯| ≤ n^2` fails without
rainbow-freeness (`8 * 3 > 4^2`). -/
theorem not_isRainbowTriangleFree_fin4_example :
    let 𝒯 : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
    IsTriangleFamily 𝒯 ∧ HasRainbowTriangle 𝒯 ∧ ¬ IsRainbowTriangleFree 𝒯 := by
  dsimp only
  let 𝒯 : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  have h𝒯 : IsTriangleFamily 𝒯 := by rw [isTriangleFamily_iff]; decide
  have hrt : HasRainbowTriangle 𝒯 := by
    rw [hasRainbowTriangle_def]
    refine ⟨1, 2, 3, by decide, by decide, by decide,
      {0, 1, 2}, by decide, {0, 1, 3}, by decide, {0, 2, 3}, by decide,
      by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  exact ⟨h𝒯, hrt, fun h ↦ (isRainbowTriangleFree_iff 𝒯).mp h hrt⟩

/-- Repeating a single triangle three times produces a multiset rainbow triangle, showing
`¬ IsMultisetRainbowTriangleFree`. -/
theorem not_isMultisetRainbowTriangleFree_replicate_three :
    let 𝒯 : Multiset (Finset (Fin 3)) := Multiset.replicate 3 {0, 1, 2}
    IsTriangleMultiset 𝒯 ∧ HasMultisetRainbowTriangle 𝒯 ∧ ¬ IsMultisetRainbowTriangleFree 𝒯 := by
  dsimp only
  let t : Finset (Fin 3) := {0, 1, 2}
  let 𝒯 : Multiset (Finset (Fin 3)) := Multiset.replicate 3 t
  have h𝒯 : IsTriangleMultiset 𝒯 := by
    rw [isTriangleMultiset_iff]
    intro s hs
    rw [Multiset.mem_replicate] at hs
    rw [hs.2]
    decide
  have hle : ({t, t, t} : Multiset (Finset (Fin 3))) ≤ 𝒯 := by
    have heq : ({t, t, t} : Multiset (Finset (Fin 3))) = 𝒯 := by
      simp [𝒯, Multiset.replicate_succ, Multiset.insert_eq_cons]
    exact heq.le
  have hrt : HasMultisetRainbowTriangle 𝒯 := by
    rw [hasMultisetRainbowTriangle_def]
    exact ⟨0, 1, 2, by decide, by decide, by decide, t, t, t, hle,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨h𝒯, hrt, fun h ↦ (isMultisetRainbowTriangleFree_iff 𝒯).mp h hrt⟩

end Papers.arxiv_2209_15493
