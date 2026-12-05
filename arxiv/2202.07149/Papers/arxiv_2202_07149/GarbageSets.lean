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

public import Papers.arxiv_2202_07149.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hub Set, Garbage Expansion, and Garbage Sets `R₁`–`R₇`

Defines the high-neighbor partition sets `multiHighNhbd` (`Q`) and `singleHighComplement` (`S`),
good hub sets `IsGoodHubSet` and `hubSet`, the one-step degree-`≤ 8` low-neighbor expansion
`expandGarbage` (`#(expandGarbage G l X) ≤ 17 * #X`), and garbage sets `garbageR1`–`garbageR7`,
`bfR1`–`bfR7`, and `bfR1'`–`bfR7'`.

## Main declarations

- `Papers.arxiv_2202_07149.multiHighNhbd`, `singleHighComplement`, `IsGoodHubSet`, `hubSet`,
  `hubSet_spec`, `exists_pair_eq_hubSet`
- `Papers.arxiv_2202_07149.expandGarbage`, `card_expandGarbage_le`, `garbageR1`, `bfR1`, `bfR1'`,
  `bfR1'_eq_expandGarbage`, `card_bfR1'_le`, `garbageR2`..`garbageR7`, `bfR2`..`bfR7`,
  `bfR2'`..`bfR7'`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 4 (, , lines 351–395,
  443–506, 590–598): `multiHighNhbd`, `singleHighComplement`, `IsGoodHubSet`, `hubSet`,
  `expandGarbage`, `garbageR1`..`garbageR5`, `bfR1`..`bfR5`, `bfR1'`..`bfR5'`, `card_bfR1'_le`.
- Section 5 (lines 661–663, 713–714): `garbageR6`, `garbageR7`, `bfR6`, `bfR6'`, `bfR7`, `bfR7'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Hub Set, Garbage Expansion, and Garbage Sets `R₁`–`R₇` -/

section HubAndGarbageOneToSeven

variable {V : Type*}

/-- The finset `Q ⊆ N(H)` of vertices with at least two neighbors in `highVertices G l`. -/
noncomputable def multiHighNhbd [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  (openNhbd G (highVertices G l)).filter fun v ↦ 2 ≤ #(openNhbd G {v} ∩ highVertices G l)

/-- Definitional unfolding of `multiHighNhbd G l`. -/
lemma multiHighNhbd_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    multiHighNhbd G l =
      (openNhbd G (highVertices G l)).filter fun v ↦ 2 ≤ #(openNhbd G {v} ∩ highVertices G l) := by
  rfl

/-- Membership characterization for `multiHighNhbd G l`. -/
@[simp, grind =] lemma mem_multiHighNhbd_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ multiHighNhbd G l ↔
      v ∈ openNhbd G (highVertices G l) ∧ 2 ≤ #(openNhbd G {v} ∩ highVertices G l) := by
  rw [multiHighNhbd_def, mem_filter]

/-- The finset `S = V \ (Q ∪ H)` of non-high vertices having at most one high neighbor. -/
noncomputable def singleHighComplement [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) : Finset V :=
  univ \ (multiHighNhbd G l ∪ highVertices G l)

/-- Definitional unfolding of `singleHighComplement G l`. -/
lemma singleHighComplement_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    singleHighComplement G l = univ \ (multiHighNhbd G l ∪ highVertices G l) := by rfl

/-- Membership characterization for `singleHighComplement G l`. -/
@[simp, grind =] lemma mem_singleHighComplement_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ singleHighComplement G l ↔
      v ∉ highVertices G l ∧ #(openNhbd G {v} ∩ highVertices G l) ≤ 1 := by
  rw [singleHighComplement_def, mem_sdiff, mem_union, mem_multiHighNhbd_iff]
  simp only [mem_univ, true_and, not_or]
  constructor
  · rintro ⟨hnotQ, hnotH⟩
    refine ⟨hnotH, ?_⟩
    by_contra hgt
    have hge : 2 ≤ #(openNhbd G {v} ∩ highVertices G l) := by omega
    rcases card_pos.mp (by omega : 0 < #(openNhbd G {v} ∩ highVertices G l)) with ⟨h, hh⟩
    rcases mem_inter.mp hh with ⟨hhN, hhH⟩
    rcases mem_openNhbd_singleton_iff.mp hhN with ⟨_, e, he, hhe, hve⟩
    have hvN : v ∈ openNhbd G (highVertices G l) :=
      mem_openNhbd_iff.mpr ⟨hnotH, e, he, hve, h, mem_inter.mpr ⟨hhe, hhH⟩⟩
    exact hnotQ ⟨hvN, hge⟩
  · rintro ⟨hnotH, hle⟩
    exact ⟨fun ⟨_, hge⟩ ↦ by omega, hnotH⟩

/-- A hub set `A ⊆ highVertices G l` of size `1` or `2` covering all but at most `20 * |V| / l`
vertices of `singleHighComplement G l`. -/
def IsGoodHubSet [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (A : Finset V) :
    Prop :=
  A.Nonempty ∧ #A ≤ 2 ∧ A ⊆ highVertices G l ∧
    (#(singleHighComplement G l \ openNhbd G A) : ℝ) ≤ 20 * (Fintype.card V : ℝ) / (l : ℝ)

/-- Definitional unfolding of `IsGoodHubSet G l A`. -/
lemma isGoodHubSet_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (A : Finset V) :
    IsGoodHubSet G l A =
      (A.Nonempty ∧ #A ≤ 2 ∧ A ⊆ highVertices G l ∧
        (#(singleHighComplement G l \ openNhbd G A) : ℝ) ≤
          20 * (Fintype.card V : ℝ) / (l : ℝ)) := by
  rfl

/-- Logical characterization of `IsGoodHubSet G l A`. -/
@[simp, grind =] lemma isGoodHubSet_iff [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    {l : ℕ} {A : Finset V} :
    IsGoodHubSet G l A ↔
      A.Nonempty ∧ #A ≤ 2 ∧ A ⊆ highVertices G l ∧
        (#(singleHighComplement G l \ openNhbd G A) : ℝ) ≤
          20 * (Fintype.card V : ℝ) / (l : ℝ) :=
  Iff.rfl

/-- Canonical choice of a good hub set `{x, y} ⊆ H` (or `∅` when none exists). -/
noncomputable def hubSet [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact if h : ∃ A : Finset V, IsGoodHubSet G l A then Classical.choose h else ∅

/-- Definitional unfolding of `hubSet G l`. -/
lemma hubSet_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    hubSet G l = by
      classical
      exact if h : ∃ A : Finset V, IsGoodHubSet G l A then Classical.choose h else ∅ := by
  rfl

/-- Whenever a good hub set exists, `hubSet G l` satisfies `IsGoodHubSet G l`. -/
theorem hubSet_spec [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (h : ∃ A : Finset V, IsGoodHubSet G l A) : IsGoodHubSet G l (hubSet G l) := by
  classical
  rw [hubSet_def]
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- Any good hub set `hubSet G l` can be written as `{x, y}` with `x, y ∈ highVertices G l`
(possibly `x = y`). -/
theorem exists_pair_eq_hubSet [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (h : IsGoodHubSet G l (hubSet G l)) :
    ∃ x ∈ highVertices G l, ∃ y ∈ highVertices G l, hubSet G l = {x, y} := by
  rcases h with ⟨hne, hle2, hsub, _⟩
  rcases hne with ⟨x, hx⟩
  have hcard : #(hubSet G l) = 1 ∨ #(hubSet G l) = 2 := by
    have hpos : 0 < #(hubSet G l) := card_pos.mpr ⟨x, hx⟩
    omega
  rcases hcard with h1 | h2
  · rcases card_eq_one.mp h1 with ⟨a, ha⟩
    have haA : a ∈ hubSet G l := ha ▸ mem_singleton_self a
    refine ⟨a, hsub haA, a, hsub haA, ?_⟩
    rw [ha]; ext z; simp
  · rcases card_eq_two.mp h2 with ⟨a, b, _, hab⟩
    exact ⟨a, hsub (hab ▸ by simp), b, hsub (hab ▸ by simp), hab⟩

/-- One-step garbage expansion `X ∪ (L ∩ N(L_8 ∩ X))`, adding all low neighbors of degree-`≤ 8`
vertices in `X`. -/
def expandGarbage [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (X : Finset V) :
    Finset V :=
  X ∪ (lowVertices G l ∩ openNhbd G (degAtMost G 8 ∩ X))

/-- Definitional unfolding of `expandGarbage G l X`. -/
lemma expandGarbage_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (X : Finset V) :
    expandGarbage G l X = X ∪ (lowVertices G l ∩ openNhbd G (degAtMost G 8 ∩ X)) := by rfl

/-- Membership characterization for `expandGarbage G l X`. -/
@[simp, grind =] lemma mem_expandGarbage_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {X : Finset V} {u : V} :
    u ∈ expandGarbage G l X ↔
      u ∈ X ∨ (u ∈ lowVertices G l ∧ u ∈ openNhbd G (degAtMost G 8 ∩ X)) := by
  rw [expandGarbage_def, mem_union, mem_inter]

/-- `X ⊆ expandGarbage G l X`. -/
lemma subset_expandGarbage [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (X : Finset V) : X ⊆ expandGarbage G l X := by
  rw [expandGarbage_def]; exact subset_union_left

/-- `expandGarbage G l` is monotone in `X`. -/
lemma expandGarbage_mono [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    {X Y : Finset V} (hXY : X ⊆ Y) : expandGarbage G l X ⊆ expandGarbage G l Y := by
  intro u hu
  rcases mem_expandGarbage_iff.mp hu with huX | ⟨huL, huN⟩
  · exact mem_expandGarbage_iff.mpr (Or.inl (hXY huX))
  · by_cases huY : u ∈ Y
    · exact mem_expandGarbage_iff.mpr (Or.inl huY)
    · refine mem_expandGarbage_iff.mpr (Or.inr ⟨huL, ?_⟩)
      rcases mem_openNhbd_iff.mp huN with ⟨_, e, he, hue, w, hw⟩
      rcases mem_inter.mp hw with ⟨hwe, hw8X⟩
      rcases mem_inter.mp hw8X with ⟨hw8, hwX⟩
      exact mem_openNhbd_iff.mpr ⟨fun hu8Y ↦ huY (mem_inter.mp hu8Y).2, e, he, hue, w,
        mem_inter.mpr ⟨hwe, mem_inter.mpr ⟨hw8, hXY hwX⟩⟩⟩

/-- If `u ∈ L` is adjacent to a vertex `w ∈ L_8 ∩ X`, then `u ∈ expandGarbage G l X`. -/
lemma mem_expandGarbage_of_adj [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {X : Finset V} {u w : V} (huL : u ∈ lowVertices G l) (hw8 : w ∈ degAtMost G 8) (hwX : w ∈ X)
    (hadj : w ∈ openNhbd G {u}) : u ∈ expandGarbage G l X := by
  by_cases huX : u ∈ X
  · exact mem_expandGarbage_iff.mpr (Or.inl huX)
  · rcases mem_openNhbd_singleton_iff.mp hadj with ⟨_, e, he, hwe, hue⟩
    refine mem_expandGarbage_iff.mpr (Or.inr ⟨huL, mem_openNhbd_iff.mpr
      ⟨fun hu8X ↦ huX (mem_inter.mp hu8X).2, e, he, hue, w,
        mem_inter.mpr ⟨hwe, mem_inter.mpr ⟨hw8, hwX⟩⟩⟩⟩)

/-- Garbage expansion multiplies cardinality by at most `17`: `#(expandGarbage G l X) ≤ 17 * #X`. -/
theorem card_expandGarbage_le [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (X : Finset V) : #(expandGarbage G l X) ≤ 17 * #X := by
  rw [expandGarbage_def]
  have h1 : #(lowVertices G l ∩ openNhbd G (degAtMost G 8 ∩ X)) ≤
      #(openNhbd G (degAtMost G 8 ∩ X)) := card_le_card inter_subset_right
  have h2 : #(openNhbd G (degAtMost G 8 ∩ X)) ≤ 16 * #(degAtMost G 8 ∩ X) := by
    calc #(openNhbd G (degAtMost G 8 ∩ X))
        ≤ ∑ v ∈ degAtMost G 8 ∩ X, 2 * G.degree v := card_openNhbd_le G _
      _ ≤ ∑ _v ∈ degAtMost G 8 ∩ X, 16 := sum_le_sum fun v hv ↦ by
          have hv8 : G.degree v ≤ 8 := mem_degAtMost_iff.mp (mem_inter.mp hv).1
          omega
      _ = 16 * #(degAtMost G 8 ∩ X) := by rw [sum_const, smul_eq_mul, mul_comm]
  have h3 : #(degAtMost G 8 ∩ X) ≤ #X := card_le_card inter_subset_right
  have h4 := card_union_le X (lowVertices G l ∩ openNhbd G (degAtMost G 8 ∩ X))
  omega

/-- Garbage set `R₁`: vertices of degree at most `8` in `S \ N(hubSet)`. -/
noncomputable def garbageR1 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  degAtMost G 8 ∩ (singleHighComplement G l \ openNhbd G (hubSet G l))

/-- Definitional unfolding of `garbageR1 G l`. -/
lemma garbageR1_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR1 G l = degAtMost G 8 ∩ (singleHighComplement G l \ openNhbd G (hubSet G l)) := by rfl

/-- Membership characterization for `garbageR1 G l`. -/
@[simp, grind =] lemma mem_garbageR1_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ garbageR1 G l ↔
      G.degree v ≤ 8 ∧ v ∈ singleHighComplement G l ∧ v ∉ openNhbd G (hubSet G l) := by
  rw [garbageR1_def, mem_inter, mem_sdiff, mem_degAtMost_iff]

/-- Cumulative garbage set `𝐑₁ = R₁`. -/
noncomputable def bfR1 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR1 G l

/-- Definitional unfolding of `bfR1 G l`. -/
lemma bfR1_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR1 G l = garbageR1 G l := by rfl

/-- Membership characterization for `bfR1 G l`. -/
@[simp, grind =] lemma mem_bfR1_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR1 G l ↔ v ∈ garbageR1 G l := Iff.rfl

/-- Expanded first garbage set `𝐑₁' = L ∩ N[𝐑₁]`. -/
noncomputable def bfR1' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  lowVertices G l ∩ closedNhbd G (bfR1 G l)

/-- Definitional unfolding of `bfR1' G l`. -/
lemma bfR1'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR1' G l = lowVertices G l ∩ closedNhbd G (bfR1 G l) := by rfl

/-- Membership characterization for `bfR1' G l`. -/
@[simp, grind =] lemma mem_bfR1'_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR1' G l ↔ v ∈ lowVertices G l ∧ v ∈ closedNhbd G (bfR1 G l) := by
  rw [bfR1'_def, mem_inter]

/-- Whenever `9 ≤ l`, `bfR1' G l` coincides with `expandGarbage G l (bfR1 G l)`. -/
theorem bfR1'_eq_expandGarbage [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    {l : ℕ} (hl : 9 ≤ l) : bfR1' G l = expandGarbage G l (bfR1 G l) := by
  have hsub8 : bfR1 G l ⊆ degAtMost G 8 := fun v hv ↦
    mem_degAtMost_iff.mpr (mem_garbageR1_iff.mp hv).1
  have hinter : degAtMost G 8 ∩ bfR1 G l = bfR1 G l := inter_eq_right.mpr hsub8
  have hsubL : bfR1 G l ⊆ lowVertices G l :=
    hsub8.trans (degAtMost_subset_lowVertices G (by omega))
  ext v
  simp only [mem_bfR1'_iff, mem_expandGarbage_iff, hinter, closedNhbd_def, mem_union]
  constructor
  · rintro ⟨hvL, hv1 | hvN⟩
    · exact Or.inl hv1
    · exact Or.inr ⟨hvL, hvN⟩
  · rintro (hv1 | ⟨hvL, hvN⟩)
    · exact ⟨hsubL hv1, Or.inl hv1⟩
    · exact ⟨hvL, Or.inr hvN⟩

/-- Unconditional cardinality bound `#(bfR1' G l) ≤ 17 * #(bfR1 G l)`. -/
theorem card_bfR1'_le [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    #(bfR1' G l) ≤ 17 * #(bfR1 G l) := by
  rw [bfR1'_def]
  calc #(lowVertices G l ∩ closedNhbd G (bfR1 G l))
      ≤ #(closedNhbd G (bfR1 G l)) := card_le_card inter_subset_right
    _ ≤ #(bfR1 G l) + ∑ v ∈ bfR1 G l, 2 * G.degree v := card_closedNhbd_le G _
    _ ≤ #(bfR1 G l) + ∑ _v ∈ bfR1 G l, 16 := Nat.add_le_add_left (sum_le_sum fun v hv ↦ by
        have hv8 : G.degree v ≤ 8 := (mem_garbageR1_iff.mp hv).1; omega) _
    _ = 17 * #(bfR1 G l) := by rw [sum_const, smul_eq_mul]; omega

/-- Garbage set `R₂`: vertices `z ∈ L_8 \ 𝐑₁'` for which there exists `h ∈ M` with `zh` a bad
pair and `N(z) \ {h} ⊆ L`. -/
noncomputable def garbageR2 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (degAtMost G 8 \ bfR1' G l).filter fun z ↦
    ∃ h ∈ nonLowVertices G l, IsBadPair G z h ∧ openNhbd G {z} \ {h} ⊆ lowVertices G l

/-- Definitional unfolding of `garbageR2 G l`. -/
lemma garbageR2_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR2 G l = by
      classical
      exact (degAtMost G 8 \ bfR1' G l).filter fun z ↦
        ∃ h ∈ nonLowVertices G l, IsBadPair G z h ∧ openNhbd G {z} \ {h} ⊆ lowVertices G l := by
  rfl

/-- Membership characterization for `garbageR2 G l`. -/
@[simp, grind =] lemma mem_garbageR2_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {z : V} :
    z ∈ garbageR2 G l ↔
      G.degree z ≤ 8 ∧ z ∉ bfR1' G l ∧
        ∃ h ∈ nonLowVertices G l, IsBadPair G z h ∧ openNhbd G {z} \ {h} ⊆ lowVertices G l := by
  classical rw [garbageR2_def, mem_filter, mem_sdiff, mem_degAtMost_iff, and_assoc]

/-- Cumulative garbage set `𝐑₂ = R₂ ∪ 𝐑₁'`. -/
noncomputable def bfR2 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR2 G l ∪ bfR1' G l

/-- Definitional unfolding of `bfR2 G l`. -/
lemma bfR2_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR2 G l = garbageR2 G l ∪ bfR1' G l := by rfl

/-- Membership characterization for `bfR2 G l`. -/
@[simp, grind =] lemma mem_bfR2_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR2 G l ↔ v ∈ garbageR2 G l ∨ v ∈ bfR1' G l := by
  rw [bfR2_def, mem_union]

/-- Expanded garbage set `𝐑₂' = expandGarbage l 𝐑₂`. -/
noncomputable def bfR2' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR2 G l)

/-- Definitional unfolding of `bfR2' G l`. -/
lemma bfR2'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR2' G l = expandGarbage G l (bfR2 G l) := by rfl

/-- Garbage set `R₃`: `1`-flat vertices `u ∈ L_8 \ 𝐑₂'` lying in an `(M, L, L)` edge `{h, u, v}`
with `h ∈ M` and `G.codegree {h, v} = 1`. -/
noncomputable def garbageR3 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (degAtMost G 8 \ bfR2' G l).filter fun u ↦
    IsKFlat G l 1 u ∧ ∃ h ∈ nonLowVertices G l, ∃ v ∈ lowVertices G l,
      u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.codegree {h, v} = 1

/-- Definitional unfolding of `garbageR3 G l`. -/
lemma garbageR3_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR3 G l = by
      classical
      exact (degAtMost G 8 \ bfR2' G l).filter fun u ↦
        IsKFlat G l 1 u ∧ ∃ h ∈ nonLowVertices G l, ∃ v ∈ lowVertices G l,
          u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.codegree {h, v} = 1 := by
  rfl

/-- Membership characterization for `garbageR3 G l`. -/
@[simp, grind =] lemma mem_garbageR3_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ garbageR3 G l ↔
      G.degree u ≤ 8 ∧ u ∉ bfR2' G l ∧ IsKFlat G l 1 u ∧
        ∃ h ∈ nonLowVertices G l, ∃ v ∈ lowVertices G l,
          u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.codegree {h, v} = 1 := by
  classical rw [garbageR3_def, mem_filter, mem_sdiff, mem_degAtMost_iff, and_assoc]

/-- Cumulative garbage set `𝐑₃ = R₃ ∪ 𝐑₂'`. -/
noncomputable def bfR3 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR3 G l ∪ bfR2' G l

/-- Definitional unfolding of `bfR3 G l`. -/
lemma bfR3_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR3 G l = garbageR3 G l ∪ bfR2' G l := by rfl

/-- Membership characterization for `bfR3 G l`. -/
@[simp, grind =] lemma mem_bfR3_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR3 G l ↔ v ∈ garbageR3 G l ∨ v ∈ bfR2' G l := by
  rw [bfR3_def, mem_union]

/-- Expanded garbage set `𝐑₃' = expandGarbage l 𝐑₃`. -/
noncomputable def bfR3' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR3 G l)

/-- Definitional unfolding of `bfR3' G l`. -/
lemma bfR3'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR3' G l = expandGarbage G l (bfR3 G l) := by rfl

/-- Garbage set `R₄`: vertices `u ∈ L_8 \ 𝐑₃'` having a non-low vertex `h ∈ M` with
`G.codegree {h, u} = G.degree u`. -/
noncomputable def garbageR4 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (degAtMost G 8 \ bfR3' G l).filter fun u ↦
    ∃ h ∈ nonLowVertices G l, G.codegree {h, u} = G.degree u

/-- Definitional unfolding of `garbageR4 G l`. -/
lemma garbageR4_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR4 G l = by
      classical
      exact (degAtMost G 8 \ bfR3' G l).filter fun u ↦
        ∃ h ∈ nonLowVertices G l, G.codegree {h, u} = G.degree u := by
  rfl

/-- Membership characterization for `garbageR4 G l`. -/
@[simp, grind =] lemma mem_garbageR4_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ garbageR4 G l ↔
      G.degree u ≤ 8 ∧ u ∉ bfR3' G l ∧
        ∃ h ∈ nonLowVertices G l, G.codegree {h, u} = G.degree u := by
  classical rw [garbageR4_def, mem_filter, mem_sdiff, mem_degAtMost_iff, and_assoc]

/-- Cumulative garbage set `𝐑₄ = R₄ ∪ 𝐑₃'`. -/
noncomputable def bfR4 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR4 G l ∪ bfR3' G l

/-- Definitional unfolding of `bfR4 G l`. -/
lemma bfR4_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR4 G l = garbageR4 G l ∪ bfR3' G l := by rfl

/-- Membership characterization for `bfR4 G l`. -/
@[simp, grind =] lemma mem_bfR4_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR4 G l ↔ v ∈ garbageR4 G l ∨ v ∈ bfR3' G l := by
  rw [bfR4_def, mem_union]

/-- Expanded garbage set `𝐑₄' = expandGarbage l 𝐑₄`. -/
noncomputable def bfR4' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR4 G l)

/-- Definitional unfolding of `bfR4' G l`. -/
lemma bfR4'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR4' G l = expandGarbage G l (bfR4 G l) := by rfl

/-- Garbage set `R₅`: vertices `u ∈ L_8 \ 𝐑₄'` lying in an edge `{h, u, t}` with `h ∈ M`,
`G.degree t = 2`, `G.codegree {u, t} = 1`, `hu` and `ht` bad pairs, and no `a, b ∉ {h, u, t}` with
`{u, a, b}` and `{t, a, b}` both in `G.edges` (requiring `G.codegree {u, t} = 1` ensures the
second edge on `t` avoids `u`). -/
noncomputable def garbageR5 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (degAtMost G 8 \ bfR4' G l).filter fun u ↦
    ∃ h ∈ nonLowVertices G l, ∃ t : V,
      u ≠ t ∧ ({h, u, t} : Finset V) ∈ G.edges ∧ G.degree t = 2 ∧ G.codegree {u, t} = 1 ∧
        IsBadPair G h u ∧ IsBadPair G h t ∧
        ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
          ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges

/-- Definitional unfolding of `garbageR5 G l`. -/
lemma garbageR5_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR5 G l = by
      classical
      exact (degAtMost G 8 \ bfR4' G l).filter fun u ↦
        ∃ h ∈ nonLowVertices G l, ∃ t : V,
          u ≠ t ∧ ({h, u, t} : Finset V) ∈ G.edges ∧ G.degree t = 2 ∧ G.codegree {u, t} = 1 ∧
            IsBadPair G h u ∧ IsBadPair G h t ∧
            ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
              ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges := by
  rfl

/-- Membership characterization for `garbageR5 G l`. -/
@[simp, grind =] lemma mem_garbageR5_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ garbageR5 G l ↔
      G.degree u ≤ 8 ∧ u ∉ bfR4' G l ∧
        ∃ h ∈ nonLowVertices G l, ∃ t : V,
          u ≠ t ∧ ({h, u, t} : Finset V) ∈ G.edges ∧ G.degree t = 2 ∧ G.codegree {u, t} = 1 ∧
            IsBadPair G h u ∧ IsBadPair G h t ∧
            ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
              ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges := by
  classical rw [garbageR5_def, mem_filter, mem_sdiff, mem_degAtMost_iff, and_assoc]

/-- Cumulative garbage set `𝐑₅ = R₅ ∪ 𝐑₄'`. -/
noncomputable def bfR5 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR5 G l ∪ bfR4' G l

/-- Definitional unfolding of `bfR5 G l`. -/
lemma bfR5_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR5 G l = garbageR5 G l ∪ bfR4' G l := by rfl

/-- Membership characterization for `bfR5 G l`. -/
@[simp, grind =] lemma mem_bfR5_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR5 G l ↔ v ∈ garbageR5 G l ∨ v ∈ bfR4' G l := by
  rw [bfR5_def, mem_union]

/-- Expanded garbage set `𝐑₅' = expandGarbage l 𝐑₅`. -/
noncomputable def bfR5' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR5 G l)

/-- Definitional unfolding of `bfR5' G l`. -/
lemma bfR5'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR5' G l = expandGarbage G l (bfR5 G l) := by rfl

/-- Garbage set `R₆`: `2`-flat `3`-vertices `u ∈ L \ 𝐑₅'` lying in an edge `{h, u, v}` with
`h ∈ M` and `v` a `1`-flat `3`-vertex. -/
noncomputable def garbageR6 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (lowVertices G l \ bfR5' G l).filter fun u ↦
    G.degree u = 3 ∧ IsKFlat G l 2 u ∧
      ∃ h ∈ nonLowVertices G l, ∃ v : V,
        u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.degree v = 3 ∧ IsKFlat G l 1 v

/-- Definitional unfolding of `garbageR6 G l`. -/
lemma garbageR6_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR6 G l = by
      classical
      exact (lowVertices G l \ bfR5' G l).filter fun u ↦
        G.degree u = 3 ∧ IsKFlat G l 2 u ∧
          ∃ h ∈ nonLowVertices G l, ∃ v : V,
            u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.degree v = 3 ∧ IsKFlat G l 1 v := by
  rfl

/-- Membership characterization for `garbageR6 G l`. -/
@[simp, grind =] lemma mem_garbageR6_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ garbageR6 G l ↔
      u ∈ lowVertices G l ∧ u ∉ bfR5' G l ∧ G.degree u = 3 ∧ IsKFlat G l 2 u ∧
        ∃ h ∈ nonLowVertices G l, ∃ v : V,
          u ≠ v ∧ ({h, u, v} : Finset V) ∈ G.edges ∧ G.degree v = 3 ∧ IsKFlat G l 1 v := by
  classical rw [garbageR6_def, mem_filter, mem_sdiff, and_assoc]

/-- Cumulative garbage set `𝐑₆ = R₆ ∪ 𝐑₅'`. -/
noncomputable def bfR6 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR6 G l ∪ bfR5' G l

/-- Definitional unfolding of `bfR6 G l`. -/
lemma bfR6_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR6 G l = garbageR6 G l ∪ bfR5' G l := by rfl

/-- Membership characterization for `bfR6 G l`. -/
@[simp, grind =] lemma mem_bfR6_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR6 G l ↔ v ∈ garbageR6 G l ∨ v ∈ bfR5' G l := by
  rw [bfR6_def, mem_union]

/-- Expanded garbage set `𝐑₆' = expandGarbage l 𝐑₆`. -/
noncomputable def bfR6' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR6 G l)

/-- Definitional unfolding of `bfR6' G l`. -/
lemma bfR6'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR6' G l = expandGarbage G l (bfR6 G l) := by rfl

/-- Garbage set `R₇`: unsupported `3`-flat `3`-vertices `u ∈ L \ 𝐑₆'` adjacent to at least two
distinct `1`-flat `3`-vertices. -/
noncomputable def garbageR7 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V := by
  classical
  exact (lowVertices G l \ bfR6' G l).filter fun u ↦
    G.degree u = 3 ∧ IsKFlat G l 3 u ∧ IsUnsupported G l u ∧
      2 ≤ #((openNhbd G {u}).filter fun v ↦ G.degree v = 3 ∧ IsKFlat G l 1 v)

/-- Definitional unfolding of `garbageR7 G l`. -/
lemma garbageR7_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    garbageR7 G l = by
      classical
      exact (lowVertices G l \ bfR6' G l).filter fun u ↦
        G.degree u = 3 ∧ IsKFlat G l 3 u ∧ IsUnsupported G l u ∧
          2 ≤ #((openNhbd G {u}).filter fun v ↦ G.degree v = 3 ∧ IsKFlat G l 1 v) := by
  rfl

/-- Membership characterization for `garbageR7 G l`. -/
@[simp, grind =] lemma mem_garbageR7_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ garbageR7 G l ↔
      u ∈ lowVertices G l ∧ u ∉ bfR6' G l ∧ G.degree u = 3 ∧ IsKFlat G l 3 u ∧
        IsUnsupported G l u ∧
        ∃ v₁ ∈ openNhbd G {u}, ∃ v₂ ∈ openNhbd G {u}, v₁ ≠ v₂ ∧
          G.degree v₁ = 3 ∧ IsKFlat G l 1 v₁ ∧ G.degree v₂ = 3 ∧ IsKFlat G l 1 v₂ := by
  classical
  rw [garbageR7_def, mem_filter, mem_sdiff]
  simp only [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h2
    rcases one_lt_card.mp (by omega : 1 < #((openNhbd G {u}).filter
        fun v ↦ G.degree v = 3 ∧ IsKFlat G l 1 v)) with ⟨v₁, hv₁, v₂, hv₂, hne⟩
    rcases mem_filter.mp hv₁ with ⟨hv1N, hv1d, hv1f⟩
    rcases mem_filter.mp hv₂ with ⟨hv2N, hv2d, hv2f⟩
    exact ⟨v₁, hv1N, v₂, hv2N, hne, hv1d, hv1f, hv2d, hv2f⟩
  · rintro ⟨v₁, hv1N, v₂, hv2N, hne, hv1d, hv1f, hv2d, hv2f⟩
    have hv1mem : v₁ ∈ (openNhbd G {u}).filter fun v ↦ G.degree v = 3 ∧ IsKFlat G l 1 v :=
      mem_filter.mpr ⟨hv1N, hv1d, hv1f⟩
    have hv2mem : v₂ ∈ (openNhbd G {u}).filter fun v ↦ G.degree v = 3 ∧ IsKFlat G l 1 v :=
      mem_filter.mpr ⟨hv2N, hv2d, hv2f⟩
    have hlt := one_lt_card.mpr ⟨v₁, hv1mem, v₂, hv2mem, hne⟩
    omega

/-- Cumulative garbage set `𝐑₇ = R₇ ∪ 𝐑₆'`. -/
noncomputable def bfR7 [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  garbageR7 G l ∪ bfR6' G l

/-- Definitional unfolding of `bfR7 G l`. -/
lemma bfR7_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR7 G l = garbageR7 G l ∪ bfR6' G l := by rfl

/-- Membership characterization for `bfR7 G l`. -/
@[simp, grind =] lemma mem_bfR7_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} :
    v ∈ bfR7 G l ↔ v ∈ garbageR7 G l ∨ v ∈ bfR6' G l := by
  rw [bfR7_def, mem_union]

/-- Expanded garbage set `𝐑₇' = expandGarbage l 𝐑₇`. -/
noncomputable def bfR7' [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    Finset V :=
  expandGarbage G l (bfR7 G l)

/-- Definitional unfolding of `bfR7' G l`. -/
lemma bfR7'_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) :
    bfR7' G l = expandGarbage G l (bfR7 G l) := by rfl

end HubAndGarbageOneToSeven

end Papers.arxiv_2202_07149
