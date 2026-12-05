module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Donagi, "Valid Widgets Contain Legal
   Subwidgets", arXiv:2208.03866 (v1), https://arxiv.org/abs/2208.03866, DOI:
   https://doi.org/10.1016/j.geomphys.2023.104766. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Widgets, Sections, Legality, Fullness, and Validity

Core definitions and foundational API for Nathan Donagi, *Valid Widgets Contain Legal Subwidgets*
(`arXiv:2208.03866`, Sections 2 and 4).

## Main declarations

* `Papers.arxiv_2208_03866.Widget`: an indexed family `ι → V × V` of pairs of points in a vector
  space `V`.
* `Papers.arxiv_2208_03866.points`, `Papers.arxiv_2208_03866.signPoint`,
  `Papers.arxiv_2208_03866.sectionSet`, `Papers.arxiv_2208_03866.fullSectionSet`,
  `Papers.arxiv_2208_03866.IsSection`: the union of all points in a widget and sections
  containing at most one point from each pair.
* `Papers.arxiv_2208_03866.IsLegal`, `Papers.arxiv_2208_03866.IsFull`,
  `Papers.arxiv_2208_03866.IsValid`, `Papers.arxiv_2208_03866.IsLegal.card_pos`,
  `Papers.arxiv_2208_03866.IsValid.two_le_card`: legality (every section spans dimension at most
  `n - 1`), fullness (all points span dimension at least `n`), validity (`IsLegal ∧ IsFull`), and
  cardinality lower bounds.
* `Papers.arxiv_2208_03866.subwidget`, `Papers.arxiv_2208_03866.subwidgetFin`: restriction of a
  widget to a proper subset of pairs.
* `Papers.arxiv_2208_03866.posSection`, `Papers.arxiv_2208_03866.puncturedPosSection`,
  `Papers.arxiv_2208_03866.puncturedSubwidget`, `Papers.arxiv_2208_03866.replacePos`,
  `Papers.arxiv_2208_03866.deficientPosIndices`, `Papers.arxiv_2208_03866.deficientPosCount`:
  the positive section, punctured positive sections, shear replacement `pᵢ⁺ ↦ pᵢ⁺ + c • pᵢ⁻`, and
  the deficient-section counter used in Section 4.
* `Papers.arxiv_2208_03866.witnessThreeRat`,
  `Papers.arxiv_2208_03866.isValid_witnessThreeRat`,
  `Papers.arxiv_2208_03866.witnessThreeRat_subwidget_legal_not_full`,
  `Papers.arxiv_2208_03866.witnessThreeRat_finrank_and_span_top`,
  `Papers.arxiv_2208_03866.witnessThreeRat_deficientPosCount`: non-degenerate valid widget of
  `3` nonzero pairs in `Fin 3 → ℚ` together with its legal non-full subwidget and joint-hypothesis
  witnesses.

## Source correspondence

* `main.tex`, Section 2 (`\section{Notation}`, lines 22–45):
  widget, section, legal widget, subwidget, full widget, valid widget, and pair labeling.
* `main.tex`, Section 4 (`\section{Proof}`, lines 85–109):
  positive section `g`, punctured sections `g_i`, punctured subwidgets `s_i`, replacement of
  `p_i^+` by `p_i^+ + c * p_i^-`, and count `k` of deficient positive sections.
-/

@[expose] public section

namespace Papers.arxiv_2208_03866

/-- A widget indexed by `ι` in a vector space `V` is a collection of pairs `(pᵢ⁺, pᵢ⁻)` of points
in `V`. -/
abbrev Widget (ι V : Type*) := ι → V × V

section SetDefinitions

variable {ι V : Type*}

/-- The set of all points appearing in any pair of a widget `w`. -/
def points (w : ι → V × V) : Set V :=
  Set.range (fun i ↦ (w i).1) ∪ Set.range (fun i ↦ (w i).2)

lemma points_def (w : ι → V × V) :
    points w = Set.range (fun i ↦ (w i).1) ∪ Set.range (fun i ↦ (w i).2) := rfl

@[simp]
lemma mem_points_iff {w : ι → V × V} {x : V} :
    x ∈ points w ↔ ∃ i, x = (w i).1 ∨ x = (w i).2 := by
  simp only [points, Set.mem_union, Set.mem_range]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

lemma finite_points [Finite ι] (w : ι → V × V) : (points w).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

/-- Selection of the positive (`true`) or negative (`false`) point from a pair `p : V × V`. -/
def signPoint (p : V × V) (b : Bool) : V :=
  if b then p.1 else p.2

lemma signPoint_def (p : V × V) (b : Bool) :
    signPoint p b = if b then p.1 else p.2 := rfl

@[simp]
lemma signPoint_true (p : V × V) : signPoint p true = p.1 := rfl

@[simp]
lemma signPoint_false (p : V × V) : signPoint p false = p.2 := rfl

lemma signPoint_mem_pair (p : V × V) (b : Bool) :
    signPoint p b = p.1 ∨ signPoint p b = p.2 := by
  cases b <;> simp

lemma signPoint_decide_eq_of_mem_pair [DecidableEq V] {p : V × V} {v : V}
    (hv : v = p.1 ∨ v = p.2) :
    signPoint p (decide (v = p.1)) = v := by
  rcases hv with rfl | rfl
  · simp
  · by_cases h1 : p.2 = p.1 <;> simp [h1]

/-- The section of `w` supported on index subset `I : Finset ι` with sign choices `ε : ι → Bool`. -/
def sectionSet (w : ι → V × V) (I : Finset ι) (ε : ι → Bool) : Set V :=
  (I : Set ι).image (fun i ↦ signPoint (w i) (ε i))

lemma sectionSet_def (w : ι → V × V) (I : Finset ι) (ε : ι → Bool) :
    sectionSet w I ε = (I : Set ι).image (fun i ↦ signPoint (w i) (ε i)) := rfl

@[simp]
lemma mem_sectionSet_iff {w : ι → V × V} {I : Finset ι} {ε : ι → Bool} {x : V} :
    x ∈ sectionSet w I ε ↔ ∃ i ∈ I, signPoint (w i) (ε i) = x :=
  Set.mem_image _ _ _

lemma finite_sectionSet (w : ι → V × V) (I : Finset ι) (ε : ι → Bool) :
    (sectionSet w I ε).Finite :=
  I.finite_toSet.image _

/-- The full section of `w` choosing one point from every pair according to `ε : ι → Bool`. -/
def fullSectionSet (w : ι → V × V) (ε : ι → Bool) : Set V :=
  Set.range (fun i ↦ signPoint (w i) (ε i))

lemma fullSectionSet_def (w : ι → V × V) (ε : ι → Bool) :
    fullSectionSet w ε = Set.range (fun i ↦ signPoint (w i) (ε i)) := rfl

@[simp]
lemma mem_fullSectionSet_iff {w : ι → V × V} {ε : ι → Bool} {x : V} :
    x ∈ fullSectionSet w ε ↔ ∃ i, signPoint (w i) (ε i) = x :=
  Set.mem_range

lemma finite_fullSectionSet [Finite ι] (w : ι → V × V) (ε : ι → Bool) :
    (fullSectionSet w ε).Finite :=
  Set.finite_range _

@[simp]
lemma sectionSet_univ [Fintype ι] (w : ι → V × V) (ε : ι → Bool) :
    sectionSet w Finset.univ ε = fullSectionSet w ε := by
  simp [sectionSet, fullSectionSet]

lemma sectionSet_subset_fullSectionSet (w : ι → V × V) (I : Finset ι) (ε : ι → Bool) :
    sectionSet w I ε ⊆ fullSectionSet w ε := by
  rintro _ ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

/-- A subset `S : Set V` is a section of `w` if it contains at most one point from each pair. -/
def IsSection (w : ι → V × V) (S : Set V) : Prop :=
  ∃ (I : Finset ι) (ε : ι → Bool), S = sectionSet w I ε

lemma isSection_def (w : ι → V × V) (S : Set V) :
    IsSection w S ↔ ∃ (I : Finset ι) (ε : ι → Bool), S = sectionSet w I ε := Iff.rfl

lemma isSection_sectionSet (w : ι → V × V) (I : Finset ι) (ε : ι → Bool) :
    IsSection w (sectionSet w I ε) :=
  ⟨I, ε, rfl⟩

lemma isSection_fullSectionSet [Finite ι] (w : ι → V × V) (ε : ι → Bool) :
    IsSection w (fullSectionSet w ε) := by
  let _ := Fintype.ofFinite ι
  exact ⟨Finset.univ, ε, (sectionSet_univ w ε).symm⟩

lemma isSection_empty (w : ι → V × V) : IsSection w ∅ :=
  ⟨∅, fun _ ↦ true, by simp [sectionSet]⟩

lemma IsSection.subset_points {w : ι → V × V} {S : Set V} (hS : IsSection w S) :
    S ⊆ points w := by
  rcases hS with ⟨I, ε, rfl⟩
  rintro _ ⟨i, _, rfl⟩
  rw [mem_points_iff]
  exact ⟨i, signPoint_mem_pair (w i) (ε i)⟩

lemma IsSection.finite {w : ι → V × V} {S : Set V} (hS : IsSection w S) : S.Finite := by
  rcases hS with ⟨I, ε, rfl⟩
  exact finite_sectionSet w I ε

/-- Characterization of sections as sets admitting an injective assignment to distinct pairs. -/
theorem isSection_iff [Finite ι] (w : ι → V × V) (S : Set V) :
    IsSection w S ↔
      ∃ f : S → ι, Function.Injective f ∧ ∀ x : S, x.1 = (w (f x)).1 ∨ x.1 = (w (f x)).2 := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · rintro ⟨I, ε, rfl⟩
    have hmem : ∀ x : sectionSet w I ε, ∃ i ∈ I, signPoint (w i) (ε i) = x.1 := by
      rintro ⟨x, i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    choose f _ hf_eq using hmem
    refine ⟨f, ?_, ?_⟩
    · intro x y hxy
      ext
      rw [← hf_eq x, ← hf_eq y, hxy]
    · intro x
      rw [← hf_eq x]
      exact signPoint_mem_pair (w (f x)) (ε (f x))
  · rintro ⟨f, hf_inj, hf_mem⟩
    let _ : Fintype S := Fintype.ofInjective f hf_inj
    let ε : ι → Bool := fun i ↦ if h : ∃ x : S, f x = i then
      decide ((Classical.choose h).1 = (w i).1) else true
    refine ⟨Finset.univ.image f, ε, Set.ext fun v ↦ ?_⟩
    simp only [mem_sectionSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      let x : S := ⟨v, hv⟩
      have hex : ∃ y : S, f y = f x := ⟨x, rfl⟩
      have hch : Classical.choose hex = x := hf_inj (Classical.choose_spec hex)
      refine ⟨f x, ⟨x, rfl⟩, ?_⟩
      have hε : ε (f x) = decide (x.1 = (w (f x)).1) := by
        simp only [ε, dite_eq_left hex, hch]
      rw [hε, signPoint_decide_eq_of_mem_pair (hf_mem x)]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      have hex : ∃ y : S, f y = f x := ⟨x, rfl⟩
      have hch : Classical.choose hex = x := hf_inj (Classical.choose_spec hex)
      have hε : ε (f x) = decide (x.1 = (w (f x)).1) := by
        simp only [ε, dite_eq_left hex, hch]
      rw [hε, signPoint_decide_eq_of_mem_pair (hf_mem x)]
      exact x.2

/-- Restriction of a widget `w : ι → V × V` to a subset of pairs `s : Finset ι`. -/
def subwidget (w : ι → V × V) (s : Finset ι) : s → V × V :=
  fun i ↦ w i.1

lemma subwidget_def (w : ι → V × V) (s : Finset ι) :
    subwidget w s = fun i : s ↦ w i.1 := rfl

@[simp]
lemma subwidget_apply (w : ι → V × V) (s : Finset ι) (i : s) :
    subwidget w s i = w i.1 := rfl

/-- Restriction of a `Fin n`-indexed widget `w` to a `k`-element subset `s : Finset (Fin n)`,
reindexed by `Fin k`. -/
def subwidgetFin {n k : ℕ} (w : Fin n → V × V) (s : Finset (Fin n)) (hk : s.card = k) :
    Fin k → V × V :=
  fun i ↦ w (s.orderIsoOfFin hk i).1

/-- The positive section `g = {p₁⁺, ..., pₙ⁺}` of a widget `w`. -/
def posSection (w : ι → V × V) : Set V :=
  Set.range (fun i ↦ (w i).1)

lemma posSection_def (w : ι → V × V) :
    posSection w = Set.range (fun i ↦ (w i).1) := rfl

@[simp]
lemma mem_posSection_iff {w : ι → V × V} {x : V} :
    x ∈ posSection w ↔ ∃ i, (w i).1 = x :=
  Set.mem_range

lemma posSection_eq_fullSectionSet (w : ι → V × V) :
    posSection w = fullSectionSet w (fun _ ↦ true) := rfl

/-- The punctured positive section `gᵢ = {pⱼ⁺ : j ≠ i}` obtained by omitting `pᵢ⁺`. -/
def puncturedPosSection (w : ι → V × V) (i : ι) : Set V :=
  (fun j ↦ (w j).1) '' {j | j ≠ i}

lemma puncturedPosSection_def (w : ι → V × V) (i : ι) :
    puncturedPosSection w i = (fun j ↦ (w j).1) '' {j | j ≠ i} := rfl

@[simp]
lemma mem_puncturedPosSection_iff {w : ι → V × V} {i : ι} {x : V} :
    x ∈ puncturedPosSection w i ↔ ∃ j ≠ i, (w j).1 = x := by
  simp [puncturedPosSection]

lemma finite_puncturedPosSection [Finite ι] (w : ι → V × V) (i : ι) :
    (puncturedPosSection w i).Finite :=
  (Set.toFinite {j | j ≠ i}).image _

/-- The punctured subwidget `sᵢ` obtained by removing the `i`-th pair `pᵢ`. -/
def puncturedSubwidget (w : ι → V × V) (i : ι) : {j // j ≠ i} → V × V :=
  fun j ↦ w j.1

lemma puncturedSubwidget_def (w : ι → V × V) (i : ι) :
    puncturedSubwidget w i = fun j : {j // j ≠ i} ↦ w j.1 := rfl

@[simp]
lemma puncturedSubwidget_apply (w : ι → V × V) (i : ι) (j : {j // j ≠ i}) :
    puncturedSubwidget w i j = w j.1 := rfl

end SetDefinitions

section ReplacePosDefinition

variable (K : Type*) [Field K] {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module K V]

/-- Replacing `pᵢ⁺` by `pᵢ⁺ + c • pᵢ⁻` while keeping `pᵢ⁻` and all other pairs unchanged. -/
def replacePos (w : ι → V × V) (i : ι) (c : K) : ι → V × V :=
  Function.update w i ((w i).1 + c • (w i).2, (w i).2)

lemma replacePos_def (w : ι → V × V) (i : ι) (c : K) :
    replacePos K w i c = Function.update w i ((w i).1 + c • (w i).2, (w i).2) := rfl

@[simp]
lemma replacePos_apply_self (w : ι → V × V) (i : ι) (c : K) :
    replacePos K w i c i = ((w i).1 + c • (w i).2, (w i).2) := by
  simp [replacePos]

@[simp]
lemma replacePos_apply_of_ne (w : ι → V × V) {i j : ι} (hji : j ≠ i) (c : K) :
    replacePos K w i c j = w j := by
  simp [replacePos, hji]

end ReplacePosDefinition

section LinearDefinitions

variable (K : Type*) [Field K] {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module K V]

/-- A widget of `n = Fintype.card ι` pairs is legal if every section spans a subspace of
dimension at most `n - 1` (written `finrank + 1 ≤ n` to avoid natural-number truncation at `0`). -/
def IsLegal (w : ι → V × V) : Prop :=
  ∀ S, IsSection w S → Module.finrank K (Submodule.span K S) + 1 ≤ Fintype.card ι

lemma isLegal_def (w : ι → V × V) :
    IsLegal K w ↔
      ∀ S, IsSection w S → Module.finrank K (Submodule.span K S) + 1 ≤ Fintype.card ι :=
  Iff.rfl

/-- Legality is equivalent to checking only full sections choosing one point from every pair. -/
theorem isLegal_iff_forall_fullSection (w : ι → V × V) :
    IsLegal K w ↔
      ∀ ε : ι → Bool,
        Module.finrank K (Submodule.span K (fullSectionSet w ε)) + 1 ≤ Fintype.card ι := by
  constructor
  · intro hw ε
    exact hw _ (isSection_fullSectionSet w ε)
  · rintro hε S ⟨I, ε, rfl⟩
    have hsub : Submodule.span K (sectionSet w I ε) ≤ Submodule.span K (fullSectionSet w ε) :=
      Submodule.span_mono (sectionSet_subset_fullSectionSet w I ε)
    have hfin : (fullSectionSet w ε).Finite := Set.finite_range _
    have _ : FiniteDimensional K (Submodule.span K (fullSectionSet w ε)) :=
      FiniteDimensional.span_of_finite K hfin
    exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono hsub) 1) (hε ε)

/-- A widget of `n = Fintype.card ι` pairs is full if all its points span a subspace of
dimension at least `n`. -/
def IsFull (w : ι → V × V) : Prop :=
  Fintype.card ι ≤ Module.finrank K (Submodule.span K (points w))

lemma isFull_def (w : ι → V × V) :
    IsFull K w ↔ Fintype.card ι ≤ Module.finrank K (Submodule.span K (points w)) := Iff.rfl

/-- A widget is valid if it is both legal and full. -/
def IsValid (w : ι → V × V) : Prop :=
  IsLegal K w ∧ IsFull K w

lemma isValid_def (w : ι → V × V) : IsValid K w ↔ IsLegal K w ∧ IsFull K w := Iff.rfl

end LinearDefinitions

section IsValidProjections

variable {K : Type*} [Field K] {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module K V]

lemma IsValid.isLegal {w : ι → V × V} (hw : IsValid K w) : IsLegal K w := hw.1

lemma IsValid.isFull {w : ι → V × V} (hw : IsValid K w) : IsFull K w := hw.2

/-- Every legal widget has at least one pair. -/
lemma IsLegal.card_pos {w : ι → V × V} (hw : IsLegal K w) : 0 < Fintype.card ι := by
  have h := hw ∅ (isSection_empty w)
  omega

/-- Every valid widget has at least two pairs. -/
lemma IsValid.two_le_card {w : ι → V × V} (hw : IsValid K w) : 2 ≤ Fintype.card ι := by
  have hpos := hw.isLegal.card_pos
  by_contra hlt
  have hcard : Fintype.card ι = 1 := by omega
  have htrue : Module.finrank K (Submodule.span K (fullSectionSet w (fun _ ↦ true))) = 0 := by
    have h := hw.isLegal _ (isSection_fullSectionSet w (fun _ ↦ true))
    omega
  have hfalse : Module.finrank K (Submodule.span K (fullSectionSet w (fun _ ↦ false))) = 0 := by
    have h := hw.isLegal _ (isSection_fullSectionSet w (fun _ ↦ false))
    omega
  have hbot_true : Submodule.span K (fullSectionSet w (fun _ ↦ true)) = ⊥ := by
    have _ : FiniteDimensional K (Submodule.span K (fullSectionSet w (fun _ ↦ true))) :=
      FiniteDimensional.span_of_finite K (finite_fullSectionSet w _)
    exact Submodule.finrank_eq_zero.mp htrue
  have hbot_false : Submodule.span K (fullSectionSet w (fun _ ↦ false)) = ⊥ := by
    have _ : FiniteDimensional K (Submodule.span K (fullSectionSet w (fun _ ↦ false))) :=
      FiniteDimensional.span_of_finite K (finite_fullSectionSet w _)
    exact Submodule.finrank_eq_zero.mp hfalse
  have hsub : Submodule.span K (points w) ≤
      Submodule.span K (fullSectionSet w (fun _ ↦ true)) ⊔
        Submodule.span K (fullSectionSet w (fun _ ↦ false)) := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe]
    rcases mem_points_iff.mp hx with ⟨i, rfl | rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  rw [hbot_true, hbot_false, sup_bot_eq, le_bot_iff] at hsub
  have hfull := hw.isFull
  rw [isFull_def, hsub, finrank_bot] at hfull
  omega

end IsValidProjections

section LinearDefinitions

variable (K : Type*) [Field K] {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module K V]

/-- Transfer of `IsLegal` along a reindexing equivalence `e : ι' ≃ ι`. -/
lemma isLegal_comp_equiv_iff {ι' : Type*} [Fintype ι'] (w : ι → V × V) (e : ι' ≃ ι) :
    IsLegal K (w ∘ e) ↔ IsLegal K w := by
  rw [isLegal_iff_forall_fullSection, isLegal_iff_forall_fullSection]
  constructor
  · intro h ε
    have hset : fullSectionSet (w ∘ e) (ε ∘ e) = fullSectionSet w ε := by
      ext x
      simp only [fullSectionSet, Function.comp_apply, Set.mem_range]
      constructor
      · rintro ⟨i', rfl⟩; exact ⟨e i', rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp⟩
    have h1 := h (ε ∘ e)
    rwa [hset, Fintype.card_congr e] at h1
  · intro h ε'
    have hset : fullSectionSet (w ∘ e) ε' = fullSectionSet w (ε' ∘ e.symm) := by
      ext x
      simp only [fullSectionSet, Function.comp_apply, Set.mem_range]
      constructor
      · rintro ⟨i', rfl⟩
        exact ⟨e i', by simp⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, by simp⟩
    have h1 := h (ε' ∘ e.symm)
    rw [hset, Fintype.card_congr e]
    exact h1

/-- Transfer of `IsFull` along a reindexing equivalence `e : ι' ≃ ι`. -/
lemma isFull_comp_equiv_iff {ι' : Type*} [Fintype ι'] (w : ι → V × V) (e : ι' ≃ ι) :
    IsFull K (w ∘ e) ↔ IsFull K w := by
  have hpts : points (w ∘ e) = points w := by
    ext x
    simp only [mem_points_iff, Function.comp_apply]
    constructor
    · rintro ⟨i', h⟩; exact ⟨e i', h⟩
    · rintro ⟨i, h⟩; exact ⟨e.symm i, by simpa using h⟩
  rw [isFull_def, isFull_def, Fintype.card_congr e, hpts]

lemma isLegal_subwidgetFin_iff {n k : ℕ} (w : Fin n → V × V) (s : Finset (Fin n))
    (hk : s.card = k) :
    IsLegal K (subwidgetFin w s hk) ↔ IsLegal K (subwidget w s) :=
  isLegal_comp_equiv_iff K (subwidget w s) (s.orderIsoOfFin hk).toEquiv

lemma isFull_subwidgetFin_iff {n k : ℕ} (w : Fin n → V × V) (s : Finset (Fin n))
    (hk : s.card = k) :
    IsFull K (subwidgetFin w s hk) ↔ IsFull K (subwidget w s) :=
  isFull_comp_equiv_iff K (subwidget w s) (s.orderIsoOfFin hk).toEquiv

/-- The set of indices `i` whose punctured positive section `gᵢ` spans a subspace of dimension
strictly less than `n - 1`. -/
noncomputable def deficientPosIndices (w : ι → V × V) : Finset ι :=
  Finset.univ.filter (fun i ↦
    Module.finrank K (Submodule.span K (puncturedPosSection w i)) + 1 < Fintype.card ι)

lemma deficientPosIndices_def (w : ι → V × V) :
    deficientPosIndices K w =
      Finset.univ.filter (fun i ↦
        Module.finrank K (Submodule.span K (puncturedPosSection w i)) + 1 < Fintype.card ι) :=
  rfl

@[simp]
lemma mem_deficientPosIndices_iff {w : ι → V × V} {i : ι} :
    i ∈ deficientPosIndices K w ↔
      Module.finrank K (Submodule.span K (puncturedPosSection w i)) + 1 < Fintype.card ι := by
  simp [deficientPosIndices]

/-- The count `k` of positive sections `gᵢ` spanning a subspace of dimension strictly less than
`n - 1`. -/
noncomputable def deficientPosCount (w : ι → V × V) : ℕ :=
  (deficientPosIndices K w).card

lemma deficientPosCount_def (w : ι → V × V) :
    deficientPosCount K w = (deficientPosIndices K w).card := rfl

end LinearDefinitions

section IntendedDomainWitness

/-- Concrete valid widget of `3` nonzero pairs in `Fin 3 → ℚ`:
`p₀ = (e₀, 2 e₀)`, `p₁ = (3 e₀, 4 e₀)`, `p₂ = (e₁, e₂)`. -/
def witnessThreeRat : Fin 3 → (Fin 3 → ℚ) × (Fin 3 → ℚ) :=
  fun i ↦
    if i = 0 then (Pi.single 0 1, (2 : ℚ) • Pi.single 0 1)
    else if i = 1 then ((3 : ℚ) • Pi.single 0 1, (4 : ℚ) • Pi.single 0 1)
    else (Pi.single 1 1, Pi.single 2 1)

@[simp]
private lemma witnessThreeRat_zero :
    witnessThreeRat 0 = (Pi.single 0 1, (2 : ℚ) • Pi.single 0 1) := rfl

@[simp]
private lemma witnessThreeRat_one :
    witnessThreeRat 1 = ((3 : ℚ) • Pi.single 0 1, (4 : ℚ) • Pi.single 0 1) := rfl

@[simp]
private lemma witnessThreeRat_two :
    witnessThreeRat 2 = (Pi.single 1 1, Pi.single 2 1) := rfl

private lemma witnessThreeRat_points_eq :
    points witnessThreeRat =
      {Pi.single 0 1, (2 : ℚ) • Pi.single 0 1, (3 : ℚ) • Pi.single 0 1,
        (4 : ℚ) • Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} := by
  ext x
  simp only [mem_points_iff, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, witnessThreeRat_zero,
    witnessThreeRat_one, witnessThreeRat_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `witnessThreeRat` is a valid widget of `3` pairs in `Fin 3 → ℚ`. -/
theorem isValid_witnessThreeRat : IsValid ℚ witnessThreeRat := by
  refine ⟨?_, ?_⟩
  · rw [isLegal_iff_forall_fullSection]
    intro ε
    let U : Set (Fin 3 → ℚ) := {Pi.single 0 (1 : ℚ), signPoint (witnessThreeRat 2) (ε 2)}
    have h0U : Pi.single 0 (1 : ℚ) ∈ U := Set.mem_insert _ _
    have h2U : signPoint (witnessThreeRat 2) (ε 2) ∈ U :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hsub : Submodule.span ℚ (fullSectionSet witnessThreeRat ε) ≤ Submodule.span ℚ U := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change signPoint (witnessThreeRat 0) (ε 0) ∈ Submodule.span ℚ U
        cases ε 0
        · exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span h0U)
        · exact Submodule.subset_span h0U
      · change signPoint (witnessThreeRat 1) (ε 1) ∈ Submodule.span ℚ U
        cases ε 1
        · exact Submodule.smul_mem _ (4 : ℚ) (Submodule.subset_span h0U)
        · exact Submodule.smul_mem _ (3 : ℚ) (Submodule.subset_span h0U)
      · change signPoint (witnessThreeRat 2) (ε 2) ∈ Submodule.span ℚ U
        exact Submodule.subset_span h2U
    have hle : Module.finrank ℚ (Submodule.span ℚ (fullSectionSet witnessThreeRat ε)) ≤ 2 := by
      calc Module.finrank ℚ (Submodule.span ℚ (fullSectionSet witnessThreeRat ε))
          ≤ Module.finrank ℚ (Submodule.span ℚ U) := Submodule.finrank_mono hsub
        _ ≤ U.toFinset.card := finrank_span_le_card _
        _ ≤ 2 := by
            simp only [U, Set.toFinset_insert, Set.toFinset_singleton]
            exact le_trans (Finset.card_insert_le _ _) (by simp)
    simpa using Nat.add_le_add_right hle 1
  · have htop : (⊤ : Submodule ℚ (Fin 3 → ℚ)) ≤
        Submodule.span ℚ (points witnessThreeRat) := by
      rw [top_le_iff, eq_top_iff]
      intro v _
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
        ext j
        fin_cases j <;> simp
      rw [hv]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (by rw [witnessThreeRat_points_eq]; simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (by rw [witnessThreeRat_points_eq]; simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (by rw [witnessThreeRat_points_eq]; simp))
    have hfin : Module.finrank ℚ (Submodule.span ℚ (points witnessThreeRat)) = 3 := by
      have heq : Submodule.span ℚ (points witnessThreeRat) = ⊤ := top_unique htop
      rw [heq, finrank_top, Module.finrank_pi]
      simp
    simp [IsFull, hfin]

/-- The `2`-pair subwidget `{0, 1}` of `witnessThreeRat` is legal (`finrank = 1 ≤ 2 - 1`) and not
full (`finrank = 1 < 2`). -/
theorem witnessThreeRat_subwidget_legal_not_full :
    let s : Finset (Fin 3) := {0, 1}
    s.card < 3 ∧
      IsLegal ℚ (subwidget witnessThreeRat s) ∧
      ¬ IsFull ℚ (subwidget witnessThreeRat s) := by
  dsimp only
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hpts : points (subwidget witnessThreeRat ({0, 1} : Finset (Fin 3))) =
      {Pi.single 0 1, (2 : ℚ) • Pi.single 0 1, (3 : ℚ) • Pi.single 0 1,
        (4 : ℚ) • Pi.single 0 1} := by
    ext x
    simp only [mem_points_iff, subwidget, Subtype.exists, Finset.mem_insert,
      Finset.mem_singleton, exists_prop, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl, hx⟩
      · simp at hx; tauto
      · simp at hx; tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨0, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨1, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl, Or.inr rfl⟩
  have hspan : Submodule.span ℚ (points (subwidget witnessThreeRat ({0, 1} : Finset (Fin 3)))) ≤
      Submodule.span ℚ ({Pi.single 0 (1 : ℚ)} : Set (Fin 3 → ℚ)) := by
    rw [hpts, Submodule.span_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ (3 : ℚ) (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ (4 : ℚ) (Submodule.subset_span (by simp))
  have hfin_pts :
      Module.finrank ℚ (Submodule.span ℚ
        (points (subwidget witnessThreeRat ({0, 1} : Finset (Fin 3))))) ≤ 1 := by
    calc Module.finrank ℚ (Submodule.span ℚ
          (points (subwidget witnessThreeRat ({0, 1} : Finset (Fin 3)))))
        ≤ Module.finrank ℚ (Submodule.span ℚ ({Pi.single 0 (1 : ℚ)} : Set (Fin 3 → ℚ))) :=
          Submodule.finrank_mono hspan
      _ ≤ ({Pi.single 0 (1 : ℚ)} : Set (Fin 3 → ℚ)).toFinset.card :=
          finrank_span_le_card _
      _ = 1 := by simp
  refine ⟨by omega, ?_, ?_⟩
  · intro S hS
    have hS_le : Module.finrank ℚ (Submodule.span ℚ S) ≤ 1 :=
      le_trans (Submodule.finrank_mono (Submodule.span_mono hS.subset_points)) hfin_pts
    simp only [Fintype.card_coe, hcard]
    omega
  · simp only [IsFull, Fintype.card_coe, hcard]
    omega

/-- `witnessThreeRat` jointly satisfies `finrank = 3`, legality, and full ambient span `⊤`. -/
theorem witnessThreeRat_finrank_and_span_top :
    Module.finrank ℚ (Fin 3 → ℚ) = 3 ∧
      IsLegal ℚ witnessThreeRat ∧
      Submodule.span ℚ (points witnessThreeRat) = ⊤ := by
  have hdim : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
    rw [Module.finrank_pi]
    simp
  refine ⟨hdim, isValid_witnessThreeRat.isLegal, ?_⟩
  have hfull := isValid_witnessThreeRat.isFull
  rw [isFull_def, Fintype.card_fin] at hfull
  have hle : Module.finrank ℚ (Submodule.span ℚ (points witnessThreeRat)) ≤
      Module.finrank ℚ (Fin 3 → ℚ) := Submodule.finrank_le _
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- `witnessThreeRat` is valid, has strictly fewer than `3` deficient punctured positive sections
(`0` is non-deficient), and has `2` as a deficient punctured positive section index. -/
theorem witnessThreeRat_deficientPosCount :
    IsValid ℚ witnessThreeRat ∧
      deficientPosCount ℚ witnessThreeRat < 3 ∧
      (2 : Fin 3) ∈ deficientPosIndices ℚ witnessThreeRat := by
  have h0_notMem : (0 : Fin 3) ∉ deficientPosIndices ℚ witnessThreeRat := by
    rw [mem_deficientPosIndices_iff, Fintype.card_fin]
    have hmem0 : Pi.single 0 (1 : ℚ) ∈
        Submodule.span ℚ (puncturedPosSection witnessThreeRat 0) := by
      have h1 : (3 : ℚ) • Pi.single 0 (1 : ℚ) ∈
          Submodule.span ℚ (puncturedPosSection witnessThreeRat 0) :=
        Submodule.subset_span (mem_puncturedPosSection_iff.mpr ⟨1, by decide, rfl⟩)
      have hsmul := Submodule.smul_mem _ (3 : ℚ)⁻¹ h1
      simpa using hsmul
    have hmem1 : Pi.single 1 (1 : ℚ) ∈
        Submodule.span ℚ (puncturedPosSection witnessThreeRat 0) :=
      Submodule.subset_span (mem_puncturedPosSection_iff.mpr ⟨2, by decide, rfl⟩)
    let f : (Fin 2 → ℚ) →ₗ[ℚ] Submodule.span ℚ (puncturedPosSection witnessThreeRat 0) :=
      { toFun := fun v ↦
          ⟨v 0 • Pi.single 0 (1 : ℚ) + v 1 • Pi.single 1 (1 : ℚ),
            Submodule.add_mem _ (Submodule.smul_mem _ _ hmem0) (Submodule.smul_mem _ _ hmem1)⟩
        map_add' := fun u v ↦ by
          ext i
          simp [add_smul]
          ring
        map_smul' := fun c v ↦ by
          ext i
          simp [mul_smul] }
    have hf_inj : Function.Injective f := by
      intro u v huv
      have hval : (f u).1 = (f v).1 := congrArg Subtype.val huv
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at hval
      ext i
      fin_cases i
      · simpa using congrFun hval 0
      · simpa using congrFun hval 1
    have hge : 2 ≤ Module.finrank ℚ (Submodule.span ℚ (puncturedPosSection witnessThreeRat 0)) := by
      have hle := LinearMap.finrank_le_finrank_of_injective hf_inj
      rw [Module.finrank_pi] at hle
      simpa using hle
    omega
  have hcount : deficientPosCount ℚ witnessThreeRat < 3 := by
    rw [deficientPosCount_def]
    have hss : deficientPosIndices ℚ witnessThreeRat ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro hEq
      exact h0_notMem (hEq ▸ Finset.mem_univ 0)
    have hlt := Finset.card_lt_card hss
    simpa using hlt
  have h2_mem : (2 : Fin 3) ∈ deficientPosIndices ℚ witnessThreeRat := by
    rw [mem_deficientPosIndices_iff, Fintype.card_fin]
    have hspan : Submodule.span ℚ (puncturedPosSection witnessThreeRat 2) ≤
        Submodule.span ℚ ({Pi.single 0 (1 : ℚ)} : Set (Fin 3 → ℚ)) := by
      rw [Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe]
      rcases mem_puncturedPosSection_iff.mp hx with ⟨j, hjne, rfl⟩
      fin_cases j
      · exact Submodule.subset_span (by simp)
      · exact Submodule.smul_mem _ (3 : ℚ) (Submodule.subset_span (by simp))
      · exact (hjne rfl).elim
    have hle : Module.finrank ℚ (Submodule.span ℚ (puncturedPosSection witnessThreeRat 2)) ≤ 1 := by
      calc Module.finrank ℚ (Submodule.span ℚ (puncturedPosSection witnessThreeRat 2))
          ≤ Module.finrank ℚ (Submodule.span ℚ ({Pi.single 0 (1 : ℚ)} : Set (Fin 3 → ℚ))) :=
            Submodule.finrank_mono hspan
        _ ≤ ({Pi.single 0 (1 : ℚ)} : Set (Fin 3 → ℚ)).toFinset.card := finrank_span_le_card _
        _ = 1 := by simp
    omega
  exact ⟨isValid_witnessThreeRat, hcount, h2_mem⟩

end IntendedDomainWitness

end Papers.arxiv_2208_03866
