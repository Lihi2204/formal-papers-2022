module

/- Source paper attribution (adapted work):
   Adapted from: Tiziano Dalmonte, "Wijesekera-style constructive modal logics",
   arXiv:2210.09937 (2022-10-18, version suffix unspecified in source metadata),
   https://arxiv.org/abs/2210.09937. Copyright (c) 2022 Tiziano Dalmonte,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties. Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2210_09937.Syntax
public import Papers.arxiv_2210_09937.ClassicalHilbert
public import Mathlib.Data.Set.Basic

import Papers.arxiv_2210_09937.Propositional
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Order.Zorn

/-!
# Classical Neighbourhood Semantics, Soundness, and Completeness

Neighbourhood semantics for the fourteen classical modal logics (`EM` through `KT`) studied in
Tiziano Dalmonte, *Wijesekera-style constructive modal logics* (`arXiv:2210.09937`, Sec. 2).

## Main declarations

- `Papers.arxiv_2210_09937.NeighModel`: classical neighbourhood model `(W, N, V)` over a world
  carrier `W` and variable carrier `Atm`.
- `Papers.arxiv_2210_09937.NeighModel.Forces`, `Papers.arxiv_2210_09937.NeighModel.ufor`,
  `Papers.arxiv_2210_09937.NeighModel.efor`, `Papers.arxiv_2210_09937.NeighModel.Valid`:
  forcing relation, universal/existential neighbourhood abbreviations, and model validity.
- `Papers.arxiv_2210_09937.NeighModel.CondC`, `Papers.arxiv_2210_09937.NeighModel.CondN`,
  `Papers.arxiv_2210_09937.NeighModel.CondD`, `Papers.arxiv_2210_09937.NeighModel.CondP`,
  `Papers.arxiv_2210_09937.NeighModel.CondT`, `Papers.arxiv_2210_09937.NeighModel.IsFor`,
  `Papers.arxiv_2210_09937.ClassicalValid`: semantic frame conditions and validity over all
  nonempty `L`-models.
- `Papers.arxiv_2210_09937.ClassicalProvable.sound`: soundness of `ClassicalProvable L` with
  respect to `NeighModel`s for `L`.
- `Papers.arxiv_2210_09937.MaxClassicalSet`, `Papers.arxiv_2210_09937.canonicalNeighModel`,
  `Papers.arxiv_2210_09937.classicalProvable_iff_valid`: canonical neighbourhood model via Zorn's
  lemma and strong soundness/completeness for all 14 classical modal logics.

## Source correspondence

- Neighbourhood models, semantic conditions `(C)`, `(N)`, `(D)`, `(P)`, `(T)`, and validity
  (`def:neigh model`, Sec. 2): `Papers.arxiv_2210_09937.NeighModel`, `NeighModel.Forces`,
  `NeighModel.ufor`, `NeighModel.efor`, `NeighModel.CondC`, `NeighModel.CondN`,
  `NeighModel.CondD`, `NeighModel.CondP`, `NeighModel.CondT`, `NeighModel.IsFor`,
  `NeighModel.Valid`, `Papers.arxiv_2210_09937.ClassicalValid`.
- Classical soundness and completeness theorem (Sec. 2):
  `Papers.arxiv_2210_09937.ClassicalProvable.sound`,
  `Papers.arxiv_2210_09937.classicalProvable_iff_valid`.

## Formalization Notes

None in neighbourhood model definitions; completeness uses the repaired Hilbert system
`ClassicalProvable` including `monDia` (`README.md#formalization-notes`).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2210_09937

/-! ### Classical Neighbourhood Models and Satisfaction -/

/-- A classical neighbourhood model `⟨W, N, V⟩` over a world carrier `W : Type v` and atomic
propositions `Atm : Type u` (`def:neigh model`). Validity theorems quantify over `[Nonempty W]`.
-/
@[ext]
structure NeighModel (W : Type v) (Atm : Type u) where
  /-- Neighbourhood function `N : W → P(P(W))`. -/
  neigh : W → Set (Set W)
  /-- Atomic valuation `V : Atm → P(W)`. -/
  val : Atm → Set W

namespace NeighModel

section Forcing

variable {W : Type v} {Atm : Type u} (M : NeighModel W Atm)

/-- Classical forcing relation `M, w ⊩ A` on neighbourhood models (`def:neigh model`). -/
def Forces : W → Form Atm → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .and B C => Forces w B ∧ Forces w C
  | w, .or B C => Forces w B ∨ Forces w C
  | w, .imp B C => Forces w B → Forces w C
  | w, .box B => ∃ α ∈ M.neigh w, ∀ u ∈ α, Forces u B
  | w, .dia B => ∀ α ∈ M.neigh w, ∃ u ∈ α, Forces u B

/-- Universal neighbourhood abbreviation `α ∀⊩ B`: every `u ∈ α` forces `B`. -/
def ufor (α : Set W) (B : Form Atm) : Prop :=
  ∀ u ∈ α, M.Forces u B

/-- Definitional expansion of `NeighModel.ufor`. -/
lemma ufor_def (α : Set W) (B : Form Atm) : M.ufor α B = ∀ u ∈ α, M.Forces u B := rfl

/-- Existential neighbourhood abbreviation `α ∃⊩ B`: some `u ∈ α` forces `B`. -/
def efor (α : Set W) (B : Form Atm) : Prop :=
  ∃ u ∈ α, M.Forces u B

/-- Definitional expansion of `NeighModel.efor`. -/
lemma efor_def (α : Set W) (B : Form Atm) : M.efor α B = ∃ u ∈ α, M.Forces u B := rfl

@[simp, grind =] theorem forces_var (w : W) (p : Atm) :
    M.Forces w (.var p) ↔ w ∈ M.val p := Iff.rfl

@[simp] theorem forces_bot (w : W) : ¬ M.Forces w (.bot : Form Atm) := id

@[simp, grind =] theorem forces_and (w : W) (B C : Form Atm) :
    M.Forces w (.and B C) ↔ M.Forces w B ∧ M.Forces w C := Iff.rfl

@[simp, grind =] theorem forces_or (w : W) (B C : Form Atm) :
    M.Forces w (.or B C) ↔ M.Forces w B ∨ M.Forces w C := Iff.rfl

@[simp, grind =] theorem forces_imp (w : W) (B C : Form Atm) :
    M.Forces w (.imp B C) ↔ (M.Forces w B → M.Forces w C) := Iff.rfl

@[simp, grind =] theorem forces_box (w : W) (B : Form Atm) :
    M.Forces w (.box B) ↔ ∃ α ∈ M.neigh w, ∀ u ∈ α, M.Forces u B := Iff.rfl

@[simp, grind =] theorem forces_dia (w : W) (B : Form Atm) :
    M.Forces w (.dia B) ↔ ∀ α ∈ M.neigh w, ∃ u ∈ α, M.Forces u B := Iff.rfl

@[simp] theorem forces_top (w : W) : M.Forces w (Form.top : Form Atm) := by
  rw [Form.top_def, forces_imp]; exact id

@[simp, grind =] theorem forces_neg (w : W) (B : Form Atm) :
    M.Forces w B.neg ↔ ¬ M.Forces w B := by
  rw [Form.neg_def, forces_imp]; rfl

theorem forces_box_iff_ufor (w : W) (B : Form Atm) :
    M.Forces w (.box B) ↔ ∃ α ∈ M.neigh w, M.ufor α B := Iff.rfl

theorem forces_dia_iff_efor (w : W) (B : Form Atm) :
    M.Forces w (.dia B) ↔ ∀ α ∈ M.neigh w, M.efor α B := Iff.rfl

/-- Validity of `A` in `M` (`M ⊨ A`): `M, w ⊩ A` for every world `w : W`. -/
def Valid (A : Form Atm) : Prop :=
  ∀ w : W, M.Forces w A

/-- Definitional expansion of `NeighModel.Valid`. -/
lemma valid_def (A : Form Atm) : M.Valid A = ∀ w : W, M.Forces w A := rfl

@[simp, grind =] theorem valid_iff (A : Form Atm) : M.Valid A ↔ ∀ w : W, M.Forces w A :=
  Iff.rfl

end Forcing

section Conditions

variable {W : Type v} {Atm : Type u} (M : NeighModel W Atm)

/-- Condition `(C)`: neighbourhoods are closed under binary intersection. -/
def CondC : Prop :=
  ∀ w : W, ∀ α ∈ M.neigh w, ∀ β ∈ M.neigh w, α ∩ β ∈ M.neigh w

/-- Definitional expansion of `NeighModel.CondC`. -/
lemma condC_def :
    M.CondC = ∀ w : W, ∀ α ∈ M.neigh w, ∀ β ∈ M.neigh w, α ∩ β ∈ M.neigh w := rfl

/-- Condition `(N)`: every world has at least one neighbourhood. -/
def CondN : Prop :=
  ∀ w : W, (M.neigh w).Nonempty

/-- Definitional expansion of `NeighModel.CondN`. -/
lemma condN_def : M.CondN = ∀ w : W, (M.neigh w).Nonempty := rfl

/-- Condition `(D)`: any two neighbourhoods at the same world intersect. -/
def CondD : Prop :=
  ∀ w : W, ∀ α ∈ M.neigh w, ∀ β ∈ M.neigh w, (α ∩ β).Nonempty

/-- Definitional expansion of `NeighModel.CondD`. -/
lemma condD_def :
    M.CondD = ∀ w : W, ∀ α ∈ M.neigh w, ∀ β ∈ M.neigh w, (α ∩ β).Nonempty := rfl

/-- Condition `(P)`: the empty set is never a neighbourhood. -/
def CondP : Prop :=
  ∀ w : W, ∅ ∉ M.neigh w

/-- Definitional expansion of `NeighModel.CondP`. -/
lemma condP_def : M.CondP = ∀ w : W, ∅ ∉ M.neigh w := rfl

/-- Condition `(T)`: every neighbourhood of `w` contains `w`. -/
def CondT : Prop :=
  ∀ w : W, ∀ α ∈ M.neigh w, w ∈ α

/-- Definitional expansion of `NeighModel.CondT`. -/
lemma condT_def : M.CondT = ∀ w : W, ∀ α ∈ M.neigh w, w ∈ α := rfl

/-- `(D)` implies `(P)`. -/
theorem condP_of_condD (hD : M.CondD) : M.CondP := by
  intro w hmem
  obtain ⟨u, hu⟩ := hD w ∅ hmem ∅ hmem
  exact hu.1

/-- `(T)` implies `(D)`. -/
theorem condD_of_condT (hT : M.CondT) : M.CondD :=
  fun w α hα β hβ ↦ ⟨w, hT w α hα, hT w β hβ⟩

/-- `(T)` implies `(P)`. -/
theorem condP_of_condT (hT : M.CondT) : M.CondP :=
  M.condP_of_condD (M.condD_of_condT hT)

/-- `M` is a neighbourhood model for classical logic `L` (`def:neigh model`). -/
def IsFor (L : ModalSystem) : Prop :=
  (L.hasN = true → M.CondN) ∧
  (L.hasC = true → M.CondC) ∧
  (L.hasAxiomP = true → M.CondP) ∧
  (L.hasD = true → M.CondD) ∧
  (L.hasT = true → M.CondT)

/-- Definitional expansion of `NeighModel.IsFor`. -/
lemma isFor_def (L : ModalSystem) :
    M.IsFor L =
      ((L.hasN = true → M.CondN) ∧
       (L.hasC = true → M.CondC) ∧
       (L.hasAxiomP = true → M.CondP) ∧
       (L.hasD = true → M.CondD) ∧
       (L.hasT = true → M.CondT)) := rfl

end Conditions

section IsForProps

variable {W : Type v} {Atm : Type u} {M : NeighModel W Atm}

theorem IsFor.condN {L : ModalSystem} (hM : M.IsFor L) (hN : L.hasN = true) : M.CondN :=
  hM.1 hN

theorem IsFor.condC {L : ModalSystem} (hM : M.IsFor L) (hC : L.hasC = true) : M.CondC :=
  hM.2.1 hC

theorem IsFor.condD {L : ModalSystem} (hM : M.IsFor L) (hD : L.hasEffectiveD = true) :
    M.CondD := by
  rw [ModalSystem.hasEffectiveD_def] at hD
  rcases Bool.or_eq_true_iff.mp hD with hd | ht
  · exact hM.2.2.2.1 hd
  · exact M.condD_of_condT (hM.2.2.2.2 ht)

theorem IsFor.condP {L : ModalSystem} (hM : M.IsFor L) (hP : L.hasEffectiveP = true) :
    M.CondP := by
  rw [ModalSystem.hasEffectiveP_def] at hP
  rcases Bool.or_eq_true_iff.mp hP with hPD | ht
  · rcases Bool.or_eq_true_iff.mp hPD with hp | hd
    · exact hM.2.2.1 hp
    · exact M.condP_of_condD (hM.2.2.2.1 hd)
  · exact M.condP_of_condT (hM.2.2.2.2 ht)

theorem IsFor.condT {L : ModalSystem} (hM : M.IsFor L) (hT : L.hasT = true) : M.CondT :=
  hM.2.2.2.2 hT

/-- Antitonicity of `NeighModel.IsFor` along `L₁ ≤ L₂`. -/
theorem IsFor.mono {L₁ L₂ : ModalSystem} (hle : L₁ ≤ L₂) (hM : M.IsFor L₂) : M.IsFor L₁ := by
  have h := ModalSystem.le_iff.mp hle
  refine ⟨fun hn ↦ hM.condN (h.1 hn), fun hc ↦ hM.condC (h.2.1 hc), fun hp ↦ ?_,
    fun hd ↦ ?_, fun ht ↦ hM.condT (h.2.2.2.2 ht)⟩
  · refine hM.condP (h.2.2.1 ?_)
    rw [ModalSystem.hasEffectiveP_def, hp, Bool.true_or, Bool.true_or]
  · refine hM.condD (h.2.2.2.1 ?_)
    rw [ModalSystem.hasEffectiveD_def, hd, Bool.true_or]

end IsForProps

end NeighModel

/-- Classical neighbourhood validity of `A` in system `L`: `M ⊨ A` for every nonempty
`L`-model `M : NeighModel W Atm` with `W : Type u`. -/
def ClassicalValid {Atm : Type u} (L : ModalSystem) (A : Form Atm) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : NeighModel W Atm), M.IsFor L → M.Valid A

/-- Definitional expansion of `ClassicalValid`. -/
lemma classicalValid_def {Atm : Type u} (L : ModalSystem) (A : Form Atm) :
    ClassicalValid L A =
      ∀ (W : Type u) [Nonempty W] (M : NeighModel W Atm), M.IsFor L → M.Valid A := rfl

/-! ### Unit Witness Model and Soundness -/

/-- One-world classical neighbourhood model satisfying all five conditions `(N, C, P, D, T)`. -/
def unitNeighModel (Atm : Type u) : NeighModel Unit Atm where
  neigh _ := {Set.univ}
  val _ := ∅

@[simp] theorem unitNeighModel_neigh (Atm : Type u) (w : Unit) :
    (unitNeighModel Atm).neigh w = {Set.univ} := rfl

@[simp] theorem unitNeighModel_val (Atm : Type u) (p : Atm) :
    (unitNeighModel Atm).val p = ∅ := rfl

/-- `unitNeighModel Atm` is an `L`-model for every classical system `L`. -/
theorem unitNeighModel_isFor (L : ModalSystem) (Atm : Type u) :
    (unitNeighModel Atm).IsFor L := by
  refine ⟨fun _ _ ↦ ⟨Set.univ, Set.mem_singleton _⟩, fun _ _ α hα β hβ ↦ ?_,
    fun _ _ hmem ↦ ?_, fun _ _ α hα β hβ ↦ ?_, fun _ _ α hα ↦ ?_⟩
  · rw [unitNeighModel_neigh, Set.mem_singleton_iff] at hα hβ
    subst hα; subst hβ; simp
  · rw [unitNeighModel_neigh, Set.mem_singleton_iff] at hmem
    have h0 : (() : Unit) ∈ (∅ : Set Unit) := hmem.symm ▸ Set.mem_univ ()
    exact h0
  · rw [unitNeighModel_neigh, Set.mem_singleton_iff] at hα hβ
    subst hα; subst hβ; exact ⟨(), Set.mem_univ _, Set.mem_univ _⟩
  · rw [unitNeighModel_neigh, Set.mem_singleton_iff] at hα
    subst hα; exact Set.mem_univ _

/-- Soundness of `ClassicalProvable L` with respect to classical neighbourhood models (`def:neigh
model`, Sec. 2). -/
theorem ClassicalProvable.sound {Atm : Type u} {W : Type v} {L : ModalSystem}
    {M : NeighModel W Atm} (hM : M.IsFor L) {A : Form Atm} (h : ClassicalProvable L A) :
    M.Valid A := by
  induction h with
  | axI1 a b => intro w ha _; exact ha
  | axI2 a b c => intro w h1 h2 ha; exact h1 ha (h2 ha)
  | axC1 a b => intro w hab; exact hab.1
  | axC2 a b => intro w hab; exact hab.2
  | axC3 a b => intro w ha hb; exact ⟨ha, hb⟩
  | axD1 a b => intro w ha; exact Or.inl ha
  | axD2 a b => intro w hb; exact Or.inr hb
  | axD3 a b c => intro w hac hbc hor; exact hor.elim hac hbc
  | axEFQ a => intro w hb; exact False.elim hb
  | axEM a =>
    intro w
    by_cases ha : M.Forces w a
    · exact Or.inl ha
    · exact Or.inr ha
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | axDual a =>
    intro w
    constructor
    · rintro ⟨α, hα, hbox⟩ hdia
      obtain ⟨u, huα, hna⟩ := hdia α hα
      exact hna (hbox u huα)
    · intro hndia
      by_contra hnb
      apply hndia
      intro α hα
      by_contra hne
      apply hnb
      refine ⟨α, hα, fun u huα ↦ ?_⟩
      by_contra hna
      exact hne ⟨u, huα, hna⟩
  | monBox _ ih =>
    rintro w ⟨α, hα, hbox⟩
    exact ⟨α, hα, fun u huα ↦ ih u (hbox u huα)⟩
  | monDia _ ih =>
    intro w hdia α hα
    obtain ⟨u, huα, ha⟩ := hdia α hα
    exact ⟨u, huα, ih u ha⟩
  | axNBox hN =>
    intro w
    obtain ⟨α, hα⟩ := hM.condN hN w
    exact ⟨α, hα, fun u _ ↦ M.forces_top u⟩
  | axCBox hC a b =>
    rintro w ⟨⟨α, hα, ha⟩, ⟨β, hβ, hb⟩⟩
    exact ⟨α ∩ β, hM.condC hC w α hα β hβ, fun u hu ↦ ⟨ha u hu.1, hb u hu.2⟩⟩
  | axPBox hP =>
    intro w ⟨α, hα, hbot⟩
    have hbotEmpty : α = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u huα ↦ hbot u huα
    subst hbotEmpty
    exact hM.condP (by cases L <;> first | exact absurd hP (by decide) | decide) w hα
  | axD hD a =>
    rintro w ⟨α, hα, hbox⟩ β hβ
    obtain ⟨u, huα, huβ⟩ := hM.condD
      (by cases L <;> first | exact absurd hD (by decide) | decide) w α hα β hβ
    exact ⟨u, huβ, hbox u huα⟩
  | axTBox hT a =>
    rintro w ⟨α, hα, hbox⟩
    exact hbox w (hM.condT hT w α hα)

/-- Consistency of `ClassicalProvable L`: falsum is never classically provable. -/
theorem ClassicalProvable.consistent {Atm : Type u} (L : ModalSystem) :
    ¬ ClassicalProvable L (.bot : Form Atm) := by
  intro hbot
  exact (unitNeighModel Atm).forces_bot ()
    (ClassicalProvable.sound (unitNeighModel_isFor L Atm) hbot ())

/-! ### Classical Deducibility, Lindenbaum Extension, and Canonical Neighbourhood Model -/

/-- Finite-premise classical modal deducibility `Γ ⊢_L A` in `ClassicalProvable L`. -/
def ClassicalDeducible {Atm : Type u} (L : ModalSystem) (Γ : Set (Form Atm))
    (A : Form Atm) : Prop :=
  ∃ Δ : Finset (Form Atm), (↑Δ : Set (Form Atm)) ⊆ Γ ∧
    ClassicalProvable L ((conjMultiset Δ.val).imp A)

/-- Definitional expansion of `ClassicalDeducible`. -/
lemma classicalDeducible_def {Atm : Type u} (L : ModalSystem) (Γ : Set (Form Atm))
    (A : Form Atm) :
    ClassicalDeducible L Γ A =
      (∃ Δ : Finset (Form Atm), (↑Δ : Set (Form Atm)) ⊆ Γ ∧
        ClassicalProvable L ((conjMultiset Δ.val).imp A)) := rfl

/-- Classical consistency of a formula set `Γ`: `Γ` does not derive `⊥`. -/
def ClassicalConsistent {Atm : Type u} (L : ModalSystem) (Γ : Set (Form Atm)) : Prop :=
  ¬ ClassicalDeducible L Γ .bot

/-- Definitional expansion of `ClassicalConsistent`. -/
lemma classicalConsistent_def {Atm : Type u} (L : ModalSystem) (Γ : Set (Form Atm)) :
    ClassicalConsistent L Γ = ¬ ClassicalDeducible L Γ .bot := rfl

private lemma cpl_lift_classical {Atm : Type u} {L : ModalSystem} {A : Form Atm}
    (h : CPLProves ∅ A) : ClassicalProvable L A :=
  ClassicalProvable.of_cpl h

private lemma classical_conjMultiset_mono {Atm : Type u} {L : ModalSystem}
    {Δ₁ Δ₂ : Multiset (Form Atm)} (hsub : ∀ C ∈ Δ₁, C ∈ Δ₂) :
    ClassicalProvable L ((conjMultiset Δ₂).imp (conjMultiset Δ₁)) := by
  refine ClassicalProvable.of_ipl ?_
  rw [← IPLProves.deduction, conjMultiset_def]
  refine IPLProves.conjList_intro fun C hC ↦ ?_
  exact .mp ((IPLProves.conjMultiset_mem (hsub C (Multiset.mem_toList.mp hC))).mono
    (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _))

private theorem classicalDeducible_of_provable {Atm : Type u} {L : ModalSystem}
    {Γ : Set (Form Atm)} {A : Form Atm} (h : ClassicalProvable L A) :
    ClassicalDeducible L Γ A :=
  ⟨∅, by simp, by rw [Finset.empty_val, conjMultiset_zero]; exact .mp (.axI1 A Form.top) h⟩

private theorem classicalDeducible_hyp {Atm : Type u} {L : ModalSystem}
    {Γ : Set (Form Atm)} {A : Form Atm} (h : A ∈ Γ) : ClassicalDeducible L Γ A :=
  ⟨{A}, by simpa using h, by
    change ClassicalProvable L ((conjMultiset ({A} : Multiset (Form Atm))).imp A)
    rw [conjMultiset_singleton]
    exact ClassicalProvable.of_ipl (IPLProves.imp_refl A)⟩

private theorem classicalDeducible_mp {Atm : Type u} {L : ModalSystem}
    {Γ : Set (Form Atm)} {A B : Form Atm}
    (h1 : ClassicalDeducible L Γ (A.imp B)) (h2 : ClassicalDeducible L Γ A) :
    ClassicalDeducible L Γ B := by
  classical
  obtain ⟨Δ₁, hΔ₁, hp₁⟩ := h1
  obtain ⟨Δ₂, hΔ₂, hp₂⟩ := h2
  refine ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂, ?_⟩
  have hm₁ : ClassicalProvable L ((conjMultiset (Δ₁ ∪ Δ₂).val).imp (conjMultiset Δ₁.val)) :=
    classical_conjMultiset_mono fun _ hC ↦ Finset.subset_union_left hC
  have hm₂ : ClassicalProvable L ((conjMultiset (Δ₁ ∪ Δ₂).val).imp (conjMultiset Δ₂.val)) :=
    classical_conjMultiset_mono fun _ hC ↦ Finset.subset_union_right hC
  have htr : ∀ {X Y Z : Form Atm}, ClassicalProvable L (X.imp Y) → ClassicalProvable L (Y.imp Z) →
      ClassicalProvable L (X.imp Z) := fun hxy hyz ↦
    .mp (.mp (ClassicalProvable.of_ipl (by
      rw [← IPLProves.deduction, ← IPLProves.deduction]
      exact IPLProves.imp_trans (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _)))) hxy) hyz
  exact .mp (.mp (.axI2 _ A B) (htr hm₁ hp₁)) (htr hm₂ hp₂)

private theorem classicalDeducible_deduction {Atm : Type u} {L : ModalSystem}
    {Γ : Set (Form Atm)} {A B : Form Atm} :
    ClassicalDeducible L (insert A Γ) B ↔ ClassicalDeducible L Γ (A.imp B) := by
  classical
  constructor
  · rintro ⟨Δ, hΔ, hp⟩
    refine ⟨Δ.erase A, fun C hC ↦ ?_, ?_⟩
    · rcases Finset.mem_erase.mp (Finset.mem_coe.mp hC) with ⟨hne, hmem⟩
      exact (Set.mem_insert_iff.mp (hΔ hmem)).resolve_left hne
    · have hsub : ∀ C ∈ Δ.val, C ∈ A ::ₘ (Δ.erase A).val := fun C hC ↦ by
        by_cases hCA : C = A
        · subst hCA; exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem (Finset.mem_erase.mpr ⟨hCA, hC⟩)
      have hcons := ClassicalProvable.of_ipl (L := L)
        (IPLProves.conjMultiset_cons A (Δ.erase A).val).biimp_elim_right
      have hcomm := ClassicalProvable.of_ipl (L := L)
        (IPLProves.and_comm (conjMultiset (Δ.erase A).val) A)
      have htr : ∀ {X Y Z : Form Atm}, ClassicalProvable L (X.imp Y) →
          ClassicalProvable L (Y.imp Z) → ClassicalProvable L (X.imp Z) := fun hxy hyz ↦
        .mp (.mp (ClassicalProvable.of_ipl (by
          rw [← IPLProves.deduction, ← IPLProves.deduction]
          exact IPLProves.imp_trans (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            (.hyp (Set.mem_insert _ _)))) hxy) hyz
      have hchain := htr hcomm (htr hcons (htr (classical_conjMultiset_mono hsub) hp))
      exact .mp (ClassicalProvable.of_ipl (by
        rw [← IPLProves.deduction]
        exact IPLProves.and_imp_iff.mp (.hyp (Set.mem_insert _ _)))) hchain
  · intro h
    refine classicalDeducible_mp ?_ (classicalDeducible_hyp (Set.mem_insert A Γ))
    obtain ⟨Δ, hΔ, hp⟩ := h
    exact ⟨Δ, hΔ.trans (Set.subset_insert A Γ), hp⟩

private theorem classicalConsistent_empty {Atm : Type u} (L : ModalSystem) :
    ClassicalConsistent L (∅ : Set (Form Atm)) := by
  rintro ⟨Δ, hΔ, hp⟩
  have hΔ0 : Δ = ∅ := Finset.coe_eq_empty.mp (Set.eq_empty_of_subset hΔ rfl)
  subst hΔ0
  rw [Finset.empty_val, conjMultiset_zero] at hp
  exact ClassicalProvable.consistent L (.mp hp (ClassicalProvable.of_ipl IPLProves.top))

private theorem classicalConsistent_insert_neg_of_not_deducible {Atm : Type u} {L : ModalSystem}
    {Γ : Set (Form Atm)} {A : Form Atm} (h : ¬ ClassicalDeducible L Γ A) :
    ClassicalConsistent L (insert A.neg Γ) := by
  intro hbot
  apply h
  rw [classicalDeducible_deduction] at hbot
  exact classicalDeducible_mp
    (classicalDeducible_of_provable (cpl_lift_classical (CPLProves.dne A))) hbot

/-- Maximal classically `L`-consistent sets of formulas (`MaxClassicalSet L Atm`). -/
def IsMaxClassicalSet {Atm : Type u} (L : ModalSystem) (S₀ : Set (Form Atm)) : Prop :=
  ClassicalConsistent L S₀ ∧
    ∀ T : Set (Form Atm), S₀ ⊆ T → ClassicalConsistent L T → T = S₀

/-- Definitional expansion of `IsMaxClassicalSet`. -/
lemma isMaxClassicalSet_def {Atm : Type u} (L : ModalSystem) (S₀ : Set (Form Atm)) :
    IsMaxClassicalSet L S₀ =
      (ClassicalConsistent L S₀ ∧
        ∀ T : Set (Form Atm), S₀ ⊆ T → ClassicalConsistent L T → T = S₀) :=
  rfl

/-- Canonical carrier type of maximal classically `L`-consistent sets of formulas. -/
abbrev MaxClassicalSet (L : ModalSystem) (Atm : Type u) : Type u :=
  {S₀ : Set (Form Atm) // IsMaxClassicalSet L S₀}

private lemma chain_finset_subset {Atm : Type u} {c : Set (Set (Form Atm))}
    (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (Δ : Finset (Form Atm))
    (hfin : ∀ B ∈ Δ, ∃ s ∈ c, B ∈ s) :
    ∃ s₀ ∈ c, ∀ B ∈ Δ, B ∈ s₀ := by
  classical
  induction Δ using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
  | @insert B Δ' _ ih =>
    obtain ⟨s₁, hs₁, h₁⟩ := ih fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx)
    obtain ⟨s₂, hs₂, hB₂⟩ := hfin B (Finset.mem_insert_self B Δ')
    rcases hch.total hs₁ hs₂ with h12 | h21
    · refine ⟨s₂, hs₂, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hB₂
      · exact h12 (h₁ x hx')
    · refine ⟨s₁, hs₁, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h21 hB₂
      · exact h₁ x hx'

/-- Lindenbaum lemma for `ClassicalProvable L`: any `L`-consistent set extends to a
`MaxClassicalSet L Atm` via Zorn's lemma (with no countability assumption on `Atm`). -/
theorem exists_maxClassicalSet_superset {Atm : Type u} {L : ModalSystem}
    {Γ : Set (Form Atm)} (hc : ClassicalConsistent L Γ) :
    ∃ S₀ : MaxClassicalSet L Atm, Γ ⊆ S₀.1 := by
  let S : Set (Set (Form Atm)) := {T | ClassicalConsistent L T}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro ⟨Δ, hΔ, hp⟩
    obtain ⟨s₀, hs₀, hsub⟩ :=
      chain_finset_subset hch hne Δ fun B hB ↦ Set.mem_sUnion.mp (hΔ hB)
    exact hcS hs₀ ⟨Δ, fun B hB ↦ hsub B hB, hp⟩
  obtain ⟨S₀, hΓS, hmax⟩ := zorn_subset_nonempty S hchain Γ hc
  exact ⟨⟨S₀, hmax.prop, fun T hST hT ↦ (hmax.eq_of_le hT hST).symm⟩, hΓS⟩

/-- Every maximal classically `L`-consistent set is non-empty. -/
instance instNonemptyMaxClassicalSet {Atm : Type u} {L : ModalSystem} :
    Nonempty (MaxClassicalSet L Atm) :=
  let ⟨S₀, _⟩ := exists_maxClassicalSet_superset (classicalConsistent_empty (Atm := Atm) L)
  ⟨S₀⟩

namespace MaxClassicalSet

section Properties

variable {Atm : Type u} {L : ModalSystem} (w : MaxClassicalSet L Atm)

theorem consistent : ClassicalConsistent L w.1 := w.2.1

theorem mem_of_deducible {A : Form Atm} (h : ClassicalDeducible L w.1 A) : A ∈ w.1 := by
  by_contra hnot
  have hc : ClassicalConsistent L (insert A w.1) := by
    intro hbot
    apply w.consistent
    rw [classicalDeducible_deduction] at hbot
    exact classicalDeducible_mp hbot h
  have heq := w.2.2 (insert A w.1) (Set.subset_insert A w.1) hc
  exact hnot (heq ▸ Set.mem_insert A w.1)

theorem mem_of_provable {A : Form Atm} (h : ClassicalProvable L A) : A ∈ w.1 :=
  w.mem_of_deducible (classicalDeducible_of_provable h)

theorem mem_iff_deducible {A : Form Atm} : A ∈ w.1 ↔ ClassicalDeducible L w.1 A :=
  ⟨classicalDeducible_hyp, w.mem_of_deducible⟩

theorem not_bot_mem : (Form.bot : Form Atm) ∉ w.1 :=
  fun h ↦ w.consistent (classicalDeducible_hyp h)

theorem neg_mem_iff_not_mem {A : Form Atm} : A.neg ∈ w.1 ↔ A ∉ w.1 := by
  constructor
  · intro hneg hmem
    exact w.consistent (classicalDeducible_mp (classicalDeducible_hyp hneg)
      (classicalDeducible_hyp hmem))
  · intro hnot
    exact w.mem_of_deducible (by
      by_contra hn
      have hc := classicalConsistent_insert_neg_of_not_deducible (A := A) fun hA ↦ hnot
        (w.mem_of_deducible hA)
      have heq := w.2.2 (insert A.neg w.1) (Set.subset_insert _ _) hc
      exact hn (classicalDeducible_hyp (heq ▸ Set.mem_insert _ _)))

theorem and_mem_iff {A B : Form Atm} : (A.and B) ∈ w.1 ↔ A ∈ w.1 ∧ B ∈ w.1 := by
  constructor
  · intro h
    exact ⟨w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable (.axC1 A B))
      (classicalDeducible_hyp h)),
      w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable (.axC2 A B))
        (classicalDeducible_hyp h))⟩
  · rintro ⟨hA, hB⟩
    exact w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_mp
      (classicalDeducible_of_provable (.axC3 A B)) (classicalDeducible_hyp hA))
      (classicalDeducible_hyp hB))

theorem or_mem_iff {A B : Form Atm} : (A.or B) ∈ w.1 ↔ A ∈ w.1 ∨ B ∈ w.1 := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hnA : A.neg ∈ w.1 := (w.neg_mem_iff_not_mem).mpr hnone.1
    have hnB : B.neg ∈ w.1 := (w.neg_mem_iff_not_mem).mpr hnone.2
    have hbot : ClassicalDeducible L w.1 .bot :=
      classicalDeducible_mp (classicalDeducible_mp (classicalDeducible_mp
        (classicalDeducible_of_provable (.axD3 A B .bot))
        (classicalDeducible_hyp hnA)) (classicalDeducible_hyp hnB)) (classicalDeducible_hyp h)
    exact w.consistent hbot
  · rintro (hA | hB)
    · exact w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable (.axD1 A B))
        (classicalDeducible_hyp hA))
    · exact w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable (.axD2 A B))
        (classicalDeducible_hyp hB))

theorem imp_mem_iff {A B : Form Atm} : (A.imp B) ∈ w.1 ↔ (A ∈ w.1 → B ∈ w.1) := by
  constructor
  · intro h hA
    exact w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_hyp h)
      (classicalDeducible_hyp hA))
  · intro h
    by_cases hA : A ∈ w.1
    · exact w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable (.axI1 B A))
        (classicalDeducible_hyp (h hA)))
    · have hnA : A.neg ∈ w.1 := (w.neg_mem_iff_not_mem).mpr hA
      have hImp : ClassicalProvable L (A.neg.imp (A.imp B)) :=
        ClassicalProvable.of_ipl (by
          rw [Form.neg_def, ← IPLProves.deduction, ← IPLProves.deduction]
          exact IPLProves.ex_falso (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            (.hyp (Set.mem_insert _ _))) B)
      exact w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable hImp)
        (classicalDeducible_hyp hnA))

end Properties

end MaxClassicalSet

/-- Truth set of `A` in `MaxClassicalSet L Atm`. -/
def classicalTruthSet {Atm : Type u} (L : ModalSystem) (A : Form Atm) :
    Set (MaxClassicalSet L Atm) :=
  {w | A ∈ w.1}

/-- Definitional expansion of `classicalTruthSet`. -/
lemma classicalTruthSet_def {Atm : Type u} (L : ModalSystem) (A : Form Atm) :
    classicalTruthSet L A = {w | A ∈ w.1} := rfl

@[simp, grind =] theorem mem_classicalTruthSet {Atm : Type u} {L : ModalSystem} {A : Form Atm}
    {w : MaxClassicalSet L Atm} : w ∈ classicalTruthSet L A ↔ A ∈ w.1 := Iff.rfl

/-- Canonical classical neighbourhood model for `L : ModalSystem`. -/
def canonicalNeighModel (L : ModalSystem) (Atm : Type u) :
    NeighModel (MaxClassicalSet L Atm) Atm where
  neigh w := {α | ∃ A : Form Atm, .box A ∈ w.1 ∧ α = classicalTruthSet L A}
  val p := {w | .var p ∈ w.1}

@[simp] theorem canonicalNeighModel_neigh_mem {Atm : Type u} {L : ModalSystem}
    {w : MaxClassicalSet L Atm} {α : Set (MaxClassicalSet L Atm)} :
    α ∈ (canonicalNeighModel L Atm).neigh w ↔
      ∃ A : Form Atm, .box A ∈ w.1 ∧ α = classicalTruthSet L A := Iff.rfl

@[simp] theorem canonicalNeighModel_val_mem {Atm : Type u} {L : ModalSystem}
    {p : Atm} {w : MaxClassicalSet L Atm} :
    w ∈ (canonicalNeighModel L Atm).val p ↔ .var p ∈ w.1 := Iff.rfl

private lemma classicalProvable_imp_of_truthSet_subset {Atm : Type u} {L : ModalSystem}
    {A B : Form Atm} (h : classicalTruthSet L A ⊆ classicalTruthSet L B) :
    ClassicalProvable L (A.imp B) := by
  by_contra hnot
  have hc : ClassicalConsistent L {A, B.neg} := by
    rintro ⟨Δ, hΔ, hp⟩
    apply hnot
    have hImp1 : ClassicalProvable L ((A.and B.neg).imp (conjMultiset Δ.val)) := by
      refine ClassicalProvable.of_ipl ?_
      rw [← IPLProves.deduction, conjMultiset_def]
      refine IPLProves.conjList_intro fun C hC ↦ ?_
      have hmem := hΔ (Multiset.mem_toList.mp hC)
      rcases Set.mem_insert_iff.mp hmem with rfl | hB
      · exact .mp ((IPLProves.axC1 C B.neg).mono (Set.subset_insert _ _))
          (.hyp (Set.mem_insert _ _))
      · rw [Set.mem_singleton_iff.mp hB]
        exact .mp ((IPLProves.axC2 A B.neg).mono (Set.subset_insert _ _))
          (.hyp (Set.mem_insert _ _))
    have hBot : ClassicalProvable L ((A.and B.neg).imp .bot) := by
      exact .mp (.mp (ClassicalProvable.of_ipl (by
        rw [← IPLProves.deduction, ← IPLProves.deduction]
        exact IPLProves.imp_trans (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (.hyp (Set.mem_insert _ _)))) hImp1) hp
    have hABnn : ClassicalProvable L (A.imp B.neg.neg) := by
      have hIpl : IPLProves {((A.and B.neg).imp .bot)} (A.imp B.neg.neg) := by
        rw [Form.neg_def B.neg, ← IPLProves.deduction, ← IPLProves.deduction]
        exact .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _)))) (IPLProves.and_intro
            (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            (.hyp (Set.mem_insert _ _)))
      exact ClassicalProvable.liftIPL hIpl fun _ hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]; exact hBot
    exact .mp (.mp (ClassicalProvable.of_ipl (by
      rw [← IPLProves.deduction, ← IPLProves.deduction]
      exact IPLProves.imp_trans (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _)))) hABnn) (cpl_lift_classical (CPLProves.dne B))
  obtain ⟨v, hv⟩ := exists_maxClassicalSet_superset hc
  have hAv : A ∈ v.1 := hv (Set.mem_insert A {B.neg})
  have hnBv : B.neg ∈ v.1 := hv (Set.mem_insert_of_mem A (Set.mem_singleton B.neg))
  exact (v.neg_mem_iff_not_mem.mp hnBv) (h hAv)

private lemma classical_exists_mem_both_of_box_dia {Atm : Type u} {L : ModalSystem}
    (w : MaxClassicalSet L Atm) {A B : Form Atm} (hBox : .box B ∈ w.1) (hDia : .dia A ∈ w.1) :
    ∃ v : MaxClassicalSet L Atm, B ∈ v.1 ∧ A ∈ v.1 := by
  by_contra hnone
  have hneg : ClassicalProvable L (B.and A).neg := by
    have hsub : classicalTruthSet L B ⊆ classicalTruthSet L A.neg := fun v hvB ↦
      (v.neg_mem_iff_not_mem).mpr fun hvA ↦ hnone ⟨v, hvB, hvA⟩
    have hImp := classicalProvable_imp_of_truthSet_subset hsub
    exact ClassicalProvable.liftIPL (IPLProves.and_imp_iff.mpr (.hyp (Set.mem_singleton _)))
      fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hImp
  have hDual := ClassicalProvable.rdualAnd hneg
  exact w.consistent (classicalDeducible_mp (classicalDeducible_of_provable hDual)
    (classicalDeducible_hyp (w.and_mem_iff.mpr ⟨hBox, hDia⟩)))

/-- Truth lemma for `canonicalNeighModel L Atm`. -/
theorem canonicalNeighModel_forces_iff {Atm : Type u} (L : ModalSystem)
    (w : MaxClassicalSet L Atm) (A : Form Atm) :
    (canonicalNeighModel L Atm).Forces w A ↔ A ∈ w.1 := by
  induction A generalizing w with
  | var p => simp
  | bot => simp [w.not_bot_mem]
  | and B C ihB ihC => simp [ihB w, ihC w, w.and_mem_iff]
  | or B C ihB ihC => simp [ihB w, ihC w, w.or_mem_iff]
  | imp B C ihB ihC => simp [ihB w, ihC w, w.imp_mem_iff]
  | box B ihB =>
    constructor
    · rintro ⟨α, ⟨D, hD, rfl⟩, hbox⟩
      have hsub : classicalTruthSet L D ⊆ classicalTruthSet L B :=
        fun v hv ↦ (ihB v).mp (hbox v hv)
      have hImp := ClassicalProvable.monBox (classicalProvable_imp_of_truthSet_subset hsub)
      exact w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable hImp)
        (classicalDeducible_hyp hD))
    · intro hBox
      exact ⟨classicalTruthSet L B, ⟨B, hBox, rfl⟩, fun v hv ↦ (ihB v).mpr hv⟩
  | dia B ihB =>
    constructor
    · intro hDia
      by_contra hnot
      have hnegDia : (Form.dia B).neg ∈ w.1 := w.neg_mem_iff_not_mem.mpr hnot
      have hDual : ClassicalProvable L ((Form.box B.neg).neg.imp (Form.dia B)) :=
        .mp (.axC2 _ _) (ClassicalProvable.axDualDia (L := L) B)
      have hContra : ClassicalProvable L ((Form.dia B).neg.imp (Form.box B.neg).neg.neg) :=
        .mp (ClassicalProvable.of_ipl (by
          rw [← IPLProves.deduction]
          exact IPLProves.contrapos (.hyp (Set.mem_insert _ _)))) hDual
      have hnnBox : (Form.box B.neg).neg.neg ∈ w.1 :=
        w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable hContra)
          (classicalDeducible_hyp hnegDia))
      have hBoxNeg : .box B.neg ∈ w.1 :=
        w.mem_of_deducible (classicalDeducible_mp
          (classicalDeducible_of_provable (cpl_lift_classical (CPLProves.dne _)))
          (classicalDeducible_hyp hnnBox))
      obtain ⟨v, hvNeg, hvB⟩ := hDia (classicalTruthSet L B.neg) ⟨B.neg, hBoxNeg, rfl⟩
      exact (v.neg_mem_iff_not_mem.mp hvNeg) ((ihB v).mp hvB)
    · rintro hDia α ⟨D, hD, rfl⟩
      obtain ⟨v, hvD, hvB⟩ := classical_exists_mem_both_of_box_dia w hD hDia
      exact ⟨v, hvD, (ihB v).mpr hvB⟩

/-- `canonicalNeighModel L Atm` is an `L`-model for every classical modal system `L`. -/
theorem canonicalNeighModel_isFor {Atm : Type u} (L : ModalSystem) :
    (canonicalNeighModel L Atm).IsFor L := by
  refine ⟨fun hN w ↦ ?_, fun hC w α hα β hβ ↦ ?_, fun hP w hmem ↦ ?_,
    fun hD w α hα β hβ ↦ ?_, fun hT w α hα ↦ ?_⟩
  · exact ⟨classicalTruthSet L Form.top, ⟨Form.top, w.mem_of_provable (.axNBox hN), rfl⟩⟩
  · obtain ⟨A, hA, rfl⟩ := hα
    obtain ⟨B, hB, rfl⟩ := hβ
    refine ⟨A.and B, w.mem_of_deducible (classicalDeducible_mp
      (classicalDeducible_of_provable (.axCBox hC A B))
      (classicalDeducible_hyp (w.and_mem_iff.mpr ⟨hA, hB⟩))), ?_⟩
    ext v; simp [v.and_mem_iff]
  · obtain ⟨A, hA, hEmpty⟩ := hmem
    have hsub : classicalTruthSet L A ⊆ classicalTruthSet L .bot := fun v hv ↦ by
      have : v ∈ (∅ : Set (MaxClassicalSet L Atm)) := hEmpty ▸ hv
      exact False.elim this
    have hBoxBot : .box Form.bot ∈ w.1 :=
      w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable
        (.monBox (classicalProvable_imp_of_truthSet_subset hsub))) (classicalDeducible_hyp hA))
    exact (w.neg_mem_iff_not_mem.mp (w.mem_of_provable (.axPBox hP))) hBoxBot
  · obtain ⟨A, hA, rfl⟩ := hα
    obtain ⟨B, hB, rfl⟩ := hβ
    have hDiaA : .dia A ∈ w.1 :=
      w.mem_of_deducible (classicalDeducible_mp (classicalDeducible_of_provable (.axD hD A))
        (classicalDeducible_hyp hA))
    obtain ⟨v, hvB, hvA⟩ := classical_exists_mem_both_of_box_dia w hB hDiaA
    exact ⟨v, hvA, hvB⟩
  · obtain ⟨A, hA, rfl⟩ := hα
    exact w.mem_of_deducible (classicalDeducible_mp
      (classicalDeducible_of_provable (.axTBox hT A)) (classicalDeducible_hyp hA))

/-- Soundness and completeness of classical modal Hilbert systems `ClassicalProvable L` with
respect to classical neighbourhood models (`def:neigh model`, Sec. 2). -/
theorem classicalProvable_iff_valid {Atm : Type u} {L : ModalSystem} {A : Form Atm} :
    ClassicalProvable L A ↔ ClassicalValid L A := by
  constructor
  · intro h W _ M hM
    exact ClassicalProvable.sound hM h
  · intro hvalid
    by_contra hnot
    have hc : ClassicalConsistent L {A.neg} := by
      rintro ⟨Δ, hΔ, hp⟩
      apply hnot
      have hImp : ClassicalProvable L (A.neg.imp (conjMultiset Δ.val)) := by
        refine ClassicalProvable.of_ipl ?_
        rw [← IPLProves.deduction, conjMultiset_def]
        refine IPLProves.conjList_intro fun C hC ↦ ?_
        rw [Set.mem_singleton_iff.mp (hΔ (Multiset.mem_toList.mp hC))]
        exact .hyp (Set.mem_insert _ _)
      have hnn : ClassicalProvable L A.neg.neg := by
        rw [Form.neg_def A.neg]
        exact .mp (.mp (ClassicalProvable.of_ipl (by
          rw [← IPLProves.deduction, ← IPLProves.deduction]
          exact IPLProves.imp_trans (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            (.hyp (Set.mem_insert _ _)))) hImp) hp
      exact .mp (cpl_lift_classical (CPLProves.dne A)) hnn
    obtain ⟨w, hw⟩ := exists_maxClassicalSet_superset hc
    have hForces := hvalid (MaxClassicalSet L Atm) (canonicalNeighModel L Atm)
      (canonicalNeighModel_isFor L) w
    have hA : A ∈ w.1 := (canonicalNeighModel_forces_iff L w A).mp hForces
    exact (w.neg_mem_iff_not_mem.mp (hw (Set.mem_singleton A.neg))) hA

end Papers.arxiv_2210_09937
