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
public import Papers.arxiv_2210_09937.ConstructiveHilbert
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Data.Finset.Basic

/-!
# Constructive Neighbourhood Semantics, Hereditariness, and Soundness

Constructive neighbourhood models (`CNM`) for the fourteen Wijesekera-style constructive modal
logics (`WM` through `WKT`) studied in Tiziano Dalmonte, *Wijesekera-style constructive modal
logics* (`arXiv:2210.09937`, Sec. 4).

## Main declarations

- `Papers.arxiv_2210_09937.CNM`: constructive neighbourhood model `⟨W, ≤, N, V⟩` over a
  preordered world carrier `W` (`[Preorder W]`) and hereditary valuation `V : Atm → UpperSet W`.
- `Papers.arxiv_2210_09937.CNM.Forces`, `Papers.arxiv_2210_09937.CNM.ufor`,
  `Papers.arxiv_2210_09937.CNM.efor`, `Papers.arxiv_2210_09937.CNM.Valid`: intuitionistic
  modal forcing, neighbourhood abbreviations, and model validity.
- `Papers.arxiv_2210_09937.CNM.CondC`, `Papers.arxiv_2210_09937.CNM.CondN`,
  `Papers.arxiv_2210_09937.CNM.CondD`, `Papers.arxiv_2210_09937.CNM.CondP`,
  `Papers.arxiv_2210_09937.CNM.CondT`, `Papers.arxiv_2210_09937.CNM.IsFor`,
  `Papers.arxiv_2210_09937.ConstructiveValid`: frame conditions and constructive validity across
  all nonempty preordered `L`-models.
- `Papers.arxiv_2210_09937.CNM.forces_mono`: hereditary persistence of forcing (`prop:her`).
- `Papers.arxiv_2210_09937.WLProvable.sound`, `Papers.arxiv_2210_09937.WLDeduces.sound`:
  soundness of `WL` theoremhood (`th:soundness`) and deducibility.
- `Papers.arxiv_2210_09937.unitCNM`, `Papers.arxiv_2210_09937.WLProvable.consistent`,
  `Papers.arxiv_2210_09937.not_constructiveValid_em`,
  `Papers.arxiv_2210_09937.not_constructiveValid_dualOr`,
  `Papers.arxiv_2210_09937.not_constructiveValid_cDia`: consistency and concrete separating
  constructive neighbourhood countermodels for excluded middle, disjunctive duality, and `C◇`.

## Source correspondence

- Constructive neighbourhood models (`def:semantics`, Sec. 4): `Papers.arxiv_2210_09937.CNM`,
  `CNM.Forces`, `CNM.ufor`, `CNM.efor`, `CNM.CondC`, `CNM.CondN`, `CNM.CondD`, `CNM.CondP`,
  `CNM.CondT`, `CNM.IsFor`, `CNM.Valid`, `Papers.arxiv_2210_09937.ConstructiveValid`.
- Hereditary property (`prop:her`, Sec. 4): `Papers.arxiv_2210_09937.CNM.forces_mono`.
- Soundness (`th:soundness`, Sec. 4): `Papers.arxiv_2210_09937.WLProvable.sound`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2210_09937

/-! ### Constructive Neighbourhood Models and Forcing -/

/-- A constructive neighbourhood model `⟨W, ≤, N, V⟩` (`def:semantics`) over a preordered world
carrier `W : Type v` (`[Preorder W]`) and variable carrier `Atm : Type u`, with hereditary atomic
valuation `V : Atm → UpperSet W`. Validity theorems quantify over `[Nonempty W]`. -/
@[ext]
structure CNM (W : Type v) [Preorder W] (Atm : Type u) where
  /-- Neighbourhood function `N : W → P(P(W))`. -/
  neigh : W → Set (Set W)
  /-- Hereditary atomic valuation `V : Atm → UpperSet W`. -/
  val : Atm → UpperSet W

namespace CNM

section Forcing

variable {W : Type v} [Preorder W] {Atm : Type u} (M : CNM W Atm)

/-- Constructive forcing relation `M, w ⊩ A` (`def:semantics`), building hereditariness into
both implication and modal clauses. -/
def Forces : W → Form Atm → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .and B C => Forces w B ∧ Forces w C
  | w, .or B C => Forces w B ∨ Forces w C
  | w, .imp B C => ∀ v : W, w ≤ v → Forces v B → Forces v C
  | w, .box B => ∀ v : W, w ≤ v → ∃ α ∈ M.neigh v, ∀ u ∈ α, Forces u B
  | w, .dia B => ∀ v : W, w ≤ v → ∀ α ∈ M.neigh v, ∃ u ∈ α, Forces u B

/-- Universal neighbourhood abbreviation `α ∀⊩ B`: every `u ∈ α` forces `B`. -/
def ufor (α : Set W) (B : Form Atm) : Prop :=
  ∀ u ∈ α, M.Forces u B

/-- Definitional expansion of `CNM.ufor`. -/
lemma ufor_def (α : Set W) (B : Form Atm) : M.ufor α B = ∀ u ∈ α, M.Forces u B := rfl

/-- Existential neighbourhood abbreviation `α ∃⊩ B`: some `u ∈ α` forces `B`. -/
def efor (α : Set W) (B : Form Atm) : Prop :=
  ∃ u ∈ α, M.Forces u B

/-- Definitional expansion of `CNM.efor`. -/
lemma efor_def (α : Set W) (B : Form Atm) : M.efor α B = ∃ u ∈ α, M.Forces u B := rfl

@[simp, grind =] theorem forces_var (w : W) (p : Atm) :
    M.Forces w (.var p) ↔ w ∈ M.val p := Iff.rfl

@[simp] theorem forces_bot (w : W) : ¬ M.Forces w (.bot : Form Atm) := id

@[simp, grind =] theorem forces_and (w : W) (B C : Form Atm) :
    M.Forces w (.and B C) ↔ M.Forces w B ∧ M.Forces w C := Iff.rfl

@[simp, grind =] theorem forces_or (w : W) (B C : Form Atm) :
    M.Forces w (.or B C) ↔ M.Forces w B ∨ M.Forces w C := Iff.rfl

@[simp, grind =] theorem forces_imp (w : W) (B C : Form Atm) :
    M.Forces w (.imp B C) ↔ ∀ v : W, w ≤ v → M.Forces v B → M.Forces v C := Iff.rfl

@[simp, grind =] theorem forces_box (w : W) (B : Form Atm) :
    M.Forces w (.box B) ↔ ∀ v : W, w ≤ v → ∃ α ∈ M.neigh v, ∀ u ∈ α, M.Forces u B := Iff.rfl

@[simp, grind =] theorem forces_dia (w : W) (B : Form Atm) :
    M.Forces w (.dia B) ↔ ∀ v : W, w ≤ v → ∀ α ∈ M.neigh v, ∃ u ∈ α, M.Forces u B := Iff.rfl

@[simp] theorem forces_top (w : W) : M.Forces w (Form.top : Form Atm) := by
  rw [Form.top_def, forces_imp]; exact fun _ _ h ↦ h

@[simp, grind =] theorem forces_neg (w : W) (B : Form Atm) :
    M.Forces w B.neg ↔ ∀ v : W, w ≤ v → ¬ M.Forces v B := by
  rw [Form.neg_def, forces_imp]; rfl

theorem forces_box_iff_ufor (w : W) (B : Form Atm) :
    M.Forces w (.box B) ↔ ∀ v : W, w ≤ v → ∃ α ∈ M.neigh v, M.ufor α B := Iff.rfl

theorem forces_dia_iff_efor (w : W) (B : Form Atm) :
    M.Forces w (.dia B) ↔ ∀ v : W, w ≤ v → ∀ α ∈ M.neigh v, M.efor α B := Iff.rfl

/-- Hereditary property (`prop:her`): if `M, w ⊩ A` and `w ≤ v`, then `M, v ⊩ A`. -/
theorem forces_mono {w v : W} (hle : w ≤ v) {A : Form Atm} (h : M.Forces w A) : M.Forces v A := by
  induction A generalizing w v with
  | var p => exact (M.val p).upper hle h
  | bot => exact h
  | and B C ihB ihC => exact ⟨ihB hle h.1, ihC hle h.2⟩
  | or B C ihB ihC => exact h.elim (fun hB ↦ Or.inl (ihB hle hB)) (fun hC ↦ Or.inr (ihC hle hC))
  | imp B C _ _ => exact fun u hvu hB ↦ h u (hle.trans hvu) hB
  | box B _ => exact fun u hvu ↦ h u (hle.trans hvu)
  | dia B _ => exact fun u hvu ↦ h u (hle.trans hvu)

/-- Model validity `M ⊨ A`: `M, w ⊩ A` for every world `w : W`. -/
def Valid (A : Form Atm) : Prop :=
  ∀ w : W, M.Forces w A

/-- Definitional expansion of `CNM.Valid`. -/
lemma valid_def (A : Form Atm) : M.Valid A = ∀ w : W, M.Forces w A := rfl

@[simp, grind =] theorem valid_iff (A : Form Atm) : M.Valid A ↔ ∀ w : W, M.Forces w A := Iff.rfl

end Forcing

section Conditions

variable {W : Type v} [Preorder W] {Atm : Type u} (M : CNM W Atm)

/-- Condition `(C)`: neighbourhoods are closed under binary intersection. -/
def CondC : Prop :=
  ∀ w : W, ∀ α ∈ M.neigh w, ∀ β ∈ M.neigh w, α ∩ β ∈ M.neigh w

/-- Definitional expansion of `CNM.CondC`. -/
lemma condC_def :
    M.CondC = ∀ w : W, ∀ α ∈ M.neigh w, ∀ β ∈ M.neigh w, α ∩ β ∈ M.neigh w := rfl

/-- Condition `(N)`: every world has at least one neighbourhood. -/
def CondN : Prop :=
  ∀ w : W, (M.neigh w).Nonempty

/-- Definitional expansion of `CNM.CondN`. -/
lemma condN_def : M.CondN = ∀ w : W, (M.neigh w).Nonempty := rfl

/-- Condition `(D)`: any two neighbourhoods at the same world intersect. -/
def CondD : Prop :=
  ∀ w : W, ∀ α ∈ M.neigh w, ∀ β ∈ M.neigh w, (α ∩ β).Nonempty

/-- Definitional expansion of `CNM.CondD`. -/
lemma condD_def :
    M.CondD = ∀ w : W, ∀ α ∈ M.neigh w, ∀ β ∈ M.neigh w, (α ∩ β).Nonempty := rfl

/-- Condition `(P)`: the empty set is never a neighbourhood. -/
def CondP : Prop :=
  ∀ w : W, ∅ ∉ M.neigh w

/-- Definitional expansion of `CNM.CondP`. -/
lemma condP_def : M.CondP = ∀ w : W, ∅ ∉ M.neigh w := rfl

/-- Condition `(T)`: every neighbourhood of `w` contains `w`. -/
def CondT : Prop :=
  ∀ w : W, ∀ α ∈ M.neigh w, w ∈ α

/-- Definitional expansion of `CNM.CondT`. -/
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

/-- `M` is a `WL`-model (`def:semantics`): `M` satisfies `(X)` for every modal axiom `X` of `WL`
(among `C□, N□, T□, D, P◇`). -/
def IsFor (L : ModalSystem) : Prop :=
  (L.hasN = true → M.CondN) ∧
  (L.hasC = true → M.CondC) ∧
  (L.hasDirectP = true → M.CondP) ∧
  (L.hasD = true → M.CondD) ∧
  (L.hasT = true → M.CondT)

/-- Definitional expansion of `CNM.IsFor`. -/
lemma isFor_def (L : ModalSystem) :
    M.IsFor L =
      ((L.hasN = true → M.CondN) ∧
       (L.hasC = true → M.CondC) ∧
       (L.hasDirectP = true → M.CondP) ∧
       (L.hasD = true → M.CondD) ∧
       (L.hasT = true → M.CondT)) := rfl

end Conditions

section IsForProps

variable {W : Type v} [Preorder W] {Atm : Type u} {M : CNM W Atm}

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
  cases L <;> first
    | exact absurd hP (by decide)
    | exact hM.2.2.1 (by decide)
    | exact M.condP_of_condD (hM.2.2.2.1 (by decide))
    | exact M.condP_of_condT (hM.2.2.2.2 (by decide))

theorem IsFor.condT {L : ModalSystem} (hM : M.IsFor L) (hT : L.hasT = true) : M.CondT :=
  hM.2.2.2.2 hT

/-- Antitonicity of `CNM.IsFor` along `L₁ ≤ L₂`. -/
theorem IsFor.mono {L₁ L₂ : ModalSystem} (hle : L₁ ≤ L₂) (hM : M.IsFor L₂) : M.IsFor L₁ := by
  have h := ModalSystem.le_iff.mp hle
  refine ⟨fun hn ↦ hM.condN (h.1 hn), fun hc ↦ hM.condC (h.2.1 hc), fun hp ↦ ?_,
    fun hd ↦ ?_, fun ht ↦ hM.condT (h.2.2.2.2 ht)⟩
  · refine hM.condP (h.2.2.1 ?_)
    cases L₁ <;> first | exact absurd hp (by decide) | decide
  · refine hM.condD (h.2.2.2.1 ?_)
    rw [ModalSystem.hasEffectiveD_def, hd, Bool.true_or]

end IsForProps

end CNM

/-- Constructive neighbourhood validity of `A` in `WL`: `M ⊨ A` for every nonempty preordered
`WL`-model `M : CNM W Atm` with `W : Type u`. -/
def ConstructiveValid {Atm : Type u} (L : ModalSystem) (A : Form Atm) : Prop :=
  ∀ (W : Type u) [Preorder W] [Nonempty W] (M : CNM W Atm), M.IsFor L → M.Valid A

/-- Definitional expansion of `ConstructiveValid`. -/
lemma constructiveValid_def {Atm : Type u} (L : ModalSystem) (A : Form Atm) :
    ConstructiveValid L A =
      ∀ (W : Type u) [Preorder W] [Nonempty W] (M : CNM W Atm), M.IsFor L → M.Valid A := rfl

/-! ### Soundness of Constructive W-Logics -/

/-- Soundness of `WLProvable L` with respect to constructive neighbourhood models (`th:soundness`).
-/
theorem WLProvable.sound {Atm : Type u} {W : Type v} [Preorder W] {L : ModalSystem}
    {M : CNM W Atm} (hM : M.IsFor L) {A : Form Atm} (h : WLProvable L A) :
    M.Valid A := by
  induction h with
  | mp _ _ ih1 ih2 =>
    intro w
    exact ih1 w w le_rfl (ih2 w)
  | axI1 a b =>
    intro w _ _ ha _ _ _
    exact M.forces_mono ‹_› ha
  | axI2 a b c =>
    intro w v1 _ hv1 v2 hv12 hv2 v3 hv23 ha
    exact hv1 v3 (hv12.trans hv23) ha v3 le_rfl (hv2 v3 hv23 ha)
  | axC1 a b => exact fun _ _ _ hab ↦ hab.1
  | axC2 a b => exact fun _ _ _ hab ↦ hab.2
  | axC3 a b => exact fun _ v1 _ ha v2 hv12 hb ↦ ⟨M.forces_mono hv12 ha, hb⟩
  | axD1 a b => exact fun _ _ _ ha ↦ Or.inl ha
  | axD2 a b => exact fun _ _ _ hb ↦ Or.inr hb
  | axD3 a b c =>
    intro w v1 _ hac v2 hv12 hbc v3 hv23 hor
    exact hor.elim (fun ha ↦ hac v3 (hv12.trans hv23) ha) (fun hb ↦ hbc v3 hv23 hb)
  | axEFQ a => exact fun _ _ _ hbot ↦ False.elim hbot
  | axDualAnd a =>
    rintro w v hle ⟨hbox, hdia⟩
    obtain ⟨α, hα, ha⟩ := hbox v le_rfl
    obtain ⟨u, huα, hna⟩ := hdia v le_rfl α hα
    exact hna u le_rfl (ha u huα)
  | monBox _ ih =>
    intro w v _ hbox u hvu
    obtain ⟨α, hα, ha⟩ := hbox u hvu
    exact ⟨α, hα, fun x hx ↦ ih x x le_rfl (ha x hx)⟩
  | monDia _ ih =>
    intro w v _ hdia u hvu α hα
    obtain ⟨x, hxα, ha⟩ := hdia u hvu α hα
    exact ⟨x, hxα, ih x x le_rfl ha⟩
  | axNBox hN =>
    intro w v _
    obtain ⟨α, hα⟩ := hM.condN hN v
    exact ⟨α, hα, fun u _ ↦ M.forces_top u⟩
  | axCBox hC a b =>
    rintro w v _ ⟨ha, hb⟩ u hvu
    obtain ⟨α, hα, hboxA⟩ := ha u hvu
    obtain ⟨β, hβ, hboxB⟩ := hb u hvu
    exact ⟨α ∩ β, hM.condC hC u α hα β hβ, fun x hx ↦ ⟨hboxA x hx.1, hboxB x hx.2⟩⟩
  | axKDia hC a b =>
    intro w v1 _ hbox v2 hv12 hdia v3 hv23 α hα
    obtain ⟨β, hβ, himp⟩ := hbox v3 (hv12.trans hv23)
    have hαβ := hM.condC hC v3 α hα β hβ
    obtain ⟨u, hu, huA⟩ := hdia v3 hv23 (α ∩ β) hαβ
    exact ⟨u, hu.1, himp u hu.2 u le_rfl huA⟩
  | axPDia hP =>
    intro w v _ α hα
    have hP' : L.hasEffectiveP = true := by
      cases L <;> first | exact absurd hP (by decide) | decide
    have hne : α.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦
      hM.condP hP' v (h0 ▸ hα)
    obtain ⟨u, huα⟩ := hne
    exact ⟨u, huα, M.forces_top u⟩
  | axD hD a =>
    intro w v _ hbox u hvu α hα
    obtain ⟨β, hβ, hboxA⟩ := hbox u hvu
    have hD' : L.hasEffectiveD = true := by
      rw [ModalSystem.hasEffectiveD_def, hD, Bool.true_or]
    obtain ⟨x, hxα, hxβ⟩ := hM.condD hD' u α hα β hβ
    exact ⟨x, hxα, hboxA x hxβ⟩
  | axTBox hT a =>
    intro w v _ hbox
    obtain ⟨α, hα, ha⟩ := hbox v le_rfl
    exact ha v (hM.condT hT v α hα)
  | axTDia hT a =>
    intro w v _ ha u hvu α hα
    exact ⟨u, hM.condT hT u α hα, M.forces_mono hvu ha⟩

private lemma forces_conjList {Atm : Type u} {W : Type v} [Preorder W] {M : CNM W Atm}
    {w : W} {l : List (Form Atm)} (hl : ∀ B ∈ l, M.Forces w B) : M.Forces w (conjList l) := by
  induction l with
  | nil => rw [conjList_nil]; exact M.forces_top w
  | cons B tl ih =>
    cases tl with
    | nil =>
      rw [conjList_singleton]
      exact hl B List.mem_cons_self
    | cons C tl' =>
      rw [conjList_cons_cons, CNM.forces_and]
      exact ⟨hl B List.mem_cons_self, ih fun D hD ↦ hl D (List.mem_cons_of_mem B hD)⟩

/-- Soundness of deducibility `WLDeduces L Φ A` over `CNM`s. -/
theorem WLDeduces.sound {Atm : Type u} {W : Type v} [Preorder W] {L : ModalSystem}
    {M : CNM W Atm} (hM : M.IsFor L) {Φ : Set (Form Atm)} {w : W}
    (hw : ∀ B ∈ Φ, M.Forces w B) {A : Form Atm} (h : WLDeduces L Φ A) :
    M.Forces w A := by
  obtain ⟨Γ, hΓ, hp⟩ := h
  refine WLProvable.sound hM hp w w le_rfl ?_
  rw [conjMultiset_def]
  exact forces_conjList fun B hB ↦ hw B (hΓ (Multiset.mem_toList.mp hB))

/-! ### Concrete Consistency and Separating Constructive Countermodels -/

/-- One-world constructive neighbourhood model satisfying all five conditions `(N, C, P, D, T)`.
-/
def unitCNM (Atm : Type u) : CNM Unit Atm where
  neigh _ := {Set.univ}
  val _ := ⟨∅, isUpperSet_empty⟩

@[simp] theorem unitCNM_neigh (Atm : Type u) (w : Unit) :
    (unitCNM Atm).neigh w = {Set.univ} := rfl

@[simp] theorem unitCNM_val (Atm : Type u) (p : Atm) :
    ((unitCNM Atm).val p : Set Unit) = ∅ := rfl

/-- `unitCNM Atm` is a `WL`-model for every constructive modal system `L`. -/
theorem unitCNM_isFor (L : ModalSystem) (Atm : Type u) :
    (unitCNM Atm).IsFor L := by
  refine ⟨fun _ _ ↦ ⟨Set.univ, Set.mem_singleton _⟩, fun _ _ α hα β hβ ↦ ?_,
    fun _ _ hmem ↦ ?_, fun _ _ α hα β hβ ↦ ?_, fun _ _ α hα ↦ ?_⟩
  · rw [unitCNM_neigh, Set.mem_singleton_iff] at hα hβ
    subst hα; subst hβ; simp
  · rw [unitCNM_neigh, Set.mem_singleton_iff] at hmem
    have h0 : (() : Unit) ∈ (∅ : Set Unit) := hmem.symm ▸ Set.mem_univ ()
    exact h0
  · rw [unitCNM_neigh, Set.mem_singleton_iff] at hα hβ
    subst hα; subst hβ; exact ⟨(), Set.mem_univ _, Set.mem_univ _⟩
  · rw [unitCNM_neigh, Set.mem_singleton_iff] at hα
    subst hα; exact Set.mem_univ _

/-- Consistency of `WLProvable L` for all 14 constructive W-logics. -/
theorem WLProvable.consistent {Atm : Type u} (L : ModalSystem) :
    ¬ WLProvable L (.bot : Form Atm) := by
  intro hbot
  exact (unitCNM Atm).forces_bot () (WLProvable.sound (unitCNM_isFor L Atm) hbot ())

/-- Two-world constructive neighbourhood model on `Bool` (`false ≤ true`) where `val p = {true}`,
satisfying all five conditions `(N, C, P, D, T)` and refuting both `p ∨ ¬p` and `□p ∨ ◇¬p`. -/
def twoWorldCNM {Atm : Type u} (p : Atm) [DecidableEq Atm] : CNM Bool Atm where
  neigh
    | false => {Set.univ}
    | true => {{true}}
  val q := if q = p then ⟨{true}, fun a b hle ha ↦ by
    rw [Set.mem_singleton_iff] at ha ⊢
    subst ha
    cases b with
    | false => exact absurd hle (by decide)
    | true => rfl⟩ else ⟨∅, isUpperSet_empty⟩

/-- `twoWorldCNM p` is a `WL`-model for every constructive system `L` (including `WKT`). -/
theorem twoWorldCNM_isFor (L : ModalSystem) {Atm : Type u} (p : Atm) [DecidableEq Atm] :
    (twoWorldCNM p).IsFor L := by
  refine ⟨fun _ w ↦ ?_, fun _ w α hα β hβ ↦ ?_, fun _ w hmem ↦ ?_,
    fun _ w α hα β hβ ↦ ?_, fun _ w α hα ↦ ?_⟩
  · cases w
    · exact ⟨Set.univ, Set.mem_singleton _⟩
    · exact ⟨{true}, Set.mem_singleton _⟩
  · cases w
    · have hα' : α = Set.univ := Set.mem_singleton_iff.mp hα
      have hβ' : β = Set.univ := Set.mem_singleton_iff.mp hβ
      subst hα'; subst hβ'; rw [Set.inter_univ]; exact Set.mem_singleton _
    · have hα' : α = {true} := Set.mem_singleton_iff.mp hα
      have hβ' : β = {true} := Set.mem_singleton_iff.mp hβ
      subst hα'; subst hβ'; rw [Set.inter_self]; exact Set.mem_singleton _
  · cases w
    · have h0 : (∅ : Set Bool) = Set.univ := Set.mem_singleton_iff.mp hmem
      have hf : false ∈ (∅ : Set Bool) := h0.symm ▸ Set.mem_univ false
      exact hf
    · have h0 : (∅ : Set Bool) = {true} := Set.mem_singleton_iff.mp hmem
      have ht : true ∈ (∅ : Set Bool) := h0.symm ▸ Set.mem_singleton true
      exact ht
  · cases w
    · have hα' : α = Set.univ := Set.mem_singleton_iff.mp hα
      have hβ' : β = Set.univ := Set.mem_singleton_iff.mp hβ
      subst hα'; subst hβ'; exact ⟨false, Set.mem_univ _, Set.mem_univ _⟩
    · have hα' : α = {true} := Set.mem_singleton_iff.mp hα
      have hβ' : β = {true} := Set.mem_singleton_iff.mp hβ
      subst hα'; subst hβ'; exact ⟨true, Set.mem_singleton _, Set.mem_singleton _⟩
  · cases w
    · have hα' : α = Set.univ := Set.mem_singleton_iff.mp hα
      subst hα'; exact Set.mem_univ _
    · have hα' : α = {true} := Set.mem_singleton_iff.mp hα
      subst hα'; exact Set.mem_singleton _

private inductive TwoWorld : Type u
  | lo
  | hi
  deriving DecidableEq

private instance : Nonempty (TwoWorld.{u}) := ⟨.lo⟩

private instance : Preorder (TwoWorld.{u}) where
  le a b := match a, b with
    | .lo, _ => True
    | .hi, .hi => True
    | .hi, .lo => False
  le_refl a := by cases a <;> trivial
  le_trans a b c h1 h2 := by cases a <;> cases b <;> cases c <;> simp_all

private noncomputable def twoWorldModel {Atm : Type u} (p : Atm) : CNM (TwoWorld.{u}) Atm := by
  classical
  exact {
    neigh
      | .lo => {Set.univ}
      | .hi => {{.hi}}
    val q := if q = p then ⟨{.hi}, fun a b hle ha ↦ by
      rw [Set.mem_singleton_iff] at ha ⊢
      subst ha
      cases b with
      | lo => exact False.elim hle
      | hi => rfl⟩ else ⟨∅, isUpperSet_empty⟩
  }

private lemma twoWorldModel_isFor (L : ModalSystem) {Atm : Type u} (p : Atm) :
    (twoWorldModel p).IsFor L := by
  refine ⟨fun _ w ↦ ?_, fun _ w α hα β hβ ↦ ?_, fun _ w hmem ↦ ?_,
    fun _ w α hα β hβ ↦ ?_, fun _ w α hα ↦ ?_⟩
  · cases w <;> exact ⟨_, Set.mem_singleton _⟩
  · cases w
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ, Set.inter_univ]
      exact Set.mem_singleton _
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ, Set.inter_self]
      exact Set.mem_singleton _
  · cases w <;> dsimp [twoWorldModel] at hmem <;> rw [Set.mem_singleton_iff] at hmem
    · have h0 : TwoWorld.lo ∈ (∅ : Set TwoWorld) := hmem.symm ▸ Set.mem_univ _
      exact h0
    · have h0 : TwoWorld.hi ∈ (∅ : Set TwoWorld) := hmem.symm ▸ Set.mem_singleton _
      exact h0
  · cases w
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ]
      exact ⟨.lo, Set.mem_univ _, Set.mem_univ _⟩
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ]
      exact ⟨.hi, Set.mem_singleton _, Set.mem_singleton _⟩
  · cases w <;> rw [Set.mem_singleton_iff.mp hα]
    · exact Set.mem_univ _
    · exact Set.mem_singleton _

private lemma twoWorldModel_mem_val {Atm : Type u} (p : Atm) (w : TwoWorld.{u}) :
    w ∈ (twoWorldModel p).val p ↔ w = .hi := by
  classical
  dsimp [twoWorldModel]
  split_ifs with h
  · exact Set.mem_singleton_iff
  · exact absurd rfl h

/-- Excluded middle `p ∨ ¬p` is not constructively valid in any `WL` (even `WKT`). -/
theorem not_constructiveValid_em {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ ConstructiveValid L ((Form.var p).or (Form.var p).neg) := by
  intro hvalid
  have h := hvalid (TwoWorld.{u}) (twoWorldModel p) (twoWorldModel_isFor L p) .lo
  rcases h with hp | hnp
  · exact absurd ((twoWorldModel_mem_val p .lo).mp hp) (by decide)
  · exact hnp .hi trivial ((twoWorldModel_mem_val p .hi).mpr rfl)

/-- Disjunctive duality `□p ∨ ◇¬p` is not constructively valid in any `WL` (even `WKT`). -/
theorem not_constructiveValid_dualOr {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ ConstructiveValid L ((Form.box (.var p)).or (Form.dia (Form.var p).neg)) := by
  intro hvalid
  have h := hvalid (TwoWorld.{u}) (twoWorldModel p) (twoWorldModel_isFor L p) .lo
  rcases h with hbox | hdia
  · obtain ⟨α, hα, hp⟩ := hbox .lo (le_refl _)
    rw [Set.mem_singleton_iff.mp hα] at hp
    exact absurd ((twoWorldModel_mem_val p .lo).mp (hp .lo (Set.mem_univ _))) (by decide)
  · obtain ⟨u, hu, hnp⟩ := hdia .hi trivial {.hi} (Set.mem_singleton _)
    rw [Set.mem_singleton_iff.mp hu] at hnp
    exact hnp .hi (le_refl _) ((twoWorldModel_mem_val p .hi).mpr rfl)

private inductive ThreeWorld : Type u
  | root
  | left
  | right
  deriving DecidableEq

private instance : Nonempty (ThreeWorld.{u}) := ⟨.root⟩

private instance : Preorder (ThreeWorld.{u}) where
  le a b := match a, b with
    | .root, _ => True
    | .left, .left => True
    | .right, .right => True
    | _, _ => False
  le_refl a := by cases a <;> trivial
  le_trans a b c h1 h2 := by cases a <;> cases b <;> cases c <;> simp_all

private noncomputable def threeWorldModel {Atm : Type u} (p q : Atm) :
    CNM (ThreeWorld.{u}) Atm := by
  classical
  exact {
    neigh
      | .root => {Set.univ}
      | .left => {{.left}}
      | .right => {{.right}}
    val r :=
      if r = p then ⟨{.left}, fun a b hle ha ↦ by
        rw [Set.mem_singleton_iff] at ha ⊢
        subst ha
        cases b with
        | left => rfl
        | root | right => exact False.elim hle⟩
      else if r = q then ⟨{.right}, fun a b hle ha ↦ by
        rw [Set.mem_singleton_iff] at ha ⊢
        subst ha
        cases b with
        | right => rfl
        | root | left => exact False.elim hle⟩
      else ⟨∅, isUpperSet_empty⟩
  }

private lemma threeWorldModel_isFor (L : ModalSystem) {Atm : Type u} (p q : Atm) :
    (threeWorldModel p q).IsFor L := by
  refine ⟨fun _ w ↦ ?_, fun _ w α hα β hβ ↦ ?_, fun _ w hmem ↦ ?_,
    fun _ w α hα β hβ ↦ ?_, fun _ w α hα ↦ ?_⟩
  · cases w <;> exact ⟨_, Set.mem_singleton _⟩
  · cases w
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ, Set.inter_univ]
      exact Set.mem_singleton _
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ, Set.inter_self]
      exact Set.mem_singleton _
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ, Set.inter_self]
      exact Set.mem_singleton _
  · cases w <;> dsimp [threeWorldModel] at hmem <;> rw [Set.mem_singleton_iff] at hmem
    · have h0 : ThreeWorld.root ∈ (∅ : Set ThreeWorld) := hmem.symm ▸ Set.mem_univ _
      exact h0
    · have h0 : ThreeWorld.left ∈ (∅ : Set ThreeWorld) := hmem.symm ▸ Set.mem_singleton _
      exact h0
    · have h0 : ThreeWorld.right ∈ (∅ : Set ThreeWorld) := hmem.symm ▸ Set.mem_singleton _
      exact h0
  · cases w
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ]
      exact ⟨.root, Set.mem_univ _, Set.mem_univ _⟩
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ]
      exact ⟨.left, Set.mem_singleton _, Set.mem_singleton _⟩
    · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ]
      exact ⟨.right, Set.mem_singleton _, Set.mem_singleton _⟩
  · cases w <;> rw [Set.mem_singleton_iff.mp hα]
    · exact Set.mem_univ _
    · exact Set.mem_singleton _
    · exact Set.mem_singleton _

private lemma threeWorldModel_mem_p {Atm : Type u} (p q : Atm) (w : ThreeWorld.{u}) :
    w ∈ (threeWorldModel p q).val p ↔ w = .left := by
  classical
  dsimp [threeWorldModel]
  split_ifs with h1 _
  · exact Set.mem_singleton_iff
  · exact absurd rfl h1
  · exact absurd rfl h1

private lemma threeWorldModel_mem_q {Atm : Type u} {p q : Atm} (hpq : p ≠ q) (w : ThreeWorld.{u}) :
    w ∈ (threeWorldModel p q).val q ↔ w = .right := by
  classical
  dsimp [threeWorldModel]
  split_ifs with h1 h2
  · exact absurd h1.symm hpq
  · exact Set.mem_singleton_iff
  · exact absurd rfl h2

/-- `C◇` (`◇(p ∨ q) → ◇p ∨ ◇q`) is not constructively valid in any `WL` when `p ≠ q` (even `WKT`).
-/
theorem not_constructiveValid_cDia {Atm : Type u} (L : ModalSystem) {p q : Atm} (hpq : p ≠ q) :
    ¬ ConstructiveValid L ((Form.dia ((Form.var p).or (.var q))).imp
      ((Form.dia (.var p)).or (Form.dia (.var q)))) := by
  intro hvalid
  have h := hvalid ThreeWorld (threeWorldModel p q) (threeWorldModel_isFor L p q) .root .root
    (le_refl _)
  have hPre : (threeWorldModel p q).Forces .root (.dia ((Form.var p).or (.var q))) := by
    intro v _ α hα
    cases v <;> rw [Set.mem_singleton_iff.mp hα]
    · exact ⟨.left, Set.mem_univ _, Or.inl ((threeWorldModel_mem_p p q .left).mpr rfl)⟩
    · exact ⟨.left, Set.mem_singleton _, Or.inl ((threeWorldModel_mem_p p q .left).mpr rfl)⟩
    · exact ⟨.right, Set.mem_singleton _, Or.inr ((threeWorldModel_mem_q hpq .right).mpr rfl)⟩
  rcases h hPre with hpDia | hqDia
  · obtain ⟨u, hu, hup⟩ := hpDia .right trivial {.right} (Set.mem_singleton _)
    rw [Set.mem_singleton_iff.mp hu] at hup
    exact absurd ((threeWorldModel_mem_p p q .right).mp hup) (by decide)
  · obtain ⟨u, hu, huq⟩ := hqDia .left trivial {.left} (Set.mem_singleton _)
    rw [Set.mem_singleton_iff.mp hu] at huq
    exact absurd ((threeWorldModel_mem_q hpq .left).mp huq) (by decide)

end Papers.arxiv_2210_09937
