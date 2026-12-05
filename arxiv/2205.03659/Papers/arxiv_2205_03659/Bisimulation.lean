module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi and Cosimo Perini Brogi, "Mechanising Gödel-Löb provability logic in HOL Light",
arXiv:2205.03659v2, https://arxiv.org/abs/2205.03659, DOI: 10.1007/s10817-023-09677-z
(Journal of Automated Reasoning 67.3 (2023): 29). Original paper copyright (c) 2022–2023 Marco
Maggesi and Cosimo Perini Brogi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Logic.Modal.Bisimulation
public import Papers.arxiv_2205_03659.Completeness

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Embedding.Set

/-!
# Polymorphic Bisimulation and General Modal Completeness of $\mathbb{GL}$

Polymorphic cross-type bisimulation and general modal completeness from Maggesi and Perini Brogi
(*Mechanising Gödel-Löb provability logic in HOL Light*, `arXiv:2205.03659v2`) under standard
Lean axioms, bridged directly to
`PaperLib.Logic.Modal.Bisimulation` and `PaperLib.Logic.Modal.Correspondence`:
- Polymorphic bisimulation relation (`GLForm.IsBisimulation`) and bisimilarity
  (`GLForm.Bisimilar`) between Kripke models on arbitrary world types `A` and `B`.
- Bridge theorem equating `GLForm.IsBisimulation` with `SetRel.IsBisimulationBetween` on the
  induced subtype frames (`GLForm.isBisimulation_iff_setRel`).
- Bisimulation invariance of forcing (`GLForm.bisimilar_holds`), frame validity
  (`GLForm.bisimilar_holdsIn`), and class-of-frames validity (`GLForm.bisimilar_valid`).
- General modal completeness for any infinite world type `A` (`GLForm.completeness_theorem_gen`),
  its `ℕ`-specialized form (`GLForm.completeness_num`), the full biconditional completeness
  theorems over all irreflexive transitive finite frames (`GLForm.gl_complete_itf`,
  `GLForm.gl_complete_itf_of_infinite`) and transitive Noetherian frames
  (`GLForm.gl_complete_transNT`, `GLForm.gl_complete_transNT_of_infinite`), the canonical
  `SetRel` + `ModalFormula.ValidOnFrame` bridge
  (`GLForm.glProves_iff_validOnFrame_finite_irrefl_trans`), and the finite-set Henkin model
  version (`GLForm.stdSetWorlds`, `GLForm.mem_stdSetWorlds_iff_intrinsic`, `GLForm.stdSetRel`,
  `GLForm.gl_countermodel_finite_sets`).

## Main declarations

- `GLForm.IsBisimulation`, `GLForm.Bisimilar`, `GLForm.isBisimulation_iff_setRel`.
- `GLForm.bisimilar_holds`, `GLForm.bisimilar_holdsIn`, `GLForm.bisimilar_valid`.
- `GLForm.completeness_theorem_gen`, `GLForm.completeness_num`.
- `GLForm.gl_complete_itf`, `GLForm.gl_complete_itf_of_infinite`,
  `GLForm.gl_complete_transNT`, `GLForm.gl_complete_transNT_of_infinite`,
  `GLForm.glProves_iff_validOnFrame_finite_irrefl_trans`.
- `GLForm.stdSetWorlds`, `GLForm.mem_stdSetWorlds_iff_intrinsic`, `GLForm.stdSetRel`,
  `GLForm.isBisimulation_list_to_set`, `GLForm.gl_countermodel_finite_sets`,
  `GLForm.completeness_finite_sets`.

## Source correspondence

- `GL2.tex`, Section 1 (Introduction), Theorem 1:
  `GLForm.gl_complete_itf`, `GLForm.gl_complete_itf_of_infinite`,
  `GLForm.gl_complete_transNT`, `GLForm.glProves_iff_validOnFrame_finite_irrefl_trans`.
- `GL2.tex`, Section 4.4 (Generalizing via bisimulation):
  `GLForm.IsBisimulation` (`BISIMIMULATION`), `GLForm.Bisimilar` (`BISIMILAR`),
  `GLForm.bisimilar_holds` (`BISIMILAR_HOLDS`), `GLForm.bisimilar_holdsIn`
  (`BISIMILAR_HOLDS_IN`), `GLForm.bisimilar_valid` (`BISIMILAR_VALID`),
  `GLForm.completeness_theorem_gen` (`COMPLETENESS_THEOREM_GEN`), `GLForm.stdSetWorlds`
  (`GL_STDWORLDS`), `GLForm.isBisimulation_list_to_set`,
  `GLForm.gl_countermodel_finite_sets` (`GL_COUNTERMODEL_FINITE_SETS`).
- `GL2.tex`, Section 6.2 (Proof search and decision algorithm):
  `GLForm.completeness_num` (`COMPLETENESS_NUM`).
-/

public section

universe u v w

namespace Papers.arxiv_2205_03659.GLForm

/-! ### Polymorphic Bisimulation and Invariance -/

section Bisimulation

variable {A : Type u} {B : Type v}

/-- Polymorphic Kripke bisimulation between subset-based Kripke models `(W₁, R₁, V₁)` on type `A`
and `(W₂, R₂, V₂)` on type `B`. -/
def IsBisimulation (W₁ : Set A) (R₁ : A → A → Prop) (V₁ : String → A → Prop)
    (W₂ : Set B) (R₂ : B → B → Prop) (V₂ : String → B → Prop)
    (Z : A → B → Prop) : Prop :=
  ∀ w₁ w₂, Z w₁ w₂ →
    w₁ ∈ W₁ ∧ w₂ ∈ W₂ ∧
      (∀ a : String, V₁ a w₁ ↔ V₂ a w₂) ∧
      (∀ w₁', R₁ w₁ w₁' → ∃ w₂', w₂' ∈ W₂ ∧ Z w₁' w₂' ∧ R₂ w₂ w₂') ∧
      (∀ w₂', R₂ w₂ w₂' → ∃ w₁', w₁' ∈ W₁ ∧ Z w₁' w₂' ∧ R₁ w₁ w₁')

lemma isBisimulation_def (W₁ : Set A) (R₁ : A → A → Prop) (V₁ : String → A → Prop)
    (W₂ : Set B) (R₂ : B → B → Prop) (V₂ : String → B → Prop) (Z : A → B → Prop) :
    IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z =
      (∀ w₁ w₂, Z w₁ w₂ →
        w₁ ∈ W₁ ∧ w₂ ∈ W₂ ∧
          (∀ a : String, V₁ a w₁ ↔ V₂ a w₂) ∧
          (∀ w₁', R₁ w₁ w₁' → ∃ w₂', w₂' ∈ W₂ ∧ Z w₁' w₂' ∧ R₂ w₂ w₂') ∧
          (∀ w₂', R₂ w₂ w₂' → ∃ w₁', w₁' ∈ W₁ ∧ Z w₁' w₂' ∧ R₁ w₁ w₁')) := by rfl

@[simp, grind =]
theorem isBisimulation_iff {W₁ : Set A} {R₁ : A → A → Prop} {V₁ : String → A → Prop}
    {W₂ : Set B} {R₂ : B → B → Prop} {V₂ : String → B → Prop} {Z : A → B → Prop} :
    IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ↔
      ∀ w₁ w₂, Z w₁ w₂ →
        w₁ ∈ W₁ ∧ w₂ ∈ W₂ ∧
          (∀ a : String, V₁ a w₁ ↔ V₂ a w₂) ∧
          (∀ w₁', R₁ w₁ w₁' → ∃ w₂', w₂' ∈ W₂ ∧ Z w₁' w₂' ∧ R₂ w₂ w₂') ∧
          (∀ w₂', R₂ w₂ w₂' → ∃ w₁', w₁' ∈ W₁ ∧ Z w₁' w₂' ∧ R₁ w₁ w₁') := by rfl

/-- Bridge to `SetRel.IsBisimulationBetween`: when `Z` is supported on `W₁ × W₂`,
`GLForm.IsBisimulation` is equivalent to `SetRel.IsBisimulationBetween` on the subtype Kripke
frames, provided `R₁` and `R₂` map `W₁` and `W₂` into themselves. -/
theorem isBisimulation_iff_setRel {W₁ : Set A} {R₁ : A → A → Prop} {V₁ : String → A → Prop}
    {W₂ : Set B} {R₂ : B → B → Prop} {V₂ : String → B → Prop} {Z : A → B → Prop}
    (hZ : ∀ w₁ w₂, Z w₁ w₂ → w₁ ∈ W₁ ∧ w₂ ∈ W₂)
    (hR₁ : ∀ x y, x ∈ W₁ → R₁ x y → y ∈ W₁) (hR₂ : ∀ x y, x ∈ W₂ → R₂ x y → y ∈ W₂) :
    IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ↔
      SetRel.IsBisimulationBetween
        ({p : W₁ × W₁ | R₁ p.1.1 p.2.1} : SetRel W₁ W₁) (fun s ↦ {w : W₁ | V₁ s w.1})
        ({p : W₂ × W₂ | R₂ p.1.1 p.2.1} : SetRel W₂ W₂) (fun s ↦ {w : W₂ | V₂ s w.1})
        ({p : W₁ × W₂ | Z p.1.1 p.2.1} : SetRel W₁ W₂) := by
  constructor
  · intro hB w₁ w₂ hw
    obtain ⟨_, _, hval, hzig, hzag⟩ := hB w₁.1 w₂.1 hw
    refine ⟨hval, fun w₁' hw₁' ↦ ?_, fun w₂' hw₂' ↦ ?_⟩
    · obtain ⟨w₂', hw₂'W, hZ', hR₂'⟩ := hzig w₁'.1 hw₁'
      exact ⟨⟨w₂', hw₂'W⟩, hR₂', hZ'⟩
    · obtain ⟨w₁', hw₁'W, hZ', hR₁'⟩ := hzag w₂'.1 hw₂'
      exact ⟨⟨w₁', hw₁'W⟩, hR₁', hZ'⟩
  · intro hB w₁ w₂ hw
    obtain ⟨hw₁, hw₂⟩ := hZ w₁ w₂ hw
    refine ⟨hw₁, hw₂, fun a ↦ hB.val_iff (w₁ := ⟨w₁, hw₁⟩) (w₂ := ⟨w₂, hw₂⟩) hw a,
      fun w₁' hw₁' ↦ ?_, fun w₂' hw₂' ↦ ?_⟩
    · have hw₁'W : w₁' ∈ W₁ := hR₁ w₁ w₁' hw₁ hw₁'
      obtain ⟨w₂', hR₂', hZ'⟩ :=
        hB.zig (w₁ := ⟨w₁, hw₁⟩) (w₂ := ⟨w₂, hw₂⟩) (w₁' := ⟨w₁', hw₁'W⟩) hw hw₁'
      exact ⟨w₂'.1, w₂'.2, hZ', hR₂'⟩
    · have hw₂'W : w₂' ∈ W₂ := hR₂ w₂ w₂' hw₂ hw₂'
      obtain ⟨w₁', hR₁', hZ'⟩ :=
        hB.zag (w₁ := ⟨w₁, hw₁⟩) (w₂ := ⟨w₂, hw₂⟩) (w₂' := ⟨w₂', hw₂'W⟩) hw hw₂'
      exact ⟨w₁'.1, w₁'.2, hZ', hR₁'⟩

/-- Two worlds `w₁ : A` and `w₂ : B` are bisimilar if they are related by some bisimulation `Z`
between `(W₁, R₁, V₁)` and `(W₂, R₂, V₂)`. -/
def Bisimilar (W₁ : Set A) (R₁ : A → A → Prop) (V₁ : String → A → Prop)
    (W₂ : Set B) (R₂ : B → B → Prop) (V₂ : String → B → Prop)
    (w₁ : A) (w₂ : B) : Prop :=
  ∃ Z : A → B → Prop, IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ∧ Z w₁ w₂

lemma bisimilar_def (W₁ : Set A) (R₁ : A → A → Prop) (V₁ : String → A → Prop)
    (W₂ : Set B) (R₂ : B → B → Prop) (V₂ : String → B → Prop) (w₁ : A) (w₂ : B) :
    Bisimilar W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ =
      ∃ Z : A → B → Prop, IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ∧ Z w₁ w₂ := by rfl

@[simp, grind =]
theorem bisimilar_iff {W₁ : Set A} {R₁ : A → A → Prop} {V₁ : String → A → Prop}
    {W₂ : Set B} {R₂ : B → B → Prop} {V₂ : String → B → Prop} {w₁ : A} {w₂ : B} :
    Bisimilar W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ ↔
      ∃ Z : A → B → Prop, IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ∧ Z w₁ w₂ := by rfl

/-- Worlds related by a bisimulation belong to their respective frame carriers. -/
theorem Bisimilar.mem {W₁ : Set A} {R₁ : A → A → Prop} {V₁ : String → A → Prop}
    {W₂ : Set B} {R₂ : B → B → Prop} {V₂ : String → B → Prop} {w₁ : A} {w₂ : B}
    (h : Bisimilar W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) : w₁ ∈ W₁ ∧ w₂ ∈ W₂ := by
  obtain ⟨Z, hZ, hw⟩ := h
  exact ⟨(hZ w₁ w₂ hw).1, (hZ w₁ w₂ hw).2.1⟩

/-- Bisimulation invariance of forcing along a bisimulation relation `Z`. -/
theorem IsBisimulation.holds_iff {W₁ : Set A} {R₁ : A → A → Prop} {V₁ : String → A → Prop}
    {W₂ : Set B} {R₂ : B → B → Prop} {V₂ : String → B → Prop} {Z : A → B → Prop}
    (hZ : IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z) {w₁ : A} {w₂ : B} (hw : Z w₁ w₂) (p : GLForm) :
    Holds (W₁, R₁) V₁ p w₁ ↔ Holds (W₂, R₂) V₂ p w₂ := by
  induction p generalizing w₁ w₂ with
  | false => simp
  | true => simp
  | atom a => simp only [holds_atom]; exact (hZ w₁ w₂ hw).2.2.1 a
  | not q ih => simp [ih hw]
  | and q r ihq ihr => simp [ihq hw, ihr hw]
  | or q r ihq ihr => simp [ihq hw, ihr hw]
  | imp q r ihq ihr => simp [ihq hw, ihr hw]
  | iff q r ihq ihr => simp [ihq hw, ihr hw]
  | box q ih =>
    simp only [holds_box]
    constructor
    · intro h u₂ ⟨_, hw₂u₂⟩
      obtain ⟨u₁, hu₁W, hZu, hw₁u₁⟩ := (hZ w₁ w₂ hw).2.2.2.2 u₂ hw₂u₂
      exact (ih hZu).mp (h u₁ ⟨hu₁W, hw₁u₁⟩)
    · intro h u₁ ⟨_, hw₁u₁⟩
      obtain ⟨u₂, hu₂W, hZu, hw₂u₂⟩ := (hZ w₁ w₂ hw).2.2.2.1 u₁ hw₁u₁
      exact (ih hZu).mpr (h u₂ ⟨hu₂W, hw₂u₂⟩)

/-- Bisimulation invariance of forcing: bisimilar worlds satisfy the exact same modal formulas. -/
theorem bisimilar_holds {W₁ : Set A} {R₁ : A → A → Prop} {V₁ : String → A → Prop}
    {W₂ : Set B} {R₂ : B → B → Prop} {V₂ : String → B → Prop} {w₁ : A} {w₂ : B}
    (h : Bisimilar W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ∀ p : GLForm, Holds (W₁, R₁) V₁ p w₁ ↔ Holds (W₂, R₂) V₂ p w₂ := by
  obtain ⟨Z, hZ, hw⟩ := h
  exact hZ.holds_iff hw

/-- Preservation of frame validity under bisimilarity: if every pointed model on `(W₁, R₁)` has a
bisimilar pointed model on `(W₂, R₂)`, then every formula valid in `(W₂, R₂)` is valid in
`(W₁, R₁)`. -/
theorem bisimilar_holdsIn {W₁ : Set A} {R₁ : A → A → Prop} {W₂ : Set B} {R₂ : B → B → Prop}
    (h : ∀ (V₁ : String → A → Prop) (w₁ : A),
      ∃ (V₂ : String → B → Prop) (w₂ : B), Bisimilar W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ∀ p : GLForm, HoldsIn (W₂, R₂) p → HoldsIn (W₁, R₁) p := by
  intro p hp
  rw [holdsIn_iff] at hp ⊢
  intro V₁ w₁ _
  obtain ⟨V₂, w₂, hbis⟩ := h V₁ w₁
  exact (bisimilar_holds hbis p).mpr (hp V₂ w₂ hbis.mem.2)

/-- Preservation of class-of-frames validity under bisimilarity: if every pointed model in class
`L₁` is bisimilar to some pointed model in class `L₂`, then validity in `L₂` implies validity in
`L₁`. -/
theorem bisimilar_valid {L₁ : Set (Set A × (A → A → Prop))}
    {L₂ : Set (Set B × (B → B → Prop))}
    (h : ∀ (W₁ : Set A) (R₁ : A → A → Prop) (V₁ : String → A → Prop) (w₁ : A),
      (W₁, R₁) ∈ L₁ → w₁ ∈ W₁ →
        ∃ (W₂ : Set B) (R₂ : B → B → Prop) (V₂ : String → B → Prop) (w₂ : B),
          (W₂, R₂) ∈ L₂ ∧ Bisimilar W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ∀ p : GLForm, Valid L₂ p → Valid L₁ p := by
  intro p hp
  rw [valid_iff] at hp ⊢
  intro f₁ hf₁
  rw [holdsIn_iff]
  intro V₁ w₁ hw₁
  obtain ⟨W₂, R₂, V₂, w₂, hf₂, hbis⟩ := h f₁.1 f₁.2 V₁ w₁ hf₁ hw₁
  exact (bisimilar_holds hbis p).mpr (holdsIn_iff.mp (hp (W₂, R₂) hf₂) V₂ w₂ hbis.mem.2)

/-! ### Transporting Finite Frames to Infinite Types and General Completeness -/

/-- Transport of an `IsITF` model on `A` into a bisimilar `IsITF` model on any infinite type `B`
via an injection from the finite world set `W₁` into `B`. -/
theorem exists_isITF_bisimilar_of_infinite [Infinite B]
    {W₁ : Set A} {R₁ : A → A → Prop} (hITF : IsITF (W₁, R₁))
    (V₁ : String → A → Prop) {w₁ : A} (hw₁ : w₁ ∈ W₁) :
    ∃ (W₂ : Set B) (R₂ : B → B → Prop) (V₂ : String → B → Prop) (w₂ : B),
      IsITF (W₂, R₂) ∧ Bisimilar W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ := by
  classical
  obtain ⟨hne, hdom, hfin, hirr, htr⟩ := isITF_iff.mp hITF
  have hfinSub : Finite W₁ := hfin.to_subtype
  let instFinW₁ : Fintype W₁ := Fintype.ofFinite W₁
  let eFin : W₁ ≃ Fin (Fintype.card W₁) := Fintype.equivFin W₁
  let embNat : ℕ ↪ B := Infinite.natEmbedding B
  let f : W₁ → B := fun x ↦ embNat (eFin x).1
  have hf_inj : Function.Injective f := fun x y hxy ↦
    eFin.injective (Fin.ext (embNat.injective hxy))
  let W₂ : Set B := Set.range f
  let R₂ : B → B → Prop := fun b₁ b₂ ↦ ∃ (x y : W₁), f x = b₁ ∧ f y = b₂ ∧ R₁ x.1 y.1
  let V₂ : String → B → Prop := fun a b ↦ ∃ (x : W₁), f x = b ∧ V₁ a x.1
  let Z : A → B → Prop := fun a b ↦ ∃ (hx : a ∈ W₁), f ⟨a, hx⟩ = b
  refine ⟨W₂, R₂, V₂, f ⟨w₁, hw₁⟩, isITF_iff.mpr ?_,
    bisimilar_iff.mpr ⟨Z, isBisimulation_iff.mpr ?_, ⟨hw₁, rfl⟩⟩⟩
  · refine ⟨⟨f ⟨w₁, hw₁⟩, ⟨⟨w₁, hw₁⟩, rfl⟩⟩, ?_, Set.finite_range f, ?_, ?_⟩
    · rintro b₁ b₂ ⟨x, y, rfl, rfl, _⟩
      exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    · rintro b _ ⟨x, y, hfx, hfy, hxy⟩
      have heq : x = y := hf_inj (hfx.trans hfy.symm)
      subst heq
      exact hirr x.1 x.2 hxy
    · rintro b₁ b₂ b₃ _ _ _ ⟨x, y, hfx, hfy, hxy⟩ ⟨y', z, hfy', hfz, hyz⟩
      have heq : y = y' := hf_inj (hfy.trans hfy'.symm)
      subst heq
      exact ⟨x, z, hfx, hfz, htr x.1 y.1 z.1 x.2 y.2 z.2 hxy hyz⟩
  · rintro a b ⟨ha, rfl⟩
    refine ⟨ha, ⟨⟨a, ha⟩, rfl⟩, ?_, ?_, ?_⟩
    · intro s
      constructor
      · intro hV; exact ⟨⟨a, ha⟩, rfl, hV⟩
      · rintro ⟨x, hfx, hV⟩
        have hx : x.1 = a := congrArg Subtype.val (hf_inj hfx)
        rwa [← hx]
    · intro a' haa'
      have ha' : a' ∈ W₁ := (hdom a a' haa').2
      exact ⟨f ⟨a', ha'⟩, ⟨⟨a', ha'⟩, rfl⟩, ⟨ha', rfl⟩,
        ⟨⟨a, ha⟩, ⟨a', ha'⟩, rfl, rfl, haa'⟩⟩
    · rintro b' ⟨x, y, hfx, rfl, hxy⟩
      have hx : x = ⟨a, ha⟩ := hf_inj hfx
      subst hx
      exact ⟨y.1, y.2, ⟨y.2, rfl⟩, hxy⟩

/-- General modal completeness over any infinite world type `A`: validity of a formula `p` on all
irreflexive transitive finite frames over `A` implies $\mathbb{GL} \vdash p$. -/
theorem completeness_theorem_gen [Infinite A] {p : GLForm} (hvalid : Valid (itfClass A) p) :
    GLProves p := by
  refine completeness_theorem ?_
  refine bisimilar_valid (L₁ := itfClass (List GLForm)) (L₂ := itfClass A) ?_ p hvalid
  intro W₁ R₁ V₁ w₁ hITF hw₁
  obtain ⟨W₂, R₂, V₂, w₂, hITF₂, hbis⟩ :=
    exists_isITF_bisimilar_of_infinite (B := A) (mem_itfClass_iff.mp hITF) V₁ hw₁
  exact ⟨W₂, R₂, V₂, w₂, mem_itfClass_iff.mpr hITF₂, hbis⟩

/-- Modal completeness over `ℕ`: validity of `p` on all irreflexive transitive finite frames on
`ℕ` implies $\mathbb{GL} \vdash p$. -/
theorem completeness_num {p : GLForm} (hvalid : Valid (itfClass ℕ) p) : GLProves p :=
  completeness_theorem_gen hvalid

/-- Soundness and completeness of $\mathbb{GL}$ with respect to all irreflexive transitive finite
frames across any universe `Type w`: for every formula `p`, $\mathbb{GL} \vdash p$ if and only if
`p` is valid in every irreflexive transitive finite frame. -/
theorem gl_complete_itf (p : GLForm) :
    GLProves p ↔ ∀ (W : Type w), Valid (itfClass W) p :=
  ⟨fun h _ ↦ gl_itf_valid h, fun h ↦ completeness_theorem_gen (h (ULift.{w} ℕ))⟩

/-- Soundness and completeness of $\mathbb{GL}$ with respect to irreflexive transitive finite
frames over a fixed infinite carrier `A`. -/
theorem gl_complete_itf_of_infinite [Infinite A] (p : GLForm) :
    GLProves p ↔ Valid (itfClass A) p :=
  ⟨gl_itf_valid, completeness_theorem_gen⟩

/-- Soundness and completeness of $\mathbb{GL}$ with respect to all transitive Noetherian frames
across any universe `Type w`. -/
theorem gl_complete_transNT (p : GLForm) :
    GLProves p ↔ ∀ (W : Type w), Valid (transNTClass W) p :=
  ⟨fun h _ ↦ gl_transNT_valid h,
    fun h ↦ completeness_theorem_gen (valid_itfClass_of_valid_transNTClass (h (ULift.{w} ℕ)))⟩

/-- Soundness and completeness of $\mathbb{GL}$ with respect to transitive Noetherian frames over
a fixed infinite carrier `A`. -/
theorem gl_complete_transNT_of_infinite [Infinite A] (p : GLForm) :
    GLProves p ↔ Valid (transNTClass A) p :=
  ⟨gl_transNT_valid, fun h ↦ completeness_theorem_gen (valid_itfClass_of_valid_transNTClass h)⟩

private lemma holds_univ_iff_satisfies {W : Type w} (R : SetRel W W)
    (V : String → Set W) (q : GLForm) (w : W) :
    Holds (Set.univ, fun x y ↦ (x, y) ∈ R) (fun s x ↦ x ∈ V s) q w ↔
      q.toModalFormula.Satisfies R V w := by
  induction q generalizing w with
  | false | true | atom _ => simp
  | not q ih => simp [ih w]
  | and q₁ q₂ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | or q₁ q₂ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | imp q₁ q₂ ih₁ ih₂ =>
    simp only [holds_imp, toModalFormula_imp, ModalFormula.satisfies_or,
      ModalFormula.satisfies_neg, ← ih₁ w, ← ih₂ w, imp_iff_not_or]
  | iff q₁ q₂ ih₁ ih₂ =>
    simp only [holds_iff, toModalFormula_iff, ModalFormula.satisfies_and,
      ModalFormula.satisfies_or, ModalFormula.satisfies_neg, ← ih₁ w, ← ih₂ w]
    tauto
  | box q ih => simp [holds_box, toModalFormula_box, ModalFormula.satisfies_box, ih]

/-- Canonical `SetRel` / `ModalFormula.ValidOnFrame` completeness characterization: for every
formula `p`, $\mathbb{GL} \vdash p$ if and only if `p.toModalFormula` is valid on every finite
irreflexive transitive relation `R : SetRel W W`. -/
theorem glProves_iff_validOnFrame_finite_irrefl_trans (p : GLForm) :
    GLProves p ↔
      ∀ (W : Type w) [Finite W] (R : SetRel W W) [R.IsIrrefl] [R.IsTrans],
        p.toModalFormula.ValidOnFrame R := by
  rw [gl_complete_itf.{w}]
  constructor
  · intro h W _ R _ _
    by_cases hne : Nonempty W
    · obtain ⟨w₀⟩ := hne
      let f : Set W × (W → W → Prop) := (Set.univ, fun x y ↦ (x, y) ∈ R)
      have hf : f ∈ itfClass W := by
        rw [mem_itfClass_iff, isITF_iff]
        exact ⟨⟨w₀, trivial⟩, fun _ _ _ ↦ ⟨trivial, trivial⟩, Set.finite_univ,
          fun x _ ↦ R.irrefl x, fun _ _ _ _ _ _ h₁ h₂ ↦ R.trans h₁ h₂⟩
      rw [ModalFormula.validOnFrame_iff]
      intro V w
      exact (holds_univ_iff_satisfies R V p w).mp
        (holdsIn_iff.mp (valid_iff.mp (h W) f hf) (fun s x ↦ x ∈ V s) w trivial)
    · rw [not_nonempty_iff] at hne
      rw [ModalFormula.validOnFrame_iff]
      exact fun _ w ↦ hne.elim w
  · intro h W
    rw [valid_iff]
    intro f hf
    obtain ⟨_, _, hfin, hirr, htr⟩ := isITF_iff.mp (mem_itfClass_iff.mp hf)
    have hfinSub : Finite f.1 := hfin.to_subtype
    let Rsub : SetRel f.1 f.1 := {q : f.1 × f.1 | f.2 q.1.1 q.2.1}
    have hIrrefl : Rsub.IsIrrefl := ⟨fun x hx ↦ hirr x.1 x.2 hx⟩
    have hTrans : Rsub.IsTrans := ⟨fun x y z hxy hyz ↦ htr x.1 y.1 z.1 x.2 y.2 z.2 hxy hyz⟩
    exact (holdsIn_iff_validOnFrame_toModalFormula f.1 f.2 p).mpr (h f.1 Rsub)

/-! ### Finite-Set Henkin Countermodel -/

/-- Set of worlds of the finite-set Henkin model: finite sets of subsentences of `p` arising as
the underlying sets of maximal consistent subsentence lists. -/
def stdSetWorlds (p : GLForm) : Set (Set GLForm) :=
  {s : Set GLForm | ∃ w ∈ standardWorlds p, {q | q ∈ w} = s}

lemma stdSetWorlds_def (p : GLForm) :
    stdSetWorlds p = {s : Set GLForm | ∃ w ∈ standardWorlds p, {q | q ∈ w} = s} := by rfl

@[simp, grind =]
theorem mem_stdSetWorlds_iff {p : GLForm} {s : Set GLForm} :
    s ∈ stdSetWorlds p ↔ ∃ w ∈ standardWorlds p, {q | q ∈ w} = s := by rfl

/-- Intrinsic set-theoretic characterization of `stdSetWorlds p`: a set `s : Set GLForm` belongs
to `stdSetWorlds p` iff `s` is finite, consists of subsentences of `p`, contains `q` or `¬ q` for
every subformula `q` of `p`, and every finite list drawn from `s` is $\mathbb{GL}$-consistent. -/
theorem mem_stdSetWorlds_iff_intrinsic {p : GLForm} {s : Set GLForm} :
    s ∈ stdSetWorlds p ↔
      s.Finite ∧
        (∀ q ∈ s, IsSubsentence q p) ∧
        (∀ q, IsSubformula q p → q ∈ s ∨ .not q ∈ s) ∧
        (∀ l : List GLForm, (∀ q ∈ l, q ∈ s) → Consistent l) := by
  rw [mem_stdSetWorlds_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hwmc, hwsub⟩ := mem_standardWorlds_iff.mp hw
    obtain ⟨hwcons, _, hwmax⟩ := maximalConsistent_iff.mp hwmc
    exact ⟨w.finite_toSet, hwsub, hwmax, fun l hl ↦ hwcons.of_subset hl⟩
  · rintro ⟨hfin, hsub, hmax, hcons⟩
    let w : List GLForm := hfin.toFinset.toList
    have hmem_w : ∀ q, q ∈ w ↔ q ∈ s := fun q ↦ by
      simp [w, Set.Finite.mem_toFinset]
    have hnd : w.Nodup := Finset.nodup_toList _
    have hw_in : w ∈ standardWorlds p := by
      rw [mem_standardWorlds_iff, maximalConsistent_iff]
      exact ⟨⟨hcons w fun q hq ↦ (hmem_w q).mp hq, hnd,
        fun q hq ↦ (hmax q hq).imp (hmem_w q).mpr (hmem_w (.not q)).mpr⟩,
        fun q hq ↦ hsub q ((hmem_w q).mp hq)⟩
    refine ⟨w, hw_in, ?_⟩
    ext q
    exact hmem_w q

/-- Every world in `stdSetWorlds p` is a finite set of subsentences of `p`. -/
theorem finite_of_mem_stdSetWorlds {p : GLForm} {s : Set GLForm} (hs : s ∈ stdSetWorlds p) :
    s.Finite ∧ ∀ q ∈ s, IsSubsentence q p := by
  obtain ⟨hfin, hsub, _, _⟩ := mem_stdSetWorlds_iff_intrinsic.mp hs
  exact ⟨hfin, hsub⟩

/-- Standard accessibility relation on `stdSetWorlds p`: `s₁` accesses `s₂` iff both lie in
`stdSetWorlds p`, every $\Box B \in s₁$ yields $\Box B \in s₂$ and $B \in s₂$, and some
$\Box E \in s₂$ satisfies $\neg \Box E \in s₁$. -/
def stdSetRel (p : GLForm) (s₁ s₂ : Set GLForm) : Prop :=
  s₁ ∈ stdSetWorlds p ∧
    s₂ ∈ stdSetWorlds p ∧
    (∀ B, .box B ∈ s₁ → .box B ∈ s₂ ∧ B ∈ s₂) ∧
    (∃ E, .box E ∈ s₂ ∧ .not (.box E) ∈ s₁)

lemma stdSetRel_def (p : GLForm) (s₁ s₂ : Set GLForm) :
    stdSetRel p s₁ s₂ =
      (s₁ ∈ stdSetWorlds p ∧
        s₂ ∈ stdSetWorlds p ∧
        (∀ B, .box B ∈ s₁ → .box B ∈ s₂ ∧ B ∈ s₂) ∧
        (∃ E, .box E ∈ s₂ ∧ .not (.box E) ∈ s₁)) := by rfl

@[simp, grind =]
theorem stdSetRel_iff {p : GLForm} {s₁ s₂ : Set GLForm} :
    stdSetRel p s₁ s₂ ↔
      s₁ ∈ stdSetWorlds p ∧
        s₂ ∈ stdSetWorlds p ∧
        (∀ B, .box B ∈ s₁ → .box B ∈ s₂ ∧ B ∈ s₂) ∧
        (∃ E, .box E ∈ s₂ ∧ .not (.box E) ∈ s₁) := by rfl

/-- Standard atomic valuation on `stdSetWorlds p`. -/
def stdSetVal (p : GLForm) (a : String) (s : Set GLForm) : Prop :=
  .atom a ∈ s ∧ IsSubformula (.atom a) p

lemma stdSetVal_def (p : GLForm) (a : String) (s : Set GLForm) :
    stdSetVal p a s = (.atom a ∈ s ∧ IsSubformula (.atom a) p) := by rfl

@[simp, grind =]
theorem stdSetVal_iff {p : GLForm} {a : String} {s : Set GLForm} :
    stdSetVal p a s ↔ .atom a ∈ s ∧ IsSubformula (.atom a) p := by rfl

/-- The list-to-set correspondence `fun w₁ w₂ ↦ w₁ ∈ standardWorlds p ∧ w₂ ∈ stdSetWorlds p ∧
{q | q ∈ w₁} = w₂` is a bisimulation between the standard list model and the standard finite-set
model. -/
theorem isBisimulation_list_to_set (p : GLForm) :
    IsBisimulation
      (standardWorlds p) (StandardRel p) (standardVal p)
      (stdSetWorlds p) (stdSetRel p) (stdSetVal p)
      (fun w₁ w₂ ↦ w₁ ∈ standardWorlds p ∧ w₂ ∈ stdSetWorlds p ∧ {q | q ∈ w₁} = w₂) := by
  rw [isBisimulation_iff]
  rintro w₁ w₂ ⟨hw₁, hw₂, rfl⟩
  refine ⟨hw₁, hw₂, ?_, ?_, ?_⟩
  · intro a
    simp only [standardVal_iff, stdSetVal_iff, Set.mem_ofPred_eq]
  · intro w₁' hrel
    have hrel' := standardRel_iff.mp hrel
    have hw₁' : w₁' ∈ standardWorlds p := mem_standardWorlds_iff.mpr ⟨hrel'.2.2.1, hrel'.2.2.2.1⟩
    have hs' : {q | q ∈ w₁'} ∈ stdSetWorlds p := mem_stdSetWorlds_iff.mpr ⟨w₁', hw₁', rfl⟩
    refine ⟨{q | q ∈ w₁'}, hs', ⟨hw₁', hs', rfl⟩, stdSetRel_iff.mpr ?_⟩
    exact ⟨hw₂, hs', hrel'.2.2.2.2.1, hrel'.2.2.2.2.2⟩
  · intro w₂' hrel
    have hrel' := stdSetRel_iff.mp hrel
    obtain ⟨w₁', hw₁', rfl⟩ := mem_stdSetWorlds_iff.mp hrel'.2.1
    obtain ⟨hw₁mc, hw₁sub⟩ := mem_standardWorlds_iff.mp hw₁
    obtain ⟨hw₁'mc, hw₁'sub⟩ := mem_standardWorlds_iff.mp hw₁'
    refine ⟨w₁', hw₁', ⟨hw₁', hrel'.2.1, rfl⟩, standardRel_iff.mpr ?_⟩
    exact ⟨hw₁mc, hw₁sub, hw₁'mc, hw₁'sub, hrel'.2.2.1, hrel'.2.2.2⟩

/-- For any unprovable formula `p`, the finite-set standard frame `(stdSetWorlds p, stdSetRel p)`
belongs to `IsITF`. -/
theorem isITF_stdSetWorlds {p : GLForm} (hp : ¬ GLProves p) :
    IsITF (stdSetWorlds p, stdSetRel p) := by
  rw [isITF_iff]
  obtain ⟨M, hMmc, _, hMsub⟩ := nonempty_maximalConsistent hp
  have hM : M ∈ standardWorlds p := mem_standardWorlds_iff.mpr ⟨hMmc, hMsub⟩
  refine ⟨⟨{q | q ∈ M}, mem_stdSetWorlds_iff.mpr ⟨M, hM, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro s₁ s₂ hrel
    have hrel' := stdSetRel_iff.mp hrel
    exact ⟨hrel'.1, hrel'.2.1⟩
  · have hImg : stdSetWorlds p = (fun w : List GLForm ↦ {q | q ∈ w}) '' standardWorlds p := by
      ext s; simp
    rw [hImg]
    exact (finite_standardWorlds p).image _
  · intro s _ hss
    have hss' := stdSetRel_iff.mp hss
    obtain ⟨w, hw, rfl⟩ := mem_stdSetWorlds_iff.mp hss'.1
    obtain ⟨hwmc, _⟩ := mem_standardWorlds_iff.mp hw
    obtain ⟨E, hboxE, hnboxE⟩ := hss'.2.2.2
    exact consistent_nc (maximalConsistent_iff.mp hwmc).1 hboxE hnboxE
  · intro s₁ s₂ s₃ _ _ _ h12 h23
    have h12' := stdSetRel_iff.mp h12
    have h23' := stdSetRel_iff.mp h23
    refine stdSetRel_iff.mpr ⟨h12'.1, h23'.2.1,
      fun B hB ↦ h23'.2.2.1 B (h12'.2.2.1 B hB).1, ?_⟩
    obtain ⟨E, hE2, hnE1⟩ := h12'.2.2.2
    exact ⟨E, (h23'.2.2.1 E hE2).1, hnE1⟩

/-- Finite-set countermodel completeness: if $\mathbb{GL} \nvdash p$, then
`(stdSetWorlds p, stdSetRel p, stdSetVal p)` is an `IsITF` model whose worlds are finite sets of
subsentences of `p`, containing a world falsifying `p`. -/
theorem gl_countermodel_finite_sets {p : GLForm} (hp : ¬ GLProves p) :
    IsITF (stdSetWorlds p, stdSetRel p) ∧
      (∀ s ∈ stdSetWorlds p, s.Finite) ∧
      ∃ s ∈ stdSetWorlds p, ¬ Holds (stdSetWorlds p, stdSetRel p) (stdSetVal p) p s := by
  obtain ⟨M, hMmc, hMnotp, hMsub⟩ := nonempty_maximalConsistent hp
  have hM : M ∈ standardWorlds p := mem_standardWorlds_iff.mpr ⟨hMmc, hMsub⟩
  have hmod : StandardModel p (standardWorlds p, StandardRel p) (standardVal p) :=
    standardModel_standardRel hp
  have hnotHoldsList : ¬ Holds (standardWorlds p, StandardRel p) (standardVal p) p M := by
    intro hholds
    have hpM : p ∈ M := (gl_truth_lemma hmod (isSubformula_refl p) M hM).mpr hholds
    exact consistent_nc (maximalConsistent_iff.mp hMmc).1 hpM hMnotp
  let s : Set GLForm := {q | q ∈ M}
  have hs : s ∈ stdSetWorlds p := mem_stdSetWorlds_iff.mpr ⟨M, hM, rfl⟩
  have hbis := isBisimulation_list_to_set p
  have hiff := hbis.holds_iff (w₁ := M) (w₂ := s) ⟨hM, hs, rfl⟩ p
  exact ⟨isITF_stdSetWorlds hp, fun t ht ↦ (finite_of_mem_stdSetWorlds ht).1,
    ⟨s, hs, fun hhs ↦ hnotHoldsList (hiff.mpr hhs)⟩⟩

/-- Traditional finite-set modal completeness corollary: if `p` is valid in all `IsITF` frames
whose worlds are sets of formulas, then $\mathbb{GL} \vdash p$. -/
theorem completeness_finite_sets {p : GLForm} (hvalid : Valid (itfClass (Set GLForm)) p) :
    GLProves p := by
  by_contra hp
  obtain ⟨hITF, _, s, hs, hnot⟩ := gl_countermodel_finite_sets hp
  exact hnot (holdsIn_iff.mp (valid_iff.mp hvalid _ (mem_itfClass_iff.mpr hITF))
    (stdSetVal p) s hs)

end Bisimulation

end Papers.arxiv_2205_03659.GLForm
