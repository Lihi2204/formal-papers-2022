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
public import Papers.arxiv_2210_09937.ConstructiveHilbert

import Papers.arxiv_2210_09937.Propositional
import Mathlib.Data.Multiset.ZeroCons

/-!
# Constructive Single-Succedent Sequent Calculi and Weakening

Single-succedent G3-style sequent calculi `WSeqDeriv` for the fourteen constructive W-logics
(`WM` through `WKT`) studied in Tiziano Dalmonte, *Wijesekera-style constructive modal logics*
(`arXiv:2210.09937`, Sec. 3, Fig. 4), together with derivation height and height-preserving left
and right weakening (`hp_Lwk`, `hp_Rwk`). Note that the non-normal rules `M_Box^i` and `M_Dia^i`
omit the side context `Γ` from their premiss (`A ⇒ B`), repairing the context-carrying premiss in
Fig. 4 (`README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2210_09937.WSeqDeriv`, `Papers.arxiv_2210_09937.WSeqDeriv.height`,
  `Papers.arxiv_2210_09937.WSeqProvable`, `Papers.arxiv_2210_09937.WSeqProvableH`:
  single-succedent sequent derivations, height, and provability for all 14 constructive W-logics.
- `Papers.arxiv_2210_09937.WSeqDeriv.hp_Lwk`, `Papers.arxiv_2210_09937.WSeqDeriv.hp_Rwk`,
  `Papers.arxiv_2210_09937.WSeqDeriv.hp_LwkH`, `Papers.arxiv_2210_09937.WSeqDeriv.hp_RwkH`,
  `Papers.arxiv_2210_09937.WSeqDeriv.hp_Lwk_add`: height-preserving left and right weakening.

## Source correspondence

- Single-succedent sequent calculi `G_{WL}` (Sec. 3, Fig. 4):
  `Papers.arxiv_2210_09937.WSeqDeriv`, `Papers.arxiv_2210_09937.WSeqProvable`.
- Height-preserving admissibility of weakening (`prop:adm str rules`, Sec. 3.1):
  `WSeqDeriv.hp_Lwk`, `WSeqDeriv.hp_Rwk`, `WSeqDeriv.hp_LwkH`, `WSeqDeriv.hp_RwkH`.

## Formalization Notes

Uses repaired context-free premisses `{A} ⇒ B` in `mBox` (`M_Box^i`) and `mDia` (`M_Dia^i`); see
`README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Single-Succedent Sequent Derivations `G_{WL}` -/

/-- Constructive single-succedent G3-style sequent derivation `G_{WL} ⊢ Γ ⇒ Δ` (Fig. 4, with
repaired `M_Box^i` / `M_Dia^i` premisses `{A} ⇒ B`). Lives in `Type u` for explicit height. -/
inductive WSeqDeriv {Atm : Type u} (L : ModalSystem) :
    Multiset (Form Atm) → Option (Form Atm) → Type u where
  | init (Γ : Multiset (Form Atm)) (p : Atm) :
      WSeqDeriv L (.var p ::ₘ Γ) (some (.var p))
  | botL (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
      WSeqDeriv L (.bot ::ₘ Γ) Δ
  | impL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm} :
      WSeqDeriv L (A.imp B ::ₘ Γ) (some A) → WSeqDeriv L (B ::ₘ Γ) Δ →
      WSeqDeriv L (A.imp B ::ₘ Γ) Δ
  | impR {Γ : Multiset (Form Atm)} {A B : Form Atm} :
      WSeqDeriv L (A ::ₘ Γ) (some B) → WSeqDeriv L Γ (some (A.imp B))
  | andR {Γ : Multiset (Form Atm)} {A B : Form Atm} :
      WSeqDeriv L Γ (some A) → WSeqDeriv L Γ (some B) → WSeqDeriv L Γ (some (A.and B))
  | andL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm} :
      WSeqDeriv L (A ::ₘ B ::ₘ Γ) Δ → WSeqDeriv L (A.and B ::ₘ Γ) Δ
  | orR₁ {Γ : Multiset (Form Atm)} {A B : Form Atm} :
      WSeqDeriv L Γ (some A) → WSeqDeriv L Γ (some (A.or B))
  | orR₂ {Γ : Multiset (Form Atm)} {A B : Form Atm} :
      WSeqDeriv L Γ (some B) → WSeqDeriv L Γ (some (A.or B))
  | orL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm} :
      WSeqDeriv L (A ::ₘ Γ) Δ → WSeqDeriv L (B ::ₘ Γ) Δ → WSeqDeriv L (A.or B ::ₘ Γ) Δ
  | mBox (hnc : L.hasC = false) (Γ' : Multiset (Form Atm)) {A B : Form Atm} :
      WSeqDeriv L {A} (some B) → WSeqDeriv L (.box A ::ₘ Γ') (some (.box B))
  | mDia (hnc : L.hasC = false) (Γ' : Multiset (Form Atm)) {A B : Form Atm} :
      WSeqDeriv L {A} (some B) → WSeqDeriv L (.dia A ::ₘ Γ') (some (.dia B))
  | dualAndM (hnc : L.hasC = false) (Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm))
      {A B : Form Atm} :
      WSeqDeriv L {A, B} none → WSeqDeriv L (.box A ::ₘ .dia B ::ₘ Γ') Δ
  | cBox (hc : L.hasC = true) (hnn : L.hasN = false) (Γ Γ' : Multiset (Form Atm))
      {A B : Form Atm} :
      WSeqDeriv L (A ::ₘ Γ) (some B) →
      WSeqDeriv L (.box A ::ₘ (boxMultiset Γ + Γ')) (some (.box B))
  | cDia (hc : L.hasC = true) (hnn : L.hasN = false) (Γ Γ' : Multiset (Form Atm))
      {A B : Form Atm} :
      WSeqDeriv L (A ::ₘ Γ) (some B) →
      WSeqDeriv L (.dia A ::ₘ (boxMultiset Γ + Γ')) (some (.dia B))
  | dualAndC (hc : L.hasC = true) (hnn : L.hasN = false) (Γ Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) {A B : Form Atm} :
      WSeqDeriv L (A ::ₘ B ::ₘ Γ) none →
      WSeqDeriv L (.box A ::ₘ .dia B ::ₘ (boxMultiset Γ + Γ')) Δ
  | kBox (hc : L.hasC = true) (hn : L.hasN = true) (Γ Γ' : Multiset (Form Atm)) {A : Form Atm} :
      WSeqDeriv L Γ (some A) → WSeqDeriv L (boxMultiset Γ + Γ') (some (.box A))
  | kDia (hc : L.hasC = true) (hn : L.hasN = true) (Γ Γ' : Multiset (Form Atm))
      {A B : Form Atm} :
      WSeqDeriv L (A ::ₘ Γ) (some B) →
      WSeqDeriv L (.dia A ::ₘ (boxMultiset Γ + Γ')) (some (.dia B))
  | dualAndK (hc : L.hasC = true) (hn : L.hasN = true) (Γ Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) {A : Form Atm} :
      WSeqDeriv L (A ::ₘ Γ) none →
      WSeqDeriv L (.dia A ::ₘ (boxMultiset Γ + Γ')) Δ
  | nBox (hnc : L.hasC = false) (hn : L.hasN = true) (Γ' : Multiset (Form Atm)) {A : Form Atm} :
      WSeqDeriv L 0 (some A) → WSeqDeriv L Γ' (some (.box A))
  | nDia (hnc : L.hasC = false) (hn : L.hasN = true) (Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) {A : Form Atm} :
      WSeqDeriv L {A} none → WSeqDeriv L (.dia A ::ₘ Γ') Δ
  | pBox (hp : L.hasRuleP = true) (Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm))
      {A : Form Atm} :
      WSeqDeriv L {A} none → WSeqDeriv L (.box A ::ₘ Γ') Δ
  | pDia (hp : L.hasRuleP = true) (Γ' : Multiset (Form Atm)) {A : Form Atm} :
      WSeqDeriv L 0 (some A) → WSeqDeriv L Γ' (some (.dia A))
  | dRule (hnc : L.hasC = false) (hd : L.hasD = true) (Γ' : Multiset (Form Atm))
      {A B : Form Atm} :
      WSeqDeriv L {A} (some B) → WSeqDeriv L (.box A ::ₘ Γ') (some (.dia B))
  | dBox (hnc : L.hasC = false) (hd : L.hasD = true) (Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) {A B : Form Atm} :
      WSeqDeriv L {A, B} none → WSeqDeriv L (.box A ::ₘ .box B ::ₘ Γ') Δ
  | cdRule (hc : L.hasC = true) (hd : L.hasD = true) (Γ Γ' : Multiset (Form Atm)) {A : Form Atm} :
      WSeqDeriv L Γ (some A) → WSeqDeriv L (boxMultiset Γ + Γ') (some (.dia A))
  | cdBox (hc : L.hasC = true) (hd : L.hasD = true) (Γ Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) :
      WSeqDeriv L Γ none → WSeqDeriv L (boxMultiset Γ + Γ') Δ
  | tBox (ht : L.hasT = true) (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) {A : Form Atm} :
      WSeqDeriv L (.box A ::ₘ A ::ₘ Γ) Δ → WSeqDeriv L (.box A ::ₘ Γ) Δ
  | tDia (ht : L.hasT = true) (Γ : Multiset (Form Atm)) {A : Form Atm} :
      WSeqDeriv L Γ (some A) → WSeqDeriv L Γ (some (.dia A))

/-- Constructive single-succedent sequent provability `G_{WL} ⊢ Γ ⇒ Δ`. -/
@[expose] def WSeqProvable {Atm : Type u} (L : ModalSystem) (Γ : Multiset (Form Atm))
    (Δ : Option (Form Atm)) : Prop :=
  Nonempty (WSeqDeriv L Γ Δ)

/-- Definitional expansion of `WSeqProvable`. -/
lemma wSeqProvable_def {Atm : Type u} (L : ModalSystem) (Γ : Multiset (Form Atm))
    (Δ : Option (Form Atm)) :
    WSeqProvable L Γ Δ = Nonempty (WSeqDeriv L Γ Δ) := rfl

namespace WSeqDeriv

section HeightAndWeakening

variable {Atm : Type u} {L : ModalSystem}

/-- Height of a constructive sequent derivation tree. -/
@[expose] def height : {Γ : Multiset (Form Atm)} → {Δ : Option (Form Atm)} →
    WSeqDeriv L Γ Δ → ℕ
  | _, _, .init _ _ | _, _, .botL _ _ => 0
  | _, _, .impL d₁ d₂ | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .impR d | _, _, .andL d | _, _, .orR₁ d | _, _, .orR₂ d
  | _, _, .mBox _ _ d | _, _, .mDia _ _ d | _, _, .dualAndM _ _ _ d
  | _, _, .cBox _ _ _ _ d | _, _, .cDia _ _ _ _ d | _, _, .dualAndC _ _ _ _ _ d
  | _, _, .kBox _ _ _ _ d | _, _, .kDia _ _ _ _ d | _, _, .dualAndK _ _ _ _ _ d
  | _, _, .nBox _ _ _ d | _, _, .nDia _ _ _ _ d
  | _, _, .pBox _ _ _ d | _, _, .pDia _ _ d
  | _, _, .dRule _ _ _ d | _, _, .dBox _ _ _ _ d
  | _, _, .cdRule _ _ _ _ d | _, _, .cdBox _ _ _ _ _ d
  | _, _, .tBox _ _ _ d | _, _, .tDia _ _ d => d.height + 1

@[simp] theorem height_init (Γ : Multiset (Form Atm)) (p : Atm) :
    (init (L := L) Γ p).height = 0 := rfl

@[simp] theorem height_botL (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    (botL (L := L) Γ Δ).height = 0 := rfl

@[simp] theorem height_impL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm}
    (d₁ : WSeqDeriv L (A.imp B ::ₘ Γ) (some A)) (d₂ : WSeqDeriv L (B ::ₘ Γ) Δ) :
    (impL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] theorem height_impR {Γ : Multiset (Form Atm)} {A B : Form Atm}
    (d : WSeqDeriv L (A ::ₘ Γ) (some B)) :
    (impR d).height = d.height + 1 := rfl

@[simp] theorem height_andR {Γ : Multiset (Form Atm)} {A B : Form Atm}
    (d₁ : WSeqDeriv L Γ (some A)) (d₂ : WSeqDeriv L Γ (some B)) :
    (andR d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] theorem height_andL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm}
    (d : WSeqDeriv L (A ::ₘ B ::ₘ Γ) Δ) :
    (andL d).height = d.height + 1 := rfl

@[simp] theorem height_orR₁ {Γ : Multiset (Form Atm)} {A B : Form Atm}
    (d : WSeqDeriv L Γ (some A)) :
    (orR₁ (B := B) d).height = d.height + 1 := rfl

@[simp] theorem height_orR₂ {Γ : Multiset (Form Atm)} {A B : Form Atm}
    (d : WSeqDeriv L Γ (some B)) :
    (orR₂ (A := A) d).height = d.height + 1 := rfl

@[simp] theorem height_orL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm}
    (d₁ : WSeqDeriv L (A ::ₘ Γ) Δ) (d₂ : WSeqDeriv L (B ::ₘ Γ) Δ) :
    (orL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] theorem height_mBox (hnc : L.hasC = false) (Γ' : Multiset (Form Atm)) {A B : Form Atm}
    (d : WSeqDeriv L {A} (some B)) :
    (mBox hnc Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_mDia (hnc : L.hasC = false) (Γ' : Multiset (Form Atm)) {A B : Form Atm}
    (d : WSeqDeriv L {A} (some B)) :
    (mDia hnc Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_dualAndM (hnc : L.hasC = false) (Γ' : Multiset (Form Atm))
    (Δ : Option (Form Atm)) {A B : Form Atm} (d : WSeqDeriv L {A, B} none) :
    (dualAndM hnc Γ' Δ d).height = d.height + 1 := rfl

@[simp] theorem height_cBox (hc : L.hasC = true) (hnn : L.hasN = false)
    (Γ Γ' : Multiset (Form Atm)) {A B : Form Atm} (d : WSeqDeriv L (A ::ₘ Γ) (some B)) :
    (cBox hc hnn Γ Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_cDia (hc : L.hasC = true) (hnn : L.hasN = false)
    (Γ Γ' : Multiset (Form Atm)) {A B : Form Atm} (d : WSeqDeriv L (A ::ₘ Γ) (some B)) :
    (cDia hc hnn Γ Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_dualAndC (hc : L.hasC = true) (hnn : L.hasN = false)
    (Γ Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm)) {A B : Form Atm}
    (d : WSeqDeriv L (A ::ₘ B ::ₘ Γ) none) :
    (dualAndC hc hnn Γ Γ' Δ d).height = d.height + 1 := rfl

@[simp] theorem height_kBox (hc : L.hasC = true) (hn : L.hasN = true)
    (Γ Γ' : Multiset (Form Atm)) {A : Form Atm} (d : WSeqDeriv L Γ (some A)) :
    (kBox hc hn Γ Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_kDia (hc : L.hasC = true) (hn : L.hasN = true)
    (Γ Γ' : Multiset (Form Atm)) {A B : Form Atm} (d : WSeqDeriv L (A ::ₘ Γ) (some B)) :
    (kDia hc hn Γ Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_dualAndK (hc : L.hasC = true) (hn : L.hasN = true)
    (Γ Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm)) {A : Form Atm}
    (d : WSeqDeriv L (A ::ₘ Γ) none) :
    (dualAndK hc hn Γ Γ' Δ d).height = d.height + 1 := rfl

@[simp] theorem height_nBox (hnc : L.hasC = false) (hn : L.hasN = true)
    (Γ' : Multiset (Form Atm)) {A : Form Atm} (d : WSeqDeriv L 0 (some A)) :
    (nBox hnc hn Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_nDia (hnc : L.hasC = false) (hn : L.hasN = true)
    (Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm)) {A : Form Atm}
    (d : WSeqDeriv L {A} none) :
    (nDia hnc hn Γ' Δ d).height = d.height + 1 := rfl

@[simp] theorem height_pBox (hp : L.hasRuleP = true) (Γ' : Multiset (Form Atm))
    (Δ : Option (Form Atm)) {A : Form Atm} (d : WSeqDeriv L {A} none) :
    (pBox hp Γ' Δ d).height = d.height + 1 := rfl

@[simp] theorem height_pDia (hp : L.hasRuleP = true) (Γ' : Multiset (Form Atm))
    {A : Form Atm} (d : WSeqDeriv L 0 (some A)) :
    (pDia hp Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_dRule (hnc : L.hasC = false) (hd : L.hasD = true)
    (Γ' : Multiset (Form Atm)) {A B : Form Atm} (d : WSeqDeriv L {A} (some B)) :
    (dRule hnc hd Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_dBox (hnc : L.hasC = false) (hd : L.hasD = true)
    (Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm)) {A B : Form Atm}
    (d : WSeqDeriv L {A, B} none) :
    (dBox hnc hd Γ' Δ d).height = d.height + 1 := rfl

@[simp] theorem height_cdRule (hc : L.hasC = true) (hd : L.hasD = true)
    (Γ Γ' : Multiset (Form Atm)) {A : Form Atm} (d : WSeqDeriv L Γ (some A)) :
    (cdRule hc hd Γ Γ' d).height = d.height + 1 := rfl

@[simp] theorem height_cdBox (hc : L.hasC = true) (hd : L.hasD = true)
    (Γ Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm)) (d : WSeqDeriv L Γ none) :
    (cdBox hc hd Γ Γ' Δ d).height = d.height + 1 := rfl

@[simp] theorem height_tBox (ht : L.hasT = true) (Γ : Multiset (Form Atm))
    (Δ : Option (Form Atm)) {A : Form Atm} (d : WSeqDeriv L (.box A ::ₘ A ::ₘ Γ) Δ) :
    (tBox ht Γ Δ d).height = d.height + 1 := rfl

@[simp] theorem height_tDia (ht : L.hasT = true) (Γ : Multiset (Form Atm))
    {A : Form Atm} (d : WSeqDeriv L Γ (some A)) :
    (tDia ht Γ d).height = d.height + 1 := rfl

private def reindex {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ₂ : Option (Form Atm)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : WSeqDeriv L Γ₁ Δ₁) :
    Σ' d' : WSeqDeriv L Γ₂ Δ₂, d'.height = d.height := by
  subst hΓ; subst hΔ; exact ⟨d, rfl⟩

/-- Height-preserving left weakening (`prop:adm str rules`). -/
def hp_Lwk {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (A : Form Atm)
    (d : WSeqDeriv L Γ Δ) :
    Σ' d' : WSeqDeriv L (A ::ₘ Γ) Δ, d'.height = d.height := by
  match d with
  | .init Γ' p => exact reindex (Multiset.cons_swap _ A Γ') rfl (.init (A ::ₘ Γ') p)
  | .botL Γ' Δ' => exact reindex (Multiset.cons_swap _ A Γ') rfl (.botL (A ::ₘ Γ') Δ')
  | .impL d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Lwk A d₁
    obtain ⟨d₂', h₂⟩ := hp_Lwk A d₂
    obtain ⟨d₁'', h₁'⟩ := reindex (Multiset.cons_swap A _ _) rfl d₁'
    obtain ⟨d₂'', h₂'⟩ := reindex (Multiset.cons_swap A _ _) rfl d₂'
    obtain ⟨res, hr⟩ := reindex (Multiset.cons_swap _ A _) rfl (.impL d₁'' d₂'')
    exact ⟨res, by simp only [hr, height, h₁', h₁, h₂', h₂]⟩
  | .impR d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀
    obtain ⟨d₀'', h₀'⟩ := reindex (Multiset.cons_swap A _ _) rfl d₀'
    exact ⟨.impR d₀'', by simp only [height, h₀', h₀]⟩
  | .andR d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Lwk A d₁
    obtain ⟨d₂', h₂⟩ := hp_Lwk A d₂
    exact ⟨.andR d₁' d₂', by simp only [height, h₁, h₂]⟩
  | .andL d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀
    obtain ⟨d₀₁, h₀₁⟩ := reindex (Multiset.cons_swap A _ _) rfl d₀'
    obtain ⟨d₀₂, h₀₂⟩ := reindex
      (congrArg (_ ::ₘ ·) (Multiset.cons_swap A _ _)) rfl d₀₁
    obtain ⟨res, hr⟩ := reindex (Multiset.cons_swap _ A _) rfl (.andL d₀₂)
    exact ⟨res, by simp only [hr, height, h₀₂, h₀₁, h₀]⟩
  | .orR₁ d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀; exact ⟨.orR₁ d₀', by simp only [height, h₀]⟩
  | .orR₂ d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀; exact ⟨.orR₂ d₀', by simp only [height, h₀]⟩
  | .orL d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Lwk A d₁
    obtain ⟨d₂', h₂⟩ := hp_Lwk A d₂
    obtain ⟨d₁'', h₁'⟩ := reindex (Multiset.cons_swap A _ _) rfl d₁'
    obtain ⟨d₂'', h₂'⟩ := reindex (Multiset.cons_swap A _ _) rfl d₂'
    obtain ⟨res, hr⟩ := reindex (Multiset.cons_swap _ A _) rfl (.orL d₁'' d₂'')
    exact ⟨res, by simp only [hr, height, h₁', h₁, h₂', h₂]⟩
  | .mBox hnc Γ' d₀ => exact reindex (Multiset.cons_swap _ A Γ') rfl (.mBox hnc (A ::ₘ Γ') d₀)
  | .mDia hnc Γ' d₀ => exact reindex (Multiset.cons_swap _ A Γ') rfl (.mDia hnc (A ::ₘ Γ') d₀)
  | .dualAndM hnc Γ' Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.cons_swap _ A Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.dualAndM hnc (A ::ₘ Γ') Δ' d₀)
  | .cBox hc hnn Γ₀ Γ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.cBox hc hnn Γ₀ (A ::ₘ Γ') d₀)
  | .cDia hc hnn Γ₀ Γ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.cDia hc hnn Γ₀ (A ::ₘ Γ') d₀)
  | .dualAndC hc hnn Γ₀ Γ' Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) ((congrArg (_ ::ₘ ·)
      (Multiset.add_cons A _ Γ')).trans (Multiset.cons_swap _ A _))).trans
      (Multiset.cons_swap _ A _)) rfl (.dualAndC hc hnn Γ₀ (A ::ₘ Γ') Δ' d₀)
  | .kBox hc hn Γ₀ Γ' d₀ =>
    exact reindex (Multiset.add_cons A _ Γ') rfl (.kBox hc hn Γ₀ (A ::ₘ Γ') d₀)
  | .kDia hc hn Γ₀ Γ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.kDia hc hn Γ₀ (A ::ₘ Γ') d₀)
  | .dualAndK hc hn Γ₀ Γ' Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.dualAndK hc hn Γ₀ (A ::ₘ Γ') Δ' d₀)
  | .nBox hnc hn Γ' d₀ => exact ⟨.nBox hnc hn (A ::ₘ Γ') d₀, rfl⟩
  | .nDia hnc hn Γ' Δ' d₀ =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.nDia hnc hn (A ::ₘ Γ') Δ' d₀)
  | .pBox hp Γ' Δ' d₀ =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.pBox hp (A ::ₘ Γ') Δ' d₀)
  | .pDia hp Γ' d₀ => exact ⟨.pDia hp (A ::ₘ Γ') d₀, rfl⟩
  | .dRule hnc hd Γ' d₀ =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.dRule hnc hd (A ::ₘ Γ') d₀)
  | .dBox hnc hd Γ' Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.cons_swap _ A Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.dBox hnc hd (A ::ₘ Γ') Δ' d₀)
  | .cdRule hc hd Γ₀ Γ' d₀ =>
    exact reindex (Multiset.add_cons A _ Γ') rfl (.cdRule hc hd Γ₀ (A ::ₘ Γ') d₀)
  | .cdBox hc hd Γ₀ Γ' Δ' d₀ =>
    exact reindex (Multiset.add_cons A _ Γ') rfl (.cdBox hc hd Γ₀ (A ::ₘ Γ') Δ' d₀)
  | .tBox ht Γ₀ Δ' d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀
    obtain ⟨d₀₁, h₀₁⟩ := reindex (Multiset.cons_swap A _ _) rfl d₀'
    obtain ⟨d₀₂, h₀₂⟩ := reindex
      (congrArg (_ ::ₘ ·) (Multiset.cons_swap A _ Γ₀)) rfl d₀₁
    obtain ⟨res, hr⟩ := reindex (Multiset.cons_swap _ A Γ₀) rfl (.tBox ht (A ::ₘ Γ₀) Δ' d₀₂)
    exact ⟨res, by simp only [hr, height, h₀₂, h₀₁, h₀]⟩
  | .tDia ht Γ₀ d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀
    exact ⟨.tDia ht (A ::ₘ Γ₀) d₀', by simp only [height, h₀]⟩

/-- Height-preserving right weakening from empty succedent `none` (`prop:adm str rules`). -/
def hp_Rwk {Γ : Multiset (Form Atm)} (Δ : Option (Form Atm)) (d : WSeqDeriv L Γ none) :
    Σ' d' : WSeqDeriv L Γ Δ, d'.height = d.height := by
  match d with
  | .botL Γ' _ => exact ⟨.botL Γ' Δ, rfl⟩
  | .impL d₁ d₂ =>
    obtain ⟨d₂', h₂⟩ := hp_Rwk Δ d₂
    exact ⟨.impL d₁ d₂', by simp only [height, h₂]⟩
  | .andL d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Rwk Δ d₀
    exact ⟨.andL d₀', by simp only [height, h₀]⟩
  | .orL d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Rwk Δ d₁
    obtain ⟨d₂', h₂⟩ := hp_Rwk Δ d₂
    exact ⟨.orL d₁' d₂', by simp only [height, h₁, h₂]⟩
  | .dualAndM hnc Γ' _ d₀ => exact ⟨.dualAndM hnc Γ' Δ d₀, rfl⟩
  | .dualAndC hc hnn Γ₀ Γ' _ d₀ => exact ⟨.dualAndC hc hnn Γ₀ Γ' Δ d₀, rfl⟩
  | .dualAndK hc hn Γ₀ Γ' _ d₀ => exact ⟨.dualAndK hc hn Γ₀ Γ' Δ d₀, rfl⟩
  | .nDia hnc hn Γ' _ d₀ => exact ⟨.nDia hnc hn Γ' Δ d₀, rfl⟩
  | .pBox hp Γ' _ d₀ => exact ⟨.pBox hp Γ' Δ d₀, rfl⟩
  | .dBox hnc hd Γ' _ d₀ => exact ⟨.dBox hnc hd Γ' Δ d₀, rfl⟩
  | .cdBox hc hd Γ₀ Γ' _ d₀ => exact ⟨.cdBox hc hd Γ₀ Γ' Δ d₀, rfl⟩
  | .tBox ht Γ₀ _ d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Rwk Δ d₀
    exact ⟨.tBox ht Γ₀ Δ d₀', by simp only [height, h₀]⟩

end HeightAndWeakening

end WSeqDeriv

/-- Height-bounded constructive sequent provability `∃ d : WSeqDeriv L Γ Δ, d.height ≤ n`. -/
@[expose] def WSeqProvableH {Atm : Type u} (L : ModalSystem) (n : ℕ)
    (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) : Prop :=
  ∃ d : WSeqDeriv L Γ Δ, d.height ≤ n

/-- Definitional expansion of `WSeqProvableH`. -/
lemma wSeqProvableH_def {Atm : Type u} (L : ModalSystem) (n : ℕ)
    (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    WSeqProvableH L n Γ Δ = ∃ d : WSeqDeriv L Γ Δ, d.height ≤ n := rfl

lemma wSeqProvable_iff_exists_height {Atm : Type u} {L : ModalSystem}
    {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} :
    WSeqProvable L Γ Δ ↔ ∃ n : ℕ, WSeqProvableH L n Γ Δ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.height, d, le_rfl⟩, fun ⟨_, d, _⟩ ↦ ⟨d⟩⟩

lemma wSeqProvableH_mono {Atm : Type u} {L : ModalSystem} {m n : ℕ}
    {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (hmn : m ≤ n)
    (h : WSeqProvableH L m Γ Δ) : WSeqProvableH L n Γ Δ :=
  let ⟨d, hd⟩ := h; ⟨d, hd.trans hmn⟩

namespace WSeqDeriv

section StructuralAndHelpers

variable {Atm : Type u} {L : ModalSystem}

/-- Height-preserving left weakening on `WSeqProvableH`. -/
theorem hp_LwkH {n : ℕ} {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (A : Form Atm)
    (h : WSeqProvableH L n Γ Δ) : WSeqProvableH L n (A ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; let ⟨d', h'⟩ := hp_Lwk A d; ⟨d', h' ▸ hd⟩

/-- Height-preserving right weakening on `WSeqProvableH`. -/
theorem hp_RwkH {n : ℕ} {Γ : Multiset (Form Atm)} (Δ : Option (Form Atm))
    (h : WSeqProvableH L n Γ none) : WSeqProvableH L n Γ Δ :=
  let ⟨d, hd⟩ := h; let ⟨d', h'⟩ := hp_Rwk Δ d; ⟨d', h' ▸ hd⟩

/-- Multi-formula height-preserving left weakening (`Γ₁ + Γ`). -/
theorem hp_Lwk_add {n : ℕ} {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (Γ₁ : Multiset (Form Atm)) (h : WSeqProvableH L n Γ Δ) :
    WSeqProvableH L n (Γ₁ + Γ) Δ := by
  induction Γ₁ using Multiset.induction_on with
  | empty => simpa using h
  | cons A Γ₁' ih => rw [Multiset.cons_add]; exact hp_LwkH A ih

end StructuralAndHelpers

end WSeqDeriv

end Papers.arxiv_2210_09937
