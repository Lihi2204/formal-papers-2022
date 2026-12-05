module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, "Wijesekera-style
   constructive modal logics", arXiv:2210.09937, https://arxiv.org/abs/2210.09937. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09937.Syntax

import Mathlib.Data.Multiset.ZeroCons

/-!
# Classical G3-Style Modal Sequent Calculi and Weakening

G3-style multi-succedent sequent calculi `CSeqDeriv` for all fourteen classical modal logics
(`EM` through `KT`) studied in Tiziano Dalmonte, *Wijesekera-style constructive modal logics*
(`arXiv:2210.09937`, Sec. 2, Fig. 3), together with derivation height, height-preserving left and
right weakening (`hp_Lwk`, `hp_Rwk`), empty-sequent consistency, and generalized identity
`init_general`.

## Main declarations

- `Papers.arxiv_2210_09937.CSeqDeriv`, `Papers.arxiv_2210_09937.CSeqDeriv.height`,
  `Papers.arxiv_2210_09937.CSeqProvable`, `Papers.arxiv_2210_09937.CSeqProvableH`:
  classical G3 sequent derivations, height, and bounded-height provability for all 14 modal
  systems `L : ModalSystem`.
- `Papers.arxiv_2210_09937.CSeqDeriv.hp_Lwk`, `Papers.arxiv_2210_09937.CSeqDeriv.hp_Rwk`,
  `Papers.arxiv_2210_09937.CSeqDeriv.hp_LwkH`, `Papers.arxiv_2210_09937.CSeqDeriv.hp_RwkH`,
  `Papers.arxiv_2210_09937.CSeqDeriv.hp_Lwk_add`,
  `Papers.arxiv_2210_09937.CSeqDeriv.hp_Rwk_add`: height-preserving left and right weakening.
- `Papers.arxiv_2210_09937.CSeqDeriv.not_cSeqDeriv_empty`: unprovability of the empty sequent
  `0 ⇒ 0`.
- `Papers.arxiv_2210_09937.CSeqDeriv.init_general`: derivability of `{A} ⇒ {A}` for arbitrary
  formulas `A`.

## Source correspondence

- Classical G3-style sequent calculi `G_L` (Sec. 2, Fig. 3): `Papers.arxiv_2210_09937.CSeqDeriv`,
  `Papers.arxiv_2210_09937.CSeqProvable`.
- Height-preserving weakening and generalized identity for `G_L` (Sec. 2):
  `CSeqDeriv.hp_Lwk`, `CSeqDeriv.hp_Rwk`, `CSeqDeriv.init_general`.

## Formalization Notes

None in Fig. 3 (`G_L`); see `README.md#formalization-notes` for the Sec. 2 Hilbert system (`monDia`)
and Fig. 4
constructive modal rules.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Classical G3-Style Sequent Derivations -/

/-- Classical G3-style multi-succedent sequent derivation `G_L ⊢ Γ ⇒ Δ` (Fig. 3) over multisets
of formulas `Form Atm`. Lives in `Type u` so derivation height is well-defined for structural
inductions. -/
inductive CSeqDeriv {Atm : Type u} (L : ModalSystem) :
    Multiset (Form Atm) → Multiset (Form Atm) → Type u where
  | init (Γ Δ : Multiset (Form Atm)) (p : Atm) :
      CSeqDeriv L (.var p ::ₘ Γ) (.var p ::ₘ Δ)
  | botL (Γ Δ : Multiset (Form Atm)) :
      CSeqDeriv L (.bot ::ₘ Γ) Δ
  | impL {Γ Δ : Multiset (Form Atm)} {A B : Form Atm} :
      CSeqDeriv L Γ (A ::ₘ Δ) → CSeqDeriv L (B ::ₘ Γ) Δ → CSeqDeriv L (A.imp B ::ₘ Γ) Δ
  | impR {Γ Δ : Multiset (Form Atm)} {A B : Form Atm} :
      CSeqDeriv L (A ::ₘ Γ) (B ::ₘ Δ) → CSeqDeriv L Γ (A.imp B ::ₘ Δ)
  | andR {Γ Δ : Multiset (Form Atm)} {A B : Form Atm} :
      CSeqDeriv L Γ (A ::ₘ Δ) → CSeqDeriv L Γ (B ::ₘ Δ) → CSeqDeriv L Γ (A.and B ::ₘ Δ)
  | andL {Γ Δ : Multiset (Form Atm)} {A B : Form Atm} :
      CSeqDeriv L (A ::ₘ B ::ₘ Γ) Δ → CSeqDeriv L (A.and B ::ₘ Γ) Δ
  | orR {Γ Δ : Multiset (Form Atm)} {A B : Form Atm} :
      CSeqDeriv L Γ (A ::ₘ B ::ₘ Δ) → CSeqDeriv L Γ (A.or B ::ₘ Δ)
  | orL {Γ Δ : Multiset (Form Atm)} {A B : Form Atm} :
      CSeqDeriv L (A ::ₘ Γ) Δ → CSeqDeriv L (B ::ₘ Γ) Δ → CSeqDeriv L (A.or B ::ₘ Γ) Δ
  | mBox (hnc : L.hasC = false) (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L {A} {B} → CSeqDeriv L (.box A ::ₘ Γ') (.box B ::ₘ Δ')
  | mDia (hnc : L.hasC = false) (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L {A} {B} → CSeqDeriv L (.dia A ::ₘ Γ') (.dia B ::ₘ Δ')
  | dualAndM (hnc : L.hasC = false) (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L {A, B} 0 → CSeqDeriv L (.box A ::ₘ .dia B ::ₘ Γ') Δ'
  | dualOrM (hnc : L.hasC = false) (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L 0 {A, B} → CSeqDeriv L Γ' (.box A ::ₘ .dia B ::ₘ Δ')
  | cBox (hc : L.hasC = true) (hnn : L.hasN = false)
      (Γ Γ' Δ Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L (A ::ₘ Γ) (B ::ₘ Δ) →
      CSeqDeriv L (.box A ::ₘ (boxMultiset Γ + Γ')) (.box B ::ₘ (diaMultiset Δ + Δ'))
  | cDia (hc : L.hasC = true) (hnn : L.hasN = false)
      (Γ Γ' Δ Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L (A ::ₘ Γ) (B ::ₘ Δ) →
      CSeqDeriv L (.dia A ::ₘ (boxMultiset Γ + Γ')) (.dia B ::ₘ (diaMultiset Δ + Δ'))
  | dualAndC (hc : L.hasC = true) (hnn : L.hasN = false)
      (Γ Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L (A ::ₘ B ::ₘ Γ) 0 →
      CSeqDeriv L (.box A ::ₘ .dia B ::ₘ (boxMultiset Γ + Γ')) Δ'
  | dualOrC (hc : L.hasC = true) (hnn : L.hasN = false)
      (Γ' Δ Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L 0 (A ::ₘ B ::ₘ Δ) →
      CSeqDeriv L Γ' (.box A ::ₘ .dia B ::ₘ (diaMultiset Δ + Δ'))
  | kBox (hc : L.hasC = true) (hn : L.hasN = true)
      (Γ Γ' Δ Δ' : Multiset (Form Atm)) {A : Form Atm} :
      CSeqDeriv L Γ (A ::ₘ Δ) →
      CSeqDeriv L (boxMultiset Γ + Γ') (.box A ::ₘ (diaMultiset Δ + Δ'))
  | kDia (hc : L.hasC = true) (hn : L.hasN = true)
      (Γ Γ' Δ Δ' : Multiset (Form Atm)) {A : Form Atm} :
      CSeqDeriv L (A ::ₘ Γ) Δ →
      CSeqDeriv L (.dia A ::ₘ (boxMultiset Γ + Γ')) (diaMultiset Δ + Δ')
  | nBox (hnc : L.hasC = false) (hn : L.hasN = true)
      (Γ' Δ' : Multiset (Form Atm)) {A : Form Atm} :
      CSeqDeriv L 0 {A} → CSeqDeriv L Γ' (.box A ::ₘ Δ')
  | nDia (hnc : L.hasC = false) (hn : L.hasN = true)
      (Γ' Δ' : Multiset (Form Atm)) {A : Form Atm} :
      CSeqDeriv L {A} 0 → CSeqDeriv L (.dia A ::ₘ Γ') Δ'
  | pBox (hp : L.hasRuleP = true) (Γ' Δ' : Multiset (Form Atm)) {A : Form Atm} :
      CSeqDeriv L {A} 0 → CSeqDeriv L (.box A ::ₘ Γ') Δ'
  | pDia (hp : L.hasRuleP = true) (Γ' Δ' : Multiset (Form Atm)) {A : Form Atm} :
      CSeqDeriv L 0 {A} → CSeqDeriv L Γ' (.dia A ::ₘ Δ')
  | dRule (hnc : L.hasC = false) (hd : L.hasD = true)
      (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L {A} {B} → CSeqDeriv L (.box A ::ₘ Γ') (.dia B ::ₘ Δ')
  | dBox (hnc : L.hasC = false) (hd : L.hasD = true)
      (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L {A, B} 0 → CSeqDeriv L (.box A ::ₘ .box B ::ₘ Γ') Δ'
  | dDia (hnc : L.hasC = false) (hd : L.hasD = true)
      (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} :
      CSeqDeriv L 0 {A, B} → CSeqDeriv L Γ' (.dia A ::ₘ .dia B ::ₘ Δ')
  | cdRule (hc : L.hasC = true) (hd : L.hasD = true)
      (Γ Γ' Δ Δ' : Multiset (Form Atm)) :
      CSeqDeriv L Γ Δ →
      CSeqDeriv L (boxMultiset Γ + Γ') (diaMultiset Δ + Δ')
  | tBox (ht : L.hasT = true) (Γ Δ : Multiset (Form Atm)) {A : Form Atm} :
      CSeqDeriv L (.box A ::ₘ A ::ₘ Γ) Δ → CSeqDeriv L (.box A ::ₘ Γ) Δ
  | tDia (ht : L.hasT = true) (Γ Δ : Multiset (Form Atm)) {A : Form Atm} :
      CSeqDeriv L Γ (.dia A ::ₘ A ::ₘ Δ) → CSeqDeriv L Γ (.dia A ::ₘ Δ)

/-- Classical sequent provability predicate `G_L ⊢ Γ ⇒ Δ` (`Nonempty (CSeqDeriv L Γ Δ)`). -/
@[expose] def CSeqProvable {Atm : Type u} (L : ModalSystem) (Γ Δ : Multiset (Form Atm)) : Prop :=
  Nonempty (CSeqDeriv L Γ Δ)

/-- Definitional expansion of `CSeqProvable`. -/
lemma cSeqProvable_def {Atm : Type u} (L : ModalSystem) (Γ Δ : Multiset (Form Atm)) :
    CSeqProvable L Γ Δ = Nonempty (CSeqDeriv L Γ Δ) := rfl

namespace CSeqDeriv

section HeightAndWeakening

variable {Atm : Type u} {L : ModalSystem}

/-- Height of a classical sequent derivation tree. -/
@[expose] def height : {Γ Δ : Multiset (Form Atm)} → CSeqDeriv L Γ Δ → ℕ
  | _, _, .init _ _ _ | _, _, .botL _ _ => 0
  | _, _, .impL d₁ d₂ | _, _, .andR d₁ d₂ | _, _, .orL d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .impR d | _, _, .andL d | _, _, .orR d
  | _, _, .mBox _ _ _ d | _, _, .mDia _ _ _ d
  | _, _, .dualAndM _ _ _ d | _, _, .dualOrM _ _ _ d
  | _, _, .cBox _ _ _ _ _ _ d | _, _, .cDia _ _ _ _ _ _ d
  | _, _, .dualAndC _ _ _ _ _ d | _, _, .dualOrC _ _ _ _ _ d
  | _, _, .kBox _ _ _ _ _ _ d | _, _, .kDia _ _ _ _ _ _ d
  | _, _, .nBox _ _ _ _ d | _, _, .nDia _ _ _ _ d
  | _, _, .pBox _ _ _ d | _, _, .pDia _ _ _ d
  | _, _, .dRule _ _ _ _ d | _, _, .dBox _ _ _ _ d | _, _, .dDia _ _ _ _ d
  | _, _, .cdRule _ _ _ _ _ _ d | _, _, .tBox _ _ _ d | _, _, .tDia _ _ _ d => d.height + 1

@[simp] theorem height_init (Γ Δ : Multiset (Form Atm)) (p : Atm) :
    (init (L := L) Γ Δ p).height = 0 := rfl

@[simp] theorem height_botL (Γ Δ : Multiset (Form Atm)) :
    (botL (L := L) Γ Δ).height = 0 := rfl

@[simp] theorem height_impL {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (d₁ : CSeqDeriv L Γ (A ::ₘ Δ)) (d₂ : CSeqDeriv L (B ::ₘ Γ) Δ) :
    (impL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] theorem height_impR {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (d : CSeqDeriv L (A ::ₘ Γ) (B ::ₘ Δ)) :
    (impR d).height = d.height + 1 := rfl

@[simp] theorem height_andR {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (d₁ : CSeqDeriv L Γ (A ::ₘ Δ)) (d₂ : CSeqDeriv L Γ (B ::ₘ Δ)) :
    (andR d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] theorem height_andL {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (d : CSeqDeriv L (A ::ₘ B ::ₘ Γ) Δ) :
    (andL d).height = d.height + 1 := rfl

@[simp] theorem height_orR {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (d : CSeqDeriv L Γ (A ::ₘ B ::ₘ Δ)) :
    (orR d).height = d.height + 1 := rfl

@[simp] theorem height_orL {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (d₁ : CSeqDeriv L (A ::ₘ Γ) Δ) (d₂ : CSeqDeriv L (B ::ₘ Γ) Δ) :
    (orL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] theorem height_mBox (hnc : L.hasC = false) (Γ' Δ' : Multiset (Form Atm))
    {A B : Form Atm} (d : CSeqDeriv L {A} {B}) :
    (mBox hnc Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_mDia (hnc : L.hasC = false) (Γ' Δ' : Multiset (Form Atm))
    {A B : Form Atm} (d : CSeqDeriv L {A} {B}) :
    (mDia hnc Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_dualAndM (hnc : L.hasC = false) (Γ' Δ' : Multiset (Form Atm))
    {A B : Form Atm} (d : CSeqDeriv L {A, B} 0) :
    (dualAndM hnc Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_dualOrM (hnc : L.hasC = false) (Γ' Δ' : Multiset (Form Atm))
    {A B : Form Atm} (d : CSeqDeriv L 0 {A, B}) :
    (dualOrM hnc Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_cBox (hc : L.hasC = true) (hnn : L.hasN = false)
    (Γ Γ' Δ Δ' : Multiset (Form Atm)) {A B : Form Atm} (d : CSeqDeriv L (A ::ₘ Γ) (B ::ₘ Δ)) :
    (cBox hc hnn Γ Γ' Δ Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_cDia (hc : L.hasC = true) (hnn : L.hasN = false)
    (Γ Γ' Δ Δ' : Multiset (Form Atm)) {A B : Form Atm} (d : CSeqDeriv L (A ::ₘ Γ) (B ::ₘ Δ)) :
    (cDia hc hnn Γ Γ' Δ Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_dualAndC (hc : L.hasC = true) (hnn : L.hasN = false)
    (Γ Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} (d : CSeqDeriv L (A ::ₘ B ::ₘ Γ) 0) :
    (dualAndC hc hnn Γ Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_dualOrC (hc : L.hasC = true) (hnn : L.hasN = false)
    (Γ' Δ Δ' : Multiset (Form Atm)) {A B : Form Atm} (d : CSeqDeriv L 0 (A ::ₘ B ::ₘ Δ)) :
    (dualOrC hc hnn Γ' Δ Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_kBox (hc : L.hasC = true) (hn : L.hasN = true)
    (Γ Γ' Δ Δ' : Multiset (Form Atm)) {A : Form Atm} (d : CSeqDeriv L Γ (A ::ₘ Δ)) :
    (kBox hc hn Γ Γ' Δ Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_kDia (hc : L.hasC = true) (hn : L.hasN = true)
    (Γ Γ' Δ Δ' : Multiset (Form Atm)) {A : Form Atm} (d : CSeqDeriv L (A ::ₘ Γ) Δ) :
    (kDia hc hn Γ Γ' Δ Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_nBox (hnc : L.hasC = false) (hn : L.hasN = true)
    (Γ' Δ' : Multiset (Form Atm)) {A : Form Atm} (d : CSeqDeriv L 0 {A}) :
    (nBox hnc hn Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_nDia (hnc : L.hasC = false) (hn : L.hasN = true)
    (Γ' Δ' : Multiset (Form Atm)) {A : Form Atm} (d : CSeqDeriv L {A} 0) :
    (nDia hnc hn Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_pBox (hp : L.hasRuleP = true) (Γ' Δ' : Multiset (Form Atm))
    {A : Form Atm} (d : CSeqDeriv L {A} 0) :
    (pBox hp Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_pDia (hp : L.hasRuleP = true) (Γ' Δ' : Multiset (Form Atm))
    {A : Form Atm} (d : CSeqDeriv L 0 {A}) :
    (pDia hp Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_dRule (hnc : L.hasC = false) (hd : L.hasD = true)
    (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} (d : CSeqDeriv L {A} {B}) :
    (dRule hnc hd Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_dBox (hnc : L.hasC = false) (hd : L.hasD = true)
    (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} (d : CSeqDeriv L {A, B} 0) :
    (dBox hnc hd Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_dDia (hnc : L.hasC = false) (hd : L.hasD = true)
    (Γ' Δ' : Multiset (Form Atm)) {A B : Form Atm} (d : CSeqDeriv L 0 {A, B}) :
    (dDia hnc hd Γ' Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_cdRule (hc : L.hasC = true) (hd : L.hasD = true)
    (Γ Γ' Δ Δ' : Multiset (Form Atm)) (d : CSeqDeriv L Γ Δ) :
    (cdRule hc hd Γ Γ' Δ Δ' d).height = d.height + 1 := rfl

@[simp] theorem height_tBox (ht : L.hasT = true) (Γ Δ : Multiset (Form Atm))
    {A : Form Atm} (d : CSeqDeriv L (.box A ::ₘ A ::ₘ Γ) Δ) :
    (tBox ht Γ Δ d).height = d.height + 1 := rfl

@[simp] theorem height_tDia (ht : L.hasT = true) (Γ Δ : Multiset (Form Atm))
    {A : Form Atm} (d : CSeqDeriv L Γ (.dia A ::ₘ A ::ₘ Δ)) :
    (tDia ht Γ Δ d).height = d.height + 1 := rfl

private def reindex {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form Atm)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : CSeqDeriv L Γ₁ Δ₁) :
    Σ' d' : CSeqDeriv L Γ₂ Δ₂, d'.height = d.height := by
  subst hΓ; subst hΔ; exact ⟨d, rfl⟩

/-- Height-preserving left weakening (`G_L`). -/
def hp_Lwk {Γ Δ : Multiset (Form Atm)} (A : Form Atm) (d : CSeqDeriv L Γ Δ) :
    Σ' d' : CSeqDeriv L (A ::ₘ Γ) Δ, d'.height = d.height := by
  match d with
  | .init Γ' Δ' p =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.init (A ::ₘ Γ') Δ' p)
  | .botL Γ' Δ' =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.botL (A ::ₘ Γ') Δ')
  | .impL d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Lwk A d₁
    obtain ⟨d₂', h₂⟩ := hp_Lwk A d₂
    obtain ⟨d₂'', h₂'⟩ := reindex (Multiset.cons_swap A _ _) rfl d₂'
    obtain ⟨res, hr⟩ := reindex (Multiset.cons_swap _ A _) rfl (.impL d₁' d₂'')
    exact ⟨res, by simp only [hr, height, h₁, h₂', h₂]⟩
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
  | .orR d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀
    exact ⟨.orR d₀', by simp only [height, h₀]⟩
  | .orL d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Lwk A d₁
    obtain ⟨d₂', h₂⟩ := hp_Lwk A d₂
    obtain ⟨d₁'', h₁'⟩ := reindex (Multiset.cons_swap A _ _) rfl d₁'
    obtain ⟨d₂'', h₂'⟩ := reindex (Multiset.cons_swap A _ _) rfl d₂'
    obtain ⟨res, hr⟩ := reindex (Multiset.cons_swap _ A _) rfl (.orL d₁'' d₂'')
    exact ⟨res, by simp only [hr, height, h₁', h₁, h₂', h₂]⟩
  | .mBox hnc Γ' Δ' d₀ =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.mBox hnc (A ::ₘ Γ') Δ' d₀)
  | .mDia hnc Γ' Δ' d₀ =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.mDia hnc (A ::ₘ Γ') Δ' d₀)
  | .dualAndM hnc Γ' Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.cons_swap _ A Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.dualAndM hnc (A ::ₘ Γ') Δ' d₀)
  | .dualOrM hnc Γ' Δ' d₀ => exact ⟨.dualOrM hnc (A ::ₘ Γ') Δ' d₀, rfl⟩
  | .cBox hc hnn Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.cBox hc hnn Γ₀ (A ::ₘ Γ') Δ₀ Δ' d₀)
  | .cDia hc hnn Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.cDia hc hnn Γ₀ (A ::ₘ Γ') Δ₀ Δ' d₀)
  | .dualAndC hc hnn Γ₀ Γ' Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) ((congrArg (_ ::ₘ ·)
      (Multiset.add_cons A _ Γ')).trans (Multiset.cons_swap _ A _))).trans
      (Multiset.cons_swap _ A _)) rfl (.dualAndC hc hnn Γ₀ (A ::ₘ Γ') Δ' d₀)
  | .dualOrC hc hnn Γ' Δ₀ Δ' d₀ =>
    exact ⟨.dualOrC hc hnn (A ::ₘ Γ') Δ₀ Δ' d₀, rfl⟩
  | .kBox hc hn Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex (Multiset.add_cons A _ Γ') rfl (.kBox hc hn Γ₀ (A ::ₘ Γ') Δ₀ Δ' d₀)
  | .kDia hc hn Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.kDia hc hn Γ₀ (A ::ₘ Γ') Δ₀ Δ' d₀)
  | .nBox hnc hn Γ' Δ' d₀ => exact ⟨.nBox hnc hn (A ::ₘ Γ') Δ' d₀, rfl⟩
  | .nDia hnc hn Γ' Δ' d₀ =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.nDia hnc hn (A ::ₘ Γ') Δ' d₀)
  | .pBox hp Γ' Δ' d₀ =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.pBox hp (A ::ₘ Γ') Δ' d₀)
  | .pDia hp Γ' Δ' d₀ => exact ⟨.pDia hp (A ::ₘ Γ') Δ' d₀, rfl⟩
  | .dRule hnc hd Γ' Δ' d₀ =>
    exact reindex (Multiset.cons_swap _ A Γ') rfl (.dRule hnc hd (A ::ₘ Γ') Δ' d₀)
  | .dBox hnc hd Γ' Δ' d₀ =>
    exact reindex ((congrArg (_ ::ₘ ·) (Multiset.cons_swap _ A Γ')).trans
      (Multiset.cons_swap _ A _)) rfl (.dBox hnc hd (A ::ₘ Γ') Δ' d₀)
  | .dDia hnc hd Γ' Δ' d₀ => exact ⟨.dDia hnc hd (A ::ₘ Γ') Δ' d₀, rfl⟩
  | .cdRule hc hd Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex (Multiset.add_cons A _ Γ') rfl (.cdRule hc hd Γ₀ (A ::ₘ Γ') Δ₀ Δ' d₀)
  | .tBox ht Γ₀ Δ₀ d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀
    obtain ⟨d₀₁, h₀₁⟩ := reindex (Multiset.cons_swap A _ _) rfl d₀'
    obtain ⟨d₀₂, h₀₂⟩ := reindex
      (congrArg (_ ::ₘ ·) (Multiset.cons_swap A _ Γ₀)) rfl d₀₁
    obtain ⟨res, hr⟩ := reindex (Multiset.cons_swap _ A Γ₀) rfl (.tBox ht (A ::ₘ Γ₀) Δ₀ d₀₂)
    exact ⟨res, by simp only [hr, height, h₀₂, h₀₁, h₀]⟩
  | .tDia ht Γ₀ Δ₀ d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Lwk A d₀
    exact ⟨.tDia ht (A ::ₘ Γ₀) Δ₀ d₀', by simp only [height, h₀]⟩

/-- Height-preserving right weakening (`G_L`). -/
def hp_Rwk {Γ Δ : Multiset (Form Atm)} (A : Form Atm) (d : CSeqDeriv L Γ Δ) :
    Σ' d' : CSeqDeriv L Γ (A ::ₘ Δ), d'.height = d.height := by
  match d with
  | .init Γ' Δ' p =>
    exact reindex rfl (Multiset.cons_swap _ A Δ') (.init Γ' (A ::ₘ Δ') p)
  | .botL Γ' Δ' => exact ⟨.botL Γ' (A ::ₘ Δ'), rfl⟩
  | .impL d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Rwk A d₁
    obtain ⟨d₂', h₂⟩ := hp_Rwk A d₂
    obtain ⟨d₁'', h₁'⟩ := reindex rfl (Multiset.cons_swap A _ _) d₁'
    exact ⟨.impL d₁'' d₂', by simp only [height, h₁', h₁, h₂]⟩
  | .impR d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Rwk A d₀
    obtain ⟨d₀'', h₀'⟩ := reindex rfl (Multiset.cons_swap A _ _) d₀'
    obtain ⟨res, hr⟩ := reindex rfl (Multiset.cons_swap _ A _) (.impR d₀'')
    exact ⟨res, by simp only [hr, height, h₀', h₀]⟩
  | .andR d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Rwk A d₁
    obtain ⟨d₂', h₂⟩ := hp_Rwk A d₂
    obtain ⟨d₁'', h₁'⟩ := reindex rfl (Multiset.cons_swap A _ _) d₁'
    obtain ⟨d₂'', h₂'⟩ := reindex rfl (Multiset.cons_swap A _ _) d₂'
    obtain ⟨res, hr⟩ := reindex rfl (Multiset.cons_swap _ A _) (.andR d₁'' d₂'')
    exact ⟨res, by simp only [hr, height, h₁', h₁, h₂', h₂]⟩
  | .andL d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Rwk A d₀
    exact ⟨.andL d₀', by simp only [height, h₀]⟩
  | .orR d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Rwk A d₀
    obtain ⟨d₀₁, h₀₁⟩ := reindex rfl (Multiset.cons_swap A _ _) d₀'
    obtain ⟨d₀₂, h₀₂⟩ := reindex rfl
      (congrArg (_ ::ₘ ·) (Multiset.cons_swap A _ _)) d₀₁
    obtain ⟨res, hr⟩ := reindex rfl (Multiset.cons_swap _ A _) (.orR d₀₂)
    exact ⟨res, by simp only [hr, height, h₀₂, h₀₁, h₀]⟩
  | .orL d₁ d₂ =>
    obtain ⟨d₁', h₁⟩ := hp_Rwk A d₁
    obtain ⟨d₂', h₂⟩ := hp_Rwk A d₂
    exact ⟨.orL d₁' d₂', by simp only [height, h₁, h₂]⟩
  | .mBox hnc Γ' Δ' d₀ =>
    exact reindex rfl (Multiset.cons_swap _ A Δ') (.mBox hnc Γ' (A ::ₘ Δ') d₀)
  | .mDia hnc Γ' Δ' d₀ =>
    exact reindex rfl (Multiset.cons_swap _ A Δ') (.mDia hnc Γ' (A ::ₘ Δ') d₀)
  | .dualAndM hnc Γ' Δ' d₀ => exact ⟨.dualAndM hnc Γ' (A ::ₘ Δ') d₀, rfl⟩
  | .dualOrM hnc Γ' Δ' d₀ =>
    exact reindex rfl ((congrArg (_ ::ₘ ·) (Multiset.cons_swap _ A Δ')).trans
      (Multiset.cons_swap _ A _)) (.dualOrM hnc Γ' (A ::ₘ Δ') d₀)
  | .cBox hc hnn Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex rfl ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Δ')).trans
      (Multiset.cons_swap _ A _)) (.cBox hc hnn Γ₀ Γ' Δ₀ (A ::ₘ Δ') d₀)
  | .cDia hc hnn Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex rfl ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Δ')).trans
      (Multiset.cons_swap _ A _)) (.cDia hc hnn Γ₀ Γ' Δ₀ (A ::ₘ Δ') d₀)
  | .dualAndC hc hnn Γ₀ Γ' Δ' d₀ =>
    exact ⟨.dualAndC hc hnn Γ₀ Γ' (A ::ₘ Δ') d₀, rfl⟩
  | .dualOrC hc hnn Γ' Δ₀ Δ' d₀ =>
    exact reindex rfl ((congrArg (_ ::ₘ ·) ((congrArg (_ ::ₘ ·)
      (Multiset.add_cons A _ Δ')).trans (Multiset.cons_swap _ A _))).trans
      (Multiset.cons_swap _ A _)) (.dualOrC hc hnn Γ' Δ₀ (A ::ₘ Δ') d₀)
  | .kBox hc hn Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex rfl ((congrArg (_ ::ₘ ·) (Multiset.add_cons A _ Δ')).trans
      (Multiset.cons_swap _ A _)) (.kBox hc hn Γ₀ Γ' Δ₀ (A ::ₘ Δ') d₀)
  | .kDia hc hn Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex rfl (Multiset.add_cons A _ Δ') (.kDia hc hn Γ₀ Γ' Δ₀ (A ::ₘ Δ') d₀)
  | .nBox hnc hn Γ' Δ' d₀ =>
    exact reindex rfl (Multiset.cons_swap _ A Δ') (.nBox hnc hn Γ' (A ::ₘ Δ') d₀)
  | .nDia hnc hn Γ' Δ' d₀ => exact ⟨.nDia hnc hn Γ' (A ::ₘ Δ') d₀, rfl⟩
  | .pBox hp Γ' Δ' d₀ => exact ⟨.pBox hp Γ' (A ::ₘ Δ') d₀, rfl⟩
  | .pDia hp Γ' Δ' d₀ =>
    exact reindex rfl (Multiset.cons_swap _ A Δ') (.pDia hp Γ' (A ::ₘ Δ') d₀)
  | .dRule hnc hd Γ' Δ' d₀ =>
    exact reindex rfl (Multiset.cons_swap _ A Δ') (.dRule hnc hd Γ' (A ::ₘ Δ') d₀)
  | .dBox hnc hd Γ' Δ' d₀ => exact ⟨.dBox hnc hd Γ' (A ::ₘ Δ') d₀, rfl⟩
  | .dDia hnc hd Γ' Δ' d₀ =>
    exact reindex rfl ((congrArg (_ ::ₘ ·) (Multiset.cons_swap _ A Δ')).trans
      (Multiset.cons_swap _ A _)) (.dDia hnc hd Γ' (A ::ₘ Δ') d₀)
  | .cdRule hc hd Γ₀ Γ' Δ₀ Δ' d₀ =>
    exact reindex rfl (Multiset.add_cons A _ Δ') (.cdRule hc hd Γ₀ Γ' Δ₀ (A ::ₘ Δ') d₀)
  | .tBox ht Γ₀ Δ₀ d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Rwk A d₀
    exact ⟨.tBox ht Γ₀ (A ::ₘ Δ₀) d₀', by simp only [height, h₀]⟩
  | .tDia ht Γ₀ Δ₀ d₀ =>
    obtain ⟨d₀', h₀⟩ := hp_Rwk A d₀
    obtain ⟨d₀₁, h₀₁⟩ := reindex rfl (Multiset.cons_swap A _ _) d₀'
    obtain ⟨d₀₂, h₀₂⟩ := reindex rfl
      (congrArg (_ ::ₘ ·) (Multiset.cons_swap A _ Δ₀)) d₀₁
    obtain ⟨res, hr⟩ := reindex rfl (Multiset.cons_swap _ A Δ₀) (.tDia ht Γ₀ (A ::ₘ Δ₀) d₀₂)
    exact ⟨res, by simp only [hr, height, h₀₂, h₀₁, h₀]⟩

end HeightAndWeakening

end CSeqDeriv

/-- Height-bounded classical sequent provability `∃ d : CSeqDeriv L Γ Δ, d.height ≤ n`. -/
@[expose] def CSeqProvableH {Atm : Type u} (L : ModalSystem) (n : ℕ) (Γ Δ : Multiset (Form Atm)) :
    Prop :=
  ∃ d : CSeqDeriv L Γ Δ, d.height ≤ n

/-- Definitional expansion of `CSeqProvableH`. -/
lemma cSeqProvableH_def {Atm : Type u} (L : ModalSystem) (n : ℕ)
    (Γ Δ : Multiset (Form Atm)) :
    CSeqProvableH L n Γ Δ = ∃ d : CSeqDeriv L Γ Δ, d.height ≤ n := rfl

/-- Provability `CSeqProvable` is equivalent to bounded-height provability for some `n`. -/
lemma cSeqProvable_iff_exists_height {Atm : Type u} {L : ModalSystem}
    {Γ Δ : Multiset (Form Atm)} :
    CSeqProvable L Γ Δ ↔ ∃ n : ℕ, CSeqProvableH L n Γ Δ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.height, d, le_rfl⟩, fun ⟨_, d, _⟩ ↦ ⟨d⟩⟩

/-- Monotonicity of `CSeqProvableH` in the height bound. -/
lemma cSeqProvableH_mono {Atm : Type u} {L : ModalSystem} {m n : ℕ}
    {Γ Δ : Multiset (Form Atm)} (hmn : m ≤ n) (h : CSeqProvableH L m Γ Δ) :
    CSeqProvableH L n Γ Δ :=
  let ⟨d, hd⟩ := h; ⟨d, hd.trans hmn⟩

namespace CSeqDeriv

section BasicDerivability

variable {Atm : Type u} {L : ModalSystem}

/-- Height-preserving left weakening on `CSeqProvableH`. -/
theorem hp_LwkH {n : ℕ} {Γ Δ : Multiset (Form Atm)} (A : Form Atm)
    (h : CSeqProvableH L n Γ Δ) : CSeqProvableH L n (A ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; let ⟨d', h'⟩ := hp_Lwk A d; ⟨d', h' ▸ hd⟩

/-- Height-preserving right weakening on `CSeqProvableH`. -/
theorem hp_RwkH {n : ℕ} {Γ Δ : Multiset (Form Atm)} (A : Form Atm)
    (h : CSeqProvableH L n Γ Δ) : CSeqProvableH L n Γ (A ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; let ⟨d', h'⟩ := hp_Rwk A d; ⟨d', h' ▸ hd⟩

/-- Multi-formula height-preserving left weakening (`Γ₁ + Γ`). -/
theorem hp_Lwk_add {n : ℕ} {Γ Δ : Multiset (Form Atm)} (Γ₁ : Multiset (Form Atm))
    (h : CSeqProvableH L n Γ Δ) : CSeqProvableH L n (Γ₁ + Γ) Δ := by
  induction Γ₁ using Multiset.induction_on with
  | empty => simpa using h
  | cons A Γ₁' ih => rw [Multiset.cons_add]; exact hp_LwkH A ih

/-- Multi-formula height-preserving right weakening (`Δ₁ + Δ`). -/
theorem hp_Rwk_add {n : ℕ} {Γ Δ : Multiset (Form Atm)} (Δ₁ : Multiset (Form Atm))
    (h : CSeqProvableH L n Γ Δ) : CSeqProvableH L n Γ (Δ₁ + Δ) := by
  induction Δ₁ using Multiset.induction_on with
  | empty => simpa using h
  | cons A Δ₁' ih => rw [Multiset.cons_add]; exact hp_RwkH A ih

private lemma multiset_add_eq_zero {s t : Multiset (Form Atm)} :
    s + t = 0 ↔ s = 0 ∧ t = 0 := by
  induction s using Multiset.induction_on <;> simp

/-- Empty sequent `0 ⇒ 0` is never derivable in `CSeqDeriv L`. -/
theorem not_cSeqDeriv_empty {Γ Δ : Multiset (Form Atm)} (hΓ : Γ = 0) (hΔ : Δ = 0)
    (d : CSeqDeriv L Γ Δ) : False := by
  induction d <;> simp_all [multiset_add_eq_zero, boxMultiset_def, diaMultiset_def]

/-- General identity `{A} ⇒ {A}` is provable for every formula `A` in `CSeqDeriv L`. -/
theorem init_general (A : Form Atm) : CSeqProvable L {A} {A} := by
  induction A with
  | var p => exact ⟨.init 0 0 p⟩
  | bot => exact ⟨.botL 0 {.bot}⟩
  | and B C ihB ihC =>
    obtain ⟨dB⟩ := ihB; obtain ⟨dC⟩ := ihC
    have hB := (hp_Lwk C dB).1
    have hC := (hp_Lwk B dC).1
    change CSeqDeriv L (C ::ₘ B ::ₘ 0) {B} at hB
    rw [Multiset.cons_swap C B 0] at hB
    exact ⟨.andL (.andR hB hC)⟩
  | or B C ihB ihC =>
    obtain ⟨dB⟩ := ihB; obtain ⟨dC⟩ := ihC
    have hB := (hp_Rwk C dB).1
    have hC := (hp_Rwk B dC).1
    change CSeqDeriv L {B} (C ::ₘ B ::ₘ 0) at hB
    rw [Multiset.cons_swap C B 0] at hB
    exact ⟨.orR (.orL hB hC)⟩
  | imp B C ihB ihC =>
    obtain ⟨dB⟩ := ihB; obtain ⟨dC⟩ := ihC
    have hB := (hp_Rwk C dB).1
    have hC := (hp_Lwk B dC).1
    change CSeqDeriv L {B} (C ::ₘ B ::ₘ 0) at hB
    rw [Multiset.cons_swap C B 0] at hB
    change CSeqDeriv L (B ::ₘ C ::ₘ 0) {C} at hC
    rw [Multiset.cons_swap B C 0] at hC
    have dImp : CSeqDeriv L ((B.imp C) ::ₘ {B}) {C} := .impL hB hC
    change CSeqDeriv L ((B.imp C) ::ₘ B ::ₘ 0) {C} at dImp
    rw [Multiset.cons_swap (B.imp C) B 0] at dImp
    exact ⟨.impR dImp⟩
  | box B ihB =>
    obtain ⟨dB⟩ := ihB
    cases hC : L.hasC
    · exact ⟨.mBox hC 0 0 dB⟩
    · cases hN : L.hasN
      · exact ⟨.cBox hC hN 0 0 0 0 dB⟩
      · exact ⟨.kBox hC hN {B} 0 0 0 dB⟩
  | dia B ihB =>
    obtain ⟨dB⟩ := ihB
    cases hC : L.hasC
    · exact ⟨.mDia hC 0 0 dB⟩
    · cases hN : L.hasN
      · exact ⟨.cDia hC hN 0 0 0 0 dB⟩
      · exact ⟨.kDia hC hN 0 0 {B} 0 dB⟩

end BasicDerivability

end CSeqDeriv

end Papers.arxiv_2210_09937
