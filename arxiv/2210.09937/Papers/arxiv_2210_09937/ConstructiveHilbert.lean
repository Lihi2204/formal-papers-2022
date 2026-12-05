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
public import Papers.arxiv_2210_09937.Propositional
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Finset.Union

/-!
# Constructive Hilbert Systems for Wijesekera-Style Modal Logics

Hilbert-style axiomatic systems `WLProvable` for the fourteen constructive W-logics over
`Form Atm` (`Papers.arxiv-2210.09937.Syntax`), Wijesekera's original axiomatization
`WKOrigProvable` of `WK`, syntactic deducibility `WLDeduces` from a set of formulas, and the
classical-axiomatic extension `WLPlusEMDualProvable` with excluded middle and disjunctive duality.

## Main declarations

- `Papers.arxiv_2210_09937.WLProvable`, `Papers.arxiv_2210_09937.WLProvable.liftIPL`,
  `Papers.arxiv_2210_09937.WLProvable.of_ipl`: constructive modal Hilbert provability and IPL
  lifting.
- `Papers.arxiv_2210_09937.WLProvable.rdualAnd`, `Papers.arxiv_2210_09937.WLProvable.nec`,
  `Papers.arxiv_2210_09937.WLProvable.axNDia`, `Papers.arxiv_2210_09937.WLProvable.axKBox`,
  `Papers.arxiv_2210_09937.WLProvable.axPBox`,
  `Papers.arxiv_2210_09937.WLProvable.axPDia_of_hasEffectiveP`,
  `Papers.arxiv_2210_09937.WLProvable.axD_of_hasEffectiveD`,
  `Papers.arxiv_2210_09937.WLProvable.cBox_multiset`, `Papers.arxiv_2210_09937.WLProvable.mono`:
  derived rules, effective axioms, multiset agglomeration, and system-inclusion monotonicity.
- `Papers.arxiv_2210_09937.WKOrigProvable`,
  `Papers.arxiv_2210_09937.wkOrigProvable_iff_wlProvable_K`: equivalence between Wijesekera's
  original axiomatization of `WK` and `WLProvable .K`.
- `Papers.arxiv_2210_09937.WLDeduces`, `Papers.arxiv_2210_09937.WLDeduces.deduction`,
  `Papers.arxiv_2210_09937.WLDeduces.or_elim`,
  `Papers.arxiv_2210_09937.WLDeduces.of_forall`: deducibility from assumption sets and its
  deduction/cut properties.
- `Papers.arxiv_2210_09937.WLPlusEMDualProvable`,
  `Papers.arxiv_2210_09937.WLPlusEMDualProvable.liftCPL`,
  `Papers.arxiv_2210_09937.WLPlusEMDualProvable.axDual`: extension with `A ∨ ¬A` and `□A ∨ ◇¬A`.

## Source correspondence

- Axiom systems `WL` and inclusion diagram (Sec. 3.1, Fig. 6):
  `Papers.arxiv_2210_09937.WLProvable`, `Papers.arxiv_2210_09937.WLProvable.mono`.
- Basic derivability properties (`prop:basic res w`):
  `Papers.arxiv_2210_09937.WLProvable.rdualAnd`, `Papers.arxiv_2210_09937.WLProvable.nec`,
  `Papers.arxiv_2210_09937.WLProvable.axNDia`, `Papers.arxiv_2210_09937.WLProvable.axKBox`,
  `Papers.arxiv_2210_09937.WLProvable.axPBox`,
  `Papers.arxiv_2210_09937.WLProvable.axPDia_of_hasEffectiveP`.
- Wijesekera's original `WK` system, deducibility `Φ ⊢_{WL} A`, and classical bridge (Sec. 3.1):
  `Papers.arxiv_2210_09937.WKOrigProvable`,
  `Papers.arxiv_2210_09937.wkOrigProvable_iff_wlProvable_K`,
  `Papers.arxiv_2210_09937.WLDeduces`, `Papers.arxiv_2210_09937.WLPlusEMDualProvable`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Constructive Modal Hilbert Systems -/

/-- Hilbert-style theoremhood `⊢_{WL} A` for each of the fourteen constructive W-logics `L`,
extending intuitionistic propositional logic (`IPL`) with `axDualAnd`, `monBox`, `monDia`, and
the modal axioms enabled in `L`. Note that the constructor `axPDia` uses `L.hasDirectP = true`;
see `WLProvable.axPDia_of_hasEffectiveP` for all systems with `L.hasEffectiveP = true`. -/
inductive WLProvable {Atm : Type u} (L : ModalSystem) : Form Atm → Prop where
  | mp {A B : Form Atm} : WLProvable L (A.imp B) → WLProvable L A → WLProvable L B
  | axI1 (A B : Form Atm) : WLProvable L (A.imp (B.imp A))
  | axI2 (A B C : Form Atm) : WLProvable L ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axC1 (A B : Form Atm) : WLProvable L ((A.and B).imp A)
  | axC2 (A B : Form Atm) : WLProvable L ((A.and B).imp B)
  | axC3 (A B : Form Atm) : WLProvable L (A.imp (B.imp (A.and B)))
  | axD1 (A B : Form Atm) : WLProvable L (A.imp (A.or B))
  | axD2 (A B : Form Atm) : WLProvable L (B.imp (A.or B))
  | axD3 (A B C : Form Atm) : WLProvable L ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | axEFQ (A : Form Atm) : WLProvable L (Form.bot.imp A)
  | axDualAnd (A : Form Atm) : WLProvable L ((Form.box A).and (Form.dia A.neg)).neg
  | monBox {A B : Form Atm} :
      WLProvable L (A.imp B) → WLProvable L ((Form.box A).imp (Form.box B))
  | monDia {A B : Form Atm} :
      WLProvable L (A.imp B) → WLProvable L ((Form.dia A).imp (Form.dia B))
  | axNBox (hN : L.hasN = true) : WLProvable L (Form.box Form.top)
  | axCBox (hC : L.hasC = true) (A B : Form Atm) :
      WLProvable L (((Form.box A).and (Form.box B)).imp (Form.box (A.and B)))
  | axKDia (hC : L.hasC = true) (A B : Form Atm) :
      WLProvable L ((Form.box (A.imp B)).imp ((Form.dia A).imp (Form.dia B)))
  | axPDia (hP : L.hasDirectP = true) : WLProvable L (Form.dia Form.top)
  | axD (hD : L.hasD = true) (A : Form Atm) : WLProvable L ((Form.box A).imp (Form.dia A))
  | axTBox (hT : L.hasT = true) (A : Form Atm) : WLProvable L ((Form.box A).imp A)
  | axTDia (hT : L.hasT = true) (A : Form Atm) : WLProvable L (A.imp (Form.dia A))

namespace WLProvable

section Core

variable {Atm : Type u} {L : ModalSystem} {Γ : Set (Form Atm)} {A B C D X : Form Atm}

/-- Lifting an intuitionistic propositional derivation `Γ ⊢_IPL A` into `WLProvable L` whenever
every hypothesis in `Γ` is provable in `WLProvable L`. -/
theorem liftIPL (h : IPLProves Γ A) (hΓ : ∀ B ∈ Γ, WLProvable L B) : WLProvable L A := by
  induction h with
  | hyp hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a

/-- Embedding intuitionistic propositional theorems (`∅ ⊢_IPL A`) into `WLProvable L`. -/
theorem of_ipl (h : IPLProves ∅ A) : WLProvable L A :=
  liftIPL h fun _ hm ↦ False.elim (Set.notMem_empty _ hm)

private lemma liftIPL₁ {P R : Form Atm} (h : IPLProves {P} R) (hP : WLProvable L P) :
    WLProvable L R :=
  liftIPL h fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]; exact hP

private lemma liftIPL₂ {P Q R : Form Atm} (h : IPLProves {P, Q} R)
    (hP : WLProvable L P) (hQ : WLProvable L Q) : WLProvable L R :=
  liftIPL h fun _ hm ↦ by
    rcases Set.mem_insert_iff.mp hm with rfl | hm'
    · exact hP
    · rw [Set.mem_singleton_iff.mp hm']; exact hQ

/-- Reflexivity of implication `⊢_{WL} A → A`. -/
theorem imp_refl (A : Form Atm) : WLProvable L (A.imp A) :=
  of_ipl (IPLProves.imp_refl A)

/-- Transitivity of implication in `WLProvable L`. -/
theorem imp_trans (h₁ : WLProvable L (A.imp B)) (h₂ : WLProvable L (B.imp C)) :
    WLProvable L (A.imp C) :=
  liftIPL₂ (IPLProves.imp_trans (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) h₁ h₂

/-- Provability of verum `⊢_{WL} ⊤`. -/
theorem top : WLProvable L (Form.top : Form Atm) :=
  of_ipl IPLProves.top

/-- Monotonicity of conjunction in `WLProvable L`. -/
theorem and_mono (h₁ : WLProvable L (A.imp C)) (h₂ : WLProvable L (B.imp D)) :
    WLProvable L ((A.and B).imp (C.and D)) :=
  liftIPL₂ (IPLProves.and_mono (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) h₁ h₂

/-- Conjunction in consequent `(X → A) → (X → B) → (X → A ∧ B)` in `WLProvable L`. -/
theorem imp_and (h₁ : WLProvable L (X.imp A)) (h₂ : WLProvable L (X.imp B)) :
    WLProvable L (X.imp (A.and B)) :=
  liftIPL₂ (IPLProves.imp_and_iff.mpr ⟨.hyp (Set.mem_insert _ _),
    .hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩) h₁ h₂

/-- Currying `(A ∧ B → C) → (A → B → C)` in `WLProvable L`. -/
theorem and_imp (h : WLProvable L ((A.and B).imp C)) : WLProvable L (A.imp (B.imp C)) :=
  liftIPL₁ (IPLProves.and_imp_iff.mp (.hyp (Set.mem_singleton _))) h

/-- Contraposition `(A → B) → (¬B → ¬A)` in `WLProvable L`. -/
theorem contrapos (h : WLProvable L (A.imp B)) : WLProvable L (B.neg.imp A.neg) :=
  liftIPL₁ (IPLProves.contrapos (.hyp (Set.mem_singleton _))) h

end Core

section BasicResults

variable {L L₁ L₂ : ModalSystem}

/-- Admissibility of `Rdual_∧` (`prop:basic res w`, part (i)):
`⊢_{WL} ¬(A ∧ B)` implies `⊢_{WL} ¬(□A ∧ ◇B)`. -/
theorem rdualAnd {Atm : Type u} {A B : Form Atm} (h : WLProvable L (A.and B).neg) :
    WLProvable L ((Form.box A).and (Form.dia B)).neg := by
  have h1 : WLProvable L ((Form.dia B).imp (Form.dia A.neg)) :=
    .monDia (.mp (of_ipl (IPLProves.neg_and_imp_imp_neg A B)) h)
  have h2 : WLProvable L ((Form.box A).imp (Form.dia B).neg) :=
    imp_trans (.mp (of_ipl (IPLProves.neg_and_imp_imp_neg_left (Form.box A) (Form.dia A.neg)))
      (.axDualAnd A)) (contrapos h1)
  exact imp_trans (of_ipl (IPLProves.and_comm (Form.box A) (Form.dia B)))
    (.mp (of_ipl (IPLProves.imp_neg_imp_neg_and (Form.dia B) (Form.box A))) h2)

/-- Admissibility of necessitation `nec` (`prop:basic res w`, part (ii)) when `L.hasN = true`. -/
theorem nec {Atm : Type u} {A : Form Atm} (hN : L.hasN = true) (h : WLProvable L A) :
    WLProvable L (Form.box A) :=
  .mp (.monBox (.mp (.axI1 A Form.top) h)) (.axNBox hN)

/-- Derivability of `N_◇` (`¬◇⊥`, `prop:basic res w`, part (iii)) when `L.hasN = true`. -/
theorem axNDia {Atm : Type u} (hN : L.hasN = true) :
    WLProvable L (Form.dia (Form.bot : Form Atm)).neg :=
  .mp (.mp (of_ipl (IPLProves.neg_and_imp_imp_neg_left (Form.box Form.top) (Form.dia Form.bot)))
    (rdualAnd (of_ipl (IPLProves.axC2 Form.top Form.bot)))) (.axNBox hN)

/-- Derivability of `K_□` (`prop:basic res w`, part (iv)) when `L.hasC = true`. -/
theorem axKBox {Atm : Type u} (hC : L.hasC = true) (A B : Form Atm) :
    WLProvable L ((Form.box (A.imp B)).imp ((Form.box A).imp (Form.box B))) := by
  have h1 : WLProvable L (((A.imp B).and A).imp B) := of_ipl (by
    rw [← IPLProves.deduction]
    have hAB := IPLProves.hyp (Set.mem_insert ((A.imp B).and A) ∅)
    exact .mp (IPLProves.and_elim_left hAB) (IPLProves.and_elim_right hAB))
  exact and_imp (imp_trans (.axCBox hC (A.imp B) A) (.monBox h1))

/-- Derivability of `P_◇` (`◇⊤`, `prop:basic res w`, part (vi)) when `L.hasN = true` and
`L.hasD = true` (covering `WMND` and `WKD` where `hasDirectP = false`). -/
theorem axPDia_of_hasN_hasD {Atm : Type u} (hN : L.hasN = true) (hD : L.hasD = true) :
    WLProvable L (Form.dia (Form.top : Form Atm)) :=
  .mp (.axD hD Form.top) (.axNBox hN)

/-- Effective derivability of `P_◇` (`◇⊤`) whenever `L.hasEffectiveP = true`. -/
theorem axPDia_of_hasEffectiveP {Atm : Type u} (hP : L.hasEffectiveP = true) :
    WLProvable L (Form.dia (Form.top : Form Atm)) := by
  cases L <;> first
    | exact absurd hP (by decide)
    | exact .axPDia (by decide)
    | exact axPDia_of_hasN_hasD (by decide) (by decide)
    | exact .mp (.axTDia (by decide) Form.top) top

/-- Derivability of `P_□` (`¬□⊥`, `prop:basic res w`, part (v)) when `L.hasEffectiveP = true`. -/
theorem axPBox {Atm : Type u} (hP : L.hasEffectiveP = true) :
    WLProvable L (Form.box (Form.bot : Form Atm)).neg :=
  .mp (.mp (of_ipl (IPLProves.neg_and_imp_imp_neg (Form.box Form.bot) (Form.dia Form.top)))
    (rdualAnd (of_ipl (IPLProves.axC1 Form.bot Form.top)))) (axPDia_of_hasEffectiveP hP)

/-- Effective derivability of `D` (`□A → ◇A`) whenever `L.hasEffectiveD = true` (covering `*D`
directly and `*T` via `□A → A → ◇A`). -/
theorem axD_of_hasEffectiveD {Atm : Type u} (hD : L.hasEffectiveD = true) (A : Form Atm) :
    WLProvable L ((Form.box A).imp (Form.dia A)) := by
  cases L <;> first
    | exact absurd hD (by decide)
    | exact .axD (by decide) A
    | exact imp_trans (.axTBox (by decide) A) (.axTDia (by decide) A)

/-- Generalized agglomeration for nonempty multisets `⊢_{WL} ⋀(□Γ) → □(⋀Γ)` when
`L.hasC = true` and `Γ ≠ 0`. -/
theorem cBox_multiset {Atm : Type u} (hC : L.hasC = true) {Γ : Multiset (Form Atm)}
    (hΓ : Γ ≠ 0) :
    WLProvable L ((conjMultiset (boxMultiset Γ)).imp (Form.box (conjMultiset Γ))) := by
  induction Γ using Multiset.induction_on with
  | empty => exact absurd rfl hΓ
  | cons A Δ ih =>
    by_cases hΔ : Δ = 0
    · subst hΔ
      rw [Multiset.cons_zero, boxMultiset_singleton, conjMultiset_singleton,
        conjMultiset_singleton]
      exact imp_refl (.box A)
    · have ihΔ := ih hΔ
      rw [boxMultiset_cons]
      refine imp_trans
        (of_ipl (IPLProves.conjMultiset_cons (.box A) (boxMultiset Δ)).biimp_elim_left) ?_
      refine imp_trans (and_mono (imp_refl (.box A)) ihΔ) ?_
      exact imp_trans (.axCBox hC A (conjMultiset Δ))
        (.monBox (of_ipl (IPLProves.conjMultiset_cons A Δ).biimp_elim_right))

private lemma hasEffectiveP_of_hasDirectP {L : ModalSystem} (h : L.hasDirectP = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd h (by decide) | decide

private lemma hasEffectiveD_of_hasD {L : ModalSystem} (h : L.hasD = true) :
    L.hasEffectiveD = true := by
  cases L <;> first | exact absurd h (by decide) | decide

/-- Monotonicity of `WLProvable` along the system inclusion order `L₁ ≤ L₂` (Fig. 6). -/
theorem mono {Atm : Type u} {A : Form Atm} (hle : L₁ ≤ L₂) (h : WLProvable L₁ A) :
    WLProvable L₂ A := by
  have hle' := ModalSystem.le_iff.mp hle
  induction h with
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a
  | axDualAnd a => exact .axDualAnd a
  | monBox _ ih => exact .monBox ih
  | monDia _ ih => exact .monDia ih
  | axNBox hN => exact .axNBox (hle'.1 hN)
  | axCBox hC a b => exact .axCBox (hle'.2.1 hC) a b
  | axKDia hC a b => exact .axKDia (hle'.2.1 hC) a b
  | axPDia hP => exact axPDia_of_hasEffectiveP (hle'.2.2.1 (hasEffectiveP_of_hasDirectP hP))
  | axD hD a => exact axD_of_hasEffectiveD (hle'.2.2.2.1 (hasEffectiveD_of_hasD hD)) a
  | axTBox hT a => exact .axTBox (hle'.2.2.2.2 hT) a
  | axTDia hT a => exact .axTDia (hle'.2.2.2.2 hT) a

end BasicResults

end WLProvable

/-! ### Equivalence with Wijesekera's Original `WK` Axiomatization -/

/-- Wijesekera's original Hilbert axiomatization of `WK`: `IPL + nec + K_□ + K_◇ + N_◇`. -/
inductive WKOrigProvable {Atm : Type u} : Form Atm → Prop where
  | mp {A B : Form Atm} : WKOrigProvable (A.imp B) → WKOrigProvable A → WKOrigProvable B
  | axI1 (A B : Form Atm) : WKOrigProvable (A.imp (B.imp A))
  | axI2 (A B C : Form Atm) : WKOrigProvable ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axC1 (A B : Form Atm) : WKOrigProvable ((A.and B).imp A)
  | axC2 (A B : Form Atm) : WKOrigProvable ((A.and B).imp B)
  | axC3 (A B : Form Atm) : WKOrigProvable (A.imp (B.imp (A.and B)))
  | axD1 (A B : Form Atm) : WKOrigProvable (A.imp (A.or B))
  | axD2 (A B : Form Atm) : WKOrigProvable (B.imp (A.or B))
  | axD3 (A B C : Form Atm) : WKOrigProvable ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | axEFQ (A : Form Atm) : WKOrigProvable (Form.bot.imp A)
  | nec {A : Form Atm} : WKOrigProvable A → WKOrigProvable (Form.box A)
  | axKBox (A B : Form Atm) :
      WKOrigProvable ((Form.box (A.imp B)).imp ((Form.box A).imp (Form.box B)))
  | axKDia (A B : Form Atm) :
      WKOrigProvable ((Form.box (A.imp B)).imp ((Form.dia A).imp (Form.dia B)))
  | axNDia : WKOrigProvable (Form.dia Form.bot).neg

namespace WKOrigProvable

variable {Atm : Type u} {Γ : Set (Form Atm)} {A : Form Atm}

/-- Lifting an intuitionistic propositional derivation `Γ ⊢_IPL A` into `WKOrigProvable`. -/
theorem liftIPL (h : IPLProves Γ A) (hΓ : ∀ B ∈ Γ, WKOrigProvable B) : WKOrigProvable A := by
  induction h with
  | hyp hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a

/-- Embedding intuitionistic propositional theorems (`∅ ⊢_IPL A`) into `WKOrigProvable`. -/
theorem of_ipl (h : IPLProves ∅ A) : WKOrigProvable A :=
  liftIPL h fun _ hm ↦ False.elim (Set.notMem_empty _ hm)

end WKOrigProvable

private lemma wkOrig_imp_trans {Atm : Type u} {A B C : Form Atm}
    (h₁ : WKOrigProvable (A.imp B)) (h₂ : WKOrigProvable (B.imp C)) :
    WKOrigProvable (A.imp C) :=
  .mp (.mp (.axI2 A B C) (.mp (.axI1 (B.imp C) A) h₂)) h₁

/-- Equivalence between Wijesekera's original axiomatization `WKOrigProvable` and
`WLProvable .K`. -/
theorem wkOrigProvable_iff_wlProvable_K {Atm : Type u} {A : Form Atm} :
    WKOrigProvable A ↔ WLProvable .K A := by
  constructor
  · intro h
    induction h with
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axI1 a b => exact .axI1 a b
    | axI2 a b c => exact .axI2 a b c
    | axC1 a b => exact .axC1 a b
    | axC2 a b => exact .axC2 a b
    | axC3 a b => exact .axC3 a b
    | axD1 a b => exact .axD1 a b
    | axD2 a b => exact .axD2 a b
    | axD3 a b c => exact .axD3 a b c
    | axEFQ a => exact .axEFQ a
    | nec _ ih => exact WLProvable.nec (by decide) ih
    | axKBox a b => exact WLProvable.axKBox (by decide) a b
    | axKDia a b => exact .axKDia (by decide) a b
    | axNDia => exact WLProvable.axNDia (by decide)
  · intro h
    induction h with
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axI1 a b => exact .axI1 a b
    | axI2 a b c => exact .axI2 a b c
    | axC1 a b => exact .axC1 a b
    | axC2 a b => exact .axC2 a b
    | axC3 a b => exact .axC3 a b
    | axD1 a b => exact .axD1 a b
    | axD2 a b => exact .axD2 a b
    | axD3 a b c => exact .axD3 a b c
    | axEFQ a => exact .axEFQ a
    | axDualAnd a =>
      have h1 : WKOrigProvable ((Form.box a).imp ((Form.dia a.neg).imp (Form.dia Form.bot))) :=
        wkOrig_imp_trans
          (.mp (.axKBox _ _) (.nec (WKOrigProvable.of_ipl (IPLProves.double_neg_intro a))))
          (.axKDia a.neg Form.bot)
      have h2 : IPLProves {(Form.box a).imp ((Form.dia a.neg).imp (Form.dia Form.bot))}
          ((Form.dia Form.bot).neg.imp ((Form.box a).and (Form.dia a.neg)).neg) :=
        IPLProves.contrapos (IPLProves.and_imp_iff.mpr (.hyp (Set.mem_singleton _)))
      exact .mp (WKOrigProvable.liftIPL h2 fun _ hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]; exact h1) .axNDia
    | monBox _ ih => exact .mp (.axKBox _ _) (.nec ih)
    | monDia _ ih => exact .mp (.axKDia _ _) (.nec ih)
    | axNBox _ => exact .nec (WKOrigProvable.of_ipl IPLProves.top)
    | axCBox _ a b =>
      have h1 := wkOrig_imp_trans
        (.mp (.axKBox _ _) (.nec (.axC3 a b))) (.axKBox b (a.and b))
      exact WKOrigProvable.liftIPL
        (IPLProves.and_imp_iff.mpr (.hyp (Set.mem_singleton _))) fun _ hm ↦ by
          rw [Set.mem_singleton_iff.mp hm]; exact h1
    | axKDia _ a b => exact .axKDia a b
    | axPDia hP => exact absurd hP (by decide)
    | axD hD _ => exact absurd hD (by decide)
    | axTBox hT _ => exact absurd hT (by decide)
    | axTDia hT _ => exact absurd hT (by decide)

/-! ### Deducibility from Sets of Formulas -/

/-- Deducibility `Φ ⊢_{WL} A` in `WLProvable L` from an assumption set `Φ`: there exists a finite
subset `Γ ⊆ Φ` such that `⊢_{WL} ⋀Γ → A`. -/
def WLDeduces {Atm : Type u} (L : ModalSystem) (Φ : Set (Form Atm)) (A : Form Atm) : Prop :=
  ∃ Γ : Finset (Form Atm), (↑Γ : Set (Form Atm)) ⊆ Φ ∧
    WLProvable L ((conjMultiset Γ.val).imp A)

/-- Definitional expansion of `WLDeduces`. -/
lemma wlDeduces_def {Atm : Type u} (L : ModalSystem) (Φ : Set (Form Atm)) (A : Form Atm) :
    WLDeduces L Φ A = ∃ Γ : Finset (Form Atm),
      (↑Γ : Set (Form Atm)) ⊆ Φ ∧ WLProvable L ((conjMultiset Γ.val).imp A) := rfl

/-- Characterization of `WLDeduces L Φ A`. -/
theorem wlDeduces_iff {Atm : Type u} {L : ModalSystem} {Φ : Set (Form Atm)} {A : Form Atm} :
    WLDeduces L Φ A ↔ ∃ Γ : Finset (Form Atm),
      (↑Γ : Set (Form Atm)) ⊆ Φ ∧ WLProvable L ((conjMultiset Γ.val).imp A) := Iff.rfl

private lemma conjMultiset_mono_of_subset {Atm : Type u} {L : ModalSystem}
    {Δ₁ Δ₂ : Multiset (Form Atm)} (hsub : ∀ C ∈ Δ₁, C ∈ Δ₂) :
    WLProvable L ((conjMultiset Δ₂).imp (conjMultiset Δ₁)) := by
  refine WLProvable.of_ipl ?_
  rw [← IPLProves.deduction, conjMultiset_def]
  refine IPLProves.conjList_intro fun C hC ↦ ?_
  have hmem : C ∈ Δ₂ := hsub C (Multiset.mem_toList.mp hC)
  exact .mp ((IPLProves.conjMultiset_mem hmem).mono (Set.subset_insert _ _))
    (.hyp (Set.mem_insert _ _))

private lemma conjList_imp_of_forall {Atm : Type u} {L : ModalSystem}
    {l : List (Form Atm)} {X : Form Atm} (h : ∀ B ∈ l, WLProvable L (X.imp B)) :
    WLProvable L (X.imp (conjList l)) := by
  induction l with
  | nil =>
    rw [conjList_nil]
    exact .mp (.axI1 Form.top X) WLProvable.top
  | cons B tl ih =>
    cases tl with
    | nil =>
      rw [conjList_singleton]
      exact h B List.mem_cons_self
    | cons C tl' =>
      rw [conjList_cons_cons]
      exact WLProvable.imp_and (h B List.mem_cons_self)
        (ih fun D hD ↦ h D (List.mem_cons_of_mem B hD))

/-- Characterization of `WLDeduces L Φ A` using finite lists of hypotheses. -/
theorem wlDeduces_iff_exists_list {Atm : Type u} {L : ModalSystem} {Φ : Set (Form Atm)}
    {A : Form Atm} :
    WLDeduces L Φ A ↔
      ∃ l : List (Form Atm), (∀ B ∈ l, B ∈ Φ) ∧ WLProvable L ((conjList l).imp A) := by
  constructor
  · rintro ⟨Γ, hΓ, hp⟩
    refine ⟨Γ.val.toList, fun B hB ↦ hΓ (Multiset.mem_toList.mp hB), ?_⟩
    rwa [← conjMultiset_def]
  · rintro ⟨l, hl, hp⟩
    classical
    refine ⟨l.toFinset, fun B hB ↦ hl B (List.mem_toFinset.mp (Finset.mem_coe.mp hB)), ?_⟩
    refine WLProvable.imp_trans (WLProvable.of_ipl ?_) hp
    rw [← IPLProves.deduction]
    refine IPLProves.conjList_intro fun B hB ↦ ?_
    have hmem : B ∈ l.toFinset.val := List.mem_toFinset.mpr hB
    exact .mp ((IPLProves.conjMultiset_mem hmem).mono (Set.subset_insert _ _))
      (.hyp (Set.mem_insert _ _))

namespace WLDeduces

variable {Atm : Type u} {L L₁ L₂ : ModalSystem} {Φ Φ₁ Φ₂ Ψ : Set (Form Atm)} {A B C : Form Atm}

/-- Hypothesis rule in `WLDeduces`. -/
theorem hyp (h : A ∈ Φ) : WLDeduces L Φ A := by
  refine ⟨{A}, ?_, ?_⟩
  · rw [Finset.coe_singleton]
    exact Set.singleton_subset_iff.mpr h
  · change WLProvable L ((conjMultiset ({A} : Multiset (Form Atm))).imp A)
    rw [conjMultiset_singleton]
    exact WLProvable.imp_refl A

/-- Embedding `WLProvable L A` into `WLDeduces L Φ A`. -/
theorem of_wlProvable (h : WLProvable L A) : WLDeduces L Φ A := by
  refine ⟨∅, ?_, ?_⟩
  · rw [Finset.coe_empty]
    exact Set.empty_subset _
  · change WLProvable L ((conjMultiset (0 : Multiset (Form Atm))).imp A)
    rw [conjMultiset_zero]
    exact .mp (.axI1 A Form.top) h

/-- Monotonicity of `WLDeduces` under assumption-set inclusion. -/
theorem mono (hsub : Φ₁ ⊆ Φ₂) (h : WLDeduces L Φ₁ A) : WLDeduces L Φ₂ A :=
  let ⟨Γ, hΓ, hp⟩ := h
  ⟨Γ, hΓ.trans hsub, hp⟩

/-- Monotonicity of `WLDeduces` along the modal system inclusion order `L₁ ≤ L₂`. -/
theorem mono_system (hle : L₁ ≤ L₂) (h : WLDeduces L₁ Φ A) : WLDeduces L₂ Φ A :=
  let ⟨Γ, hΓ, hp⟩ := h
  ⟨Γ, hΓ, hp.mono hle⟩

/-- Modus ponens in `WLDeduces`. -/
theorem mp (h₁ : WLDeduces L Φ (A.imp B)) (h₂ : WLDeduces L Φ A) : WLDeduces L Φ B := by
  classical
  obtain ⟨Γ₁, hΓ₁, hp₁⟩ := h₁
  obtain ⟨Γ₂, hΓ₂, hp₂⟩ := h₂
  refine ⟨Γ₁ ∪ Γ₂, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hΓ₁ hΓ₂
  · have hm₁ : WLProvable L ((conjMultiset (Γ₁ ∪ Γ₂).val).imp (conjMultiset Γ₁.val)) :=
      conjMultiset_mono_of_subset fun C hC ↦ Finset.subset_union_left hC
    have hm₂ : WLProvable L ((conjMultiset (Γ₁ ∪ Γ₂).val).imp (conjMultiset Γ₂.val)) :=
      conjMultiset_mono_of_subset fun C hC ↦ Finset.subset_union_right hC
    exact .mp (.mp (.axI2 _ A B) (WLProvable.imp_trans hm₁ hp₁)) (WLProvable.imp_trans hm₂ hp₂)

/-- Deduction theorem for `WLDeduces`: `insert B Φ ⊢_{WL} A ↔ Φ ⊢_{WL} B → A`. -/
theorem deduction : WLDeduces L (insert B Φ) A ↔ WLDeduces L Φ (B.imp A) := by
  classical
  constructor
  · rintro ⟨Γ, hΓ, hp⟩
    refine ⟨Γ.erase B, fun C hC ↦ ?_, ?_⟩
    · rcases Finset.mem_erase.mp (Finset.mem_coe.mp hC) with ⟨hne, hmem⟩
      exact (Set.mem_insert_iff.mp (hΓ hmem)).resolve_left hne
    · have hsub : ∀ C ∈ Γ.val, C ∈ B ::ₘ (Γ.erase B).val := fun C hC ↦ by
        by_cases hCB : C = B
        · subst hCB; exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem (Finset.mem_erase.mpr ⟨hCB, hC⟩)
      have h1 := WLProvable.imp_trans
        (WLProvable.of_ipl (IPLProves.conjMultiset_cons B (Γ.erase B).val).biimp_elim_right)
        (conjMultiset_mono_of_subset (L := L) hsub)
      exact WLProvable.and_imp (WLProvable.imp_trans
        (WLProvable.of_ipl (IPLProves.and_comm _ _)) (WLProvable.imp_trans h1 hp))
  · rintro ⟨Γ, hΓ, hp⟩
    refine ⟨insert B Γ, by rw [Finset.coe_insert]; exact Set.insert_subset_insert hΓ, ?_⟩
    have hsub : ∀ C ∈ B ::ₘ Γ.val, C ∈ (insert B Γ).val := fun C hC ↦ by
      rcases Multiset.mem_cons.mp hC with rfl | hmem
      · exact Finset.mem_insert_self C Γ
      · exact Finset.mem_insert_of_mem hmem
    have h1 := WLProvable.imp_trans (conjMultiset_mono_of_subset (L := L) hsub)
      (WLProvable.of_ipl (IPLProves.conjMultiset_cons B Γ.val).biimp_elim_left)
    exact .mp (.mp (.axI2 _ B A)
      (WLProvable.imp_trans (WLProvable.imp_trans h1 (.axC2 B _)) hp))
      (WLProvable.imp_trans h1 (.axC1 B _))

/-- Disjunction elimination in `WLDeduces`. -/
theorem or_elim (h₁ : WLDeduces L Φ (A.imp C)) (h₂ : WLDeduces L Φ (B.imp C))
    (h₃ : WLDeduces L Φ (A.or B)) : WLDeduces L Φ C :=
  ((of_wlProvable (.axD3 A B C)).mp h₁ |>.mp h₂).mp h₃

/-- Cut / transitivity for `WLDeduces`: if `Ψ ⊢_{WL} A` and every `B ∈ Ψ` satisfies
`Φ ⊢_{WL} B`, then `Φ ⊢_{WL} A`. -/
theorem of_forall (hΨ : WLDeduces L Ψ A) (hΦ : ∀ B ∈ Ψ, WLDeduces L Φ B) :
    WLDeduces L Φ A := by
  classical
  obtain ⟨Γ, hΓΨ, hp⟩ := hΨ
  let cs : Form Atm → Finset (Form Atm) := fun B ↦
    if hB : B ∈ Γ then Classical.choose (hΦ B (hΓΨ hB)) else ∅
  refine ⟨Γ.biUnion cs, fun C hC ↦ ?_, WLProvable.imp_trans ?_ hp⟩
  · obtain ⟨B, hB, hCB⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hC)
    dsimp only [cs] at hCB; split_ifs at hCB
    exact (Classical.choose_spec (hΦ B (hΓΨ hB))).1 hCB
  · rw [conjMultiset_def]
    refine conjList_imp_of_forall fun B hB ↦ ?_
    have hB' : B ∈ Γ := Multiset.mem_toList.mp hB
    have hspec := Classical.choose_spec (hΦ B (hΓΨ hB'))
    have hsub : ∀ C ∈ (Classical.choose (hΦ B (hΓΨ hB'))).val,
        C ∈ (Γ.biUnion cs).val := fun C hC ↦
      Finset.subset_biUnion_of_mem cs hB' (by dsimp only [cs]; split_ifs; exact hC)
    exact WLProvable.imp_trans (conjMultiset_mono_of_subset hsub) hspec.2

end WLDeduces

/-! ### Classical Extension `WL + (A ∨ ¬A) + (□A ∨ ◇¬A)` -/

/-- Extension of `WLProvable L` with excluded middle `A ∨ ¬A` (`axEM`) and disjunctive modal
duality `□A ∨ ◇¬A` (`axDualOr`), equivalent to the corresponding classical modal logic `L`. -/
inductive WLPlusEMDualProvable {Atm : Type u} (L : ModalSystem) : Form Atm → Prop where
  | mp {A B : Form Atm} :
      WLPlusEMDualProvable L (A.imp B) → WLPlusEMDualProvable L A → WLPlusEMDualProvable L B
  | axI1 (A B : Form Atm) : WLPlusEMDualProvable L (A.imp (B.imp A))
  | axI2 (A B C : Form Atm) :
      WLPlusEMDualProvable L ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axC1 (A B : Form Atm) : WLPlusEMDualProvable L ((A.and B).imp A)
  | axC2 (A B : Form Atm) : WLPlusEMDualProvable L ((A.and B).imp B)
  | axC3 (A B : Form Atm) : WLPlusEMDualProvable L (A.imp (B.imp (A.and B)))
  | axD1 (A B : Form Atm) : WLPlusEMDualProvable L (A.imp (A.or B))
  | axD2 (A B : Form Atm) : WLPlusEMDualProvable L (B.imp (A.or B))
  | axD3 (A B C : Form Atm) :
      WLPlusEMDualProvable L ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | axEFQ (A : Form Atm) : WLPlusEMDualProvable L (Form.bot.imp A)
  | axDualAnd (A : Form Atm) : WLPlusEMDualProvable L ((Form.box A).and (Form.dia A.neg)).neg
  | monBox {A B : Form Atm} :
      WLPlusEMDualProvable L (A.imp B) → WLPlusEMDualProvable L ((Form.box A).imp (Form.box B))
  | monDia {A B : Form Atm} :
      WLPlusEMDualProvable L (A.imp B) → WLPlusEMDualProvable L ((Form.dia A).imp (Form.dia B))
  | axNBox (hN : L.hasN = true) : WLPlusEMDualProvable L (Form.box Form.top)
  | axCBox (hC : L.hasC = true) (A B : Form Atm) :
      WLPlusEMDualProvable L (((Form.box A).and (Form.box B)).imp (Form.box (A.and B)))
  | axKDia (hC : L.hasC = true) (A B : Form Atm) :
      WLPlusEMDualProvable L ((Form.box (A.imp B)).imp ((Form.dia A).imp (Form.dia B)))
  | axPDia (hP : L.hasDirectP = true) : WLPlusEMDualProvable L (Form.dia Form.top)
  | axD (hD : L.hasD = true) (A : Form Atm) :
      WLPlusEMDualProvable L ((Form.box A).imp (Form.dia A))
  | axTBox (hT : L.hasT = true) (A : Form Atm) : WLPlusEMDualProvable L ((Form.box A).imp A)
  | axTDia (hT : L.hasT = true) (A : Form Atm) : WLPlusEMDualProvable L (A.imp (Form.dia A))
  | axEM (A : Form Atm) : WLPlusEMDualProvable L (A.or A.neg)
  | axDualOr (A : Form Atm) : WLPlusEMDualProvable L ((Form.box A).or (Form.dia A.neg))

namespace WLPlusEMDualProvable

variable {Atm : Type u} {L L₁ L₂ : ModalSystem} {Γ : Set (Form Atm)} {A : Form Atm}

/-- Embedding `WLProvable L A` into `WLPlusEMDualProvable L A`. -/
theorem of_wl (h : WLProvable L A) : WLPlusEMDualProvable L A := by
  induction h with
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a
  | axDualAnd a => exact .axDualAnd a
  | monBox _ ih => exact .monBox ih
  | monDia _ ih => exact .monDia ih
  | axNBox hN => exact .axNBox hN
  | axCBox hC a b => exact .axCBox hC a b
  | axKDia hC a b => exact .axKDia hC a b
  | axPDia hP => exact .axPDia hP
  | axD hD a => exact .axD hD a
  | axTBox hT a => exact .axTBox hT a
  | axTDia hT a => exact .axTDia hT a

private lemma liftIPL (h : IPLProves Γ A) (hΓ : ∀ B ∈ Γ, WLPlusEMDualProvable L B) :
    WLPlusEMDualProvable L A := by
  induction h with
  | hyp hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a

/-- Lifting a classical propositional derivation `Γ ⊢_CPL A` into `WLPlusEMDualProvable L`
whenever every hypothesis in `Γ` is provable in `WLPlusEMDualProvable L`. -/
theorem liftCPL (h : CPLProves Γ A) (hΓ : ∀ B ∈ Γ, WLPlusEMDualProvable L B) :
    WLPlusEMDualProvable L A := by
  rw [cplProves_def] at h
  refine liftIPL h fun B hB ↦ ?_
  rcases hB with hBΓ | hBem
  · exact hΓ B hBΓ
  · obtain ⟨C, rfl⟩ := mem_emSet_iff.mp hBem
    exact .axEM C

/-- Embedding classical propositional theorems (`∅ ⊢_CPL A`) into `WLPlusEMDualProvable L`. -/
theorem of_cpl (h : CPLProves ∅ A) : WLPlusEMDualProvable L A :=
  liftCPL h fun _ hm ↦ False.elim (Set.notMem_empty _ hm)

/-- Derivability of classical modal duality `□A ↔ ¬◇¬A` in `WLPlusEMDualProvable L`. -/
theorem axDual (A : Form Atm) :
    WLPlusEMDualProvable L ((Form.box A).biimp (Form.dia A.neg).neg) := by
  have hLR : WLPlusEMDualProvable L ((Form.box A).imp (Form.dia A.neg).neg) :=
    of_wl (.mp (WLProvable.of_ipl (IPLProves.neg_and_imp_imp_neg_left _ _)) (.axDualAnd A))
  have hDiaImp : WLPlusEMDualProvable L
      ((Form.dia A.neg).imp ((Form.dia A.neg).neg.imp (Form.box A))) :=
    of_wl (WLProvable.of_ipl (by
      rw [← IPLProves.deduction, ← IPLProves.deduction]
      exact IPLProves.ex_falso (.mp (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) _))
  exact .mp (.mp (.axC3 _ _) hLR)
    (.mp (.mp (.mp (.axD3 _ _ _) (.axI1 _ _)) hDiaImp) (.axDualOr A))

end WLPlusEMDualProvable

end Papers.arxiv_2210_09937
