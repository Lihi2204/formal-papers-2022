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

import Mathlib.Data.Multiset.ZeroCons

/-!
# Classical Modal Hilbert Calculi

Hilbert-style axiomatizations of the fourteen classical modal logics (`EM` through `KT`) studied
in Tiziano Dalmonte, *Wijesekera-style constructive modal logics* (`arXiv:2210.09937`), over the
bimodal language `Form Atm` (`Papers.arxiv-2210.09937.Syntax`).

Because both `□` (`Form.box`) and `◇` (`Form.dia`) are primitive connectives in `Form Atm` rather
than abbreviations of one another, the base axiomatization `ClassicalProvable` includes `monDia`
alongside `monBox` and `axDual` ($\Box A \leftrightarrow \neg \Diamond \neg A$). Without `monDia`,
one could not rewrite classically equivalent formulas such as $A \leftrightarrow \neg\neg A$ inside
$\Diamond$ to complete the duality $\Diamond A \leftrightarrow \neg \Box \neg A$ (`axDualDia`).

## Main declarations

- `Papers.arxiv_2210_09937.ClassicalProvable`: Hilbert derivability for all 14 classical modal
  systems parameterized by `L : ModalSystem`.
- `Papers.arxiv_2210_09937.ClassicalProvable.liftIPL`,
  `Papers.arxiv_2210_09937.ClassicalProvable.of_ipl`,
  `Papers.arxiv_2210_09937.ClassicalProvable.liftCPL`,
  `Papers.arxiv_2210_09937.ClassicalProvable.of_cpl`: embeddings of intuitionistic and classical
  propositional derivability.
- `Papers.arxiv_2210_09937.ClassicalProvable.axDualDia`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axDualAnd`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axDualOr`,
  `Papers.arxiv_2210_09937.ClassicalProvable.rdualAnd`,
  `Papers.arxiv_2210_09937.ClassicalProvable.rdualOr`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axNDia`,
  `Papers.arxiv_2210_09937.ClassicalProvable.nec`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axKBox`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axCDia`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axKDia`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axTDia`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axD_of_hasEffectiveD`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axPBox_of_hasEffectiveP`,
  `Papers.arxiv_2210_09937.ClassicalProvable.axPDia`,
  `Papers.arxiv_2210_09937.ClassicalProvable.cBox_multiset`,
  `Papers.arxiv_2210_09937.ClassicalProvable.mono`: derived modal laws, multiset agglomeration,
  and system-inclusion monotonicity.
- `Papers.arxiv_2210_09937.KStdProvable`,
  `Papers.arxiv_2210_09937.kStdProvable_iff_classicalProvable_K`: equivalence between the
  standard `N + K` axiomatization of `K` and `ClassicalProvable .K`.
- `Papers.arxiv_2210_09937.ClassicalDiaProvable`,
  `Papers.arxiv_2210_09937.classicalDiaProvable_iff`: equivalence between the $\Diamond$-primitive
  axiomatizations and `ClassicalProvable`.
- `Papers.arxiv_2210_09937.ClassicalMCPlusP`, `Papers.arxiv_2210_09937.ClassicalKPlusP`,
  `Papers.arxiv_2210_09937.classicalMCPlusP_iff_emcd`,
  `Papers.arxiv_2210_09937.classicalKPlusP_iff_kd`: coincidence of `EMC + P□` with `EMCD` and
  `K + P□` with `KD`.

## Source correspondence

- Classical modal axioms and rules (Sec. 2): `Papers.arxiv_2210_09937.ClassicalProvable`,
  `ClassicalProvable.axDualDia`, `ClassicalProvable.axDualAnd`, `ClassicalProvable.axDualOr`,
  `ClassicalProvable.axNDia`, `ClassicalProvable.nec`, `ClassicalProvable.axKBox`,
  `ClassicalProvable.axCDia`, `ClassicalProvable.axKDia`, `ClassicalProvable.axTDia`,
  `ClassicalProvable.axPDia`.
- Conjunctive and disjunctive duality rules (Sec. 2): `ClassicalProvable.rdualAnd`,
  `ClassicalProvable.rdualOr`.
- Fourteen classical modal logics and inclusion monotonicity (Sec. 2):
  `Papers.arxiv_2210_09937.ClassicalProvable`, `ClassicalProvable.mono`.
- Equivalence with standard `K`, $\Diamond$-based axiomatizations, and `EMC + P□` / `K + P□`
  coincidences (Sec. 2): `Papers.arxiv_2210_09937.KStdProvable`,
  `Papers.arxiv_2210_09937.kStdProvable_iff_classicalProvable_K`,
  `Papers.arxiv_2210_09937.ClassicalDiaProvable`,
  `Papers.arxiv_2210_09937.classicalDiaProvable_iff`,
  `Papers.arxiv_2210_09937.ClassicalMCPlusP`, `Papers.arxiv_2210_09937.ClassicalKPlusP`,
  `Papers.arxiv_2210_09937.classicalMCPlusP_iff_emcd`,
  `Papers.arxiv_2210_09937.classicalKPlusP_iff_kd`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Propositional Combinators and Closure Helpers -/

section Helpers

variable {Atm : Type u}

private lemma bot_neg_eq_top : (Form.bot : Form Atm).neg = Form.top := by
  rw [Form.neg_def, Form.top_def]

private theorem ipl_imp_trans {A B C : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) ((A.imp B).imp ((B.imp C).imp (A.imp C))) := by
  rw [← IPLProves.deduction, ← IPLProves.deduction]
  exact IPLProves.imp_trans (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.hyp (Set.mem_insert _ _))

private theorem ipl_contrapos {A B : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) ((A.imp B).imp (B.neg.imp A.neg)) := by
  rw [← IPLProves.deduction]
  exact IPLProves.contrapos (.hyp (Set.mem_insert _ _))

private theorem ipl_neg_swap {A B : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) ((A.imp B.neg).imp (B.imp A.neg)) := by
  rw [Form.neg_def, Form.neg_def, ← IPLProves.deduction, ← IPLProves.deduction,
    ← IPLProves.deduction]
  have h1 : IPLProves (insert A (insert B (insert (A.imp (B.imp .bot)) ∅)))
      (A.imp (B.imp .bot)) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hB : IPLProves (insert A (insert B (insert (A.imp (B.imp .bot)) ∅))) B :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hA : IPLProves (insert A (insert B (insert (A.imp (B.imp .bot)) ∅))) A :=
    .hyp (Set.mem_insert _ _)
  exact .mp (.mp h1 hA) hB

private theorem ipl_imp_neg_of_and_neg {A B : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) ((A.imp B.neg).imp (A.and B).neg) := by
  rw [Form.neg_def, Form.neg_def, ← IPLProves.deduction, ← IPLProves.deduction]
  have h1 : IPLProves (insert (A.and B) (insert (A.imp (B.imp .bot)) ∅)) (A.imp (B.imp .bot)) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hAB : IPLProves (insert (A.and B) (insert (A.imp (B.imp .bot)) ∅)) (A.and B) :=
    .hyp (Set.mem_insert _ _)
  exact .mp (.mp h1 (IPLProves.and_elim_left hAB)) (IPLProves.and_elim_right hAB)

private theorem ipl_neg_of_imp_pair {A B : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) ((A.imp B).imp ((A.imp B.neg).imp A.neg)) := by
  rw [Form.neg_def, Form.neg_def, ← IPLProves.deduction, ← IPLProves.deduction,
    ← IPLProves.deduction]
  have h1 : IPLProves (insert A (insert (A.imp (B.imp .bot)) (insert (A.imp B) ∅))) (A.imp B) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h2 : IPLProves (insert A (insert (A.imp (B.imp .bot)) (insert (A.imp B) ∅)))
      (A.imp (B.imp .bot)) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hA : IPLProves (insert A (insert (A.imp (B.imp .bot)) (insert (A.imp B) ∅))) A :=
    .hyp (Set.mem_insert _ _)
  exact .mp (.mp h2 hA) (.mp h1 hA)

private theorem ipl_and_mono {A B C D : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) ((A.imp C).imp ((B.imp D).imp ((A.and B).imp (C.and D)))) := by
  rw [← IPLProves.deduction, ← IPLProves.deduction]
  exact IPLProves.and_mono (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.hyp (Set.mem_insert _ _))

private theorem ipl_or_mono {A B C D : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) ((A.imp C).imp ((B.imp D).imp ((A.or B).imp (C.or D)))) := by
  rw [← IPLProves.deduction, ← IPLProves.deduction]
  exact IPLProves.or_mono (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.hyp (Set.mem_insert _ _))

private theorem ipl_and_mp {A B : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) (((A.imp B).and A).imp B) := by
  rw [← IPLProves.deduction]
  have h : IPLProves (insert ((A.imp B).and A) ∅) ((A.imp B).and A) := .hyp (Set.mem_insert _ _)
  exact .mp (IPLProves.and_elim_left h) (IPLProves.and_elim_right h)

private theorem ipl_curry {A B C : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) (((A.and B).imp C).imp (A.imp (B.imp C))) := by
  rw [← IPLProves.deduction]
  exact IPLProves.and_imp_iff.mp (.hyp (Set.mem_insert _ _))

private theorem ipl_uncurry {A B C : Form Atm} :
    IPLProves (∅ : Set (Form Atm)) ((A.imp (B.imp C)).imp ((A.and B).imp C)) := by
  rw [← IPLProves.deduction]
  exact IPLProves.and_imp_iff.mpr (.hyp (Set.mem_insert _ _))

private theorem ipl_top_neg_imp_bot :
    IPLProves (∅ : Set (Form Atm)) ((Form.top : Form Atm).neg.imp .bot) := by
  rw [Form.neg_def, ← IPLProves.deduction]
  exact .mp (.hyp (Set.mem_insert _ _)) IPLProves.top

private theorem ipl_and_neg_imp_bot (A : Form Atm) :
    IPLProves (∅ : Set (Form Atm)) ((A.and A.neg).imp .bot) := by
  rw [Form.neg_def, ← IPLProves.deduction]
  have h : IPLProves (insert (A.and (A.imp .bot)) ∅) (A.and (A.imp .bot)) :=
    .hyp (Set.mem_insert _ _)
  exact .mp (IPLProves.and_elim_right h) (IPLProves.and_elim_left h)

private theorem ipl_or_to_neg_imp (A B : Form Atm) :
    IPLProves (∅ : Set (Form Atm)) ((A.or B).imp (A.neg.imp B)) := by
  refine IPLProves.or_imp_iff.mpr ⟨?_, .axI1 B A.neg⟩
  rw [Form.neg_def, ← IPLProves.deduction, ← IPLProves.deduction]
  have hA : IPLProves (insert (A.imp .bot) (insert A ∅)) A :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hnA : IPLProves (insert (A.imp .bot) (insert A ∅)) (A.imp .bot) :=
    .hyp (Set.mem_insert _ _)
  exact IPLProves.ex_falso (.mp hnA hA) B

private theorem ipl_neg_or_of_neg_and_neg (A B : Form Atm) :
    IPLProves (∅ : Set (Form Atm)) ((A.neg.and B.neg).imp (A.or B).neg) := by
  rw [Form.neg_def (A.or B), ← IPLProves.deduction]
  have hneg : IPLProves (insert (A.neg.and B.neg) ∅) (A.neg.and B.neg) :=
    .hyp (Set.mem_insert _ _)
  exact IPLProves.or_imp_iff.mpr ⟨IPLProves.and_elim_left hneg, IPLProves.and_elim_right hneg⟩

private theorem ipl_bridge_contra {P Q R S : Form Atm} :
    IPLProves (∅ : Set (Form Atm))
      ((R.imp Q.neg).imp ((P.neg.imp S).imp ((P.imp Q).imp (R.imp S)))) := by
  rw [← IPLProves.deduction, ← IPLProves.deduction, ← IPLProves.deduction]
  have hrq : IPLProves (insert (P.imp Q) (insert (P.neg.imp S) (insert (R.imp Q.neg) ∅)))
      (R.imp Q.neg) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hps : IPLProves (insert (P.imp Q) (insert (P.neg.imp S) (insert (R.imp Q.neg) ∅)))
      (P.neg.imp S) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hpq : IPLProves (insert (P.imp Q) (insert (P.neg.imp S) (insert (R.imp Q.neg) ∅)))
      (P.imp Q) :=
    .hyp (Set.mem_insert _ _)
  exact IPLProves.imp_trans hrq (IPLProves.imp_trans (IPLProves.contrapos hpq) hps)

private theorem cpl_neg_and_neg_imp_neg_or (A B : Form Atm) :
    CPLProves (∅ : Set (Form Atm)) ((A.neg.and B.neg).imp (A.or B).neg) :=
  CPLProves.of_ipl (ipl_neg_or_of_neg_and_neg A B)

private theorem cpl_imp_or_of_neg_and_neg_imp {A B C : Form Atm} :
    CPLProves (∅ : Set (Form Atm)) (((A.neg.and B.neg).imp C.neg).imp (C.imp (A.or B))) := by
  rw [← CPLProves.deduction]
  let Γ := insert ((A.neg.and B.neg).imp C.neg) (∅ : Set (Form Atm))
  have hMain : CPLProves Γ ((A.neg.and B.neg).imp C.neg) := .hyp (Set.mem_insert _ _)
  have h1 : CPLProves Γ (C.neg.neg.imp (A.neg.and B.neg).neg) := by
    rw [cplProves_def] at hMain ⊢; exact IPLProves.contrapos hMain
  have h2 : CPLProves Γ ((A.neg.and B.neg).neg.imp (A.neg.neg.or B.neg.neg)) :=
    CPLProves.neg_and_imp_or A.neg B.neg
  have h3 : CPLProves Γ ((A.neg.neg.or B.neg.neg).imp (A.or B)) := by
    rw [cplProves_def]; exact IPLProves.or_mono (CPLProves.dne A) (CPLProves.dne B)
  have h0 : CPLProves Γ (C.imp C.neg.neg) := CPLProves.of_ipl (IPLProves.double_neg_intro C)
  rw [cplProves_def] at h0 h1 h2 h3 ⊢
  exact IPLProves.imp_trans h0 (IPLProves.imp_trans h1 (IPLProves.imp_trans h2 h3))

section Closed

variable {P : Form Atm → Prop}
  (hcpl : ∀ {X : Form Atm}, CPLProves ∅ X → P X)
  (hmp : ∀ {X Y : Form Atm}, P (X.imp Y) → P X → P Y)
include hcpl hmp

private theorem closed_trans {A B C : Form Atm} (h1 : P (A.imp B)) (h2 : P (B.imp C)) :
    P (A.imp C) :=
  hmp (hmp (hcpl (CPLProves.of_ipl ipl_imp_trans)) h1) h2

private theorem closed_contrapos {A B : Form Atm} (h : P (A.imp B)) : P (B.neg.imp A.neg) :=
  hmp (hcpl (CPLProves.of_ipl ipl_contrapos)) h

private theorem closed_neg_swap {A B : Form Atm} (h : P (A.imp B.neg)) : P (B.imp A.neg) :=
  hmp (hcpl (CPLProves.of_ipl ipl_neg_swap)) h

private theorem closed_and_mono {A B C D : Form Atm} (h1 : P (A.imp C)) (h2 : P (B.imp D)) :
    P ((A.and B).imp (C.and D)) :=
  hmp (hmp (hcpl (CPLProves.of_ipl ipl_and_mono)) h1) h2

private theorem closed_biimp_left {A B : Form Atm} (h : P (A.biimp B)) : P (A.imp B) :=
  hmp (hcpl (CPLProves.of_ipl (.axC1 (A.imp B) (B.imp A)))) h

private theorem closed_biimp_right {A B : Form Atm} (h : P (A.biimp B)) : P (B.imp A) :=
  hmp (hcpl (CPLProves.of_ipl (.axC2 (A.imp B) (B.imp A)))) h

private theorem closed_biimp_intro {A B : Form Atm} (h1 : P (A.imp B)) (h2 : P (B.imp A)) :
    P (A.biimp B) :=
  hmp (hmp (hcpl (CPLProves.of_ipl (.axC3 (A.imp B) (B.imp A)))) h1) h2

end Closed

end Helpers

/-! ### Classical Modal Hilbert Calculus `ClassicalProvable` -/

/-- Classical modal Hilbert derivability `⊢_L A` for the 14 modal systems `L : ModalSystem`.
Includes all intuitionistic propositional axioms, excluded middle (`axEM`), modus ponens (`mp`),
modal duality (`axDual`), monotonicity for both modalities (`monBox`, `monDia`, where `monDia`
completes `axDual` when `◇` is primitive), and the system-gated axioms `axNBox`, `axCBox`,
`axPBox`, `axD`, and `axTBox`. -/
inductive ClassicalProvable {Atm : Type u} (L : ModalSystem) : Form Atm → Prop where
  | axI1 (A B : Form Atm) : ClassicalProvable L (A.imp (B.imp A))
  | axI2 (A B C : Form Atm) :
      ClassicalProvable L ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axC1 (A B : Form Atm) : ClassicalProvable L ((A.and B).imp A)
  | axC2 (A B : Form Atm) : ClassicalProvable L ((A.and B).imp B)
  | axC3 (A B : Form Atm) : ClassicalProvable L (A.imp (B.imp (A.and B)))
  | axD1 (A B : Form Atm) : ClassicalProvable L (A.imp (A.or B))
  | axD2 (A B : Form Atm) : ClassicalProvable L (B.imp (A.or B))
  | axD3 (A B C : Form Atm) :
      ClassicalProvable L ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | axEFQ (A : Form Atm) : ClassicalProvable L (Form.bot.imp A)
  | axEM (A : Form Atm) : ClassicalProvable L (A.or A.neg)
  | mp {A B : Form Atm} :
      ClassicalProvable L (A.imp B) → ClassicalProvable L A → ClassicalProvable L B
  | axDual (A : Form Atm) : ClassicalProvable L ((Form.box A).biimp (Form.dia A.neg).neg)
  | monBox {A B : Form Atm} :
      ClassicalProvable L (A.imp B) → ClassicalProvable L ((Form.box A).imp (Form.box B))
  | monDia {A B : Form Atm} :
      ClassicalProvable L (A.imp B) → ClassicalProvable L ((Form.dia A).imp (Form.dia B))
  | axNBox (hN : L.hasN = true) : ClassicalProvable L (Form.box Form.top)
  | axCBox (hC : L.hasC = true) (A B : Form Atm) :
      ClassicalProvable L (((Form.box A).and (Form.box B)).imp (Form.box (A.and B)))
  | axPBox (hP : L.hasAxiomP = true) : ClassicalProvable L (Form.box Form.bot).neg
  | axD (hD : L.hasD = true) (A : Form Atm) :
      ClassicalProvable L ((Form.box A).imp (Form.dia A))
  | axTBox (hT : L.hasT = true) (A : Form Atm) :
      ClassicalProvable L ((Form.box A).imp A)

namespace ClassicalProvable

section Core

variable {Atm : Type u} {L : ModalSystem}

/-- Lifting intuitionistic propositional derivations from hypotheses provable in
`ClassicalProvable L`. -/
theorem liftIPL {Γ : Set (Form Atm)} {A : Form Atm}
    (h : IPLProves Γ A) (hΓ : ∀ B ∈ Γ, ClassicalProvable L B) : ClassicalProvable L A := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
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

/-- Embedding of intuitionistic propositional theorems into `ClassicalProvable L`. -/
theorem of_ipl {A : Form Atm} (h : IPLProves ∅ A) : ClassicalProvable L A :=
  liftIPL h fun _ hmem ↦ False.elim hmem

/-- Lifting classical propositional derivations from hypotheses provable in
`ClassicalProvable L`. -/
theorem liftCPL {Γ : Set (Form Atm)} {A : Form Atm}
    (h : CPLProves Γ A) (hΓ : ∀ B ∈ Γ, ClassicalProvable L B) : ClassicalProvable L A := by
  rw [cplProves_def] at h
  exact liftIPL h fun B hB ↦ by
    rcases hB with hG | ⟨C, rfl⟩
    · exact hΓ B hG
    · exact .axEM C

/-- Embedding of classical propositional theorems into `ClassicalProvable L`. -/
theorem of_cpl {A : Form Atm} (h : CPLProves ∅ A) : ClassicalProvable L A :=
  liftCPL h fun _ hmem ↦ False.elim hmem

/-- Dual equivalence for diamond: `◇A ↔ ¬□¬A`. -/
theorem axDualDia (A : Form Atm) :
    ClassicalProvable L ((Form.dia A).biimp (Form.box A.neg).neg) := by
  have h1L : ClassicalProvable L ((Form.box A.neg).imp (Form.dia A.neg.neg).neg) :=
    closed_biimp_left of_cpl .mp (.axDual A.neg)
  have h1R : ClassicalProvable L ((Form.dia A.neg.neg).neg.imp (Form.box A.neg)) :=
    closed_biimp_right of_cpl .mp (.axDual A.neg)
  have hFwd : ClassicalProvable L ((Form.dia A).imp (Form.box A.neg).neg) :=
    closed_trans of_cpl .mp (.monDia (of_ipl (IPLProves.double_neg_intro A)))
      (closed_neg_swap of_cpl .mp h1L)
  have hBwd : ClassicalProvable L ((Form.box A.neg).neg.imp (Form.dia A)) :=
    closed_trans of_cpl .mp (closed_contrapos of_cpl .mp h1R)
      (closed_trans of_cpl .mp (of_cpl (CPLProves.dne (Form.dia A.neg.neg)))
        (.monDia (of_cpl (CPLProves.dne A))))
  exact closed_biimp_intro of_cpl .mp hFwd hBwd

/-- Conjunctive duality axiom `¬(□A ∧ ◇¬A)`. -/
theorem axDualAnd (A : Form Atm) :
    ClassicalProvable L ((Form.box A).and (Form.dia A.neg)).neg :=
  .mp (of_ipl ipl_imp_neg_of_and_neg) (closed_biimp_left of_cpl .mp (.axDual A))

/-- Disjunctive duality axiom `□A ∨ ◇¬A`. -/
theorem axDualOr (A : Form Atm) :
    ClassicalProvable L ((Form.box A).or (Form.dia A.neg)) :=
  .mp (of_ipl (IPLProves.or_comm _ _))
    (.mp (of_cpl (CPLProves.neg_imp_to_or (Form.dia A.neg) (Form.box A)))
      (closed_biimp_right of_cpl .mp (.axDual A)))

/-- Conjunctive duality rule: from `⊢ ¬(A ∧ B)` infer `⊢ ¬(□A ∧ ◇B)`. -/
theorem rdualAnd {A B : Form Atm} (h : ClassicalProvable L (A.and B).neg) :
    ClassicalProvable L ((Form.box A).and (Form.dia B)).neg := by
  have h1 : ClassicalProvable L ((Form.box A).imp (Form.box B.neg)) :=
    .monBox (.mp (of_ipl (IPLProves.neg_and_imp_imp_neg_left A B)) h)
  have h2 : ClassicalProvable L ((Form.box B.neg).imp (Form.dia B).neg) :=
    closed_neg_swap of_cpl .mp (closed_biimp_left of_cpl .mp (axDualDia B))
  exact .mp (of_ipl ipl_imp_neg_of_and_neg) (closed_trans of_cpl .mp h1 h2)

/-- Disjunctive duality rule: from `⊢ A ∨ B` infer `⊢ □A ∨ ◇B`. -/
theorem rdualOr {A B : Form Atm} (h : ClassicalProvable L (A.or B)) :
    ClassicalProvable L ((Form.box A).or (Form.dia B)) :=
  .mp (.mp (.mp (of_ipl ipl_or_mono) (of_ipl (IPLProves.imp_refl (Form.box A))))
    (.monDia (.mp (of_ipl (ipl_or_to_neg_imp A B)) h))) (axDualOr A)

/-- Diamond version of the nullary axiom `N`: `¬◇⊥`. -/
theorem axNDia (hN : L.hasN = true) :
    ClassicalProvable L (Form.dia (Form.bot : Form Atm)).neg := by
  have h1 : ClassicalProvable L
      ((Form.dia (Form.bot : Form Atm)).imp (Form.box Form.top).neg) := by
    rw [← bot_neg_eq_top]
    exact closed_biimp_left of_cpl .mp (axDualDia Form.bot)
  exact .mp (closed_neg_swap of_cpl .mp h1) (.axNBox hN)

/-- Necessitation rule `⊢ A ⟹ ⊢ □A` when `L.hasN = true`. -/
theorem nec (hN : L.hasN = true) {A : Form Atm} (h : ClassicalProvable L A) :
    ClassicalProvable L (Form.box A) :=
  .mp (.monBox (.mp (of_ipl (IPLProves.imp_top_imp A)) h)) (.axNBox hN)

/-- Normal distribution axiom `K□`: `□(A → B) → (□A → □B)` when `L.hasC = true`. -/
theorem axKBox (hC : L.hasC = true) (A B : Form Atm) :
    ClassicalProvable L ((Form.box (A.imp B)).imp ((Form.box A).imp (Form.box B))) :=
  .mp (of_ipl ipl_curry) (closed_trans of_cpl .mp (.axCBox hC (A.imp B) A)
    (.monBox (of_ipl ipl_and_mp)))

/-- Diamond agglomeration dual `C◇`: `◇(A ∨ B) → ◇A ∨ ◇B` when `L.hasC = true`. -/
theorem axCDia (hC : L.hasC = true) (A B : Form Atm) :
    ClassicalProvable L ((Form.dia (A.or B)).imp ((Form.dia A).or (Form.dia B))) := by
  have hnA : ClassicalProvable L ((Form.dia A).neg.imp (Form.box A.neg)) :=
    closed_trans of_cpl .mp
      (closed_contrapos of_cpl .mp (closed_biimp_right of_cpl .mp (axDualDia A)))
      (of_cpl (CPLProves.dne (Form.box A.neg)))
  have hnB : ClassicalProvable L ((Form.dia B).neg.imp (Form.box B.neg)) :=
    closed_trans of_cpl .mp
      (closed_contrapos of_cpl .mp (closed_biimp_right of_cpl .mp (axDualDia B)))
      (of_cpl (CPLProves.dne (Form.box B.neg)))
  have h1 : ClassicalProvable L (((Form.dia A).neg.and (Form.dia B).neg).imp
      (Form.box (A.or B).neg)) :=
    closed_trans of_cpl .mp (closed_and_mono of_cpl .mp hnA hnB)
      (closed_trans of_cpl .mp (.axCBox hC A.neg B.neg)
        (.monBox (of_cpl (cpl_neg_and_neg_imp_neg_or A B))))
  have h2 : ClassicalProvable L (((Form.dia A).neg.and (Form.dia B).neg).imp
      (Form.dia (A.or B)).neg) :=
    closed_trans of_cpl .mp h1
      (closed_neg_swap of_cpl .mp (closed_biimp_left of_cpl .mp (axDualDia (A.or B))))
  exact .mp (of_cpl cpl_imp_or_of_neg_and_neg_imp) h2

/-- Diamond distribution axiom `K◇`: `□(A → B) → (◇A → ◇B)` when `L.hasC = true`. -/
theorem axKDia (hC : L.hasC = true) (A B : Form Atm) :
    ClassicalProvable L ((Form.box (A.imp B)).imp ((Form.dia A).imp (Form.dia B))) := by
  have h1 : ClassicalProvable L
      ((Form.box (A.imp B)).imp ((Form.box B.neg).imp (Form.box A.neg))) :=
    closed_trans of_cpl .mp (.monBox (of_ipl ipl_contrapos)) (axKBox hC B.neg A.neg)
  have h2 : ClassicalProvable L ((Form.dia A).imp (Form.box A.neg).neg) :=
    closed_biimp_left of_cpl .mp (axDualDia A)
  have h3 : ClassicalProvable L ((Form.box B.neg).neg.imp (Form.dia B)) :=
    closed_biimp_right of_cpl .mp (axDualDia B)
  have hBridge : ClassicalProvable L (((Form.box B.neg).imp (Form.box A.neg)).imp
      ((Form.dia A).imp (Form.dia B))) :=
    .mp (.mp (of_ipl ipl_bridge_contra) h2) h3
  exact closed_trans of_cpl .mp h1 hBridge

/-- Diamond reflexivity axiom `T◇`: `A → ◇A` when `L.hasT = true`. -/
theorem axTDia (hT : L.hasT = true) (A : Form Atm) :
    ClassicalProvable L (A.imp (Form.dia A)) :=
  closed_trans of_cpl .mp (closed_neg_swap of_cpl .mp (.axTBox hT A.neg))
    (closed_biimp_right of_cpl .mp (axDualDia A))

/-- Seriality axiom `D` (`□A → ◇A`) derived whenever `L.hasEffectiveD = true`
(covering both `*D` and `*T` systems). -/
theorem axD_of_hasEffectiveD (hD : L.hasEffectiveD = true) (A : Form Atm) :
    ClassicalProvable L ((Form.box A).imp (Form.dia A)) := by
  rw [ModalSystem.hasEffectiveD_def] at hD
  rcases Bool.or_eq_true_iff.mp hD with h | h
  · exact .axD h A
  · exact closed_trans of_cpl .mp (.axTBox h A) (axTDia h A)

/-- Consistency axiom `P□` (`¬□⊥`) derived whenever `L.hasEffectiveP = true`
(covering `EMP`, `EMNP`, `*D`, and `*T` systems). -/
theorem axPBox_of_hasEffectiveP (hP : L.hasEffectiveP = true) :
    ClassicalProvable L (Form.box (Form.bot : Form Atm)).neg := by
  rw [ModalSystem.hasEffectiveP_def] at hP
  rcases Bool.or_eq_true_iff.mp hP with hPD | hT
  · rcases Bool.or_eq_true_iff.mp hPD with hAxP | hD
    · exact .axPBox hAxP
    · have h1 : ClassicalProvable L
          ((Form.box (Form.bot : Form Atm)).imp (Form.dia Form.bot.neg)) :=
        closed_trans of_cpl .mp (.axD hD Form.bot) (.monDia (.axEFQ Form.bot.neg))
      have h2 : ClassicalProvable L
          ((Form.box (Form.bot : Form Atm)).imp (Form.dia Form.bot.neg).neg) :=
        closed_biimp_left of_cpl .mp (.axDual Form.bot)
      exact .mp (.mp (of_ipl ipl_neg_of_imp_pair) h1) h2
  · rw [Form.neg_def]
    exact .axTBox hT Form.bot

/-- Diamond version of axiom `P`: `◇⊤` whenever `L.hasEffectiveP = true`. -/
theorem axPDia (hP : L.hasEffectiveP = true) :
    ClassicalProvable L (Form.dia (Form.top : Form Atm)) := by
  have h1 : ClassicalProvable L
      ((Form.box (Form.bot : Form Atm)).neg.imp (Form.box Form.top.neg).neg) :=
    closed_contrapos of_cpl .mp (.monBox (of_ipl ipl_top_neg_imp_bot))
  have h2 : ClassicalProvable L
      ((Form.box (Form.top : Form Atm).neg).neg.imp (Form.dia Form.top)) :=
    closed_biimp_right of_cpl .mp (axDualDia Form.top)
  exact .mp (closed_trans of_cpl .mp h1 h2) (axPBox_of_hasEffectiveP hP)

/-- Iterated agglomeration over any nonempty multiset `Γ`: `⋀ (□ Γ) → □ (⋀ Γ)` when
`L.hasC = true`. -/
theorem cBox_multiset (hC : L.hasC = true) {Γ : Multiset (Form Atm)} (hΓ : Γ ≠ 0) :
    ClassicalProvable L ((conjMultiset (boxMultiset Γ)).imp (Form.box (conjMultiset Γ))) := by
  induction Γ using Multiset.induction_on with
  | empty => exact absurd rfl hΓ
  | @cons A Δ ih =>
    by_cases hΔ : Δ = 0
    · subst hΔ
      rw [boxMultiset_cons, boxMultiset_zero, Multiset.cons_zero, Multiset.cons_zero,
        conjMultiset_singleton, conjMultiset_singleton]
      exact of_ipl (IPLProves.imp_refl (Form.box A))
    · have hBoxCons : ClassicalProvable L
          ((conjMultiset (boxMultiset (A ::ₘ Δ))).imp
            ((Form.box A).and (conjMultiset (boxMultiset Δ)))) := by
        rw [boxMultiset_cons]
        exact of_ipl (.mp (.axC1 _ _) (IPLProves.conjMultiset_cons (Form.box A) (boxMultiset Δ)))
      have hMid : ClassicalProvable L
          (((Form.box A).and (conjMultiset (boxMultiset Δ))).imp
            ((Form.box A).and (Form.box (conjMultiset Δ)))) :=
        closed_and_mono of_cpl .mp (of_ipl (IPLProves.imp_refl (Form.box A))) (ih hΔ)
      have hCBox : ClassicalProvable L
          (((Form.box A).and (Form.box (conjMultiset Δ))).imp
            (Form.box (A.and (conjMultiset Δ)))) :=
        .axCBox hC A (conjMultiset Δ)
      have hMono : ClassicalProvable L
          ((Form.box (A.and (conjMultiset Δ))).imp (Form.box (conjMultiset (A ::ₘ Δ)))) :=
        .monBox (of_ipl (.mp (.axC2 _ _) (IPLProves.conjMultiset_cons A Δ)))
      exact closed_trans of_cpl .mp hBoxCons
        (closed_trans of_cpl .mp hMid (closed_trans of_cpl .mp hCBox hMono))

/-- Monotonicity of classical Hilbert provability with respect to modal-system inclusion
`L₁ ≤ L₂`. -/
theorem mono {L₁ L₂ : ModalSystem} {A : Form Atm}
    (hL : L₁ ≤ L₂) (h : ClassicalProvable L₁ A) : ClassicalProvable L₂ A := by
  have hLe := ModalSystem.le_iff.mp hL
  induction h with
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a
  | axEM a => exact .axEM a
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axDual a => exact .axDual a
  | monBox _ ih => exact .monBox ih
  | monDia _ ih => exact .monDia ih
  | axNBox hN => exact .axNBox (hLe.1 hN)
  | axCBox hC a b => exact .axCBox (hLe.2.1 hC) a b
  | axPBox hP =>
    refine axPBox_of_hasEffectiveP (hLe.2.2.1 ?_)
    rw [ModalSystem.hasEffectiveP_def, hP, Bool.true_or, Bool.true_or]
  | axD hD a =>
    refine axD_of_hasEffectiveD (hLe.2.2.2.1 ?_) a
    rw [ModalSystem.hasEffectiveD_def, hD, Bool.true_or]
  | axTBox hT a => exact .axTBox (hLe.2.2.2.2 hT) a

end Core

end ClassicalProvable

private theorem classicalProvable_rec {Atm : Type u} {L : ModalSystem} (P : Form Atm → Prop)
    (hcpl : ∀ {X : Form Atm}, CPLProves ∅ X → P X)
    (hmp : ∀ {X Y : Form Atm}, P (X.imp Y) → P X → P Y)
    (hdual : ∀ X : Form Atm, P ((Form.box X).biimp (Form.dia X.neg).neg))
    (hbox : ∀ {X Y : Form Atm}, P (X.imp Y) → P ((Form.box X).imp (Form.box Y)))
    (hdia : ∀ {X Y : Form Atm}, P (X.imp Y) → P ((Form.dia X).imp (Form.dia Y)))
    (hN : L.hasN = true → P (Form.box Form.top))
    (hC : L.hasC = true → ∀ X Y : Form Atm,
      P (((Form.box X).and (Form.box Y)).imp (Form.box (X.and Y))))
    (hP : L.hasAxiomP = true → P (Form.box Form.bot).neg)
    (hD : L.hasD = true → ∀ X : Form Atm, P ((Form.box X).imp (Form.dia X)))
    (hT : L.hasT = true → ∀ X : Form Atm, P ((Form.box X).imp X))
    {A : Form Atm} (h : ClassicalProvable L A) : P A := by
  induction h with
  | axI1 a b => exact hcpl (CPLProves.of_ipl (.axI1 a b))
  | axI2 a b c => exact hcpl (CPLProves.of_ipl (.axI2 a b c))
  | axC1 a b => exact hcpl (CPLProves.of_ipl (.axC1 a b))
  | axC2 a b => exact hcpl (CPLProves.of_ipl (.axC2 a b))
  | axC3 a b => exact hcpl (CPLProves.of_ipl (.axC3 a b))
  | axD1 a b => exact hcpl (CPLProves.of_ipl (.axD1 a b))
  | axD2 a b => exact hcpl (CPLProves.of_ipl (.axD2 a b))
  | axD3 a b c => exact hcpl (CPLProves.of_ipl (.axD3 a b c))
  | axEFQ a => exact hcpl (CPLProves.of_ipl (.axEFQ a))
  | axEM a => exact hcpl (CPLProves.em a)
  | mp _ _ ih₁ ih₂ => exact hmp ih₁ ih₂
  | axDual a => exact hdual a
  | monBox _ ih => exact hbox ih
  | monDia _ ih => exact hdia ih
  | axNBox hn => exact hN hn
  | axCBox hc a b => exact hC hc a b
  | axPBox hp => exact hP hp
  | axD hd a => exact hD hd a
  | axTBox ht a => exact hT ht a

/-! ### Standard Axiomatization of `K` -/

/-- Standard Hilbert axiomatization of classical normal modal logic `K`, extending classical
propositional logic (`CPLProves ∅`) with necessitation (`nec`), distribution (`axKBox`), duality
(`axDual`), and diamond monotonicity (`monDia`, completing `axDual` when `◇` is primitive). -/
inductive KStdProvable {Atm : Type u} : Form Atm → Prop where
  | cpl {A : Form Atm} : CPLProves ∅ A → KStdProvable A
  | mp {A B : Form Atm} : KStdProvable (A.imp B) → KStdProvable A → KStdProvable B
  | nec {A : Form Atm} : KStdProvable A → KStdProvable (Form.box A)
  | axKBox (A B : Form Atm) :
      KStdProvable ((Form.box (A.imp B)).imp ((Form.box A).imp (Form.box B)))
  | axDual (A : Form Atm) : KStdProvable ((Form.box A).biimp (Form.dia A.neg).neg)
  | monDia {A B : Form Atm} :
      KStdProvable (A.imp B) → KStdProvable ((Form.dia A).imp (Form.dia B))

/-- Equivalence between the standard `N + K` axiomatization `KStdProvable` and
`ClassicalProvable .K`. -/
theorem kStdProvable_iff_classicalProvable_K {Atm : Type u} {A : Form Atm} :
    KStdProvable A ↔ ClassicalProvable .K A := by
  constructor
  · intro h
    induction h with
    | cpl hc => exact ClassicalProvable.of_cpl hc
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | nec _ ih => exact ClassicalProvable.nec rfl ih
    | axKBox a b => exact ClassicalProvable.axKBox rfl a b
    | axDual a => exact .axDual a
    | monDia _ ih => exact .monDia ih
  · refine classicalProvable_rec KStdProvable KStdProvable.cpl KStdProvable.mp
      KStdProvable.axDual (fun h ↦ .mp (.axKBox _ _) (.nec h)) KStdProvable.monDia
      (fun _ ↦ .nec (.cpl (CPLProves.of_ipl IPLProves.top))) (fun _ a b ↦ ?_)
      (fun hP ↦ by cases hP) (fun hD _ ↦ by cases hD) (fun hT _ ↦ by cases hT)
    have hk1 : KStdProvable ((Form.box a).imp (Form.box (b.imp (a.and b)))) :=
      .mp (.axKBox _ _) (.nec (.cpl (CPLProves.of_ipl (.axC3 a b))))
    exact .mp (.cpl (CPLProves.of_ipl ipl_uncurry))
      (closed_trans KStdProvable.cpl KStdProvable.mp hk1 (.axKBox b (a.and b)))

/-! ### Diamond-Primitive Classical Modal Axiomatizations -/

/-- Equivalent `◇`-primitive Hilbert axiomatizations of the 14 classical modal logics, replacing
`monBox`, `axNBox`, `axCBox`, `axPBox`, and `axTBox` with `monDia`, `axNDia`, `axCDia`, `axPDia`,
and `axTDia` alongside `axDual`, `axDualDia`, and `axD`. -/
inductive ClassicalDiaProvable {Atm : Type u} (L : ModalSystem) : Form Atm → Prop where
  | cpl {A : Form Atm} : CPLProves ∅ A → ClassicalDiaProvable L A
  | mp {A B : Form Atm} :
      ClassicalDiaProvable L (A.imp B) → ClassicalDiaProvable L A → ClassicalDiaProvable L B
  | axDual (A : Form Atm) : ClassicalDiaProvable L ((Form.box A).biimp (Form.dia A.neg).neg)
  | axDualDia (A : Form Atm) : ClassicalDiaProvable L ((Form.dia A).biimp (Form.box A.neg).neg)
  | monDia {A B : Form Atm} :
      ClassicalDiaProvable L (A.imp B) → ClassicalDiaProvable L ((Form.dia A).imp (Form.dia B))
  | axNDia (hN : L.hasN = true) : ClassicalDiaProvable L (Form.dia Form.bot).neg
  | axCDia (hC : L.hasC = true) (A B : Form Atm) :
      ClassicalDiaProvable L ((Form.dia (A.or B)).imp ((Form.dia A).or (Form.dia B)))
  | axPDia (hP : L.hasAxiomP = true) : ClassicalDiaProvable L (Form.dia Form.top)
  | axD (hD : L.hasD = true) (A : Form Atm) :
      ClassicalDiaProvable L ((Form.box A).imp (Form.dia A))
  | axTDia (hT : L.hasT = true) (A : Form Atm) :
      ClassicalDiaProvable L (A.imp (Form.dia A))

/-- Equivalence between the `◇`-based axiomatizations `ClassicalDiaProvable L` and the
`□`-based axiomatizations `ClassicalProvable L`. -/
theorem classicalDiaProvable_iff {Atm : Type u} {L : ModalSystem} {A : Form Atm} :
    ClassicalDiaProvable L A ↔ ClassicalProvable L A := by
  constructor
  · intro h
    induction h with
    | cpl hc => exact ClassicalProvable.of_cpl hc
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axDual a => exact .axDual a
    | axDualDia a => exact ClassicalProvable.axDualDia a
    | monDia _ ih => exact .monDia ih
    | axNDia hN => exact ClassicalProvable.axNDia hN
    | axCDia hC a b => exact ClassicalProvable.axCDia hC a b
    | axPDia hP =>
      refine ClassicalProvable.axPDia ?_
      rw [ModalSystem.hasEffectiveP_def, hP, Bool.true_or, Bool.true_or]
    | axD hD a => exact .axD hD a
    | axTDia hT a => exact ClassicalProvable.axTDia hT a
  · let tr := @closed_trans Atm (ClassicalDiaProvable L) .cpl .mp
    let co := @closed_contrapos Atm (ClassicalDiaProvable L) .cpl .mp
    let bl := @closed_biimp_left Atm (ClassicalDiaProvable L) .cpl .mp
    let br := @closed_biimp_right Atm (ClassicalDiaProvable L) .cpl .mp
    let am := @closed_and_mono Atm (ClassicalDiaProvable L) .cpl .mp
    let ns := @closed_neg_swap Atm (ClassicalDiaProvable L) .cpl .mp
    refine classicalProvable_rec (ClassicalDiaProvable L)
      ClassicalDiaProvable.cpl ClassicalDiaProvable.mp ClassicalDiaProvable.axDual
      (fun {a b} h ↦ tr (bl (.axDual a)) (tr (co (.monDia (co h))) (br (.axDual b))))
      ClassicalDiaProvable.monDia
      (fun hN ↦ by
        have hnt : ClassicalDiaProvable L
            ((Form.dia (Form.top : Form Atm).neg).imp (Form.dia Form.bot)) :=
          .monDia (.cpl (CPLProves.of_ipl ipl_top_neg_imp_bot))
        exact .mp (tr (co hnt) (br (.axDual Form.top))) (.axNDia hN))
      (fun hC a b ↦ by
        have h1 : ClassicalDiaProvable L
            ((Form.dia (a.and b).neg).imp ((Form.dia a.neg).or (Form.dia b.neg))) :=
          tr (.monDia (.cpl (CPLProves.neg_and_imp_or a b))) (.axCDia hC a.neg b.neg)
        have h2 := tr (.cpl (CPLProves.of_ipl (ipl_neg_or_of_neg_and_neg
          (Form.dia a.neg) (Form.dia b.neg)))) (co h1)
        have h3 := am (bl (.axDual a)) (bl (.axDual b))
        exact tr h3 (tr h2 (br (.axDual (a.and b)))))
      (fun hP ↦ by
        have h1 : ClassicalDiaProvable L
            ((Form.box (Form.bot : Form Atm)).imp (Form.dia Form.top).neg) := by
          rw [← bot_neg_eq_top]
          exact bl (.axDual Form.bot)
        exact .mp (ns h1) (.axPDia hP))
      ClassicalDiaProvable.axD
      (fun hT a ↦
        tr (bl (.axDual a)) (tr (co (.axTDia hT a.neg)) (.cpl (CPLProves.dne a))))

/-! ### Coincidence of `EMC + P□` with `EMCD` and `K + P□` with `KD` -/

/-- Hilbert calculus for `EMC + P□` (`EMCP`), extending classical propositional logic with
`axDual`, `monBox`, `monDia`, `axCBox`, and `axPBox`. -/
inductive ClassicalMCPlusP {Atm : Type u} : Form Atm → Prop where
  | cpl {A : Form Atm} : CPLProves ∅ A → ClassicalMCPlusP A
  | mp {A B : Form Atm} :
      ClassicalMCPlusP (A.imp B) → ClassicalMCPlusP A → ClassicalMCPlusP B
  | axDual (A : Form Atm) : ClassicalMCPlusP ((Form.box A).biimp (Form.dia A.neg).neg)
  | monBox {A B : Form Atm} :
      ClassicalMCPlusP (A.imp B) → ClassicalMCPlusP ((Form.box A).imp (Form.box B))
  | monDia {A B : Form Atm} :
      ClassicalMCPlusP (A.imp B) → ClassicalMCPlusP ((Form.dia A).imp (Form.dia B))
  | axCBox (A B : Form Atm) :
      ClassicalMCPlusP (((Form.box A).and (Form.box B)).imp (Form.box (A.and B)))
  | axPBox : ClassicalMCPlusP (Form.box Form.bot).neg

/-- Hilbert calculus for `K + P□` (`KP`), extending `EMC + P□` with `axNBox`. -/
inductive ClassicalKPlusP {Atm : Type u} : Form Atm → Prop where
  | cpl {A : Form Atm} : CPLProves ∅ A → ClassicalKPlusP A
  | mp {A B : Form Atm} :
      ClassicalKPlusP (A.imp B) → ClassicalKPlusP A → ClassicalKPlusP B
  | axDual (A : Form Atm) : ClassicalKPlusP ((Form.box A).biimp (Form.dia A.neg).neg)
  | monBox {A B : Form Atm} :
      ClassicalKPlusP (A.imp B) → ClassicalKPlusP ((Form.box A).imp (Form.box B))
  | monDia {A B : Form Atm} :
      ClassicalKPlusP (A.imp B) → ClassicalKPlusP ((Form.dia A).imp (Form.dia B))
  | axNBox : ClassicalKPlusP (Form.box Form.top)
  | axCBox (A B : Form Atm) :
      ClassicalKPlusP (((Form.box A).and (Form.box B)).imp (Form.box (A.and B)))
  | axPBox : ClassicalKPlusP (Form.box Form.bot).neg

private theorem derive_axD_of_mcPlusP {Atm : Type u} (A : Form Atm) :
    ClassicalMCPlusP ((Form.box A).imp (Form.dia A)) := by
  have h1 : ClassicalMCPlusP (((Form.box A).and (Form.box A.neg)).imp (Form.box Form.bot)) :=
    closed_trans ClassicalMCPlusP.cpl ClassicalMCPlusP.mp (.axCBox A A.neg)
      (.monBox (.cpl (CPLProves.of_ipl (ipl_and_neg_imp_bot A))))
  have h2 : ClassicalMCPlusP ((Form.box A).imp (Form.box A.neg).neg) :=
    .mp (.cpl (CPLProves.of_ipl (IPLProves.neg_and_imp_imp_neg_left (Form.box A) (Form.box A.neg))))
      (.mp (closed_contrapos ClassicalMCPlusP.cpl ClassicalMCPlusP.mp h1) .axPBox)
  have h3 : ClassicalMCPlusP ((Form.box A.neg).neg.imp (Form.dia A)) :=
    closed_trans ClassicalMCPlusP.cpl ClassicalMCPlusP.mp
      (closed_contrapos ClassicalMCPlusP.cpl ClassicalMCPlusP.mp
        (closed_biimp_right ClassicalMCPlusP.cpl ClassicalMCPlusP.mp (.axDual A.neg)))
      (closed_trans ClassicalMCPlusP.cpl ClassicalMCPlusP.mp (.cpl (CPLProves.dne _))
        (.monDia (.cpl (CPLProves.dne A))))
  exact closed_trans ClassicalMCPlusP.cpl ClassicalMCPlusP.mp h2 h3

private theorem mcPlusP_to_kPlusP {Atm : Type u} {A : Form Atm}
    (h : ClassicalMCPlusP A) : ClassicalKPlusP A := by
  induction h with
  | cpl hc => exact .cpl hc
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axDual a => exact .axDual a
  | monBox _ ih => exact .monBox ih
  | monDia _ ih => exact .monDia ih
  | axCBox a b => exact .axCBox a b
  | axPBox => exact .axPBox

/-- Coincidence of `EMC + P□` (`ClassicalMCPlusP`) with `EMCD` (`ClassicalProvable .EMCD`). -/
theorem classicalMCPlusP_iff_emcd {Atm : Type u} {A : Form Atm} :
    ClassicalMCPlusP A ↔ ClassicalProvable .EMCD A := by
  constructor
  · intro h
    induction h with
    | cpl hc => exact ClassicalProvable.of_cpl hc
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axDual a => exact .axDual a
    | monBox _ ih => exact .monBox ih
    | monDia _ ih => exact .monDia ih
    | axCBox a b => exact .axCBox rfl a b
    | axPBox => exact ClassicalProvable.axPBox_of_hasEffectiveP rfl
  · exact classicalProvable_rec ClassicalMCPlusP ClassicalMCPlusP.cpl ClassicalMCPlusP.mp
      ClassicalMCPlusP.axDual ClassicalMCPlusP.monBox ClassicalMCPlusP.monDia
      (fun hN ↦ by cases hN) (fun _ a b ↦ .axCBox a b) (fun hP ↦ by cases hP)
      (fun _ a ↦ derive_axD_of_mcPlusP a) (fun hT _ ↦ by cases hT)

/-- Coincidence of `K + P□` (`ClassicalKPlusP`) with `KD` (`ClassicalProvable .KD`). -/
theorem classicalKPlusP_iff_kd {Atm : Type u} {A : Form Atm} :
    ClassicalKPlusP A ↔ ClassicalProvable .KD A := by
  constructor
  · intro h
    induction h with
    | cpl hc => exact ClassicalProvable.of_cpl hc
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axDual a => exact .axDual a
    | monBox _ ih => exact .monBox ih
    | monDia _ ih => exact .monDia ih
    | axNBox => exact .axNBox rfl
    | axCBox a b => exact .axCBox rfl a b
    | axPBox => exact ClassicalProvable.axPBox_of_hasEffectiveP rfl
  · exact classicalProvable_rec ClassicalKPlusP ClassicalKPlusP.cpl ClassicalKPlusP.mp
      ClassicalKPlusP.axDual ClassicalKPlusP.monBox ClassicalKPlusP.monDia
      (fun _ ↦ .axNBox) (fun _ a b ↦ .axCBox a b) (fun hP ↦ by cases hP)
      (fun _ a ↦ mcPlusP_to_kPlusP (derive_axD_of_mcPlusP a)) (fun hT _ ↦ by cases hT)

end Papers.arxiv_2210_09937
