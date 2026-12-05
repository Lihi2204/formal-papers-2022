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
public import Papers.arxiv_2210_09937.ConstructiveSemantics

import Papers.arxiv_2210_09937.Propositional
import Mathlib.Data.Finset.Union
import Mathlib.Order.Zorn

/-!
# Canonical Neighbourhood Model and Completeness for Constructive W-Logics

Prime-set Lindenbaum lemma, `WL`-segments, canonical constructive neighbourhood models, truth
lemma, and strong/weak completeness for all fourteen Wijesekera-style constructive modal logics
(`WM` through `WKT`) studied in Tiziano Dalmonte, *Wijesekera-style constructive modal logics*
(`arXiv:2210.09937`, Sec. 4.1), over an arbitrary universe-polymorphic propositional variable
carrier `Atm : Type u`.

## Main declarations

- `Papers.arxiv_2210_09937.boxPreimage`: box preimage
  $\Box^- \Sigma = \{A \mid \Box A \in \Sigma\}$.
- `Papers.arxiv_2210_09937.IsWLPrime`, `Papers.arxiv_2210_09937.WLPrime`,
  `Papers.arxiv_2210_09937.exists_wlPrime_superset_not_mem`: `WL`-prime sets and the Lindenbaum
  extension lemma via Zorn's lemma (`lemma:lind`).
- `Papers.arxiv_2210_09937.IsWLSegment`, `Papers.arxiv_2210_09937.WLSegment`,
  `Papers.arxiv_2210_09937.exists_wlSegment`: `WL`-segments (`def:segm`), their inclusion
  preorder, and segment existence (`lemma:segm`).
- `Papers.arxiv_2210_09937.alphaSet`, `Papers.arxiv_2210_09937.canonicalCNM`,
  `Papers.arxiv_2210_09937.canonicalCNM_isFor`: canonical constructive neighbourhood model
  (`def:can model`) and verification that it is a `WL`-model (`lemma:model lemma`).
- `Papers.arxiv_2210_09937.canonicalCNM_forces_iff`: truth lemma for `canonicalCNM`
  (`lemma:truth lemma`).
- `Papers.arxiv_2210_09937.ConstructiveEntails`,
  `Papers.arxiv_2210_09937.wlDeduces_iff_constructiveEntails`,
  `Papers.arxiv_2210_09937.wlProvable_iff_constructiveValid`: strong and weak soundness and
  completeness for all 14 constructive W-logics (Sec. 4.1).

## Source correspondence

- Prime sets and Lindenbaum lemma (`lemma:lind`, Sec. 4.1): `Papers.arxiv_2210_09937.IsWLPrime`,
  `Papers.arxiv_2210_09937.WLPrime`, `Papers.arxiv_2210_09937.exists_wlPrime_superset_not_mem`.
- Segments and segment existence (`def:segm`, `lemma:segm`, Sec. 4.1):
  `Papers.arxiv_2210_09937.IsWLSegment`, `Papers.arxiv_2210_09937.WLSegment`,
  `Papers.arxiv_2210_09937.exists_wlSegment`.
- Canonical model and model lemma (`def:can model`, `lemma:model lemma`, Sec. 4.1):
  `Papers.arxiv_2210_09937.alphaSet`, `Papers.arxiv_2210_09937.canonicalCNM`,
  `Papers.arxiv_2210_09937.canonicalCNM_isFor`.
- Truth lemma (`lemma:truth lemma`, Sec. 4.1): `Papers.arxiv_2210_09937.canonicalCNM_forces_iff`.
- Completeness theorem (Sec. 4.1): `Papers.arxiv_2210_09937.wlProvable_iff_constructiveValid`,
  `Papers.arxiv_2210_09937.wlDeduces_iff_constructiveEntails`.

## Formalization Notes

In `lemma:truth lemma` (Sec. 4.1, `arXiv:2210.09937`), Case (i) (`L.hasC = false`) for `◇B ∉ Σ`
with `(D)` active originally invokes an unaligned witness `Σ'_{⊤D} ∈ U_D ∩ U'`. Here, when
`L.hasD = true`, `□D ∈ Σ` yields `◇D ∈ Σ` via `axD`, so `D` cannot deduce `B`; placing the
`U'`-witness `Σ'_D` (with `D ∈ Σ'_D` and `B ∉ Σ'_D`) in `U_D` aligns `U_D ∩ U'`, while choosing
pair witnesses on unordered sets `{C, D}` aligns `U_D ∩ U_E`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Prime Sets and Lindenbaum Extension -/

/-- Box preimage $\Box^- \Phi = \{A \mid \Box A \in \Phi\}$ of a formula set `Φ`. -/
def boxPreimage {Atm : Type u} (Φ : Set (Form Atm)) : Set (Form Atm) :=
  {A | .box A ∈ Φ}

/-- Definitional expansion of `boxPreimage`. -/
lemma boxPreimage_def {Atm : Type u} (Φ : Set (Form Atm)) :
    boxPreimage Φ = {A | .box A ∈ Φ} := rfl

@[simp, grind =] theorem mem_boxPreimage {Atm : Type u} {Φ : Set (Form Atm)} {A : Form Atm} :
    A ∈ boxPreimage Φ ↔ .box A ∈ Φ := Iff.rfl

/-- `WL`-primeness of a set `Φ` of formulas (Sec. 4.1): `Φ` is consistent (`¬ Φ ⊢_{WL} ⊥`),
closed under `WLDeduces`, and satisfies the disjunction property. -/
def IsWLPrime {Atm : Type u} (L : ModalSystem) (Φ : Set (Form Atm)) : Prop :=
  ¬ WLDeduces L Φ .bot ∧
  (∀ A : Form Atm, WLDeduces L Φ A → A ∈ Φ) ∧
  (∀ A B : Form Atm, A.or B ∈ Φ → A ∈ Φ ∨ B ∈ Φ)

/-- Definitional expansion of `IsWLPrime`. -/
lemma isWLPrime_def {Atm : Type u} (L : ModalSystem) (Φ : Set (Form Atm)) :
    IsWLPrime L Φ =
      (¬ WLDeduces L Φ .bot ∧
       (∀ A : Form Atm, WLDeduces L Φ A → A ∈ Φ) ∧
       (∀ A B : Form Atm, A.or B ∈ Φ → A ∈ Φ ∨ B ∈ Φ)) := rfl

/-- Carrier type of `WL`-prime sets of formulas over `Atm : Type u`. -/
abbrev WLPrime (L : ModalSystem) (Atm : Type u) : Type u :=
  {Φ : Set (Form Atm) // IsWLPrime L Φ}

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

/-- Lindenbaum lemma for `WL` (`lemma:lind`, Sec. 4.1): if `Φ ⊬_{WL} A`, there exists a `WL`-prime
set `P` with `Φ ⊆ P` and `A ∉ P` (proved via Zorn's lemma for arbitrary `Atm : Type u`). -/
theorem exists_wlPrime_superset_not_mem {Atm : Type u} {L : ModalSystem}
    {Φ : Set (Form Atm)} {A : Form Atm} (h : ¬ WLDeduces L Φ A) :
    ∃ P : WLPrime L Atm, Φ ⊆ P.1 ∧ A ∉ P.1 := by
  let F : Set (Set (Form Atm)) := {T | Φ ⊆ T ∧ ¬ WLDeduces L T A}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ F, ∀ s ∈ c, s ⊆ ub := by
    intro c hcF hch hne
    have ⟨s₁, hs₁⟩ := hne
    refine ⟨⋃₀ c, ⟨(hcF hs₁).1.trans (Set.subset_sUnion_of_mem hs₁), ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro ⟨Γ, hΓ, hp⟩
    obtain ⟨s₀, hs₀, hsub⟩ :=
      chain_finset_subset hch hne Γ fun B hB ↦ Set.mem_sUnion.mp (hΓ hB)
    exact (hcF hs₀).2 ⟨Γ, fun B hB ↦ hsub B hB, hp⟩
  obtain ⟨P, hΦP, hmax⟩ := zorn_subset_nonempty F hchain Φ ⟨Set.Subset.rfl, h⟩
  have hPrime : IsWLPrime L P := by
    refine ⟨?_, ?_, ?_⟩
    · intro hbot
      exact hmax.prop.2 (WLDeduces.mp (WLDeduces.of_wlProvable (.axEFQ A)) hbot)
    · intro B hB
      by_contra hnot
      have hNotDed : ¬ WLDeduces L (insert B P) A := by
        intro hDed
        rw [WLDeduces.deduction] at hDed
        exact hmax.prop.2 (WLDeduces.mp hDed hB)
      have heq := hmax.eq_of_le ⟨hmax.prop.1.trans (Set.subset_insert B P), hNotDed⟩
        (Set.subset_insert B P)
      exact hnot (heq ▸ Set.mem_insert B P)
    · intro B C hBC
      by_contra hnone
      push Not at hnone
      have hDedB : WLDeduces L (insert B P) A := by
        by_contra hNotB
        have heq := hmax.eq_of_le ⟨hmax.prop.1.trans (Set.subset_insert B P), hNotB⟩
          (Set.subset_insert B P)
        exact hnone.1 (heq ▸ Set.mem_insert B P)
      have hDedC : WLDeduces L (insert C P) A := by
        by_contra hNotC
        have heq := hmax.eq_of_le ⟨hmax.prop.1.trans (Set.subset_insert C P), hNotC⟩
          (Set.subset_insert C P)
        exact hnone.2 (heq ▸ Set.mem_insert C P)
      rw [WLDeduces.deduction] at hDedB hDedC
      exact hmax.prop.2 (WLDeduces.or_elim hDedB hDedC (WLDeduces.hyp hBC))
  refine ⟨⟨P, hPrime⟩, hΦP, fun hA ↦ hmax.prop.2 (WLDeduces.hyp hA)⟩

private lemma wlDeduces_empty_iff {Atm : Type u} {L : ModalSystem} {A : Form Atm} :
    WLDeduces L ∅ A ↔ WLProvable L A := by
  constructor
  · rintro ⟨Γ, hΓ, hp⟩
    have hΓ0 : Γ = ∅ := Finset.coe_eq_empty.mp (Set.eq_empty_of_subset hΓ rfl)
    subst hΓ0
    rw [Finset.empty_val, conjMultiset_zero] at hp
    exact .mp hp WLProvable.top
  · exact WLDeduces.of_wlProvable

/-- Every constructive logic `L` admits at least one `WL`-prime set of formulas. -/
instance instNonemptyWLPrime {Atm : Type u} {L : ModalSystem} : Nonempty (WLPrime L Atm) := by
  have hbot : ¬ WLDeduces L (∅ : Set (Form Atm)) .bot := by
    rw [wlDeduces_empty_iff]
    exact WLProvable.consistent L
  exact ⟨Classical.choose (exists_wlPrime_superset_not_mem hbot)⟩

namespace WLPrime

section Closure

variable {Atm : Type u} {L : ModalSystem} (P : WLPrime L Atm)

/-- Every `WL`-prime set is `WL`-consistent. -/
theorem consistent : ¬ WLDeduces L P.1 .bot := P.2.1

/-- Every `WL`-prime set is closed under `WLDeduces`. -/
theorem mem_of_deduces {A : Form Atm} (h : WLDeduces L P.1 A) : A ∈ P.1 := P.2.2.1 A h

/-- Membership in a `WL`-prime set coincides with `WLDeduces`. -/
theorem mem_iff_deduces {A : Form Atm} : A ∈ P.1 ↔ WLDeduces L P.1 A :=
  ⟨WLDeduces.hyp, P.mem_of_deduces⟩

/-- Falsum `⊥` never belongs to a `WL`-prime set. -/
theorem not_bot_mem : (Form.bot : Form Atm) ∉ P.1 :=
  fun h ↦ P.consistent (WLDeduces.hyp h)

/-- Every `WL`-provable formula belongs to every `WL`-prime set. -/
theorem mem_of_provable {A : Form Atm} (h : WLProvable L A) : A ∈ P.1 :=
  P.mem_of_deduces (WLDeduces.of_wlProvable h)

/-- Verum `⊤` belongs to every `WL`-prime set. -/
theorem top_mem : (Form.top : Form Atm) ∈ P.1 :=
  P.mem_of_provable WLProvable.top

/-- Conjunction membership characterization for `WL`-prime sets. -/
theorem and_mem_iff {A B : Form Atm} : A.and B ∈ P.1 ↔ A ∈ P.1 ∧ B ∈ P.1 := by
  constructor
  · intro h
    exact ⟨P.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axC1 A B))
        (WLDeduces.hyp h)),
      P.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axC2 A B)) (WLDeduces.hyp h))⟩
  · rintro ⟨hA, hB⟩
    exact P.mem_of_deduces (WLDeduces.mp (WLDeduces.mp (WLDeduces.of_wlProvable (.axC3 A B))
      (WLDeduces.hyp hA)) (WLDeduces.hyp hB))

/-- Disjunction membership characterization for `WL`-prime sets. -/
theorem or_mem_iff {A B : Form Atm} : A.or B ∈ P.1 ↔ A ∈ P.1 ∨ B ∈ P.1 := by
  constructor
  · exact P.2.2.2 A B
  · rintro (hA | hB)
    · exact P.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD1 A B))
        (WLDeduces.hyp hA))
    · exact P.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD2 A B))
        (WLDeduces.hyp hB))

/-- Modus ponens closure inside a `WL`-prime set. -/
theorem imp_mem_of {A B : Form Atm} (hImp : A.imp B ∈ P.1) (hA : A ∈ P.1) : B ∈ P.1 :=
  P.mem_of_deduces (WLDeduces.mp (WLDeduces.hyp hImp) (WLDeduces.hyp hA))

/-- A `WL`-prime set cannot contain both `A` and `¬A`. -/
theorem not_mem_and_neg {A : Form Atm} : ¬ (A ∈ P.1 ∧ A.neg ∈ P.1) := by
  rintro ⟨hA, hnA⟩
  exact P.not_bot_mem (P.imp_mem_of hnA hA)

end Closure

end WLPrime

/-! ### Deducibility Helpers and Coherent Prime Extensions -/

section Helpers

private lemma wlProvable_conjMultiset_mono {Atm : Type u} {L : ModalSystem}
    {Δ₁ Δ₂ : Multiset (Form Atm)} (hsub : ∀ C ∈ Δ₁, C ∈ Δ₂) :
    WLProvable L ((conjMultiset Δ₂).imp (conjMultiset Δ₁)) := by
  refine WLProvable.of_ipl ?_
  rw [← IPLProves.deduction, conjMultiset_def]
  refine IPLProves.conjList_intro fun C hC ↦ ?_
  have hmem : C ∈ Δ₂ := hsub C (Multiset.mem_toList.mp hC)
  exact .mp ((IPLProves.conjMultiset_mem hmem).mono (Set.subset_insert _ _))
    (.hyp (Set.mem_insert _ _))

private lemma wlDeduces_singleton_iff {Atm : Type u} {L : ModalSystem} {A B : Form Atm} :
    WLDeduces L {A} B ↔ WLProvable L (A.imp B) := by
  constructor
  · intro h
    have h' : WLDeduces L (insert A ∅) B := WLDeduces.mono (fun _ hx ↦ by simpa using hx) h
    rw [WLDeduces.deduction, wlDeduces_empty_iff] at h'
    exact h'
  · intro h
    exact WLDeduces.mp (WLDeduces.of_wlProvable h) (WLDeduces.hyp (Set.mem_singleton A))

private lemma wlDeduces_pair_iff {Atm : Type u} {L : ModalSystem} {A B C : Form Atm} :
    WLDeduces L {A, B} C ↔ WLProvable L ((A.and B).imp C) := by
  constructor
  · intro h
    rw [WLDeduces.deduction, wlDeduces_singleton_iff] at h
    have hSwap : WLProvable L (A.imp (B.imp C)) := by
      have hIpl : IPLProves {B.imp (A.imp C)} (A.imp (B.imp C)) := by
        rw [← IPLProves.deduction, ← IPLProves.deduction]
        exact .mp (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _)))) (.hyp (Set.mem_insert _ _)))
          (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      exact WLProvable.liftIPL hIpl fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ h
    exact WLProvable.liftIPL (IPLProves.and_imp_iff.mpr (.hyp (Set.mem_singleton _)))
      fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hSwap
  · intro h
    exact WLDeduces.mp (WLDeduces.mp (WLDeduces.of_wlProvable (WLProvable.and_imp h))
      (WLDeduces.hyp (Set.mem_insert A {B})))
      (WLDeduces.hyp (Set.mem_insert_of_mem A (Set.mem_singleton B)))

private lemma wlDeduces_boxPreimage {Atm : Type u} {L : ModalSystem}
    {Φ : Set (Form Atm)} {X : Form Atm} (hC : L.hasC = true)
    (h : WLDeduces L (boxPreimage Φ) X) :
    WLProvable L X ∨ WLDeduces L Φ (.box X) := by
  classical
  obtain ⟨Γ, hΓ, hp⟩ := h
  by_cases hΓ0 : Γ = ∅
  · subst hΓ0
    left
    rw [Finset.empty_val, conjMultiset_zero] at hp
    exact .mp hp WLProvable.top
  · right
    have hval : Γ.val ≠ 0 := mt Finset.val_eq_zero.mp hΓ0
    have hBox : WLProvable L ((conjMultiset (boxMultiset Γ.val)).imp (.box X)) :=
      WLProvable.imp_trans (WLProvable.cBox_multiset hC hval) (.monBox hp)
    refine ⟨Γ.image Form.box, ?_, ?_⟩
    · intro D hD
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hD)
      exact mem_boxPreimage.mp (hΓ hA)
    · refine WLProvable.imp_trans (wlProvable_conjMultiset_mono fun D hD ↦ ?_) hBox
      obtain ⟨A, hA, rfl⟩ := mem_boxMultiset.mp hD
      exact Finset.mem_val.mpr (Finset.mem_image_of_mem Form.box hA)

private lemma wlPrime_not_deduces_bot_pair {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) {A B : Form Atm} (hA : .box A ∈ S.1) (hB : .dia B ∈ S.1) :
    ¬ WLDeduces L {A, B} .bot := by
  intro hDed
  rw [wlDeduces_pair_iff, ← Form.neg_def] at hDed
  have hDual := WLProvable.rdualAnd hDed
  exact S.consistent (WLDeduces.mp (WLDeduces.of_wlProvable hDual)
    (WLDeduces.hyp (S.and_mem_iff.mpr ⟨hA, hB⟩)))

private lemma wlPrime_not_deduces_bot_insert_boxPreimage {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) (hC : L.hasC = true) (hexBox : ∃ A : Form Atm, .box A ∈ S.1)
    {B : Form Atm} (hB : .dia B ∈ S.1) :
    ¬ WLDeduces L (insert B (boxPreimage S.1)) .bot := by
  intro hDed
  rw [WLDeduces.deduction, ← Form.neg_def] at hDed
  rcases wlDeduces_boxPreimage hC hDed with hProv | hBoxNeg
  · obtain ⟨A, hA⟩ := hexBox
    have hNegAnd : WLProvable L (A.and B).neg := WLProvable.imp_trans (.axC2 A B) hProv
    exact S.consistent (WLDeduces.mp (WLDeduces.of_wlProvable (WLProvable.rdualAnd hNegAnd))
      (WLDeduces.hyp (S.and_mem_iff.mpr ⟨hA, hB⟩)))
  · have hDiaNN : WLDeduces L S.1 (.dia B.neg.neg) :=
      WLDeduces.mp (WLDeduces.of_wlProvable
        (.monDia (WLProvable.of_ipl (IPLProves.double_neg_intro B)))) (WLDeduces.hyp hB)
    have hAnd : WLDeduces L S.1 ((Form.box B.neg).and (.dia B.neg.neg)) :=
      WLDeduces.mp (WLDeduces.mp (WLDeduces.of_wlProvable (.axC3 _ _)) hBoxNeg) hDiaNN
    exact S.consistent (WLDeduces.mp (WLDeduces.of_wlProvable (.axDualAnd B.neg)) hAnd)

private lemma wlPrime_not_deduces_box_singleton {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) {B D : Form Atm} (hNotB : .box B ∉ S.1) (hD : .box D ∈ S.1) :
    ¬ WLDeduces L {D} B := by
  intro hDed
  rw [wlDeduces_singleton_iff] at hDed
  exact hNotB (S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.monBox hDed))
    (WLDeduces.hyp hD)))

private lemma wlPrime_not_deduces_box_preimage {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) (hC : L.hasC = true) {B : Form Atm} (hNotB : .box B ∉ S.1)
    (hexBox : ∃ C : Form Atm, .box C ∈ S.1) :
    ¬ WLDeduces L (boxPreimage S.1) B := by
  intro hDed
  rcases wlDeduces_boxPreimage hC hDed with hProv | hBoxB
  · obtain ⟨C, hCmem⟩ := hexBox
    have hImp := WLProvable.monBox (.mp (.axI1 B C) hProv)
    exact hNotB (S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable hImp)
      (WLDeduces.hyp hCmem)))
  · exact hNotB (S.mem_of_deduces hBoxB)

private lemma wlPrime_not_deduces_dia_singleton {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) {B C : Form Atm} (hNotB : .dia B ∉ S.1) (hC : .dia C ∈ S.1) :
    ¬ WLDeduces L {C} B := by
  intro hDed
  rw [wlDeduces_singleton_iff] at hDed
  exact hNotB (S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.monDia hDed))
    (WLDeduces.hyp hC)))

private lemma wlPrime_not_deduces_dia_insert_boxPreimage {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) (hC : L.hasC = true) {B C : Form Atm} (hNotB : .dia B ∉ S.1)
    (hCmem : .dia C ∈ S.1) :
    ¬ WLDeduces L (insert C (boxPreimage S.1)) B := by
  intro hDed
  rw [WLDeduces.deduction] at hDed
  rcases wlDeduces_boxPreimage hC hDed with hProv | hBoxImp
  · exact hNotB (S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.monDia hProv))
      (WLDeduces.hyp hCmem)))
  · have hK := WLDeduces.mp (WLDeduces.of_wlProvable (.axKDia hC C B)) hBoxImp
    exact hNotB (S.mem_of_deduces (WLDeduces.mp hK (WLDeduces.hyp hCmem)))

private lemma dia_top_mem_of_hasEffectiveD {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) (hD : L.hasEffectiveD = true) :
    .dia Form.top ∈ S.1 := by
  have hP : L.hasEffectiveP = true := by
    cases L <;> first | exact absurd hD (by decide) | decide
  exact S.mem_of_provable (WLProvable.axPDia_of_hasEffectiveP hP)

private noncomputable def extendAvoiding {Atm : Type u} (L : ModalSystem)
    (Φ : Set (Form Atm)) (B : Form Atm) : WLPrime L Atm := by
  classical
  exact if h : ¬ WLDeduces L Φ B
    then Classical.choose (exists_wlPrime_superset_not_mem h)
    else Classical.arbitrary (WLPrime L Atm)

private lemma subset_extendAvoiding {Atm : Type u} {L : ModalSystem}
    {Φ : Set (Form Atm)} {B : Form Atm} (h : ¬ WLDeduces L Φ B) :
    Φ ⊆ (extendAvoiding L Φ B).1 := by
  classical
  dsimp only [extendAvoiding]
  split_ifs
  exact (Classical.choose_spec (exists_wlPrime_superset_not_mem h)).1

private lemma not_mem_extendAvoiding {Atm : Type u} {L : ModalSystem}
    {Φ : Set (Form Atm)} {B : Form Atm} (h : ¬ WLDeduces L Φ B) :
    B ∉ (extendAvoiding L Φ B).1 := by
  classical
  dsimp only [extendAvoiding]
  split_ifs
  exact (Classical.choose_spec (exists_wlPrime_superset_not_mem h)).2

private lemma extendAvoiding_pair_comm {Atm : Type u} (L : ModalSystem) (A B C : Form Atm) :
    extendAvoiding L {A, B} C = extendAvoiding L {B, A} C := by
  rw [Set.pair_comm A B]

end Helpers

/-! ### `WL`-Segments and Existence (`def:segm`, `lemma:segm`) -/

/-- Segment condition (`def:segm`, Sec. 4.1) relating a `WL`-prime set `S` and a family `CC` of
sets of `WL`-prime sets. -/
def IsWLSegment {Atm : Type u} (L : ModalSystem) (S : WLPrime L Atm)
    (CC : Set (Set (WLPrime L Atm))) : Prop :=
  (∀ A : Form Atm, .box A ∈ S.1 → ∃ U ∈ CC, ∀ P ∈ U, A ∈ P.1) ∧
  (∀ A : Form Atm, .dia A ∈ S.1 → ∀ U ∈ CC, ∃ P ∈ U, A ∈ P.1) ∧
  (L.hasC = true → ∀ U ∈ CC, ∀ U' ∈ CC, U ∩ U' ∈ CC) ∧
  (L.hasD = true → ∀ U ∈ CC, ∀ U' ∈ CC, (U ∩ U').Nonempty) ∧
  (L.hasT = true → ∀ U ∈ CC, S ∈ U)

/-- Definitional expansion of `IsWLSegment`. -/
lemma isWLSegment_def {Atm : Type u} (L : ModalSystem) (S : WLPrime L Atm)
    (CC : Set (Set (WLPrime L Atm))) :
    IsWLSegment L S CC =
      ((∀ A : Form Atm, .box A ∈ S.1 → ∃ U ∈ CC, ∀ P ∈ U, A ∈ P.1) ∧
       (∀ A : Form Atm, .dia A ∈ S.1 → ∀ U ∈ CC, ∃ P ∈ U, A ∈ P.1) ∧
       (L.hasC = true → ∀ U ∈ CC, ∀ U' ∈ CC, U ∩ U' ∈ CC) ∧
       (L.hasD = true → ∀ U ∈ CC, ∀ U' ∈ CC, (U ∩ U').Nonempty) ∧
       (L.hasT = true → ∀ U ∈ CC, S ∈ U)) := rfl

/-- When `L.hasEffectiveD = true` (`*D` or `*T`), any two sets in a `WL`-segment intersect. -/
theorem IsWLSegment.inter_nonempty_of_hasEffectiveD {Atm : Type u} {L : ModalSystem}
    {S : WLPrime L Atm} {CC : Set (Set (WLPrime L Atm))} (hSeg : IsWLSegment L S CC)
    (hD : L.hasEffectiveD = true) {U U' : Set (WLPrime L Atm)} (hU : U ∈ CC) (hU' : U' ∈ CC) :
    (U ∩ U').Nonempty := by
  rw [ModalSystem.hasEffectiveD_def] at hD
  rcases Bool.or_eq_true_iff.mp hD with hd | ht
  · exact hSeg.2.2.2.1 hd U hU U' hU'
  · exact ⟨S, hSeg.2.2.2.2 ht U hU, hSeg.2.2.2.2 ht U' hU'⟩

/-- A `WL`-segment `(S, CC)` (`def:segm`), forming the world carrier of the canonical model. -/
@[ext]
structure WLSegment (L : ModalSystem) (Atm : Type u) where
  /-- Underlying `WL`-prime set of formulas. -/
  prime : WLPrime L Atm
  /-- Family of neighbourhood-index sets of `WL`-prime sets. -/
  seg : Set (Set (WLPrime L Atm))
  /-- Proof that `(prime, seg)` satisfies the `WL`-segment conditions. -/
  isSeg : IsWLSegment L prime seg

namespace WLSegment

/-- Inclusion preorder on `WL`-segments (`w₁ ≤ w₂ ↔ w₁.prime.1 ⊆ w₂.prime.1`). -/
instance instPreorder {Atm : Type u} {L : ModalSystem} : Preorder (WLSegment L Atm) where
  le w₁ w₂ := w₁.prime.1 ⊆ w₂.prime.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

/-- Characterization of `w₁ ≤ w₂` on `WLSegment`. -/
@[simp, grind =] theorem le_iff {Atm : Type u} {L : ModalSystem} {w₁ w₂ : WLSegment L Atm} :
    w₁ ≤ w₂ ↔ w₁.prime.1 ⊆ w₂.prime.1 := Iff.rfl

end WLSegment

/-- Segment existence lemma (`lemma:segm`, Sec. 4.1): every `WL`-prime set `S` admits a
`WL`-segment `(S, CC)`. -/
theorem exists_wlSegment {Atm : Type u} {L : ModalSystem} (S : WLPrime L Atm) :
    ∃ CC : Set (Set (WLPrime L Atm)), IsWLSegment L S CC := by
  by_cases hBox : ∃ A : Form Atm, .box A ∈ S.1
  · by_cases hDia : ∃ B : Form Atm, .dia B ∈ S.1
    · by_cases hC : L.hasC = true
      · let U : Set (WLPrime L Atm) :=
          {P | (∃ B : Form Atm, .dia B ∈ S.1 ∧
              P = extendAvoiding L (insert B (boxPreimage S.1)) .bot) ∨
            (L.hasT = true ∧ P = S)}
        refine ⟨{U}, fun A hA ↦ ⟨U, Set.mem_singleton U, ?_⟩,
          fun B hB U' hU' ↦ ?_, fun _ U₁ hU₁ U₂ hU₂ ↦ ?_,
          fun _ U₁ hU₁ U₂ hU₂ ↦ ?_, fun hT U' hU' ↦ ?_⟩
        · rintro P (⟨B, hdiaB, rfl⟩ | ⟨hT, hPS⟩)
          · exact subset_extendAvoiding
              (wlPrime_not_deduces_bot_insert_boxPreimage S hC hBox hdiaB)
              (Set.mem_insert_of_mem B hA)
          · rw [hPS]
            exact S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axTBox hT A))
              (WLDeduces.hyp hA))
        · rw [Set.mem_singleton_iff.mp hU']
          refine ⟨extendAvoiding L (insert B (boxPreimage S.1)) .bot,
            Or.inl ⟨B, hB, rfl⟩, ?_⟩
          exact subset_extendAvoiding (wlPrime_not_deduces_bot_insert_boxPreimage S hC hBox hB)
            (Set.mem_insert B _)
        · rw [Set.mem_singleton_iff.mp hU₁, Set.mem_singleton_iff.mp hU₂, Set.inter_self]
          exact Set.mem_singleton U
        · obtain ⟨B, hdiaB⟩ := hDia
          rw [Set.mem_singleton_iff.mp hU₁, Set.mem_singleton_iff.mp hU₂, Set.inter_self]
          exact ⟨extendAvoiding L (insert B (boxPreimage S.1)) .bot, Or.inl ⟨B, hdiaB, rfl⟩⟩
        · rw [Set.mem_singleton_iff.mp hU']
          exact Or.inr ⟨hT, rfl⟩
      · let Uof : Form Atm → Set (WLPrime L Atm) := fun A ↦
          {P | (∃ B : Form Atm, .dia B ∈ S.1 ∧ P = extendAvoiding L {A, B} .bot) ∨
            (L.hasT = true ∧ P = S)}
        let CC : Set (Set (WLPrime L Atm)) := {U | ∃ A : Form Atm, .box A ∈ S.1 ∧ U = Uof A}
        refine ⟨CC, fun A hA ↦ ⟨Uof A, ⟨A, hA, rfl⟩, ?_⟩,
          fun B hB U' hU' ↦ ?_, fun hCt ↦ absurd hCt hC,
          fun hD U₁ hU₁ U₂ hU₂ ↦ ?_, fun hT U' hU' ↦ ?_⟩
        · rintro P (⟨B, hdiaB, rfl⟩ | ⟨hT, hPS⟩)
          · exact subset_extendAvoiding (wlPrime_not_deduces_bot_pair S hA hdiaB)
              (Set.mem_insert A {B})
          · rw [hPS]
            exact S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axTBox hT A))
              (WLDeduces.hyp hA))
        · obtain ⟨A, hA, rfl⟩ := hU'
          refine ⟨extendAvoiding L {A, B} .bot, Or.inl ⟨B, hB, rfl⟩, ?_⟩
          exact subset_extendAvoiding (wlPrime_not_deduces_bot_pair S hA hB)
            (Set.mem_insert_of_mem A (Set.mem_singleton B))
        · obtain ⟨A, hA, rfl⟩ := hU₁
          obtain ⟨B, hB, rfl⟩ := hU₂
          have hdiaB : .dia B ∈ S.1 :=
            S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD B)) (WLDeduces.hyp hB))
          have hdiaA : .dia A ∈ S.1 :=
            S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD A)) (WLDeduces.hyp hA))
          refine ⟨extendAvoiding L {A, B} .bot, Or.inl ⟨B, hdiaB, rfl⟩, ?_⟩
          rw [extendAvoiding_pair_comm]
          exact Or.inl ⟨A, hdiaA, rfl⟩
        · obtain ⟨_, _, rfl⟩ := hU'
          exact Or.inr ⟨hT, rfl⟩
    · refine ⟨{∅}, fun A _ ↦ ⟨∅, Set.mem_singleton ∅, fun _ hmem ↦ False.elim hmem⟩,
        fun B hB ↦ absurd ⟨B, hB⟩ hDia, fun _ U₁ hU₁ U₂ hU₂ ↦ ?_,
        fun hD ↦ ?_, fun hT ↦ ?_⟩
      · rw [Set.mem_singleton_iff.mp hU₁, Set.mem_singleton_iff.mp hU₂, Set.inter_self]
        exact Set.mem_singleton ∅
      · obtain ⟨A, hA⟩ := hBox
        exact absurd ⟨A, S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD A))
          (WLDeduces.hyp hA))⟩ hDia
      · have hD' : L.hasEffectiveD = true := by
          rw [ModalSystem.hasEffectiveD_def, hT, Bool.or_true]
        exact absurd ⟨Form.top, dia_top_mem_of_hasEffectiveD S hD'⟩ hDia
  · refine ⟨∅, fun A hA ↦ absurd ⟨A, hA⟩ hBox, fun _ _ _ hU ↦ False.elim hU,
      fun _ _ hU ↦ False.elim hU, fun _ _ hU ↦ False.elim hU, fun _ _ hU ↦ False.elim hU⟩

/-- Every constructive logic `L` admits at least one `WL`-segment. -/
instance instNonemptyWLSegment {Atm : Type u} {L : ModalSystem} : Nonempty (WLSegment L Atm) :=
  let S := Classical.arbitrary (WLPrime L Atm)
  let h := exists_wlSegment S
  ⟨⟨S, Classical.choose h, Classical.choose_spec h⟩⟩

/-! ### Canonical Constructive Neighbourhood Model and Model Lemma -/

/-- Truth-set lift $\alpha_{\mathscr{U}} = \{(\Sigma, \CC) \mid \Sigma \in \mathscr{U}\}$
(`def:can model`, Sec. 4.1). -/
def alphaSet {L : ModalSystem} {Atm : Type u} (U : Set (WLPrime L Atm)) :
    Set (WLSegment L Atm) :=
  {w | w.prime ∈ U}

/-- Definitional expansion of `alphaSet`. -/
lemma alphaSet_def {L : ModalSystem} {Atm : Type u} (U : Set (WLPrime L Atm)) :
    alphaSet (L := L) U = {w | w.prime ∈ U} := rfl

@[simp, grind =] theorem mem_alphaSet {L : ModalSystem} {Atm : Type u} {U : Set (WLPrime L Atm)}
    {w : WLSegment L Atm} : w ∈ alphaSet U ↔ w.prime ∈ U := Iff.rfl

@[simp] theorem alphaSet_inter {L : ModalSystem} {Atm : Type u} (U U' : Set (WLPrime L Atm)) :
    alphaSet (U ∩ U') = alphaSet U ∩ alphaSet U' := rfl

/-- Canonical constructive neighbourhood model `⟨W_c, ≤_c, N_c, V_c⟩` for `WL`
(`def:can model`, Sec. 4.1). -/
def canonicalCNM (L : ModalSystem) (Atm : Type u) : CNM (WLSegment L Atm) Atm where
  neigh w := {α | ∃ U ∈ w.seg, α = alphaSet U}
  val p := ⟨{w | .var p ∈ w.prime.1}, fun _ _ hle hw ↦ hle hw⟩

@[simp] theorem canonicalCNM_neigh_mem {L : ModalSystem} {Atm : Type u}
    {w : WLSegment L Atm} {α : Set (WLSegment L Atm)} :
    α ∈ (canonicalCNM L Atm).neigh w ↔ ∃ U ∈ w.seg, α = alphaSet U := Iff.rfl

@[simp] theorem canonicalCNM_val_mem {L : ModalSystem} {Atm : Type u}
    {p : Atm} {w : WLSegment L Atm} :
    w ∈ (canonicalCNM L Atm).val p ↔ .var p ∈ w.prime.1 := Iff.rfl

/-- Model lemma (`lemma:model lemma`, Sec. 4.1): the canonical constructive neighbourhood model
`canonicalCNM L Atm` is a `WL`-model. -/
theorem canonicalCNM_isFor (L : ModalSystem) (Atm : Type u) :
    (canonicalCNM L Atm).IsFor L := by
  refine ⟨fun hN w ↦ ?_, fun hC w α hα β hβ ↦ ?_, fun hP w hmem ↦ ?_,
    fun hD w α hα β hβ ↦ ?_, fun hT w α hα ↦ ?_⟩
  · have hTop : .box Form.top ∈ w.prime.1 := w.prime.mem_of_provable (.axNBox hN)
    obtain ⟨U, hU, _⟩ := w.isSeg.1 Form.top hTop
    exact ⟨alphaSet U, ⟨U, hU, rfl⟩⟩
  · obtain ⟨U, hU, rfl⟩ := hα
    obtain ⟨U', hU', rfl⟩ := hβ
    exact ⟨U ∩ U', w.isSeg.2.2.1 hC U hU U' hU', alphaSet_inter U U'⟩
  · obtain ⟨U, hU, hEmpty⟩ := hmem
    have hDiaTop : .dia Form.top ∈ w.prime.1 := w.prime.mem_of_provable (.axPDia hP)
    obtain ⟨P, hPmem, _⟩ := w.isSeg.2.1 Form.top hDiaTop U hU
    obtain ⟨CC, hSeg⟩ := exists_wlSegment P
    have hw' : (⟨P, CC, hSeg⟩ : WLSegment L Atm) ∈ alphaSet U := hPmem
    rw [← hEmpty] at hw'
    exact False.elim hw'
  · obtain ⟨U, hU, rfl⟩ := hα
    obtain ⟨U', hU', rfl⟩ := hβ
    obtain ⟨P, hPU, hPU'⟩ := w.isSeg.2.2.2.1 hD U hU U' hU'
    obtain ⟨CC, hSeg⟩ := exists_wlSegment P
    exact ⟨⟨P, CC, hSeg⟩, hPU, hPU'⟩
  · obtain ⟨U, hU, rfl⟩ := hα
    exact w.isSeg.2.2.2.2 hT U hU

/-! ### Truth Lemma (`lemma:truth lemma`) -/

private lemma exists_segment_not_forces_box {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) {B : Form Atm} (hB : .box B ∉ S.1) :
    ∃ CC : Set (Set (WLPrime L Atm)), IsWLSegment L S CC ∧ ∀ U ∈ CC, ∃ P ∈ U, B ∉ P.1 := by
  by_cases hBox : ∃ C : Form Atm, .box C ∈ S.1
  · by_cases hC : L.hasC = true
    · let P' := extendAvoiding L (boxPreimage S.1) B
      let U' : Set (WLPrime L Atm) :=
        {P | P = P' ∨
          (∃ C : Form Atm, .dia C ∈ S.1 ∧
            P = extendAvoiding L (insert C (boxPreimage S.1)) .bot) ∨
          (L.hasT = true ∧ P = S)}
      refine ⟨{U'}, ⟨fun D hD ↦ ⟨U', Set.mem_singleton U', ?_⟩,
        fun C hdiaC U hU ↦ ?_, fun _ U₁ hU₁ U₂ hU₂ ↦ ?_,
        fun _ U₁ hU₁ U₂ hU₂ ↦ ?_, fun hT U hU ↦ ?_⟩, fun U hU ↦ ?_⟩
      · rintro P (rfl | ⟨C, hdiaC, rfl⟩ | ⟨hT, hPS⟩)
        · exact subset_extendAvoiding (wlPrime_not_deduces_box_preimage S hC hB hBox) hD
        · exact subset_extendAvoiding
            (wlPrime_not_deduces_bot_insert_boxPreimage S hC hBox hdiaC)
            (Set.mem_insert_of_mem C hD)
        · rw [hPS]
          exact S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axTBox hT D))
            (WLDeduces.hyp hD))
      · rw [Set.mem_singleton_iff.mp hU]
        exact ⟨extendAvoiding L (insert C (boxPreimage S.1)) .bot,
          Or.inr (Or.inl ⟨C, hdiaC, rfl⟩),
          subset_extendAvoiding (wlPrime_not_deduces_bot_insert_boxPreimage S hC hBox hdiaC)
            (Set.mem_insert C _)⟩
      · rw [Set.mem_singleton_iff.mp hU₁, Set.mem_singleton_iff.mp hU₂, Set.inter_self]
        exact Set.mem_singleton U'
      · rw [Set.mem_singleton_iff.mp hU₁, Set.mem_singleton_iff.mp hU₂, Set.inter_self]
        exact ⟨P', Or.inl rfl⟩
      · rw [Set.mem_singleton_iff.mp hU]
        exact Or.inr (Or.inr ⟨hT, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hU]
        exact ⟨P', Or.inl rfl,
          not_mem_extendAvoiding (wlPrime_not_deduces_box_preimage S hC hB hBox)⟩
    · let Uof : Form Atm → Set (WLPrime L Atm) := fun D ↦
        {P | P = extendAvoiding L {D} B ∨
          (∃ C : Form Atm, .dia C ∈ S.1 ∧ P = extendAvoiding L {D, C} .bot) ∨
          (L.hasT = true ∧ P = S)}
      let CC : Set (Set (WLPrime L Atm)) := {U | ∃ D : Form Atm, .box D ∈ S.1 ∧ U = Uof D}
      refine ⟨CC, ⟨fun D hD ↦ ⟨Uof D, ⟨D, hD, rfl⟩, ?_⟩,
        fun C hdiaC U hU ↦ ?_, fun hCt ↦ absurd hCt hC,
        fun hD U₁ hU₁ U₂ hU₂ ↦ ?_, fun hT U hU ↦ ?_⟩,
        fun U hU ↦ ?_⟩
      · rintro P (rfl | ⟨C, hdiaC, rfl⟩ | ⟨hT, hPS⟩)
        · exact subset_extendAvoiding (wlPrime_not_deduces_box_singleton S hB hD)
            (Set.mem_singleton D)
        · exact subset_extendAvoiding (wlPrime_not_deduces_bot_pair S hD hdiaC)
            (Set.mem_insert D {C})
        · rw [hPS]
          exact S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axTBox hT D))
            (WLDeduces.hyp hD))
      · obtain ⟨D, hD, rfl⟩ := hU
        exact ⟨extendAvoiding L {D, C} .bot, Or.inr (Or.inl ⟨C, hdiaC, rfl⟩),
          subset_extendAvoiding (wlPrime_not_deduces_bot_pair S hD hdiaC)
            (Set.mem_insert_of_mem D (Set.mem_singleton C))⟩
      · obtain ⟨D, hboxD, rfl⟩ := hU₁
        obtain ⟨E, hboxE, rfl⟩ := hU₂
        have hdiaE : .dia E ∈ S.1 :=
          S.mem_of_deduces
            (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD E)) (WLDeduces.hyp hboxE))
        have hdiaD : .dia D ∈ S.1 :=
          S.mem_of_deduces
            (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD D)) (WLDeduces.hyp hboxD))
        refine ⟨extendAvoiding L {D, E} .bot, Or.inr (Or.inl ⟨E, hdiaE, rfl⟩), ?_⟩
        rw [extendAvoiding_pair_comm]
        exact Or.inr (Or.inl ⟨D, hdiaD, rfl⟩)
      · obtain ⟨_, _, rfl⟩ := hU
        exact Or.inr (Or.inr ⟨hT, rfl⟩)
      · obtain ⟨D, hD, rfl⟩ := hU
        exact ⟨extendAvoiding L {D} B, Or.inl rfl,
          not_mem_extendAvoiding (wlPrime_not_deduces_box_singleton S hB hD)⟩
  · refine ⟨∅, ⟨fun C hC ↦ absurd ⟨C, hC⟩ hBox, fun _ _ _ hU ↦ False.elim hU,
      fun _ _ hU ↦ False.elim hU, fun _ _ hU ↦ False.elim hU, fun _ _ hU ↦ False.elim hU⟩,
      fun _ hU ↦ False.elim hU⟩

private lemma exists_segment_not_forces_dia {Atm : Type u} {L : ModalSystem}
    (S : WLPrime L Atm) {B : Form Atm} (hB : .dia B ∉ S.1) :
    ∃ CC : Set (Set (WLPrime L Atm)), IsWLSegment L S CC ∧ ∃ U ∈ CC, ∀ P ∈ U, B ∉ P.1 := by
  by_cases hDia : ∃ C : Form Atm, .dia C ∈ S.1
  · by_cases hC : L.hasC = true
    · let U' : Set (WLPrime L Atm) :=
        {P | (∃ C : Form Atm, .dia C ∈ S.1 ∧
            P = extendAvoiding L (insert C (boxPreimage S.1)) B) ∨
          (L.hasT = true ∧ P = S)}
      refine ⟨{U'}, ⟨fun D hD ↦ ⟨U', Set.mem_singleton U', ?_⟩,
        fun C hdiaC U hU ↦ ?_, fun _ U₁ hU₁ U₂ hU₂ ↦ ?_,
        fun _ U₁ hU₁ U₂ hU₂ ↦ ?_, fun hT U hU ↦ ?_⟩,
        U', Set.mem_singleton U', ?_⟩
      · rintro P (⟨C, hdiaC, rfl⟩ | ⟨hT, hPS⟩)
        · exact subset_extendAvoiding
            (wlPrime_not_deduces_dia_insert_boxPreimage S hC hB hdiaC)
            (Set.mem_insert_of_mem C hD)
        · rw [hPS]
          exact S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axTBox hT D))
            (WLDeduces.hyp hD))
      · rw [Set.mem_singleton_iff.mp hU]
        exact ⟨extendAvoiding L (insert C (boxPreimage S.1)) B, Or.inl ⟨C, hdiaC, rfl⟩,
          subset_extendAvoiding (wlPrime_not_deduces_dia_insert_boxPreimage S hC hB hdiaC)
            (Set.mem_insert C _)⟩
      · rw [Set.mem_singleton_iff.mp hU₁, Set.mem_singleton_iff.mp hU₂, Set.inter_self]
        exact Set.mem_singleton U'
      · obtain ⟨C₀, hdiaC₀⟩ := hDia
        rw [Set.mem_singleton_iff.mp hU₁, Set.mem_singleton_iff.mp hU₂, Set.inter_self]
        exact ⟨extendAvoiding L (insert C₀ (boxPreimage S.1)) B, Or.inl ⟨C₀, hdiaC₀, rfl⟩⟩
      · rw [Set.mem_singleton_iff.mp hU]
        exact Or.inr ⟨hT, rfl⟩
      · rintro P (⟨C, hdiaC, rfl⟩ | ⟨hT, hPS⟩)
        · exact not_mem_extendAvoiding (wlPrime_not_deduces_dia_insert_boxPreimage S hC hB hdiaC)
        · intro hBmem
          rw [hPS] at hBmem
          exact hB (S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axTDia hT B))
            (WLDeduces.hyp hBmem)))
    · let U' : Set (WLPrime L Atm) :=
        {P | (∃ C : Form Atm, .dia C ∈ S.1 ∧ P = extendAvoiding L {C} B) ∨
          (L.hasT = true ∧ P = S)}
      let Uof : Form Atm → Set (WLPrime L Atm) := fun D ↦
        {P | (∃ C : Form Atm, .dia C ∈ S.1 ∧ P = extendAvoiding L {D, C} .bot) ∨
          (L.hasD = true ∧ P = extendAvoiding L {D} B) ∨
          (L.hasT = true ∧ P = S)}
      let CC : Set (Set (WLPrime L Atm)) := insert U' {U | ∃ D : Form Atm, .box D ∈ S.1 ∧ U = Uof D}
      refine ⟨CC, ⟨fun D hboxD ↦ ⟨Uof D, Set.mem_insert_of_mem U' ⟨D, hboxD, rfl⟩, ?_⟩,
        fun C hdiaC U hU ↦ ?_, fun hCt ↦ absurd hCt hC,
        fun hD U₁ hU₁ U₂ hU₂ ↦ ?_, fun hT U hU ↦ ?_⟩,
        U', Set.mem_insert U' _, ?_⟩
      · rintro P (⟨C, hdiaC, rfl⟩ | ⟨hD, rfl⟩ | ⟨hT, hPS⟩)
        · exact subset_extendAvoiding (wlPrime_not_deduces_bot_pair S hboxD hdiaC)
            (Set.mem_insert D {C})
        · have hdiaD : .dia D ∈ S.1 :=
            S.mem_of_deduces
              (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD D)) (WLDeduces.hyp hboxD))
          exact subset_extendAvoiding (wlPrime_not_deduces_dia_singleton S hB hdiaD)
            (Set.mem_singleton D)
        · rw [hPS]
          exact S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axTBox hT D))
            (WLDeduces.hyp hboxD))
      · rcases Set.mem_insert_iff.mp hU with rfl | ⟨D, hD, rfl⟩
        · exact ⟨extendAvoiding L {C} B, Or.inl ⟨C, hdiaC, rfl⟩,
            subset_extendAvoiding (wlPrime_not_deduces_dia_singleton S hB hdiaC)
              (Set.mem_singleton C)⟩
        · exact ⟨extendAvoiding L {D, C} .bot, Or.inl ⟨C, hdiaC, rfl⟩,
            subset_extendAvoiding (wlPrime_not_deduces_bot_pair S hD hdiaC)
              (Set.mem_insert_of_mem D (Set.mem_singleton C))⟩
      · rcases Set.mem_insert_iff.mp hU₁ with rfl | ⟨D, hboxD, rfl⟩ <;>
          rcases Set.mem_insert_iff.mp hU₂ with rfl | ⟨E, hboxE, rfl⟩
        · obtain ⟨C₀, hdiaC₀⟩ := hDia
          exact ⟨extendAvoiding L {C₀} B, Or.inl ⟨C₀, hdiaC₀, rfl⟩, Or.inl ⟨C₀, hdiaC₀, rfl⟩⟩
        · have hdiaE : .dia E ∈ S.1 :=
            S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD E))
              (WLDeduces.hyp hboxE))
          exact ⟨extendAvoiding L {E} B, Or.inl ⟨E, hdiaE, rfl⟩, Or.inr (Or.inl ⟨hD, rfl⟩)⟩
        · have hdiaD : .dia D ∈ S.1 :=
            S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD D))
              (WLDeduces.hyp hboxD))
          exact ⟨extendAvoiding L {D} B, Or.inr (Or.inl ⟨hD, rfl⟩), Or.inl ⟨D, hdiaD, rfl⟩⟩
        · have hdiaE : .dia E ∈ S.1 :=
            S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD E))
              (WLDeduces.hyp hboxE))
          have hdiaD : .dia D ∈ S.1 :=
            S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axD hD D))
              (WLDeduces.hyp hboxD))
          refine ⟨extendAvoiding L {D, E} .bot, Or.inl ⟨E, hdiaE, rfl⟩, ?_⟩
          rw [extendAvoiding_pair_comm]
          exact Or.inl ⟨D, hdiaD, rfl⟩
      · rcases Set.mem_insert_iff.mp hU with rfl | ⟨_, _, rfl⟩
        · exact Or.inr ⟨hT, rfl⟩
        · exact Or.inr (Or.inr ⟨hT, rfl⟩)
      · rintro P (⟨C, hdiaC, rfl⟩ | ⟨hT, hPS⟩)
        · exact not_mem_extendAvoiding (wlPrime_not_deduces_dia_singleton S hB hdiaC)
        · intro hBmem
          rw [hPS] at hBmem
          exact hB (S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable (.axTDia hT B))
            (WLDeduces.hyp hBmem)))
  · refine ⟨{∅}, ⟨fun _ _ ↦ ⟨∅, Set.mem_singleton ∅, fun _ hmem ↦ False.elim hmem⟩,
      fun C hC ↦ absurd ⟨C, hC⟩ hDia, fun _ U₁ hU₁ U₂ hU₂ ↦ ?_,
      fun hD ↦ ?_, fun hT ↦ ?_⟩, ∅, Set.mem_singleton ∅, fun _ hmem ↦ False.elim hmem⟩
    · rw [Set.mem_singleton_iff.mp hU₁, Set.mem_singleton_iff.mp hU₂, Set.inter_self]
      exact Set.mem_singleton ∅
    · have hDeff : L.hasEffectiveD = true := by
        rw [ModalSystem.hasEffectiveD_def, hD, Bool.true_or]
      exact absurd ⟨Form.top, dia_top_mem_of_hasEffectiveD S hDeff⟩ hDia
    · have hDeff : L.hasEffectiveD = true := by
        rw [ModalSystem.hasEffectiveD_def, hT, Bool.or_true]
      exact absurd ⟨Form.top, dia_top_mem_of_hasEffectiveD S hDeff⟩ hDia

/-- Truth lemma (`lemma:truth lemma`, Sec. 4.1): for every `WL`-segment `w` and formula `A`,
`w` forces `A` in `canonicalCNM L Atm` if and only if `A ∈ w.prime.1`. -/
theorem canonicalCNM_forces_iff {Atm : Type u} (L : ModalSystem)
    (w : WLSegment L Atm) (A : Form Atm) :
    (canonicalCNM L Atm).Forces w A ↔ A ∈ w.prime.1 := by
  induction A generalizing w with
  | var p => simp
  | bot => simp [w.prime.not_bot_mem]
  | and B C ihB ihC => simp [ihB w, ihC w, w.prime.and_mem_iff]
  | or B C ihB ihC => simp [ihB w, ihC w, w.prime.or_mem_iff]
  | imp B C ihB ihC =>
    rw [CNM.forces_imp]
    constructor
    · intro h
      by_contra hnot
      have hNotDed : ¬ WLDeduces L (insert B w.prime.1) C := by
        intro hDed
        rw [WLDeduces.deduction] at hDed
        exact hnot (w.prime.mem_of_deduces hDed)
      obtain ⟨P, hsub, hC⟩ := exists_wlPrime_superset_not_mem hNotDed
      obtain ⟨CC, hSeg⟩ := exists_wlSegment P
      have hv : w ≤ (⟨P, CC, hSeg⟩ : WLSegment L Atm) :=
        fun X hX ↦ hsub (Set.mem_insert_of_mem B hX)
      have hB : (canonicalCNM L Atm).Forces ⟨P, CC, hSeg⟩ B :=
        (ihB ⟨P, CC, hSeg⟩).mpr (hsub (Set.mem_insert B _))
      exact hC ((ihC ⟨P, CC, hSeg⟩).mp (h ⟨P, CC, hSeg⟩ hv hB))
    · intro hImp v hle hB
      have hBv : B ∈ v.prime.1 := (ihB v).mp hB
      exact (ihC v).mpr (v.prime.imp_mem_of (hle hImp) hBv)
  | box B ihB =>
    rw [CNM.forces_box]
    constructor
    · intro h
      by_contra hnot
      obtain ⟨CC', hSeg', hNotB⟩ := exists_segment_not_forces_box w.prime hnot
      obtain ⟨α, ⟨U, hU, rfl⟩, hAll⟩ :=
        h ⟨w.prime, CC', hSeg'⟩ (WLSegment.le_iff.mpr Set.Subset.rfl)
      obtain ⟨P, hP, hBnot⟩ := hNotB U hU
      obtain ⟨CC'', hSeg''⟩ := exists_wlSegment P
      exact hBnot ((ihB ⟨P, CC'', hSeg''⟩).mp (hAll ⟨P, CC'', hSeg''⟩ hP))
    · intro hBox v hle
      obtain ⟨U, hU, hAll⟩ := v.isSeg.1 B (hle hBox)
      exact ⟨alphaSet U, ⟨U, hU, rfl⟩, fun u hu ↦ (ihB u).mpr (hAll u.prime hu)⟩
  | dia B ihB =>
    rw [CNM.forces_dia]
    constructor
    · intro h
      by_contra hnot
      obtain ⟨CC', hSeg', U, hU, hNotB⟩ := exists_segment_not_forces_dia w.prime hnot
      obtain ⟨u, hu, hBu⟩ :=
        h ⟨w.prime, CC', hSeg'⟩ (WLSegment.le_iff.mpr Set.Subset.rfl) (alphaSet U) ⟨U, hU, rfl⟩
      exact hNotB u.prime hu ((ihB u).mp hBu)
    · intro hDia v hle α hα
      rw [canonicalCNM_neigh_mem] at hα
      obtain ⟨U, hU, rfl⟩ := hα
      obtain ⟨P, hP, hB⟩ := v.isSeg.2.1 B (hle hDia) U hU
      obtain ⟨CC'', hSeg''⟩ := exists_wlSegment P
      exact ⟨⟨P, CC'', hSeg''⟩, hP, (ihB ⟨P, CC'', hSeg''⟩).mpr hB⟩

/-! ### Strong and Weak Completeness Theorems (Sec. 4.1) -/

/-- Semantic consequence `Φ ⊨_{WL} A` across all nonempty preordered `WL`-models. -/
def ConstructiveEntails {Atm : Type u} (L : ModalSystem) (Φ : Set (Form Atm))
    (A : Form Atm) : Prop :=
  ∀ (W : Type u) [Preorder W] [Nonempty W] (M : CNM W Atm), M.IsFor L →
    ∀ w : W, (∀ B ∈ Φ, M.Forces w B) → M.Forces w A

/-- Definitional expansion of `ConstructiveEntails`. -/
lemma constructiveEntails_def {Atm : Type u} (L : ModalSystem) (Φ : Set (Form Atm))
    (A : Form Atm) :
    ConstructiveEntails L Φ A =
      (∀ (W : Type u) [Preorder W] [Nonempty W] (M : CNM W Atm), M.IsFor L →
        ∀ w : W, (∀ B ∈ Φ, M.Forces w B) → M.Forces w A) := rfl

/-- Strong soundness and completeness for constructive W-logics: `Φ ⊢_{WL} A` if and only if
`Φ ⊨_{WL} A` across all constructive neighbourhood `WL`-models. -/
theorem wlDeduces_iff_constructiveEntails {Atm : Type u} {L : ModalSystem}
    {Φ : Set (Form Atm)} {A : Form Atm} :
    WLDeduces L Φ A ↔ ConstructiveEntails L Φ A := by
  constructor
  · intro h W _ _ M hM w hw
    exact WLDeduces.sound hM hw h
  · intro hEnt
    by_contra hnot
    obtain ⟨P, hsub, hA⟩ := exists_wlPrime_superset_not_mem hnot
    obtain ⟨CC, hSeg⟩ := exists_wlSegment P
    let w : WLSegment L Atm := ⟨P, CC, hSeg⟩
    have hw : ∀ B ∈ Φ, (canonicalCNM L Atm).Forces w B :=
      fun B hB ↦ (canonicalCNM_forces_iff L w B).mpr (hsub hB)
    have hForces := hEnt (WLSegment L Atm) (canonicalCNM L Atm) (canonicalCNM_isFor L Atm) w hw
    exact hA ((canonicalCNM_forces_iff L w A).mp hForces)

/-- Completeness theorem for constructive W-logics (Sec. 4.1): `⊢_{WL} A` if and only if `A`
is constructively valid in all `WL`-models (`WLProvable L A ↔ ConstructiveValid L A`). -/
theorem wlProvable_iff_constructiveValid {Atm : Type u} {L : ModalSystem} {A : Form Atm} :
    WLProvable L A ↔ ConstructiveValid L A := by
  constructor
  · intro h W _ _ M hM
    exact WLProvable.sound hM h
  · intro hValid
    rw [← wlDeduces_empty_iff, wlDeduces_iff_constructiveEntails, constructiveEntails_def]
    intro W _ _ M hM w _
    exact hValid W M hM w

end Papers.arxiv_2210_09937
