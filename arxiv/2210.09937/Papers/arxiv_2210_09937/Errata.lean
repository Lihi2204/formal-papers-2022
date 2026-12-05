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
public import Papers.arxiv_2210_09937.ClassicalHilbert
public import Papers.arxiv_2210_09937.ConstructiveHilbert
public import Papers.arxiv_2210_09937.ConstructiveSemantics
public import Papers.arxiv_2210_09937.ConstructiveSequent
public import Papers.arxiv_2210_09937.ConstructiveCompleteness

import Papers.arxiv_2210_09937.Propositional
import Mathlib.Data.Multiset.ZeroCons

/-!
# Documented Source Discrepancy Counterexamples and Repairs

Compiling genuine-carrier counterexamples and repaired statements for the four source-paper
discrepancies documented for Tiziano Dalmonte, *Wijesekera-style constructive modal logics*
(`arXiv:2210.09937`):

1. **Sec. 2 (`L2569-2585`, `L3486`, `L3573`)**: `RawClassicalProvable` (omitting `monDia`) fails
   to derive `◇p → ◇¬¬p` and `◇p ↔ ¬□¬p` (refuted by `evalRawWeird`), unlike `ClassicalProvable`.
2. **Sec. 3, Fig. 4 (`L3861-3870`)**: Context-carrying `M_□^i`/`M_◇^i` (`RawFig4Deriv`) derive
   `{p, □⊤} ⇒ □p` and `{p, ◇⊤} ⇒ ◇p` in `EM`/`EMN`/`EMP`, refuted on `ErrataWorld`.
3. **Sec. 3.3 (`lemma:craig`, `L5310-5343`)**: Empty `Γ₁` or empty `(Γ₂, Δ)` yields an empty
   intersection alphabet; `Γ₁ ≠ 0` and `Γ₂ ≠ 0 ∨ Δ ≠ none` restores `none` (`⊥`).
4. **Sec. 4.1 (`lemma:truth lemma`, `L6041-6062`)**: Unaligned `Σ'_{⊤D}` and asymmetric
   `Σ'_{C,D}` witnesses in `WLPrime .EMD (Fin 2)` and the repaired `hasD` alignment theorem.

## Main declarations

- `RawClassicalProvable`, `evalRawWeird`, `not_rawClassicalProvable_dia_double_neg`,
  `not_rawClassicalProvable_dualDia`, `classicalProvable_dia_double_neg`,
  `classicalProvable_dualDia`.
- `RawFig4Deriv`, `rawFig4_box_emn`, `rawFig4_box_em`, `rawFig4_dia_emp`, `rawFig4_dia_em`,
  `not_constructiveValid_box_emn`, `not_constructiveValid_dia_emp`,
  `not_constructiveValid_rawFig4_em`.
- `craig_empty_left_counterexample`, `craig_empty_right_counterexample`,
  `none_mem_craig_alphabet_of_nonempty`.
- `exists_truthLemma_counter_prime`, `exists_l6044_witness_mem_target`,
  `exists_l6041_witness_not_mem_box`, `exists_distinct_pair_witnesses`,
  `not_wlDeduces_singleton_of_hasD`.

## Source correspondence

- Sec. 2, Sec. 3 Fig. 4, Sec. 3.3 `lemma:craig`, Sec. 4.1 `lemma:truth lemma`
  (`arXiv:2210.09937`).

## Formalization Notes

Formalizes counterexamples and repaired statements for four source-paper errata.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Classical Hilbert Axiomatization Without `monDia` -/

/-- Classical modal Hilbert derivability matching the unamended `axDual + monBox` presentation
without `monDia`. -/
inductive RawClassicalProvable {Atm : Type u} (L : ModalSystem) : Form Atm → Prop where
  | axI1 (A B : Form Atm) : RawClassicalProvable L (A.imp (B.imp A))
  | axI2 (A B C : Form Atm) :
      RawClassicalProvable L ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axC1 (A B : Form Atm) : RawClassicalProvable L ((A.and B).imp A)
  | axC2 (A B : Form Atm) : RawClassicalProvable L ((A.and B).imp B)
  | axC3 (A B : Form Atm) : RawClassicalProvable L (A.imp (B.imp (A.and B)))
  | axD1 (A B : Form Atm) : RawClassicalProvable L (A.imp (A.or B))
  | axD2 (A B : Form Atm) : RawClassicalProvable L (B.imp (A.or B))
  | axD3 (A B C : Form Atm) :
      RawClassicalProvable L ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | axEFQ (A : Form Atm) : RawClassicalProvable L (Form.bot.imp A)
  | axEM (A : Form Atm) : RawClassicalProvable L (A.or A.neg)
  | mp {A B : Form Atm} :
      RawClassicalProvable L (A.imp B) → RawClassicalProvable L A → RawClassicalProvable L B
  | axDual (A : Form Atm) : RawClassicalProvable L ((Form.box A).biimp (Form.dia A.neg).neg)
  | monBox {A B : Form Atm} :
      RawClassicalProvable L (A.imp B) → RawClassicalProvable L ((Form.box A).imp (Form.box B))
  | axNBox (hN : L.hasN = true) : RawClassicalProvable L (Form.box Form.top)
  | axCBox (hC : L.hasC = true) (A B : Form Atm) :
      RawClassicalProvable L (((Form.box A).and (Form.box B)).imp (Form.box (A.and B)))
  | axPBox (hP : L.hasAxiomP = true) : RawClassicalProvable L (Form.box Form.bot).neg
  | axD (hD : L.hasD = true) (A : Form Atm) :
      RawClassicalProvable L ((Form.box A).imp (Form.dia A))
  | axTBox (hT : L.hasT = true) (A : Form Atm) :
      RawClassicalProvable L ((Form.box A).imp A)

/-- Non-extensional one-world Boolean modal valuation validating every rule of
`RawClassicalProvable L` while mapping `◇(var ())` to `true` and `◇X` to the value of `X` for
all other formulas `X`. -/
@[expose] def evalRawWeird : Form Unit → Bool
  | .var _ | .bot => false
  | .and A B => evalRawWeird A && evalRawWeird B
  | .or A B => evalRawWeird A || evalRawWeird B
  | .imp A B => !evalRawWeird A || evalRawWeird B
  | .box A => evalRawWeird A
  | .dia A => if A == .var () then true else evalRawWeird A

@[simp] theorem evalRawWeird_var (p : Unit) : evalRawWeird (.var p) = false := rfl
@[simp] theorem evalRawWeird_bot : evalRawWeird .bot = false := rfl
@[simp] theorem evalRawWeird_and (A B : Form Unit) :
    evalRawWeird (.and A B) = (evalRawWeird A && evalRawWeird B) := rfl
@[simp] theorem evalRawWeird_or (A B : Form Unit) :
    evalRawWeird (.or A B) = (evalRawWeird A || evalRawWeird B) := rfl
@[simp] theorem evalRawWeird_imp (A B : Form Unit) :
    evalRawWeird (.imp A B) = (!evalRawWeird A || evalRawWeird B) := rfl
@[simp] theorem evalRawWeird_box (A : Form Unit) : evalRawWeird (.box A) = evalRawWeird A := rfl
@[simp] theorem evalRawWeird_dia (A : Form Unit) :
    evalRawWeird (.dia A) = (if A == .var () then true else evalRawWeird A) := rfl
@[simp] theorem evalRawWeird_top : evalRawWeird Form.top = true := rfl
@[simp] theorem evalRawWeird_neg (A : Form Unit) :
    evalRawWeird A.neg = !evalRawWeird A := by simp [Form.neg_def]
@[simp] theorem evalRawWeird_biimp (A B : Form Unit) :
    evalRawWeird (A.biimp B) = (evalRawWeird A == evalRawWeird B) := by
  simp only [Form.biimp_def, evalRawWeird_and, evalRawWeird_imp]
  cases evalRawWeird A <;> cases evalRawWeird B <;> rfl

/-- Soundness of `RawClassicalProvable L` under `evalRawWeird` for every `L : ModalSystem`. -/
theorem rawClassicalProvable_sound_evalRawWeird {L : ModalSystem} {A : Form Unit}
    (h : RawClassicalProvable L A) : evalRawWeird A = true := by
  induction h with
  | axI1 a b | axC1 a b | axC2 a b | axC3 a b | axD1 a b | axD2 a b | axCBox _ a b =>
    cases ha : evalRawWeird a <;> cases hb : evalRawWeird b <;> simp [ha, hb]
  | axI2 a b c | axD3 a b c =>
    cases ha : evalRawWeird a <;> cases hb : evalRawWeird b <;>
      cases hc : evalRawWeird c <;> simp [ha, hb, hc]
  | axEFQ a | axEM a | axNBox _ | axPBox _ | axTBox _ a => simp
  | mp _ _ ih₁ ih₂ => simp only [evalRawWeird_imp, ih₂] at ih₁; simpa using ih₁
  | axDual a => simp [show a.neg ≠ Form.var () by rw [Form.neg_def]; rintro ⟨⟩]
  | monBox _ ih => simpa using ih
  | axD _ a =>
    simp only [evalRawWeird_imp, evalRawWeird_box, evalRawWeird_dia]; split_ifs <;> simp

/-- `◇p → ◇¬¬p` is unprovable in `RawClassicalProvable L` for every `L : ModalSystem`. -/
theorem not_rawClassicalProvable_dia_double_neg (L : ModalSystem) :
    ¬ RawClassicalProvable L ((Form.dia (Form.var ())).imp (Form.dia (Form.var ()).neg.neg)) := by
  intro h
  have hne : (Form.var () : Form Unit).neg.neg ≠ Form.var () := by
    rw [Form.neg_def, Form.neg_def]; rintro ⟨⟩
  exact absurd (rawClassicalProvable_sound_evalRawWeird h) (by simp [hne])

/-- `◇p ↔ ¬□¬p` is unprovable in `RawClassicalProvable L` for every `L : ModalSystem`. -/
theorem not_rawClassicalProvable_dualDia (L : ModalSystem) :
    ¬ RawClassicalProvable L
      ((Form.dia (Form.var ())).biimp (Form.box (Form.var ()).neg).neg) :=
  fun h ↦ absurd (rawClassicalProvable_sound_evalRawWeird h) (by simp)

/-- In contrast to `RawClassicalProvable`, `ClassicalProvable L` (with `monDia`) derives
`◇A → ◇¬¬A` for every formula `A`. -/
theorem classicalProvable_dia_double_neg {Atm : Type u} (L : ModalSystem) (A : Form Atm) :
    ClassicalProvable L ((Form.dia A).imp (Form.dia A.neg.neg)) :=
  .monDia (ClassicalProvable.of_ipl (IPLProves.double_neg_intro A))

/-- And `ClassicalProvable L` derives `◇A ↔ ¬□¬A` (`ClassicalProvable.axDualDia`). -/
theorem classicalProvable_dualDia {Atm : Type u} (L : ModalSystem) (A : Form Atm) :
    ClassicalProvable L ((Form.dia A).biimp (Form.box A.neg).neg) :=
  ClassicalProvable.axDualDia A

/-! ### Context-Carrying Non-Normal Rules `M_□^i` and `M_◇^i` -/

/-- Unamended single-succedent sequent calculus where `mBox` and `mDia` retain the side context
`Γ` in their premisses (`Γ, A ⇒ B`). -/
inductive RawFig4Deriv {Atm : Type u} (L : ModalSystem) :
    Multiset (Form Atm) → Option (Form Atm) → Type u where
  | init (Γ : Multiset (Form Atm)) (p : Atm) : RawFig4Deriv L (.var p ::ₘ Γ) (some (.var p))
  | botL (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) : RawFig4Deriv L (.bot ::ₘ Γ) Δ
  | impL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm} :
      RawFig4Deriv L (A.imp B ::ₘ Γ) (some A) → RawFig4Deriv L (B ::ₘ Γ) Δ →
      RawFig4Deriv L (A.imp B ::ₘ Γ) Δ
  | impR {Γ : Multiset (Form Atm)} {A B : Form Atm} :
      RawFig4Deriv L (A ::ₘ Γ) (some B) → RawFig4Deriv L Γ (some (A.imp B))
  | andR {Γ : Multiset (Form Atm)} {A B : Form Atm} :
      RawFig4Deriv L Γ (some A) → RawFig4Deriv L Γ (some B) → RawFig4Deriv L Γ (some (A.and B))
  | andL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm} :
      RawFig4Deriv L (A ::ₘ B ::ₘ Γ) Δ → RawFig4Deriv L (A.and B ::ₘ Γ) Δ
  | orR₁ {Γ : Multiset (Form Atm)} {A B : Form Atm} :
      RawFig4Deriv L Γ (some A) → RawFig4Deriv L Γ (some (A.or B))
  | orR₂ {Γ : Multiset (Form Atm)} {A B : Form Atm} :
      RawFig4Deriv L Γ (some B) → RawFig4Deriv L Γ (some (A.or B))
  | orL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm} :
      RawFig4Deriv L (A ::ₘ Γ) Δ → RawFig4Deriv L (B ::ₘ Γ) Δ → RawFig4Deriv L (A.or B ::ₘ Γ) Δ
  | mBox (hnc : L.hasC = false) (Γ : Multiset (Form Atm)) {A B : Form Atm} :
      RawFig4Deriv L (A ::ₘ Γ) (some B) → RawFig4Deriv L (.box A ::ₘ Γ) (some (.box B))
  | mDia (hnc : L.hasC = false) (Γ : Multiset (Form Atm)) {A B : Form Atm} :
      RawFig4Deriv L (A ::ₘ Γ) (some B) → RawFig4Deriv L (.dia A ::ₘ Γ) (some (.dia B))
  | dualAndM (hnc : L.hasC = false) (Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm))
      {A B : Form Atm} : RawFig4Deriv L {A, B} none → RawFig4Deriv L (.box A ::ₘ .dia B ::ₘ Γ') Δ
  | cBox (hc : L.hasC = true) (hnn : L.hasN = false) (Γ Γ' : Multiset (Form Atm))
      {A B : Form Atm} : RawFig4Deriv L (A ::ₘ Γ) (some B) →
      RawFig4Deriv L (.box A ::ₘ (boxMultiset Γ + Γ')) (some (.box B))
  | cDia (hc : L.hasC = true) (hnn : L.hasN = false) (Γ Γ' : Multiset (Form Atm))
      {A B : Form Atm} : RawFig4Deriv L (A ::ₘ Γ) (some B) →
      RawFig4Deriv L (.dia A ::ₘ (boxMultiset Γ + Γ')) (some (.dia B))
  | dualAndC (hc : L.hasC = true) (hnn : L.hasN = false) (Γ Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) {A B : Form Atm} : RawFig4Deriv L (A ::ₘ B ::ₘ Γ) none →
      RawFig4Deriv L (.box A ::ₘ .dia B ::ₘ (boxMultiset Γ + Γ')) Δ
  | kBox (hc : L.hasC = true) (hn : L.hasN = true) (Γ Γ' : Multiset (Form Atm)) {A : Form Atm} :
      RawFig4Deriv L Γ (some A) → RawFig4Deriv L (boxMultiset Γ + Γ') (some (.box A))
  | kDia (hc : L.hasC = true) (hn : L.hasN = true) (Γ Γ' : Multiset (Form Atm))
      {A B : Form Atm} : RawFig4Deriv L (A ::ₘ Γ) (some B) →
      RawFig4Deriv L (.dia A ::ₘ (boxMultiset Γ + Γ')) (some (.dia B))
  | dualAndK (hc : L.hasC = true) (hn : L.hasN = true) (Γ Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) {A : Form Atm} :
      RawFig4Deriv L (A ::ₘ Γ) none → RawFig4Deriv L (.dia A ::ₘ (boxMultiset Γ + Γ')) Δ
  | nBox (hnc : L.hasC = false) (hn : L.hasN = true) (Γ' : Multiset (Form Atm)) {A : Form Atm} :
      RawFig4Deriv L 0 (some A) → RawFig4Deriv L Γ' (some (.box A))
  | nDia (hnc : L.hasC = false) (hn : L.hasN = true) (Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) {A : Form Atm} :
      RawFig4Deriv L {A} none → RawFig4Deriv L (.dia A ::ₘ Γ') Δ
  | pBox (hp : L.hasRuleP = true) (Γ' : Multiset (Form Atm)) (Δ : Option (Form Atm))
      {A : Form Atm} : RawFig4Deriv L {A} none → RawFig4Deriv L (.box A ::ₘ Γ') Δ
  | pDia (hp : L.hasRuleP = true) (Γ' : Multiset (Form Atm)) {A : Form Atm} :
      RawFig4Deriv L 0 (some A) → RawFig4Deriv L Γ' (some (.dia A))
  | dRule (hnc : L.hasC = false) (hd : L.hasD = true) (Γ' : Multiset (Form Atm))
      {A B : Form Atm} :
      RawFig4Deriv L {A} (some B) → RawFig4Deriv L (.box A ::ₘ Γ') (some (.dia B))
  | dBox (hnc : L.hasC = false) (hd : L.hasD = true) (Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) {A B : Form Atm} :
      RawFig4Deriv L {A, B} none → RawFig4Deriv L (.box A ::ₘ .box B ::ₘ Γ') Δ
  | cdRule (hc : L.hasC = true) (hd : L.hasD = true) (Γ Γ' : Multiset (Form Atm)) {A : Form Atm} :
      RawFig4Deriv L Γ (some A) → RawFig4Deriv L (boxMultiset Γ + Γ') (some (.dia A))
  | cdBox (hc : L.hasC = true) (hd : L.hasD = true) (Γ Γ' : Multiset (Form Atm))
      (Δ : Option (Form Atm)) : RawFig4Deriv L Γ none → RawFig4Deriv L (boxMultiset Γ + Γ') Δ
  | tBox (ht : L.hasT = true) (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) {A : Form Atm} :
      RawFig4Deriv L (.box A ::ₘ A ::ₘ Γ) Δ → RawFig4Deriv L (.box A ::ₘ Γ) Δ
  | tDia (ht : L.hasT = true) (Γ : Multiset (Form Atm)) {A : Form Atm} :
      RawFig4Deriv L Γ (some A) → RawFig4Deriv L Γ (some (.dia A))

private def rawFig4_init_top {L : ModalSystem} :
    RawFig4Deriv L (Form.top ::ₘ {Form.var ()}) (some (Form.var ())) := by
  simp only [← Multiset.cons_zero]; rw [Multiset.cons_swap]; exact .init {Form.top} ()

private lemma rawFig4_box_of_hasC_false {L : ModalSystem} (hnc : L.hasC = false) :
    Nonempty (RawFig4Deriv L ({Form.var (), .box .top} : Multiset (Form Unit))
      (some (.box (Form.var ())))) := by
  have h := RawFig4Deriv.mBox hnc ({Form.var ()} : Multiset (Form Unit)) rawFig4_init_top
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at h ⊢
  rw [Multiset.cons_swap] at h; exact ⟨h⟩

private lemma rawFig4_dia_of_hasC_false {L : ModalSystem} (hnc : L.hasC = false) :
    Nonempty (RawFig4Deriv L ({Form.var (), .dia .top} : Multiset (Form Unit))
      (some (.dia (Form.var ())))) := by
  have h := RawFig4Deriv.mDia hnc ({Form.var ()} : Multiset (Form Unit)) rawFig4_init_top
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero] at h ⊢
  rw [Multiset.cons_swap] at h; exact ⟨h⟩

/-- Explicit `RawFig4Deriv` derivation of `{var (), box top} ⇒ box (var ())` in `EMN`. -/
theorem rawFig4_box_emn : Nonempty (RawFig4Deriv .EMN
    ({Form.var (), .box .top} : Multiset (Form Unit)) (some (.box (Form.var ())))) :=
  rawFig4_box_of_hasC_false rfl

/-- Explicit `RawFig4Deriv` derivation of `{var (), box top} ⇒ box (var ())` in `EM`. -/
theorem rawFig4_box_em : Nonempty (RawFig4Deriv .EM
    ({Form.var (), .box .top} : Multiset (Form Unit)) (some (.box (Form.var ())))) :=
  rawFig4_box_of_hasC_false rfl

/-- Explicit `RawFig4Deriv` derivation of `{var (), dia top} ⇒ dia (var ())` in `EMP`. -/
theorem rawFig4_dia_emp : Nonempty (RawFig4Deriv .EMP
    ({Form.var (), .dia .top} : Multiset (Form Unit)) (some (.dia (Form.var ())))) :=
  rawFig4_dia_of_hasC_false rfl

/-- Explicit `RawFig4Deriv` derivation of `{var (), dia top} ⇒ dia (var ())` in `EM`. -/
theorem rawFig4_dia_em : Nonempty (RawFig4Deriv .EM
    ({Form.var (), .dia .top} : Multiset (Form Unit)) (some (.dia (Form.var ())))) :=
  rawFig4_dia_of_hasC_false rfl

private inductive ErrataWorld : Type | w0 | w1 deriving DecidableEq

private instance instNonemptyErrataWorld : Nonempty ErrataWorld := ⟨.w0⟩

private instance instPreorderErrataWorld : Preorder ErrataWorld where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2

private def errataCNM : CNM ErrataWorld Unit where
  neigh _ := {{.w1}}
  val _ := ⟨{.w0}, fun _ _ hle ha ↦ hle ▸ ha⟩

private lemma errataCNM_isFor {L : ModalSystem} (hT : L.hasT = false) : errataCNM.IsFor L := by
  refine ⟨fun _ _ ↦ ⟨{.w1}, Set.mem_singleton _⟩, fun _ _ α hα β hβ ↦ ?_,
    fun _ _ hmem ↦ ?_, fun _ _ α hα β hβ ↦ ?_, fun ht ↦ absurd ht (by rw [hT]; decide)⟩
  · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ, Set.inter_self]
    exact Set.mem_singleton _
  · exact absurd ((Set.mem_singleton_iff.mp hmem).symm ▸ Set.mem_singleton _)
      (Set.notMem_empty _)
  · rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ]
    exact ⟨.w1, Set.mem_singleton _, Set.mem_singleton _⟩

private lemma forces_conjMultiset_of {W : Type*} [Preorder W] {Atm : Type u}
    (M : CNM W Atm) (w : W) {Γ : Multiset (Form Atm)}
    (hΓ : ∀ B ∈ Γ, M.Forces w B) : M.Forces w (conjMultiset Γ) := by
  rw [conjMultiset_def]
  suffices h : ∀ l : List (Form Atm), (∀ B ∈ l, M.Forces w B) → M.Forces w (conjList l) from
    h Γ.toList fun B hB ↦ hΓ B (Multiset.mem_toList.mp hB)
  intro l
  induction l with
  | nil => intro _; exact M.forces_top w
  | cons A tl ih =>
    intro hl; cases tl with
    | nil => simpa using hl A List.mem_cons_self
    | cons _ _ =>
      exact ⟨hl A List.mem_cons_self, ih fun C hC ↦ hl C (List.mem_cons_of_mem A hC)⟩

private lemma errataCNM_forces_ant {X : Form Unit} (hX : errataCNM.Forces .w0 X) :
    errataCNM.Forces .w0 (conjMultiset ({Form.var (), X} : Multiset (Form Unit))) := by
  refine forces_conjMultiset_of errataCNM .w0 fun B hB ↦ ?_
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hB
  rcases hB with rfl | rfl <;> [exact Set.mem_singleton _; exact hX]

private lemma not_valid_and_provable_of_errataCNM {L : ModalSystem} (hT : L.hasT = false)
    {F : Form Unit} (hF : ¬ errataCNM.Forces .w0 F) :
    ¬ ConstructiveValid L F ∧ ¬ WLProvable L F :=
  have hNV : ¬ ConstructiveValid L F :=
    fun hv ↦ hF (hv ErrataWorld errataCNM (errataCNM_isFor hT) .w0)
  ⟨hNV, fun hp ↦ hNV fun _ _ _ _ hM ↦ WLProvable.sound hM hp⟩

private lemma not_valid_and_provable_box {L : ModalSystem} (hT : L.hasT = false) :
    ¬ ConstructiveValid L (seqFormula ({Form.var (), .box .top} : Multiset (Form Unit))
      (some (.box (Form.var ())))) ∧
    ¬ WLProvable L (seqFormula ({Form.var (), .box .top} : Multiset (Form Unit))
      (some (.box (Form.var ())))) := by
  refine not_valid_and_provable_of_errataCNM hT fun h ↦ ?_
  rw [seqFormula_of_ne_zero (by simp), optDisj_some, CNM.forces_imp] at h
  have hAnt := errataCNM_forces_ant (X := .box .top)
    (fun _ _ ↦ ⟨{.w1}, Set.mem_singleton _, fun u _ ↦ errataCNM.forces_top u⟩)
  obtain ⟨α, hα, hbox⟩ := h .w0 rfl hAnt .w0 rfl
  have hw0 : ErrataWorld.w1 = .w0 := Set.mem_singleton_iff.mp
    (hbox .w1 ((Set.mem_singleton_iff.mp hα).symm ▸ Set.mem_singleton _))
  cases hw0

private lemma not_valid_and_provable_dia {L : ModalSystem} (hT : L.hasT = false) :
    ¬ ConstructiveValid L (seqFormula ({Form.var (), .dia .top} : Multiset (Form Unit))
      (some (.dia (Form.var ())))) ∧
    ¬ WLProvable L (seqFormula ({Form.var (), .dia .top} : Multiset (Form Unit))
      (some (.dia (Form.var ())))) := by
  refine not_valid_and_provable_of_errataCNM hT fun h ↦ ?_
  rw [seqFormula_of_ne_zero (by simp), optDisj_some, CNM.forces_imp] at h
  have hAnt := errataCNM_forces_ant (X := .dia .top) fun _ _ α hα ↦ by
    rw [Set.mem_singleton_iff.mp hα]; exact ⟨.w1, Set.mem_singleton _, errataCNM.forces_top .w1⟩
  obtain ⟨u, hu, huvar⟩ := h .w0 rfl hAnt .w0 rfl {.w1} (Set.mem_singleton _)
  exact absurd ((Set.mem_singleton_iff.mp hu).symm.trans (Set.mem_singleton_iff.mp huvar))
    (by decide)

/-- `{var (), box top} ⇒ box (var ())` is neither constructively valid nor `WL`-provable in
`EMN`. -/
theorem not_constructiveValid_box_emn :
    ¬ ConstructiveValid .EMN (seqFormula ({Form.var (), .box .top} : Multiset (Form Unit))
      (some (.box (Form.var ())))) ∧
    ¬ WLProvable .EMN (seqFormula ({Form.var (), .box .top} : Multiset (Form Unit))
      (some (.box (Form.var ())))) :=
  not_valid_and_provable_box rfl

/-- `{var (), dia top} ⇒ dia (var ())` is neither constructively valid nor `WL`-provable in
`EMP`. -/
theorem not_constructiveValid_dia_emp :
    ¬ ConstructiveValid .EMP (seqFormula ({Form.var (), .dia .top} : Multiset (Form Unit))
      (some (.dia (Form.var ())))) ∧
    ¬ WLProvable .EMP (seqFormula ({Form.var (), .dia .top} : Multiset (Form Unit))
      (some (.dia (Form.var ())))) :=
  not_valid_and_provable_dia rfl

/-- Neither context-carrying modal sequent is constructively valid or `WL`-provable in `EM`. -/
theorem not_constructiveValid_rawFig4_em :
    ¬ ConstructiveValid .EM (seqFormula ({Form.var (), .box .top} : Multiset (Form Unit))
      (some (.box (Form.var ())))) ∧
    ¬ WLProvable .EM (seqFormula ({Form.var (), .box .top} : Multiset (Form Unit))
      (some (.box (Form.var ())))) ∧
    ¬ ConstructiveValid .EM (seqFormula ({Form.var (), .dia .top} : Multiset (Form Unit))
      (some (.dia (Form.var ())))) ∧
    ¬ WLProvable .EM (seqFormula ({Form.var (), .dia .top} : Multiset (Form Unit))
      (some (.dia (Form.var ())))) :=
  ⟨(not_valid_and_provable_box rfl).1, (not_valid_and_provable_box rfl).2,
    (not_valid_and_provable_dia rfl).1, (not_valid_and_provable_dia rfl).2⟩

/-! ### Empty-Partition Edge Cases in Craig Interpolation (`lemma:craig`) -/

/-- Counterexample with `Γ₁ = 0`: `0 + 0 ⇒ ⊤` is `WSeqProvable`, yet no formula `C` has
`C.varSet` contained in the empty intersection alphabet. -/
theorem craig_empty_left_counterexample (L : ModalSystem) :
    WSeqProvable L ((0 : Multiset (Form Unit)) + 0) (some Form.top) ∧
    ∀ C : Form Unit, ¬ (C.varSet ⊆
      Form.varSetMultiset (0 : Multiset (Form Unit)) ∩
        (Form.varSetMultiset 0 ∪ Form.varSetOpt (some Form.top))) :=
  ⟨⟨.impR (.botL 0 (some .bot))⟩, fun C hsub ↦ by simpa using hsub (Form.none_mem_varSet C)⟩

/-- Counterexample with `(Γ₂, Δ) = (0, none)`: `{⊥} + 0 ⇒` is `WSeqProvable`, yet no formula
`C` has `C.varSet` contained in the empty intersection alphabet. -/
theorem craig_empty_right_counterexample (L : ModalSystem) :
    WSeqProvable L ({Form.bot} + (0 : Multiset (Form Unit))) none ∧
    ∀ C : Form Unit, ¬ (C.varSet ⊆
      Form.varSetMultiset ({Form.bot} : Multiset (Form Unit)) ∩
        (Form.varSetMultiset 0 ∪ Form.varSetOpt none)) :=
  ⟨⟨.botL 0 none⟩, fun C hsub ↦ by simpa using hsub (Form.none_mem_varSet C)⟩

/-- Requiring `Γ₁ ≠ 0` and `(Γ₂ ≠ 0 ∨ Δ ≠ none)` restores `none` (`⊥`) in the Craig
interpolation alphabet `var(Γ₁) ∩ var(Γ₂, Δ)`. -/
theorem none_mem_craig_alphabet_of_nonempty {Atm : Type u}
    {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) :
    (none : Option Atm) ∈
      Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero h₁
  refine ⟨⟨A, hA, Form.none_mem_varSet A⟩, ?_⟩
  rcases h₂ with hΓ₂ | hΔ
  · obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hΓ₂
    exact Or.inl ⟨B, hB, Form.none_mem_varSet B⟩
  · cases Δ with
    | none => exact absurd rfl hΔ
    | some C => exact Or.inr (Form.none_mem_varSet C)

/-! ### Truth Lemma Witnesses (`lemma:truth lemma`) and Alignment Repair -/

private def unitFin2CNM (n : Set (Set Unit)) (v : Fin 2 → Set Unit) : CNM Unit (Fin 2) where
  neigh _ := n
  val i := ⟨v i, fun _ _ _ h ↦ h⟩

private lemma unitFin2CNM_isFor_EMD (n : Set (Set Unit)) (v : Fin 2 → Set Unit)
    (hp : ∅ ∉ n) (hd : ∀ α ∈ n, ∀ β ∈ n, (α ∩ β).Nonempty) : (unitFin2CNM n v).IsFor .EMD :=
  ⟨fun hn ↦ absurd hn (by decide), fun hc ↦ absurd hc (by decide),
    fun _ _ ↦ hp, fun _ _ ↦ hd, fun ht ↦ absurd ht (by decide)⟩

private lemma unitFin2CNM_univ_isFor (v : Fin 2 → Set Unit) :
    (unitFin2CNM {Set.univ} v).IsFor .EMD :=
  unitFin2CNM_isFor_EMD _ _ (by simp [Set.ext_iff]) fun α hα β hβ ↦ by
    rw [Set.mem_singleton_iff.mp hα, Set.mem_singleton_iff.mp hβ]
    exact ⟨(), Set.mem_univ _, Set.mem_univ _⟩

private lemma unitFin2CNM_forces_var (n : Set (Set Unit)) (v : Fin 2 → Set Unit) (i : Fin 2) :
    (unitFin2CNM n v).Forces () (.var i) ↔ () ∈ v i := Iff.rfl

private lemma not_wlDeduces_bot_of_all_forces {Φ : Set (Form (Fin 2))}
    (hΦ : Φ ⊆ {Form.top, .box Form.top, .var 0, .var 1}) : ¬ WLDeduces .EMD Φ .bot := by
  let M := unitFin2CNM {Set.univ} (fun _ ↦ Set.univ)
  refine fun hDed ↦ M.forces_bot () (WLDeduces.sound (unitFin2CNM_univ_isFor _) (fun B hB ↦ ?_)
    hDed)
  rcases hΦ hB with rfl | rfl | rfl | hB
  · exact M.forces_top ()
  · exact fun _ _ ↦ ⟨Set.univ, Set.mem_singleton _, fun u _ ↦ M.forces_top u⟩
  · exact (unitFin2CNM_forces_var _ _ 0).mpr (Set.mem_univ _)
  · rw [Set.mem_singleton_iff.mp hB]; exact (unitFin2CNM_forces_var _ _ 1).mpr (Set.mem_univ _)

/-- Genuine `WLPrime .EMD (Fin 2)` witness `S` containing `□(var 0)` and `◇⊤` while omitting
`◇(var 1)`. -/
theorem exists_truthLemma_counter_prime :
    ∃ S : WLPrime .EMD (Fin 2),
      .box (.var 0) ∈ S.1 ∧ .dia (.var 1) ∉ S.1 ∧ .dia Form.top ∈ S.1 := by
  let M := unitFin2CNM {Set.univ} (fun i ↦ if i = 0 then Set.univ else ∅)
  have hNotDed : ¬ WLDeduces .EMD ({.box (Form.var 0)} : Set (Form (Fin 2))) (.dia (.var 1)) := by
    intro hDed
    have hw : ∀ B ∈ ({.box (Form.var 0)} : Set (Form (Fin 2))), M.Forces () B := fun _ hB ↦
      Set.mem_singleton_iff.mp hB ▸ fun _ _ ↦ ⟨Set.univ, Set.mem_singleton _, fun _ _ ↦
        (unitFin2CNM_forces_var _ _ 0).mpr (Set.mem_univ _)⟩
    obtain ⟨_, _, hu⟩ := WLDeduces.sound (unitFin2CNM_univ_isFor _) hw hDed () le_rfl
      Set.univ (Set.mem_singleton _)
    exact (unitFin2CNM_forces_var _ _ 1).mp hu
  obtain ⟨S, hsub, hNotDia⟩ := exists_wlPrime_superset_not_mem hNotDed
  exact ⟨S, hsub (Set.mem_singleton _), hNotDia, S.mem_of_provable (.axPDia rfl)⟩

/-- There exists a prime witness `P : WLPrime .EMD (Fin 2)` containing `{⊤, var 0}` with
`var 1 ∈ P.1`, so `P ∉ U'` for every `U' ⊆ {Q | var 1 ∉ Q.1}`. -/
theorem exists_l6044_witness_mem_target :
    ∃ P : WLPrime .EMD (Fin 2),
      ({Form.top, .var 0} : Set (Form (Fin 2))) ⊆ P.1 ∧ .var 1 ∈ P.1 ∧
        ∀ U' ⊆ {Q : WLPrime .EMD (Fin 2) | .var 1 ∉ Q.1}, P ∉ U' := by
  have hNotDed : ¬ WLDeduces .EMD ({Form.top, .var 0, .var 1} : Set (Form (Fin 2))) .bot :=
    not_wlDeduces_bot_of_all_forces fun _ hB ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB ⊢; tauto
  obtain ⟨P, hsub, _⟩ := exists_wlPrime_superset_not_mem hNotDed
  exact ⟨P, fun _ hX ↦ hsub (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX ⊢; tauto),
    hsub (by simp), fun U' hU' hPU' ↦ hU' hPU' (hsub (by simp))⟩

/-- There exists a prime witness `Q : WLPrime .EMD (Fin 2)` with `⊤ ∈ Q.1` and `var 1 ∉ Q.1`
that omits `var 0`, so `Q ∉ U_D` for every `U_D ⊆ {R | var 0 ∈ R.1}`. -/
theorem exists_l6041_witness_not_mem_box :
    ∃ Q : WLPrime .EMD (Fin 2),
      Form.top ∈ Q.1 ∧ .var 1 ∉ Q.1 ∧ .var 0 ∉ Q.1 ∧
        ∀ U_D ⊆ {R : WLPrime .EMD (Fin 2) | .var 0 ∈ R.1}, Q ∉ U_D := by
  have hNotDed :
      ¬ WLDeduces .EMD ({Form.top} : Set (Form (Fin 2))) ((Form.var 0).or (Form.var 1)) := by
    intro hDed
    have hw : ∀ B ∈ ({Form.top} : Set (Form (Fin 2))), (unitCNM (Fin 2)).Forces () B :=
      fun _ hB ↦ Set.mem_singleton_iff.mp hB ▸ (unitCNM (Fin 2)).forces_top ()
    rcases WLDeduces.sound (unitCNM_isFor .EMD (Fin 2)) hw hDed with h | h <;> exact h
  obtain ⟨Q, hsub, hNotOr⟩ := exists_wlPrime_superset_not_mem hNotDed
  have h0 : .var 0 ∉ Q.1 := fun hm ↦ hNotOr (Q.or_mem_iff.mpr (Or.inl hm))
  have h1 : .var 1 ∉ Q.1 := fun hm ↦ hNotOr (Q.or_mem_iff.mpr (Or.inr hm))
  exact ⟨Q, hsub (Set.mem_singleton _), h1, h0, fun U_D hU_D hQU ↦ h0 (hU_D hQU)⟩

/-- Asymmetric pair witnesses `P₁ ≠ P₂ : WLPrime .EMD (Fin 2)` both containing `{var 0, var 1}`,
separated on `□⊤`. -/
theorem exists_distinct_pair_witnesses :
    ∃ P₁ P₂ : WLPrime .EMD (Fin 2),
      P₁ ≠ P₂ ∧ ({.var 0, .var 1} : Set (Form (Fin 2))) ⊆ P₁.1 ∧
        ({.var 0, .var 1} : Set (Form (Fin 2))) ⊆ P₂.1 := by
  have hNotDed₁ :
      ¬ WLDeduces .EMD ({.var 0, .var 1, .box Form.top} : Set (Form (Fin 2))) .bot :=
    not_wlDeduces_bot_of_all_forces fun _ hB ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB ⊢; tauto
  let M₂ := unitFin2CNM ∅ (fun _ ↦ Set.univ)
  have hM₂ : M₂.IsFor .EMD :=
    unitFin2CNM_isFor_EMD _ _ (Set.notMem_empty _) (fun _ hα ↦ False.elim hα)
  have hNotDed₂ : ¬ WLDeduces .EMD ({.var 0, .var 1} : Set (Form (Fin 2))) (.box Form.top) := by
    intro hDed
    have hw : ∀ B ∈ ({.var 0, .var 1} : Set (Form (Fin 2))), M₂.Forces () B := fun _ hB ↦ by
      rcases Set.mem_insert_iff.mp hB with rfl | hB
      · exact (unitFin2CNM_forces_var _ _ 0).mpr (Set.mem_univ _)
      · rw [Set.mem_singleton_iff.mp hB]
        exact (unitFin2CNM_forces_var _ _ 1).mpr (Set.mem_univ _)
    obtain ⟨α, hα, _⟩ := WLDeduces.sound hM₂ hw hDed () le_rfl
    exact Set.notMem_empty α hα
  obtain ⟨P₁, hsub₁, _⟩ := exists_wlPrime_superset_not_mem hNotDed₁
  obtain ⟨P₂, hsub₂, hNotBox⟩ := exists_wlPrime_superset_not_mem hNotDed₂
  exact ⟨P₁, P₂, fun heq ↦ hNotBox (heq ▸ hsub₁ (by simp)),
    fun _ hX ↦ hsub₁ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX ⊢; tauto),
    hsub₂⟩

/-- Repaired alignment theorem for the truth lemma: whenever `L.hasD = true`, `□D ∈ S` and
`◇B ∉ S` entail `¬ WLDeduces L {D} B` (yielding a single aligned prime witness `P` with `D ∈ P`
and `B ∉ P`). -/
theorem not_wlDeduces_singleton_of_hasD {Atm : Type u} {L : ModalSystem} (hD : L.hasD = true)
    (S : WLPrime L Atm) {D B : Form Atm} (hBox : .box D ∈ S.1) (hNotDia : .dia B ∉ S.1) :
    ¬ WLDeduces L {D} B := by
  intro hDed
  have hIns : WLDeduces L (insert D ∅) B := WLDeduces.mono (fun _ hx ↦ by simpa using hx) hDed
  rw [WLDeduces.deduction] at hIns
  obtain ⟨Γ, hΓ, hp⟩ := hIns
  have hΓ0 : Γ = ∅ := Finset.coe_eq_empty.mp (Set.eq_empty_of_subset hΓ rfl)
  subst hΓ0
  rw [Finset.empty_val, conjMultiset_zero] at hp
  have hImp : WLProvable L ((Form.box D).imp (.dia B)) :=
    WLProvable.imp_trans (.axD hD D) (.monDia (.mp hp WLProvable.top))
  exact hNotDia (S.mem_of_deduces (WLDeduces.mp (WLDeduces.of_wlProvable hImp)
    (WLDeduces.hyp hBox)))

end Papers.arxiv_2210_09937
