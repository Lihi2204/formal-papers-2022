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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.BooleanAlgebra.Defs
public import Papers.arxiv_2210_09937.Syntax
public import Papers.arxiv_2210_09937.ConstructiveHilbert
public import Papers.arxiv_2210_09937.ConstructiveSequent

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Find
import Papers.arxiv_2210_09937.ConstructiveSequentContraction
import Papers.arxiv_2210_09937.ConstructiveSequentEquiv

/-!
# Decidability of Constructive Wijesekera-Style Modal Logics

Computable loop-checked backward proof search over reduced subformula sequents for all fourteen
constructive single-succedent sequent calculi `WSeqProvable` (`G_{WL}`) and Hilbert systems
`WLProvable` (`WL`) studied in Tiziano Dalmonte, *Wijesekera-style constructive modal logics*
(`arXiv:2210.09937`, Sec. 3.2).

Because every rule of `G_{WL}` strictly reduces formula complexity except `L→` (`impL`) and
`T_□^i` (`tBox`), which copy their principal formula into a premiss while staying inside the
subformula closure of the root sequent, backward proof search over set-reduced sequents
`(Φ, Δ)` with ancestor loop-checking terminates within `2 ^ |S| * (|S| + 1)` steps while remaining
complete via minimal-height derivations. All results in this module are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2210_09937.seqSubformulas`, `Papers.arxiv_2210_09937.unboxSet`,
  `Papers.arxiv_2210_09937.searchWSeq`: finite subformula closure of a sequent, unboxed
  subformula filter, and fuel-bounded loop-checked backward proof search.
- `Papers.arxiv_2210_09937.decideWSeq`, `Papers.arxiv_2210_09937.decideWSeq_def`,
  `Papers.arxiv_2210_09937.decideWSeq_eq_true_iff`: computable `Bool` decision procedure for
  `WSeqProvable L Γ Δ` and its soundness-and-completeness equivalence.
- `Papers.arxiv_2210_09937.decideWL`, `Papers.arxiv_2210_09937.decideWL_def`,
  `Papers.arxiv_2210_09937.decideWL_eq_true_iff`: computable `Bool` decision procedure for
  `WLProvable L A` and its soundness-and-completeness equivalence.
- `Papers.arxiv_2210_09937.instDecidableWSeqProvable`,
  `Papers.arxiv_2210_09937.instDecidableWLProvable`,
  `Papers.arxiv_2210_09937.wSeqProvable_decidable`,
  `Papers.arxiv_2210_09937.wlProvable_decidable`: computable `Decidable` instances and explicit
  decidability procedures, verified by kernel `decide` examples on `Form (Fin 2)`.

## Source correspondence

- Loop-checked backward proof search and decidability of all 14 constructive W-logics (Sec. 3.2,
  `Dal_aiml2022_comolo_arxive.tex` lines 5227–5256): `searchWSeq`, `decideWSeq`,
  `decideWSeq_eq_true_iff`, `decideWL`, `decideWL_eq_true_iff`, `instDecidableWSeqProvable`,
  `instDecidableWLProvable`, `wlProvable_decidable`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Finite Subformula Universe and Set-Reduced Sequents -/

/-- Finite set of all syntactic subformulas occurring in a single-succedent sequent `Γ ⇒ Δ`. -/
@[expose] def seqSubformulas {Atm : Type u} [DecidableEq Atm]
    (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) : Finset (Form Atm) :=
  Γ.toFinset.biUnion Form.subformulas ∪ match Δ with
    | none => ∅
    | some B => B.subformulas

/-- Definitional expansion of `seqSubformulas`. -/
lemma seqSubformulas_def {Atm : Type u} [DecidableEq Atm]
    (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    seqSubformulas Γ Δ = (Γ.toFinset.biUnion Form.subformulas ∪ match Δ with
      | none => ∅
      | some B => B.subformulas) :=
  rfl

/-- Subset of formulas `X ∈ S` whose boxed form `□X` belongs to the reduced antecedent `Φ`. -/
@[expose] def unboxSet {Atm : Type u} [DecidableEq Atm]
    (S Φ : Finset (Form Atm)) : Finset (Form Atm) :=
  S.filter fun X ↦ .box X ∈ Φ

/-- Definitional expansion of `unboxSet`. -/
lemma unboxSet_def {Atm : Type u} [DecidableEq Atm] (S Φ : Finset (Form Atm)) :
    unboxSet S Φ = S.filter fun X ↦ .box X ∈ Φ :=
  rfl

/-- Membership characterization for `unboxSet`. -/
@[simp, grind =] theorem mem_unboxSet {Atm : Type u} [DecidableEq Atm]
    {S Φ : Finset (Form Atm)} {X : Form Atm} :
    X ∈ unboxSet S Φ ↔ X ∈ S ∧ .box X ∈ Φ :=
  Finset.mem_filter

section SubformulaUniverse

variable {Atm : Type u} [DecidableEq Atm]

private abbrev ReducedSeq (Atm : Type u) := Finset (Form Atm) × Option (Form Atm)

private def IsSubformulaClosed (S : Finset (Form Atm)) : Prop :=
  ∀ A ∈ S, A.subformulas ⊆ S

private lemma isSubformulaClosed_seqSubformulas (Γ : Multiset (Form Atm))
    (Δ : Option (Form Atm)) : IsSubformulaClosed (seqSubformulas Γ Δ) := by
  intro A hA
  rcases Finset.mem_union.mp hA with hL | hR
  · obtain ⟨C, hC, hAC⟩ := Finset.mem_biUnion.mp hL
    exact (Form.subformulas_subset_of_mem hAC).trans
      ((Finset.subset_biUnion_of_mem Form.subformulas hC).trans Finset.subset_union_left)
  · cases Δ with
    | none => simp at hR
    | some B => exact (Form.subformulas_subset_of_mem hR).trans Finset.subset_union_right

private lemma toFinset_subset_seqSubformulas (Γ : Multiset (Form Atm))
    (Δ : Option (Form Atm)) : Γ.toFinset ⊆ seqSubformulas Γ Δ :=
  fun A hA ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨A, hA, Form.self_mem_subformulas A⟩)

private lemma mem_seqSubformulas_of_some {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    {B : Form Atm} (hΔ : Δ = some B) : B ∈ seqSubformulas Γ Δ := by
  subst hΔ; exact Finset.mem_union_right _ (Form.self_mem_subformulas B)

private def reducedUniverse (S : Finset (Form Atm)) : Finset (ReducedSeq Atm) :=
  S.powerset ×ˢ insert none (S.image some)

private lemma mem_reducedUniverse_iff {S : Finset (Form Atm)} {seq : ReducedSeq Atm} :
    seq ∈ reducedUniverse S ↔ seq.1 ⊆ S ∧ ∀ B, seq.2 = some B → B ∈ S := by
  rcases seq with ⟨Φ, Δ⟩
  simp only [reducedUniverse, Finset.mem_product, Finset.mem_powerset, Finset.mem_insert,
    Finset.mem_image]
  refine and_congr_right' ?_
  cases Δ <;> simp

private lemma card_reducedUniverse (S : Finset (Form Atm)) :
    (reducedUniverse S).card = 2 ^ S.card * (S.card + 1) := by
  have hnone : (none : Option (Form Atm)) ∉ S.image some := by simp
  rw [reducedUniverse, Finset.card_product, Finset.card_powerset,
    Finset.card_insert_of_notMem hnone,
    Finset.card_image_of_injective _ (Option.some_injective (Form Atm)), add_comm]

private lemma unboxSet_subset (S Φ : Finset (Form Atm)) : unboxSet S Φ ⊆ S :=
  Finset.filter_subset _ _

private lemma mem_unboxSet_of_closed {S Φ : Finset (Form Atm)} (hS : IsSubformulaClosed S)
    (hΦ : Φ ⊆ S) {X : Form Atm} (hX : .box X ∈ Φ) : X ∈ unboxSet S Φ :=
  mem_unboxSet.mpr ⟨hS (.box X) (hΦ hX) (by simp), hX⟩

end SubformulaUniverse

/-! ### Height-Preserving Set-Inclusion Weakening -/

section HeightPreservingSubset

variable {Atm : Type u} {L : ModalSystem}

private lemma hp_absorb_of_subset {n : ℕ} {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (h : WSeqProvableH L n (Γ₁ + Γ₂) Δ) : WSeqProvableH L n Γ₂ Δ := by
  classical
  induction Γ₁ using Multiset.induction_on with
  | empty => simpa using h
  | cons A Γ₁' ih =>
    have hA : A ∈ Γ₂ := hsub A (Multiset.mem_cons_self A Γ₁')
    rw [Multiset.cons_add] at h
    have h1 : WSeqProvableH L n (A ::ₘ A ::ₘ (Γ₁' + Γ₂.erase A)) Δ := by
      rwa [← Multiset.add_cons, Multiset.cons_erase hA]
    have h2 : WSeqProvableH L n (A ::ₘ (Γ₁' + Γ₂.erase A)) Δ := WSeqDeriv.hp_Lctr h1
    rw [← Multiset.add_cons, Multiset.cons_erase hA] at h2
    exact ih (fun x hx ↦ hsub x (Multiset.mem_cons_of_mem hx)) h2

private lemma hp_wk_of_subset {n : ℕ} {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (h : WSeqProvableH L n Γ₁ Δ) : WSeqProvableH L n Γ₂ Δ := by
  have h1 : WSeqProvableH L n (Γ₁ + Γ₂) Δ := by
    rw [Multiset.add_comm]; exact WSeqDeriv.hp_Lwk_add Γ₂ h
  exact hp_absorb_of_subset hsub h1

private lemma exists_height_lt_of_mem_subset {h : ℕ} {Γ₁ Γ₂ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (d : WSeqDeriv L Γ₁ Δ)
    (hlt : d.height < h) : ∃ d' : WSeqDeriv L Γ₂ Δ, d'.height < h := by
  obtain ⟨d', hd'⟩ := hp_wk_of_subset hsub ⟨d, le_rfl⟩
  exact ⟨d', lt_of_le_of_lt hd' hlt⟩

private lemma wSeqProvable_toFinset_iff [DecidableEq Atm] {Γ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} :
    WSeqProvable L Γ.toFinset.val Δ ↔ WSeqProvable L Γ Δ :=
  ⟨WSeqProvable.wk_of_subset fun _ hx ↦ Multiset.mem_toFinset.mp (Finset.mem_def.mpr hx),
   WSeqProvable.wk_of_subset fun _ hx ↦ Finset.mem_def.mp (Multiset.mem_toFinset.mpr hx)⟩

private lemma mem_erase_of_cons_eq [DecidableEq Atm] {Φ : Finset (Form Atm)} {x : Form Atm}
    {Γ : Multiset (Form Atm)} (h : Φ.val = x ::ₘ Γ) {y : Form Atm} (hy : y ∈ Γ) :
    y ∈ Φ.erase x := by
  have hnd : (x ::ₘ Γ).Nodup := h ▸ Φ.nodup
  have hne : y ≠ x := fun hyeq ↦ (Multiset.nodup_cons.mp hnd).1 (hyeq ▸ hy)
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_def.mpr (h ▸ Multiset.mem_cons_of_mem hy)⟩

end HeightPreservingSubset

/-! ### Computable Loop-Checked Backward Proof Search -/

/-- Fuel-bounded, ancestor-loop-checked backward proof search for `G_{WL}` over reduced sequents
`(Φ, Δ)` inside a subformula universe `S`. -/
@[expose] def searchWSeq {Atm : Type u} [DecidableEq Atm] (L : ModalSystem)
    (S : Finset (Form Atm)) :
    ℕ → Finset (Finset (Form Atm) × Option (Form Atm)) →
      Finset (Form Atm) × Option (Form Atm) → Bool
  | 0, _, _ => false
  | fuel + 1, visited, seq@(Φ, Δ) =>
    if seq ∈ visited then false
    else
      let go := searchWSeq L S fuel (insert seq visited)
      let U := unboxSet S Φ
      ((match Δ with | some (.var p) => decide (.var p ∈ Φ) | _ => false) || decide (.bot ∈ Φ)) ||
      (match Δ with
        | some (.imp A B) => go (insert A Φ, some B)
        | some (.and A B) => go (Φ, some A) && go (Φ, some B)
        | some (.or A B) => go (Φ, some A) || go (Φ, some B)
        | _ => false) ||
      (Φ.sup fun X ↦ match X with
        | .and A B => go (insert A (insert B (Φ.erase (.and A B))), Δ)
        | .or A B =>
          go (insert A (Φ.erase (.or A B)), Δ) && go (insert B (Φ.erase (.or A B)), Δ)
        | .imp A B => go (Φ, some A) && go (insert B (Φ.erase (.imp A B)), Δ)
        | _ => false) ||
      (!L.hasC &&
        ((match Δ with
          | some (.box B) => Φ.sup fun X ↦ match X with | .box A => go ({A}, some B) | _ => false
          | some (.dia B) => Φ.sup fun X ↦ match X with | .dia A => go ({A}, some B) | _ => false
          | _ => false) ||
         (Φ.sup fun X ↦ match X with
          | .box A => Φ.sup fun Y ↦ match Y with | .dia B => go ({A, B}, none) | _ => false
          | _ => false))) ||
      (L.hasC && !L.hasN &&
        ((match Δ with
          | some (.box B) => decide U.Nonempty && go (U, some B)
          | some (.dia B) =>
            Φ.sup fun X ↦ match X with | .dia A => go (insert A U, some B) | _ => false
          | _ => false) ||
         (decide U.Nonempty &&
          Φ.sup fun Y ↦ match Y with | .dia B => go (insert B U, none) | _ => false))) ||
      (L.hasC && L.hasN &&
        ((match Δ with
          | some (.box A) => go (U, some A)
          | some (.dia B) =>
            Φ.sup fun X ↦ match X with | .dia A => go (insert A U, some B) | _ => false
          | _ => false) ||
         (Φ.sup fun X ↦ match X with | .dia A => go (insert A U, none) | _ => false))) ||
      ((!L.hasC && L.hasN &&
        ((match Δ with | some (.box A) => go (∅, some A) | _ => false) ||
         (Φ.sup fun X ↦ match X with | .dia A => go ({A}, none) | _ => false))) ||
       (L.hasRuleP &&
        ((Φ.sup fun X ↦ match X with | .box A => go ({A}, none) | _ => false) ||
         (match Δ with | some (.dia A) => go (∅, some A) | _ => false)))) ||
      ((!L.hasC && L.hasD &&
        ((match Δ with
          | some (.dia B) => Φ.sup fun X ↦ match X with | .box A => go ({A}, some B) | _ => false
          | _ => false) ||
         (Φ.sup fun X ↦ match X with
          | .box A => Φ.sup fun Y ↦ match Y with | .box B => go ({A, B}, none) | _ => false
          | _ => false))) ||
       (L.hasC && L.hasD &&
        ((match Δ with | some (.dia A) => go (U, some A) | _ => false) || go (U, none))) ||
       (L.hasT &&
        ((Φ.sup fun X ↦ match X with | .box A => go (insert A Φ, Δ) | _ => false) ||
         (match Δ with | some (.dia A) => go (Φ, some A) | _ => false))))

/-! ### Soundness of Backward Proof Search -/

section Soundness

variable {Atm : Type u} [DecidableEq Atm] {L : ModalSystem}

private lemma finset_sup_bool_iff {α : Type u} {s : Finset α} {f : α → Bool} :
    s.sup f = true ↔ ∃ x ∈ s, f x = true :=
  Finset.sup_eq_top_iff (s := s) (f := f)

private lemma mem_of_mem_boxMultiset_unboxSet {S Φ : Finset (Form Atm)} {Y : Form Atm}
    (hY : Y ∈ boxMultiset (unboxSet S Φ).val) : Y ∈ Φ.val := by
  obtain ⟨X, hX, rfl⟩ := mem_boxMultiset.mp hY
  exact Finset.mem_def.mp (mem_unboxSet.mp (Finset.mem_def.mpr hX)).2

omit [DecidableEq Atm] in
private lemma prov_of_cons_mem {Φ : Finset (Form Atm)} {Δ : Option (Form Atm)} {X : Form Atm}
    (hX : X ∈ Φ) (h : WSeqProvable L (X ::ₘ Φ.val) Δ) : WSeqProvable L Φ.val Δ :=
  WSeqProvable.wk_of_subset
    (fun Y hY ↦ by
      rcases Multiset.mem_cons.mp hY with rfl | hY'
      · exact Finset.mem_def.mp hX
      · exact hY')
    h

private lemma prov_of_insert {Φ : Finset (Form Atm)} {Δ : Option (Form Atm)} {A : Form Atm}
    (h : WSeqProvable L (insert A Φ).val Δ) : WSeqProvable L (A ::ₘ Φ.val) Δ :=
  WSeqProvable.wk_of_subset
    (fun Y hY ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_def.mpr hY) with rfl | hY'
      · exact Multiset.mem_cons_self _ Φ.val
      · exact Multiset.mem_cons_of_mem (Finset.mem_def.mp hY'))
    h

private lemma prov_of_insert_erase {Φ : Finset (Form Atm)} {Δ : Option (Form Atm)}
    {A X : Form Atm} (h : WSeqProvable L (insert A (Φ.erase X)).val Δ) :
    WSeqProvable L (A ::ₘ Φ.val) Δ :=
  WSeqProvable.wk_of_subset
    (fun Y hY ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_def.mpr hY) with rfl | hY'
      · exact Multiset.mem_cons_self _ Φ.val
      · exact Multiset.mem_cons_of_mem (Finset.mem_def.mp (Finset.mem_of_mem_erase hY')))
    h

private lemma prov_of_pair_none {A B : Form Atm}
    (h : WSeqProvable L ({A, B} : Finset (Form Atm)).val none) : WSeqProvable L {A, B} none :=
  WSeqProvable.wk_of_subset
    (fun Z hZ ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_def.mpr hZ) with rfl | hZ1
      · simp
      · rw [Finset.mem_singleton.mp hZ1]; simp)
    h

omit [DecidableEq Atm] in
private lemma prov_of_two_mem {Φ : Finset (Form Atm)} {Δ : Option (Form Atm)} {X Y : Form Atm}
    (hX : X ∈ Φ) (hY : Y ∈ Φ) (h : WSeqProvable L (X ::ₘ Y ::ₘ 0) Δ) :
    WSeqProvable L Φ.val Δ :=
  WSeqProvable.wk_of_subset
    (fun Z hZ ↦ by
      rcases Multiset.mem_cons.mp hZ with rfl | hZ1
      · exact Finset.mem_def.mp hX
      · rcases Multiset.mem_cons.mp hZ1 with rfl | hZ2
        · exact Finset.mem_def.mp hY
        · simp at hZ2)
    h

private lemma prov_of_cons_unbox {S Φ : Finset (Form Atm)} {Δ : Option (Form Atm)} {X : Form Atm}
    (hX : X ∈ Φ) (h : WSeqProvable L (X ::ₘ (boxMultiset (unboxSet S Φ).val + 0)) Δ) :
    WSeqProvable L Φ.val Δ :=
  WSeqProvable.wk_of_subset
    (fun Z hZ ↦ by
      rcases Multiset.mem_cons.mp hZ with rfl | hZ1
      · exact Finset.mem_def.mp hX
      · rw [Multiset.add_zero] at hZ1; exact mem_of_mem_boxMultiset_unboxSet hZ1)
    h

private lemma searchWSeq_sound {S : Finset (Form Atm)} :
    ∀ {fuel : ℕ} {visited : Finset (ReducedSeq Atm)} {seq : ReducedSeq Atm},
      searchWSeq L S fuel visited seq = true → WSeqProvable L seq.1.val seq.2
  | 0, _, _, h => by simp [searchWSeq] at h
  | fuel + 1, visited, (Φ, Δ), h => by
    simp only [searchWSeq] at h
    split_ifs at h with hvis
    have ih : ∀ seq' : ReducedSeq Atm,
        searchWSeq L S fuel (insert (Φ, Δ) visited) seq' = true →
          WSeqProvable L seq'.1.val seq'.2 :=
      fun _ hs ↦ searchWSeq_sound hs
    set U := unboxSet S Φ
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · rcases h1 with hinit | hbot
      · cases Δ with
        | none => simp at hinit
        | some B =>
          cases B with
          | var p =>
            simp only [decide_eq_true_eq] at hinit
            exact prov_of_cons_mem hinit ⟨.init Φ.val p⟩
          | _ => simp at hinit
      · simp only [decide_eq_true_eq] at hbot
        exact prov_of_cons_mem hbot ⟨.botL Φ.val Δ⟩
    · cases Δ with
      | none => simp at h2
      | some B =>
        cases B with
        | imp A C => obtain ⟨d⟩ := prov_of_insert (ih _ h2); exact ⟨.impR d⟩
        | and A C =>
          simp only [Bool.and_eq_true] at h2
          obtain ⟨d₁⟩ := ih _ h2.1; obtain ⟨d₂⟩ := ih _ h2.2
          exact ⟨.andR d₁ d₂⟩
        | or A C =>
          simp only [Bool.or_eq_true] at h2
          rcases h2 with hL | hR
          · obtain ⟨d⟩ := ih _ hL; exact ⟨.orR₁ d⟩
          · obtain ⟨d⟩ := ih _ hR; exact ⟨.orR₂ d⟩
        | _ => simp at h2
    · obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h3
      cases X with
      | and A B =>
        obtain ⟨d⟩ := WSeqProvable.wk_of_subset (Γ₂ := A ::ₘ B ::ₘ Φ.val)
          (fun Y hY ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_def.mpr hY) with rfl | hY1
            · exact Multiset.mem_cons_self _ _
            · rcases Finset.mem_insert.mp hY1 with rfl | hY2
              · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
              · exact Multiset.mem_cons_of_mem
                  (Multiset.mem_cons_of_mem (Finset.mem_def.mp (Finset.mem_of_mem_erase hY2))))
          (ih _ hXok)
        exact prov_of_cons_mem hX ⟨.andL d⟩
      | or A B =>
        simp only [Bool.and_eq_true] at hXok
        obtain ⟨d₁⟩ := prov_of_insert_erase (ih _ hXok.1)
        obtain ⟨d₂⟩ := prov_of_insert_erase (ih _ hXok.2)
        exact prov_of_cons_mem hX ⟨.orL d₁ d₂⟩
      | imp A B =>
        simp only [Bool.and_eq_true] at hXok
        obtain ⟨d₁⟩ := WSeqProvable.wkL (A.imp B) (ih _ hXok.1)
        obtain ⟨d₂⟩ := prov_of_insert_erase (ih _ hXok.2)
        exact prov_of_cons_mem hX ⟨.impL d₁ d₂⟩
      | _ => simp at hXok
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h4
      obtain ⟨hnc, h4' | h4'⟩ := h4
      · cases Δ with
        | none => simp at h4'
        | some D =>
          cases D with
          | box B =>
            obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h4'
            cases X with
            | box A => obtain ⟨d⟩ := ih _ hXok; exact prov_of_cons_mem hX ⟨.mBox hnc Φ.val d⟩
            | _ => simp at hXok
          | dia B =>
            obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h4'
            cases X with
            | dia A => obtain ⟨d⟩ := ih _ hXok; exact prov_of_cons_mem hX ⟨.mDia hnc Φ.val d⟩
            | _ => simp at hXok
          | _ => simp at h4'
      · obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h4'
        cases X with
        | box A =>
          obtain ⟨Y, hY, hYok⟩ := finset_sup_bool_iff.mp hXok
          cases Y with
          | dia B =>
            obtain ⟨d⟩ := prov_of_pair_none (ih _ hYok)
            exact prov_of_two_mem hX hY ⟨.dualAndM hnc 0 Δ d⟩
          | _ => simp at hYok
        | _ => simp at hXok
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at h5
      obtain ⟨⟨hc, hnn⟩, h5' | ⟨⟨A, hAU⟩, h5'⟩⟩ := h5
      · cases Δ with
        | none => simp at h5'
        | some D =>
          cases D with
          | box B =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h5'
            obtain ⟨⟨A, hAU⟩, hgo⟩ := h5'
            obtain ⟨d⟩ := WSeqProvable.wkL A (ih _ hgo)
            exact prov_of_cons_unbox (mem_unboxSet.mp hAU).2 ⟨.cBox hc hnn U.val 0 d⟩
          | dia B =>
            obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h5'
            cases X with
            | dia A =>
              obtain ⟨d⟩ := prov_of_insert (ih _ hXok)
              exact prov_of_cons_unbox hX ⟨.cDia hc hnn U.val 0 d⟩
            | _ => simp at hXok
          | _ => simp at h5'
      · obtain ⟨Y, hY, hYok⟩ := finset_sup_bool_iff.mp h5'
        cases Y with
        | dia B =>
          obtain ⟨d⟩ := WSeqProvable.wkL A (prov_of_insert (ih _ hYok))
          exact WSeqProvable.wk_of_subset
            (fun Z hZ ↦ by
              rcases Multiset.mem_cons.mp hZ with rfl | hZ1
              · exact Finset.mem_def.mp (mem_unboxSet.mp hAU).2
              · rcases Multiset.mem_cons.mp hZ1 with rfl | hZ2
                · exact Finset.mem_def.mp hY
                · rw [Multiset.add_zero] at hZ2; exact mem_of_mem_boxMultiset_unboxSet hZ2)
            ⟨.dualAndC hc hnn U.val 0 Δ d⟩
        | _ => simp at hYok
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h6
      obtain ⟨⟨hc, hn⟩, h6' | h6'⟩ := h6
      · cases Δ with
        | none => simp at h6'
        | some D =>
          cases D with
          | box A =>
            obtain ⟨d⟩ := ih _ h6'
            exact WSeqProvable.wk_of_subset
              (fun Z hZ ↦ by rw [Multiset.add_zero] at hZ; exact mem_of_mem_boxMultiset_unboxSet hZ)
              ⟨.kBox hc hn U.val 0 d⟩
          | dia B =>
            obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h6'
            cases X with
            | dia A =>
              obtain ⟨d⟩ := prov_of_insert (ih _ hXok)
              exact prov_of_cons_unbox hX ⟨.kDia hc hn U.val 0 d⟩
            | _ => simp at hXok
          | _ => simp at h6'
      · obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h6'
        cases X with
        | dia A =>
          obtain ⟨d⟩ := prov_of_insert (ih _ hXok)
          exact prov_of_cons_unbox hX ⟨.dualAndK hc hn U.val 0 Δ d⟩
        | _ => simp at hXok
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h7
      rcases h7 with ⟨⟨hnc, hn⟩, h7' | h7'⟩ | ⟨hp, h7' | h7'⟩
      · cases Δ with
        | none => simp at h7'
        | some D =>
          cases D with
          | box A => obtain ⟨d⟩ := ih _ h7'; exact ⟨.nBox hnc hn Φ.val d⟩
          | _ => simp at h7'
      · obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h7'
        cases X with
        | dia A => obtain ⟨d⟩ := ih _ hXok; exact prov_of_cons_mem hX ⟨.nDia hnc hn Φ.val Δ d⟩
        | _ => simp at hXok
      · obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h7'
        cases X with
        | box A => obtain ⟨d⟩ := ih _ hXok; exact prov_of_cons_mem hX ⟨.pBox hp Φ.val Δ d⟩
        | _ => simp at hXok
      · cases Δ with
        | none => simp at h7'
        | some D =>
          cases D with
          | dia A => obtain ⟨d⟩ := ih _ h7'; exact ⟨.pDia hp Φ.val d⟩
          | _ => simp at h7'
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h8
      rcases h8 with (⟨⟨hnc, hd⟩, h8' | h8'⟩ | ⟨⟨hc, hd⟩, h8' | h8'⟩) | ⟨ht, h8' | h8'⟩
      · cases Δ with
        | none => simp at h8'
        | some D =>
          cases D with
          | dia B =>
            obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h8'
            cases X with
            | box A => obtain ⟨d⟩ := ih _ hXok; exact prov_of_cons_mem hX ⟨.dRule hnc hd Φ.val d⟩
            | _ => simp at hXok
          | _ => simp at h8'
      · obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h8'
        cases X with
        | box A =>
          obtain ⟨Y, hY, hYok⟩ := finset_sup_bool_iff.mp hXok
          cases Y with
          | box B =>
            obtain ⟨d⟩ := prov_of_pair_none (ih _ hYok)
            exact prov_of_two_mem hX hY ⟨.dBox hnc hd 0 Δ d⟩
          | _ => simp at hYok
        | _ => simp at hXok
      · cases Δ with
        | none => simp at h8'
        | some D =>
          cases D with
          | dia A =>
            obtain ⟨d⟩ := ih _ h8'
            exact WSeqProvable.wk_of_subset
              (fun Z hZ ↦ by rw [Multiset.add_zero] at hZ; exact mem_of_mem_boxMultiset_unboxSet hZ)
              ⟨.cdRule hc hd U.val 0 d⟩
          | _ => simp at h8'
      · obtain ⟨d⟩ := ih _ h8'
        exact WSeqProvable.wk_of_subset
          (fun Z hZ ↦ by rw [Multiset.add_zero] at hZ; exact mem_of_mem_boxMultiset_unboxSet hZ)
          ⟨.cdBox hc hd U.val 0 Δ d⟩
      · obtain ⟨X, hX, hXok⟩ := finset_sup_bool_iff.mp h8'
        cases X with
        | box A =>
          obtain ⟨d⟩ := WSeqProvable.wkL (.box A) (prov_of_insert (ih _ hXok))
          exact prov_of_cons_mem hX ⟨.tBox ht Φ.val Δ d⟩
        | _ => simp at hXok
      · cases Δ with
        | none => simp at h8'
        | some D =>
          cases D with
          | dia A => obtain ⟨d⟩ := ih _ h8'; exact ⟨.tDia ht Φ.val d⟩
          | _ => simp at h8'

end Soundness

/-! ### Minimal-Height Completeness of Backward Proof Search -/

section Completeness

variable {Atm : Type u} [DecidableEq Atm] {L : ModalSystem}

private lemma mem_unboxSet_of_boxMultiset_add {S Φ : Finset (Form Atm)} (hS : IsSubformulaClosed S)
    (hΦ : Φ ⊆ S) {Γ₁ Γ' : Multiset (Form Atm)} (hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val)
    {Y : Form Atm} (hY : Y ∈ Γ₁) : Y ∈ unboxSet S Φ := by
  have hmem : Form.box Y ∈ boxMultiset Γ₁ + Γ' :=
    Multiset.mem_add.mpr (Or.inl (mem_boxMultiset.mpr ⟨Y, hY, rfl⟩))
  exact mem_unboxSet_of_closed hS hΦ (Finset.mem_def.mpr (Multiset.mem_of_le hsub hmem))

private lemma searchWSeq_complete_minHeight {S : Finset (Form Atm)} (hS : IsSubformulaClosed S) :
    ∀ (h : ℕ) {fuel : ℕ} {visited : Finset (ReducedSeq Atm)} {Φ : Finset (Form Atm)}
      {Δ : Option (Form Atm)},
      (Φ, Δ) ∈ reducedUniverse S →
      visited ⊆ reducedUniverse S →
      (reducedUniverse S).card ≤ visited.card + fuel →
      (∀ v ∈ visited, ∀ dv : WSeqDeriv L v.1.val v.2, h < dv.height) →
      (∀ d' : WSeqDeriv L Φ.val Δ, h ≤ d'.height) →
      ∀ d : WSeqDeriv L Φ.val Δ, d.height = h →
        searchWSeq L S fuel visited (Φ, Δ) = true := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro fuel visited Φ Δ hseq hvis_sub hfuel hmin_vis hmin_d d hd
    have hnotMem : (Φ, Δ) ∉ visited := fun hmem ↦ by
      have hlt := hmin_vis (Φ, Δ) hmem d; omega
    have hvis'_sub : insert (Φ, Δ) visited ⊆ reducedUniverse S :=
      Finset.insert_subset_iff.mpr ⟨hseq, hvis_sub⟩
    have hcard_le : (insert (Φ, Δ) visited).card ≤ (reducedUniverse S).card :=
      Finset.card_le_card hvis'_sub
    rw [Finset.card_insert_of_notMem hnotMem] at hcard_le
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    have hfuel' : (reducedUniverse S).card ≤ (insert (Φ, Δ) visited).card + fuel' := by
      rw [Finset.card_insert_of_notMem hnotMem]; omega
    have step : ∀ (Φ₁ : Finset (Form Atm)) (Δ₁ : Option (Form Atm)),
        (Φ₁, Δ₁) ∈ reducedUniverse S →
        (∃ d₁ : WSeqDeriv L Φ₁.val Δ₁, d₁.height < h) →
        searchWSeq L S fuel' (insert (Φ, Δ) visited) (Φ₁, Δ₁) = true := by
      intro Φ₁ Δ₁ hseq₁ ⟨d₁, hd₁⟩
      have hex : ∃ n, ∃ d' : WSeqDeriv L Φ₁.val Δ₁, d'.height = n := ⟨d₁.height, d₁, rfl⟩
      let h₁ := Nat.find hex
      obtain ⟨d₁_min, hd₁_min⟩ := Nat.find_spec hex
      have hh₁_lt : h₁ < h := lt_of_le_of_lt (Nat.find_min' hex ⟨d₁, rfl⟩) hd₁
      refine ih h₁ hh₁_lt hseq₁ hvis'_sub hfuel' ?_ (fun d' ↦ Nat.find_min' hex ⟨d', rfl⟩)
        d₁_min hd₁_min
      intro v hv dv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact lt_of_lt_of_le hh₁_lt (hmin_d dv)
      · exact lt_trans hh₁_lt (hmin_vis v hv' dv)
    have ⟨hΦ_sub, hΔ_sub⟩ := mem_reducedUniverse_iff.mp hseq
    simp only [searchWSeq, ite_eq_right_iff.mpr fun hm ↦ absurd hm hnotMem]
    revert hd
    generalize hΓ : Φ.val = Γ₀ at d
    intro hd
    cases d with
    | init Γ' p =>
      have hp : Form.var p ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      left; left; left; left; left; left; left; left; exact hp
    | botL Γ' _ =>
      have hbot : Form.bot ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      left; left; left; left; left; left; left; right; exact hbot
    | @impL Γ' _ A B d₁ d₂ =>
      have himp : A.imp B ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hAS : A ∈ S := hS _ (hΦ_sub himp) (by simp)
      have hBS : B ∈ S := hS _ (hΦ_sub himp) (by simp)
      have hgo₁ := step Φ (some A)
        (mem_reducedUniverse_iff.mpr ⟨hΦ_sub, by rintro _ ⟨⟩; exact hAS⟩)
        (exists_height_lt_of_mem_subset (fun _ hY ↦ hΓ ▸ hY) d₁ (by simp at hd; omega))
      have hgo₂ := step (insert B (Φ.erase (A.imp B))) Δ
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hBS, (Finset.erase_subset _ _).trans hΦ_sub⟩, hΔ_sub⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY'
            · exact Finset.mem_def.mp (Finset.mem_insert_self _ _)
            · exact Finset.mem_def.mp (Finset.mem_insert_of_mem (mem_erase_of_cons_eq hΓ hY')))
          d₂ (by simp at hd; omega))
      simp only [Bool.or_eq_true]
      left; left; left; left; left; right
      exact finset_sup_bool_iff.mpr ⟨A.imp B, himp, by simp [hgo₁, hgo₂]⟩
    | @impR Γ' A B d₀ =>
      have himpS : A.imp B ∈ S := hΔ_sub _ rfl
      have hgo := step (insert A Φ) (some B)
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ himpS (by simp), hΦ_sub⟩,
           by rintro _ ⟨⟩; exact hS _ himpS (by simp)⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY'
            · exact Finset.mem_def.mp (Finset.mem_insert_self _ Φ)
            · exact Finset.mem_def.mp (Finset.mem_insert_of_mem (Finset.mem_def.mpr (hΓ ▸ hY'))))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true]
      left; left; left; left; left; left; right; exact hgo
    | @andR Γ' A B d₁ d₂ =>
      have handS : A.and B ∈ S := hΔ_sub _ rfl
      have hgo₁ := step Φ (some A)
        (mem_reducedUniverse_iff.mpr ⟨hΦ_sub, by rintro _ ⟨⟩; exact hS _ handS (by simp)⟩)
        (exists_height_lt_of_mem_subset (fun _ hY ↦ hΓ ▸ hY) d₁ (by simp at hd; omega))
      have hgo₂ := step Φ (some B)
        (mem_reducedUniverse_iff.mpr ⟨hΦ_sub, by rintro _ ⟨⟩; exact hS _ handS (by simp)⟩)
        (exists_height_lt_of_mem_subset (fun _ hY ↦ hΓ ▸ hY) d₂ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      left; left; left; left; left; left; right; exact ⟨hgo₁, hgo₂⟩
    | @andL Γ' _ A B d₀ =>
      have hand : A.and B ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hgo := step (insert A (insert B (Φ.erase (A.and B)))) Δ
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hand) (by simp),
            Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hand) (by simp),
              (Finset.erase_subset _ _).trans hΦ_sub⟩⟩, hΔ_sub⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY1
            · exact Finset.mem_def.mp (Finset.mem_insert_self _ _)
            · rcases Multiset.mem_cons.mp hY1 with rfl | hY2
              · exact Finset.mem_def.mp (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact Finset.mem_def.mp (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (mem_erase_of_cons_eq hΓ hY2))))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true]
      left; left; left; left; left; right
      exact finset_sup_bool_iff.mpr ⟨A.and B, hand, hgo⟩
    | @orR₁ Γ' A B d₀ =>
      have hgo := step Φ (some A)
        (mem_reducedUniverse_iff.mpr ⟨hΦ_sub, by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset (fun _ hY ↦ hΓ ▸ hY) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true]
      left; left; left; left; left; left; right; left; exact hgo
    | @orR₂ Γ' A B d₀ =>
      have hgo := step Φ (some B)
        (mem_reducedUniverse_iff.mpr ⟨hΦ_sub, by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset (fun _ hY ↦ hΓ ▸ hY) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true]
      left; left; left; left; left; left; right; right; exact hgo
    | @orL Γ' _ A B d₁ d₂ =>
      have hor : A.or B ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hgo₁ := step (insert A (Φ.erase (A.or B))) Δ
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hor) (by simp),
            (Finset.erase_subset _ _).trans hΦ_sub⟩, hΔ_sub⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY'
            · exact Finset.mem_def.mp (Finset.mem_insert_self _ _)
            · exact Finset.mem_def.mp (Finset.mem_insert_of_mem (mem_erase_of_cons_eq hΓ hY')))
          d₁ (by simp at hd; omega))
      have hgo₂ := step (insert B (Φ.erase (A.or B))) Δ
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hor) (by simp),
            (Finset.erase_subset _ _).trans hΦ_sub⟩, hΔ_sub⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY'
            · exact Finset.mem_def.mp (Finset.mem_insert_self _ _)
            · exact Finset.mem_def.mp (Finset.mem_insert_of_mem (mem_erase_of_cons_eq hΓ hY')))
          d₂ (by simp at hd; omega))
      simp only [Bool.or_eq_true]
      left; left; left; left; left; right
      exact finset_sup_bool_iff.mpr ⟨A.or B, hor, by simp [hgo₁, hgo₂]⟩
    | @mBox hnc Γ' A B d₀ =>
      have hboxA : Form.box A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hgo := step {A} (some B)
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.singleton_subset_iff.mpr (hS _ (hΦ_sub hboxA) (by simp)),
           by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset (by simp) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      left; left; left; left; right
      exact ⟨hnc, Or.inl (finset_sup_bool_iff.mpr ⟨.box A, hboxA, hgo⟩)⟩
    | @mDia hnc Γ' A B d₀ =>
      have hdiaA : Form.dia A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hgo := step {A} (some B)
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.singleton_subset_iff.mpr (hS _ (hΦ_sub hdiaA) (by simp)),
           by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset (by simp) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      left; left; left; left; right
      exact ⟨hnc, Or.inl (finset_sup_bool_iff.mpr ⟨.dia A, hdiaA, hgo⟩)⟩
    | @dualAndM hnc Γ' _ A B d₀ =>
      have hboxA : Form.box A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hdiaB : Form.dia B ∈ Φ :=
        Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hgo := step {A, B} none
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hboxA) (by simp),
            Finset.singleton_subset_iff.mpr (hS _ (hΦ_sub hdiaB) (by simp))⟩, by simp⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hY
            rcases hY with rfl | rfl <;> simp)
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      left; left; left; left; right
      refine ⟨hnc, Or.inr (finset_sup_bool_iff.mpr ⟨.box A, hboxA, ?_⟩)⟩
      exact finset_sup_bool_iff.mpr ⟨.dia B, hdiaB, hgo⟩
    | @cBox hc hnn Γ₁ Γ' A B d₀ =>
      have hboxA : Form.box A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hAU : A ∈ unboxSet S Φ := mem_unboxSet_of_closed hS hΦ_sub hboxA
      have hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val := hΓ ▸ Multiset.le_cons_self _ _
      have hgo := step (unboxSet S Φ) (some B)
        (mem_reducedUniverse_iff.mpr
          ⟨unboxSet_subset S Φ, by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY'
            · exact Finset.mem_def.mp hAU
            · exact Finset.mem_def.mp (mem_unboxSet_of_boxMultiset_add hS hΦ_sub hsub hY'))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      left; left; left; right; exact ⟨⟨hc, hnn⟩, Or.inl ⟨⟨A, hAU⟩, hgo⟩⟩
    | @cDia hc hnn Γ₁ Γ' A B d₀ =>
      have hdiaA : Form.dia A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val := hΓ ▸ Multiset.le_cons_self _ _
      have hgo := step (insert A (unboxSet S Φ)) (some B)
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hdiaA) (by simp), unboxSet_subset S Φ⟩,
           by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY'
            · exact Finset.mem_def.mp (Finset.mem_insert_self _ _)
            · exact Finset.mem_def.mp
                (Finset.mem_insert_of_mem (mem_unboxSet_of_boxMultiset_add hS hΦ_sub hsub hY')))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      left; left; left; right
      exact ⟨⟨hc, hnn⟩, Or.inl (finset_sup_bool_iff.mpr ⟨.dia A, hdiaA, hgo⟩)⟩
    | @dualAndC hc hnn Γ₁ Γ' _ A B d₀ =>
      have hboxA : Form.box A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hdiaB : Form.dia B ∈ Φ :=
        Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hAU : A ∈ unboxSet S Φ := mem_unboxSet_of_closed hS hΦ_sub hboxA
      have hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val :=
        hΓ ▸ (Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)
      have hgo := step (insert B (unboxSet S Φ)) none
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hdiaB) (by simp), unboxSet_subset S Φ⟩,
           by simp⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY1
            · exact Finset.mem_def.mp (Finset.mem_insert_of_mem hAU)
            · rcases Multiset.mem_cons.mp hY1 with rfl | hY2
              · exact Finset.mem_def.mp (Finset.mem_insert_self _ _)
              · exact Finset.mem_def.mp
                  (Finset.mem_insert_of_mem (mem_unboxSet_of_boxMultiset_add hS hΦ_sub hsub hY2)))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      left; left; left; right
      exact ⟨⟨hc, hnn⟩, Or.inr ⟨⟨A, hAU⟩, finset_sup_bool_iff.mpr ⟨.dia B, hdiaB, hgo⟩⟩⟩
    | @kBox hc hn Γ₁ Γ' A d₀ =>
      have hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val := hΓ ▸ le_rfl
      have hgo := step (unboxSet S Φ) (some A)
        (mem_reducedUniverse_iff.mpr
          ⟨unboxSet_subset S Φ, by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ Finset.mem_def.mp (mem_unboxSet_of_boxMultiset_add hS hΦ_sub hsub hY))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      left; left; right; exact ⟨⟨hc, hn⟩, Or.inl hgo⟩
    | @kDia hc hn Γ₁ Γ' A B d₀ =>
      have hdiaA : Form.dia A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val := hΓ ▸ Multiset.le_cons_self _ _
      have hgo := step (insert A (unboxSet S Φ)) (some B)
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hdiaA) (by simp), unboxSet_subset S Φ⟩,
           by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY'
            · exact Finset.mem_def.mp (Finset.mem_insert_self _ _)
            · exact Finset.mem_def.mp
                (Finset.mem_insert_of_mem (mem_unboxSet_of_boxMultiset_add hS hΦ_sub hsub hY')))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      left; left; right
      exact ⟨⟨hc, hn⟩, Or.inl (finset_sup_bool_iff.mpr ⟨.dia A, hdiaA, hgo⟩)⟩
    | @dualAndK hc hn Γ₁ Γ' _ A d₀ =>
      have hdiaA : Form.dia A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val := hΓ ▸ Multiset.le_cons_self _ _
      have hgo := step (insert A (unboxSet S Φ)) none
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hdiaA) (by simp), unboxSet_subset S Φ⟩,
           by simp⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY'
            · exact Finset.mem_def.mp (Finset.mem_insert_self _ _)
            · exact Finset.mem_def.mp
                (Finset.mem_insert_of_mem (mem_unboxSet_of_boxMultiset_add hS hΦ_sub hsub hY')))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      left; left; right
      exact ⟨⟨hc, hn⟩, Or.inr (finset_sup_bool_iff.mpr ⟨.dia A, hdiaA, hgo⟩)⟩
    | @nBox hnc hn Γ' A d₀ =>
      have hgo := step ∅ (some A)
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.empty_subset S, by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset (by simp) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      left; right; left; exact ⟨⟨hnc, hn⟩, Or.inl hgo⟩
    | @nDia hnc hn Γ' _ A d₀ =>
      have hdiaA : Form.dia A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hgo := step {A} none
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.singleton_subset_iff.mpr (hS _ (hΦ_sub hdiaA) (by simp)), by simp⟩)
        (exists_height_lt_of_mem_subset (by simp) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      left; right; left
      exact ⟨⟨hnc, hn⟩, Or.inr (finset_sup_bool_iff.mpr ⟨.dia A, hdiaA, hgo⟩)⟩
    | @pBox hp Γ' _ A d₀ =>
      have hboxA : Form.box A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hgo := step {A} none
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.singleton_subset_iff.mpr (hS _ (hΦ_sub hboxA) (by simp)), by simp⟩)
        (exists_height_lt_of_mem_subset (by simp) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      left; right; right
      exact ⟨hp, Or.inl (finset_sup_bool_iff.mpr ⟨.box A, hboxA, hgo⟩)⟩
    | @pDia hp Γ' A d₀ =>
      have hgo := step ∅ (some A)
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.empty_subset S, by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset (by simp) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      left; right; right; exact ⟨hp, Or.inr hgo⟩
    | @dRule hnc hd_sys Γ' A B d₀ =>
      have hboxA : Form.box A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hgo := step {A} (some B)
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.singleton_subset_iff.mpr (hS _ (hΦ_sub hboxA) (by simp)),
           by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset (by simp) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      right; left; left
      exact ⟨⟨hnc, hd_sys⟩, Or.inl (finset_sup_bool_iff.mpr ⟨.box A, hboxA, hgo⟩)⟩
    | @dBox hnc hd_sys Γ' _ A B d₀ =>
      have hboxA : Form.box A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hboxB : Form.box B ∈ Φ :=
        Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hgo := step {A, B} none
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hboxA) (by simp),
            Finset.singleton_subset_iff.mpr (hS _ (hΦ_sub hboxB) (by simp))⟩, by simp⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hY
            rcases hY with rfl | rfl <;> simp)
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      right; left; left
      refine ⟨⟨hnc, hd_sys⟩, Or.inr (finset_sup_bool_iff.mpr ⟨.box A, hboxA, ?_⟩)⟩
      exact finset_sup_bool_iff.mpr ⟨.box B, hboxB, hgo⟩
    | @cdRule hc hd_sys Γ₁ Γ' A d₀ =>
      have hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val := hΓ ▸ le_rfl
      have hgo := step (unboxSet S Φ) (some A)
        (mem_reducedUniverse_iff.mpr
          ⟨unboxSet_subset S Φ, by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ Finset.mem_def.mp (mem_unboxSet_of_boxMultiset_add hS hΦ_sub hsub hY))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      right; left; right; exact ⟨⟨hc, hd_sys⟩, Or.inl hgo⟩
    | @cdBox hc hd_sys Γ₁ Γ' _ d₀ =>
      have hsub : boxMultiset Γ₁ + Γ' ≤ Φ.val := hΓ ▸ le_rfl
      have hgo := step (unboxSet S Φ) none
        (mem_reducedUniverse_iff.mpr ⟨unboxSet_subset S Φ, by simp⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ Finset.mem_def.mp (mem_unboxSet_of_boxMultiset_add hS hΦ_sub hsub hY))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      right; left; right; exact ⟨⟨hc, hd_sys⟩, Or.inr hgo⟩
    | @tBox ht Γ₁ _ A d₀ =>
      have hboxA : Form.box A ∈ Φ := Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_self _ _)
      have hgo := step (insert A Φ) Δ
        (mem_reducedUniverse_iff.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hS _ (hΦ_sub hboxA) (by simp), hΦ_sub⟩, hΔ_sub⟩)
        (exists_height_lt_of_mem_subset
          (fun Y hY ↦ by
            rcases Multiset.mem_cons.mp hY with rfl | hY1
            · exact Finset.mem_def.mp (Finset.mem_insert_of_mem hboxA)
            · rcases Multiset.mem_cons.mp hY1 with rfl | hY2
              · exact Finset.mem_def.mp (Finset.mem_insert_self _ Φ)
              · exact Finset.mem_def.mp
                  (Finset.mem_insert_of_mem
                    (Finset.mem_def.mpr (hΓ ▸ Multiset.mem_cons_of_mem hY2))))
          d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      right; right; exact ⟨ht, Or.inl (finset_sup_bool_iff.mpr ⟨.box A, hboxA, hgo⟩)⟩
    | @tDia ht Γ₁ A d₀ =>
      have hgo := step Φ (some A)
        (mem_reducedUniverse_iff.mpr ⟨hΦ_sub, by rintro _ ⟨⟩; exact hS _ (hΔ_sub _ rfl) (by simp)⟩)
        (exists_height_lt_of_mem_subset (fun _ hY ↦ hΓ ▸ hY) d₀ (by simp at hd; omega))
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      right; right; exact ⟨ht, Or.inr hgo⟩

private lemma searchWSeq_complete {S : Finset (Form Atm)} (hS : IsSubformulaClosed S)
    {Φ : Finset (Form Atm)} {Δ : Option (Form Atm)} (hseq : (Φ, Δ) ∈ reducedUniverse S)
    (hprov : WSeqProvable L Φ.val Δ) :
    searchWSeq L S (2 ^ S.card * (S.card + 1)) ∅ (Φ, Δ) = true := by
  classical
  obtain ⟨d₀⟩ := hprov
  have hex : ∃ n, ∃ d : WSeqDeriv L Φ.val Δ, d.height = n := ⟨d₀.height, d₀, rfl⟩
  let h := Nat.find hex
  obtain ⟨d_min, hd_min⟩ := Nat.find_spec hex
  refine searchWSeq_complete_minHeight hS h hseq (Finset.empty_subset _) ?_
    (by simp) (fun d' ↦ Nat.find_min' hex ⟨d', rfl⟩) d_min hd_min
  simp [card_reducedUniverse]

end Completeness

/-! ### Public Decision Procedures and `Decidable` Instances -/

/-- Computable Boolean decision procedure for single-succedent sequent derivability
`WSeqProvable L Γ Δ`. -/
@[expose] def decideWSeq {Atm : Type u} [DecidableEq Atm] (L : ModalSystem)
    (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) : Bool :=
  let S := seqSubformulas Γ Δ
  searchWSeq L S (2 ^ S.card * (S.card + 1)) ∅ (Γ.toFinset, Δ)

/-- Definitional expansion of `decideWSeq`. -/
lemma decideWSeq_def {Atm : Type u} [DecidableEq Atm] (L : ModalSystem)
    (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    decideWSeq L Γ Δ =
      searchWSeq L (seqSubformulas Γ Δ)
        (2 ^ (seqSubformulas Γ Δ).card * ((seqSubformulas Γ Δ).card + 1)) ∅
        (Γ.toFinset, Δ) :=
  rfl

/-- Soundness and completeness of `decideWSeq` with respect to `WSeqProvable`. -/
@[simp, grind =] theorem decideWSeq_eq_true_iff {Atm : Type u} [DecidableEq Atm]
    {L : ModalSystem} {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} :
    decideWSeq L Γ Δ = true ↔ WSeqProvable L Γ Δ := by
  rw [decideWSeq_def, ← wSeqProvable_toFinset_iff]
  refine ⟨searchWSeq_sound, searchWSeq_complete (isSubformulaClosed_seqSubformulas Γ Δ) ?_⟩
  exact mem_reducedUniverse_iff.mpr
    ⟨toFinset_subset_seqSubformulas Γ Δ, fun _ hΔ ↦ mem_seqSubformulas_of_some hΔ⟩

/-- Computable Boolean decision procedure for constructive Hilbert derivability
`WLProvable L A`, reducing `⊢_{WL} A` to `G_{WL} ⊢ 0 ⇒ A`. -/
@[expose] def decideWL {Atm : Type u} [DecidableEq Atm] (L : ModalSystem)
    (A : Form Atm) : Bool :=
  decideWSeq L 0 (some A)

/-- Definitional expansion of `decideWL`. -/
lemma decideWL_def {Atm : Type u} [DecidableEq Atm] (L : ModalSystem) (A : Form Atm) :
    decideWL L A = decideWSeq L 0 (some A) :=
  rfl

/-- Soundness and completeness of `decideWL` with respect to `WLProvable`. -/
@[simp, grind =] theorem decideWL_eq_true_iff {Atm : Type u} [DecidableEq Atm]
    {L : ModalSystem} {A : Form Atm} :
    decideWL L A = true ↔ WLProvable L A := by
  rw [decideWL_def, decideWSeq_eq_true_iff, wSeqProvable_nil_some_iff]

/-- Computable `Decidable` instance for constructive sequent derivability `WSeqProvable L Γ Δ`. -/
instance instDecidableWSeqProvable {Atm : Type u} [DecidableEq Atm]
    (L : ModalSystem) (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    Decidable (WSeqProvable L Γ Δ) :=
  decidable_of_iff (decideWSeq L Γ Δ = true) decideWSeq_eq_true_iff

/-- Computable `Decidable` instance for constructive Hilbert derivability `WLProvable L A`. -/
instance instDecidableWLProvable {Atm : Type u} [DecidableEq Atm]
    (L : ModalSystem) (A : Form Atm) :
    Decidable (WLProvable L A) :=
  decidable_of_iff (decideWL L A = true) decideWL_eq_true_iff

/-- Explicit computable decision procedure for single-succedent sequent derivability
`WSeqProvable L Γ Δ`. -/
@[expose] def wSeqProvable_decidable {Atm : Type u} [DecidableEq Atm]
    (L : ModalSystem) (Γ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    Decidable (WSeqProvable L Γ Δ) :=
  instDecidableWSeqProvable L Γ Δ

/-- Explicit computable decision procedure for derivability in all fourteen constructive
Wijesekera-style modal logics `WLProvable L A`. -/
@[expose] def wlProvable_decidable {Atm : Type u} [DecidableEq Atm]
    (L : ModalSystem) (A : Form Atm) :
    Decidable (WLProvable L A) :=
  instDecidableWLProvable L A

/-! ### Kernel-Evaluated Benchmark Examples on `Form (Fin 2)` -/

/-- Kernel `decide` verification that `(□p ∧ □q) → □(p ∧ q)` is derivable in `WMC`. -/
theorem decide_wlProvable_emc_cBox :
    WLProvable .EMC
      (((Form.box (Form.var (0 : Fin 2))).and (Form.box (Form.var 1))).imp
        (Form.box ((Form.var 0).and (Form.var 1)))) := by
  decide

/-- Kernel `decide` verification that `(□p ∧ □q) → □(p ∧ q)` is not derivable in `WM`. -/
theorem decide_not_wlProvable_em_cBox :
    ¬ WLProvable .EM
      (((Form.box (Form.var (0 : Fin 2))).and (Form.box (Form.var 1))).imp
        (Form.box ((Form.var 0).and (Form.var 1)))) := by
  decide

/-- Kernel `decide` verification that `□p → ◇p` is derivable in `WMD`. -/
theorem decide_wlProvable_emd_axD :
    WLProvable .EMD ((Form.box (Form.var (0 : Fin 2))).imp (Form.dia (Form.var 0))) := by
  decide

/-- Kernel `decide` verification that `□p → p` is derivable in `WKT`. -/
theorem decide_wlProvable_kt_tBox :
    WLProvable .KT ((Form.box (Form.var (0 : Fin 2))).imp (Form.var 0)) := by
  decide

/-- Kernel `decide` verification that excluded middle `p ∨ ¬p` is not derivable even in `WKT`. -/
theorem decide_not_wlProvable_kt_em :
    ¬ WLProvable .KT ((Form.var (0 : Fin 2)).or (Form.var 0).neg) := by
  decide

/-- Kernel `decide` verification that `□p ∨ ◇¬p` is not derivable even in `WKT`. -/
theorem decide_not_wlProvable_kt_dualOr :
    ¬ WLProvable .KT ((Form.box (Form.var (0 : Fin 2))).or (Form.dia (Form.var 0).neg)) := by
  decide

end Papers.arxiv_2210_09937
