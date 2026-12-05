module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C Paulson, "Wetzel: Formalisation
   of an Undecidable Problem Linked to the Continuum Hypothesis", arXiv:2205.03159,
   https://arxiv.org/abs/2205.03159, DOI: https://doi.org/10.1007/978-3-031-16681-5_6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Logic.Small.Basic
public import Mathlib.SetTheory.ZFC.Basic

import Mathlib.Data.Rat.Denumerable
import Mathlib.Logic.Small.Defs
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Integrating ZFC Sets with Higher-Order Types

This module formalizes Section 2 (§2.4–§2.5) of Lawrence C. Paulson, *"Wetzel: Formalisation of
an Undecidable Problem Linked to the Continuum Hypothesis"* (`arXiv:2205.03159`,
`main.tex`), modeling the integration of Zermelo–Fraenkel sets
(`ZFSet`) with general types:

* **Transfinite `∈`-recursion** (`eqn:transrec`, `main.tex:160-173`): polymorphic well-founded
  recursion `transrec` on `ZFSet` returning values in an arbitrary nonempty type `α`, together
  with its characteristic recursion equation `transrec_eq` and uniqueness `transrec_unique`.
* **ZFC embeddability and smallness** (`main.tex:176-221`): predicates `IsZFEmbeddable`
  (injective embedding into `ZFSet`), `IsZFSmallSet` (bijection with the elements of some
  `ZFSet`), and `IsZFSmall`, along with their equivalence with `Small`, closure under `×`, `⊕`,
  `List`, and function types `→`, non-smallness of `ZFSet` (Russell's paradox), non-embeddability
  of `ZFSet → ZFSet` (Cantor diagonalization), and smallness of `ℕ`, `ℤ`, `ℚ`, `Bool`, `ℝ`, and
  `ℂ`.
-/

public section

namespace Papers.arxiv_2205_03159

universe u v w

/-! ### Transfinite `∈`-recursion on `ZFSet` (§2.4, `eqn:transrec`) -/

/-- Restricts a function `f : ZFSet.{u} → α` to the elements of `a : ZFSet.{u}`, sending elements
outside `a` to `Classical.arbitrary α` (modeling Isabelle/HOL's `restrict f (elts a)`). -/
noncomputable def restrictZF {α : Type v} [Nonempty α]
    (f : ZFSet.{u} → α) (a : ZFSet.{u}) : ZFSet.{u} → α := by
  classical
  exact fun x ↦ if x ∈ a then f x else Classical.arbitrary α

/-- On elements `x ∈ a`, `restrictZF f a x` agrees with `f x`. -/
@[simp]
theorem restrictZF_of_mem {α : Type v} [Nonempty α]
    {f : ZFSet.{u} → α} {a x : ZFSet.{u}} (hx : x ∈ a) :
    restrictZF f a x = f x := by
  classical
  change (if x ∈ a then f x else Classical.arbitrary α) = f x
  simp only [hx, ↓reduceIte]

/-- Outside `a`, `restrictZF f a x` takes the default value `Classical.arbitrary α`. -/
@[simp]
theorem restrictZF_of_notMem {α : Type v} [Nonempty α]
    {f : ZFSet.{u} → α} {a x : ZFSet.{u}} (hx : x ∉ a) :
    restrictZF f a x = Classical.arbitrary α := by
  classical
  change (if x ∈ a then f x else Classical.arbitrary α) = Classical.arbitrary α
  simp only [hx, ↓reduceIte]

/-- Polymorphic transfinite `∈`-recursion on `ZFSet.{u}` returning values in any nonempty type `α`
(`main.tex:165-166`). At each set `a`, the step functional `H` receives the recursive function
restricted to elements of `a`. -/
noncomputable def transrec {α : Type v} [Nonempty α]
    (H : (ZFSet.{u} → α) → ZFSet.{u} → α) (a : ZFSet.{u}) : α := by
  classical
  exact ZFSet.mem_wf.fix
    (fun y ih ↦ H (fun x ↦ if hx : x ∈ y then ih x hx else Classical.arbitrary α) y) a

/-- Characteristic recursion equation for `transrec` (`main.tex:161, 172`, `eqn:transrec`):
`transrec H a = H (restrictZF (transrec H) a) a`. -/
theorem transrec_eq {α : Type v} [Nonempty α]
    (H : (ZFSet.{u} → α) → ZFSet.{u} → α) (a : ZFSet.{u}) :
    transrec H a = H (restrictZF (transrec H) a) a := by
  classical
  conv_lhs => rw [transrec, WellFounded.fix_eq]
  congr 1

/-- Uniqueness of solutions to the `∈`-recursion equation `eqn:transrec`. -/
theorem transrec_unique {α : Type v} [Nonempty α]
    (H : (ZFSet.{u} → α) → ZFSet.{u} → α) {f : ZFSet.{u} → α}
    (hf : ∀ a, f a = H (restrictZF f a) a) :
    f = transrec H := by
  funext a
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    rw [hf a, transrec_eq]
    congr 1
    funext x
    by_cases hx : x ∈ a
    · rw [restrictZF_of_mem hx, restrictZF_of_mem hx, ih x hx]
    · rw [restrictZF_of_notMem hx, restrictZF_of_notMem hx]

/-! ### Embeddable and small types (§2.5) -/

/-- A type `α` is ZFC-embeddable at universe `u` if there exists an injection `α → ZFSet.{u}`
(`main.tex:180-181`). -/
@[expose] def IsZFEmbeddable (α : Type v) : Prop :=
  ∃ f : α → ZFSet.{u}, Function.Injective f

/-- A set `s : Set α` is ZFC-small at universe `u` if its elements are in bijection with the
elements of some ZFC set `x : ZFSet.{u}` (`main.tex:141`). -/
@[expose] def IsZFSmallSet {α : Type v} (s : Set α) : Prop :=
  ∃ x : ZFSet.{u}, Nonempty (s ≃ {y : ZFSet.{u} // y ∈ x})

/-- A type `α` is ZFC-small at universe `u` if `Set.univ : Set α` is ZFC-small
(`main.tex:191-192`). -/
@[expose] def IsZFSmall (α : Type v) : Prop :=
  IsZFSmallSet.{u} (Set.univ : Set α)

/-- Characterization of `IsZFSmallSet` via `Mathlib`'s `Small` predicate. -/
theorem isZFSmallSet_iff_small {α : Type v} (s : Set α) :
    IsZFSmallSet.{u} s ↔ Small.{u} s := by
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    exact small_of_injective (α := s) (β := {y : ZFSet.{u} // y ∈ x}) e.injective
  · intro hSmall
    let β : Type u := Shrink.{u} s
    let e₁ : s ≃ β := equivShrink s
    let o : Ordinal.{u} := (Cardinal.mk β).ord
    have hcard : Cardinal.mk (ULift.{u + 1} β) = Cardinal.mk {y : ZFSet.{u} // y ∈ o.toZFSet} := by
      rw [Cardinal.mk_uLift, ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet,
        Cardinal.card_ord]
    obtain ⟨e₂⟩ := Cardinal.eq.mp hcard
    exact ⟨o.toZFSet, ⟨(e₁.trans Equiv.ulift.symm).trans e₂⟩⟩

/-- Characterization of `IsZFSmall` via `Mathlib`'s `Small` predicate. -/
theorem isZFSmall_iff_small (α : Type v) :
    IsZFSmall.{u} α ↔ Small.{u} α := by
  rw [IsZFSmall, isZFSmallSet_iff_small]
  exact small_congr (Equiv.Set.univ α)

/-- Every ZFC-small type is ZFC-embeddable (`main.tex:195`). -/
theorem isZFEmbeddable_of_isZFSmall {α : Type v} (h : IsZFSmall.{u} α) :
    IsZFEmbeddable.{u} α := by
  obtain ⟨x, ⟨e⟩⟩ := h
  refine ⟨fun a ↦ (e ⟨a, Set.mem_univ a⟩).1, fun a₁ a₂ hEq ↦ ?_⟩
  have hSub : e ⟨a₁, Set.mem_univ a₁⟩ = e ⟨a₂, Set.mem_univ a₂⟩ := Subtype.ext hEq
  exact congrArg Subtype.val (e.injective hSub)

/-- Every countable type is ZFC-small (`main.tex:195`). -/
theorem isZFSmall_of_countable (α : Type v) [Countable α] :
    IsZFSmall.{u} α := by
  rw [isZFSmall_iff_small]
  obtain ⟨f, hf⟩ := exists_injective_nat α
  exact small_of_injective (β := ULift.{u} ℕ) (ULift.up_injective.comp hf)

/-- Every countable type is ZFC-embeddable (`main.tex:185`). -/
theorem isZFEmbeddable_of_countable (α : Type v) [Countable α] :
    IsZFEmbeddable.{u} α :=
  isZFEmbeddable_of_isZFSmall (isZFSmall_of_countable α)

/-- `ℕ` is ZFC-small (`main.tex:186, 195`). -/
theorem isZFSmall_nat : IsZFSmall.{u} ℕ := isZFSmall_of_countable ℕ

/-- `ℤ` is ZFC-small (`main.tex:186, 195`). -/
theorem isZFSmall_int : IsZFSmall.{u} ℤ := isZFSmall_of_countable ℤ

/-- `ℚ` is ZFC-small (`main.tex:186, 195`). -/
theorem isZFSmall_rat : IsZFSmall.{u} ℚ := isZFSmall_of_countable ℚ

/-- `Bool` is ZFC-small (`main.tex:186, 195`). -/
theorem isZFSmall_bool : IsZFSmall.{u} Bool := isZFSmall_of_countable Bool

/-- `ZFSet.{u}` embeds into itself via the identity (`main.tex:187`). -/
theorem isZFEmbeddable_zfSet : IsZFEmbeddable.{u} ZFSet.{u} :=
  ⟨id, Function.injective_id⟩

/-- `ZFSet.{u}` is not ZFC-small (Russell's paradox: the universe of ZFC sets is a proper class,
showing that `IsZFSmall` is strictly stronger than `IsZFEmbeddable`). -/
theorem not_isZFSmall_zfSet : ¬ IsZFSmall.{u} ZFSet.{u} := by
  classical
  rintro ⟨x, ⟨e⟩⟩
  let e' : ZFSet.{u} ≃ {y : ZFSet.{u} // y ∈ x} := (Equiv.Set.univ ZFSet.{u}).symm.trans e
  let r : ZFSet.{u} := x.sep fun y ↦ ∃ hy : y ∈ x, y ∉ e'.symm ⟨y, hy⟩
  let y : ZFSet.{u} := (e' r).1
  have hy : y ∈ x := (e' r).2
  have hinv : e'.symm ⟨y, hy⟩ = r := e'.symm_apply_apply r
  have hmem : y ∈ r ↔ y ∉ r := by
    conv_lhs =>
      change y ∈ x.sep (fun z ↦ ∃ hz : z ∈ x, z ∉ e'.symm ⟨z, hz⟩)
      rw [ZFSet.mem_sep]
    exact ⟨fun ⟨_, _, hnot⟩ ↦ hinv ▸ hnot, fun hnot ↦ ⟨hy, hy, hinv.symm ▸ hnot⟩⟩
  exact iff_not_self hmem

/-- Products preserve ZFC-embeddability (`main.tex:187`). -/
theorem isZFEmbeddable_prod {α : Type v} {β : Type w}
    (hα : IsZFEmbeddable.{u} α) (hβ : IsZFEmbeddable.{u} β) :
    IsZFEmbeddable.{u} (α × β) := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨g, hg⟩ := hβ
  refine ⟨fun p ↦ ZFSet.pair (f p.1) (g p.2), fun p₁ p₂ hEq ↦ ?_⟩
  obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
  exact Prod.ext (hf h1) (hg h2)

/-- Disjoint sums preserve ZFC-embeddability (`main.tex:187`). -/
theorem isZFEmbeddable_sum {α : Type v} {β : Type w}
    (hα : IsZFEmbeddable.{u} α) (hβ : IsZFEmbeddable.{u} β) :
    IsZFEmbeddable.{u} (α ⊕ β) := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨g, hg⟩ := hβ
  let enc : α ⊕ β → ZFSet.{u}
    | Sum.inl a => ZFSet.pair ∅ (f a)
    | Sum.inr b => ZFSet.pair {∅} (g b)
  refine ⟨enc, fun x y hEq ↦ ?_⟩
  have hne : (∅ : ZFSet.{u}) ≠ {∅} := by
    intro h
    have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty ∅ hmem
  cases x with
  | inl a₁ =>
    cases y with
    | inl a₂ => exact congrArg Sum.inl (hf (ZFSet.pair_injective hEq).2)
    | inr b₂ => exact (hne (ZFSet.pair_injective hEq).1).elim
  | inr b₁ =>
    cases y with
    | inl a₂ => exact (hne (ZFSet.pair_injective hEq).1.symm).elim
    | inr b₂ => exact congrArg Sum.inr (hg (ZFSet.pair_injective hEq).2)

private def encodeListZF {α : Type v} (f : α → ZFSet.{u}) : List α → ZFSet.{u}
  | [] => ∅
  | a :: l => ZFSet.pair (f a) (encodeListZF f l)

private lemma pair_ne_empty (x y : ZFSet.{u}) : ZFSet.pair x y ≠ ∅ := by
  intro h
  have hmem : ({x} : ZFSet.{u}) ∈ ZFSet.pair x y := by
    simp [ZFSet.pair]
  rw [h] at hmem
  exact ZFSet.notMem_empty _ hmem

/-- Lists preserve ZFC-embeddability (`main.tex:187`). -/
theorem isZFEmbeddable_list {α : Type v} (hα : IsZFEmbeddable.{u} α) :
    IsZFEmbeddable.{u} (List α) := by
  obtain ⟨f, hf⟩ := hα
  refine ⟨encodeListZF f, ?_⟩
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hEq
    cases l₂ with
    | nil => rfl
    | cons a l => exact (pair_ne_empty (f a) (encodeListZF f l) hEq.symm).elim
  | cons a₁ l₁ ih =>
    intro l₂ hEq
    cases l₂ with
    | nil => exact (pair_ne_empty (f a₁) (encodeListZF f l₁) hEq).elim
    | cons a₂ l₂ =>
      obtain ⟨ha, hl⟩ := ZFSet.pair_injective hEq
      rw [hf ha, ih hl]

/-- Products preserve ZFC-smallness (`main.tex:196`). -/
theorem isZFSmall_prod {α : Type v} {β : Type w}
    (hα : IsZFSmall.{u} α) (hβ : IsZFSmall.{u} β) :
    IsZFSmall.{u} (α × β) := by
  rw [isZFSmall_iff_small] at hα hβ ⊢
  infer_instance

/-- Disjoint sums preserve ZFC-smallness (`main.tex:196`). -/
theorem isZFSmall_sum {α : Type v} {β : Type w}
    (hα : IsZFSmall.{u} α) (hβ : IsZFSmall.{u} β) :
    IsZFSmall.{u} (α ⊕ β) := by
  rw [isZFSmall_iff_small] at hα hβ ⊢
  infer_instance

/-- Lists preserve ZFC-smallness (`main.tex:196`). -/
theorem isZFSmall_list {α : Type v} (hα : IsZFSmall.{u} α) :
    IsZFSmall.{u} (List α) := by
  rw [isZFSmall_iff_small] at hα ⊢
  infer_instance

/-- Function types from a ZFC-small domain to a ZFC-embeddable codomain are ZFC-embeddable
(`main.tex:199`). -/
theorem isZFEmbeddable_fun {α : Type v} {β : Type w}
    (hα : IsZFSmall.{u} α) (hβ : IsZFEmbeddable.{u} β) :
    IsZFEmbeddable.{u} (α → β) := by
  have hSmall : Small.{u} α := (isZFSmall_iff_small α).mp hα
  obtain ⟨e, he⟩ := isZFEmbeddable_of_isZFSmall hα
  obtain ⟨g, hg⟩ := hβ
  refine ⟨fun fn ↦ ZFSet.range (fun a : α ↦ ZFSet.pair (e a) (g (fn a))), fun fn₁ fn₂ hEq ↦ ?_⟩
  dsimp only at hEq
  funext a
  have hmem : ZFSet.pair (e a) (g (fn₁ a)) ∈
      ZFSet.range (fun a' : α ↦ ZFSet.pair (e a') (g (fn₂ a'))) := by
    rw [← hEq]
    exact ZFSet.mem_range_self a
  obtain ⟨a', ha'⟩ := ZFSet.mem_range.mp hmem
  obtain ⟨h1, h2⟩ := ZFSet.pair_injective ha'
  rw [he h1] at h2
  exact (hg h2).symm

/-- Function types between ZFC-small types are ZFC-small (`main.tex:200`). -/
theorem isZFSmall_fun {α : Type v} {β : Type w}
    (hα : IsZFSmall.{u} α) (hβ : IsZFSmall.{u} β) :
    IsZFSmall.{u} (α → β) := by
  rw [isZFSmall_iff_small] at hα hβ ⊢
  infer_instance

/-- The function space `ZFSet.{u} → ZFSet.{u}` cannot be embedded into `ZFSet.{u}`
(`main.tex:202`, by Cantor diagonalization). -/
theorem not_isZFEmbeddable_zfSet_fun :
    ¬ IsZFEmbeddable.{u} (ZFSet.{u} → ZFSet.{u}) := by
  classical
  rintro ⟨Φ, hΦ⟩
  have hne : (∅ : ZFSet.{u}) ≠ {∅} := by
    intro h
    have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty ∅ hmem
  let diag : ZFSet.{u} → ZFSet.{u} := fun x ↦
    if h : ∃ g : ZFSet.{u} → ZFSet.{u}, Φ g = x then
      if h.choose x = ∅ then {∅} else ∅
    else ∅
  let x₀ : ZFSet.{u} := Φ diag
  have hex : ∃ g : ZFSet.{u} → ZFSet.{u}, Φ g = x₀ := ⟨diag, rfl⟩
  have hch : hex.choose = diag := hΦ hex.choose_spec
  have hval : diag x₀ = if diag x₀ = ∅ then {∅} else ∅ := by
    change (if h : ∃ g : ZFSet.{u} → ZFSet.{u}, Φ g = x₀ then
      if h.choose x₀ = ∅ then {∅} else ∅ else ∅) = _
    simp only [hex, ↓reduceDIte, hch]
  by_cases h0 : diag x₀ = ∅
  · rw [h0] at hval
    simp only [↓reduceIte] at hval
    exact hne hval
  · simp only [h0, ↓reduceIte] at hval

/-- The real numbers `ℝ` are ZFC-small at universe `0` (`main.tex:204-215`). -/
theorem isZFSmall_real : IsZFSmall.{0} ℝ :=
  (isZFSmall_iff_small.{0} ℝ).mpr inferInstance

/-- The complex numbers `ℂ` are ZFC-small at universe `0` (`main.tex:204, 216`). -/
theorem isZFSmall_complex : IsZFSmall.{0} ℂ :=
  (isZFSmall_iff_small.{0} ℂ).mpr inferInstance

/-- The real numbers `ℝ` are ZFC-embeddable at universe `0` (`main.tex:204-215`). -/
theorem isZFEmbeddable_real : IsZFEmbeddable.{0} ℝ :=
  isZFEmbeddable_of_isZFSmall isZFSmall_real

/-- The complex numbers `ℂ` are ZFC-embeddable at universe `0` (`main.tex:204, 216`). -/
theorem isZFEmbeddable_complex : IsZFEmbeddable.{0} ℂ :=
  isZFEmbeddable_of_isZFSmall isZFSmall_complex

end Papers.arxiv_2205_03159

end
