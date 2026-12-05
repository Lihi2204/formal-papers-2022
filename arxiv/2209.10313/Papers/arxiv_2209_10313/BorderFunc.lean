module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans de Nivelle, Dina Muktubayeva,
   "Generating Tokenizers with Flat Automata", arXiv:2209.10313,
   https://arxiv.org/abs/2209.10313, DOI: https://doi.org/10.4204/EPTCS.370.5. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.WellFounded

/-!
# Alphabets and Border Functions

This module formalizes Section 2 (`Preliminaries`, Definitions `Def_alphabet`, `Def_borderfunc`,
`Def_bord_minimal`, `Def_border_product`, `Def_border_appl`) and the Boolean border-function
constructors of Section 4 (`Def_acc_simple`) from Hans de Nivelle and Dina Muktubayeva,
*Generating Tokenizers with Flat Automata* (`arXiv:2209.10313`, GandALF 2022).

## Main definitions

* `botChar`: the least element `c_⊥` of a non-empty well-ordered alphabet `(α, <)`.
* `nextChar`: the immediate successor `c^{+1}` of a non-maximal alphabet symbol `c`.
* `BorderFunc`: a border function on `(α, <)` with range `D` (`Def_borderfunc`).
* `BorderFunc.botBorder`, `BorderFunc.eval`: greatest border `σ^≤` and induced total evaluation
  `φ^≤(σ)`.
* `BorderFunc.Equiv`, `BorderFunc.IsMinimal`, `BorderFunc.minimize`: equivalence, minimality, and
  canonical minimization of border functions (`Def_bord_minimal`).
* `BorderFunc.prod`, `BorderFunc.map`: product `φ₁ × φ₂` (`Def_border_product`) and minimized
  application `f(φ)` (`Def_border_appl`).
* `BorderFunc.emptyBool`, `BorderFunc.univBool`, `BorderFunc.geBool`, `BorderFunc.leBool`,
  `BorderFunc.interBool`, `BorderFunc.complBool`, `BorderFunc.unionBool`, `BorderFunc.sdiffBool`:
  Boolean border-function constructors (`Def_acc_simple`).

## Main results

* `BorderFunc.minimize_equiv`, `BorderFunc.isMinimal_minimize`, `BorderFunc.minimize_le_of_equiv`:
  existence, global `⊆`-minimality, and uniqueness of the minimized border function.
* `BorderFunc.eval_prod`, `BorderFunc.eval_map`, `BorderFunc.isMinimal_map`: semantics of product
  and application.
* `BorderFunc.eval_geBool`, `BorderFunc.eval_leBool`, `BorderFunc.eval_interBool`,
  `BorderFunc.eval_complBool`, `BorderFunc.eval_unionBool`, `BorderFunc.eval_sdiffBool`: exact
  semantics of the Boolean border-function constructors.
-/

public section

namespace Papers.arxiv_2209_10313

universe u v w

section Alphabet

/-- The least symbol `c_⊥ = min(α)` of a non-empty well-ordered alphabet (`Def_alphabet`). -/
noncomputable def botChar (α : Type u) [LinearOrder α] [WellFoundedLT α] [Nonempty α] : α :=
  WellFounded.min wellFounded_lt Set.univ Set.univ_nonempty

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- `botChar α` is less than or equal to every symbol `σ : α`. -/
theorem botChar_le [Nonempty α] (σ : α) : botChar α ≤ σ :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt Set.univ (Set.mem_univ σ))

/-- Any element bounded below every element of `α` equals `botChar α`. -/
theorem botChar_eq_of_le [Nonempty α] {c : α} (hc : ∀ x : α, c ≤ x) : botChar α = c :=
  le_antisymm (botChar_le c) (hc (botChar α))

/-- When `α` carries an `OrderBot` instance, `botChar α` coincides with `⊥`. -/
@[simp]
theorem botChar_eq_bot [Nonempty α] [OrderBot α] : botChar α = ⊥ :=
  botChar_eq_of_le (fun _ ↦ bot_le)

/-- The immediate successor `c^{+1} = min { c' ∈ α | c < c' }` when `{ c' | c < c' }` is
non-empty (`Def_alphabet`). -/
noncomputable def nextChar (c : α) (h : {c' : α | c < c'}.Nonempty) : α :=
  WellFounded.min wellFounded_lt {c' : α | c < c'} h

/-- `c` is strictly less than its immediate successor `nextChar c h`. -/
theorem lt_nextChar (c : α) (h : {c' : α | c < c'}.Nonempty) : c < nextChar c h :=
  WellFounded.min_mem wellFounded_lt {c' : α | c < c'} h

/-- `nextChar c h` is less than or equal to every symbol strictly greater than `c`. -/
theorem nextChar_le {c x : α} (h : {c' : α | c < c'}.Nonempty) (hcx : c < x) :
    nextChar c h ≤ x :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt {c' : α | c < c'} hcx)

/-- Characterization of `nextChar c` as the unique least symbol strictly greater than `c`. -/
theorem nextChar_eq_of_lt_of_forall {c d : α} (hcd : c < d) (hmin : ∀ x : α, c < x → d ≤ x) :
    nextChar c ⟨d, hcd⟩ = d :=
  le_antisymm (nextChar_le ⟨d, hcd⟩ hcd) (hmin _ (lt_nextChar c ⟨d, hcd⟩))

end Alphabet

section BorderFuncCore

/-- A border function `φ` on an alphabet `(α, <)` with range `D` is a partial function from `α` to
`D` defined on a finite subset `dom` containing `botChar α` (`Def_borderfunc`). -/
structure BorderFunc (α : Type u) (D : Type v)
    [LinearOrder α] [WellFoundedLT α] [Nonempty α] where
  /-- The finite domain `dom(φ)` of explicitly stored border points. -/
  dom : Finset α
  /-- The least symbol `c_⊥` belongs to `dom(φ)`. -/
  bot_mem : botChar α ∈ dom
  /-- The underlying partial function from `α` to `D`. -/
  toFun : α → Option D
  /-- `toFun` is defined at `σ` if and only if `σ ∈ dom`. -/
  isSome_iff : ∀ σ, (toFun σ).isSome ↔ σ ∈ dom

namespace BorderFunc

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α]
variable {D : Type v} {D₁ : Type v} {D₂ : Type w} {D' : Type w}

/-- Two border functions are equal if and only if their underlying partial functions agree
everywhere. -/
@[ext]
theorem ext {φ₁ φ₂ : BorderFunc α D} (h : ∀ σ, φ₁.toFun σ = φ₂.toFun σ) : φ₁ = φ₂ := by
  cases φ₁ with
  | mk dom₁ bot₁ f₁ h₁ =>
    cases φ₂ with
    | mk dom₂ bot₂ f₂ h₂ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      have hd : dom₁ = dom₂ := by
        ext σ
        rw [← h₁, ← h₂]
      subst hd
      rfl

/-- Construct a border function from a finite domain `dom` containing `botChar α` and a total
function providing values on `dom`. -/
noncomputable def ofFinset (dom : Finset α) (hbot : botChar α ∈ dom) (f : α → D) :
    BorderFunc α D where
  dom := dom
  bot_mem := hbot
  toFun σ := if σ ∈ dom then some (f σ) else none
  isSome_iff σ := by
    by_cases hσ : σ ∈ dom <;> simp [hσ]

@[simp]
theorem dom_ofFinset (dom : Finset α) (hbot : botChar α ∈ dom) (f : α → D) :
    (ofFinset dom hbot f).dom = dom := by
  rfl

@[simp]
theorem toFun_ofFinset (dom : Finset α) (hbot : botChar α ∈ dom) (f : α → D) (σ : α) :
    (ofFinset dom hbot f).toFun σ = if σ ∈ dom then some (f σ) else none := by
  rfl

/-- The constant border function `{ (c_⊥, d) }`. -/
noncomputable def const (d : D) : BorderFunc α D :=
  ofFinset {botChar α} (Finset.mem_singleton_self _) (fun _ ↦ d)

@[simp]
theorem dom_const (d : D) : (const d : BorderFunc α D).dom = {botChar α} := by
  rfl

/-- The range `D` of any border function is non-empty (witnessed at `botChar α`). -/
theorem nonempty_range (φ : BorderFunc α D) : Nonempty D :=
  ⟨(φ.toFun (botChar α)).get ((φ.isSome_iff _).2 φ.bot_mem)⟩

/-- Value of a border function `φ` at an element `σ ∈ φ.dom`. -/
def val (φ : BorderFunc α D) (σ : α) (h : σ ∈ φ.dom) : D :=
  (φ.toFun σ).get ((φ.isSome_iff σ).2 h)

/-- For `σ ∈ φ.dom`, `φ.toFun σ = some (φ.val σ h)`. -/
theorem toFun_eq_some_val (φ : BorderFunc α D) {σ : α} (h : σ ∈ φ.dom) :
    φ.toFun σ = some (φ.val σ h) := by
  simp [val]

/-- For `σ ∉ φ.dom`, `φ.toFun σ = none`. -/
theorem toFun_eq_none_of_notMem (φ : BorderFunc α D) {σ : α} (h : σ ∉ φ.dom) :
    φ.toFun σ = none := by
  rw [← Option.not_isSome_iff_eq_none, φ.isSome_iff]
  exact h

/-- For `σ ∈ (ofFinset dom hbot f).dom`, `(ofFinset dom hbot f).val σ h = f σ`. -/
@[simp]
theorem val_ofFinset (dom : Finset α) (hbot : botChar α ∈ dom) (f : α → D)
    {σ : α} (h : σ ∈ (ofFinset dom hbot f).dom) :
    (ofFinset dom hbot f).val σ h = f σ := by
  have hσ : σ ∈ dom := dom_ofFinset dom hbot f ▸ h
  simp [val, ofFinset, hσ]

/-- The greatest border `σ^≤ = max { σ' ∈ dom(φ) | σ' ≤ σ }` (Section 2, Definition 2.3). -/
noncomputable def botBorder (φ : BorderFunc α D) (σ : α) : α :=
  (φ.dom.filter (· ≤ σ)).max'
    ⟨botChar α, Finset.mem_filter.2 ⟨φ.bot_mem, botChar_le σ⟩⟩

/-- `φ.botBorder σ` belongs to `φ.dom`. -/
theorem botBorder_mem_dom (φ : BorderFunc α D) (σ : α) : φ.botBorder σ ∈ φ.dom := by
  have h := Finset.max'_mem (φ.dom.filter (· ≤ σ))
    ⟨botChar α, Finset.mem_filter.2 ⟨φ.bot_mem, botChar_le σ⟩⟩
  exact (Finset.mem_filter.1 h).1

/-- `φ.botBorder σ ≤ σ`. -/
theorem botBorder_le (φ : BorderFunc α D) (σ : α) : φ.botBorder σ ≤ σ := by
  have h := Finset.max'_mem (φ.dom.filter (· ≤ σ))
    ⟨botChar α, Finset.mem_filter.2 ⟨φ.bot_mem, botChar_le σ⟩⟩
  exact (Finset.mem_filter.1 h).2

/-- Every border point `τ ∈ φ.dom` with `τ ≤ σ` satisfies `τ ≤ φ.botBorder σ`. -/
theorem le_botBorder {φ : BorderFunc α D} {σ τ : α} (hτ : τ ∈ φ.dom) (hτσ : τ ≤ σ) :
    τ ≤ φ.botBorder σ :=
  Finset.le_max' (φ.dom.filter (· ≤ σ)) τ (Finset.mem_filter.2 ⟨hτ, hτσ⟩)

/-- Characterization of `φ.botBorder σ`. -/
theorem botBorder_eq_iff {φ : BorderFunc α D} {σ τ : α} :
    φ.botBorder σ = τ ↔ τ ∈ φ.dom ∧ τ ≤ σ ∧ ∀ x ∈ φ.dom, x ≤ σ → x ≤ τ := by
  constructor
  · rintro rfl
    exact ⟨φ.botBorder_mem_dom σ, φ.botBorder_le σ, fun _ hx hxs ↦ φ.le_botBorder hx hxs⟩
  · rintro ⟨hτ, hτσ, hmax⟩
    exact le_antisymm (hmax _ (φ.botBorder_mem_dom σ) (φ.botBorder_le σ)) (φ.le_botBorder hτ hτσ)

/-- If `σ ∈ φ.dom`, then `φ.botBorder σ = σ`. -/
@[simp]
theorem botBorder_of_mem_dom {φ : BorderFunc α D} {σ : α} (h : σ ∈ φ.dom) :
    φ.botBorder σ = σ :=
  le_antisymm (φ.botBorder_le σ) (φ.le_botBorder h le_rfl)

/-- `φ.botBorder` is monotone. -/
@[gcongr]
theorem botBorder_mono (φ : BorderFunc α D) {σ₁ σ₂ : α} (h : σ₁ ≤ σ₂) :
    φ.botBorder σ₁ ≤ φ.botBorder σ₂ :=
  φ.le_botBorder (φ.botBorder_mem_dom σ₁) ((φ.botBorder_le σ₁).trans h)

/-- Any symbol `τ` lying between `φ.botBorder σ` and `σ` has the same greatest border. -/
theorem botBorder_eq_of_between {φ : BorderFunc α D} {σ τ : α}
    (h1 : φ.botBorder σ ≤ τ) (h2 : τ ≤ σ) :
    φ.botBorder τ = φ.botBorder σ :=
  le_antisymm (φ.botBorder_mono h2) (φ.le_botBorder (φ.botBorder_mem_dom σ) h1)

/-- The induced total function `φ^≤(σ) = φ(σ^≤)` (Section 2, Definition 2.3). -/
noncomputable def eval (φ : BorderFunc α D) (σ : α) : D :=
  φ.val (φ.botBorder σ) (φ.botBorder_mem_dom σ)

/-- For `σ ∈ φ.dom`, `φ.eval σ = φ.val σ h`. -/
theorem eval_of_mem_dom {φ : BorderFunc α D} {σ : α} (h : σ ∈ φ.dom) :
    φ.eval σ = φ.val σ h := by
  simp only [eval, val]
  congr 1
  exact congrArg φ.toFun (φ.botBorder_of_mem_dom h)

/-- `φ.toFun (φ.botBorder σ) = some (φ.eval σ)`. -/
theorem toFun_botBorder (φ : BorderFunc α D) (σ : α) :
    φ.toFun (φ.botBorder σ) = some (φ.eval σ) :=
  φ.toFun_eq_some_val (φ.botBorder_mem_dom σ)

/-- If `φ.toFun σ = some d`, then `φ.eval σ = d`. -/
theorem eval_eq_of_toFun_eq_some {φ : BorderFunc α D} {σ : α} {d : D}
    (h : φ.toFun σ = some d) : φ.eval σ = d := by
  have hmem : σ ∈ φ.dom := (φ.isSome_iff σ).1 (by simp [h])
  rw [φ.eval_of_mem_dom hmem, val]
  simp [h]

/-- Any symbol `τ` between `φ.botBorder σ` and `σ` evaluates to `φ.eval σ`. -/
theorem eval_eq_of_between {φ : BorderFunc α D} {σ τ : α}
    (h1 : φ.botBorder σ ≤ τ) (h2 : τ ≤ σ) :
    φ.eval τ = φ.eval σ := by
  simp only [eval, val]
  congr 1
  exact congrArg φ.toFun (φ.botBorder_eq_of_between h1 h2)

/-- Every evaluation `φ.eval σ` is attained at a border `τ ∈ φ.dom` with `τ ≤ σ`. -/
theorem exists_mem_dom_eval_eq (φ : BorderFunc α D) (σ : α) :
    ∃ τ ∈ φ.dom, τ ≤ σ ∧ φ.toFun τ = some (φ.eval σ) :=
  ⟨φ.botBorder σ, φ.botBorder_mem_dom σ, φ.botBorder_le σ, φ.toFun_botBorder σ⟩

@[simp]
theorem eval_const (d : D) (σ : α) : (const d : BorderFunc α D).eval σ = d := by
  rw [eval, const, val_ofFinset]

/-- Two border functions are equivalent if their induced total functions `φ^≤` agree on every
symbol (`Def_bord_minimal`). -/
def Equiv (φ₁ φ₂ : BorderFunc α D) : Prop :=
  ∀ σ : α, φ₁.eval σ = φ₂.eval σ

theorem Equiv.refl (φ : BorderFunc α D) : φ.Equiv φ := fun _ ↦ rfl

theorem Equiv.symm {φ₁ φ₂ : BorderFunc α D} (h : φ₁.Equiv φ₂) : φ₂.Equiv φ₁ :=
  fun σ ↦ (h σ).symm

theorem Equiv.trans {φ₁ φ₂ φ₃ : BorderFunc α D} (h₁ : φ₁.Equiv φ₂) (h₂ : φ₂.Equiv φ₃) :
    φ₁.Equiv φ₃ :=
  fun σ ↦ (h₁ σ).trans (h₂ σ)

/-- Graph inclusion `φ₁ ⊆ φ₂` on border functions (`Def_bord_minimal`). -/
instance instPartialOrder : PartialOrder (BorderFunc α D) where
  le φ₁ φ₂ := ∀ σ ∈ φ₁.dom, φ₁.toFun σ = φ₂.toFun σ
  le_refl _ _ _ := rfl
  le_trans φ₁ φ₂ φ₃ h₁₂ h₂₃ σ hσ := by
    have h1 := h₁₂ σ hσ
    have hσ₂ : σ ∈ φ₂.dom := by
      rw [← φ₂.isSome_iff, ← h1, φ₁.isSome_iff]
      exact hσ
    exact h1.trans (h₂₃ σ hσ₂)
  le_antisymm φ₁ φ₂ h₁₂ h₂₁ := by
    apply BorderFunc.ext
    intro σ
    by_cases h1 : σ ∈ φ₁.dom
    · exact h₁₂ σ h1
    · by_cases h2 : σ ∈ φ₂.dom
      · exact (h₂₁ σ h2).symm
      · rw [φ₁.toFun_eq_none_of_notMem h1, φ₂.toFun_eq_none_of_notMem h2]

/-- Characterization of graph inclusion `φ₁ ≤ φ₂`. -/
theorem le_iff {φ₁ φ₂ : BorderFunc α D} :
    φ₁ ≤ φ₂ ↔ ∀ σ ∈ φ₁.dom, φ₁.toFun σ = φ₂.toFun σ := by
  rfl

/-- If `φ₁ ≤ φ₂`, then `φ₁.dom ⊆ φ₂.dom`. -/
theorem dom_subset_of_le {φ₁ φ₂ : BorderFunc α D} (h : φ₁ ≤ φ₂) : φ₁.dom ⊆ φ₂.dom := by
  intro σ hσ
  rw [← φ₂.isSome_iff, ← (le_iff.1 h) σ hσ, φ₁.isSome_iff]
  exact hσ

/-- Characterization of strict graph inclusion `φ₁ < φ₂`. -/
theorem lt_iff_le_and_ssubset {φ₁ φ₂ : BorderFunc α D} :
    φ₁ < φ₂ ↔ φ₁ ≤ φ₂ ∧ φ₁.dom ⊂ φ₂.dom := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨hle, hne⟩
    refine ⟨hle, Finset.ssubset_iff_subset_ne.2 ⟨dom_subset_of_le hle, ?_⟩⟩
    intro hdom
    apply hne
    apply BorderFunc.ext
    intro σ
    by_cases hσ : σ ∈ φ₁.dom
    · exact (le_iff.1 hle) σ hσ
    · rw [φ₁.toFun_eq_none_of_notMem hσ, φ₂.toFun_eq_none_of_notMem (hdom ▸ hσ)]
  · rintro ⟨hle, hss⟩
    refine ⟨hle, fun heq ↦ hss.ne (congrArg dom heq)⟩

/-- A border function `φ` is minimal if there exists no strictly smaller equivalent border
function `φ' ⊂ φ` (`Def_bord_minimal`). -/
def IsMinimal (φ : BorderFunc α D) : Prop :=
  ¬ ∃ φ' : BorderFunc α D, φ'.Equiv φ ∧ φ' < φ

/-- For `botChar α < σ`, the greatest border point in `φ.dom` strictly less than `σ`. -/
noncomputable def prevBorder (φ : BorderFunc α D) (σ : α) (h : botChar α < σ) : α :=
  (φ.dom.filter (· < σ)).max'
    ⟨botChar α, Finset.mem_filter.2 ⟨φ.bot_mem, h⟩⟩

/-- `φ.prevBorder σ h` lies in `φ.dom`. -/
theorem prevBorder_mem_dom (φ : BorderFunc α D) {σ : α} (h : botChar α < σ) :
    φ.prevBorder σ h ∈ φ.dom := by
  have hm := Finset.max'_mem (φ.dom.filter (· < σ))
    ⟨botChar α, Finset.mem_filter.2 ⟨φ.bot_mem, h⟩⟩
  exact (Finset.mem_filter.1 hm).1

/-- `φ.prevBorder σ h < σ`. -/
theorem prevBorder_lt (φ : BorderFunc α D) {σ : α} (h : botChar α < σ) :
    φ.prevBorder σ h < σ := by
  have hm := Finset.max'_mem (φ.dom.filter (· < σ))
    ⟨botChar α, Finset.mem_filter.2 ⟨φ.bot_mem, h⟩⟩
  exact (Finset.mem_filter.1 hm).2

/-- Every border point `τ ∈ φ.dom` strictly below `σ` satisfies `τ ≤ φ.prevBorder σ h`. -/
theorem le_prevBorder {φ : BorderFunc α D} {σ τ : α} (h : botChar α < σ)
    (hτ : τ ∈ φ.dom) (hτσ : τ < σ) : τ ≤ φ.prevBorder σ h :=
  Finset.le_max' (φ.dom.filter (· < σ)) τ (Finset.mem_filter.2 ⟨hτ, hτσ⟩)

/-- Any symbol `z` with `φ.prevBorder σ h ≤ z < σ` has `φ.botBorder z = φ.prevBorder σ h`. -/
theorem botBorder_eq_prevBorder {φ : BorderFunc α D} {σ z : α} (h : botChar α < σ)
    (h1 : φ.prevBorder σ h ≤ z) (h2 : z < σ) :
    φ.botBorder z = φ.prevBorder σ h := by
  refine le_antisymm ?_ (φ.le_botBorder (φ.prevBorder_mem_dom h) h1)
  exact φ.le_prevBorder h (φ.botBorder_mem_dom z) ((φ.botBorder_le z).trans_lt h2)

/-- If every non-bottom border point of `φ` changes the value relative to its predecessor border,
then `φ` is `≤` every equivalent border function `ψ`. -/
theorem le_of_equiv_of_ne_prev {φ ψ : BorderFunc α D} (heq : ψ.Equiv φ)
    (hchange : ∀ σ ∈ φ.dom, ∀ (h : botChar α < σ), φ.eval σ ≠ φ.eval (φ.prevBorder σ h)) :
    φ ≤ ψ := by
  rw [le_iff]
  intro σ hσ
  have hmem : σ ∈ ψ.dom := by
    by_cases hbot : σ = botChar α
    · exact hbot ▸ ψ.bot_mem
    · have hlt : botChar α < σ := lt_of_le_of_ne (botChar_le σ) (Ne.symm hbot)
      by_contra hnot
      set τ := φ.prevBorder σ hlt
      set y := ψ.botBorder σ
      have hy_lt : y < σ :=
        lt_of_le_of_ne (ψ.botBorder_le σ) (fun he ↦ hnot (he ▸ ψ.botBorder_mem_dom σ))
      set z := max τ y
      have hτz : τ ≤ z := le_max_left τ y
      have hyz : y ≤ z := le_max_right τ y
      have hz_lt : z < σ := max_lt (φ.prevBorder_lt hlt) hy_lt
      have hφz : φ.eval z = φ.eval τ := by
        have hb : φ.botBorder z = τ := φ.botBorder_eq_prevBorder hlt hτz hz_lt
        simp only [eval, val]
        congr 1
        rw [hb, φ.botBorder_of_mem_dom (φ.prevBorder_mem_dom hlt)]
      have hψz : ψ.eval z = ψ.eval σ := ψ.eval_eq_of_between hyz hz_lt.le
      have hcontra : φ.eval σ = φ.eval τ := by
        calc φ.eval σ = ψ.eval σ := (heq σ).symm
          _ = ψ.eval z := hψz.symm
          _ = φ.eval z := heq z
          _ = φ.eval τ := hφz
      exact hchange σ hσ hlt hcontra
  rw [φ.toFun_eq_some_val hσ, ψ.toFun_eq_some_val hmem]
  congr 1
  rw [← φ.eval_of_mem_dom hσ, ← ψ.eval_of_mem_dom hmem, heq σ]

/-- Characterization of minimal border functions: `φ` is minimal iff every non-bottom border point
changes the value from the immediately preceding border point. -/
theorem isMinimal_iff {φ : BorderFunc α D} :
    φ.IsMinimal ↔ ∀ σ ∈ φ.dom, ∀ (h : botChar α < σ), φ.eval σ ≠ φ.eval (φ.prevBorder σ h) := by
  constructor
  · intro hmin σ hσ hlt heq
    have hbot_mem : botChar α ∈ φ.dom.erase σ :=
      Finset.mem_erase.2 ⟨ne_of_lt hlt, φ.bot_mem⟩
    let φ' : BorderFunc α D :=
      { dom := φ.dom.erase σ
        bot_mem := hbot_mem
        toFun := fun x ↦ if x = σ then none else φ.toFun x
        isSome_iff := fun x ↦ by
          by_cases hx : x = σ
          · simp [hx]
          · simp [hx, φ.isSome_iff] }
    have hle : φ' ≤ φ := by
      rw [le_iff]
      intro x hx
      have hxne : x ≠ σ := (Finset.mem_erase.1 hx).1
      simp [φ', hxne]
    have hlt' : φ' < φ := by
      rw [lt_iff_le_and_ssubset]
      exact ⟨hle, Finset.erase_ssubset hσ⟩
    have hequiv : φ'.Equiv φ := by
      intro x
      by_cases hbx : φ.botBorder x = σ
      · have hσx : σ ≤ x := hbx ▸ φ.botBorder_le x
        have hprev_mem : φ.prevBorder σ hlt ∈ φ'.dom :=
          Finset.mem_erase.2 ⟨ne_of_lt (φ.prevBorder_lt hlt), φ.prevBorder_mem_dom hlt⟩
        have hb' : φ'.botBorder x = φ.prevBorder σ hlt := by
          rw [botBorder_eq_iff]
          refine ⟨hprev_mem, (φ.prevBorder_lt hlt).le.trans hσx, ?_⟩
          intro y hy hyx
          have hyne : y ≠ σ := (Finset.mem_erase.1 hy).1
          have hydom : y ∈ φ.dom := (Finset.mem_erase.1 hy).2
          have hy_le : y ≤ σ := hbx ▸ φ.le_botBorder hydom hyx
          exact φ.le_prevBorder hlt hydom (lt_of_le_of_ne hy_le hyne)
        have hval : φ'.eval x = φ.eval (φ.prevBorder σ hlt) := by
          have h1 := φ'.toFun_botBorder x
          rw [hb', (le_iff.1 hle) _ hprev_mem,
            φ.toFun_eq_some_val (φ.prevBorder_mem_dom hlt)] at h1
          rw [← Option.some_injective _ h1, φ.eval_of_mem_dom (φ.prevBorder_mem_dom hlt)]
        rw [hval, ← heq, ← hbx]
        exact φ.eval_eq_of_between le_rfl (φ.botBorder_le x)
      · have hb_mem : φ.botBorder x ∈ φ'.dom :=
          Finset.mem_erase.2 ⟨hbx, φ.botBorder_mem_dom x⟩
        have hb' : φ'.botBorder x = φ.botBorder x := by
          rw [botBorder_eq_iff]
          refine ⟨hb_mem, φ.botBorder_le x, ?_⟩
          intro y hy hyx
          exact φ.le_botBorder (Finset.mem_erase.1 hy).2 hyx
        have h1 := φ'.toFun_botBorder x
        rw [hb', (le_iff.1 hle) _ hb_mem, φ.toFun_botBorder x] at h1
        exact Option.some_injective _ h1.symm
    exact hmin ⟨φ', hequiv, hlt'⟩
  · intro hchange ⟨φ', hequiv, hlt⟩
    exact not_lt_of_ge (le_of_equiv_of_ne_prev hequiv hchange) hlt

/-- Every minimal border function is `≤` every equivalent border function. -/
theorem le_of_equiv_of_isMinimal {φ ψ : BorderFunc α D}
    (hmin : φ.IsMinimal) (heq : ψ.Equiv φ) : φ ≤ ψ :=
  le_of_equiv_of_ne_prev heq (isMinimal_iff.1 hmin)

/-- The canonical minimization of a border function `φ` (`Def_bord_minimal`), retaining `botChar α`
and precisely those border points where the value changes from the preceding border. -/
noncomputable def minimize (φ : BorderFunc α D) : BorderFunc α D :=
  let _ := Classical.decEq D
  let dom' := φ.dom.filter fun σ ↦
    if h : botChar α < σ then φ.eval σ ≠ φ.eval (φ.prevBorder σ h) else True
  { dom := dom'
    bot_mem := by
      simp [dom', φ.bot_mem]
    toFun := fun σ ↦ if σ ∈ dom' then φ.toFun σ else none
    isSome_iff := fun σ ↦ by
      by_cases hσ : σ ∈ dom'
      · simp [hσ, φ.isSome_iff, (Finset.mem_filter.1 hσ).1]
      · simp [hσ] }

/-- Membership in `(φ.minimize).dom`. -/
theorem mem_dom_minimize_iff (φ : BorderFunc α D) (σ : α) :
    σ ∈ φ.minimize.dom ↔
      σ ∈ φ.dom ∧ ∀ (h : botChar α < σ), φ.eval σ ≠ φ.eval (φ.prevBorder σ h) := by
  classical
  simp only [minimize, Finset.mem_filter]
  constructor
  · rintro ⟨hσ, hcond⟩
    refine ⟨hσ, fun hlt ↦ ?_⟩
    simpa [hlt] using hcond
  · rintro ⟨hσ, hcond⟩
    refine ⟨hσ, ?_⟩
    by_cases hlt : botChar α < σ
    · simp [hlt, hcond hlt]
    · simp [hlt]

/-- `φ.minimize ≤ φ`. -/
theorem minimize_le (φ : BorderFunc α D) : φ.minimize ≤ φ := by
  rw [le_iff]
  intro σ hσ
  have hσ' : σ ∈ φ.minimize.dom := hσ
  simp only [minimize] at hσ' ⊢
  simp [hσ']

/-- `φ.minimize` is equivalent to `φ`. -/
theorem minimize_equiv (φ : BorderFunc α D) : φ.minimize.Equiv φ := by
  intro σ
  induction σ using WellFoundedLT.induction with
  | ind σ ih =>
    set b := φ.botBorder σ
    by_cases hb : b ∈ φ.minimize.dom
    · have hbm : φ.minimize.botBorder σ = b := by
        rw [botBorder_eq_iff]
        refine ⟨hb, φ.botBorder_le σ, ?_⟩
        intro x hx hxσ
        exact φ.le_botBorder (dom_subset_of_le φ.minimize_le hx) hxσ
      have h1 := φ.minimize.toFun_botBorder σ
      rw [hbm, (le_iff.1 φ.minimize_le) b hb, φ.toFun_botBorder σ] at h1
      exact Option.some_injective _ h1.symm
    · have hne : b ≠ botChar α := fun h ↦ hb (h ▸ φ.minimize.bot_mem)
      have hlt : botChar α < b := lt_of_le_of_ne (botChar_le b) (Ne.symm hne)
      have heq : φ.eval b = φ.eval (φ.prevBorder b hlt) := by
        by_contra hneq
        exact hb ((mem_dom_minimize_iff φ b).2 ⟨φ.botBorder_mem_dom σ, fun _ ↦ hneq⟩)
      set p := φ.prevBorder b hlt
      have hp_lt : p < σ := (φ.prevBorder_lt hlt).trans_le (φ.botBorder_le σ)
      have hbm : φ.minimize.botBorder σ = φ.minimize.botBorder p := by
        rw [botBorder_eq_iff]
        refine ⟨φ.minimize.botBorder_mem_dom p, (φ.minimize.botBorder_le p).trans hp_lt.le, ?_⟩
        intro x hx hxσ
        have hx_le_b : x ≤ b := φ.le_botBorder (dom_subset_of_le φ.minimize_le hx) hxσ
        have hx_lt_b : x < b := lt_of_le_of_ne hx_le_b (fun he ↦ hb (he ▸ hx))
        have hx_le_p : x ≤ p := φ.le_prevBorder hlt (dom_subset_of_le φ.minimize_le hx) hx_lt_b
        exact φ.minimize.le_botBorder hx hx_le_p
      have h1 : φ.minimize.eval σ = φ.minimize.eval p := by
        have hσt := φ.minimize.toFun_botBorder σ
        rw [hbm, φ.minimize.toFun_botBorder p] at hσt
        exact Option.some_injective _ hσt.symm
      rw [h1, ih p hp_lt, ← heq]
      exact φ.eval_eq_of_between le_rfl (φ.botBorder_le σ)

/-- Evaluation of `φ.minimize` agrees with `φ.eval` everywhere. -/
@[simp]
theorem eval_minimize (φ : BorderFunc α D) (σ : α) : φ.minimize.eval σ = φ.eval σ :=
  φ.minimize_equiv σ

/-- `φ.minimize` is minimal (`Def_bord_minimal`). -/
theorem isMinimal_minimize (φ : BorderFunc α D) : φ.minimize.IsMinimal := by
  rw [isMinimal_iff]
  intro σ hσ hlt
  have hcond := ((mem_dom_minimize_iff φ σ).1 hσ).2 hlt
  set pm := φ.minimize.prevBorder σ hlt
  set pφ := φ.prevBorder σ hlt
  have hpm_le : pm ≤ pφ :=
    φ.le_prevBorder hlt (dom_subset_of_le φ.minimize_le (φ.minimize.prevBorder_mem_dom hlt))
      (φ.minimize.prevBorder_lt hlt)
  have hbm : φ.minimize.botBorder pφ = pm :=
    φ.minimize.botBorder_eq_prevBorder hlt hpm_le (φ.prevBorder_lt hlt)
  have hval : φ.minimize.eval pm = φ.eval pφ := by
    have h1 := φ.minimize.toFun_botBorder pφ
    rw [hbm] at h1
    have h2 : φ.minimize.eval pm = φ.minimize.eval pφ :=
      eval_eq_of_toFun_eq_some h1
    rw [h2, φ.eval_minimize]
  rw [φ.eval_minimize, hval]
  exact hcond

/-- `φ.minimize` is the unique `⊆`-minimum border function equivalent to `φ`. -/
theorem minimize_le_of_equiv {φ ψ : BorderFunc α D} (h : ψ.Equiv φ) : φ.minimize ≤ ψ :=
  le_of_equiv_of_isMinimal φ.isMinimal_minimize (h.trans φ.minimize_equiv.symm)

/-- Uniqueness of minimal equivalent border functions. -/
theorem eq_minimize_of_isMinimal_of_equiv {φ ψ : BorderFunc α D}
    (hmin : ψ.IsMinimal) (heq : ψ.Equiv φ) : ψ = φ.minimize :=
  le_antisymm (le_of_equiv_of_isMinimal hmin (φ.minimize_equiv.trans heq.symm))
    (minimize_le_of_equiv heq)

/-- A border function is minimal if and only if it equals its own minimization. -/
theorem isMinimal_iff_minimize_eq {φ : BorderFunc α D} :
    φ.IsMinimal ↔ φ.minimize = φ :=
  ⟨fun h ↦ (eq_minimize_of_isMinimal_of_equiv h (Equiv.refl φ)).symm,
    fun h ↦ h ▸ φ.isMinimal_minimize⟩

/-- Product `φ₁ × φ₂` of two border functions over the same alphabet (`Def_border_product`). -/
noncomputable def prod (φ₁ : BorderFunc α D₁) (φ₂ : BorderFunc α D₂) :
    BorderFunc α (D₁ × D₂) :=
  ofFinset (φ₁.dom ∪ φ₂.dom) (Finset.mem_union_left _ φ₁.bot_mem)
    (fun σ ↦ (φ₁.eval σ, φ₂.eval σ))

@[simp]
theorem dom_prod (φ₁ : BorderFunc α D₁) (φ₂ : BorderFunc α D₂) :
    (φ₁.prod φ₂).dom = φ₁.dom ∪ φ₂.dom := by
  rfl

/-- Evaluation of the product `φ₁ × φ₂` is componentwise. -/
@[simp]
theorem eval_prod (φ₁ : BorderFunc α D₁) (φ₂ : BorderFunc α D₂) (σ : α) :
    (φ₁.prod φ₂).eval σ = (φ₁.eval σ, φ₂.eval σ) := by
  set b := (φ₁.prod φ₂).botBorder σ
  have hb_le : b ≤ σ := (φ₁.prod φ₂).botBorder_le σ
  have h1_le : φ₁.botBorder σ ≤ b :=
    (φ₁.prod φ₂).le_botBorder
      (by rw [dom_prod]; exact Finset.mem_union_left _ (φ₁.botBorder_mem_dom σ))
      (φ₁.botBorder_le σ)
  have h2_le : φ₂.botBorder σ ≤ b :=
    (φ₁.prod φ₂).le_botBorder
      (by rw [dom_prod]; exact Finset.mem_union_right _ (φ₂.botBorder_mem_dom σ))
      (φ₂.botBorder_le σ)
  rw [eval, prod, val_ofFinset]
  exact Prod.ext (φ₁.eval_eq_of_between h1_le hb_le) (φ₂.eval_eq_of_between h2_le hb_le)

/-- Unminimized pointwise application `{ (σ, f(φ(σ))) | σ ∈ dom(φ) }`. -/
def mapRaw (f : D → D') (φ : BorderFunc α D) : BorderFunc α D' where
  dom := φ.dom
  bot_mem := φ.bot_mem
  toFun σ := (φ.toFun σ).map f
  isSome_iff σ := by
    simp [φ.isSome_iff]

@[simp]
theorem dom_mapRaw (f : D → D') (φ : BorderFunc α D) : (φ.mapRaw f).dom = φ.dom := by
  rfl

@[simp]
theorem eval_mapRaw (f : D → D') (φ : BorderFunc α D) (σ : α) :
    (φ.mapRaw f).eval σ = f (φ.eval σ) := by
  have hb : (φ.mapRaw f).botBorder σ = φ.botBorder σ := by
    rw [botBorder_eq_iff]
    exact ⟨φ.botBorder_mem_dom σ, φ.botBorder_le σ, fun _ hx hxs ↦ φ.le_botBorder hx hxs⟩
  have h1 := (φ.mapRaw f).toFun_botBorder σ
  rw [hb] at h1
  change (φ.toFun (φ.botBorder σ)).map f = some ((φ.mapRaw f).eval σ) at h1
  rw [φ.toFun_botBorder σ, Option.map_some] at h1
  exact (Option.some_injective _ h1).symm

/-- Application `f(φ)` of a function `f : D → D'` on a border function `φ`, defined as the
minimization of `{ (σ, f(φ(σ))) | σ ∈ dom(φ) }` (`Def_border_appl`). -/
noncomputable def map (f : D → D') (φ : BorderFunc α D) : BorderFunc α D' :=
  (φ.mapRaw f).minimize

/-- Evaluation of `f(φ)` equals `f (φ.eval σ)`. -/
@[simp]
theorem eval_map (f : D → D') (φ : BorderFunc α D) (σ : α) :
    (φ.map f).eval σ = f (φ.eval σ) := by
  rw [map, eval_minimize, eval_mapRaw]

/-- `f(φ)` is minimal. -/
theorem isMinimal_map (f : D → D') (φ : BorderFunc α D) : (φ.map f).IsMinimal :=
  isMinimal_minimize _

/-- `φ.map f` has domain contained in `φ.dom`. -/
theorem dom_map_subset (f : D → D') (φ : BorderFunc α D) : (φ.map f).dom ⊆ φ.dom :=
  dom_subset_of_le (minimize_le (φ.mapRaw f))

section BoolBorderFunc

/-- The constant-false Boolean border function `φ_∅ = { (c_⊥, f) }` (`Def_acc_simple`). -/
noncomputable def emptyBool : BorderFunc α Bool :=
  const false

/-- The constant-true Boolean border function `φ_Σ = { (c_⊥, t) }` (`Def_acc_simple`). -/
noncomputable def univBool : BorderFunc α Bool :=
  const true

/-- The upper-ray Boolean border function `φ_{≥ σ}` (`Def_acc_simple`). -/
noncomputable def geBool (σ : α) : BorderFunc α Bool :=
  if σ = botChar α then
    const true
  else
    ofFinset {botChar α, σ} (Finset.mem_insert_self _ _) (fun x ↦ decide (x = σ))

/-- The lower-ray Boolean border function `φ_{≤ σ}` (`Def_acc_simple`). -/
noncomputable def leBool (σ : α) : BorderFunc α Bool :=
  have := Classical.dec ({σ' : α | σ < σ'}.Nonempty)
  if h : {σ' : α | σ < σ'}.Nonempty then
    ofFinset {botChar α, nextChar σ h} (Finset.mem_insert_self _ _)
      (fun x ↦ decide (x = botChar α))
  else
    const true

/-- Intersection `φ₁ ∩ φ₂` of Boolean border functions (`Def_acc_simple`). -/
noncomputable def interBool (φ₁ φ₂ : BorderFunc α Bool) : BorderFunc α Bool :=
  (φ₁.prod φ₂).map fun p ↦ p.1 && p.2

/-- Complement `¬ φ` of a Boolean border function (`Def_acc_simple`). -/
noncomputable def complBool (φ : BorderFunc α Bool) : BorderFunc α Bool :=
  φ.map (!·)

/-- Union `φ₁ ∪ φ₂` of Boolean border functions (`Def_acc_simple`). -/
noncomputable def unionBool (φ₁ φ₂ : BorderFunc α Bool) : BorderFunc α Bool :=
  (φ₁.prod φ₂).map fun p ↦ p.1 || p.2

/-- Difference `φ₁ \ φ₂` of Boolean border functions (`Def_acc_simple`). -/
noncomputable def sdiffBool (φ₁ φ₂ : BorderFunc α Bool) : BorderFunc α Bool :=
  (φ₁.prod φ₂).map fun p ↦ p.1 && !p.2

@[simp]
theorem eval_emptyBool (x : α) : (emptyBool : BorderFunc α Bool).eval x = false :=
  eval_const false x

@[simp]
theorem eval_univBool (x : α) : (univBool : BorderFunc α Bool).eval x = true :=
  eval_const true x

@[simp]
theorem eval_geBool (σ x : α) : (geBool σ).eval x = decide (σ ≤ x) := by
  by_cases hbot : σ = botChar α
  · simp [geBool, hbot, botChar_le x]
  · simp only [geBool, hbot, ↓reduceIte]
    set φ := ofFinset ({botChar α, σ} : Finset α) (Finset.mem_insert_self _ _)
      (fun y ↦ decide (y = σ))
    by_cases hle : σ ≤ x
    · have hb : φ.botBorder x = σ := by
        rw [botBorder_eq_iff]
        refine ⟨by simp [φ], hle, ?_⟩
        intro y hy _
        simp only [φ, dom_ofFinset, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact botChar_le σ
        · exact le_rfl
      have h1 := φ.toFun_botBorder x
      rw [hb] at h1
      simp only [φ, toFun_ofFinset, Finset.mem_insert, Finset.mem_singleton, or_true,
        ↓reduceIte, decide_true, Option.some.injEq] at h1
      rw [← h1]
      simp [hle]
    · have hlt : x < σ := lt_of_not_ge hle
      have hb : φ.botBorder x = botChar α := by
        rw [botBorder_eq_iff]
        refine ⟨by simp [φ], botChar_le x, ?_⟩
        intro y hy hyx
        simp only [φ, dom_ofFinset, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact le_rfl
        · exact absurd (hyx.trans_lt hlt) (lt_irrefl y)
      have h1 := φ.toFun_botBorder x
      rw [hb] at h1
      simp only [φ, toFun_ofFinset, Finset.mem_insert, Finset.mem_singleton, true_or,
        ↓reduceIte, Option.some.injEq] at h1
      have hne : botChar α ≠ σ := Ne.symm hbot
      rw [← h1]
      simp [hle, hne]

@[simp]
theorem eval_leBool (σ x : α) : (leBool σ).eval x = decide (x ≤ σ) := by
  by_cases hne : {σ' : α | σ < σ'}.Nonempty
  · simp only [leBool, hne, ↓reduceDIte]
    set nxt := nextChar σ hne
    have hbot_lt : botChar α < nxt := (botChar_le σ).trans_lt (lt_nextChar σ hne)
    set φ := ofFinset ({botChar α, nxt} : Finset α) (Finset.mem_insert_self _ _)
      (fun y ↦ decide (y = botChar α))
    by_cases hle : x ≤ σ
    · have hx_lt : x < nxt := hle.trans_lt (lt_nextChar σ hne)
      have hb : φ.botBorder x = botChar α := by
        rw [botBorder_eq_iff]
        refine ⟨by simp [φ], botChar_le x, ?_⟩
        intro y hy hyx
        simp only [φ, dom_ofFinset, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact le_rfl
        · exact absurd (hyx.trans_lt hx_lt) (lt_irrefl nxt)
      have h1 := φ.toFun_botBorder x
      rw [hb] at h1
      simp only [φ, toFun_ofFinset, Finset.mem_insert, Finset.mem_singleton, true_or,
        ↓reduceIte, decide_true, Option.some.injEq] at h1
      rw [← h1]
      simp [hle]
    · have hσx : σ < x := lt_of_not_ge hle
      have hnxt_le : nxt ≤ x := nextChar_le hne hσx
      have hb : φ.botBorder x = nxt := by
        rw [botBorder_eq_iff]
        refine ⟨by simp [φ], hnxt_le, ?_⟩
        intro y hy _
        simp only [φ, dom_ofFinset, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact botChar_le nxt
        · exact le_rfl
      have h1 := φ.toFun_botBorder x
      rw [hb] at h1
      simp only [φ, toFun_ofFinset, Finset.mem_insert, Finset.mem_singleton, or_true,
        ↓reduceIte, Option.some.injEq] at h1
      have hne_bot : nxt ≠ botChar α := ne_of_gt hbot_lt
      rw [← h1]
      simp [hle, hne_bot]
  · simp only [leBool, hne, ↓reduceDIte]
    have hx_le : x ≤ σ := by
      by_contra hgt
      exact hne ⟨x, lt_of_not_ge hgt⟩
    simp [hx_le]

@[simp]
theorem eval_interBool (φ₁ φ₂ : BorderFunc α Bool) (x : α) :
    (φ₁.interBool φ₂).eval x = (φ₁.eval x && φ₂.eval x) := by
  simp [interBool]

@[simp]
theorem eval_complBool (φ : BorderFunc α Bool) (x : α) :
    φ.complBool.eval x = !(φ.eval x) := by
  simp [complBool]

@[simp]
theorem eval_unionBool (φ₁ φ₂ : BorderFunc α Bool) (x : α) :
    (φ₁.unionBool φ₂).eval x = (φ₁.eval x || φ₂.eval x) := by
  simp [unionBool]

@[simp]
theorem eval_sdiffBool (φ₁ φ₂ : BorderFunc α Bool) (x : α) :
    (φ₁.sdiffBool φ₂).eval x = (φ₁.eval x && !(φ₂.eval x)) := by
  simp [sdiffBool]

end BoolBorderFunc

end BorderFunc

end BorderFuncCore

end Papers.arxiv_2209_10313
