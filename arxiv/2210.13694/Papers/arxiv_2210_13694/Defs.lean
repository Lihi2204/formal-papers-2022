module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yuan, Shaojie Tang, "Worst-Case
   Adaptive Submodular Cover", arXiv:2210.13694, https://arxiv.org/abs/2210.13694. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Worst-Case Adaptive Submodular Cover

This module formalizes the foundational objects of Section 2 of Jing Yuan and Shaojie Tang,
*Worst-Case Adaptive Submodular Cover* (`arXiv:2210.13694`, `main.tex:115-178`):

* Partial realizations (`PartialRealization`), consistency (`PartialRealization.Consistent`),
  subrealizations (`≤`), and compatible unions (`PartialRealization.union`).
* Conditional probabilities (`condProb`), conditional expected utilities (`condExpectedUtility`),
  possible item states (`possibleStates`), and worst-case marginal utilities (`worstCaseMarginal`).
* Worst-case submodularity (`WorstCaseSubmodular`, Definition 1, `def:332`), worst-case
  monotonicity (`WorstCaseMonotone`, Definition 1, `def:11`), minimal dependency
  (`MinimalDependent`, Definition 2), and pointwise submodularity (`PointwiseSubmodular`,
  Section 3.1, reusing `Cslib.Algorithms.Lean.Submodular.IsSubmodular`).
* Deterministic adaptive policies (`Policy`), their execution traces (`selectedList`,
  `selectedSet`), worst-case utility (`worstCaseUtility`), worst-case cost (`worstCaseCost`),
  and optimal objective values (`optimalCoverCost`, `optimalBudgetUtility`).
-/

public section

namespace Papers.arxiv_2210_13694

/-! ## Partial Realizations -/

/-- A partial realization assigns observed states in `O` to a subset of items in `E`. -/
@[ext]
structure PartialRealization (E O : Type*) where
  /-- The partial assignment mapping an item `e : E` to `some o` if observed, or `none` if not. -/
  toFun : E → Option O

namespace PartialRealization

variable {E O : Type*}

instance : PartialOrder (PartialRealization E O) where
  le ψ₁ ψ₂ := ∀ e o, ψ₁.toFun e = some o → ψ₂.toFun e = some o
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ e o h := h₂₃ e o (h₁₂ e o h)
  le_antisymm ψ₁ ψ₂ h₁₂ h₂₁ := by
    apply PartialRealization.ext
    funext e
    cases h₁ : ψ₁.toFun e with
    | none =>
      cases h₂ : ψ₂.toFun e with
      | none => rfl
      | some o =>
        have h := h₂₁ e o h₂
        rw [h₁] at h
        cases h
    | some o => exact (h₁₂ e o h₁).symm

/-- The empty partial realization, observing no items. -/
def empty : PartialRealization E O := ⟨fun _ ↦ none⟩

instance : Bot (PartialRealization E O) := ⟨empty⟩

instance : OrderBot (PartialRealization E O) where
  bot_le _ _ _ h := by cases h

instance : Inhabited (PartialRealization E O) := ⟨⊥⟩

@[simp]
theorem bot_toFun (e : E) : (⊥ : PartialRealization E O).toFun e = none := by
  change (empty : PartialRealization E O).toFun e = none
  simp only [empty]

/-- The domain `dom(ψ)` of observed items of a partial realization `ψ`. -/
def dom [Fintype E] (ψ : PartialRealization E O) : Finset E :=
  Finset.univ.filter fun e ↦ (ψ.toFun e).isSome

theorem mem_dom_iff [Fintype E] {ψ : PartialRealization E O} {e : E} :
    e ∈ ψ.dom ↔ (ψ.toFun e).isSome := by
  simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_dom_iff_exists [Fintype E] {ψ : PartialRealization E O} {e : E} :
    e ∈ ψ.dom ↔ ∃ o, ψ.toFun e = some o := by
  rw [mem_dom_iff, Option.isSome_iff_exists]

theorem notMem_dom_iff [Fintype E] {ψ : PartialRealization E O} {e : E} :
    e ∉ ψ.dom ↔ ψ.toFun e = none := by
  rw [mem_dom_iff_exists]
  cases ψ.toFun e <;> simp

@[simp]
theorem dom_bot [Fintype E] : (⊥ : PartialRealization E O).dom = ∅ := by
  ext e
  simp only [mem_dom_iff, bot_toFun, Option.isSome_none, Bool.false_eq_true, Finset.notMem_empty]

theorem dom_mono [Fintype E] {ψ₁ ψ₂ : PartialRealization E O} (h : ψ₁ ≤ ψ₂) :
    ψ₁.dom ⊆ ψ₂.dom := by
  intro e he
  obtain ⟨o, ho⟩ := mem_dom_iff_exists.mp he
  exact mem_dom_iff_exists.mpr ⟨o, h e o ho⟩

theorem eq_of_le_of_dom_eq [Fintype E] {ψ₁ ψ₂ : PartialRealization E O}
    (hle : ψ₁ ≤ ψ₂) (hdom : ψ₁.dom = ψ₂.dom) : ψ₁ = ψ₂ := by
  apply le_antisymm hle
  intro e o ho
  have he : e ∈ ψ₁.dom := hdom ▸ mem_dom_iff_exists.mpr ⟨o, ho⟩
  obtain ⟨o', ho'⟩ := mem_dom_iff_exists.mp he
  have hEq := hle e o' ho'
  rw [ho] at hEq
  cases hEq
  exact ho'

/-- A full realization `ϕ : E → O` is consistent with `ψ` (`ϕ ~ ψ`) if `ϕ` agrees with `ψ`
everywhere on `dom(ψ)`. -/
def Consistent (ϕ : E → O) (ψ : PartialRealization E O) : Prop :=
  ∀ e o, ψ.toFun e = some o → ϕ e = o

/-- Characterization of consistency of a realization with a partial realization. -/
theorem consistent_iff {ϕ : E → O} {ψ : PartialRealization E O} :
    Consistent ϕ ψ ↔ ∀ e o, ψ.toFun e = some o → ϕ e = o := Iff.rfl

/-- Applying consistency at an observed item `e`. -/
theorem Consistent.apply {ϕ : E → O} {ψ : PartialRealization E O}
    (h : Consistent ϕ ψ) {e : E} {o : O} (ho : ψ.toFun e = some o) : ϕ e = o :=
  h e o ho

theorem consistent_bot (ϕ : E → O) : Consistent ϕ (⊥ : PartialRealization E O) := by
  intro _ _ h
  rw [bot_toFun] at h
  cases h

theorem Consistent.mono {ϕ : E → O} {ψ₁ ψ₂ : PartialRealization E O}
    (h : Consistent ϕ ψ₂) (hle : ψ₁ ≤ ψ₂) : Consistent ϕ ψ₁ :=
  fun e o ho ↦ h e o (hle e o ho)

theorem consistent_iff_dom [Fintype E] {ϕ : E → O} {ψ : PartialRealization E O} :
    Consistent ϕ ψ ↔ ∀ e ∈ ψ.dom, ψ.toFun e = some (ϕ e) := by
  constructor
  · intro h e he
    obtain ⟨o, ho⟩ := mem_dom_iff_exists.mp he
    rw [ho, h e o ho]
  · intro h e o ho
    have hEq := h e (mem_dom_iff_exists.mpr ⟨o, ho⟩)
    rw [ho] at hEq
    exact Option.some.inj hEq.symm

/-- Insert a single item-state observation `(e, o)` into `ψ`. -/
def insert [DecidableEq E] (ψ : PartialRealization E O) (e : E) (o : O) :
    PartialRealization E O :=
  ⟨Function.update ψ.toFun e (some o)⟩

@[simp]
theorem insert_toFun_self [DecidableEq E] (ψ : PartialRealization E O) (e : E) (o : O) :
    (ψ.insert e o).toFun e = some o := by
  simp only [insert, Function.update_self]

theorem insert_toFun_ne [DecidableEq E] (ψ : PartialRealization E O) {e e' : E} (hne : e' ≠ e)
    (o : O) : (ψ.insert e o).toFun e' = ψ.toFun e' := by
  simp only [insert, Function.update_of_ne hne]

@[simp]
theorem dom_insert [Fintype E] [DecidableEq E] (ψ : PartialRealization E O) (e : E) (o : O) :
    (ψ.insert e o).dom = Insert.insert e ψ.dom := by
  ext x
  by_cases hx : x = e
  · subst hx
    simp only [mem_dom_iff, insert_toFun_self, Option.isSome_some, Finset.mem_insert_self]
  · simp only [mem_dom_iff, insert_toFun_ne ψ hx, Finset.mem_insert, hx, false_or]

theorem insert_eq_self [DecidableEq E] {ψ : PartialRealization E O} {e : E} {o : O}
    (h : ψ.toFun e = some o) : ψ.insert e o = ψ := by
  apply PartialRealization.ext
  funext x
  by_cases hx : x = e
  · subst hx
    rw [insert_toFun_self, h]
  · exact insert_toFun_ne ψ hx o

theorem le_insert_of_notMem_dom [Fintype E] [DecidableEq E] {ψ : PartialRealization E O}
    {e : E} (he : e ∉ ψ.dom) (o : O) : ψ ≤ ψ.insert e o := by
  intro x ox hx
  have hne : x ≠ e := by
    rintro rfl
    exact he (mem_dom_iff_exists.mpr ⟨ox, hx⟩)
  rw [insert_toFun_ne ψ hne, hx]

theorem le_insert_of_eq [DecidableEq E] {ψ : PartialRealization E O} {e : E} {o : O}
    (h : ψ.toFun e = some o) : ψ ≤ ψ.insert e o := by
  rw [insert_eq_self h]

theorem consistent_insert_iff [DecidableEq E] {ϕ : E → O} {ψ : PartialRealization E O}
    {e : E} {o : O} (hcompat : ψ.toFun e = none ∨ ψ.toFun e = some o) :
    Consistent ϕ (ψ.insert e o) ↔ Consistent ϕ ψ ∧ ϕ e = o := by
  constructor
  · intro h
    refine ⟨fun x ox hx ↦ ?_, h e o (insert_toFun_self ψ e o)⟩
    by_cases hxe : x = e
    · subst hxe
      rcases hcompat with hnone | hsome
      · rw [hnone] at hx
        cases hx
      · rw [hsome] at hx
        cases hx
        exact h x o (insert_toFun_self ψ x o)
    · exact h x ox ((insert_toFun_ne ψ hxe o).trans hx)
  · rintro ⟨hψ, heo⟩ x ox hx
    by_cases hxe : x = e
    · subst hxe
      rw [insert_toFun_self] at hx
      cases hx
      exact heo
    · rw [insert_toFun_ne ψ hxe o] at hx
      exact hψ x ox hx

theorem consistent_insert_of_notMem_dom [Fintype E] [DecidableEq E] {ϕ : E → O}
    {ψ : PartialRealization E O} {e : E} {o : O} (he : e ∉ ψ.dom) :
    Consistent ϕ (ψ.insert e o) ↔ Consistent ϕ ψ ∧ ϕ e = o :=
  consistent_insert_iff (Or.inl (notMem_dom_iff.mp he))

/-- Restrict a full realization `ϕ : E → O` to a subset of items `S`. -/
def restrict [DecidableEq E] (ϕ : E → O) (S : Finset E) : PartialRealization E O :=
  ⟨fun e ↦ if e ∈ S then some (ϕ e) else none⟩

@[simp]
theorem restrict_empty [DecidableEq E] (ϕ : E → O) : restrict ϕ ∅ = ⊥ := by
  apply PartialRealization.ext
  funext e
  simp only [restrict, Finset.notMem_empty, ↓reduceIte, bot_toFun]

@[simp]
theorem dom_restrict [Fintype E] [DecidableEq E] (ϕ : E → O) (S : Finset E) :
    (restrict ϕ S).dom = S := by
  ext e
  by_cases he : e ∈ S <;> simp [mem_dom_iff, restrict, he]

theorem consistent_restrict [DecidableEq E] (ϕ : E → O) (S : Finset E) :
    Consistent ϕ (restrict ϕ S) := by
  intro e o ho
  by_cases he : e ∈ S
  · simp only [restrict, he, ↓reduceIte, Option.some.injEq] at ho
    exact ho
  · simp only [restrict, he, ↓reduceIte, reduceCtorEq] at ho

theorem restrict_dom_eq_self [Fintype E] [DecidableEq E] {ϕ : E → O}
    {ψ : PartialRealization E O} (h : Consistent ϕ ψ) : restrict ϕ ψ.dom = ψ := by
  apply PartialRealization.ext
  funext e
  by_cases he : e ∈ ψ.dom
  · simp only [restrict, he, ↓reduceIte]
    exact (consistent_iff_dom.mp h e he).symm
  · simp only [restrict, he, ↓reduceIte, (notMem_dom_iff.mp he).symm]

theorem restrict_insert [DecidableEq E] (ϕ : E → O) (S : Finset E) (e : E) :
    restrict ϕ (Insert.insert e S) = (restrict ϕ S).insert e (ϕ e) := by
  apply PartialRealization.ext
  funext x
  by_cases hx : x = e
  · subst hx
    simp only [restrict, Finset.mem_insert_self, ↓reduceIte, insert_toFun_self]
  · simp only [restrict, Finset.mem_insert, hx, false_or, insert_toFun_ne _ hx]

theorem restrict_mono [DecidableEq E] (ϕ : E → O) {S T : Finset E} (hST : S ⊆ T) :
    restrict ϕ S ≤ restrict ϕ T := by
  intro e o ho
  by_cases he : e ∈ S
  · simp only [restrict, he, ↓reduceIte] at ho
    simp only [restrict, hST he, ↓reduceIte, ho]
  · simp only [restrict, he, ↓reduceIte, reduceCtorEq] at ho

theorem restrict_eq_of_agree [DecidableEq E] {ϕ₁ ϕ₂ : E → O} {S : Finset E}
    (h : ∀ e ∈ S, ϕ₁ e = ϕ₂ e) : restrict ϕ₁ S = restrict ϕ₂ S := by
  apply PartialRealization.ext
  funext e
  by_cases he : e ∈ S <;> simp [restrict, he, h]

/-- Equation lemma for `PartialRealization.restrict`. -/
theorem restrict_toFun [DecidableEq E] (ϕ : E → O) (S : Finset E) (e : E) :
    (restrict ϕ S).toFun e = if e ∈ S then some (ϕ e) else none := by
  simp only [restrict]

/-- Two partial realizations are compatible if they agree on all commonly observed items. -/
def Compatible (ψ₁ ψ₂ : PartialRealization E O) : Prop :=
  ∀ e o₁ o₂, ψ₁.toFun e = some o₁ → ψ₂.toFun e = some o₂ → o₁ = o₂

/-- Every partial realization is compatible with the empty partial realization. -/
theorem compatible_bot (ψ : PartialRealization E O) : Compatible ψ ⊥ := by
  intro _ _ _ _ h
  rw [bot_toFun] at h
  cases h

/-- Characterization of `≤` on `PartialRealization`. -/
theorem le_iff {ψ₁ ψ₂ : PartialRealization E O} :
    ψ₁ ≤ ψ₂ ↔ ∀ e o, ψ₁.toFun e = some o → ψ₂.toFun e = some o := Iff.rfl

/-- Left-biased union of two partial realizations; coincides with the least upper bound whenever
`ψ₁` and `ψ₂` are compatible. -/
def union (ψ₁ ψ₂ : PartialRealization E O) : PartialRealization E O :=
  ⟨fun e ↦ (ψ₁.toFun e).or (ψ₂.toFun e)⟩

/-- The left-biased union of `ψ₁` and `ψ₂` agrees with `ψ₁` on `dom(ψ₁)` and `ψ₂` elsewhere. -/
theorem union_toFun (ψ₁ ψ₂ : PartialRealization E O) (e : E) :
    (ψ₁.union ψ₂).toFun e = (ψ₁.toFun e).or (ψ₂.toFun e) := by
  simp only [union]

@[simp]
theorem union_bot (ψ : PartialRealization E O) : ψ.union ⊥ = ψ := by
  apply PartialRealization.ext
  funext e
  simp only [union, bot_toFun]
  cases ψ.toFun e <;> rfl

@[simp]
theorem bot_union (ψ : PartialRealization E O) : (⊥ : PartialRealization E O).union ψ = ψ := by
  apply PartialRealization.ext
  funext e
  simp only [union, bot_toFun, Option.none_or]

theorem le_union_left (ψ₁ ψ₂ : PartialRealization E O) : ψ₁ ≤ ψ₁.union ψ₂ := by
  intro e o ho
  simp only [union, ho, Option.some_or]

theorem le_union_right_of_compatible {ψ₁ ψ₂ : PartialRealization E O}
    (hcompat : Compatible ψ₁ ψ₂) : ψ₂ ≤ ψ₁.union ψ₂ := by
  intro e o ho
  cases h₁ : ψ₁.toFun e with
  | none => simp only [union, h₁, Option.none_or, ho]
  | some o₁ =>
    have hEq := hcompat e o₁ o h₁ ho
    simp only [union, h₁, hEq, Option.some_or]

theorem consistent_union_iff {ϕ : E → O} {ψ₁ ψ₂ : PartialRealization E O}
    (hcompat : Compatible ψ₁ ψ₂) :
    Consistent ϕ (ψ₁.union ψ₂) ↔ Consistent ϕ ψ₁ ∧ Consistent ϕ ψ₂ := by
  constructor
  · intro h
    exact ⟨h.mono (le_union_left ψ₁ ψ₂), h.mono (le_union_right_of_compatible hcompat)⟩
  · rintro ⟨h₁, h₂⟩ e o ho
    cases h : ψ₁.toFun e with
    | none =>
      simp only [union, h, Option.none_or] at ho
      exact h₂ e o ho
    | some o₁ =>
      simp only [union, h, Option.some_or, Option.some.injEq] at ho
      subst ho
      exact h₁ e o₁ h

theorem compatible_of_consistent {ϕ : E → O} {ψ₁ ψ₂ : PartialRealization E O}
    (h₁ : Consistent ϕ ψ₁) (h₂ : Consistent ϕ ψ₂) : Compatible ψ₁ ψ₂ := by
  intro e o₁ o₂ ho₁ ho₂
  rw [← h₁ e o₁ ho₁, h₂ e o₂ ho₂]

theorem union_insert_right [DecidableEq E] {ψ₁ ψ₂ : PartialRealization E O} {e : E} {o : O}
    (h : ψ₁.toFun e = none ∨ ψ₁.toFun e = some o) :
    ψ₁.union (ψ₂.insert e o) = (ψ₁.union ψ₂).insert e o := by
  apply PartialRealization.ext
  funext x
  by_cases hx : x = e
  · subst hx
    rcases h with hnone | hsome
    · simp only [union, hnone, Option.none_or, insert_toFun_self]
    · simp only [union, hsome, Option.some_or, insert_toFun_self]
  · simp only [union, insert_toFun_ne _ hx]

end PartialRealization

/-! ## Conditional Expectation, Worst-Case Marginals, and Submodularity -/

section Realizability

variable {E O : Type*}

/-- A partial realization `ψ` is realizable under `p` if it is consistent with at least one
realization in `U⁺ = p.support`. -/
def Realizable (p : PMF (E → O)) (ψ : PartialRealization E O) : Prop :=
  ∃ ϕ ∈ p.support, ψ.Consistent ϕ

/-- Characterization of realizability of a partial realization. -/
theorem realizable_iff {p : PMF (E → O)} {ψ : PartialRealization E O} :
    Realizable p ψ ↔ ∃ ϕ ∈ p.support, ψ.Consistent ϕ := Iff.rfl

/-- Construct a realizability witness from a positive-probability consistent realization. -/
theorem realizable_of_consistent {p : PMF (E → O)} {ψ : PartialRealization E O} {ϕ : E → O}
    (hϕ : ϕ ∈ p.support) (hcons : ψ.Consistent ϕ) : Realizable p ψ :=
  ⟨ϕ, hϕ, hcons⟩

theorem realizable_bot (p : PMF (E → O)) : Realizable p (⊥ : PartialRealization E O) := by
  obtain ⟨ϕ, hϕ⟩ := p.support_nonempty
  exact ⟨ϕ, hϕ, PartialRealization.consistent_bot ϕ⟩

theorem Realizable.mono {p : PMF (E → O)} {ψ₁ ψ₂ : PartialRealization E O}
    (h : Realizable p ψ₂) (hle : ψ₁ ≤ ψ₂) : Realizable p ψ₁ := by
  obtain ⟨ϕ, hϕ, hcons⟩ := h
  exact ⟨ϕ, hϕ, hcons.mono hle⟩

theorem realizable_restrict [DecidableEq E] {p : PMF (E → O)} {ϕ : E → O}
    (hϕ : ϕ ∈ p.support) (S : Finset E) :
    Realizable p (PartialRealization.restrict ϕ S) :=
  ⟨ϕ, hϕ, PartialRealization.consistent_restrict ϕ S⟩

private theorem pmf_toReal_pos_of_mem_support {p : PMF (E → O)} {ϕ : E → O} (hϕ : ϕ ∈ p.support) :
    0 < (p ϕ).toReal :=
  ENNReal.toReal_pos ((p.mem_support_iff ϕ).mp hϕ) (p.apply_ne_top ϕ)

/-- **Section 3.1 (`main.tex:391`)**: `f` is *pointwise submodular* if `S ↦ f(S, ϕ)` is
submodular (in the sense of `Cslib.Algorithms.Lean.Submodular.IsSubmodular`) for every
`ϕ ∈ U⁺`. -/
def PointwiseSubmodular [DecidableEq E] (p : PMF (E → O))
    (f : Finset E → (E → O) → ℝ) : Prop :=
  ∀ ϕ ∈ p.support, Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S ↦ f S ϕ)

/-- Characterization of pointwise submodularity. -/
theorem pointwiseSubmodular_iff [DecidableEq E] {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} :
    PointwiseSubmodular p f ↔
      ∀ ϕ ∈ p.support, Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S ↦ f S ϕ) := Iff.rfl

end Realizability

section ProbabilityAndSubmodularity

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- The finite set `U⁺` of realizations with positive probability under `p`. -/
noncomputable def positiveRealizations (p : PMF (E → O)) : Finset (E → O) := by
  classical
  exact Finset.univ.filter fun ϕ ↦ ϕ ∈ p.support

theorem mem_positiveRealizations_iff {p : PMF (E → O)} {ϕ : E → O} :
    ϕ ∈ positiveRealizations p ↔ ϕ ∈ p.support := by
  classical
  simp only [positiveRealizations, Finset.mem_filter, Finset.mem_univ, true_and]

theorem positiveRealizations_nonempty (p : PMF (E → O)) :
    (positiveRealizations p).Nonempty := by
  obtain ⟨ϕ, hϕ⟩ := p.support_nonempty
  exact ⟨ϕ, mem_positiveRealizations_iff.mpr hϕ⟩

/-- The finite set of positive-probability realizations consistent with `ψ`. -/
noncomputable def consistentRealizations (p : PMF (E → O)) (ψ : PartialRealization E O) :
    Finset (E → O) := by
  classical
  exact (positiveRealizations p).filter fun ϕ ↦ ψ.Consistent ϕ

theorem mem_consistentRealizations_iff {p : PMF (E → O)} {ψ : PartialRealization E O}
    {ϕ : E → O} :
    ϕ ∈ consistentRealizations p ψ ↔ ϕ ∈ p.support ∧ ψ.Consistent ϕ := by
  classical
  simp only [consistentRealizations, Finset.mem_filter, mem_positiveRealizations_iff]

theorem consistentRealizations_nonempty_iff {p : PMF (E → O)} {ψ : PartialRealization E O} :
    (consistentRealizations p ψ).Nonempty ↔ Realizable p ψ := by
  simp only [Finset.Nonempty, mem_consistentRealizations_iff, Realizable]

/-- Total probability mass of realizations consistent with `ψ`. -/
noncomputable def realizableMass (p : PMF (E → O)) (ψ : PartialRealization E O) : ℝ :=
  ∑ ϕ ∈ consistentRealizations p ψ, (p ϕ).toReal

theorem realizableMass_pos {p : PMF (E → O)} {ψ : PartialRealization E O}
    (h : Realizable p ψ) : 0 < realizableMass p ψ := by
  obtain ⟨ϕ₀, hϕ₀, hcons⟩ := h
  have hmem : ϕ₀ ∈ consistentRealizations p ψ :=
    mem_consistentRealizations_iff.mpr ⟨hϕ₀, hcons⟩
  exact Finset.sum_pos' (fun ϕ _ ↦ ENNReal.toReal_nonneg)
    ⟨ϕ₀, hmem, pmf_toReal_pos_of_mem_support hϕ₀⟩

/-- Conditional probability `p(ϕ | ψ) = Pr[Φ = ϕ | Φ ~ ψ]`. -/
noncomputable def condProb (p : PMF (E → O)) (ψ : PartialRealization E O) (ϕ : E → O) : ℝ := by
  classical
  exact if ϕ ∈ consistentRealizations p ψ then (p ϕ).toReal / realizableMass p ψ else 0

theorem sum_condProb_eq_one {p : PMF (E → O)} {ψ : PartialRealization E O}
    (h : Realizable p ψ) : ∑ ϕ ∈ consistentRealizations p ψ, condProb p ψ ϕ = 1 := by
  classical
  have hpos : realizableMass p ψ ≠ 0 := ne_of_gt (realizableMass_pos h)
  have hsum :
      ∑ ϕ ∈ consistentRealizations p ψ, condProb p ψ ϕ =
        (∑ ϕ ∈ consistentRealizations p ψ, (p ϕ).toReal) / realizableMass p ψ := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ϕ hϕ ↦ ?_
    simp only [condProb, hϕ, ↓reduceIte, div_eq_mul_inv]
  rw [hsum]
  exact div_self hpos

theorem condProb_nonneg (p : PMF (E → O)) (ψ : PartialRealization E O) (ϕ : E → O) :
    0 ≤ condProb p ψ ϕ := by
  classical
  unfold condProb
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  · exact le_rfl

/-- Conditional expected utility `f(ψ) = E_Φ[f(dom(ψ), Φ) | Φ ~ ψ]`. -/
noncomputable def condExpectedUtility (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (ψ : PartialRealization E O) : ℝ :=
  ∑ ϕ ∈ consistentRealizations p ψ, condProb p ψ ϕ * f ψ.dom ϕ

theorem condExpectedUtility_eq_const {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {ψ : PartialRealization E O} (hreal : Realizable p ψ) {c : ℝ}
    (hconst : ∀ ϕ ∈ p.support, ψ.Consistent ϕ → f ψ.dom ϕ = c) :
    condExpectedUtility p f ψ = c := by
  unfold condExpectedUtility
  have hcongr :
      ∑ ϕ ∈ consistentRealizations p ψ, condProb p ψ ϕ * f ψ.dom ϕ =
        ∑ ϕ ∈ consistentRealizations p ψ, condProb p ψ ϕ * c := by
    refine Finset.sum_congr rfl fun ϕ hϕ ↦ ?_
    obtain ⟨hsupp, hcons⟩ := mem_consistentRealizations_iff.mp hϕ
    rw [hconst ϕ hsupp hcons]
  rw [hcongr, ← Finset.sum_mul, sum_condProb_eq_one hreal, one_mul]

theorem condExpectedUtility_nonneg {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hf : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ) (ψ : PartialRealization E O) :
    0 ≤ condExpectedUtility p f ψ := by
  refine Finset.sum_nonneg fun ϕ hϕ ↦ ?_
  have hsupp : ϕ ∈ p.support := (mem_consistentRealizations_iff.mp hϕ).1
  exact mul_nonneg (condProb_nonneg p ψ ϕ) (hf ψ.dom ϕ hsupp)

/-- The set `O(e, ψ) = { o ∈ O | ∃ ϕ : p(ϕ | ψ) > 0, ϕ(e) = o }` of possible states of `e`
conditioned on `ψ` (`main.tex:161`). -/
noncomputable def possibleStates (p : PMF (E → O)) (e : E) (ψ : PartialRealization E O) :
    Finset O := by
  classical
  exact (consistentRealizations p ψ).image fun ϕ ↦ ϕ e

theorem mem_possibleStates_iff {p : PMF (E → O)} {e : E} {ψ : PartialRealization E O} {o : O} :
    o ∈ possibleStates p e ψ ↔ ∃ ϕ ∈ p.support, ψ.Consistent ϕ ∧ ϕ e = o := by
  classical
  simp only [possibleStates, Finset.mem_image, mem_consistentRealizations_iff]
  constructor
  · rintro ⟨ϕ, ⟨hsupp, hcons⟩, rfl⟩
    exact ⟨ϕ, hsupp, hcons, rfl⟩
  · rintro ⟨ϕ, hsupp, hcons, rfl⟩
    exact ⟨ϕ, ⟨hsupp, hcons⟩, rfl⟩

theorem possibleStates_nonempty {p : PMF (E → O)} {e : E} {ψ : PartialRealization E O}
    (h : Realizable p ψ) : (possibleStates p e ψ).Nonempty := by
  classical
  exact (consistentRealizations_nonempty_iff.mpr h).image _

theorem realizable_insert_of_mem_possibleStates {p : PMF (E → O)} {e : E}
    {ψ : PartialRealization E O} {o : O} (ho : o ∈ possibleStates p e ψ) :
    Realizable p (ψ.insert e o) := by
  obtain ⟨ϕ, hsupp, hcons, hϕe⟩ := mem_possibleStates_iff.mp ho
  refine ⟨ϕ, hsupp, ?_⟩
  cases hψe : ψ.toFun e with
  | none => exact (PartialRealization.consistent_insert_iff (Or.inl hψe)).mpr ⟨hcons, hϕe⟩
  | some o' =>
    have hEq : o' = o := (hcons e o' hψe).symm.trans hϕe
    subst hEq
    exact (PartialRealization.consistent_insert_iff (Or.inr hψe)).mpr ⟨hcons, hϕe⟩

/-- The worst-case marginal utility
`Δ_{wc}(e | ψ) = min_{o ∈ O(e, ψ)} (f(ψ ∪ {(e, o)}) - f(ψ))` (`main.tex:160`).
Returns `0` on unrealizable `ψ` where `O(e, ψ) = ∅`. -/
noncomputable def worstCaseMarginal (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (e : E) (ψ : PartialRealization E O) : ℝ := by
  classical
  exact if h : (possibleStates p e ψ).Nonempty then
    ((possibleStates p e ψ).image
      fun o ↦ condExpectedUtility p f (ψ.insert e o) - condExpectedUtility p f ψ).min'
        (h.image _)
  else 0

theorem worstCaseMarginal_le {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {e : E} {ψ : PartialRealization E O} {o : O} (ho : o ∈ possibleStates p e ψ) :
    worstCaseMarginal p f e ψ ≤
      condExpectedUtility p f (ψ.insert e o) - condExpectedUtility p f ψ := by
  classical
  have hne : (possibleStates p e ψ).Nonempty := ⟨o, ho⟩
  simp only [worstCaseMarginal, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ho)

theorem exists_eq_worstCaseMarginal {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {e : E} {ψ : PartialRealization E O} (h : Realizable p ψ) :
    ∃ o ∈ possibleStates p e ψ,
      worstCaseMarginal p f e ψ =
        condExpectedUtility p f (ψ.insert e o) - condExpectedUtility p f ψ := by
  classical
  have hne : (possibleStates p e ψ).Nonempty := possibleStates_nonempty h
  have hmem := Finset.min'_mem
    ((possibleStates p e ψ).image
      fun o ↦ condExpectedUtility p f (ψ.insert e o) - condExpectedUtility p f ψ)
    (hne.image _)
  obtain ⟨o, ho, hEq⟩ := Finset.mem_image.mp hmem
  refine ⟨o, ho, ?_⟩
  simp only [worstCaseMarginal, hne, ↓reduceDIte, hEq]

theorem le_worstCaseMarginal_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {e : E} {ψ : PartialRealization E O} (h : Realizable p ψ) {x : ℝ} :
    x ≤ worstCaseMarginal p f e ψ ↔
      ∀ o ∈ possibleStates p e ψ,
        x ≤ condExpectedUtility p f (ψ.insert e o) - condExpectedUtility p f ψ := by
  constructor
  · intro hx o ho
    exact hx.trans (worstCaseMarginal_le ho)
  · intro hall
    obtain ⟨o, ho, hEq⟩ := exists_eq_worstCaseMarginal (f := f) (e := e) h
    rw [hEq]
    exact hall o ho

theorem worstCaseMarginal_of_mem_dom {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {e : E} {ψ : PartialRealization E O} (hreal : Realizable p ψ) (he : e ∈ ψ.dom) :
    worstCaseMarginal p f e ψ = 0 := by
  obtain ⟨o₀, ho₀⟩ := PartialRealization.mem_dom_iff_exists.mp he
  obtain ⟨o, ho, hEq⟩ := exists_eq_worstCaseMarginal (f := f) (e := e) hreal
  obtain ⟨ϕ, _, hcons, hϕe⟩ := mem_possibleStates_iff.mp ho
  have hoo₀ : o = o₀ := hϕe.symm.trans (hcons e o₀ ho₀)
  subst hoo₀
  rw [hEq, PartialRealization.insert_eq_self ho₀, sub_self]

/-- **Definition 1 (`def:332`)**: `f` is *worst-case submodular* with respect to `p` if
`Δ_{wc}(e | ψ) ≥ Δ_{wc}(e | ψ')` for all realizable `ψ'` with `ψ ≤ ψ'` and `e ∉ dom(ψ')`. -/
def WorstCaseSubmodular (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ) : Prop :=
  ∀ ⦃ψ ψ' : PartialRealization E O⦄, ψ ≤ ψ' → Realizable p ψ' →
    ∀ e : E, e ∉ ψ'.dom → worstCaseMarginal p f e ψ' ≤ worstCaseMarginal p f e ψ

/-- Characterization of worst-case submodularity. -/
theorem worstCaseSubmodular_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ} :
    WorstCaseSubmodular p f ↔
      ∀ ⦃ψ ψ' : PartialRealization E O⦄, ψ ≤ ψ' → Realizable p ψ' →
        ∀ e : E, e ∉ ψ'.dom → worstCaseMarginal p f e ψ' ≤ worstCaseMarginal p f e ψ := Iff.rfl

/-- Apply worst-case submodularity to `ψ ≤ ψ'` and `e ∉ dom(ψ')`. -/
theorem WorstCaseSubmodular.apply {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hsub : WorstCaseSubmodular p f) {ψ ψ' : PartialRealization E O}
    (hle : ψ ≤ ψ') (hreal' : Realizable p ψ') {e : E} (he' : e ∉ ψ'.dom) :
    worstCaseMarginal p f e ψ' ≤ worstCaseMarginal p f e ψ :=
  hsub hle hreal' e he'

/-- **Definition 1 (`def:11`)**: `f` is *worst-case monotone* with respect to `p` if
`Δ_{wc}(e | ψ) ≥ 0` for every realizable `ψ` and every `e ∉ dom(ψ)`. -/
def WorstCaseMonotone (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ) : Prop :=
  ∀ ⦃ψ : PartialRealization E O⦄, Realizable p ψ →
    ∀ e : E, e ∉ ψ.dom → 0 ≤ worstCaseMarginal p f e ψ

/-- Characterization of worst-case monotonicity. -/
theorem worstCaseMonotone_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ} :
    WorstCaseMonotone p f ↔
      ∀ ⦃ψ : PartialRealization E O⦄, Realizable p ψ →
        ∀ e : E, e ∉ ψ.dom → 0 ≤ worstCaseMarginal p f e ψ := Iff.rfl

/-- **Definition 2 (`main.tex:175-177`)**: `f` is *minimal dependent* with respect to `p` if for
every realizable partial realization `ψ` and every `ϕ ∈ U⁺` consistent with `ψ`,
`f(ψ) = f(dom(ψ), ϕ)`. -/
def MinimalDependent (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ) : Prop :=
  ∀ ⦃ψ : PartialRealization E O⦄, Realizable p ψ →
    ∀ ⦃ϕ : E → O⦄, ϕ ∈ p.support → ψ.Consistent ϕ →
      condExpectedUtility p f ψ = f ψ.dom ϕ

/-- Characterization of minimal dependency. -/
theorem minimalDependent_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ} :
    MinimalDependent p f ↔
      ∀ ⦃ψ : PartialRealization E O⦄, Realizable p ψ →
        ∀ ⦃ϕ : E → O⦄, ϕ ∈ p.support → ψ.Consistent ϕ →
          condExpectedUtility p f ψ = f ψ.dom ϕ := Iff.rfl

/-- Apply minimal dependency to evaluate `condExpectedUtility p f ψ` at a consistent `ϕ ∈ U⁺`. -/
theorem MinimalDependent.apply {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmd : MinimalDependent p f) {ψ : PartialRealization E O} (hreal : Realizable p ψ)
    {ϕ : E → O} (hϕ : ϕ ∈ p.support) (hcons : ψ.Consistent ϕ) :
    condExpectedUtility p f ψ = f ψ.dom ϕ :=
  hmd hreal hϕ hcons

theorem worstCaseMarginal_nonneg_of_monotone {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) {ψ : PartialRealization E O} (hreal : Realizable p ψ)
    (e : E) : 0 ≤ worstCaseMarginal p f e ψ := by
  by_cases he : e ∈ ψ.dom
  · rw [worstCaseMarginal_of_mem_dom hreal he]
  · exact hmono hreal e he

theorem worstCaseMarginal_le_of_le {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    {ψ ψ' : PartialRealization E O} (hle : ψ ≤ ψ') (hreal : Realizable p ψ') (e : E) :
    worstCaseMarginal p f e ψ' ≤ worstCaseMarginal p f e ψ := by
  by_cases he : e ∈ ψ'.dom
  · rw [worstCaseMarginal_of_mem_dom hreal he]
    exact worstCaseMarginal_nonneg_of_monotone hmono (hreal.mono hle) e
  · exact hsub hle hreal e he

theorem condExpectedUtility_le_insert_of_monotone {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} (hmono : WorstCaseMonotone p f)
    {ψ : PartialRealization E O} {e : E} {o : O} (ho : o ∈ possibleStates p e ψ) :
    condExpectedUtility p f ψ ≤ condExpectedUtility p f (ψ.insert e o) := by
  obtain ⟨ϕ, hsupp, hcons, _⟩ := mem_possibleStates_iff.mp ho
  have hreal : Realizable p ψ := ⟨ϕ, hsupp, hcons⟩
  have h0 : 0 ≤ worstCaseMarginal p f e ψ := worstCaseMarginal_nonneg_of_monotone hmono hreal e
  have hle := worstCaseMarginal_le (f := f) ho
  linarith

theorem condExpectedUtility_mono {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) {ψ ψ' : PartialRealization E O}
    (hle : ψ ≤ ψ') (hreal : Realizable p ψ') :
    condExpectedUtility p f ψ ≤ condExpectedUtility p f ψ' := by
  suffices ∀ n : ℕ, ∀ ⦃ψ : PartialRealization E O⦄,
      ψ ≤ ψ' → (ψ'.dom \ ψ.dom).card = n →
      condExpectedUtility p f ψ ≤ condExpectedUtility p f ψ' from
    this (ψ'.dom \ ψ.dom).card hle rfl
  intro n
  induction n with
  | zero =>
    intro ψ hle hcard
    have hdiff : ψ'.dom \ ψ.dom = ∅ := Finset.card_eq_zero.mp hcard
    have hsub : ψ'.dom ⊆ ψ.dom := Finset.sdiff_eq_empty_iff_subset.mp hdiff
    have hdom : ψ.dom = ψ'.dom := Finset.Subset.antisymm (PartialRealization.dom_mono hle) hsub
    rw [PartialRealization.eq_of_le_of_dom_eq hle hdom]
  | succ k ih =>
    intro ψ hle hcard
    have hne : (ψ'.dom \ ψ.dom).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    obtain ⟨he', he_not⟩ := Finset.mem_sdiff.mp he
    obtain ⟨o, ho⟩ := PartialRealization.mem_dom_iff_exists.mp he'
    obtain ⟨ϕ, hsupp, hcons'⟩ := hreal
    have ho_pos : o ∈ possibleStates p e ψ := by
      refine mem_possibleStates_iff.mpr ⟨ϕ, hsupp, hcons'.mono hle, ?_⟩
      exact hcons' e o ho
    have hstep : condExpectedUtility p f ψ ≤ condExpectedUtility p f (ψ.insert e o) :=
      condExpectedUtility_le_insert_of_monotone hmono ho_pos
    have hle1 : ψ.insert e o ≤ ψ' := by
      intro x ox hx
      by_cases hxe : x = e
      · subst hxe
        rw [PartialRealization.insert_toFun_self] at hx
        cases hx
        exact ho
      · rw [PartialRealization.insert_toFun_ne _ hxe] at hx
        exact hle x ox hx
    have hcard1 : (ψ'.dom \ (ψ.insert e o).dom).card = k := by
      rw [PartialRealization.dom_insert, Finset.sdiff_insert]
      have hmem : e ∈ ψ'.dom \ ψ.dom := Finset.mem_sdiff.mpr ⟨he', he_not⟩
      have h := Finset.card_erase_of_mem hmem
      omega
    exact hstep.trans (ih hle1 hcard1)

theorem minimalDependent_iff_eq_on_agree {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ} :
    MinimalDependent p f ↔
      ∀ (S : Finset E), ∀ ϕ₁ ∈ p.support, ∀ ϕ₂ ∈ p.support,
        (∀ e ∈ S, ϕ₁ e = ϕ₂ e) → f S ϕ₁ = f S ϕ₂ := by
  constructor
  · intro hmd S ϕ₁ h₁ ϕ₂ h₂ hagree
    have hreal : Realizable p (PartialRealization.restrict ϕ₁ S) := realizable_restrict h₁ S
    have hcons₁ : (PartialRealization.restrict ϕ₁ S).Consistent ϕ₁ :=
      PartialRealization.consistent_restrict ϕ₁ S
    have hcons₂ : (PartialRealization.restrict ϕ₁ S).Consistent ϕ₂ := by
      rw [PartialRealization.restrict_eq_of_agree hagree]
      exact PartialRealization.consistent_restrict ϕ₂ S
    have hEq₁ := hmd hreal h₁ hcons₁
    have hEq₂ := hmd hreal h₂ hcons₂
    rw [PartialRealization.dom_restrict] at hEq₁ hEq₂
    exact hEq₁.symm.trans hEq₂
  · intro hagree ψ hreal ϕ hsupp hcons
    refine condExpectedUtility_eq_const hreal fun ϕ' hsupp' hcons' ↦ ?_
    refine hagree ψ.dom ϕ' hsupp' ϕ hsupp fun e he ↦ ?_
    obtain ⟨o, ho⟩ := PartialRealization.mem_dom_iff_exists.mp he
    rw [hcons' e o ho, hcons e o ho]

theorem le_of_subset_of_minimalDependent {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) (hmd : MinimalDependent p f)
    {S T : Finset E} (hST : S ⊆ T) {ϕ : E → O} (hϕ : ϕ ∈ p.support) :
    f S ϕ ≤ f T ϕ := by
  have hle : PartialRealization.restrict ϕ S ≤ PartialRealization.restrict ϕ T :=
    PartialRealization.restrict_mono ϕ hST
  have hrealT : Realizable p (PartialRealization.restrict ϕ T) := realizable_restrict hϕ T
  have hrealS : Realizable p (PartialRealization.restrict ϕ S) := realizable_restrict hϕ S
  have h := condExpectedUtility_mono hmono hle hrealT
  rw [hmd hrealS hϕ (PartialRealization.consistent_restrict ϕ S),
    hmd hrealT hϕ (PartialRealization.consistent_restrict ϕ T),
    PartialRealization.dom_restrict, PartialRealization.dom_restrict] at h
  exact h

end ProbabilityAndSubmodularity

end Papers.arxiv_2210_13694
