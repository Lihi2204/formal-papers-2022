module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Plantholt, Hamidreza Habibi,
   Benjamin Mussell, "On f-Derangements and Decomposing Bipartite Graphs into Paths",
   arXiv:2201.02332v1, https://arxiv.org/abs/2201.02332. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.Derangements.Exponential
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Data.Fintype.Perm

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 1: `f`-Derangements, `k`-Max Functions, and Elementary Properties

This module formalizes Section 1 (Introduction, `main.tex:38-63`) of Plantholt, Habibi, and
Mussell, *On f-Derangements and Decomposing Bipartite Graphs into Paths* (`arXiv:2201.02332v1`):

1. **`f`-derangements and standard derangements** (`main.tex:40, 49`):
   `fDerangements`, `permFDerangements`, `numFDerangements`, `fDerangementFraction`, equivalence
   with `derangements α` when `f = id` or when `f` is any permutation `π : Equiv.Perm α`, and
   invariance of `numFDerangements` under independent permutations of the domain and codomain.
2. **`k`-max functions** (`main.tex:49`):
   `fiberFinset`, `IsKMax`, monotonicity in `k`, characterization of `1`-max endofunctions on a
   finite type as bijections, and equality `numFDerangements f = numDerangements (Fintype.card α)`
   for every `1`-max function `f`.
3. **Elementary properties and examples** (`main.tex:59-62`):
   * Constant function `f(i) = c` has zero `f`-derangements (`main.tex:59`).
   * Almost-constant function `f(i₀) = c₂`, `f(i) = c₁` (`i ≠ i₀`, `c₁ ≠ c₂`) forces `g(i₀) = c₁`
     and has exactly `(n - 1)!` `f`-derangements (`main.tex:59`).
   * Balanced two-image function on `n = 2m` elements (`m` mapped to `c₁`, `m` mapped to `c₂`)
     has `m · m · (2m - 2)!` `f`-derangements, fraction `m² / (2m(2m - 1))`, and limit `1 / 4` as
     `m → ∞` (`main.tex:61-62`).
   * Equitable `s`-image split function `equitableSplitFun s m` on `s * (m + 1)` elements, proof
     that its `f`-derangement fraction converges to `((s - 1) / s) ^ s` as `m → ∞` (specializing
     to `(2 / 3) ^ 3` at `s = 3`), and convergence of `((s - 1) / s) ^ s` to `1 / e` as `s → ∞`
     (`main.tex:62`).

## Main declarations

* `Papers.«arxiv-2201.02332».fDerangements`, `Papers.«arxiv-2201.02332».permFDerangements`,
  `Papers.«arxiv-2201.02332».numFDerangements`, `Papers.«arxiv-2201.02332».fDerangementFraction`:
  sets, counts, and proportions of `f`-derangements.
* `Papers.«arxiv-2201.02332».permFDerangements_id`,
  `Papers.«arxiv-2201.02332».numFDerangements_id`,
  `Papers.«arxiv-2201.02332».permFDerangementsEquivDerangements`,
  `Papers.«arxiv-2201.02332».numFDerangements_perm`,
  `Papers.«arxiv-2201.02332».permFDerangementsCongr`,
  `Papers.«arxiv-2201.02332».numFDerangements_comp_perm`: reduction to standard derangements and
  relabeling invariance.
* `Papers.«arxiv-2201.02332».fiberFinset`, `Papers.«arxiv-2201.02332».IsKMax`,
  `Papers.«arxiv-2201.02332».isKMax_one_iff_injective`,
  `Papers.«arxiv-2201.02332».numFDerangements_of_isKMax_one`: `k`-max functions and the `k = 1`
  permutation case.
* `Papers.«arxiv-2201.02332».permFDerangements_const_eq_empty`,
  `Papers.«arxiv-2201.02332».numFDerangements_const`,
  `Papers.«arxiv-2201.02332».apply_eq_of_mem_permFDerangements_update_const`,
  `Papers.«arxiv-2201.02332».numFDerangements_update_const`,
  `Papers.«arxiv-2201.02332».evenSplitFun`,
  `Papers.«arxiv-2201.02332».numFDerangements_evenSplitFun`,
  `Papers.«arxiv-2201.02332».fDerangementFraction_evenSplitFun`,
  `Papers.«arxiv-2201.02332».tendsto_fDerangementFraction_evenSplitFun`,
  `Papers.«arxiv-2201.02332».equitableSplitFun`,
  `Papers.«arxiv-2201.02332».equitableSplitLimit`,
  `Papers.«arxiv-2201.02332».tendsto_fDerangementFraction_equitableSplitFun`,
  `Papers.«arxiv-2201.02332».tendsto_fDerangementFraction_equitableSplitFun_three`,
  `Papers.«arxiv-2201.02332».tendsto_equitableSplitLimit_inv_e`: elementary Section 1 formulas
  and asymptotic limits.

## Source correspondence

* `main.tex` (`arXiv:2201.02332v1`), Abstract (`L38-45`) and
  Section 1 (`L47-63`).

## Formalization notes

None in Section 1.
-/

public section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_2201_02332

/-! ### 1. `f`-Derangements and Equivalence with Standard Derangements -/

section FDerangements

variable {α β : Type*}

/-- For a function `f : α → β`, the set of **`f`-derangements** (as bijections `g : α ≃ β`)
consists of all bijections `g` satisfying `g x ≠ f x` for every `x : α` (`main.tex:40, 49`). -/
@[expose] def fDerangements (f : α → β) : Set (α ≃ β) :=
  {g : α ≃ β | ∀ x : α, g x ≠ f x}

/-- Definitional expansion of `fDerangements`. -/
theorem fDerangements_def (f : α → β) :
    fDerangements f = {g : α ≃ β | ∀ x : α, g x ≠ f x} :=
  rfl

/-- Membership characterization of `fDerangements`. -/
@[simp, grind =]
theorem mem_fDerangements_iff {f : α → β} {g : α ≃ β} :
    g ∈ fDerangements f ↔ ∀ x : α, g x ≠ f x :=
  Iff.rfl

/-- Decidability of membership in `fDerangements f`. -/
instance instDecidablePredMemFDerangements [Fintype α] [DecidableEq β] (f : α → β) :
    DecidablePred (· ∈ fDerangements f) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- For an endofunction `f : α → α`, the set of **`f`-derangements** in `Equiv.Perm α` consists of
all permutations `g : Equiv.Perm α` such that `g x ≠ f x` for all `x : α` (`main.tex:40, 49`). -/
@[expose] def permFDerangements (f : α → α) : Set (Equiv.Perm α) :=
  {g : Equiv.Perm α | ∀ x : α, g x ≠ f x}

/-- Definitional expansion of `permFDerangements`. -/
theorem permFDerangements_def (f : α → α) :
    permFDerangements f = {g : Equiv.Perm α | ∀ x : α, g x ≠ f x} :=
  rfl

/-- Membership characterization of `permFDerangements`. -/
@[simp, grind =]
theorem mem_permFDerangements_iff {f : α → α} {g : Equiv.Perm α} :
    g ∈ permFDerangements f ↔ ∀ x : α, g x ≠ f x :=
  Iff.rfl

/-- Decidability of membership in `permFDerangements f`. -/
instance instDecidablePredMemPermFDerangements [Fintype α] [DecidableEq α] (f : α → α) :
    DecidablePred (· ∈ permFDerangements f) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- The number `D[f]` of `f`-derangements of a finite type `α` (`main.tex:49, 174`). -/
@[expose] def numFDerangements [Fintype α] [DecidableEq α] (f : α → α) : ℕ :=
  Fintype.card (permFDerangements f)

/-- Definitional expansion of `numFDerangements`. -/
theorem numFDerangements_def [Fintype α] [DecidableEq α] (f : α → α) :
    numFDerangements f = Fintype.card (permFDerangements f) :=
  rfl

/-- `numFDerangements f` as the cardinality of a filtered `Finset` of permutations. -/
theorem numFDerangements_eq_card_filter [Fintype α] [DecidableEq α] (f : α → α) :
    numFDerangements f =
      (Finset.univ.filter (fun g : Equiv.Perm α ↦ ∀ x : α, g x ≠ f x)).card := by
  rw [numFDerangements, Fintype.card_ofFinset]
  rfl

/-- Every `f`-derangement is a permutation, so `D[f] ≤ n!`. -/
theorem numFDerangements_le_factorial [Fintype α] [DecidableEq α] (f : α → α) :
    numFDerangements f ≤ (Fintype.card α).factorial := by
  rw [numFDerangements, ← Fintype.card_perm]
  exact Fintype.card_subtype_le _

/-- The fraction `D[f] / n!` of permutations of `α` that are `f`-derangements
(`main.tex:40, 49, 54`). -/
@[expose] noncomputable def fDerangementFraction [Fintype α] [DecidableEq α] (f : α → α) : ℝ :=
  (numFDerangements f : ℝ) / ((Fintype.card α).factorial : ℝ)

/-- Definitional expansion of `fDerangementFraction`. -/
theorem fDerangementFraction_def [Fintype α] [DecidableEq α] (f : α → α) :
    fDerangementFraction f = (numFDerangements f : ℝ) / ((Fintype.card α).factorial : ℝ) :=
  rfl

/-- When `f` is the identity map, `permFDerangements id` is the standard derangement set
`derangements α` (`main.tex:40, 49`). -/
@[simp]
theorem permFDerangements_id : permFDerangements (id : α → α) = derangements α := by
  ext g
  simp [mem_permFDerangements_iff, mem_derangements_iff_fixedPoints_eq_empty,
    Set.eq_empty_iff_forall_notMem, Function.IsFixedPt]

/-- When `f` is the identity map, `numFDerangements id = numDerangements |α|` (`main.tex:49`). -/
@[simp]
theorem numFDerangements_id [Fintype α] [DecidableEq α] :
    numFDerangements (id : α → α) = numDerangements (Fintype.card α) := by
  rw [numFDerangements,
    Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by rw [permFDerangements_id]),
    card_derangements_eq_numDerangements]

/-- When `f` is any permutation `π : Equiv.Perm α`, left-multiplying by `π⁻¹` gives a canonical
equivalence between `permFDerangements ⇑π` and standard `derangements α` (`main.tex:49`). -/
def permFDerangementsEquivDerangements (π : Equiv.Perm α) :
    permFDerangements (⇑π) ≃ derangements α where
  toFun g := ⟨π⁻¹ * g.1, by
    rw [mem_derangements_iff_fixedPoints_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro x hx
    change (π⁻¹ * g.1) x = x at hx
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hx
    exact g.2 x hx⟩
  invFun g := ⟨π * g.1, fun x hx ↦ by
    have hfix : x ∈ Function.fixedPoints g.1 := π.injective hx
    rw [mem_derangements_iff_fixedPoints_eq_empty.mp g.2] at hfix
    exact hfix⟩
  left_inv g := Subtype.ext (mul_inv_cancel_left π g.1)
  right_inv g := Subtype.ext (inv_mul_cancel_left π g.1)

/-- For any permutation `π : Equiv.Perm α`, the number of `π`-derangements equals
`numDerangements (Fintype.card α)` (`main.tex:49`). -/
@[simp]
theorem numFDerangements_perm [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    numFDerangements (⇑π) = numDerangements (Fintype.card α) := by
  rw [numFDerangements, Fintype.card_congr (permFDerangementsEquivDerangements π),
    card_derangements_eq_numDerangements]

/-- Relabeling the domain by `σ` and the codomain by `τ` transports `f`-derangements
bijectively (`main.tex:66`). -/
def permFDerangementsCongr (f : α → α) (σ τ : Equiv.Perm α) :
    permFDerangements (⇑τ ∘ f ∘ ⇑σ) ≃ permFDerangements f where
  toFun g := ⟨τ⁻¹ * g.1 * σ⁻¹, fun x hx ↦ by
    have h := g.2 (σ⁻¹ x)
    apply h
    simp only [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    have hx' := congrArg τ hx
    simpa [Equiv.Perm.mul_apply] using hx'⟩
  invFun g := ⟨τ * g.1 * σ, fun x hx ↦ by
    apply g.2 (σ x)
    apply τ.injective
    simpa [Equiv.Perm.mul_apply, Function.comp_apply] using hx⟩
  left_inv g := by
    ext x
    simp [Equiv.Perm.mul_apply]
  right_inv g := by
    ext x
    simp [Equiv.Perm.mul_apply]

/-- The number of `f`-derangements is invariant under independent permutations of the domain and
codomain (`main.tex:66`). -/
theorem numFDerangements_comp_perm [Fintype α] [DecidableEq α] (f : α → α)
    (σ τ : Equiv.Perm α) :
    numFDerangements (⇑τ ∘ f ∘ ⇑σ) = numFDerangements f :=
  Fintype.card_congr (permFDerangementsCongr f σ τ)

/-- The classic limit theorem cited in `main.tex:49`: as `n → ∞`, the fraction of permutations of
`Fin n` that are standard derangements converges to `1 / e`. -/
theorem tendsto_derangement_fraction_inv_e :
    Tendsto (fun n : ℕ ↦ (numDerangements n : ℝ) / (n.factorial : ℝ))
      atTop (𝓝 (1 / Real.exp 1)) := by
  rw [show (1 : ℝ) / Real.exp 1 = Real.exp (-1) by rw [Real.exp_neg, one_div]]
  exact numDerangements_tendsto_inv_e

end FDerangements

/-! ### 2. `k`-Max Functions -/

section KMax

variable {α β : Type*}

/-- The preimage fiber `f⁻¹({y})` as a `Finset α`. -/
@[expose] def fiberFinset [Fintype α] [DecidableEq β] (f : α → β) (y : β) : Finset α :=
  Finset.univ.filter (fun x : α ↦ f x = y)

/-- Definitional expansion of `fiberFinset`. -/
theorem fiberFinset_def [Fintype α] [DecidableEq β] (f : α → β) (y : β) :
    fiberFinset f y = Finset.univ.filter (fun x : α ↦ f x = y) :=
  rfl

/-- Membership in `fiberFinset f y`. -/
@[simp, grind =]
theorem mem_fiberFinset_iff [Fintype α] [DecidableEq β] {f : α → β} {y : β} {x : α} :
    x ∈ fiberFinset f y ↔ f x = y := by
  simp [fiberFinset]

/-- A function `f : α → β` is a **`k`-max function** if at most `k` elements of `α` map to any
single value `y : β` (`main.tex:49`). -/
@[expose] def IsKMax [Fintype α] [DecidableEq β] (k : ℕ) (f : α → β) : Prop :=
  ∀ y : β, (fiberFinset f y).card ≤ k

/-- Definitional expansion of `IsKMax`. -/
theorem isKMax_def [Fintype α] [DecidableEq β] (k : ℕ) (f : α → β) :
    IsKMax k f = ∀ y : β, (fiberFinset f y).card ≤ k :=
  rfl

/-- Characterization of `IsKMax`. -/
@[simp, grind =]
theorem isKMax_iff [Fintype α] [DecidableEq β] {k : ℕ} {f : α → β} :
    IsKMax k f ↔ ∀ y : β, (fiberFinset f y).card ≤ k :=
  Iff.rfl

/-- Monotonicity of `IsKMax` in the bound `k`. -/
theorem IsKMax.mono [Fintype α] [DecidableEq β] {k k' : ℕ} {f : α → β}
    (hf : IsKMax k f) (hkk' : k ≤ k') : IsKMax k' f :=
  fun y ↦ (hf y).trans hkk'

/-- A function `f : α → β` is `1`-max if and only if it is injective. -/
theorem isKMax_one_iff_injective [Fintype α] [DecidableEq β] {f : α → β} :
    IsKMax 1 f ↔ Function.Injective f := by
  rw [isKMax_iff]
  constructor
  · intro hf x₁ x₂ hfx
    have hmem₁ : x₁ ∈ fiberFinset f (f x₁) := by simp
    have hmem₂ : x₂ ∈ fiberFinset f (f x₁) := by simp [hfx.symm]
    exact Finset.card_le_one.mp (hf (f x₁)) x₁ hmem₁ x₂ hmem₂
  · intro hinj y
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    rw [mem_fiberFinset_iff] at hx₁ hx₂
    exact hinj (hx₁.trans hx₂.symm)

/-- Every `1`-max endofunction `f : α → α` on a finite type `α` is a permutation and therefore has
`numDerangements (Fintype.card α)` `f`-derangements (`main.tex:49`). -/
theorem numFDerangements_of_isKMax_one [Fintype α] [DecidableEq α] {f : α → α}
    (hf : IsKMax 1 f) :
    numFDerangements f = numDerangements (Fintype.card α) := by
  have hinj : Function.Injective f := isKMax_one_iff_injective.mp hf
  let π : Equiv.Perm α := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hπ : (⇑π : α → α) = f := rfl
  rw [← hπ, numFDerangements_perm]

end KMax

/-! ### 3. Elementary Properties and Examples from Section 1 (`main.tex:59-62`) -/

section ElementaryExamples

variable {α : Type*}

/-- If `f` is a constant function `f(i) = c`, then no `f`-derangement exists (`main.tex:59`). -/
theorem permFDerangements_const_eq_empty (c : α) :
    permFDerangements (fun _ : α ↦ c) = ∅ := by
  ext g
  simp only [mem_permFDerangements_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
  exact ⟨g.symm c, g.apply_symm_apply c⟩

/-- For the almost-constant function `f = Function.update (fun _ ↦ c₁) x₀ c₂` with `c₁ ≠ c₂`
(i.e. `f(x₀) = c₂` and `f(x) = c₁` for all `x ≠ x₀`), every `f`-derangement `g` must map `x₀` to
`c₁` (`main.tex:59`). -/
theorem apply_eq_of_mem_permFDerangements_update_const [DecidableEq α] {x₀ c₁ c₂ : α}
    {g : Equiv.Perm α}
    (hg : g ∈ permFDerangements (Function.update (fun _ : α ↦ c₁) x₀ c₂)) :
    g x₀ = c₁ := by
  have hx : g.symm c₁ = x₀ := by
    by_contra hne
    have hval := hg (g.symm c₁)
    rw [Equiv.apply_symm_apply, Function.update_of_ne hne] at hval
    exact hval rfl
  rw [← hx, Equiv.apply_symm_apply]

/-- For a two-valued function `f : α → α` taking values `c₁ ≠ c₂`, a permutation `g` is an
`f`-derangement if and only if `f (g⁻¹ c₁) = c₂` and `f (g⁻¹ c₂) = c₁` (`main.tex:61`). -/
theorem mem_permFDerangements_two_valued_iff {f : α → α} {c₁ c₂ : α}
    (hf : ∀ x : α, f x = c₁ ∨ f x = c₂) (hc : c₁ ≠ c₂) {g : Equiv.Perm α} :
    g ∈ permFDerangements f ↔ f (g.symm c₁) = c₂ ∧ f (g.symm c₂) = c₁ := by
  rw [mem_permFDerangements_iff]
  constructor
  · intro hg
    have h₁ : f (g.symm c₁) ≠ c₁ := by
      have := hg (g.symm c₁)
      rwa [Equiv.apply_symm_apply, ne_comm] at this
    have h₂ : f (g.symm c₂) ≠ c₂ := by
      have := hg (g.symm c₂)
      rwa [Equiv.apply_symm_apply, ne_comm] at this
    exact ⟨(hf (g.symm c₁)).resolve_left h₁, (hf (g.symm c₂)).resolve_right h₂⟩
  · rintro ⟨h₁, h₂⟩ x hgx
    rcases hf x with hx₁ | hx₂
    · have hxeq : x = g.symm c₁ := by rw [← hx₁, ← hgx, Equiv.symm_apply_apply]
      rw [hxeq, h₁] at hx₁
      exact hc hx₁.symm
    · have hxeq : x = g.symm c₂ := by rw [← hx₂, ← hgx, Equiv.symm_apply_apply]
      rw [hxeq, h₂] at hx₂
      exact hc hx₂

variable [Fintype α] [DecidableEq α]

/-- The number of `f`-derangements of a constant function `f(i) = c` is `0` (`main.tex:59`). -/
@[simp]
theorem numFDerangements_const (c : α) :
    numFDerangements (fun _ : α ↦ c) = 0 := by
  rw [numFDerangements, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ by
    rw [permFDerangements_const_eq_empty c] at hg
    exact hg⟩

/-- Equivalence between `f`-derangements of the almost-constant function
`Function.update (fun _ ↦ c₁) x₀ c₂` (`c₁ ≠ c₂`) and bijections
`{x : α // x ≠ x₀} ≃ {y : α // y ≠ c₁}` (`main.tex:59`). -/
def permFDerangementsUpdateConstEquiv {x₀ c₁ c₂ : α} (hc : c₁ ≠ c₂) :
    permFDerangements (Function.update (fun _ : α ↦ c₁) x₀ c₂) ≃
      ({x : α // x ≠ x₀} ≃ {y : α // y ≠ c₁}) where
  toFun g :=
    have hg0 : g.1 x₀ = c₁ := apply_eq_of_mem_permFDerangements_update_const g.2
    { toFun := fun x ↦ ⟨g.1 x.1, fun hy ↦ x.2 (g.1.injective (hy.trans hg0.symm))⟩
      invFun := fun y ↦ ⟨g.1.symm y.1, fun hx ↦ y.2 (by
        calc y.1 = g.1 (g.1.symm y.1) := (g.1.apply_symm_apply y.1).symm
          _ = g.1 x₀ := by rw [hx]
          _ = c₁ := hg0)⟩
      left_inv := fun x ↦ Subtype.ext (g.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (g.1.apply_symm_apply y.1) }
  invFun e :=
    ⟨{ toFun := fun x ↦ if hx : x = x₀ then c₁ else (e ⟨x, hx⟩).1
       invFun := fun y ↦ if hy : y = c₁ then x₀ else (e.symm ⟨y, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x = x₀
         · subst hx; simp
         · simp [hx, (e ⟨x, hx⟩).2]
       right_inv := fun y ↦ by
         by_cases hy : y = c₁
         · subst hy; simp
         · simp [hy, (e.symm ⟨y, hy⟩).2] },
     fun x ↦ by
       by_cases hx : x = x₀
       · subst hx; simp [hc]
       · simp [hx, (e ⟨x, hx⟩).2]⟩
  left_inv g := by
    have hg0 : g.1 x₀ = c₁ := apply_eq_of_mem_permFDerangements_update_const g.2
    ext x
    by_cases hx : x = x₀
    · subst hx; simp [hg0]
    · simp [hx]
  right_inv e := by
    ext x
    simp [x.2]

private lemma card_subtype_ne (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  let e : {x : α // x ≠ a} ≃ ({a}ᶜ : Finset α) :=
    { toFun := fun x ↦ ⟨x.1, by simp [x.2]⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        simp only [Finset.mem_compl, Finset.mem_singleton] at hx
        exact hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl, Finset.card_singleton]

/-- If `f(x₀) = c₂` and `f(x) = c₁` for all `x ≠ x₀` with `c₁ ≠ c₂`, then there are exactly
`(|α| - 1)!` `f`-derangements (`main.tex:59`). -/
theorem numFDerangements_update_const {x₀ c₁ c₂ : α} (hc : c₁ ≠ c₂) :
    numFDerangements (Function.update (fun _ : α ↦ c₁) x₀ c₂) =
      (Fintype.card α - 1).factorial := by
  rw [numFDerangements, Fintype.card_congr (permFDerangementsUpdateConstEquiv hc)]
  have hcard₁ : Fintype.card {x : α // x ≠ x₀} = Fintype.card α - 1 := card_subtype_ne x₀
  have hcard₂ : Fintype.card {y : α // y ≠ c₁} = Fintype.card α - 1 := card_subtype_ne c₁
  let e₁ : {x : α // x ≠ x₀} ≃ Fin (Fintype.card α - 1) :=
    Fintype.equivFinOfCardEq hcard₁
  let e₂ : {y : α // y ≠ c₁} ≃ Fin (Fintype.card α - 1) :=
    Fintype.equivFinOfCardEq hcard₂
  rw [Fintype.card_congr (Equiv.equivCongr e₁ e₂), Fintype.card_perm, Fintype.card_fin]

/-- The even-split function on `Fin (2 * (m + 1))` mapping the first `m + 1` elements to `0` and
the remaining `m + 1` elements to `1` (`main.tex:61`). -/
@[expose] def evenSplitFun (m : ℕ) (i : Fin (2 * (m + 1))) : Fin (2 * (m + 1)) :=
  if i.1 < m + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩

private lemma card_subtype_ne_pair {a b : α} (hab : a ≠ b) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b} = Fintype.card α - 2 := by
  let hEq : {x : α // x ≠ a ∧ x ≠ b} ≃ ({a, b}ᶜ : Finset α) :=
    { toFun := fun x ↦ ⟨x.1, by simp [x.2.1, x.2.2]⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hEq, Fintype.card_coe, Finset.card_compl, Finset.card_pair hab]

private def pairPerm {c₁ c₂ : α} (u v : α) : Equiv.Perm α :=
  Equiv.swap (Equiv.swap c₁ u c₂) v * Equiv.swap c₁ u

omit [Fintype α] in
private lemma pairPerm_apply_left {c₁ c₂ u v : α} (hc : c₁ ≠ c₂) (huv : u ≠ v) :
    pairPerm (c₁ := c₁) (c₂ := c₂) u v c₁ = u := by
  dsimp [pairPerm]
  rw [Equiv.swap_apply_left]
  have hne : u ≠ Equiv.swap c₁ u c₂ := by
    intro hEq
    apply hc
    exact (Equiv.swap c₁ u).injective ((Equiv.swap_apply_left c₁ u).trans hEq)
  exact Equiv.swap_apply_of_ne_of_ne hne huv

omit [Fintype α] in
private lemma pairPerm_apply_right (c₁ c₂ u v : α) :
    pairPerm (c₁ := c₁) (c₂ := c₂) u v c₂ = v := by
  dsimp [pairPerm]
  rw [Equiv.swap_apply_left]

/-- Equivalence between `f`-derangements of a two-valued function `f` (taking distinct values
`c₁, c₂`) and `{x : α // f x = c₂} × {x : α // f x = c₁} × Equiv.Perm {y : α // y ≠ c₁ ∧ y ≠ c₂}`
(`main.tex:61`). -/
def permFDerangementsTwoValuedEquiv {f : α → α} {c₁ c₂ : α}
    (hf : ∀ x : α, f x = c₁ ∨ f x = c₂) (hc : c₁ ≠ c₂) :
    permFDerangements f ≃
      {x : α // f x = c₂} × {x : α // f x = c₁} ×
        Equiv.Perm {y : α // y ≠ c₁ ∧ y ≠ c₂} := by
  have hmem : ∀ g : Equiv.Perm α,
      g ∈ permFDerangements f ↔ g.symm c₁ ∈ {x : α | f x = c₂} ∧ g.symm c₂ ∈ {x : α | f x = c₁} :=
    fun g ↦ mem_permFDerangements_two_valued_iff hf hc
  let eInv : permFDerangements f ≃
      {h : Equiv.Perm α // h c₁ ∈ {x : α | f x = c₂} ∧ h c₂ ∈ {x : α | f x = c₁}} :=
    { toFun := fun g ↦ ⟨g.1.symm, (hmem g.1).mp g.2⟩
      invFun := fun h ↦ ⟨h.1.symm, (hmem h.1.symm).mpr h.2⟩
      left_inv := fun g ↦ Subtype.ext rfl
      right_inv := fun h ↦ Subtype.ext rfl }
  have hFix₁ : ∀ (h : {h : Equiv.Perm α // h c₁ ∈ {x : α | f x = c₂} ∧ h c₂ ∈ {x : α | f x = c₁}}),
      ((pairPerm (c₁ := c₁) (c₂ := c₂) (h.1 c₁) (h.1 c₂))⁻¹ * h.1) c₁ = c₁ := by
    intro h
    have huv : h.1 c₁ ≠ h.1 c₂ := fun hEq ↦ hc (h.1.injective hEq)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, pairPerm_apply_left hc huv]
  have hFix₂ : ∀ (h : {h : Equiv.Perm α // h c₁ ∈ {x : α | f x = c₂} ∧ h c₂ ∈ {x : α | f x = c₁}}),
      ((pairPerm (c₁ := c₁) (c₂ := c₂) (h.1 c₁) (h.1 c₂))⁻¹ * h.1) c₂ = c₂ := by
    intro h
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, pairPerm_apply_right]
  let restrictPerm :
      (h : {h : Equiv.Perm α // h c₁ ∈ {x : α | f x = c₂} ∧ h c₂ ∈ {x : α | f x = c₁}}) →
        Equiv.Perm {y : α // y ≠ c₁ ∧ y ≠ c₂} := fun h ↦
    let k : Equiv.Perm α := (pairPerm (c₁ := c₁) (c₂ := c₂) (h.1 c₁) (h.1 c₂))⁻¹ * h.1
    have hk₁ : k c₁ = c₁ := hFix₁ h
    have hk₂ : k c₂ = c₂ := hFix₂ h
    { toFun := fun y ↦ ⟨k y.1,
        fun hy₁ ↦ y.2.1 (k.injective (hy₁.trans hk₁.symm)),
        fun hy₂ ↦ y.2.2 (k.injective (hy₂.trans hk₂.symm))⟩
      invFun := fun y ↦ ⟨k.symm y.1,
        fun hy₁ ↦ y.2.1 (by
          calc y.1 = k (k.symm y.1) := (k.apply_symm_apply y.1).symm
            _ = k c₁ := by rw [hy₁]
            _ = c₁ := hk₁),
        fun hy₂ ↦ y.2.2 (by
          calc y.1 = k (k.symm y.1) := (k.apply_symm_apply y.1).symm
            _ = k c₂ := by rw [hy₂]
            _ = c₂ := hk₂)⟩
      left_inv := fun y ↦ Subtype.ext (k.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (k.apply_symm_apply y.1) }
  refine eInv.trans
    { toFun := fun h ↦ ⟨⟨h.1 c₁, h.2.1⟩, ⟨h.1 c₂, h.2.2⟩, restrictPerm h⟩
      invFun := fun ⟨u, v, k₀⟩ ↦
        have huv : u.1 ≠ v.1 := fun hEq ↦ hc (v.2.symm.trans (hEq ▸ u.2))
        let k : Equiv.Perm α := Equiv.Perm.ofSubtype k₀
        have hk₁ : k c₁ = c₁ := Equiv.Perm.ofSubtype_apply_of_not_mem k₀ (fun h ↦ h.1 rfl)
        have hk₂ : k c₂ = c₂ := Equiv.Perm.ofSubtype_apply_of_not_mem k₀ (fun h ↦ h.2 rfl)
        ⟨pairPerm (c₁ := c₁) (c₂ := c₂) u.1 v.1 * k,
          by
            rw [Set.mem_ofPred_eq, Equiv.Perm.mul_apply, hk₁, pairPerm_apply_left hc huv]
            exact u.2,
          by
            rw [Set.mem_ofPred_eq, Equiv.Perm.mul_apply, hk₂, pairPerm_apply_right]
            exact v.2⟩
      left_inv := fun h ↦ by
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hx₁ : x = c₁
        · rw [hx₁, Equiv.Perm.ofSubtype_apply_of_not_mem (restrictPerm h) (fun hp ↦ hp.1 rfl),
            pairPerm_apply_left hc (fun hEq ↦ hc (h.1.injective hEq))]
        · by_cases hx₂ : x = c₂
          · rw [hx₂, Equiv.Perm.ofSubtype_apply_of_not_mem (restrictPerm h) (fun hp ↦ hp.2 rfl),
              pairPerm_apply_right]
          · have hmem' : x ∈ {y : α | y ≠ c₁ ∧ y ≠ c₂} := ⟨hx₁, hx₂⟩
            change (pairPerm (c₁ := c₁) (c₂ := c₂) (h.1 c₁) (h.1 c₂))
              (Equiv.Perm.ofSubtype (restrictPerm h)
                (⟨x, hmem'⟩ : {y : α // y ≠ c₁ ∧ y ≠ c₂}).1) = h.1 x
            rw [Equiv.Perm.ofSubtype_apply_of_mem (restrictPerm h) hmem']
            exact Equiv.apply_symm_apply _ (h.1 x)
      right_inv := fun ⟨u, v, k₀⟩ ↦ by
        have huv : u.1 ≠ v.1 := fun hEq ↦ hc (v.2.symm.trans (hEq ▸ u.2))
        have hk₁ : Equiv.Perm.ofSubtype k₀ c₁ = c₁ :=
          Equiv.Perm.ofSubtype_apply_of_not_mem k₀ (fun h ↦ h.1 rfl)
        have hk₂ : Equiv.Perm.ofSubtype k₀ c₂ = c₂ :=
          Equiv.Perm.ofSubtype_apply_of_not_mem k₀ (fun h ↦ h.2 rfl)
        have hu : (pairPerm (c₁ := c₁) (c₂ := c₂) u.1 v.1 * Equiv.Perm.ofSubtype k₀) c₁ = u.1 := by
          rw [Equiv.Perm.mul_apply, hk₁, pairPerm_apply_left hc huv]
        have hv : (pairPerm (c₁ := c₁) (c₂ := c₂) u.1 v.1 * Equiv.Perm.ofSubtype k₀) c₂ = v.1 := by
          rw [Equiv.Perm.mul_apply, hk₂, pairPerm_apply_right]
        refine Prod.ext (Subtype.ext hu) (Prod.ext (Subtype.ext hv) ?_)
        ext y
        change (((pairPerm (c₁ := c₁) (c₂ := c₂)
            ((pairPerm (c₁ := c₁) (c₂ := c₂) u.1 v.1 * Equiv.Perm.ofSubtype k₀) c₁)
            ((pairPerm (c₁ := c₁) (c₂ := c₂) u.1 v.1 * Equiv.Perm.ofSubtype k₀) c₂))⁻¹ *
            (pairPerm (c₁ := c₁) (c₂ := c₂) u.1 v.1 * Equiv.Perm.ofSubtype k₀)) y.1) = (k₀ y).1
        rw [hu, hv, inv_mul_cancel_left, Equiv.Perm.ofSubtype_apply_coe] }

/-- For any two-valued function `f : α → α` taking values `c₁ ≠ c₂`, the number of
`f`-derangements is `|f⁻¹(c₁)| · |f⁻¹(c₂)| · (|α| - 2)!` (`main.tex:61`). -/
theorem numFDerangements_two_valued {f : α → α} {c₁ c₂ : α}
    (hf : ∀ x : α, f x = c₁ ∨ f x = c₂) (hc : c₁ ≠ c₂) :
    numFDerangements f =
      (fiberFinset f c₁).card * (fiberFinset f c₂).card * (Fintype.card α - 2).factorial := by
  rw [numFDerangements, Fintype.card_congr (permFDerangementsTwoValuedEquiv hf hc),
    Fintype.card_prod, Fintype.card_prod]
  have hc₁ : Fintype.card {x : α // f x = c₁} = (fiberFinset f c₁).card := by
    rw [← Fintype.card_coe (fiberFinset f c₁)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_fiberFinset_iff.symm)
  have hc₂ : Fintype.card {x : α // f x = c₂} = (fiberFinset f c₂).card := by
    rw [← Fintype.card_coe (fiberFinset f c₂)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_fiberFinset_iff.symm)
  have hrem : Fintype.card (Equiv.Perm {y : α // y ≠ c₁ ∧ y ≠ c₂}) =
      (Fintype.card α - 2).factorial := by
    rw [Fintype.card_perm, card_subtype_ne_pair hc]
  rw [hc₁, hc₂, hrem]
  ring

/-- For the even-split function `evenSplitFun m` on `2(m + 1)` elements (`m + 1` mapped to `0` and
`m + 1` mapped to `1`), the number of `f`-derangements is `(m + 1) · (m + 1) · (2m)!`
(`main.tex:61`). -/
theorem numFDerangements_evenSplitFun (m : ℕ) :
    numFDerangements (evenSplitFun m) = (m + 1) * (m + 1) * (2 * m).factorial := by
  let c₁ : Fin (2 * (m + 1)) := ⟨0, by omega⟩
  let c₂ : Fin (2 * (m + 1)) := ⟨1, by omega⟩
  have hf : ∀ x : Fin (2 * (m + 1)), evenSplitFun m x = c₁ ∨ evenSplitFun m x = c₂ := by
    intro x
    dsimp [evenSplitFun]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hc : c₁ ≠ c₂ := fun h ↦ by
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  rw [numFDerangements_two_valued hf hc, Fintype.card_fin,
    show 2 * (m + 1) - 2 = 2 * m by omega]
  have hfib₁ : (fiberFinset (evenSplitFun m) c₁).card = m + 1 := by
    have hEq : fiberFinset (evenSplitFun m) c₁ =
        Finset.univ.map ⟨Fin.castLE (by omega : m + 1 ≤ 2 * (m + 1)),
          Fin.castLE_injective _⟩ := by
      ext x
      simp only [mem_fiberFinset_iff, evenSplitFun, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hlt : x.1 < m + 1 := by
          by_contra hge
          simp [hge] at hx
          exact hc hx.symm
        exact ⟨⟨x.1, hlt⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩
        simp [hj, c₁]
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hfib₂ : (fiberFinset (evenSplitFun m) c₂).card = m + 1 := by
    have hCompl : fiberFinset (evenSplitFun m) c₂ = (fiberFinset (evenSplitFun m) c₁)ᶜ := by
      ext x
      simp only [Finset.mem_compl, mem_fiberFinset_iff]
      rcases hf x with h₁ | h₂
      · simp [h₁, hc]
      · simp [h₂, hc.symm]
    rw [hCompl, Finset.card_compl, Fintype.card_fin, hfib₁]
    omega
  rw [hfib₁, hfib₂]

/-- The fraction of permutations that are `evenSplitFun m`-derangements equals
`(m + 1)² / ((2(m + 1)) · (2(m + 1) - 1))` (`main.tex:61-62`). -/
theorem fDerangementFraction_evenSplitFun (m : ℕ) :
    fDerangementFraction (evenSplitFun m) =
      ((m + 1 : ℝ) * (m + 1 : ℝ)) /
        ((2 * (m + 1 : ℝ)) * (2 * (m + 1 : ℝ) - 1)) := by
  rw [fDerangementFraction, numFDerangements_evenSplitFun, Fintype.card_fin]
  have hfact : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ (2 * m), mul_assoc]
  rw [hfact]
  push_cast
  have hpos : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  rw [show (2 * (m + 1 : ℝ)) * (2 * (m + 1 : ℝ) - 1) =
      ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) by ring]
  exact mul_div_mul_right ((m + 1 : ℝ) * (m + 1 : ℝ))
    ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) hpos

/-- As `m → ∞`, the fraction of permutations that are `evenSplitFun m`-derangements converges to
`1 / 4` (`main.tex:62`). -/
theorem tendsto_fDerangementFraction_evenSplitFun :
    Tendsto (fun m : ℕ ↦ fDerangementFraction (evenSplitFun m)) atTop (𝓝 (1 / 4 : ℝ)) := by
  have hEq : (fun m : ℕ ↦ fDerangementFraction (evenSplitFun m)) =
      fun m : ℕ ↦ (1 : ℝ) / (2 * (2 - 1 / ((m : ℝ) + 1))) := by
    ext m
    rw [fDerangementFraction_evenSplitFun]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hden : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    field_simp
  rw [hEq, show (1 / 4 : ℝ) = 1 / (2 * (2 - 0)) by norm_num]
  refine Tendsto.div tendsto_const_nhds ?_ (by norm_num)
  refine Tendsto.mul tendsto_const_nhds (Tendsto.sub tendsto_const_nhds ?_)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The equitable `s`-image split function on `s * (m + 1)` elements, partitioning the domain into
`s` equal blocks of size `m + 1` mapped to `0, 1, ..., s - 1` (`main.tex:62`). -/
def equitableSplitFun (s m : ℕ) (i : Fin (s * (m + 1))) : Fin (s * (m + 1)) :=
  ⟨i.1 / (m + 1), by
    have hdiv : i.1 / (m + 1) < s := Nat.div_lt_of_lt_mul (by linarith [i.2])
    exact lt_of_lt_of_le hdiv (Nat.le_mul_of_pos_right s (Nat.succ_pos m))⟩

/-- Evaluation of `equitableSplitFun` on coordinates. -/
theorem equitableSplitFun_val (s m : ℕ) (i : Fin (s * (m + 1))) :
    (equitableSplitFun s m i).1 = i.1 / (m + 1) := by
  rfl

/-- Every target value `j < s` has fiber size `m + 1` under `equitableSplitFun s m`. -/
theorem card_fiberFinset_equitableSplitFun {s m : ℕ} (j : Fin s) :
    (fiberFinset (equitableSplitFun s m)
      ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right s (Nat.succ_pos m))⟩).card = m + 1 := by
  let f : Fin (m + 1) → Fin (s * (m + 1)) := fun r ↦ ⟨j.1 * (m + 1) + r.1, by nlinarith [j.2, r.2]⟩
  have hfInj : Function.Injective f := fun r₁ r₂ h ↦ by
    ext; have := congrArg Fin.val h; dsimp [f] at this; omega
  have hEq :
      fiberFinset (equitableSplitFun s m)
        ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right s (Nat.succ_pos m))⟩ =
      Finset.univ.image f := by
    ext x
    simp only [mem_fiberFinset_iff, Fin.ext_iff, equitableSplitFun_val, Finset.mem_image,
      Finset.mem_univ, true_and, f]
    constructor
    · intro hx
      refine ⟨⟨x.1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, ?_⟩
      have hdiv := Nat.div_add_mod x.1 (m + 1)
      rw [hx] at hdiv
      dsimp
      linarith
    · rintro ⟨r, hr⟩
      rw [← hr, mul_comm, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt r.2, add_zero]
  rw [hEq, Finset.card_image_of_injective _ hfInj, Finset.card_univ, Fintype.card_fin]

private lemma card_block_equitableSplit (s m : ℕ) {k : ℕ} (hk : k < s) :
    (Finset.univ.filter (fun x : Fin (s * (m + 1)) ↦ x.1 / (m + 1) = k)).card = m + 1 := by
  have hEq :
      Finset.univ.filter (fun x : Fin (s * (m + 1)) ↦ x.1 / (m + 1) = k) =
      fiberFinset (equitableSplitFun s m)
        ⟨k, lt_of_lt_of_le hk (Nat.le_mul_of_pos_right s (Nat.succ_pos m))⟩ := by
    ext x
    simp [mem_fiberFinset_iff, Fin.ext_iff, equitableSplitFun_val]
  rw [hEq]
  exact card_fiberFinset_equitableSplitFun ⟨k, hk⟩

private lemma mem_permFDerangements_equitableSplitFun_iff {s m : ℕ}
    {g : Equiv.Perm (Fin (s * (m + 1)))} :
    g ∈ permFDerangements (equitableSplitFun s m) ↔
      ∀ j : Fin s,
        (g.symm ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right s (Nat.succ_pos m))⟩).1 /
          (m + 1) ≠ j.1 := by
  rw [mem_permFDerangements_iff]
  constructor
  · intro hg j hEq
    let y : Fin (s * (m + 1)) :=
      ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right s (Nat.succ_pos m))⟩
    apply hg (g.symm y)
    rw [Equiv.apply_symm_apply]
    ext
    simpa [y, equitableSplitFun_val] using hEq.symm
  · intro h x hgx
    have hdiv : x.1 / (m + 1) < s := Nat.div_lt_of_lt_mul (by linarith [x.2])
    let j : Fin s := ⟨x.1 / (m + 1), hdiv⟩
    have hy : equitableSplitFun s m x =
        ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right s (Nat.succ_pos m))⟩ := by
      ext; rfl
    have hsymm : g.symm ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right s (Nat.succ_pos m))⟩ =
        x := by
      rw [← hy, ← hgx, Equiv.symm_apply_apply]
    exact h j (by rw [hsymm])

private abbrev ValidEquitableEmb (s m k : ℕ) :=
  {e : Fin k ↪ Fin (s * (m + 1)) // ∀ j : Fin k, (e j).1 / (m + 1) ≠ j.1}

private lemma numFDerangements_equitableSplitFun_eq_mul_factorial (s m : ℕ) :
    numFDerangements (equitableSplitFun s m) =
      Fintype.card (ValidEquitableEmb s m s) * (s * (m + 1) - s).factorial := by
  classical
  let N : ℕ := s * (m + 1)
  have hsN : s ≤ N := Nat.le_mul_of_pos_right s (Nat.succ_pos m)
  let decomp :
      permFDerangements (equitableSplitFun s m) ≃
        Σ e : ValidEquitableEmb s m s,
          ({y : Fin N // s ≤ y.1} ≃ {x : Fin N // x ∉ Set.range e.1}) :=
    { toFun := fun g ↦
        let eFun : Fin s → Fin N := fun j ↦ g.1.symm ⟨j.1, lt_of_lt_of_le j.2 hsN⟩
        have heInj : Function.Injective eFun := fun j₁ j₂ h ↦ by
          ext; have := congrArg Fin.val (g.1.symm.injective h); simpa using this
        let e : ValidEquitableEmb s m s :=
          ⟨⟨eFun, heInj⟩, mem_permFDerangements_equitableSplitFun_iff.mp g.2⟩
        let restEquiv : {y : Fin N // s ≤ y.1} ≃ {x : Fin N // x ∉ Set.range e.1} :=
          { toFun := fun y ↦ ⟨g.1.symm y.1, by
              rintro ⟨j, hj⟩
              have hEq := g.1.symm.injective hj
              have hval := congrArg Fin.val hEq
              dsimp at hval
              omega⟩
            invFun := fun x ↦ ⟨g.1 x.1, by
              by_contra hlt
              push Not at hlt
              apply x.2
              refine ⟨⟨(g.1 x.1).1, hlt⟩, ?_⟩
              change g.1.symm (g.1 x.1) = x.1
              exact Equiv.symm_apply_apply _ _⟩
            left_inv := fun y ↦ Subtype.ext (Equiv.apply_symm_apply _ _)
            right_inv := fun x ↦ Subtype.ext (Equiv.symm_apply_apply _ _) }
        ⟨e, restEquiv⟩
      invFun := fun ⟨e, restEquiv⟩ ↦
        let invMap : Fin N → Fin N := fun y ↦
          if hy : y.1 < s then e.1 ⟨y.1, hy⟩ else (restEquiv ⟨y, by omega⟩).1
        have hInj : Function.Injective invMap := by
          intro y₁ y₂ h
          dsimp only [invMap] at h
          split_ifs at h with h₁ h₂ h₂
          · exact Fin.ext (congrArg (Fin.val : Fin s → ℕ) (e.1.injective h))
          · exact absurd ⟨⟨y₁.1, h₁⟩, h⟩ (restEquiv ⟨y₂, by omega⟩).2
          · exact absurd ⟨⟨y₂.1, h₂⟩, h.symm⟩ (restEquiv ⟨y₁, by omega⟩).2
          · exact congrArg Subtype.val (restEquiv.injective (Subtype.ext h))
        let gSymm : Equiv.Perm (Fin N) :=
          Equiv.ofBijective invMap (Finite.injective_iff_bijective.mp hInj)
        ⟨gSymm.symm, mem_permFDerangements_equitableSplitFun_iff.mpr fun j ↦ by
          change (invMap ⟨j.1, lt_of_lt_of_le j.2 hsN⟩).1 / (m + 1) ≠ j.1
          simp only [invMap, j.2, ↓reduceDIte]
          exact e.2 j⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        apply Equiv.symm_bijective.injective
        apply Equiv.ext
        intro y
        change (if hy : y.1 < s then g.1.symm ⟨y.1, lt_of_lt_of_le hy hsN⟩ else g.1.symm y) =
          g.1.symm y
        split_ifs <;> rfl
      right_inv := fun ⟨e, restEquiv⟩ ↦ by
        have hheq : ∀ (e' : ValidEquitableEmb s m s) (he : e' = e)
            (ψ : {y : Fin N // s ≤ y.1} ≃ {x : Fin N // x ∉ Set.range e'.1}),
            (∀ y, (ψ y).1 = (restEquiv y).1) → HEq ψ restEquiv := by
          rintro _ rfl ψ hψ
          exact heq_of_eq (Equiv.ext fun y ↦ Subtype.ext (hψ y))
        refine Sigma.ext ?_ (hheq _ ?_ _ fun y ↦ ?_)
        · apply Subtype.ext; apply DFunLike.ext; intro j
          change (if hy : j.1 < s then e.1 ⟨j.1, hy⟩ else _) = e.1 j
          simp [j.2]
        · apply Subtype.ext; apply DFunLike.ext; intro j
          change (if hy : j.1 < s then e.1 ⟨j.1, hy⟩ else _) = e.1 j
          simp [j.2]
        · change (if hy : y.1.1 < s then e.1 ⟨y.1.1, hy⟩ else (restEquiv ⟨y.1, by omega⟩).1) =
            (restEquiv y).1
          have hnot : ¬ y.1.1 < s := by omega
          simp [hnot] }
  rw [numFDerangements_def, Fintype.card_congr decomp, Fintype.card_sigma]
  have hcardY : Fintype.card {y : Fin N // s ≤ y.1} = N - s := by
    let fY : Fin (N - s) → Fin N := fun i ↦ ⟨s + i.1, by omega⟩
    have hfY : Function.Injective fY := fun a b h ↦ by
      ext; have := congrArg Fin.val h; dsimp [fY] at this; omega
    have hEq : (Finset.univ.filter (fun y : Fin N ↦ s ≤ y.1)) = Finset.univ.image fY := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fY, Fin.ext_iff]
      constructor
      · intro hy; exact ⟨⟨y.1 - s, by omega⟩, by dsimp; omega⟩
      · rintro ⟨i, hi⟩; omega
    rw [Fintype.card_subtype, hEq, Finset.card_image_of_injective _ hfY, Finset.card_univ,
      Fintype.card_fin]
  have hcardFib : ∀ e : ValidEquitableEmb s m s,
      Fintype.card ({y : Fin N // s ≤ y.1} ≃ {x : Fin N // x ∉ Set.range e.1}) =
        (N - s).factorial := by
    intro e
    have hcardX : Fintype.card {x : Fin N // x ∉ Set.range e.1} = N - s := by
      have hEq : (Finset.univ.filter (fun x : Fin N ↦ x ∉ Set.range e.1)) =
          (Finset.univ.image e.1)ᶜ := by
        ext x
        simp [Finset.mem_compl, Finset.mem_image, Set.mem_range]
      rw [Fintype.card_subtype, hEq, Finset.card_compl,
        Finset.card_image_of_injective _ e.1.injective, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have hEquiv : {y : Fin N // s ≤ y.1} ≃ {x : Fin N // x ∉ Set.range e.1} :=
      Fintype.equivOfCardEq (hcardY.trans hcardX.symm)
    rw [Fintype.card_congr (Equiv.equivCongr hEquiv (Equiv.refl _)), Fintype.card_perm, hcardX]
  simp only [hcardFib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rfl

private lemma card_validEquitableEmb_bounds (s m : ℕ) :
    ∀ k : ℕ, k ≤ s →
      (∏ j ∈ Finset.range k, ((s - 1) * (m + 1) - j)) ≤
          Fintype.card (ValidEquitableEmb s m k) ∧
        Fintype.card (ValidEquitableEmb s m k) ≤ ((s - 1) * (m + 1)) ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    have hcard : Fintype.card (ValidEquitableEmb s m 0) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun j ↦ Fin.elim0 j⟩, fun e ↦ ?_⟩
      apply Subtype.ext; ext j; exact Fin.elim0 j
    simp [hcard]
  | succ k ih =>
    intro hks
    have hk : k < s := by omega
    obtain ⟨hLo, hHi⟩ := ih (by omega)
    let N : ℕ := s * (m + 1)
    let stepEquiv :
        ValidEquitableEmb s m (k + 1) ≃
          Σ e₀ : ValidEquitableEmb s m k,
            {x : Fin N // x ∉ Set.range e₀.1 ∧ x.1 / (m + 1) ≠ k} :=
      { toFun := fun e ↦
          let e₀ : ValidEquitableEmb s m k :=
            ⟨⟨fun j ↦ e.1 j.castSucc, fun j₁ j₂ h ↦ Fin.castSucc_inj.mp (e.1.injective h)⟩,
              fun j ↦ e.2 j.castSucc⟩
          ⟨e₀, ⟨e.1 (Fin.last k), ⟨by
              rintro ⟨j, hj⟩
              have hEq := e.1.injective hj
              exact Fin.castSucc_ne_last j hEq,
            e.2 (Fin.last k)⟩⟩⟩
        invFun := fun ⟨e₀, x⟩ ↦
          let f : Fin (k + 1) → Fin N := Fin.snoc e₀.1 x.1
          have hfInj : Function.Injective f := by
            intro a b hab
            cases a using Fin.lastCases with
            | last =>
              cases b using Fin.lastCases with
              | last => rfl
              | cast b' =>
                simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hab
                exact absurd ⟨b', hab.symm⟩ x.2.1
            | cast a' =>
              cases b using Fin.lastCases with
              | last =>
                simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hab
                exact absurd ⟨a', hab⟩ x.2.1
              | cast b' =>
                simp only [f, Fin.snoc_castSucc] at hab
                exact congrArg Fin.castSucc (e₀.1.injective hab)
          ⟨⟨f, hfInj⟩, fun j ↦ by
            cases j using Fin.lastCases with
            | last => simpa [f] using x.2.2
            | cast j' => simpa [f] using e₀.2 j'⟩
        left_inv := fun e ↦ by
          apply Subtype.ext; apply DFunLike.ext; intro j
          cases j using Fin.lastCases with
          | last =>
            dsimp only
            exact Fin.snoc_last (α := fun _ ↦ Fin N) _ _
          | cast j' =>
            dsimp only
            exact Fin.snoc_castSucc (α := fun _ ↦ Fin N) _ _ j'
        right_inv := fun ⟨e₀, x⟩ ↦ by
          have hheq : ∀ (e' : ValidEquitableEmb s m k) (he : e' = e₀)
              (y : {x : Fin N // x ∉ Set.range e'.1 ∧ x.1 / (m + 1) ≠ k}),
              y.1 = x.1 → HEq y x := by
            rintro _ rfl y hy; exact heq_of_eq (Subtype.ext hy)
          refine Sigma.ext ?_ (hheq _ ?_ _ (by
            dsimp only
            exact Fin.snoc_last (α := fun _ ↦ Fin N) _ _))
          · apply Subtype.ext; apply DFunLike.ext; intro j
            dsimp only
            exact Fin.snoc_castSucc (α := fun _ ↦ Fin N) _ _ j
          · apply Subtype.ext; apply DFunLike.ext; intro j
            dsimp only
            exact Fin.snoc_castSucc (α := fun _ ↦ Fin N) _ _ j }
    have hFibBounds : ∀ e₀ : ValidEquitableEmb s m k,
        (s - 1) * (m + 1) - k ≤
            Fintype.card {x : Fin N // x ∉ Set.range e₀.1 ∧ x.1 / (m + 1) ≠ k} ∧
          Fintype.card {x : Fin N // x ∉ Set.range e₀.1 ∧ x.1 / (m + 1) ≠ k} ≤
            (s - 1) * (m + 1) := by
      intro e₀
      let B : Finset (Fin N) := Finset.univ.filter (fun x : Fin N ↦ x.1 / (m + 1) = k)
      let R : Finset (Fin N) := Finset.univ.image e₀.1
      have hB : B.card = m + 1 := card_block_equitableSplit s m hk
      have hR : R.card = k := by
        rw [Finset.card_image_of_injective _ e₀.1.injective, Finset.card_univ, Fintype.card_fin]
      have hEq : Finset.univ.filter (fun x : Fin N ↦ x ∉ Set.range e₀.1 ∧ x.1 / (m + 1) ≠ k) =
          (B ∪ R)ᶜ := by
        ext x
        simp [B, R, Finset.mem_compl, Finset.mem_filter, Finset.mem_image, Set.mem_range,
          and_comm]
      have hsub : (B ∪ R)ᶜ ⊆ Bᶜ := Finset.compl_subset_compl.mpr Finset.subset_union_left
      have hN : N = (s - 1) * (m + 1) + (m + 1) := by
        have hs1 : s = (s - 1) + 1 := by omega
        calc N = ((s - 1) + 1) * (m + 1) := by rw [← hs1]
          _ = (s - 1) * (m + 1) + (m + 1) := by ring
      rw [Fintype.card_subtype, hEq]
      constructor
      · rw [Finset.card_compl, Fintype.card_fin]
        have hunion : (B ∪ R).card ≤ B.card + R.card := Finset.card_union_le B R
        omega
      · calc (B ∪ R)ᶜ.card ≤ Bᶜ.card := Finset.card_le_card hsub
          _ = N - (m + 1) := by rw [Finset.card_compl, Fintype.card_fin, hB]
          _ = (s - 1) * (m + 1) := by omega
    rw [Fintype.card_congr stepEquiv, Fintype.card_sigma]
    constructor
    · calc ∏ j ∈ Finset.range (k + 1), ((s - 1) * (m + 1) - j)
          = (∏ j ∈ Finset.range k, ((s - 1) * (m + 1) - j)) * ((s - 1) * (m + 1) - k) :=
            Finset.prod_range_succ _ k
        _ ≤ Fintype.card (ValidEquitableEmb s m k) * ((s - 1) * (m + 1) - k) :=
            Nat.mul_le_mul_right _ hLo
        _ = ∑ _e₀ : ValidEquitableEmb s m k, ((s - 1) * (m + 1) - k) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ e₀ : ValidEquitableEmb s m k,
              Fintype.card {x : Fin N // x ∉ Set.range e₀.1 ∧ x.1 / (m + 1) ≠ k} :=
            Finset.sum_le_sum fun e₀ _ ↦ (hFibBounds e₀).1
    · calc ∑ e₀ : ValidEquitableEmb s m k,
              Fintype.card {x : Fin N // x ∉ Set.range e₀.1 ∧ x.1 / (m + 1) ≠ k}
          ≤ ∑ _e₀ : ValidEquitableEmb s m k, ((s - 1) * (m + 1)) :=
            Finset.sum_le_sum fun e₀ _ ↦ (hFibBounds e₀).2
        _ = Fintype.card (ValidEquitableEmb s m k) * ((s - 1) * (m + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ((s - 1) * (m + 1)) ^ k * ((s - 1) * (m + 1)) :=
            Nat.mul_le_mul_right _ hHi
        _ = ((s - 1) * (m + 1)) ^ (k + 1) := by ring

private lemma factorial_eq_prod_range_mul (N : ℕ) :
    ∀ k : ℕ, k ≤ N →
      N.factorial = (∏ j ∈ Finset.range k, (N - j)) * (N - k).factorial := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [ih (by omega), Finset.prod_range_succ, mul_assoc]
    congr 1
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    conv_lhs => rw [hsub, Nat.factorial_succ]
    rw [← hsub]

private lemma tendsto_prod_range_const {f : ℕ → ℕ → ℝ} {c : ℝ} :
    ∀ k : ℕ, (∀ j < k, Tendsto (fun m : ℕ ↦ f j m) atTop (𝓝 c)) →
      Tendsto (fun m : ℕ ↦ ∏ j ∈ Finset.range k, f j m) atTop (𝓝 (c ^ k)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hf
    have hprev := ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
    have hlast := hf k (Nat.lt_succ_self k)
    have hmul := hprev.mul hlast
    simpa only [Finset.prod_range_succ, pow_succ] using hmul

/-- The limiting fraction `((s - 1) / s) ^ s` of `f`-derangements for an equitable split of the
domain among `s` distinct target values (`main.tex:62`). -/
@[expose] noncomputable def equitableSplitLimit (s : ℕ) : ℝ :=
  (((s : ℝ) - 1) / (s : ℝ)) ^ s

/-- Definitional expansion of `equitableSplitLimit`. -/
theorem equitableSplitLimit_def (s : ℕ) :
    equitableSplitLimit s = (((s : ℝ) - 1) / (s : ℝ)) ^ s :=
  rfl

/-- For an equitable split among `s = 2` images, `equitableSplitLimit 2 = 1 / 4` (`main.tex:62`). -/
theorem equitableSplitLimit_two : equitableSplitLimit 2 = 1 / 4 := by
  rw [equitableSplitLimit]
  norm_num

/-- For an equitable split among `s = 3` images, `equitableSplitLimit 3 = (2 / 3) ^ 3`
(`main.tex:62`). -/
theorem equitableSplitLimit_three : equitableSplitLimit 3 = (2 / 3 : ℝ) ^ 3 := by
  rw [equitableSplitLimit]
  norm_num

/-- For any fixed `s ≥ 1`, the `f`-derangement fraction of the equitable `s`-image split
`equitableSplitFun s m` on `s * (m + 1)` elements converges to `equitableSplitLimit s`
(`= ((s - 1) / s) ^ s`) as `m → ∞` (`main.tex:62`). -/
theorem tendsto_fDerangementFraction_equitableSplitFun {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun m : ℕ ↦ fDerangementFraction (equitableSplitFun s m))
      atTop (𝓝 (equitableSplitLimit s)) := by
  by_cases hs1 : s = 1
  · subst hs1
    have hconst : (fun m : ℕ ↦ fDerangementFraction (equitableSplitFun 1 m)) =
        fun _ ↦ equitableSplitLimit 1 := by
      ext m
      have hfun : equitableSplitFun 1 m = fun _ : Fin (1 * (m + 1)) ↦ ⟨0, by omega⟩ := by
        ext x
        rw [equitableSplitFun_val]
        exact Nat.div_eq_of_lt (by simpa using x.2)
      rw [fDerangementFraction, hfun, numFDerangements_const, equitableSplitLimit]
      norm_num
    rw [hconst]
    exact tendsto_const_nhds
  · have hs2 : 2 ≤ s := by omega
    have hsPos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    let lo : ℕ → ℝ := fun m ↦
      ∏ j ∈ Finset.range s,
        ((((s - 1 : ℕ) : ℝ) * ((m : ℝ) + 1) - (j : ℝ)) /
          ((s : ℝ) * ((m : ℝ) + 1) - (j : ℝ)))
    let hi : ℕ → ℝ := fun m ↦
      ∏ j ∈ Finset.range s,
        ((((s - 1 : ℕ) : ℝ) * ((m : ℝ) + 1)) /
          ((s : ℝ) * ((m : ℝ) + 1) - (j : ℝ)))
    have hLimFactorLo : ∀ j < s,
        Tendsto (fun m : ℕ ↦
            (((s - 1 : ℕ) : ℝ) * ((m : ℝ) + 1) - (j : ℝ)) /
              ((s : ℝ) * ((m : ℝ) + 1) - (j : ℝ)))
          atTop (𝓝 (((s : ℝ) - 1) / (s : ℝ))) := by
      intro j _
      have hEq :
          (fun m : ℕ ↦
            (((s - 1 : ℕ) : ℝ) * ((m : ℝ) + 1) - (j : ℝ)) /
              ((s : ℝ) * ((m : ℝ) + 1) - (j : ℝ))) =
          fun m : ℕ ↦
            (((s : ℝ) - 1) - (j : ℝ) * (1 / ((m : ℝ) + 1))) /
              ((s : ℝ) - (j : ℝ) * (1 / ((m : ℝ) + 1))) := by
        ext m
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have hsCast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub hs, Nat.cast_one]
        rw [hsCast]
        field_simp
      rw [hEq, show ((s : ℝ) - 1) / (s : ℝ) = (((s : ℝ) - 1) - (j : ℝ) * 0) /
          ((s : ℝ) - (j : ℝ) * 0) by ring]
      refine Tendsto.div
        (Tendsto.sub tendsto_const_nhds
          (Tendsto.mul tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat))
        (Tendsto.sub tendsto_const_nhds
          (Tendsto.mul tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat))
        (by linarith)
    have hLimFactorHi : ∀ j < s,
        Tendsto (fun m : ℕ ↦
            (((s - 1 : ℕ) : ℝ) * ((m : ℝ) + 1)) /
              ((s : ℝ) * ((m : ℝ) + 1) - (j : ℝ)))
          atTop (𝓝 (((s : ℝ) - 1) / (s : ℝ))) := by
      intro j _
      have hEq :
          (fun m : ℕ ↦
            (((s - 1 : ℕ) : ℝ) * ((m : ℝ) + 1)) /
              ((s : ℝ) * ((m : ℝ) + 1) - (j : ℝ))) =
          fun m : ℕ ↦
            ((s : ℝ) - 1) / ((s : ℝ) - (j : ℝ) * (1 / ((m : ℝ) + 1))) := by
        ext m
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have hsCast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub hs, Nat.cast_one]
        rw [hsCast]
        field_simp
      rw [hEq, show ((s : ℝ) - 1) / (s : ℝ) = ((s : ℝ) - 1) / ((s : ℝ) - (j : ℝ) * 0) by ring]
      refine Tendsto.div tendsto_const_nhds
        (Tendsto.sub tendsto_const_nhds
          (Tendsto.mul tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat))
        (by linarith)
    have hLoLim : Tendsto lo atTop (𝓝 (equitableSplitLimit s)) :=
      tendsto_prod_range_const s hLimFactorLo
    have hHiLim : Tendsto hi atTop (𝓝 (equitableSplitLimit s)) :=
      tendsto_prod_range_const s hLimFactorHi
    have hLoLe : ∀ᶠ m in atTop, lo m ≤ fDerangementFraction (equitableSplitFun s m) := by
      filter_upwards [eventually_ge_atTop s] with m hm
      rw [fDerangementFraction, Fintype.card_fin,
        numFDerangements_equitableSplitFun_eq_mul_factorial,
        factorial_eq_prod_range_mul (s * (m + 1)) s (Nat.le_mul_of_pos_right s (Nat.succ_pos m))]
      have hfactPos : (((s * (m + 1) - s).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hcancel :
          ((Fintype.card (ValidEquitableEmb s m s) * (s * (m + 1) - s).factorial : ℕ) : ℝ) /
              (((∏ j ∈ Finset.range s, (s * (m + 1) - j)) *
                (s * (m + 1) - s).factorial : ℕ) : ℝ) =
            (Fintype.card (ValidEquitableEmb s m s) : ℝ) /
              ((∏ j ∈ Finset.range s, (s * (m + 1) - j) : ℕ) : ℝ) := by
        push_cast
        exact mul_div_mul_right _ _ hfactPos
      rw [hcancel]
      have hLoNat := (card_validEquitableEmb_bounds s m s le_rfl).1
      have hLoR : ((∏ j ∈ Finset.range s, ((s - 1) * (m + 1) - j) : ℕ) : ℝ) ≤
          (Fintype.card (ValidEquitableEmb s m s) : ℝ) := by exact_mod_cast hLoNat
      have hDenPos : (0 : ℝ) ≤ ((∏ j ∈ Finset.range s, (s * (m + 1) - j) : ℕ) : ℝ) := by
        positivity
      have hLoEq : lo m =
          ((∏ j ∈ Finset.range s, ((s - 1) * (m + 1) - j) : ℕ) : ℝ) /
            ((∏ j ∈ Finset.range s, (s * (m + 1) - j) : ℕ) : ℝ) := by
        dsimp only [lo]
        rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjs : j < s := Finset.mem_range.mp hj
          have hsSub : 1 ≤ s - 1 := by omega
          have hle : j ≤ (s - 1) * (m + 1) := by nlinarith
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjs : j < s := Finset.mem_range.mp hj
          have hle : j ≤ s * (m + 1) := by nlinarith
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hLoEq]
      exact div_le_div_of_nonneg_right hLoR hDenPos
    have hLeHi : ∀ᶠ m in atTop, fDerangementFraction (equitableSplitFun s m) ≤ hi m := by
      filter_upwards [eventually_ge_atTop s] with m hm
      rw [fDerangementFraction, Fintype.card_fin,
        numFDerangements_equitableSplitFun_eq_mul_factorial,
        factorial_eq_prod_range_mul (s * (m + 1)) s (Nat.le_mul_of_pos_right s (Nat.succ_pos m))]
      have hfactPos : (((s * (m + 1) - s).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hcancel :
          ((Fintype.card (ValidEquitableEmb s m s) * (s * (m + 1) - s).factorial : ℕ) : ℝ) /
              (((∏ j ∈ Finset.range s, (s * (m + 1) - j)) *
                (s * (m + 1) - s).factorial : ℕ) : ℝ) =
            (Fintype.card (ValidEquitableEmb s m s) : ℝ) /
              ((∏ j ∈ Finset.range s, (s * (m + 1) - j) : ℕ) : ℝ) := by
        push_cast
        exact mul_div_mul_right _ _ hfactPos
      rw [hcancel]
      have hHiNat := (card_validEquitableEmb_bounds s m s le_rfl).2
      have hHiR : (Fintype.card (ValidEquitableEmb s m s) : ℝ) ≤
          ((((s - 1) * (m + 1)) ^ s : ℕ) : ℝ) := by exact_mod_cast hHiNat
      have hDenPos : (0 : ℝ) ≤ ((∏ j ∈ Finset.range s, (s * (m + 1) - j) : ℕ) : ℝ) := by
        positivity
      have hHiEq : hi m =
          ((((s - 1) * (m + 1)) ^ s : ℕ) : ℝ) /
            ((∏ j ∈ Finset.range s, (s * (m + 1) - j) : ℕ) : ℝ) := by
        dsimp only [hi]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, Nat.cast_prod]
        congr 1
        · push_cast; rfl
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjs : j < s := Finset.mem_range.mp hj
          have hle : j ≤ s * (m + 1) := by nlinarith
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hHiEq]
      exact div_le_div_of_nonneg_right hHiR hDenPos
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLoLim hHiLim hLoLe hLeHi

/-- Specialization at `s = 3` (`main.tex:62`): splitting the images of `f` equitably among `3`
values yields limiting `f`-derangement fraction `(2 / 3) ^ 3`. -/
theorem tendsto_fDerangementFraction_equitableSplitFun_three :
    Tendsto (fun m : ℕ ↦ fDerangementFraction (equitableSplitFun 3 m))
      atTop (𝓝 ((2 / 3 : ℝ) ^ 3)) := by
  simpa [equitableSplitLimit_three] using
    tendsto_fDerangementFraction_equitableSplitFun (s := 3) (by decide)

/-- As the number of images `s → ∞`, the equitable-split limit `((s - 1) / s) ^ s` converges to
`1 / e` (`main.tex:62`). -/
theorem tendsto_equitableSplitLimit_inv_e :
    Tendsto equitableSplitLimit atTop (𝓝 (1 / Real.exp 1)) := by
  rw [show (1 : ℝ) / Real.exp 1 = Real.exp (-1) by rw [Real.exp_neg, one_div]]
  have hrew : (fun s : ℕ ↦ (1 + (-1 : ℝ) / (s : ℝ)) ^ s) =ᶠ[atTop] equitableSplitLimit := by
    filter_upwards [eventually_ne_atTop 0] with s hs
    have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    rw [equitableSplitLimit]
    congr 1
    field_simp
    ring
  exact (Real.tendsto_one_add_div_pow_exp (-1 : ℝ)).congr' hrew

end ElementaryExamples

end Papers.arxiv_2201_02332
