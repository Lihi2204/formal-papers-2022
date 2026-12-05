module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.Tableau

/-!
# Two-Dimensional Hybrid Product Logic: Derived Tableau Rules and Saturation Closure

This module formalizes derived tableau rules and maximal-node saturation properties for the
internalized HPL, HdPL, $\mathbf{TAB}+Dec$, and $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ calculi:
- Multi-step derived `Step` realizations for defined connectives and necessity operators
  (`step_box1`, `step_box2`, `step_box2d`, `step_or`, `step_imp`).
- Saturation closure lemmas on formula sets closed under primitive tableau rules
  (`admissible_box1_of_saturated`, `admissible_box2_of_saturated`, `admissible_box2d_of_saturated`,
  `admissible_or_of_saturated`, `admissible_imp_of_saturated`).
- Derived rule closure at nodes admitting no further `Step` (`hasFormula_box1_of_not_step`,
  `hasFormula_box2_of_not_step`, `hasFormula_box2d_of_not_step`, `hasFormula_or_of_not_step`,
  `hasFormula_imp_of_not_step`).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.step_box1`, `step_box2`, `step_box2d`, `step_or`,
  `step_imp`: multi-step derived tableau rule realizations.
- `Papers.«arxiv-2210.09630».HplFormula.admissible_box1_of_saturated`,
  `admissible_box2_of_saturated`, `admissible_box2d_of_saturated`, `admissible_or_of_saturated`,
  `admissible_imp_of_saturated`: saturation closure for derived connectives.
- `Papers.«arxiv-2210.09630».HplFormula.hasFormula_box1_of_not_step`,
  `hasFormula_box2_of_not_step`, `hasFormula_box2d_of_not_step`, `hasFormula_or_of_not_step`,
  `hasFormula_imp_of_not_step`: derived rule satisfaction on `Step`-maximal nodes.

## Source correspondence

- `main.tex` (`\label{remsquare}` and Section 5 saturation):
  derived rules for $\square_1$, $\square_2$, $\lor$, and $\to$ from primitive rules
  $[\neg\diamondsuit_1]$, $[\neg\diamondsuit_2]$, $[\neg\diamondsuit_2^d]$, $[\neg\land]$, and
  $[\neg\neg]$.

## Formalization notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section DerivedRules

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

private lemma ne_neg_neg (φ : HplFormula P N₁ N₂) : φ ≠ .neg (.neg φ) := by
  intro h
  have hlt := complexity_lt_neg_neg φ
  rw [← h] at hlt
  exact Nat.lt_irrefl _ hlt

private lemma notMem_appendNew_neg_neg {nd : TableauNode P N₁ N₂} {i : N₁} {a : N₂}
    {φ : HplFormula P N₁ N₂} (hfresh : ⟨.at1 i (.at2 a φ), false⟩ ∉ nd.entries) :
    ⟨.at1 i (.at2 a φ), false⟩ ∉
      (appendNew nd [⟨.at1 i (.at2 a (.neg (.neg φ))), false⟩]).entries := by
  simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h)
  · exact hfresh h
  · exact ne_neg_neg φ (by injection h with hf; injection hf with _ h2; injection h2)

/-- Two-step derived rule $[\square_1]$: from `@_i @_a □₁φ` and `@_i ◇₁j`, applying
$[\neg\diamondsuit_1]$ and $[\neg\neg]$ derives `@_j @_a φ` in two `Step`s. -/
theorem step_box1 {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {i j : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc₁ acc₂ : Bool}
    (hbox : ⟨.at1 i (.at2 a (.box1 φ)), acc₁⟩ ∈ nd.entries)
    (hacc : ⟨.at1 i (.dia1 (.nom1 j)), acc₂⟩ ∈ nd.entries)
    (hfresh₁ : ⟨.at1 j (.at2 a (.neg (.neg φ))), false⟩ ∉ nd.entries)
    (hfresh₂ : ⟨.at1 j (.at2 a φ), false⟩ ∉ nd.entries) :
    Step c nd [appendNew nd [⟨.at1 j (.at2 a (.neg (.neg φ))), false⟩]] ∧
      Step c (appendNew nd [⟨.at1 j (.at2 a (.neg (.neg φ))), false⟩])
        [appendNew (appendNew nd [⟨.at1 j (.at2 a (.neg (.neg φ))), false⟩])
          [⟨.at1 j (.at2 a φ), false⟩]] := by
  rw [box1_def] at hbox
  exact ⟨.negDia1 c nd i j a (.neg φ) acc₁ acc₂ hbox hacc hfresh₁,
    .negNeg c _ j a φ false (by simp) (notMem_appendNew_neg_neg hfresh₂)⟩

/-- Two-step derived rule $[\square_2]$ in HPL: from `@_i @_a □₂φ` and `@_a ◇₂b`, applying
$[\neg\diamondsuit_2]$ and $[\neg\neg]$ derives `@_i @_b φ` in two `Step`s. -/
theorem step_box2 {nd : TableauNode P N₁ N₂}
    {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂} {acc₁ acc₂ : Bool}
    (hbox : ⟨.at1 i (.at2 a (.box2 φ)), acc₁⟩ ∈ nd.entries)
    (hacc : ⟨.at2 a (.dia2 (.nom2 b)), acc₂⟩ ∈ nd.entries)
    (hfresh₁ : ⟨.at1 i (.at2 b (.neg (.neg φ))), false⟩ ∉ nd.entries)
    (hfresh₂ : ⟨.at1 i (.at2 b φ), false⟩ ∉ nd.entries) :
    Step .hpl nd [appendNew nd [⟨.at1 i (.at2 b (.neg (.neg φ))), false⟩]] ∧
      Step .hpl (appendNew nd [⟨.at1 i (.at2 b (.neg (.neg φ))), false⟩])
        [appendNew (appendNew nd [⟨.at1 i (.at2 b (.neg (.neg φ))), false⟩])
          [⟨.at1 i (.at2 b φ), false⟩]] := by
  rw [box2_def] at hbox
  exact ⟨.negDia2 .hpl nd i a b (.neg φ) acc₁ acc₂ rfl hbox hacc hfresh₁,
    .negNeg .hpl _ i b φ false (by simp) (notMem_appendNew_neg_neg hfresh₂)⟩

/-- Two-step derived rule $[\square_2^d]$ in non-HPL calculi: from `@_i @_a □₂φ` and
`@_i @_a ◇₂b`, applying $[\neg\diamondsuit_2^d]$ and $[\neg\neg]$ derives `@_i @_b φ`. -/
theorem step_box2d {c : HybridCalculus} (hc : c ≠ .hpl) {nd : TableauNode P N₁ N₂}
    {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂} {acc₁ acc₂ : Bool}
    (hbox : ⟨.at1 i (.at2 a (.box2 φ)), acc₁⟩ ∈ nd.entries)
    (hacc : ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), acc₂⟩ ∈ nd.entries)
    (hfresh₁ : ⟨.at1 i (.at2 b (.neg (.neg φ))), false⟩ ∉ nd.entries)
    (hfresh₂ : ⟨.at1 i (.at2 b φ), false⟩ ∉ nd.entries) :
    Step c nd [appendNew nd [⟨.at1 i (.at2 b (.neg (.neg φ))), false⟩]] ∧
      Step c (appendNew nd [⟨.at1 i (.at2 b (.neg (.neg φ))), false⟩])
        [appendNew (appendNew nd [⟨.at1 i (.at2 b (.neg (.neg φ))), false⟩])
          [⟨.at1 i (.at2 b φ), false⟩]] := by
  rw [box2_def] at hbox
  exact ⟨.negDia2d c nd i a b (.neg φ) acc₁ acc₂ hc hbox hacc hfresh₁,
    .negNeg c _ i b φ false (by simp) (notMem_appendNew_neg_neg hfresh₂)⟩

/-- Multi-step derived rule $[\lor]$: from `@_i @_a (φ ∨ ψ)`, branching by $[\neg\land]$ and
eliminating double negations with $[\neg\neg]$ yields `@_i @_a φ` on the left branch and
`@_i @_a ψ` on the right branch. -/
theorem step_or {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂} {acc : Bool}
    (hor : ⟨.at1 i (.at2 a (.or φ ψ)), acc⟩ ∈ nd.entries)
    (hfreshL₁ : ⟨.at1 i (.at2 a (.neg (.neg φ))), false⟩ ∉ nd.entries)
    (hfreshR₁ : ⟨.at1 i (.at2 a (.neg (.neg ψ))), false⟩ ∉ nd.entries)
    (hfreshL₂ : ⟨.at1 i (.at2 a φ), false⟩ ∉ nd.entries)
    (hfreshR₂ : ⟨.at1 i (.at2 a ψ), false⟩ ∉ nd.entries) :
    Step c nd [appendNew nd [⟨.at1 i (.at2 a (.neg (.neg φ))), false⟩],
        appendNew nd [⟨.at1 i (.at2 a (.neg (.neg ψ))), false⟩]] ∧
      Step c (appendNew nd [⟨.at1 i (.at2 a (.neg (.neg φ))), false⟩])
        [appendNew (appendNew nd [⟨.at1 i (.at2 a (.neg (.neg φ))), false⟩])
          [⟨.at1 i (.at2 a φ), false⟩]] ∧
      Step c (appendNew nd [⟨.at1 i (.at2 a (.neg (.neg ψ))), false⟩])
        [appendNew (appendNew nd [⟨.at1 i (.at2 a (.neg (.neg ψ))), false⟩])
          [⟨.at1 i (.at2 a ψ), false⟩]] := by
  rw [or_def] at hor
  exact ⟨.negAnd c nd i a (.neg φ) (.neg ψ) acc hor hfreshL₁ hfreshR₁,
    .negNeg c _ i a φ false (by simp) (notMem_appendNew_neg_neg hfreshL₂),
    .negNeg c _ i a ψ false (by simp) (notMem_appendNew_neg_neg hfreshR₂)⟩

/-- Two-step derived rule $[\to]$: from `@_i @_a (φ → ψ)`, branching by $[\neg\land]$ yields
`@_i @_a ¬φ` on the left branch, and applying $[\neg\neg]$ on the right branch yields
`@_i @_a ψ`. -/
theorem step_imp {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂} {acc : Bool}
    (himp : ⟨.at1 i (.at2 a (.imp φ ψ)), acc⟩ ∈ nd.entries)
    (hfreshL : ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∉ nd.entries)
    (hfreshR₁ : ⟨.at1 i (.at2 a (.neg (.neg ψ))), false⟩ ∉ nd.entries)
    (hfreshR₂ : ⟨.at1 i (.at2 a ψ), false⟩ ∉ nd.entries) :
    Step c nd [appendNew nd [⟨.at1 i (.at2 a (.neg φ)), false⟩],
        appendNew nd [⟨.at1 i (.at2 a (.neg (.neg ψ))), false⟩]] ∧
      Step c (appendNew nd [⟨.at1 i (.at2 a (.neg (.neg ψ))), false⟩])
        [appendNew (appendNew nd [⟨.at1 i (.at2 a (.neg (.neg ψ))), false⟩])
          [⟨.at1 i (.at2 a ψ), false⟩]] := by
  rw [imp_def] at himp
  exact ⟨.negAnd c nd i a φ (.neg ψ) acc himp hfreshL hfreshR₁,
    .negNeg c _ i a ψ false (by simp) (notMem_appendNew_neg_neg hfreshR₂)⟩

/-- Admissible $[\square_1]$ saturation closure on any formula set closed under
$[\neg\diamondsuit_1]$ and $[\neg\neg]$. -/
theorem admissible_box1_of_saturated {S : Set (HplFormula P N₁ N₂)}
    (hnegNeg : ∀ i a φ, .at1 i (.at2 a (.neg (.neg φ))) ∈ S → .at1 i (.at2 a φ) ∈ S)
    (hnegDia1 : ∀ i j a φ, .at1 i (.at2 a (.neg (.dia1 φ))) ∈ S →
      .at1 i (.dia1 (.nom1 j)) ∈ S → .at1 j (.at2 a (.neg φ)) ∈ S)
    {i j : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (hbox : .at1 i (.at2 a (.box1 φ)) ∈ S) (hacc : .at1 i (.dia1 (.nom1 j)) ∈ S) :
    .at1 j (.at2 a φ) ∈ S :=
  hnegNeg j a φ (hnegDia1 i j a (.neg φ) (by rwa [← box1_def]) hacc)

/-- Admissible $[\square_2]$ saturation closure (HPL form) on any formula set closed under
$[\neg\diamondsuit_2]$ and $[\neg\neg]$. -/
theorem admissible_box2_of_saturated {S : Set (HplFormula P N₁ N₂)}
    (hnegNeg : ∀ i a φ, .at1 i (.at2 a (.neg (.neg φ))) ∈ S → .at1 i (.at2 a φ) ∈ S)
    (hnegDia2 : ∀ i a b φ, .at1 i (.at2 a (.neg (.dia2 φ))) ∈ S →
      .at2 a (.dia2 (.nom2 b)) ∈ S → .at1 i (.at2 b (.neg φ)) ∈ S)
    {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂}
    (hbox : .at1 i (.at2 a (.box2 φ)) ∈ S) (hacc : .at2 a (.dia2 (.nom2 b)) ∈ S) :
    .at1 i (.at2 b φ) ∈ S :=
  hnegNeg i b φ (hnegDia2 i a b (.neg φ) (by rwa [← box2_def]) hacc)

/-- Admissible $[\square_2]$ saturation closure (HdPL form) on any formula set closed under
$[\neg\diamondsuit_2^d]$ and $[\neg\neg]$. -/
theorem admissible_box2d_of_saturated {S : Set (HplFormula P N₁ N₂)}
    (hnegNeg : ∀ i a φ, .at1 i (.at2 a (.neg (.neg φ))) ∈ S → .at1 i (.at2 a φ) ∈ S)
    (hnegDia2d : ∀ i a b φ, .at1 i (.at2 a (.neg (.dia2 φ))) ∈ S →
      .at1 i (.at2 a (.dia2 (.nom2 b))) ∈ S → .at1 i (.at2 b (.neg φ)) ∈ S)
    {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂}
    (hbox : .at1 i (.at2 a (.box2 φ)) ∈ S) (hacc : .at1 i (.at2 a (.dia2 (.nom2 b))) ∈ S) :
    .at1 i (.at2 b φ) ∈ S :=
  hnegNeg i b φ (hnegDia2d i a b (.neg φ) (by rwa [← box2_def]) hacc)

/-- Admissible $[\lor]$ saturation closure on any formula set closed under $[\neg\land]$ and
$[\neg\neg]$. -/
theorem admissible_or_of_saturated {S : Set (HplFormula P N₁ N₂)}
    (hnegNeg : ∀ i a φ, .at1 i (.at2 a (.neg (.neg φ))) ∈ S → .at1 i (.at2 a φ) ∈ S)
    (hnegAnd : ∀ i a φ ψ, .at1 i (.at2 a (.neg (.and φ ψ))) ∈ S →
      .at1 i (.at2 a (.neg φ)) ∈ S ∨ .at1 i (.at2 a (.neg ψ)) ∈ S)
    {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂} (hor : .at1 i (.at2 a (.or φ ψ)) ∈ S) :
    .at1 i (.at2 a φ) ∈ S ∨ .at1 i (.at2 a ψ) ∈ S := by
  rw [or_def] at hor
  exact (hnegAnd i a (.neg φ) (.neg ψ) hor).imp (hnegNeg i a φ) (hnegNeg i a ψ)

/-- Admissible $[\to]$ saturation closure on any formula set closed under $[\neg\land]$ and
$[\neg\neg]$. -/
theorem admissible_imp_of_saturated {S : Set (HplFormula P N₁ N₂)}
    (hnegNeg : ∀ i a φ, .at1 i (.at2 a (.neg (.neg φ))) ∈ S → .at1 i (.at2 a φ) ∈ S)
    (hnegAnd : ∀ i a φ ψ, .at1 i (.at2 a (.neg (.and φ ψ))) ∈ S →
      .at1 i (.at2 a (.neg φ)) ∈ S ∨ .at1 i (.at2 a (.neg ψ)) ∈ S)
    {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂} (himp : .at1 i (.at2 a (.imp φ ψ)) ∈ S) :
    .at1 i (.at2 a (.neg φ)) ∈ S ∨ .at1 i (.at2 a ψ) ∈ S := by
  rw [imp_def] at himp
  exact (hnegAnd i a φ (.neg ψ) himp).imp id (hnegNeg i a ψ)

private lemma hasFormula_negNeg_of_not_step {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    (hmax : ¬ ∃ children, Step c nd children) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (hmem : TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.neg (.neg φ))))) :
    TabEntry.hasFormula nd.entries (.at1 i (.at2 a φ)) := by
  obtain ⟨acc, hacc⟩ := TabEntry.hasFormula_iff.mp hmem
  by_contra hnot
  exact hmax ⟨_, Step.negNeg c nd i a φ acc hacc
    fun h ↦ hnot (TabEntry.hasFormula_iff.mpr ⟨false, h⟩)⟩

private lemma hasFormula_negAnd_of_not_step {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    (hmax : ¬ ∃ children, Step c nd children) {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂}
    (hmem : TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.neg (.and φ ψ))))) :
    TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.neg φ))) ∨
      TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.neg ψ))) := by
  obtain ⟨acc, hacc⟩ := TabEntry.hasFormula_iff.mp hmem
  by_contra hnot; push Not at hnot
  exact hmax ⟨_, Step.negAnd c nd i a φ ψ acc hacc
    (fun h ↦ hnot.1 (TabEntry.hasFormula_iff.mpr ⟨false, h⟩))
    (fun h ↦ hnot.2 (TabEntry.hasFormula_iff.mpr ⟨false, h⟩))⟩

/-- A node admitting no `Step` in calculus `c` satisfies derived rule $[\square_1]$. -/
theorem hasFormula_box1_of_not_step {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    (hmax : ¬ ∃ children, Step c nd children) {i j : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (hbox : TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.box1 φ))))
    (hacc : TabEntry.hasFormula nd.entries (.at1 i (.dia1 (.nom1 j)))) :
    TabEntry.hasFormula nd.entries (.at1 j (.at2 a φ)) := by
  rw [box1_def] at hbox
  obtain ⟨acc₁, h₁⟩ := TabEntry.hasFormula_iff.mp hbox
  obtain ⟨acc₂, h₂⟩ := TabEntry.hasFormula_iff.mp hacc
  exact hasFormula_negNeg_of_not_step hmax <| by
    by_contra hnot
    exact hmax ⟨_, Step.negDia1 c nd i j a (.neg φ) acc₁ acc₂ h₁ h₂
      fun h ↦ hnot (TabEntry.hasFormula_iff.mpr ⟨false, h⟩)⟩

/-- A node admitting no HPL `Step` satisfies derived rule $[\square_2]$. -/
theorem hasFormula_box2_of_not_step {nd : TableauNode P N₁ N₂}
    (hmax : ¬ ∃ children, Step .hpl nd children) {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂}
    (hbox : TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.box2 φ))))
    (hacc : TabEntry.hasFormula nd.entries (.at2 a (.dia2 (.nom2 b)))) :
    TabEntry.hasFormula nd.entries (.at1 i (.at2 b φ)) := by
  rw [box2_def] at hbox
  obtain ⟨acc₁, h₁⟩ := TabEntry.hasFormula_iff.mp hbox
  obtain ⟨acc₂, h₂⟩ := TabEntry.hasFormula_iff.mp hacc
  exact hasFormula_negNeg_of_not_step hmax <| by
    by_contra hnot
    exact hmax ⟨_, Step.negDia2 .hpl nd i a b (.neg φ) acc₁ acc₂ rfl h₁ h₂
      fun h ↦ hnot (TabEntry.hasFormula_iff.mpr ⟨false, h⟩)⟩

/-- A node admitting no `Step` in a non-HPL calculus `c` satisfies derived rule
$[\square_2^d]$. -/
theorem hasFormula_box2d_of_not_step {c : HybridCalculus} (hc : c ≠ .hpl)
    {nd : TableauNode P N₁ N₂} (hmax : ¬ ∃ children, Step c nd children)
    {i : N₁} {a b : N₂} {φ : HplFormula P N₁ N₂}
    (hbox : TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.box2 φ))))
    (hacc : TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.dia2 (.nom2 b))))) :
    TabEntry.hasFormula nd.entries (.at1 i (.at2 b φ)) := by
  rw [box2_def] at hbox
  obtain ⟨acc₁, h₁⟩ := TabEntry.hasFormula_iff.mp hbox
  obtain ⟨acc₂, h₂⟩ := TabEntry.hasFormula_iff.mp hacc
  exact hasFormula_negNeg_of_not_step hmax <| by
    by_contra hnot
    exact hmax ⟨_, Step.negDia2d c nd i a b (.neg φ) acc₁ acc₂ hc h₁ h₂
      fun h ↦ hnot (TabEntry.hasFormula_iff.mpr ⟨false, h⟩)⟩

/-- A node admitting no `Step` in calculus `c` satisfies derived rule $[\lor]$. -/
theorem hasFormula_or_of_not_step {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    (hmax : ¬ ∃ children, Step c nd children) {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂}
    (hor : TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.or φ ψ)))) :
    TabEntry.hasFormula nd.entries (.at1 i (.at2 a φ)) ∨
      TabEntry.hasFormula nd.entries (.at1 i (.at2 a ψ)) := by
  rw [or_def] at hor
  exact (hasFormula_negAnd_of_not_step hmax hor).imp
    (hasFormula_negNeg_of_not_step hmax) (hasFormula_negNeg_of_not_step hmax)

/-- A node admitting no `Step` in calculus `c` satisfies derived rule $[\to]$. -/
theorem hasFormula_imp_of_not_step {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    (hmax : ¬ ∃ children, Step c nd children) {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂}
    (himp : TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.imp φ ψ)))) :
    TabEntry.hasFormula nd.entries (.at1 i (.at2 a (.neg φ))) ∨
      TabEntry.hasFormula nd.entries (.at1 i (.at2 a ψ)) := by
  rw [imp_def] at himp
  exact (hasFormula_negAnd_of_not_step hmax himp).imp id (hasFormula_negNeg_of_not_step hmax)

end DerivedRules

end HplFormula

end Papers.arxiv_2210_09630
