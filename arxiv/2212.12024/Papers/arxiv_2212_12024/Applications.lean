module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Colcombet, Nathanaël Fijalkow,
   Florian Horn, "Playing Safe, Ten Years Later", arXiv:2212.12024v4,
   https://arxiv.org/abs/2212.12024, DOI: https://doi.org/10.46298/lmcs-20(1:10)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12024.Defs
import Papers.arxiv_2212_12024.UpperBounds
import Papers.arxiv_2212_12024.LowerBound
public import Papers.arxiv_2212_12024.Outbidding
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded

/-!
# Figure 1 Example and Section 5 Applications

This module formalizes the Figure 1 example (`main.tex:229-253`) and the remaining three
application families from Section 5 of Thomas Colcombet, Nathanaël Fijalkow, and Florian Horn,
*"Playing Safe, Ten Years Later"* (`arXiv:2212.12024v4`, LMCS 20(1:10), 2024):

1. **Section 2 / Figure 1 (`main.tex:229-253`)**: `avoidBothObj`, proving it is a safety
   objective that cannot be expressed by a safety condition on the Figure 1 arena and requires
   at least `2` memory states (`2 ≤ memFD(avoidBothObj) ≤ mem(avoidBothObj)`).
2. **Energy Games (`main.tex:767-825`, Corollary `main.tex:823-825`)**: `energyObj act e₀` for
   any monotone family of resource actions `act : A → ℤ → ℤ`, proving that its residuals form a
   well-founded chain and hence `energy_games_halfPositional : IsHalfPositional (energyObj act e₀)`
   over all arenas (both finite and infinite degree), along with non-regularity of the basic
   `±1` energy objective (Figure 5) and monotonicity of all four example actions.
3. **Generalized Safety Games (`main.tex:827-895`, Corollary `main.tex:890-895`)**:
   `genSafetyObj k` over `Option (Fin k)` (`none = ⊥`), proving via Mathlib's Sperner theorem
   (`IsAntichain.sperner`) that `posetWidth (residuals (genSafetyObj k)) = Nat.choose k (k / 2)`
   for `0 < k`, yielding tight memory bounds `mem (genSafetyObj k) = memFD (genSafetyObj k) =
   Nat.choose k (k / 2)` and both halves of the Generalized Safety Corollary.
4. **Games with Counters / Boundedness Games (`main.tex:897-915`, Corollary `main.tex:913-915`)**:
   `boundednessObj N act c₀` for any monotone counter actions `act : A → ℕ → ℕ`, proving
   regularity, linear ordering of residuals, and `boundedness_games_halfPositional`, plus
   monotonicity of all five example actions.

## Main definitions

* `avoidBothObj`: safety objective forbidding seeing both `a` and `b` (`main.tex:229-231`).
* `energyLevel`, `energyObj`, `basicEnergyAct`: energy objective and Figure 5 example.
* `genSafetyObj`: generalized safety objective with `k` colors and neutral letter `none`.
* `counterVal`, `boundednessObj`, `nextPowTwo`: boundedness objective with monotone counter
  actions.

## Main results

* `not_safetyCondition_avoidBothObj`, `two_le_memFD_avoidBothObj`, `two_le_mem_avoidBothObj`.
* `energy_games_halfPositional`, `infinite_residuals_basicEnergyObj`.
* `posetWidth_residuals_genSafetyObj`, `genSafety_upper_bound`, `genSafety_lower_bound`,
  `mem_genSafetyObj_eq`, `memFD_genSafetyObj_eq`.
* `boundedness_games_halfPositional`.
* `nonvacuity_main_theorem_neutral`, `nonvacuity_energy_halfPositional`.
-/

open Cslib

namespace Papers.arxiv_2212_12024

public section

universe u v

/-! ### Private `ωSequence` Helpers -/

private theorem take_append_ge {α : Type*} (u : List α) (w : ωSequence α) {k : ℕ}
    (hk : u.length ≤ k) :
    (u ++ω w).take k = u ++ w.take (k - u.length) := by
  apply List.ext_getElem (by simp [ωSequence.length_take]; omega)
  intro i hi _
  rw [ωSequence.take_get]
  by_cases hiu : i < u.length
  · rw [ωSequence.get_append_left i u w hiu, List.getElem_append_left hiu]
  · rw [ωSequence.get_append_right' (by omega), List.getElem_append_right (by omega),
      ωSequence.take_get]

private theorem take_const_eq {α : Type*} (x : α) (k : ℕ) :
    (ωSequence.const x).take k = List.replicate k x := by
  apply List.ext_getElem (by simp [ωSequence.length_take])
  intro i hi _
  rw [ωSequence.take_get, List.getElem_replicate]
  rfl

/-! ### Section 2, Figure 1: Avoiding Seeing Both `a` and `b` -/

/-- The safety objective `Safe(A* a A* b ∪ A* b A* a)` over `{a, b, c}` specifying that `a` and
`b` cannot both be seen along a play (`main.tex:229-230`). -/
def avoidBothObj : ωLanguage Color3 :=
  safeObj { u : List Color3 | .a ∈ u ∧ .b ∈ u }

/-- `avoidBothObj` is a safety objective (`main.tex:229`). -/
theorem isSafety_avoidBothObj : avoidBothObj.IsSafety :=
  isSafety_safeObj _

/-- Membership characterization of `avoidBothObj`: a word belongs to `avoidBothObj` iff it does
not contain both `a` and `b`. -/
theorem mem_avoidBothObj_iff {w : ωSequence Color3} :
    w ∈ avoidBothObj ↔ ¬ ((∃ i : ℕ, w i = .a) ∧ (∃ j : ℕ, w j = .b)) := by
  simp only [avoidBothObj, mem_safeObj, Set.mem_ofPred_eq]
  constructor
  · intro h ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    apply h (max i j)
    refine ⟨?_, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨i, by simp, ?_⟩
      simpa [ωSequence.take_get] using hi
    · rw [List.mem_iff_getElem]
      refine ⟨j, by simp, ?_⟩
      simpa [ωSequence.take_get] using hj
  · intro h n ⟨ha, hb⟩
    rw [List.mem_iff_getElem] at ha hb
    obtain ⟨i, _, hi⟩ := ha
    obtain ⟨j, _, hj⟩ := hb
    rw [ωSequence.take_get] at hi hj
    exact h ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

private inductive Fig1V : Type
  | v0 | v1 | v2
  deriving DecidableEq

private inductive Fig1E : Type
  | e01a | e01b | e12a | e12b | e22c
  deriving DecidableEq

private instance : Fintype Fig1E where
  elems := {.e01a, .e01b, .e12a, .e12b, .e22c}
  complete e := by cases e <;> simp

private theorem exists_fig1_witness :
    ∃ (𝒜 : Arena.{0, v} Color3) (v₀ : 𝒜.V),
      𝒜.FiniteDegree ∧ EveWins 𝒜 avoidBothObj v₀ ∧
        ∀ τ : PositionalStrategy 𝒜, ¬ τ.toEveStrategy.IsWinning avoidBothObj v₀ := by
  let 𝒜 : Arena.{0, v} Color3 :=
    { V := ULift.{v} Fig1V
      E := ULift.{v} Fig1E
      src := fun e ↦ match e.down with
        | .e01a | .e01b => ⟨.v0⟩
        | .e12a | .e12b => ⟨.v1⟩
        | .e22c => ⟨.v2⟩
      tgt := fun e ↦ match e.down with
        | .e01a | .e01b => ⟨.v1⟩
        | .e12a | .e12b => ⟨.v2⟩
        | .e22c => ⟨.v2⟩
      eveVertices := { x | x.down = .v1 }
      color := fun e ↦ match e.down with
        | .e01a | .e12a => .a
        | .e01b | .e12b => .b
        | .e22c => .c
      noDeadEnd := fun x ↦ by
        rcases x with ⟨x⟩
        cases x with
        | v0 => exact ⟨⟨.e01a⟩, rfl⟩
        | v1 => exact ⟨⟨.e12a⟩, rfl⟩
        | v2 => exact ⟨⟨.e22c⟩, rfl⟩ }
  refine ⟨𝒜, ⟨.v0⟩, ?_, ?_, ?_⟩
  · exact Arena.finiteDegree_iff.2 fun _ ↦ by
      have : Finite (ULift.{v} Fig1E) := Finite.of_equiv Fig1E Equiv.ulift.symm
      exact Set.toFinite _
  · let σ : EveStrategy 𝒜 :=
      { next := fun h x ↦ match x.down with
          | .v1 => match h with
            | e :: _ => match e.down with | .e01a => ⟨.e12a⟩ | _ => ⟨.e12b⟩
            | [] => ⟨.e12a⟩
          | .v0 => ⟨.e01a⟩
          | .v2 => ⟨.e22c⟩
        src_next := fun h x hx ↦ by
          rcases x with ⟨x⟩; have hx' : x = .v1 := hx; subst hx'
          cases h with
          | nil => rfl
          | cons e _ => rcases e with ⟨e⟩; cases e <;> rfl }
    refine eveWins_iff.2 ⟨σ, (isWinning_iff_consistent).2 fun π hπ ↦ ?_⟩
    have h0src := hπ.isPlayFrom.src_zero
    have h1src := hπ.isPlayFrom.src_succ 0
    have h2src := hπ.isPlayFrom.src_succ 1
    have hloop : ∀ k ≥ 2, π k = ⟨.e22c⟩ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rcases h0 : π 0 with ⟨e0⟩; rcases h1 : π 1 with ⟨e1⟩; rcases h2 : π 2 with ⟨e2⟩
        rw [h0] at h0src h1src; rw [h1] at h1src h2src; rw [h2] at h2src
        cases e0 <;> simp [𝒜] at h0src
        all_goals cases e1 <;> simp [𝒜] at h1src
        all_goals cases e2 <;> simp [𝒜] at h2src ⊢
      | succ m hm ih =>
        have hmsrc := hπ.isPlayFrom.src_succ m
        rw [ih] at hmsrc
        rcases hnext : π (m + 1) with ⟨en⟩; rw [hnext] at hmsrc
        cases en <;> simp [𝒜] at hmsrc ⊢
    rcases h0 : π 0 with ⟨e0⟩; rw [h0] at h0src h1src
    have htake1 : π.take 1 = [π 0] := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp
    cases e0 with
    | e01a =>
      have h1step := hπ.step_eve 1 (by rw [h1src, Arena.isEve_iff]; rfl)
      rw [htake1, h0, h1src] at h1step
      rw [mem_avoidBothObj_iff]
      rintro ⟨_, ⟨j, hj⟩⟩
      match j with
      | 0 => simp [h0, 𝒜] at hj
      | 1 => simp [h1step, 𝒜] at hj
      | k + 2 => simp [hloop (k + 2) (by omega), 𝒜] at hj
    | e01b =>
      have h1step := hπ.step_eve 1 (by rw [h1src, Arena.isEve_iff]; rfl)
      rw [htake1, h0, h1src] at h1step
      rw [mem_avoidBothObj_iff]
      rintro ⟨⟨i, hi⟩, _⟩
      match i with
      | 0 => simp [h0, 𝒜] at hi
      | 1 => simp [h1step, 𝒜] at hi
      | k + 2 => simp [hloop (k + 2) (by omega), 𝒜] at hi
    | e12a | e12b | e22c => simp [𝒜] at h0src
  · intro τ hwin
    have hsrc : 𝒜.src (τ.nextMove ⟨.v1⟩) = ⟨.v1⟩ :=
      τ.src_nextMove ⟨.v1⟩ (by rw [Arena.isEve_iff]; rfl)
    rcases hmv : τ.nextMove ⟨.v1⟩ with ⟨emv⟩
    rw [hmv] at hsrc
    cases emv with
    | e12a =>
      let π : ωSequence 𝒜.E := ([⟨.e01b⟩, ⟨.e12a⟩] : List 𝒜.E) ++ω ωSequence.const ⟨.e22c⟩
      have hcons : PlayConsistentWith 𝒜 ⟨.v0⟩ τ.toEveStrategy π := by
        refine playConsistentWith_iff.2 ⟨Arena.isPlayFrom_iff.2 ⟨rfl, fun k ↦ ?_⟩, fun k hk ↦ ?_⟩
        · match k with | 0 | 1 | n + 2 => rfl
        · match k with
          | 0 => simp [π, 𝒜, Arena.isEve_iff] at hk
          | 1 =>
            rw [PositionalStrategy.toEveStrategy_next]
            change (⟨.e12a⟩ : 𝒜.E) = τ.nextMove ⟨.v1⟩
            exact hmv.symm
          | n + 2 =>
            have hπ : π (n + 2) = ⟨.e22c⟩ := by
              change (([⟨.e01b⟩, ⟨.e12a⟩] : List 𝒜.E) ++ω ωSequence.const ⟨.e22c⟩) (n + 2) = _
              rw [ωSequence.get_append_right' (by simp)]; rfl
            rw [hπ] at hk; simp [𝒜, Arena.isEve_iff] at hk
      have hmem := (isWinning_iff_consistent.1 hwin) π hcons
      rw [mem_avoidBothObj_iff] at hmem
      exact hmem ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
    | e12b =>
      let π : ωSequence 𝒜.E := ([⟨.e01a⟩, ⟨.e12b⟩] : List 𝒜.E) ++ω ωSequence.const ⟨.e22c⟩
      have hcons : PlayConsistentWith 𝒜 ⟨.v0⟩ τ.toEveStrategy π := by
        refine playConsistentWith_iff.2 ⟨Arena.isPlayFrom_iff.2 ⟨rfl, fun k ↦ ?_⟩, fun k hk ↦ ?_⟩
        · match k with | 0 | 1 | n + 2 => rfl
        · match k with
          | 0 => simp [π, 𝒜, Arena.isEve_iff] at hk
          | 1 =>
            rw [PositionalStrategy.toEveStrategy_next]
            change (⟨.e12b⟩ : 𝒜.E) = τ.nextMove ⟨.v1⟩
            exact hmv.symm
          | n + 2 =>
            have hπ : π (n + 2) = ⟨.e22c⟩ := by
              change (([⟨.e01a⟩, ⟨.e12b⟩] : List 𝒜.E) ++ω ωSequence.const ⟨.e22c⟩) (n + 2) = _
              rw [ωSequence.get_append_right' (by simp)]; rfl
            rw [hπ] at hk; simp [𝒜, Arena.isEve_iff] at hk
      have hmem := (isWinning_iff_consistent.1 hwin) π hcons
      rw [mem_avoidBothObj_iff] at hmem
      exact hmem ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    | e01a | e01b | e22c => simp [𝒜] at hsrc

/-- **Figure 1 (`main.tex:231`)**: `avoidBothObj` requires at least `2` memory states over
finite-degree arenas (`2 ≤ memFD(avoidBothObj)`). -/
theorem two_le_memFD_avoidBothObj : 2 ≤ memFD.{0, v} avoidBothObj := by
  obtain ⟨𝒜, v₀, hfd, hwin, hnotpos⟩ := exists_fig1_witness.{v}
  have hge2 : (2 : ℕ∞) ≤ gameMem 𝒜 avoidBothObj v₀ := by
    rw [le_gameMem_iff]
    intro ℳ ν hν
    by_contra hlt
    push Not at hlt
    have hle1 : ENat.card ℳ.State ≤ 1 := Order.le_of_lt_add_one hlt
    obtain ⟨τ, hτ⟩ := ν.exists_positional_of_encard_le_one hle1
    exact hnotpos τ (hτ ▸ hν)
  exact hge2.trans (gameMem_le_memFD 𝒜 hfd v₀ hwin)

/-- **Figure 1 (`main.tex:231`)**: `2 ≤ mem(avoidBothObj)`. -/
theorem two_le_mem_avoidBothObj : 2 ≤ mem.{0, v} avoidBothObj :=
  two_le_memFD_avoidBothObj.trans (memFD_le_mem avoidBothObj)

/-- **Figure 1 (`main.tex:231`)**: `avoidBothObj` cannot be expressed by a safety condition
on the Figure 1 arena, since Lemma 1 (`positional_winning_of_safetyCondition`) implies every
winning safety condition admits a positional winning strategy. -/
theorem not_safetyCondition_avoidBothObj :
    ∃ (𝒜 : Arena.{0, v} Color3) (v₀ : 𝒜.V),
      𝒜.FiniteDegree ∧ EveWins 𝒜 avoidBothObj v₀ ∧
        ¬ ∃ B : Set 𝒜.E, ∀ π : ωSequence 𝒜.E, 𝒜.IsPlayFrom v₀ π →
          (π.map 𝒜.color ∈ avoidBothObj ↔ ∀ i : ℕ, π i ∉ B) := by
  obtain ⟨𝒜, v₀, hfd, hwin, hnotpos⟩ := exists_fig1_witness.{v}
  refine ⟨𝒜, v₀, hfd, hwin, ?_⟩
  rintro ⟨B, hB⟩
  have hwinS : EveWinsSafety 𝒜 B v₀ := by
    obtain ⟨σ, hσ⟩ := eveWins_iff.1 hwin
    refine eveWinsSafety_iff.2 ⟨σ, fun π hπ ↦ ?_⟩
    exact (hB π hπ.isPlayFrom).1 ((isWinning_iff_consistent.1 hσ) π hπ)
  obtain ⟨τ, hτ⟩ := positional_winning_of_safetyCondition 𝒜 B v₀ hwinS
  have hwin' : τ.toEveStrategy.IsWinning avoidBothObj v₀ :=
    isWinning_iff_consistent.2 fun π hπ ↦ (hB π hπ.isPlayFrom).2 (hτ π hπ)
  exact hnotpos τ hwin'

/-! ### Section 5: Energy Games -/

/-- The energy level obtained by applying a finite sequence of resource actions `act : A → ℤ → ℤ`
starting from initial energy `e₀ : ℤ`. -/
def energyLevel {A : Type u} (act : A → ℤ → ℤ) (e₀ : ℤ) (u : List A) : ℤ :=
  u.foldl (fun e a ↦ act a e) e₀

/-- Unfolding characterization of `energyLevel`. -/
theorem energyLevel_eq_foldl {A : Type u} (act : A → ℤ → ℤ) (e₀ : ℤ) (u : List A) :
    energyLevel act e₀ u = u.foldl (fun e a ↦ act a e) e₀ := by
  simp [energyLevel]

/-- The **energy objective** (`main.tex:778`): infinite words along which the energy level remains
non-negative at every step. -/
def energyObj {A : Type u} (act : A → ℤ → ℤ) (e₀ : ℤ) : ωLanguage A :=
  ⟨{ w | ∀ k : ℕ, 0 ≤ energyLevel act e₀ (w.take k) }⟩

/-- Membership characterization of `energyObj`. -/
theorem mem_energyObj {A : Type u} {act : A → ℤ → ℤ} {e₀ : ℤ} {w : ωSequence A} :
    w ∈ energyObj act e₀ ↔ ∀ k : ℕ, 0 ≤ energyLevel act e₀ (w.take k) :=
  Iff.rfl

private theorem energyLevel_append {A : Type u} (act : A → ℤ → ℤ) (e₀ : ℤ) (u v : List A) :
    energyLevel act e₀ (u ++ v) = energyLevel act (energyLevel act e₀ u) v :=
  List.foldl_append

private theorem energyLevel_cons {A : Type u} (act : A → ℤ → ℤ) (e₀ : ℤ) (a : A) (u : List A) :
    energyLevel act e₀ (a :: u) = energyLevel act (act a e₀) u :=
  rfl

private theorem energyLevel_mono {A : Type u} {act : A → ℤ → ℤ} (hmono : ∀ a, Monotone (act a))
    {e₁ e₂ : ℤ} (he : e₁ ≤ e₂) (u : List A) :
    energyLevel act e₁ u ≤ energyLevel act e₂ u := by
  induction u generalizing e₁ e₂ with
  | nil => exact he
  | cons a u ih => exact ih (hmono a he)

/-- Every energy objective is a safety objective (`main.tex:779`). -/
theorem isSafety_energyObj {A : Type u} (act : A → ℤ → ℤ) (e₀ : ℤ) :
    (energyObj act e₀).IsSafety := by
  by_cases h0 : 0 ≤ e₀
  · have heq : energyObj act e₀ = safeObj { u : List A | energyLevel act e₀ u < 0 } := by
      apply ωLanguage.mem_ext
      intro w
      rw [mem_energyObj, mem_safeObj]
      simp only [Set.mem_ofPred_eq, not_lt]
      constructor
      · intro h i; exact h (i + 1)
      · intro h k
        cases k with
        | zero => simpa [energyLevel] using h0
        | succ i => exact h i
    rw [heq]
    exact isSafety_safeObj _
  · have heq : energyObj act e₀ = safeObj (Set.univ : Set (List A)) := by
      apply ωLanguage.mem_ext
      intro w
      rw [mem_energyObj, mem_safeObj]
      simp only [Set.mem_univ, not_true_eq_false, forall_const, iff_false, not_forall]
      exact ⟨0, h0⟩
    rw [heq]
    exact isSafety_safeObj _

/-- For monotone actions, higher initial energy gives a larger energy objective. -/
theorem energyObj_mono {A : Type u} {act : A → ℤ → ℤ} (hmono : ∀ a, Monotone (act a))
    {e₁ e₂ : ℤ} (he : e₁ ≤ e₂) :
    energyObj act e₁ ≤ energyObj act e₂ :=
  fun _ hw k ↦ (hw k).trans (energyLevel_mono hmono he _)

private theorem leftQuotient_energyObj {A : Type u} (act : A → ℤ → ℤ) (e₀ : ℤ) (u : List A) :
    (∀ j ≤ u.length, 0 ≤ energyLevel act e₀ (u.take j)) ∧
      leftQuotient (energyObj act e₀) u = energyObj act (energyLevel act e₀ u) ∨
    leftQuotient (energyObj act e₀) u = ⊥ := by
  by_cases hok : ∀ j ≤ u.length, 0 ≤ energyLevel act e₀ (u.take j)
  · left
    refine ⟨hok, ωLanguage.mem_ext fun w ↦ ?_⟩
    rw [mem_leftQuotient, mem_energyObj, mem_energyObj]
    constructor
    · intro h k
      have hk := h (u.length + k)
      rw [take_append_ge u w (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        energyLevel_append] at hk
      exact hk
    · intro h k
      by_cases hku : k ≤ u.length
      · rw [ωSequence.take_append_of_le_length k u w hku]
        exact hok k hku
      · rw [take_append_ge u w (by omega), energyLevel_append]
        exact h (k - u.length)
  · right
    push Not at hok
    obtain ⟨j, hj, hneg⟩ := hok
    apply ωLanguage.mem_ext
    intro w
    rw [mem_leftQuotient, mem_energyObj]
    simp only [ωLanguage.notMem_bot, iff_false, not_forall]
    refine ⟨j, ?_⟩
    rw [ωSequence.take_append_of_le_length j u w hj]
    exact not_le_of_gt hneg

/-- For monotone resource actions, the residual poset `(Res(energyObj act e₀), ⊆)` is linearly
ordered (`main.tex:783`). -/
theorem isChain_residuals_energyObj {A : Type u} {act : A → ℤ → ℤ}
    (hmono : ∀ a, Monotone (act a)) (e₀ : ℤ) :
    IsChain (· ≤ ·) (residuals (energyObj act e₀)) := by
  intro L₁ hL₁ L₂ hL₂ _
  obtain ⟨hne₁, u₁, hu₁⟩ := mem_residuals_iff.1 hL₁
  obtain ⟨hne₂, u₂, hu₂⟩ := mem_residuals_iff.1 hL₂
  rcases leftQuotient_energyObj act e₀ u₁ with ⟨_, h1⟩ | hbot1
  · rcases leftQuotient_energyObj act e₀ u₂ with ⟨_, h2⟩ | hbot2
    · rw [hu₁, h1, hu₂, h2]
      rcases le_total (energyLevel act e₀ u₁) (energyLevel act e₀ u₂) with hle | hle
      · exact Or.inl (energyObj_mono hmono hle)
      · exact Or.inr (energyObj_mono hmono hle)
    · exact (hne₂ (hu₂.trans hbot2)).elim
  · exact (hne₁ (hu₁.trans hbot1)).elim

/-- For monotone resource actions, `(Res(energyObj act e₀), ⊂)` is well-founded (since every
non-empty residual corresponds to a non-negative integer energy level `n : ℕ`). -/
theorem wellFounded_residuals_energyObj {A : Type u} {act : A → ℤ → ℤ}
    (hmono : ∀ a, Monotone (act a)) (e₀ : ℤ) :
    WellFounded ((· < ·) : residuals (energyObj act e₀) → residuals (energyObj act e₀) → Prop) := by
  have hex : ∀ L : residuals (energyObj act e₀), ∃ n : ℕ, L.1 = energyObj act (n : ℤ) := by
    rintro ⟨L, hL⟩
    obtain ⟨hne, u, hu⟩ := mem_residuals_iff.1 hL
    rcases leftQuotient_energyObj act e₀ u with ⟨hok, heq⟩ | hbot
    · have hnn : 0 ≤ energyLevel act e₀ u := by
        simpa [List.take_length] using hok u.length le_rfl
      refine ⟨(energyLevel act e₀ u).toNat, ?_⟩
      dsimp only
      rw [hu, heq, Int.toNat_of_nonneg hnn]
    · exact (hne (hu.trans hbot)).elim
  let rank : residuals (energyObj act e₀) → ℕ := fun L ↦ (hex L).choose
  have hsub : ∀ {L₁ L₂ : residuals (energyObj act e₀)}, L₁ < L₂ → rank L₁ < rank L₂ := by
    intro L₁ L₂ hlt
    by_contra hge
    push Not at hge
    have hle : L₂.1 ≤ L₁.1 := by
      rw [(hex L₁).choose_spec, (hex L₂).choose_spec]
      exact energyObj_mono hmono (Int.ofNat_le.2 hge)
    exact not_le_of_gt hlt hle
  exact Subrelation.wf hsub (InvImage.wf rank wellFounded_lt)

/-- **Corollary (`main.tex:823-825`)**: energy games with monotone resource actions are
half-positional over all arenas (finite or infinite degree). -/
theorem energy_games_halfPositional {A : Type u} {act : A → ℤ → ℤ}
    (hmono : ∀ a, Monotone (act a)) (e₀ : ℤ) :
    IsHalfPositional.{u, v} (energyObj act e₀) :=
  isHalfPositional_of_wellFounded_of_isChain (isSafety_energyObj act e₀)
    (wellFounded_residuals_energyObj hmono e₀) (isChain_residuals_energyObj hmono e₀)

/-- Energy games with monotone resource actions are half-positional over finite-degree arenas
(`main.tex:783`). -/
theorem energy_games_halfPositionalFD {A : Type u} {act : A → ℤ → ℤ}
    (hmono : ∀ a, Monotone (act a)) (e₀ : ℤ) :
    IsHalfPositionalFD.{u, v} (energyObj act e₀) :=
  isHalfPositionalFD_of_isChain (isSafety_energyObj act e₀) (isChain_residuals_energyObj hmono e₀)

/-- Monotonicity of the four concrete energy actions listed in `main.tex:771-776`:
consuming one unit (`· - 1`), reloading one unit (`· + 1`), emptying (`0`), and halving
(`· / 2`). -/
theorem monotone_energy_example_actions :
    Monotone (fun e : ℤ ↦ e - 1) ∧
    Monotone (fun e : ℤ ↦ e + 1) ∧
    Monotone (fun _ : ℤ ↦ (0 : ℤ)) ∧
    Monotone (fun e : ℤ ↦ e / 2) :=
  ⟨fun _ _ h ↦ by dsimp only; omega, fun _ _ h ↦ by dsimp only; omega, fun _ _ _ ↦ le_rfl,
   fun _ _ h ↦ Int.ediv_le_ediv (by norm_num) h⟩

/-- The two-action energy model from Figure 5 (`main.tex:781-820`): `true` reloads by `+1`,
`false` consumes `-1`. -/
def basicEnergyAct : Bool → ℤ → ℤ
  | true, e => e + 1
  | false, e => e - 1

/-- Reloading action of `basicEnergyAct`. -/
@[simp]
theorem basicEnergyAct_true (e : ℤ) : basicEnergyAct true e = e + 1 := by
  simp [basicEnergyAct]

/-- Consuming action of `basicEnergyAct`. -/
@[simp]
theorem basicEnergyAct_false (e : ℤ) : basicEnergyAct false e = e - 1 := by
  simp [basicEnergyAct]

/-- `basicEnergyAct` is monotone in every action. -/
theorem monotone_basicEnergyAct : ∀ b : Bool, Monotone (basicEnergyAct b)
  | true => fun _ _ h ↦ by dsimp [basicEnergyAct]; omega
  | false => fun _ _ h ↦ by dsimp [basicEnergyAct]; omega

/-- **Section 5 (`main.tex:779`, Figure 5)**: the basic two-action energy objective is non-regular
(its residual set is infinite, strictly increasing with the energy level `n : ℕ`). -/
theorem infinite_residuals_basicEnergyObj :
    (residuals (energyObj basicEnergyAct 0)).Infinite := by
  have hrep_true : ∀ (e : ℤ) (n : ℕ),
      energyLevel basicEnergyAct e (List.replicate n true) = e + n := by
    intro e n
    induction n generalizing e with
    | zero => simp [energyLevel]
    | succ n ih =>
      rw [List.replicate_succ, energyLevel_cons, basicEnergyAct, ih]
      push_cast; omega
  have hrep_false : ∀ (e : ℤ) (n : ℕ),
      energyLevel basicEnergyAct e (List.replicate n false) = e - n := by
    intro e n
    induction n generalizing e with
    | zero => simp [energyLevel]
    | succ n ih =>
      rw [List.replicate_succ, energyLevel_cons, basicEnergyAct, ih]
      push_cast; omega
  have hmem : ∀ n : ℕ,
      energyObj basicEnergyAct (n : ℤ) ∈ residuals (energyObj basicEnergyAct 0) := by
    intro n
    refine mem_residuals_iff.2 ⟨?_, List.replicate n true, ?_⟩
    · intro hbot
      have hconst : ωSequence.const true ∈ energyObj basicEnergyAct (n : ℤ) := by
        rw [mem_energyObj]
        intro k
        rw [take_const_eq, hrep_true]; omega
      rw [hbot] at hconst
      exact hconst
    · rcases leftQuotient_energyObj basicEnergyAct 0 (List.replicate n true) with ⟨_, heq⟩ | hbot
      · rw [heq, hrep_true]; simp
      · exfalso
        have hconst : ωSequence.const true ∈ leftQuotient (energyObj basicEnergyAct 0)
            (List.replicate n true) := by
          rw [mem_leftQuotient, mem_energyObj]
          intro k
          have htake : ((List.replicate n true) ++ω ωSequence.const true).take k =
              List.replicate k true := by
            apply List.ext_getElem (by simp [ωSequence.length_take])
            intro i hi _
            rw [ωSequence.take_get, List.getElem_replicate]
            by_cases hin : i < n
            · rw [ωSequence.get_append_left i _ _ (by simp; omega), List.getElem_replicate]
            · rw [ωSequence.get_append_right' (by simp; omega)]; rfl
          rw [htake, hrep_true]; omega
        rw [hbot] at hconst
        exact hconst
  have hinj : Function.Injective (fun n : ℕ ↦ energyObj basicEnergyAct (n : ℤ)) := by
    intro n₁ n₂ heq
    by_contra hne
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this heq.symm (Ne.symm hne) (by omega)
    let w : ωSequence Bool := List.replicate n₂ false ++ω ωSequence.const true
    have hw2 : w ∈ energyObj basicEnergyAct (n₂ : ℤ) := by
      rw [mem_energyObj]
      intro k
      by_cases hk : k ≤ n₂
      · rw [ωSequence.take_append_of_le_length k _ _ (by simp; omega), List.take_replicate,
          Nat.min_eq_left hk, hrep_false]
        omega
      · rw [take_append_ge _ _ (by simp; omega), take_const_eq, energyLevel_append,
          hrep_false, hrep_true]
        omega
    have heq' : energyObj basicEnergyAct (n₁ : ℤ) = energyObj basicEnergyAct (n₂ : ℤ) := heq
    have hw1 : w ∈ energyObj basicEnergyAct (n₁ : ℤ) := heq' ▸ hw2
    have hneg := (mem_energyObj.1 hw1) n₂
    rw [ωSequence.take_append_of_le_length n₂ _ _ (by simp), List.take_replicate,
      Nat.min_self, hrep_false] at hneg
    omega
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-! ### Section 5: Generalized Safety Games -/

/-- The **generalized safety objective** with `k` colors (`main.tex:832-833`):
alphabet `Option (Fin k)` where `none` represents the uncolored letter `⊥` and `some i`
represents color `i`, winning iff at least one color `i : Fin k` is never seen. -/
def genSafetyObj (k : ℕ) : ωLanguage (Option (Fin k)) :=
  ⟨{ w | ∃ i : Fin k, ∀ n : ℕ, w n ≠ some i }⟩

/-- Membership characterization of `genSafetyObj`. -/
theorem mem_genSafetyObj {k : ℕ} {w : ωSequence (Option (Fin k))} :
    w ∈ genSafetyObj k ↔ ∃ i : Fin k, ∀ n : ℕ, w n ≠ some i :=
  Iff.rfl

/-- Every generalized safety objective is a safety objective (`main.tex:834`). -/
theorem isSafety_genSafetyObj (k : ℕ) : (genSafetyObj k).IsSafety := by
  have heq : genSafetyObj k = safeObj { u : List (Option (Fin k)) | ∀ i : Fin k, some i ∈ u } := by
    apply ωLanguage.mem_ext
    intro w
    rw [mem_genSafetyObj, mem_safeObj]
    simp only [Set.mem_ofPred_eq, not_forall]
    constructor
    · rintro ⟨i, hi⟩ m
      refine ⟨i, fun hmem ↦ ?_⟩
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, _, hj⟩ := hmem
      rw [ωSequence.take_get] at hj
      exact hi j hj
    · intro h
      by_contra hall
      push Not at hall
      let M : ℕ := Finset.univ.sup (fun i : Fin k ↦ (hall i).choose)
      obtain ⟨i, hi⟩ := h M
      apply hi
      rw [List.mem_iff_getElem]
      have hle : (hall i).choose ≤ M := Finset.le_sup (f := fun j : Fin k ↦ (hall j).choose)
        (Finset.mem_univ i)
      refine ⟨(hall i).choose, by simp [ωSequence.length_take]; omega, ?_⟩
      rw [ωSequence.take_get]
      exact (hall i).choose_spec
  rw [heq]
  exact isSafety_safeObj _

/-- `none` (`⊥`) is a neutral letter for `genSafetyObj k` (`main.tex:832`). -/
theorem hasNeutralLetter_genSafetyObj (k : ℕ) : HasNeutralLetter (genSafetyObj k) := by
  refine hasNeutralLetter_iff.2 ⟨none, fun u ↦ ωLanguage.mem_ext fun w ↦ ?_⟩
  simp only [mem_leftQuotient, mem_genSafetyObj]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, fun n ↦ ?_⟩
    by_cases hn : n < u.length
    · have h1 := hi n
      rwa [ωSequence.get_append_left n _ _ (by simp; omega),
        List.getElem_append_left hn, ← ωSequence.get_append_left n u w hn] at h1
    · have h1 := hi (n + 1)
      rw [ωSequence.get_append_right' (by simp; omega)] at h1
      rw [ωSequence.get_append_right' (by omega)]
      simpa [show n + 1 - (u.length + 1) = n - u.length by omega] using h1
  · rintro ⟨i, hi⟩
    refine ⟨i, fun n ↦ ?_⟩
    by_cases hn : n < u.length
    · rw [ωSequence.get_append_left n _ _ (by simp; omega), List.getElem_append_left hn]
      have h1 := hi n
      rwa [ωSequence.get_append_left n u w hn] at h1
    · by_cases hneq : n = u.length
      · subst hneq
        rw [ωSequence.get_append_left u.length _ _ (by simp), List.getElem_append_right le_rfl]
        simp
      · rw [ωSequence.get_append_right' (by simp; omega)]
        have h1 := hi (n - 1)
        rw [ωSequence.get_append_right' (by omega)] at h1
        simpa [show n - (u.length + 1) = n - 1 - u.length by omega] using h1

private def seenColors {k : ℕ} (u : List (Option (Fin k))) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ some i ∈ u)

private def avoidOutside {k : ℕ} (S : Finset (Fin k)) : ωLanguage (Option (Fin k)) :=
  ⟨{ w | ∃ i : Fin k, i ∉ S ∧ ∀ n : ℕ, w n ≠ some i }⟩

private theorem leftQuotient_genSafetyObj {k : ℕ} (u : List (Option (Fin k))) :
    leftQuotient (genSafetyObj k) u = avoidOutside (seenColors u) := by
  apply ωLanguage.mem_ext
  intro w
  rw [mem_leftQuotient, mem_genSafetyObj]
  change (∃ i : Fin k, ∀ n : ℕ, (u ++ω w) n ≠ some i) ↔
    ∃ i : Fin k, i ∉ seenColors u ∧ ∀ n : ℕ, w n ≠ some i
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun n ↦ ?_⟩
    · simp only [seenColors, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, hj, hget⟩ := hmem
      have hj' := hi j
      rw [ωSequence.get_append_left j u w hj] at hj'
      exact hj' hget
    · have h := hi (u.length + n)
      rwa [ωSequence.get_append_right n u w] at h
  · rintro ⟨i, hiS, hiw⟩
    simp only [seenColors, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
    refine ⟨i, fun n ↦ ?_⟩
    by_cases hn : n < u.length
    · rw [ωSequence.get_append_left n u w hn]
      intro hget
      exact hiS (hget ▸ List.getElem_mem hn)
    · rw [ωSequence.get_append_right' (by omega)]
      exact hiw (n - u.length)

private theorem avoidOutside_le_iff {k : ℕ} {S₁ S₂ : Finset (Fin k)} :
    avoidOutside S₁ ≤ avoidOutside S₂ ↔ S₂ ⊆ S₁ := by
  constructor
  · intro hle i hi2
    by_contra hi1
    let u : List (Option (Fin k)) := (Finset.univ.erase i).toList.map some
    let w : ωSequence (Option (Fin k)) := u ++ω ωSequence.const none
    have hw1 : w ∈ avoidOutside S₁ := by
      refine ⟨i, hi1, fun n ↦ ?_⟩
      by_cases hn : n < u.length
      · rw [ωSequence.get_append_left n u _ hn]
        have hmem : u[n] ∈ u := List.getElem_mem hn
        simp only [u, List.mem_map, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ,
          and_true] at hmem
        obtain ⟨j, hjne, hj⟩ := hmem
        rw [← hj]
        exact fun heq ↦ hjne (Option.some.inj heq)
      · rw [ωSequence.get_append_right' (by omega)]
        simp
    obtain ⟨j, hj2, hjw⟩ := hle hw1
    have hjeq : j = i := by
      by_contra hjne
      have hmem : some j ∈ u := by
        simp only [u, List.mem_map, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ,
          and_true]
        exact ⟨j, hjne, rfl⟩
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨idx, hidx, hget⟩ := hmem
      have h := hjw idx
      rw [ωSequence.get_append_left idx u _ hidx] at h
      exact h hget
    exact hj2 (hjeq ▸ hi2)
  · rintro hsub w ⟨i, hi1, hiw⟩
    exact ⟨i, fun hi2 ↦ hi1 (hsub hi2), hiw⟩

private theorem avoidOutside_mem_residuals_iff {k : ℕ} {S : Finset (Fin k)} :
    avoidOutside S ∈ residuals (genSafetyObj k) ↔ S ≠ Finset.univ := by
  constructor
  · intro hmem rfl
    obtain ⟨hne, _, _⟩ := mem_residuals_iff.1 hmem
    apply hne
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.notMem_bot, iff_false]
    rintro ⟨i, hi, _⟩
    exact hi (Finset.mem_univ i)
  · intro hne
    let u : List (Option (Fin k)) := S.toList.map some
    have hseen : seenColors u = S := by
      ext i
      simp [seenColors, u]
    refine mem_residuals_iff.2 ⟨?_, u, by rw [leftQuotient_genSafetyObj, hseen]⟩
    intro hbot
    have hex : ∃ i : Fin k, i ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.2 hall)
    obtain ⟨i, hi⟩ := hex
    have hw : ωSequence.const none ∈ avoidOutside S := ⟨i, hi, fun _ ↦ by simp⟩
    rw [hbot] at hw
    exact hw

/-- The residual set of `genSafetyObj k` is finite (regular, of cardinality `2^k - 1` for
`k > 0`; `main.tex:835`). -/
theorem residuals_genSafetyObj_finite (k : ℕ) : (residuals (genSafetyObj k)).Finite := by
  have hsub : residuals (genSafetyObj k) ⊆ Set.range (avoidOutside (k := k)) := by
    intro L hL
    obtain ⟨_, u, rfl⟩ := mem_residuals_iff.1 hL
    exact ⟨seenColors u, (leftQuotient_genSafetyObj u).symm⟩
  exact (Set.finite_range _).subset hsub

/-- **Section 5 (`main.tex:836`)**: for `0 < k`, the width of `(Res(genSafetyObj k), ⊆)` equals
the central binomial coefficient `Nat.choose k (k / 2)`, by Sperner's theorem. -/
theorem posetWidth_residuals_genSafetyObj {k : ℕ} (hk : 0 < k) :
    posetWidth (residuals (genSafetyObj k)) = Nat.choose k (k / 2) := by
  apply le_antisymm
  · rw [posetWidth_le_nat_iff]
    intro t hts hanti
    classical
    have hex : ∀ L ∈ t, ∃ S : Finset (Fin k), avoidOutside S = L := by
      intro L hL
      obtain ⟨_, u, rfl⟩ := mem_residuals_iff.1 (hts hL)
      exact ⟨seenColors u, (leftQuotient_genSafetyObj u).symm⟩
    let toSet : ωLanguage (Option (Fin k)) → Finset (Fin k) := fun L ↦
      if hL : L ∈ t then (hex L hL).choose else ∅
    have htoSet_eq : ∀ L ∈ t, avoidOutside (toSet L) = L := fun L hL ↦ by
      simp only [toSet, hL, ↓reduceDIte]
      exact (hex L hL).choose_spec
    have hinj : Set.InjOn toSet (t : Set (ωLanguage (Option (Fin k)))) := by
      intro L₁ hL₁ L₂ hL₂ heq
      rw [← htoSet_eq L₁ hL₁, ← htoSet_eq L₂ hL₂, heq]
    let 𝒜 : Finset (Finset (Fin k)) := t.image toSet
    have h𝒜_anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin k))) := by
      intro S₁ hS₁ S₂ hS₂ hne hsub
      simp only [𝒜, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hS₁ hS₂
      obtain ⟨L₁, hL₁, rfl⟩ := hS₁
      obtain ⟨L₂, hL₂, rfl⟩ := hS₂
      have hLne : L₂ ≠ L₁ := fun h ↦ hne (congrArg toSet h.symm)
      have hLle : L₂ ≤ L₁ := by
        rw [← htoSet_eq L₁ hL₁, ← htoSet_eq L₂ hL₂]
        exact avoidOutside_le_iff.2 hsub
      exact hanti hL₂ hL₁ hLne hLle
    have hsperner := IsAntichain.sperner h𝒜_anti
    simp only [Fintype.card_fin] at hsperner
    calc
      t.card = 𝒜.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ k.choose (k / 2) := hsperner
  · -- Lower bound: `Finset.powersetCard (k / 2) Finset.univ` maps to an antichain of proper
    -- subsets (since `k / 2 < k` for `0 < k`) of cardinality `k.choose (k / 2)`.
    let ℬ : Finset (Finset (Fin k)) := Finset.powersetCard (k / 2) Finset.univ
    let img : Set (ωLanguage (Option (Fin k))) := avoidOutside '' (ℬ : Set (Finset (Fin k)))
    have hinj : Set.InjOn (avoidOutside (k := k)) (ℬ : Set (Finset (Fin k))) := by
      intro S₁ _ S₂ _ heq
      exact le_antisymm (avoidOutside_le_iff.1 (le_of_eq heq.symm))
        (avoidOutside_le_iff.1 (le_of_eq heq))
    have hsub : img ⊆ residuals (genSafetyObj k) := by
      rintro L ⟨S, hS, rfl⟩
      rw [avoidOutside_mem_residuals_iff]
      intro huniv
      have hcard : S.card = k / 2 := (Finset.mem_powersetCard.1 hS).2
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hanti : IsAntichain (· ≤ ·) img := by
      rintro L₁ ⟨S₁, hS₁, rfl⟩ L₂ ⟨S₂, hS₂, rfl⟩ hne hle
      have hsubS : S₂ ⊆ S₁ := avoidOutside_le_iff.1 hle
      have hc1 : S₁.card = k / 2 := (Finset.mem_powersetCard.1 hS₁).2
      have hc2 : S₂.card = k / 2 := (Finset.mem_powersetCard.1 hS₂).2
      have heq : S₂ = S₁ := Finset.eq_of_subset_of_card_le hsubS (by omega)
      exact hne (congrArg avoidOutside heq.symm)
    have hcard : img.encard = (k.choose (k / 2) : ℕ∞) := by
      rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
      simp [ℬ]
    exact hcard ▸ encard_le_posetWidth hsub hanti

/-- Exact memory requirement of `genSafetyObj k` over all arenas for `0 < k`
(`main.tex:890-895`). -/
theorem mem_genSafetyObj_eq {k : ℕ} (hk : 0 < k) :
    mem.{0, v} (genSafetyObj k) = Nat.choose k (k / 2) := by
  have : Finite (residuals (genSafetyObj k)) :=
    Set.Finite.to_subtype (residuals_genSafetyObj_finite k)
  have hwf : WellFounded
      ((· < ·) : residuals (genSafetyObj k) → residuals (genSafetyObj k) → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  rw [mem_eq_posetWidth_of_wellFounded_of_neutral (isSafety_genSafetyObj k)
    (hasNeutralLetter_genSafetyObj k) hwf, posetWidth_residuals_genSafetyObj hk]

/-- Exact finite-degree memory requirement of `genSafetyObj k` for `0 < k`
(`main.tex:890-895`). -/
theorem memFD_genSafetyObj_eq {k : ℕ} (hk : 0 < k) :
    memFD.{0, v} (genSafetyObj k) = Nat.choose k (k / 2) := by
  rw [memFD_eq_posetWidth_of_neutral (isSafety_genSafetyObj k)
    (hasNeutralLetter_genSafetyObj k), posetWidth_residuals_genSafetyObj hk]

/-- **Corollary, part 1 (`main.tex:890-892`)**: for every generalized safety game with `k` colors,
if Eve has a winning strategy, she has a winning memory strategy using at most
`Nat.choose k (k / 2)` memory states. -/
theorem genSafety_upper_bound (k : ℕ) (𝒜 : Arena.{0, v} (Option (Fin k))) (v₀ : 𝒜.V)
    (hwin : EveWins 𝒜 (genSafetyObj k) v₀) :
    ∃ (ℳ : Memory.{0, v, 0} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
      ν.toEveStrategy.IsWinning (genSafetyObj k) v₀ ∧
      ENat.card ℳ.State ≤ Nat.choose k (k / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    have hbot : genSafetyObj 0 = ⊥ := by
      apply ωLanguage.mem_ext
      intro w
      simp only [mem_genSafetyObj, ωLanguage.notMem_bot, iff_false, not_exists]
      intro i; exact Fin.elim0 i
    exact not_eveWins_bot 𝒜 v₀ (hbot ▸ hwin)
  · obtain ⟨ℳ, ν, hν, hcard⟩ := upper_bound_tight_regular (isSafety_genSafetyObj k)
      (residuals_genSafetyObj_finite k) 𝒜 v₀ hwin
    rw [posetWidth_residuals_genSafetyObj hk] at hcard
    exact ⟨ℳ, ν, hν, hcard⟩

/-- **Corollary, part 2 (`main.tex:894`)**: for every `k > 0`, there exists a finite-degree
generalized safety game with `k` colors where Eve has a winning strategy using exactly
`Nat.choose k (k / 2)` memory states, and none using strictly fewer states. -/
theorem genSafety_lower_bound {k : ℕ} (hk : 0 < k) :
    ∃ (𝒜 : Arena.{0, v} (Option (Fin k))) (_ : 𝒜.FiniteDegree) (v₀ : 𝒜.V),
      EveWins 𝒜 (genSafetyObj k) v₀ ∧
      (∃ (ℳ : Memory.{0, v, 0} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
        ν.toEveStrategy.IsWinning (genSafetyObj k) v₀ ∧
        ENat.card ℳ.State = Nat.choose k (k / 2)) ∧
      ∀ (ℳ : Memory.{0, v, v} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
        ν.toEveStrategy.IsWinning (genSafetyObj k) v₀ →
        (Nat.choose k (k / 2) : ℕ∞) ≤ ENat.card ℳ.State := by
  have hne : genSafetyObj k ≠ ⊥ := by
    intro hbot
    have hw : ωSequence.const none ∈ genSafetyObj k := ⟨⟨0, hk⟩, fun _ ↦ by simp⟩
    rw [hbot] at hw
    exact hw
  obtain ⟨𝒜, hfd, v₀, hwin, hlb⟩ := lower_bound_of_neutral.{0, v}
    (isSafety_genSafetyObj k) hne (hasNeutralLetter_genSafetyObj k)
  rw [posetWidth_residuals_genSafetyObj hk] at hlb
  obtain ⟨ℳ, ν, hν, hle⟩ := genSafety_upper_bound k 𝒜 v₀ hwin
  -- Lift `ℳ` to universe `v` to match `hlb`'s universe-`v` quantification and deduce equality.
  let ℳv : Memory.{0, v, v} 𝒜 :=
    { State := ULift.{v} ℳ.State
      init := ⟨ℳ.init⟩
      update := fun st e ↦ ⟨ℳ.update st.down e⟩ }
  let νv : MemoryStrategy 𝒜 ℳv :=
    { nextMove := fun x st ↦ ν.nextMove x st.down
      src_nextMove := fun x st hx ↦ ν.src_nextMove x st.down hx }
  have hstar_v : ∀ h : List 𝒜.E, ℳv.updateStar h = ⟨ℳ.updateStar h⟩ := by
    intro h
    rw [Memory.updateStar_eq_foldl, Memory.updateStar_eq_foldl]
    suffices ∀ (s : ℳ.State) (l : List 𝒜.E),
        l.foldl ℳv.update ⟨s⟩ = ⟨l.foldl ℳ.update s⟩ from this ℳ.init h
    intro s l
    induction l generalizing s with
    | nil => rfl
    | cons e es ih => exact ih (ℳ.update s e)
  have hνv : νv.toEveStrategy.IsWinning (genSafetyObj k) v₀ := by
    rw [isWinning_iff_consistent]
    intro π hπ
    apply (isWinning_iff_consistent.1 hν) π
    refine playConsistentWith_iff.2 ⟨hπ.isPlayFrom, fun n hn ↦ ?_⟩
    have hs := hπ.step_eve n hn
    rw [MemoryStrategy.toEveStrategy_next, hstar_v] at hs
    rw [MemoryStrategy.toEveStrategy_next]
    exact hs
  have hge : (Nat.choose k (k / 2) : ℕ∞) ≤ ENat.card ℳ.State := by
    have h := hlb ℳv νv hνv
    rwa [show ENat.card ℳv.State = ENat.card ℳ.State from ENat.card_congr Equiv.ulift] at h
  exact ⟨𝒜, hfd, v₀, hwin, ⟨ℳ, ν, hν, le_antisymm hle hge⟩, hlb⟩

/-! ### Section 5: Games with Counters (Boundedness Games) -/

/-- The counter value obtained by applying a finite sequence of counter actions `act : A → ℕ → ℕ`
starting from initial counter value `c₀ : ℕ`. -/
def counterVal {A : Type u} (act : A → ℕ → ℕ) (c₀ : ℕ) (u : List A) : ℕ :=
  u.foldl (fun c a ↦ act a c) c₀

/-- Unfolding characterization of `counterVal`. -/
theorem counterVal_eq_foldl {A : Type u} (act : A → ℕ → ℕ) (c₀ : ℕ) (u : List A) :
    counterVal act c₀ u = u.foldl (fun c a ↦ act a c) c₀ := by
  simp [counterVal]

/-- The **boundedness objective** `W_N` (`main.tex:901`): infinite words along which the counter
value remains bounded by `N` at every step. -/
def boundednessObj {A : Type u} (N : ℕ) (act : A → ℕ → ℕ) (c₀ : ℕ) : ωLanguage A :=
  ⟨{ w | ∀ k : ℕ, counterVal act c₀ (w.take k) ≤ N }⟩

/-- Membership characterization of `boundednessObj`. -/
theorem mem_boundednessObj {A : Type u} {N : ℕ} {act : A → ℕ → ℕ} {c₀ : ℕ} {w : ωSequence A} :
    w ∈ boundednessObj N act c₀ ↔ ∀ k : ℕ, counterVal act c₀ (w.take k) ≤ N :=
  Iff.rfl

private theorem counterVal_append {A : Type u} (act : A → ℕ → ℕ) (c₀ : ℕ) (u v : List A) :
    counterVal act c₀ (u ++ v) = counterVal act (counterVal act c₀ u) v :=
  List.foldl_append

private theorem counterVal_mono {A : Type u} {act : A → ℕ → ℕ} (hmono : ∀ a, Monotone (act a))
    {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) (u : List A) :
    counterVal act c₁ u ≤ counterVal act c₂ u := by
  induction u generalizing c₁ c₂ with
  | nil => exact hc
  | cons a u ih => exact ih (hmono a hc)

/-- Every boundedness objective is a safety objective (`main.tex:911`). -/
theorem isSafety_boundednessObj {A : Type u} (N : ℕ) (act : A → ℕ → ℕ) (c₀ : ℕ) :
    (boundednessObj N act c₀).IsSafety := by
  by_cases h0 : c₀ ≤ N
  · have heq : boundednessObj N act c₀ = safeObj { u : List A | N < counterVal act c₀ u } := by
      apply ωLanguage.mem_ext
      intro w
      rw [mem_boundednessObj, mem_safeObj]
      simp only [Set.mem_ofPred_eq, not_lt]
      constructor
      · intro h i; exact h (i + 1)
      · intro h k
        cases k with
        | zero => simpa [counterVal] using h0
        | succ i => exact h i
    rw [heq]
    exact isSafety_safeObj _
  · have heq : boundednessObj N act c₀ = safeObj (Set.univ : Set (List A)) := by
      apply ωLanguage.mem_ext
      intro w
      rw [mem_boundednessObj, mem_safeObj]
      simp only [Set.mem_univ, not_true_eq_false, forall_const, iff_false, not_forall]
      exact ⟨0, h0⟩
    rw [heq]
    exact isSafety_safeObj _

/-- For monotone counter actions, larger initial counter value gives a smaller boundedness
objective (antitone). -/
theorem boundednessObj_anti {A : Type u} {N : ℕ} {act : A → ℕ → ℕ}
    (hmono : ∀ a, Monotone (act a)) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    boundednessObj N act c₂ ≤ boundednessObj N act c₁ :=
  fun _ hw k ↦ (counterVal_mono hmono hc _).trans (hw k)

private theorem leftQuotient_boundednessObj {A : Type u} (N : ℕ) (act : A → ℕ → ℕ)
    (c₀ : ℕ) (u : List A) :
    (∀ j ≤ u.length, counterVal act c₀ (u.take j) ≤ N) ∧
      leftQuotient (boundednessObj N act c₀) u = boundednessObj N act (counterVal act c₀ u) ∨
    leftQuotient (boundednessObj N act c₀) u = ⊥ := by
  by_cases hok : ∀ j ≤ u.length, counterVal act c₀ (u.take j) ≤ N
  · left
    refine ⟨hok, ωLanguage.mem_ext fun w ↦ ?_⟩
    rw [mem_leftQuotient, mem_boundednessObj, mem_boundednessObj]
    constructor
    · intro h k
      have hk := h (u.length + k)
      rw [take_append_ge u w (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        counterVal_append] at hk
      exact hk
    · intro h k
      by_cases hku : k ≤ u.length
      · rw [ωSequence.take_append_of_le_length k u w hku]
        exact hok k hku
      · rw [take_append_ge u w (by omega), counterVal_append]
        exact h (k - u.length)
  · right
    push Not at hok
    obtain ⟨j, hj, hgt⟩ := hok
    apply ωLanguage.mem_ext
    intro w
    rw [mem_leftQuotient, mem_boundednessObj]
    simp only [ωLanguage.notMem_bot, iff_false, not_forall]
    refine ⟨j, ?_⟩
    rw [ωSequence.take_append_of_le_length j u w hj]
    exact not_le_of_gt hgt

/-- Every boundedness objective is regular (its residual set has cardinality at most `N + 1`,
`main.tex:911`). -/
theorem residuals_boundednessObj_finite {A : Type u} (N : ℕ) (act : A → ℕ → ℕ) (c₀ : ℕ) :
    (residuals (boundednessObj N act c₀)).Finite := by
  have hsub : residuals (boundednessObj N act c₀) ⊆
      Set.range (fun c : Fin (N + 1) ↦ boundednessObj N act c.1) := by
    intro L hL
    obtain ⟨hne, u, rfl⟩ := mem_residuals_iff.1 hL
    rcases leftQuotient_boundednessObj N act c₀ u with ⟨hok, heq⟩ | hbot
    · have hle : counterVal act c₀ u ≤ N := by
        simpa [List.take_length] using hok u.length le_rfl
      exact ⟨⟨counterVal act c₀ u, by omega⟩, heq.symm⟩
    · exact (hne hbot).elim
  exact (Set.finite_range _).subset hsub

/-- For monotone counter actions, `(Res(boundednessObj N act c₀), ⊆)` is linearly ordered. -/
theorem isChain_residuals_boundednessObj {A : Type u} {N : ℕ} {act : A → ℕ → ℕ}
    (hmono : ∀ a, Monotone (act a)) (c₀ : ℕ) :
    IsChain (· ≤ ·) (residuals (boundednessObj N act c₀)) := by
  intro L₁ hL₁ L₂ hL₂ _
  obtain ⟨hne₁, u₁, hu₁⟩ := mem_residuals_iff.1 hL₁
  obtain ⟨hne₂, u₂, hu₂⟩ := mem_residuals_iff.1 hL₂
  rcases leftQuotient_boundednessObj N act c₀ u₁ with ⟨_, h1⟩ | hbot1
  · rcases leftQuotient_boundednessObj N act c₀ u₂ with ⟨_, h2⟩ | hbot2
    · rw [hu₁, h1, hu₂, h2]
      rcases le_total (counterVal act c₀ u₁) (counterVal act c₀ u₂) with hle | hle
      · exact Or.inr (boundednessObj_anti hmono hle)
      · exact Or.inl (boundednessObj_anti hmono hle)
    · exact (hne₂ (hu₂.trans hbot2)).elim
  · exact (hne₁ (hu₁.trans hbot1)).elim

/-- **Corollary (`main.tex:913-915`)**: boundedness games with monotone counter actions are
half-positional over all arenas (finite or infinite degree). -/
theorem boundedness_games_halfPositional {A : Type u} {N : ℕ} {act : A → ℕ → ℕ}
    (hmono : ∀ a, Monotone (act a)) (c₀ : ℕ) :
    IsHalfPositional.{u, v} (boundednessObj N act c₀) := by
  have : Finite (residuals (boundednessObj N act c₀)) :=
    Set.Finite.to_subtype (residuals_boundednessObj_finite N act c₀)
  exact isHalfPositional_of_wellFounded_of_isChain (isSafety_boundednessObj N act c₀)
    (Finite.wellFounded_of_trans_of_irrefl _)
    (isChain_residuals_boundednessObj hmono c₀)

/-- Boundedness games with monotone counter actions are half-positional over finite-degree
arenas. -/
theorem boundedness_games_halfPositionalFD {A : Type u} {N : ℕ} {act : A → ℕ → ℕ}
    (hmono : ∀ a, Monotone (act a)) (c₀ : ℕ) :
    IsHalfPositionalFD.{u, v} (boundednessObj N act c₀) :=
  isHalfPositionalFD_of_isChain (isSafety_boundednessObj N act c₀)
    (isChain_residuals_boundednessObj hmono c₀)

/-- Increasing a counter value to the next power of two (`main.tex:909`). -/
def nextPowTwo (c : ℕ) : ℕ :=
  if c = 0 then 1 else 2 ^ (Nat.log 2 c + 1)

/-- `nextPowTwo 0 = 1`. -/
theorem nextPowTwo_zero : nextPowTwo 0 = 1 := by
  simp [nextPowTwo]

/-- `nextPowTwo c` is strictly greater than `c`. -/
theorem lt_nextPowTwo (c : ℕ) : c < nextPowTwo c := by
  unfold nextPowTwo
  split_ifs with hc
  · omega
  · exact Nat.lt_pow_succ_log_self (by decide) c

/-- Monotonicity of the five concrete counter actions listed in `main.tex:905-909`:
unchanged (`id`), increment (`· + 1`), reset (`0`), floor-halving (`· / 2`), and
increasing to the next power of two (`nextPowTwo`). -/
theorem monotone_counter_example_actions :
    Monotone (id : ℕ → ℕ) ∧
    Monotone (fun c : ℕ ↦ c + 1) ∧
    Monotone (fun _ : ℕ ↦ (0 : ℕ)) ∧
    Monotone (fun c : ℕ ↦ c / 2) ∧
    Monotone nextPowTwo := by
  refine ⟨monotone_id, fun _ _ h ↦ by dsimp only; omega, fun _ _ _ ↦ le_rfl,
    fun _ _ h ↦ Nat.div_le_div_right h, ?_⟩
  intro a b hab
  unfold nextPowTwo
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.one_le_pow _ _ (by norm_num)
  · omega
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (Nat.log_mono_right hab) 1)

/-! ### Joint Non-Vacuity Witnesses for Main Theorems -/

/-- Non-degenerate intended-domain witness jointly satisfying all hypotheses of Theorem 1
(`memFD_eq_posetWidth_of_neutral`, `mem_eq_posetWidth_of_wellFounded_of_neutral`), Lemma 3,
Lemma 4, Lemma 5, and the Lower Bound Lemma: `genSafetyObj 3` has `3` colors plus neutral letter,
is a regular safety objective, and has width `3 = memFD = mem`. -/
theorem nonvacuity_main_theorem_neutral :
    (genSafetyObj 3).IsSafety ∧
    HasNeutralLetter (genSafetyObj 3) ∧
    (residuals (genSafetyObj 3)).Finite ∧
    posetWidth (residuals (genSafetyObj 3)) = 3 ∧
    memFD.{0, v} (genSafetyObj 3) = 3 ∧
    mem.{0, v} (genSafetyObj 3) = 3 :=
  ⟨isSafety_genSafetyObj 3,
   hasNeutralLetter_genSafetyObj 3,
   residuals_genSafetyObj_finite 3,
   by simpa using posetWidth_residuals_genSafetyObj (k := 3) (by decide),
   by simpa using memFD_genSafetyObj_eq.{v} (k := 3) (by decide),
   by simpa using mem_genSafetyObj_eq.{v} (k := 3) (by decide)⟩

/-- Non-degenerate intended-domain witness jointly satisfying all hypotheses of Lemma 4 and the
Half-Positionality Corollary on a non-regular safety objective: `energyObj basicEnergyAct 0`
has an infinite well-founded chain of residuals and is half-positional over all arenas. -/
theorem nonvacuity_energy_halfPositional :
    (energyObj basicEnergyAct 0).IsSafety ∧
    (residuals (energyObj basicEnergyAct 0)).Infinite ∧
    IsChain (· ≤ ·) (residuals (energyObj basicEnergyAct 0)) ∧
    WellFounded ((· < ·) :
      residuals (energyObj basicEnergyAct 0) → residuals (energyObj basicEnergyAct 0) → Prop) ∧
    IsHalfPositional.{0, v} (energyObj basicEnergyAct 0) :=
  ⟨isSafety_energyObj basicEnergyAct 0,
   infinite_residuals_basicEnergyObj,
   isChain_residuals_energyObj monotone_basicEnergyAct 0,
   wellFounded_residuals_energyObj monotone_basicEnergyAct 0,
   energy_games_halfPositional.{0, v} monotone_basicEnergyAct 0⟩

end

end Papers.arxiv_2212_12024
