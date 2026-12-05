module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "Abductive Reasoning in
   Intuitionistic Propositional Logic via Theorem Synthesis", arXiv:2205.05728,
   https://arxiv.org/abs/2205.05728. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
public import Papers.arxiv_2205_05728.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Dyckhoff's G4ip Calculus and Finite-Tree Kripke Completeness

This module formalizes Section 2.1 of Paul Tarau, *"Abductive Reasoning in Intuitionistic
Propositional Logic via Theorem Synthesis"* (`arXiv:2205.05728`):

- Soundness of intuitionistic natural deduction (`Cslib.Logic.PL.NaturalDeduction.Derivation`)
  with respect to arbitrary Kripke models (`kripke_sound_ctx`, `kripke_sound`), and soundness
  of classical natural deduction (`CPL`) with respect to Boolean valuations (`bool_sound_ctx`,
  `bool_sound`).
- Finite-tree rooted Kripke models (`RootedKripke`, `attachRoot`) with maximal (leaf) worlds
  (`forces_at_leaf_iff_evalBool`).
- Soundness and completeness of Roy Dyckhoff's multiset-based **G4ip** (`g4ip_iff_derivableIn_ipl`,
  `main.tex:534-566`) and set-based **G4ip** (`g4ipSet_iff_derivableIn_ipl`, `g4ipSet_iff_g4ip`,
  `main.tex:566-568`).
- Kripke completeness of `IPL` (`derivableIn_ipl_iff_kripkeValid`) and constructive rooted
  Kripke countermodel extraction (`g4ipSet_or_countermodel`).
-/

public section

universe u v

namespace Papers.arxiv_2205_05728

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction
open Cslib.Logic.PL.NaturalDeduction.Derivation

/-! ### Natural Deduction Combinators -/

/-- Implication introduction for proof-irrelevant natural deduction derivability. -/
theorem deriv_imp_intro {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (h : DerivableIn (ND T) (insert A Γ ⊢ B)) :
    DerivableIn (ND T) (Γ ⊢ .imp A B) :=
  ⟨impI Γ h.some⟩

/-- Implication elimination (modus ponens) for proof-irrelevant derivability. -/
theorem deriv_imp_elim {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (h₁ : DerivableIn (ND T) (Γ ⊢ .imp A B)) (h₂ : DerivableIn (ND T) (Γ ⊢ A)) :
    DerivableIn (ND T) (Γ ⊢ B) :=
  ⟨impE h₁.some h₂.some⟩

/-- Conjunction introduction for proof-irrelevant derivability. -/
theorem deriv_and_intro {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (h₁ : DerivableIn (ND T) (Γ ⊢ A)) (h₂ : DerivableIn (ND T) (Γ ⊢ B)) :
    DerivableIn (ND T) (Γ ⊢ .and A B) :=
  ⟨andI h₁.some h₂.some⟩

/-- Left conjunction elimination for proof-irrelevant derivability. -/
theorem deriv_and_elim₁ {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ .and A B)) :
    DerivableIn (ND T) (Γ ⊢ A) :=
  ⟨andE₁ h.some⟩

/-- Right conjunction elimination for proof-irrelevant derivability. -/
theorem deriv_and_elim₂ {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ .and A B)) :
    DerivableIn (ND T) (Γ ⊢ B) :=
  ⟨andE₂ h.some⟩

/-- Left disjunction introduction for proof-irrelevant derivability. -/
theorem deriv_or_intro₁ {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ A)) :
    DerivableIn (ND T) (Γ ⊢ .or A B) :=
  ⟨orI₁ h.some⟩

/-- Right disjunction introduction for proof-irrelevant derivability. -/
theorem deriv_or_intro₂ {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ B)) :
    DerivableIn (ND T) (Γ ⊢ .or A B) :=
  ⟨orI₂ h.some⟩

/-- Disjunction elimination for proof-irrelevant derivability. -/
theorem deriv_or_elim {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B C : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ .or A B))
    (h₁ : DerivableIn (ND T) (insert A Γ ⊢ C))
    (h₂ : DerivableIn (ND T) (insert B Γ ⊢ C)) :
    DerivableIn (ND T) (Γ ⊢ C) :=
  ⟨orE h.some h₁.some h₂.some⟩

/-- Ex falso quodlibet for proof-irrelevant derivability. -/
theorem deriv_efq {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} (A : Proposition Atom)
    (h : DerivableIn (ND T) (Γ ⊢ .falsum)) :
    DerivableIn (ND T) (Γ ⊢ A) :=
  ⟨efq A h.some⟩

/-- Assumption rule for proof-irrelevant derivability. -/
theorem deriv_ass {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} (h : A ∈ Γ) :
    DerivableIn (ND T) (Γ ⊢ A) :=
  ⟨ass h⟩

/-- Single-formula cut rule in the same context `Γ`. -/
theorem deriv_cut_single {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (hA : DerivableIn (ND T) (Γ ⊢ A)) (hB : DerivableIn (ND T) (insert A Γ ⊢ B)) :
    DerivableIn (ND T) (Γ ⊢ B) :=
  deriv_imp_elim (deriv_imp_intro hB) hA

/-- Modus ponens against an implication already present in `Γ`. -/
theorem deriv_mp_mem {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (himp : .imp A B ∈ Γ) (hA : DerivableIn (ND T) (Γ ⊢ A)) :
    DerivableIn (ND T) (Γ ⊢ B) :=
  deriv_imp_elim (deriv_ass himp) hA

/-! ### Kripke and Boolean Soundness -/

/-- Soundness of intuitionistic natural deduction with respect to arbitrary Kripke models. -/
theorem kripke_sound_ctx {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom} {A : Proposition Atom}
    (h : DerivableIn (ND (IPL Atom)) (Γ ⊢ A))
    (M : KripkeModel.{u, v} Atom) (w : M.World)
    (hΓ : ∀ φ ∈ Γ, M.Forces w φ) :
    M.Forces w A := by
  obtain ⟨D⟩ := h
  change Derivation (IPL Atom) Γ A at D
  induction D generalizing w with
  | ax hax => exact False.elim hax
  | ass hass => exact hΓ _ hass
  | efq _ _ ih => exact False.elim (ih w hΓ)
  | andI _ _ ih₁ ih₂ => exact ⟨ih₁ w hΓ, ih₂ w hΓ⟩
  | andE₁ _ ih => exact (ih w hΓ).1
  | andE₂ _ ih => exact (ih w hΓ).2
  | orI₁ _ ih => exact Or.inl (ih w hΓ)
  | orI₂ _ ih => exact Or.inr (ih w hΓ)
  | orE _ _ _ ih ih₁ ih₂ =>
    rcases ih w hΓ with hA | hB
    · exact ih₁ w fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with rfl | hmem
        · exact hA
        · exact hΓ ψ hmem
    · exact ih₂ w fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with rfl | hmem
        · exact hB
        · exact hΓ ψ hmem
  | impI _ _ ih =>
    intro w' hle hA
    exact ih w' fun ψ hψ ↦ by
      rcases Finset.mem_insert.mp hψ with rfl | hmem
      · exact hA
      · exact M.forces_mono hle (hΓ ψ hmem)
  | impE _ _ ih₁ ih₂ => exact ih₁ w hΓ w (M.le_refl w) (ih₂ w hΓ)

/-- Soundness of closed intuitionistic theorems with respect to arbitrary Kripke models. -/
theorem kripke_sound {Atom : Type u} [DecidableEq Atom] {A : Proposition Atom}
    (h : DerivableIn (ND₁ (IPL Atom)) A)
    (M : KripkeModel.{u, v} Atom) (w : M.World) :
    M.Forces w A :=
  kripke_sound_ctx h M w (fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem))

/-- Soundness of classical natural deduction (`CPL`) with respect to Boolean valuations. -/
theorem bool_sound_ctx {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom} {A : Proposition Atom}
    (h : DerivableIn (ND (CPL Atom)) (Γ ⊢ A)) (v : Atom → Bool)
    (hΓ : ∀ φ ∈ Γ, evalBool v φ = true) :
    evalBool v A = true := by
  obtain ⟨D⟩ := h
  change Derivation (CPL Atom) Γ A at D
  induction D with
  | ax hax =>
    rcases hax with ⟨B, rfl⟩
    change evalBool v (.imp (.neg (.neg B)) B) = true
    simp only [evalBool_imp, Bool.or_eq_true, Bool.not_eq_true']
    cases evalBool v B <;> simp
  | ass hass => exact hΓ _ hass
  | efq _ _ ih =>
    have hbot : evalBool v .falsum = true := ih hΓ
    simp at hbot
  | andI _ _ ih₁ ih₂ =>
    change evalBool v (.and _ _) = true
    simp [ih₁ hΓ, ih₂ hΓ]
  | andE₁ _ ih =>
    have h12 : evalBool v (.and _ _) = true := ih hΓ
    simp only [evalBool_and, Bool.and_eq_true] at h12
    exact h12.1
  | andE₂ _ ih =>
    have h12 : evalBool v (.and _ _) = true := ih hΓ
    simp only [evalBool_and, Bool.and_eq_true] at h12
    exact h12.2
  | orI₁ _ ih =>
    change evalBool v (.or _ _) = true
    simp [ih hΓ]
  | orI₂ _ ih =>
    change evalBool v (.or _ _) = true
    simp [ih hΓ]
  | orE _ _ _ ih ih₁ ih₂ =>
    have hor : evalBool v (.or _ _) = true := ih hΓ
    simp only [evalBool_or, Bool.or_eq_true] at hor
    rcases hor with hA | hB
    · exact ih₁ fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with rfl | hmem
        · exact hA
        · exact hΓ ψ hmem
    · exact ih₂ fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with rfl | hmem
        · exact hB
        · exact hΓ ψ hmem
  | @impI A B _ _ ih =>
    change evalBool v (.imp A B) = true
    simp only [evalBool_imp, Bool.or_eq_true, Bool.not_eq_true']
    cases hA : evalBool v A
    · exact Or.inl rfl
    · right
      exact ih fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with rfl | hmem
        · exact hA
        · exact hΓ ψ hmem
  | impE _ _ ih₁ ih₂ =>
    have himp : evalBool v (.imp _ _) = true := ih₁ hΓ
    have hA := ih₂ hΓ
    simp only [evalBool_imp, hA, Bool.not_true, Bool.false_or] at himp
    exact himp

/-- Every theorem of `CPL` is a classical Boolean tautology. -/
theorem bool_sound {Atom : Type u} [DecidableEq Atom] {A : Proposition Atom}
    (h : DerivableIn (ND₁ (CPL Atom)) A) :
    IsClassicalTautology A :=
  (isClassicalTautology_iff A).mpr fun v ↦
    bool_sound_ctx h v (fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem))

/-! ### Rooted Kripke Trees with Leaf Worlds -/

/-- A rooted Kripke model whose accessibility order admits maximal (leaf) worlds above every
world, used for constructive countermodel extraction and classical completeness. -/
structure RootedKripke (Atom : Type u) : Type (max u 1) where
  /-- Underlying Kripke model. -/
  model : KripkeModel.{u, 0} Atom
  /-- Distinguished root world. -/
  root : model.World
  /-- Every world reaches a maximal (leaf) world. -/
  hasLeaf : ∀ w : model.World, ∃ u : model.World, model.le w u ∧ ∀ w', model.le u w' → w' = u

/-- Accessibility relation on the disjoint union of children `cs` with a fresh root `none`. -/
@[expose] def attachRootLe {Atom : Type u} (cs : List (RootedKripke Atom)) :
    Option (Σ i : Fin cs.length, (cs[i]).model.World) →
    Option (Σ i : Fin cs.length, (cs[i]).model.World) → Prop
  | none, none => True
  | none, some ⟨i, w⟩ => (cs[i]).model.le (cs[i]).root w
  | some _, none => False
  | some ⟨i, u⟩, some ⟨j, v⟩ => ∃ h : i = j, (cs[i]).model.le u (h ▸ v)

/-- Atomic valuation on `attachRoot`: `baseAtoms` at the root `none`, child valuation inside each
child `some ⟨i, u⟩`. -/
@[expose] def attachRootVal {Atom : Type u} (baseAtoms : Atom → Prop)
    (cs : List (RootedKripke Atom)) :
    Option (Σ i : Fin cs.length, (cs[i]).model.World) → Atom → Prop
  | none, p => baseAtoms p
  | some ⟨i, u⟩, p => (cs[i]).model.val u p

/-- Construct a new rooted Kripke model by placing a fresh root (`none`) below a finite list of
child rooted Kripke models (`some ⟨i, w⟩`). -/
@[expose] def attachRoot {Atom : Type u} (baseAtoms : Atom → Prop)
    (cs : List (RootedKripke Atom))
    (hmono : ∀ c ∈ cs, ∀ p, baseAtoms p → c.model.val c.root p) :
    RootedKripke Atom where
  model :=
    { World := Option (Σ i : Fin cs.length, (cs[i]).model.World)
      le := attachRootLe cs
      le_refl := fun w ↦ by
        cases w with
        | none => trivial
        | some s => exact ⟨rfl, (cs[s.1]).model.le_refl s.2⟩
      le_trans := fun {w₁ w₂ w₃} h₁ h₂ ↦ by
        rcases w₁ with _ | ⟨i₁, u₁⟩
        · rcases w₂ with _ | ⟨i₂, u₂⟩
          · exact h₂
          · rcases w₃ with _ | ⟨i₃, u₃⟩
            · exact False.elim h₂
            · rcases h₂ with ⟨rfl, hle⟩
              exact (cs[i₂]).model.le_trans h₁ hle
        · rcases w₂ with _ | ⟨i₂, u₂⟩
          · exact False.elim h₁
          · rcases w₃ with _ | ⟨i₃, u₃⟩
            · exact False.elim h₂
            · rcases h₁ with ⟨rfl, h12⟩
              rcases h₂ with ⟨rfl, h23⟩
              exact ⟨rfl, (cs[i₁]).model.le_trans h12 h23⟩
      val := attachRootVal baseAtoms cs
      val_mono := fun {w₁ w₂ p} hle hv ↦ by
        rcases w₁ with _ | ⟨i₁, u₁⟩
        · rcases w₂ with _ | ⟨i₂, u₂⟩
          · exact hv
          · exact (cs[i₂]).model.val_mono hle
              (hmono cs[i₂] (List.getElem_mem i₂.isLt) p hv)
        · rcases w₂ with _ | ⟨i₂, u₂⟩
          · exact False.elim hle
          · rcases hle with ⟨rfl, h12⟩
            exact (cs[i₁]).model.val_mono h12 hv }
  root := none
  hasLeaf := fun w ↦ by
    rcases w with _ | ⟨i, v⟩
    · by_cases hlen : cs.length = 0
      · refine ⟨none, trivial, ?_⟩
        intro w' _
        rcases w' with _ | ⟨j, _⟩
        · rfl
        · exfalso; have := j.isLt; omega
      · have hpos : 0 < cs.length := Nat.pos_of_ne_zero hlen
        let i0 : Fin cs.length := ⟨0, hpos⟩
        obtain ⟨u, hle, hleaf⟩ := (cs[i0]).hasLeaf (cs[i0]).root
        refine ⟨some ⟨i0, u⟩, hle, ?_⟩
        intro w' hw'
        rcases w' with _ | ⟨j, w₂⟩
        · exact False.elim hw'
        · rcases hw' with ⟨hj, h12⟩
          subst hj
          have hw₂ : w₂ = u := hleaf w₂ h12
          subst hw₂
          rfl
    · obtain ⟨u, hle, hleaf⟩ := (cs[i]).hasLeaf v
      refine ⟨some ⟨i, u⟩, ⟨rfl, hle⟩, ?_⟩
      intro w' hw'
      rcases w' with _ | ⟨j, w₂⟩
      · exact False.elim hw'
      · rcases hw' with ⟨hj, h12⟩
        subst hj
        have hw₂ : w₂ = u := hleaf w₂ h12
        subst hw₂
        rfl

/-- Submodel forcing preservation inside `attachRoot`: worlds in child `cs[i]` force the exact
same formulas as in `cs[i]`. -/
theorem attachRoot_forces_some_iff {Atom : Type u} (baseAtoms : Atom → Prop)
    (cs : List (RootedKripke Atom))
    (hmono : ∀ c ∈ cs, ∀ p, baseAtoms p → c.model.val c.root p)
    (i : Fin cs.length) (w : (cs[i]).model.World) (φ : Proposition Atom) :
    (attachRoot baseAtoms cs hmono).model.Forces (some ⟨i, w⟩) φ ↔
      (cs[i]).model.Forces w φ := by
  induction φ generalizing w with
  | atom p => exact Iff.rfl
  | falsum => exact Iff.rfl
  | and a b iha ihb => exact and_congr (iha w) (ihb w)
  | or a b iha ihb => exact or_congr (iha w) (ihb w)
  | imp a b iha ihb =>
    constructor
    · intro h w' hle ha
      exact (ihb w').mp (h (some ⟨i, w'⟩) ⟨rfl, hle⟩ ((iha w').mpr ha))
    · intro h w' hle ha
      cases w' with
      | none => exact False.elim hle
      | some s' =>
        rcases hle with ⟨rfl, h12⟩
        exact (ihb s'.2).mpr (h s'.2 h12 ((iha s'.2).mp ha))

/-- At any maximal (leaf) world `u`, Kripke forcing agrees with classical Boolean evaluation for
any Boolean valuation `v` agreeing with `M.val u`. -/
theorem forces_at_leaf_iff_evalBool {Atom : Type u} (M : KripkeModel.{u, 0} Atom)
    (u : M.World) (hleaf : ∀ w', M.le u w' → w' = u)
    (v : Atom → Bool) (hv : ∀ p, v p = true ↔ M.val u p) (φ : Proposition Atom) :
    M.Forces u φ ↔ evalBool v φ = true := by
  induction φ with
  | atom p => simpa using (hv p).symm
  | falsum => simp
  | and a b iha ihb => simp [KripkeModel.forces_and_iff, iha, ihb]
  | or a b iha ihb => simp [KripkeModel.forces_or_iff, iha, ihb]
  | imp a b iha ihb =>
    simp only [KripkeModel.forces_imp_iff, evalBool_imp, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h
      by_cases ha : evalBool v a = true
      · exact Or.inr (ihb.mp (h u (M.le_refl u) (iha.mpr ha)))
      · exact Or.inl (Bool.eq_false_iff.mpr ha)
    · intro h w' hle ha
      have hwu : w' = u := hleaf w' hle
      subst hwu
      rcases h with hfa | htb
      · have hta := iha.mp ha
        rw [hfa] at hta
        exact Bool.noConfusion hta
      · exact ihb.mpr htb

/-! ### Base-3 Exponential Measure Arithmetic Helpers -/

/-- Base-3 multiset step inequality: two strictly smaller powers sum to less than `3 ^ c`. -/
theorem two_mul_three_pow_lt {a b c : ℕ} (ha : a < c) (hb : b < c) :
    3 ^ a + 3 ^ b < 3 ^ c := by
  have h1 : 3 ^ a ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 ^ b ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 ^ (c - 1) * 3 = 3 ^ c := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hpos : 0 < 3 ^ (c - 1) := Nat.pow_pos (by omega)
  omega

/-- Base-3 nested-implication step inequality for `L→→` countermodel extraction. -/
theorem three_terms_pow_lt {a b c d : ℕ} (ha : a + 2 ≤ d) (hb : b + 2 ≤ d)
    (hc : c + 1 ≤ d) :
    3 ^ a + 3 ^ b + 3 ^ c < 3 ^ d := by
  have h1 : 3 ^ a ≤ 3 ^ (d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 ^ b ≤ 3 ^ (d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 ^ c ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 3 ^ (d - 2) * 3 = 3 ^ (d - 1) := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have h5 : 3 ^ (d - 1) * 3 = 3 ^ d := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hpos : 0 < 3 ^ (d - 2) := Nat.pow_pos (by omega)
  omega

/-! ### Soundness, Weakening, and Completeness of Multiset **G4ip** and Set **G4ip** -/

/-- Soundness of multiset-based **G4ip** into `Cslib.Logic.PL.NaturalDeduction` (`IPL`). -/
theorem g4ip_sound {Atom : Type u} [DecidableEq Atom]
    {Γ : Multiset (Proposition Atom)} {A : Proposition Atom}
    (h : G4ip Γ A) :
    DerivableIn (ND (IPL Atom)) (Γ.toFinset ⊢ A) := by
  induction h with
  | ax Γ p => exact deriv_ass (by simp)
  | lBot Γ Δ => exact deriv_efq Δ (deriv_ass (by simp))
  | rAnd _ _ ih₁ ih₂ => exact deriv_and_intro ih₁ ih₂
  | @lAnd Γ φ ψ Δ _ ih =>
    have hsub : (φ ::ₘ ψ ::ₘ Γ).toFinset ⊆
        insert φ (insert ψ (.and φ ψ ::ₘ Γ).toFinset) := by
      intro x hx
      simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_cons]
      tauto
    have hφ : DerivableIn (ND (IPL Atom)) ((.and φ ψ ::ₘ Γ).toFinset ⊢ φ) :=
      deriv_and_elim₁ (B := ψ) (deriv_ass (by simp))
    have hψ : DerivableIn (ND (IPL Atom)) ((.and φ ψ ::ₘ Γ).toFinset ⊢ ψ) :=
      deriv_and_elim₂ (A := φ) (deriv_ass (by simp))
    exact deriv_cut_single hψ
      (deriv_cut_single (derivableIn_weaken_ctx hφ (Finset.subset_insert _ _))
        (derivableIn_weaken_ctx ih hsub))
  | rOr₁ _ ih => exact deriv_or_intro₁ ih
  | rOr₂ _ ih => exact deriv_or_intro₂ ih
  | @lOr Γ φ ψ Δ _ _ ih₁ ih₂ =>
    have hsub₁ : (φ ::ₘ Γ).toFinset ⊆ insert φ (.or φ ψ ::ₘ Γ).toFinset := by
      intro x hx; simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_cons]; tauto
    have hsub₂ : (ψ ::ₘ Γ).toFinset ⊆ insert ψ (.or φ ψ ::ₘ Γ).toFinset := by
      intro x hx; simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_cons]; tauto
    exact deriv_or_elim (A := φ) (B := ψ) (deriv_ass (by simp))
      (derivableIn_weaken_ctx ih₁ hsub₁) (derivableIn_weaken_ctx ih₂ hsub₂)
  | @rImp Γ φ ψ _ ih =>
    have hsub : (φ ::ₘ Γ).toFinset ⊆ insert φ Γ.toFinset := by
      intro x hx; simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Multiset.mem_toFinset]; exact hx
    exact deriv_imp_intro (derivableIn_weaken_ctx ih hsub)
  | @lpImp Γ p φ Δ _ ih =>
    have hsub : (.atom p ::ₘ φ ::ₘ Γ).toFinset ⊆
        insert φ (.atom p ::ₘ .imp (.atom p) φ ::ₘ Γ).toFinset := by
      intro x hx; simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_cons]; tauto
    have hφ : DerivableIn (ND (IPL Atom))
        ((.atom p ::ₘ .imp (.atom p) φ ::ₘ Γ).toFinset ⊢ φ) :=
      deriv_mp_mem (A := .atom p) (by simp) (deriv_ass (by simp))
    exact deriv_cut_single hφ (derivableIn_weaken_ctx ih hsub)
  | @lAndImp Γ φ ψ γ Δ _ ih =>
    have hsub : (.imp φ (.imp ψ γ) ::ₘ Γ).toFinset ⊆
        insert (.imp φ (.imp ψ γ)) (.imp (.and φ ψ) γ ::ₘ Γ).toFinset := by
      intro x hx; simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_cons]; tauto
    have hcur : DerivableIn (ND (IPL Atom))
        ((.imp (.and φ ψ) γ ::ₘ Γ).toFinset ⊢ .imp φ (.imp ψ γ)) :=
      deriv_imp_intro (deriv_imp_intro (deriv_mp_mem (A := .and φ ψ) (by simp)
        (deriv_and_intro (deriv_ass (by simp)) (deriv_ass (by simp)))))
    exact deriv_cut_single hcur (derivableIn_weaken_ctx ih hsub)
  | @lOrImp Γ φ ψ γ Δ _ ih =>
    have hsub : (.imp φ γ ::ₘ .imp ψ γ ::ₘ Γ).toFinset ⊆
        insert (.imp φ γ) (insert (.imp ψ γ) (.imp (.or φ ψ) γ ::ₘ Γ).toFinset) := by
      intro x hx; simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_cons]; tauto
    have h₁ : DerivableIn (ND (IPL Atom))
        ((.imp (.or φ ψ) γ ::ₘ Γ).toFinset ⊢ .imp φ γ) :=
      deriv_imp_intro (deriv_mp_mem (A := .or φ ψ) (by simp)
        (deriv_or_intro₁ (deriv_ass (by simp))))
    have h₂ : DerivableIn (ND (IPL Atom))
        ((.imp (.or φ ψ) γ ::ₘ Γ).toFinset ⊢ .imp ψ γ) :=
      deriv_imp_intro (deriv_mp_mem (A := .or φ ψ) (by simp)
        (deriv_or_intro₂ (deriv_ass (by simp))))
    exact deriv_cut_single h₂
      (deriv_cut_single (derivableIn_weaken_ctx h₁ (Finset.subset_insert _ _))
        (derivableIn_weaken_ctx ih hsub))
  | @lImpImp Γ φ ψ γ Δ _ _ ih₁ ih₂ =>
    let Γ₀ := (.imp (.imp φ ψ) γ ::ₘ Γ).toFinset
    have hsub₁ : (.imp ψ γ ::ₘ Γ).toFinset ⊆ insert (.imp ψ γ) Γ₀ := by
      intro x hx; simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Γ₀, Multiset.mem_toFinset, Multiset.mem_cons]; tauto
    have hsub₂ : (γ ::ₘ Γ).toFinset ⊆ insert γ Γ₀ := by
      intro x hx; simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx
      simp only [Finset.mem_insert, Γ₀, Multiset.mem_toFinset, Multiset.mem_cons]; tauto
    have hψγ : DerivableIn (ND (IPL Atom)) (Γ₀ ⊢ .imp ψ γ) :=
      deriv_imp_intro (deriv_mp_mem (A := .imp φ ψ) (by simp [Γ₀])
        (deriv_imp_intro (deriv_ass (by simp))))
    have hφψ : DerivableIn (ND (IPL Atom)) (Γ₀ ⊢ .imp φ ψ) :=
      deriv_cut_single hψγ (derivableIn_weaken_ctx ih₁ hsub₁)
    have hγ : DerivableIn (ND (IPL Atom)) (Γ₀ ⊢ γ) :=
      deriv_mp_mem (A := .imp φ ψ) (by simp [Γ₀]) hφψ
    exact deriv_cut_single hγ (derivableIn_weaken_ctx ih₂ hsub₂)

/-- Soundness of set-based **G4ip** into `Cslib.Logic.PL.NaturalDeduction` (`IPL`). -/
theorem g4ipSet_sound {Atom : Type u} [DecidableEq Atom]
    {Γ : Finset (Proposition Atom)} {A : Proposition Atom}
    (h : G4ipSet Γ A) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ A) := by
  induction h with
  | ax hp => exact deriv_ass hp
  | lBot hbot => exact deriv_efq _ (deriv_ass hbot)
  | rAnd _ _ ih₁ ih₂ => exact deriv_and_intro ih₁ ih₂
  | @lAnd Γ φ ψ Δ hmem _ ih =>
    have hsub : insert φ (insert ψ (Γ.erase (.and φ ψ))) ⊆ insert φ (insert ψ Γ) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto
    have hφ : DerivableIn (ND (IPL Atom)) (Γ ⊢ φ) := deriv_and_elim₁ (deriv_ass hmem)
    have hψ : DerivableIn (ND (IPL Atom)) (Γ ⊢ ψ) := deriv_and_elim₂ (deriv_ass hmem)
    exact deriv_cut_single hψ
      (deriv_cut_single (derivableIn_weaken_ctx hφ (Finset.subset_insert _ _))
        (derivableIn_weaken_ctx ih hsub))
  | rOr₁ _ ih => exact deriv_or_intro₁ ih
  | rOr₂ _ ih => exact deriv_or_intro₂ ih
  | @lOr Γ φ ψ Δ hmem _ _ ih₁ ih₂ =>
    have hsub₁ : insert φ (Γ.erase (.or φ ψ)) ⊆ insert φ Γ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto
    have hsub₂ : insert ψ (Γ.erase (.or φ ψ)) ⊆ insert ψ Γ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto
    exact deriv_or_elim (deriv_ass hmem)
      (derivableIn_weaken_ctx ih₁ hsub₁) (derivableIn_weaken_ctx ih₂ hsub₂)
  | rImp _ ih => exact deriv_imp_intro ih
  | @lpImp Γ p φ Δ hp himp _ ih =>
    have hsub : insert φ (Γ.erase (.imp (.atom p) φ)) ⊆ insert φ Γ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto
    exact deriv_cut_single (deriv_mp_mem himp (deriv_ass hp)) (derivableIn_weaken_ctx ih hsub)
  | @lAndImp Γ φ ψ γ Δ hmem _ ih =>
    have hsub : insert (.imp φ (.imp ψ γ)) (Γ.erase (.imp (.and φ ψ) γ)) ⊆
        insert (.imp φ (.imp ψ γ)) Γ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto
    have hcur : DerivableIn (ND (IPL Atom)) (Γ ⊢ .imp φ (.imp ψ γ)) :=
      deriv_imp_intro (deriv_imp_intro (deriv_mp_mem (A := .and φ ψ) (by simp [hmem])
        (deriv_and_intro (deriv_ass (by simp)) (deriv_ass (by simp)))))
    exact deriv_cut_single hcur (derivableIn_weaken_ctx ih hsub)
  | @lOrImp Γ φ ψ γ Δ hmem _ ih =>
    have hsub : insert (.imp φ γ) (insert (.imp ψ γ) (Γ.erase (.imp (.or φ ψ) γ))) ⊆
        insert (.imp φ γ) (insert (.imp ψ γ) Γ) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto
    have h₁ : DerivableIn (ND (IPL Atom)) (Γ ⊢ .imp φ γ) :=
      deriv_imp_intro (deriv_mp_mem (A := .or φ ψ) (by simp [hmem])
        (deriv_or_intro₁ (deriv_ass (by simp))))
    have h₂ : DerivableIn (ND (IPL Atom)) (Γ ⊢ .imp ψ γ) :=
      deriv_imp_intro (deriv_mp_mem (A := .or φ ψ) (by simp [hmem])
        (deriv_or_intro₂ (deriv_ass (by simp))))
    exact deriv_cut_single h₂
      (deriv_cut_single (derivableIn_weaken_ctx h₁ (Finset.subset_insert _ _))
        (derivableIn_weaken_ctx ih hsub))
  | @lImpImp Γ φ ψ γ Δ hmem _ _ ih₁ ih₂ =>
    have hsub₁ : insert (.imp ψ γ) (Γ.erase (.imp (.imp φ ψ) γ)) ⊆ insert (.imp ψ γ) Γ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto
    have hsub₂ : insert γ (Γ.erase (.imp (.imp φ ψ) γ)) ⊆ insert γ Γ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto
    have hψγ : DerivableIn (ND (IPL Atom)) (Γ ⊢ .imp ψ γ) :=
      deriv_imp_intro (deriv_mp_mem (A := .imp φ ψ) (by simp [hmem])
        (deriv_imp_intro (deriv_ass (by simp))))
    have hφψ : DerivableIn (ND (IPL Atom)) (Γ ⊢ .imp φ ψ) :=
      deriv_cut_single hψγ (derivableIn_weaken_ctx ih₁ hsub₁)
    exact deriv_cut_single (deriv_mp_mem hmem hφψ) (derivableIn_weaken_ctx ih₂ hsub₂)

/-- Weakening is admissible in multiset **G4ip**. -/
theorem g4ip_weaken {Atom : Type u} {Γ : Multiset (Proposition Atom)} {A : Proposition Atom}
    (Δ : Multiset (Proposition Atom)) (h : G4ip Γ A) :
    G4ip (Γ + Δ) A := by
  induction h with
  | ax Γ p => rw [Multiset.cons_add]; exact G4ip.ax (Γ + Δ) p
  | lBot Γ B => rw [Multiset.cons_add]; exact G4ip.lBot (Γ + Δ) B
  | rAnd _ _ ih₁ ih₂ => exact G4ip.rAnd ih₁ ih₂
  | lAnd _ ih => rw [Multiset.cons_add]; exact G4ip.lAnd (by simpa [Multiset.cons_add] using ih)
  | rOr₁ _ ih => exact G4ip.rOr₁ ih
  | rOr₂ _ ih => exact G4ip.rOr₂ ih
  | lOr _ _ ih₁ ih₂ =>
    rw [Multiset.cons_add]
    exact G4ip.lOr (by simpa [Multiset.cons_add] using ih₁)
      (by simpa [Multiset.cons_add] using ih₂)
  | rImp _ ih => exact G4ip.rImp (by simpa [Multiset.cons_add] using ih)
  | lpImp _ ih =>
    rw [Multiset.cons_add, Multiset.cons_add]
    exact G4ip.lpImp (by simpa [Multiset.cons_add] using ih)
  | lAndImp _ ih =>
    rw [Multiset.cons_add]; exact G4ip.lAndImp (by simpa [Multiset.cons_add] using ih)
  | lOrImp _ ih =>
    rw [Multiset.cons_add]; exact G4ip.lOrImp (by simpa [Multiset.cons_add] using ih)
  | lImpImp _ _ ih₁ ih₂ =>
    rw [Multiset.cons_add]
    exact G4ip.lImpImp (by simpa [Multiset.cons_add] using ih₁)
      (by simpa [Multiset.cons_add] using ih₂)

/-- Weakening is admissible in set-based **G4ip**. -/
theorem g4ipSet_weaken {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : Finset (Proposition Atom)} {A : Proposition Atom}
    (hsub : Γ ⊆ Δ) (h : G4ipSet Γ A) :
    G4ipSet Δ A := by
  induction h generalizing Δ with
  | ax hp => exact G4ipSet.ax (hsub hp)
  | lBot hbot => exact G4ipSet.lBot (hsub hbot)
  | rAnd _ _ ih₁ ih₂ => exact G4ipSet.rAnd (ih₁ hsub) (ih₂ hsub)
  | @lAnd Γ φ ψ B hmem _ ih =>
    exact G4ipSet.lAnd (hsub hmem)
      (ih (Finset.insert_subset_insert φ (Finset.insert_subset_insert ψ
        (Finset.erase_subset_erase _ hsub))))
  | rOr₁ _ ih => exact G4ipSet.rOr₁ (ih hsub)
  | rOr₂ _ ih => exact G4ipSet.rOr₂ (ih hsub)
  | @lOr Γ φ ψ B hmem _ _ ih₁ ih₂ =>
    exact G4ipSet.lOr (hsub hmem)
      (ih₁ (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ hsub)))
      (ih₂ (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ hsub)))
  | rImp _ ih => exact G4ipSet.rImp (ih (Finset.insert_subset_insert _ hsub))
  | @lpImp Γ p φ B hp himp _ ih =>
    exact G4ipSet.lpImp (hsub hp) (hsub himp)
      (ih (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ hsub)))
  | @lAndImp Γ φ ψ γ B hmem _ ih =>
    exact G4ipSet.lAndImp (hsub hmem)
      (ih (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ hsub)))
  | @lOrImp Γ φ ψ γ B hmem _ ih =>
    exact G4ipSet.lOrImp (hsub hmem)
      (ih (Finset.insert_subset_insert _
        (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ hsub))))
  | @lImpImp Γ φ ψ γ B hmem _ _ ih₁ ih₂ =>
    exact G4ipSet.lImpImp (hsub hmem)
      (ih₁ (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ hsub)))
      (ih₂ (Finset.insert_subset_insert _ (Finset.erase_subset_erase _ hsub)))

private def propWeight {Atom : Type u} (φ : Proposition Atom) : ℕ :=
  (ExtFormula.ofProposition φ).weight

private theorem propWeight_pos {Atom : Type u} (φ : Proposition Atom) : 1 ≤ propWeight φ :=
  ExtFormula.weight_pos _

private def multisetMeasure {Atom : Type u} (Γ : Multiset (Proposition Atom))
    (A : Proposition Atom) : ℕ :=
  3 ^ propWeight A + (Γ.map (fun φ ↦ 3 ^ propWeight φ)).sum

private def finsetMeasure {Atom : Type u} (Γ : Finset (Proposition Atom))
    (A : Proposition Atom) : ℕ :=
  3 ^ propWeight A + ∑ φ ∈ Γ, 3 ^ propWeight φ

private theorem finset_sum_insert_le {Atom : Type u} [DecidableEq Atom]
    (Γ : Finset (Proposition Atom)) (φ : Proposition Atom) :
    ∑ ψ ∈ insert φ Γ, 3 ^ propWeight ψ ≤ 3 ^ propWeight φ + ∑ ψ ∈ Γ, 3 ^ propWeight ψ := by
  by_cases h : φ ∈ Γ
  · rw [Finset.insert_eq_of_mem h]
    exact Nat.le_add_left _ _
  · rw [Finset.sum_insert h]

private theorem attachRoot_forces_irreducible {Atom : Type u}
    (inCtx : Proposition Atom → Prop)
    (hbot : ¬inCtx .falsum)
    (hLAnd : ¬∃ φ ψ, inCtx (.and φ ψ))
    (hLOr : ¬∃ φ ψ, inCtx (.or φ ψ))
    (hLBotImp : ¬∃ γ, inCtx (.imp .falsum γ))
    (hLAndImp : ¬∃ φ ψ γ, inCtx (.imp (.and φ ψ) γ))
    (hLOrImp : ¬∃ φ ψ γ, inCtx (.imp (.or φ ψ) γ))
    (hLpImp : ¬∃ p φ, inCtx (.atom p) ∧ inCtx (.imp (.atom p) φ))
    (cs : List (RootedKripke Atom))
    (hcsΓ : ∀ c ∈ cs, ∀ χ, inCtx χ → c.model.Forces c.root χ)
    (hcsCov : ∀ φ ψ γ, inCtx (.imp (.imp φ ψ) γ) →
      ∃ c ∈ cs, c.model.Forces c.root φ ∧ ¬c.model.Forces c.root ψ) :
    let hmono : ∀ c ∈ cs, ∀ p, inCtx (.atom p) → c.model.val c.root p :=
      fun c hc p hp ↦ hcsΓ c hc (.atom p) hp
    ∀ χ, inCtx χ → (attachRoot (fun p ↦ inCtx (.atom p)) cs hmono).model.Forces none χ := by
  intro hmono χ hχ
  cases χ with
  | atom p => exact hχ
  | falsum => exact False.elim (hbot hχ)
  | and φ ψ => exact False.elim (hLAnd ⟨φ, ψ, hχ⟩)
  | or φ ψ => exact False.elim (hLOr ⟨φ, ψ, hχ⟩)
  | imp a b =>
    cases a with
    | falsum => exact False.elim (hLBotImp ⟨b, hχ⟩)
    | and φ ψ => exact False.elim (hLAndImp ⟨φ, ψ, b, hχ⟩)
    | or φ ψ => exact False.elim (hLOrImp ⟨φ, ψ, b, hχ⟩)
    | atom p =>
      intro w' hle' hp'
      cases w' with
      | none => exact False.elim (hLpImp ⟨p, b, hp', hχ⟩)
      | some s =>
        have h1 := (attachRoot_forces_some_iff _ cs hmono s.1 s.2 (.atom p)).mp hp'
        have h2 := hcsΓ cs[s.1] (List.getElem_mem s.1.isLt) (.imp (.atom p) b) hχ s.2 hle' h1
        exact (attachRoot_forces_some_iff _ cs hmono s.1 s.2 b).mpr h2
    | imp φ ψ =>
      intro w' hle' hφψ
      cases w' with
      | none =>
        obtain ⟨c, hc, hcφ, hcψ⟩ := hcsCov φ ψ b hχ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        let fi : Fin cs.length := ⟨i, hi⟩
        have hcφ' : (attachRoot (fun p ↦ inCtx (.atom p)) cs hmono).model.Forces
            (some ⟨fi, (cs[fi]).root⟩) φ :=
          (attachRoot_forces_some_iff _ cs hmono fi (cs[fi]).root φ).mpr hcφ
        have hle_c : (attachRoot (fun p ↦ inCtx (.atom p)) cs hmono).model.le
            none (some ⟨fi, (cs[fi]).root⟩) :=
          (cs[fi]).model.le_refl (cs[fi]).root
        have hψ' := hφψ (some ⟨fi, (cs[fi]).root⟩) hle_c hcφ'
        exact False.elim (hcψ ((attachRoot_forces_some_iff _ cs hmono fi (cs[fi]).root ψ).mp hψ'))
      | some s =>
        have h1 := (attachRoot_forces_some_iff _ cs hmono s.1 s.2 (.imp φ ψ)).mp hφψ
        have h2 := hcsΓ cs[s.1] (List.getElem_mem s.1.isLt) (.imp (.imp φ ψ) b) hχ s.2 hle' h1
        exact (attachRoot_forces_some_iff _ cs hmono s.1 s.2 b).mpr h2

private theorem collect_imp_models {Atom : Type u}
    (inCtx : Proposition Atom → Prop)
    (hImpModels : ∀ φ ψ γ : Proposition Atom, inCtx (.imp (.imp φ ψ) γ) →
      ∃ M : RootedKripke Atom,
        (∀ χ, inCtx χ → M.model.Forces M.root χ) ∧
        M.model.Forces M.root φ ∧ ¬M.model.Forces M.root ψ)
    (L : List (Proposition Atom)) (hcov : ∀ χ, inCtx χ → χ ∈ L) :
    ∃ cs : List (RootedKripke Atom),
      (∀ c ∈ cs, ∀ χ, inCtx χ → c.model.Forces c.root χ) ∧
      (∀ φ ψ γ, inCtx (.imp (.imp φ ψ) γ) →
        ∃ c ∈ cs, c.model.Forces c.root φ ∧ ¬c.model.Forces c.root ψ) := by
  classical
  let impElems : List (Proposition Atom) :=
    L.filter (fun χ ↦ match χ with | .imp (.imp _ _) _ => decide (inCtx χ) | _ => false)
  suffices ∀ (K : List (Proposition Atom)),
      (∀ χ ∈ K, ∃ φ ψ γ, χ = .imp (.imp φ ψ) γ ∧ inCtx χ) →
      ∃ cs : List (RootedKripke Atom),
        (∀ c ∈ cs, ∀ χ, inCtx χ → c.model.Forces c.root χ) ∧
        (∀ φ ψ γ, .imp (.imp φ ψ) γ ∈ K →
          ∃ c ∈ cs, c.model.Forces c.root φ ∧ ¬c.model.Forces c.root ψ) by
    obtain ⟨cs, hcs₁, hcs₂⟩ := this impElems (fun χ hχ ↦ by
      simp only [impElems, List.mem_filter] at hχ
      cases χ with
      | imp a c =>
        cases a with
        | imp x y =>
          simp only [decide_eq_true_eq] at hχ
          exact ⟨x, y, c, rfl, hχ.2⟩
        | _ => simp at hχ
      | _ => simp at hχ)
    refine ⟨cs, hcs₁, fun φ ψ γ hmem ↦ hcs₂ φ ψ γ ?_⟩
    simp [impElems, hcov _ hmem, hmem]
  intro K
  induction K with
  | nil => intro _; exact ⟨[], by simp, by simp⟩
  | cons x xs ihK =>
    intro hK
    obtain ⟨cs, hcs₁, hcs₂⟩ := ihK (fun y hy ↦ hK y (List.mem_cons_of_mem _ hy))
    obtain ⟨φ, ψ, γ, rfl, hmem⟩ := hK x List.mem_cons_self
    obtain ⟨M, hMΓ, hMφ, hMψ⟩ := hImpModels φ ψ γ hmem
    refine ⟨M :: cs, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hMΓ
      · exact hcs₁ c hc'
    · intro φ' ψ' γ' hmem'
      rcases List.mem_cons.mp hmem' with heq | hmem''
      · injection heq with h1 hγ
        injection h1 with hφ hψ
        subst hφ hψ hγ
        exact ⟨M, List.mem_cons_self, hMφ, hMψ⟩
      · obtain ⟨c, hc, h1, h2⟩ := hcs₂ φ' ψ' γ' hmem''
        exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩

/-- Strong induction dichotomy for multiset **G4ip**. -/
private theorem g4ip_or_countermodel_aux {Atom : Type u} :
    ∀ (n : ℕ) (Γ : Multiset (Proposition Atom)) (A : Proposition Atom),
      multisetMeasure Γ A ≤ n →
      G4ip Γ A ∨
        ∃ M : RootedKripke Atom,
          (∀ φ ∈ Γ, M.model.Forces M.root φ) ∧ ¬M.model.Forces M.root A := by
  classical
  intro n
  induction n with
  | zero =>
    intro Γ A hle
    have hpos : 0 < 3 ^ propWeight A := Nat.pow_pos (by omega)
    simp only [multisetMeasure] at hle
    omega
  | succ n ih =>
    intro Γ A hle
    by_cases hbot : .falsum ∈ Γ
    · obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hbot
      exact Or.inl (G4ip.lBot Γ' A)
    by_cases hLAnd : ∃ φ ψ, .and φ ψ ∈ Γ
    · rcases hLAnd with ⟨φ, ψ, hmem⟩
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hm : multisetMeasure (φ ::ₘ ψ ::ₘ Γ') A ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have hlt : 3 ^ propWeight φ + 3 ^ propWeight ψ < 3 ^ propWeight (.and φ ψ) := by
          apply two_mul_three_pow_lt <;>
            simp [propWeight] <;>
            have := propWeight_pos φ <;> have := propWeight_pos ψ <;> omega
        omega
      rcases ih (φ ::ₘ ψ ::ₘ Γ') A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ip.lAnd d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        rcases Multiset.mem_cons.mp hχ with rfl | h'
        · exact ⟨hM φ (Multiset.mem_cons_self _ _),
            hM ψ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))⟩
        · exact hM χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h'))
    by_cases hLOr : ∃ φ ψ, .or φ ψ ∈ Γ
    · rcases hLOr with ⟨φ, ψ, hmem⟩
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hm₁ : multisetMeasure (φ ::ₘ Γ') A ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have : 3 ^ propWeight φ < 3 ^ propWeight (.or φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      have hm₂ : multisetMeasure (ψ ::ₘ Γ') A ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have : 3 ^ propWeight ψ < 3 ^ propWeight (.or φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih (φ ::ₘ Γ') A hm₁ with d₁ | ⟨M₁, hM₁, hM₁A⟩
      · rcases ih (ψ ::ₘ Γ') A hm₂ with d₂ | ⟨M₂, hM₂, hM₂A⟩
        · exact Or.inl (G4ip.lOr d₁ d₂)
        · refine Or.inr ⟨M₂, fun χ hχ ↦ ?_, hM₂A⟩
          rcases Multiset.mem_cons.mp hχ with rfl | h'
          · exact Or.inr (hM₂ ψ (Multiset.mem_cons_self _ _))
          · exact hM₂ χ (Multiset.mem_cons_of_mem h')
      · refine Or.inr ⟨M₁, fun χ hχ ↦ ?_, hM₁A⟩
        rcases Multiset.mem_cons.mp hχ with rfl | h'
        · exact Or.inl (hM₁ φ (Multiset.mem_cons_self _ _))
        · exact hM₁ χ (Multiset.mem_cons_of_mem h')
    by_cases hLBotImp : ∃ γ, .imp .falsum γ ∈ Γ
    · rcases hLBotImp with ⟨γ, hmem⟩
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hm : multisetMeasure Γ' A ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have : 0 < 3 ^ propWeight (.imp .falsum γ) := Nat.pow_pos (by omega)
        omega
      rcases ih Γ' A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (by
          have hw := g4ip_weaken ({.imp .falsum γ} : Multiset _) d
          rw [add_comm, Multiset.singleton_add] at hw
          exact hw)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        rcases Multiset.mem_cons.mp hχ with rfl | h'
        · exact fun _ _ hf ↦ False.elim hf
        · exact hM χ h'
    by_cases hLAndImp : ∃ φ ψ γ, .imp (.and φ ψ) γ ∈ Γ
    · rcases hLAndImp with ⟨φ, ψ, γ, hmem⟩
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hm : multisetMeasure (.imp φ (.imp ψ γ) ::ₘ Γ') A ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have : 3 ^ propWeight (.imp φ (.imp ψ γ)) < 3 ^ propWeight (.imp (.and φ ψ) γ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih (.imp φ (.imp ψ γ) ::ₘ Γ') A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ip.lAndImp d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        rcases Multiset.mem_cons.mp hχ with rfl | h'
        · intro w' hle' ⟨hφ, hψ⟩
          exact hM (.imp φ (.imp ψ γ)) (Multiset.mem_cons_self _ _) w' hle' hφ w'
            (M.model.le_refl w') hψ
        · exact hM χ (Multiset.mem_cons_of_mem h')
    by_cases hLOrImp : ∃ φ ψ γ, .imp (.or φ ψ) γ ∈ Γ
    · rcases hLOrImp with ⟨φ, ψ, γ, hmem⟩
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hm : multisetMeasure (.imp φ γ ::ₘ .imp ψ γ ::ₘ Γ') A ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have : 3 ^ propWeight (.imp φ γ) + 3 ^ propWeight (.imp ψ γ) <
            3 ^ propWeight (.imp (.or φ ψ) γ) := by
          apply two_mul_three_pow_lt <;>
            simp [propWeight] <;>
            have := propWeight_pos φ <;> have := propWeight_pos ψ <;> omega
        omega
      rcases ih (.imp φ γ ::ₘ .imp ψ γ ::ₘ Γ') A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ip.lOrImp d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        rcases Multiset.mem_cons.mp hχ with rfl | h'
        · intro w' hle' hor
          rcases hor with hφ | hψ
          · exact hM (.imp φ γ) (Multiset.mem_cons_self _ _) w' hle' hφ
          · exact hM (.imp ψ γ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
              w' hle' hψ
        · exact hM χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h'))
    by_cases hLpImp : ∃ p φ, .atom p ∈ Γ ∧ .imp (.atom p) φ ∈ Γ
    · rcases hLpImp with ⟨p, φ, hp, himp⟩
      obtain ⟨Γ₁, rfl⟩ := Multiset.exists_cons_of_mem hp
      have himp' : .imp (.atom p) φ ∈ Γ₁ := by
        rcases Multiset.mem_cons.mp himp with heq | hmem
        · cases heq
        · exact hmem
      obtain ⟨Γ₂, rfl⟩ := Multiset.exists_cons_of_mem himp'
      have hm : multisetMeasure (.atom p ::ₘ φ ::ₘ Γ₂) A ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have : 3 ^ propWeight φ < 3 ^ propWeight (.imp (.atom p) φ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih (.atom p ::ₘ φ ::ₘ Γ₂) A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ip.lpImp d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        rcases Multiset.mem_cons.mp hχ with rfl | h₁
        · exact hM (.atom p) (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
          · intro w' hle' _
            exact M.model.forces_mono hle'
              (hM φ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
          · exact hM χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h₂))
    by_cases hLImpSucc : ∃ (φ ψ γ : Proposition Atom) (Γ' : Multiset (Proposition Atom)),
        Γ = .imp (.imp φ ψ) γ ::ₘ Γ' ∧ G4ip (.imp ψ γ ::ₘ Γ') (.imp φ ψ)
    · rcases hLImpSucc with ⟨φ, ψ, γ, Γ', rfl, d₁⟩
      have hm₂ : multisetMeasure (γ ::ₘ Γ') A ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have : 3 ^ propWeight γ < 3 ^ propWeight (.imp (.imp φ ψ) γ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih (γ ::ₘ Γ') A hm₂ with d₂ | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ip.lImpImp d₁ d₂)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        rcases Multiset.mem_cons.mp hχ with rfl | h'
        · intro w' hle' _
          exact M.model.forces_mono hle' (hM γ (Multiset.mem_cons_self _ _))
        · exact hM χ (Multiset.mem_cons_of_mem h')
    cases A with
    | and φ ψ =>
      have h1 : multisetMeasure Γ φ ≤ n := by
        simp only [multisetMeasure] at hle ⊢
        have : 3 ^ propWeight φ < 3 ^ propWeight (.and φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      have h2 : multisetMeasure Γ ψ ≤ n := by
        simp only [multisetMeasure] at hle ⊢
        have : 3 ^ propWeight ψ < 3 ^ propWeight (.and φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih Γ φ h1 with d₁ | ⟨M₁, hM₁Γ, hM₁φ⟩
      · rcases ih Γ ψ h2 with d₂ | ⟨M₂, hM₂Γ, hM₂ψ⟩
        · exact Or.inl (G4ip.rAnd d₁ d₂)
        · exact Or.inr ⟨M₂, hM₂Γ, fun h ↦ hM₂ψ h.2⟩
      · exact Or.inr ⟨M₁, hM₁Γ, fun h ↦ hM₁φ h.1⟩
    | imp φ ψ =>
      have h1 : multisetMeasure (φ ::ₘ Γ) ψ ≤ n := by
        simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
        have hlt : 3 ^ propWeight ψ + 3 ^ propWeight φ < 3 ^ propWeight (.imp φ ψ) := by
          apply two_mul_three_pow_lt <;>
            simp [propWeight] <;>
            have := propWeight_pos φ <;> have := propWeight_pos ψ <;> omega
        omega
      rcases ih (φ ::ₘ Γ) ψ h1 with d | ⟨M, hMΓ, hMψ⟩
      · exact Or.inl (G4ip.rImp d)
      · refine Or.inr ⟨M, fun χ hχ ↦ hMΓ χ (Multiset.mem_cons_of_mem hχ), ?_⟩
        intro himp
        exact hMψ (himp M.root (M.model.le_refl M.root) (hMΓ φ (Multiset.mem_cons_self _ _)))
    | atom p =>
      by_cases hp : .atom p ∈ Γ
      · obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hp
        exact Or.inl (G4ip.ax Γ' p)
      · have hImpModels : ∀ φ ψ γ : Proposition Atom, .imp (.imp φ ψ) γ ∈ Γ →
            ∃ M : RootedKripke Atom,
              (∀ χ ∈ Γ, M.model.Forces M.root χ) ∧
              M.model.Forces M.root φ ∧ ¬M.model.Forces M.root ψ := by
          intro φ ψ γ hmem
          obtain ⟨Γ', hΓeq⟩ := Multiset.exists_cons_of_mem hmem
          have hnotd : ¬G4ip (.imp ψ γ ::ₘ Γ') (.imp φ ψ) := fun d ↦
            hLImpSucc ⟨φ, ψ, γ, Γ', hΓeq, d⟩
          have hm₁ : multisetMeasure (φ ::ₘ .imp ψ γ ::ₘ Γ') ψ ≤ n := by
            rw [hΓeq] at hle
            simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
            have hposP : 0 < 3 ^ propWeight (.atom p) := Nat.pow_pos (by omega)
            have hlt : 3 ^ propWeight ψ + 3 ^ propWeight φ + 3 ^ propWeight (.imp ψ γ) <
                3 ^ propWeight (.imp (.imp φ ψ) γ) := by
              apply three_terms_pow_lt <;>
                simp [propWeight] <;>
                have := propWeight_pos φ <;> have := propWeight_pos ψ <;>
                have := propWeight_pos γ <;> omega
            omega
          rcases ih (φ ::ₘ .imp ψ γ ::ₘ Γ') ψ hm₁ with d | ⟨M, hM, hMψ⟩
          · exact False.elim (hnotd (G4ip.rImp d))
          · refine ⟨M, fun χ hχ ↦ ?_, hM φ (Multiset.mem_cons_self _ _), hMψ⟩
            rw [hΓeq] at hχ
            rcases Multiset.mem_cons.mp hχ with rfl | h'
            · intro w' hle' hφψ
              have hφ' := M.model.forces_mono hle' (hM φ (Multiset.mem_cons_self _ _))
              have hψ' := hφψ w' (M.model.le_refl w') hφ'
              exact hM (.imp ψ γ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
                w' hle' hψ'
            · exact hM χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h'))
        obtain ⟨csImp, hcsImp_forces, hcsImp_cov⟩ :=
          collect_imp_models (· ∈ Γ) hImpModels Γ.toList (fun _ h ↦ Multiset.mem_toList.mpr h)
        let hmono : ∀ c ∈ csImp, ∀ q, (Proposition.atom q ∈ Γ) → c.model.val c.root q :=
          fun c hc q hq ↦ hcsImp_forces c hc (.atom q) hq
        exact Or.inr ⟨attachRoot (fun q ↦ Proposition.atom q ∈ Γ) csImp hmono,
          attachRoot_forces_irreducible (· ∈ Γ) hbot hLAnd hLOr hLBotImp hLAndImp hLOrImp
            hLpImp csImp hcsImp_forces hcsImp_cov, hp⟩
    | falsum =>
      have hImpModels : ∀ φ ψ γ : Proposition Atom, .imp (.imp φ ψ) γ ∈ Γ →
          ∃ M : RootedKripke Atom,
            (∀ χ ∈ Γ, M.model.Forces M.root χ) ∧
            M.model.Forces M.root φ ∧ ¬M.model.Forces M.root ψ := by
        intro φ ψ γ hmem
        obtain ⟨Γ', hΓeq⟩ := Multiset.exists_cons_of_mem hmem
        have hnotd : ¬G4ip (.imp ψ γ ::ₘ Γ') (.imp φ ψ) := fun d ↦
          hLImpSucc ⟨φ, ψ, γ, Γ', hΓeq, d⟩
        have hm₁ : multisetMeasure (φ ::ₘ .imp ψ γ ::ₘ Γ') ψ ≤ n := by
          rw [hΓeq] at hle
          simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
          have hposF : 0 < 3 ^ propWeight (Proposition.falsum : Proposition Atom) :=
            Nat.pow_pos (by omega)
          have hlt : 3 ^ propWeight ψ + 3 ^ propWeight φ + 3 ^ propWeight (.imp ψ γ) <
              3 ^ propWeight (.imp (.imp φ ψ) γ) := by
            apply three_terms_pow_lt <;>
              simp [propWeight] <;>
              have := propWeight_pos φ <;> have := propWeight_pos ψ <;>
              have := propWeight_pos γ <;> omega
          omega
        rcases ih (φ ::ₘ .imp ψ γ ::ₘ Γ') ψ hm₁ with d | ⟨M, hM, hMψ⟩
        · exact False.elim (hnotd (G4ip.rImp d))
        · refine ⟨M, fun χ hχ ↦ ?_, hM φ (Multiset.mem_cons_self _ _), hMψ⟩
          rw [hΓeq] at hχ
          rcases Multiset.mem_cons.mp hχ with rfl | h'
          · intro w' hle' hφψ
            have hφ' := M.model.forces_mono hle' (hM φ (Multiset.mem_cons_self _ _))
            have hψ' := hφψ w' (M.model.le_refl w') hφ'
            exact hM (.imp ψ γ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
              w' hle' hψ'
          · exact hM χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h'))
      obtain ⟨csImp, hcsImp_forces, hcsImp_cov⟩ :=
        collect_imp_models (· ∈ Γ) hImpModels Γ.toList (fun _ h ↦ Multiset.mem_toList.mpr h)
      let hmono : ∀ c ∈ csImp, ∀ q, (.atom q ∈ Γ) → c.model.val c.root q :=
        fun c hc q hq ↦ hcsImp_forces c hc (.atom q) hq
      exact Or.inr ⟨attachRoot (fun q ↦ .atom q ∈ Γ) csImp hmono,
        attachRoot_forces_irreducible (· ∈ Γ) hbot hLAnd hLOr hLBotImp hLAndImp hLOrImp
          hLpImp csImp hcsImp_forces hcsImp_cov, id⟩
    | or φ ψ =>
      have h1 : multisetMeasure Γ φ ≤ n := by
        simp only [multisetMeasure] at hle ⊢
        have : 3 ^ propWeight φ < 3 ^ propWeight (.or φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      have h2 : multisetMeasure Γ ψ ≤ n := by
        simp only [multisetMeasure] at hle ⊢
        have : 3 ^ propWeight ψ < 3 ^ propWeight (.or φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih Γ φ h1 with d₁ | ⟨M₁, hM₁Γ, hM₁φ⟩
      · exact Or.inl (G4ip.rOr₁ d₁)
      · rcases ih Γ ψ h2 with d₂ | ⟨M₂, hM₂Γ, hM₂ψ⟩
        · exact Or.inl (G4ip.rOr₂ d₂)
        · have hImpModels : ∀ a b c : Proposition Atom, .imp (.imp a b) c ∈ Γ →
              ∃ M : RootedKripke Atom,
                (∀ χ ∈ Γ, M.model.Forces M.root χ) ∧
                M.model.Forces M.root a ∧ ¬M.model.Forces M.root b := by
            intro a b c hmem
            obtain ⟨Γ', hΓeq⟩ := Multiset.exists_cons_of_mem hmem
            have hnotd : ¬G4ip (.imp b c ::ₘ Γ') (.imp a b) := fun d ↦
              hLImpSucc ⟨a, b, c, Γ', hΓeq, d⟩
            have hm₁ : multisetMeasure (a ::ₘ .imp b c ::ₘ Γ') b ≤ n := by
              rw [hΓeq] at hle
              simp only [multisetMeasure, Multiset.map_cons, Multiset.sum_cons] at hle ⊢
              have hposOr : 0 < 3 ^ propWeight (.or φ ψ) := Nat.pow_pos (by omega)
              have hlt : 3 ^ propWeight b + 3 ^ propWeight a + 3 ^ propWeight (.imp b c) <
                  3 ^ propWeight (.imp (.imp a b) c) := by
                apply three_terms_pow_lt <;>
                  simp [propWeight] <;>
                  have := propWeight_pos a <;> have := propWeight_pos b <;>
                  have := propWeight_pos c <;> omega
              omega
            rcases ih (a ::ₘ .imp b c ::ₘ Γ') b hm₁ with d | ⟨M, hM, hMb⟩
            · exact False.elim (hnotd (G4ip.rImp d))
            · refine ⟨M, fun χ hχ ↦ ?_, hM a (Multiset.mem_cons_self _ _), hMb⟩
              rw [hΓeq] at hχ
              rcases Multiset.mem_cons.mp hχ with rfl | h'
              · intro w' hle' hab
                have ha' := M.model.forces_mono hle' (hM a (Multiset.mem_cons_self _ _))
                have hb' := hab w' (M.model.le_refl w') ha'
                exact hM (.imp b c) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
                  w' hle' hb'
              · exact hM χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h'))
          obtain ⟨csImp, hcsImp_forces, hcsImp_cov⟩ :=
            collect_imp_models (· ∈ Γ) hImpModels Γ.toList (fun _ h ↦ Multiset.mem_toList.mpr h)
          let cs := M₁ :: M₂ :: csImp
          have hcsΓ : ∀ c ∈ cs, ∀ χ ∈ Γ, c.model.Forces c.root χ := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hM₁Γ
            · rcases List.mem_cons.mp hc' with rfl | hc''
              · exact hM₂Γ
              · exact hcsImp_forces c hc''
          have hcsCov : ∀ a b c, .imp (.imp a b) c ∈ Γ →
              ∃ m ∈ cs, m.model.Forces m.root a ∧ ¬m.model.Forces m.root b := by
            intro a b c hm
            obtain ⟨m, hmem, h1, h2⟩ := hcsImp_cov a b c hm
            exact ⟨m, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem), h1, h2⟩
          let hmono : ∀ c ∈ cs, ∀ q, (.atom q ∈ Γ) → c.model.val c.root q :=
            fun c hc q hq ↦ hcsΓ c hc (.atom q) hq
          refine Or.inr ⟨attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono,
            attachRoot_forces_irreducible (· ∈ Γ) hbot hLAnd hLOr hLBotImp hLAndImp hLOrImp
              hLpImp cs hcsΓ hcsCov, ?_⟩
          intro hor
          rcases hor with hφ | hψ
          · have hle0 : (attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono).model.le
                none (some ⟨⟨0, by simp [cs]⟩, M₁.root⟩) := M₁.model.le_refl M₁.root
            have hφ₁ := (attachRoot_forces_some_iff _ cs hmono ⟨0, by simp [cs]⟩ M₁.root φ).mp
              ((attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono).model.forces_mono hle0 hφ)
            exact hM₁φ hφ₁
          · have hle1 : (attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono).model.le
                none (some ⟨⟨1, by simp [cs]⟩, M₂.root⟩) := M₂.model.le_refl M₂.root
            have hψ₂ := (attachRoot_forces_some_iff _ cs hmono ⟨1, by simp [cs]⟩ M₂.root ψ).mp
              ((attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono).model.forces_mono hle1 hψ)
            exact hM₂ψ hψ₂

/-- Soundness and completeness of Dyckhoff's multiset **G4ip** calculus with respect to
intuitionistic natural deduction (`main.tex:534`). -/
theorem g4ip_iff_derivableIn_ipl {Atom : Type u} [DecidableEq Atom]
    (Γ : Multiset (Proposition Atom)) (A : Proposition Atom) :
    G4ip Γ A ↔ DerivableIn (ND (IPL Atom)) (Γ.toFinset ⊢ A) := by
  constructor
  · exact g4ip_sound
  · intro hder
    rcases g4ip_or_countermodel_aux (multisetMeasure Γ A) Γ A le_rfl with hg | ⟨M, hMΓ, hMA⟩
    · exact hg
    · exact False.elim (hMA (kripke_sound_ctx hder M.model M.root
        (fun φ hφ ↦ hMΓ φ (Multiset.mem_toFinset.mp hφ))))

/-- Strong induction dichotomy for set-based **G4ip** (`main.tex:566-568`). -/
private theorem g4ipSet_or_countermodel_aux {Atom : Type u} [DecidableEq Atom] :
    ∀ (n : ℕ) (Γ : Finset (Proposition Atom)) (A : Proposition Atom),
      finsetMeasure Γ A ≤ n →
      G4ipSet Γ A ∨
        ∃ M : RootedKripke Atom,
          (∀ φ ∈ Γ, M.model.Forces M.root φ) ∧ ¬M.model.Forces M.root A := by
  intro n
  induction n with
  | zero =>
    intro Γ A hle
    have hpos : 0 < 3 ^ propWeight A := Nat.pow_pos (by omega)
    simp only [finsetMeasure] at hle
    omega
  | succ n ih =>
    intro Γ A hle
    by_cases hbot : .falsum ∈ Γ
    · exact Or.inl (G4ipSet.lBot hbot)
    by_cases hLAnd : ∃ φ ψ, .and φ ψ ∈ Γ
    · rcases hLAnd with ⟨φ, ψ, hmem⟩
      have hsum := Finset.sum_erase_add Γ (fun x ↦ 3 ^ propWeight x) hmem
      have hm : finsetMeasure (insert φ (insert ψ (Γ.erase (.and φ ψ)))) A ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hi1 := finset_sum_insert_le (insert ψ (Γ.erase (.and φ ψ))) φ
        have hi2 := finset_sum_insert_le (Γ.erase (.and φ ψ)) ψ
        have hlt : 3 ^ propWeight φ + 3 ^ propWeight ψ < 3 ^ propWeight (.and φ ψ) := by
          apply two_mul_three_pow_lt <;>
            simp [propWeight] <;>
            have := propWeight_pos φ <;> have := propWeight_pos ψ <;> omega
        omega
      rcases ih (insert φ (insert ψ (Γ.erase (.and φ ψ)))) A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ipSet.lAnd hmem d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        by_cases heq : χ = .and φ ψ
        · subst heq
          exact ⟨hM φ (Finset.mem_insert_self _ _),
            hM ψ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
        · exact hM χ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨heq, hχ⟩)))
    by_cases hLOr : ∃ φ ψ, .or φ ψ ∈ Γ
    · rcases hLOr with ⟨φ, ψ, hmem⟩
      have hsum := Finset.sum_erase_add Γ (fun x ↦ 3 ^ propWeight x) hmem
      have hm₁ : finsetMeasure (insert φ (Γ.erase (.or φ ψ))) A ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hi := finset_sum_insert_le (Γ.erase (.or φ ψ)) φ
        have : 3 ^ propWeight φ < 3 ^ propWeight (.or φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      have hm₂ : finsetMeasure (insert ψ (Γ.erase (.or φ ψ))) A ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hi := finset_sum_insert_le (Γ.erase (.or φ ψ)) ψ
        have : 3 ^ propWeight ψ < 3 ^ propWeight (.or φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih (insert φ (Γ.erase (.or φ ψ))) A hm₁ with d₁ | ⟨M₁, hM₁, hM₁A⟩
      · rcases ih (insert ψ (Γ.erase (.or φ ψ))) A hm₂ with d₂ | ⟨M₂, hM₂, hM₂A⟩
        · exact Or.inl (G4ipSet.lOr hmem d₁ d₂)
        · refine Or.inr ⟨M₂, fun χ hχ ↦ ?_, hM₂A⟩
          by_cases heq : χ = .or φ ψ
          · subst heq; exact Or.inr (hM₂ ψ (Finset.mem_insert_self _ _))
          · exact hM₂ χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
      · refine Or.inr ⟨M₁, fun χ hχ ↦ ?_, hM₁A⟩
        by_cases heq : χ = .or φ ψ
        · subst heq; exact Or.inl (hM₁ φ (Finset.mem_insert_self _ _))
        · exact hM₁ χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
    by_cases hLBotImp : ∃ γ, .imp .falsum γ ∈ Γ
    · rcases hLBotImp with ⟨γ, hmem⟩
      have hsum := Finset.sum_erase_add Γ (fun x ↦ 3 ^ propWeight x) hmem
      have hm : finsetMeasure (Γ.erase (.imp .falsum γ)) A ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have : 0 < 3 ^ propWeight (.imp .falsum γ) := Nat.pow_pos (by omega)
        omega
      rcases ih (Γ.erase (.imp .falsum γ)) A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (g4ipSet_weaken (Finset.erase_subset _ _) d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        by_cases heq : χ = .imp .falsum γ
        · subst heq; exact fun _ _ hf ↦ False.elim hf
        · exact hM χ (Finset.mem_erase.mpr ⟨heq, hχ⟩)
    by_cases hLAndImp : ∃ φ ψ γ, .imp (.and φ ψ) γ ∈ Γ
    · rcases hLAndImp with ⟨φ, ψ, γ, hmem⟩
      have hsum := Finset.sum_erase_add Γ (fun x ↦ 3 ^ propWeight x) hmem
      have hm : finsetMeasure
          (insert (.imp φ (.imp ψ γ)) (Γ.erase (.imp (.and φ ψ) γ))) A ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hi := finset_sum_insert_le (Γ.erase (.imp (.and φ ψ) γ)) (.imp φ (.imp ψ γ))
        have : 3 ^ propWeight (.imp φ (.imp ψ γ)) < 3 ^ propWeight (.imp (.and φ ψ) γ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih _ A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ipSet.lAndImp hmem d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        by_cases heq : χ = .imp (.and φ ψ) γ
        · subst heq
          intro w' hle' ⟨hφ, hψ⟩
          exact hM (.imp φ (.imp ψ γ)) (Finset.mem_insert_self _ _) w' hle' hφ w'
            (M.model.le_refl w') hψ
        · exact hM χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
    by_cases hLOrImp : ∃ φ ψ γ, .imp (.or φ ψ) γ ∈ Γ
    · rcases hLOrImp with ⟨φ, ψ, γ, hmem⟩
      have hsum := Finset.sum_erase_add Γ (fun x ↦ 3 ^ propWeight x) hmem
      have hm : finsetMeasure
          (insert (.imp φ γ) (insert (.imp ψ γ) (Γ.erase (.imp (.or φ ψ) γ)))) A ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hi1 := finset_sum_insert_le
          (insert (.imp ψ γ) (Γ.erase (.imp (.or φ ψ) γ))) (.imp φ γ)
        have hi2 := finset_sum_insert_le (Γ.erase (.imp (.or φ ψ) γ)) (.imp ψ γ)
        have : 3 ^ propWeight (.imp φ γ) + 3 ^ propWeight (.imp ψ γ) <
            3 ^ propWeight (.imp (.or φ ψ) γ) := by
          apply two_mul_three_pow_lt <;>
            simp [propWeight] <;>
            have := propWeight_pos φ <;> have := propWeight_pos ψ <;> omega
        omega
      rcases ih _ A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ipSet.lOrImp hmem d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        by_cases heq : χ = .imp (.or φ ψ) γ
        · subst heq
          intro w' hle' hor
          rcases hor with hφ | hψ
          · exact hM (.imp φ γ) (Finset.mem_insert_self _ _) w' hle' hφ
          · exact hM (.imp ψ γ) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              w' hle' hψ
        · exact hM χ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨heq, hχ⟩)))
    by_cases hLpImp : ∃ p φ, .atom p ∈ Γ ∧ .imp (.atom p) φ ∈ Γ
    · rcases hLpImp with ⟨p, φ, hp, himp⟩
      have hsum := Finset.sum_erase_add Γ (fun x ↦ 3 ^ propWeight x) himp
      have hm : finsetMeasure (insert φ (Γ.erase (.imp (.atom p) φ))) A ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hi := finset_sum_insert_le (Γ.erase (.imp (.atom p) φ)) φ
        have : 3 ^ propWeight φ < 3 ^ propWeight (.imp (.atom p) φ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih _ A hm with d | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ipSet.lpImp hp himp d)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        by_cases heq : χ = .imp (.atom p) φ
        · subst heq
          intro w' hle' _
          exact M.model.forces_mono hle' (hM φ (Finset.mem_insert_self _ _))
        · exact hM χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
    by_cases hLImpSucc : ∃ (φ ψ γ : Proposition Atom),
        .imp (.imp φ ψ) γ ∈ Γ ∧
        G4ipSet (insert (.imp ψ γ) (Γ.erase (.imp (.imp φ ψ) γ))) (.imp φ ψ)
    · rcases hLImpSucc with ⟨φ, ψ, γ, hmem, d₁⟩
      have hsum := Finset.sum_erase_add Γ (fun x ↦ 3 ^ propWeight x) hmem
      have hm₂ : finsetMeasure (insert γ (Γ.erase (.imp (.imp φ ψ) γ))) A ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hi := finset_sum_insert_le (Γ.erase (.imp (.imp φ ψ) γ)) γ
        have : 3 ^ propWeight γ < 3 ^ propWeight (.imp (.imp φ ψ) γ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih _ A hm₂ with d₂ | ⟨M, hM, hMA⟩
      · exact Or.inl (G4ipSet.lImpImp hmem d₁ d₂)
      · refine Or.inr ⟨M, fun χ hχ ↦ ?_, hMA⟩
        by_cases heq : χ = .imp (.imp φ ψ) γ
        · subst heq
          intro w' hle' _
          exact M.model.forces_mono hle' (hM γ (Finset.mem_insert_self _ _))
        · exact hM χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
    have hImpModels : ∀ φ ψ γ : Proposition Atom, .imp (.imp φ ψ) γ ∈ Γ →
        ∃ M : RootedKripke Atom,
          (∀ χ ∈ Γ, M.model.Forces M.root χ) ∧
          M.model.Forces M.root φ ∧ ¬M.model.Forces M.root ψ := by
      intro φ ψ γ hmem
      have hnotd : ¬G4ipSet (insert (.imp ψ γ) (Γ.erase (.imp (.imp φ ψ) γ))) (.imp φ ψ) :=
        fun d ↦ hLImpSucc ⟨φ, ψ, γ, hmem, d⟩
      have hsum := Finset.sum_erase_add Γ (fun x ↦ 3 ^ propWeight x) hmem
      have hm₁ : finsetMeasure
          (insert φ (insert (.imp ψ γ) (Γ.erase (.imp (.imp φ ψ) γ)))) ψ ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hposA : 0 < 3 ^ propWeight A := Nat.pow_pos (by omega)
        have hi1 := finset_sum_insert_le
          (insert (.imp ψ γ) (Γ.erase (.imp (.imp φ ψ) γ))) φ
        have hi2 := finset_sum_insert_le (Γ.erase (.imp (.imp φ ψ) γ)) (.imp ψ γ)
        have hlt : 3 ^ propWeight ψ + 3 ^ propWeight φ + 3 ^ propWeight (.imp ψ γ) <
            3 ^ propWeight (.imp (.imp φ ψ) γ) := by
          apply three_terms_pow_lt <;>
            simp [propWeight] <;>
            have := propWeight_pos φ <;> have := propWeight_pos ψ <;>
            have := propWeight_pos γ <;> omega
        omega
      rcases ih _ ψ hm₁ with d | ⟨M, hM, hMψ⟩
      · exact False.elim (hnotd (G4ipSet.rImp d))
      · refine ⟨M, fun χ hχ ↦ ?_, hM φ (Finset.mem_insert_self _ _), hMψ⟩
        by_cases heq : χ = .imp (.imp φ ψ) γ
        · subst heq
          intro w' hle' hφψ
          have hφ' := M.model.forces_mono hle' (hM φ (Finset.mem_insert_self _ _))
          have hψ' := hφψ w' (M.model.le_refl w') hφ'
          exact hM (.imp ψ γ) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            w' hle' hψ'
        · exact hM χ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨heq, hχ⟩)))
    cases A with
    | and φ ψ =>
      have h1 : finsetMeasure Γ φ ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have : 3 ^ propWeight φ < 3 ^ propWeight (.and φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      have h2 : finsetMeasure Γ ψ ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have : 3 ^ propWeight ψ < 3 ^ propWeight (.and φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih Γ φ h1 with d₁ | ⟨M₁, hM₁Γ, hM₁φ⟩
      · rcases ih Γ ψ h2 with d₂ | ⟨M₂, hM₂Γ, hM₂ψ⟩
        · exact Or.inl (G4ipSet.rAnd d₁ d₂)
        · exact Or.inr ⟨M₂, hM₂Γ, fun h ↦ hM₂ψ h.2⟩
      · exact Or.inr ⟨M₁, hM₁Γ, fun h ↦ hM₁φ h.1⟩
    | imp φ ψ =>
      have h1 : finsetMeasure (insert φ Γ) ψ ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have hins := finset_sum_insert_le Γ φ
        have hlt : 3 ^ propWeight ψ + 3 ^ propWeight φ < 3 ^ propWeight (.imp φ ψ) := by
          apply two_mul_three_pow_lt <;>
            simp [propWeight] <;>
            have := propWeight_pos φ <;> have := propWeight_pos ψ <;> omega
        omega
      rcases ih (insert φ Γ) ψ h1 with d | ⟨M, hMΓ, hMψ⟩
      · exact Or.inl (G4ipSet.rImp d)
      · refine Or.inr ⟨M, fun χ hχ ↦ hMΓ χ (Finset.mem_insert_of_mem hχ), ?_⟩
        intro himp
        exact hMψ (himp M.root (M.model.le_refl M.root) (hMΓ φ (Finset.mem_insert_self _ _)))
    | atom p =>
      by_cases hp : .atom p ∈ Γ
      · exact Or.inl (G4ipSet.ax hp)
      · obtain ⟨csImp, hcsImp_forces, hcsImp_cov⟩ :=
          collect_imp_models (· ∈ Γ) hImpModels Γ.toList (fun _ h ↦ Finset.mem_toList.mpr h)
        let hmono : ∀ c ∈ csImp, ∀ q, (Proposition.atom q ∈ Γ) → c.model.val c.root q :=
          fun c hc q hq ↦ hcsImp_forces c hc (.atom q) hq
        exact Or.inr ⟨attachRoot (fun q ↦ Proposition.atom q ∈ Γ) csImp hmono,
          attachRoot_forces_irreducible (· ∈ Γ) hbot hLAnd hLOr hLBotImp hLAndImp hLOrImp
            hLpImp csImp hcsImp_forces hcsImp_cov, hp⟩
    | falsum =>
      obtain ⟨csImp, hcsImp_forces, hcsImp_cov⟩ :=
        collect_imp_models (· ∈ Γ) hImpModels Γ.toList (fun _ h ↦ Finset.mem_toList.mpr h)
      let hmono : ∀ c ∈ csImp, ∀ q, (.atom q ∈ Γ) → c.model.val c.root q :=
        fun c hc q hq ↦ hcsImp_forces c hc (.atom q) hq
      exact Or.inr ⟨attachRoot (fun q ↦ .atom q ∈ Γ) csImp hmono,
        attachRoot_forces_irreducible (· ∈ Γ) hbot hLAnd hLOr hLBotImp hLAndImp hLOrImp
          hLpImp csImp hcsImp_forces hcsImp_cov, id⟩
    | or φ ψ =>
      have h1 : finsetMeasure Γ φ ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have : 3 ^ propWeight φ < 3 ^ propWeight (.or φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      have h2 : finsetMeasure Γ ψ ≤ n := by
        simp only [finsetMeasure] at hle ⊢
        have : 3 ^ propWeight ψ < 3 ^ propWeight (.or φ ψ) := by
          apply Nat.pow_lt_pow_right (by omega)
          simp [propWeight]; omega
        omega
      rcases ih Γ φ h1 with d₁ | ⟨M₁, hM₁Γ, hM₁φ⟩
      · exact Or.inl (G4ipSet.rOr₁ d₁)
      · rcases ih Γ ψ h2 with d₂ | ⟨M₂, hM₂Γ, hM₂ψ⟩
        · exact Or.inl (G4ipSet.rOr₂ d₂)
        · obtain ⟨csImp, hcsImp_forces, hcsImp_cov⟩ :=
            collect_imp_models (· ∈ Γ) hImpModels Γ.toList (fun _ h ↦ Finset.mem_toList.mpr h)
          let cs := M₁ :: M₂ :: csImp
          have hcsΓ : ∀ c ∈ cs, ∀ χ ∈ Γ, c.model.Forces c.root χ := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hM₁Γ
            · rcases List.mem_cons.mp hc' with rfl | hc''
              · exact hM₂Γ
              · exact hcsImp_forces c hc''
          have hcsCov : ∀ a b c, .imp (.imp a b) c ∈ Γ →
              ∃ m ∈ cs, m.model.Forces m.root a ∧ ¬m.model.Forces m.root b := by
            intro a b c hm
            obtain ⟨m, hmem, h1, h2⟩ := hcsImp_cov a b c hm
            exact ⟨m, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem), h1, h2⟩
          let hmono : ∀ c ∈ cs, ∀ q, (.atom q ∈ Γ) → c.model.val c.root q :=
            fun c hc q hq ↦ hcsΓ c hc (.atom q) hq
          refine Or.inr ⟨attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono,
            attachRoot_forces_irreducible (· ∈ Γ) hbot hLAnd hLOr hLBotImp hLAndImp hLOrImp
              hLpImp cs hcsΓ hcsCov, ?_⟩
          intro hor
          rcases hor with hφ | hψ
          · have hle0 : (attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono).model.le
                none (some ⟨⟨0, by simp [cs]⟩, M₁.root⟩) := M₁.model.le_refl M₁.root
            have hφ₁ := (attachRoot_forces_some_iff _ cs hmono ⟨0, by simp [cs]⟩ M₁.root φ).mp
              ((attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono).model.forces_mono hle0 hφ)
            exact hM₁φ hφ₁
          · have hle1 : (attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono).model.le
                none (some ⟨⟨1, by simp [cs]⟩, M₂.root⟩) := M₂.model.le_refl M₂.root
            have hψ₂ := (attachRoot_forces_some_iff _ cs hmono ⟨1, by simp [cs]⟩ M₂.root ψ).mp
              ((attachRoot (fun q ↦ .atom q ∈ Γ) cs hmono).model.forces_mono hle1 hψ)
            exact hM₂ψ hψ₂

/-- Dichotomy for set-based **G4ip**: every sequent `Γ ⇒ A` is either derivable in `G4ipSet` or
refuted by a finite-tree `RootedKripke` countermodel. -/
theorem g4ipSet_or_countermodel {Atom : Type u} [DecidableEq Atom]
    (Γ : Finset (Proposition Atom)) (A : Proposition Atom) :
    G4ipSet Γ A ∨
      ∃ M : RootedKripke Atom,
        (∀ φ ∈ Γ, M.model.Forces M.root φ) ∧ ¬M.model.Forces M.root A :=
  g4ipSet_or_countermodel_aux (finsetMeasure Γ A) Γ A le_rfl

/-- Soundness and completeness of set-based **G4ip** (`main.tex:566-568`). -/
theorem g4ipSet_iff_derivableIn_ipl {Atom : Type u} [DecidableEq Atom]
    (Γ : Finset (Proposition Atom)) (A : Proposition Atom) :
    G4ipSet Γ A ↔ DerivableIn (ND (IPL Atom)) (Γ ⊢ A) := by
  constructor
  · exact g4ipSet_sound
  · intro hder
    rcases g4ipSet_or_countermodel Γ A with hg | ⟨M, hMΓ, hMA⟩
    · exact hg
    · exact False.elim (hMA (kripke_sound_ctx hder M.model M.root hMΓ))

/-- Dyckhoff's set-context theorem (`main.tex:566-568`): multiset-based **G4ip** and set-based
**G4ip** (eliminating duplicate context formulas) derive the exact same sequents. -/
theorem g4ipSet_iff_g4ip {Atom : Type u} [DecidableEq Atom]
    (Γ : Multiset (Proposition Atom)) (A : Proposition Atom) :
    G4ipSet Γ.toFinset A ↔ G4ip Γ A :=
  (g4ipSet_iff_derivableIn_ipl Γ.toFinset A).trans (g4ip_iff_derivableIn_ipl Γ A).symm

/-- Kripke soundness and completeness of intuitionistic propositional logic (`IPL`) at any
world universe level `v`. -/
theorem derivableIn_ipl_iff_kripkeValid {Atom : Type u} [DecidableEq Atom]
    (A : Proposition Atom) :
    DerivableIn (ND₁ (IPL Atom)) A ↔
      ∀ (M : KripkeModel.{u, v} Atom) (w : M.World), M.Forces w A := by
  constructor
  · exact kripke_sound
  · intro hval
    rw [derivableIn_nd₁_iff_derivableIn_nd_empty, ← g4ipSet_iff_derivableIn_ipl]
    rcases g4ipSet_or_countermodel ∅ A with hg | ⟨M, _, hMA⟩
    · exact hg
    · exfalso
      have hlift := hval M.model.ulift.{u, v} (ULift.up M.root)
      exact hMA ((M.model.forces_ulift_iff.{u, v} M.root A).mp hlift)

end Papers.arxiv_2205_05728
