module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyao Zhu, Juntao Huang, Yang Yang,
   "Bound-preserving discontinuous Galerkin methods with modified Patankar time integrations for
   chemical reacting flows", arXiv:2211.05600, https://arxiv.org/abs/2211.05600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!
# 2D Multi-Species Reactive Euler Conservative State

Conservative state carrier `(ρ, m, n, E, c₁, …, c_M)` with total density constraint `∑ i, c_i = ρ`
and its real vector-space structure (`AddCommGroup`, `Module ℝ`).

## Source correspondence

* `paper.tex` (`Eqs. (1.1a)`–`(1.1f)`, lines 63–75): `ReactiveEulerState`.
-/

public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators

/-- Conservative state `(ρ, m, n, E, c₁, …, c_M)` of the two-dimensional `M`-species compressible
reactive Euler equations with total density constraint `∑ i, c_i = ρ`. -/
@[ext]
structure ReactiveEulerState (M : ℕ) where
  /-- Total mass density `ρ`. -/
  rho : ℝ
  /-- Momentum component `m = ρ u` in the `x`-direction. -/
  momX : ℝ
  /-- Momentum component `n = ρ v` in the `y`-direction. -/
  momY : ℝ
  /-- Total energy per unit volume `E`. -/
  energy : ℝ
  /-- Partial mass densities (concentrations) `c_i = ρ z_i` for `i : Fin M`. -/
  species : Fin M → ℝ
  /-- Conservation identity `∑ i, c_i = ρ`. -/
  sum_species : ∑ i, species i = rho

/-- Zero conservative state for `M` species. -/
@[expose] def zeroState (M : ℕ) : ReactiveEulerState M where
  rho := 0
  momX := 0
  momY := 0
  energy := 0
  species _ := 0
  sum_species := by simp

/-- Componentwise sum of two `M`-species conservative states. -/
@[expose] def addState {M : ℕ} (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M where
  rho := U₁.rho + U₂.rho
  momX := U₁.momX + U₂.momX
  momY := U₁.momY + U₂.momY
  energy := U₁.energy + U₂.energy
  species i := U₁.species i + U₂.species i
  sum_species := by rw [Finset.sum_add_distrib, U₁.sum_species, U₂.sum_species]

/-- Componentwise difference of two `M`-species conservative states. -/
@[expose] def subState {M : ℕ} (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M where
  rho := U₁.rho - U₂.rho
  momX := U₁.momX - U₂.momX
  momY := U₁.momY - U₂.momY
  energy := U₁.energy - U₂.energy
  species i := U₁.species i - U₂.species i
  sum_species := by rw [Finset.sum_sub_distrib, U₁.sum_species, U₂.sum_species]

/-- Real scalar multiplication of an `M`-species conservative state. -/
@[expose] def smulState {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) : ReactiveEulerState M where
  rho := t * U.rho
  momX := t * U.momX
  momY := t * U.momY
  energy := t * U.energy
  species i := t * U.species i
  sum_species := by rw [← Finset.mul_sum, U.sum_species]

instance {M : ℕ} : Zero (ReactiveEulerState M) := ⟨zeroState M⟩
instance {M : ℕ} : Add (ReactiveEulerState M) := ⟨addState⟩
instance {M : ℕ} : Sub (ReactiveEulerState M) := ⟨subState⟩
instance {M : ℕ} : Neg (ReactiveEulerState M) := ⟨fun U ↦ smulState (-1) U⟩
instance {M : ℕ} : SMul ℝ (ReactiveEulerState M) := ⟨smulState⟩

@[simp] theorem zeroState_eq_zero (M : ℕ) : zeroState M = 0 := rfl
@[simp] theorem addState_eq_add {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    addState U₁ U₂ = U₁ + U₂ := rfl
@[simp] theorem subState_eq_sub {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    subState U₁ U₂ = U₁ - U₂ := rfl
@[simp] theorem smulState_eq_smul {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    smulState t U = t • U := rfl

@[simp] theorem zero_rho {M : ℕ} : (0 : ReactiveEulerState M).rho = 0 := rfl
@[simp] theorem zero_momX {M : ℕ} : (0 : ReactiveEulerState M).momX = 0 := rfl
@[simp] theorem zero_momY {M : ℕ} : (0 : ReactiveEulerState M).momY = 0 := rfl
@[simp] theorem zero_energy {M : ℕ} : (0 : ReactiveEulerState M).energy = 0 := rfl
@[simp] theorem zero_species {M : ℕ} (i : Fin M) : (0 : ReactiveEulerState M).species i = 0 := rfl

@[simp] theorem add_rho {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ + U₂).rho = U₁.rho + U₂.rho := rfl
@[simp] theorem add_momX {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ + U₂).momX = U₁.momX + U₂.momX := rfl
@[simp] theorem add_momY {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ + U₂).momY = U₁.momY + U₂.momY := rfl
@[simp] theorem add_energy {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ + U₂).energy = U₁.energy + U₂.energy := rfl
@[simp] theorem add_species {M : ℕ} (U₁ U₂ : ReactiveEulerState M) (i : Fin M) :
    (U₁ + U₂).species i = U₁.species i + U₂.species i := rfl

@[simp] theorem sub_rho {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ - U₂).rho = U₁.rho - U₂.rho := rfl
@[simp] theorem sub_momX {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ - U₂).momX = U₁.momX - U₂.momX := rfl
@[simp] theorem sub_momY {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ - U₂).momY = U₁.momY - U₂.momY := rfl
@[simp] theorem sub_energy {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ - U₂).energy = U₁.energy - U₂.energy := rfl
@[simp] theorem sub_species {M : ℕ} (U₁ U₂ : ReactiveEulerState M) (i : Fin M) :
    (U₁ - U₂).species i = U₁.species i - U₂.species i := rfl

@[simp] theorem neg_rho {M : ℕ} (U : ReactiveEulerState M) : (-U).rho = -U.rho := by
  change -1 * U.rho = -U.rho; ring
@[simp] theorem neg_momX {M : ℕ} (U : ReactiveEulerState M) : (-U).momX = -U.momX := by
  change -1 * U.momX = -U.momX; ring
@[simp] theorem neg_momY {M : ℕ} (U : ReactiveEulerState M) : (-U).momY = -U.momY := by
  change -1 * U.momY = -U.momY; ring
@[simp] theorem neg_energy {M : ℕ} (U : ReactiveEulerState M) : (-U).energy = -U.energy := by
  change -1 * U.energy = -U.energy; ring
@[simp] theorem neg_species {M : ℕ} (U : ReactiveEulerState M) (i : Fin M) :
    (-U).species i = -U.species i := by
  change -1 * U.species i = -U.species i; ring

@[simp] theorem smul_rho {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    (t • U).rho = t * U.rho := rfl
@[simp] theorem smul_momX {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    (t • U).momX = t * U.momX := rfl
@[simp] theorem smul_momY {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    (t • U).momY = t * U.momY := rfl
@[simp] theorem smul_energy {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    (t • U).energy = t * U.energy := rfl
@[simp] theorem smul_species {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) (i : Fin M) :
    (t • U).species i = t * U.species i := rfl

instance {M : ℕ} : AddCommGroup (ReactiveEulerState M) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance {M : ℕ} : Module ℝ (ReactiveEulerState M) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

@[simp] theorem sum_rho {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ReactiveEulerState M) :
    (∑ k ∈ s, f k).rho = ∑ k ∈ s, (f k).rho := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp] theorem sum_momX {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ReactiveEulerState M) :
    (∑ k ∈ s, f k).momX = ∑ k ∈ s, (f k).momX := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp] theorem sum_momY {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ReactiveEulerState M) :
    (∑ k ∈ s, f k).momY = ∑ k ∈ s, (f k).momY := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp] theorem sum_energy {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ReactiveEulerState M) :
    (∑ k ∈ s, f k).energy = ∑ k ∈ s, (f k).energy := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp] theorem sum_species_eval {ι : Type*} (s : Finset ι) {M : ℕ}
    (f : ι → ReactiveEulerState M) (i : Fin M) :
    (∑ k ∈ s, f k).species i = ∑ k ∈ s, (f k).species i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

end Papers.arxiv_2211_05600
