module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "One-sorted Program Algebras", arXiv:2205.03311, https://arxiv.org/abs/2205.03311. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2205_03311.MatrixKA

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Kozen's Completeness Theorem for Kleene Algebras

This file proves Kozen's (1994) completeness theorem for Kleene algebras
(`kaEval_eq_of_matches'_eq`) unconditionally under standard Lean axioms, via `ε`-free finite
automata, powerset determinization, Myhill–Nerode minimization, and matrix bisimulation over
`MatrixKA.matStar`.

## Main results

- `kaEval_eq_of_matches'_eq`: if two regular expressions over a finite alphabet denote the same
  regular language, they evaluate to the same element in every Kleene algebra.
-/

public section

namespace Papers.arxiv_2205_03311

open scoped Computability Matrix

local infix:50 " ≤ₘ " => MatLE

universe u

private structure FinNFA (α : Type*) (m : ℕ) where
  init : Fin m → Bool
  step : α → Fin m → Fin m → Bool
  accept : Fin m → Bool

namespace FinNFA

variable {α : Type*} {K : Type u} [KleeneAlgebra K]

private def boolVec {m : ℕ} (p : Fin m → Bool) : Fin m → K :=
  fun i ↦ if p i then 1 else 0

private def mat [Fintype α] {m : ℕ} (f : α → K) (N : FinNFA α m) : Matrix (Fin m) (Fin m) K :=
  fun i j ↦ ∑ a : α, if N.step a i j then f a else 0

private def eval [Fintype α] {m : ℕ} (f : α → K) (N : FinNFA α m) : K :=
  boolVec N.init ⬝ᵥ (matStar (N.mat f) *ᵥ boolVec N.accept)

private def path {m : ℕ} (N : FinNFA α m) : Fin m → List α → Fin m → Prop
  | i, [], j => i = j
  | i, a :: w, j => ∃ k, N.step a i k = true ∧ N.path k w j

private def lang {m : ℕ} (N : FinNFA α m) : Language α :=
  {w | ∃ i j, N.init i = true ∧ N.path i w j ∧ N.accept j = true}

private theorem eval_eq_of_bisim [Fintype α] (f : α → K) {m₁ m₂ : ℕ}
    {N₁ : FinNFA α m₁} {N₂ : FinNFA α m₂}
    (X : Matrix (Fin m₁) (Fin m₂) K)
    (hstep : N₁.mat f * X = X * N₂.mat f)
    (hinit : boolVec N₁.init ᵥ* X = boolVec N₂.init)
    (hacc : X *ᵥ boolVec N₂.accept = boolVec N₁.accept) :
    N₁.eval f = N₂.eval f := by
  simp only [eval]
  calc boolVec N₁.init ⬝ᵥ (matStar (N₁.mat f) *ᵥ boolVec N₁.accept)
      = boolVec N₁.init ⬝ᵥ (matStar (N₁.mat f) *ᵥ (X *ᵥ boolVec N₂.accept)) := by rw [hacc]
    _ = boolVec N₁.init ⬝ᵥ ((matStar (N₁.mat f) * X) *ᵥ boolVec N₂.accept) := by
        rw [Matrix.mulVec_mulVec]
    _ = boolVec N₁.init ⬝ᵥ ((X * matStar (N₂.mat f)) *ᵥ boolVec N₂.accept) := by
        rw [matStar_bisim hstep]
    _ = (boolVec N₁.init ᵥ* X) ⬝ᵥ (matStar (N₂.mat f) *ᵥ boolVec N₂.accept) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq']
    _ = boolVec N₂.init ⬝ᵥ (matStar (N₂.mat f) *ᵥ boolVec N₂.accept) := by rw [hinit]

private def zero : FinNFA α 0 where
  init i := Fin.elim0 i
  step _ i _ := Fin.elim0 i
  accept i := Fin.elim0 i

private def one : FinNFA α 1 where
  init _ := true
  step _ _ _ := false
  accept _ := true

private def char [DecidableEq α] (a : α) : FinNFA α 2 where
  init i := decide (i = 0)
  step b i j := decide (b = a ∧ i = 0 ∧ j = 1)
  accept j := decide (j = 1)

private def add {m₁ m₂ : ℕ} (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂) : FinNFA α (m₁ + m₂) where
  init := Fin.addCases N₁.init N₂.init
  step a i j :=
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ N₁.step a i₁ j₁) (fun _ ↦ false) j)
      (fun i₂ ↦ Fin.addCases (fun _ ↦ false) (fun j₂ ↦ N₂.step a i₂ j₂) j)
      i
  accept := Fin.addCases N₁.accept N₂.accept

private def mul {m₁ m₂ : ℕ} (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂) : FinNFA α (m₁ + m₂) where
  init :=
    let eps₁ : Bool := decide (∃ i, N₁.init i = true ∧ N₁.accept i = true)
    Fin.addCases N₁.init (fun i₂ ↦ eps₁ && N₂.init i₂)
  step a i j :=
    Fin.addCases
      (fun i₁ ↦
        Fin.addCases
          (fun j₁ ↦ N₁.step a i₁ j₁)
          (fun j₂ ↦ decide (∃ k, N₁.step a i₁ k = true ∧ N₁.accept k = true) && N₂.init j₂)
          j)
      (fun i₂ ↦ Fin.addCases (fun _ ↦ false) (fun j₂ ↦ N₂.step a i₂ j₂) j)
      i
  accept := Fin.addCases (fun _ ↦ false) N₂.accept

private def plusLoop {m : ℕ} (N : FinNFA α m) : FinNFA α m where
  init := N.init
  step a i j :=
    N.step a i j || (decide (∃ k, N.step a i k = true ∧ N.accept k = true) && N.init j)
  accept := N.accept

private def star {m : ℕ} (N : FinNFA α m) : FinNFA α (1 + m) := add one (plusLoop N)

private theorem eval_zero [Fintype α] (f : α → K) : (zero : FinNFA α 0).eval f = 0 := by
  simp [eval, dotProduct, zero]

private theorem lang_zero : (zero : FinNFA α 0).lang = 0 := by
  ext w
  simp only [lang, Language.notMem_zero, iff_false]
  rintro ⟨i, _⟩
  exact Fin.elim0 i

private theorem fin_castAdd_ne_natAdd {m₁ m₂ : ℕ} (i₁ : Fin m₁) (i₂ : Fin m₂) :
    Fin.castAdd m₂ i₁ ≠ Fin.natAdd m₁ i₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem vecMulVec_mulVec_eq {m n : ℕ} (u : Fin m → K) (v w : Fin n → K) :
    Matrix.vecMulVec u v *ᵥ w = fun i ↦ u i * (v ⬝ᵥ w) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]

private theorem eval_one [Fintype α] (f : α → K) : (one : FinNFA α 1).eval f = 1 := by
  rw [eval]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, boolVec, one, ↓reduceIte, mul_one,
    one_mul]
  rw [matStar_succ_zero_zero]
  simp [mat, dotProduct]

private theorem lang_one : (one : FinNFA α 1).lang = 1 := by
  ext w
  change (∃ i j : Fin 1, (one : FinNFA α 1).init i = true ∧ (one : FinNFA α 1).path i w j ∧
      (one : FinNFA α 1).accept j = true) ↔ w = []
  cases w with
  | nil =>
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, 0, rfl, rfl, rfl⟩⟩
  | cons a w =>
    simp only [path, one, Bool.false_eq_true, false_and, exists_false, and_false, reduceCtorEq]

private theorem eval_char [Fintype α] [DecidableEq α] (f : α → K) (a : α) :
    (char a).eval f = f a := by
  let M : Matrix (Fin 2) (Fin 2) K := fun i j ↦ if i = 0 ∧ j = 1 then f a else 0
  have hmat : (char a).mat f = M := by
    ext i j
    simp only [mat, char, M, decide_eq_true_eq]
    by_cases hij : i = 0 ∧ j = 1
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, and_true, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp [hij]
  rw [eval, hmat]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, boolVec, char, Fin.isValue,
    decide_true, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, decide_false,
    Bool.false_eq_true, zero_mul, add_zero, one_mul, mul_one]
  change matStar M 0 0 * (if decide ((0 : Fin 2) = 1) = true then 1 else 0) + matStar M 0 1 = f a
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte,
    mul_zero, zero_add]
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1, matStar_succ_zero_succ, matStar_succ_zero_zero]
  let D : Matrix (Fin 1) (Fin 1) K := fun i j ↦ M i.succ j.succ
  have hD : matStar D 0 0 = 1 := by
    rw [matStar_succ_zero_zero]
    simp [D, M, dotProduct]
  change (M 0 0 + (fun j : Fin 1 ↦ M 0 j.succ) ⬝ᵥ (matStar D *ᵥ fun i : Fin 1 ↦ M i.succ 0))∗ *
      ((fun r : Fin 1 ↦ M 0 r.succ) ᵥ* matStar D) 0 = f a
  simp [M, Matrix.vecMul, Matrix.mulVec, dotProduct, hD]

private theorem lang_char [DecidableEq α] (a : α) : (char a).lang = {[a]} := by
  ext w
  change (∃ i j : Fin 2, (char a).init i = true ∧ (char a).path i w j ∧ (char a).accept j = true) ↔
    w = [a]
  cases w with
  | nil =>
    simp only [path, char, decide_eq_true_eq, reduceCtorEq, iff_false]
    rintro ⟨i, j, rfl, rfl, h⟩
    exact Fin.zero_ne_one h
  | cons b w =>
    cases w with
    | nil =>
      simp only [path, char, decide_eq_true_eq, List.cons.injEq, and_true]
      constructor
      · rintro ⟨i, j, rfl, ⟨k, ⟨rfl, _, rfl⟩, rfl⟩, _⟩; rfl
      · rintro rfl; exact ⟨0, 1, rfl, ⟨1, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
    | cons c w =>
      simp only [path, char, decide_eq_true_eq, List.cons.injEq, reduceCtorEq, and_false,
        iff_false]
      rintro ⟨i, j, rfl, ⟨k, ⟨_, _, rfl⟩, ⟨r, ⟨_, h10, _⟩, _⟩⟩, _⟩
      exact Fin.zero_ne_one h10.symm

private theorem mat_add_eq [Fintype α] (f : α → K) {m₁ m₂ : ℕ}
    (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂) :
    (add N₁ N₂).mat f =
      fun i j ↦
        Fin.addCases
          (fun i₁ ↦ Fin.addCases (fun j₁ ↦ N₁.mat f i₁ j₁) (fun _ ↦ 0) j)
          (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ N₂.mat f i₂ j₂) j)
          i := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
    simp [mat, add]

private theorem eval_add [Fintype α] (f : α → K) {m₁ m₂ : ℕ}
    (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂) :
    (add N₁ N₂).eval f = N₁.eval f + N₂.eval f := by
  let A := (add N₁ N₂).mat f
  let A₁ := N₁.mat f
  let A₂ := N₂.mat f
  let P₁ : Matrix (Fin m₁) (Fin (m₁ + m₂)) K :=
    fun i₁ j ↦ Fin.addCases (fun j₁ ↦ if i₁ = j₁ then 1 else 0) (fun _ ↦ 0) j
  let P₂ : Matrix (Fin m₂) (Fin (m₁ + m₂)) K :=
    fun i₂ j ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ if i₂ = j₂ then 1 else 0) j
  have hP1 : A₁ * P₁ = P₁ * A := by
    ext i₁ j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add, show A = (add N₁ N₂).mat f from rfl,
      mat_add_eq]
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simp only [P₁, Fin.addCases_left, Fin.addCases_right, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_const_zero, add_zero, A₁]
    · simp [P₁]
  have hP2 : A₂ * P₂ = P₂ * A := by
    ext i₂ j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add, show A = (add N₁ N₂).mat f from rfl,
      mat_add_eq]
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simp [P₂]
    · simp only [P₂, Fin.addCases_left, Fin.addCases_right, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_const_zero, zero_add, A₂]
  have hu : boolVec (K := K) (add N₁ N₂).init =
      boolVec N₁.init ᵥ* P₁ + boolVec N₂.init ᵥ* P₂ := by
    funext j
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simp [Matrix.vecMul, dotProduct, P₁, P₂, boolVec, add]
    · simp [Matrix.vecMul, dotProduct, P₁, P₂, boolVec, add]
  have hv1 : P₁ *ᵥ boolVec (add N₁ N₂).accept = boolVec N₁.accept := by
    funext i₁
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, P₁, Fin.addCases_left,
      Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero, boolVec, add]
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ i₁)).elim
  have hv2 : P₂ *ᵥ boolVec (add N₁ N₂).accept = boolVec N₂.accept := by
    funext i₂
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, P₂, Fin.addCases_left,
      Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add, boolVec, add]
    rw [Finset.sum_eq_single i₂]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ i₂)).elim
  simp only [eval]
  rw [hu, dotProduct_add_left']
  congr 1
  · calc (boolVec N₁.init ᵥ* P₁) ⬝ᵥ (matStar A *ᵥ boolVec (add N₁ N₂).accept)
        = boolVec N₁.init ⬝ᵥ ((P₁ * matStar A) *ᵥ boolVec (add N₁ N₂).accept) := by
            rw [← dotProduct_mulVec_eq', Matrix.mulVec_mulVec]
      _ = boolVec N₁.init ⬝ᵥ ((matStar A₁ * P₁) *ᵥ boolVec (add N₁ N₂).accept) := by
            rw [matStar_bisim hP1]
      _ = boolVec N₁.init ⬝ᵥ (matStar A₁ *ᵥ boolVec N₁.accept) := by
            rw [← Matrix.mulVec_mulVec, hv1]
  · calc (boolVec N₂.init ᵥ* P₂) ⬝ᵥ (matStar A *ᵥ boolVec (add N₁ N₂).accept)
        = boolVec N₂.init ⬝ᵥ ((P₂ * matStar A) *ᵥ boolVec (add N₁ N₂).accept) := by
            rw [← dotProduct_mulVec_eq', Matrix.mulVec_mulVec]
      _ = boolVec N₂.init ⬝ᵥ ((matStar A₂ * P₂) *ᵥ boolVec (add N₁ N₂).accept) := by
            rw [matStar_bisim hP2]
      _ = boolVec N₂.init ⬝ᵥ (matStar A₂ *ᵥ boolVec N₂.accept) := by
            rw [← Matrix.mulVec_mulVec, hv2]

private theorem path_add_left {m₁ m₂ : ℕ} (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂)
    {i₁ : Fin m₁} {w : List α} {j : Fin (m₁ + m₂)} :
    (add N₁ N₂).path (Fin.castAdd m₂ i₁) w j ↔
      ∃ j₁, j = Fin.castAdd m₂ j₁ ∧ N₁.path i₁ w j₁ := by
  induction w generalizing i₁ with
  | nil =>
    simp only [path]
    exact ⟨fun h ↦ ⟨i₁, h.symm, rfl⟩, fun ⟨j₁, hj, h1⟩ ↦ by subst h1; exact hj.symm⟩
  | cons a w ih =>
    simp only [path]
    constructor
    · rintro ⟨k, hk, hkw⟩
      refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k hk hkw
      · intro hk₁ hkw₁
        simp only [add, Fin.addCases_left] at hk₁
        rcases (ih.1 hkw₁) with ⟨j₁, hj, hpath⟩
        exact ⟨j₁, hj, ⟨k₁, hk₁, hpath⟩⟩
      · intro hk₂ _
        simp [add] at hk₂
    · rintro ⟨j₁, hj, ⟨k₁, hk₁, hpath⟩⟩
      refine ⟨Fin.castAdd m₂ k₁, ?_, ih.2 ⟨j₁, hj, hpath⟩⟩
      simp [add, hk₁]

private theorem path_add_right {m₁ m₂ : ℕ} (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂)
    {i₂ : Fin m₂} {w : List α} {j : Fin (m₁ + m₂)} :
    (add N₁ N₂).path (Fin.natAdd m₁ i₂) w j ↔
      ∃ j₂, j = Fin.natAdd m₁ j₂ ∧ N₂.path i₂ w j₂ := by
  induction w generalizing i₂ with
  | nil =>
    simp only [path]
    exact ⟨fun h ↦ ⟨i₂, h.symm, rfl⟩, fun ⟨j₂, hj, h2⟩ ↦ by subst h2; exact hj.symm⟩
  | cons a w ih =>
    simp only [path]
    constructor
    · rintro ⟨k, hk, hkw⟩
      refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k hk hkw
      · intro hk₁ _
        simp [add] at hk₁
      · intro hk₂ hkw₂
        simp only [add, Fin.addCases_right] at hk₂
        rcases (ih.1 hkw₂) with ⟨j₂, hj, hpath⟩
        exact ⟨j₂, hj, ⟨k₂, hk₂, hpath⟩⟩
    · rintro ⟨j₂, hj, ⟨k₂, hk₂, hpath⟩⟩
      refine ⟨Fin.natAdd m₁ k₂, ?_, ih.2 ⟨j₂, hj, hpath⟩⟩
      simp [add, hk₂]

private theorem lang_add {m₁ m₂ : ℕ} (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂) :
    (add N₁ N₂).lang = N₁.lang + N₂.lang := by
  ext w
  change (∃ i j, (add N₁ N₂).init i = true ∧ (add N₁ N₂).path i w j ∧
      (add N₁ N₂).accept j = true) ↔
    (∃ i₁ j₁, N₁.init i₁ = true ∧ N₁.path i₁ w j₁ ∧ N₁.accept j₁ = true) ∨
    (∃ i₂ j₂, N₂.init i₂ = true ∧ N₂.path i₂ w j₂ ∧ N₂.accept j₂ = true)
  constructor
  · rintro ⟨i, j, hi, hpath, hj⟩
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i hi hpath
    · intro hi₁ hp₁
      simp only [add, Fin.addCases_left] at hi₁
      rcases (path_add_left N₁ N₂).1 hp₁ with ⟨j₁, rfl, hp⟩
      simp only [add, Fin.addCases_left] at hj
      exact Or.inl ⟨i₁, j₁, hi₁, hp, hj⟩
    · intro hi₂ hp₂
      simp only [add, Fin.addCases_right] at hi₂
      rcases (path_add_right N₁ N₂).1 hp₂ with ⟨j₂, rfl, hp⟩
      simp only [add, Fin.addCases_right] at hj
      exact Or.inr ⟨i₂, j₂, hi₂, hp, hj⟩
  · rintro (⟨i₁, j₁, hi₁, hp₁, hj₁⟩ | ⟨i₂, j₂, hi₂, hp₂, hj₂⟩)
    · exact ⟨Fin.castAdd m₂ i₁, Fin.castAdd m₂ j₁, by simp [add, hi₁],
        (path_add_left N₁ N₂).2 ⟨j₁, rfl, hp₁⟩, by simp [add, hj₁]⟩
    · exact ⟨Fin.natAdd m₁ i₂, Fin.natAdd m₁ j₂, by simp [add, hi₂],
        (path_add_right N₁ N₂).2 ⟨j₂, rfl, hp₂⟩, by simp [add, hj₂]⟩

private theorem mat_mul_block [Fintype α] (f : α → K) {m₁ m₂ : ℕ}
    (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂) :
    (mul N₁ N₂).mat f =
      fun i j ↦
        Fin.addCases
          (fun i₁ ↦
            Fin.addCases
              (fun j₁ ↦ N₁.mat f i₁ j₁)
              (fun j₂ ↦ (N₁.mat f *ᵥ boolVec N₁.accept) i₁ * boolVec N₂.init j₂)
              j)
          (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ N₂.mat f i₂ j₂) j)
          i := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · simp [mat, mul]
  · simp only [mat, mul, Fin.addCases_left, Fin.addCases_right, Matrix.mulVec, dotProduct,
      boolVec]
    cases hj : N₂.init j₂
    · simp
    · simp only [Bool.and_true, decide_eq_true_eq, ↓reduceIte, mul_one]
      have hcomm : ∑ k : Fin m₁,
          (∑ a : α, if N₁.step a i₁ k = true then f a else 0) *
            (if N₁.accept k = true then (1 : K) else 0) =
          ∑ a : α, ∑ k : Fin m₁,
            if N₁.step a i₁ k = true ∧ N₁.accept k = true then f a else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp_all
      rw [hcomm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [finset_sum_ite_idem]
      simp only [Finset.mem_univ, true_and]
  · simp [mat, mul]
  · simp [mat, mul]

private theorem eval_mul [Fintype α] (f : α → K) {m₁ m₂ : ℕ}
    (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂) :
    (mul N₁ N₂).eval f = N₁.eval f * N₂.eval f := by
  let A := (mul N₁ N₂).mat f
  let A₁ := N₁.mat f
  let A₂ := N₂.mat f
  let u₁ : Fin m₁ → K := boolVec N₁.init
  let v₁ : Fin m₁ → K := boolVec N₁.accept
  let u₂ : Fin m₂ → K := boolVec N₂.init
  let v₂ : Fin m₂ → K := boolVec N₂.accept
  let S : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) K :=
    fun i j ↦
      Fin.addCases
        (fun i₁ ↦
          Fin.addCases
            (fun j₁ ↦ matStar A₁ i₁ j₁)
            (fun j₂ ↦ (matStar A₁ *ᵥ (A₁ *ᵥ v₁)) i₁ * (u₂ ᵥ* matStar A₂) j₂)
            j)
        (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ matStar A₂ i₂ j₂) j)
        i
  have h1S : (1 : Matrix (Fin (m₁ + m₂)) _ K) ≤ₘ S := by
    refine MatLE.mk fun i j ↦ ?_
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simp only [S, Fin.addCases_left]
      by_cases h : i₁ = j₁
      · subst h; simpa using (one_le_matStar A₁).elim i₁ i₁
      · have h' : Fin.castAdd m₂ i₁ ≠ Fin.castAdd m₂ j₁ := fun heq ↦ h (Fin.castAdd_inj.1 heq)
        simp [Matrix.one_apply_ne h']
    · simp [Matrix.one_apply_ne (fin_castAdd_ne_natAdd _ _)]
    · simp [Matrix.one_apply_ne (fin_castAdd_ne_natAdd _ _).symm]
    · simp only [S, Fin.addCases_right]
      by_cases h : i₂ = j₂
      · subst h; simpa using (one_le_matStar A₂).elim i₂ i₂
      · have h' : Fin.natAdd m₁ i₂ ≠ Fin.natAdd m₁ j₂ :=
          fun heq ↦ h ((Fin.natAdd_inj m₁).1 heq)
        simp [Matrix.one_apply_ne h']
  have hAS : A * S ≤ₘ S := by
    refine MatLE.mk fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_add, show A = (mul N₁ N₂).mat f from rfl, mat_mul_block]
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simp only [S, Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero,
        add_zero]
      exact (mul_matStar_le A₁).elim i₁ j₁
    · simp only [S, Fin.addCases_left, Fin.addCases_right]
      have hterm1 : ∑ x : Fin m₁, A₁ i₁ x * ((matStar A₁ *ᵥ (A₁ *ᵥ v₁)) x *
          (u₂ ᵥ* matStar A₂) j₂) =
          ((A₁ * matStar A₁) *ᵥ (A₁ *ᵥ v₁)) i₁ * (u₂ ᵥ* matStar A₂) j₂ := by
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      have hterm2 : ∑ x : Fin m₂, ((A₁ *ᵥ v₁) i₁ * u₂ x) * matStar A₂ x j₂ =
          (A₁ *ᵥ v₁) i₁ * (u₂ ᵥ* matStar A₂) j₂ := by
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hterm1, hterm2]
      refine add_le ?_ ?_
      · exact mul_left_mono (mulVec_mono (mul_matStar_le A₁) le_rfl i₁)
      · exact mul_left_mono (by
          simpa only [Matrix.one_mulVec] using mulVec_mono (one_le_matStar A₁) le_rfl i₁)
    · simp [S]
    · simp only [S, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
        zero_add]
      exact (mul_matStar_le A₂).elim i₂ j₂
  have hmatStar_le_S : matStar A ≤ₘ S := by
    simpa only [Matrix.mul_one] using matStar_mul_le_of h1S hAS
  have hS_le_matStar : S ≤ₘ matStar A := by
    let P₁ : Matrix (Fin m₁) (Fin (m₁ + m₂)) K :=
      fun i₁ j ↦ Fin.addCases (fun j₁ ↦ if i₁ = j₁ then 1 else 0) (fun _ ↦ 0) j
    let Q₂ : Matrix (Fin (m₁ + m₂)) (Fin m₂) K :=
      fun i j₂ ↦ Fin.addCases (fun _ ↦ 0) (fun i₂ ↦ if i₂ = j₂ then 1 else 0) i
    have hP1 : A₁ * P₁ ≤ₘ P₁ * A := by
      refine MatLE.mk fun i₁ j ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add,
        show A = (mul N₁ N₂).mat f from rfl, mat_mul_block]
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simp only [P₁, Fin.addCases_left, Fin.addCases_right, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.sum_const_zero, add_zero, A₁, le_rfl]
      · simp only [P₁, Fin.addCases_right, mul_zero, Finset.sum_const_zero, zero_le_idem]
    have hQ2 : Q₂ * A₂ ≤ₘ A * Q₂ := by
      refine MatLE.mk fun i j₂ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add,
        show A = (mul N₁ N₂).mat f from rfl, mat_mul_block]
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simp only [Q₂, Fin.addCases_left, zero_mul, Finset.sum_const_zero, zero_le_idem]
      · simp only [Q₂, Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.sum_const_zero, zero_add, A₂, le_rfl]
    have h1_star : matStar A₁ * P₁ ≤ₘ P₁ * matStar A := matStar_bisim_le hP1
    have h2_star : Q₂ * matStar A₂ ≤ₘ matStar A * Q₂ := matStar_bisim_ge hQ2
    have h1_block : ∀ i₁ j₁,
        matStar A₁ i₁ j₁ ≤ matStar A (Fin.castAdd m₂ i₁) (Fin.castAdd m₂ j₁) := by
      intro i₁ j₁
      have h := h1_star.elim i₁ (Fin.castAdd m₂ j₁)
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add] at h
      simpa only [P₁, Fin.addCases_left, Fin.addCases_right, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_const_zero, add_zero] using h
    have h2_block : ∀ i₂ j₂,
        matStar A₂ i₂ j₂ ≤ matStar A (Fin.natAdd m₁ i₂) (Fin.natAdd m₁ j₂) := by
      intro i₂ j₂
      have h := h2_star.elim (Fin.natAdd m₁ i₂) j₂
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add] at h
      simpa only [Q₂, Fin.addCases_left, Fin.addCases_right, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_const_zero, zero_add] using h
    refine MatLE.mk fun i j ↦ ?_
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simp only [S, Fin.addCases_left]
      exact h1_block i₁ j₁
    · simp only [S, Fin.addCases_left, Fin.addCases_right]
      have hmid : matStar A * A * matStar A ≤ₘ matStar A :=
        (matMul_mono (matStar_mul_le A) MatLE.rfl).trans (MatLE.of_eq (matStar_mul_matStar A))
      calc (matStar A₁ *ᵥ (A₁ *ᵥ v₁)) i₁ * (u₂ ᵥ* matStar A₂) j₂
          = ∑ r : Fin m₁, ∑ s : Fin m₂,
              matStar A₁ i₁ r * ((A₁ *ᵥ v₁) r * u₂ s) * matStar A₂ s j₂ := by
              simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum,
                mul_assoc]
              rw [Finset.sum_comm]
        _ ≤ ∑ r : Fin m₁, ∑ s : Fin m₂,
              matStar A (Fin.castAdd m₂ i₁) (Fin.castAdd m₂ r) *
                A (Fin.castAdd m₂ r) (Fin.natAdd m₁ s) *
                matStar A (Fin.natAdd m₁ s) (Fin.natAdd m₁ j₂) := by
              refine finset_sum_mono fun r _ ↦ finset_sum_mono fun s _ ↦ ?_
              have hArs : A (Fin.castAdd m₂ r) (Fin.natAdd m₁ s) = (A₁ *ᵥ v₁) r * u₂ s := by
                rw [show A = (mul N₁ N₂).mat f from rfl, mat_mul_block]; simp; rfl
              rw [hArs]
              exact mul_le_mul' (mul_le_mul' (h1_block i₁ r) le_rfl) (h2_block s j₂)
        _ ≤ (matStar A * A * matStar A) (Fin.castAdd m₂ i₁) (Fin.natAdd m₁ j₂) := by
              rw [finset_sum_le_iff]
              intro r _
              rw [finset_sum_le_iff]
              intro s _
              calc matStar A (Fin.castAdd m₂ i₁) (Fin.castAdd m₂ r) *
                    A (Fin.castAdd m₂ r) (Fin.natAdd m₁ s) *
                    matStar A (Fin.natAdd m₁ s) (Fin.natAdd m₁ j₂)
                  ≤ (matStar A * A) (Fin.castAdd m₂ i₁) (Fin.natAdd m₁ s) *
                    matStar A (Fin.natAdd m₁ s) (Fin.natAdd m₁ j₂) := by
                      refine mul_left_mono ?_
                      rw [Matrix.mul_apply]
                      exact le_finset_sum
                        (f := fun j ↦ matStar A (Fin.castAdd m₂ i₁) j * A j (Fin.natAdd m₁ s))
                        (Finset.mem_univ (Fin.castAdd m₂ r))
                _ ≤ (matStar A * A * matStar A) (Fin.castAdd m₂ i₁) (Fin.natAdd m₁ j₂) := by
                      conv_rhs => rw [Matrix.mul_apply]
                      exact le_finset_sum
                        (f := fun j ↦ (matStar A * A) (Fin.castAdd m₂ i₁) j *
                          matStar A j (Fin.natAdd m₁ j₂))
                        (Finset.mem_univ (Fin.natAdd m₁ s))
        _ ≤ matStar A (Fin.castAdd m₂ i₁) (Fin.natAdd m₁ j₂) := hmid.elim _ _
    · simp only [S, Fin.addCases_left, Fin.addCases_right]
      exact zero_le_idem _
    · simp only [S, Fin.addCases_right]
      exact h2_block i₂ j₂
  have hstar_eq : matStar A = S := MatLE.antisymm hmatStar_le_S hS_le_matStar
  have heps : (if ∃ i : Fin m₁, N₁.init i = true ∧ N₁.accept i = true then (1 : K) else 0) =
      u₁ ⬝ᵥ v₁ := by
    by_cases hex : ∃ i : Fin m₁, N₁.init i = true ∧ N₁.accept i = true
    · simp only [hex, ↓reduceIte]
      apply le_antisymm
      · rcases hex with ⟨i, hi, ha⟩
        have hterm : u₁ i * v₁ i = 1 := by simp [u₁, v₁, boolVec, hi, ha]
        exact hterm ▸ le_finset_sum (f := fun j : Fin m₁ ↦ u₁ j * v₁ j) (Finset.mem_univ i)
      · rw [dotProduct, finset_sum_le_iff]
        intro i _
        simp only [u₁, v₁, boolVec]
        cases N₁.init i <;> cases N₁.accept i <;> simp
    · simp only [hex, ↓reduceIte]
      symm
      rw [dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [u₁, v₁, boolVec]
      cases hi : N₁.init i
      · simp
      · cases ha : N₁.accept i
        · simp
        · exact (hex ⟨i, hi, ha⟩).elim
  rw [eval, show (mul N₁ N₂).mat f = A from rfl, hstar_eq]
  change boolVec (mul N₁ N₂).init ⬝ᵥ (S *ᵥ boolVec (mul N₁ N₂).accept) =
    (u₁ ⬝ᵥ (matStar A₁ *ᵥ v₁)) * (u₂ ⬝ᵥ (matStar A₂ *ᵥ v₂))
  have hSv : S *ᵥ boolVec (mul N₁ N₂).accept =
      Fin.addCases
        (fun i₁ ↦ (matStar A₁ *ᵥ (A₁ *ᵥ v₁)) i₁ * (u₂ ⬝ᵥ (matStar A₂ *ᵥ v₂)))
        (fun i₂ ↦ (matStar A₂ *ᵥ v₂) i₂) := by
    funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simp only [S, boolVec, mul, Fin.addCases_left, Fin.addCases_right, Bool.false_eq_true,
        ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
      have hcomm : (∑ x : Fin m₂, (u₂ ᵥ* matStar A₂) x * v₂ x) = u₂ ⬝ᵥ (matStar A₂ *ᵥ v₂) :=
        (dotProduct_mulVec_eq' u₂ (matStar A₂) v₂).symm
      rw [← hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [v₂, boolVec]
    · simp [S, boolVec, mul, Matrix.mulVec, dotProduct, v₂]
  rw [hSv, dotProduct, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hl1 : ∑ i₁ : Fin m₁,
      boolVec (mul N₁ N₂).init (Fin.castAdd m₂ i₁) *
        ((matStar A₁ *ᵥ (A₁ *ᵥ v₁)) i₁ * (u₂ ⬝ᵥ (matStar A₂ *ᵥ v₂))) =
      (u₁ ⬝ᵥ ((matStar A₁ * A₁) *ᵥ v₁)) * (u₂ ⬝ᵥ (matStar A₂ *ᵥ v₂)) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [boolVec, mul, Fin.addCases_left, u₁, dotProduct, Finset.sum_mul, mul_assoc]
  have hl2 : ∑ i₂ : Fin m₂,
      boolVec (mul N₁ N₂).init (Fin.natAdd m₁ i₂) * (matStar A₂ *ᵥ v₂) i₂ =
      (u₁ ⬝ᵥ v₁) * (u₂ ⬝ᵥ (matStar A₂ *ᵥ v₂)) := by
    rw [← heps]
    simp only [boolVec, mul, Fin.addCases_right, u₂, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases hex : ∃ i, N₁.init i = true ∧ N₁.accept i = true <;> cases N₂.init i₂ <;> simp [hex]
  rw [hl1, hl2, ← add_mul, add_comm, ← dotProduct_add_right']
  have hunf : v₁ + (matStar A₁ * A₁) *ᵥ v₁ = matStar A₁ *ᵥ v₁ := by
    calc v₁ + (matStar A₁ * A₁) *ᵥ v₁ = 1 *ᵥ v₁ + (matStar A₁ * A₁) *ᵥ v₁ := by
          rw [Matrix.one_mulVec]
      _ = (1 + matStar A₁ * A₁) *ᵥ v₁ := (Matrix.add_mulVec _ _ _).symm
      _ = matStar A₁ *ᵥ v₁ := by rw [one_add_matStar_mul]
  rw [hunf]

private theorem path_mul_right {m₁ m₂ : ℕ} (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂)
    {i₂ : Fin m₂} {w : List α} {j : Fin (m₁ + m₂)} :
    (mul N₁ N₂).path (Fin.natAdd m₁ i₂) w j ↔
      ∃ j₂, j = Fin.natAdd m₁ j₂ ∧ N₂.path i₂ w j₂ := by
  induction w generalizing i₂ with
  | nil =>
    simp only [path]
    exact ⟨fun h ↦ ⟨i₂, h.symm, rfl⟩, fun ⟨j₂, hj, h2⟩ ↦ by subst h2; exact hj.symm⟩
  | cons a w ih =>
    simp only [path]
    constructor
    · rintro ⟨k, hk, hkw⟩
      refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k hk hkw
      · intro hk₁ _; simp [mul] at hk₁
      · intro hk₂ hkw₂
        simp only [mul, Fin.addCases_right] at hk₂
        rcases (ih.1 hkw₂) with ⟨j₂, hj, hp⟩
        exact ⟨j₂, hj, ⟨k₂, hk₂, hp⟩⟩
    · rintro ⟨j₂, hj, ⟨k₂, hk₂, hp⟩⟩
      exact ⟨Fin.natAdd m₁ k₂, by simp [mul, hk₂], ih.2 ⟨j₂, hj, hp⟩⟩

private theorem path_mul_left_to_right {m₁ m₂ : ℕ} (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂)
    {i₁ : Fin m₁} {w : List α} {j₂ : Fin m₂} :
    (mul N₁ N₂).path (Fin.castAdd m₂ i₁) w (Fin.natAdd m₁ j₂) ↔
      ∃ w₁ w₂ k₁ k₂, w = w₁ ++ w₂ ∧ w₁ ≠ [] ∧ N₁.path i₁ w₁ k₁ ∧
        N₁.accept k₁ = true ∧ N₂.init k₂ = true ∧ N₂.path k₂ w₂ j₂ := by
  induction w generalizing i₁ with
  | nil =>
    simp only [path, fin_castAdd_ne_natAdd, false_iff]
    rintro ⟨w₁, w₂, _, _, hw, hne, _⟩
    exact hne (List.append_eq_nil_iff.1 hw.symm).1
  | cons a w ih =>
    simp only [path]
    constructor
    · rintro ⟨k, hk, hkw⟩
      refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k hk hkw
      · intro hk₁ hkw₁
        simp only [mul, Fin.addCases_left] at hk₁
        rcases (ih.1 hkw₁) with ⟨w₁, w₂, r₁, r₂, rfl, _, hp₁, ha₁, hi₂, hp₂⟩
        exact ⟨a :: w₁, w₂, r₁, r₂, rfl, List.cons_ne_nil _ _, ⟨k₁, hk₁, hp₁⟩, ha₁, hi₂, hp₂⟩
      · intro hk₂ hkw₂
        simp only [mul, Fin.addCases_left, Fin.addCases_right, Bool.and_eq_true,
          decide_eq_true_eq] at hk₂
        rcases hk₂ with ⟨⟨r₁, hstep, ha₁⟩, hi₂⟩
        rcases (path_mul_right N₁ N₂).1 hkw₂ with ⟨j₂', hj', hp₂⟩
        have hjj : j₂ = j₂' := (Fin.natAdd_inj m₁).1 hj'
        subst hjj
        exact ⟨[a], w, r₁, k₂, rfl, List.cons_ne_nil _ _, ⟨r₁, hstep, rfl⟩, ha₁, hi₂, hp₂⟩
    · rintro ⟨w₁, w₂, r₁, r₂, hw, hne, hp₁, ha₁, hi₂, hp₂⟩
      cases w₁ with
      | nil => exact (hne rfl).elim
      | cons b w₁' =>
        simp only [List.cons_append, List.cons.injEq] at hw
        rcases hw with ⟨rfl, rfl⟩
        rcases hp₁ with ⟨k₁, hstep, hpk⟩
        cases w₁' with
        | nil =>
          simp only [path] at hpk
          subst hpk
          refine ⟨Fin.natAdd m₁ r₂, ?_, (path_mul_right N₁ N₂).2 ⟨j₂, rfl, hp₂⟩⟩
          simp only [mul, Fin.addCases_left, Fin.addCases_right, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨⟨k₁, hstep, ha₁⟩, hi₂⟩
        | cons c w₁'' =>
          refine ⟨Fin.castAdd m₂ k₁, ?_, ih.2 ⟨c :: w₁'', w₂, r₁, r₂, rfl,
            List.cons_ne_nil _ _, hpk, ha₁, hi₂, hp₂⟩⟩
          simp [mul, hstep]

private theorem lang_mul {m₁ m₂ : ℕ} (N₁ : FinNFA α m₁) (N₂ : FinNFA α m₂) :
    (mul N₁ N₂).lang = N₁.lang * N₂.lang := by
  ext w
  change (∃ i j, (mul N₁ N₂).init i = true ∧ (mul N₁ N₂).path i w j ∧
      (mul N₁ N₂).accept j = true) ↔ w ∈ N₁.lang * N₂.lang
  rw [Language.mem_mul]
  constructor
  · rintro ⟨i, j, hi, hpath, hj⟩
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j hj hpath
    · intro hj₁ _; simp [mul] at hj₁
    · intro hj₂ hpath₂
      simp only [mul, Fin.addCases_right] at hj₂
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i hi hpath₂
      · intro hi₁ hp₁
        simp only [mul, Fin.addCases_left] at hi₁
        rcases (path_mul_left_to_right N₁ N₂).1 hp₁ with
          ⟨w₁, w₂, r₁, r₂, rfl, _, hp1, ha1, hi2, hp2⟩
        exact ⟨w₁, ⟨i₁, r₁, hi₁, hp1, ha1⟩, w₂, ⟨r₂, j₂, hi2, hp2, hj₂⟩, rfl⟩
      · intro hi₂ hp₂
        simp only [mul, Fin.addCases_right, Bool.and_eq_true, decide_eq_true_eq] at hi₂
        rcases hi₂ with ⟨⟨k₁, hk1i, hk1a⟩, hi₂'⟩
        rcases (path_mul_right N₁ N₂).1 hp₂ with ⟨j₂', hj', hp2⟩
        have hjj : j₂ = j₂' := (Fin.natAdd_inj m₁).1 hj'
        subst hjj
        exact ⟨[], ⟨k₁, k₁, hk1i, rfl, hk1a⟩, w, ⟨i₂, j₂, hi₂', hp2, hj₂⟩, rfl⟩
  · rintro ⟨w₁, ⟨i₁, k₁, hi₁, hp₁, ha₁⟩, w₂, ⟨i₂, j₂, hi₂, hp₂, hj₂⟩, rfl⟩
    cases w₁ with
    | nil =>
      simp only [path] at hp₁
      subst hp₁
      refine ⟨Fin.natAdd m₁ i₂, Fin.natAdd m₁ j₂, ?_,
        (path_mul_right N₁ N₂).2 ⟨j₂, rfl, hp₂⟩, by simp [mul, hj₂]⟩
      simp only [mul, Fin.addCases_right, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨i₁, hi₁, ha₁⟩, hi₂⟩
    | cons a w₁' =>
      refine ⟨Fin.castAdd m₂ i₁, Fin.natAdd m₁ j₂, by simp [mul, hi₁],
        (path_mul_left_to_right N₁ N₂).2 ⟨a :: w₁', w₂, k₁, i₂, rfl, List.cons_ne_nil _ _,
          hp₁, ha₁, hi₂, hp₂⟩, by simp [mul, hj₂]⟩

private theorem mat_plusLoop [Fintype α] (f : α → K) {m : ℕ} (N : FinNFA α m) :
    (plusLoop N).mat f =
      N.mat f + Matrix.vecMulVec (N.mat f *ᵥ boolVec N.accept) (boolVec N.init) := by
  ext i j
  simp only [mat, plusLoop, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    boolVec]
  by_cases hj : N.init j = true
  · simp only [hj, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte, mul_one]
    have hcomm : ∑ k : Fin m,
        (∑ a : α, if N.step a i k = true then f a else 0) *
          (if N.accept k = true then (1 : K) else 0) =
        ∑ a : α, ∑ k : Fin m,
          if N.step a i k = true ∧ N.accept k = true then f a else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp_all
    rw [hcomm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [finset_sum_ite_idem]
    simp only [Finset.mem_univ, true_and]
    by_cases h1 : N.step a i j = true <;>
      by_cases h2 : ∃ k, N.step a i k = true ∧ N.accept k = true <;>
      simp [h1, h2]
  · simp [hj]

private theorem eval_star [Fintype α] (f : α → K) {m : ℕ} (N : FinNFA α m) :
    (star N).eval f = (N.eval f)∗ := by
  rw [star, eval_add, eval_one]
  let A := N.mat f
  let u := boolVec (K := K) N.init
  let v := boolVec (K := K) N.accept
  let B := (plusLoop N).mat f
  let x := u ⬝ᵥ (matStar A *ᵥ v)
  have hB : B = A + Matrix.vecMulVec (A *ᵥ v) u := mat_plusLoop f N
  have hAB : A ≤ₘ B := by
    rw [hB]
    refine MatLE.mk fun i j ↦ ?_
    rw [Matrix.add_apply, add_eq_sup]
    exact le_sup_left
  have huv_le_one : u ⬝ᵥ v ≤ 1 := by
    rw [dotProduct, finset_sum_le_iff]
    intro i _
    simp only [u, v, boolVec]
    cases N.init i <;> cases N.accept i <;> simp
  have hle1 : x∗ ≤ 1 + (plusLoop N).eval f := by
    refine kstar_le_of_mul_le_right (by rw [add_eq_sup]; exact le_sup_left) ?_
    rw [mul_add, mul_one]
    refine add_le ?_ ?_
    · exact (dotProduct_mono le_rfl (mulVec_mono (matStar_mono hAB) le_rfl)).trans
        (by rw [add_eq_sup]; exact le_sup_right)
    · have hunf : matStar A = 1 + matStar A * A := (one_add_matStar_mul A).symm
      have hx_split : x = u ⬝ᵥ v + u ⬝ᵥ ((matStar A * A) *ᵥ v) := by
        change u ⬝ᵥ (matStar A *ᵥ v) = _
        conv_lhs => rw [hunf]
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add_right']
      have hterm2 : (u ⬝ᵥ ((matStar A * A) *ᵥ v)) * (u ⬝ᵥ (matStar B *ᵥ v)) ≤
          u ⬝ᵥ (matStar B *ᵥ v) := by
        calc (u ⬝ᵥ ((matStar A * A) *ᵥ v)) * (u ⬝ᵥ (matStar B *ᵥ v))
            = u ⬝ᵥ (matStar A *ᵥ (Matrix.vecMulVec (A *ᵥ v) u *ᵥ (matStar B *ᵥ v))) := by
                rw [← Matrix.mulVec_mulVec, vecMulVec_mulVec_eq, mulVec_mul_right',
                  ← dotProduct_mul_right']
          _ ≤ u ⬝ᵥ (matStar B *ᵥ (B *ᵥ (matStar B *ᵥ v))) := by
                refine dotProduct_mono le_rfl (mulVec_mono (matStar_mono hAB) ?_)
                refine mulVec_mono ?_ le_rfl
                rw [hB]
                refine MatLE.mk fun i j ↦ ?_
                rw [Matrix.add_apply, add_eq_sup]
                exact le_sup_right
          _ = u ⬝ᵥ ((matStar B * B * matStar B) *ᵥ v) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ ≤ u ⬝ᵥ (matStar B *ᵥ v) := by
                refine dotProduct_mono le_rfl (mulVec_mono ?_ le_rfl)
                exact (matMul_mono (matStar_mul_le B) MatLE.rfl).trans
                  (MatLE.of_eq (matStar_mul_matStar B))
      change x * (u ⬝ᵥ (matStar B *ᵥ v)) ≤ 1 + u ⬝ᵥ (matStar B *ᵥ v)
      rw [hx_split, add_mul]
      refine add_le ?_ (hterm2.trans (by rw [add_eq_sup]; exact le_sup_right))
      exact (calc (u ⬝ᵥ v) * (u ⬝ᵥ (matStar B *ᵥ v))
          ≤ 1 * (u ⬝ᵥ (matStar B *ᵥ v)) := mul_left_mono huv_le_one
        _ = u ⬝ᵥ (matStar B *ᵥ v) := one_mul _).trans
        (by rw [add_eq_sup]; exact le_sup_right)
  have hle2 : 1 + (plusLoop N).eval f ≤ x∗ := by
    refine add_le one_le_kstar ?_
    let w : Fin m → K := fun i ↦ (matStar A *ᵥ v) i * x∗
    have hv_le_w : v ≤ w := by
      intro i
      calc v i = (1 *ᵥ v) i * 1 := by rw [Matrix.one_mulVec, mul_one]
        _ ≤ (matStar A *ᵥ v) i * x∗ :=
            mul_le_mul' (mulVec_mono (one_le_matStar A) le_rfl i) one_le_kstar
    have hBw : B *ᵥ w ≤ w := by
      rw [hB, Matrix.add_mulVec, vecAdd_le_iff]
      constructor
      · intro i
        change (A *ᵥ (fun j ↦ (matStar A *ᵥ v) j * x∗)) i ≤ (matStar A *ᵥ v) i * x∗
        rw [mulVec_mul_right', Matrix.mulVec_mulVec]
        exact mul_left_mono (mulVec_mono (mul_matStar_le A) le_rfl i)
      · intro i
        change (Matrix.vecMulVec (A *ᵥ v) u *ᵥ (fun j ↦ (matStar A *ᵥ v) j * x∗)) i ≤
          (matStar A *ᵥ v) i * x∗
        rw [vecMulVec_mulVec_eq]
        change (A *ᵥ v) i * (u ⬝ᵥ (fun j ↦ (matStar A *ᵥ v) j * x∗)) ≤ (matStar A *ᵥ v) i * x∗
        rw [← dotProduct_mul_right']
        have hAv : (A *ᵥ v) i ≤ (matStar A *ᵥ v) i := by
          have hA_le : A ≤ₘ matStar A :=
            (MatLE.of_eq (Matrix.mul_one A).symm).trans
              ((matMul_mono MatLE.rfl (one_le_matStar A)).trans (mul_matStar_le A))
          exact mulVec_mono hA_le le_rfl i
        exact mul_le_mul' hAv mul_kstar_le_kstar
    have hBsv : matStar B *ᵥ v ≤ w :=
      (mulVec_mono MatLE.rfl hv_le_w).trans (matStar_mulVec_le_self hBw)
    change u ⬝ᵥ (matStar B *ᵥ v) ≤ x∗
    calc u ⬝ᵥ (matStar B *ᵥ v) ≤ u ⬝ᵥ w := dotProduct_mono le_rfl hBsv
      _ = x * x∗ := (dotProduct_mul_right' u (matStar A *ᵥ v) x∗).symm
      _ ≤ x∗ := mul_kstar_le_kstar
  exact le_antisymm hle2 hle1

private theorem path_plusLoop_of_path {m : ℕ} (N : FinNFA α m) {i j : Fin m} {w : List α}
    (h : N.path i w j) : (plusLoop N).path i w j := by
  induction w generalizing i with
  | nil => exact h
  | cons a w ih =>
    rcases h with ⟨k, hstep, hp⟩
    exact ⟨k, by simp [plusLoop, hstep], ih hp⟩

private theorem path_plusLoop_elim {m : ℕ} (N : FinNFA α m) :
    ∀ (w : List α) (i j : Fin m),
      (plusLoop N).path i w j → N.accept j = true →
      ∃ w₁ w₂ k, w = w₁ ++ w₂ ∧ N.path i w₁ k ∧ N.accept k = true ∧ w₂ ∈ N.lang∗
  | [], i, j, hp, hj => by
    simp only [path] at hp
    subst hp
    exact ⟨[], [], i, rfl, rfl, hj, Language.nil_mem_kstar _⟩
  | a :: w, i, j, ⟨r, hstep, hkw⟩, hj => by
    simp only [plusLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases path_plusLoop_elim N w r j hkw hj with ⟨w₁, w₂, k, hw, hp₁, ha₁, hw₂⟩
    rcases hstep with hdir | ⟨⟨m', ham, hma⟩, hri⟩
    · exact ⟨a :: w₁, w₂, k, by simp [hw], ⟨r, hdir, hp₁⟩, ha₁, hw₂⟩
    · have hw₁ : w₁ ∈ N.lang := ⟨r, k, hri, hp₁, ha₁⟩
      have hmul : N.lang * N.lang∗ ≤ N.lang∗ := mul_kstar_le_kstar
      have hw12 : w₁ ++ w₂ ∈ N.lang∗ := hmul (Language.append_mem_mul hw₁ hw₂)
      exact ⟨[a], w₁ ++ w₂, m', by simp [hw], ⟨m', ham, rfl⟩, hma, hw12⟩

private theorem path_plusLoop_append {m : ℕ} (N : FinNFA α m) :
    ∀ (w₁ : List α) {w₂ : List α} {i k i₂ j : Fin m},
      w₁ ≠ [] → N.path i w₁ k → N.accept k = true → N.init i₂ = true →
      (plusLoop N).path i₂ w₂ j → (plusLoop N).path i (w₁ ++ w₂) j
  | [], _, _, _, _, _, hne, _, _, _, _ => (hne rfl).elim
  | [a], _, i, k, i₂, j, _, hp, hk, hi₂, hp₂ => by
    rcases hp with ⟨r, har, hrk⟩
    simp only [path] at hrk
    subst hrk
    refine ⟨i₂, ?_, hp₂⟩
    simp only [plusLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨⟨r, har, hk⟩, hi₂⟩
  | a :: b :: w₁, _, i, k, i₂, j, _, ⟨r, har, hrb⟩, hk, hi₂, hp₂ =>
    ⟨r, by simp [plusLoop, har],
      path_plusLoop_append N (b :: w₁) (List.cons_ne_nil _ _) hrb hk hi₂ hp₂⟩

private theorem lang_star {m : ℕ} (N : FinNFA α m) : (star N).lang = N.lang∗ := by
  rw [star, lang_add, lang_one]
  ext w
  simp only [Language.mem_add, Language.mem_one]
  constructor
  · rintro (rfl | ⟨i, j, hi, hp, hj⟩)
    · exact Language.nil_mem_kstar _
    · rcases path_plusLoop_elim N w i j hp hj with ⟨w₁, w₂, k, rfl, hp₁, ha₁, hw₂⟩
      have hmul : N.lang * N.lang∗ ≤ N.lang∗ := mul_kstar_le_kstar
      exact hmul (Language.append_mem_mul ⟨i, k, hi, hp₁, ha₁⟩ hw₂)
  · intro hw
    rw [Language.mem_kstar_iff_exists_nonempty] at hw
    rcases hw with ⟨S, rfl, hS⟩
    cases S with
    | nil => exact Or.inl rfl
    | cons y S' =>
      right
      have hmem : ∀ (u : List α) (L : List (List α)),
          (u ∈ N.lang ∧ u ≠ []) → (∀ z ∈ L, z ∈ N.lang ∧ z ≠ []) →
          (u :: L).flatten ∈ (plusLoop N).lang := by
        intro u L
        induction L generalizing u with
        | nil =>
          rintro ⟨⟨i, j, hi, hp, hj⟩, _⟩ _
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
          exact ⟨i, j, hi, path_plusLoop_of_path N hp, hj⟩
        | cons z L ih =>
          rintro ⟨⟨i, k, hi, hp₁, hk⟩, hne⟩ hL
          have hz : z ∈ N.lang ∧ z ≠ [] := hL z List.mem_cons_self
          have hrest : (z :: L).flatten ∈ (plusLoop N).lang :=
            ih z hz (fun t ht ↦ hL t (List.mem_cons_of_mem z ht))
          rcases hrest with ⟨i₂, j, hi₂, hp₂, hj⟩
          exact ⟨i, j, hi, path_plusLoop_append N u hne hp₁ hk hi₂ hp₂, hj⟩
      exact hmem y S' (hS y List.mem_cons_self) (fun z hz ↦ hS z (List.mem_cons_of_mem y hz))

private def regexSize : RegularExpression α → ℕ
  | .zero => 0
  | .epsilon => 1
  | .char _ => 2
  | .plus r₁ r₂ => regexSize r₁ + regexSize r₂
  | .comp r₁ r₂ => regexSize r₁ + regexSize r₂
  | .star r => 1 + regexSize r

private def ofRegex [DecidableEq α] : (r : RegularExpression α) → FinNFA α (regexSize r)
  | .zero => zero
  | .epsilon => one
  | .char a => char a
  | .plus r₁ r₂ => add (ofRegex r₁) (ofRegex r₂)
  | .comp r₁ r₂ => mul (ofRegex r₁) (ofRegex r₂)
  | .star r => star (ofRegex r)

private theorem eval_ofRegex [Fintype α] [DecidableEq α] (f : α → K) (r : RegularExpression α) :
    (ofRegex r).eval f = kaEval f r := by
  induction r with
  | zero =>
    rw [kaEval_zero_ctor]
    exact eval_zero f
  | epsilon =>
    rw [kaEval_epsilon]
    exact eval_one f
  | char a =>
    rw [kaEval_char]
    exact eval_char f a
  | plus r₁ r₂ ih₁ ih₂ =>
    rw [kaEval_plus]
    change (add (ofRegex r₁) (ofRegex r₂)).eval f = _
    rw [eval_add, ih₁, ih₂]
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [kaEval_comp]
    change (mul (ofRegex r₁) (ofRegex r₂)).eval f = _
    rw [eval_mul, ih₁, ih₂]
  | star r ih =>
    rw [kaEval_star]
    change (star (ofRegex r)).eval f = _
    rw [eval_star, ih]

private theorem lang_ofRegex [DecidableEq α] (r : RegularExpression α) :
    (ofRegex r).lang = r.matches' := by
  induction r with
  | zero => exact lang_zero
  | epsilon => exact lang_one
  | char a => exact lang_char a
  | plus r₁ r₂ ih₁ ih₂ =>
    change (add (ofRegex r₁) (ofRegex r₂)).lang = _
    rw [lang_add, ih₁, ih₂, RegularExpression.plus_def, RegularExpression.matches'_add]
  | comp r₁ r₂ ih₁ ih₂ =>
    change (mul (ofRegex r₁) (ofRegex r₂)).lang = _
    rw [lang_mul, ih₁, ih₂, RegularExpression.comp_def, RegularExpression.matches'_mul]
  | star r ih =>
    change (star (ofRegex r)).lang = _
    rw [lang_star, ih, RegularExpression.matches'_star]

end FinNFA

/-! ### Deterministic finite automata, powerset determinization, and minimization -/

private structure FinDFA (α : Type*) (m : ℕ) where
  start : Fin m
  step : Fin m → α → Fin m
  accept : Fin m → Bool

namespace FinDFA

variable {α : Type*} {K : Type u} [KleeneAlgebra K]

private def run {m : ℕ} (D : FinDFA α m) : Fin m → List α → Fin m
  | q, [] => q
  | q, a :: w => D.run (D.step q a) w

private theorem run_append {m : ℕ} (D : FinDFA α m) (q : Fin m) (w₁ w₂ : List α) :
    D.run q (w₁ ++ w₂) = D.run (D.run q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

private def lang {m : ℕ} (D : FinDFA α m) : Language α :=
  {w | D.accept (D.run D.start w) = true}

private def toNFA {m : ℕ} (D : FinDFA α m) : FinNFA α m where
  init q := decide (q = D.start)
  step a q r := decide (D.step q a = r)
  accept := D.accept

private noncomputable def ofNFA {m : ℕ} (N : FinNFA α m) :
    FinDFA α (Fintype.card (Fin m → Bool)) :=
  let e := Fintype.equivFin (Fin m → Bool)
  { start := e N.init
    step := fun q a ↦ e fun j ↦ decide (∃ i, e.symm q i = true ∧ N.step a i j = true)
    accept := fun q ↦ decide (∃ i, e.symm q i = true ∧ N.accept i = true) }

private theorem ofNFA_run {m : ℕ} (N : FinNFA α m) (S : Fin m → Bool) (w : List α) :
    ∀ j, (Fintype.equivFin (Fin m → Bool)).symm
      ((ofNFA N).run (Fintype.equivFin (Fin m → Bool) S) w) j = true ↔
      ∃ i, S i = true ∧ N.path i w j := by
  let e := Fintype.equivFin (Fin m → Bool)
  induction w generalizing S with
  | nil =>
    intro j
    simp only [run, Equiv.symm_apply_apply, FinNFA.path]
    exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨i, hi, hij⟩ ↦ hij ▸ hi⟩
  | cons a w ih =>
    intro j
    have hstep : (ofNFA N).step (e S) a =
        e fun k ↦ decide (∃ i, S i = true ∧ N.step a i k = true) := by
      simp [ofNFA, e]
    change e.symm ((ofNFA N).run ((ofNFA N).step (e S) a) w) j = true ↔ _
    rw [hstep]
    have hih := ih (fun k ↦ decide (∃ i, S i = true ∧ N.step a i k = true)) j
    rw [hih]
    simp only [decide_eq_true_eq, FinNFA.path]
    constructor
    · rintro ⟨k, ⟨i, hi, hik⟩, hp⟩
      exact ⟨i, hi, ⟨k, hik, hp⟩⟩
    · rintro ⟨i, hi, ⟨k, hik, hp⟩⟩
      exact ⟨k, ⟨i, hi, hik⟩, hp⟩

private theorem ofNFA_lang {m : ℕ} (N : FinNFA α m) : (ofNFA N).lang = N.lang := by
  ext w
  change (ofNFA N).accept ((ofNFA N).run (ofNFA N).start w) = true ↔
    ∃ i j, N.init i = true ∧ N.path i w j ∧ N.accept j = true
  simp only [ofNFA, decide_eq_true_eq]
  have hrun := ofNFA_run N N.init w
  constructor
  · rintro ⟨j, hj, hacc⟩
    rcases (hrun j).1 hj with ⟨i, hi, hp⟩
    exact ⟨i, j, hi, hp, hacc⟩
  · rintro ⟨i, j, hi, hp, hacc⟩
    exact ⟨j, (hrun j).2 ⟨i, hi, hp⟩, hacc⟩

private theorem ofNFA_eval [Fintype α] (f : α → K) {m : ℕ} (N : FinNFA α m) :
    (ofNFA N).toNFA.eval f = N.eval f := by
  let e := Fintype.equivFin (Fin m → Bool)
  let X : Matrix (Fin (Fintype.card (Fin m → Bool))) (Fin m) K :=
    fun q i ↦ if e.symm q i = true then 1 else 0
  refine FinNFA.eval_eq_of_bisim f X ?_ ?_ ?_
  · ext q j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [FinNFA.mat, toNFA, decide_eq_true_eq, X]
    have hlhs : ∑ r : Fin (Fintype.card (Fin m → Bool)),
        (∑ a : α, if (ofNFA N).step q a = r then f a else 0) *
          (if e.symm r j = true then (1 : K) else 0) =
        ∑ a : α, if (∃ i, e.symm q i = true ∧ N.step a i j = true) then f a else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single ((ofNFA N).step q a)]
      · simp [ofNFA, e]
      · intro r _ hne; simp [Ne.symm hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hrhs : ∑ i : Fin m,
        (if e.symm q i = true then (1 : K) else 0) *
          (∑ a : α, if N.step a i j = true then f a else 0) =
        ∑ a : α, if (∃ i, e.symm q i = true ∧ N.step a i j = true) then f a else 0 := by
      have hswap : ∑ i : Fin m,
          (if e.symm q i = true then (1 : K) else 0) *
            (∑ a : α, if N.step a i j = true then f a else 0) =
          ∑ a : α, ∑ i : Fin m,
            if e.symm q i = true ∧ N.step a i j = true then f a else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp_all
      rw [hswap]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [finset_sum_ite_idem]
      simp only [Finset.mem_univ, true_and]
    rw [hlhs, hrhs]
  · funext i
    simp only [Matrix.vecMul, dotProduct, FinNFA.boolVec, toNFA, decide_eq_true_eq, X]
    rw [Finset.sum_eq_single (ofNFA N).start]
    · simp [ofNFA, e]
    · intro q _ hne; simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · funext q
    simp only [Matrix.mulVec, dotProduct, FinNFA.boolVec, toNFA, X]
    have hsum : ∑ i : Fin m,
        (if e.symm q i = true then (1 : K) else 0) * (if N.accept i = true then 1 else 0) =
        ∑ i : Fin m, if e.symm q i = true ∧ N.accept i = true then (1 : K) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp_all
    rw [hsum, finset_sum_ite_idem]
    simp [ofNFA, e]

private def IsReachable {m : ℕ} (D : FinDFA α m) (q : Fin m) : Prop :=
  ∃ w : List α, D.run D.start w = q

private def stateSetoid {m : ℕ} (D : FinDFA α m) : Setoid (Fin m) where
  r q₁ q₂ := ∀ w : List α, D.accept (D.run q₁ w) = D.accept (D.run q₂ w)
  iseqv :=
    ⟨fun _ _ ↦ rfl, fun h w ↦ (h w).symm, fun h1 h2 w ↦ (h1 w).trans (h2 w)⟩

private theorem exists_minimal_dfa [Fintype α] (f : α → K) {m : ℕ} (D : FinDFA α m) :
    ∃ (k : ℕ) (M : FinDFA α k),
      M.lang = D.lang ∧ M.toNFA.eval f = D.toNFA.eval f ∧
      (∀ q : Fin k, M.IsReachable q) ∧
      (∀ q₁ q₂ : Fin k,
        (∀ w : List α, M.accept (M.run q₁ w) = M.accept (M.run q₂ w)) → q₁ = q₂) := by
  classical
  let R := {q : Fin m // D.IsReachable q}
  let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let Dr : FinDFA α (Fintype.card R) :=
    { start := eR ⟨D.start, [], rfl⟩
      step := fun r a ↦
        eR ⟨D.step (eR.symm r).val a, by
          rcases (eR.symm r).property with ⟨w, hw⟩
          exact ⟨w ++ [a], by rw [run_append, hw]; rfl⟩⟩
      accept := fun r ↦ D.accept (eR.symm r).val }
  have hDr_run : ∀ (r : Fin (Fintype.card R)) (w : List α),
      (eR.symm (Dr.run r w)).val = D.run (eR.symm r).val w := by
    intro r w
    induction w generalizing r with
    | nil => rfl
    | cons a w ih =>
      simp only [run]
      rw [ih]
      simp [Dr]
  have hDr_lang : Dr.lang = D.lang := by
    ext w
    change D.accept (eR.symm (Dr.run Dr.start w)).val = true ↔ D.accept (D.run D.start w) = true
    have h := hDr_run Dr.start w
    simp only [Dr, Equiv.symm_apply_apply] at h
    rw [h]
  have hDr_eval : Dr.toNFA.eval f = D.toNFA.eval f := by
    let X : Matrix (Fin (Fintype.card R)) (Fin m) K :=
      fun r q ↦ if (eR.symm r).val = q then 1 else 0
    refine FinNFA.eval_eq_of_bisim f X ?_ ?_ ?_
    · ext r q
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [FinNFA.mat, toNFA, decide_eq_true_eq, X]
      have hlhs : ∑ r' : Fin (Fintype.card R),
          (∑ a : α, if Dr.step r a = r' then f a else 0) *
            (if (eR.symm r').val = q then (1 : K) else 0) =
          ∑ a : α, if D.step (eR.symm r).val a = q then f a else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single (Dr.step r a)]
        · simp [Dr]
        · intro r' _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hrhs : ∑ q' : Fin m,
          (if (eR.symm r).val = q' then (1 : K) else 0) *
            (∑ a : α, if D.step q' a = q then f a else 0) =
          ∑ a : α, if D.step (eR.symm r).val a = q then f a else 0 := by
        rw [Finset.sum_eq_single (eR.symm r).val]
        · simp
        · intro q' _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hlhs, hrhs]
    · funext q
      simp only [Matrix.vecMul, dotProduct, FinNFA.boolVec, toNFA, decide_eq_true_eq, X]
      rw [Finset.sum_eq_single Dr.start]
      · simp only [↓reduceIte, one_mul, Dr, Equiv.symm_apply_apply]
        by_cases h : q = D.start
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro r _ hne; simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · funext r
      simp only [Matrix.mulVec, dotProduct, FinNFA.boolVec, toNFA, X]
      rw [Finset.sum_eq_single (eR.symm r).val]
      · simp only [↓reduceIte, one_mul]; rfl
      · intro q _ hne; simp [Ne.symm hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hDr_reach : ∀ r : Fin (Fintype.card R), Dr.IsReachable r := by
    intro r
    rcases (eR.symm r).property with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    apply eR.symm.injective
    apply Subtype.ext
    have h := hDr_run Dr.start w
    simp only [Dr, Equiv.symm_apply_apply] at h
    exact h.trans hw
  let Q := Quotient Dr.stateSetoid
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let π : Fin (Fintype.card R) → Fin (Fintype.card Q) :=
    fun r ↦ eQ (Quotient.mk Dr.stateSetoid r)
  let M : FinDFA α (Fintype.card Q) :=
    { start := π Dr.start
      step := fun q a ↦
        eQ (Quotient.liftOn (eQ.symm q)
          (fun r ↦ Quotient.mk Dr.stateSetoid (Dr.step r a))
          (fun r₁ r₂ h ↦ Quotient.sound fun w ↦ h (a :: w)))
      accept := fun q ↦
        Quotient.liftOn (eQ.symm q) Dr.accept (fun r₁ r₂ h ↦ h []) }
  have hM_run : ∀ (r : Fin (Fintype.card R)) (w : List α), M.run (π r) w = π (Dr.run r w) := by
    intro r w
    induction w generalizing r with
    | nil => rfl
    | cons a w ih =>
      simp only [run]
      have hstep : M.step (π r) a = π (Dr.step r a) := by simp [M, π]
      rw [hstep, ih]
  have hM_acc : ∀ r : Fin (Fintype.card R), M.accept (π r) = Dr.accept r := by
    intro r
    simp only [M, π, Equiv.symm_apply_apply]
    rfl
  have hM_lang : M.lang = D.lang := by
    rw [← hDr_lang]
    ext w
    change M.accept (M.run (π Dr.start) w) = true ↔ Dr.accept (Dr.run Dr.start w) = true
    rw [hM_run, hM_acc]
  have hM_eval : M.toNFA.eval f = D.toNFA.eval f := by
    rw [← hDr_eval]
    symm
    let P : Matrix (Fin (Fintype.card R)) (Fin (Fintype.card Q)) K :=
      fun r q ↦ if π r = q then 1 else 0
    refine FinNFA.eval_eq_of_bisim f P ?_ ?_ ?_
    · ext r q
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [FinNFA.mat, toNFA, decide_eq_true_eq, P]
      have hlhs : ∑ r' : Fin (Fintype.card R),
          (∑ a : α, if Dr.step r a = r' then f a else 0) * (if π r' = q then (1 : K) else 0) =
          ∑ a : α, if π (Dr.step r a) = q then f a else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single (Dr.step r a)]
        · simp
        · intro r' _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hrhs : ∑ q' : Fin (Fintype.card Q),
          (if π r = q' then (1 : K) else 0) *
            (∑ a : α, if M.step q' a = q then f a else 0) =
          ∑ a : α, if M.step (π r) a = q then f a else 0 := by
        rw [Finset.sum_eq_single (π r)]
        · simp
        · intro q' _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hstep : M.step (π r) a = π (Dr.step r a) := by simp [M, π]
      rw [hstep]
    · funext q
      simp only [Matrix.vecMul, dotProduct, FinNFA.boolVec, toNFA, decide_eq_true_eq, P]
      rw [Finset.sum_eq_single Dr.start]
      · simp only [↓reduceIte, one_mul]
        by_cases h : q = π Dr.start
        · subst h; simp [M]
        · simp [M, h, Ne.symm h]
      · intro r _ hne; simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · funext r
      simp only [Matrix.mulVec, dotProduct, FinNFA.boolVec, toNFA, P]
      rw [Finset.sum_eq_single (π r)]
      · simp only [↓reduceIte, one_mul, hM_acc]; rfl
      · intro q _ hne; simp [Ne.symm hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hM_reach : ∀ q : Fin (Fintype.card Q), M.IsReachable q := by
    intro q
    obtain ⟨r, hr⟩ := Quotient.exists_rep (eQ.symm q)
    rcases hDr_reach r with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    change M.run (π Dr.start) w = q
    rw [hM_run, hw]
    simp [π, hr]
  have hM_ext : ∀ q₁ q₂ : Fin (Fintype.card Q),
      (∀ w : List α, M.accept (M.run q₁ w) = M.accept (M.run q₂ w)) → q₁ = q₂ := by
    intro q₁ q₂ h
    obtain ⟨r₁, hr₁⟩ := Quotient.exists_rep (eQ.symm q₁)
    obtain ⟨r₂, hr₂⟩ := Quotient.exists_rep (eQ.symm q₂)
    have hq₁ : q₁ = π r₁ := by simp [π, hr₁]
    have hq₂ : q₂ = π r₂ := by simp [π, hr₂]
    rw [hq₁, hq₂]
    refine congrArg eQ (Quotient.sound ?_)
    intro w
    have hw := h w
    rw [hq₁, hq₂, hM_run, hM_run, hM_acc, hM_acc] at hw
    exact hw
  exact ⟨Fintype.card Q, M, hM_lang, hM_eval, hM_reach, hM_ext⟩

private theorem eval_eq_of_lang_eq [Fintype α] (f : α → K) {m₁ m₂ : ℕ}
    {D₁ : FinDFA α m₁} {D₂ : FinDFA α m₂}
    (hlang : D₁.lang = D₂.lang) : D₁.toNFA.eval f = D₂.toNFA.eval f := by
  classical
  rcases exists_minimal_dfa f D₁ with ⟨k₁, M₁, hM₁_lang, hM₁_eval, hM₁_reach, _⟩
  rcases exists_minimal_dfa f D₂ with ⟨k₂, M₂, hM₂_lang, hM₂_eval, _, hM₂_ext⟩
  rw [← hM₁_eval, ← hM₂_eval]
  have hMlang : M₁.lang = M₂.lang := by rw [hM₁_lang, hM₂_lang, hlang]
  have hacc_eq : ∀ w : List α,
      M₁.accept (M₁.run M₁.start w) = M₂.accept (M₂.run M₂.start w) := by
    intro w
    have hmem : M₁.accept (M₁.run M₁.start w) = true ↔ M₂.accept (M₂.run M₂.start w) = true := by
      change w ∈ M₁.lang ↔ w ∈ M₂.lang
      rw [hMlang]
    cases h1 : M₁.accept (M₁.run M₁.start w) <;> cases h2 : M₂.accept (M₂.run M₂.start w)
    · rfl
    · exact absurd (hmem.2 h2) (by simp [h1])
    · exact absurd (hmem.1 h1) (by simp [h2])
    · rfl
  let witness₁ : Fin k₁ → List α := fun q ↦ Classical.choose (hM₁_reach q)
  have hwit₁ : ∀ q, M₁.run M₁.start (witness₁ q) = q :=
    fun q ↦ Classical.choose_spec (hM₁_reach q)
  let φ : Fin k₁ → Fin k₂ := fun q ↦ M₂.run M₂.start (witness₁ q)
  have hφ_run : ∀ w, φ (M₁.run M₁.start w) = M₂.run M₂.start w := by
    intro w
    apply hM₂_ext
    intro u
    have h1 := hwit₁ (M₁.run M₁.start w)
    calc M₂.accept (M₂.run (φ (M₁.run M₁.start w)) u)
        = M₂.accept (M₂.run M₂.start (witness₁ (M₁.run M₁.start w) ++ u)) := by
            rw [run_append]
      _ = M₁.accept (M₁.run M₁.start (witness₁ (M₁.run M₁.start w) ++ u)) := (hacc_eq _).symm
      _ = M₁.accept (M₁.run (M₁.run M₁.start (witness₁ (M₁.run M₁.start w))) u) := by
            rw [run_append]
      _ = M₁.accept (M₁.run (M₁.run M₁.start w) u) := by rw [h1]
      _ = M₁.accept (M₁.run M₁.start (w ++ u)) := by rw [run_append]
      _ = M₂.accept (M₂.run M₂.start (w ++ u)) := hacc_eq _
      _ = M₂.accept (M₂.run (M₂.run M₂.start w) u) := by rw [run_append]
  have hφ_start : φ M₁.start = M₂.start := hφ_run []
  have hφ_step : ∀ q a, φ (M₁.step q a) = M₂.step (φ q) a := by
    intro q a
    have h1 : M₁.step q a = M₁.run M₁.start (witness₁ q ++ [a]) := by
      rw [run_append, hwit₁]; rfl
    rw [h1, hφ_run, run_append]
    rfl
  have hφ_acc : ∀ q, M₂.accept (φ q) = M₁.accept q := by
    intro q
    calc M₂.accept (φ q) = M₁.accept (M₁.run M₁.start (witness₁ q)) := (hacc_eq _).symm
      _ = M₁.accept q := by rw [hwit₁]
  let P : Matrix (Fin k₁) (Fin k₂) K := fun q₁ q₂ ↦ if φ q₁ = q₂ then 1 else 0
  refine FinNFA.eval_eq_of_bisim f P ?_ ?_ ?_
  · ext q₁ q₂
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [FinNFA.mat, toNFA, decide_eq_true_eq, P]
    have hlhs : ∑ r₁ : Fin k₁,
        (∑ a : α, if M₁.step q₁ a = r₁ then f a else 0) * (if φ r₁ = q₂ then (1 : K) else 0) =
        ∑ a : α, if φ (M₁.step q₁ a) = q₂ then f a else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (M₁.step q₁ a)]
      · simp
      · intro r₁ _ hne; simp [Ne.symm hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hrhs : ∑ r₂ : Fin k₂,
        (if φ q₁ = r₂ then (1 : K) else 0) *
          (∑ a : α, if M₂.step r₂ a = q₂ then f a else 0) =
        ∑ a : α, if M₂.step (φ q₁) a = q₂ then f a else 0 := by
      rw [Finset.sum_eq_single (φ q₁)]
      · simp
      · intro r₂ _ hne; simp [Ne.symm hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hφ_step]
  · funext q₂
    simp only [Matrix.vecMul, dotProduct, FinNFA.boolVec, toNFA, decide_eq_true_eq, P]
    rw [Finset.sum_eq_single M₁.start]
    · simp only [↓reduceIte, one_mul, hφ_start]
      by_cases h : q₂ = M₂.start
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro q₁ _ hne; simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · funext q₁
    simp only [Matrix.mulVec, dotProduct, FinNFA.boolVec, toNFA, P]
    rw [Finset.sum_eq_single (φ q₁)]
    · simp only [↓reduceIte, one_mul, hφ_acc]; rfl
    · intro q₂ _ hne; simp [Ne.symm hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end FinDFA

/-- Kozen's (1994) Completeness Theorem for Kleene algebras: if two regular expressions over a
finite alphabet denote the same regular language, they evaluate to the same element in every
Kleene algebra. -/
theorem kaEval_eq_of_matches'_eq {α : Type*} [Finite α]
    {K : Type u} [KleeneAlgebra K] (f : α → K) {r₁ r₂ : RegularExpression α}
    (h : r₁.matches' = r₂.matches') : kaEval f r₁ = kaEval f r₂ := by
  have : Fintype α := Fintype.ofFinite α
  classical
  rw [← FinNFA.eval_ofRegex f r₁, ← FinNFA.eval_ofRegex f r₂,
    ← FinDFA.ofNFA_eval f (FinNFA.ofRegex r₁), ← FinDFA.ofNFA_eval f (FinNFA.ofRegex r₂)]
  refine FinDFA.eval_eq_of_lang_eq f ?_
  rw [FinDFA.ofNFA_lang, FinDFA.ofNFA_lang, FinNFA.lang_ofRegex, FinNFA.lang_ofRegex, h]

end Papers.arxiv_2205_03311
