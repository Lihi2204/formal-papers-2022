/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Tinani, "Cryptanalysis of a System
   based on Twisted Dihedral Group Algebras", arXiv:2207.10979 (v1),
   https://arxiv.org/abs/2207.10979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10979.ReductionAndAttack
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic

/-!
# Worked Cryptanalysis Examples and Non-Vacuity Witnesses

Formalizes Section 5.3 (Examples 1, 2, and 3) of Simran Tinani, "Cryptanalysis of a System based
on Twisted Dihedral Group Algebras" (`arXiv:2207.10979v1`), verifying by exact finite-field
arithmetic that for `(n, q, λ) ∈ {(23, 23, 11), (19, 19, 18), (41, 41, 29)}`, the recovered key
pair `(s̃, t̃)` satisfies `s̃ ∈ F^{α_λ} C_n`, `t̃ ∈ Γ_{α_λ}`, `s̃ * h * t̃ = s * h * t`, `s̃ ≠ s`,
and `t̃ ≠ t` (providing concrete counterexamples to injectivity of the two-sided action as well as
non-vacuity witnesses for the full protocol and attack pipeline).

## Main declarations

* `Papers.arxiv_2207_10979.example1_dpd_collision`: verification of Example 1 (`n = q = 23`,
  `λ = 11`).
* `Papers.arxiv_2207_10979.example2_dpd_collision`: verification of Example 2 (`n = q = 19`,
  `λ = 18`).
* `Papers.arxiv_2207_10979.example3_dpd_collision`: verification of Example 3 (`n = q = 41`,
  `λ = 29`).
* `Papers.arxiv_2207_10979.nonVacuity_full_pipeline`: joint non-vacuity witness showing
  non-isomorphism to the untwisted group algebra (`18` is a non-square in `F_{19}`), key-exchange
  correctness, invertibility of the circulant matrices, and algorithmic DPD key recovery on
  `(n, q, λ) = (19, 19, 18)`.

## Source correspondence

* `main.tex` (`\subsection{Examples}`, lines 584–647).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide errata.
-/

public section

open TauCeti
open scoped Matrix

namespace Papers.arxiv_2207_10979

section WorkedExamples

/-- Construct a vector `ZMod n → ZMod n` from a list of residues in `ZMod n`. -/
def vecOfList {n : ℕ} (xs : List (ZMod n)) : ZMod n → ZMod n :=
  fun i ↦ xs.getD (ZMod.val i) 0

/-- Construct a unit in `(ZMod q)ˣ` from a nonzero residue modulo a prime `q`. -/
def unitZMod {q : ℕ} [Fact (Nat.Prime q)] (x : ZMod q) (hx : x ≠ 0) : (ZMod q)ˣ :=
  Units.mk0 x hx

private theorem sum_zmod_eq_fin_list {n : ℕ} [NeZero n] (f : ZMod n → ZMod n) :
    (∑ i : ZMod n, f i) = ((List.finRange n).map fun k ↦ f (k.1 : ZMod n)).sum := by
  let e : Fin n ≃ ZMod n :=
    { toFun := fun k ↦ (k.1 : ZMod n)
      invFun := fun i ↦ ⟨ZMod.val i, ZMod.val_lt i⟩
      left_inv := fun k ↦ Fin.ext (ZMod.val_cast_of_lt k.2)
      right_inv := fun i ↦ ZMod.natCast_zmod_val i }
  rw [← Equiv.sum_comp e, Fin.sum_univ_def]
  rfl

/-- Private helper lifting verified circulant vector collisions to full DPD collisions in
`twistedMonoidAlgebra (ZMod q) (DihedralGroup n) (cocycleAlpha n lam)`. -/
private theorem dpd_collision_of_vec_collision {n : ℕ} [NeZero n] (lam : (ZMod n)ˣ)
    (c d a b a' b' : ZMod n → ZMod n)
    (hb : ∀ i : ZMod n, b i = b (-i))
    (hb' : ∀ i : ZMod n, b' i = b' (-i))
    (hrot : (lam : ZMod n) • (Matrix.circulant (zVec b d) *ᵥ a) =
      (lam : ZMod n) • (Matrix.circulant (zVec b' d) *ᵥ a'))
    (hrefl : Matrix.circulant (zVec b c) *ᵥ a = Matrix.circulant (zVec b' c) *ᵥ a')
    (ha_ne : a 0 ≠ a' 0) (hb_ne : b 0 ≠ b' 0) :
    let h := rotOfVec lam c + reflOfVec lam d
    let s := rotOfVec lam a
    let t := reflOfVec lam b
    let s' := rotOfVec lam a'
    let t' := reflOfVec lam b'
    IsDPDSolution lam h (s * h * t) s' t' ∧ s ≠ s' ∧ t ≠ t' := by
  dsimp only
  have hcol : rotOfVec lam a' * (rotOfVec lam c + reflOfVec lam d) * reflOfVec lam b' =
      rotOfVec lam a * (rotOfVec lam c + reflOfVec lam d) * reflOfVec lam b := by
    rw [triple_mul_rotOfVec_reflOfVec lam _ a' b' hb',
      triple_mul_rotOfVec_reflOfVec lam _ a b hb]
    simp only [rotVec_add, rotVec_rotOfVec, rotVec_reflOfVec, add_zero,
      reflVec_add, reflVec_rotOfVec, reflVec_reflOfVec, zero_add]
    rw [hrot, hrefl]
  refine ⟨⟨rotOfVec_mem_rotationSubmodule lam a',
    reflOfVec_mem_reversibleSubmodule lam hb', hcol⟩, ?_, ?_⟩
  · intro hs
    have h0 := congrFun (congrArg (rotVec lam) hs) 0
    simp only [rotVec_rotOfVec] at h0
    exact ha_ne h0
  · intro ht
    have h0 := congrFun (congrArg (reflVec lam) ht) 0
    simp only [reflVec_reflOfVec] at h0
    exact hb_ne h0

private theorem isUnit_circulant_of_mulVec_single {n : ℕ} [NeZero n] (v u : ZMod n → ZMod n)
    (hvu : Matrix.circulant v *ᵥ u = Pi.single 0 1)
    (huv : Matrix.circulant u *ᵥ v = Pi.single 0 1) :
    IsUnit (Matrix.circulant v) := by
  have h1 : Matrix.circulant v * Matrix.circulant u = 1 := by
    rw [Matrix.circulant_mul, hvu, Matrix.circulant_single_one]
  have h2 : Matrix.circulant u * Matrix.circulant v = 1 := by
    rw [Matrix.circulant_mul, huv, Matrix.circulant_single_one]
  exact ⟨⟨Matrix.circulant v, Matrix.circulant u, h1, h2⟩, rfl⟩

/-! ### Example 1 (`n = 23`, `q = 23`, `λ = 11`) -/

/-- Public rotation vector `c` in Example 1 (`n = q = 23`). -/
def ex1C : ZMod 23 → ZMod 23 :=
  vecOfList [19, 9, 4, 14, 6, 13, 21, 18, 18, 10, 9, 2, 5, 15, 13, 22, 18, 13, 16, 20, 11, 2, 11]

/-- Public reflection vector `d` in Example 1 (`n = q = 23`). -/
def ex1D : ZMod 23 → ZMod 23 :=
  vecOfList [6, 18, 7, 17, 8, 20, 20, 17, 7, 15, 1, 11, 9, 17, 4, 11, 16, 5, 17, 19, 18, 19, 20]

/-- Alice's secret rotation vector `a` in Example 1 (`n = q = 23`). -/
def ex1A : ZMod 23 → ZMod 23 :=
  vecOfList [20, 17, 20, 22, 18, 18, 11, 12, 2, 3, 18, 11, 2, 18, 3, 14, 10, 2, 13, 14, 3, 9, 17]

/-- Alice's secret reversible reflection vector `b` in Example 1 (`n = q = 23`). -/
def ex1B : ZMod 23 → ZMod 23 :=
  vecOfList [22, 0, 14, 3, 2, 19, 4, 15, 1, 21, 3, 6, 6, 3, 21, 1, 15, 4, 19, 2, 3, 14, 0]

/-- Recovered rotation vector `ã` in Example 1 (`n = q = 23`). -/
def ex1ATilde : ZMod 23 → ZMod 23 :=
  vecOfList [13, 16, 5, 1, 21, 1, 2, 8, 17, 2, 12, 11, 4, 0, 20, 7, 19, 16, 3, 14, 22, 6, 2]

/-- Chosen reversible reflection vector `b̃` in Example 1 (`n = q = 23`). -/
def ex1BTilde : ZMod 23 → ZMod 23 :=
  vecOfList [7, 2, 17, 16, 12, 16, 12, 10, 6, 8, 3, 0, 0, 3, 8, 6, 10, 12, 16, 12, 16, 17, 2]

/-- Verification of Example 1 (`n = q = 23`, `λ = 11`): `(s̃, t̃)` is a valid DPD solution for
`(h, s * h * t)` with `s ≠ s̃` and `t ≠ t̃`. -/
theorem example1_dpd_collision :
    let : Fact (Nat.Prime 23) := ⟨by decide⟩
    let lam : (ZMod 23)ˣ := unitZMod 11 (by decide)
    let h := rotOfVec lam ex1C + reflOfVec lam ex1D
    let s := rotOfVec lam ex1A
    let t := reflOfVec lam ex1B
    let s' := rotOfVec lam ex1ATilde
    let t' := reflOfVec lam ex1BTilde
    IsDPDSolution lam h (s * h * t) s' t' ∧ s ≠ s' ∧ t ≠ t' := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hb : ∀ i : ZMod 23, ex1B i = ex1B (-i) := by
    intro i
    fin_cases i <;> simp only [ex1B, vecOfList] <;> decide
  have hb' : ∀ i : ZMod 23, ex1BTilde i = ex1BTilde (-i) := by
    intro i
    fin_cases i <;> simp only [ex1BTilde, vecOfList] <;> decide
  have hrot : (11 : ZMod 23) • (Matrix.circulant (zVec ex1B ex1D) *ᵥ ex1A) =
      (11 : ZMod 23) • (Matrix.circulant (zVec ex1BTilde ex1D) *ᵥ ex1ATilde) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, zVec_eq_circulant_mulVec, Matrix.mulVec, dotProduct,
      Matrix.circulant, Matrix.of_apply, ex1A, ex1B, ex1D, ex1ATilde, ex1BTilde, vecOfList]
    simp_rw [sum_zmod_eq_fin_list]
    fin_cases i <;> decide
  have hrefl : Matrix.circulant (zVec ex1B ex1C) *ᵥ ex1A =
      Matrix.circulant (zVec ex1BTilde ex1C) *ᵥ ex1ATilde := by
    ext i
    simp only [zVec_eq_circulant_mulVec, Matrix.mulVec, dotProduct, Matrix.circulant,
      Matrix.of_apply, ex1A, ex1B, ex1C, ex1ATilde, ex1BTilde, vecOfList]
    simp_rw [sum_zmod_eq_fin_list]
    fin_cases i <;> decide
  exact dpd_collision_of_vec_collision (unitZMod 11 (by decide))
    ex1C ex1D ex1A ex1B ex1ATilde ex1BTilde hb hb' hrot hrefl
    (by simp only [ex1A, ex1ATilde, vecOfList]; decide)
    (by simp only [ex1B, ex1BTilde, vecOfList]; decide)

/-! ### Example 2 (`n = 19`, `q = 19`, `λ = 18`) -/

/-- Public rotation vector `c` in Example 2 (`n = q = 19`). -/
def ex2C : ZMod 19 → ZMod 19 :=
  vecOfList [14, 5, 13, 4, 10, 12, 8, 6, 17, 18, 15, 1, 14, 14, 15, 15, 13, 4, 6]

/-- Public reflection vector `d` in Example 2 (`n = q = 19`). -/
def ex2D : ZMod 19 → ZMod 19 :=
  vecOfList [7, 7, 11, 13, 4, 11, 12, 3, 11, 18, 8, 3, 3, 6, 11, 17, 1, 7, 10]

/-- Alice's secret rotation vector `a` in Example 2 (`n = q = 19`). -/
def ex2A : ZMod 19 → ZMod 19 :=
  vecOfList [18, 14, 1, 0, 15, 5, 7, 0, 1, 7, 10, 5, 9, 18, 2, 12, 17, 12, 14]

/-- Alice's secret reversible reflection vector `b` in Example 2 (`n = q = 19`). -/
def ex2B : ZMod 19 → ZMod 19 :=
  vecOfList [1, 17, 4, 10, 18, 5, 5, 9, 15, 18, 18, 15, 9, 5, 5, 18, 10, 4, 17]

/-- Recovered rotation vector `ã` in Example 2 (`n = q = 19`). -/
def ex2ATilde : ZMod 19 → ZMod 19 :=
  vecOfList [12, 6, 4, 10, 12, 4, 5, 7, 0, 15, 8, 7, 1, 0, 2, 15, 6, 7, 1]

/-- Chosen reversible reflection vector `b̃` in Example 2 (`n = q = 19`). -/
def ex2BTilde : ZMod 19 → ZMod 19 :=
  vecOfList [14, 13, 11, 10, 3, 3, 1, 1, 3, 16, 16, 3, 1, 1, 3, 3, 10, 11, 13]

private def ex2CInv : ZMod 19 → ZMod 19 :=
  vecOfList [5, 18, 14, 1, 9, 9, 17, 15, 18, 14, 3, 4, 9, 0, 16, 8, 14, 18, 13]

private def ex2DInv : ZMod 19 → ZMod 19 :=
  vecOfList [13, 14, 11, 10, 0, 17, 18, 8, 9, 1, 4, 15, 11, 0, 16, 2, 1, 18, 10]

private def ex2BInv : ZMod 19 → ZMod 19 :=
  vecOfList [10, 4, 7, 11, 18, 8, 10, 6, 8, 10, 10, 8, 6, 10, 8, 18, 11, 7, 4]

private def ex2BTildeInv : ZMod 19 → ZMod 19 :=
  vecOfList [12, 11, 15, 11, 8, 18, 17, 2, 2, 2, 2, 2, 2, 17, 18, 8, 11, 15, 11]

/-- Verification of Example 2 (`n = q = 19`, `λ = 18`): `(s̃, t̃)` is a valid DPD solution for
`(h, s * h * t)` with `s ≠ s̃` and `t ≠ t̃`. -/
theorem example2_dpd_collision :
    let : Fact (Nat.Prime 19) := ⟨by decide⟩
    let lam : (ZMod 19)ˣ := unitZMod 18 (by decide)
    let h := rotOfVec lam ex2C + reflOfVec lam ex2D
    let s := rotOfVec lam ex2A
    let t := reflOfVec lam ex2B
    let s' := rotOfVec lam ex2ATilde
    let t' := reflOfVec lam ex2BTilde
    IsDPDSolution lam h (s * h * t) s' t' ∧ s ≠ s' ∧ t ≠ t' := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hb : ∀ i : ZMod 19, ex2B i = ex2B (-i) := by
    intro i
    fin_cases i <;> simp only [ex2B, vecOfList] <;> decide
  have hb' : ∀ i : ZMod 19, ex2BTilde i = ex2BTilde (-i) := by
    intro i
    fin_cases i <;> simp only [ex2BTilde, vecOfList] <;> decide
  have hrot : (18 : ZMod 19) • (Matrix.circulant (zVec ex2B ex2D) *ᵥ ex2A) =
      (18 : ZMod 19) • (Matrix.circulant (zVec ex2BTilde ex2D) *ᵥ ex2ATilde) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, zVec_eq_circulant_mulVec, Matrix.mulVec, dotProduct,
      Matrix.circulant, Matrix.of_apply, ex2A, ex2B, ex2D, ex2ATilde, ex2BTilde, vecOfList]
    simp_rw [sum_zmod_eq_fin_list]
    fin_cases i <;> decide
  have hrefl : Matrix.circulant (zVec ex2B ex2C) *ᵥ ex2A =
      Matrix.circulant (zVec ex2BTilde ex2C) *ᵥ ex2ATilde := by
    ext i
    simp only [zVec_eq_circulant_mulVec, Matrix.mulVec, dotProduct, Matrix.circulant,
      Matrix.of_apply, ex2A, ex2B, ex2C, ex2ATilde, ex2BTilde, vecOfList]
    simp_rw [sum_zmod_eq_fin_list]
    fin_cases i <;> decide
  exact dpd_collision_of_vec_collision (unitZMod 18 (by decide))
    ex2C ex2D ex2A ex2B ex2ATilde ex2BTilde hb hb' hrot hrefl
    (by simp only [ex2A, ex2ATilde, vecOfList]; decide)
    (by simp only [ex2B, ex2BTilde, vecOfList]; decide)

/-! ### Example 3 (`n = 41`, `q = 41`, `λ = 29`) -/

/-- Public rotation vector `c` in Example 3 (`n = q = 41`). -/
def ex3C : ZMod 41 → ZMod 41 :=
  vecOfList [33, 2, 29, 20, 9, 5, 36, 13, 26, 15, 38, 27, 33, 4, 20, 4, 14, 23, 12, 0, 35, 5, 38,
    40, 1, 6, 16, 26, 9, 0, 29, 6, 32, 26, 14, 32, 18, 29, 13, 35, 7]

/-- Public reflection vector `d` in Example 3 (`n = q = 41`). -/
def ex3D : ZMod 41 → ZMod 41 :=
  vecOfList [8, 38, 26, 20, 25, 24, 18, 30, 28, 22, 8, 21, 1, 33, 29, 2, 22, 25, 6, 13, 24, 18,
    26, 30, 38, 3, 1, 39, 11, 15, 10, 9, 16, 3, 7, 36, 26, 22, 6, 0, 15]

/-- Alice's secret rotation vector `a` in Example 3 (`n = q = 41`). -/
def ex3A : ZMod 41 → ZMod 41 :=
  vecOfList [24, 2, 12, 32, 10, 2, 27, 1, 5, 7, 17, 32, 7, 24, 28, 26, 17, 8, 32, 18, 13, 8, 19,
    17, 0, 11, 33, 17, 27, 1, 36, 3, 33, 9, 30, 34, 22, 26, 21, 5, 29]

/-- Alice's secret reversible reflection vector `b` in Example 3 (`n = q = 41`). -/
def ex3B : ZMod 41 → ZMod 41 :=
  vecOfList [13, 8, 18, 11, 31, 9, 34, 3, 16, 39, 32, 0, 15, 31, 3, 26, 0, 31, 39, 4, 40, 40, 4,
    39, 31, 0, 26, 3, 31, 15, 0, 32, 39, 16, 3, 34, 9, 31, 11, 18, 8]

/-- Recovered rotation vector `ã` in Example 3 (`n = q = 41`). -/
def ex3ATilde : ZMod 41 → ZMod 41 :=
  vecOfList [39, 9, 4, 23, 8, 8, 10, 40, 31, 27, 22, 36, 11, 14, 35, 28, 25, 0, 0, 10, 16, 33, 24,
    6, 33, 17, 15, 13, 17, 10, 18, 31, 33, 16, 13, 28, 2, 36, 37, 13, 30]

/-- Chosen reversible reflection vector `b̃` in Example 3 (`n = q = 41`). -/
def ex3BTilde : ZMod 41 → ZMod 41 :=
  vecOfList [35, 6, 8, 35, 23, 22, 39, 12, 22, 36, 34, 1, 29, 8, 16, 40, 29, 16, 24, 14, 31, 31,
    14, 24, 16, 29, 40, 16, 8, 29, 1, 34, 36, 22, 12, 39, 22, 23, 35, 8, 6]

/-- Verification of Example 3 (`n = q = 41`, `λ = 29`): `(s̃, t̃)` is a valid DPD solution for
`(h, s * h * t)` with `s ≠ s̃` and `t ≠ t̃`. -/
theorem example3_dpd_collision :
    let : Fact (Nat.Prime 41) := ⟨by decide⟩
    let lam : (ZMod 41)ˣ := unitZMod 29 (by decide)
    let h := rotOfVec lam ex3C + reflOfVec lam ex3D
    let s := rotOfVec lam ex3A
    let t := reflOfVec lam ex3B
    let s' := rotOfVec lam ex3ATilde
    let t' := reflOfVec lam ex3BTilde
    IsDPDSolution lam h (s * h * t) s' t' ∧ s ≠ s' ∧ t ≠ t' := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hb : ∀ i : ZMod 41, ex3B i = ex3B (-i) := by
    intro i
    fin_cases i <;> simp only [ex3B, vecOfList] <;> decide
  have hb' : ∀ i : ZMod 41, ex3BTilde i = ex3BTilde (-i) := by
    intro i
    fin_cases i <;> simp only [ex3BTilde, vecOfList] <;> decide
  have hba : Matrix.circulant ex3B *ᵥ ex3A = Matrix.circulant ex3BTilde *ᵥ ex3ATilde := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
      ex3A, ex3B, ex3ATilde, ex3BTilde, vecOfList]
    rw [sum_zmod_eq_fin_list, sum_zmod_eq_fin_list]
    fin_cases i <;> decide
  have hrot : (29 : ZMod 41) • (Matrix.circulant (zVec ex3B ex3D) *ᵥ ex3A) =
      (29 : ZMod 41) • (Matrix.circulant (zVec ex3BTilde ex3D) *ᵥ ex3ATilde) := by
    rw [circulant_zVec_eq_mul, circulant_zVec_eq_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hba]
  have hrefl : Matrix.circulant (zVec ex3B ex3C) *ᵥ ex3A =
      Matrix.circulant (zVec ex3BTilde ex3C) *ᵥ ex3ATilde := by
    rw [circulant_zVec_eq_mul, circulant_zVec_eq_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hba]
  exact dpd_collision_of_vec_collision (unitZMod 29 (by decide))
    ex3C ex3D ex3A ex3B ex3ATilde ex3BTilde hb hb' hrot hrefl
    (by simp only [ex3A, ex3ATilde, vecOfList]; decide)
    (by simp only [ex3B, ex3BTilde, vecOfList]; decide)

/-- End-to-end non-vacuity witness on `(n, q, λ) = (19, 19, 18)`:
1. `λ = 18` is a non-square in `F_{19}`, so `F_{19}[D_{38}]` and `F_{19}^{α_λ} D_{38}` are
   non-isomorphic;
2. `ex2C`, `ex2D`, `ex2B`, `ex2BTilde` all have invertible `19 × 19` circulant matrices;
3. `cryptanalysisRecover` recovers a valid DPD solution for `pk = ex2S * ex2H * ex2T` from the
   candidate reversible vector `ex2BTilde`. -/
theorem nonVacuity_full_pipeline :
    let : Fact (Nat.Prime 19) := ⟨by decide⟩
    let lam : (ZMod 19)ˣ := unitZMod 18 (by decide)
    let h := rotOfVec lam ex2C + reflOfVec lam ex2D
    let s := rotOfVec lam ex2A
    let t := reflOfVec lam ex2B
    IsEmpty (twistedMonoidAlgebra (ZMod 19) (DihedralGroup 19)
        (1 : DihedralGroup 19 → DihedralGroup 19 → (ZMod 19)ˣ) ≃ₐ[ZMod 19]
      twistedMonoidAlgebra (ZMod 19) (DihedralGroup 19) (cocycleAlpha 19 lam)) ∧
    IsUnit (Matrix.circulant ex2D) ∧
    IsUnit (Matrix.circulant ex2B) ∧
    IsDPDSolution lam h (s * h * t)
      (cryptanalysisRecover lam h (s * h * t) ex2BTilde).1
      (cryptanalysisRecover lam h (s * h * t) ex2BTilde).2 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let lam : (ZMod 19)ˣ := unitZMod 18 (by decide)
  have hnonsq : ¬ IsSquare ((lam : ZMod 19)) := by
    rintro ⟨x, hx⟩
    fin_cases x <;> simp only [lam, unitZMod, Units.val_mk0] at hx <;> revert hx <;> decide
  have hunitC : IsUnit (Matrix.circulant ex2C) :=
    isUnit_circulant_of_mulVec_single ex2C ex2CInv
      (by ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
        ex2C, ex2CInv, vecOfList]; rw [sum_zmod_eq_fin_list]; fin_cases i <;> decide)
      (by ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
        ex2C, ex2CInv, vecOfList]; rw [sum_zmod_eq_fin_list]; fin_cases i <;> decide)
  have hunitD : IsUnit (Matrix.circulant ex2D) :=
    isUnit_circulant_of_mulVec_single ex2D ex2DInv
      (by ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
        ex2D, ex2DInv, vecOfList]; rw [sum_zmod_eq_fin_list]; fin_cases i <;> decide)
      (by ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
        ex2D, ex2DInv, vecOfList]; rw [sum_zmod_eq_fin_list]; fin_cases i <;> decide)
  have hunitB : IsUnit (Matrix.circulant ex2B) :=
    isUnit_circulant_of_mulVec_single ex2B ex2BInv
      (by ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
        ex2B, ex2BInv, vecOfList]; rw [sum_zmod_eq_fin_list]; fin_cases i <;> decide)
      (by ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
        ex2B, ex2BInv, vecOfList]; rw [sum_zmod_eq_fin_list]; fin_cases i <;> decide)
  have hunitBT : IsUnit (Matrix.circulant ex2BTilde) :=
    isUnit_circulant_of_mulVec_single ex2BTilde ex2BTildeInv
      (by ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
        ex2BTilde, ex2BTildeInv, vecOfList]; rw [sum_zmod_eq_fin_list]; fin_cases i <;> decide)
      (by ext i; simp only [Matrix.mulVec, dotProduct, Matrix.circulant, Matrix.of_apply,
        ex2BTilde, ex2BTildeInv, vecOfList]; rw [sum_zmod_eq_fin_list]; fin_cases i <;> decide)
  refine ⟨⟨fun e ↦ hnonsq ((algEquiv_untwisted_iff_isSquare 19 lam).mp ⟨e⟩)⟩,
    hunitD, hunitB, ?_⟩
  have hsol₀ : IsDPDSolution lam (rotOfVec lam ex2C + reflOfVec lam ex2D)
      (rotOfVec lam ex2A * (rotOfVec lam ex2C + reflOfVec lam ex2D) * reflOfVec lam ex2B)
      (rotOfVec lam ex2A) (reflOfVec lam ex2B) :=
    ⟨rotOfVec_mem_rotationSubmodule lam ex2A,
      reflOfVec_mem_reversibleSubmodule lam (by
        intro i; fin_cases i <;> simp only [ex2B, vecOfList] <;> decide), rfl⟩
  have hc : IsUnit (Matrix.circulant (rotVec lam (rotOfVec lam ex2C + reflOfVec lam ex2D))) := by
    simpa [rotVec_add] using hunitC
  exact isDPDSolution_cryptanalysisRecover lam hsol₀ hc
    (by intro i; fin_cases i <;> simp only [ex2BTilde, vecOfList] <;> decide) hunitBT

end WorkedExamples

end Papers.arxiv_2207_10979

end
