/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11998.Signature

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Timelike Operator `\bGamma`, Conjugation Operator `\Cp`, Table 3, and Scalar Products

This module formalizes the timelike Hermitian involution `\bGamma`, the conjugation operator
`\Cp = \varepsilon \bGamma^\top`, rotor equivariance `\Cp R^* = R \Cp`, spinor conjugation
`\bar{\psi} = \Cp \psi^*`, Table 3 Cartan--Bott periodicity in `K - M (mod 8)` including
`\Spin(11, 1)` vs `\Spin(3, 1)` agreement, and the scalar products `\bar{\psi} \cdot \chi` and
`\bar{\psi} \cdot \bGamma \chi` (`arXiv:2212.11998`, Sec. 1 and Sec. 6.1).

## Main declarations

- `Papers.arxiv_2212_11998.timelikeGamma`: normalized timelike involution `\bGamma` with
  `\bGamma^2 = 1`, Hermiticity, unitarity, and tracelessness (`1 ≤ M`).
- `Papers.arxiv_2212_11998.conjOp`, `Papers.arxiv_2212_11998.conjOpStd`,
  `Papers.arxiv_2212_11998.conjOpAlt`, `Papers.arxiv_2212_11998.conjSpinor`:
  conjugation operators, spinor conjugation, and rotor equivariance.
- `Papers.arxiv_2212_11998.conjOpStd_mul_conj`, `Papers.arxiv_2212_11998.conjOpAlt_mul_conj`,
  `spin_eleven_one_vs_three_one_symmetries`: Table 3 for all `(K, M)` and `\Spin(11, 1)` vs
  `\Spin(3, 1)` symmetry agreement.
- `Papers.arxiv_2212_11998.spinorScalar_conjSpinor_indef_of_timelike`: indefiniteness of
  `\bar{\psi} \cdot \psi` when `1 ≤ M`, contrasted with
  `\bar{\psi} \cdot \bGamma \psi = \psi^\dagger \psi ≥ 0`.

## Source correspondence

- `\label{conjugationop-sec}`, `\label{conjspinor}`: `timelikeGamma`, `conjOp`,
  `conjOpStd`, `conjOpAlt`, `conjOpStd_mul_conj_sigSpinMatrixRep`, `conjSpinor`,
  `conjSpinor_std_rotor_mulVec`.
- Table 3, `\label{spin111}`: `conjOpStd_mul_conj`, `conjOpAlt_mul_conj`,
  `conjOpStd_period_eight_sign`, `spin_eleven_one_vs_three_one_symmetries`.
- `\label{spinorscalar}`, `\label{conjpsipsiKM}`: `spinorScalar_conjSpinor_indef_of_timelike`,
  `spinorScalar_conjSpinor_timelikeGamma_nonneg`.

## Formalization Notes

The `(K, M) = (0, 1)` exception to indefiniteness of `\bar{\psi} \cdot \psi`
(`\label{spinorscalar}`, L2860--2863) is repaired sharply in
`spinorScalar_conjSpinor_indef_of_timelike` under `1 ≤ M ∧ ((K + M) % 2 = 0 ∨ 1 ≤ K)` and
disproved in `Errata`.
-/

public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ### Private Matrix and List Helpers -/

private theorem map_conj_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℂ).map (starRingEnd ℂ) = 1 := by ext i j; simp [Matrix.one_apply]

private theorem map_conj_smul {m : Type*} (c : ℂ) (A : Matrix m m ℂ) :
    (c • A).map (starRingEnd ℂ) = conj c • A.map (starRingEnd ℂ) := by ext i j; simp

private theorem map_conj_add {m : Type*} (A B : Matrix m m ℂ) :
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by ext; simp

private theorem map_conj_mul {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private theorem map_conj_transpose {m : Type*} (A : Matrix m m ℂ) :
    (Aᵀ).map (starRingEnd ℂ) = Aᴴ := by ext i j; simp

private theorem map_conj_conjTranspose {m : Type*} (A : Matrix m m ℂ) :
    (Aᴴ).map (starRingEnd ℂ) = Aᵀ := by ext i j; simp

private theorem star_mulVec_eq {m : Type*} [Fintype m] (A : Matrix m m ℂ) (ψ : m → ℂ) :
    star (A *ᵥ ψ) = A.map (starRingEnd ℂ) *ᵥ star ψ := by ext; simp [Matrix.mulVec, dotProduct]

private theorem smul_anticomm_prod_notMem {α : Type*} {n : ℕ}
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hanti : ∀ {a b}, a ≠ b → f a * f b = -(f b * f a)) {a : α} {l : List α} (ha : a ∉ l) :
    (l.map f).prod * f a = (-1 : ℂ) ^ l.length • (f a * (l.map f).prod) ∧
    f a * (l.map f).prod = (-1 : ℂ) ^ l.length • ((l.map f).prod * f a) := by
  have h1 : (l.map f).prod * f a = (-1 : ℂ) ^ l.length • (f a * (l.map f).prod) := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc,
        ih fun h ↦ ha (by simp [h])]
      rw [mul_smul_comm, ← mul_assoc (f b), hanti fun e ↦ ha (by simp [e]), neg_mul, smul_neg,
        ← neg_one_smul ℂ, smul_smul, ← pow_succ', mul_assoc (f a)]
  exact ⟨h1, by simpa [smul_smul, ← mul_pow] using congrArg ((-1 : ℂ) ^ l.length • ·) h1.symm⟩

private theorem left_mul_anticomm_prod_mem {α : Type*} {n : ℕ}
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hanti : ∀ {a b}, a ≠ b → f a * f b = -(f b * f a)) {c : α} {l : List α}
    (hl : l.Nodup) (hc : c ∈ l) :
    f c * (l.map f).prod = (-1 : ℂ) ^ (l.length - 1) • ((l.map f).prod * f c) := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    by_cases hca : c = a
    · subst hca
      rw [mul_assoc, (smul_anticomm_prod_notMem f hanti hl.1).2, mul_smul_comm, ← mul_assoc]
    · have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left hca
      have hlen : 1 ≤ l.length := List.length_pos_of_mem hcl
      rw [← mul_assoc, hanti hca, neg_mul, mul_assoc, ih hl.2 hcl, mul_smul_comm, ← mul_assoc,
        ← neg_one_smul ℂ, smul_smul, ← pow_succ', show l.length - 1 + 1 = l.length by omega]

private theorem anticomm_list_reverse_eq {α : Type*} {n : ℕ}
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hanti : ∀ {a b}, a ≠ b → f a * f b = -(f b * f a)) (l : List α) (hl : l.Nodup) :
    (l.reverse.map f).prod = (-1 : ℂ) ^ (l.length / 2) • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hpow : (-1 : ℂ) ^ ((l.length + 1) / 2) =
        (-1 : ℂ) ^ l.length * (-1 : ℂ) ^ (l.length / 2) := by
      rcases Nat.even_or_odd' l.length with ⟨m, hm | hm⟩ <;> rw [hm] <;>
        simp [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
          pow_succ, pow_mul]
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one, List.length_cons]
    rw [ih hl.2, smul_mul_assoc, (smul_anticomm_prod_notMem f hanti hl.1).1, smul_smul,
      mul_comm ((-1 : ℂ) ^ (l.length / 2)), ← hpow]

private theorem neg_one_pow_add_div_two_eq (k : ℕ) :
    (-1 : ℂ) ^ (k + k / 2) = (-1 : ℂ) ^ (k * (k + 1) / 2) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h2 : 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) := by
      rw [show 2 * m * (2 * m + 1) = m * (2 * m + 1) * 2 by ring, Nat.mul_div_cancel _ (by decide)]
    rw [show 2 * m + (2 * m) / 2 = 2 * m + m by omega, h2,
      show m * (2 * m + 1) = 2 * (m * m) + m by ring]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  · have h2 : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (2 * m + 1) * (m + 1) := by
      rw [show (2 * m + 1) * (2 * m + 1 + 1) = (2 * m + 1) * (m + 1) * 2 by ring,
        Nat.mul_div_cancel _ (by decide)]
    rw [show 2 * m + 1 + (2 * m + 1) / 2 = 2 * m + (m + 1) by omega, h2,
      show (2 * m + 1) * (m + 1) = 2 * (m * (m + 1)) + (m + 1) by ring]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem trace_eq_zero_of_anticomm_sq {m : Type*} [Fintype m] [DecidableEq m]
    (A P : Matrix m m ℂ) (c : ℂ) (hc : c ≠ 0) (hsq : A * A = c • 1)
    (hanti : A * P = -(P * A)) : P.trace = 0 := by
  have htr : c * P.trace = -(c * P.trace) := by
    calc c * P.trace
        = ((c • (1 : Matrix m m ℂ)) * P).trace := by simp [Matrix.trace_smul]
      _ = ((A * A) * P).trace := by rw [← hsq]
      _ = (A * (A * P)).trace := by rw [Matrix.mul_assoc]
      _ = (-(A * (P * A))).trace := by rw [hanti, mul_neg]
      _ = -(P * (A * A)).trace := by rw [Matrix.trace_neg, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = -(c * P.trace) := by simp [hsq, Matrix.trace_smul]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination htr : (2 : ℂ) * (c * P.trace) = 0)).resolve_left
    two_ne_zero)).resolve_left hc

@[simp] theorem chiralSpinorMetric_map_conj (N : ℕ) :
    (chiralSpinorMetric N).map (starRingEnd ℂ) = chiralSpinorMetric N := by
  rw [chiralSpinorMetric_def]; split_ifs <;> simp

@[simp] theorem chiralAltSpinorMetric_map_conj (N : ℕ) :
    (chiralAltSpinorMetric N).map (starRingEnd ℂ) = chiralAltSpinorMetric N := by
  rw [chiralAltSpinorMetric_def]; simp

@[simp] theorem chiralAltSpinorMetric_transpose_mul (N : ℕ) :
    (chiralAltSpinorMetric N)ᵀ * chiralAltSpinorMetric N = 1 := by
  rw [chiralAltSpinorMetric_def]; simp

/-! ### 1. Timelike Operator `\bGamma`, Conjugation Operator `\Cp`, and Rotor Equivariance -/

private noncomputable def timelikeList (K M : ℕ) : List (Fin (K + M)) :=
  List.ofFn fun m : Fin M ↦ ⟨K + m.val, by omega⟩

private theorem timelikeList_nodup (K M : ℕ) : (timelikeList K M).Nodup := by
  rw [timelikeList, List.nodup_ofFn]
  exact fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private theorem timelikeList_length (K M : ℕ) : (timelikeList K M).length = M := by
  simp [timelikeList]

/-- The timelike Hermitian involution `\bGamma = c_M \prod_m \bgamma_m`, normalized so
`\bGamma^2 = 1`. -/
def timelikeGamma (K M : ℕ) :
    Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  (if (M * (M + 1) / 2) % 2 = 0 then (1 : ℂ) else -Complex.I) •
    ((List.ofFn fun m : Fin M ↦ sigBasisVecMat K M ⟨K + m.val, by omega⟩).prod)

/-- Unfolding lemma for `timelikeGamma`. -/
theorem timelikeGamma_def (K M : ℕ) :
    timelikeGamma K M =
      (if (M * (M + 1) / 2) % 2 = 0 then (1 : ℂ) else -Complex.I) •
        ((List.ofFn fun m : Fin M ↦ sigBasisVecMat K M ⟨K + m.val, by omega⟩).prod) := (rfl)

@[simp]
theorem timelikeGamma_zero (K : ℕ) : timelikeGamma K 0 = 1 := by simp [timelikeGamma_def]

/-- Single-timelike-dimension specialization `\bGamma = -i \bgamma_0`.
-/
theorem timelikeGamma_one (K : ℕ) :
    timelikeGamma K 1 = (-Complex.I) • sigBasisVecMat K 1 ⟨K, by omega⟩ := by
  simp [timelikeGamma_def, List.ofFn_succ]

private theorem timelikeProd_eq_map (K M : ℕ) :
    (List.ofFn fun m : Fin M ↦ sigBasisVecMat K M ⟨K + m.val, by omega⟩) =
      (timelikeList K M).map (sigBasisVecMat K M) := by
  rw [timelikeList, List.map_ofFn]; rfl

private theorem timelikeProd_rev_mul_self {K M : ℕ} (l : List (Fin (K + M)))
    (hl : ∀ a ∈ l, K ≤ a.val) :
    (l.reverse.map (sigBasisVecMat K M)).prod * (l.map (sigBasisVecMat K M)).prod =
      (-1 : ℂ) ^ l.length • 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : K ≤ a.val := hl a (List.mem_cons_self ..)
    have ha_sq : sigBasisVecMat K M a * sigBasisVecMat K M a = -1 := by
      simp [not_lt_of_ge ha]
    have hl' : ∀ x ∈ l, K ≤ x.val := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, List.map_nil, List.prod_nil, mul_one, List.length_cons]
    rw [mul_assoc, ← mul_assoc (sigBasisVecMat K M a), ha_sq, neg_mul, one_mul, mul_neg,
      ih hl', ← neg_one_smul ℂ, smul_smul, ← pow_succ']

@[simp]
theorem timelikeGamma_mul_self (K M : ℕ) :
    timelikeGamma K M * timelikeGamma K M = 1 := by
  rw [timelikeGamma_def, timelikeProd_eq_map]
  have hl_ge : ∀ a ∈ timelikeList K M, K ≤ a.val := fun a ha ↦ by
    rw [timelikeList, List.mem_ofFn] at ha; obtain ⟨m, rfl⟩ := ha; dsimp; omega
  have hsq : ((timelikeList K M).map (sigBasisVecMat K M)).prod *
      ((timelikeList K M).map (sigBasisVecMat K M)).prod =
      (-1 : ℂ) ^ (M * (M + 1) / 2) • 1 := by
    have hrev := anticomm_list_reverse_eq (sigBasisVecMat K M) (sigBasisVecMat_anticomm K M)
      (timelikeList K M) (timelikeList_nodup K M)
    have hm := timelikeProd_rev_mul_self (timelikeList K M) hl_ge
    rw [hrev, smul_mul_assoc, timelikeList_length] at hm
    have hm2 := congrArg ((-1 : ℂ) ^ (M / 2) • ·) hm
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
      smul_smul, mul_comm ((-1 : ℂ) ^ (M / 2)), ← pow_add,
      neg_one_pow_add_div_two_eq] at hm2
    exact hm2
  rw [smul_mul_smul_comm, hsq, smul_smul]
  split_ifs with h
  · simp [(Nat.even_iff.mpr h).neg_one_pow]
  · have hodd : Odd (M * (M + 1) / 2) := Nat.not_even_iff_odd.mp fun hev ↦ h (Nat.even_iff.mp hev)
    simp [hodd.neg_one_pow]

@[simp]
theorem timelikeGamma_conjTranspose (K M : ℕ) :
    (timelikeGamma K M)ᴴ = timelikeGamma K M := by
  rw [timelikeGamma_def, timelikeProd_eq_map, Matrix.conjTranspose_smul]
  have hprod : ∀ l : List (Fin (K + M)), (∀ a ∈ l, K ≤ a.val) →
      ((l.map (sigBasisVecMat K M)).prod)ᴴ =
        (-1 : ℂ) ^ l.length • (l.reverse.map (sigBasisVecMat K M)).prod := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul,
        sigBasisVecMat_conjTranspose, List.reverse_cons, List.map_append, List.prod_append,
        List.map_nil, List.prod_nil, mul_one, List.length_cons]
      have ha := hl a (List.mem_cons_self ..)
      simp only [not_lt_of_ge ha, ↓reduceIte, neg_one_smul]
      rw [ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)), smul_mul_assoc, mul_neg, smul_neg,
        ← neg_one_smul ℂ, smul_smul, ← pow_succ']
  have hl_ge : ∀ a ∈ timelikeList K M, K ≤ a.val := fun a ha ↦ by
    rw [timelikeList, List.mem_ofFn] at ha; obtain ⟨m, rfl⟩ := ha; dsimp; omega
  rw [hprod _ hl_ge, anticomm_list_reverse_eq (sigBasisVecMat K M) (sigBasisVecMat_anticomm K M)
    _ (timelikeList_nodup K M), timelikeList_length, smul_smul, smul_smul, mul_assoc, ← pow_add,
    neg_one_pow_add_div_two_eq]
  congr 1
  split_ifs with h
  · simp [(Nat.even_iff.mpr h).neg_one_pow]
  · have hodd : Odd (M * (M + 1) / 2) := Nat.not_even_iff_odd.mp fun hev ↦ h (Nat.even_iff.mp hev)
    simp [hodd.neg_one_pow]

/-- `\bGamma` is Hermitian. -/
theorem timelikeGamma_isHermitian (K M : ℕ) : (timelikeGamma K M).IsHermitian :=
  timelikeGamma_conjTranspose K M

/-- `\bGamma` is unitary. -/
theorem timelikeGamma_mem_unitary (K M : ℕ) :
    timelikeGamma K M ∈ Matrix.unitaryGroup (Fin (2 ^ ((K + M) / 2))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, timelikeGamma_conjTranspose,
    timelikeGamma_mul_self]

/-- `\bGamma` is traceless whenever there is at least one time dimension (and at least one space
dimension when `K + M` is odd). -/
theorem timelikeGamma_trace_eq_zero (K M : ℕ) (hM : 1 ≤ M) (hK : (K + M) % 2 = 0 ∨ 1 ≤ K) :
    (timelikeGamma K M).trace = 0 := by
  rw [timelikeGamma_def, timelikeProd_eq_map, Matrix.trace_smul, smul_eq_mul]
  suffices h : ((timelikeList K M).map (sigBasisVecMat K M)).prod.trace = 0 by rw [h, mul_zero]
  by_cases hMe : Even M
  · let a : Fin (K + M) := ⟨K, by omega⟩
    have ha_mem : a ∈ timelikeList K M := by
      rw [timelikeList, List.mem_ofFn]; exact ⟨⟨0, hM⟩, Fin.ext rfl⟩
    have hanti := left_mul_anticomm_prod_mem (sigBasisVecMat K M) (sigBasisVecMat_anticomm K M)
      (timelikeList_nodup K M) ha_mem
    rw [timelikeList_length, (Nat.Even.sub_odd hM hMe odd_one).neg_one_pow, neg_one_smul] at hanti
    exact trace_eq_zero_of_anticomm_sq (sigBasisVecMat K M a) _ (-1) (by norm_num)
      (by simp [a]) hanti
  · have hK1 : 1 ≤ K := by
      by_contra hk; exact hMe (Nat.even_iff.mpr (by have := hK.resolve_right hk; omega))
    let a : Fin (K + M) := ⟨0, by omega⟩
    have ha_lt : a.val < K := hK1
    have ha_not : a ∉ timelikeList K M := by
      rw [timelikeList, List.mem_ofFn]; rintro ⟨m, hm⟩
      have := congrArg Fin.val hm; dsimp [a] at this; omega
    have hanti := (smul_anticomm_prod_notMem (sigBasisVecMat K M) (sigBasisVecMat_anticomm K M)
      ha_not).2
    rw [timelikeList_length, (Nat.not_even_iff_odd.mp hMe).neg_one_pow, neg_one_smul] at hanti
    exact trace_eq_zero_of_anticomm_sq (sigBasisVecMat K M a) _ 1 one_ne_zero
      (by simp [ha_lt]) hanti

/-- Commutation of `\bGamma` with every orthonormal basis vector `\bgamma_a`. -/
theorem timelikeGamma_mul_sigBasisVecMat (K M : ℕ) (a : Fin (K + M)) :
    timelikeGamma K M * sigBasisVecMat K M a =
      (if a.val < K then (-1 : ℂ) ^ M else (-1 : ℂ) ^ (M - 1)) •
        (sigBasisVecMat K M a * timelikeGamma K M) := by
  rw [timelikeGamma_def, timelikeProd_eq_map, smul_mul_assoc, mul_smul_comm, smul_comm]
  congr 1
  by_cases ha : a.val < K
  · have ha_not : a ∉ timelikeList K M := by
      rw [timelikeList, List.mem_ofFn]; rintro ⟨m, hm⟩
      have := congrArg Fin.val hm; dsimp at this; omega
    simp only [ha, ↓reduceIte]
    rw [(smul_anticomm_prod_notMem (sigBasisVecMat K M) (sigBasisVecMat_anticomm K M) ha_not).1,
      timelikeList_length]
  · have ha_mem : a ∈ timelikeList K M := by
      rw [timelikeList, List.mem_ofFn]
      refine ⟨⟨a.val - K, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have h := left_mul_anticomm_prod_mem (sigBasisVecMat K M) (sigBasisVecMat_anticomm K M)
      (timelikeList_nodup K M) ha_mem
    rw [timelikeList_length] at h
    have h2 := congrArg ((-1 : ℂ) ^ (M - 1) • ·) h
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
    simp only [ha, ↓reduceIte]; exact h2.symm

/-- Commutation of `\bGamma^\top` with any spinor metric `E` satisfying
`\bgamma_a^\top E = s E \bgamma_a`. -/
theorem timelikeGamma_transpose_mul_metric {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s : ℂ)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s • (E * sigBasisVecMat K M a)) :
    (timelikeGamma K M)ᵀ * E =
      (s ^ M * (-1 : ℂ) ^ (M / 2)) • (E * timelikeGamma K M) := by
  have hlist : ∀ l : List (Fin (K + M)),
      ((l.map (sigBasisVecMat K M)).prod)ᵀ * E =
        s ^ l.length • (E * (l.reverse.map (sigBasisVecMat K M)).prod) := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, List.reverse_cons,
        List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, List.length_cons]
      rw [mul_assoc, hE a, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc,
        ← pow_succ']
  rw [timelikeGamma_def, timelikeProd_eq_map, Matrix.transpose_smul, smul_mul_assoc,
    hlist (timelikeList K M), anticomm_list_reverse_eq (sigBasisVecMat K M)
      (sigBasisVecMat_anticomm K M) _ (timelikeList_nodup K M),
    timelikeList_length]
  simp only [mul_smul_comm, smul_smul]; congr 1; ring

/-- Conjugation operator `\Cp = E \bGamma^\top`. -/
def conjOp (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  E * (timelikeGamma K M)ᵀ

/-- Unfolding lemma for `conjOp`. -/
theorem conjOp_def (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjOp K M E = E * (timelikeGamma K M)ᵀ := (rfl)

/-- Standard conjugation operator `\Cp` using `chiralSpinorMetric (K + M)`. -/
def conjOpStd (K M : ℕ) : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  conjOp K M (chiralSpinorMetric (K + M))

/-- Alternative conjugation operator `\Cp_{\mathrm{alt}}` using `chiralAltSpinorMetric (K + M)`.
-/
def conjOpAlt (K M : ℕ) : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ :=
  conjOp K M (chiralAltSpinorMetric (K + M))

/-- Unfolding lemma for `conjOpStd`. -/
theorem conjOpStd_def (K M : ℕ) :
    conjOpStd K M = conjOp K M (chiralSpinorMetric (K + M)) := (rfl)

/-- Unfolding lemma for `conjOpAlt`. -/
theorem conjOpAlt_def (K M : ℕ) :
    conjOpAlt K M = conjOp K M (chiralAltSpinorMetric (K + M)) := (rfl)

@[simp] theorem conjOpStd_zero_right (K : ℕ) : conjOpStd K 0 = chiralSpinorMetric K := by
  simp [conjOpStd_def, conjOp_def]

@[simp] theorem conjOpAlt_zero_right (K : ℕ) : conjOpAlt K 0 = chiralAltSpinorMetric K := by
  simp [conjOpAlt_def, conjOp_def]

/-- Unitarity of `conjOp K M E` whenever `Eᵀ * E = 1` and `E` is real. -/
theorem conjOp_mem_unitary (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) :
    conjOp K M E ∈ Matrix.unitaryGroup (Fin (2 ^ ((K + M) / 2))) ℂ := by
  have hEU : E ∈ Matrix.unitaryGroup (Fin (2 ^ ((K + M) / 2))) ℂ := by
    have hEconj : Eᴴ = Eᵀ := by ext i j; simpa using congrFun (congrFun hE2 j) i
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hEconj]
    exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hE1
  have hGT : (timelikeGamma K M)ᵀ ∈ Matrix.unitaryGroup (Fin (2 ^ ((K + M) / 2))) ℂ := by
    have hGT_H : ((timelikeGamma K M)ᵀ)ᴴ = (timelikeGamma K M)ᵀ := by
      ext i j; simpa using congrFun (congrFun (timelikeGamma_conjTranspose K M) j) i
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hGT_H, ← Matrix.transpose_mul,
      timelikeGamma_mul_self, Matrix.transpose_one]
  rw [conjOp_def]
  exact Submonoid.mul_mem _ hEU hGT

/-- Unitarity of `conjOpStd K M`. -/
theorem conjOpStd_mem_unitary (K M : ℕ) :
    conjOpStd K M ∈ Matrix.unitaryGroup (Fin (2 ^ ((K + M) / 2))) ℂ :=
  conjOp_mem_unitary K M (chiralSpinorMetric (K + M)) (chiralSpinorMetric_transpose_mul _)
    (chiralSpinorMetric_map_conj _)

/-- Unitarity of `conjOpAlt K M`. -/
theorem conjOpAlt_mem_unitary (K M : ℕ) :
    conjOpAlt K M ∈ Matrix.unitaryGroup (Fin (2 ^ ((K + M) / 2))) ℂ :=
  conjOp_mem_unitary K M (chiralAltSpinorMetric (K + M))
    (chiralAltSpinorMetric_transpose_mul _) (chiralAltSpinorMetric_map_conj _)

/-- Right-unitarity `C Cᴴ = 1` of the conjugation operator `conjOp K M E`. -/
theorem conjOp_mul_conjTranspose (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) :
    conjOp K M E * (conjOp K M E)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (conjOp_mem_unitary K M E hE1 hE2)

/-- Left-unitarity `Cᴴ C = 1` of the conjugation operator `conjOp K M E`. -/
theorem conjOp_conjTranspose_mul (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (hE1 : Eᵀ * E = 1) (hE2 : E.map (starRingEnd ℂ) = E) :
    (conjOp K M E)ᴴ * conjOp K M E = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (conjOp_mul_conjTranspose K M E hE1 hE2)

private theorem metric_mul_transpose_of_comm {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℂ) (s σ : ℂ)
    (hE1 : E * Eᵀ = 1) (hEsq : E * E = σ • 1) (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hA : Aᵀ * E = s • (E * A)) :
    E * Aᵀ = s • (A * E) := by
  calc E * Aᵀ
      = E * Aᵀ * (E * Eᵀ) := by rw [hE1, Matrix.mul_one]
    _ = E * (Aᵀ * E) * Eᵀ := by simp only [Matrix.mul_assoc]
    _ = s • ((E * E) * A * Eᵀ) := by
        rw [hA, mul_smul_comm, smul_mul_assoc]; simp only [Matrix.mul_assoc]
    _ = (s * σ * σ) • (A * E) := by
        rw [hEsq, hET, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
          smul_smul, mul_assoc]
    _ = s • (A * E) := by rw [mul_assoc, hσ, mul_one]

/-- Fundamental vector-conjugation commutation:
`\Cp \bgamma_a^* = (s_E (-1)^M) \bgamma_a \Cp` for BOTH spacelike and timelike `a`. -/
theorem conjOp_mul_sigBasisVecMat_map_conj {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hEsq : E * E = σ • 1) (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s • (E * sigBasisVecMat K M a))
    (a : Fin (K + M)) :
    conjOp K M E * (sigBasisVecMat K M a).map (starRingEnd ℂ) =
      (s * (-1 : ℂ) ^ M) • (sigBasisVecMat K M a * conjOp K M E) := by
  have hE' : E * Eᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hE1
  have hEA : E * (sigBasisVecMat K M a)ᵀ = s • (sigBasisVecMat K M a * E) :=
    metric_mul_transpose_of_comm E (sigBasisVecMat K M a) s σ hE' hEsq hET hσ (hE a)
  have hG := congrArg Matrix.transpose (timelikeGamma_mul_sigBasisVecMat K M a)
  simp only [Matrix.transpose_mul, Matrix.transpose_smul] at hG
  rw [conjOp_def, sigBasisVecMat_map_conj_eq_transpose, mul_smul_comm, Matrix.mul_assoc]
  by_cases ha : a.val < K
  · simp only [ha, ↓reduceIte] at hG ⊢
    have hG' : (timelikeGamma K M)ᵀ * (sigBasisVecMat K M a)ᵀ =
        (-1 : ℂ) ^ M • ((sigBasisVecMat K M a)ᵀ * (timelikeGamma K M)ᵀ) := by
      have h2 := congrArg ((-1 : ℂ) ^ M • ·) hG
      rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
      exact h2.symm
    rw [one_smul, hG', mul_smul_comm, ← Matrix.mul_assoc, hEA, smul_mul_assoc, smul_smul,
      mul_comm ((-1 : ℂ) ^ M), Matrix.mul_assoc]
  · simp only [ha, ↓reduceIte] at hG ⊢
    have hM1 : 1 ≤ M := by omega
    have hG' : (timelikeGamma K M)ᵀ * (sigBasisVecMat K M a)ᵀ =
        (-1 : ℂ) ^ (M - 1) • ((sigBasisVecMat K M a)ᵀ * (timelikeGamma K M)ᵀ) := by
      have h2 := congrArg ((-1 : ℂ) ^ (M - 1) • ·) hG
      rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
      exact h2.symm
    rw [hG', mul_smul_comm, ← Matrix.mul_assoc, hEA, smul_mul_assoc, smul_smul, smul_smul,
      Matrix.mul_assoc]
    congr 1
    conv_rhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
    ring

/-- Rotor-equivariance identity for any even element `x ∈ CliffordAlgebra.even`:
`\Cp (sigRepHom K M x)^* = sigRepHom K M x \Cp`. -/
theorem conjOp_mul_conj_sigRepHom_even {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s σ : ℂ)
    (hE1 : Eᵀ * E = 1) (hEsq : E * E = σ • 1) (hET : Eᵀ = σ • E) (hσ : σ * σ = 1)
    (hs : s * s = 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s • (E * sigBasisVecMat K M a))
    {x : CliffordAlgebra (TauCeti.realCliffordForm K M)}
    (hx : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm K M)) :
    conjOp K M E * (sigRepHom K M x).map (starRingEnd ℂ) = sigRepHom K M x * conjOp K M E := by
  have hι : ∀ v : Fin (K + M) → ℝ,
      conjOp K M E * (sigRepHom K M (CliffordAlgebra.ι _ v)).map (starRingEnd ℂ) =
        (s * (-1 : ℂ) ^ M) • (sigRepHom K M (CliffordAlgebra.ι _ v) * conjOp K M E) := by
    intro v; rw [sigRepHom_ι]
    have hmap : (∑ a : Fin (K + M), (v a : ℂ) • sigBasisVecMat K M a).map (starRingEnd ℂ) =
        ∑ a : Fin (K + M), (v a : ℂ) • (sigBasisVecMat K M a).map (starRingEnd ℂ) := by
      ext i j; simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply,
        smul_eq_mul, map_mul, Complex.conj_ofReal]
    rw [hmap, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_smul_comm, conjOp_mul_sigBasisVecMat_map_conj E s σ hE1 hEsq hET hσ hE a,
      smul_mul_assoc, smul_smul, smul_smul, mul_comm (v a : ℂ)]
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ ℂ (Matrix _ _ ℂ),
      Algebra.algebraMap_eq_smul_one, Complex.coe_algebraMap, map_conj_smul, map_conj_one,
      Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  | add x y _ _ ihx ihy => rw [map_add, map_conj_add, mul_add, add_mul, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have hss : (s * (-1 : ℂ) ^ M) * (s * (-1 : ℂ) ^ M) = 1 := by
      calc (s * (-1 : ℂ) ^ M) * (s * (-1 : ℂ) ^ M)
          = (s * s) * ((-1 : ℂ) ^ M * (-1 : ℂ) ^ M) := by ring
        _ = 1 := by rw [hs, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    simp only [map_mul, map_conj_mul]
    rw [← Matrix.mul_assoc _ _ ((sigRepHom K M _).map _), ← Matrix.mul_assoc (conjOp K M E),
      hι m₁, smul_mul_assoc, Matrix.mul_assoc _ (conjOp K M E), hι m₂, mul_smul_comm, smul_smul,
      hss, one_smul, Matrix.mul_assoc, Matrix.mul_assoc, ih]
    simp only [Matrix.mul_assoc]

/-- Conjugation equivariance for `conjOpStd K M` on even elements of `Cl(K, M)`. -/
theorem conjOpStd_mul_conj_sigRepHom_even (K M : ℕ)
    {x : CliffordAlgebra (TauCeti.realCliffordForm K M)}
    (hx : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm K M)) :
    conjOpStd K M * (sigRepHom K M x).map (starRingEnd ℂ) = sigRepHom K M x * conjOpStd K M :=
  conjOp_mul_conj_sigRepHom_even (chiralSpinorMetric (K + M))
    ((-1 : ℂ) ^ ((K + M + 3) / 2)) ((-1 : ℂ) ^ ((K + M + 1) / 4))
    (chiralSpinorMetric_transpose_mul _) (chiralSpinorMetric_mul_self _)
    (chiralSpinorMetric_transpose_eq _) (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (sigBasisVecMat_transpose_mul_chiralSpinorMetric K M) hx

/-- Conjugation equivariance for `conjOpAlt K M` on even elements of `Cl(K, M)`. -/
theorem conjOpAlt_mul_conj_sigRepHom_even (K M : ℕ)
    {x : CliffordAlgebra (TauCeti.realCliffordForm K M)}
    (hx : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm K M)) :
    conjOpAlt K M * (sigRepHom K M x).map (starRingEnd ℂ) = sigRepHom K M x * conjOpAlt K M :=
  conjOp_mul_conj_sigRepHom_even (chiralAltSpinorMetric (K + M))
    ((-1 : ℂ) ^ ((K + M) / 2)) ((-1 : ℂ) ^ ((K + M + 2) / 4))
    (chiralAltSpinorMetric_transpose_mul _) (chiralAltSpinorMetric_mul_self _)
    (chiralAltSpinorMetric_transpose_eq _)
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (sigBasisVecMat_transpose_mul_chiralAltSpinorMetric K M) hx

/-- Rotor equivariance `\Cp R^* = R \Cp` for `conjOpStd`. -/
theorem conjOpStd_mul_conj_sigSpinMatrixRep (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    conjOpStd K M * (sigSpinMatrixRep K M R).map (starRingEnd ℂ) =
      sigSpinMatrixRep K M R * conjOpStd K M := by
  rw [sigSpinMatrixRep_def]; exact conjOpStd_mul_conj_sigRepHom_even K M (spinGroup.mem_even R.2)

/-- Rotor equivariance `\Cp_{\mathrm{alt}} R^* = R \Cp_{\mathrm{alt}}`. -/
theorem conjOpAlt_mul_conj_sigSpinMatrixRep (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    conjOpAlt K M * (sigSpinMatrixRep K M R).map (starRingEnd ℂ) =
      sigSpinMatrixRep K M R * conjOpAlt K M := by
  rw [sigSpinMatrixRep_def]; exact conjOpAlt_mul_conj_sigRepHom_even K M (spinGroup.mem_even R.2)

/-- Conjugate spinor `\bar{\psi} = \Cp \psi^*`. -/
def conjSpinor (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) : Fin (2 ^ ((K + M) / 2)) → ℂ :=
  conjOp K M E *ᵥ star ψ

/-- Unfolding lemma for `conjSpinor`. -/
theorem conjSpinor_def (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjSpinor K M E ψ = conjOp K M E *ᵥ star ψ := (rfl)

@[simp] theorem conjSpinor_zero (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) :
    conjSpinor K M E 0 = 0 := by simp [conjSpinor_def]

@[simp] theorem conjSpinor_add (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) : conjSpinor K M E (ψ + χ) =
      conjSpinor K M E ψ + conjSpinor K M E χ := by simp [conjSpinor_def, Matrix.mulVec_add]

@[simp] theorem conjSpinor_sub (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) : conjSpinor K M E (ψ - χ) =
      conjSpinor K M E ψ - conjSpinor K M E χ := by simp [conjSpinor_def, Matrix.mulVec_sub]

@[simp] theorem conjSpinor_neg (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjSpinor K M E (-ψ) = -conjSpinor K M E ψ := by simp [conjSpinor_def, Matrix.mulVec_neg]

@[simp] theorem conjSpinor_smul (K M : ℕ)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (c : ℂ) (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) : conjSpinor K M E (c • ψ) =
      starRingEnd ℂ c • conjSpinor K M E ψ := by simp [conjSpinor_def, Matrix.mulVec_smul]

/-- Rotor equivariance of spinor conjugation: `\overline{R \psi} = R \bar{\psi}`
when `\Cp R^* = R \Cp`. -/
theorem conjSpinor_sig_rotor_mulVec {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ)
    (R : spinGroup (TauCeti.realCliffordForm K M))
    (hC : conjOp K M E * (sigSpinMatrixRep K M R).map (starRingEnd ℂ) =
      sigSpinMatrixRep K M R * conjOp K M E)
    (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjSpinor K M E (sigSpinMatrixRep K M R *ᵥ ψ) =
      sigSpinMatrixRep K M R *ᵥ conjSpinor K M E ψ := by
  rw [conjSpinor_def, conjSpinor_def, star_mulVec_eq, Matrix.mulVec_mulVec, hC,
    ← Matrix.mulVec_mulVec]

/-- Rotor equivariance of standard spinor conjugation. -/
theorem conjSpinor_std_rotor_mulVec (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjSpinor K M (chiralSpinorMetric (K + M)) (sigSpinMatrixRep K M R *ᵥ ψ) =
      sigSpinMatrixRep K M R *ᵥ conjSpinor K M (chiralSpinorMetric (K + M)) ψ :=
  conjSpinor_sig_rotor_mulVec (chiralSpinorMetric (K + M)) R
    (conjOpStd_mul_conj_sigSpinMatrixRep K M R) ψ

/-- Rotor equivariance of alternative spinor conjugation. -/
theorem conjSpinor_alt_rotor_mulVec (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjSpinor K M (chiralAltSpinorMetric (K + M)) (sigSpinMatrixRep K M R *ᵥ ψ) =
      sigSpinMatrixRep K M R *ᵥ conjSpinor K M (chiralAltSpinorMetric (K + M)) ψ :=
  conjSpinor_sig_rotor_mulVec (chiralAltSpinorMetric (K + M)) R
    (conjOpAlt_mul_conj_sigSpinMatrixRep K M R) ψ

/-! ### 2. Table 3, Cartan--Bott Period-8, `Spin(11,1)` vs `Spin(3,1)`,
and Scalar Products -/

/-- General identity for `\Cp \Cp^*` when `E^* = E`, `E^2 = \sigma 1`, and
`\bgamma_a^\top E = s E \bgamma_a`. -/
theorem conjOp_mul_conj_of_metric {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (s σ : ℂ)
    (hE2 : E.map (starRingEnd ℂ) = E) (hEsq : E * E = σ • 1)
    (hE : ∀ a : Fin (K + M), (sigBasisVecMat K M a)ᵀ * E = s • (E * sigBasisVecMat K M a)) :
    conjOp K M E * (conjOp K M E).map (starRingEnd ℂ) =
      (s ^ M * (-1 : ℂ) ^ (M / 2) * σ) • 1 := by
  rw [conjOp_def, map_conj_mul, hE2, map_conj_transpose, timelikeGamma_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (timelikeGamma K M)ᵀ E,
    timelikeGamma_transpose_mul_metric E s hE, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc,
    timelikeGamma_mul_self, Matrix.mul_one, hEsq, smul_smul]

private theorem table3_std_fin8 (k m : Fin 8) :
    ((k.val + m.val + 3) / 2 * m.val + m.val / 2 + (k.val + m.val + 1) / 4) % 2 =
      ((((k.val : ℤ) - m.val) % 8).toNat + 1) / 4 % 2 := by
  fin_cases k <;> fin_cases m <;> decide

private theorem table3_alt_fin8 (k m : Fin 8) :
    ((k.val + m.val) / 2 * m.val + m.val / 2 + (k.val + m.val + 2) / 4) % 2 =
      ((((k.val : ℤ) - m.val) % 8).toNat + 2) / 4 % 2 := by
  fin_cases k <;> fin_cases m <;> decide

private theorem table3_std_exp_mod_two (K M : ℕ) :
    ((K + M + 3) / 2 * M + M / 2 + (K + M + 1) / 4) % 2 =
      (((((K : ℤ) - M) % 8).toNat + 1) / 4) % 2 := by
  have h1 : (K + M + 3) / 2 % 2 = (K % 8 + M % 8 + 3) / 2 % 2 := by omega
  have h2 : M % 2 = (M % 8) % 2 := by omega
  have h3 : (M / 2) % 2 = ((M % 8) / 2) % 2 := by omega
  have h4 : (K + M + 1) / 4 % 2 = (K % 8 + M % 8 + 1) / 4 % 2 := by omega
  have h5 : (((K : ℤ) - M) % 8).toNat = ((((K % 8 : ℕ) : ℤ) - (M % 8 : ℕ)) % 8).toNat := by
    omega
  rw [Nat.add_mod, Nat.add_mod ((K + M + 3) / 2 * M), Nat.mul_mod ((K + M + 3) / 2), h1, h2, h3, h4,
    h5, ← Nat.mul_mod, ← Nat.add_mod ((K % 8 + M % 8 + 3) / 2 * (M % 8)), ← Nat.add_mod]
  exact table3_std_fin8 ⟨K % 8, Nat.mod_lt K (by decide)⟩ ⟨M % 8, Nat.mod_lt M (by decide)⟩

private theorem table3_alt_exp_mod_two (K M : ℕ) :
    ((K + M) / 2 * M + M / 2 + (K + M + 2) / 4) % 2 =
      (((((K : ℤ) - M) % 8).toNat + 2) / 4) % 2 := by
  have h1 : (K + M) / 2 % 2 = (K % 8 + M % 8) / 2 % 2 := by omega
  have h2 : M % 2 = (M % 8) % 2 := by omega
  have h3 : (M / 2) % 2 = ((M % 8) / 2) % 2 := by omega
  have h4 : (K + M + 2) / 4 % 2 = (K % 8 + M % 8 + 2) / 4 % 2 := by omega
  have h5 : (((K : ℤ) - M) % 8).toNat = ((((K % 8 : ℕ) : ℤ) - (M % 8 : ℕ)) % 8).toNat := by
    omega
  rw [Nat.add_mod, Nat.add_mod ((K + M) / 2 * M), Nat.mul_mod ((K + M) / 2), h1, h2, h3, h4, h5,
    ← Nat.mul_mod, ← Nat.add_mod ((K % 8 + M % 8) / 2 * (M % 8)), ← Nat.add_mod]
  exact table3_alt_fin8 ⟨K % 8, Nat.mod_lt K (by decide)⟩ ⟨M % 8, Nat.mod_lt M (by decide)⟩

private theorem neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [(Nat.even_iff.mpr ha).neg_one_pow, (Nat.even_iff.mpr (ha ▸ h.symm)).neg_one_pow]
  · rw [(Nat.odd_iff.mpr ha).neg_one_pow, (Nat.odd_iff.mpr (ha ▸ h.symm)).neg_one_pow]

/-- All-`(K, M)` Table 3 for standard conjugation operator `\Cp`:
`\Cp \Cp^* = (-1)^{[((K - M) \bmod 8 + 1) / 4]} 1`. -/
theorem conjOpStd_mul_conj (K M : ℕ) :
    conjOpStd K M * (conjOpStd K M).map (starRingEnd ℂ) =
      ((-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 1) / 4)) • 1 := by
  rw [conjOpStd_def, conjOp_mul_conj_of_metric (chiralSpinorMetric (K + M))
    ((-1 : ℂ) ^ ((K + M + 3) / 2)) ((-1 : ℂ) ^ ((K + M + 1) / 4))
    (chiralSpinorMetric_map_conj _) (chiralSpinorMetric_mul_self _)
    (sigBasisVecMat_transpose_mul_chiralSpinorMetric K M), ← pow_mul, ← pow_add, ← pow_add,
    neg_one_pow_eq_of_mod_two (table3_std_exp_mod_two K M)]

/-- All-`(K, M)` Table 3 for alternative conjugation operator
`\Cp_{\mathrm{alt}}`: `\Cp_{\mathrm{alt}} \Cp_{\mathrm{alt}}^* =`
`(-1)^{[((K - M) \bmod 8 + 2) / 4]} 1`. -/
theorem conjOpAlt_mul_conj (K M : ℕ) :
    conjOpAlt K M * (conjOpAlt K M).map (starRingEnd ℂ) =
      ((-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 2) / 4)) • 1 := by
  rw [conjOpAlt_def, conjOp_mul_conj_of_metric (chiralAltSpinorMetric (K + M))
    ((-1 : ℂ) ^ ((K + M) / 2)) ((-1 : ℂ) ^ ((K + M + 2) / 4))
    (chiralAltSpinorMetric_map_conj _) (chiralAltSpinorMetric_mul_self _)
    (sigBasisVecMat_transpose_mul_chiralAltSpinorMetric K M), ← pow_mul, ← pow_add, ← pow_add,
    neg_one_pow_eq_of_mod_two (table3_alt_exp_mod_two K M)]

private theorem unitary_transpose_eq_of_mul_conj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℂ) (s : ℂ) (hs : s * s = 1) (hconj_s : conj s = s)
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (hsq : U * U.map (starRingEnd ℂ) = s • 1) :
    Uᵀ = s • U := by
  have hUH : Uᴴ * U = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (Matrix.mem_unitaryGroup_iff.mp hU)
  have h1 := congrArg (Uᴴ * ·) hsq
  rw [← Matrix.mul_assoc, hUH, one_mul, mul_smul_comm, Matrix.mul_one] at h1
  have h2 := congrArg (Matrix.map · (starRingEnd ℂ)) h1
  have hcc : (U.map (starRingEnd ℂ)).map (starRingEnd ℂ) = U := by ext i j; simp
  rw [hcc, map_conj_smul, hconj_s, map_conj_conjTranspose] at h2
  have h3 := congrArg (s • ·) h2
  rw [smul_smul, hs, one_smul] at h3
  exact h3.symm

/-- Symmetry `\Cp^\top = \pm \Cp` for standard conjugation operator. -/
theorem conjOpStd_transpose_eq (K M : ℕ) :
    (conjOpStd K M)ᵀ =
      ((-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 1) / 4)) • conjOpStd K M :=
  unitary_transpose_eq_of_mul_conj _ _ (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (by simp) (conjOpStd_mem_unitary K M) (conjOpStd_mul_conj K M)

/-- Symmetry `\Cp_{\mathrm{alt}}^\top = \pm \Cp_{\mathrm{alt}}`. -/
theorem conjOpAlt_transpose_eq (K M : ℕ) :
    (conjOpAlt K M)ᵀ =
      ((-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 2) / 4)) • conjOpAlt K M :=
  unitary_transpose_eq_of_mul_conj _ _ (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (by simp) (conjOpAlt_mem_unitary K M) (conjOpAlt_mul_conj K M)

/-- Double spinor conjugation for standard conjugation operator:
`\bar{\bar{\psi}} = \pm \psi`. -/
theorem conjSpinor_conjSpinor_std (K M : ℕ) (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjSpinor K M (chiralSpinorMetric (K + M))
        (conjSpinor K M (chiralSpinorMetric (K + M)) ψ) =
      ((-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 1) / 4)) • ψ := by
  rw [conjSpinor_def, conjSpinor_def, star_mulVec_eq, Matrix.mulVec_mulVec, ← conjOpStd_def,
    conjOpStd_mul_conj, Matrix.smul_mulVec, Matrix.one_mulVec]; congr 1; ext; simp

/-- Double spinor conjugation for alternative conjugation
operator. -/
theorem conjSpinor_conjSpinor_alt (K M : ℕ) (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    conjSpinor K M (chiralAltSpinorMetric (K + M))
        (conjSpinor K M (chiralAltSpinorMetric (K + M)) ψ) =
      ((-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 2) / 4)) • ψ := by
  rw [conjSpinor_def, conjSpinor_def, star_mulVec_eq, Matrix.mulVec_mulVec, ← conjOpAlt_def,
    conjOpAlt_mul_conj, Matrix.smul_mulVec, Matrix.one_mulVec]; congr 1; ext; simp

/-- In `(3 + 1)` dimensions, double conjugation of a Dirac spinor with `\Cp` is the identity. -/
theorem conjSpinor_conjSpinor_three_one (ψ : Fin (2 ^ ((3 + 1) / 2)) → ℂ) :
    conjSpinor 3 1 (chiralSpinorMetric (3 + 1))
        (conjSpinor 3 1 (chiralSpinorMetric (3 + 1)) ψ) = ψ := by
  rw [conjSpinor_conjSpinor_std]; norm_num

/-- Period-8 and `(1, 1)`-shift invariance of Table 3 signs. -/
theorem conjOpStd_period_eight_sign (K M : ℕ) :
    (-1 : ℂ) ^ ((((((K + 8 : ℕ) : ℤ) - M) % 8).toNat + 1) / 4) =
      (-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 1) / 4) ∧
    (-1 : ℂ) ^ ((((((K + 1 : ℕ) : ℤ) - (M + 1 : ℕ)) % 8).toNat + 1) / 4) =
      (-1 : ℂ) ^ (((((K : ℤ) - M) % 8).toNat + 1) / 4) := by
  refine ⟨?_, ?_⟩ <;> congr 2 <;> omega

/-- Discrete-symmetry agreement between `Spin(11, 1)` and `Spin(3, 1)` (Section 1, L443--452):
spinor metric symmetry signs (Table 1) and conjugation operator symmetry signs (Table 3)
coincide across both `11 + 1` and `3 + 1` spacetime dimensions. -/
theorem spin_eleven_one_vs_three_one_symmetries :
    (chiralSpinorMetric 12)ᵀ = (-1 : ℂ) • chiralSpinorMetric 12 ∧
    (chiralSpinorMetric 4)ᵀ = (-1 : ℂ) • chiralSpinorMetric 4 ∧
    (chiralAltSpinorMetric 12)ᵀ = (-1 : ℂ) • chiralAltSpinorMetric 12 ∧
    (chiralAltSpinorMetric 4)ᵀ = (-1 : ℂ) • chiralAltSpinorMetric 4 ∧
    (conjOpStd 11 1)ᵀ = conjOpStd 11 1 ∧ (conjOpStd 3 1)ᵀ = conjOpStd 3 1 ∧
    (conjOpAlt 11 1)ᵀ = -conjOpAlt 11 1 ∧ (conjOpAlt 3 1)ᵀ = -conjOpAlt 3 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [chiralSpinorMetric_transpose_eq,
    chiralAltSpinorMetric_transpose_eq, conjOpStd_transpose_eq, conjOpAlt_transpose_eq] <;> norm_num

/-- Scalar product of a conjugate spinor with a spinor:
`\bar{\psi} \cdot \chi = \psi^\dagger \bGamma \chi`. -/
theorem spinorScalar_conjSpinor {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (hE : Eᵀ * E = 1)
    (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    spinorScalar E (conjSpinor K M E ψ) χ = star ψ ⬝ᵥ (timelikeGamma K M *ᵥ χ) := by
  rw [spinorScalar_def, rowSpinor_def, conjSpinor_def, conjOp_def, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hE,
    Matrix.mul_one, Matrix.dotProduct_mulVec]

/-- Reality of `\bar{\psi} \cdot \psi = \psi^\dagger \bGamma \psi`. -/
theorem spinorScalar_conjSpinor_im_eq_zero {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (hE : Eᵀ * E = 1)
    (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    (spinorScalar E (conjSpinor K M E ψ) ψ).im = 0 := by
  rw [spinorScalar_conjSpinor E hE, ← Complex.conj_eq_iff_im]
  have hconj : starRingEnd ℂ (star ψ ⬝ᵥ (timelikeGamma K M *ᵥ ψ)) =
      (timelikeGamma K M).map (starRingEnd ℂ) *ᵥ star ψ ⬝ᵥ ψ := by
    simp [dotProduct, Matrix.mulVec, mul_comm]
  have hGT : ((timelikeGamma K M).map (starRingEnd ℂ))ᵀ = timelikeGamma K M :=
    timelikeGamma_conjTranspose K M
  rw [hconj, ← Matrix.vecMul_transpose, hGT, Matrix.dotProduct_mulVec]

/-- Positive-definite inner product `\bar{\psi} \cdot \bGamma \chi = \psi^\dagger \chi`. -/
theorem spinorScalar_conjSpinor_timelikeGamma {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (hE : Eᵀ * E = 1)
    (ψ χ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    spinorScalar E (conjSpinor K M E ψ) (timelikeGamma K M *ᵥ χ) = star ψ ⬝ᵥ χ := by
  rw [spinorScalar_conjSpinor E hE, Matrix.mulVec_mulVec, timelikeGamma_mul_self, Matrix.one_mulVec]

/-- Reality and nonnegativity of `\bar{\psi} \cdot \bGamma \psi = \psi^\dagger \psi`. -/
theorem spinorScalar_conjSpinor_timelikeGamma_self {K M : ℕ}
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (hE : Eᵀ * E = 1)
    (ψ : Fin (2 ^ ((K + M) / 2)) → ℂ) :
    spinorScalar E (conjSpinor K M E ψ) (timelikeGamma K M *ᵥ ψ) = star ψ ⬝ᵥ ψ ∧
      0 ≤ (spinorScalar E (conjSpinor K M E ψ) (timelikeGamma K M *ᵥ ψ)).re ∧
      (spinorScalar E (conjSpinor K M E ψ) (timelikeGamma K M *ᵥ ψ)).im = 0 := by
  have heq := spinorScalar_conjSpinor_timelikeGamma E hE ψ ψ
  have hre : 0 ≤ (star ψ ⬝ᵥ ψ).re := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have him : (star ψ ⬝ᵥ ψ).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, neg_mul]
    exact Finset.sum_eq_zero fun _ _ ↦ by ring
  exact ⟨heq, heq ▸ hre, heq ▸ him⟩

/-- With zero timelike dimensions (`M = 0`), `\bar{\psi} \cdot \psi` is real and nonnegative. -/
theorem spinorScalar_conjSpinor_zero_timelike_nonneg (K : ℕ)
    (E : Matrix (Fin (2 ^ (K / 2))) (Fin (2 ^ (K / 2))) ℂ) (hE : Eᵀ * E = 1)
    (ψ : Fin (2 ^ (K / 2)) → ℂ) : 0 ≤ (spinorScalar E (conjSpinor K 0 E ψ) ψ).re := by
  simpa using (spinorScalar_conjSpinor_timelikeGamma_self (K := K) (M := 0) E hE ψ).2.1

private theorem dotProduct_star_self_re_pos {m : Type*} [Fintype m]
    (v : m → ℂ) (k : m) (hvk : v k ≠ 0) : 0 < (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  have hk_pos : 0 < (v k).re * (v k).re + (v k).im * (v k).im := by
    by_contra hle; push Not at hle
    have hr : (v k).re = 0 := by nlinarith [mul_self_nonneg (v k).re, mul_self_nonneg (v k).im]
    have hi : (v k).im = 0 := by nlinarith [mul_self_nonneg (v k).re, mul_self_nonneg (v k).im]
    exact hvk (Complex.ext hr hi)
  exact lt_of_lt_of_le hk_pos (Finset.single_le_sum (f := fun i ↦
    (v i).re * (v i).re + (v i).im * (v i).im)
    (fun i _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ k))

/-- With one or more timelike dimensions (`1 ≤ M`, and `1 ≤ K` when `K + M` is odd), the scalar
product `\bar{\psi} \cdot \psi` is indefinite: it takes both positive
and negative real values. -/
theorem spinorScalar_conjSpinor_indef_of_timelike (K M : ℕ) (hM : 1 ≤ M)
    (hK : (K + M) % 2 = 0 ∨ 1 ≤ K)
    (E : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ) (hE : Eᵀ * E = 1) :
    (∃ ψ : Fin (2 ^ ((K + M) / 2)) → ℂ,
      0 < (spinorScalar E (conjSpinor K M E ψ) ψ).re) ∧
    (∃ φ : Fin (2 ^ ((K + M) / 2)) → ℂ,
      (spinorScalar E (conjSpinor K M E φ) φ).re < 0) := by
  let Γ := timelikeGamma K M
  have hΓsq : Γ * Γ = 1 := timelikeGamma_mul_self K M
  have hΓtr : Γ.trace = 0 := timelikeGamma_trace_eq_zero K M hM hK
  have h1tr : (1 : Matrix (Fin (2 ^ ((K + M) / 2))) (Fin (2 ^ ((K + M) / 2))) ℂ).trace ≠ 0 := by
    rw [Matrix.trace_one, Fintype.card_fin]; norm_cast; exact pow_ne_zero _ (by norm_num)
  refine ⟨?_, ?_⟩
  · have hne : 1 + Γ ≠ 0 := fun h ↦ h1tr (by
      have ht := congrArg Matrix.trace h
      rwa [Matrix.trace_add, hΓtr, add_zero, Matrix.trace_zero] at ht)
    obtain ⟨k, i, hki⟩ : ∃ k i, (1 + Γ) k i ≠ 0 := by
      by_contra h; push Not at h; exact hne (Matrix.ext fun k i ↦ h k i)
    let ψ : Fin (2 ^ ((K + M) / 2)) → ℂ := (1 + Γ) *ᵥ Pi.single i 1
    have hψk : ψ k ≠ 0 := by simpa [ψ, Matrix.mulVec, dotProduct, Pi.single_apply] using hki
    have hΓψ : Γ *ᵥ ψ = ψ := by
      dsimp only [ψ]; rw [Matrix.mulVec_mulVec, mul_add, mul_one, hΓsq, add_comm Γ 1]
    refine ⟨ψ, ?_⟩
    rw [spinorScalar_conjSpinor E hE, hΓψ]; exact dotProduct_star_self_re_pos ψ k hψk
  · have hne : 1 - Γ ≠ 0 := fun h ↦ h1tr (by
      have ht := congrArg Matrix.trace h
      rwa [Matrix.trace_sub, hΓtr, sub_zero, Matrix.trace_zero] at ht)
    obtain ⟨l, j, hlj⟩ : ∃ l j, (1 - Γ) l j ≠ 0 := by
      by_contra h; push Not at h; exact hne (Matrix.ext fun l j ↦ h l j)
    let φ : Fin (2 ^ ((K + M) / 2)) → ℂ := (1 - Γ) *ᵥ Pi.single j 1
    have hφl : φ l ≠ 0 := by simpa [φ, Matrix.mulVec, dotProduct, Pi.single_apply] using hlj
    have hΓφ : Γ *ᵥ φ = -φ := by
      dsimp only [φ]
      rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hΓsq, ← neg_sub, Matrix.neg_mulVec]
    refine ⟨φ, ?_⟩
    rw [spinorScalar_conjSpinor E hE, hΓφ, dotProduct_neg, Complex.neg_re, neg_lt_zero]
    exact dotProduct_star_self_re_pos φ l hφl

end Papers.arxiv_2212_11998
