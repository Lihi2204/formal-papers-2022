/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei,
   "The eigenvectors-eigenvalues identity and Sun's conjectures on determinants and permanents",
   arXiv:2206.02592 (v1), https://arxiv.org/abs/2206.02592. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2206_02592.CalogeroPerelomov
public import Papers.arxiv_2206_02592.Permanents

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Zhi-Wei Sun's Root-of-Unity Derangement Permanent and Determinant Identities

Combines the Calogero-Perelomov spectral determinant evaluations from Section 2 with the signed
derangement vanishing theorems from Section 3 of `arXiv:2206.02592v1` under standard Lean axioms,
proving Zhi-Wei Sun's permanent and determinant identities across `derangementsFinset`,
`derangements (Fin m)`, `derangements ↥(Finset.Icc 1 m)`, and `Matrix.permanent` / `Matrix.det`.

## Main declarations

- `two_pow_mul_doubleFactorial_sq_eq_factorial_mul_choose`,
  `doubleFactorial_sq_div_two_pow_eq_factorial_choose`
- `det_offDiagRootMat_even`, `sum_derangements_even_eq_neg_one_pow_mul_signed_sum`,
  `sun_eq_1_1_doubleFactorial`, `sun_eq_1_1_choose`, `sun_eq_1_1`,
  `permanent_offDiagRootMat_even`, `sun_eq_1_1_derangements`, `sun_eq_1_1_Icc`
- `sum_derangements_sub_odd_eq_neg_one_pow_mul_signed_sum`, `sun_eq_1_2`,
  `permanent_offDiagRootMat_odd`, `sun_eq_1_2_derangements`, `sun_eq_1_3_derangements`,
  `sun_eq_1_2_Icc`, `sun_eq_1_3_Icc`
- `sun_derangement_root_identities`, `sun_derangement_root_identities_derangements`,
  `sun_derangement_root_identities_Icc`, `sun_permanent_det_identities`
- `sun_even_fin4_witness`, `sun_odd_fin3_witness`, `sun_odd_fin5_witness`

## Source correspondence

- `main.tex` (`arXiv:2206.02592v1`):
  - Conjecture 1.1 (, lines 147-164): `sun_derangement_root_identities`,
    `sun_derangement_root_identities_derangements`, `sun_derangement_root_identities_Icc`,
    `sun_permanent_det_identities`
  - Equation `\eqref{eq1.1}` (lines 150-153, 305-307): `sun_eq_1_1_doubleFactorial`,
    `sun_eq_1_1_choose`, `sun_eq_1_1`, `permanent_offDiagRootMat_even`, `sun_eq_1_1_derangements`,
    `sun_eq_1_1_Icc`
  - Equation `\eqref{eq1.2}` (lines 154-157, 308-309): `sun_eq_1_2`,
    `permanent_offDiagRootMat_odd`, `sun_eq_1_2_derangements`, `sun_eq_1_2_Icc`
  - Equation `\eqref{eq1.3}` (lines 159-161): `sun_eq_1_3_derangements`, `sun_eq_1_3_Icc`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_02592

open scoped BigOperators Matrix Nat

/-- For any even natural number `n`, `2 ^ n * ((n - 1)‼) ^ 2 = n! * n.choose (n / 2)`. -/
theorem two_pow_mul_doubleFactorial_sq_eq_factorial_mul_choose {n : ℕ} (heven : Even n) :
    2 ^ n * ((n - 1)‼) ^ 2 = n.factorial * n.choose (n / 2) := by
  obtain ⟨m, hm⟩ := heven; have hn : n = 2 * m := by omega
  subst hn; rw [Nat.mul_div_right m (by decide : 0 < 2)]
  rcases m with _ | k
  · simp
  · have hfac : (2 * (k + 1)).factorial =
        2 ^ (k + 1) * (k + 1).factorial * (2 * (k + 1) - 1)‼ := by
      have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      have h2 := Nat.doubleFactorial_two_mul (k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show 2 * k + 1 = 2 * (k + 1) - 1 by omega] at h1
      rw [h1, h2]
    have hchoose : (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial =
        (2 * (k + 1)).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
      rwa [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at hc
    apply Nat.mul_left_cancel (pow_pos (Nat.factorial_pos (k + 1)) 2)
    have hsq : ((k + 1).factorial ^ 2) * (2 ^ (2 * (k + 1)) * (2 * (k + 1) - 1)‼ ^ 2) =
        (2 ^ (k + 1) * (k + 1).factorial * (2 * (k + 1) - 1)‼) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul]; ring
    rw [hsq, ← hfac]
    calc (2 * (k + 1)).factorial ^ 2
        = (2 * (k + 1)).factorial *
            ((2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial) := by
          rw [sq, ← hchoose]
      _ = (k + 1).factorial ^ 2 * ((2 * (k + 1)).factorial * (2 * (k + 1)).choose (k + 1)) := by
          ring

/-- For any even natural number `n`,
`((n - 1)‼) ^ 2 / 2 ^ n = (n! / 4 ^ n) * n.choose (n / 2)` in `ℂ`. -/
theorem doubleFactorial_sq_div_two_pow_eq_factorial_choose {n : ℕ} (heven : Even n) :
    (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n =
      ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ) := by
  have hnat : (2 : ℂ) ^ n * (((n - 1)‼ : ℕ) : ℂ) ^ 2 =
      (n.factorial : ℂ) * (n.choose (n / 2) : ℂ) := by
    exact_mod_cast two_pow_mul_doubleFactorial_sq_eq_factorial_mul_choose heven
  have h4 : (4 : ℂ) ^ n = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [h4, div_mul_eq_mul_div, ← hnat]; field_simp [h2ne]

/-- Determinant of `offDiagRootMat ζ n` for even `n > 1` and any primitive `n`-th root `ζ`. -/
theorem det_offDiagRootMat_even {n : ℕ} (hn : 1 < n) (heven : Even n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (offDiagRootMat ζ n).det =
      (-1 : ℂ) ^ (n / 2) * ((((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n) := by
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hmat : calogeroPerelomovMat n = (2 : ℂ) • offDiagRootMat ζ₀ n := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp
    · rw [calogeroPerelomovMat_apply_ne_eq_two_div (by omega) hjk, Matrix.smul_apply,
        offDiagRootMat_apply_ne _ hjk, smul_eq_mul, div_eq_mul_inv]
  have hdet_smul : (calogeroPerelomovMat n).det = (2 : ℂ) ^ n * (offDiagRootMat ζ₀ n).det := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hdet₀ : (2 : ℂ) ^ n * (offDiagRootMat ζ₀ n).det =
      (-1 : ℂ) ^ (n / 2) * (((n - 1)‼ : ℕ) : ℂ) ^ 2 :=
    hdet_smul.symm.trans (det_calogeroPerelomovMat_even (by omega) heven)
  have htransfer : (offDiagRootMat ζ n).det = (offDiagRootMat ζ₀ n).det := by
    rw [det_offDiagRootMat_eq_sum, det_offDiagRootMat_eq_sum]
    exact sum_derangements_inv_root_eq_of_isPrimitiveRoot hn hζ (fun s : ℤˣ ↦ ((s : ℤ) : ℂ))
  rw [htransfer]; apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  rw [hdet₀]; field_simp [pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)]

private lemma sum_eq_neg_one_pow_mul_signed_sum_of_filter_eq_zero {m q : ℕ}
    (S : Finset (Equiv.Perm (Fin m))) (g : Equiv.Perm (Fin m) → ℂ)
    (hzero : ∑ τ ∈ S.filter (fun τ ↦ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (q + 1)), g τ = 0) :
    ∑ τ ∈ S, g τ = (-1 : ℂ) ^ q * ∑ τ ∈ S, (Equiv.Perm.sign τ : ℂ) * g τ := by
  have hpt : ∀ τ : Equiv.Perm (Fin m),
      g τ - (-1 : ℂ) ^ q * ((Equiv.Perm.sign τ : ℂ) * g τ) =
        if Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (q + 1) then 2 * g τ else 0 := fun τ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;>
      rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩ <;> simp [hs, pow_add, pow_mul] <;> ring
  refine sub_eq_zero.mp ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun τ _ ↦ hpt τ,
    ← Finset.sum_filter, ← Finset.mul_sum, hzero, mul_zero]

private lemma sum_derangements_subtype_eq {m : ℕ} (g : Equiv.Perm (Fin m) → ℂ) :
    (∑ τ : derangements (Fin m), g (τ : Equiv.Perm (Fin m))) =
      ∑ τ ∈ derangementsFinset m, g τ :=
  Finset.sum_bij (fun τ _ ↦ (τ : Equiv.Perm (Fin m)))
    (fun τ _ ↦ mem_derangementsFinset_iff_mem_derangements.mpr τ.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun τ hτ ↦ ⟨⟨τ, mem_derangementsFinset_iff_mem_derangements.mp hτ⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private def finEquivIccOne (m : ℕ) : Fin m ≃ ↥(Finset.Icc 1 m) where
  toFun j := ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, j.isLt⟩⟩
  invFun x :=
    ⟨x.1 - 1, by
      have hx := Finset.mem_Icc.mp x.2
      omega⟩
  left_inv j := Fin.ext (Nat.add_sub_cancel j.1 1)
  right_inv x := Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp x.2).1)

private lemma sum_derangements_Icc_eq {m : ℕ} (ζ : ℂ) (w : ℤˣ → ℂ) :
    ∑ τ : derangements ↥(Finset.Icc 1 m),
        w (Equiv.Perm.sign (τ : Equiv.Perm ↥(Finset.Icc 1 m))) *
          ∏ j : ↥(Finset.Icc 1 m),
            1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 m)) j : ℕ) : ℤ))) =
      ∑ τ : derangements (Fin m),
        w (Equiv.Perm.sign (τ : Equiv.Perm (Fin m))) *
          ∏ j : Fin m, 1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin m)) j : ℤ))) := by
  let e := finEquivIccOne m
  refine Fintype.sum_equiv (Equiv.derangementsCongr e).symm _ _ fun τ ↦ ?_
  have hperm : ((Equiv.derangementsCongr e).symm τ : Equiv.Perm (Fin m)) =
      e.symm.permCongr (τ : Equiv.Perm ↥(Finset.Icc 1 m)) := rfl
  rw [hperm, Equiv.Perm.sign_permCongr]
  congr 1
  refine Fintype.prod_equiv e.symm
    (fun x : ↥(Finset.Icc 1 m) ↦
      1 / (1 - ζ ^ ((x : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 m)) x : ℕ) : ℤ))))
    (fun j : Fin m ↦
      1 / (1 - ζ ^ ((j : ℤ) - ((e.symm.permCongr (τ : Equiv.Perm ↥(Finset.Icc 1 m)) j : ℕ) :
        ℤ))))
    fun x ↦ ?_
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, e, finEquivIccOne, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
  have hx1 : 1 ≤ x.1 := (Finset.mem_Icc.mp x.2).1
  have hτx1 : 1 ≤ ((τ : Equiv.Perm ↥(Finset.Icc 1 m)) x : ℕ) :=
    (Finset.mem_Icc.mp ((τ : Equiv.Perm ↥(Finset.Icc 1 m)) x).2).1
  have hsub : (⟨x.1 - 1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos (x.1 - 1),
      by have hx := Finset.mem_Icc.mp x.2; omega⟩⟩ : ↥(Finset.Icc 1 m)) = x :=
    Subtype.ext (Nat.sub_add_cancel hx1)
  have hexp :
      (((x.1 - 1 : ℕ) : ℤ) - (((((τ : Equiv.Perm ↥(Finset.Icc 1 m)) x : ℕ) - 1 : ℕ) : ℤ))) =
      (x.1 : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 m)) x : ℕ) : ℤ) := by
    have h1 : ((x.1 - 1 : ℕ) : ℤ) = (x.1 : ℤ) - 1 := Int.ofNat_sub hx1
    have h2 : (((((τ : Equiv.Perm ↥(Finset.Icc 1 m)) x : ℕ) - 1 : ℕ) : ℤ)) =
        (((τ : Equiv.Perm ↥(Finset.Icc 1 m)) x : ℕ) : ℤ) - 1 := Int.ofNat_sub hτx1
    rw [h1, h2]
    ring
  rw [hsub, hexp]

/-- Unsigned derangement sum equals `(-1) ^ (n / 2)` times signed sum for even `n > 1`. -/
theorem sum_derangements_even_eq_neg_one_pow_mul_signed_sum {n : ℕ} (hn : 1 < n)
    (heven : Even n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ ∈ derangementsFinset n, ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      (-1 : ℂ) ^ (n / 2) * ∑ τ ∈ derangementsFinset n,
        (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) :=
  sum_eq_neg_one_pow_mul_signed_sum_of_filter_eq_zero (derangementsFinset n) _
    (sum_derangements_filter_sign_eq_zero_even hn heven hζ)

/-- Even-order unsigned derangement sum equals `((n - 1)‼) ^ 2 / 2 ^ n`. -/
theorem sun_eq_1_1_doubleFactorial {n : ℕ} (hn : 1 < n) (heven : Even n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ ∈ derangementsFinset n, ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n := by
  rw [sum_derangements_even_eq_neg_one_pow_mul_signed_sum hn heven hζ,
    ← det_offDiagRootMat_eq_sum, det_offDiagRootMat_even hn heven hζ, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Even-order unsigned derangement sum equals `(n! / 4 ^ n) * n.choose (n / 2)`. -/
theorem sun_eq_1_1_choose {n : ℕ} (hn : 1 < n) (heven : Even n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ ∈ derangementsFinset n, ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ) :=
  (sun_eq_1_1_doubleFactorial hn heven hζ).trans
    (doubleFactorial_sq_div_two_pow_eq_factorial_choose heven)

/-- Even-order unsigned derangement sum equals both `((n - 1)‼) ^ 2 / 2 ^ n` and
`(n! / 4 ^ n) * n.choose (n / 2)`. -/
theorem sun_eq_1_1 {n : ℕ} (hn : 1 < n) (heven : Even n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (∑ τ ∈ derangementsFinset n, ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n) ∧
    (∑ τ ∈ derangementsFinset n, ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ)) :=
  ⟨sun_eq_1_1_doubleFactorial hn heven hζ, sun_eq_1_1_choose hn heven hζ⟩

/-- Permanent of `offDiagRootMat ζ n` equals `((n - 1)‼) ^ 2 / 2 ^ n` for even `n > 1`. -/
theorem permanent_offDiagRootMat_even {n : ℕ} (hn : 1 < n) (heven : Even n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (offDiagRootMat ζ n).permanent = (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n := by
  rw [permanent_offDiagRootMat_eq_sum]; exact sun_eq_1_1_doubleFactorial hn heven hζ

/-- Subtype-indexed form on `derangements (Fin n)` of `\eqref{eq1.1}`. -/
theorem sun_eq_1_1_derangements {n : ℕ} (hn : 1 < n) (heven : Even n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∑ τ : derangements (Fin n),
        ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin n)) j : ℤ))) =
      (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n) ∧
    (∑ τ : derangements (Fin n),
        ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin n)) j : ℤ))) =
      ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ)) := by
  rw [sum_derangements_subtype_eq (fun τ ↦ ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))))]
  exact sun_eq_1_1 hn heven hζ

/-- 1-based `Finset.Icc 1 n` indexed form of `\eqref{eq1.1}` over
`derangements ↥(Finset.Icc 1 n)`. -/
theorem sun_eq_1_1_Icc {n : ℕ} (hn : 1 < n) (heven : Even n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∑ τ : derangements ↥(Finset.Icc 1 n),
        ∏ j : ↥(Finset.Icc 1 n),
          1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 n)) j : ℕ) : ℤ))) =
      (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n) ∧
    (∑ τ : derangements ↥(Finset.Icc 1 n),
        ∏ j : ↥(Finset.Icc 1 n),
          1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 n)) j : ℕ) : ℤ))) =
      ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ)) := by
  have htr :
      (∑ τ : derangements ↥(Finset.Icc 1 n),
          ∏ j : ↥(Finset.Icc 1 n),
            1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 n)) j : ℕ) : ℤ)))) =
        ∑ τ : derangements (Fin n),
          ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin n)) j : ℤ))) := by
    simpa only [one_mul] using sum_derangements_Icc_eq (m := n) ζ (fun _ ↦ 1)
  rw [htr]
  exact sun_eq_1_1_derangements hn heven hζ

/-- Odd-order unsigned derangement sum equals `(-1) ^ ((n - 1) / 2)` times signed sum. -/
theorem sum_derangements_sub_odd_eq_neg_one_pow_mul_signed_sum {n : ℕ} (hn : 1 < n)
    (hodd : Odd n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ ∈ derangementsFinset (n - 1),
        ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      (-1 : ℂ) ^ ((n - 1) / 2) * ∑ τ ∈ derangementsFinset (n - 1),
        (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) :=
  sum_eq_neg_one_pow_mul_signed_sum_of_filter_eq_zero (derangementsFinset (n - 1)) _
    (sum_derangements_sub_filter_sign_eq_zero_odd hn hodd hζ)

/-- Odd-order unsigned derangement sum equals `(1 / n) * (((n - 1) / 2)!) ^ 2`. -/
theorem sun_eq_1_2 {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ ∈ derangementsFinset (n - 1),
        ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  rw [sum_derangements_sub_odd_eq_neg_one_pow_mul_signed_sum hn hodd hζ, sun_eq_1_3 hn hodd hζ]
  have hsq : (-1 : ℂ) ^ ((n - 1) / 2) * (-1 : ℂ) ^ ((n - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ ((n - 1) / 2) *
        (((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2)
      = ((-1 : ℂ) ^ ((n - 1) / 2) * (-1 : ℂ) ^ ((n - 1) / 2)) *
          ((1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) := by ring
    _ = (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by rw [hsq, one_mul]

/-- Permanent of `offDiagRootMat ζ (n - 1)` equals `(1 / n) * (((n - 1) / 2)!) ^ 2` for
odd `n > 1`. -/
theorem permanent_offDiagRootMat_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (offDiagRootMat ζ (n - 1)).permanent =
      (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  rw [permanent_offDiagRootMat_eq_sum]; exact sun_eq_1_2 hn hodd hζ

/-- Subtype-indexed form on `derangements (Fin (n - 1))` of `\eqref{eq1.2}`. -/
theorem sun_eq_1_2_derangements {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ : derangements (Fin (n - 1)),
        ∏ j : Fin (n - 1),
          1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin (n - 1))) j : ℤ))) =
      (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  rw [sum_derangements_subtype_eq
    (fun τ ↦ ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))))]
  exact sun_eq_1_2 hn hodd hζ

/-- 1-based `Finset.Icc 1 (n - 1)` indexed form of `\eqref{eq1.2}` over
`derangements ↥(Finset.Icc 1 (n - 1))`. -/
theorem sun_eq_1_2_Icc {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ : derangements ↥(Finset.Icc 1 (n - 1)),
        ∏ j : ↥(Finset.Icc 1 (n - 1)),
          1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 (n - 1))) j : ℕ) : ℤ))) =
      (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  have htr :
      (∑ τ : derangements ↥(Finset.Icc 1 (n - 1)),
          ∏ j : ↥(Finset.Icc 1 (n - 1)),
            1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 (n - 1))) j : ℕ) : ℤ)))) =
        ∑ τ : derangements (Fin (n - 1)),
          ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin (n - 1))) j : ℤ))) := by
    simpa only [one_mul] using sum_derangements_Icc_eq (m := n - 1) ζ (fun _ ↦ 1)
  rw [htr]
  exact sun_eq_1_2_derangements hn hodd hζ

/-- Subtype-indexed form on `derangements (Fin (n - 1))` of `\eqref{eq1.3}`. -/
theorem sun_eq_1_3_derangements {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ : derangements (Fin (n - 1)),
        (Equiv.Perm.sign (τ : Equiv.Perm (Fin (n - 1))) : ℂ) *
          ∏ j : Fin (n - 1),
            1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin (n - 1))) j : ℤ))) =
      ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  rw [sum_derangements_subtype_eq (fun τ ↦ (Equiv.Perm.sign τ : ℂ) *
    ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))))]
  exact sun_eq_1_3 hn hodd hζ

/-- 1-based `Finset.Icc 1 (n - 1)` indexed form of `\eqref{eq1.3}` over
`derangements ↥(Finset.Icc 1 (n - 1))`. -/
theorem sun_eq_1_3_Icc {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ : derangements ↥(Finset.Icc 1 (n - 1)),
        (Equiv.Perm.sign (τ : Equiv.Perm ↥(Finset.Icc 1 (n - 1))) : ℂ) *
          ∏ j : ↥(Finset.Icc 1 (n - 1)),
            1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 (n - 1))) j : ℕ) : ℤ))) =
      ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  rw [sum_derangements_Icc_eq (m := n - 1) ζ (fun s : ℤˣ ↦ (s : ℂ))]
  exact sun_eq_1_3_derangements hn hodd hζ

/-- Unified root-of-unity derangement identities for `1 < n` on `derangementsFinset`. -/
theorem sun_derangement_root_identities {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (Even n →
      (∑ τ ∈ derangementsFinset n, ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
        (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n) ∧
      (∑ τ ∈ derangementsFinset n, ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
        ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ))) ∧
    (Odd n →
      (∑ τ ∈ derangementsFinset (n - 1),
          ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
        (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) ∧
      (∑ τ ∈ derangementsFinset (n - 1),
          (Equiv.Perm.sign τ : ℂ) *
            ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
        ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2)) :=
  ⟨fun heven ↦ sun_eq_1_1 hn heven hζ, fun hodd ↦ ⟨sun_eq_1_2 hn hodd hζ, sun_eq_1_3 hn hodd hζ⟩⟩

/-- Canonical `derangements` subtype formulation of Zhi-Wei Sun's identities for `1 < n`. -/
theorem sun_derangement_root_identities_derangements {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (Even n →
      (∑ τ : derangements (Fin n),
          ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin n)) j : ℤ))) =
        (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n) ∧
      (∑ τ : derangements (Fin n),
          ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin n)) j : ℤ))) =
        ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ))) ∧
    (Odd n →
      (∑ τ : derangements (Fin (n - 1)),
          ∏ j : Fin (n - 1),
            1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin (n - 1))) j : ℤ))) =
        (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) ∧
      (∑ τ : derangements (Fin (n - 1)),
          (Equiv.Perm.sign (τ : Equiv.Perm (Fin (n - 1))) : ℂ) *
            ∏ j : Fin (n - 1),
              1 / (1 - ζ ^ ((j : ℤ) - ((τ : Equiv.Perm (Fin (n - 1))) j : ℤ))) =
        ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2)) :=
  ⟨fun heven ↦ sun_eq_1_1_derangements hn heven hζ,
    fun hodd ↦ ⟨sun_eq_1_2_derangements hn hodd hζ, sun_eq_1_3_derangements hn hodd hζ⟩⟩

/-- 1-based `{1, ..., m}` (`Finset.Icc 1 m`) formulation of Zhi-Wei Sun's identities for `1 < n`. -/
theorem sun_derangement_root_identities_Icc {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (Even n →
      (∑ τ : derangements ↥(Finset.Icc 1 n),
          ∏ j : ↥(Finset.Icc 1 n),
            1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 n)) j : ℕ) : ℤ))) =
        (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n) ∧
      (∑ τ : derangements ↥(Finset.Icc 1 n),
          ∏ j : ↥(Finset.Icc 1 n),
            1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 n)) j : ℕ) : ℤ))) =
        ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ))) ∧
    (Odd n →
      (∑ τ : derangements ↥(Finset.Icc 1 (n - 1)),
          ∏ j : ↥(Finset.Icc 1 (n - 1)),
            1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 (n - 1))) j : ℕ) : ℤ))) =
        (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) ∧
      (∑ τ : derangements ↥(Finset.Icc 1 (n - 1)),
          (Equiv.Perm.sign (τ : Equiv.Perm ↥(Finset.Icc 1 (n - 1))) : ℂ) *
            ∏ j : ↥(Finset.Icc 1 (n - 1)),
              1 / (1 - ζ ^ ((j : ℤ) - (((τ : Equiv.Perm ↥(Finset.Icc 1 (n - 1))) j : ℕ) : ℤ))) =
        ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2)) :=
  ⟨fun heven ↦ sun_eq_1_1_Icc hn heven hζ,
    fun hodd ↦ ⟨sun_eq_1_2_Icc hn hodd hζ, sun_eq_1_3_Icc hn hodd hζ⟩⟩

/-- Matrix permanent and determinant formulation of Zhi-Wei Sun's identities on `offDiagRootMat`. -/
theorem sun_permanent_det_identities {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (Even n →
      ((offDiagRootMat ζ n).permanent = (((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n) ∧
      ((offDiagRootMat ζ n).permanent =
        ((n.factorial : ℂ) / (4 : ℂ) ^ n) * (n.choose (n / 2) : ℂ)) ∧
      ((offDiagRootMat ζ n).det =
        (-1 : ℂ) ^ (n / 2) * ((((n - 1)‼ : ℕ) : ℂ) ^ 2 / (2 : ℂ) ^ n))) ∧
    (Odd n →
      ((offDiagRootMat ζ (n - 1)).permanent =
        (1 / (n : ℂ)) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) ∧
      ((offDiagRootMat ζ (n - 1)).det =
        ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2)) :=
  ⟨fun heven ↦
    ⟨permanent_offDiagRootMat_even hn heven hζ,
      (permanent_offDiagRootMat_even hn heven hζ).trans
        (doubleFactorial_sq_div_two_pow_eq_factorial_choose heven),
      det_offDiagRootMat_even hn heven hζ⟩,
    fun hodd ↦ ⟨permanent_offDiagRootMat_odd hn hodd hζ, det_offDiagRootMat_odd hn hodd hζ⟩⟩

/-- Concrete non-vacuity evaluation at `n = 4` and `ζ = i`. -/
theorem sun_even_fin4_witness :
    IsPrimitiveRoot Complex.I 4 ∧
    (offDiagRootMat Complex.I 4).permanent = (9 : ℂ) / 16 ∧
    (offDiagRootMat Complex.I 4).det = (9 : ℂ) / 16 := by
  have hI : IsPrimitiveRoot Complex.I 4 := by
    rw [IsPrimitiveRoot.iff_def]; refine ⟨Complex.I_pow_four, fun l hl ↦ ?_⟩
    rw [← Nat.div_add_mod l 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul] at hl
    have hmod : l % 4 < 4 := Nat.mod_lt l (by decide)
    rcases (by omega : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3) with h0 | h1 | h2 | h3
    · exact Nat.dvd_of_mod_eq_zero h0
    · rw [h1, pow_one] at hl; exact absurd (congrArg Complex.im hl) (by simp)
    · rw [h2, Complex.I_sq] at hl; norm_num at hl
    · rw [h3, pow_succ, Complex.I_sq, neg_one_mul] at hl
      exact absurd (congrArg Complex.im hl) (by simp)
  have hperm : (offDiagRootMat Complex.I 4).permanent = (9 : ℂ) / 16 := by
    rw [permanent_offDiagRootMat_even (by decide : 1 < 4) ⟨2, rfl⟩ hI]
    norm_num [Nat.doubleFactorial]
  have hdet : (offDiagRootMat Complex.I 4).det = (9 : ℂ) / 16 := by
    rw [det_offDiagRootMat_even (by decide : 1 < 4) ⟨2, rfl⟩ hI]
    norm_num [Nat.doubleFactorial]
  exact ⟨hI, hperm, hdet⟩

/-- Concrete non-vacuity evaluation at `n = 3` and `ζ = exp (2πi / 3)`. -/
theorem sun_odd_fin3_witness :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    IsPrimitiveRoot ζ 3 ∧
    (offDiagRootMat ζ 2).permanent = (1 : ℂ) / 3 ∧
    (offDiagRootMat ζ 2).det = -(1 : ℂ) / 3 := by
  intro ζ
  have hζ : IsPrimitiveRoot ζ 3 := by simpa [ζ] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hperm : (offDiagRootMat ζ 2).permanent = (1 : ℂ) / 3 := by
    have hp := permanent_offDiagRootMat_odd (n := 3) (by decide) ⟨1, rfl⟩ hζ
    norm_num at hp ⊢; exact hp
  have hdet : (offDiagRootMat ζ 2).det = -(1 : ℂ) / 3 := by
    have hd := det_offDiagRootMat_odd (n := 3) (by decide) ⟨1, rfl⟩ hζ
    norm_num at hd ⊢; exact hd
  exact ⟨hζ, hperm, hdet⟩

/-- Concrete non-vacuity evaluation at `n = 5` and `ζ = exp (2πi / 5)`. -/
theorem sun_odd_fin5_witness :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    IsPrimitiveRoot ζ 5 ∧
    (offDiagRootMat ζ 4).permanent = (4 : ℂ) / 5 ∧
    (offDiagRootMat ζ 4).det = (4 : ℂ) / 5 := by
  intro ζ
  have hζ : IsPrimitiveRoot ζ 5 := by simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by decide)
  have hperm : (offDiagRootMat ζ 4).permanent = (4 : ℂ) / 5 := by
    have hp := permanent_offDiagRootMat_odd (n := 5) (by decide) ⟨2, rfl⟩ hζ
    norm_num at hp ⊢; exact hp
  have hdet : (offDiagRootMat ζ 4).det = (4 : ℂ) / 5 := by
    have hd := det_offDiagRootMat_odd (n := 5) (by decide) ⟨2, rfl⟩ hζ
    norm_num at hd ⊢; exact hd
  exact ⟨hζ, hperm, hdet⟩

end Papers.arxiv_2206_02592
