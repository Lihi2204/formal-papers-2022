module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Lili Liao, Huajun Lu, Chi
   Zhang, "Harrison center and products of sums of powers", arXiv:2210.03401 (v1),
   https://arxiv.org/abs/2210.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HarrisonCenter.Polynomial

import Papers.arxiv_2210_03401.LinearFormPowers

/-!
# Hessian and Harrison Center of `(n + 1)`-Power Forms (`arXiv:2210.03401v1`)

Explicit Hessian entries, coordinate-decoupling idempotents, and Harrison-center rigidity for the
degree-`d` homogeneous `(n + 1)`-power form
`Papers.arxiv_2210_03401.sumPlusLinearPow d a = (∑ i : Fin n, X i ^ d) + linearForm a ^ d`
in `MvPolynomial (Fin n) F`, formalizing the center calculation in Section 3 of
`arXiv:2210.03401v1` (`main.tex`):

1. **Definition, homogeneity, first derivatives, and nondegeneracy**:
   `Papers.arxiv_2210_03401.sumPlusLinearPow`, its evaluation and degree-`d` homogeneity
   (`Papers.arxiv_2210_03401.isHomogeneous_sumPlusLinearPow`), first partial derivatives
   (`Papers.arxiv_2210_03401.pderiv_sumPlusLinearPow`), and variable-removal nondegeneracy when
   `1 < n`, `2 < d`, `ringChar F = 0 ∨ d < ringChar F`, and every `a k ≠ 0`
   (`Papers.arxiv_2210_03401.isNondegenerateForm_sumPlusLinearPow`).
2. **Explicit Hessian entries and coordinate projector when a coefficient vanishes**:
   diagonal and off-diagonal entries of `TauCeti.hessian pderiv (sumPlusLinearPow d a)` for
   `2 ≤ d` (`Papers.arxiv_2210_03401.hessian_pderiv_sumPlusLinearPow_diag`,
   `Papers.arxiv_2210_03401.hessian_pderiv_sumPlusLinearPow_offDiag`), the matrix product formula
   for `H * A.map C` (`Papers.arxiv_2210_03401.hessian_pderiv_sumPlusLinearPow_mul_map_C_apply`),
   and the idempotent coordinate projector `Matrix.diagonal (Pi.single i₀ 1)` in the Harrison
   center when `a i₀ = 0`
   (`Papers.arxiv_2210_03401.diagonal_single_mem_harrisonCenter_sumPlusLinearPow_of_eq_zero`,
   `Papers.arxiv_2210_03401.linearSubst_diagonal_single_sumPlusLinearPow_of_eq_zero`).
3. **Scalar rigidity of the Harrison center when `(n, d) ≠ (2, 3)`**:
   for `1 < n`, `2 < d`, `(n, d) ≠ (2, 3)`, `ringChar F = 0 ∨ d < ringChar F`, and `∀ k, a k ≠ 0`,
   symmetry of `H * A.map C` yields a three-term linear relation among `X i ^ (d - 2)`,
   `X j ^ (d - 2)`, and `linearForm a ^ (d - 2)`
   (`Papers.arxiv_2210_03401.linear_relation_of_mem_harrisonCenter_sumPlusLinearPow`); linear
   independence of those powers forces every center matrix to be scalar
   (`Papers.arxiv_2210_03401.offDiag_eq_zero_of_mem_harrisonCenter_sumPlusLinearPow`,
   `Papers.arxiv_2210_03401.diag_eq_of_mem_harrisonCenter_sumPlusLinearPow`,
   `Papers.arxiv_2210_03401.exists_eq_algebraMap_of_mem_harrisonCenter_sumPlusLinearPow`), giving
   an explicit `F`-algebra isomorphism `Z(sumPlusLinearPow d a) ≃ₐ[F] F`
   (`Papers.arxiv_2210_03401.harrisonCenterSumPlusLinearPowAlgEquiv`) and ruling out any
   `F`-algebra isomorphism with `Fin n → F`
   (`Papers.arxiv_2210_03401.not_nonempty_harrisonCenter_sumPlusLinearPow_algEquiv_pi`).
4. **Non-vacuity and hypothesis-sharpness witnesses over `ℚ`**:
   joint non-vacuity at `(n, d) = (2, 4)`, failure of scalar rigidity at the exceptional pair
   `(n, d) = (2, 3)`
   (`Papers.arxiv_2210_03401.exists_nonscalar_mem_harrisonCenter_sumPlusLinearPow_fin_two`),
   and failure of scalar rigidity when a coordinate of `a` vanishes at `(n, d) = (3, 3)`.

## Main declarations

- `Papers.arxiv_2210_03401.sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.sumPlusLinearPow_def`,
  `Papers.arxiv_2210_03401.eval_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.isHomogeneous_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.pderiv_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.isNondegenerateForm_sumPlusLinearPow`
- `Papers.arxiv_2210_03401.hessian_pderiv_sumPlusLinearPow_diag`,
  `Papers.arxiv_2210_03401.hessian_pderiv_sumPlusLinearPow_offDiag`,
  `Papers.arxiv_2210_03401.hessian_pderiv_sumPlusLinearPow_mul_map_C_apply`,
  `Papers.arxiv_2210_03401.diagonal_single_mem_harrisonCenter_sumPlusLinearPow_of_eq_zero`,
  `Papers.arxiv_2210_03401.linearSubst_diagonal_single_sumPlusLinearPow_of_eq_zero`
- `Papers.arxiv_2210_03401.linear_relation_of_mem_harrisonCenter_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.offDiag_eq_zero_of_mem_harrisonCenter_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.diag_eq_of_mem_harrisonCenter_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.exists_eq_algebraMap_of_mem_harrisonCenter_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.mem_harrisonCenter_sumPlusLinearPow_iff`,
  `Papers.arxiv_2210_03401.harrisonCenterSumPlusLinearPowAlgEquiv`,
  `Papers.arxiv_2210_03401.harrisonCenterSumPlusLinearPowAlgEquiv_apply`,
  `Papers.arxiv_2210_03401.coe_harrisonCenterSumPlusLinearPowAlgEquiv_symm_apply`,
  `Papers.arxiv_2210_03401.not_nonempty_harrisonCenter_sumPlusLinearPow_algEquiv_pi`
- `Papers.arxiv_2210_03401.exists_sumPlusLinearPow_rigidity_witness_fin_two_quartic`,
  `Papers.arxiv_2210_03401.exists_nonscalar_mem_harrisonCenter_sumPlusLinearPow_fin_two`,
  `Papers.arxiv_2210_03401.exists_nonscalar_mem_harrisonCenter_sumPlusLinearPow_of_zero_coeff`

## Source correspondence

`main.tex` (`arXiv:2210.03401v1`, Section 3):
- `\label{mt2}` (Hessian computation, `a_k = 0` summand splitting, and Harrison-center rigidity):
  `Papers.arxiv_2210_03401.sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.isHomogeneous_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.hessian_pderiv_sumPlusLinearPow_diag`,
  `Papers.arxiv_2210_03401.hessian_pderiv_sumPlusLinearPow_offDiag`,
  `Papers.arxiv_2210_03401.diagonal_single_mem_harrisonCenter_sumPlusLinearPow_of_eq_zero`,
  `Papers.arxiv_2210_03401.linearSubst_diagonal_single_sumPlusLinearPow_of_eq_zero`,
  `Papers.arxiv_2210_03401.linear_relation_of_mem_harrisonCenter_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.offDiag_eq_zero_of_mem_harrisonCenter_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.diag_eq_of_mem_harrisonCenter_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.exists_eq_algebraMap_of_mem_harrisonCenter_sumPlusLinearPow`,
  `Papers.arxiv_2210_03401.harrisonCenterSumPlusLinearPowAlgEquiv`,
  `Papers.arxiv_2210_03401.not_nonempty_harrisonCenter_sumPlusLinearPow_algEquiv_pi`.
- Remark following `\label{mt2}` (failure of the center-rigidity argument at `(n, d) = (2, 3)`):
  `Papers.arxiv_2210_03401.exists_nonscalar_mem_harrisonCenter_sumPlusLinearPow_fin_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_03401

open HarrisonCenter MvPolynomial
open scoped Matrix

private lemma natCast_ne_zero_of_ringChar {k : Type*} [Field k] {d m : ℕ}
    (hchar : ringChar k = 0 ∨ d < ringChar k) (hm₁ : 1 ≤ m) (hmd : m ≤ d) : (m : k) ≠ 0 := by
  intro hm0
  have hdvd : ringChar k ∣ m := (CharP.cast_eq_zero_iff k (ringChar k) m).mp hm0
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd; omega
  · have hle : ringChar k ≤ m := Nat.le_of_dvd (by omega) hdvd; omega

/-! ### 1. Definition, Homogeneity, First Partial Derivatives, and Nondegeneracy -/

section SumPlusLinearPowSemiring

variable {F : Type*} [CommSemiring F] {n : ℕ}

/-- The `(n + 1)`-power form `(∑ i : Fin n, X i ^ d) + linearForm a ^ d` in `n` variables of
degree `d` associated to a coefficient vector `a : Fin n → F`. -/
noncomputable def sumPlusLinearPow (d : ℕ) (a : Fin n → F) : MvPolynomial (Fin n) F :=
  (∑ i : Fin n, X i ^ d) + linearForm a ^ d

/-- Definitional expansion of `Papers.arxiv_2210_03401.sumPlusLinearPow`. -/
theorem sumPlusLinearPow_def (d : ℕ) (a : Fin n → F) :
    sumPlusLinearPow d a = (∑ i : Fin n, X i ^ d) + linearForm a ^ d := by
  unfold sumPlusLinearPow
  rfl

/-- Evaluating `sumPlusLinearPow d a` at `x : Fin n → F` yields
`(∑ i, x i ^ d) + (∑ i, a i * x i) ^ d`. -/
@[simp, grind =]
theorem eval_sumPlusLinearPow (d : ℕ) (a x : Fin n → F) :
    eval x (sumPlusLinearPow d a) =
      (∑ i : Fin n, x i ^ d) + (∑ i : Fin n, a i * x i) ^ d := by
  simp [sumPlusLinearPow_def, eval_linearForm]

/-- For every degree `d` and coefficient vector `a : Fin n → F`, `sumPlusLinearPow d a` is
homogeneous of degree `d`. -/
theorem isHomogeneous_sumPlusLinearPow (d : ℕ) (a : Fin n → F) :
    (sumPlusLinearPow d a).IsHomogeneous d := by
  rw [sumPlusLinearPow_def]
  refine (IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i d).add ?_
  simpa only [one_mul] using (isHomogeneous_linearForm a).pow d

/-- First formal partial derivative of `sumPlusLinearPow d a` (`1 ≤ d`) with respect to `X i`:
`pderiv i (sumPlusLinearPow d a) = C (d : F) * (X i ^ (d - 1) + C (a i) * linearForm a ^ (d - 1))`.
-/
theorem pderiv_sumPlusLinearPow {d : ℕ} (hd : 1 ≤ d) (a : Fin n → F) (i : Fin n) :
    pderiv i (sumPlusLinearPow d a) =
      C (d : F) * (X i ^ (d - 1) + C (a i) * linearForm a ^ (d - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [sumPlusLinearPow_def, map_add, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, pderiv_linearForm_pow, Nat.add_sub_cancel,
      ← C_eq_natCast]
    ring
  · intro k _ hki
    rw [pderiv_pow, pderiv_X_of_ne hki, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- When `a i₀ = 0` and `1 ≤ d`, substituting along `Matrix.diagonal (Pi.single i₀ 1)` projects
`sumPlusLinearPow d a` onto the isolated summand `X i₀ ^ d`. -/
theorem linearSubst_diagonal_single_sumPlusLinearPow_of_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {a : Fin n → F} {i₀ : Fin n} (ha₀ : a i₀ = 0) :
    linearSubst (Matrix.diagonal (Pi.single i₀ (1 : F))) (sumPlusLinearPow d a) =
      X i₀ ^ d := by
  have hvec : a ᵥ* Matrix.diagonal (Pi.single i₀ (1 : F)) = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.diagonal_apply_eq]
      by_cases hj : j = i₀
      · subst hj
        rw [ha₀, zero_mul]
      · rw [Pi.single_eq_of_ne hj, mul_zero]
    · intro k _ hkj
      rw [Matrix.diagonal_apply_ne _ hkj, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [sumPlusLinearPow_def, map_add, map_sum, map_pow, linearSubst_apply_linearForm, hvec,
    linearForm_zero, zero_pow (by omega : d ≠ 0), add_zero, Finset.sum_eq_single i₀]
  · rw [map_pow, linearSubst_diagonal, rescale_X, Pi.single_eq_same, map_one, one_mul]
  · intro k _ hki
    rw [map_pow, linearSubst_diagonal, rescale_X, Pi.single_eq_of_ne hki, map_zero, zero_mul,
      zero_pow (by omega : d ≠ 0)]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

end SumPlusLinearPowSemiring

section Nondegeneracy

/-- Over a field `F`, when `1 < n`, `2 < d`, `ringChar F = 0 ∨ d < ringChar F`, and every `a k ≠ 0`,
`sumPlusLinearPow d a` is nondegenerate (`IsNondegenerateForm`). -/
theorem isNondegenerateForm_sumPlusLinearPow {F : Type*} [Field F] {n d : ℕ} (hn : 1 < n)
    (hd : 2 < d) (hchar : ringChar F = 0 ∨ d < ringChar F) {a : Fin n → F}
    (ha : ∀ k : Fin n, a k ≠ 0) :
    (sumPlusLinearPow d a).IsNondegenerateForm := by
  rw [isNondegenerateForm_iff_linearIndependent_pderiv hchar (isHomogeneous_sumPlusLinearPow d a),
    Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hm2_ne : ((m + 2 : ℕ) : F) ≠ 0 := natCast_ne_zero_of_ringChar hchar (by omega) le_rfl
  have hm1_ne : ((m + 1 : ℕ) : F) ≠ 0 := natCast_ne_zero_of_ringChar hchar (by omega) (by omega)
  have hsum :
      (∑ k : Fin n, C (c k) * X k ^ (m + 1)) +
        C (∑ k : Fin n, c k * a k) * linearForm a ^ (m + 1) = 0 := by
    have hmul := congrArg (C (((m + 2 : ℕ) : F)⁻¹) * ·) hc
    rw [mul_zero, Finset.mul_sum] at hmul
    refine Eq.trans ?_ hmul
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_C_mul, pderiv_sumPlusLinearPow (by omega) a k,
      show m + 2 - 1 = m + 1 from rfl, map_mul]
    have hinv :
        (C (((m + 2 : ℕ) : F)⁻¹) : MvPolynomial (Fin n) F) * C ((m + 2 : ℕ) : F) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hm2_ne, map_one]
    calc C (c k) * X k ^ (m + 1) + C (c k) * C (a k) * linearForm a ^ (m + 1)
        = (C (((m + 2 : ℕ) : F)⁻¹) * C ((m + 2 : ℕ) : F)) *
            (C (c k) * (X k ^ (m + 1) + C (a k) * linearForm a ^ (m + 1))) := by
              rw [hinv, one_mul]
              ring
      _ = C (((m + 2 : ℕ) : F)⁻¹) *
            (C (c k) * (C ((m + 2 : ℕ) : F) *
              (X k ^ (m + 1) + C (a k) * linearForm a ^ (m + 1)))) := by ring
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hlam : ∑ k : Fin n, c k * a k = 0 := by
    have hpd := congrArg (pderiv i₀) hsum
    rw [map_add, map_zero, map_sum, Finset.sum_eq_single i₀] at hpd
    · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel,
        pderiv_C_mul, pderiv_linearForm_pow, ← C_eq_natCast] at hpd
      let e₁ : Fin n → F := Pi.single i₁ (1 : F)
      have hev := congrArg (eval e₁) hpd
      have he₁_i₀ : e₁ i₀ = 0 := Pi.single_eq_of_ne hi₀₁ (1 : F)
      rw [map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_zero,
        eval_C, eval_C, eval_C, eval_C, eval_X, eval_linearForm,
        he₁_i₀, zero_pow (by omega : m ≠ 0), mul_zero, mul_zero, zero_add] at hev
      have hlin : ∑ k : Fin n, a k * e₁ k = a i₁ := by
        rw [Finset.sum_eq_single i₁]
        · simp [e₁]
        · intro k _ hki₁
          simp [e₁, Pi.single_eq_of_ne hki₁]
        · intro hi₁
          exact False.elim (hi₁ (Finset.mem_univ i₁))
      rw [hlin] at hev
      exact (mul_eq_zero.mp hev).resolve_right
        (mul_ne_zero (mul_ne_zero hm1_ne (ha i₀)) (pow_ne_zero m (ha i₁)))
    · intro k _ hki₀
      rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hki₀, mul_zero, mul_zero]
    · intro hi₀_mem
      exact False.elim (hi₀_mem (Finset.mem_univ i₀))
  rw [hlam, map_zero, zero_mul, add_zero] at hsum
  intro j
  let ej : Fin n → F := Pi.single j (1 : F)
  have hev := congrArg (eval ej) hsum
  dsimp only [ej] at hev
  rw [map_sum, map_zero, Finset.sum_eq_single j] at hev
  · simpa using hev
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj, zero_pow (by omega : m + 1 ≠ 0)]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

end Nondegeneracy

/-! ### 2. Explicit Hessian Entries and Coordinate-Projector Idempotent -/

section HessianEntries

variable {F : Type*} [CommRing F] {n d : ℕ}

/-- Diagonal `(i, i)` entry of the Hessian of `sumPlusLinearPow d a` for `2 ≤ d`:
`C (d * (d - 1)) * (X i ^ (d - 2) + C (a i ^ 2) * linearForm a ^ (d - 2))`. -/
theorem hessian_pderiv_sumPlusLinearPow_diag (hd : 2 ≤ d) (a : Fin n → F) (i : Fin n) :
    TauCeti.hessian pderiv (sumPlusLinearPow d a) i i =
      C ((d * (d - 1) : ℕ) : F) *
        (X i ^ (d - 2) + C (a i ^ 2) * linearForm a ^ (d - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [TauCeti.hessian_apply, pderiv_sumPlusLinearPow (by omega) a i,
    show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl,
    pderiv_C_mul, map_add, pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel,
    ← C_eq_natCast, pderiv_C_mul, pderiv_linearForm_pow, Nat.cast_mul, map_mul, pow_two, map_mul]
  ring

/-- Off-diagonal `(i, j)` entry (`i ≠ j`) of the Hessian of `sumPlusLinearPow d a` for `2 ≤ d`:
`C (d * (d - 1)) * C (a i * a j) * linearForm a ^ (d - 2)`. -/
theorem hessian_pderiv_sumPlusLinearPow_offDiag (hd : 2 ≤ d) (a : Fin n → F) {i j : Fin n}
    (hij : i ≠ j) :
    TauCeti.hessian pderiv (sumPlusLinearPow d a) i j =
      C ((d * (d - 1) : ℕ) : F) * C (a i * a j) * linearForm a ^ (d - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [TauCeti.hessian_apply, pderiv_sumPlusLinearPow (by omega) a j,
    show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl,
    pderiv_C_mul, map_add, pderiv_pow, pderiv_X_of_ne (Ne.symm hij), mul_zero, zero_add,
    pderiv_C_mul, pderiv_linearForm_pow, Nat.cast_mul, map_mul, map_mul]
  ring

/-- Explicit `(i, j)` entry of `TauCeti.hessian pderiv (sumPlusLinearPow d a) * A.map C` for any
`n × n` matrix `A` when `2 ≤ d`. -/
theorem hessian_pderiv_sumPlusLinearPow_mul_map_C_apply (hd : 2 ≤ d) (a : Fin n → F)
    (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (TauCeti.hessian pderiv (sumPlusLinearPow d a) *
        A.map (C : F →+* MvPolynomial (Fin n) F)) i j =
      C ((d * (d - 1) : ℕ) : F) *
        (C (A i j) * X i ^ (d - 2) +
          C (a i * ∑ k : Fin n, a k * A k j) * linearForm a ^ (d - 2)) := by
  rw [Matrix.mul_apply]
  have hterm (k : Fin n) :
      TauCeti.hessian pderiv (sumPlusLinearPow d a) i k *
          (A.map (C : F →+* MvPolynomial (Fin n) F)) k j =
        (if k = i then C ((d * (d - 1) : ℕ) : F) * (C (A i j) * X i ^ (d - 2)) else 0) +
          C ((d * (d - 1) : ℕ) : F) *
            (C (a i * (a k * A k j)) * linearForm a ^ (d - 2)) := by
    rw [Matrix.map_apply]
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl, hessian_pderiv_sumPlusLinearPow_diag hd a k, pow_two, map_mul,
        map_mul, map_mul]
      ring
    · rw [ite_eq_right hki, zero_add, hessian_pderiv_sumPlusLinearPow_offDiag hd a (Ne.symm hki),
        map_mul, map_mul, map_mul]
      ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hfirst :
      (∑ k : Fin n,
        if k = i then C ((d * (d - 1) : ℕ) : F) * (C (A i j) * X i ^ (d - 2)) else 0) =
        C ((d * (d - 1) : ℕ) : F) * (C (A i j) * X i ^ (d - 2)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      exact ite_eq_right hki
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hsecond :
      (∑ k : Fin n,
        C ((d * (d - 1) : ℕ) : F) * (C (a i * (a k * A k j)) * linearForm a ^ (d - 2))) =
        C ((d * (d - 1) : ℕ) : F) *
          (C (a i * ∑ k : Fin n, a k * A k j) * linearForm a ^ (d - 2)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [hfirst, hsecond, ← mul_add]

/-- When `a i₀ = 0` (`3 ≤ d`, `d!` a unit in `F`), the coordinate projector
`Matrix.diagonal (Pi.single i₀ 1)` lies in the Harrison center of `sumPlusLinearPow d a`. -/
theorem diagonal_single_mem_harrisonCenter_sumPlusLinearPow_of_eq_zero (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : F)) {a : Fin n → F} {i₀ : Fin n} (ha₀ : a i₀ = 0) :
    Matrix.diagonal (Pi.single i₀ (1 : F)) ∈
      harrisonCenter hd hu (isHomogeneous_sumPlusLinearPow d a) := by
  rw [mem_harrisonCenter_iff]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.diagonal_transpose, Matrix.diagonal_map (map_zero C), Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    exact mul_comm _ _
  · by_cases hi : i = i₀
    · subst hi
      have hj : j ≠ i := Ne.symm hij
      rw [Pi.single_eq_of_ne hj, Pi.single_eq_same, map_zero, mul_zero, map_one, one_mul,
        hessian_pderiv_sumPlusLinearPow_offDiag (by omega) a hij, ha₀, zero_mul, map_zero,
        mul_zero, zero_mul]
    · rw [Pi.single_eq_of_ne hi, map_zero, zero_mul]
      by_cases hj : j = i₀
      · subst hj
        rw [Pi.single_eq_same, map_one, mul_one,
          hessian_pderiv_sumPlusLinearPow_offDiag (by omega) a hij, ha₀, mul_zero, map_zero,
          mul_zero, zero_mul]
      · rw [Pi.single_eq_of_ne hj, map_zero, mul_zero]

end HessianEntries

/-! ### 3. Scalar Rigidity of the Harrison Center when `(n, d) ≠ (2, 3)` -/

section ScalarRigidity

variable {F : Type*} [Field F] {n d : ℕ}

/-- For any matrix `A` in the Harrison center of `sumPlusLinearPow d a` (`2 < d`,
`ringChar F = 0 ∨ d < ringChar F`) and any `i, j : Fin n`, comparing the `(i, j)` and `(j, i)`
entries of `H * A.map C` and cancelling `d * (d - 1) ≠ 0` yields a linear relation among
`X i ^ (d - 2)`, `X j ^ (d - 2)`, and `linearForm a ^ (d - 2)`. -/
theorem linear_relation_of_mem_harrisonCenter_sumPlusLinearPow (hd : 2 < d)
    (hchar : ringChar F = 0 ∨ d < ringChar F) (a : Fin n → F) {A : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sumPlusLinearPow d a))
    (i j : Fin n) :
    C (A i j) * X i ^ (d - 2) + C (-A j i) * X j ^ (d - 2) +
      C (a i * ∑ k : Fin n, a k * A k j - a j * ∑ k : Fin n, a k * A k i) *
        linearForm a ^ (d - 2) = 0 := by
  let H := TauCeti.hessian pderiv (sumPlusLinearPow d a)
  let AC : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F) :=
    A.map (C : F →+* MvPolynomial (Fin n) F)
  have hA' : H * AC = A.transpose.map C * H := by
    rwa [mem_harrisonCenter_iff] at hA
  have htr : (H * AC)ᵀ = H * AC := by
    rw [Matrix.transpose_mul, transpose_hessian_pderiv]
    exact hA'.symm
  have hsymm : (H * AC) i j = (H * AC) j i := by
    conv_rhs => rw [← htr]
    rfl
  rw [hessian_pderiv_sumPlusLinearPow_mul_map_C_apply (by omega) a A i j,
    hessian_pderiv_sumPlusLinearPow_mul_map_C_apply (by omega) a A j i] at hsymm
  have hd0 : (d : F) ≠ 0 := natCast_ne_zero_of_ringChar hchar (by omega) le_rfl
  have hd1 : ((d - 1 : ℕ) : F) ≠ 0 := natCast_ne_zero_of_ringChar hchar (by omega) (by omega)
  have hdd1 : ((d * (d - 1) : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hd0 hd1
  have hcancel := congrArg (C (((d * (d - 1) : ℕ) : F)⁻¹) * ·) hsymm
  rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdd1, map_one, one_mul,
    one_mul] at hcancel
  have hsub := sub_eq_zero.mpr hcancel
  rw [map_neg, map_sub]
  calc C (A i j) * X i ^ (d - 2) + -C (A j i) * X j ^ (d - 2) +
        (C (a i * ∑ k : Fin n, a k * A k j) - C (a j * ∑ k : Fin n, a k * A k i)) *
          linearForm a ^ (d - 2)
      = (C (A i j) * X i ^ (d - 2) +
          C (a i * ∑ k : Fin n, a k * A k j) * linearForm a ^ (d - 2)) -
        (C (A j i) * X j ^ (d - 2) +
          C (a j * ∑ k : Fin n, a k * A k i) * linearForm a ^ (d - 2)) := by ring
    _ = 0 := hsub

/-- When `1 < n`, `2 < d`, `(n, d) ≠ (2, 3)`, `ringChar F = 0 ∨ d < ringChar F`, and every
`a k ≠ 0`, every matrix `A` in the Harrison center of `sumPlusLinearPow d a` has vanishing
off-diagonal entries (`A i j = 0` for `i ≠ j`). -/
theorem offDiag_eq_zero_of_mem_harrisonCenter_sumPlusLinearPow (hn : 1 < n) (hd : 2 < d)
    (hnd : (n, d) ≠ (2, 3)) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {a : Fin n → F} (ha : ∀ k : Fin n, a k ≠ 0) {A : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sumPlusLinearPow d a))
    ⦃i j : Fin n⦄ (hij : i ≠ j) :
    A i j = 0 := by
  have hli := linearIndependent_pow_sub_two_of_ne_two_three hn hd hnd hchar ha hij
  let c : Fin 3 → F :=
    ![A i j, -A j i, a i * ∑ k : Fin n, a k * A k j - a j * ∑ k : Fin n, a k * A k i]
  have hcomb : ∑ t : Fin 3,
      c t • ![(X i : MvPolynomial (Fin n) F) ^ (d - 2), X j ^ (d - 2),
        linearForm a ^ (d - 2)] t = 0 := by
    simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_C_mul, c,
      add_assoc] using linear_relation_of_mem_harrisonCenter_sumPlusLinearPow hd hchar a hA i j
  exact Fintype.linearIndependent_iff.mp hli c hcomb 0

/-- When `1 < n`, `2 < d`, `(n, d) ≠ (2, 3)`, `ringChar F = 0 ∨ d < ringChar F`, and every
`a k ≠ 0`, every matrix `A` in the Harrison center of `sumPlusLinearPow d a` has equal diagonal
entries (`A i i = A j j` for all `i, j`). -/
theorem diag_eq_of_mem_harrisonCenter_sumPlusLinearPow (hn : 1 < n) (hd : 2 < d)
    (hnd : (n, d) ≠ (2, 3)) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {a : Fin n → F} (ha : ∀ k : Fin n, a k ≠ 0) {A : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sumPlusLinearPow d a))
    (i j : Fin n) :
    A i i = A j j := by
  by_cases hij : i = j
  · subst hij
    rfl
  · have hli := linearIndependent_pow_sub_two_of_ne_two_three hn hd hnd hchar ha hij
    let c : Fin 3 → F :=
      ![A i j, -A j i, a i * ∑ k : Fin n, a k * A k j - a j * ∑ k : Fin n, a k * A k i]
    have hcomb : ∑ t : Fin 3,
        c t • ![(X i : MvPolynomial (Fin n) F) ^ (d - 2), X j ^ (d - 2),
          linearForm a ^ (d - 2)] t = 0 := by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_C_mul, c,
        add_assoc] using linear_relation_of_mem_harrisonCenter_sumPlusLinearPow hd hchar a hA i j
    have hc2 : a i * ∑ k : Fin n, a k * A k j - a j * ∑ k : Fin n, a k * A k i = 0 :=
      Fintype.linearIndependent_iff.mp hli c hcomb 2
    have hcol (l : Fin n) : ∑ k : Fin n, a k * A k l = a l * A l l := by
      rw [Finset.sum_eq_single l]
      · intro k _ hkl
        rw [offDiag_eq_zero_of_mem_harrisonCenter_sumPlusLinearPow hn hd hnd hchar ha hA hkl,
          mul_zero]
      · intro hl
        exact False.elim (hl (Finset.mem_univ l))
    rw [hcol j, hcol i] at hc2
    have hprod : (a i * a j) * (A j j - A i i) = 0 := by
      linear_combination hc2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (ha i) (ha j)))).symm

/-- When `1 < n`, `2 < d`, `(n, d) ≠ (2, 3)`, `ringChar F = 0 ∨ d < ringChar F`, and every
`a k ≠ 0`, every matrix `A` in the Harrison center of `sumPlusLinearPow d a` is a scalar matrix
`algebraMap F (Matrix (Fin n) (Fin n) F) c`. -/
theorem exists_eq_algebraMap_of_mem_harrisonCenter_sumPlusLinearPow (hn : 1 < n) (hd : 2 < d)
    (hnd : (n, d) ≠ (2, 3)) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {a : Fin n → F} (ha : ∀ k : Fin n, a k ≠ 0) {A : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sumPlusLinearPow d a)) :
    ∃ c : F, A = algebraMap F (Matrix (Fin n) (Fin n) F) c := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨A i₀ i₀, Matrix.ext fun i j ↦ ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    exact diag_eq_of_mem_harrisonCenter_sumPlusLinearPow hn hd hnd hchar ha hA i i₀
  · simp only [hij, ↓reduceIte, mul_zero]
    exact offDiag_eq_zero_of_mem_harrisonCenter_sumPlusLinearPow hn hd hnd hchar ha hA hij

/-- Characterization of the Harrison center of `sumPlusLinearPow d a` when `1 < n`, `2 < d`,
`(n, d) ≠ (2, 3)`, `ringChar F = 0 ∨ d < ringChar F`, and `∀ k, a k ≠ 0`: a matrix belongs to
`harrisonCenter` if and only if it lies in the image of `algebraMap F (Matrix (Fin n) (Fin n) F)`.
-/
theorem mem_harrisonCenter_sumPlusLinearPow_iff (hn : 1 < n) (hd : 2 < d)
    (hnd : (n, d) ≠ (2, 3)) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {a : Fin n → F} (ha : ∀ k : Fin n, a k ≠ 0) {A : Matrix (Fin n) (Fin n) F} :
    A ∈ harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sumPlusLinearPow d a) ↔
      ∃ c : F, A = algebraMap F (Matrix (Fin n) (Fin n) F) c :=
  ⟨exists_eq_algebraMap_of_mem_harrisonCenter_sumPlusLinearPow hn hd hnd hchar ha,
    by rintro ⟨c, rfl⟩; exact Subalgebra.algebraMap_mem _ c⟩

/-- Explicit `F`-algebra isomorphism `Z(sumPlusLinearPow d a) ≃ₐ[F] F` when `1 < n`, `2 < d`,
`(n, d) ≠ (2, 3)`, `ringChar F = 0 ∨ d < ringChar F`, and `∀ k, a k ≠ 0`, sending `M` to its
`(0, 0)` matrix entry with inverse `Algebra.ofId F _`. -/
noncomputable def harrisonCenterSumPlusLinearPowAlgEquiv (hn : 1 < n) (hd : 2 < d)
    (hnd : (n, d) ≠ (2, 3)) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {a : Fin n → F} (ha : ∀ k : Fin n, a k ≠ 0) :
    harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sumPlusLinearPow d a) ≃ₐ[F] F where
  toFun M := M.1 ⟨0, by omega⟩ ⟨0, by omega⟩
  invFun c := Algebra.ofId F _ c
  left_inv M := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (algebraMap F (Matrix (Fin n) (Fin n) F) (M.1 ⟨0, by omega⟩ ⟨0, by omega⟩)) i j =
      M.1 i j
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      exact (diag_eq_of_mem_harrisonCenter_sumPlusLinearPow hn hd hnd hchar ha M.2 i
        ⟨0, by omega⟩).symm
    · simp only [hij, ↓reduceIte, mul_zero]
      exact (offDiag_eq_zero_of_mem_harrisonCenter_sumPlusLinearPow hn hd hnd hchar ha M.2
        hij).symm
  right_inv c := by
    change (algebraMap F (Matrix (Fin n) (Fin n) F) c) ⟨0, by omega⟩ ⟨0, by omega⟩ = c
    simp [Algebra.algebraMap_eq_smul_one]
  map_mul' M₁ M₂ := by
    let i₀ : Fin n := ⟨0, by omega⟩
    change (M₁.1 * M₂.1) i₀ i₀ = M₁.1 i₀ i₀ * M₂.1 i₀ i₀
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · intro k _ hki₀
      rw [offDiag_eq_zero_of_mem_harrisonCenter_sumPlusLinearPow hn hd hnd hchar ha M₁.2
        (Ne.symm hki₀), zero_mul]
    · intro hi₀
      exact False.elim (hi₀ (Finset.mem_univ i₀))
  map_add' _ _ := rfl
  commutes' c := by
    change (algebraMap F (Matrix (Fin n) (Fin n) F) c) ⟨0, by omega⟩ ⟨0, by omega⟩ = c
    simp [Algebra.algebraMap_eq_smul_one]

/-- Forward evaluation of `Papers.arxiv_2210_03401.harrisonCenterSumPlusLinearPowAlgEquiv`
extracts the `(0, 0)` matrix entry. -/
@[simp, grind =]
theorem harrisonCenterSumPlusLinearPowAlgEquiv_apply (hn : 1 < n) (hd : 2 < d)
    (hnd : (n, d) ≠ (2, 3)) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {a : Fin n → F} (ha : ∀ k : Fin n, a k ≠ 0)
    (M : harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sumPlusLinearPow d a)) :
    harrisonCenterSumPlusLinearPowAlgEquiv hn hd hnd hchar ha M =
      M.1 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  unfold harrisonCenterSumPlusLinearPowAlgEquiv
  rfl

/-- Underlying matrix of the inverse of
`Papers.arxiv_2210_03401.harrisonCenterSumPlusLinearPowAlgEquiv`. -/
@[simp, grind =]
theorem coe_harrisonCenterSumPlusLinearPowAlgEquiv_symm_apply (hn : 1 < n) (hd : 2 < d)
    (hnd : (n, d) ≠ (2, 3)) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {a : Fin n → F} (ha : ∀ k : Fin n, a k ≠ 0) (c : F) :
    (((harrisonCenterSumPlusLinearPowAlgEquiv hn hd hnd hchar ha).symm c :
      harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
        (isHomogeneous_sumPlusLinearPow d a)) : Matrix (Fin n) (Fin n) F) =
      algebraMap F (Matrix (Fin n) (Fin n) F) c := by
  unfold harrisonCenterSumPlusLinearPowAlgEquiv
  rfl

/-- When `1 < n`, `2 < d`, `(n, d) ≠ (2, 3)`, `ringChar F = 0 ∨ d < ringChar F`, and every
`a k ≠ 0`, the Harrison center of `sumPlusLinearPow d a` is not `F`-algebra isomorphic to the
product algebra `Fin n → F`. -/
theorem not_nonempty_harrisonCenter_sumPlusLinearPow_algEquiv_pi (hn : 1 < n) (hd : 2 < d)
    (hnd : (n, d) ≠ (2, 3)) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {a : Fin n → F} (ha : ∀ k : Fin n, a k ≠ 0) :
    ¬ Nonempty
      (harrisonCenter (by omega : 3 ≤ d) (isUnit_factorial_iff_ringChar.mpr hchar)
        (isHomogeneous_sumPlusLinearPow d a) ≃ₐ[F] (Fin n → F)) := by
  rintro ⟨e⟩
  let linEquiv : F ≃ₗ[F] (Fin n → F) :=
    ((harrisonCenterSumPlusLinearPowAlgEquiv hn hd hnd hchar ha).symm.trans e).toLinearEquiv
  have hdim : Module.finrank F F = Module.finrank F (Fin n → F) := linEquiv.finrank_eq
  rw [Module.finrank_self, Module.finrank_fin_fun] at hdim
  omega

end ScalarRigidity

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses over `ℚ` -/

section Witnesses

/-- **Joint non-vacuity witness** at `(n, d) = (2, 4)` over `ℚ`: for `a = (1, 1)`,
`sumPlusLinearPow 4 a = X 0 ^ 4 + X 1 ^ 4 + (X 0 + X 1) ^ 4` is nondegenerate, its Harrison center
is `ℚ`-algebra isomorphic to `ℚ`, and it admits no `ℚ`-algebra isomorphism with `Fin 2 → ℚ`. -/
theorem exists_sumPlusLinearPow_rigidity_witness_fin_two_quartic :
    let a : Fin 2 → ℚ := fun _ ↦ 1
    let hchar : ringChar ℚ = 0 ∨ 4 < ringChar ℚ := Or.inl ringChar.eq_zero
    let hg := isHomogeneous_sumPlusLinearPow 4 a
    (sumPlusLinearPow 4 a).IsNondegenerateForm ∧
      Nonempty
        (harrisonCenter (by decide : 3 ≤ 4) (isUnit_factorial_iff_ringChar.mpr hchar) hg ≃ₐ[ℚ]
          ℚ) ∧
      ¬ Nonempty
        (harrisonCenter (by decide : 3 ≤ 4) (isUnit_factorial_iff_ringChar.mpr hchar) hg ≃ₐ[ℚ]
          (Fin 2 → ℚ)) := by
  intro a hchar hg
  have ha : ∀ k : Fin 2, a k ≠ 0 := fun _ ↦ one_ne_zero
  have hnd : ((2 : ℕ), (4 : ℕ)) ≠ (2, 3) := fun h ↦
    absurd (congrArg Prod.snd h) (by decide)
  exact ⟨isNondegenerateForm_sumPlusLinearPow (by decide) (by decide) hchar ha,
    ⟨harrisonCenterSumPlusLinearPowAlgEquiv (by decide) (by decide) hnd hchar ha⟩,
    not_nonempty_harrisonCenter_sumPlusLinearPow_algEquiv_pi (by decide) (by decide) hnd hchar ha⟩

/-- **Sharpness of `(n, d) ≠ (2, 3)`**: for `(n, d) = (2, 3)` and `a = (1, 1)` over `ℚ`,
`sumPlusLinearPow 3 a = X 0 ^ 3 + X 1 ^ 3 + (X 0 + X 1) ^ 3` is nondegenerate and satisfies
`1 < n`, `2 < d`, `ringChar ℚ = 0`, and `∀ k, a k ≠ 0`, yet its Harrison center contains a matrix
with nonzero off-diagonal entries and distinct diagonal entries. -/
theorem exists_nonscalar_mem_harrisonCenter_sumPlusLinearPow_fin_two :
    let a : Fin 2 → ℚ := fun _ ↦ 1
    let hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
    let hg := isHomogeneous_sumPlusLinearPow 3 a
    (sumPlusLinearPow 3 a).IsNondegenerateForm ∧
      ∃ A ∈ harrisonCenter (by decide : 3 ≤ 3) (isUnit_factorial_iff_ringChar.mpr hchar) hg,
        A 0 1 ≠ 0 ∧ A 0 0 ≠ A 1 1 ∧ ¬ ∃ c : ℚ, A = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) c := by
  intro a hchar hg
  have ha : ∀ k : Fin 2, a k ≠ 0 := fun _ ↦ one_ne_zero
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 3)
  have hA : A ∈ harrisonCenter (by decide : 3 ≤ 3)
      (isUnit_factorial_iff_ringChar.mpr hchar) hg := by
    rw [mem_harrisonCenter_iff]
    let H := TauCeti.hessian pderiv (sumPlusLinearPow 3 a)
    let AC : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      A.map (C : ℚ →+* MvPolynomial (Fin 2) ℚ)
    have hsymm01 : (H * AC) 0 1 = (H * AC) 1 0 := by
      rw [hessian_pderiv_sumPlusLinearPow_mul_map_C_apply (by decide) a A 0 1,
        hessian_pderiv_sumPlusLinearPow_mul_map_C_apply (by decide) a A 1 0]
      simp only [A, a, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        one_ne_zero, Nat.reduceSub, pow_one, linearForm_def]
      have hc1 : (1 : ℚ) * (1 * -1 + 1 * 3) = 2 := by norm_num
      have hc2 : (1 : ℚ) * (1 * 0 + 1 * 1) = 1 := by norm_num
      rw [hc1, hc2, map_neg, map_one, map_ofNat]
      ring
    have hrhs : A.transpose.map (C : ℚ →+* MvPolynomial (Fin 2) ℚ) * H = (H * AC)ᵀ := by
      rw [Matrix.transpose_mul, transpose_hessian_pderiv]
      rfl
    change H * AC = A.transpose.map (C : ℚ →+* MvPolynomial (Fin 2) ℚ) * H
    rw [hrhs]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j
    · rfl
    · exact hsymm01
    · exact hsymm01.symm
    · rfl
  have h01 : A 0 1 ≠ 0 := by
    simp [A]
  have hdiag : A 0 0 ≠ A 1 1 := by
    simp [A]
  have hnot_scalar : ¬ ∃ c : ℚ, A = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) c := by
    rintro ⟨c, hc⟩
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) hc
    simp [A, Algebra.algebraMap_eq_smul_one] at h1
  exact ⟨isNondegenerateForm_sumPlusLinearPow (by decide) (by decide) hchar ha,
    A, hA, h01, hdiag, hnot_scalar⟩

/-- **Sharpness of `∀ k, a k ≠ 0`**: for `(n, d) = (3, 3) ≠ (2, 3)` over `ℚ` and `a = ![0, 1, 1]`,
the coordinate projector `Matrix.diagonal (Pi.single 0 1)` is a non-scalar idempotent in the
Harrison center of `sumPlusLinearPow 3 a` that projects `sumPlusLinearPow 3 a` onto `X 0 ^ 3`. -/
theorem exists_nonscalar_mem_harrisonCenter_sumPlusLinearPow_of_zero_coeff :
    let a : Fin 3 → ℚ := ![0, 1, 1]
    let hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
    let hg := isHomogeneous_sumPlusLinearPow 3 a
    ∃ E ∈ harrisonCenter (by decide : 3 ≤ 3) (isUnit_factorial_iff_ringChar.mpr hchar) hg,
      IsIdempotentElem E ∧
        linearSubst E (sumPlusLinearPow 3 a) = X 0 ^ 3 ∧
        ¬ ∃ c : ℚ, E = algebraMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) c := by
  intro a hchar hg
  let E : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal (Pi.single 0 (1 : ℚ))
  have ha0 : a 0 = 0 := rfl
  have hE : E ∈ harrisonCenter (by decide : 3 ≤ 3)
      (isUnit_factorial_iff_ringChar.mpr hchar) hg :=
    diagonal_single_mem_harrisonCenter_sumPlusLinearPow_of_eq_zero (by decide)
      (isUnit_factorial_iff_ringChar.mpr hchar) ha0
  have hidem : IsIdempotentElem E := by
    dsimp only [E, IsIdempotentElem]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  have hproj : linearSubst E (sumPlusLinearPow 3 a) = X 0 ^ 3 :=
    linearSubst_diagonal_single_sumPlusLinearPow_of_eq_zero (by decide) ha0
  have hnot_scalar : ¬ ∃ c : ℚ, E = algebraMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) c := by
    rintro ⟨c, hc⟩
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0) hc
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 1 1) hc
    simp only [E, Matrix.diagonal_apply_eq, Pi.single_eq_same,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    simp only [E, Matrix.diagonal_apply_eq, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h11
    have h10 : (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) 1 = 0 :=
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0) (1 : ℚ)
    rw [h10] at h11
    exact one_ne_zero (h00.trans h11.symm)
  exact ⟨E, hE, hidem, hproj, hnot_scalar⟩

end Witnesses

end Papers.arxiv_2210_03401
