module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.RobbinsKernel

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Almkvist–Zeilberger Certificate and First Proof of Riordan's Recurrence

Formalizes the explicit rational kernel $K_1(x, z)$, its Almkvist–Zeilberger differential
certificate in $(\mathbb{Q}[z])\llbracket x\rrbracket$, the resulting inhomogeneous linear ODE for
$\sum_{n \ge 0} b_{1,1}(n) x^n$, the first (Almkvist–Zeilberger) proof of Riordan's five-term
recurrence for $b_{1,1}(n)$, and the real analytic integral verification of the differential
identity on $(-1, 0]$ using standard Lean axioms.

## Source correspondence
- `main.tex:387, 398, 405`: `robbinsK1Num`, `robbinsK1Den`, `robbinsKernel_one_eq`,
  `robbinsK1_az_certificate`, `robbins_b11_ode`, `integral_az_ode_K1`.
- `main.tex:143-147`: `robbins_riordan_recurrence`.
-/

public section

namespace Papers.arxiv_2211_02550

open scoped Polynomial PowerSeries

/-! ### Section 1: Explicit formula for the `s = 1` Robbins kernel -/

/-- Numerator polynomial `1 + x` of the `s = 1` Robbins kernel `K_1(x, z)` in `(ℚ[z])[x]`. -/
noncomputable def robbinsK1Num : (ℚ[X])[X] :=
  1 + Polynomial.X

theorem robbinsK1Num_def : robbinsK1Num = (1 + Polynomial.X : (ℚ[X])[X]) := by rfl

/-- Denominator polynomial `1 + (1 - z) x + z x^2` of the `s = 1` Robbins kernel `K_1(x, z)`
in `(ℚ[z])[x]`. -/
noncomputable def robbinsK1Den : (ℚ[X])[X] :=
  1 + Polynomial.C (1 - Polynomial.X) * Polynomial.X +
    Polynomial.C Polynomial.X * Polynomial.X ^ 2

theorem robbinsK1Den_def :
    robbinsK1Den =
      (1 + Polynomial.C (1 - Polynomial.X) * Polynomial.X +
        Polynomial.C Polynomial.X * Polynomial.X ^ 2 : (ℚ[X])[X]) := by rfl

private theorem robbinsTransferAuxMatrix_one_00 :
    robbinsTransferAuxMatrix 1 0 0 = 1 - Polynomial.C (Polynomial.X - 1) * Polynomial.X := by
  simp [robbinsTransferAuxMatrix_def, robbinsTransferMatrix_apply]
  ring

private theorem robbinsTransferAuxMatrix_one_01 :
    robbinsTransferAuxMatrix 1 0 1 = Polynomial.C Polynomial.X * Polynomial.X := by
  simp [robbinsTransferAuxMatrix_def, robbinsTransferMatrix_apply]

private theorem robbinsTransferAuxMatrix_one_10 :
    robbinsTransferAuxMatrix 1 1 0 = -Polynomial.X := by
  simp [robbinsTransferAuxMatrix_def, robbinsTransferMatrix_apply]

private theorem robbinsTransferAuxMatrix_one_11 :
    robbinsTransferAuxMatrix 1 1 1 = 1 := by
  simp [robbinsTransferAuxMatrix_def, robbinsTransferMatrix_apply]

private theorem robbinsKernelDen_one_eq : robbinsKernelDen 1 = robbinsK1Den := by
  rw [robbinsKernelDen_def, pow_one, Polynomial.comp_X, Matrix.det_fin_two,
    robbinsTransferAuxMatrix_one_00, robbinsTransferAuxMatrix_one_01,
    robbinsTransferAuxMatrix_one_10, robbinsTransferAuxMatrix_one_11, robbinsK1Den_def]
  simp only [map_sub, map_one, mul_one, mul_neg, sub_neg_eq_add]
  ring

private theorem robbinsKernelNum_one_eq : robbinsKernelNum 1 = robbinsK1Num := by
  rw [robbinsKernelNum_def, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, pow_one, Polynomial.comp_X]
  change (robbinsTransferAuxMatrix 1).adjugate.mulVec
      (fun j ↦ Polynomial.C (Polynomial.X ^ (1 - j.1))) 1 = robbinsK1Num
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_zero,
    Fin.val_one, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, map_one, mul_one,
    robbinsTransferAuxMatrix_one_10, robbinsTransferAuxMatrix_one_00, robbinsK1Num_def]
  simp only [neg_neg, map_sub, map_one]
  ring

/-- Constant coefficient in `x` of `robbinsK1Den` equals `1`. -/
theorem constantCoeff_robbinsK1Den :
    PowerSeries.constantCoeff robbinsK1Den.toPowerSeries = 1 := by
  rw [← robbinsKernelDen_one_eq]
  exact constantCoeff_robbinsKernelDen 1 le_rfl

/-- Explicit rational representation of the `s = 1` Robbins kernel:
`K_1(x, z) = (1 + x) / (1 + (1 - z) x + z x^2)`. -/
theorem robbinsKernel_one_eq :
    robbinsKernel 1 =
      robbinsK1Num.toPowerSeries * PowerSeries.invOfUnit robbinsK1Den.toPowerSeries 1 := by
  rw [robbinsKernel_def, robbinsKernelNum_one_eq, robbinsKernelDen_one_eq]

/-! ### Section 2: Almkvist–Zeilberger certificate and first proof of Riordan's recurrence -/

private theorem toPowerSeries_robbinsK1Num :
    robbinsK1Num.toPowerSeries = (1 + PowerSeries.X : (ℚ[X])⟦X⟧) := by
  rw [robbinsK1Num_def]
  simp

private theorem toPowerSeries_robbinsK1Den :
    robbinsK1Den.toPowerSeries =
      (1 + PowerSeries.C (1 - Polynomial.X) * PowerSeries.X +
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 : (ℚ[X])⟦X⟧) := by
  rw [robbinsK1Den_def]
  simp

private theorem derivative_toPowerSeries_robbinsK1Num :
    (d⁄dX robbinsK1Num.toPowerSeries : (ℚ[X])⟦X⟧) = 1 := by
  rw [PowerSeries.derivative_coe, robbinsK1Num_def]
  simp

private theorem derivative_toPowerSeries_robbinsK1Den :
    (d⁄dX robbinsK1Den.toPowerSeries : (ℚ[X])⟦X⟧) =
      PowerSeries.C (1 - Polynomial.X) + 2 * PowerSeries.C Polynomial.X * PowerSeries.X := by
  rw [PowerSeries.derivative_coe, robbinsK1Den_def]
  simp [Polynomial.derivative_C]
  ring

private theorem coeffDeriv_toPowerSeries_robbinsK1Den :
    PowerSeries.coeffDeriv robbinsK1Den.toPowerSeries =
      -PowerSeries.X + PowerSeries.X ^ 2 := by
  rw [toPowerSeries_robbinsK1Den, map_add, map_add, PowerSeries.coeffDeriv_one, zero_add]
  have h1 : PowerSeries.coeffDeriv (PowerSeries.C (1 - Polynomial.X : ℚ[X]) * PowerSeries.X) =
      -PowerSeries.X := by
    rw [PowerSeries.coeffDeriv_mul, PowerSeries.coeffDeriv_C, PowerSeries.coeffDeriv_X,
      mul_zero, add_zero]
    simp
  have h2 : PowerSeries.coeffDeriv (PowerSeries.C (Polynomial.X : ℚ[X]) * PowerSeries.X ^ 2) =
      PowerSeries.X ^ 2 := by
    rw [PowerSeries.coeffDeriv_mul, PowerSeries.coeffDeriv_C, PowerSeries.coeffDeriv_pow,
      PowerSeries.coeffDeriv_X, mul_zero, mul_zero, add_zero]
    simp
  rw [h1, h2]

private theorem map_C_poly_expr :
    (PowerSeries.map Polynomial.C
        ((1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) =
      (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1)) ∧
    (PowerSeries.map Polynomial.C
        (PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X) : ℚ⟦X⟧) =
      PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X)) ∧
    (PowerSeries.map Polynomial.C
        ((1 + PowerSeries.X) ^ 2 * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) =
      (1 + PowerSeries.X) ^ 2 * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [PowerSeries.map_X, map_ofNat]

/-- Almkvist–Zeilberger differential certificate for `K_1(x, z)` in `(ℚ[z])⟦x⟧` (`main.tex:387`).
-/
theorem robbinsK1_az_certificate :
    PowerSeries.map Polynomial.C
        ((1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) *
        robbinsKernel 1 +
      PowerSeries.map Polynomial.C
        (PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X) : ℚ⟦X⟧) *
        (d⁄dX (robbinsKernel 1)) =
      -PowerSeries.map Polynomial.C
        ((1 + PowerSeries.X) ^ 2 * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) *
        (PowerSeries.coeffDeriv (PowerSeries.invOfUnit robbinsK1Den.toPowerSeries 1) -
          PowerSeries.invOfUnit robbinsK1Den.toPowerSeries 1) := by
  let Q : (ℚ[X])⟦X⟧ := robbinsK1Den.toPowerSeries
  let N : (ℚ[X])⟦X⟧ := robbinsK1Num.toPowerSeries
  let Qinv : (ℚ[X])⟦X⟧ := PowerSeries.invOfUnit Q 1
  have hQ_const : PowerSeries.constantCoeff Q = (1 : (ℚ[X])ˣ) := by
    simpa [Q] using constantCoeff_robbinsK1Den
  have hQQinv : Q * Qinv = 1 := PowerSeries.mul_invOfUnit Q 1 hQ_const
  have hQinvQ : Qinv * Q = 1 := PowerSeries.invOfUnit_mul Q 1 hQ_const
  have hK1 : robbinsKernel 1 = N * Qinv := robbinsKernel_one_eq
  have hdQinv : d⁄dX (N * Qinv) * Q ^ 2 = (d⁄dX N) * Q - N * (d⁄dX Q) := by
    have hprod : Q * (N * Qinv) = N := by rw [mul_comm N Qinv, ← mul_assoc, hQQinv, one_mul]
    have hder := congrArg (PowerSeries.derivative (R := ℚ[X])) hprod
    have hleib := @Derivation.leibniz (ℚ[X]) ((ℚ[X])⟦X⟧) ((ℚ[X])⟦X⟧) _ _ _
      MvPowerSeries.instAlgebra _ MvPowerSeries.instAlgebra.toModule
      PowerSeries.derivative Q (N * Qinv)
    simp only [smul_eq_mul] at hleib
    rw [hleib] at hder
    have hmul : Q * (Q * d⁄dX (N * Qinv) + (N * Qinv) * d⁄dX Q) = Q * d⁄dX N :=
      congrArg (Q * ·) hder
    calc
      d⁄dX (N * Qinv) * Q ^ 2 = Q * (Q * d⁄dX (N * Qinv)) := by ring
      _ = Q * d⁄dX N - Q * ((N * Qinv) * d⁄dX Q) := eq_sub_of_add_eq (by
        simpa [mul_add] using hmul)
      _ = d⁄dX N * Q - N * d⁄dX Q := by
        rw [show Q * ((N * Qinv) * d⁄dX Q) = (Q * Qinv) * (N * d⁄dX Q) by ring, hQQinv, one_mul]
        ring
  have hcdQinv : PowerSeries.coeffDeriv Qinv * Q ^ 2 = -PowerSeries.coeffDeriv Q := by
    rw [PowerSeries.coeffDeriv_invOfUnit Q 1 hQ_const]
    calc
      (-(Qinv ^ 2) * PowerSeries.coeffDeriv Q) * Q ^ 2 =
          -(Qinv * Q) ^ 2 * PowerSeries.coeffDeriv Q := by ring
      _ = -PowerSeries.coeffDeriv Q := by rw [hQinvQ, one_pow, neg_one_mul]
  have hmul_eq :
      (PowerSeries.map Polynomial.C
          ((1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) *
          robbinsKernel 1 +
        PowerSeries.map Polynomial.C
          (PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X) : ℚ⟦X⟧) *
          (d⁄dX (robbinsKernel 1))) * Q ^ 2 =
        (-PowerSeries.map Polynomial.C
          ((1 + PowerSeries.X) ^ 2 * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) *
          (PowerSeries.coeffDeriv Qinv - Qinv)) * Q ^ 2 := by
    rcases map_C_poly_expr with ⟨hA, hB, hC⟩
    rw [hA, hB, hC, hK1]
    have hL1 : (N * Qinv) * Q ^ 2 = N * Q := by
      calc
        (N * Qinv) * Q ^ 2 = N * (Qinv * Q) * Q := by ring
        _ = N * Q := by rw [hQinvQ, mul_one]
    have hR1 : (PowerSeries.coeffDeriv Qinv - Qinv) * Q ^ 2 =
        -PowerSeries.coeffDeriv Q - Q := by
      rw [sub_mul, hcdQinv]
      calc
        -PowerSeries.coeffDeriv Q - Qinv * Q ^ 2 =
            -PowerSeries.coeffDeriv Q - (Qinv * Q) * Q := by ring
        _ = -PowerSeries.coeffDeriv Q - Q := by rw [hQinvQ, one_mul]
    rw [add_mul]
    conv_lhs =>
      arg 1
      rw [mul_assoc, hL1]
    conv_lhs =>
      arg 2
      rw [mul_assoc, hdQinv]
    conv_rhs =>
      rw [mul_assoc, hR1]
    rw [derivative_toPowerSeries_robbinsK1Num, derivative_toPowerSeries_robbinsK1Den,
      coeffDeriv_toPowerSeries_robbinsK1Den]
    dsimp only [N, Q]
    rw [toPowerSeries_robbinsK1Num, toPowerSeries_robbinsK1Den]
    simp only [map_sub, map_one]
    ring
  have hQ2 : Q ^ 2 * Qinv ^ 2 = 1 := by rw [← mul_pow, hQQinv, one_pow]
  calc
    PowerSeries.map Polynomial.C
        ((1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) *
        robbinsKernel 1 +
      PowerSeries.map Polynomial.C
        (PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X) : ℚ⟦X⟧) *
        (d⁄dX (robbinsKernel 1))
        = (PowerSeries.map Polynomial.C
              ((1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) *
              robbinsKernel 1 +
            PowerSeries.map Polynomial.C
              (PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X) : ℚ⟦X⟧) *
              (d⁄dX (robbinsKernel 1))) * Q ^ 2 * Qinv ^ 2 := by
            rw [mul_assoc _ (Q ^ 2) (Qinv ^ 2), hQ2, mul_one]
    _ = (-PowerSeries.map Polynomial.C
            ((1 + PowerSeries.X) ^ 2 * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) *
            (PowerSeries.coeffDeriv Qinv - Qinv)) * Q ^ 2 * Qinv ^ 2 := by rw [hmul_eq]
    _ = -PowerSeries.map Polynomial.C
          ((1 + PowerSeries.X) ^ 2 * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℚ⟦X⟧) *
          (PowerSeries.coeffDeriv Qinv - Qinv) := by
          rw [mul_assoc _ (Q ^ 2) (Qinv ^ 2), hQ2, mul_one]

/-- Inhomogeneous first-order linear ODE satisfied by the generating function
`B(x) = ∑_{n ≥ 0} b_{1,1}(n) x^n` (`main.tex:398, 405`). -/
theorem robbins_b11_ode :
    (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) *
        (PowerSeries.mk fun n ↦ (countAvoidAbsDiff 1 1 n : ℚ)) +
      PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X) *
        (d⁄dX (PowerSeries.mk fun n ↦ (countAvoidAbsDiff 1 1 n : ℚ))) =
      (1 + PowerSeries.X) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) := by
  let Q : (ℚ[X])⟦X⟧ := robbinsK1Den.toPowerSeries
  let Qinv : (ℚ[X])⟦X⟧ := PowerSeries.invOfUnit Q 1
  have hQ_const : PowerSeries.constantCoeff Q = (1 : (ℚ[X])ˣ) := by
    simpa [Q] using constantCoeff_robbinsK1Den
  have hevalQ : PowerSeries.evalZero Q = (1 + PowerSeries.X : ℚ⟦X⟧) := by
    rw [show Q = robbinsK1Den.toPowerSeries by rfl, toPowerSeries_robbinsK1Den]
    simp
  have heval_prod : (1 + PowerSeries.X : ℚ⟦X⟧) * PowerSeries.evalZero Qinv = 1 := by
    rw [← hevalQ, ← map_mul, PowerSeries.mul_invOfUnit Q 1 hQ_const, map_one]
  have hbl := congrArg PowerSeries.borelLaplaceUmbra robbinsK1_az_certificate
  rw [map_add, PowerSeries.borelLaplaceUmbra_map_C_mul, PowerSeries.borelLaplaceUmbra_map_C_mul,
    PowerSeries.borelLaplaceUmbra_derivative, borelLaplaceUmbra_robbinsKernel 1 le_rfl,
    neg_mul, map_neg, PowerSeries.borelLaplaceUmbra_map_C_mul,
    PowerSeries.borelLaplaceUmbra_coeffDeriv_sub] at hbl
  refine hbl.trans ?_
  calc
    -((1 + PowerSeries.X) ^ 2 * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) *
        -PowerSeries.evalZero Qinv)
        = (1 + PowerSeries.X) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) *
            ((1 + PowerSeries.X) * PowerSeries.evalZero Qinv) := by ring
    _ = (1 + PowerSeries.X) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) := by
          rw [heval_prod, mul_one]

private theorem coeff_X_pow_mul_derivative (B : ℚ⟦X⟧) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * d⁄dX B) =
      if k ≤ n then ((n : ℚ) - k + 1) * PowerSeries.coeff (n - k + 1) B else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_derivative, mul_comm]
    push_cast [h]
    rfl
  · rfl

/-- First (Almkvist–Zeilberger) proof of Riordan's five-term recurrence for `b_{1,1}(n)`
(`main.tex:143-147`): for all `n ≥ 4`,
`b_{1,1}(n) = (n + 1) b_{1,1}(n - 1) - (n - 2) b_{1,1}(n - 2) - (n - 5) b_{1,1}(n - 3) +
(n - 3) b_{1,1}(n - 4)`. -/
theorem robbins_riordan_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (countAvoidAbsDiff 1 1 n : ℤ) =
      (n + 1 : ℤ) * countAvoidAbsDiff 1 1 (n - 1) -
        (n - 2 : ℤ) * countAvoidAbsDiff 1 1 (n - 2) -
        (n - 5 : ℤ) * countAvoidAbsDiff 1 1 (n - 3) +
        (n - 3 : ℤ) * countAvoidAbsDiff 1 1 (n - 4) := by
  let B : ℚ⟦X⟧ := PowerSeries.mk fun m ↦ (countAvoidAbsDiff 1 1 m : ℚ)
  have hB : ∀ m : ℕ, PowerSeries.coeff m B = (countAvoidAbsDiff 1 1 m : ℚ) := fun m ↦
    PowerSeries.coeff_mk m _
  have hode_exp :
      (-B + 2 * (PowerSeries.X * B) + 2 * (PowerSeries.X ^ 3 * B) + PowerSeries.X ^ 4 * B) +
        (PowerSeries.X ^ 2 * d⁄dX B - PowerSeries.X ^ 3 * d⁄dX B - PowerSeries.X ^ 4 * d⁄dX B +
          PowerSeries.X ^ 5 * d⁄dX B) =
        -1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    have h := robbins_b11_ode
    change (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) * B +
      PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X) * d⁄dX B =
      (1 + PowerSeries.X) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) at h
    calc
      (-B + 2 * (PowerSeries.X * B) + 2 * (PowerSeries.X ^ 3 * B) + PowerSeries.X ^ 4 * B) +
          (PowerSeries.X ^ 2 * d⁄dX B - PowerSeries.X ^ 3 * d⁄dX B - PowerSeries.X ^ 4 * d⁄dX B +
            PowerSeries.X ^ 5 * d⁄dX B)
          = (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) * B +
              PowerSeries.X ^ 2 * (PowerSeries.X - 1) ^ 2 * (1 + PowerSeries.X) * d⁄dX B := by
            ring
      _ = (1 + PowerSeries.X) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) := h
      _ = -1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by ring
  have hcoeff := congrArg (PowerSeries.coeff n) hode_exp
  have hrhs :
      PowerSeries.coeff n
        (-1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 : ℚ⟦X⟧) = 0 := by
    simp only [map_add, map_neg, PowerSeries.coeff_one, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    simp [h0, h1, h2, h3]
  rw [hrhs] at hcoeff
  have hX1 : PowerSeries.coeff n (PowerSeries.X * B) = (countAvoidAbsDiff 1 1 (n - 1) : ℚ) := by
    rw [← pow_one (PowerSeries.X : ℚ⟦X⟧), PowerSeries.coeff_X_pow_mul']
    simp only [show 1 ≤ n by omega, ↓reduceIte, hB]
  have hX3 :
      PowerSeries.coeff n (PowerSeries.X ^ 3 * B) = (countAvoidAbsDiff 1 1 (n - 3) : ℚ) := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [show 3 ≤ n by omega, ↓reduceIte, hB]
  have h2X1 :
      PowerSeries.coeff n (2 * (PowerSeries.X * B)) =
        2 * (countAvoidAbsDiff 1 1 (n - 1) : ℚ) := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, hX1]
  have h2X3 :
      PowerSeries.coeff n (2 * (PowerSeries.X ^ 3 * B)) =
        2 * (countAvoidAbsDiff 1 1 (n - 3) : ℚ) := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, hX3]
  have hX4 :
      PowerSeries.coeff n (PowerSeries.X ^ 4 * B) = (countAvoidAbsDiff 1 1 (n - 4) : ℚ) := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [show 4 ≤ n by omega, ↓reduceIte, hB]
  have hd2 : PowerSeries.coeff n (PowerSeries.X ^ 2 * d⁄dX B) =
      ((n : ℚ) - 1) * (countAvoidAbsDiff 1 1 (n - 1) : ℚ) := by
    rw [coeff_X_pow_mul_derivative]
    simp only [show 2 ≤ n by omega, ↓reduceIte, show n - 2 + 1 = n - 1 by omega, hB]
    ring
  have hd3 : PowerSeries.coeff n (PowerSeries.X ^ 3 * d⁄dX B) =
      ((n : ℚ) - 2) * (countAvoidAbsDiff 1 1 (n - 2) : ℚ) := by
    rw [coeff_X_pow_mul_derivative]
    simp only [show 3 ≤ n by omega, ↓reduceIte, show n - 3 + 1 = n - 2 by omega, hB]
    ring
  have hd4 : PowerSeries.coeff n (PowerSeries.X ^ 4 * d⁄dX B) =
      ((n : ℚ) - 3) * (countAvoidAbsDiff 1 1 (n - 3) : ℚ) := by
    rw [coeff_X_pow_mul_derivative]
    simp only [show 4 ≤ n by omega, ↓reduceIte, show n - 4 + 1 = n - 3 by omega, hB]
    ring
  have hd5 : PowerSeries.coeff n (PowerSeries.X ^ 5 * d⁄dX B) =
      ((n : ℚ) - 4) * (countAvoidAbsDiff 1 1 (n - 4) : ℚ) := by
    rw [coeff_X_pow_mul_derivative]
    by_cases h5 : 5 ≤ n
    · simp only [h5, ↓reduceIte, show n - 5 + 1 = n - 4 by omega, hB]
      ring
    · have hn4 : n = 4 := by omega
      subst hn4
      simp only [show ¬ 5 ≤ 4 by omega, ↓reduceIte]
      ring
  simp only [map_add, map_sub, map_neg] at hcoeff
  rw [hB, h2X1, h2X3, hX4, hd2, hd3, hd4, hd5] at hcoeff
  have hq : (countAvoidAbsDiff 1 1 n : ℚ) =
      ((n : ℚ) + 1) * (countAvoidAbsDiff 1 1 (n - 1) : ℚ) -
        ((n : ℚ) - 2) * (countAvoidAbsDiff 1 1 (n - 2) : ℚ) -
        ((n : ℚ) - 5) * (countAvoidAbsDiff 1 1 (n - 3) : ℚ) +
        ((n : ℚ) - 3) * (countAvoidAbsDiff 1 1 (n - 4) : ℚ) := by
    linarith
  exact Int.cast_injective (α := ℚ) (by push_cast; exact hq)

/-! ### Section 3: Real analytic integral verification on `(-1, 0]` -/

/-- Real evaluation of the `s = 1` Robbins kernel `K_1(x, z) = (1 + x) / (1 + x - x (1 - x) z)`.
-/
noncomputable def robbinsK1Real (x z : ℝ) : ℝ :=
  (1 + x) / (1 + x - x * (1 - x) * z)

theorem robbinsK1Real_def (x z : ℝ) :
    robbinsK1Real x z = (1 + x) / (1 + x - x * (1 - x) * z) := by rfl

private theorem robbinsK1Real_den_pos {x : ℝ} (hx : x ∈ Set.Ioc (-1 : ℝ) 0) {z : ℝ}
    (hz : 0 ≤ z) : 1 + x ≤ 1 + x - x * (1 - x) * z := by
  have hx0 : 0 ≤ -x := neg_nonneg.mpr hx.2
  have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 zero_lt_one)
  have hnonneg : 0 ≤ (-x) * (1 - x) * z := mul_nonneg (mul_nonneg hx0 hx1.le) hz
  linarith

/-- Derivative of `t ↦ K_1(t, z)` at `x ∈ (-1, 0]` for every `z ≥ 0`. -/
theorem hasDerivAt_robbinsK1Real {x : ℝ} (hx : x ∈ Set.Ioc (-1 : ℝ) 0) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (fun t ↦ robbinsK1Real t z)
      (z * (1 - 2 * x - x ^ 2) / (1 + x - x * (1 - x) * z) ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
  have hprod : HasDerivAt (fun t : ℝ ↦ t * (1 - t) * z) ((1 * (1 - x) + x * (-1)) * z) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    exact ((hasDerivAt_id x).fun_mul h1).mul_const z
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t - t * (1 - t) * z)
      (1 - (1 * (1 - x) + x * (-1)) * z) x := hnum.fun_sub hprod
  have hne : 1 + x - x * (1 - x) * z ≠ 0 :=
    (lt_of_lt_of_le (by linarith [hx.1]) (robbinsK1Real_den_pos hx hz)).ne'
  have hdiv := hnum.fun_div hden hne
  refine hdiv.congr_deriv ?_
  ring

/-- Real analytic integral verification of the Almkvist–Zeilberger differential identity for
`K_1(x, z)` on `x ∈ (-1, 0]` (`main.tex:387, 398, 405`). -/
theorem integral_az_ode_K1 {x : ℝ} (hx : x ∈ Set.Ioc (-1 : ℝ) 0) :
    (∫ z in Set.Ioi (0 : ℝ),
      ((1 + x ^ 2) * (x ^ 2 + 2 * x - 1) * robbinsK1Real x z +
        x ^ 2 * (x - 1) ^ 2 * (1 + x) *
          (z * (1 - 2 * x - x ^ 2) / (1 + x - x * (1 - x) * z) ^ 2)) *
        Real.exp (-z)) =
      (1 + x) * (x ^ 2 + 2 * x - 1) := by
  let Cx : ℝ := -(1 + x) ^ 2 * (x ^ 2 + 2 * x - 1)
  let D : ℝ → ℝ := fun z ↦ 1 + x - x * (1 - x) * z
  let f : ℝ → ℝ := fun z ↦ Cx * (D z)⁻¹ * Real.exp (-z)
  let g : ℝ → ℝ := fun z ↦
    ((1 + x ^ 2) * (x ^ 2 + 2 * x - 1) * robbinsK1Real x z +
      x ^ 2 * (x - 1) ^ 2 * (1 + x) *
        (z * (1 - 2 * x - x ^ 2) / (1 + x - x * (1 - x) * z) ^ 2)) *
      Real.exp (-z)
  have hx1_pos : 0 < 1 + x := by linarith [hx.1]
  have hD_pos : ∀ z : ℝ, 0 ≤ z → 0 < D z := fun z hz ↦
    lt_of_lt_of_le hx1_pos (robbinsK1Real_den_pos hx hz)
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt f (g z) z := by
    intro z hz
    have hDz_ne : D z ≠ 0 := (hD_pos z hz).ne'
    have hD_deriv : HasDerivAt D (-(x * (1 - x))) z := by
      have hsub := (hasDerivAt_const z (1 + x)).fun_sub
        ((hasDerivAt_id z).const_mul (x * (1 - x)))
      exact hsub.congr_deriv (by ring)
    have hinv_deriv : HasDerivAt (fun t ↦ (D t)⁻¹) (-(-(x * (1 - x))) / D z ^ 2) z :=
      hD_deriv.fun_inv hDz_ne
    have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using (hasDerivAt_id z).fun_neg.exp
    have hprod := (hinv_deriv.const_mul Cx).fun_mul hexp_deriv
    refine hprod.congr_deriv ?_
    dsimp only [g, robbinsK1Real, D, Cx]
    field_simp [hDz_ne]
    ring
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
    have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
      have hD_cont : ContinuousOn D (Set.Ioi (0 : ℝ)) :=
        continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
      have hK_cont : ContinuousOn (fun z ↦ robbinsK1Real x z) (Set.Ioi (0 : ℝ)) :=
        continuousOn_const.div hD_cont fun z hz ↦ (hD_pos z (le_of_lt hz)).ne'
      have hKz_cont : ContinuousOn
          (fun z ↦ z * (1 - 2 * x - x ^ 2) / (1 + x - x * (1 - x) * z) ^ 2) (Set.Ioi (0 : ℝ)) :=
        (continuousOn_id.mul continuousOn_const).div (hD_cont.pow 2) fun z hz ↦
          pow_ne_zero 2 (hD_pos z (le_of_lt hz)).ne'
      exact ((continuousOn_const.mul hK_cont).add (continuousOn_const.mul hKz_cont)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    let C1 : ℝ := |(1 + x ^ 2) * (x ^ 2 + 2 * x - 1)|
    let C2 : ℝ := |x ^ 2 * (x - 1) ^ 2 * (1 + x)| * |1 - 2 * x - x ^ 2| / (1 + x) ^ 2
    have hbound_int : MeasureTheory.IntegrableOn
        (fun z : ℝ ↦ C1 * (z ^ 0 * Real.exp (-z)) + C2 * (z ^ 1 * Real.exp (-z)))
        (Set.Ioi (0 : ℝ)) :=
      ((Polynomial.integrableOn_pow_mul_exp_neg 0).const_mul C1).add
        ((Polynomial.integrableOn_pow_mul_exp_neg 1).const_mul C2)
    refine hbound_int.mono' (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with z hz
    have hz_nonneg : 0 ≤ z := le_of_lt hz
    have hD_ge : 1 + x ≤ D z := robbinsK1Real_den_pos hx hz_nonneg
    have hD_p : 0 < D z := lt_of_lt_of_le hx1_pos hD_ge
    have hK_norm : |robbinsK1Real x z| ≤ 1 := by
      rw [robbinsK1Real_def, abs_div, abs_of_pos hx1_pos, abs_of_pos hD_p]
      exact div_le_one_of_le₀ hD_ge hD_p.le
    have hKz_norm : |z * (1 - 2 * x - x ^ 2) / (D z) ^ 2| ≤
        z * |1 - 2 * x - x ^ 2| / (1 + x) ^ 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hD_p, abs_of_pos hz]
      gcongr
    have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
    have htri :
        |(1 + x ^ 2) * (x ^ 2 + 2 * x - 1) * robbinsK1Real x z +
            x ^ 2 * (x - 1) ^ 2 * (1 + x) * (z * (1 - 2 * x - x ^ 2) / D z ^ 2)| ≤
          C1 * |robbinsK1Real x z| +
            |x ^ 2 * (x - 1) ^ 2 * (1 + x)| * |z * (1 - 2 * x - x ^ 2) / D z ^ 2| := by
      calc
        |(1 + x ^ 2) * (x ^ 2 + 2 * x - 1) * robbinsK1Real x z +
            x ^ 2 * (x - 1) ^ 2 * (1 + x) * (z * (1 - 2 * x - x ^ 2) / D z ^ 2)|
            ≤ |(1 + x ^ 2) * (x ^ 2 + 2 * x - 1) * robbinsK1Real x z| +
                |x ^ 2 * (x - 1) ^ 2 * (1 + x) * (z * (1 - 2 * x - x ^ 2) / D z ^ 2)| :=
              abs_add_le _ _
        _ = C1 * |robbinsK1Real x z| +
              |x ^ 2 * (x - 1) ^ 2 * (1 + x)| * |z * (1 - 2 * x - x ^ 2) / D z ^ 2| := by
            rw [abs_mul ((1 + x ^ 2) * (x ^ 2 + 2 * x - 1)) (robbinsK1Real x z),
              abs_mul (x ^ 2 * (x - 1) ^ 2 * (1 + x)) (z * (1 - 2 * x - x ^ 2) / D z ^ 2)]
    calc
      ‖g z‖ = |((1 + x ^ 2) * (x ^ 2 + 2 * x - 1) * robbinsK1Real x z +
            x ^ 2 * (x - 1) ^ 2 * (1 + x) * (z * (1 - 2 * x - x ^ 2) / (D z) ^ 2))| *
            Real.exp (-z) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hexp_pos]
      _ ≤ (C1 * |robbinsK1Real x z| +
            |x ^ 2 * (x - 1) ^ 2 * (1 + x)| * |z * (1 - 2 * x - x ^ 2) / (D z) ^ 2|) *
            Real.exp (-z) := by gcongr
      _ ≤ (C1 * 1 +
            |x ^ 2 * (x - 1) ^ 2 * (1 + x)| * (z * |1 - 2 * x - x ^ 2| / (1 + x) ^ 2)) *
            Real.exp (-z) := by gcongr
      _ = C1 * (z ^ 0 * Real.exp (-z)) + C2 * (z ^ 1 * Real.exp (-z)) := by
          simp only [pow_zero, one_mul, pow_one, C2]; ring
  have hf_tendsto : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun z : ℝ ↦ |Cx| * (1 + x)⁻¹ * Real.exp (-z)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz
      have hD_ge : 1 + x ≤ D z := robbinsK1Real_den_pos hx hz
      have hD_p : 0 < D z := lt_of_lt_of_le hx1_pos hD_ge
      rw [Real.norm_eq_abs]
      dsimp only [f]
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hD_p, abs_of_pos (Real.exp_pos (-z))]
      gcongr
    · simpa using (tendsto_const_nhds (x := |Cx| * (1 + x)⁻¹)).mul
        Real.tendsto_exp_neg_atTop_nhds_zero
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg_int hf_tendsto
  have hf0 : f 0 = -(1 + x) * (x ^ 2 + 2 * x - 1) := by
    dsimp only [f, D, Cx]
    have hx_ne : 1 + x ≠ 0 := hx1_pos.ne'
    field_simp [hx_ne]
    simp only [neg_zero, Real.exp_zero]
    ring
  rw [hint, hf0]
  ring

end Papers.arxiv_2211_02550
