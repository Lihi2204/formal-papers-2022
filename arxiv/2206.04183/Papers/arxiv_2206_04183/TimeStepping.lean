module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongmin Song, Xiaoran Zhang, Sascha
   Eisenträger, Ankit Ankit, "High-order implicit time integration scheme with controllable
   numerical dissipation based on mixed-order Padé expansions", arXiv:2206.04183,
   https://arxiv.org/abs/2206.04183, DOI: https://doi.org/10.1016/j.compstruc.2023.107071.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04183.MixedPadeMatrix
public import Papers.arxiv_2206_04183.StateSpaceODE

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Mixed-Order Padé Time-Stepping Scheme and Successive Block Solves

Mixed-order Padé time-stepping algorithm of Section 4
inside `namespace Papers.arxiv_2206_04183` for forced structural dynamics in state space:
recursive Padé forcing polynomials and matrices $\mathbf{C}_k$, $O(\|\mathbf{A}\|^{L+M-k})$
consistency, the stepping equation and trajectory, midpoint-polynomial defect identities, complex
and real-conjugate-pair denominator factorizations, successive $M$-stage solves, $n \oplus n$ block
reductions, and coupled 2-DOF benchmarks.

## Main declarations

`padeForcingPoly`, `phiPS`, `expForcingPS`, `X_mul_padeForcingPoly`,
`coeff_padeDenom_mul_expForcingPS_sub_padeForcingPoly`, `padeForcingMatrixAux`,
`padeForcingMatrix`, `padeForcingMatrix_zero_eq_inv_mul`, `padeForcingMatrix_succ_eq_inv_mul`,
`padeForcingMatrix_eq_aeval_padeForcingPoly`, `mul_padeForcingMatrix_zero`,
`mul_padeForcingMatrix_succ`, `isBigO_padeDenom_mul_expForcingMatrix_sub_padeForcingMatrix`,
`isBigO_padeDenom_mul_expForcingMatrix_sub_padeForcingMatrix_one`, `padeSteppingRHS`,
`IsPadeSteppingEq`, `padeStep`, `padeTrajectory`, `isPadeSteppingEq_padeTrajectory`,
`padeDenom_mulVec_duhamel_sub_padeSteppingRHS`,
`padeDenom_mulVec_stateSpaceDuhamel_sub_padeSteppingRHS`, `exists_roots_mixedPadeExpDenom`,
`exists_posRe_roots_mixedPadeExpDenom`, `matrixMixedPadeDenom_map_eq_prod`,
`exists_real_complex_pairs_mixedPadeExpDenom`, `exists_posRe_real_complex_pairs_mixedPadeExpDenom`,
`matrixMixedPadeDenom_eq_prod_real_complex_pairs`, `prod_sub_mulVec_eq_iff_exists_stages`,
`realRoot_block_iff`, `realRoot_solve_eq`, `complexRoot_block_iff`,
`complexConjugatePair_solve_eq`, `complexRootPair_block_solve`,
`mixedPadeExpDenom_zero_one_zero_eq`, `mixedPadeExpDenom_one_two_zero_eq`,
`coupledTwo_padeTrajectory`, `coupledTwo_blockSolve_witness`.

## Source correspondence

`HighOrderTimeIntgNumDamping.tex` (`arXiv:2206.04183`),
Section `\label{sec:Time-stepping-schemes}` (lines 437–550): `\label{eq:PadeStepping}`–
`\label{eq:PadeStepping_C0}`, `\label{eq:Qfactor}`–`\label{eq:SteppingSuccessive}`,
`\label{eq:realRootEq}`–`\label{eq:ComplexRoot-slnx}`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial NumericalAnalysis
open scoped Nat Matrix Topology

namespace Papers.arxiv_2206_04183

/-! ### Recursive Padé Forcing Polynomials, Power Series, and Matrices $\mathbf{C}_k$ -/

section PadeForcingPoly

/-- Recursive Padé forcing polynomial $C_k(X) \in \mathbb{R}[X]$ lifted via `Polynomial.divX`. -/
noncomputable def padeForcingPoly (P Q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => (P - Q).divX
  | k + 1 => (((k + 1 : ℕ) : ℝ) • padeForcingPoly P Q k +
      Polynomial.C ((-1 / 2 : ℝ) ^ (k + 1)) * (P - Polynomial.C ((-1 : ℝ) ^ (k + 1)) * Q)).divX

@[simp, grind =] theorem padeForcingPoly_zero (P Q : ℝ[X]) : padeForcingPoly P Q 0 = (P - Q).divX :=
  rfl

@[simp, grind =] theorem padeForcingPoly_succ (P Q : ℝ[X]) (k : ℕ) :
    padeForcingPoly P Q (k + 1) = (((k + 1 : ℕ) : ℝ) • padeForcingPoly P Q k +
      Polynomial.C ((-1 / 2 : ℝ) ^ (k + 1)) * (P - Polynomial.C ((-1 : ℝ) ^ (k + 1)) * Q)).divX :=
  rfl

/-- Formal power series $\varphi_j(X) = \sum_{n=0}^{\infty} \frac{1}{(n+j)!} X^n$. -/
noncomputable def phiPS (j : ℕ) : PowerSeries ℝ := PowerSeries.mk fun n ↦ ((n + j)! : ℝ)⁻¹

@[simp, grind =] theorem coeff_phiPS (j n : ℕ) : PowerSeries.coeff n (phiPS j) = ((n + j)! : ℝ)⁻¹ :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem phiPS_zero : phiPS 0 = PowerSeries.exp ℝ := by
  ext n; simp [PowerSeries.coeff_exp]

/-- Formal recurrence $X \varphi_{j+1}(X) = \varphi_j(X) - \frac{1}{j!}$ in `PowerSeries ℝ`. -/
theorem X_mul_phiPS_succ (j : ℕ) :
    PowerSeries.X * phiPS (j + 1) = phiPS j - PowerSeries.C ((j ! : ℝ)⁻¹) := by
  ext n; cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, coeff_phiPS, PowerSeries.coeff_C, ite_eq_left rfl,
      zero_add, sub_self]
  | succ m =>
    have hc : PowerSeries.coeff (m + 1) (PowerSeries.X * phiPS (j + 1)) =
        PowerSeries.coeff m (phiPS (j + 1)) := by
      rw [← pow_one (PowerSeries.X : PowerSeries ℝ)]; exact PowerSeries.coeff_X_pow_mul _ 1 m
    rw [hc, map_sub, coeff_phiPS, coeff_phiPS, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero, show m + (j + 1) = m + 1 + j by omega]

/-- Formal power series of the midpoint forcing matrix $\mathbf{B}_k$ in `PowerSeries ℝ`. -/
noncomputable def expForcingPS (k : ℕ) : PowerSeries ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((Nat.choose k j : ℝ) * (j.factorial : ℝ) * (-1 / 2 : ℝ) ^ (k - j)) • phiPS (j + 1)

@[simp, grind =] theorem expForcingPS_zero : expForcingPS 0 = phiPS 1 := by simp [expForcingPS]

/-- Base formal recurrence $X \cdot \mathrm{expForcingPS}(0) = e^X - 1$ in `PowerSeries ℝ`. -/
theorem X_mul_expForcingPS_zero : PowerSeries.X * expForcingPS 0 = PowerSeries.exp ℝ - 1 := by
  rw [expForcingPS_zero, X_mul_phiPS_succ, phiPS_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    map_one]

/-- Recursive formal identity for `expForcingPS` in `PowerSeries ℝ`. -/
theorem X_mul_expForcingPS_succ (k : ℕ) :
    PowerSeries.X * expForcingPS (k + 1) = ((k + 1 : ℕ) : ℝ) • expForcingPS k +
      PowerSeries.C ((-1 / 2 : ℝ) ^ (k + 1)) *
        (PowerSeries.exp ℝ - PowerSeries.C ((-1 : ℝ) ^ (k + 1))) := by
  let w : ℕ → ℕ → ℝ := fun n j ↦ (Nat.choose n j : ℝ) * (j.factorial : ℝ) * (-1 / 2 : ℝ) ^ (n - j)
  have hw : ∀ j ∈ Finset.range (k + 1), w (k + 1) (j + 1) = ((k + 1 : ℕ) : ℝ) * w k j := by
    intro j _; dsimp only [w]
    have hch : (Nat.choose (k + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq k j).symm
    rw [Nat.factorial_succ, Nat.cast_mul, show k + 1 - (j + 1) = k - j by omega]
    linear_combination (j.factorial : ℝ) * (-1 / 2 : ℝ) ^ (k - j) * hch
  rw [expForcingPS, Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ by
    rw [Algebra.mul_smul_comm, X_mul_phiPS_succ]]
  simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, Finset.sum_range_succ']
  have h0 : w (k + 1) 0 • phiPS 0 = PowerSeries.C ((-1 / 2 : ℝ) ^ (k + 1)) * PowerSeries.exp ℝ := by
    dsimp only [w]; simp [Algebra.smul_def]
  have htail : (∑ j ∈ Finset.range (k + 1), w (k + 1) (j + 1) • phiPS (j + 1)) =
      ((k + 1 : ℕ) : ℝ) • expForcingPS k := by
    rw [expForcingPS, Finset.smul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hw j hj, ← smul_smul]
  have hsum : ∑ j ∈ Finset.range (k + 2), w (k + 1) j * (j ! : ℝ)⁻¹ =
      (-1 / 2 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) := by
    have ht : ∀ j ∈ Finset.range (k + 2), w (k + 1) j * (j ! : ℝ)⁻¹ =
        (1 : ℝ) ^ j * (-1 / 2 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) := fun j _ ↦ by
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      dsimp only [w]; rw [one_pow, one_mul]; field_simp
    rw [Finset.sum_congr rfl ht, ← add_pow, ← mul_pow]; norm_num
  have hconst : (∑ j ∈ Finset.range (k + 2), w (k + 1) j • PowerSeries.C ((j ! : ℝ)⁻¹)) =
      PowerSeries.C ((-1 / 2 : ℝ) ^ (k + 1)) * PowerSeries.C ((-1 : ℝ) ^ (k + 1)) := by
    rw [Finset.sum_congr rfl fun j _ ↦ show w (k + 1) j • PowerSeries.C ((j ! : ℝ)⁻¹) =
      PowerSeries.C (w (k + 1) j * (j ! : ℝ)⁻¹) by ext n; simp [PowerSeries.coeff_C],
      ← map_sum, ← map_mul, hsum]
  rw [htail, h0, hconst]; ring

private lemma X_mul_divX_of_coeff_zero {Q : ℝ[X]} (hQ : Q.coeff 0 = 0) :
    Polynomial.X * Q.divX = Q := by
  have hd := Polynomial.X_mul_divX_add Q; rwa [hQ, map_zero, add_zero] at hd

private lemma padeForcingPoly_induction {P Q : ℝ[X]} {p : ℕ}
    (h : Polynomial.IsExpRationalOrder P Q p) : ∀ k : ℕ, k ≤ p →
    (∀ m : ℕ, m < p - k → PowerSeries.coeff m
      ((Q : PowerSeries ℝ) * expForcingPS k - (padeForcingPoly P Q k : PowerSeries ℝ)) = 0) ∧
    (k = 0 → Polynomial.X * padeForcingPoly P Q 0 = P - Q) ∧
    (∀ k' : ℕ, k = k' + 1 → Polynomial.X * padeForcingPoly P Q (k' + 1) =
      ((k' + 1 : ℕ) : ℝ) • padeForcingPoly P Q k' +
        Polynomial.C ((-1 / 2 : ℝ) ^ (k' + 1)) * (P - Polynomial.C ((-1 : ℝ) ^ (k' + 1)) * Q)) := by
  have hord := (Polynomial.isExpRationalOrder_iff P Q p).mp h
  have h0eq : P.coeff 0 = Q.coeff 0 := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using h.eval_zero_eq
  intro k; induction k with
  | zero =>
    intro _
    have hX0 : Polynomial.X * padeForcingPoly P Q 0 = P - Q :=
      X_mul_divX_of_coeff_zero (by rw [Polynomial.coeff_sub, h0eq, sub_self])
    have hps : (PowerSeries.X : PowerSeries ℝ) * ((Q : PowerSeries ℝ) * expForcingPS 0 -
        (padeForcingPoly P Q 0 : PowerSeries ℝ)) =
        (Q : PowerSeries ℝ) * PowerSeries.exp ℝ - (P : PowerSeries ℝ) := by
      have hX := congrArg ((↑) : ℝ[X] → PowerSeries ℝ) hX0
      rw [Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_sub] at hX
      rw [mul_sub, ← mul_assoc, mul_comm (PowerSeries.X : PowerSeries ℝ), mul_assoc,
        X_mul_expForcingPS_zero, hX]; ring
    refine ⟨fun m hm ↦ ?_, fun _ ↦ hX0, fun _ hk ↦ absurd hk (Nat.zero_ne_add_one _)⟩
    have hm1 : PowerSeries.coeff (m + 1) ((PowerSeries.X : PowerSeries ℝ) * ((Q : PowerSeries ℝ) *
        expForcingPS 0 - (padeForcingPoly P Q 0 : PowerSeries ℝ))) = 0 :=
      hps ▸ hord.2 (m + 1) (by omega)
    rw [← pow_one (PowerSeries.X : PowerSeries ℝ)] at hm1
    exact (PowerSeries.coeff_X_pow_mul _ 1 m).symm.trans hm1
  | succ k ih =>
    intro hk; obtain ⟨ih_coeff, _, _⟩ := ih (Nat.le_of_succ_le hk)
    let R : ℝ[X] := ((k + 1 : ℕ) : ℝ) • padeForcingPoly P Q k +
      Polynomial.C ((-1 / 2 : ℝ) ^ (k + 1)) * (P - Polynomial.C ((-1 : ℝ) ^ (k + 1)) * Q)
    have hc0_k : PowerSeries.coeff 0 ((Q : PowerSeries ℝ) * expForcingPS k) =
        (padeForcingPoly P Q k).coeff 0 := by
      have hr := ih_coeff 0 (by omega); rwa [map_sub, sub_eq_zero, Polynomial.coeff_coe] at hr
    have hrec0 := congrArg (PowerSeries.coeff 0) (X_mul_expForcingPS_succ k)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_sub,
      PowerSeries.constantCoeff_X, zero_mul, PowerSeries.constantCoeff_smul, smul_eq_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp] at hrec0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hrec0
    have hR0 : R.coeff 0 = 0 := by
      dsimp only [R]; rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, h0eq, ← hc0_k,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, Polynomial.constantCoeff_coe,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      linear_combination Q.coeff 0 * (-hrec0)
    have hX_succ : Polynomial.X * padeForcingPoly P Q (k + 1) = R := X_mul_divX_of_coeff_zero hR0
    have hps : (PowerSeries.X : PowerSeries ℝ) * ((Q : PowerSeries ℝ) * expForcingPS (k + 1) -
          (padeForcingPoly P Q (k + 1) : PowerSeries ℝ)) =
        ((k + 1 : ℕ) : ℝ) • ((Q : PowerSeries ℝ) * expForcingPS k -
          (padeForcingPoly P Q k : PowerSeries ℝ)) + PowerSeries.C ((-1 / 2 : ℝ) ^ (k + 1)) *
          ((Q : PowerSeries ℝ) * PowerSeries.exp ℝ - (P : PowerSeries ℝ)) := by
      have hX := congrArg ((↑) : ℝ[X] → PowerSeries ℝ) hX_succ
      rw [Polynomial.coe_mul, Polynomial.coe_X] at hX
      have hRps : (R : PowerSeries ℝ) = ((k + 1 : ℕ) : ℝ) • (padeForcingPoly P Q k : PowerSeries ℝ)
          + PowerSeries.C ((-1 / 2 : ℝ) ^ (k + 1)) * ((P : PowerSeries ℝ) -
            PowerSeries.C ((-1 : ℝ) ^ (k + 1)) * (Q : PowerSeries ℝ)) := by
        dsimp only [R]; simp [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_smul]
      rw [mul_sub, ← mul_assoc, mul_comm (PowerSeries.X : PowerSeries ℝ), mul_assoc,
        X_mul_expForcingPS_succ, hX, hRps]; simp only [Algebra.smul_def]; ring
    refine ⟨fun m hm ↦ ?_, fun h0 ↦ absurd h0 (Nat.add_one_ne_zero k), fun k' hk' ↦ ?_⟩
    · have hm1 : PowerSeries.coeff (m + 1) ((PowerSeries.X : PowerSeries ℝ) * ((Q : PowerSeries ℝ) *
          expForcingPS (k + 1) - (padeForcingPoly P Q (k + 1) : PowerSeries ℝ))) = 0 := by
        rw [hps, map_add, PowerSeries.coeff_smul, smul_eq_mul, ih_coeff (m + 1) (by omega),
          mul_zero, zero_add, PowerSeries.coeff_mul]
        exact Finset.sum_eq_zero fun ij hij ↦ by
          have heq := Finset.mem_antidiagonal.mp hij
          by_cases hi : ij.1 = 0
          · rw [hi, zero_add] at heq; rw [heq, hord.2 (m + 1) (by omega), mul_zero]
          · rw [PowerSeries.coeff_C, ite_eq_right hi, zero_mul]
      rw [← pow_one (PowerSeries.X : PowerSeries ℝ)] at hm1
      exact (PowerSeries.coeff_X_pow_mul _ 1 m).symm.trans hm1
    · obtain rfl : k = k' := Nat.succ.inj hk'; exact hX_succ

/-- Polynomial lifting recurrences for `padeForcingPoly` under `IsExpRationalOrder P Q p`. -/
theorem X_mul_padeForcingPoly {P Q : ℝ[X]} {p : ℕ} (h : Polynomial.IsExpRationalOrder P Q p) :
    Polynomial.X * padeForcingPoly P Q 0 = P - Q ∧
      ∀ k : ℕ, k + 1 ≤ p → Polynomial.X * padeForcingPoly P Q (k + 1) =
        ((k + 1 : ℕ) : ℝ) • padeForcingPoly P Q k +
          Polynomial.C ((-1 / 2 : ℝ) ^ (k + 1)) * (P - Polynomial.C ((-1 : ℝ) ^ (k + 1)) * Q) :=
  ⟨(padeForcingPoly_induction h 0 (Nat.zero_le p)).2.1 rfl,
   fun k hk ↦ (padeForcingPoly_induction h (k + 1) hk).2.2 k rfl⟩

/-- Vanishing of `Q * expForcingPS k - padeForcingPoly P Q k` coefficients through `m < p - k`. -/
theorem coeff_padeDenom_mul_expForcingPS_sub_padeForcingPoly {P Q : ℝ[X]} {p : ℕ}
    (h : Polynomial.IsExpRationalOrder P Q p) {k m : ℕ} (hk : k ≤ p) (hm : m < p - k) :
    PowerSeries.coeff m
      ((Q : PowerSeries ℝ) * expForcingPS k - (padeForcingPoly P Q k : PowerSeries ℝ)) = 0 :=
  (padeForcingPoly_induction h k hk).1 m hm

end PadeForcingPoly

section PadeForcingMatrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Recursive inverse formula for $\mathbf{C}_k$ from `P`, `Q`, and invertible `A`. -/
noncomputable def padeForcingMatrixAux (P Q A : Matrix m m ℝ) : ℕ → Matrix m m ℝ
  | 0 => A⁻¹ * (P - Q)
  | k + 1 => A⁻¹ * (((k + 1 : ℕ) : ℝ) • padeForcingMatrixAux P Q A k +
      (-1 / 2 : ℝ) ^ (k + 1) • (P - (-1 : ℝ) ^ (k + 1) • Q))

@[simp, grind =] theorem padeForcingMatrixAux_zero (P Q A : Matrix m m ℝ) :
    padeForcingMatrixAux P Q A 0 = A⁻¹ * (P - Q) := rfl

@[simp, grind =] theorem padeForcingMatrixAux_succ (P Q A : Matrix m m ℝ) (k : ℕ) :
    padeForcingMatrixAux P Q A (k + 1) = A⁻¹ * (((k + 1 : ℕ) : ℝ) • padeForcingMatrixAux P Q A k +
      (-1 / 2 : ℝ) ^ (k + 1) • (P - (-1 : ℝ) ^ (k + 1) • Q)) := rfl

/-- Mixed-order Padé forcing matrix $\mathbf{C}_k(\mathbf{A})$ (`eq:PadeStepping_C`,
`eq:PadeStepping_C0`), using `padeForcingMatrixAux` when `IsUnit A` and `aeval A (padeForcingPoly
P Q k)` when `A` is singular. -/
noncomputable def padeForcingMatrix (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (k : ℕ) :
    Matrix m m ℝ := by
  classical
  exact if IsUnit A then
    padeForcingMatrixAux (matrixMixedPadeNum L M α A) (matrixMixedPadeDenom L M α A) A k
  else Polynomial.aeval A (padeForcingPoly (Polynomial.mixedPadeExpNum L M α)
    (Polynomial.mixedPadeExpDenom L M α) k)

/-- Branch characterization of `padeForcingMatrix` on invertible vs singular matrices. -/
theorem padeForcingMatrix_def (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (k : ℕ) :
    (IsUnit A → padeForcingMatrix L M α A k =
      padeForcingMatrixAux (matrixMixedPadeNum L M α A) (matrixMixedPadeDenom L M α A) A k) ∧
    (¬ IsUnit A → padeForcingMatrix L M α A k = Polynomial.aeval A
      (padeForcingPoly (Polynomial.mixedPadeExpNum L M α)
        (Polynomial.mixedPadeExpDenom L M α) k)) := by
  classical
  exact ⟨fun hA ↦ ite_eq_left hA, fun hA ↦ ite_eq_right hA⟩

/-- Recursive base formula (`eq:PadeStepping_C0`) for `padeForcingMatrix` when `IsUnit A`. -/
theorem padeForcingMatrix_zero_eq_inv_mul (L M : ℕ) (α : ℝ) {A : Matrix m m ℝ} (hA : IsUnit A) :
    padeForcingMatrix L M α A 0 =
      A⁻¹ * (matrixMixedPadeNum L M α A - matrixMixedPadeDenom L M α A) := by
  rw [(padeForcingMatrix_def L M α A 0).1 hA, padeForcingMatrixAux_zero]

/-- Recursive step formula (`eq:PadeStepping_C`) for `padeForcingMatrix` when `IsUnit A`. -/
theorem padeForcingMatrix_succ_eq_inv_mul (L M : ℕ) (α : ℝ) {A : Matrix m m ℝ}
    (hA : IsUnit A) (k : ℕ) :
    padeForcingMatrix L M α A (k + 1) =
      A⁻¹ * (((k + 1 : ℕ) : ℝ) • padeForcingMatrix L M α A k + (-1 / 2 : ℝ) ^ (k + 1) •
        (matrixMixedPadeNum L M α A - (-1 : ℝ) ^ (k + 1) • matrixMixedPadeDenom L M α A)) := by
  rw [(padeForcingMatrix_def L M α A (k + 1)).1 hA, padeForcingMatrixAux_succ,
    (padeForcingMatrix_def L M α A k).1 hA]

private lemma padeForcingMatrix_eq_aeval_of_ord {L M p k : ℕ} {α : ℝ}
    (h : Polynomial.IsExpRationalOrder (Polynomial.mixedPadeExpNum L M α)
      (Polynomial.mixedPadeExpDenom L M α) p) (hk : k ≤ p) (A : Matrix m m ℝ) :
    padeForcingMatrix L M α A k = Polynomial.aeval A (padeForcingPoly
      (Polynomial.mixedPadeExpNum L M α) (Polynomial.mixedPadeExpDenom L M α) k) := by
  by_cases hA : IsUnit A
  · let P := Polynomial.mixedPadeExpNum L M α; let Q := Polynomial.mixedPadeExpDenom L M α
    rw [(padeForcingMatrix_def L M α A k).1 hA, matrixMixedPadeNum_def, matrixMixedPadeDenom_def]
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    obtain ⟨hX0, hXsucc⟩ := X_mul_padeForcingPoly h
    induction k with
    | zero =>
      have h0 : A * Polynomial.aeval A (padeForcingPoly P Q 0) =
          Polynomial.aeval A P - Polynomial.aeval A Q := by
        nth_rw 1 [← Polynomial.aeval_X (R := ℝ) A]; rw [← map_mul, hX0, map_sub]
      rw [padeForcingMatrixAux_zero, ← h0, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    | succ k ih =>
      have hsucc : A * Polynomial.aeval A (padeForcingPoly P Q (k + 1)) =
          ((k + 1 : ℕ) : ℝ) • Polynomial.aeval A (padeForcingPoly P Q k) + (-1 / 2 : ℝ) ^ (k + 1)
          • (Polynomial.aeval A P - (-1 : ℝ) ^ (k + 1) • Polynomial.aeval A Q) := by
        nth_rw 1 [← Polynomial.aeval_X (R := ℝ) A]
        rw [← map_mul, hXsucc k hk, map_add, map_smul, map_mul, Polynomial.aeval_C, map_sub,
          map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      rw [padeForcingMatrixAux_succ, ih (Nat.le_of_succ_le hk), ← hsucc, ← Matrix.mul_assoc,
        hinv, Matrix.one_mul]
  · exact (padeForcingMatrix_def L M α A k).2 hA

/-- Polynomial lifting identity for `padeForcingMatrix` (`L ≤ M`, `α ∈ [0, 1]`, `k ≤ L + M`). -/
theorem padeForcingMatrix_eq_aeval_padeForcingPoly {L M k : ℕ} (hLM : L ≤ M) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hk : k ≤ L + M) (A : Matrix m m ℝ) :
    padeForcingMatrix L M α A k = Polynomial.aeval A (padeForcingPoly
      (Polynomial.mixedPadeExpNum L M α) (Polynomial.mixedPadeExpDenom L M α) k) :=
  padeForcingMatrix_eq_aeval_of_ord (Polynomial.isExpRationalOrder_mixedPadeExp hLM
    (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne') hk A

/-- Polynomial lifting identity for `padeForcingMatrix` at $\alpha = 1$ through order $2 M$. -/
theorem padeForcingMatrix_eq_aeval_padeForcingPoly_one (L M : ℕ) {k : ℕ} (hk : k ≤ 2 * M)
    (A : Matrix m m ℝ) : padeForcingMatrix L M 1 A k = Polynomial.aeval A (padeForcingPoly
      (Polynomial.mixedPadeExpNum L M 1) (Polynomial.mixedPadeExpDenom L M 1) k) :=
  padeForcingMatrix_eq_aeval_of_ord (Polynomial.isExpRationalOrder_mixedPadeExp_one L M) hk A

/-- Invertibility-free base identity $\mathbf{A} \mathbf{C}_0(\mathbf{A}) =
\mathbf{P}(\mathbf{A}) - \mathbf{Q}(\mathbf{A})$ for every matrix `A`. -/
theorem mul_padeForcingMatrix_zero (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) :
    A * padeForcingMatrix L M α A 0 =
      matrixMixedPadeNum L M α A - matrixMixedPadeDenom L M α A := by
  by_cases hA : IsUnit A
  · rw [padeForcingMatrix_zero_eq_inv_mul L M α hA, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]
  · have hc0 : (Polynomial.mixedPadeExpNum L M α - Polynomial.mixedPadeExpDenom L M α).coeff 0 =
        0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_zero_mixedPadeExpNum,
        Polynomial.eval_zero_mixedPadeExpDenom, sub_self]
    have hX0 := X_mul_divX_of_coeff_zero hc0
    rw [(padeForcingMatrix_def L M α A 0).2 hA, padeForcingPoly_zero]
    nth_rw 1 [← Polynomial.aeval_X (R := ℝ) A]
    rw [← map_mul, hX0, map_sub, ← matrixMixedPadeNum_def, ← matrixMixedPadeDenom_def]

private lemma mul_padeForcingMatrix_succ_of_ord {L M k p : ℕ} {α : ℝ}
    (h : Polynomial.IsExpRationalOrder (Polynomial.mixedPadeExpNum L M α)
      (Polynomial.mixedPadeExpDenom L M α) p) (hk : k + 1 ≤ p) (A : Matrix m m ℝ) :
    A * padeForcingMatrix L M α A (k + 1) =
      ((k + 1 : ℕ) : ℝ) • padeForcingMatrix L M α A k + (-1 / 2 : ℝ) ^ (k + 1) •
        (matrixMixedPadeNum L M α A - (-1 : ℝ) ^ (k + 1) • matrixMixedPadeDenom L M α A) := by
  rw [padeForcingMatrix_eq_aeval_of_ord h hk A,
    padeForcingMatrix_eq_aeval_of_ord h (Nat.le_of_succ_le hk) A]
  nth_rw 1 [← Polynomial.aeval_X (R := ℝ) A]
  rw [← map_mul, (X_mul_padeForcingPoly h).2 k hk, map_add, map_smul, map_mul,
    Polynomial.aeval_C, map_sub, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, ← matrixMixedPadeNum_def, ← matrixMixedPadeDenom_def]

/-- Invertibility-free recursive identity for `padeForcingMatrix` (`L ≤ M`, `α ∈ [0, 1]`,
`k + 1 ≤ L + M`). -/
theorem mul_padeForcingMatrix_succ {L M k : ℕ} (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hk : k + 1 ≤ L + M) (A : Matrix m m ℝ) :
    A * padeForcingMatrix L M α A (k + 1) =
      ((k + 1 : ℕ) : ℝ) • padeForcingMatrix L M α A k + (-1 / 2 : ℝ) ^ (k + 1) •
        (matrixMixedPadeNum L M α A - (-1 : ℝ) ^ (k + 1) • matrixMixedPadeDenom L M α A) :=
  mul_padeForcingMatrix_succ_of_ord (Polynomial.isExpRationalOrder_mixedPadeExp hLM
    (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne') hk A

/-- Invertibility-free recursive identity for `padeForcingMatrix` at $\alpha = 1$ for
`k + 1 ≤ 2 * M`. -/
theorem mul_padeForcingMatrix_succ_one (L M : ℕ) {k : ℕ} (hk : k + 1 ≤ 2 * M) (A : Matrix m m ℝ) :
    A * padeForcingMatrix L M 1 A (k + 1) =
      ((k + 1 : ℕ) : ℝ) • padeForcingMatrix L M 1 A k + (-1 / 2 : ℝ) ^ (k + 1) •
        (matrixMixedPadeNum L M 1 A - (-1 : ℝ) ^ (k + 1) • matrixMixedPadeDenom L M 1 A) :=
  mul_padeForcingMatrix_succ_of_ord (Polynomial.isExpRationalOrder_mixedPadeExp_one L M) hk A

end PadeForcingMatrix

/-! ### Operator-Norm Consistency Bounds for $\mathbf{Q}(\mathbf{A})\mathbf{B}_k(\mathbf{A})$ -/

section MatrixOperatorNorm

open scoped Matrix.Norms.Operator

private lemma norm_aeval_le_unit_ball {m : Type*} [Fintype m] [DecidableEq m] (P : ℝ[X]) :
    ∃ C ≥ 0, ∀ A : Matrix m m ℝ, ‖A‖ ≤ 1 → ‖Polynomial.aeval A P‖ ≤ C := by
  let M1 : ℝ := max 1 ‖(1 : Matrix m m ℝ)‖
  refine ⟨M1 * ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|,
    mul_nonneg (le_trans zero_le_one (le_max_left 1 _))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun A hA ↦ ?_⟩
  rw [Polynomial.aeval_eq_sum_range]; refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [norm_smul, Real.norm_eq_abs]
  have hpow : ‖A ^ i‖ ≤ M1 := by
    cases i with
    | zero => rw [pow_zero]; exact le_max_right 1 _
    | succ i =>
      exact (norm_pow_le' A (Nat.succ_pos i)).trans
        ((pow_le_one₀ (norm_nonneg A) hA).trans (le_max_left 1 _))
  exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans_eq (mul_comm _ _)

private lemma norm_phiSeries_sub_partialSum_le {m : Type*} [Fintype m] [DecidableEq m]
    (j N : ℕ) {A : Matrix m m ℝ} (hA : ‖A‖ ≤ 1) :
    ‖phiSeries j A - ∑ n ∈ Finset.range N, (((n + j)! : ℝ)⁻¹) • A ^ n‖ ≤
      max 1 ‖(1 : Matrix m m ℝ)‖ * Real.exp 1 * ‖A‖ ^ N := by
  let M1 : ℝ := max 1 ‖(1 : Matrix m m ℝ)‖
  have hhas : HasSum (fun n : ℕ ↦ (((n + j)! : ℝ)⁻¹) • A ^ n) (phiSeries j A) := by
    rw [phiSeries_eq_tsum ℝ]; refine Summable.hasSum (Summable.of_norm ?_)
    refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Nat.cast_pos.mpr n.factorial_pos)
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n j))) (norm_nonneg _)
  rw [← hhas.tsum_eq, ← hhas.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hexp1 : HasSum (fun t : ℕ ↦ ((t ! : ℝ)⁻¹) * (1 : ℝ) ^ t) (Real.exp 1) := by
    have hR := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) (1 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at hR; simpa only [smul_eq_mul] using hR
  refine tsum_of_norm_bounded ((hexp1.mul_left M1).mul_right (‖A‖ ^ N)) fun t ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hinv : (((t + N + j)! : ℝ)⁻¹) ≤ (t ! : ℝ)⁻¹ := inv_anti₀
    (Nat.cast_pos.mpr (Nat.factorial_pos t)) (by exact_mod_cast Nat.factorial_le (by omega))
  have hpow : ‖A ^ (t + N)‖ ≤ M1 * (1 : ℝ) ^ t * ‖A‖ ^ N := by
    by_cases htn : t + N = 0
    · obtain ⟨rfl, rfl⟩ : t = 0 ∧ N = 0 := ⟨by omega, by omega⟩; simp [M1]
    · calc ‖A ^ (t + N)‖ ≤ ‖A‖ ^ (t + N) := norm_pow_le' A (Nat.pos_of_ne_zero htn)
        _ = 1 * (‖A‖ ^ t * ‖A‖ ^ N) := by rw [pow_add, one_mul]
        _ ≤ M1 * ((1 : ℝ) ^ t * ‖A‖ ^ N) := mul_le_mul (le_max_left 1 _)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg A) hA t)
              (pow_nonneg (norm_nonneg A) N))
            (by positivity) (le_trans zero_le_one (le_max_left 1 _))
        _ = M1 * (1 : ℝ) ^ t * ‖A‖ ^ N := by ring
  exact (mul_le_mul hinv hpow (norm_nonneg _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

private lemma isBigO_padeDenom_mul_expForcingMatrix_sub_of_ord {m : Type*}
    [Fintype m] [DecidableEq m] {L M p k : ℕ} {α : ℝ}
    (h : Polynomial.IsExpRationalOrder (Polynomial.mixedPadeExpNum L M α)
      (Polynomial.mixedPadeExpDenom L M α) p) (hk : k ≤ p) :
    (fun A : Matrix m m ℝ ↦
        matrixMixedPadeDenom L M α A * expForcingMatrix A k - padeForcingMatrix L M α A k)
      =O[𝓝 0] (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (p - k)) := by
  let P := Polynomial.mixedPadeExpNum L M α; let Q := Polynomial.mixedPadeExpDenom L M α
  let M1 : ℝ := max 1 ‖(1 : Matrix m m ℝ)‖
  have hM1 : 0 ≤ M1 := le_trans zero_le_one (le_max_left 1 _)
  let w : ℕ → ℝ := fun j ↦ (Nat.choose k j : ℝ) * (j.factorial : ℝ) * (-1 / 2 : ℝ) ^ (k - j)
  let W : ℝ := ∑ j ∈ Finset.range (k + 1), |w j|; set N := p - k
  let E : ℝ[X] := ∑ n ∈ Finset.range N,
    Polynomial.C (PowerSeries.coeff n (expForcingPS k)) * Polynomial.X ^ n
  have hdvd : Polynomial.X ^ N ∣ Q * E - padeForcingPoly P Q k := by
    rw [Polynomial.X_pow_dvd_iff]; intro n hn
    have hmul_c : (Q * E).coeff n = PowerSeries.coeff n ((Q : PowerSeries ℝ) * expForcingPS k) := by
      rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hjN : ij.2 < N := lt_of_le_of_lt
        ((Nat.le_add_left ij.2 ij.1).trans (Finset.mem_antidiagonal.mp hij).le) hn
      have hEc : E.coeff ij.2 = PowerSeries.coeff ij.2 (expForcingPS k) := by
        dsimp [E]; rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hjN)]
      rw [Polynomial.coeff_coe, hEc]
    rw [Polynomial.coeff_sub, hmul_c, ← Polynomial.coeff_coe (R := ℝ) (padeForcingPoly P Q k) n,
      ← map_sub]
    exact coeff_padeDenom_mul_expForcingPS_sub_padeForcingPoly h hk hn
  obtain ⟨U, hU⟩ := hdvd; obtain ⟨CQ, hCQnn, hCQ⟩ := norm_aeval_le_unit_ball (m := m) Q
  obtain ⟨CU, _, hCU⟩ := norm_aeval_le_unit_ball (m := m) U
  refine Asymptotics.IsBigO.of_bound (CQ * (W * (M1 * Real.exp 1)) + M1 * CU) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix m m ℝ) one_pos] with A hA
  rw [Metric.mem_ball, dist_zero_right] at hA
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg A) _), matrixMixedPadeDenom_def,
    padeForcingMatrix_eq_aeval_of_ord h hk A]
  have hEeval : Polynomial.aeval A E = ∑ j ∈ Finset.range (k + 1),
      w j • ∑ n ∈ Finset.range N, (((n + (j + 1))! : ℝ)⁻¹) • A ^ n := by
    dsimp only [E]
    have hcf : ∀ n : ℕ, PowerSeries.coeff n (expForcingPS k) =
        ∑ j ∈ Finset.range (k + 1), w j * (((n + (j + 1))! : ℝ)⁻¹) := fun n ↦ by
      rw [expForcingPS, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [PowerSeries.coeff_smul, smul_eq_mul, coeff_phiPS]
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hcf,
      Finset.sum_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.smul_sum]
  have hBsub : ‖expForcingMatrix A k - Polynomial.aeval A E‖ ≤ W * (M1 * Real.exp 1) * ‖A‖ ^ N := by
    rw [expForcingMatrix_eq_sum_phiSeries, hEeval, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_; dsimp only [W]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hsub := norm_phiSeries_sub_partialSum_le (j + 1) N hA.le; dsimp only [w, M1]
    exact (mul_le_mul_of_nonneg_left hsub (abs_nonneg (w j))).trans_eq (mul_assoc _ _ _).symm
  have hrem1 : ‖Polynomial.aeval A Q * (expForcingMatrix A k - Polynomial.aeval A E)‖ ≤
      (CQ * (W * (M1 * Real.exp 1))) * ‖A‖ ^ N := (norm_mul_le _ _).trans
    ((mul_le_mul (hCQ A hA.le) hBsub (norm_nonneg _) hCQnn).trans_eq (by ring))
  have hpowN : ‖A ^ N‖ ≤ M1 * ‖A‖ ^ N := by
    by_cases hN : N = 0
    · simp [hN, M1]
    · exact (norm_pow_le' A (Nat.pos_of_ne_zero hN)).trans
        (le_mul_of_one_le_left (pow_nonneg (norm_nonneg A) N) (le_max_left 1 _))
  have hrem2 : ‖Polynomial.aeval A (Q * E - padeForcingPoly P Q k)‖ ≤ M1 * CU * ‖A‖ ^ N := by
    rw [hU, map_mul, map_pow, Polynomial.aeval_X]
    exact (norm_mul_le _ _).trans ((mul_le_mul hpowN (hCU A hA.le) (norm_nonneg _)
      (mul_nonneg hM1 (pow_nonneg (norm_nonneg A) N))).trans_eq (by ring))
  have hid : Polynomial.aeval A Q * expForcingMatrix A k -
        Polynomial.aeval A (padeForcingPoly P Q k) = Polynomial.aeval A Q *
        (expForcingMatrix A k - Polynomial.aeval A E) +
        Polynomial.aeval A (Q * E - padeForcingPoly P Q k) := by
    rw [map_sub, map_mul, mul_sub]; abel
  linarith [hid ▸ norm_add_le (Polynomial.aeval A Q * (expForcingMatrix A k - Polynomial.aeval A E))
    (Polynomial.aeval A (Q * E - padeForcingPoly P Q k)), hrem1, hrem2]

/-- Mixed-order Padé forcing matrix residual bound: for `L ≤ M`, $\alpha \in [0, 1]$, and
`k ≤ L + M`, $\mathbf{Q}(\mathbf{A})\mathbf{B}_k(\mathbf{A}) - \mathbf{C}_k(\mathbf{A}) =
O(\|\mathbf{A}\|^{L+M-k})$ as $\mathbf{A} \to \mathbf{0}$. -/
theorem isBigO_padeDenom_mul_expForcingMatrix_sub_padeForcingMatrix {m : Type*}
    [Fintype m] [DecidableEq m] {L M k : ℕ} (hLM : L ≤ M) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hk : k ≤ L + M) :
    (fun A : Matrix m m ℝ ↦
        matrixMixedPadeDenom L M α A * expForcingMatrix A k - padeForcingMatrix L M α A k)
      =O[𝓝 0] (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (L + M - k)) :=
  isBigO_padeDenom_mul_expForcingMatrix_sub_of_ord (Polynomial.isExpRationalOrder_mixedPadeExp hLM
    (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne') hk

/-- Diagonal ($\alpha = 1$) Padé forcing matrix residual bound for `k ≤ 2 * M`. -/
theorem isBigO_padeDenom_mul_expForcingMatrix_sub_padeForcingMatrix_one {m : Type*}
    [Fintype m] [DecidableEq m] (L M : ℕ) {k : ℕ} (hk : k ≤ 2 * M) :
    (fun A : Matrix m m ℝ ↦
        matrixMixedPadeDenom L M 1 A * expForcingMatrix A k - padeForcingMatrix L M 1 A k)
      =O[𝓝 0] (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (2 * M - k)) :=
  isBigO_padeDenom_mul_expForcingMatrix_sub_of_ord
    (Polynomial.isExpRationalOrder_mixedPadeExp_one L M) hk

end MatrixOperatorNorm

/-! ### Mixed-Order Padé Stepping Equation, Trajectory, and Step-Consistency Defect -/

section SteppingScheme

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Right-hand side $\mathbf{b}_n$ (`eq:PadeStepping`, `eq:PadeStepping_b`). -/
noncomputable def padeSteppingRHS (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (zPrev : m → ℝ)
    (pf : ℕ) (Ftilde : ℕ → m → ℝ) : m → ℝ :=
  matrixMixedPadeNum L M α A *ᵥ zPrev +
    ∑ k ∈ Finset.range (pf + 1), padeForcingMatrix L M α A k *ᵥ Ftilde k

theorem padeSteppingRHS_def (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (zPrev : m → ℝ) (pf : ℕ)
    (Ftilde : ℕ → m → ℝ) : padeSteppingRHS L M α A zPrev pf Ftilde = matrixMixedPadeNum L M α A *ᵥ
      zPrev + ∑ k ∈ Finset.range (pf + 1), padeForcingMatrix L M α A k *ᵥ Ftilde k := rfl

@[simp, grind =] theorem padeSteppingRHS_zero_forcing (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ)
    (zPrev : m → ℝ) (pf : ℕ) :
    padeSteppingRHS L M α A zPrev pf 0 = matrixMixedPadeNum L M α A *ᵥ zPrev := by
  simp [padeSteppingRHS_def]

/-- Implicit mixed-order Padé stepping equation $\mathbf{Q}(\mathbf{A})\mathbf{z}_n =
\mathbf{b}_n$ (`eq:PadeStepping`). -/
def IsPadeSteppingEq (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (zNext zPrev : m → ℝ) (pf : ℕ)
    (Ftilde : ℕ → m → ℝ) : Prop :=
  matrixMixedPadeDenom L M α A *ᵥ zNext = padeSteppingRHS L M α A zPrev pf Ftilde

theorem isPadeSteppingEq_def (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (zNext zPrev : m → ℝ)
    (pf : ℕ) (Ftilde : ℕ → m → ℝ) : IsPadeSteppingEq L M α A zNext zPrev pf Ftilde =
      (matrixMixedPadeDenom L M α A *ᵥ zNext = padeSteppingRHS L M α A zPrev pf Ftilde) := rfl

@[simp, grind =] theorem isPadeSteppingEq_iff (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ)
    (zNext zPrev : m → ℝ) (pf : ℕ) (Ftilde : ℕ → m → ℝ) :
    IsPadeSteppingEq L M α A zNext zPrev pf Ftilde ↔
      matrixMixedPadeDenom L M α A *ᵥ zNext = padeSteppingRHS L M α A zPrev pf Ftilde := Iff.rfl

/-- Single explicit Padé time step $\mathbf{z}_n = \mathbf{Q}(\mathbf{A})^{-1} \mathbf{b}_n$. -/
noncomputable def padeStep (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (zPrev : m → ℝ) (pf : ℕ)
    (Ftilde : ℕ → m → ℝ) : m → ℝ :=
  (matrixMixedPadeDenom L M α A)⁻¹ *ᵥ padeSteppingRHS L M α A zPrev pf Ftilde

theorem padeStep_def (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (zPrev : m → ℝ) (pf : ℕ)
    (Ftilde : ℕ → m → ℝ) : padeStep L M α A zPrev pf Ftilde =
      (matrixMixedPadeDenom L M α A)⁻¹ *ᵥ padeSteppingRHS L M α A zPrev pf Ftilde := rfl

@[simp, grind =] theorem padeStep_zero_forcing (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ)
    (zPrev : m → ℝ) (pf : ℕ) : padeStep L M α A zPrev pf 0 =
      (matrixMixedPadeDenom L M α A)⁻¹ *ᵥ (matrixMixedPadeNum L M α A *ᵥ zPrev) := by
  rw [padeStep_def, padeSteppingRHS_zero_forcing]

/-- Whenever $\mathbf{Q}(\mathbf{A})$ is invertible, `padeStep` solves `IsPadeSteppingEq`. -/
theorem isPadeSteppingEq_padeStep {L M : ℕ} {α : ℝ} {A : Matrix m m ℝ}
    (hQ : IsUnit (matrixMixedPadeDenom L M α A)) (zPrev : m → ℝ) (pf : ℕ) (Ftilde : ℕ → m → ℝ) :
    IsPadeSteppingEq L M α A (padeStep L M α A zPrev pf Ftilde) zPrev pf Ftilde := by
  rw [isPadeSteppingEq_iff, padeStep_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ), Matrix.one_mulVec]

/-- Equivalence between `IsPadeSteppingEq` and `zNext = padeStep ...` for invertible
$\mathbf{Q}(\mathbf{A})$. -/
theorem isPadeSteppingEq_iff_eq_padeStep {L M : ℕ} {α : ℝ} {A : Matrix m m ℝ}
    (hQ : IsUnit (matrixMixedPadeDenom L M α A)) (zNext zPrev : m → ℝ) (pf : ℕ)
    (Ftilde : ℕ → m → ℝ) :
    IsPadeSteppingEq L M α A zNext zPrev pf Ftilde ↔ zNext = padeStep L M α A zPrev pf Ftilde := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isPadeSteppingEq_padeStep hQ zPrev pf Ftilde⟩
  rw [isPadeSteppingEq_iff] at h
  have hinv := congrArg (fun v ↦ (matrixMixedPadeDenom L M α A)⁻¹ *ᵥ v) h
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ),
    Matrix.one_mulVec] at hinv

/-- Multi-step mixed-order Padé trajectory starting at `z0`. -/
noncomputable def padeTrajectory (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (z0 : m → ℝ) (pf : ℕ)
    (Ftilde : ℕ → ℕ → m → ℝ) : ℕ → m → ℝ
  | 0 => z0
  | n + 1 => padeStep L M α A (padeTrajectory L M α A z0 pf Ftilde n) pf (Ftilde n)

@[simp, grind =] theorem padeTrajectory_zero (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (z0 : m → ℝ)
    (pf : ℕ) (Ftilde : ℕ → ℕ → m → ℝ) : padeTrajectory L M α A z0 pf Ftilde 0 = z0 := rfl

@[simp, grind =] theorem padeTrajectory_succ (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) (z0 : m → ℝ)
    (pf : ℕ) (Ftilde : ℕ → ℕ → m → ℝ) (n : ℕ) : padeTrajectory L M α A z0 pf Ftilde (n + 1) =
      padeStep L M α A (padeTrajectory L M α A z0 pf Ftilde n) pf (Ftilde n) := rfl

/-- Every transition of `padeTrajectory` solves `IsPadeSteppingEq` when $\mathbf{Q}(\mathbf{A})$
is invertible. -/
theorem isPadeSteppingEq_padeTrajectory {L M : ℕ} {α : ℝ} {A : Matrix m m ℝ}
    (hQ : IsUnit (matrixMixedPadeDenom L M α A)) (z0 : m → ℝ) (pf : ℕ)
    (Ftilde : ℕ → ℕ → m → ℝ) (n : ℕ) :
    IsPadeSteppingEq L M α A (padeTrajectory L M α A z0 pf Ftilde (n + 1))
      (padeTrajectory L M α A z0 pf Ftilde n) pf (Ftilde n) :=
  isPadeSteppingEq_padeStep hQ _ pf (Ftilde n)

private lemma padeDenom_mulVec_sum_sub_padeSteppingRHS (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ)
    (z0 : m → ℝ) (pf : ℕ) (Ftilde : ℕ → m → ℝ) :
    matrixMixedPadeDenom L M α A *ᵥ (NormedSpace.exp A *ᵥ z0 + ∑ k ∈ Finset.range (pf + 1),
        expForcingMatrix A k *ᵥ Ftilde k) - padeSteppingRHS L M α A z0 pf Ftilde =
      (matrixMixedPadeDenom L M α A * NormedSpace.exp A - matrixMixedPadeNum L M α A) *ᵥ z0 +
        ∑ k ∈ Finset.range (pf + 1), (matrixMixedPadeDenom L M α A * expForcingMatrix A k -
          padeForcingMatrix L M α A k) *ᵥ Ftilde k := by
  rw [padeSteppingRHS_def, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  simp_rw [Matrix.mulVec_mulVec, Matrix.sub_mulVec]; rw [Finset.sum_sub_distrib]; abel

/-- Exact step-consistency defect identity for midpoint-polynomial forcing. -/
theorem padeDenom_mulVec_duhamel_sub_padeSteppingRHS (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ)
    (z0 : m → ℝ) (pf : ℕ) (F : ℝ → m → ℝ) (Ftilde : ℕ → m → ℝ)
    (hF : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      F τ = ∑ k ∈ Finset.range (pf + 1), (τ - 1 / 2 : ℝ) ^ k • Ftilde k) :
    matrixMixedPadeDenom L M α A *ᵥ (NormedSpace.exp A *ᵥ z0 +
          ∫ τ in (0 : ℝ)..1, NormedSpace.exp ((1 - τ) • A) *ᵥ F τ) -
        padeSteppingRHS L M α A z0 pf Ftilde =
      (matrixMixedPadeDenom L M α A * NormedSpace.exp A - matrixMixedPadeNum L M α A) *ᵥ z0 +
        ∑ k ∈ Finset.range (pf + 1), (matrixMixedPadeDenom L M α A * expForcingMatrix A k -
          padeForcingMatrix L M α A k) *ᵥ Ftilde k := by
  rw [duhamel_polyMidpoint_eq A z0 pf F Ftilde hF]
  exact padeDenom_mulVec_sum_sub_padeSteppingRHS L M α A z0 pf Ftilde

/-- Specialization of `padeDenom_mulVec_duhamel_sub_padeSteppingRHS` to `stateSpaceDuhamel`. -/
theorem padeDenom_mulVec_stateSpaceDuhamel_sub_padeSteppingRHS {n : Type*} [Fintype n]
    [DecidableEq n] (L M : ℕ) (α : ℝ) (M₀ C K : Matrix n n ℝ) (f : ℝ → n → ℝ)
    (z0 : n ⊕ n → ℝ) (t0 dt : ℝ) (pf : ℕ) (ftilde : ℕ → n → ℝ)
    (hf : ∀ τ ∈ Set.Icc (0 : ℝ) 1, f (dimensionlessTime t0 dt τ) =
      ∑ k ∈ Finset.range (pf + 1), (τ - 1 / 2 : ℝ) ^ k • ftilde k) :
    let A := stateSpaceMatrix M₀ C K dt; let Ftilde := fun k ↦ stateSpaceForce M₀ dt (ftilde k)
    matrixMixedPadeDenom L M α A *ᵥ stateSpaceDuhamel M₀ C K f z0 t0 dt 1 -
        padeSteppingRHS L M α A z0 pf Ftilde =
      (matrixMixedPadeDenom L M α A * NormedSpace.exp A - matrixMixedPadeNum L M α A) *ᵥ z0 +
        ∑ k ∈ Finset.range (pf + 1), (matrixMixedPadeDenom L M α A * expForcingMatrix A k -
          padeForcingMatrix L M α A k) *ᵥ Ftilde k := by
  intro A Ftilde; rw [stateSpaceDuhamel_one_of_polyMidpoint M₀ C K f z0 t0 dt pf ftilde hf]
  exact padeDenom_mulVec_sum_sub_padeSteppingRHS L M α A z0 pf Ftilde

end SteppingScheme

/-! ### Root Factorizations and Successive Linear Solves (`eq:Qfactor`, `eq:SteppingSuccessive`) -/

section RootFactorization

private lemma prod_fin_eq_list_prod {R : Type*} [CommMonoid R] {n : ℕ} (f : Fin n → R) :
    (∏ j : Fin n, f j) = (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ k ih => rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, ih]

/-- Complex root factorization of `Polynomial.mixedPadeExpDenom L M α`. -/
theorem exists_roots_mixedPadeExpDenom (L M : ℕ) (α : ℝ) :
    ∃ r : Fin M → ℂ, (Polynomial.mixedPadeExpDenom L M α).map (algebraMap ℝ ℂ) =
      ∏ j : Fin M, (Polynomial.C (r j) - Polynomial.X) := by
  let Qc : ℂ[X] := (Polynomial.mixedPadeExpDenom L M α).map (algebraMap ℝ ℂ)
  have hQc_deg : Qc.natDegree = M := by
    dsimp [Qc]; rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.natDegree_mixedPadeExpDenom]
  have hQc_lc : Qc.leadingCoeff = (-1 : ℂ) ^ M := by
    rw [Polynomial.leadingCoeff, hQc_deg]; dsimp [Qc]
    rw [Polynomial.coeff_map, Polynomial.coeff_M_mixedPadeExpDenom]; simp
  have hsplits : Qc.Splits := IsAlgClosed.splits Qc
  have hlen : Qc.roots.toList.length = M := by
    rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots, hQc_deg]
  let r : Fin M → ℂ := fun j ↦ Qc.roots.toList[j.cast hlen.symm]
  refine ⟨r, ?_⟩
  have hlist : Qc.roots.toList = List.ofFn fun i : Fin Qc.roots.toList.length ↦
      Qc.roots.toList[i] := (List.ofFn_getElem).symm
  have hprod : Qc = Polynomial.C Qc.leadingCoeff *
      ∏ j : Fin M, (Polynomial.X - Polynomial.C (r j)) := by
    conv_lhs => rw [hsplits.eq_prod_roots, ← Multiset.coe_toList Qc.roots, hlist]
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    exact congrArg (Polynomial.C Qc.leadingCoeff * ·) (Equiv.prod_comp (finCongr hlen.symm)
      (fun i ↦ Polynomial.X - Polynomial.C (Qc.roots.toList[i]))).symm
  have hone : Polynomial.C ((-1 : ℂ) ^ M) = ∏ _ : Fin M, Polynomial.C (-1 : ℂ) := by
    rw [Finset.prod_const, Finset.card_fin, ← map_pow]
  change Qc = _; rw [hprod, hQc_lc, hone, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [map_neg, map_one]; ring

/-- Right-half-plane root positivity for `Polynomial.mixedPadeExpDenom` in the Ehle regime. -/
theorem exists_posRe_roots_mixedPadeExpDenom {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ r : Fin M → ℂ, (∀ j : Fin M, 0 < (r j).re) ∧
      (Polynomial.mixedPadeExpDenom L M α).map (algebraMap ℝ ℂ) =
        ∏ j : Fin M, (Polynomial.C (r j) - Polynomial.X) := by
  obtain ⟨r, hr⟩ := exists_roots_mixedPadeExpDenom L M α; refine ⟨r, fun j ↦ ?_, hr⟩
  have hroot : Polynomial.aeval (r j) (Polynomial.mixedPadeExpDenom L M α) = 0 := by
    have hev := congrArg (Polynomial.eval (r j)) hr
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp)] at hev
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hev
  by_contra! hle; exact Polynomial.aeval_mixedPadeExpDenom_ne_zero hM hML hLM hα0 hα1 hle hroot

/-- Complex root product factorization (`eq:Qfactor`) for `matrixMixedPadeDenom` via `List.ofFn`
with $\mathrm{Re}\,r_j > 0$ throughout $1 \le M$, $M - 2 \le L \le M$, $\alpha \in [0, 1]$. -/
theorem matrixMixedPadeDenom_map_eq_prod {m : Type*} [Fintype m] [DecidableEq m]
    {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Matrix m m ℝ) :
    ∃ r : Fin M → ℂ, (∀ j : Fin M, 0 < (r j).re) ∧
      (matrixMixedPadeDenom L M α A).map (algebraMap ℝ ℂ) =
        (List.ofFn fun j : Fin M ↦ r j • (1 : Matrix m m ℂ) - A.map (algebraMap ℝ ℂ)).prod := by
  obtain ⟨r, hr_pos, hr_eq⟩ := exists_posRe_roots_mixedPadeExpDenom hM hML hLM hα0 hα1
  let fC : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hcomp : fC.mapMatrix.comp (algebraMap ℝ (Matrix m m ℝ)) =
      (algebraMap ℂ (Matrix m m ℂ)).comp fC := by
    ext x i j; by_cases hij : i = j <;> simp [fC, Algebra.algebraMap_eq_smul_one, hij]
  have haeval : (matrixMixedPadeDenom L M α A).map fC =
      Polynomial.aeval (A.map fC) ((Polynomial.mixedPadeExpDenom L M α).map fC) := by
    rw [matrixMixedPadeDenom_def, Polynomial.aeval_def, Polynomial.aeval_def]
    change fC.mapMatrix (Polynomial.eval₂ (algebraMap ℝ (Matrix m m ℝ)) A _) =
      Polynomial.eval₂ (algebraMap ℂ (Matrix m m ℂ)) (fC.mapMatrix A) _
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, hcomp]
  refine ⟨r, hr_pos, ?_⟩
  rw [haeval, hr_eq, prod_fin_eq_list_prod, map_list_prod, List.map_ofFn]
  congr 2; ext j; simp [fC, Algebra.algebraMap_eq_smul_one]

private lemma exists_real_complex_pairs_aux :
    ∀ (d : ℕ) (P : ℝ[X]), P.natDegree = d → P.leadingCoeff = (-1 : ℝ) ^ d →
      ∃ (nr nc : ℕ) (rr : Fin nr → ℝ) (rc : Fin nc → ℂ), nr + 2 * nc = d ∧
        P = (∏ i : Fin nr, (Polynomial.C (rr i) - Polynomial.X)) *
          (∏ j : Fin nc, (Polynomial.X ^ 2 -
            Polynomial.C (2 * (rc j).re) * Polynomial.X + Polynomial.C (‖rc j‖ ^ 2))) ∧
        (∀ j : Fin nc, (rc j).im ≠ 0) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hdeg hlc
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact pow_ne_zero d (neg_ne_zero.mpr one_ne_zero) hlc.symm
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hP1 : P = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
        simp only [Polynomial.leadingCoeff, hdeg] at hlc; rw [hlc, pow_zero, map_one]
      exact ⟨0, 0, Fin.elim0, Fin.elim0, rfl, by simp [hP1], fun j ↦ j.elim0⟩
    · have hPc_deg : 0 < (P.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.degree_eq_natDegree hP_ne, hdeg]; exact_mod_cast hd_pos
      obtain ⟨z, hz_root⟩ := Complex.exists_root hPc_deg
      have hz_aeval : Polynomial.aeval z P = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hz_root
      by_cases hzim : z.im = 0
      · have hz_real : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hzim]
        have hroot_r : P.IsRoot z.re := by
          apply (algebraMap ℝ ℂ).injective
          rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
          simpa [hz_real] using hz_aeval
        let L : ℝ[X] := Polynomial.C z.re - Polynomial.X
        have hL_eq : L = -(Polynomial.X - Polynomial.C z.re) := by dsimp [L]; ring
        have hL_deg : L.natDegree = 1 := by rw [hL_eq, Polynomial.natDegree_neg]; simp
        have hL_lc : L.leadingCoeff = -1 := by
          rw [hL_eq, Polynomial.leadingCoeff_neg, (Polynomial.monic_X_sub_C z.re).leadingCoeff]
        have hL_ne : L ≠ 0 := fun h0 ↦ by simp [h0] at hL_lc
        obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_r; let P' := -Q
        have hP' : P = L * P' := by dsimp [L, P']; rw [hQ]; ring
        have hP'_ne : P' ≠ 0 := fun h0 ↦ hP_ne (by rw [hP', h0, mul_zero])
        have hP'_deg : P'.natDegree = d - 1 := by
          have hm := congrArg Polynomial.natDegree hP'
          rw [Polynomial.natDegree_mul hL_ne hP'_ne, hL_deg, hdeg] at hm; omega
        have hP'_lc : P'.leadingCoeff = (-1 : ℝ) ^ (d - 1) := by
          have hm := congrArg Polynomial.leadingCoeff hP'
          rw [Polynomial.leadingCoeff_mul, hL_lc, hlc] at hm
          have hpow : (-1 : ℝ) ^ d = (-1 : ℝ) * (-1 : ℝ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
          linarith
        obtain ⟨nr, nc, rr, rc, hdim, hP'fac, hrc⟩ := ih (d - 1) (by omega) P' hP'_deg hP'_lc
        refine ⟨nr + 1, nc, Fin.cons z.re rr, rc, by omega, ?_, hrc⟩
        rw [hP', hP'fac, Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring
      · obtain ⟨P', hP'⟩ := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero P hz_aeval hzim
        let Qz : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X +
          Polynomial.C (‖z‖ ^ 2)
        have htail_deg : (-(Polynomial.C (2 * z.re) * Polynomial.X) +
            Polynomial.C (‖z‖ ^ 2)).natDegree < 2 := by
          refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by simp))
          rw [Polynomial.natDegree_neg]
          exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
        have hQz_deg : Qz.natDegree = 2 := by
          rw [show Qz = Polynomial.X ^ 2 + (-(Polynomial.C (2 * z.re) * Polynomial.X) +
            Polynomial.C (‖z‖ ^ 2)) by dsimp [Qz]; ring]
          exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using htail_deg)).trans
            (by simp)
        have hQz_lc : Qz.leadingCoeff = 1 := by
          rw [Polynomial.leadingCoeff, hQz_deg]; simp only [Qz, Polynomial.coeff_add,
            Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
            Polynomial.coeff_C_mul_X]; norm_num
        have hQz_ne : Qz ≠ 0 := fun h0 ↦ by simp [h0] at hQz_lc
        have hP'_ne : P' ≠ 0 := fun h0 ↦ hP_ne (by rw [hP', h0, mul_zero])
        have hm_deg := congrArg Polynomial.natDegree hP'
        rw [Polynomial.natDegree_mul hQz_ne hP'_ne, hQz_deg, hdeg] at hm_deg
        have hP'_lc : P'.leadingCoeff = (-1 : ℝ) ^ (d - 2) := by
          have hm := congrArg Polynomial.leadingCoeff hP'
          rw [Polynomial.leadingCoeff_mul, hQz_lc, one_mul, hlc] at hm
          have hpow : (-1 : ℝ) ^ d = (-1 : ℝ) ^ (d - 2) := by
            conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add, neg_one_sq, mul_one]
          exact hm.symm.trans hpow
        obtain ⟨nr, nc, rr, rc, hdim, hP'fac, hrc⟩ := ih (d - 2) (by omega) P' (by omega) hP'_lc
        refine ⟨nr, nc + 1, rr, Fin.cons z rc, by omega, ?_, fun j ↦ ?_⟩
        · rw [hP', hP'fac, Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]; change Qz * _ = _; ring
        · cases j using Fin.cases with | zero => exact hzim | succ j => exact hrc j

/-- Real linear and complex-conjugate quadratic pair factorization of
`Polynomial.mixedPadeExpDenom L M α` in `ℝ[X]`. -/
theorem exists_real_complex_pairs_mixedPadeExpDenom (L M : ℕ) (α : ℝ) :
    ∃ (nr nc : ℕ) (rr : Fin nr → ℝ) (rc : Fin nc → ℂ),
      nr + 2 * nc = M ∧ (∀ j : Fin nc, (rc j).im ≠ 0) ∧
      Polynomial.mixedPadeExpDenom L M α =
        (∏ i : Fin nr, (Polynomial.C (rr i) - Polynomial.X)) *
          (∏ j : Fin nc, (Polynomial.X ^ 2 -
            Polynomial.C (2 * (rc j).re) * Polynomial.X + Polynomial.C (‖rc j‖ ^ 2))) := by
  have hdeg := Polynomial.natDegree_mixedPadeExpDenom L M α
  have hlc : (Polynomial.mixedPadeExpDenom L M α).leadingCoeff = (-1 : ℝ) ^ M := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_M_mixedPadeExpDenom]
  obtain ⟨nr, nc, rr, rc, hdim, hfac, him⟩ :=
    exists_real_complex_pairs_aux M (Polynomial.mixedPadeExpDenom L M α) hdeg hlc
  exact ⟨nr, nc, rr, rc, hdim, him, hfac⟩

/-- Real linear and complex-conjugate quadratic pair factorization with positive real parts in the
Ehle regime $1 \le M$, $M - 2 \le L \le M$, $\alpha \in [0, 1]$. -/
theorem exists_posRe_real_complex_pairs_mixedPadeExpDenom {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (nr nc : ℕ) (rr : Fin nr → ℝ) (rc : Fin nc → ℂ),
      nr + 2 * nc = M ∧ (∀ i : Fin nr, 0 < rr i) ∧
      (∀ j : Fin nc, 0 < (rc j).re ∧ (rc j).im ≠ 0) ∧
      Polynomial.mixedPadeExpDenom L M α =
        (∏ i : Fin nr, (Polynomial.C (rr i) - Polynomial.X)) *
          (∏ j : Fin nc, (Polynomial.X ^ 2 -
            Polynomial.C (2 * (rc j).re) * Polynomial.X + Polynomial.C (‖rc j‖ ^ 2))) := by
  obtain ⟨nr, nc, rr, rc, hdim, him, hfac⟩ := exists_real_complex_pairs_mixedPadeExpDenom L M α
  refine ⟨nr, nc, rr, rc, hdim, fun i ↦ ?_, fun j ↦ ⟨?_, him j⟩, hfac⟩
  · have hroot : Polynomial.aeval (rr i : ℂ) (Polynomial.mixedPadeExpDenom L M α) = 0 := by
      rw [hfac, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_mul]
    by_contra! hle
    exact Polynomial.aeval_mixedPadeExpDenom_ne_zero hM hML hLM hα0 hα1 (by simpa using hle) hroot
  · have hroot : Polynomial.aeval (rc j) (Polynomial.mixedPadeExpDenom L M α) = 0 := by
      rw [hfac, map_mul, map_prod, map_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
      have hsum : ((2 * (rc j).re : ℝ) : ℂ) = rc j + starRingEnd ℂ (rc j) := by
        rw [Complex.add_conj]
      have hnorm : ((‖rc j‖ ^ 2 : ℝ) : ℂ) = rc j * starRingEnd ℂ (rc j) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Complex.coe_algebraMap]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, hsum, hnorm]; ring
    by_contra! hle; exact Polynomial.aeval_mixedPadeExpDenom_ne_zero hM hML hLM hα0 hα1 hle hroot

/-- Real matrix factorization of `matrixMixedPadeDenom L M α A` into ordered `List.ofFn` products
of linear real-root factors and quadratic conjugate-pair factors in the Ehle regime. -/
theorem matrixMixedPadeDenom_eq_prod_real_complex_pairs {m : Type*} [Fintype m] [DecidableEq m]
    {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Matrix m m ℝ) :
    ∃ (nr nc : ℕ) (rr : Fin nr → ℝ) (rc : Fin nc → ℂ),
      nr + 2 * nc = M ∧ (∀ i : Fin nr, 0 < rr i) ∧
      (∀ j : Fin nc, 0 < (rc j).re ∧ (rc j).im ≠ 0) ∧
      matrixMixedPadeDenom L M α A =
        (List.ofFn fun i : Fin nr ↦ rr i • (1 : Matrix m m ℝ) - A).prod *
          (List.ofFn fun j : Fin nc ↦
            A ^ 2 - (2 * (rc j).re) • A + (‖rc j‖ ^ 2) • (1 : Matrix m m ℝ)).prod := by
  obtain ⟨nr, nc, rr, rc, hdim, hrr, hrc, hfac⟩ :=
    exists_posRe_real_complex_pairs_mixedPadeExpDenom hM hML hLM hα0 hα1
  refine ⟨nr, nc, rr, rc, hdim, hrr, hrc, ?_⟩
  rw [matrixMixedPadeDenom_def, hfac, map_mul, prod_fin_eq_list_prod, prod_fin_eq_list_prod,
    map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  congr 1
  · congr 2; ext i; simp [Algebra.algebraMap_eq_smul_one]
  · congr 2; ext j
    simp only [Function.comp_apply, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [smul_smul, smul_pow, one_pow]

/-- Equivalence between a sequential matrix product system
`(List.ofFn fun j : Fin M ↦ r j • 1 - Ac).prod *ᵥ zNext = bn` and the $M$-stage successive
linear solve (`eq:SteppingSuccessive`). -/
theorem prod_sub_mulVec_eq_iff_exists_stages {m : Type*} [Fintype m] [DecidableEq m]
    {M : ℕ} (r : Fin M → ℂ) (Ac : Matrix m m ℂ) (zNext bn : m → ℂ) :
    (List.ofFn fun j : Fin M ↦ r j • (1 : Matrix m m ℂ) - Ac).prod *ᵥ zNext = bn ↔
      ∃ z : Fin (M + 1) → m → ℂ, z 0 = bn ∧ z (Fin.last M) = zNext ∧
        ∀ j : Fin M, (r j • (1 : Matrix m m ℂ) - Ac) *ᵥ z j.succ = z j.castSucc := by
  induction M generalizing zNext with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]
    exact ⟨fun h ↦ ⟨fun _ ↦ zNext, h, rfl, fun j ↦ j.elim0⟩,
      fun ⟨_, hz0, hzlast, _⟩ ↦ hzlast.symm.trans hz0⟩
  | succ k ih =>
    rw [List.ofFn_succ', List.prod_concat, ← Matrix.mulVec_mulVec,
      ih (fun j ↦ r j.castSucc) ((r (Fin.last k) • (1 : Matrix m m ℂ) - Ac) *ᵥ zNext)]
    constructor
    · rintro ⟨z', hz'0, hz'last, hz'step⟩
      refine ⟨Fin.snoc z' zNext, ?_, by simp, fun j ↦ ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hz'0]
      · cases j using Fin.lastCases with
        | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hz'last]
        | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hz'step i
    · rintro ⟨z, hz0, hzlast, hzstep⟩
      refine ⟨fun i ↦ z i.castSucc, ?_, ?_, fun j ↦ ?_⟩
      · simpa only [Fin.castSucc_zero] using hz0
      · have hlast := hzstep (Fin.last k); rw [Fin.succ_last, hzlast] at hlast; exact hlast.symm
      · have hj := hzstep j.castSucc; rwa [Fin.succ_castSucc] at hj

end RootFactorization

/-! ### Real-Root and Complex-Conjugate-Pair Block Reductions -/

section BlockReductions

private lemma stateSpaceMatrix_block_iff_aux {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (f : ℝ →+* K) {M₀ C K₀ : Matrix n n ℝ} (hM₀ : IsUnit M₀) (dt : ℝ) {r : K} (hr : r ≠ 0)
    (x1 x2 g1 g2 : n → K) :
    (r • (1 : Matrix (n ⊕ n) (n ⊕ n) K) - (stateSpaceMatrix M₀ C K₀ dt).map f) *ᵥ
        Sum.elim x1 x2 = Sum.elim g1 g2 ↔
      (r ^ 2 • M₀.map f + (r * f dt) • C.map f + (f dt) ^ 2 • K₀.map f) *ᵥ x1 =
        r • (M₀.map f *ᵥ g1) - (f dt) ^ 2 • (K₀.map f *ᵥ g2) ∧ x2 = r⁻¹ • (x1 + g2) := by
  have hMdet : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det M₀).mp hM₀
  have hMf_unit : IsUnit (M₀.map f) := by
    rw [Matrix.isUnit_iff_isUnit_det]; change IsUnit (f.mapMatrix M₀).det
    rw [← RingHom.map_det]; exact RingHom.isUnit_map f hMdet
  have hMf_mul_inv : M₀.map f * (M₀⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M₀ hMdet,
      Matrix.map_one f (map_zero f) (map_one f)]
  have hA_mulVec : (stateSpaceMatrix M₀ C K₀ dt).map f *ᵥ Sum.elim x1 x2 = Sum.elim
      (-(f dt • ((M₀⁻¹).map f *ᵥ (C.map f *ᵥ x1))) -
        (f dt) ^ 2 • ((M₀⁻¹).map f *ᵥ (K₀.map f *ᵥ x2))) x1 := by
    rw [stateSpaceMatrix_def]
    have hmap : (Matrix.fromBlocks (-(dt • (M₀⁻¹ * C))) (-(dt ^ 2 • (M₀⁻¹ * K₀)))
        (1 : Matrix n n ℝ) (0 : Matrix n n ℝ)).map f = Matrix.fromBlocks
        (-(f dt • ((M₀⁻¹).map f * C.map f))) (-((f dt) ^ 2 • ((M₀⁻¹).map f * K₀.map f)))
        (1 : Matrix n n K) (0 : Matrix n n K) := by
      ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Finset.mul_sum, Matrix.one_apply]
    rw [hmap, Matrix.fromBlocks_mulVec]
    simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
  have hblk : (r • (1 : Matrix (n ⊕ n) (n ⊕ n) K) - (stateSpaceMatrix M₀ C K₀ dt).map f) *ᵥ
        Sum.elim x1 x2 = Sum.elim (r • x1 + f dt • ((M₀⁻¹).map f *ᵥ (C.map f *ᵥ x1)) +
        (f dt) ^ 2 • ((M₀⁻¹).map f *ᵥ (K₀.map f *ᵥ x2))) (r • x2 - x1) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA_mulVec]
    ext (i | i) <;> simp [sub_eq_add_neg]; ring
  have hSum_eq : ∀ a b c d : n → K, Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d := fun a b c d ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun i ↦ congr_fun h (Sum.inr i)⟩,
     fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  rw [hblk, hSum_eq]
  have hrow2 : r • x2 - x1 = g2 ↔ x2 = r⁻¹ • (x1 + g2) :=
    ⟨fun h2 ↦ by
      have h3 := congrArg (fun v ↦ r⁻¹ • v) (eq_add_of_sub_eq' h2)
      rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at h3,
     fun h2 ↦ by rw [h2, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel_left]⟩
  have hcancel : ∀ v : n → K, M₀.map f *ᵥ ((M₀⁻¹).map f *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, hMf_mul_inv, Matrix.one_mulVec]
  have hM_mul_eq : ∀ w : n → K, r • (M₀.map f *ᵥ (r • x1 + f dt • ((M₀⁻¹).map f *ᵥ (C.map f *ᵥ
        x1)) + (f dt) ^ 2 • ((M₀⁻¹).map f *ᵥ (K₀.map f *ᵥ (r⁻¹ • (x1 + w)))))) = (r ^ 2 •
        M₀.map f + (r * f dt) • C.map f + (f dt) ^ 2 • K₀.map f) *ᵥ x1 + (f dt) ^ 2 •
        (K₀.map f *ᵥ w) := fun w ↦ by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hcancel, Matrix.add_mulVec,
      Matrix.smul_mulVec, smul_add, smul_smul]
    rw [show r * ((f dt) ^ 2 * r⁻¹) = (f dt) ^ 2 by field_simp, ← sq]; abel
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨?_, hrow2.mpr h2⟩⟩
  · have hx2 := hrow2.mp h2; refine ⟨?_, hx2⟩
    have hM1 := congrArg (fun v ↦ r • (M₀.map f *ᵥ v)) h1
    rw [hx2, hM_mul_eq g2] at hM1; exact eq_sub_of_add_eq hM1
  · have hMinj : Function.Injective (fun v : n → K ↦ r • (M₀.map f *ᵥ v)) := fun u v huv ↦ by
      have huv' := congrArg (fun w ↦ r⁻¹ • ((M₀.map f)⁻¹ *ᵥ w)) huv
      have hinv := Matrix.nonsing_inv_mul (M₀.map f) ((Matrix.isUnit_iff_isUnit_det _).mp hMf_unit)
      simpa only [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hr, one_smul,
        Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using huv'
    refine hMinj ?_; dsimp only; rw [h2, hM_mul_eq g2]; exact add_eq_of_eq_sub h1

/-- Real-root block reduction (`eq:realRootEq5`–`eq:realRootEq4`). -/
theorem realRoot_block_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : IsUnit M) (dt : ℝ) {r : ℝ} (hr : r ≠ 0) (x1 x2 g1 g2 : n → ℝ) :
    (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - stateSpaceMatrix M C K dt) *ᵥ Sum.elim x1 x2 =
        Sum.elim g1 g2 ↔
      (r ^ 2 • M + (r * dt) • C + dt ^ 2 • K) *ᵥ x1 =
        r • (M *ᵥ g1) - dt ^ 2 • (K *ᵥ g2) ∧ x2 = r⁻¹ • (x1 + g2) := by
  have h := stateSpaceMatrix_block_iff_aux (RingHom.id ℝ) (M₀ := M) (C := C) (K₀ := K)
    hM dt hr x1 x2 g1 g2
  have hm : ∀ A : Matrix n n ℝ, A.map (RingHom.id ℝ) = A := fun A ↦ by ext i j; rfl
  have hm2 : (stateSpaceMatrix M C K dt).map (RingHom.id ℝ) = stateSpaceMatrix M C K dt := by
    ext i j; rfl
  simpa only [RingHom.id_apply, hm, hm2] using h

/-- Explicit unique block solution for a positive real root `r > 0` when `M.PosDef`,
`C.PosSemidef`, `K.PosSemidef`, and `0 ≤ dt`. -/
theorem realRoot_solve_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {dt r : ℝ} (hdt : 0 ≤ dt) (hr : 0 < r) (g1 g2 : n → ℝ) :
    let P := r ^ 2 • M + (r * dt) • C + dt ^ 2 • K
    let x1 := P⁻¹ *ᵥ (r • (M *ᵥ g1) - dt ^ 2 • (K *ᵥ g2))
    let x2 := r⁻¹ • (x1 + g2)
    (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - stateSpaceMatrix M C K dt) *ᵥ Sum.elim x1 x2 =
      Sum.elim g1 g2 ∧ ∀ x : n ⊕ n → ℝ,
      (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - stateSpaceMatrix M C K dt) *ᵥ x = Sum.elim g1 g2 →
        x = Sum.elim x1 x2 := by
  intro P x1 x2
  have hP : IsUnit P := isUnit_quadraticPencil_of_pos hM hC hK hdt hr
  have hP_mul : P *ᵥ x1 = r • (M *ᵥ g1) - dt ^ 2 • (K *ᵥ g2) := by
    dsimp only [x1]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mulVec]
  have hsol := (realRoot_block_iff hM.isUnit dt hr.ne' x1 x2 g1 g2).mpr ⟨hP_mul, rfl⟩
  refine ⟨hsol, fun x hx ↦ ?_⟩
  exact (Matrix.mulVec_injective_iff_isUnit.mpr
    (isUnit_sub_stateSpaceMatrix_of_pos hM hC hK hdt hr)) (hx.trans hsol.symm)

/-- Complex-root block reduction (`eq:ComplexRoot_sln_y1`–`eq:ComplexRoot_sln_y2`). -/
theorem complexRoot_block_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : IsUnit M) (dt : ℝ) {r : ℂ} (hr : r ≠ 0)
    (y1 y2 : n → ℂ) (g1 g2 : n → ℝ) :
    (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) -
        (stateSpaceMatrix M C K dt).map (algebraMap ℝ ℂ)) *ᵥ Sum.elim y1 y2 =
        algebraMap ℝ ℂ ∘ Sum.elim g1 g2 ↔
      (r ^ 2 • M.map (algebraMap ℝ ℂ) + (r * (dt : ℂ)) • C.map (algebraMap ℝ ℂ) +
          (dt : ℂ) ^ 2 • K.map (algebraMap ℝ ℂ)) *ᵥ y1 =
        r • (M.map (algebraMap ℝ ℂ) *ᵥ (algebraMap ℝ ℂ ∘ g1)) -
          (dt : ℂ) ^ 2 • (K.map (algebraMap ℝ ℂ) *ᵥ (algebraMap ℝ ℂ ∘ g2)) ∧
      y2 = r⁻¹ • (y1 + algebraMap ℝ ℂ ∘ g2) := by
  have hcomp : algebraMap ℝ ℂ ∘ Sum.elim g1 g2 =
      Sum.elim (algebraMap ℝ ℂ ∘ g1) (algebraMap ℝ ℂ ∘ g2) := by ext (i | i) <;> rfl
  rw [hcomp]; exact stateSpaceMatrix_block_iff_aux (algebraMap ℝ ℂ) hM dt hr y1 y2
    (algebraMap ℝ ℂ ∘ g1) (algebraMap ℝ ℂ ∘ g2)

/-- Complex-conjugate pair reduction (`eq:ComplexRoot-slnx`). -/
theorem complexConjugatePair_solve_eq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (g : m → ℝ) {r : ℂ} (hr : r.im ≠ 0) {y : m → ℂ}
    (hy : (r • (1 : Matrix m m ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ y = algebraMap ℝ ℂ ∘ g) :
    let x : m → ℝ := fun i ↦ -(y i).im / r.im
    (algebraMap ℝ ℂ ∘ x = -(2 * (r.im : ℂ) * Complex.I)⁻¹ • (y - star y)) ∧
    ((A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • (1 : Matrix m m ℝ)) *ᵥ x = g) ∧
    (((r • (1 : Matrix m m ℂ) - A.map (algebraMap ℝ ℂ)) *
        ((starRingEnd ℂ r) • (1 : Matrix m m ℂ) - A.map (algebraMap ℝ ℂ))) *ᵥ
        (algebraMap ℝ ℂ ∘ x) = algebraMap ℝ ℂ ∘ g) := by
  intro x; let fC : ℝ →+* ℂ := algebraMap ℝ ℂ; let Ac : Matrix m m ℂ := A.map fC
  have hrim : (r.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hxim : fC ∘ x = -(2 * (r.im : ℂ) * Complex.I)⁻¹ • (y - star y) := by
    ext i; simp only [Function.comp_apply, fC, x, Complex.coe_algebraMap, Pi.smul_apply,
      Pi.sub_apply, Pi.star_apply, Complex.star_def, smul_eq_mul, Complex.sub_conj]
    push_cast; field_simp
  have hconj : ((starRingEnd ℂ r) • (1 : Matrix m m ℂ) - Ac) *ᵥ star y = fC ∘ g := by
    ext i; have hyi := congr_arg (starRingEnd ℂ) (congr_fun hy i)
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Ac, fC, Matrix.map_apply, Complex.coe_algebraMap, Function.comp_apply, map_sum, map_mul,
      map_sub, Complex.conj_ofReal, smul_eq_mul, apply_ite, map_zero, map_one] at hyi ⊢
    exact hyi
  have haev : ∀ z : ℂ, Polynomial.aeval Ac (Polynomial.C z - Polynomial.X) =
      z • (1 : Matrix m m ℂ) - Ac := fun z ↦ by
    rw [map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
  have hcomm : Commute (r • (1 : Matrix m m ℂ) - Ac)
      ((starRingEnd ℂ r) • (1 : Matrix m m ℂ) - Ac) := by
    rw [← haev r, ← haev (starRingEnd ℂ r)]; exact (Commute.all _ _).map (Polynomial.aeval Ac)
  have hfactor : (r • (1 : Matrix m m ℂ) - Ac) * ((starRingEnd ℂ r) • (1 : Matrix m m ℂ) - Ac) =
      (A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • (1 : Matrix m m ℝ)).map fC := by
    have hadd : r + starRingEnd ℂ r = ((2 * r.re : ℝ) : ℂ) := by rw [Complex.add_conj]
    have hmul : r * starRingEnd ℂ r = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpoly : (Polynomial.C r - Polynomial.X) * (Polynomial.C (starRingEnd ℂ r) - Polynomial.X) =
        Polynomial.X ^ 2 - Polynomial.C ((2 * r.re : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((‖r‖ ^ 2 : ℝ) : ℂ) := by rw [← hadd, ← hmul, map_add, map_mul]; ring
    rw [← haev r, ← haev (starRingEnd ℂ r), ← map_mul, hpoly, map_add, map_sub, map_pow, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Algebra.algebraMap_eq_smul_one]
    ext i j; by_cases hij : i = j <;> simp [Ac, fC, sq, Matrix.mul_apply, hij]
  have hc_solve : ((r • (1 : Matrix m m ℂ) - Ac) *
      ((starRingEnd ℂ r) • (1 : Matrix m m ℂ) - Ac)) *ᵥ (fC ∘ x) = fC ∘ g := by
    have ht1 : ((r • (1 : Matrix m m ℂ) - Ac) * ((starRingEnd ℂ r) • 1 - Ac)) *ᵥ y =
        ((starRingEnd ℂ r) • 1 - Ac) *ᵥ (fC ∘ g) := by
      rw [hcomm.eq, ← Matrix.mulVec_mulVec, hy]
    have ht2 : ((r • (1 : Matrix m m ℂ) - Ac) * ((starRingEnd ℂ r) • 1 - Ac)) *ᵥ star y =
        (r • 1 - Ac) *ᵥ (fC ∘ g) := by rw [← Matrix.mulVec_mulVec, hconj]
    rw [hxim, Matrix.mulVec_smul, Matrix.mulVec_sub, ht1, ht2, ← Matrix.sub_mulVec]
    have hdiff : ((starRingEnd ℂ r) • (1 : Matrix m m ℂ) - Ac) - (r • (1 : Matrix m m ℂ) - Ac) =
        (-(2 * (r.im : ℂ) * Complex.I)) • 1 := by
      rw [sub_sub_sub_cancel_right, ← sub_smul,
        show starRingEnd ℂ r - r = -(2 * (r.im : ℂ) * Complex.I) by
          rw [← neg_sub r (starRingEnd ℂ r), Complex.sub_conj]; push_cast; ring]
    rw [hdiff, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      show -(2 * (r.im : ℂ) * Complex.I)⁻¹ * -(2 * (r.im : ℂ) * Complex.I) = 1 by field_simp,
      one_smul]
  have hr_solve : (A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • (1 : Matrix m m ℝ)) *ᵥ x = g := by
    have hc_re : fC ∘ ((A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • 1) *ᵥ x) = fC ∘ g := by
      have hmap_mv : fC ∘ ((A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • 1) *ᵥ x) =
          (A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • 1).map fC *ᵥ (fC ∘ x) := by
        ext i; simp [fC, Matrix.mulVec, dotProduct]
      rw [hmap_mv, ← hfactor, hc_solve]
    exact funext fun i ↦ (algebraMap ℝ ℂ).injective (congr_fun hc_re i)
  exact ⟨hxim, hr_solve, hc_solve⟩

/-- Full complex-conjugate-pair block solve for `stateSpaceMatrix M C K dt`. -/
theorem complexRootPair_block_solve {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {dt : ℝ} (hdt : 0 ≤ dt) {r : ℂ} (hr_re : 0 < r.re) (hr_im : r.im ≠ 0) (g1 g2 : n → ℝ) :
    let fC := algebraMap ℝ ℂ; let A := stateSpaceMatrix M C K dt
    let Pc := r ^ 2 • M.map fC + (r * (dt : ℂ)) • C.map fC + (dt : ℂ) ^ 2 • K.map fC
    let y1 := Pc⁻¹ *ᵥ (r • (M.map fC *ᵥ (fC ∘ g1)) - (dt : ℂ) ^ 2 • (K.map fC *ᵥ (fC ∘ g2)))
    let y2 := r⁻¹ • (y1 + fC ∘ g2); let x : n ⊕ n → ℝ := fun i ↦ -(Sum.elim y1 y2 i).im / r.im
    ((r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - A.map fC) *ᵥ Sum.elim y1 y2 = fC ∘ Sum.elim g1 g2) ∧
    ((A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) *ᵥ x =
      Sum.elim g1 g2) ∧
    (((r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - A.map fC) *
        ((starRingEnd ℂ r) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - A.map fC)) *ᵥ (fC ∘ x) =
      fC ∘ Sum.elim g1 g2) := by
  intro fC A Pc y1 y2 x
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hr_re; exact lt_irrefl 0 hr_re
  have hPc : IsUnit Pc := isUnit_quadraticPencil_complex_of_re_pos hM hC hK hdt hr_re
  have hPc_mul : Pc *ᵥ y1 =
      r • (M.map fC *ᵥ (fC ∘ g1)) - (dt : ℂ) ^ 2 • (K.map fC *ᵥ (fC ∘ g2)) := by
    dsimp only [y1]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Pc ((Matrix.isUnit_iff_isUnit_det Pc).mp hPc), Matrix.one_mulVec]
  have hy : (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - A.map fC) *ᵥ Sum.elim y1 y2 =
      fC ∘ Sum.elim g1 g2 := (complexRoot_block_iff hM.isUnit dt hr0 y1 y2 g1 g2).mpr ⟨hPc_mul, rfl⟩
  obtain ⟨_, hreal, hcplx⟩ := complexConjugatePair_solve_eq A (Sum.elim g1 g2) hr_im hy
  exact ⟨hy, hreal, hcplx⟩

end BlockReductions

/-! ### Concrete Root Witnesses and Coupled 2-DOF Multi-Step Benchmarks -/

section ConcreteWitnesses

private lemma mixedPadeExpNum_zero_one_zero : Polynomial.mixedPadeExpNum 0 1 0 = 1 := by
  rw [Polynomial.mixedPadeExpNum_zero]
  have hd : ((Polynomial.scaledPadeExpNum 0 1).map (algebraMap ℚ ℝ)).natDegree < 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      Polynomial.natDegree_scaledPadeExpNum]; omega
  rw [Polynomial.as_sum_range_C_mul_X_pow' _ hd, Finset.sum_range_one, pow_zero,
    Polynomial.coeff_map, Polynomial.coeff_scaledPadeExpNum]; simp

private lemma mixedPadeExpNum_one_two_zero :
    Polynomial.mixedPadeExpNum 1 2 0 = Polynomial.C 6 + Polynomial.C 2 * Polynomial.X := by
  rw [Polynomial.mixedPadeExpNum_zero]
  have hd : ((Polynomial.scaledPadeExpNum 1 2).map (algebraMap ℚ ℝ)).natDegree < 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      Polynomial.natDegree_scaledPadeExpNum]; omega
  have hc0 : ((Polynomial.scaledPadeExpNum 1 2).map (algebraMap ℚ ℝ)).coeff 0 = 6 := by
    simp [Polynomial.coeff_scaledPadeExpNum, Nat.factorial]
  have hc1 : ((Polynomial.scaledPadeExpNum 1 2).map (algebraMap ℚ ℝ)).coeff 1 = 2 := by
    simp [Polynomial.coeff_scaledPadeExpNum, Nat.factorial]
  rw [Polynomial.as_sum_range_C_mul_X_pow' _ hd, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, hc0, hc1]; simp

/-- Concrete real-root factorization at $(L, M, \alpha) = (0, 1, 0)$. -/
theorem mixedPadeExpDenom_zero_one_zero_eq :
    Polynomial.mixedPadeExpDenom 0 1 0 = Polynomial.C 1 - Polynomial.X ∧
      (Polynomial.mixedPadeExpDenom 0 1 0).map (algebraMap ℝ ℂ) =
        ∏ _ : Fin 1, (Polynomial.C (1 : ℂ) - Polynomial.X) ∧
      Polynomial.mixedPadeExpDenom 0 1 0 =
        (∏ _ : Fin 1, (Polynomial.C (1 : ℝ) - Polynomial.X)) *
          (∏ j : Fin 0, (Polynomial.X ^ 2 -
            Polynomial.C (2 * ((Fin.elim0 : Fin 0 → ℂ) j).re) * Polynomial.X +
            Polynomial.C (‖(Fin.elim0 : Fin 0 → ℂ) j‖ ^ 2))) := by
  have hQ : Polynomial.mixedPadeExpDenom 0 1 0 = Polynomial.C 1 - Polynomial.X := by
    rw [Polynomial.mixedPadeExpDenom_zero]
    have hd : ((Polynomial.scaledPadeExpDenom 0 1).map (algebraMap ℚ ℝ)).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
        Polynomial.natDegree_scaledPadeExpDenom]
    have hc0 : ((Polynomial.scaledPadeExpDenom 0 1).map (algebraMap ℚ ℝ)).coeff 0 = 1 := by
      rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_zero_scaledPadeExpDenom]; norm_num
    have hc1 : ((Polynomial.scaledPadeExpDenom 0 1).map (algebraMap ℚ ℝ)).coeff 1 = -1 := by simp
    rw [Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le hd), Finset.sum_range_succ,
      Finset.sum_range_one, hc0, hc1]; simp [sub_eq_add_neg]
  refine ⟨hQ, ?_, ?_⟩ <;> simp [hQ]

/-- Concrete complex-conjugate-pair factorization at $(L, M, \alpha) = (1, 2, 0)$. -/
theorem mixedPadeExpDenom_one_two_zero_eq :
    let r₀ : ℂ := 2 + Real.sqrt 2 * Complex.I
    let r : Fin 2 → ℂ := fun j ↦ if j = 0 then r₀ else starRingEnd ℂ r₀
    0 < r₀.re ∧ r₀.im ≠ 0 ∧ (∀ j, 0 < (r j).re) ∧
      Polynomial.mixedPadeExpDenom 1 2 0 =
        Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 6 ∧
      (Polynomial.mixedPadeExpDenom 1 2 0).map (algebraMap ℝ ℂ) =
        ∏ j : Fin 2, (Polynomial.C (r j) - Polynomial.X) ∧
      Polynomial.mixedPadeExpDenom 1 2 0 =
        (∏ i : Fin 0, (Polynomial.C ((Fin.elim0 : Fin 0 → ℝ) i) - Polynomial.X)) *
          (∏ _ : Fin 1, (Polynomial.X ^ 2 -
            Polynomial.C (2 * r₀.re) * Polynomial.X + Polynomial.C (‖r₀‖ ^ 2))) := by
  intro r₀ r; have hre : r₀.re = 2 := by simp [r₀]
  have him : r₀.im = Real.sqrt 2 := by simp [r₀]
  have hnorm : ‖r₀‖ ^ 2 = 6 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; norm_num
  have hQ : Polynomial.mixedPadeExpDenom 1 2 0 =
      Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 6 := by
    rw [Polynomial.mixedPadeExpDenom_zero]
    have hd : ((Polynomial.scaledPadeExpDenom 1 2).map (algebraMap ℚ ℝ)).natDegree ≤ 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
        Polynomial.natDegree_scaledPadeExpDenom]
    have hc0 : ((Polynomial.scaledPadeExpDenom 1 2).map (algebraMap ℚ ℝ)).coeff 0 = 6 := by
      simp [Polynomial.coeff_scaledPadeExpDenom, Nat.factorial]; norm_num
    have hc1 : ((Polynomial.scaledPadeExpDenom 1 2).map (algebraMap ℚ ℝ)).coeff 1 = -4 := by
      simp [Polynomial.coeff_scaledPadeExpDenom, Nat.factorial]; norm_num
    have hc2 : ((Polynomial.scaledPadeExpDenom 1 2).map (algebraMap ℚ ℝ)).coeff 2 = 1 := by simp
    rw [Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le hd), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, hc2]; simp; ring
  refine ⟨by rw [hre]; norm_num, by rw [him]; positivity, fun j ↦ ?_, hQ, ?_, ?_⟩
  · fin_cases j <;> simp [r, hre]
  · rw [hQ, Fin.prod_univ_two]
    simp only [r, ↓reduceIte, one_ne_zero, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    have hsum : r₀ + starRingEnd ℂ r₀ = 4 := by rw [Complex.add_conj, hre]; norm_num
    have hprod : r₀ * starRingEnd ℂ r₀ = 6 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    rw [show (algebraMap ℝ ℂ 4 : ℂ) = r₀ + starRingEnd ℂ r₀ by rw [hsum]; simp,
      show (algebraMap ℝ ℂ 6 : ℂ) = r₀ * starRingEnd ℂ r₀ by rw [hprod]; simp, map_add, map_mul]
    ring
  · rw [hQ, Fin.prod_univ_zero, one_mul, Fin.prod_univ_one, hre, hnorm]; norm_num

/-- Non-vacuous multi-step Padé trajectory benchmark on `(coupledMassTwo, coupledDampTwo,
coupledStiffTwo)` for `1 ≤ M`, `M - 2 ≤ L ≤ M`, `α ∈ [0, 1]`, and `dt ≥ 0`. -/
theorem coupledTwo_padeTrajectory {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {dt : ℝ} (hdt : 0 ≤ dt)
    (z0 : Fin 2 ⊕ Fin 2 → ℝ) (pf : ℕ) (Ftilde : ℕ → ℕ → Fin 2 ⊕ Fin 2 → ℝ) :
    let A := stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo dt
    let z := padeTrajectory L M α A z0 pf Ftilde
    z 0 = z0 ∧ (∀ n : ℕ, IsPadeSteppingEq L M α A (z (n + 1)) (z n) pf (Ftilde n)) ∧
    (∃ (nr nc : ℕ) (rr : Fin nr → ℝ) (rc : Fin nc → ℂ),
      nr + 2 * nc = M ∧ (∀ i : Fin nr, 0 < rr i) ∧
      (∀ j : Fin nc, 0 < (rc j).re ∧ (rc j).im ≠ 0) ∧
      matrixMixedPadeDenom L M α A =
        (List.ofFn fun i : Fin nr ↦
          rr i • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) - A).prod *
        (List.ofFn fun j : Fin nc ↦ A ^ 2 - (2 * (rc j).re) • A +
          (‖rc j‖ ^ 2) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).prod) := by
  intro A z; have hQ := isUnit_matrixMixedPadeDenom_coupledTwo hM hML hLM hα0 hα1 hdt
  exact ⟨rfl, fun n ↦ isPadeSteppingEq_padeTrajectory hQ z0 pf Ftilde n,
    matrixMixedPadeDenom_eq_prod_real_complex_pairs hM hML hLM hα0 hα1 A⟩

/-- Concrete block-solve verification on `(coupledMassTwo, coupledDampTwo, coupledStiffTwo)` at
`dt = 1` for `(0, 1, 0)` and `(1, 2, 0)`. -/
theorem coupledTwo_blockSolve_witness :
    let A := stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo 1
    let g1 : Fin 2 → ℝ := fun _ ↦ 1; let g2 : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim g1 g2
    let z0 : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) 0
    (padeTrajectory 0 1 0 A 0 0 (fun _ _ ↦ b) 1 ≠ 0 ∧
      IsPadeSteppingEq 0 1 0 A (padeTrajectory 0 1 0 A 0 0 (fun _ _ ↦ b) 1) 0 0 (fun _ ↦ b)) ∧
    (padeTrajectory 1 2 0 A z0 0 0 1 ≠ z0 ∧
      IsPadeSteppingEq 1 2 0 A (padeTrajectory 1 2 0 A z0 0 0 1) z0 0 0) ∧
    (let P1 := (1 : ℝ) ^ 2 • coupledMassTwo + ((1 : ℝ) * 1) • coupledDampTwo +
        (1 : ℝ) ^ 2 • coupledStiffTwo
      let x1 := P1⁻¹ *ᵥ
        ((1 : ℝ) • (coupledMassTwo *ᵥ g1) - (1 : ℝ) ^ 2 • (coupledStiffTwo *ᵥ g2))
      matrixMixedPadeDenom 0 1 0 A *ᵥ Sum.elim x1 ((1 : ℝ)⁻¹ • (x1 + g2)) = b) ∧
    (let r₀ : ℂ := 2 + Real.sqrt 2 * Complex.I; let fC := algebraMap ℝ ℂ
      let Pc := r₀ ^ 2 • coupledMassTwo.map fC + (r₀ * (1 : ℂ)) • coupledDampTwo.map fC +
        (1 : ℂ) ^ 2 • coupledStiffTwo.map fC
      let y1 := Pc⁻¹ *ᵥ (r₀ • (coupledMassTwo.map fC *ᵥ (fC ∘ g1)) -
        (1 : ℂ) ^ 2 • (coupledStiffTwo.map fC *ᵥ (fC ∘ g2)))
      let x : Fin 2 ⊕ Fin 2 → ℝ := fun i ↦ -(Sum.elim y1 (r₀⁻¹ • (y1 + fC ∘ g2)) i).im / r₀.im
      matrixMixedPadeDenom 1 2 0 A *ᵥ x = b) := by
  intro A g1 g2 b z0
  have hQ01 : IsUnit (matrixMixedPadeDenom 0 1 0 A) := isUnit_matrixMixedPadeDenom_coupledTwo
    (by decide) (by decide) (by decide) le_rfl zero_le_one zero_le_one
  have hQ12 : IsUnit (matrixMixedPadeDenom 1 2 0 A) := isUnit_matrixMixedPadeDenom_coupledTwo
    (by decide) (by decide) (by decide) le_rfl zero_le_one zero_le_one
  have h01_eq : matrixMixedPadeDenom 0 1 0 A = 1 - A := by
    rw [matrixMixedPadeDenom_def, mixedPadeExpDenom_zero_one_zero_eq.1, map_sub, Polynomial.aeval_C,
      Polynomial.aeval_X, map_one]
  have hC0_01 : padeForcingMatrix 0 1 0 A 0 = 1 := by
    have hA_unit : IsUnit A := isUnit_stateSpaceMatrix_coupledTwo one_ne_zero
    rw [padeForcingMatrix_zero_eq_inv_mul 0 1 0 hA_unit, matrixMixedPadeNum_def,
      mixedPadeExpNum_zero_one_zero, map_one, h01_eq,
      show (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) - (1 - A) = A by abel]
    exact Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  have h12_eq : matrixMixedPadeDenom 1 2 0 A =
      A ^ 2 - (2 * (2 + Real.sqrt 2 * Complex.I).re) • A +
        (‖2 + Real.sqrt 2 * Complex.I‖ ^ 2) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
    have hr_re : (2 + Real.sqrt 2 * Complex.I).re = 2 := by simp
    have hr_norm : ‖2 + Real.sqrt 2 * Complex.I‖ ^ 2 = 6 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
    rw [matrixMixedPadeDenom_def, mixedPadeExpDenom_one_two_zero_eq.2.2.2.1, hr_re, hr_norm,
      map_add, map_sub, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Algebra.algebraMap_eq_smul_one]; norm_num
  refine ⟨⟨?_, isPadeSteppingEq_padeTrajectory hQ01 0 0 (fun _ _ ↦ b) 0⟩,
    ⟨?_, isPadeSteppingEq_padeTrajectory hQ12 z0 0 0 0⟩, ?_, ?_⟩
  · intro hz1; have hstep := isPadeSteppingEq_padeTrajectory hQ01 0 0 (fun _ _ ↦ b) 0
    rw [padeTrajectory_zero, hz1, isPadeSteppingEq_iff, Matrix.mulVec_zero, padeSteppingRHS_def,
      Matrix.mulVec_zero, zero_add, Finset.range_one, Finset.sum_singleton, hC0_01,
      Matrix.one_mulVec] at hstep
    have hb0 := congr_fun hstep (Sum.inl 0); simp [b, g1] at hb0
  · intro hz1; have hstep := isPadeSteppingEq_padeTrajectory hQ12 z0 0 0 0
    rw [padeTrajectory_zero, hz1, isPadeSteppingEq_iff,
      show (0 : ℕ → ℕ → Fin 2 ⊕ Fin 2 → ℝ) 0 = 0 from rfl, padeSteppingRHS_zero_forcing] at hstep
    have hP12 : matrixMixedPadeNum 1 2 0 A = (6 : ℝ) • 1 + (2 : ℝ) • A := by
      rw [matrixMixedPadeNum_def, mixedPadeExpNum_one_two_zero, map_add, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hsub : (matrixMixedPadeDenom 1 2 0 A - matrixMixedPadeNum 1 2 0 A) *ᵥ z0 = 0 := by
      rw [Matrix.sub_mulVec, hstep, sub_self]
    have hfac : matrixMixedPadeDenom 1 2 0 A - matrixMixedPadeNum 1 2 0 A =
        (A - (6 : ℝ) • 1) * A := by
      have hr_re : (2 + Real.sqrt 2 * Complex.I).re = 2 := by simp
      have hr_norm : ‖2 + Real.sqrt 2 * Complex.I‖ ^ 2 = 6 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      rw [h12_eq, hr_re, hr_norm, hP12]
      simp only [sq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]; module
    have h6 : IsUnit ((6 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) - A) :=
      isUnit_sub_stateSpaceMatrix_of_pos posDef_coupledMassTwo posDef_coupledDampTwo.posSemidef
        posDef_coupledStiffTwo.posSemidef zero_le_one (by norm_num : (0 : ℝ) < 6)
    rw [hfac, show A - (6 : ℝ) • 1 = -((6 : ℝ) • 1 - A) by abel, Matrix.neg_mul,
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_eq_zero] at hsub
    have hAz0 : A *ᵥ z0 = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr h6) (by simpa using hsub)
    have hinr := congr_fun hAz0 (Sum.inr 0)
    simp only [A, z0, stateSpaceMatrix_mulVec, Sum.elim_inr, Pi.zero_apply] at hinr
    exact one_ne_zero hinr
  · dsimp only
    rw [h01_eq, show (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) - A = (1 : ℝ) • 1 - A by simp]
    exact (realRoot_solve_eq posDef_coupledMassTwo posDef_coupledDampTwo.posSemidef
      posDef_coupledStiffTwo.posSemidef zero_le_one one_pos g1 g2).1
  · dsimp only; rw [h12_eq]
    exact (complexRootPair_block_solve posDef_coupledMassTwo posDef_coupledDampTwo.posSemidef
      posDef_coupledStiffTwo.posSemidef zero_le_one (by simp : 0 < (2 + Real.sqrt 2 * Complex.I).re)
      (by simp : (2 + Real.sqrt 2 * Complex.I).im ≠ 0) g1 g2).2.1

end ConcreteWitnesses

end Papers.arxiv_2206_04183
