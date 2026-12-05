module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Almudena Carrera Vazquez, Daniel J. Egger,
   David Ochsner, Stefan Woerner, "Well-conditioned multi-product formulas for hardware-friendly
   Hamiltonian simulation", arXiv:2207.11268, https://arxiv.org/abs/2207.11268, DOI:
   https://doi.org/10.22331/q-2023-07-25-1067. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2207_11268.MultiProductError
public import Papers.arxiv_2207_11268.ProductFormula

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Concrete SU(2) Disproofs of Two Compiled Source Remarks

This module provides unconditional, standard-axiom counterexamples on the 1-qubit transverse-field
Ising Hamiltonian $H = X + Z$ (`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`) establishing two
formalization notes for `arXiv:2207.11268`:

1. **Appendix A (`main.tex:590-593`) $t$-independence remark**: the text states that in
   $S_1^{k}(t/k) = e^{-iHt} + \sum_{n=1}^\infty A_n t^{n+1} / k^n$, the matrices $A_n$ are
   independent of both $k$ and $t$. While the coefficients $E_n(t)$ are indeed $k$-independent
   (which is all that MPF error cancellation requires, proved in `ProductFormula.lean` and
   `MultiProductError.lean`), they are NOT $t$-independent: for $H_1 = X, H_2 = Z$,
   $\lim_{k\to\infty} k (S_1(t/k)^k - e^{-i(X+Z)t})_{01} - (S_1(t/k)^k - e^{-i(X+Z)t})_{10}
   = \sqrt{2}\, t \sin(\sqrt{2}\, t)$, which vanishes at $t = \pi/\sqrt{2}$ and equals $\pi/2$ at
   $t = \pi/(2\sqrt{2})$, refuting $t^2 A_1$ with $t$-independent $A_1$.
2. **Section 2.1 (`\label{eqn:multi_expectation}`, `main.tex:296`), Section 2.2
   (`\label{eqn:amplify_asymptotic}`, `main.tex:324`), Appendix D (`main.tex:692`), and Table 1
   (`\label{tab:compare_literature}`, `main.tex:212-216`) off-by-one exponent**: for $l$
   extrapolation points applied to $S_{2\chi}$, $l - 1$ error terms cancel, leaving error
   $O(k_1^{-2(\chi+l-1)})$ (for $S_2$: $O(k_1^{-2l})$) rather than $O(k_1^{-2(\chi+l)})$ or
   $O(k_1^{-(2l+1)})$. On $H_1 = X, H_2 = Z, O = Z, \psi = |0\rangle, t = \pi/(2\sqrt{2})$ at
   $\chi = 1, l = 1$, exact expectation is $E = 0$, whereas for every $k \ge 1$ we prove the
   unconditional pointwise lower bound
   $\langle 0 | (S_2(t/k)^k)^\dagger Z S_2(t/k)^k | 0 \rangle \ge \frac{1}{4 k^2}$, refuting
   $O(k^{-p})$ for every $p \ge 3$ (in particular Table 1's $O(k^{-3})$ and
   `\label{eqn:multi_expectation}`'s $O(k^{-4})$).

## Main definitions

- `Papers.arxiv_2207_11268.isingOneQubitList`: the two-term decomposition
  `[Cslib.Quantum.pauliX, Cslib.Quantum.pauliZ]` on `Matrix Bool Bool ℂ`.
- `Papers.arxiv_2207_11268.ketZero`: computational basis state `|0⟩` in
  `EuclideanSpace ℂ Bool`.

## Main results

- `Papers.arxiv_2207_11268.exp_neg_I_mul_of_sq_eq_one`: Euler formula
  $\exp(-i\theta A) = \cos\theta \cdot I - i\sin\theta \cdot A$ for any $2\times 2$ involution
  $A^2 = I$.
- `Papers.arxiv_2207_11268.lieTrotter_ising1_first_coeff_not_t_independent`: disproof of
  $t$-independence of $A_1$ in Appendix A (`main.tex:590-593`).
- `Papers.arxiv_2207_11268.suzukiSecondOrder_ising1_expectation_ge`: unconditional lower bound
  $E_2(k) \ge \frac{1}{4k^2}$ for all $k \ge 1$ at $t = \pi/(2\sqrt{2})$.
- `Papers.arxiv_2207_11268.suzukiSecondOrder_ising1_refutes_multiExpectation_and_table1`:
  disproof of the literal `\label{eqn:multi_expectation}` exponent $2(\chi + l) = 4$ and
  Table 1 exponent $2l + 1 = 3$ at $\chi = 1, l = 1$.
-/

public section

namespace Papers.arxiv_2207_11268

open Asymptotics Filter Matrix Cslib.Quantum
open scoped Topology InnerProductSpace

section InvolutionEuler

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private noncomputable local instance instNormedAlgebraRatOfComplexInv : NormedAlgebra ℚ A :=
  NormedAlgebra.restrictScalars ℚ ℂ A

private local instance instContinuousSMulRatComplexInv : ContinuousSMul ℚ ℂ :=
  IsScalarTower.continuousSMul ℝ

/-- Euler formula for any involution `X * X = 1` in a complex Banach algebra:
`exp((-i θ) • X) = (cos θ) • 1 - (i sin θ) • X`. -/
theorem exp_neg_I_mul_of_sq_eq_one {X : A} (hX : X * X = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • X) =
      (Real.cos θ : ℂ) • (1 : A) - (Complex.I * Real.sin θ) • X := by
  let f : ℂ → A := fun z ↦ Complex.cos z • (1 : A) - (Complex.I * Complex.sin z) • X
  let g : ℂ → A := fun z ↦ NormedSpace.exp (z • (Complex.I • X)) * f z
  have hg_deriv : ∀ z : ℂ, HasDerivAt g 0 z := by
    intro z
    have h_exp : HasDerivAt (fun w : ℂ ↦ NormedSpace.exp (w • (Complex.I • X)))
        (NormedSpace.exp (z • (Complex.I • X)) * (Complex.I • X)) z :=
      hasDerivAt_exp_smul_const (Complex.I • X) z
    have h_t1 : HasDerivAt (fun w : ℂ ↦ Complex.cos w • (1 : A))
        ((-Complex.sin z) • (1 : A)) z :=
      (Complex.hasDerivAt_cos z).smul_const (1 : A)
    have h_t2 : HasDerivAt (fun w : ℂ ↦ (Complex.I * Complex.sin w) • X)
        ((Complex.I * Complex.cos z) • X) z :=
      ((Complex.hasDerivAt_sin z).const_mul Complex.I).smul_const X
    have h_f : HasDerivAt f ((-Complex.sin z) • (1 : A) - (Complex.I * Complex.cos z) • X) z :=
      h_t1.sub h_t2
    have h_prod := h_exp.mul h_f
    have hzero :
        NormedSpace.exp (z • (Complex.I • X)) * (Complex.I • X) * f z +
          NormedSpace.exp (z • (Complex.I • X)) *
            ((-Complex.sin z) • (1 : A) - (Complex.I * Complex.cos z) • X) = 0 := by
      rw [mul_assoc, ← mul_add]
      have hinner :
          (Complex.I • X) * f z +
            ((-Complex.sin z) • (1 : A) - (Complex.I * Complex.cos z) • X) = 0 := by
        dsimp only [f]
        rw [mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, hX]
        have hc2 : Complex.I * (Complex.I * Complex.sin z) = -Complex.sin z := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
        rw [hc2, neg_smul, sub_neg_eq_add]
        abel
      rw [hinner, mul_zero]
    rwa [hzero] at h_prod
  have hg_const : g (θ : ℂ) = g 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hg_deriv z).differentiableAt)
      (fun z ↦ (hg_deriv z).deriv) (θ : ℂ) 0
  have hg0 : g 0 = 1 := by simp [g, f]
  have hmul : NormedSpace.exp ((θ : ℂ) • (Complex.I • X)) * f (θ : ℂ) = 1 := by
    rw [← hg0]; exact hg_const
  have hinv : NormedSpace.exp ((-Complex.I * (θ : ℂ)) • X) *
      NormedSpace.exp ((θ : ℂ) • (Complex.I • X)) = 1 := by
    have heq : (θ : ℂ) • (Complex.I • X) = -((-Complex.I * (θ : ℂ)) • X) := by
      rw [smul_smul, ← neg_smul]; congr 1; ring
    rw [heq, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _))]
    simp
  have hf_eq : f (θ : ℂ) = (Real.cos θ : ℂ) • (1 : A) - (Complex.I * Real.sin θ) • X := by
    simp [f, Complex.ofReal_cos, Complex.ofReal_sin]
  calc
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • X)
        = NormedSpace.exp ((-Complex.I * (θ : ℂ)) • X) * 1 := (mul_one _).symm
    _ = NormedSpace.exp ((-Complex.I * (θ : ℂ)) • X) *
          (NormedSpace.exp ((θ : ℂ) • (Complex.I • X)) * f (θ : ℂ)) := by rw [hmul]
    _ = (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • X) *
          NormedSpace.exp ((θ : ℂ) • (Complex.I • X))) * f (θ : ℂ) := by rw [mul_assoc]
    _ = f (θ : ℂ) := by rw [hinv, one_mul]
    _ = (Real.cos θ : ℂ) • (1 : A) - (Complex.I * Real.sin θ) • X := hf_eq

end InvolutionEuler

open scoped Matrix.Norms.L2Operator

private noncomputable local instance instBoolMatrixNormedAlgebraRat :
    NormedAlgebra ℚ (Matrix Bool Bool ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix Bool Bool ℂ)

/-- Two-term 1-qubit transverse-field Ising Hamiltonian decomposition `[X, Z]`. -/
@[expose]
noncomputable def isingOneQubitList : List (Matrix Bool Bool ℂ) :=
  [pauliX, pauliZ]

/-- Computational basis state `|0⟩` (`false ↦ 1, true ↦ 0`) in `EuclideanSpace ℂ Bool`. -/
@[expose]
noncomputable def ketZero : EuclideanSpace ℂ Bool :=
  (WithLp.equiv 2 (Bool → ℂ)).symm (fun b ↦ if b then 0 else 1)

/-- De Moivre power identity for any involution `N * N = 1` in `Matrix Bool Bool ℂ`. -/
private lemma involution_euler_pow {N : Matrix Bool Bool ℂ} (hN : N * N = 1) (θ : ℝ) (k : ℕ) :
    ((Real.cos θ : ℂ) • (1 : Matrix Bool Bool ℂ) - (Complex.I * Real.sin θ) • N) ^ k =
      (Real.cos ((k : ℝ) * θ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * Real.sin ((k : ℝ) * θ)) • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, mul_one, one_mul, mul_one, hN]
    have hcos_add : (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ) =
        (Real.cos ((k : ℝ) * θ) : ℂ) * (Real.cos θ : ℂ) -
          (Real.sin ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ) := by
      rw [show ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ by push_cast; ring, Real.cos_add]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    have hsin_add : (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) =
        (Real.sin ((k : ℝ) * θ) : ℂ) * (Real.cos θ : ℂ) +
          (Real.cos ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ) := by
      rw [show ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
    have hII : (Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ)) * (Complex.I * (Real.sin θ : ℂ)) =
        -((Real.sin ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ)) := by
      calc
        Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) * (Complex.I * (Real.sin θ : ℂ))
            = (Complex.I * Complex.I) * ((Real.sin ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ)) := by
              ring
        _ = -((Real.sin ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ)) := by
              rw [Complex.I_mul_I, neg_one_mul]
    rw [hcos_add, hsin_add, hII]
    have h1 : ((Real.cos ((k : ℝ) * θ) : ℂ) * (Real.cos θ : ℂ) -
        (Real.sin ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ)) • (1 : Matrix Bool Bool ℂ) =
        ((Real.cos ((k : ℝ) * θ) : ℂ) * (Real.cos θ : ℂ)) • (1 : Matrix Bool Bool ℂ) +
          (-((Real.sin ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ))) • (1 : Matrix Bool Bool ℂ) := by
      rw [← add_smul, sub_eq_add_neg]
    have h2 : (Complex.I * ((Real.sin ((k : ℝ) * θ) : ℂ) * (Real.cos θ : ℂ) +
        (Real.cos ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ))) • N =
        ((Real.cos ((k : ℝ) * θ) : ℂ) * (Complex.I * (Real.sin θ : ℂ))) • N +
          ((Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ)) * (Real.cos θ : ℂ)) • N := by
      rw [← add_smul]
      congr 1; ring
    rw [h1, h2]
    abel

section DisproofAppendixATIndependence

private lemma pauliXZ_sq : (pauliX * pauliZ) * (pauliX * pauliZ) = -(1 : Matrix Bool Bool ℂ) := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply]

private lemma pauliX_transpose : pauliXᵀ = pauliX := by
  ext b c; cases b <;> cases c <;> simp [pauliX_apply]

private lemma pauliZ_transpose : pauliZᵀ = pauliZ := by
  ext b c; cases b <;> cases c <;> simp [pauliZ_apply]

private lemma exp_ising1_offdiag_diff (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • isingOneQubitList.sum) false true -
      NormedSpace.exp ((-Complex.I * t) • isingOneQubitList.sum) true false = 0 := by
  have hT : ((-Complex.I * t) • isingOneQubitList.sum)ᵀ =
      (-Complex.I * t) • isingOneQubitList.sum := by
    simp [isingOneQubitList, Matrix.transpose_smul, Matrix.transpose_add, pauliX_transpose,
      pauliZ_transpose]
  have hexpT : (NormedSpace.exp ((-Complex.I * t) • isingOneQubitList.sum))ᵀ =
      NormedSpace.exp ((-Complex.I * t) • isingOneQubitList.sum) := by
    rw [← Matrix.exp_transpose, hT]
  have hent := congrFun (congrFun hexpT true) false
  dsimp only [Matrix.transpose_apply] at hent
  exact sub_eq_zero.mpr hent

private lemma lieTrotter_ising1_exact (τ : ℝ) :
    lieTrotter isingOneQubitList (τ : ℂ) =
      ((Real.cos τ ^ 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin τ * Real.cos τ)) • (pauliX + pauliZ) -
        ((Real.sin τ ^ 2 : ℝ) : ℂ) • (pauliX * pauliZ) := by
  simp only [isingOneQubitList, lieTrotter_cons, lieTrotter_nil, mul_one]
  rw [exp_neg_I_mul_of_sq_eq_one pauliX_mul_self τ, exp_neg_I_mul_of_sq_eq_one pauliZ_mul_self τ]
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_one, one_mul, mul_one, smul_add]
  have hcos2 : (Real.cos τ : ℂ) * (Real.cos τ : ℂ) = ((Real.cos τ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, sq]
  have hsin2 : (Complex.I * (Real.sin τ : ℂ)) * (Complex.I * (Real.sin τ : ℂ)) =
      -((Real.sin τ ^ 2 : ℝ) : ℂ) := by
    calc
      Complex.I * (Real.sin τ : ℂ) * (Complex.I * (Real.sin τ : ℂ))
          = (Complex.I * Complex.I) * ((Real.sin τ : ℂ) * (Real.sin τ : ℂ)) := by ring
      _ = -((Real.sin τ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_mul, sq]
  have hsc1 : (Real.cos τ : ℂ) * (Complex.I * (Real.sin τ : ℂ)) =
      Complex.I * (Real.sin τ * Real.cos τ : ℂ) := by ring
  have hsc2 : (Complex.I * (Real.sin τ : ℂ)) * (Real.cos τ : ℂ) =
      Complex.I * (Real.sin τ * Real.cos τ : ℂ) := by ring
  rw [hcos2, hsin2, hsc1, hsc2, neg_smul, sub_neg_eq_add]
  abel

private lemma lieTrotter_ising1_pow_offdiag_diff {τ : ℝ} (hτ : 0 < Real.sin τ) (k : ℕ) :
    let θ := Real.arccos (Real.cos τ ^ 2)
    (lieTrotter isingOneQubitList (τ : ℂ) ^ k) false true -
      (lieTrotter isingOneQubitList (τ : ℂ) ^ k) true false =
      ((2 * Real.sin ((k : ℝ) * θ) * Real.sin τ / Real.sqrt (1 + Real.cos τ ^ 2) : ℝ) : ℂ) := by
  intro θ
  have hcos2_le : Real.cos τ ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq τ; nlinarith [sq_nonneg (Real.sin τ)]
  have hcos2_nonneg : 0 ≤ Real.cos τ ^ 2 := sq_nonneg _
  have hden_pos : 0 < Real.sqrt (1 + Real.cos τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsinθ_eq : Real.sin θ = Real.sin τ * Real.sqrt (1 + Real.cos τ ^ 2) := by
    dsimp only [θ]
    rw [Real.sin_arccos]
    have hfac : 1 - (Real.cos τ ^ 2) ^ 2 = Real.sin τ ^ 2 * (1 + Real.cos τ ^ 2) := by
      have := Real.sin_sq_add_cos_sq τ
      nlinarith
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hτ)]
  have hcosθ_eq : Real.cos θ = Real.cos τ ^ 2 :=
    Real.cos_arccos (by linarith) hcos2_le
  set s := Real.sqrt (1 + Real.cos τ ^ 2)
  set N : Matrix Bool Bool ℂ :=
    ((Real.cos τ / s : ℝ) : ℂ) • (pauliX + pauliZ) +
      (-Complex.I * (Real.sin τ / s : ℝ)) • (pauliX * pauliZ)
  have hN_sq : N * N = 1 := by
    dsimp only [N]
    have hXZ_add : (pauliX + pauliZ) * (pauliX + pauliZ) = (2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      rw [add_mul, mul_add, mul_add, pauliX_mul_self, pauliZ_mul_self, pauliZ_mul_pauliX]
      rw [two_smul]
      abel
    have hanti : (pauliX + pauliZ) * (pauliX * pauliZ) +
        (pauliX * pauliZ) * (pauliX + pauliZ) = 0 := by
      ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply]
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, hXZ_add, pauliXZ_sq]
    have hcross :
        (((Real.cos τ / s : ℝ) : ℂ) * (-Complex.I * (Real.sin τ / s : ℝ))) •
            ((pauliX + pauliZ) * (pauliX * pauliZ)) +
          ((-Complex.I * (Real.sin τ / s : ℝ)) * ((Real.cos τ / s : ℝ) : ℂ)) •
            ((pauliX * pauliZ) * (pauliX + pauliZ)) = 0 := by
      rw [mul_comm ((-Complex.I * (Real.sin τ / s : ℝ))) ((Real.cos τ / s : ℝ) : ℂ),
        ← smul_add, hanti, smul_zero]
    have hsq_s : s ^ 2 = 1 + Real.cos τ ^ 2 := Real.sq_sqrt (by positivity)
    have hcoeff :
        (((Real.cos τ / s : ℝ) : ℂ) * ((Real.cos τ / s : ℝ) : ℂ)) * 2 +
          ((-Complex.I * (Real.sin τ / s : ℝ)) *
            (-Complex.I * (Real.sin τ / s : ℝ))) * (-1) = 1 := by
      have hII : (-Complex.I) * (-Complex.I) = -1 := by
        rw [neg_mul_neg, Complex.I_mul_I]
      have hre : (Real.cos τ / s) ^ 2 * 2 + (Real.sin τ / s) ^ 2 = 1 := by
        have hs0 : s ≠ 0 := ne_of_gt hden_pos
        have hsc := Real.sin_sq_add_cos_sq τ
        field_simp [hs0]
        nlinarith [hsq_s, hsc]
      have hre_c : (((Real.cos τ / s) ^ 2 * 2 + (Real.sin τ / s) ^ 2 : ℝ) : ℂ) = 1 := by
        rw [hre]; norm_num
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat] at hre_c
      calc
        (((Real.cos τ / s : ℝ) : ℂ) * ((Real.cos τ / s : ℝ) : ℂ)) * 2 +
            ((-Complex.I * (Real.sin τ / s : ℝ)) * (-Complex.I * (Real.sin τ / s : ℝ))) * (-1)
            = ((Real.cos τ / s : ℝ) : ℂ) ^ 2 * 2 +
                ((-Complex.I) * (-Complex.I)) * (-1) * ((Real.sin τ / s : ℝ) : ℂ) ^ 2 := by ring
        _ = ((Real.cos τ / s : ℝ) : ℂ) ^ 2 * 2 + ((Real.sin τ / s : ℝ) : ℂ) ^ 2 := by
              rw [hII]; ring
        _ = 1 := hre_c
    have hcomb :
        (((Real.cos τ / s : ℝ) : ℂ) * ((Real.cos τ / s : ℝ) : ℂ)) •
            ((2 : ℂ) • (1 : Matrix Bool Bool ℂ)) +
          (((Real.cos τ / s : ℝ) : ℂ) * (-Complex.I * (Real.sin τ / s : ℝ))) •
            ((pauliX + pauliZ) * (pauliX * pauliZ)) +
          (((-Complex.I * (Real.sin τ / s : ℝ)) * ((Real.cos τ / s : ℝ) : ℂ)) •
              ((pauliX * pauliZ) * (pauliX + pauliZ)) +
            ((-Complex.I * (Real.sin τ / s : ℝ)) * (-Complex.I * (Real.sin τ / s : ℝ))) •
              (-(1 : Matrix Bool Bool ℂ))) =
          ((((Real.cos τ / s : ℝ) : ℂ) * ((Real.cos τ / s : ℝ) : ℂ)) * 2 +
            ((-Complex.I * (Real.sin τ / s : ℝ)) * (-Complex.I * (Real.sin τ / s : ℝ))) * (-1)) •
              (1 : Matrix Bool Bool ℂ) +
          ((((Real.cos τ / s : ℝ) : ℂ) * (-Complex.I * (Real.sin τ / s : ℝ))) •
              ((pauliX + pauliZ) * (pauliX * pauliZ)) +
            ((-Complex.I * (Real.sin τ / s : ℝ)) * ((Real.cos τ / s : ℝ) : ℂ)) •
              ((pauliX * pauliZ) * (pauliX + pauliZ))) := by
      simp only [smul_smul, smul_neg, add_smul, mul_neg, mul_one, neg_smul]
      abel
    rw [hcomb, hcoeff, hcross, one_smul, add_zero]
  have hS1_eq : lieTrotter isingOneQubitList (τ : ℂ) =
      (Real.cos θ : ℂ) • (1 : Matrix Bool Bool ℂ) - (Complex.I * Real.sin θ) • N := by
    rw [lieTrotter_ising1_exact τ, hcosθ_eq, hsinθ_eq]
    dsimp only [N]
    conv_rhs => rw [smul_add, smul_smul, smul_smul]
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
    have h1 : Complex.I * ((Real.sin τ * s : ℝ) : ℂ) * ((Real.cos τ / s : ℝ) : ℂ) =
        Complex.I * (Real.sin τ * Real.cos τ : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div]
      field_simp [hs0]
    have h2 : Complex.I * ((Real.sin τ * s : ℝ) : ℂ) * (-Complex.I * ((Real.sin τ / s : ℝ) : ℂ)) =
        ((Real.sin τ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
      have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      calc
        Complex.I * ((Real.sin τ : ℂ) * (s : ℂ)) * (-Complex.I * ((Real.sin τ : ℂ) / (s : ℂ)))
            = (Complex.I * (-Complex.I)) * ((Real.sin τ : ℂ) * (Real.sin τ : ℂ)) *
                ((s : ℂ) / (s : ℂ)) := by ring
        _ = (Real.sin τ : ℂ) ^ 2 := by rw [hII, div_self hs0]; ring
    rw [h1, h2]
    abel
  rw [hS1_eq, involution_euler_pow hN_sq θ k]
  have hXft : pauliX false true = 1 := by simp [pauliX_apply]
  have hXtf : pauliX true false = 1 := by simp [pauliX_apply]
  have hZft : pauliZ false true = 0 := by simp [pauliZ_apply]
  have hZtf : pauliZ true false = 0 := by simp [pauliZ_apply]
  have hXZft : (pauliX * pauliZ) false true = -1 := by
    simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply]
  have hXZtf : (pauliX * pauliZ) true false = 1 := by
    simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, N, Matrix.add_apply, hXft, hXtf, hZft, hZtf, hXZft, hXZtf,
    smul_eq_mul, mul_zero, zero_sub, sub_neg_eq_add, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  calc
    -(Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) *
        ((Real.cos τ : ℂ) / (s : ℂ) * (1 + 0) + -Complex.I * ((Real.sin τ : ℂ) / (s : ℂ)) * -1)) +
      Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) *
        ((Real.cos τ : ℂ) / (s : ℂ) * (1 + 0) + -Complex.I * ((Real.sin τ : ℂ) / (s : ℂ)) * 1)
        = (Complex.I * (-Complex.I)) * (2 * (Real.sin ((k : ℝ) * θ) : ℂ) *
            ((Real.sin τ : ℂ) / (s : ℂ))) := by ring
    _ = 2 * (Real.sin ((k : ℝ) * θ) : ℂ) * (Real.sin τ : ℂ) / (s : ℂ) := by rw [hII]; ring

private lemma tendsto_arccos_cos_sq_div :
    Tendsto (fun τ : ℝ ↦ Real.arccos (Real.cos τ ^ 2) / τ) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  have h_sin_ratio : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [slope_def_field, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hd
  have h_sin_gt : Tendsto (fun τ : ℝ ↦ Real.sin τ / τ) (𝓝[>] 0) (𝓝 1) :=
    h_sin_ratio.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
  have h_sqrt : Tendsto (fun τ : ℝ ↦ Real.sqrt (1 + Real.cos τ ^ 2))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    have hc : Continuous (fun τ : ℝ ↦ Real.sqrt (1 + Real.cos τ ^ 2)) := by fun_prop
    have ht := hc.tendsto 0
    norm_num [Real.cos_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have h_θ_tend : Tendsto (fun τ : ℝ ↦ Real.arccos (Real.cos τ ^ 2)) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous (fun τ : ℝ ↦ Real.arccos (Real.cos τ ^ 2)) := by fun_prop
      have ht := hc.tendsto 0
      simp only [Real.cos_zero, one_pow, Real.arccos_one] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with τ hτ
      have hsin_pos : 0 < Real.sin τ :=
        Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [Real.pi_pos, hτ.2])
      have hcos_lt : Real.cos τ ^ 2 < 1 := by
        have := Real.sin_sq_add_cos_sq τ; nlinarith
      intro h0
      have hcos_eq := congrArg Real.cos h0
      rw [Real.cos_arccos (by nlinarith [sq_nonneg (Real.cos τ)]) (le_of_lt hcos_lt),
        Real.cos_zero] at hcos_eq
      linarith
  have h_sinθ_div_θ : Tendsto (fun τ : ℝ ↦ Real.sin (Real.arccos (Real.cos τ ^ 2)) /
      Real.arccos (Real.cos τ ^ 2)) (𝓝[>] 0) (𝓝 1) :=
    h_sin_ratio.comp h_θ_tend
  have h_θ_div_sinθ : Tendsto (fun τ : ℝ ↦ Real.arccos (Real.cos τ ^ 2) /
      Real.sin (Real.arccos (Real.cos τ ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hinv := h_sinθ_div_θ.inv₀ one_ne_zero
    simp only [inv_one, inv_div] at hinv
    exact hinv
  have h_prod := (h_θ_div_sinθ.mul h_sin_gt).mul h_sqrt
  simp only [one_mul] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with τ hτ
  have hsin_pos : 0 < Real.sin τ :=
    Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [Real.pi_pos, hτ.2])
  have hden_pos : 0 < Real.sqrt (1 + Real.cos τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsinθ : Real.sin (Real.arccos (Real.cos τ ^ 2)) =
      Real.sin τ * Real.sqrt (1 + Real.cos τ ^ 2) := by
    rw [Real.sin_arccos]
    have hfac : 1 - (Real.cos τ ^ 2) ^ 2 = Real.sin τ ^ 2 * (1 + Real.cos τ ^ 2) := by
      have := Real.sin_sq_add_cos_sq τ; nlinarith
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hsin_pos)]
  rw [hsinθ]
  have hτ0 : τ ≠ 0 := ne_of_gt hτ.1
  have hsin0 : Real.sin τ ≠ 0 := ne_of_gt hsin_pos
  have hs0 : Real.sqrt (1 + Real.cos τ ^ 2) ≠ 0 := ne_of_gt hden_pos
  field_simp [hτ0, hsin0, hs0]

private lemma lieTrotter_ising1_offdiag_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ (k : ℂ) *
        ((lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k -
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum)) false true -
          (lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k -
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum)) true false))
      atTop (𝓝 ((Real.sqrt 2 * t * Real.sin (Real.sqrt 2 * t) : ℝ) : ℂ)) := by
  have hτ_tend : Tendsto (fun k : ℕ ↦ t / (k : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using h0.const_mul t
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact div_pos ht (by exact_mod_cast hk)
  have h_kθ : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.arccos (Real.cos (t / (k : ℝ)) ^ 2))
      atTop (𝓝 (Real.sqrt 2 * t)) := by
    have h1 := (tendsto_arccos_cos_sq_div.comp hτ_tend).mul_const t
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht0 : t ≠ 0 := ne_of_gt ht
    dsimp only [Function.comp_def]
    field_simp [hk0, ht0]
  have h_sin_kθ :
      Tendsto (fun k : ℕ ↦ Real.sin ((k : ℝ) * Real.arccos (Real.cos (t / (k : ℝ)) ^ 2)))
        atTop (𝓝 (Real.sin (Real.sqrt 2 * t))) :=
    (Real.continuous_sin.tendsto _).comp h_kθ
  have h_ksin : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.sin (t / (k : ℝ))) atTop (𝓝 t) := by
    have h_sin_gt : Tendsto (fun τ : ℝ ↦ Real.sin τ / τ) (𝓝[>] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      have hne : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
        simpa [slope_def_field, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hd
      exact hne.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    have h1 := (h_sin_gt.comp hτ_tend).mul_const t
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht0 : t ≠ 0 := ne_of_gt ht
    dsimp only [Function.comp_def]
    field_simp [hk0, ht0]
  have h_sqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (1 + Real.cos (t / (k : ℝ)) ^ 2))
      atTop (𝓝 (Real.sqrt 2)) := by
    have hc : Continuous (fun τ : ℝ ↦ Real.sqrt (1 + Real.cos τ ^ 2)) := by fun_prop
    have h0 := hc.tendsto 0
    norm_num [Real.cos_zero] at h0
    exact (h0.mono_left nhdsWithin_le_nhds).comp hτ_tend
  have h_real : Tendsto (fun k : ℕ ↦
      (2 * Real.sin ((k : ℝ) * Real.arccos (Real.cos (t / (k : ℝ)) ^ 2)) *
        ((k : ℝ) * Real.sin (t / (k : ℝ)))) / Real.sqrt (1 + Real.cos (t / (k : ℝ)) ^ 2))
      atTop (𝓝 (Real.sqrt 2 * t * Real.sin (Real.sqrt 2 * t))) := by
    have hlim := ((h_sin_kθ.const_mul 2).mul h_ksin).div h_sqrt (by positivity)
    have heq : 2 * Real.sin (Real.sqrt 2 * t) * t / Real.sqrt 2 =
        Real.sqrt 2 * t * Real.sin (Real.sqrt 2 * t) := by
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_eq_iff hs2]
      calc
        2 * Real.sin (Real.sqrt 2 * t) * t
            = Real.sqrt 2 ^ 2 * Real.sin (Real.sqrt 2 * t) * t := by rw [hsq]
        _ = Real.sqrt 2 * t * Real.sin (Real.sqrt 2 * t) * Real.sqrt 2 := by ring
    rwa [heq] at hlim
  have h_cplx := (Complex.continuous_ofReal.tendsto _).comp h_real
  refine h_cplx.congr' ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (t / Real.pi)
  filter_upwards [Filter.eventually_ge_atTop (max 1 K)] with k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have htk_lt_pi : t / (k : ℝ) < Real.pi := by
    have hk_gt : t / Real.pi < (k : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_right _ _) hk)
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ Real.pi_pos).mp hk_gt
    linarith
  have hsin_pos : 0 < Real.sin (t / (k : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos ht hk_pos) htk_lt_pi
  have hcast : ((t / (k : ℝ) : ℝ) : ℂ) = (t : ℂ) / (k : ℂ) := by push_cast; rfl
  have hdiff_pow := lieTrotter_ising1_pow_offdiag_diff hsin_pos k
  rw [hcast] at hdiff_pow
  have hdiff_exp := exp_ising1_offdiag_diff (t : ℂ)
  dsimp only [Function.comp_def]
  simp only [Matrix.sub_apply]
  have hrew :
      (lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k) false true -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum) false true -
        ((lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k) true false -
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum) true false) =
      ((lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k) false true -
        (lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k) true false) -
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum) false true -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum) true false) := by ring
  rw [hrew, hdiff_exp, sub_zero, hdiff_pow]
  push_cast
  ring

/-- Formalization Note disproof of the Appendix A (`main.tex:590-593`) $t$-independence remark:
there does NOT exist a $t$-independent matrix `A₁` such that for every `t > 0`,
`k • (S₁(t/k)^k - exp(-i H t)) → t² • A₁` as `k → ∞` on the 1-qubit Ising Hamiltonian
`H = X + Z`. (As proved in `ProductFormula.lean` and `MultiProductError.lean`, the coefficients
`E_n(t)` are `k`-independent for each fixed `t`, which suffices for all MPF error cancellations.) -/
theorem lieTrotter_ising1_first_coeff_not_t_independent :
    ¬ ∃ A₁ : Matrix Bool Bool ℂ, ∀ t : ℝ, 0 < t →
      Tendsto (fun k : ℕ ↦ (k : ℂ) •
          (lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k -
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum)))
        atTop (𝓝 ((t ^ 2 : ℂ) • A₁)) := by
  rintro ⟨A₁, hA₁⟩
  have hval : ∀ t : ℝ, 0 < t →
      (t ^ 2 : ℂ) * (A₁ false true - A₁ true false) =
        ((Real.sqrt 2 * t * Real.sin (Real.sqrt 2 * t) : ℝ) : ℂ) := by
    intro t ht
    have htend := hA₁ t ht
    have hcont : Continuous (fun M : Matrix Bool Bool ℂ ↦ M false true - M true false) := by
      have h1 : Continuous (fun M : Matrix Bool Bool ℂ ↦ M false true) :=
        (continuous_apply true).comp (continuous_apply false)
      have h2 : Continuous (fun M : Matrix Bool Bool ℂ ↦ M true false) :=
        (continuous_apply false).comp (continuous_apply true)
      exact h1.sub h2
    have h1 := (hcont.tendsto _).comp htend
    have h1' : Tendsto (fun k : ℕ ↦ (k : ℂ) *
        ((lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k -
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum)) false true -
          (lieTrotter isingOneQubitList ((t : ℂ) / k) ^ k -
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum)) true false))
        atTop (𝓝 ((t ^ 2 : ℂ) * (A₁ false true - A₁ true false))) := by
      refine (h1.congr fun k ↦ ?_).trans ?_
      · dsimp only [Function.comp_def]
        simp only [Matrix.smul_apply, smul_eq_mul, mul_sub]
      · simp only [Matrix.smul_apply, smul_eq_mul, mul_sub]
        exact tendsto_id
    exact tendsto_nhds_unique h1' (lieTrotter_ising1_offdiag_limit ht)
  have ht1 : 0 < Real.pi / Real.sqrt 2 := div_pos Real.pi_pos (by positivity)
  have ht2 : 0 < Real.pi / (2 * Real.sqrt 2) := div_pos Real.pi_pos (by positivity)
  have heq1 := hval (Real.pi / Real.sqrt 2) ht1
  have harg1 : Real.sqrt 2 * (Real.pi / Real.sqrt 2) = Real.pi :=
    mul_div_cancel₀ Real.pi (by positivity)
  rw [harg1, Real.sin_pi, mul_zero, Complex.ofReal_zero] at heq1
  have ht1_ne : ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt ht1))
  have hA0 : A₁ false true - A₁ true false = 0 :=
    (mul_eq_zero.mp heq1).resolve_left ht1_ne
  have heq2 := hval (Real.pi / (2 * Real.sqrt 2)) ht2
  have harg2 : Real.sqrt 2 * (Real.pi / (2 * Real.sqrt 2)) = Real.pi / 2 := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
  rw [hA0, mul_zero, harg2, Real.sin_pi_div_two, mul_one] at heq2
  have hpos2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hre := congrArg Complex.re heq2
  simp only [Complex.zero_re, Complex.ofReal_re] at hre
  linarith

end DisproofAppendixATIndependence

section DisproofOffByOneExponent

private lemma exp_ising1_exact (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • isingOneQubitList.sum) =
      (Real.cos (Real.sqrt 2 * t) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin (Real.sqrt 2 * t) / Real.sqrt 2)) • (pauliX + pauliZ) := by
  set N : Matrix Bool Bool ℂ := ((Real.sqrt 2)⁻¹ : ℂ) • (pauliX + pauliZ)
  have hN_sq : N * N = 1 := by
    dsimp only [N]
    rw [smul_mul_smul_comm]
    have hXZ : (pauliX + pauliZ) * (pauliX + pauliZ) = (2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      rw [add_mul, mul_add, mul_add, pauliX_mul_self, pauliZ_mul_self, pauliZ_mul_pauliX, two_smul]
      abel
    rw [hXZ, smul_smul]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h1 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * 2 = 1 := by
      field_simp [hs2]
      exact hsq.symm
    rw [h1, one_smul]
  have hgen : (-Complex.I * (t : ℂ)) • isingOneQubitList.sum =
      (-Complex.I * ((Real.sqrt 2 * t : ℝ) : ℂ)) • N := by
    dsimp only [isingOneQubitList, N]
    simp only [List.sum_cons, List.sum_nil, add_zero, smul_smul]
    congr 1
    push_cast
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hs2]
  rw [hgen, exp_neg_I_mul_of_sq_eq_one hN_sq (Real.sqrt 2 * t)]
  dsimp only [N]
  rw [smul_smul]
  congr 2
  ring

private lemma suzukiSecondOrder_ising1_exact (τ : ℝ) :
    suzukiSecondOrder isingOneQubitList (τ : ℂ) =
      ((Real.cos τ ^ 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * Real.sin τ) • (((Real.cos τ : ℝ) : ℂ) • pauliX + pauliZ) := by
  have hcast : ((τ : ℂ) / 2) = ((τ / 2 : ℝ) : ℂ) := by push_cast; rfl
  dsimp only [isingOneQubitList]
  rw [suzukiSecondOrder_pair, hcast]
  have hZZ : NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ) *
      NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ) =
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • pauliZ) := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
    congr 2; push_cast; ring
  have hassoc :
      NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) *
        NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ) *
        (NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ) *
          NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX)) =
      NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) *
        NormedSpace.exp ((-Complex.I * (τ : ℂ)) • pauliZ) *
        NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) := by
    calc
      NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) *
          NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ) *
          (NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ) *
            NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX))
          = NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) *
              (NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ) *
                NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliZ)) *
              NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) := by
            simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) *
            NormedSpace.exp ((-Complex.I * (τ : ℂ)) • pauliZ) *
            NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) := by rw [hZZ]
  rw [hassoc, exp_neg_I_mul_of_sq_eq_one pauliZ_mul_self τ]
  have hXX : NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) *
      NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) =
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • pauliX) := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
    congr 2; push_cast; ring
  have hXZX : NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) * pauliZ *
      NormedSpace.exp ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) • pauliX) = pauliZ := by
    rw [exp_neg_I_mul_of_sq_eq_one pauliX_mul_self (τ / 2)]
    have hZ_comm : pauliZ * ((Real.cos (τ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * Real.sin (τ / 2)) • pauliX) =
        ((Real.cos (τ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) +
          (Complex.I * Real.sin (τ / 2)) • pauliX) * pauliZ := by
      rw [mul_sub, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        mul_one, one_mul, pauliZ_mul_pauliX, smul_neg, sub_neg_eq_add]
    rw [Matrix.mul_assoc, hZ_comm, ← Matrix.mul_assoc]
    have hprod : ((Real.cos (τ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
          (Complex.I * Real.sin (τ / 2)) • pauliX) *
        ((Real.cos (τ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) +
          (Complex.I * Real.sin (τ / 2)) • pauliX) = 1 := by
      rw [sub_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, mul_one, one_mul, mul_one, pauliX_mul_self]
      have hsc : (Real.cos (τ / 2) : ℂ) * (Real.cos (τ / 2) : ℂ) -
          (Complex.I * (Real.sin (τ / 2) : ℂ)) * (Complex.I * (Real.sin (τ / 2) : ℂ)) = 1 := by
        have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have h1 := Real.sin_sq_add_cos_sq (τ / 2)
        have h1c : ((Real.sin (τ / 2) ^ 2 + Real.cos (τ / 2) ^ 2 : ℝ) : ℂ) = 1 := by
          rw [h1]; norm_num
        simp only [Complex.ofReal_add, Complex.ofReal_pow] at h1c
        calc
          (Real.cos (τ / 2) : ℂ) * (Real.cos (τ / 2) : ℂ) -
              Complex.I * (Real.sin (τ / 2) : ℂ) * (Complex.I * (Real.sin (τ / 2) : ℂ))
              = (Real.cos (τ / 2) : ℂ) ^ 2 -
                  (Complex.I * Complex.I) * (Real.sin (τ / 2) : ℂ) ^ 2 := by ring
          _ = (Real.sin (τ / 2) : ℂ) ^ 2 + (Real.cos (τ / 2) : ℂ) ^ 2 := by rw [hII]; ring
          _ = 1 := h1c
      have hmid : ((Real.cos (τ / 2) : ℂ) * (Complex.I * (Real.sin (τ / 2) : ℂ))) • pauliX -
          ((Complex.I * (Real.sin (τ / 2) : ℂ)) * (Real.cos (τ / 2) : ℂ)) • pauliX = 0 := by
        rw [mul_comm (Complex.I * (Real.sin (τ / 2) : ℂ)) (Real.cos (τ / 2) : ℂ), sub_self]
      calc
        ((Real.cos (τ / 2) : ℂ) * (Real.cos (τ / 2) : ℂ)) • (1 : Matrix Bool Bool ℂ) +
            ((Real.cos (τ / 2) : ℂ) * (Complex.I * (Real.sin (τ / 2) : ℂ))) • pauliX -
            (((Complex.I * (Real.sin (τ / 2) : ℂ)) * (Real.cos (τ / 2) : ℂ)) • pauliX +
              ((Complex.I * (Real.sin (τ / 2) : ℂ)) * (Complex.I * (Real.sin (τ / 2) : ℂ))) • 1)
            = ((Real.cos (τ / 2) : ℂ) * (Real.cos (τ / 2) : ℂ) -
                (Complex.I * (Real.sin (τ / 2) : ℂ)) * (Complex.I * (Real.sin (τ / 2) : ℂ))) •
                (1 : Matrix Bool Bool ℂ) +
              (((Real.cos (τ / 2) : ℂ) * (Complex.I * (Real.sin (τ / 2) : ℂ))) • pauliX -
                ((Complex.I * (Real.sin (τ / 2) : ℂ)) * (Real.cos (τ / 2) : ℂ)) • pauliX) := by
              rw [sub_smul]; abel
        _ = 1 := by rw [hsc, hmid, one_smul, add_zero]
    rw [hprod, one_mul]
  rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_one, hXX, hXZX, exp_neg_I_mul_of_sq_eq_one pauliX_mul_self τ, smul_sub, smul_add,
    smul_smul, smul_smul, smul_smul]
  have hc2 : (Real.cos τ : ℂ) * (Real.cos τ : ℂ) = ((Real.cos τ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hsc : (Real.cos τ : ℂ) * (Complex.I * (Real.sin τ : ℂ)) =
      Complex.I * (Real.sin τ : ℂ) * (Real.cos τ : ℂ) := by ring
  rw [hc2, hsc]
  abel

/-- Exact expectation value `⟨0 | U(t)ᴴ Z U(t) | 0⟩ = 0` for `H = X + Z` at
`t = π / (2 √2)`. -/
theorem ising1_exact_expectation_eq_zero :
    expectationValue ketZero pauliZ
        (NormedSpace.exp ((-Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) •
          isingOneQubitList.sum)) = 0 := by
  rw [expectationValue_eq_inner_evolved, exp_ising1_exact]
  have harg : Real.sqrt 2 * (Real.pi / (2 * Real.sqrt 2)) = Real.pi / 2 := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
  rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, zero_smul, zero_sub, Complex.ofReal_one]
  set U : Matrix Bool Bool ℂ :=
    -((Complex.I * (1 / (Real.sqrt 2 : ℝ))) • (pauliX + pauliZ))
  have hv_false : (U.toEuclideanLin ketZero) false = -(Complex.I * (1 / (Real.sqrt 2 : ℝ))) := by
    simp [U, ketZero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      pauliX_apply, pauliZ_apply]
  have hv_true : (U.toEuclideanLin ketZero) true = -(Complex.I * (1 / (Real.sqrt 2 : ℝ))) := by
    simp [U, ketZero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      pauliX_apply, pauliZ_apply]
  have hZ_true : (pauliZ.toEuclideanLin (U.toEuclideanLin ketZero)) true =
      -(U.toEuclideanLin ketZero true) := by
    change (pauliZ *ᵥ (U.toEuclideanLin ketZero).ofLp) true =
      -((U.toEuclideanLin ketZero).ofLp true)
    rw [pauliZ_mulVec]
    simp
  have hZ_false : (pauliZ.toEuclideanLin (U.toEuclideanLin ketZero)) false =
      U.toEuclideanLin ketZero false := by
    change (pauliZ *ᵥ (U.toEuclideanLin ketZero).ofLp) false = (U.toEuclideanLin ketZero).ofLp false
    rw [pauliZ_mulVec]
    simp
  rw [PiLp.inner_apply, Fintype.sum_bool, hZ_true, hZ_false, hv_false, hv_true]
  simp only [RCLike.inner_apply]
  ring

/-- Unconditional pointwise lower bound for `S₂(t/k)^k` on `H = X + Z`, `O = Z`, `ψ = |0⟩` at
`t = π / (2 √2)`: for EVERY `k ≥ 1`,
`Re ⟨0 | (S₂(t/k)^k)ᴴ Z S₂(t/k)^k | 0⟩ ≥ 1 / (4 k²)`. -/
theorem suzukiSecondOrder_ising1_expectation_ge (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (4 * (k : ℝ) ^ 2) ≤
      (expectationValue ketZero pauliZ
        (suzukiFormula isingOneQubitList 1
          (((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) / (k : ℂ)) ^ k)).re := by
  set t : ℝ := Real.pi / (2 * Real.sqrt 2)
  set τ : ℝ := t / (k : ℝ)
  have hcast : ((t : ℂ) / (k : ℂ)) = (τ : ℂ) := by push_cast [τ]; rfl
  rw [suzukiFormula_one, hcast, expectationValue_eq_inner_evolved, suzukiSecondOrder_ising1_exact τ]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : 0 < t := div_pos Real.pi_pos (by positivity)
  have hτ_pos : 0 < τ := div_pos ht_pos hk_pos
  have hτ_le : τ ≤ Real.pi / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have ht_le : t ≤ Real.pi / 2 := by
      dsimp only [t]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    exact le_trans (div_le_self (le_of_lt ht_pos) hk1) ht_le
  have hsin_ge : (1 : ℝ) / (Real.sqrt 2 * (k : ℝ)) ≤ Real.sin τ := by
    have hj := Real.mul_le_sin (le_of_lt hτ_pos) hτ_le
    have hval : 2 / Real.pi * τ = 1 / (Real.sqrt 2 * (k : ℝ)) := by
      dsimp only [τ, t]
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      field_simp [hpi0, hs2, hk0]
    rwa [hval] at hj
  have hsin_pos : 0 < Real.sin τ := lt_of_lt_of_le (by positivity) hsin_ge
  set s := Real.sqrt (1 + Real.cos τ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + Real.cos τ ^ 2 := Real.sq_sqrt (by positivity)
  set θ := Real.arccos (Real.cos τ ^ 2)
  have hcos2_le : Real.cos τ ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq τ; nlinarith [sq_nonneg (Real.sin τ)]
  have hcosθ : Real.cos θ = Real.cos τ ^ 2 :=
    Real.cos_arccos (by nlinarith [sq_nonneg (Real.cos τ)]) hcos2_le
  have hsinθ : Real.sin θ = Real.sin τ * s := by
    dsimp only [θ, s]
    rw [Real.sin_arccos]
    have hfac : 1 - (Real.cos τ ^ 2) ^ 2 = Real.sin τ ^ 2 * (1 + Real.cos τ ^ 2) := by
      have := Real.sin_sq_add_cos_sq τ; nlinarith
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hsin_pos)]
  set N : Matrix Bool Bool ℂ := ((s⁻¹ : ℝ) : ℂ) • (((Real.cos τ : ℝ) : ℂ) • pauliX + pauliZ)
  have hN_sq : N * N = 1 := by
    dsimp only [N]
    rw [smul_mul_smul_comm]
    have hinner : (((Real.cos τ : ℝ) : ℂ) • pauliX + pauliZ) *
        (((Real.cos τ : ℝ) : ℂ) • pauliX + pauliZ) =
        ((1 + Real.cos τ ^ 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        pauliX_mul_self, pauliZ_mul_self, pauliZ_mul_pauliX, smul_neg]
      have hc : ((1 + Real.cos τ ^ 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) =
          ((Real.cos τ : ℂ) * (Real.cos τ : ℂ)) • (1 : Matrix Bool Bool ℂ) +
            (1 : Matrix Bool Bool ℂ) := by
        rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, sq, add_smul, one_smul,
          add_comm]
      rw [hc]
      abel
    rw [hinner, smul_smul]
    have hcoeff : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * ((1 + Real.cos τ ^ 2 : ℝ) : ℂ) = 1 := by
      have hre : s⁻¹ * s⁻¹ * (1 + Real.cos τ ^ 2) = 1 := by
        have hs0 : s ≠ 0 := ne_of_gt hs_pos
        rw [← hs_sq]; field_simp [hs0]
      have h1 : ((s⁻¹ * s⁻¹ * (1 + Real.cos τ ^ 2) : ℝ) : ℂ) = 1 := by rw [hre]; norm_num
      simpa using h1
    rw [hcoeff, one_smul]
  have hbase :
      ((Real.cos τ ^ 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin τ : ℂ)) • (((Real.cos τ : ℝ) : ℂ) • pauliX + pauliZ) =
      (Real.cos θ : ℂ) • (1 : Matrix Bool Bool ℂ) - (Complex.I * Real.sin θ) • N := by
    rw [hcosθ, hsinθ]
    dsimp only [N]
    rw [smul_smul]
    congr 2
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    push_cast
    field_simp [hs0]
  rw [hbase, involution_euler_pow hN_sq θ k]
  set M : Matrix Bool Bool ℂ :=
    (Real.cos ((k : ℝ) * θ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
      (Complex.I * Real.sin ((k : ℝ) * θ)) • N
  have hv_false : (M.toEuclideanLin ketZero) false =
      (Real.cos ((k : ℝ) * θ) : ℂ) - Complex.I * (Real.sin ((k : ℝ) * θ) / s : ℝ) := by
    simp only [M, N, ketZero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_bool, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, pauliX_apply, pauliZ_apply, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      WithLp.equiv_symm_apply, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
      Complex.ofReal_div, Complex.ofReal_inv]
    ring
  have hv_true : (M.toEuclideanLin ketZero) true =
      -(Complex.I * (Real.sin ((k : ℝ) * θ) * Real.cos τ / s : ℝ)) := by
    simp only [M, N, ketZero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_bool, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, pauliX_apply, pauliZ_apply, Bool.not_false, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, WithLp.equiv_symm_apply, smul_eq_mul, mul_zero, mul_one,
      zero_add, add_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hinner_eq :
      (⟪M.toEuclideanLin ketZero, pauliZ.toEuclideanLin (M.toEuclideanLin ketZero)⟫_ℂ).re =
      Real.cos ((k : ℝ) * θ) ^ 2 +
        Real.sin ((k : ℝ) * θ) ^ 2 * (Real.sin τ ^ 2 / (1 + Real.cos τ ^ 2)) := by
    have hZ_true : (pauliZ.toEuclideanLin (M.toEuclideanLin ketZero)) true =
        -(M.toEuclideanLin ketZero true) := by
      change (pauliZ *ᵥ (M.toEuclideanLin ketZero).ofLp) true =
        -((M.toEuclideanLin ketZero).ofLp true)
      rw [pauliZ_mulVec]
      simp
    have hZ_false : (pauliZ.toEuclideanLin (M.toEuclideanLin ketZero)) false =
        M.toEuclideanLin ketZero false := by
      change (pauliZ *ᵥ (M.toEuclideanLin ketZero).ofLp) false =
        (M.toEuclideanLin ketZero).ofLp false
      rw [pauliZ_mulVec]
      simp
    rw [PiLp.inner_apply, Fintype.sum_bool, hZ_true, hZ_false, hv_false, hv_true]
    simp only [RCLike.inner_apply, map_neg, map_sub, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, sub_zero, zero_sub, zero_add,
      neg_neg, neg_zero]
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    have hsc := Real.sin_sq_add_cos_sq τ
    have hden0 : 1 + Real.cos τ ^ 2 ≠ 0 := by positivity
    field_simp [hs0, hden0]
    rw [hs_sq]
    linear_combination -Real.sin ((k : ℝ) * θ) ^ 2 * (1 + Real.cos τ ^ 2) * hsc
  rw [hinner_eq]
  have hfrac_le : Real.sin τ ^ 2 / (1 + Real.cos τ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := Real.sin_sq_add_cos_sq τ
    nlinarith [sq_nonneg (Real.cos τ)]
  have hge_frac : Real.sin τ ^ 2 / (1 + Real.cos τ ^ 2) ≤
      Real.cos ((k : ℝ) * θ) ^ 2 +
        Real.sin ((k : ℝ) * θ) ^ 2 * (Real.sin τ ^ 2 / (1 + Real.cos τ ^ 2)) := by
    have h1 := Real.sin_sq_add_cos_sq ((k : ℝ) * θ)
    nlinarith [sq_nonneg (Real.cos ((k : ℝ) * θ))]
  have hfrac_ge_half : Real.sin τ ^ 2 / 2 ≤ Real.sin τ ^ 2 / (1 + Real.cos τ ^ 2) := by
    have hle2 : 1 + Real.cos τ ^ 2 ≤ 2 := by linarith [hcos2_le]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hle2
  have hsin_sq_ge : (1 : ℝ) / (2 * (k : ℝ) ^ 2) ≤ Real.sin τ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (Real.sqrt 2 * (k : ℝ))) hsin_ge 2
    have hval : (1 / (Real.sqrt 2 * (k : ℝ))) ^ 2 = 1 / (2 * (k : ℝ) ^ 2) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rwa [hval] at hsq
  have hhalf : (1 : ℝ) / (4 * (k : ℝ) ^ 2) = (1 / (2 * (k : ℝ) ^ 2)) / 2 := by ring
  linarith

/-- Formalization Note disproof of the literal off-by-one exponent in
`\label{eqn:multi_expectation}` (`main.tex:296`, `2(χ + l) = 4` at `χ = 1, l = 1`) and Table 1
(`\label{tab:compare_literature}`, `main.tex:212-216`, `2l + 1 = 3` at `l = 1`): for the 1-qubit
Ising Hamiltonian `H = X + Z`, `O = Z`, `ψ = |0⟩`, `t = π / (2 √2)`, and the valid `l = 1` weight
`a = ![1]`, `k = ![1]`, the classical expectation-value error is NOT `O(k^{-p})` for ANY `p ≥ 3`
(matching the repaired sharp order `2(χ + l - 1) = 2` proved in
`MultiProductError.classicalMPFExpectation_suzuki_error_isBigO`). -/
theorem suzukiSecondOrder_ising1_refutes_multiExpectation_and_table1 {p : ℕ} (hp : 3 ≤ p) :
    ¬ ((fun α : ℕ ↦
        classicalMPFExpectation (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ α * 1)
            (suzukiFormula isingOneQubitList 1) ketZero pauliZ
            ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) -
          expectationValue ketZero pauliZ
            (NormedSpace.exp ((-Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) •
              isingOneQubitList.sum))) =O[atTop]
        fun α : ℕ ↦ (((α * 1 : ℕ) : ℝ) ^ p)⁻¹) := by
  intro hO
  rw [isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N, hN⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * max C 0)
  set α : ℕ := max 1 (max N K)
  have hα1 : 1 ≤ α := le_max_left _ _
  have hαN : N ≤ α := le_trans (le_max_left _ _) (le_max_right _ _)
  have hαK : K ≤ α := le_trans (le_max_right _ _) (le_max_right _ _)
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα1
  have hbound := hN α hαN
  rw [classicalMPFExpectation_one] at hbound
  simp only [Complex.ofReal_one, one_mul, mul_one, ising1_exact_expectation_eq_zero,
    sub_zero] at hbound
  have hge := suzukiSecondOrder_ising1_expectation_ge α hα1
  have hre_le : (expectationValue ketZero pauliZ
      (suzukiFormula isingOneQubitList 1
        (((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) / (α : ℂ)) ^ α)).re ≤
      ‖expectationValue ketZero pauliZ
        (suzukiFormula isingOneQubitList 1
          (((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) / (α : ℂ)) ^ α)‖ :=
    Complex.re_le_norm _
  have hnorm_rhs : ‖(((α : ℝ) ^ p)⁻¹)‖ = ((α : ℝ) ^ p)⁻¹ :=
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hα_pos) p))
  rw [hnorm_rhs] at hbound
  have hα_ge1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα1
  have hpow_ge : (α : ℝ) ^ 3 ≤ (α : ℝ) ^ p := pow_le_pow_right₀ hα_ge1 hp
  have hinv_le : ((α : ℝ) ^ p)⁻¹ ≤ ((α : ℝ) ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hα_pos 3) hpow_ge
  have hle_C : (1 : ℝ) / (4 * (α : ℝ) ^ 2) ≤ max C 0 * ((α : ℝ) ^ 3)⁻¹ := by
    calc
      (1 : ℝ) / (4 * (α : ℝ) ^ 2)
          ≤ ‖expectationValue ketZero pauliZ
              (suzukiFormula isingOneQubitList 1
                (((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) / (α : ℂ)) ^ α)‖ := le_trans hge hre_le
      _ ≤ C * ((α : ℝ) ^ p)⁻¹ := hbound
      _ ≤ max C 0 * ((α : ℝ) ^ p)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (inv_nonneg.mpr (pow_nonneg (le_of_lt hα_pos) p))
      _ ≤ max C 0 * ((α : ℝ) ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_left hle_C (by positivity : 0 ≤ 4 * (α : ℝ) ^ 3)
  have hlhs : 4 * (α : ℝ) ^ 3 * (1 / (4 * (α : ℝ) ^ 2)) = (α : ℝ) := by
    have hα0 : (α : ℝ) ≠ 0 := ne_of_gt hα_pos
    field_simp [hα0]
  have hrhs : 4 * (α : ℝ) ^ 3 * (max C 0 * ((α : ℝ) ^ 3)⁻¹) = 4 * max C 0 := by
    have hα0 : (α : ℝ) ≠ 0 := ne_of_gt hα_pos
    field_simp [hα0]
  rw [hlhs, hrhs] at hmul
  have hα_gt : 4 * max C 0 < (α : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hαK)
  linarith

end DisproofOffByOneExponent

end Papers.arxiv_2207_11268
