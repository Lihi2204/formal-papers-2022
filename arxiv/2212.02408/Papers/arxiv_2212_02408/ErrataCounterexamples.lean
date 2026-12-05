module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02408.LowRankLDLT
public import Papers.arxiv_2212_02408.BackwardErrorBounds
public import PaperLib.Probability.Queueing.HypoexponentialRate

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Counterexamples for Source Discrepancies in `arXiv:2212.02408`

This module provides compiling counterexamples under standard Lean axioms for the mathematical
discrepancies identified in `arXiv:2212.02408`:

1. `erratum_1_6_singular_lyapunov`: singular $\mathcal{L}_A$ (`A = 0`) where $\mathcal{L}_A^{-l}$
   fails to exist in Equations `\label{1.6}`, `\label{2.11}`, `\label{2.13}`, `\label{2.14}`, and
   `\label{2.15}`, while $\varphi_1(\mathcal{L}_A) = I$ and Algorithm 1 (`alg1Solve`) succeed.
2. `erratum_2_1_zero_denominator`: vanishing denominator $a + b = 0$ in Equation `\label{2.1}`,
   where dividing by $(a + b)^l$ fails while `phiSeries_add_smul_cleared` holds.
3. `erratum_2_10_branch_cut`: periodic rotation $A = \begin{psmallmatrix} 0 & -\pi \\ \pi & 0
   \end{psmallmatrix}$ with $L = \mathcal{L}_{2A} \in \Omega_0$ and $h_0(L) = 0$, where the
   Maclaurin series `\label{2.10}` sums to $-L \ne h_0(L)$, necessitating the ray condition in
   `hasSum_backwardErrorH_of_ray` and `rel_quasiBackwardError_le` (`\label{2.19}`).
4. `erratum_2_29_l1_counterexample`: weighted $\ell^1$ consistent matrix norm on
   $\mathbb{R}^{2 \times 2}$ violating the transpose-free norm bound `\label{2.29}`.
5. `erratum_3_11_missing_transpose`: non-symmetric nilpotent matrix $A$ showing
   $\varphi_0(\mathcal{L}_A)[X] = e^A X (e^A)^T \ne e^A X e^A$ in Equation `\label{3.11}`.
6. `erratum_3_3_hankel_middle_factor`: non-identity Hankel factor $T \otimes D \ne D$ for
   $l = 1, m = 1$ in Equations `\label{3.3}`–`\label{3.4}`.

## Source correspondence

- `arXiv:2212.02408`: Equations `\label{1.6}`, `\label{2.1}`, `\label{2.10}`, `\label{2.11}`,
  `\label{2.13}`, `\label{2.14}`, `\label{2.15}`, `\label{2.19}`, `\label{2.29}`, `\label{3.3}`,
  `\label{3.4}`, and `\label{3.11}`.
-/

public section

namespace Papers.arxiv_2212_02408

open scoped Matrix Kronecker
open NumericalAnalysis

section SingularAndZeroDenominator

/-- Counterexample for Equations `\label{1.6}`, `\label{2.11}`, `\label{2.13}`, `\label{2.14}`,
and `\label{2.15}`: for $n = 1$ and $A = 0$, $\mathcal{L}_A = 0$ is non-invertible, yet
$\varphi_1(\mathcal{L}_A) = I$ and Algorithm 1 returns $\Phi_1^{(1)} = I$. -/
theorem erratum_1_6_singular_lyapunov :
    lyapunovCLM (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 ∧
      ¬ IsUnit (lyapunovCLM (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      lyapunovPhi 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      alg1Solve 1 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 := by
  have hzero : lyapunovCLM (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := lyapunovCLM_zero
  have hnot_unit : ¬ IsUnit (lyapunovCLM (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hzero]
    have hnt :
        Nontrivial (EuclideanSpace ℝ (Fin 1 × Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1 × Fin 1)) := by
      refine ⟨1, 0, fun h10 ↦ ?_⟩
      let v : EuclideanSpace ℝ (Fin 1 × Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      have hv := congr_arg (fun T ↦ (T v) (0, 0)) h10
      simp [v] at hv
    exact not_isUnit_zero
  have hphi : lyapunovPhi 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [lyapunovPhi_eq_tsum, hzero, tsum_eq_single 0]
    · simp
    · intro k hk
      rw [zero_pow hk]
      exact ContinuousLinearMap.ext fun x ↦ by simp
  have halg : alg1Solve 1 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 := by
    have halgB :
        alg1B 1 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 =
          (matrixEuclideanEquiv (Fin 1)).symm
            (taylorPhiRec 1 1 1 (lyapunovCLM (((1 : ℕ) : ℝ)⁻¹ • (0 : Matrix (Fin 1) (Fin 1) ℝ)))
              (matrixEuclideanEquiv (Fin 1) 1)) := rfl
    have htphi :
        taylorPhi 1 1
            (0 : EuclideanSpace ℝ (Fin 1 × Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1 × Fin 1)) =
          ∑ k ∈ Finset.range 2, (((k + 1).factorial : ℝ)⁻¹) •
            ((0 : EuclideanSpace ℝ (Fin 1 × Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1 × Fin 1)) ^ k) :=
      rfl
    have hs : ((1 : ℕ) : ℝ)⁻¹ • (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by simp
    rw [alg1Solve_one, halgB, hs, hzero, taylorPhiRec_self, htphi,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp
  exact ⟨hzero, hnot_unit, hphi, halg⟩

/-- Counterexample for Equation `\label{2.1}`: when $l = 1$, $a = 1$, $b = -1$, and $L = 1$,
$a + b = 0$ so the quotient expression with $(a + b)^{-1}$ evaluates to $0 \ne 1 = \varphi_1(0)$,
whereas the cleared-denominator identity `phiSeries_add_smul_cleared` holds. -/
theorem erratum_2_1_zero_denominator :
    phiSeries 1 ((1 + (-1 : ℝ)) • (1 : ℝ)) = 1 ∧
      (((1 + (-1 : ℝ)) ^ 1)⁻¹) •
        (((1 : ℝ) ^ 1) • (NormedSpace.exp ((-1 : ℝ) • (1 : ℝ)) *
            phiSeries 1 ((1 : ℝ) • (1 : ℝ))) +
          ∑ j ∈ Finset.Icc 1 1,
            ((1 : ℝ) ^ (1 - j) * (-1 : ℝ) ^ j / ((1 - j).factorial : ℝ)) •
              phiSeries j ((-1 : ℝ) • (1 : ℝ))) = 0 ∧
      ((1 + (-1 : ℝ)) ^ 1) • phiSeries 1 ((1 + (-1 : ℝ)) • (1 : ℝ)) =
        ((1 : ℝ) ^ 1) • (NormedSpace.exp ((-1 : ℝ) • (1 : ℝ)) *
            phiSeries 1 ((1 : ℝ) • (1 : ℝ))) +
          ∑ j ∈ Finset.Icc 1 1,
            ((1 : ℝ) ^ (1 - j) * (-1 : ℝ) ^ j / ((1 - j).factorial : ℝ)) •
              phiSeries j ((-1 : ℝ) • (1 : ℝ)) := by
  have hphi0 : phiSeries 1 ((1 + (-1 : ℝ)) • (1 : ℝ)) = 1 := by
    have hab0 : (1 + (-1 : ℝ)) • (1 : ℝ) = 0 := by norm_num
    rw [hab0, phiSeries_eq_tsum ℝ 1 (0 : ℝ), tsum_eq_single 0]
    · simp
    · intro k hk
      rw [zero_pow hk, smul_zero]
  have hinv0 :
      (((1 + (-1 : ℝ)) ^ 1)⁻¹) •
        (((1 : ℝ) ^ 1) • (NormedSpace.exp ((-1 : ℝ) • (1 : ℝ)) *
            phiSeries 1 ((1 : ℝ) • (1 : ℝ))) +
          ∑ j ∈ Finset.Icc 1 1,
            ((1 : ℝ) ^ (1 - j) * (-1 : ℝ) ^ j / ((1 - j).factorial : ℝ)) •
              phiSeries j ((-1 : ℝ) • (1 : ℝ))) = 0 := by
    have h0 : (((1 + (-1 : ℝ)) ^ 1)⁻¹) = 0 := by norm_num
    rw [h0, zero_smul]
  exact ⟨hphi0, hinv0, phiSeries_add_smul_cleared 1 1 (-1) (1 : ℝ)⟩

end SingularAndZeroDenominator

section BranchCut

private def skewJ2 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]

private noncomputable def rotPiMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), -Real.pi; Real.pi, 0]

private lemma rotPiMatrix_eq_smul : rotPiMatrix = Real.pi • skewJ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotPiMatrix, skewJ2]

private lemma skewJ2_sq : skewJ2 ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewJ2, sq, Matrix.mul_apply]

private lemma skewJ2_pow_two_mul (k : ℕ) :
    skewJ2 ^ (2 * k) = (-1 : ℝ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih, skewJ2_sq,
      smul_mul_assoc, mul_neg, mul_one, smul_neg, ← neg_smul, pow_succ', neg_one_mul]

private lemma skewJ2_pow_two_mul_add_one (k : ℕ) :
    skewJ2 ^ (2 * k + 1) = (-1 : ℝ) ^ k • skewJ2 := by
  rw [pow_succ, skewJ2_pow_two_mul, smul_mul_assoc, one_mul]

private lemma exp_smul_skewJ2 (t : ℝ) :
    NormedSpace.exp (t • skewJ2) =
      Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • skewJ2 := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  ext i j
  let entryLM : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let entryCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap entryLM
  have hsum :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) * (((t • skewJ2) ^ n) i j))
        (NormedSpace.exp (t • skewJ2) i j) := by
    have h0 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • skewJ2)).mapL entryCLM
    refine h0.congr_fun fun n ↦ ?_
    rw [NormedSpace.expSeries_apply_eq]
    change (((n.factorial : ℝ)⁻¹) • ((t • skewJ2) ^ n)) i j =
      ((n.factorial : ℝ)⁻¹) * (((t • skewJ2) ^ n) i j)
    rw [Matrix.smul_apply, smul_eq_mul]
  have heven :
      HasSum (fun k : ℕ ↦ (((2 * k).factorial : ℝ)⁻¹) * (((t • skewJ2) ^ (2 * k)) i j))
        (Real.cos t * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
    refine ((Real.hasSum_cos t).mul_right ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).congr_fun
      fun k ↦ ?_
    rw [smul_pow, skewJ2_pow_two_mul, smul_smul, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    ring
  have hodd :
      HasSum (fun k : ℕ ↦ (((2 * k + 1).factorial : ℝ)⁻¹) * (((t • skewJ2) ^ (2 * k + 1)) i j))
        (Real.sin t * skewJ2 i j) := by
    refine ((Real.hasSum_sin t).mul_right (skewJ2 i j)).congr_fun fun k ↦ ?_
    rw [smul_pow, skewJ2_pow_two_mul_add_one, smul_smul, Matrix.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
    ring
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    hsum.unique (heven.even_add_odd hodd)

private lemma taylorExp_zero_zero_scalar (z : ℝ) : taylorExp 0 0 z = 1 := by
  have ht : taylorExp 0 0 z = ∑ k ∈ Finset.range 1, ((k.factorial : ℝ)⁻¹) • (z ^ k) := rfl
  rw [ht]
  simp

private lemma backwardErrorCoeff_zero_zero_succ (k : ℕ) :
    backwardErrorCoeff 0 0 (k + 1) = if k = 0 then -1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simpa using backwardErrorCoeff_succ_sum_deg 0 0
  · simp only [hk, ↓reduceIte, backwardErrorCoeff_def]
    have hev : (fun z : ℝ ↦ backwardErrorH 0 0 z) =ᶠ[nhds (0 : ℝ)] fun z : ℝ ↦ -z := by
      have hlog : ∀ᶠ x : ℝ in nhds (-0), NormedSpace.log (NormedSpace.exp x) = x := by
        simpa using (NormedSpace.eventually_log_exp (A := ℝ))
      refine (continuous_neg.continuousAt.tendsto.eventually hlog).mono fun z hz ↦ ?_
      dsimp only
      rw [backwardErrorH_def, taylorExp_zero_zero_scalar, mul_one]
      exact hz
    rw [hev.iteratedDeriv_eq (k + 1)]
    have hd1 : iteratedDeriv (k + 1) (fun z : ℝ ↦ -z) (0 : ℝ) = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, k + 1 = m + 2 := ⟨k - 1, by omega⟩
      have hderiv : deriv (fun z : ℝ ↦ -z) = fun _ : ℝ ↦ (-1 : ℝ) := by
        ext z
        simp
      rw [hm, show m + 2 = (m + 1) + 1 by omega, iteratedDeriv_succ', hderiv,
        iteratedDeriv_const]
      simp
    rw [hd1, zero_div]

/-- Counterexample for Equations `\label{2.10}` and `\label{2.19}`: for $l = 0$, $m = 0$, and
$A = \begin{psmallmatrix} 0 & -\pi \\ \pi & 0 \end{psmallmatrix}$, the operator
$L = \mathcal{L}_{2A}$ satisfies $e^L = I$, hence $L \in \Omega_0$ and $h_0(L) = 0$, whereas the
Maclaurin series $\sum_{k=1}^\infty c_k L^k$ converges to $-L \ne 0 = h_0(L)$. -/
theorem erratum_2_10_branch_cut :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -Real.pi; Real.pi, 0]
    let L : EuclideanSpace ℝ (Fin 2 × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      lyapunovCLM (n := Fin 2) (2 • A)
    L ∈ omegaSet 0 0 ∧
      backwardErrorH 0 0 L = 0 ∧
      HasSum (fun k : ℕ ↦ backwardErrorCoeff 0 0 (k + 1) • (L ^ (k + 1))) (-L) ∧
      ¬ HasSum (fun k : ℕ ↦ backwardErrorCoeff 0 0 (k + 1) • (L ^ (k + 1)))
        (backwardErrorH 0 0 L) := by
  let _ : NormedAlgebra ℚ
      (EuclideanSpace ℝ (Fin 2 × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let L : EuclideanSpace ℝ (Fin 2 × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    lyapunovCLM (n := Fin 2) (2 • rotPiMatrix)
  have hexpA : NormedSpace.exp (2 • rotPiMatrix) = 1 := by
    have h2A : 2 • rotPiMatrix = (2 * Real.pi) • skewJ2 := by
      rw [rotPiMatrix_eq_smul, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, Nat.cast_ofNat]
    rw [h2A, exp_smul_skewJ2, Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul, add_zero]
  have hexpL : NormedSpace.exp L = 1 := by
    ext x ij
    let X : Matrix (Fin 2) (Fin 2) ℝ := (matrixEuclideanEquiv (Fin 2)).symm x
    have hx : x = matrixEuclideanEquiv (Fin 2) X :=
      ((matrixEuclideanEquiv (Fin 2)).apply_symm_apply x).symm
    dsimp [L]
    rw [hx, exp_lyapunovCLM_apply_equiv, hexpA, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, one_apply_eq_self]
  have hexpNegL : NormedSpace.exp (-L) = 1 := by
    have hmul : NormedSpace.exp (-L) * NormedSpace.exp L = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl L)),
        neg_add_cancel, NormedSpace.exp_zero]
    rwa [hexpL, mul_one] at hmul
  have htaylor0 : taylorExp 0 0 L = 1 := by
    have ht : taylorExp 0 0 L = ∑ k ∈ Finset.range 1, ((k.factorial : ℝ)⁻¹) • (L ^ k) := rfl
    rw [ht]
    simp
  have hmem : L ∈ omegaSet 0 0 := by
    rw [mem_omegaSet_iff]
    refine ⟨?_, isLyapunovOperator_lyapunovCLM _⟩
    rw [hexpNegL, htaylor0, mul_one, sub_self, norm_zero]
    exact zero_lt_one
  have hh0 : backwardErrorH 0 0 L = 0 := by
    rw [backwardErrorH_def, hexpNegL, htaylor0, mul_one, NormedSpace.log_one]
  have hser :
      HasSum (fun k : ℕ ↦ backwardErrorCoeff 0 0 (k + 1) • (L ^ (k + 1))) (-L) := by
    have hsingle :=
      hasSum_single 0 (f := fun k : ℕ ↦ backwardErrorCoeff 0 0 (k + 1) • (L ^ (k + 1)))
        fun k hk ↦ by
          rw [backwardErrorCoeff_zero_zero_succ k, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          exact ContinuousLinearMap.ext fun x ↦ by simp
    have h0term : backwardErrorCoeff 0 0 (0 + 1) • (L ^ (0 + 1)) = -L := by
      rw [backwardErrorCoeff_zero_zero_succ]
      simp only [↓reduceIte, zero_add, pow_one]
      exact neg_one_smul ℝ L
    rwa [h0term] at hsingle
  have hL_ne : -L ≠ 0 := by
    intro h0
    let E00 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]
    have hv := congr_arg
      (fun T ↦ ((matrixEuclideanEquiv (Fin 2)).symm (T (matrixEuclideanEquiv (Fin 2) E00))) 1 0)
      h0
    dsimp [L] at hv
    simp only [neg_apply, lyapunovCLM_apply_equiv, map_neg, LinearEquiv.symm_apply_apply,
      zero_apply, map_zero, Matrix.zero_apply] at hv
    have h2A_eq : (2 : ℕ) • rotPiMatrix = (2 : ℝ) • rotPiMatrix := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat]
    have hentry :
        (((2 : ℕ) • rotPiMatrix) * E00 + E00 * ((2 : ℕ) • rotPiMatrix)ᵀ) 1 0 = 2 * Real.pi := by
      rw [h2A_eq]
      simp [rotPiMatrix, E00]
    rw [Matrix.neg_apply, hentry] at hv
    linarith [Real.pi_pos]
  change L ∈ omegaSet 0 0 ∧
    backwardErrorH 0 0 L = 0 ∧
    HasSum (fun k : ℕ ↦ backwardErrorCoeff 0 0 (k + 1) • (L ^ (k + 1))) (-L) ∧
    ¬ HasSum (fun k : ℕ ↦ backwardErrorCoeff 0 0 (k + 1) • (L ^ (k + 1)))
      (backwardErrorH 0 0 L)
  refine ⟨hmem, hh0, hser, fun hsum ↦ hL_ne ?_⟩
  rw [hh0] at hsum
  exact hser.unique hsum

end BranchCut

section WeightedNormAndCongruence

/-- Diagonal weight vector $w = (1, 10)^T$ on $\mathbb{R}^2$. -/
def weightVec2 : Fin 2 → ℝ := ![1, 10]

/-- Similarity-weighted $\ell^1$ operator norm $\|M\|_w = \|W M W^{-1}\|_1$ on
$\mathbb{R}^{2 \times 2}$ for $W = \mathrm{diag}(1, 10)$. -/
noncomputable def weightedL1Norm2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Matrix.diagonal weightVec2 * M * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)).l1OpNorm

theorem weightedL1Norm2_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    weightedL1Norm2 M =
      (Matrix.diagonal weightVec2 * M * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)).l1OpNorm := by
  rw [weightedL1Norm2.eq_def]

private lemma diag_weight_mul_inv :
    Matrix.diagonal weightVec2 * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightVec2, Matrix.mul_apply]

private lemma diag_inv_mul_weight :
    Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹) * Matrix.diagonal weightVec2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightVec2, Matrix.mul_apply]

private lemma diag_conj_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    (Matrix.diagonal weightVec2 * M * Matrix.diagonal (fun k ↦ (weightVec2 k)⁻¹)) i j =
      weightVec2 i * M i j * (weightVec2 j)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp [weightVec2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma l1OpNorm_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.l1OpNorm = max (|M 0 0| + |M 1 0|) (|M 0 1| + |M 1 1|) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext x
    fin_cases x <;> simp
  rw [Matrix.l1OpNorm_eq_sup_sum, huniv, Finset.sup_insert, Finset.sup_singleton]
  simp [NNReal.coe_max, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]

/-- `weightedL1Norm2` is a consistent (submultiplicative, unital, definite) matrix norm on
$\mathbb{R}^{2 \times 2}$. -/
theorem weightedL1Norm2_consistent (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ weightedL1Norm2 M ∧
      weightedL1Norm2 1 = 1 ∧
      weightedL1Norm2 (M * N) ≤ weightedL1Norm2 M * weightedL1Norm2 N ∧
      (weightedL1Norm2 M = 0 ↔ M = 0) := by
  refine ⟨Matrix.l1OpNorm_nonneg _, ?_, ?_, ?_⟩
  · rw [weightedL1Norm2_def, Matrix.mul_one, diag_weight_mul_inv, l1OpNorm_fin2]
    norm_num
  · have hconj :
        Matrix.diagonal weightVec2 * (M * N) * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹) =
          (Matrix.diagonal weightVec2 * M * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)) *
            (Matrix.diagonal weightVec2 * N * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)) := by
      calc
        Matrix.diagonal weightVec2 * (M * N) * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)
          = Matrix.diagonal weightVec2 * M *
              (Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹) * Matrix.diagonal weightVec2) *
              N * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹) := by
            rw [diag_inv_mul_weight, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal weightVec2 * M * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)) *
              (Matrix.diagonal weightVec2 * N * Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)) := by
            simp only [Matrix.mul_assoc]
    rw [weightedL1Norm2_def, weightedL1Norm2_def, weightedL1Norm2_def, hconj]
    exact Matrix.l1OpNorm_mul_le _ _
  · constructor
    · intro h0
      rw [weightedL1Norm2_def, l1OpNorm_fin2] at h0
      have hmax : max
          (|(Matrix.diagonal weightVec2 * M *
              Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)) 0 0| +
           |(Matrix.diagonal weightVec2 * M *
              Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)) 1 0|)
          (|(Matrix.diagonal weightVec2 * M *
              Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)) 0 1| +
           |(Matrix.diagonal weightVec2 * M *
              Matrix.diagonal (fun i ↦ (weightVec2 i)⁻¹)) 1 1|) ≤ 0 :=
        h0.le
      have hc0 := le_trans (le_max_left _ _) hmax
      have hc1 := le_trans (le_max_right _ _) hmax
      simp only [diag_conj_apply] at hc0 hc1
      have hw_ne : ∀ i : Fin 2, weightVec2 i ≠ 0 := by
        intro i; fin_cases i <;> norm_num [weightVec2]
      ext i j
      fin_cases i <;> fin_cases j
      · have habs : |weightVec2 0 * M 0 0 * (weightVec2 0)⁻¹| = 0 :=
          le_antisymm (by linarith [abs_nonneg (weightVec2 1 * M 1 0 * (weightVec2 0)⁻¹)])
            (abs_nonneg _)
        have hmul := abs_eq_zero.mp habs
        exact (mul_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right (inv_ne_zero (hw_ne 0)))).resolve_left (hw_ne 0)
      · have habs : |weightVec2 0 * M 0 1 * (weightVec2 1)⁻¹| = 0 :=
          le_antisymm (by linarith [abs_nonneg (weightVec2 1 * M 1 1 * (weightVec2 1)⁻¹)])
            (abs_nonneg _)
        have hmul := abs_eq_zero.mp habs
        exact (mul_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right (inv_ne_zero (hw_ne 1)))).resolve_left (hw_ne 0)
      · have habs : |weightVec2 1 * M 1 0 * (weightVec2 0)⁻¹| = 0 :=
          le_antisymm (by linarith [abs_nonneg (weightVec2 0 * M 0 0 * (weightVec2 0)⁻¹)])
            (abs_nonneg _)
        have hmul := abs_eq_zero.mp habs
        exact (mul_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right (inv_ne_zero (hw_ne 0)))).resolve_left (hw_ne 1)
      · have habs : |weightVec2 1 * M 1 1 * (weightVec2 1)⁻¹| = 0 :=
          le_antisymm (by linarith [abs_nonneg (weightVec2 0 * M 0 1 * (weightVec2 1)⁻¹)])
            (abs_nonneg _)
        have hmul := abs_eq_zero.mp habs
        exact (mul_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right (inv_ne_zero (hw_ne 1)))).resolve_left (hw_ne 1)
    · rintro rfl
      rw [weightedL1Norm2_def, Matrix.mul_zero, Matrix.zero_mul, l1OpNorm_fin2]
      norm_num

/-- Counterexample for Equation `\label{2.29}`: under the consistent matrix norm
`weightedL1Norm2`, $A = \begin{psmallmatrix} 0 & 1 \\ 0 & 0 \end{psmallmatrix}$ and
$X = \begin{psmallmatrix} 0 & 0 \\ 0 & 1 \end{psmallmatrix}$ satisfy $\|A\|_w = 1/10$,
$\|X\|_w = 1$, and $\|\mathcal{L}_A[X]\|_w = 10 > 1/5 = 2 \|A\|_w \|X\|_w$. -/
theorem erratum_2_29_l1_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 0, 1]
    weightedL1Norm2 A = 1 / 10 ∧
      weightedL1Norm2 X = 1 ∧
      weightedL1Norm2 (lyapunovLinearMap A X) = 10 ∧
      2 * weightedL1Norm2 A * weightedL1Norm2 X < weightedL1Norm2 (lyapunovLinearMap A X) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
  let X : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 0, 1]
  have hA : weightedL1Norm2 A = 1 / 10 := by
    rw [weightedL1Norm2_def, l1OpNorm_fin2]
    simp [A, weightVec2, Matrix.mul_apply, Fin.sum_univ_two]
  have hX : weightedL1Norm2 X = 1 := by
    rw [weightedL1Norm2_def, l1OpNorm_fin2]
    simp [X, weightVec2, Matrix.mul_apply, Fin.sum_univ_two]
  have hLX_mat : lyapunovLinearMap A X = !![(0 : ℝ), 1; 1, 0] := by
    ext i j
    rw [lyapunovLinearMap_apply]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, X]
  have hLX : weightedL1Norm2 (lyapunovLinearMap A X) = 10 := by
    rw [hLX_mat, weightedL1Norm2_def, l1OpNorm_fin2]
    simp [weightVec2]
    norm_num
  refine ⟨hA, hX, hLX, ?_⟩
  rw [hA, hX, hLX]
  norm_num

/-- Counterexample for Equation `\label{3.11}`: for
$A = \begin{psmallmatrix} 0 & 1 \\ 0 & 0 \end{psmallmatrix}$ and
$X = \begin{psmallmatrix} 0 & 0 \\ 0 & 1 \end{psmallmatrix}$,
$\varphi_0(\mathcal{L}_A)[X] = e^A X (e^A)^T = \begin{psmallmatrix} 1 & 1 \\ 1 & 1
\end{psmallmatrix} \ne \begin{psmallmatrix} 0 & 1 \\ 0 & 1 \end{psmallmatrix} = e^A X e^A$. -/
theorem erratum_3_11_missing_transpose :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 0, 1]
    lyapunovPhiApply 0 A X = !![(1 : ℝ), 1; 1, 1] ∧
      NormedSpace.exp A * X * NormedSpace.exp A = !![(0 : ℝ), 1; 0, 1] ∧
      lyapunovPhiApply 0 A X ≠ NormedSpace.exp A * X * NormedSpace.exp A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
  let X : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 0, 1]
  have hA2 : A ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply]
  have hexpA : NormedSpace.exp A = !![(1 : ℝ), 1; 0, 1] := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, pow_add, hA2, mul_zero, smul_zero]
  have hphi : lyapunovPhiApply 0 A X = !![(1 : ℝ), 1; 1, 1] := by
    rw [lyapunovPhiApply_zero, hexpA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hnotrans : NormedSpace.exp A * X * NormedSpace.exp A = !![(0 : ℝ), 1; 0, 1] := by
    rw [hexpA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hphi, hnotrans, ?_⟩
  rw [hphi, hnotrans]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00

/-- Counterexample for Equations `\label{3.3}`–`\label{3.4}`: when $l = 1$ and $m = 1$, the Hankel
middle factor $\widetilde{D}_1 = T \otimes D$ differs from $D$ even for $D = I_1$. -/
theorem erratum_3_3_hankel_middle_factor :
    hankelTaylorT 1 1 = !![(1 : ℝ), 1 / 2; 1 / 2, 0] ∧
      hankelTaylorT 1 1 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠
        (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
  have hT : hankelTaylorT 1 1 = !![(1 : ℝ), 1 / 2; 1 / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hankelTaylorT_apply, Finset.Icc_self] <;> norm_num
  refine ⟨hT, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h (0, 0)) (1, 0)
  rw [hT] at h01
  simp [Matrix.kroneckerMap_apply] at h01

end WeightedNormAndCongruence

end Papers.arxiv_2212_02408
