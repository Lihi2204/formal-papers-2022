module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng
   Mu, Xiaojun Jing, Derrick Wing Kwan Ng, "Optimal Precoding Design for Monostatic ISAC
   Systems: MSE Lower Bound and DoF Completion", arXiv:2203.06409 (v1),
   https://arxiv.org/abs/2203.06409. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06409.MseLowerBound
public import Papers.arxiv_2203_06409.WaveformOptimization

import Mathlib.Tactic.NormNum

/-!
# Concrete Benchmarks and Source-Discrepancy Counterexamples

Concrete non-degenerate examples (`N_T = 2, K = 1, N_R = 2` and `N_T = 2, K = 2`) verifying:
1. Joint satisfiability of the system model, rank-deficiency MSE floor, DoF completion, and SDR
   rank-one optimality theorems on non-trivial complex matrices.
2. Explicit counterexamples on concrete matrices for the preprint display discrepancies documented
   in `README.md#formalization-notes` (Eq. 9 unit-prior estimator vs. Bayesian LMMSE estimator,
   Eqs. 13/16/22 missing `N_R` prefactor, and Eqs. 28-29 repeated `Q_k` subscript inside the
   interference sum).

## Main declarations

* `errata_eq9_unitPrior_estimator_suboptimal`: for `R_g = 2 • I_2`, `X̄ = I_2`, and `δ_S = 1`,
  the literal Eq. (9) formula `(X̄ᴴ X̄ + δ_S² I)⁻¹ X̄ᴴ = (1/2) • I_2` has MSE `3/2`, strictly
  greater than the true Bayesian LMMSE MSE `4/3` attained by `lmmseEstimatorMatrix`.
* `errata_eq12_missing_NR_factor`: for `N_R = 2`, `N_T = 1`, `R_P = I_1`, `R_{g_T} = I_1`, and
  `δ_S = 1`, `sensingMse 2 R_P R_{g_T} 1 = 1 > 1/2 = normalizedMse R_P R_{g_T} 1`.
* `errata_eq28_repeated_Qk_infeasible`: for `K = 2`, `N_T = 2`, `γ_0 = 1`, `δ_C² = 1`, and
  orthogonal channels `h_0 = e_0, h_1 = e_1`, the literal Eq. (28) inequality with `Q_k` inside the
  interference sum `∑_{j ≠ k} Re(Tr(H_k Q_k))` admits no positive-semidefinite solution, whereas
  the true SDR constraint `IsSdrFeasible` is satisfied by `Q_k = e_k e_kᴴ`.
* `benchmark_rankDeficient_vs_dofCompletion`: concrete `N_T = 2, K = 1, N_R = 2` example
  demonstrating the strict gap between rank-deficient precoding (`normalizedMse = 5/3 > 1`) and
  DoF completion (`normalizedMse = 7/6`).

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`bare_jrnl.tex` (Eqs. 9, 13, 16, 22, 28, and 29).
-/

public section

namespace Papers.arxiv_2203_06409

open scoped Matrix ComplexOrder

/-- **Counterexample for Eq. (9) (`bare_jrnl.tex:148`):** for `R_g = 2 • I_2`, `X̄ = I_2`, and
`δ_S = 1`, the literal Eq. (9) estimator `W_eq9 = (X̄ᴴ X̄ + δ_S² I)⁻¹ X̄ᴴ = (1/2) • I_2` achieves
MSE `3/2`, strictly exceeding the true Bayesian LMMSE MSE `4/3` of `lmmseEstimatorMatrix`. -/
theorem errata_eq9_unitPrior_estimator_suboptimal :
    let R_g : Matrix (Fin 2) (Fin 2) Complex := (2 : Complex) • 1
    let Xbar : Matrix (Fin 2) (Fin 2) Complex := 1
    let W_eq9 : Matrix (Fin 2) (Fin 2) Complex :=
      (Xbarᴴ * Xbar + (((1 : Real) ^ 2 : Real) : Complex) • 1)⁻¹ * Xbarᴴ
    linearEstimatorMse R_g Xbar 1 (lmmseEstimatorMatrix R_g Xbar 1) = 4 / 3 ∧
      linearEstimatorMse R_g Xbar 1 W_eq9 = 3 / 2 ∧
      linearEstimatorMse R_g Xbar 1 (lmmseEstimatorMatrix R_g Xbar 1) <
        linearEstimatorMse R_g Xbar 1 W_eq9 := by
  intro R_g Xbar W_eq9
  have hobs_inv : (Xbar * R_g * Xbarᴴ + (((1 : Real) ^ 2 : Real) : Complex) • 1)⁻¹ =
      ((3 : Complex)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) Complex) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Xbar, R_g, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hW0 : lmmseEstimatorMatrix R_g Xbar 1 =
      ((2 / 3 : Real) : Complex) • (1 : Matrix (Fin 2) (Fin 2) Complex) := by
    rw [lmmseEstimatorMatrix_def, hobs_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Xbar, R_g, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hWeq9_inv : (Xbarᴴ * Xbar + (((1 : Real) ^ 2 : Real) : Complex) • 1)⁻¹ =
      ((2 : Complex)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) Complex) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Xbar, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hWeq9_val : W_eq9 = ((1 / 2 : Real) : Complex) • (1 : Matrix (Fin 2) (Fin 2) Complex) := by
    dsimp only [W_eq9]
    rw [hWeq9_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Xbar, Matrix.mul_apply, Fin.sum_univ_two]
  have hmse0 : linearEstimatorMse R_g Xbar 1 (lmmseEstimatorMatrix R_g Xbar 1) = 4 / 3 := by
    rw [hW0, linearEstimatorMse_def]
    simp [R_g, Xbar, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hmseeq9 : linearEstimatorMse R_g Xbar 1 W_eq9 = 3 / 2 := by
    rw [hWeq9_val, linearEstimatorMse_def]
    simp [R_g, Xbar, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨hmse0, hmseeq9, by linarith⟩

/-- **Counterexample for Eqs. (13), (16), and (22) (`bare_jrnl.tex:181,207,263`):** for
`N_R = 2`, `N_T = 1`, `R_P = I_1`, `R_{g_T} = I_1`, and `δ_S = 1`, the total sensing MSE is
`sensingMse 2 R_P R_{g_T} 1 = 1`, whereas the normalized bound is `1 / 2`. -/
theorem errata_eq12_missing_NR_factor :
    let R_P : Matrix (Fin 1) (Fin 1) Complex := 1
    let R_gT : Matrix (Fin 1) (Fin 1) Complex := 1
    sensingMse 2 R_P R_gT 1 = 1 ∧ normalizedMse R_P R_gT 1 = 1 / 2 := by
  intro R_P R_gT
  have hnorm : normalizedMse R_P R_gT 1 = 1 / 2 := by
    have hinv : ((((1 : Real) ^ 2 : Real)⁻¹ : Complex) • R_P + R_gT⁻¹)⁻¹ =
        ((1 / 2 : Real) : Complex) • (1 : Matrix (Fin 1) (Fin 1) Complex) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [R_P, R_gT, Matrix.mul_apply]; norm_num
    rw [normalizedMse_def, hinv]
    simp
  refine ⟨?_, hnorm⟩
  rw [sensingMse_eq_mul_normalizedMse, hnorm]
  norm_num

/-- **Counterexample for Eqs. (28) and (29) (`bare_jrnl.tex:289,296`):** for `K = 2`, `N_T = 2`,
`γ_0 = 1`, `δ_C² = 1`, and orthogonal unit channels `h_0 = e_0, h_1 = e_1`, the literal Eq. (28)
inequality with `Q_k` inside the sum `∑_{j ≠ k} Re(Tr(H_k Q_k))` admits no positive-semidefinite
solution, whereas the corrected SDR problem `IsSdrFeasible` is feasible with `Q_k = e_k e_kᴴ`. -/
theorem errata_eq28_repeated_Qk_infeasible :
    let h : Fin 2 → Fin 2 → Complex := fun k i ↦ if k = i then 1 else 0
    (¬ ∃ Q : Fin 2 → Matrix (Fin 2) (Fin 2) Complex,
        (∀ k : Fin 2, (Q k).PosSemidef) ∧
        ∀ k : Fin 2,
          (1 : Real) * (∑ _j ∈ Finset.univ.erase k,
            Complex.re ((rankOneOuter (h k) * Q k).trace) + 1) ≤
            Complex.re ((rankOneOuter (h k) * Q k).trace)) ∧
      IsSdrFeasible h le_rfl 1 1 4 (fun k ↦ rankOneOuter (h k)) := by
  intro h
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hcon⟩
    have h0 := hcon 0
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton] at h0
    have hnn : 0 ≤ Complex.re ((rankOneOuter (h 0) * Q 0).trace) :=
      sdrQuadForm_nonneg (hQ 0) (h 0)
    linarith
  · refine ⟨fun k ↦ posSemidef_rankOneOuter (h k), fun k ↦ ?_, ?_⟩
    · rw [sdrUserSinrConstraint_def]
      fin_cases k
      · have herase : (Finset.univ.erase (⟨0, by decide⟩ : Fin 2)) = {1} := by decide
        rw [herase, Finset.sum_singleton, rankOneOuter_def, rankOneOuter_def]
        simp [h, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec]
      · have herase : (Finset.univ.erase (⟨1, by decide⟩ : Fin 2)) = {0} := by decide
        rw [herase, Finset.sum_singleton, rankOneOuter_def, rankOneOuter_def]
        simp [h, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec]
    · rw [sdrTotalCov_def]
      simp [h, rankOneOuter_def, Matrix.trace, Matrix.diag, Matrix.vecMulVec]
      norm_num

/-- **Concrete `N_T = 2, K = 1, N_R = 2` benchmark witness:** with `R_{g_T} = diag(2, 1)`,
`δ_S = 1`, and rank-1 communication precoder `P = [1; 0]`, the rank-deficient normalized sensing MSE
is `2 / 3 + 1 = 5 / 3 > 1 = σ_{2,g_T}` (above the irreducible floor `1`), whereas DoF completion
with `P_A = [0; 1]` reduces the normalized sensing MSE to `2 / 3 + 1 / 2 = 7 / 6`. -/
theorem benchmark_rankDeficient_vs_dofCompletion :
    let R_gT : Matrix (Fin 2) (Fin 2) Complex := Matrix.diagonal ![2, 1]
    let P : Matrix (Fin 2) (Fin 1) Complex := Matrix.of ![![1], ![0]]
    let P_A : Matrix (Fin 2) (Fin 1) Complex := Matrix.of ![![0], ![1]]
    R_gT.PosDef ∧
      (precoderCov P).rank = 1 ∧
      normalizedMse (precoderCov P) R_gT 1 = 5 / 3 ∧
      normalizedMse (totalAugmentedCov P P_A) R_gT 1 = 7 / 6 := by
  intro R_gT P P_A
  have h1 : (((1 : Real) ^ 2 : Real)⁻¹ : Complex) = 1 := by norm_num
  have hRgT_pd : R_gT.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> simp
  have hRgT_inv : R_gT⁻¹ = Matrix.diagonal ![(2 : Complex)⁻¹, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [R_gT, Matrix.mul_apply, Fin.sum_univ_two]
  have hPP : precoderCov P = Matrix.diagonal ![1, 0] := by
    rw [precoderCov_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply]
  have hrank : (precoderCov P).rank = 1 := by
    rw [hPP, Matrix.rank_diagonal]
    have hcard : (Finset.univ.filter fun i : Fin 2 ↦ (![(1 : Complex), 0] i) ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [Fintype.card_subtype, hcard, Finset.card_singleton]
  have hnorm1 : normalizedMse (precoderCov P) R_gT 1 = 5 / 3 := by
    have hinv : ((((1 : Real) ^ 2 : Real)⁻¹ : Complex) • precoderCov P + R_gT⁻¹)⁻¹ =
        Matrix.diagonal ![(3 / 2 : Complex)⁻¹, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1, one_smul, hPP, hRgT_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [normalizedMse_def, hinv, Matrix.trace_diagonal]
    simp [Fin.sum_univ_two]
    norm_num
  have hnorm2 : normalizedMse (totalAugmentedCov P P_A) R_gT 1 = 7 / 6 := by
    have hPA : precoderCov P_A = Matrix.diagonal ![0, 1] := by
      rw [precoderCov_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P_A, Matrix.mul_apply]
    have htot : totalAugmentedCov P P_A = (1 : Matrix (Fin 2) (Fin 2) Complex) := by
      change precoderCov P + precoderCov P_A = 1
      rw [hPP, hPA]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hinv : ((((1 : Real) ^ 2 : Real)⁻¹ : Complex) • totalAugmentedCov P P_A + R_gT⁻¹)⁻¹ =
        Matrix.diagonal ![(3 / 2 : Complex)⁻¹, (2 : Complex)⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [h1, one_smul, htot, hRgT_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [normalizedMse_def, hinv, Matrix.trace_diagonal]
    simp [Fin.sum_univ_two]
    norm_num
  exact ⟨hRgT_pd, hrank, hnorm1, hnorm2⟩

end Papers.arxiv_2203_06409

end
