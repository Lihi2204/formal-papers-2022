module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Sevim and Leyla Goren-Sumer, "Consensus of Double Integrator Multiagent Systems under
Nonuniform Sampling and Changing Topology", arXiv:2212.02922 (2022-12-06),
https://arxiv.org/abs/2212.02922. Original paper copyright © 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02922.DisagreementReduction
public import Papers.arxiv_2212_02922.DoubleIntegrator
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence

/-!
# Balanced Switching-Topology Consensus and End-to-End Double Integrator Theorems

This module formalizes Theorem 4 (`problem.tex`, lines 124–134),
its counterexample for pointwise `< 1` contraction without a uniform decay rate, and the
end-to-end double integrator consensus theorems (`main.tex` lines 2 and 67, and `example.tex`
line 3) of Ufuk Sevim and Leyla Goren-Sumer, *Consensus of Double Integrator Multiagent Systems
under Nonuniform Sampling and Changing Topology* (`arXiv:2212.02922v1`), proved under standard Lean
axioms.

## Main declarations

- **Orthogonal disagreement reduction and Theorem 4**:
  `consensusHouseholderMatrix`, `isUnit_det_consensusHouseholderMatrix`,
  `reducedLaplacian_consensusHouseholderMatrix`, `solvesAsymptoticConsensus_of_balanced_switching`,
  `thm_main_symmetric_counterexample`.
- **End-to-end Double Integrator Consensus Theorems (`main.tex` lines 2 & 67, `example.tex`
  line 3)**:
  `doubleIntegrator_solvesAsymptoticConsensus_of_bounds`,
  `doubleIntegrator_algorithm1_solvesAsymptoticConsensus`,
  `doubleIntegrator_algorithm1_solvesAsymptoticConsensus_of_hbar_le_five`,
  `doubleIntegrator_repaired_algorithm_solvesAsymptoticConsensus`,
  `exists_doubleIntegrator_consensus_controller`.

## Source correspondence

- `problem.tex` (`arXiv:2212.02922v1`), Section 3, lines 124–134:
  - Orthogonal disagreement reduction: `consensusHouseholderMatrix`,
    `isUnit_det_consensusHouseholderMatrix`, `reducedLaplacian_consensusHouseholderMatrix`.
  - Theorem 4 (repaired with uniform `1 - c * h` decay rate):
    `solvesAsymptoticConsensus_of_balanced_switching`.
  - Counterexample to literal `< 1` Theorem 4: `thm_main_symmetric_counterexample`.
- `main.tex` (lines 2 & 67), `introduction.tex` (line 8),
  `conclusion.tex` (line 4), and `example.tex` (line 3):
  - End-to-end asymptotic consensus for the double integrator controller bounds, Algorithm 1, and
    unconditional controller existence:
    `doubleIntegrator_solvesAsymptoticConsensus_of_bounds`,
    `doubleIntegrator_algorithm1_solvesAsymptoticConsensus`,
    `doubleIntegrator_algorithm1_solvesAsymptoticConsensus_of_hbar_le_five`,
    `doubleIntegrator_repaired_algorithm_solvesAsymptoticConsensus`,
    `exists_doubleIntegrator_consensus_controller`.

## Formalization Notes

- In `problem.tex` (`arXiv:2212.02922v1`), Section 3, Theorem
  (lines 128–134) states that switching balanced (symmetric) graphs with spanning trees and
  Laplacian eigenvalues in `[\lambda_2, \lambda_N]` achieve asymptotic consensus whenever there
  exists an invertible matrix `T` such that `\bar{\sigma}(T⁻¹ S(h, \lambda) T) < 1` pointwise
  for all `h ∈ (0, \bar{h})` and `\lambda ∈ [\lambda_2, \lambda_N]`. Without a uniform decay
  margin away from `1` as `h → 0⁺`, pointwise `< 1` fails to imply consensus even on the constant
  2-agent balanced spanning-tree graph `W k = Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]` with
  `\lambda_2 = \lambda_N = 1` (`thm_main_symmetric_counterexample`). Requiring a uniform linear
  contraction rate `≤ 1 - c h` (`c > 0`) restores asymptotic consensus
  (`solvesAsymptoticConsensus_of_balanced_switching`).
-/

@[expose] public section

open Filter Matrix
open scoped Kronecker Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2212_02922

section BalancedSwitchingAndDoubleIntegrator

private theorem kronecker_reindex_mul {R : Type*} [CommSemiring R] {r n : ℕ}
    (A₁ C₁ : Matrix (Fin r) (Fin r) R) (B₁ D₁ : Matrix (Fin n) (Fin n) R) :
    ((A₁ ⊗ₖ B₁).reindex finProdFinEquiv finProdFinEquiv) *
        ((C₁ ⊗ₖ D₁).reindex finProdFinEquiv finProdFinEquiv) =
      ((A₁ * C₁) ⊗ₖ (B₁ * D₁)).reindex finProdFinEquiv finProdFinEquiv := by
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by simp only [Equiv.symm_apply_apply]; ring

private theorem kronecker_reindex_one {R : Type*} [CommSemiring R] {r n : ℕ} :
    (((1 : Matrix (Fin r) (Fin r) R) ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)).reindex
      finProdFinEquiv finProdFinEquiv) = 1 := by
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp [Matrix.one_apply, Prod.ext_iff]

private theorem kronecker_reindex_sub {R : Type*} [CommRing R] {r n : ℕ}
    (A₁ C₁ : Matrix (Fin r) (Fin r) R) (B₁ D₁ : Matrix (Fin n) (Fin n) R) :
    ((A₁ ⊗ₖ B₁ - C₁ ⊗ₖ D₁).reindex finProdFinEquiv finProdFinEquiv) =
      ((A₁ ⊗ₖ B₁).reindex finProdFinEquiv finProdFinEquiv) -
        ((C₁ ⊗ₖ D₁).reindex finProdFinEquiv finProdFinEquiv) := rfl

/-- Orthogonal-complement disagreement coordinate matrix `M = [1, \bar{M}]` of size
`(r + 1) × (r + 1)` constructed from `Matrix.householderDisagreementBasis r`
(`problem.tex` line 124). -/
noncomputable def consensusHouseholderMatrix (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun a ↦ Matrix.householderDisagreementBasis r i a) j

/-- Definitional expansion of `consensusHouseholderMatrix`. -/
theorem consensusHouseholderMatrix_def (r : ℕ) :
    consensusHouseholderMatrix r =
      Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun a ↦ Matrix.householderDisagreementBasis r i a) j :=
  rfl

@[simp, grind =]
theorem consensusHouseholderMatrix_apply_zero (r : ℕ) (i : Fin (r + 1)) :
    consensusHouseholderMatrix r i 0 = 1 := rfl

@[simp, grind =]
theorem consensusHouseholderMatrix_apply_succ (r : ℕ) (i : Fin (r + 1)) (a : Fin r) :
    consensusHouseholderMatrix r i a.succ = Matrix.householderDisagreementBasis r i a := rfl

private noncomputable def consensusHouseholderMatrixInv (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases ((r + 1 : ℝ)⁻¹) (fun a ↦ Matrix.householderDisagreementBasis r j a) i

private theorem consensusHouseholderMatrixInv_mul_self (r : ℕ) :
    consensusHouseholderMatrixInv r * consensusHouseholderMatrix r = 1 := by
  have hR := Matrix.isDisagreementBasis_householderDisagreementBasis r
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [consensusHouseholderMatrixInv, consensusHouseholderMatrix, Matrix.mul_apply,
      mul_inv_cancel₀ (show (r : ℝ) + 1 ≠ 0 by positivity)]
  · rename_i b
    simp only [consensusHouseholderMatrixInv, consensusHouseholderMatrix, Matrix.mul_apply,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, hR.col_sum_eq_zero b,
      mul_zero, Matrix.one_apply_ne (Fin.succ_ne_zero b).symm]
  · rename_i a
    simp only [consensusHouseholderMatrixInv, consensusHouseholderMatrix, Matrix.mul_apply,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_one, hR.col_sum_eq_zero a,
      Matrix.one_apply_ne (Fin.succ_ne_zero a)]
  · rename_i a b
    simp only [consensusHouseholderMatrixInv, consensusHouseholderMatrix, Matrix.mul_apply,
      Matrix.of_apply, Fin.cases_succ, Matrix.one_apply, Fin.succ_inj]
    exact congrFun (congrFun hR.transpose_mul_self a) b

/-- `consensusHouseholderMatrix r` is invertible for every `r : ℕ`. -/
theorem isUnit_det_consensusHouseholderMatrix (r : ℕ) :
    IsUnit (consensusHouseholderMatrix r).det :=
  Matrix.isUnit_det_of_left_inverse (consensusHouseholderMatrixInv_mul_self r)

/-- Reduced Laplacian under `consensusHouseholderMatrix r` equals the Householder-projected
Laplacian `Rᵀ * W.outLaplacian * R`. -/
theorem reducedLaplacian_consensusHouseholderMatrix (r : ℕ)
    (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    reducedLaplacian (consensusHouseholderMatrix r) W =
      (Matrix.householderDisagreementBasis r)ᵀ * W.outLaplacian *
        Matrix.householderDisagreementBasis r := by
  rw [reducedLaplacian_def,
    Matrix.inv_eq_left_inv (consensusHouseholderMatrixInv_mul_self r)]
  ext a b
  simp [Matrix.mul_apply, consensusHouseholderMatrixInv, consensusHouseholderMatrix,
    Matrix.transpose_apply]

/-- **Theorem 4** (`problem.tex` lines 128–134, repaired with uniform linear-in-`h` contraction
rate): for switching balanced (symmetric) simple weighted graphs `W k` having a directed spanning
tree at every sampling instant and Laplacian eigenvalues in `[lam2, lamN]`, if there exist an
invertible matrix `T` and `c > 0` such that `‖T⁻¹ S(h, λ) T‖ ≤ 1 - c h` for every
`h ∈ (0, \bar{h})` and `λ ∈ [lam2, lamN]`, then the distributed feedback law solves the consensus
problem asymptotically. -/
theorem solvesAsymptoticConsensus_of_balanced_switching {N n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} (hW : ∀ k, IsSimpleWeightedGraph (W k))
    (hsymm : ∀ k, (W k).IsSymm) (htree : ∀ k, HasDirectedSpanningTree (W k))
    {t : ℕ → ℝ} {hbar lam2 lamN : ℝ} (ht : IsSamplingSequence t hbar)
    (heig : ∀ (hcard : 2 ≤ Fintype.card (Fin N)) (k : ℕ),
      have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
      lam2 ≤ Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) hcard ∧
        Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) ≤ lamN)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {c : ℝ} (hc : 0 < c)
    (hstab : ∀ h ∈ Set.Ioo 0 hbar, ∀ lam ∈ Set.Icc lam2 lamN,
      ‖T⁻¹ * (discretizedStateMatrix A h - lam • (discretizedInputMatrix A B h * K)) * T‖ ≤
        1 - c * h) :
    SolvesAsymptoticConsensus A B K W t := by
  by_cases hcard : 2 ≤ Fintype.card (Fin N)
  · obtain ⟨r, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (by simp only [Fintype.card_fin] at hcard; omega : N ≠ 0)
    cases r with
    | zero => simp at hcard
    | succ r =>
      let M := consensusHouseholderMatrix (r + 1)
      have hM : IsUnit M.det := isUnit_det_consensusHouseholderMatrix (r + 1)
      have hM0 : ∀ i, M i 0 = 1 := fun _ ↦ rfl
      let R := Matrix.householderDisagreementBasis (r + 1)
      have hR : Matrix.IsDisagreementBasis R :=
        Matrix.isDisagreementBasis_householderDisagreementBasis (r + 1)
      let Lbar : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun k ↦ reducedLaplacian M (W k)
      have hLbar_eq : ∀ k : ℕ, Lbar k = Rᵀ * (W k).outLaplacian * R :=
        fun k ↦ reducedLaplacian_consensusHouseholderMatrix (r + 1) (W k)
      let hLbar_herm : ∀ k : ℕ, (Lbar k).IsHermitian := fun k ↦ by
        rw [hLbar_eq k]
        exact Matrix.isHermitian_reducedMatrix (isHermitian_outLaplacian_of_isSymm (hsymm k)) R
      have hd_mem :
          ∀ (k : ℕ) (j : Fin (r + 1)), (hLbar_herm k).eigenvalues j ∈ Set.Icc lam2 lamN := by
        intro k j
        have hred := eigenvalues_reduced_outLaplacian_mem_Icc hcard (hW k) (hsymm k) (htree k) hR j
        have hb := heig hcard k
        have heq_eig : (hLbar_herm k).eigenvalues j =
            (Matrix.isHermitian_reducedMatrix
              (isHermitian_outLaplacian_of_isSymm (hsymm k)) R).eigenvalues j := by
          congr 1; exact hLbar_eq k
        rw [heq_eig]
        exact ⟨hb.1.trans hred.1, hred.2.trans hb.2⟩
      have hLbar_norm : ∀ k : ℕ, ‖Lbar k‖ ≤ lamN := fun k ↦ by
        let Uk : Matrix.unitaryGroup (Fin (r + 1)) ℝ := (hLbar_herm k).eigenvectorUnitary
        let dk : Fin (r + 1) → ℝ := (hLbar_herm k).eigenvalues
        have hspec : Lbar k =
            (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * Matrix.diagonal dk *
              star (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
          simpa [Uk, dk, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using
            (hLbar_herm k).spectral_theorem
        have hdiag_le : ‖Matrix.diagonal dk‖ ≤ lamN := by
          refine (l2_opNorm_le_max_rowL1_colL1 (Matrix.diagonal dk)).trans ?_
          rw [Finset.sup'_le_iff]; intro j _
          have hd_j := hd_mem k j
          have hred :=
            eigenvalues_reduced_outLaplacian_mem_Icc hcard (hW k) (hsymm k) (htree k) hR j
          have heq_eig : dk j =
              (Matrix.isHermitian_reducedMatrix
                (isHermitian_outLaplacian_of_isSymm (hsymm k)) R).eigenvalues j := by
            dsimp [dk]; congr 1; exact hLbar_eq k
          have hpos : 0 ≤ dk j := by
            rw [heq_eig]
            exact (secondSmallestEigenvalue_pos_of_hasDirectedSpanningTree
              hcard (hW k) (hsymm k) (htree k)).le.trans hred.1
          simp only [Matrix.rowL1Norm_def, Matrix.colL1Norm_def, Matrix.diagonal_apply,
            Real.norm_eq_abs, apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, abs_of_nonneg hpos]
          exact max_le hd_j.2 hd_j.2
        have hUk_star_inv : (star (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ))⁻¹ =
            (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
          Matrix.inv_eq_right_inv (Matrix.UnitaryGroup.star_mul_self Uk)
        have horth_eq := (l2_opNorm_conj_mul_orthogonal
          (by simp : IsUnit (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det)
          (star Uk).2 (Matrix.diagonal dk)).2
        rw [Matrix.one_mul, Unitary.coe_star, hUk_star_inv, ← hspec, inv_one, Matrix.one_mul,
          Matrix.mul_one] at horth_eq
        exact horth_eq.trans_le hdiag_le
      let F_disc : ℕ → Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ := fun k ↦
        ((1 ⊗ₖ discretizedStateMatrix A (samplingStep t k) -
          Lbar k ⊗ₖ (discretizedInputMatrix A B (samplingStep t k) * K)).reindex
            finProdFinEquiv finProdFinEquiv)
      let Q : Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ :=
        ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ T).reindex
          finProdFinEquiv finProdFinEquiv
      let Qinv : Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ :=
        ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ T⁻¹).reindex
          finProdFinEquiv finProdFinEquiv
      have hQQinv : Q * Qinv = 1 := by
        change (((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ T).reindex
            finProdFinEquiv finProdFinEquiv) *
          (((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ T⁻¹).reindex
            finProdFinEquiv finProdFinEquiv) = 1
        rw [kronecker_reindex_mul, Matrix.one_mul, Matrix.mul_nonsing_inv T hT,
          kronecker_reindex_one]
      have hQ_det : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQQinv
      have hQ_inv : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQQinv
      have hstep_bound : ∀ k : ℕ,
          ‖Q⁻¹ * F_disc k * Q‖ ≤
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin (r + 1) ↦
              ‖T⁻¹ * (discretizedStateMatrix A (samplingStep t k) -
                (hLbar_herm k).eigenvalues j •
                  (discretizedInputMatrix A B (samplingStep t k) * K)) * T‖ := by
        intro k
        let h_k := samplingStep t k
        let F_hat := T⁻¹ * discretizedStateMatrix A h_k * T
        let GK_hat := T⁻¹ * (discretizedInputMatrix A B h_k * K) * T
        let Uk : Matrix.unitaryGroup (Fin (r + 1)) ℝ := (hLbar_herm k).eigenvectorUnitary
        let dk : Fin (r + 1) → ℝ := (hLbar_herm k).eigenvalues
        have hspec : Lbar k =
            (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * Matrix.diagonal dk *
              star (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
          simpa [Uk, dk, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using
            (hLbar_herm k).spectral_theorem
        have hconjQ : Q⁻¹ * F_disc k * Q =
            ((1 ⊗ₖ F_hat - Lbar k ⊗ₖ GK_hat).reindex finProdFinEquiv finProdFinEquiv) := by
          rw [hQ_inv]
          change (((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ T⁻¹).reindex
              finProdFinEquiv finProdFinEquiv) *
            ((1 ⊗ₖ discretizedStateMatrix A h_k -
              Lbar k ⊗ₖ (discretizedInputMatrix A B h_k * K)).reindex
                finProdFinEquiv finProdFinEquiv) *
            (((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ T).reindex
              finProdFinEquiv finProdFinEquiv) =
            ((1 ⊗ₖ F_hat - Lbar k ⊗ₖ GK_hat).reindex finProdFinEquiv finProdFinEquiv)
          rw [kronecker_reindex_sub, Matrix.mul_sub, Matrix.sub_mul,
            kronecker_reindex_mul, kronecker_reindex_mul, kronecker_reindex_mul,
            kronecker_reindex_mul, ← kronecker_reindex_sub,
            Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
        let Vk : Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ :=
          ((Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).reindex
            finProdFinEquiv finProdFinEquiv
        let Vkinv : Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ :=
          (star (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)).reindex finProdFinEquiv finProdFinEquiv
        have hVk_mul : Vk * Vkinv = 1 := by
          change (((Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)).reindex finProdFinEquiv finProdFinEquiv) *
            ((star (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)).reindex finProdFinEquiv finProdFinEquiv) = 1
          rw [kronecker_reindex_mul, Matrix.mem_unitaryGroup_iff.mp Uk.2, Matrix.mul_one,
            kronecker_reindex_one]
        have hVk_orth : Vk ∈ Matrix.orthogonalGroup (Fin ((r + 1) * n)) ℝ := by
          rw [Matrix.mem_orthogonalGroup_iff]
          have hVt : Vkᵀ = Vkinv := by
            ext p q
            obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
            obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
            simp [Vk, Vkinv, Matrix.one_apply, eq_comm]
          rwa [hVt]
        have hconjV :
            ((1 : Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ) * Vk)⁻¹ *
              ((1 ⊗ₖ F_hat - Lbar k ⊗ₖ GK_hat).reindex finProdFinEquiv finProdFinEquiv) *
              ((1 : Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ) * Vk) =
            ((1 ⊗ₖ F_hat - Matrix.diagonal dk ⊗ₖ GK_hat).reindex
              finProdFinEquiv finProdFinEquiv) := by
          rw [Matrix.one_mul, Matrix.inv_eq_right_inv hVk_mul]
          change ((star (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)).reindex finProdFinEquiv finProdFinEquiv) *
            ((1 ⊗ₖ F_hat - Lbar k ⊗ₖ GK_hat).reindex finProdFinEquiv finProdFinEquiv) *
            (((Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)).reindex finProdFinEquiv finProdFinEquiv) =
            ((1 ⊗ₖ F_hat - Matrix.diagonal dk ⊗ₖ GK_hat).reindex finProdFinEquiv finProdFinEquiv)
          have hdiag : star (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * Lbar k *
              (Uk : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = Matrix.diagonal dk := by
            rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              Matrix.UnitaryGroup.star_mul_self Uk, Matrix.one_mul, Matrix.mul_assoc,
              Matrix.UnitaryGroup.star_mul_self Uk, Matrix.mul_one]
          rw [kronecker_reindex_sub, Matrix.mul_sub, Matrix.sub_mul,
            kronecker_reindex_mul, kronecker_reindex_mul, kronecker_reindex_mul,
            kronecker_reindex_mul, ← kronecker_reindex_sub,
            Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.UnitaryGroup.star_mul_self Uk, hdiag]
        rw [hconjQ]
        have horth := (l2_opNorm_conj_mul_orthogonal
          (by simp : IsUnit (1 : Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ).det)
          hVk_orth ((1 ⊗ₖ F_hat - Lbar k ⊗ₖ GK_hat).reindex finProdFinEquiv finProdFinEquiv)).2
        rw [hconjV, inv_one, Matrix.one_mul, Matrix.mul_one] at horth
        rw [← horth, l2_opNorm_reindex_equiv]
        refine (l2_opNorm_block_le (1 ⊗ₖ F_hat - Matrix.diagonal dk ⊗ₖ GK_hat)).trans ?_
        rw [Finset.sup'_le_iff]; intro j _
        have hblk' : ∀ p : Fin (r + 1),
            blockEntry (1 ⊗ₖ F_hat - Matrix.diagonal dk ⊗ₖ GK_hat) p p =
              T⁻¹ * (discretizedStateMatrix A (samplingStep t k) -
                dk p • (discretizedInputMatrix A B (samplingStep t k) * K)) * T := fun p ↦ by
          ext a b
          simp [blockEntry_apply, kroneckerMap_apply, Matrix.one_apply_eq,
            Matrix.diagonal_apply_eq, F_hat, GK_hat, h_k, Matrix.mul_sub, Matrix.sub_mul]
        have hoff : ∀ p q : Fin (r + 1), p ≠ q →
            blockEntry (1 ⊗ₖ F_hat - Matrix.diagonal dk ⊗ₖ GK_hat) p q = 0 := fun p q hpq ↦ by
          ext a b
          simp [blockEntry_apply, kroneckerMap_apply, Matrix.one_apply_ne hpq,
            Matrix.diagonal_apply_ne _ hpq]
        let f_eig : Fin (r + 1) → ℝ := fun i ↦
          ‖T⁻¹ * (discretizedStateMatrix A (samplingStep t k) -
            dk i • (discretizedInputMatrix A B (samplingStep t k) * K)) * T‖
        have hrow : ∑ q : Fin (r + 1),
            ‖blockEntry (1 ⊗ₖ F_hat - Matrix.diagonal dk ⊗ₖ GK_hat) j q‖ ≤
            Finset.univ.sup' Finset.univ_nonempty f_eig := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hblk' j,
            Finset.sum_eq_zero fun q hq ↦ by
              rw [hoff j q (Finset.mem_erase.mp hq).1.symm, norm_zero], add_zero]
          exact Finset.le_sup' f_eig (Finset.mem_univ j)
        have hcol : ∑ p : Fin (r + 1),
            ‖blockEntry (1 ⊗ₖ F_hat - Matrix.diagonal dk ⊗ₖ GK_hat) p j‖ ≤
            Finset.univ.sup' Finset.univ_nonempty f_eig := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hblk' j,
            Finset.sum_eq_zero fun p hp ↦ by
              rw [hoff p j (Finset.mem_erase.mp hp).1, norm_zero], add_zero]
          exact Finset.le_sup' f_eig (Finset.mem_univ j)
        exact max_le hrow hcol
      have hdisc : IsGloballyAsymptoticallyStableDiscrete F_disc := by
        refine isGloballyAsymptoticallyStableDiscrete_of_linear_l2_opNorm_conj_le hQ_det hc
          (fun k ↦ (samplingStep_pos ht k).le) (fun k ↦ (hstep_bound k).trans ?_)
          (tendsto_sum_samplingStep ht)
        rw [Finset.sup'_le_iff]; intro j _
        exact hstab _ (samplingStep_mem_Ioo ht k) _ (hd_mem k j)
      intro x hx
      have hsamples : Tendsto (fun k ↦ disagreementState M (x (t k))) atTop (𝓝 0) := by
        have heq : (fun k ↦ disagreementState M (x (t k))) =
            discreteTrajectory F_disc (disagreementState M (x (t 0))) := by
          funext k; induction k with
          | zero => rfl
          | succ k ih =>
            rw [(isSampledHoldSolution_disagreementState hM hM0 hx).2.2
              (fun j ↦ le_of_isSamplingSequence ht (Nat.le_succ j)) k, discreteTrajectory_succ, ih]
        rw [heq]; exact hdisc _
      exact (tendsto_disagreementState_zero_iff_consensus hM hM0 x).mp
        (tendsto_disagreementState_continuous_of_samples ht hM hM0 hLbar_norm hx hsamples)
  · exact solvesAsymptoticConsensus_of_not_two_le (by simpa using hcard) A B K W t

/-- **Counterexample to pointwise-`< 1` Theorem 4 (`problem.tex`, lines 128–134)**: on the
constant balanced 2-agent spanning-tree graph `W k = Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]`
(whose Laplacian has `λ₂ = λ_N = 1`), with `B = I₂` (of full rank `2`) and `(A, B)` continuously
stabilizable, pointwise strict contraction `‖T⁻¹ (F(h) - λ G(h) K) T‖ < 1` across
`h ∈ (0, \bar{h})` and `λ ∈ [λ₂, λ_N]` fails to imply asymptotic consensus. -/
theorem thm_main_symmetric_counterexample :
    ∃ (A B K T : Matrix (Fin 2) (Fin 2) ℝ) (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (hbar lam2 lamN : ℝ) (t : ℕ → ℝ),
      B = 1 ∧
      B.rank = 2 ∧
      Matrix.IsContinuousStabilizable A B ∧
      (∃ L : Matrix (Fin 2) (Fin 2) ℝ, A + B * L = -1) ∧
      (∀ k, IsSimpleWeightedGraph (W k)) ∧
      (∃ hsymm : ∀ k, (W k).IsSymm,
        (∀ k, HasDirectedSpanningTree (W k)) ∧
        IsSamplingSequence t hbar ∧
        0 < lam2 ∧ lam2 ≤ lamN ∧
        (∀ k,
          Matrix.secondSmallestEigenvalue
            (isHermitian_outLaplacian_of_isSymm (hsymm k)) (by decide) = lam2 ∧
          Matrix.largestEigenvalue
            (isHermitian_outLaplacian_of_isSymm (hsymm k)) = lamN) ∧
        IsUnit T.det ∧
        (∀ h ∈ Set.Ioo 0 hbar, ∀ lam ∈ Set.Icc lam2 lamN,
          ‖T⁻¹ * (discretizedStateMatrix A h -
            lam • (discretizedInputMatrix A B h * K)) * T‖ < 1) ∧
        ¬ SolvesAsymptoticConsensus A B K W t) := by
  obtain ⟨A, B, K₀, T, hbar, t, hB, hB_rank, hA_stab, hstab, ht, hT, hlt1,
      x0, hx0_sol, hx0_not⟩ :=
    cor_stability_nonuniform_counterexample
  let K : Matrix (Fin 2) (Fin 2) ℝ := -K₀
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]
  let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ W₀
  have hW₀ : IsSimpleWeightedGraph W₀ := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W₀]
    · fin_cases i <;> simp [W₀]
  have hsymm₀ : W₀.IsSymm := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W₀]
  have htree₀ : HasDirectedSpanningTree W₀ := by
    rw [hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm hsymm₀,
      hsymm₀.isStronglyConnected_iff_preconnected]
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable
        (by simp [W₀, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj])
    · exact SimpleGraph.Adj.reachable
        (by simp [W₀, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj])
    · exact SimpleGraph.Reachable.refl 1
  have hL : W₀.outLaplacian = Matrix.of ![![(1 / 2 : ℝ), -(1 / 2)], ![-(1 / 2), 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W₀, Matrix.outLaplacian_apply, Matrix.outWeight_def]
  have hlam_eq :
      Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm₀) (by decide) = 1 ∧
        Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm₀) = 1 := by
    let hL_herm := isHermitian_outLaplacian_of_isSymm hsymm₀
    let R := Matrix.householderDisagreementBasis 1
    have hR := Matrix.isDisagreementBasis_householderDisagreementBasis 1
    let hRred := Matrix.isHermitian_reducedMatrix hL_herm R
    have hM00 : (Rᵀ * W₀.outLaplacian * R) 0 0 = 1 := by
      have hsum : R 0 0 + R 1 0 = 0 := by
        simpa [Fin.sum_univ_two] using hR.col_sum_eq_zero 0
      have hnorm : R 0 0 * R 0 0 + R 1 0 * R 1 0 = 1 := by
        have h := congrFun (congrFun hR.transpose_mul_self 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      have hr1 : R 1 0 = -R 0 0 := by linarith
      rw [hr1] at hnorm
      have hsq : R 0 0 * R 0 0 = 1 / 2 := by linarith
      rw [hL]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr1]
      linarith
    have heig0 : hRred.eigenvalues 0 = 1 := by
      let v : Fin 1 → ℝ := ⇑(hRred.eigenvectorBasis 0)
      have hnorm : ‖hRred.eigenvectorBasis 0‖ ^ 2 = 1 := by
        rw [hRred.eigenvectorBasis.orthonormal.1 0, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at hnorm
      have hv0 : v 0 ≠ 0 := fun h ↦ by simp [v, h] at hnorm
      have hev := congrFun (hRred.mulVec_eigenvectorBasis 0) 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hM00, one_mul,
        Pi.smul_apply, smul_eq_mul] at hev
      exact (mul_left_cancel₀ hv0 (by linarith)).symm
    have hmem := eigenvalues_reduced_outLaplacian_mem_Icc (by decide) hW₀ hsymm₀ htree₀ hR 0
    change Matrix.secondSmallestEigenvalue hL_herm (by decide) ≤ hRred.eigenvalues 0 ∧
      hRred.eigenvalues 0 ≤ Matrix.largestEigenvalue hL_herm at hmem
    rw [heig0] at hmem
    have h_eq : Matrix.secondSmallestEigenvalue hL_herm (by decide) =
        Matrix.largestEigenvalue hL_herm := rfl
    have h2 : Matrix.secondSmallestEigenvalue hL_herm (by decide) = 1 :=
      le_antisymm hmem.1 (h_eq ▸ hmem.2)
    exact ⟨h2, h_eq.symm.trans h2⟩
  have hlt1_lam : ∀ h ∈ Set.Ioo 0 hbar, ∀ lam ∈ Set.Icc (1 : ℝ) 1,
      ‖T⁻¹ * (discretizedStateMatrix A h -
        lam • (discretizedInputMatrix A B h * K)) * T‖ < 1 := by
    intro h hh lam hlam
    have hlam1 : lam = 1 := le_antisymm hlam.2 hlam.1
    have heq : discretizedStateMatrix A h - lam • (discretizedInputMatrix A B h * K) =
        sampledClosedLoopMatrix A B K₀ h := by
      rw [hlam1, one_smul]
      simp [K, sampledClosedLoopMatrix_def, sub_eq_add_neg]
    rw [heq]
    exact hlt1 h hh
  have hnot_cons : ¬ SolvesAsymptoticConsensus A B K W t := by
    intro hcons
    let x : ℝ → Fin 2 → Fin 2 → ℝ := fun s i ↦ if i = 0 then x0 s else -x0 s
    have hsol : IsSwitchingConsensusSolution A B K W t x := by
      refine ⟨?_, fun k s hs i ↦ ?_⟩
      · refine continuousOn_pi.mpr fun i ↦ ?_
        fin_cases i
        · simpa [x] using hx0_sol.1
        · simpa [x] using hx0_sol.1.neg
      · have hinput :
            distributedConsensusInput (W k) K (x (t k)) i =
              (if i = 0 then (1 : ℝ) else (-1 : ℝ)) • (K₀ *ᵥ x0 (t k)) := by
          fin_cases i
          · ext c
            simp only [distributedConsensusInput_apply, Fin.sum_univ_two, x, W, W₀, K,
              Matrix.of_apply, Matrix.mulVec, dotProduct]
            fin_cases c <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
          · ext c
            simp only [distributedConsensusInput_apply, Fin.sum_univ_two, x, W, W₀, K,
              Matrix.of_apply, Matrix.mulVec, dotProduct]
            fin_cases c <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
        rw [hinput]
        fin_cases i
        · simpa [x, hB] using hx0_sol.2 k s hs
        · have hneg : HasDerivWithinAt (fun s ↦ -x0 s)
              (-(A *ᵥ x0 s + (B * K₀) *ᵥ x0 (t k))) (Set.Ico (t k) (t (k + 1))) s :=
            (hx0_sol.2 k s hs).neg
          simpa [x, hB, mulVec_neg, add_comm] using hneg
    have hdiff := hcons x hsol 0 1
    have htwo : (fun s ↦ x s 0 - x s 1) = fun s ↦ (2 : ℝ) • x0 s := by
      ext s c; simp [x]; ring
    rw [htwo] at hdiff
    have hhalf : Tendsto x0 atTop (𝓝 0) := by
      have h := hdiff.const_smul ((2 : ℝ)⁻¹)
      simpa [smul_smul] using h
    exact hx0_not hhalf
  exact ⟨A, B, K, T, W, hbar, 1, 1, t, hB, hB_rank, hA_stab, hstab, fun _ ↦ hW₀, fun _ ↦ hsymm₀,
    fun _ ↦ htree₀, ht, zero_lt_one, le_rfl, fun _ ↦ hlam_eq, hT, hlt1_lam, hnot_cons⟩

/-- **End-to-end Double Integrator Consensus Theorem** (`main.tex` line 67): under switching
balanced simple weighted topologies with directed spanning trees and Laplacian eigenvalues in
`[lam2, lamN]` (`0 < lam2`) and nonuniform sampling steps in `(0, \bar{h})`, any controller
`K = !![k₁, k₂] * T⁻¹` satisfying `SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂`
solves the multiagent consensus problem asymptotically. -/
theorem doubleIntegrator_solvesAsymptoticConsensus_of_bounds {N : ℕ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} (hW : ∀ k, IsSimpleWeightedGraph (W k))
    (hsymm : ∀ k, (W k).IsSymm) (htree : ∀ k, HasDirectedSpanningTree (W k))
    {t : ℕ → ℝ} {hbar lam2 lamN μ₁ μ₂ k₁ k₂ : ℝ}
    (ht : IsSamplingSequence t hbar) (hlam2 : 0 < lam2)
    (heig : ∀ (hcard : 2 ≤ Fintype.card (Fin N)) (k : ℕ),
      have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
      lam2 ≤ Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) hcard ∧
        Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) ≤ lamN)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    SolvesAsymptoticConsensus doubleIntegratorA doubleIntegratorB
      (doubleIntegratorGain μ₁ μ₂ k₁ k₂) W t := by
  have hhbar : 0 < hbar := hbar_pos_of_isSamplingSequence ht
  obtain ⟨c, hc, hbound⟩ := doubleIntegratorSHat_l2_opNorm_le_one_sub_mul hhbar hlam2 hμ1 hμ12 hk
  refine solvesAsymptoticConsensus_of_balanced_switching hW hsymm htree ht heig
    (isUnit_det_doubleIntegratorTransform hμ12) hc fun h hh lam hlam ↦ ?_
  have hSeq :
      discretizedStateMatrix doubleIntegratorA h -
          lam • (discretizedInputMatrix doubleIntegratorA doubleIntegratorB h *
            doubleIntegratorGain μ₁ μ₂ k₁ k₂) =
        doubleIntegratorS h lam (doubleIntegratorGain μ₁ μ₂ k₁ k₂) := by
    rw [doubleIntegratorS_def, discretizedStateMatrix_def, exp_smul_doubleIntegratorA,
      discretizedInputMatrix_def, integral_exp_smul_doubleIntegratorA_mul_B]
  rw [hSeq]
  exact hbound h hh lam hlam

/-- **End-to-end Algorithm 1 Consensus Theorem** (`example.tex` line 3): under switching balanced
simple weighted topologies with directed spanning trees and Laplacian eigenvalues in
`[lam2, lamN]` (`0 < lam2`), Algorithm 1 (`designDoubleIntegratorController hbar lam2 lamN`)
solves the double integrator consensus problem asymptotically whenever `c - (9 / 10) d < a`. -/
theorem doubleIntegrator_algorithm1_solvesAsymptoticConsensus {N : ℕ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} (hW : ∀ k, IsSimpleWeightedGraph (W k))
    (hsymm : ∀ k, (W k).IsSymm) (htree : ∀ k, HasDirectedSpanningTree (W k))
    {t : ℕ → ℝ} {hbar lam2 lamN : ℝ}
    (ht : IsSamplingSequence t hbar) (hlam2 : 0 < lam2)
    (heig : ∀ (hcard : 2 ≤ Fintype.card (Fin N)) (k : ℕ),
      have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
      lam2 ≤ Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) hcard ∧
        Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) ≤ lamN)
    (hmargin :
      let μ₁ := hbar / 2
      let μ₂ := -μ₁ + 2 * hbar * lamN / lam2 + 1
      let a := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
      let c := 4 / (lam2 * (μ₁ + μ₂))
      let d := 4 / (lamN * (μ₁ + μ₂ + hbar))
      c - (9 / 10 : ℝ) * d < a) :
    SolvesAsymptoticConsensus doubleIntegratorA doubleIntegratorB
      (designDoubleIntegratorController hbar lam2 lamN) W t := by
  by_cases hcard : 2 ≤ Fintype.card (Fin N)
  · have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
    have hl2N : lam2 ≤ lamN :=
      (heig hcard 0).1.trans
        ((Matrix.secondSmallestEigenvalue_le_largestEigenvalue _ hcard).trans (heig hcard 0).2)
    obtain ⟨hμ1, hμ12, hb⟩ := designDoubleIntegratorParams_satisfies_bounds
      (hbar_pos_of_isSamplingSequence ht) hlam2 hl2N hmargin
    exact doubleIntegrator_solvesAsymptoticConsensus_of_bounds hW hsymm htree ht hlam2 heig
      hμ1 hμ12 hb
  · exact solvesAsymptoticConsensus_of_not_two_le (by simpa using hcard) _ _ _ W t

/-- **End-to-end Algorithm 1 Consensus Theorem for `hbar ≤ 5`** (`example.tex` line 3):
whenever `0 < hbar ≤ 5` (including Examples 1 and 2 with `hbar = 3` and `hbar = 1`), Algorithm 1
unconditionally solves the double integrator consensus problem asymptotically. -/
theorem doubleIntegrator_algorithm1_solvesAsymptoticConsensus_of_hbar_le_five {N : ℕ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} (hW : ∀ k, IsSimpleWeightedGraph (W k))
    (hsymm : ∀ k, (W k).IsSymm) (htree : ∀ k, HasDirectedSpanningTree (W k))
    {t : ℕ → ℝ} {hbar lam2 lamN : ℝ}
    (ht : IsSamplingSequence t hbar) (hh5 : hbar ≤ 5) (hlam2 : 0 < lam2)
    (heig : ∀ (hcard : 2 ≤ Fintype.card (Fin N)) (k : ℕ),
      have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
      lam2 ≤ Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) hcard ∧
        Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) ≤ lamN) :
    SolvesAsymptoticConsensus doubleIntegratorA doubleIntegratorB
      (designDoubleIntegratorController hbar lam2 lamN) W t := by
  by_cases hcard : 2 ≤ Fintype.card (Fin N)
  · have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
    have hl2N : lam2 ≤ lamN :=
      (heig hcard 0).1.trans
        ((Matrix.secondSmallestEigenvalue_le_largestEigenvalue _ hcard).trans (heig hcard 0).2)
    obtain ⟨hμ1, hμ12, hb⟩ := designDoubleIntegratorParams_satisfies_bounds_of_hbar_le_five
      (hbar_pos_of_isSamplingSequence ht) hh5 hlam2 hl2N
    exact doubleIntegrator_solvesAsymptoticConsensus_of_bounds hW hsymm htree ht hlam2 heig
      hμ1 hμ12 hb
  · exact solvesAsymptoticConsensus_of_not_two_le (by simpa using hcard) _ _ _ W t

/-- **Unconditional End-to-end Repaired Algorithm Consensus Theorem** (`example.tex` line 3):
replacing `Δk = 0.9 d` in Algorithm 1 by `Δk = d - \min\{a + d - c, d\} / 2` yields a controller
that solves the double integrator consensus problem asymptotically for all `hbar > 0` and
`0 < lam2 ≤ lamN`. -/
theorem doubleIntegrator_repaired_algorithm_solvesAsymptoticConsensus {N : ℕ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} (hW : ∀ k, IsSimpleWeightedGraph (W k))
    (hsymm : ∀ k, (W k).IsSymm) (htree : ∀ k, HasDirectedSpanningTree (W k))
    {t : ℕ → ℝ} {hbar lam2 lamN : ℝ}
    (ht : IsSamplingSequence t hbar) (hlam2 : 0 < lam2)
    (heig : ∀ (hcard : 2 ≤ Fintype.card (Fin N)) (k : ℕ),
      have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
      lam2 ≤ Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) hcard ∧
        Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm (hsymm k)) ≤ lamN) :
    let p := designDoubleIntegratorParamsRepaired hbar lam2 lamN
    SolvesAsymptoticConsensus doubleIntegratorA doubleIntegratorB
      (doubleIntegratorGain p.1 p.2.1 p.2.2.1 p.2.2.2) W t := by
  by_cases hcard : 2 ≤ Fintype.card (Fin N)
  · have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
    have hl2N : lam2 ≤ lamN :=
      (heig hcard 0).1.trans
        ((Matrix.secondSmallestEigenvalue_le_largestEigenvalue _ hcard).trans (heig hcard 0).2)
    obtain ⟨hμ1, hμ12, hb⟩ := designDoubleIntegratorParamsRepaired_satisfies_bounds
      (hbar_pos_of_isSamplingSequence ht) hlam2 hl2N
    exact doubleIntegrator_solvesAsymptoticConsensus_of_bounds hW hsymm htree ht hlam2 heig
      hμ1 hμ12 hb
  · exact solvesAsymptoticConsensus_of_not_two_le (by simpa using hcard) _ _ _ W t

/-- **Unconditional Existence of Double Integrator Consensus Controller** (Abstract;
Introduction line 8; `main.tex` line 2; `conclusion.tex` line 4): for any upper sampling bound
`hbar > 0` and any spectral interval `[lam2, lamN]` with `0 < lam2 ≤ lamN`, there exists a
constant static feedback gain `K : Matrix (Fin 1) (Fin 2) ℝ` solving asymptotic consensus across
all switching balanced simple weighted topologies with directed spanning trees and Laplacian
eigenvalues in `[lam2, lamN]` under arbitrary nonuniform sampling sequences with step bound
`hbar`. -/
theorem exists_doubleIntegrator_consensus_controller {hbar lam2 lamN : ℝ}
    (hhbar : 0 < hbar) (hlam2 : 0 < lam2) (hl2N : lam2 ≤ lamN) :
    ∃ K : Matrix (Fin 1) (Fin 2) ℝ,
      ∀ {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {t : ℕ → ℝ},
        (∀ k, IsSimpleWeightedGraph (W k)) →
        (hsymm : ∀ k, (W k).IsSymm) →
        (∀ k, HasDirectedSpanningTree (W k)) →
        IsSamplingSequence t hbar →
        (∀ (hcard : 2 ≤ Fintype.card (Fin N)) (k : ℕ),
          have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
          lam2 ≤ Matrix.secondSmallestEigenvalue
              (isHermitian_outLaplacian_of_isSymm (hsymm k)) hcard ∧
            Matrix.largestEigenvalue
              (isHermitian_outLaplacian_of_isSymm (hsymm k)) ≤ lamN) →
        SolvesAsymptoticConsensus doubleIntegratorA doubleIntegratorB K W t := by
  let p := designDoubleIntegratorParamsRepaired hbar lam2 lamN
  obtain ⟨hμ1, hμ12, hb⟩ := designDoubleIntegratorParamsRepaired_satisfies_bounds hhbar hlam2 hl2N
  exact ⟨doubleIntegratorGain p.1 p.2.1 p.2.2.1 p.2.2.2, fun hW hsymm htree ht heig ↦
    doubleIntegrator_solvesAsymptoticConsensus_of_bounds hW hsymm htree ht hlam2 heig hμ1 hμ12 hb⟩

end BalancedSwitchingAndDoubleIntegrator

end Papers.arxiv_2212_02922
end
