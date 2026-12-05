module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.Model

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Alternating Maximization and Covariance Updates for Likelihood-Adjusted SDPs

Formalization of Sections 3.1 (`\label{prop:asdp_to_sdp}`) and 3.2 (`\label{lem:assign_to_cov}`,
`\label{alg:asdp}`, `\label{thm:lasdp}`, `\label{rem:mono}`, `\label{prop:soft_lasdp}`) of
*Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data* (Yubo Zhuang,
Xiaohui Chen, Yun Yang, `arXiv:2209.15097v1`), formalized in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Isotropic LA-SDP to $K$-means SDP equivalence (`prop:asdp_to_sdp`)**:
  `lasdpObjective_isotropic_eq_trace`, `prop_asdp_to_sdp_maximizer`, `prop_asdp_to_sdp_unique`,
  and `errata_prop_asdp_to_sdp_value_counterexample`.
- **Closed-form covariance MLE (`lem:assign_to_cov`)**:
  `covUpdateMatrix`, `covUpdateMatrix_eq_half_sum_sub`, `isHermitian_covUpdateMatrix`,
  `posSemidef_covUpdateMatrix`, `kmeansSDPObjective_laSimMatrix_eq_trace`,
  `kmeansSDPObjective_laSimMatrix_le_covUpdate`, `kmeansSDPObjective_laSimMatrix_lt_covUpdate`,
  `lem_assign_to_cov_le`, `lem_assign_to_cov_unique`.
- **Alternating maximization algorithm (`alg:asdp`, `thm:lasdp`, `rem:mono`)**:
  `ilaspObjective`, `IsILASDPStep`, `IsILASDPTrace`, `ilaspObjective_step_le`,
  `thm_lasdp_monotone`, and `errata_rem_mono_strict_increase_witness`.
- **Soft-clustering covariance interpretation (`prop:soft_lasdp`)**:
  `exists_vecMulVec_self_of_posSemidef_rank_one`, `softClusterWeights`, `softSampleMean`,
  `prop_soft_lasdp`, `prop_soft_lasdp_of_rank_one`.

## Formalization notes

- **`prop:asdp_to_sdp` (`MAIN.tex` lines 568–570, `arXiv:2209.15097v1`)**: states `M₁ = M₂` without
  accounting for the affine offset `M₂ = σ⁻² M₁ - n p log(σ²) - σ⁻² tr(Xᵀ X)`; disproved for
  `X ≠ 0` by `errata_prop_asdp_to_sdp_value_counterexample` and repaired in
  `prop_asdp_to_sdp_maximizer`.
- **`rem:mono` (`MAIN.tex` lines 664–667, `arXiv:2209.15097v1`)**: describes the `thm:lasdp`
  objective values as `"non-increasing"` rather than `"non-decreasing"`; disproved by
  `errata_rem_mono_strict_increase_witness` (and `exists_covUpdate_strict_improvement_witness`).
-/

public section

open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2209_15097

private lemma posSemidef_sum_fin {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Isotropic LA-SDP to K-Means SDP Equivalence (`prop:asdp_to_sdp`) -/

section IsotropicEquivalence

private lemma trace_transpose_dataMatrix_mul_self {p n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    ((dataMatrix X)ᵀ * dataMatrix X).trace = ∑ i : Fin n, ‖X i‖ ^ 2 := by
  rw [Matrix.trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [dataMatrix_apply, Real.norm_eq_abs, sq_abs]

/-- **Isotropic LA-SDP trace identity**: when all cluster covariances equal `σ^2 I_p` (`σ ≠ 0`)
and `IsLASDPFeasible n K Z`, the LA-SDP objective equals `σ⁻¹ ^ 2` times the $K$-means SDP
objective at `∑ k, Z k` minus `n * p * Real.log (σ ^ 2) + σ⁻¹ ^ 2 * tr(Xᵀ X)`. -/
theorem lasdpObjective_isotropic_eq_trace {p n K : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Z : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsLASDPFeasible n K Z) :
    lasdpObjective (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Z =
      σ⁻¹ ^ 2 * kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) (∑ k : Fin K, Z k) -
        (n : ℝ) * (p : ℝ) * Real.log (σ ^ 2) -
        σ⁻¹ ^ 2 * ((dataMatrix X)ᵀ * dataMatrix X).trace := by
  rw [lasdpObjective_isotropic_eq hσ X hZ, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, Real.log_pow, trace_transpose_dataMatrix_mul_self]; ring

/-- **Isotropic equivalence (`prop:asdp_to_sdp`, optimality & value relation)**: for `0 < K` and
`σ ≠ 0`, if `Zhat` maximizes the $K$-means SDP with value `M₁` and `Zhat_k` maximizes the isotropic
LA-SDP with value `M₂`, then `M₂ = σ⁻¹ ^ 2 * M₁ - n * p * Real.log (σ ^ 2) - σ⁻¹ ^ 2 * tr(Xᵀ X)`
(so `M₂ = M₁` when `σ = 1` and `tr(Xᵀ X) = 0`), and `∑ k, Zhat_k` also maximizes the $K$-means SDP.
-/
theorem prop_asdp_to_sdp_maximizer {p n K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : σ ≠ 0)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Zhat : Matrix (Fin n) (Fin n) ℝ}
    {Zhat_k : Fin K → Matrix (Fin n) (Fin n) ℝ} {M₁ M₂ : ℝ}
    (hZhat : IsKMeansSDPFeasible n K Zhat)
    (hZhat_max : ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsKMeansSDPFeasible n K Z →
      kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Z ≤
        kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Zhat)
    (hM₁ : M₁ = kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Zhat)
    (hZhat_k : IsLASDPFeasible n K Zhat_k)
    (hZhat_k_max : ∀ Z : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Z →
      lasdpObjective (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Z ≤
        lasdpObjective (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Zhat_k)
    (hM₂ : M₂ = lasdpObjective
      (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Zhat_k) :
    (M₂ = σ⁻¹ ^ 2 * M₁ - (n : ℝ) * (p : ℝ) * Real.log (σ ^ 2) -
        σ⁻¹ ^ 2 * ((dataMatrix X)ᵀ * dataMatrix X).trace) ∧
      (σ = 1 → ((dataMatrix X)ᵀ * dataMatrix X).trace = 0 → M₂ = M₁) ∧
      IsKMeansSDPFeasible n K (∑ k : Fin K, Zhat_k k) ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsKMeansSDPFeasible n K Z →
        kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Z ≤
          kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) (∑ k : Fin K, Zhat_k k)) := by
  set G : Matrix (Fin n) (Fin n) ℝ := (dataMatrix X)ᵀ * dataMatrix X
  set S : Matrix (Fin n) (Fin n) ℝ := ∑ k : Fin K, Zhat_k k
  set c : ℝ := (n : ℝ) * (p : ℝ) * Real.log (σ ^ 2) + σ⁻¹ ^ 2 * G.trace
  have hS_feas : IsKMeansSDPFeasible n K S :=
    isKMeansSDPFeasible_sum_of_isLASDPFeasible (Z := Zhat_k) hZhat_k
  obtain ⟨Zs, hZs_feas, hZs_sum⟩ := exists_isLASDPFeasible_sum_eq hK hZhat
  have hM₂_eq : M₂ = σ⁻¹ ^ 2 * kmeansSDPObjective G S - c := by
    rw [hM₂, lasdpObjective_isotropic_eq_trace hσ X hZhat_k]; dsimp only [G, S, c]; ring
  have hZs_eq : lasdpObjective
      (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Zs = σ⁻¹ ^ 2 * M₁ - c := by
    rw [lasdpObjective_isotropic_eq_trace hσ X hZs_feas, hZs_sum, ← hM₁]; dsimp only [G, c]; ring
  have hpos : 0 < σ⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hσ)
  have hM_rel : M₂ = σ⁻¹ ^ 2 * M₁ - c := by
    have h1 := hM₁ ▸ hZhat_max S hS_feas; have h2 := hM₂ ▸ hZhat_k_max Zs hZs_feas; nlinarith
  have hS_obj : kmeansSDPObjective G S = M₁ :=
    mul_left_cancel₀ hpos.ne' (by linarith : σ⁻¹ ^ 2 * kmeansSDPObjective G S = σ⁻¹ ^ 2 * M₁)
  refine ⟨by dsimp only [c] at hM_rel; linarith, fun h1 htr ↦ ?_, hS_feas, fun Z hZ ↦ ?_⟩
  · rw [hM_rel]; dsimp only [c]; rw [h1, htr]; norm_num
  · rw [hS_obj]; exact hM₁ ▸ hZhat_max Z hZ

/-- **Isotropic equivalence (`prop:asdp_to_sdp`, uniqueness)**: under the hypotheses of
`prop_asdp_to_sdp_maximizer`, if `Zhat` is the unique maximizer of the $K$-means SDP, then
`∑ k, Zhat_k = Zhat`. -/
theorem prop_asdp_to_sdp_unique {p n K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : σ ≠ 0)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Zhat : Matrix (Fin n) (Fin n) ℝ}
    {Zhat_k : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hZhat : IsKMeansSDPFeasible n K Zhat)
    (hZhat_max : ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsKMeansSDPFeasible n K Z →
      kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Z ≤
        kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Zhat)
    (hZhat_uniq : ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsKMeansSDPFeasible n K Z →
      kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Z =
        kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Zhat → Z = Zhat)
    (hZhat_k : IsLASDPFeasible n K Zhat_k)
    (hZhat_k_max : ∀ Z : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Z →
      lasdpObjective (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Z ≤
        lasdpObjective (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Zhat_k) :
    ∑ k : Fin K, Zhat_k k = Zhat := by
  obtain ⟨_, _, hS_feas, hS_max⟩ := prop_asdp_to_sdp_maximizer hK hσ X hZhat hZhat_max rfl
    hZhat_k hZhat_k_max rfl
  exact hZhat_uniq _ hS_feas (le_antisymm (hZhat_max _ hS_feas) (hS_max Zhat hZhat))

end IsotropicEquivalence

/-! ### 2. Closed-Form Covariance MLE (`lem:assign_to_cov`) -/

section CovarianceUpdate

/-- Closed-form covariance update matrix `Σ̂_k(Z_k)` given a cluster membership matrix `Z`:
`(∑ i j, Z i j)⁻¹ • ∑ i j, Z i j • ((1/2) • (X_i X_iᵀ + X_j X_jᵀ) - X_i X_jᵀ)`. -/
noncomputable def covUpdateMatrix {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, Z i j)⁻¹ • ∑ i : Fin n, ∑ j : Fin n, Z i j •
    ((1 / 2 : ℝ) • (Matrix.vecMulVec (X i).ofLp (X i).ofLp +
      Matrix.vecMulVec (X j).ofLp (X j).ofLp) -
      Matrix.vecMulVec (X i).ofLp (X j).ofLp)

/-- Definitional unfolding of `covUpdateMatrix`. -/
lemma covUpdateMatrix_def {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    covUpdateMatrix X Z = (∑ i, ∑ j, Z i j)⁻¹ • ∑ i, ∑ j, Z i j •
      ((1 / 2 : ℝ) • (Matrix.vecMulVec (X i).ofLp (X i).ofLp +
        Matrix.vecMulVec (X j).ofLp (X j).ofLp) - Matrix.vecMulVec (X i).ofLp (X j).ofLp) := by rfl

/-- Entrywise evaluation of `covUpdateMatrix`. -/
@[grind =] lemma covUpdateMatrix_apply {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : Matrix (Fin n) (Fin n) ℝ) (r s : Fin p) :
    covUpdateMatrix X Z r s = (∑ i, ∑ j, Z i j)⁻¹ * ∑ i, ∑ j, Z i j *
      ((1 / 2 : ℝ) * ((X i).ofLp r * (X i).ofLp s + (X j).ofLp r * (X j).ofLp s) -
        (X i).ofLp r * (X j).ofLp s) := by
  simp only [covUpdateMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- When `Z` is Hermitian (symmetric), `covUpdateMatrix X Z` equals the symmetric
pairwise-difference outer-product average
`(2 ∑ i j, Z i j)⁻¹ • ∑ i j, Z i j • (X_i - X_j)(X_i - X_j)ᵀ`. -/
theorem covUpdateMatrix_eq_half_sum_sub {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian) :
    covUpdateMatrix X Z = (2 * ∑ i : Fin n, ∑ j : Fin n, Z i j)⁻¹ •
      ∑ i : Fin n, ∑ j : Fin n, Z i j •
        Matrix.vecMulVec (X i - X j).ofLp (X i - X j).ofLp := by
  have hsym : ∀ i j, Z j i = Z i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hZ i) j
  have hswap : ∀ f : Fin n → Fin n → ℝ, (∑ i, ∑ j, Z i j * f j i) = ∑ i, ∑ j, Z i j * f i j :=
    fun f ↦ by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j]
  ext r s; rw [covUpdateMatrix_apply]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    PiLp.sub_apply]
  have hsplit : ∀ i j, Z i j * (((X i).ofLp r - (X j).ofLp r) * ((X i).ofLp s - (X j).ofLp s)) =
      (Z i j * ((X i).ofLp r * (X i).ofLp s) + Z i j * ((X j).ofLp r * (X j).ofLp s)) -
        (Z i j * ((X i).ofLp r * (X j).ofLp s) + Z i j * ((X j).ofLp r * (X i).ofLp s)) :=
    fun i j ↦ by ring
  have hterm : ∀ i j, Z i j * ((1 / 2 : ℝ) * ((X i).ofLp r * (X i).ofLp s +
        (X j).ofLp r * (X j).ofLp s) - (X i).ofLp r * (X j).ofLp s) =
      (1 / 2 : ℝ) * (Z i j * ((X i).ofLp r * (X i).ofLp s)) +
        (1 / 2 : ℝ) * (Z i j * ((X j).ofLp r * (X j).ofLp s)) -
        Z i j * ((X i).ofLp r * (X j).ofLp s) := fun i j ↦ by ring
  have hexp : (∑ i, ∑ j, Z i j * (((X i).ofLp r - (X j).ofLp r) * ((X i).ofLp s - (X j).ofLp s))) =
      2 * ∑ i, ∑ j, Z i j * ((1 / 2 : ℝ) * ((X i).ofLp r * (X i).ofLp s +
        (X j).ofLp r * (X j).ofLp s) - (X i).ofLp r * (X j).ofLp s) := by
    simp_rw [hsplit, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hswap (fun i _ ↦ (X i).ofLp r * (X i).ofLp s), hswap (fun i j ↦ (X i).ofLp r * (X j).ofLp s)]
    ring
  rw [hexp, mul_inv, mul_comm (2 : ℝ)⁻¹]; ring

/-- `covUpdateMatrix X Z` is Hermitian whenever `Z` is Hermitian. -/
theorem isHermitian_covUpdateMatrix {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian) :
    (covUpdateMatrix X Z).IsHermitian := by
  rw [covUpdateMatrix_eq_half_sum_sub X hZ]; ext r s
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact congrArg ((2 * ∑ i, ∑ j, Z i j)⁻¹ * ·)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- `covUpdateMatrix X Z` is positive semidefinite whenever `Z` is Hermitian and entrywise
nonnegative. -/
theorem posSemidef_covUpdateMatrix {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian) (hnn : ∀ i j : Fin n, 0 ≤ Z i j) :
    (covUpdateMatrix X Z).PosSemidef := by
  rw [covUpdateMatrix_eq_half_sum_sub X hZ]
  refine (posSemidef_sum_fin Finset.univ _ fun i _ ↦ posSemidef_sum_fin Finset.univ _ fun j _ ↦
    (?_ : (Matrix.vecMulVec (X i - X j).ofLp (X i - X j).ofLp).PosSemidef).smul
      (hnn i j)).smul (inv_nonneg.mpr (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)))
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (X i - X j).ofLp

private lemma trace_inv_mul_covUpdateMatrix_unnorm {p n : ℕ}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (Sigma⁻¹ * ∑ i : Fin n, ∑ j : Fin n, Z i j •
      ((1 / 2 : ℝ) • (Matrix.vecMulVec (X i).ofLp (X i).ofLp +
        Matrix.vecMulVec (X j).ofLp (X j).ofLp) -
        Matrix.vecMulVec (X i).ofLp (X j).ofLp)).trace =
      ∑ i : Fin n, ∑ j : Fin n, Z i j *
        ((1 / 2 : ℝ) * (mahalanobisInner Sigma⁻¹ (X i) (X i) +
          mahalanobisInner Sigma⁻¹ (X j) (X j)) -
          mahalanobisInner Sigma⁻¹ (X i) (X j)) := by
  have hinv_sym : ∀ r s, Sigma⁻¹ r s = Sigma⁻¹ s r := fun r s ↦ by
    have hinv : Sigma⁻¹.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hSigma.isHermitian.eq]
    simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hinv s) r
  have htr_vec : ∀ u v : EuclideanSpace ℝ (Fin p),
      (Sigma⁻¹ * Matrix.vecMulVec u.ofLp v.ofLp).trace = mahalanobisInner Sigma⁻¹ u v := by
    intro u v; rw [mahalanobisInner_eq_dotProduct]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hinv_sym s r]; ring
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sum,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, htr_vec, smul_eq_mul]

/-- **Trace-logdet reformulation of the LA-SDP objective**: for positive-definite `Sigma` and
`Z` with nonzero entry sum, `kmeansSDPObjective (laSimMatrix Sigma X) Z` equals
`-(∑ i j, Z i j) * log det(Sigma) - (∑ i j, Z i j) * tr(Sigma⁻¹ * covUpdateMatrix X Z)`. -/
theorem kmeansSDPObjective_laSimMatrix_eq_trace {p n : ℕ}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hsum : ∑ i : Fin n, ∑ j : Fin n, Z i j ≠ 0) :
    kmeansSDPObjective (laSimMatrix Sigma X) Z =
      -(∑ i : Fin n, ∑ j : Fin n, Z i j) * Real.log Sigma.det -
        (∑ i : Fin n, ∑ j : Fin n, Z i j) * (Sigma⁻¹ * covUpdateMatrix X Z).trace := by
  rw [covUpdateMatrix_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hsum, one_mul, trace_inv_mul_covUpdateMatrix_unnorm hSigma,
    kmeansSDPObjective_apply]
  have hpoint : ∀ i j, laSimMatrix Sigma X i j * Z i j = (-Real.log Sigma.det) * Z i j -
      Z i j * ((1 / 2 : ℝ) * (mahalanobisInner Sigma⁻¹ (X i) (X i) +
        mahalanobisInner Sigma⁻¹ (X j) (X j)) - mahalanobisInner Sigma⁻¹ (X i) (X j)) :=
    fun i j ↦ by rw [laSimMatrix_apply]; ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma kmeansSDPObjective_laSimMatrix_eq_trace_of_nonneg {p n : ℕ}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ Z i j) :
    kmeansSDPObjective (laSimMatrix Sigma X) Z =
      -(∑ i : Fin n, ∑ j : Fin n, Z i j) * Real.log Sigma.det -
        (∑ i : Fin n, ∑ j : Fin n, Z i j) * (Sigma⁻¹ * covUpdateMatrix X Z).trace := by
  by_cases hsum : ∑ i, ∑ j, Z i j = 0
  · have hzero : ∀ i j, Z i j = 0 := fun i j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn i j').mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ hnn i' j').mp hsum i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    simp [kmeansSDPObjective_apply, hzero]
  · exact kmeansSDPObjective_laSimMatrix_eq_trace hSigma X hsum

private lemma log_det_inv_add_trace_inv_mul_le {p : ℕ}
    {Sigma S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hSigma : Sigma.PosDef) :
    -Real.log Sigma.det - (Sigma⁻¹ * S).trace ≤ -Real.log S.det - (S⁻¹ * S).trace := by
  have htan := Matrix.log_det_le_add_trace_mul_sub hS.inv hSigma.inv
  rw [Matrix.nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    Real.log_inv, Real.log_inv, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm S Sigma⁻¹,
    Matrix.trace_mul_comm S S⁻¹] at htan; linarith

private lemma log_det_inv_add_trace_inv_mul_lt {p : ℕ}
    {Sigma S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hSigma : Sigma.PosDef)
    (hne : Sigma ≠ S) :
    -Real.log Sigma.det - (Sigma⁻¹ * S).trace < -Real.log S.det - (S⁻¹ * S).trace := by
  have hinv_ne : S⁻¹ ≠ Sigma⁻¹ := fun h ↦ hne (by
    calc Sigma = Sigma⁻¹⁻¹ :=
          (Matrix.nonsing_inv_nonsing_inv Sigma (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne')).symm
      _ = S⁻¹⁻¹ := by rw [← h]
      _ = S := Matrix.nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'))
  have htan := Matrix.log_det_lt_add_trace_mul_sub hS.inv hSigma.inv hinv_ne
  rw [Matrix.nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    Real.log_inv, Real.log_inv, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm S Sigma⁻¹,
    Matrix.trace_mul_comm S S⁻¹] at htan; linarith

/-- **Single-component covariance MLE optimality**: for `Z` with `0 < ∑ i j, Z i j`,
if `covUpdateMatrix X Z` is positive definite, then
`Sigma ↦ kmeansSDPObjective (laSimMatrix Sigma X) Z` is globally maximized over `Sigma.PosDef`
at `Sigma = covUpdateMatrix X Z`. -/
theorem kmeansSDPObjective_laSimMatrix_le_covUpdate {p n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hsum : 0 < ∑ i : Fin n, ∑ j : Fin n, Z i j)
    (hcov : (covUpdateMatrix X Z).PosDef)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef) :
    kmeansSDPObjective (laSimMatrix Sigma X) Z ≤
      kmeansSDPObjective (laSimMatrix (covUpdateMatrix X Z) X) Z := by
  rw [kmeansSDPObjective_laSimMatrix_eq_trace hSigma X hsum.ne',
    kmeansSDPObjective_laSimMatrix_eq_trace hcov X hsum.ne']
  have hle := log_det_inv_add_trace_inv_mul_le hcov hSigma; nlinarith

/-- **Strict single-component covariance MLE optimality**: if `Sigma ≠ covUpdateMatrix X Z`, the
inequality in `kmeansSDPObjective_laSimMatrix_le_covUpdate` is strict. -/
theorem kmeansSDPObjective_laSimMatrix_lt_covUpdate {p n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hsum : 0 < ∑ i : Fin n, ∑ j : Fin n, Z i j)
    (hcov : (covUpdateMatrix X Z).PosDef)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (hne : Sigma ≠ covUpdateMatrix X Z) :
    kmeansSDPObjective (laSimMatrix Sigma X) Z <
      kmeansSDPObjective (laSimMatrix (covUpdateMatrix X Z) X) Z := by
  rw [kmeansSDPObjective_laSimMatrix_eq_trace hSigma X hsum.ne',
    kmeansSDPObjective_laSimMatrix_eq_trace hcov X hsum.ne']
  have hlt := log_det_inv_add_trace_inv_mul_lt hcov hSigma hne; nlinarith

/-- **Covariance MLE update (`lem:assign_to_cov`, global optimality)**: for LA-SDP feasible `Z`
with positive cluster weights and nonsingular (`det ≠ 0`) `covUpdateMatrix X (Z k)`,
`k ↦ covUpdateMatrix X (Z k)` globally maximizes
`Sigma ↦ lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) Z` over all positive-definite `Sigma`.
-/
theorem lem_assign_to_cov_le {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z : Fin K → Matrix (Fin n) (Fin n) ℝ} (hZ : IsLASDPFeasible n K Z)
    (hsum : ∀ k : Fin K, 0 < ∑ i : Fin n, ∑ j : Fin n, Z k i j)
    (hdet : ∀ k : Fin K, (covUpdateMatrix X (Z k)).det ≠ 0)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef) :
    lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) Z ≤
      lasdpObjective (fun k ↦ laSimMatrix (covUpdateMatrix X (Z k)) X) Z := by
  have hcov : ∀ k : Fin K, (covUpdateMatrix X (Z k)).PosDef := fun k ↦
    (posSemidef_covUpdateMatrix X (hZ.1 k).isHermitian
      (hZ.2.2.2 k)).posDef_iff_det_ne_zero.mpr (hdet k)
  rw [lasdpObjective_apply, lasdpObjective_apply]
  exact Finset.sum_le_sum fun k _ ↦
    kmeansSDPObjective_laSimMatrix_le_covUpdate X (hsum k) (hcov k) (hSigma k)

/-- **Covariance MLE update (`lem:assign_to_cov`, uniqueness)**: under the hypotheses of
`lem_assign_to_cov_le`, `k ↦ covUpdateMatrix X (Z k)` is the unique global maximizer over
positive-definite `Sigma`. -/
theorem lem_assign_to_cov_unique {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z : Fin K → Matrix (Fin n) (Fin n) ℝ} (hZ : IsLASDPFeasible n K Z)
    (hsum : ∀ k : Fin K, 0 < ∑ i : Fin n, ∑ j : Fin n, Z k i j)
    (hdet : ∀ k : Fin K, (covUpdateMatrix X (Z k)).det ≠ 0)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (heq : lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) Z =
      lasdpObjective (fun k ↦ laSimMatrix (covUpdateMatrix X (Z k)) X) Z) :
    Sigma = fun k ↦ covUpdateMatrix X (Z k) := by
  have hcov : ∀ k : Fin K, (covUpdateMatrix X (Z k)).PosDef := fun k ↦
    (posSemidef_covUpdateMatrix X (hZ.1 k).isHermitian
      (hZ.2.2.2 k)).posDef_iff_det_ne_zero.mpr (hdet k)
  funext k; by_contra hne
  exact absurd heq (ne_of_lt (by
    rw [lasdpObjective_apply, lasdpObjective_apply]
    exact Finset.sum_lt_sum (fun j _ ↦ kmeansSDPObjective_laSimMatrix_le_covUpdate
        X (hsum j) (hcov j) (hSigma j))
      ⟨k, Finset.mem_univ k, kmeansSDPObjective_laSimMatrix_lt_covUpdate
        X (hsum k) (hcov k) (hSigma k) hne⟩))

end CovarianceUpdate

/-! ### 3. Alternating Maximization Algorithm and Monotonicity (`alg:asdp`, `thm:lasdp`) -/

section AlternatingMaximization

/-- Joint objective `lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) Z` of iterative LA-SDP. -/
noncomputable def ilaspObjective {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : Fin K → Matrix (Fin n) (Fin n) ℝ) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) Z

/-- Definitional unfolding of `ilaspObjective`. -/
lemma ilaspObjective_def {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : Fin K → Matrix (Fin n) (Fin n) ℝ) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    ilaspObjective X Z Sigma = lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) Z := by rfl

/-- Evaluation of `ilaspObjective`. -/
@[grind =] lemma ilaspObjective_apply {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : Fin K → Matrix (Fin n) (Fin n) ℝ) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    ilaspObjective X Z Sigma = lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) Z := by rfl

/-- One iteration step of iLA-SDP (`alg:asdp`): `Z_next` solves the LA-SDP given `Sigma_prev`,
and `Sigma_next k = covUpdateMatrix X (Z_next k)`. -/
def IsILASDPStep {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (_Z_prev : Fin K → Matrix (Fin n) (Fin n) ℝ) (Sigma_prev : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z_next : Fin K → Matrix (Fin n) (Fin n) ℝ) (Sigma_next : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  IsLASDPFeasible n K Z_next ∧
    (∀ Z, IsLASDPFeasible n K Z → lasdpObjective (fun k ↦ laSimMatrix (Sigma_prev k) X) Z ≤
      lasdpObjective (fun k ↦ laSimMatrix (Sigma_prev k) X) Z_next) ∧
    ∀ k, Sigma_next k = covUpdateMatrix X (Z_next k)

/-- Definitional unfolding of `IsILASDPStep`. -/
lemma isILASDPStep_def {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z_prev Z_next : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (Sigma_prev Sigma_next : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    IsILASDPStep X Z_prev Sigma_prev Z_next Sigma_next = (IsLASDPFeasible n K Z_next ∧
      (∀ Z, IsLASDPFeasible n K Z → lasdpObjective (fun k ↦ laSimMatrix (Sigma_prev k) X) Z ≤
        lasdpObjective (fun k ↦ laSimMatrix (Sigma_prev k) X) Z_next) ∧
      ∀ k, Sigma_next k = covUpdateMatrix X (Z_next k)) := by rfl

/-- Characterization of `IsILASDPStep`. -/
@[grind =] lemma isILASDPStep_iff {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z_prev Z_next : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (Sigma_prev Sigma_next : Fin K → Matrix (Fin p) (Fin p) ℝ) :
    IsILASDPStep X Z_prev Sigma_prev Z_next Sigma_next ↔ IsLASDPFeasible n K Z_next ∧
      (∀ Z, IsLASDPFeasible n K Z → lasdpObjective (fun k ↦ laSimMatrix (Sigma_prev k) X) Z ≤
        lasdpObjective (fun k ↦ laSimMatrix (Sigma_prev k) X) Z_next) ∧
      ∀ k, Sigma_next k = covUpdateMatrix X (Z_next k) := Iff.rfl

/-- Execution trace of iLA-SDP (`alg:asdp`) starting from feasible `Z 0`. -/
def IsILASDPTrace {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : ℕ → Fin K → Matrix (Fin n) (Fin n) ℝ) (Sigma : ℕ → Fin K → Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  IsLASDPFeasible n K (Z 0) ∧
    ∀ s : ℕ, IsILASDPStep X (Z s) (Sigma s) (Z (s + 1)) (Sigma (s + 1))

/-- Definitional unfolding of `IsILASDPTrace`. -/
lemma isILASDPTrace_def {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : ℕ → Fin K → Matrix (Fin n) (Fin n) ℝ) (Sigma : ℕ → Fin K → Matrix (Fin p) (Fin p) ℝ) :
    IsILASDPTrace X Z Sigma = (IsLASDPFeasible n K (Z 0) ∧
      ∀ s, IsILASDPStep X (Z s) (Sigma s) (Z (s + 1)) (Sigma (s + 1))) := by rfl

/-- Characterization of `IsILASDPTrace`. -/
@[grind =] lemma isILASDPTrace_iff {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Z : ℕ → Fin K → Matrix (Fin n) (Fin n) ℝ) (Sigma : ℕ → Fin K → Matrix (Fin p) (Fin p) ℝ) :
    IsILASDPTrace X Z Sigma ↔ IsLASDPFeasible n K (Z 0) ∧
      ∀ s, IsILASDPStep X (Z s) (Sigma s) (Z (s + 1)) (Sigma (s + 1)) := Iff.rfl

/-- **One-step monotonicity of iLA-SDP**: a single alternating maximization step does not
decrease `ilaspObjective`. -/
theorem ilaspObjective_step_le {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z_prev Z_next : Fin K → Matrix (Fin n) (Fin n) ℝ}
    {Sigma_prev Sigma_next : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hprev_feas : IsLASDPFeasible n K Z_prev)
    (hstep : IsILASDPStep X Z_prev Sigma_prev Z_next Sigma_next)
    (hprev_pd : ∀ k : Fin K, (Sigma_prev k).PosDef)
    (hnext_pd : ∀ k : Fin K, (Sigma_next k).PosDef)
    (hsum : ∀ k : Fin K, 0 < ∑ i : Fin n, ∑ j : Fin n, Z_next k i j) :
    ilaspObjective X Z_prev Sigma_prev ≤ ilaspObjective X Z_next Sigma_next := by
  rcases hstep with ⟨hnext_feas, hmax, hcov⟩
  refine le_trans (hmax Z_prev hprev_feas) ?_
  rw [ilaspObjective_apply, show Sigma_next = fun k ↦ covUpdateMatrix X (Z_next k) from funext hcov]
  exact lem_assign_to_cov_le X hnext_feas hsum
    (fun k ↦ (hcov k ▸ hnext_pd k).det_pos.ne') hprev_pd

/-- **Monotonic maximization of iLA-SDP (`thm:lasdp`)**: along any trace of `alg:asdp`
whose covariance iterates remain positive definite and whose cluster weight sums remain positive,
`ilaspObjective` is monotonically non-decreasing over iterations `s₁ ≤ s₂`. -/
theorem thm_lasdp_monotone {p n K : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z : ℕ → Fin K → Matrix (Fin n) (Fin n) ℝ} (Sigma : ℕ → Fin K → Matrix (Fin p) (Fin p) ℝ)
    (htrace : IsILASDPTrace X Z Sigma) (hSigma : ∀ s : ℕ, ∀ k : Fin K, (Sigma s k).PosDef)
    (hsum : ∀ s : ℕ, ∀ k : Fin K, 0 < ∑ i : Fin n, ∑ j : Fin n, Z s k i j)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    ilaspObjective X (Z s₁) (Sigma s₁) ≤ ilaspObjective X (Z s₂) (Sigma s₂) := by
  have hfeas : ∀ s, IsLASDPFeasible n K (Z s) := fun s ↦ by
    induction s with | zero => exact htrace.1 | succ s _ => exact (htrace.2 s).1
  exact monotone_nat_of_le_succ (fun s ↦
    ilaspObjective_step_le X (hfeas s) (htrace.2 s) (hSigma s) (hSigma (s + 1)) (hsum (s + 1))) hs

end AlternatingMaximization

/-! ### 4. Soft-Clustering Covariance Formula for Rank-One `Z_k` (`prop:soft_lasdp`) -/

section SoftClustering

/-- **Spectral rank-one factorization**: every real positive semidefinite matrix `Z` of rank `1`
factors as an outer product `Z = Matrix.vecMulVec a a` for some vector `a : Fin n → ℝ`. -/
theorem exists_vecMulVec_self_of_posSemidef_rank_one {n : ℕ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.PosSemidef) (hrank : Z.rank = 1) :
    ∃ a : Fin n → ℝ, Z = Matrix.vecMulVec a a := by
  obtain ⟨⟨i₀, _⟩, huniq⟩ := Fintype.card_eq_one_iff.mp
    (by rw [← hZ.isHermitian.rank_eq_card_non_zero_eigs, hrank])
  have hzero : ∀ i, i ≠ i₀ → hZ.isHermitian.eigenvalues i = 0 := fun i hine ↦ by
    by_contra hne; exact hine (congrArg Subtype.val (huniq ⟨i, hne⟩))
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hZ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  refine ⟨fun r ↦ Real.sqrt (hZ.isHermitian.eigenvalues i₀) * U r i₀, ?_⟩
  ext r s
  have hspec : Z r s = (U * Matrix.diagonal hZ.isHermitian.eigenvalues * Uᵀ) r s := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      congrFun (congrFun hZ.isHermitian.spectral_theorem r) s
  rw [hspec]; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply]
  have hinner : ∀ x, (∑ x₁, U r x₁ * if x₁ = x then hZ.isHermitian.eigenvalues x₁ else 0) =
      U r x * hZ.isHermitian.eigenvalues x := fun x ↦
    Finset.sum_eq_single x (fun _ _ hx₁ ↦ by simp [hx₁])
      (fun hx ↦ absurd (Finset.mem_univ x) hx) |>.trans (by simp)
  simp_rw [hinner]; rw [Finset.sum_eq_single i₀]
  · nth_rw 1 [← Real.mul_self_sqrt (hZ.eigenvalues_nonneg i₀)]; ring
  · intro x _ hx; simp [hzero x hx]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- Soft-clustering sample weights `w_i = (∑ j, a j) * a i` associated with a rank-one factor
`a : Fin n → ℝ`. -/
def softClusterWeights {n : ℕ} (a : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (∑ j : Fin n, a j) * a i

/-- Definitional unfolding of `softClusterWeights`. -/
lemma softClusterWeights_def {n : ℕ} (a : Fin n → ℝ) :
    softClusterWeights a = fun i ↦ (∑ j : Fin n, a j) * a i := by rfl

/-- Pointwise evaluation of `softClusterWeights`. -/
@[grind =] lemma softClusterWeights_apply {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    softClusterWeights a i = (∑ j : Fin n, a j) * a i := by rfl

/-- Soft-clustering weighted sample mean `(∑ i, w i)⁻¹ • ∑ i, w i • X i`. -/
noncomputable def softSampleMean {p n : ℕ} (w : Fin n → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (∑ i : Fin n, w i)⁻¹ • ∑ i : Fin n, w i • X i

/-- Definitional unfolding of `softSampleMean`. -/
lemma softSampleMean_def {p n : ℕ} (w : Fin n → ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    softSampleMean w X = (∑ i : Fin n, w i)⁻¹ • ∑ i : Fin n, w i • X i := by rfl

/-- Evaluation of `softSampleMean`. -/
@[grind =] lemma softSampleMean_apply {p n : ℕ} (w : Fin n → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    softSampleMean w X = (∑ i : Fin n, w i)⁻¹ • ∑ i : Fin n, w i • X i := by rfl

/-- **Soft-clustering covariance interpretation (`prop:soft_lasdp`, explicit factor form)**:
if `Z = Matrix.vecMulVec a a` and `0 < ∑ i j, Z i j`, then `w := softClusterWeights a` satisfies
`0 < ∑ i, w i`, `Z i j = (w i * w j) / ∑ r, w r`, nonnegativity when `Z` is entrywise nonnegative,
and `covUpdateMatrix X Z = (∑ i, w i)⁻¹ • ∑ i, w i • (X_i - μ)(X_i - μ)ᵀ` with
`μ = softSampleMean w X`. -/
theorem prop_soft_lasdp {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} (hZ : Z = Matrix.vecMulVec a a)
    (hsum : 0 < ∑ i : Fin n, ∑ j : Fin n, Z i j) :
    let w : Fin n → ℝ := softClusterWeights a
    let μ : EuclideanSpace ℝ (Fin p) := softSampleMean w X
    (0 < ∑ i : Fin n, w i) ∧ (∀ i j : Fin n, Z i j = (w i * w j) / ∑ r : Fin n, w r) ∧
      ((∀ i j : Fin n, 0 ≤ Z i j) → ∀ i : Fin n, 0 ≤ w i) ∧
      covUpdateMatrix X Z = (∑ i : Fin n, w i)⁻¹ • ∑ i : Fin n,
        w i • Matrix.vecMulVec (X i - μ).ofLp (X i - μ).ofLp := by
  intro w μ
  set s : ℝ := ∑ j : Fin n, a j
  have hZ_apply : ∀ i j : Fin n, Z i j = a i * a j := fun i j ↦ by rw [hZ, Matrix.vecMulVec_apply]
  have hw_sum : ∑ i, w i = s ^ 2 := by
    simp only [w, softClusterWeights_apply, ← Finset.mul_sum, s, sq]
  have hZ_sum : ∑ i : Fin n, ∑ j : Fin n, Z i j = s ^ 2 := by
    simp_rw [hZ_apply, ← Finset.mul_sum, ← Finset.sum_mul, s, sq]
  have hs2_pos : 0 < s ^ 2 := hZ_sum ▸ hsum
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs2_pos; norm_num at hs2_pos
  refine ⟨hw_sum ▸ hs2_pos, fun i j ↦ ?_, fun hnn i ↦ ?_, ?_⟩
  · rw [hZ_apply, hw_sum]; simp only [w, softClusterWeights_apply]
    change a i * a j = (s * a i * (s * a j)) / s ^ 2; field_simp [hs_ne]
  · have hwi : w i = ∑ j : Fin n, Z j i := by
      simp only [w, softClusterWeights_apply, hZ_apply, mul_comm]; rw [Finset.mul_sum]
    exact hwi ▸ Finset.sum_nonneg fun j _ ↦ hnn j i
  · ext r s_idx; rw [covUpdateMatrix_apply]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      PiLp.sub_apply]
    have hμ_coord : ∀ c : Fin p, μ.ofLp c = (s ^ 2)⁻¹ * ∑ i, w i * (X i).ofLp c := fun c ↦ by
      simp only [μ, softSampleMean_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hw_sum]
    have hrow_Z : ∀ i, ∑ j, Z i j = w i := fun i ↦ by
      simp only [hZ_apply, ← Finset.mul_sum, w, softClusterWeights_apply]; exact mul_comm _ _
    have hcol_Z : ∀ j, ∑ i, Z i j = w j := fun j ↦ by
      simp only [hZ_apply, ← Finset.sum_mul, w, softClusterWeights_apply]
    suffices hmid : (∑ i, ∑ j, Z i j)⁻¹ * ∑ i, ∑ j, Z i j *
          ((1 / 2 : ℝ) * ((X i).ofLp r * (X i).ofLp s_idx + (X j).ofLp r * (X j).ofLp s_idx) -
            (X i).ofLp r * (X j).ofLp s_idx) =
        (s ^ 2)⁻¹ * ((∑ i, w i * (X i).ofLp r * (X i).ofLp s_idx) -
          (s ^ 2)⁻¹ * (∑ i, w i * (X i).ofLp r) * (∑ j, w j * (X j).ofLp s_idx)) by
      rw [hmid]
      have hterm : ∀ i, w i * (((X i).ofLp r - μ.ofLp r) * ((X i).ofLp s_idx - μ.ofLp s_idx)) =
          w i * (X i).ofLp r * (X i).ofLp s_idx - (w i * (X i).ofLp r) * μ.ofLp s_idx -
          μ.ofLp r * (w i * (X i).ofLp s_idx) + w i * (μ.ofLp r * μ.ofLp s_idx) := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      rw [hw_sum, hμ_coord r, hμ_coord s_idx]; field_simp [hs_ne]; ring
    have hterm : ∀ i j, Z i j * ((1 / 2 : ℝ) * ((X i).ofLp r * (X i).ofLp s_idx +
          (X j).ofLp r * (X j).ofLp s_idx) - (X i).ofLp r * (X j).ofLp s_idx) =
        (1 / 2 : ℝ) * (Z i j * (X i).ofLp r * (X i).ofLp s_idx) + (1 / 2 : ℝ) *
          (Z i j * (X j).ofLp r * (X j).ofLp s_idx) - Z i j * (X i).ofLp r * (X j).ofLp s_idx :=
      fun i j ↦ by ring
    have hs1 : (∑ i, ∑ j, Z i j * (X i).ofLp r * (X i).ofLp s_idx) =
        ∑ i, w i * (X i).ofLp r * (X i).ofLp s_idx :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← Finset.sum_mul, hrow_Z i]
    have hs2 : (∑ i, ∑ j, Z i j * (X j).ofLp r * (X j).ofLp s_idx) =
        ∑ j, w j * (X j).ofLp r * (X j).ofLp s_idx := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hcol_Z j]
    have hs3 : (∑ i, ∑ j, Z i j * (X i).ofLp r * (X j).ofLp s_idx) =
        (s ^ 2)⁻¹ * (∑ i, w i * (X i).ofLp r) * (∑ j, w j * (X j).ofLp s_idx) := by
      have hij : ∀ i j, Z i j * (X i).ofLp r * (X j).ofLp s_idx =
          (s ^ 2)⁻¹ * ((w i * (X i).ofLp r) * (w j * (X j).ofLp s_idx)) := fun i j ↦ by
        simp only [hZ_apply, w, softClusterWeights_apply]
        change a i * a j * (X i).ofLp r * (X j).ofLp s_idx =
          (s ^ 2)⁻¹ * (s * a i * (X i).ofLp r * (s * a j * (X j).ofLp s_idx))
        field_simp [hs_ne]
      simp_rw [hij, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hZ_sum, hs1, hs2, hs3]; ring

/-- **Soft-clustering covariance interpretation (`prop:soft_lasdp`, rank-one matrix form)**:
for any real positive semidefinite matrix `Z` of rank `1` with `0 < ∑ i j, Z i j`, there exist
soft-clustering weights `w : Fin n → ℝ` with `0 < ∑ i, w i`, `Z i j = (w i * w j) / ∑ r, w r`,
nonnegativity when `Z` is entrywise nonnegative, and
`covUpdateMatrix X Z = (∑ i, w i)⁻¹ • ∑ i, w i • (X_i - μ)(X_i - μ)ᵀ`. -/
theorem prop_soft_lasdp_of_rank_one {p n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.PosSemidef) (hrank : Z.rank = 1)
    (hsum : 0 < ∑ i : Fin n, ∑ j : Fin n, Z i j) :
    ∃ w : Fin n → ℝ, (0 < ∑ i : Fin n, w i) ∧
      (∀ i j : Fin n, Z i j = (w i * w j) / ∑ r : Fin n, w r) ∧
      ((∀ i j : Fin n, 0 ≤ Z i j) → ∀ i : Fin n, 0 ≤ w i) ∧
      covUpdateMatrix X Z = (∑ i : Fin n, w i)⁻¹ • ∑ i : Fin n,
        w i • Matrix.vecMulVec (X i - softSampleMean w X).ofLp
          (X i - softSampleMean w X).ofLp := by
  obtain ⟨a, ha⟩ := exists_vecMulVec_self_of_posSemidef_rank_one hZ hrank
  exact ⟨softClusterWeights a, prop_soft_lasdp X ha hsum⟩

end SoftClustering

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `lem_assign_to_cov_unique` (`lem:assign_to_cov`) and
`prop_soft_lasdp` (`prop:soft_lasdp`) on `n = 4` points in `ℝ^1` across `K = 2` clusters. -/
theorem exists_covUpdate_strict_improvement_witness :
    ∃ (X : Fin 4 → EuclideanSpace ℝ (Fin 1)) (Z : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
      (Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      IsLASDPFeasible 4 2 Z ∧ (∀ k, 0 < ∑ i, ∑ j, Z k i j) ∧
        (∀ k, (covUpdateMatrix X (Z k)).PosDef) ∧ (∀ k, (Sigma k).PosDef) ∧
        lasdpObjective (fun k ↦ laSimMatrix (Sigma k) X) Z <
          lasdpObjective (fun k ↦ laSimMatrix (covUpdateMatrix X (Z k)) X) Z := by
  let G : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  have hpart : IsLabelPartition 4 2 G := by
    rw [isLabelPartition_iff]; refine ⟨by ext i; fin_cases i <;> simp [G], fun k _ l _ hkl ↦ ?_⟩
    dsimp [Function.onFun]; fin_cases k <;> fin_cases l <;> (try exact absurd rfl hkl) <;> decide
  let X : Fin 4 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[2], !₂[10], !₂[12]]
  let Z := clusterLiftedMatrix G
  have hZ : IsLASDPFeasible 4 2 Z :=
    isLASDPFeasible_clusterLiftedMatrix hpart fun k ↦ by fin_cases k <;> simp [G]
  have hsum : ∀ k, 0 < ∑ i, ∑ j, Z k i j := fun k ↦ by
    fin_cases k <;> simp [Z, clusterLiftedMatrix_apply, G, Fin.sum_univ_four]
  have hcov_eq : ∀ k, covUpdateMatrix X (Z k) = 1 := fun k ↦ by
    fin_cases k <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [covUpdateMatrix_apply, Z, clusterLiftedMatrix_apply, G, X, Fin.sum_univ_four] <;>
      norm_num
  have hcov_pd : ∀ k, (covUpdateMatrix X (Z k)).PosDef := fun k ↦ hcov_eq k ▸ Matrix.PosDef.one
  let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (2 : ℝ) • 1
  have hSigma_pd : ∀ k, (Sigma k).PosDef := fun _ ↦ Matrix.PosDef.one.smul (by norm_num)
  refine ⟨X, Z, Sigma, hZ, hsum, hcov_pd, hSigma_pd,
    lt_of_le_of_ne (lem_assign_to_cov_le X hZ hsum (fun k ↦ (hcov_pd k).det_pos.ne') hSigma_pd)
      fun heq ↦ ?_⟩
  have h00 : Sigma 0 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    simpa only [hcov_eq 0] using congrFun (congrFun (congrFun
      (lem_assign_to_cov_unique X hZ hsum (fun k ↦ (hcov_pd k).det_pos.ne') hSigma_pd heq)
      0) 0) 0
  simp [Sigma] at h00

/-- **Source erratum counterexample (`prop:asdp_to_sdp`, `MAIN.tex` lines 568–570,
`arXiv:2209.15097v1`)**: for `p = 1`, `n = 2`, `K = 2`, `σ = 1`, and data
`X = ![!₂[1], !₂[-1]]`, `Zhat = 1` is the unique maximizer of the $K$-means SDP with value
`M₁ = 2`, whereas the isotropic LA-SDP maximizer `Zhat_k` achieves value `M₂ = 0 ≠ M₁`,
disproving `M₁ = M₂` when `tr(Xᵀ X) ≠ 0`. -/
theorem errata_prop_asdp_to_sdp_value_counterexample :
    ∃ (p n K : ℕ) (σ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
      (Zhat : Matrix (Fin n) (Fin n) ℝ) (Zhat_k : Fin K → Matrix (Fin n) (Fin n) ℝ)
      (M₁ M₂ : ℝ),
      0 < K ∧ σ ≠ 0 ∧ X ≠ 0 ∧
      IsKMeansSDPFeasible n K Zhat ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsKMeansSDPFeasible n K Z →
        kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Z ≤ M₁) ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsKMeansSDPFeasible n K Z →
        kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Z = M₁ → Z = Zhat) ∧
      M₁ = kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) Zhat ∧
      IsLASDPFeasible n K Zhat_k ∧
      (∀ Z : Fin K → Matrix (Fin n) (Fin n) ℝ, IsLASDPFeasible n K Z →
        lasdpObjective (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Z ≤
          M₂) ∧
      M₂ = lasdpObjective
        (fun _ ↦ laSimMatrix (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) X) Zhat_k ∧
      M₁ = 2 ∧ M₂ = 0 ∧ M₁ ≠ M₂ := by
  let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[1], !₂[-1]]
  let Zhat : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hpart : IsLabelPartition 2 2 G := by
    rw [isLabelPartition_iff]; refine ⟨by ext i; fin_cases i <;> simp [G], fun k _ l _ hkl ↦ ?_⟩
    dsimp [Function.onFun]; fin_cases k <;> fin_cases l <;> (try exact absurd rfl hkl) <;> decide
  let Zhat_k := clusterLiftedMatrix G
  have hZhat_feas : IsKMeansSDPFeasible 2 2 Zhat :=
    (isKMeansSDPFeasible_iff 2 2 Zhat).mpr ⟨Matrix.PosSemidef.one, by simp [Zhat],
      by simp [Zhat], fun i j ↦ by by_cases h : i = j <;> simp [Zhat, h]⟩
  have huniq_feas : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ, IsKMeansSDPFeasible 2 2 Z → Z = 1 := by
    intro Z hZ
    rcases (isKMeansSDPFeasible_iff 2 2 Z).mp hZ with ⟨_, htr, hrow, hnn⟩
    have h00_11 : Z 0 0 + Z 1 1 = 2 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    have hr0 : Z 0 0 + Z 0 1 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hrow 0
    have hr1 : Z 1 0 + Z 1 1 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hrow 1
    have h01 : 0 ≤ Z 0 1 := hnn 0 1
    have h10 : 0 ≤ Z 1 0 := hnn 1 0
    ext i j; fin_cases i <;> fin_cases j <;> (simp; linarith)
  have hobj1 : kmeansSDPObjective ((dataMatrix X)ᵀ * dataMatrix X) 1 = 2 := by
    simp [kmeansSDPObjective_apply, Matrix.mul_apply, dataMatrix_apply, X, Fin.sum_univ_two]
    norm_num
  have htrG : ((dataMatrix X)ᵀ * dataMatrix X).trace = 2 := by
    rw [trace_transpose_dataMatrix_mul_self, Fin.sum_univ_two]
    simp [X, EuclideanSpace.norm_sq_eq]; norm_num
  have hZhat_k_feas : IsLASDPFeasible 2 2 Zhat_k :=
    isLASDPFeasible_clusterLiftedMatrix hpart fun k ↦ by fin_cases k <;> simp [G]
  have hlasdp_zero : ∀ Z : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, IsLASDPFeasible 2 2 Z →
      lasdpObjective (fun _ ↦ laSimMatrix ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) X) Z =
        0 := fun Z hZ ↦ by
    rw [lasdpObjective_isotropic_eq_trace one_ne_zero X hZ,
      huniq_feas _ (isKMeansSDPFeasible_sum_of_isLASDPFeasible hZ), hobj1, htrG]
    norm_num
  have hXne : X ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ f 0 0) h
    simp [X] at h0
  refine ⟨1, 2, 2, 1, X, Zhat, Zhat_k, 2, 0, by norm_num, one_ne_zero, hXne, hZhat_feas,
    fun Z hZ ↦ ?_, fun Z hZ _ ↦ huniq_feas Z hZ, hobj1.symm, hZhat_k_feas, fun Z hZ ↦ ?_,
    (hlasdp_zero Zhat_k hZhat_k_feas).symm, rfl, rfl, by norm_num⟩
  · rw [huniq_feas Z hZ, hobj1]
  · rw [hlasdp_zero Z hZ]

/-- **Source erratum witness (`rem:mono`, `MAIN.tex` lines 664–667, `arXiv:2209.15097v1`)**:
there exist `p = 1`, `n = 4`, `K = 2`, data `X = ![!₂[-10], !₂[-8], !₂[8], !₂[10]]`, and an
explicit `alg:asdp` trace `(Z, Sigma)` with `Sigma 0 = fun _ ↦ 2 • 1` and
`Sigma (s + 1) = fun _ ↦ 1` whose objective values strictly increase from step `0` to step `1`:
`ilaspObjective X (Z 0) (Sigma 0) < ilaspObjective X (Z 1) (Sigma 1)`. -/
theorem errata_rem_mono_strict_increase_witness :
    ∃ (p n K : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin p))
      (Z : ℕ → Fin K → Matrix (Fin n) (Fin n) ℝ)
      (Sigma : ℕ → Fin K → Matrix (Fin p) (Fin p) ℝ),
      IsILASDPTrace X Z Sigma ∧
      (∀ s : ℕ, ∀ k : Fin K, (Sigma s k).PosDef) ∧
      (∀ s : ℕ, ∀ k : Fin K, 0 < ∑ i : Fin n, ∑ j : Fin n, Z s k i j) ∧
      ilaspObjective X (Z 0) (Sigma 0) < ilaspObjective X (Z 1) (Sigma 1) := by
  let xVal : Fin 4 → ℝ :=
    fun i ↦ if i = 0 then -10 else if i = 1 then -8 else if i = 2 then 8 else 10
  let X : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ xVal i)
  let G : Fin 2 → Finset (Fin 4) := fun k ↦ if k = 0 then {0, 1} else {2, 3}
  have hpart : IsLabelPartition 4 2 G := by
    rw [isLabelPartition_iff]; refine ⟨by ext i; fin_cases i <;> simp [G], fun k _ l _ hkl ↦ ?_⟩
    dsimp [Function.onFun]; fin_cases k <;> fin_cases l <;> (try exact absurd rfl hkl) <;> decide
  let Z₀ := clusterLiftedMatrix G
  have hZ₀ : IsLASDPFeasible 4 2 Z₀ :=
    isLASDPFeasible_clusterLiftedMatrix hpart fun k ↦ by fin_cases k <;> simp [G]
  let Z : ℕ → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ Z₀
  let Sigma : ℕ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun s _ ↦ if s = 0 then (2 : ℝ) • 1 else 1
  have hSigma_pd : ∀ s k, (Sigma s k).PosDef := fun s _ ↦ by
    dsimp [Sigma]; split_ifs
    · exact Matrix.PosDef.one.smul (by norm_num)
    · exact Matrix.PosDef.one
  have hsum : ∀ s k, 0 < ∑ i, ∑ j, Z s k i j := fun _ k ↦ by
    fin_cases k <;> simp [Z, Z₀, clusterLiftedMatrix_apply, G, Fin.sum_univ_four]
  have hcov : ∀ k, (1 : Matrix (Fin 1) (Fin 1) ℝ) = covUpdateMatrix X (Z₀ k) := fun k ↦ by
    fin_cases k <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [covUpdateMatrix_apply, Z₀, clusterLiftedMatrix_apply, G, X, xVal,
        Fin.sum_univ_four] <;> norm_num
  let A : Matrix (Fin 4) (Fin 4) ℝ := (dataMatrix X)ᵀ * dataMatrix X
  let α : Fin 4 → ℝ := fun i ↦ if i = 0 ∨ i = 3 then 89 else 53
  let u : Fin 4 → ℝ := fun i ↦ if i = 0 then 340 else if i = 1 then 268 else 0
  let v : Fin 4 → ℝ := fun i ↦ if i = 2 then 268 else if i = 3 then 340 else 0
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    (608 : ℝ)⁻¹ • (Matrix.vecMulVec u v + Matrix.vecMulVec v u)
  let W : Matrix (Fin 4) (Fin 4) ℝ := (20 : ℝ) • 1 +
    (1 / 2 : ℝ) • (Matrix.vecMulVec α (fun _ ↦ 1) + Matrix.vecMulVec (fun _ ↦ 1) α) - A - B
  have hA_eq : ∀ i j : Fin 4, A i j = xVal i * xVal j := fun i j ↦ by
    simp [A, Matrix.mul_apply, Matrix.transpose_apply, dataMatrix_apply, X]
  have hW_herm : W.IsHermitian := by
    ext i j
    have hAji : A j i = A i j := by rw [hA_eq j i, hA_eq i j, mul_comm]
    simp only [W, B, Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hAji]
    by_cases hij : j = i
    · subst hij; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
  have hW_psd : W.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hW_herm fun y ↦ ?_
    have hquad : star y ⬝ᵥ (W *ᵥ y) = (299 / 38 : ℝ) * (y 0 - y 1) ^ 2 +
        (299 / 38 : ℝ) * (y 2 - y 3) ^ 2 +
        (43 / 38 : ℝ) * ((y 0 - y 1) + (y 2 - y 3)) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four, W, B, α, u, v,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, hA_eq, xVal, smul_eq_mul]
      norm_num; ring
    rw [hquad]; positivity
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
    have hu : ∀ t, 0 ≤ u t := fun t ↦ by fin_cases t <;> simp [u]
    have hv : ∀ t, 0 ≤ v t := fun t ↦ by fin_cases t <;> simp [v]
    simp only [B, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (hu i) (hv j)) (mul_nonneg (hv i) (hu j)))
  have hK_max : ∀ S, IsKMeansSDPFeasible 4 2 S → kmeansSDPObjective A S ≤ 324 := by
    intro S hS
    rcases (isKMeansSDPFeasible_iff 4 2 S).mp hS with ⟨hS_psd, hS_tr, hS_row, hS_nn⟩
    have htr_nonneg : 0 ≤ (W * S).trace := hW_psd.trace_mul_nonneg hS_psd
    have htr_eq : (W * S).trace = ∑ i, ∑ j, W i j * S i j := by
      rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji := congrFun (congrFun hW_herm i) j
      simp only [Matrix.conjTranspose_apply, star_trivial] at hji; rw [hji]
    have hS_sym : ∀ i j, S i j = S j i := fun i j ↦ by
      simpa [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hS_psd.isHermitian j) i
    have hrow_sum : ∀ i, ∑ j, S i j = 1 := fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrFun hS_row i
    have hcol_sum : ∀ j, ∑ i, S i j = 1 := fun j ↦ by
      simp_rw [hS_sym _ j]; exact hrow_sum j
    have hdiag_S : ∑ i : Fin 4, ∑ j : Fin 4, (if i = j then (20 : ℝ) else 0) * S i j = 40 := by
      have htr4 : S 0 0 + S 1 1 + S 2 2 + S 3 3 = 2 := by
        simpa [Matrix.trace, Fin.sum_univ_four] using hS_tr
      simp [Fin.sum_univ_four]; linarith
    have hα1 : ∑ i : Fin 4, ∑ j : Fin 4, α i * S i j = 284 := by
      have hr : ∑ i : Fin 4, ∑ j : Fin 4, α i * S i j = ∑ i : Fin 4, α i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hrow_sum i, mul_one]
      rw [hr]; simp [Fin.sum_univ_four, α]; norm_num
    have hα2 : ∑ i : Fin 4, ∑ j : Fin 4, α j * S i j = 284 := by
      have hc : ∑ i : Fin 4, ∑ j : Fin 4, α j * S i j = ∑ j : Fin 4, α j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hcol_sum j, mul_one]
      rw [hc]; simp [Fin.sum_univ_four, α]; norm_num
    have hWS : (W * S).trace = 40 + 284 - kmeansSDPObjective A S - ∑ i, ∑ j, B i j * S i j := by
      rw [htr_eq]
      calc ∑ i, ∑ j, W i j * S i j
          = ∑ i, ∑ j, ((if i = j then (20 : ℝ) else 0) * S i j +
              (1 / 2 : ℝ) * (α i * S i j) + (1 / 2 : ℝ) * (α j * S i j) -
              A i j * S i j - B i j * S i j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              simp only [W, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
                Matrix.vecMulVec_apply, smul_eq_mul, mul_one, one_mul]
              by_cases hij : i = j <;> simp [hij] <;> ring
        _ = (∑ i, ∑ j, (if i = j then (20 : ℝ) else 0) * S i j) +
              (∑ i, ∑ j, (1 / 2 : ℝ) * (α i * S i j)) +
              (∑ i, ∑ j, (1 / 2 : ℝ) * (α j * S i j)) -
              (∑ i, ∑ j, A i j * S i j) - (∑ i, ∑ j, B i j * S i j) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = 40 + 284 - kmeansSDPObjective A S - ∑ i, ∑ j, B i j * S i j := by
            have h12_1 : (∑ i : Fin 4, ∑ j : Fin 4, (1 / 2 : ℝ) * (α i * S i j)) = 142 := by
              have heq : (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, α i * S i j =
                  ∑ i : Fin 4, ∑ j : Fin 4, (1 / 2 : ℝ) * (α i * S i j) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
              rw [← heq, hα1]; norm_num
            have h12_2 : (∑ i : Fin 4, ∑ j : Fin 4, (1 / 2 : ℝ) * (α j * S i j)) = 142 := by
              have heq : (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, α j * S i j =
                  ∑ i : Fin 4, ∑ j : Fin 4, (1 / 2 : ℝ) * (α j * S i j) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
              rw [← heq, hα2]; norm_num
            rw [hdiag_S, h12_1, h12_2, kmeansSDPObjective_apply]; ring
    have hBS : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, B i j * S i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nn i j) (hS_nn i j)
    linarith
  have hK_sum : kmeansSDPObjective A (∑ k : Fin 2, Z₀ k) = 324 := by
    simp [kmeansSDPObjective_apply, hA_eq, Z₀, clusterLiftedMatrix_apply, G, xVal,
      Fin.sum_univ_four]
    norm_num
  have htrace : IsILASDPTrace X Z Sigma := by
    refine ⟨hZ₀, fun s ↦ ⟨hZ₀, fun Z' hZ' ↦ ?_, fun k ↦ by simp [Sigma, Z, hcov k]⟩⟩
    have hle : kmeansSDPObjective A (∑ k, Z' k) ≤ kmeansSDPObjective A (∑ k, Z₀ k) :=
      hK_sum.symm ▸ hK_max _ (isKMeansSDPFeasible_sum_of_isLASDPFeasible hZ')
    by_cases hs : s = 0
    · have hσ : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hcov_eq : (fun _ : Fin 2 ↦ laSimMatrix (Sigma s 0) X) =
          fun _ ↦ laSimMatrix ((√2) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) X := by
        ext _ i j; simp [Sigma, hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hSigma_const : (fun k : Fin 2 ↦ laSimMatrix (Sigma s k) X) =
          fun _ ↦ laSimMatrix (Sigma s 0) X := by ext k i j; simp [Sigma, hs]
      rw [hSigma_const, hcov_eq, lasdpObjective_isotropic_eq_trace hσ X hZ',
        lasdpObjective_isotropic_eq_trace hσ X hZ₀]
      have hle' := mul_le_mul_of_nonneg_left hle (sq_nonneg (√2 : ℝ)⁻¹)
      dsimp [A, Z] at hle' ⊢; linarith
    · have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
      have hcov_eq : (fun _ : Fin 2 ↦ laSimMatrix (Sigma s 0) X) =
          fun _ ↦ laSimMatrix ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) X := by
        ext _ i j; simp [Sigma, hs]
      have hSigma_const : (fun k : Fin 2 ↦ laSimMatrix (Sigma s k) X) =
          fun _ ↦ laSimMatrix (Sigma s 0) X := by ext k i j; simp [Sigma, hs]
      rw [hSigma_const, hcov_eq, lasdpObjective_isotropic_eq_trace hσ X hZ',
        lasdpObjective_isotropic_eq_trace hσ X hZ₀]
      have hle' := mul_le_mul_of_nonneg_left hle (sq_nonneg (1 : ℝ)⁻¹)
      dsimp [A, Z] at hle' ⊢; linarith
  refine ⟨1, 4, 2, X, Z, Sigma, htrace, hSigma_pd, hsum, ?_⟩
  rw [ilaspObjective_apply, ilaspObjective_apply, lasdpObjective_apply, lasdpObjective_apply]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
  · simpa [Z, Sigma, hcov k] using kmeansSDPObjective_laSimMatrix_le_covUpdate X
      (hsum 0 k) (hcov k ▸ Matrix.PosDef.one) (hSigma_pd 0 k)
  · have hlt0 := kmeansSDPObjective_laSimMatrix_lt_covUpdate X
      (hsum 0 0) (hcov 0 ▸ Matrix.PosDef.one) (hSigma_pd 0 0) fun heq ↦ by
        have h1 : (Sigma 0 0) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
          rw [heq, hcov 0]
        simp [Sigma] at h1
    simpa [Z, Sigma, hcov 0] using hlt0

end Witnesses

end Papers.arxiv_2209_15097
