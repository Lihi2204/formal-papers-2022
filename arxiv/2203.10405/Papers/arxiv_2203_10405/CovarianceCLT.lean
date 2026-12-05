module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10405.MatrixTestDefs
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ConditionalExpectation

/-!
# Positive Semidefiniteness and Strong Consistency of Empirical Matrices (`arXiv:2203.10405v1`)

This module formalizes the positive-semidefiniteness and strong-law consistency foundations for
Section 2 (`testing.tex:111-268`) of Andrey Sarantsev, *"IID Time Series Testing"*
(`arXiv:2203.10405v1`):

1. **Positive Semidefiniteness of Theoretical and Limiting Matrices**:
   * `posSemidef_theoreticalCovMatrix`, `posSemidef_kronecker`, `posSemidef_limitingCovMatrix`,
     `posSemidef_one_kronecker_limitingCovMatrix`, `posSemidef_theoreticalCorrMatrix`,
     `posSemidef_limitingCorrMatrix`, and `posSemidef_one_kronecker_limitingCorrMatrix`.
2. **Strong-Law Consistency of Empirical Moments and Zero-Lag Matrices**:
   * `tendsto_empiricalMean_ae`, `tendsto_empiricalCrossCov_zero_ae`, `tendsto_empiricalVar_ae`,
     `tendsto_empiricalStdDev_ae`, `tendsto_empiricalZeroLagCovMatrix_ae`,
     `tendsto_empiricalCrossCorr_zero_ae`, and `tendsto_empiricalZeroLagCorrMatrix_ae`.

The main empirical covariance and correlation CLTs (Theorem 1, Theorem 2, and Lemma 3) are
proved in `Papers.arxiv_2203_10405.MainCLTs`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal Kronecker MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2203_10405

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Positive Semidefiniteness of Theoretical and Limiting Matrices -/

section PosSemidef

/-- The theoretical covariance matrix $\mathcal{Q} = (Q(f_i, f_j))_{i, j}$ is symmetric positive
semidefinite (`testing.tex:206`). -/
theorem posSemidef_theoreticalCovMatrix [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) :
    (theoreticalCovMatrix X P f).PosSemidef := by
  have hherm : (theoreticalCovMatrix X P f).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_theoreticalCovMatrix X P f
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hmem (i : Fin m) : MemLp (fun ω ↦ x i * f i (X 0 ω)) 2 P :=
    (hf.memLp_two_time hX i 0).const_mul (x i)
  have hvar : Var[fun ω ↦ ∑ i : Fin m, x i * f i (X 0 ω); P] =
      star x ⬝ᵥ (theoreticalCovMatrix X P f *ᵥ x) := by
    rw [ProbabilityTheory.variance_fun_sum hmem]
    simp only [star_trivial, dotProduct, Matrix.mulVec, theoreticalCovMatrix_apply,
      theoreticalCov_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right]
    ring
  rw [← hvar]
  exact ProbabilityTheory.variance_nonneg _ P

/-- The Kronecker product $A \otimes B$ of two real positive semidefinite matrices $A$ and $B$ is
positive semidefinite (`testing.tex:205-208`). -/
theorem posSemidef_kronecker {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  open scoped Matrix.Norms.L2Operator in
  have hSA : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSB : (CFC.sqrt B).PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hsqA : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hsqB : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hfac : (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ * (CFC.sqrt A ⊗ₖ CFC.sqrt B) = A ⊗ₖ B := by
    rw [Matrix.conjTranspose_kronecker, hSA.isHermitian.eq, hSB.isHermitian.eq,
      ← Matrix.mul_kronecker_mul, hsqA, hsqB]
  rw [← hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt A ⊗ₖ CFC.sqrt B)

/-- The limiting covariance matrix $\mathbf{Q} = \mathcal{Q} \otimes \mathcal{Q}$ in Theorem 1 is
positive semidefinite (`testing.tex:155, 206`). -/
theorem posSemidef_limitingCovMatrix [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) :
    (limitingCovMatrix X P f).PosSemidef := by
  rw [limitingCovMatrix_eq_kronecker]
  exact posSemidef_kronecker (posSemidef_theoreticalCovMatrix hX hf)
    (posSemidef_theoreticalCovMatrix hX hf)

/-- The $K$-lag block-diagonal limiting covariance matrix $I_K \otimes \mathbf{Q}$ in Theorem 1 is
positive semidefinite (`testing.tex:150`). -/
theorem posSemidef_one_kronecker_limitingCovMatrix [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m K : ℕ} {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P)
    (hf : HasFiniteFourthMoments X P f) :
    ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f).PosSemidef := by
  exact posSemidef_kronecker Matrix.PosSemidef.one (posSemidef_limitingCovMatrix hX hf)

/-- The theoretical correlation matrix $\mathcal{C} = (C(f_i, f_j))_{i, j}$ is symmetric positive
semidefinite (`testing.tex:206`). -/
theorem posSemidef_theoreticalCorrMatrix [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) :
    (theoreticalCorrMatrix X P f).PosSemidef := by
  let D : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun i ↦ (theoreticalStdDev X P (f i))⁻¹
  have hfac : theoreticalCorrMatrix X P f = D * theoreticalCovMatrix X P f * Dᴴ := by
    ext i j
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
    simp only [D, theoreticalCorrMatrix_apply, theoreticalCorr_def,
      Matrix.mul_diagonal, Matrix.diagonal_mul, theoreticalCovMatrix_apply]
    ring
  rw [hfac]
  exact (posSemidef_theoreticalCovMatrix hX hf).mul_mul_conjTranspose_same D

/-- The limiting correlation matrix $\mathbf{C} = \mathcal{C} \otimes \mathcal{C}$ in Theorem 2 is
positive semidefinite (`testing.tex:186, 206`). -/
theorem posSemidef_limitingCorrMatrix [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) :
    (limitingCorrMatrix X P f).PosSemidef := by
  rw [limitingCorrMatrix_eq_kronecker]
  exact posSemidef_kronecker (posSemidef_theoreticalCorrMatrix hX hf)
    (posSemidef_theoreticalCorrMatrix hX hf)

/-- The $K$-lag block-diagonal limiting correlation matrix $I_K \otimes \mathbf{C}$ in Theorem 2 is
positive semidefinite (`testing.tex:181`). -/
theorem posSemidef_one_kronecker_limitingCorrMatrix [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m K : ℕ} {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P)
    (hf : HasFiniteFourthMoments X P f) :
    ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCorrMatrix X P f).PosSemidef := by
  exact posSemidef_kronecker Matrix.PosSemidef.one (posSemidef_limitingCorrMatrix hX hf)

end PosSemidef

/-! ### 2. Strong-Law Consistency of Empirical Moments and Zero-Lag Matrices -/

section StrongLawConsistency

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (g : ℕ → E) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, g k = ∑ k ∈ Finset.range N, g (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma tendsto_inv_mul_sum_Icc_comp_ae {X : ℕ → Ω → ℝ}
    (hX : IsIIDTimeSeries X P) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, g (X k ω))
      atTop (𝓝 (∫ ω', g (X 0 ω') ∂P)) := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ g (X (k + 1) ω)
  have hZ0_ident : IdentDistrib (Z 0) (fun ω ↦ g (X 0 ω)) P P :=
    (hX.identDistrib 1).comp hg_meas
  have hZ_int : Integrable (Z 0) P := hZ0_ident.integrable_iff.mpr hg_int
  have hZ_indep : Pairwise (fun i j ↦ IndepFun (Z i) (Z j) P) := fun i j hij ↦ by
    simpa only [Function.comp_def, Z] using
      (hX.indepFun (by omega : i + 1 ≠ j + 1)).comp hg_meas hg_meas
  have hZ_ident (k : ℕ) : IdentDistrib (Z k) (Z 0) P P :=
    (hX.identDistrib_pair (k + 1) 1).comp hg_meas
  filter_upwards [ProbabilityTheory.strong_law_ae_real Z hZ_int hZ_indep hZ_ident] with ω hω
  rw [hZ0_ident.integral_eq] at hω
  refine hω.congr fun N ↦ ?_
  rw [sum_Icc_one_eq_sum_range_succ (fun k ↦ g (X k ω)) N, div_eq_inv_mul]

/-- Strong Law of Large Numbers for empirical means: $\hat{m}_N(f_i) \to m(f_i)$ almost surely
as $N \to \infty$ (`testing.tex:117`). -/
theorem tendsto_empiricalMean_ae [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ empiricalMean X (f i) N ω)
      atTop (𝓝 (theoreticalMean X P (f i))) := by
  simp only [empiricalMean_apply, theoreticalMean_apply]
  exact tendsto_inv_mul_sum_Icc_comp_ae hX (hf.measurable i) (hf.integrable_time hX i 0)

omit [MeasurableSpace Ω] in
private lemma empiricalCrossCov_zero_eq_of_pos (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    empiricalCrossCov X f g N 0 ω =
      (N : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 N, f (X k ω) * g (X k ω)) -
        empiricalMean X f N ω * empiricalMean X g N ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hsum : ∑ k ∈ Finset.Icc 1 N,
      (f (X k ω) - empiricalMean X f N ω) * (g (X k ω) - empiricalMean X g N ω) =
      (∑ k ∈ Finset.Icc 1 N, f (X k ω) * g (X k ω)) -
        empiricalMean X g N ω * (∑ k ∈ Finset.Icc 1 N, f (X k ω)) -
        empiricalMean X f N ω * (∑ k ∈ Finset.Icc 1 N, g (X k ω)) +
        (N : ℝ) * (empiricalMean X f N ω * empiricalMean X g N ω) := by
    have h1 : ∀ k ∈ Finset.Icc 1 N,
        (f (X k ω) - empiricalMean X f N ω) * (g (X k ω) - empiricalMean X g N ω) =
          f (X k ω) * g (X k ω) - empiricalMean X g N ω * f (X k ω) -
            empiricalMean X f N ω * g (X k ω) +
            empiricalMean X f N ω * empiricalMean X g N ω := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hcard]
  have hmf : (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (X k ω) = empiricalMean X f N ω :=
    (empiricalMean_apply X f N ω).symm
  have hmg : (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, g (X k ω) = empiricalMean X g N ω :=
    (empiricalMean_apply X g N ω).symm
  rw [empiricalCrossCov_apply, Nat.sub_zero, Nat.cast_zero, sub_zero]
  simp only [add_zero]
  rw [hsum]
  calc (N : ℝ)⁻¹ * ((∑ k ∈ Finset.Icc 1 N, f (X k ω) * g (X k ω)) -
          empiricalMean X g N ω * (∑ k ∈ Finset.Icc 1 N, f (X k ω)) -
          empiricalMean X f N ω * (∑ k ∈ Finset.Icc 1 N, g (X k ω)) +
          (N : ℝ) * (empiricalMean X f N ω * empiricalMean X g N ω))
      = (N : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 N, f (X k ω) * g (X k ω)) -
          empiricalMean X g N ω * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (X k ω)) -
          empiricalMean X f N ω * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, g (X k ω)) +
          ((N : ℝ)⁻¹ * (N : ℝ)) * (empiricalMean X f N ω * empiricalMean X g N ω) := by ring
    _ = (N : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 N, f (X k ω) * g (X k ω)) -
          empiricalMean X f N ω * empiricalMean X g N ω := by
        rw [hmf, hmg, inv_mul_cancel₀ hN0]; ring

/-- Strong Law of Large Numbers for zero-lag empirical cross-covariances:
$\hat{\gamma}_{N, 0}(f_i, f_j) \to Q(f_i, f_j)$ almost surely as $N \to \infty$
(`testing.tex:133-135`). -/
theorem tendsto_empiricalCrossCov_zero_ae [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ empiricalCrossCov X (f i) (f j) N 0 ω)
      atTop (𝓝 (theoreticalCov X P (f i) (f j))) := by
  have hprod_int : Integrable (fun ω ↦ f i (X 0 ω) * f j (X 0 ω)) P :=
    (hf.memLp_two_time hX i 0).integrable_mul (hf.memLp_two_time hX j 0)
  have hprod_slln := tendsto_inv_mul_sum_Icc_comp_ae hX
    ((hf.measurable i).mul (hf.measurable j)) hprod_int
  filter_upwards [hprod_slln, tendsto_empiricalMean_ae hX hf i,
    tendsto_empiricalMean_ae hX hf j] with ω hprod hmi hmj
  have hcov_eq : theoreticalCov X P (f i) (f j) =
      (∫ ω', f i (X 0 ω') * f j (X 0 ω') ∂P) -
        theoreticalMean X P (f i) * theoreticalMean X P (f j) := by
    rw [theoreticalCov_def, theoreticalMean_def, theoreticalMean_def]
    exact ProbabilityTheory.covariance_eq_sub (hf.memLp_two_time hX i 0) (hf.memLp_two_time hX j 0)
  rw [hcov_eq]
  refine (hprod.sub (hmi.mul hmj)).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  exact (empiricalCrossCov_zero_eq_of_pos X (f i) (f j) hN ω).symm

/-- Strong Law of Large Numbers for empirical variances:
$\hat{s}_N^2(f_i) \to Q(f_i)$ almost surely as $N \to \infty$ (`testing.tex:119, 191`). -/
theorem tendsto_empiricalVar_ae [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ empiricalVar X (f i) N ω)
      atTop (𝓝 (theoreticalVar X P (f i))) := by
  filter_upwards [tendsto_empiricalCrossCov_zero_ae hX hf i i] with ω hω
  rw [← theoreticalCov_self (hf.memLp_two_time hX i 0).aemeasurable]
  exact hω.congr fun N ↦ empiricalCrossCov_zero_self X (f i) N ω

/-- Strong Law of Large Numbers for empirical standard deviations:
$\hat{s}_N(f_i) \to s(f_i)$ almost surely as $N \to \infty$ (`testing.tex:119, 191`). -/
theorem tendsto_empiricalStdDev_ae [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ empiricalStdDev X (f i) N ω)
      atTop (𝓝 (theoreticalStdDev X P (f i))) := by
  filter_upwards [tendsto_empiricalVar_ae hX hf i] with ω hω
  rw [theoreticalStdDev_def]
  simpa only [Function.comp_def, empiricalStdDev_apply] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hω

/-- Strong Law of Large Numbers for the empirical zero-lag covariance matrix:
$\hat{\mathcal{Q}}_N \to \mathcal{Q}$ almost surely as $N \to \infty$ (`testing.tex:247`). -/
theorem tendsto_empiricalZeroLagCovMatrix_ae [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ empiricalZeroLagCovMatrix X f N ω)
      atTop (𝓝 (theoreticalCovMatrix X P f)) := by
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin m,
      Tendsto (fun N ↦ empiricalCrossCov X (f i) (f j) N 0 ω)
        atTop (𝓝 (theoreticalCov X P (f i) (f j))) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ tendsto_empiricalCrossCov_zero_ae hX hf i j
  filter_upwards [hall] with ω hω
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa only [empiricalZeroLagCovMatrix_apply, theoreticalCovMatrix_apply] using hω i j

/-- Strong Law of Large Numbers for zero-lag empirical cross-correlations:
$\hat{\rho}_{N, 0}(f_i, f_j) \to C(f_i, f_j)$ almost surely as $N \to \infty$ when
$Q(f_i) > 0$ for all $i$ (`testing.tex:133-135`). -/
theorem tendsto_empiricalCrossCorr_zero_ae [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hvar : ∀ i : Fin m, 0 < theoreticalVar X P (f i)) (i j : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ empiricalCrossCorr X (f i) (f j) N 0 ω)
      atTop (𝓝 (theoreticalCorr X P (f i) (f j))) := by
  have hsi_ne : theoreticalStdDev X P (f i) ≠ 0 := by
    rw [theoreticalStdDev_def]
    exact (Real.sqrt_pos.mpr (hvar i)).ne'
  have hsj_ne : theoreticalStdDev X P (f j) ≠ 0 := by
    rw [theoreticalStdDev_def]
    exact (Real.sqrt_pos.mpr (hvar j)).ne'
  have hdenom_ne : theoreticalStdDev X P (f i) * theoreticalStdDev X P (f j) ≠ 0 :=
    mul_ne_zero hsi_ne hsj_ne
  filter_upwards [tendsto_empiricalCrossCov_zero_ae hX hf i j,
    tendsto_empiricalStdDev_ae hX hf i, tendsto_empiricalStdDev_ae hX hf j] with ω hcov hsi hsj
  rw [theoreticalCorr_def]
  exact (hcov.div (hsi.mul hsj) hdenom_ne).congr fun N ↦
    (empiricalCrossCorr_apply X (f i) (f j) N 0 ω).symm

/-- Strong Law of Large Numbers for the empirical zero-lag correlation matrix:
$\hat{\mathcal{C}}_N \to \mathcal{C}$ almost surely as $N \to \infty$ when $Q(f_i) > 0$ for all
$i$ (`testing.tex:247`). -/
theorem tendsto_empiricalZeroLagCorrMatrix_ae [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hvar : ∀ i : Fin m, 0 < theoreticalVar X P (f i)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ empiricalZeroLagCorrMatrix X f N ω)
      atTop (𝓝 (theoreticalCorrMatrix X P f)) := by
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin m,
      Tendsto (fun N ↦ empiricalCrossCorr X (f i) (f j) N 0 ω)
        atTop (𝓝 (theoreticalCorr X P (f i) (f j))) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      tendsto_empiricalCrossCorr_zero_ae hX hf hvar i j
  filter_upwards [hall] with ω hω
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa only [empiricalZeroLagCorrMatrix_apply, theoreticalCorrMatrix_apply] using hω i j

end StrongLawConsistency

end Papers.arxiv_2203_10405
