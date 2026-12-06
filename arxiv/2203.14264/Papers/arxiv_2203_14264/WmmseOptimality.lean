module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2203_14264.ApertureFourier
public import Papers.arxiv_2203_14264.WmmseEquivalence
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section III-B & Section IV: WMMSE Sherman–Morrison–Woodbury Identity and Optimality

This module completes the WMMSE and CAP-MIMO optimality formalization for
Zijian Zhang and Linglong Dai, "Pattern-Division Multiplexing for Continuous-Aperture MIMO"
(`arXiv:2203.14264v1`), under standard Lean axioms:

1. **Matrix Sherman–Morrison–Woodbury inverse (`totalCovMatrix_inv_eq_sub_smul_outerProd`)**:
   Derives the closed-form inverse of `totalCovMatrix` in terms of `(interferenceNoiseCov)⁻¹`
   and `userSINR` using `Matrix.PosDef.inv_add_vecMulVec_self_star` from
   `PaperLib.LinearAlgebra.Matrix.Woodbury`.
2. **Probabilistic MSE derivation (`integral_norm_combiner_receivedSignal_sub_eq_userMSE`,
   `symbolNoiseMeasure`, `properComplexGaussian_userMSE_eq`)**:
   Proves Eq. (18) ($E_k = \mathbb{E}_{\mathbf{x},\mathbf{n}}[|\hat{x}_k - x_k|^2]$) for general
   second-order uncorrelated symbol/noise processes and instantiates it on a genuine product
   `TauCeti.Probability.properComplexGaussianMeasure` probability space.
3. **Continuous 2D planar aperture $\mathcal{P}_3$ sign-error refutation
   (`errata_p3_planarAperture2D_counterexample`)**:
   Instantiates the Eq. (21a) sign-convention counterexample on the genuine 2D planar Lebesgue
   aperture `(planarAperture2D 1 1, planarApertureMeasure 1 1)` and proves that no pattern family
   simultaneously satisfies `IsPatternSubproblemLiteralMax` and `IsPatternSubproblemOptimal`.
4. **Intended-domain global optimality witnesses on `planarAperture2D 1 1`**:
   Proves the sharp $K = 2$, $P_{\mathrm{T}} = 2$, $\sigma = 1$ sum-rate upper bound
   `sumRate_le_two_of_isPowerFeasible`, attainment by two orthogonal planar Fourier modes, and
   non-vacuity of `IsOriginalSumRateOptimal`, `IsWmmseOptimal`, and `IsPatternSubproblemOptimal`
   on `(planarAperture2D 1 1, planarApertureMeasure 1 1)`.

## Source correspondence

- Section III-B, Eq. (18): `integral_norm_combiner_receivedSignal_sub_eq_userMSE`,
  `symbolNoiseMeasure`, `properComplexGaussian_userMSE_eq`.
- Section III-B.2, Eq. (20): `totalCovMatrix_inv_eq_sub_smul_outerProd`.
- Section III-B.3, Eqs. (21a)–(21b): `errata_p3_planarAperture2D_counterexample`,
  `exists_patternSubproblemOptimal_planarAperture2D`.
- Section II-B, Eqs. (8a)–(8b) & Section III-B, Eqs. (17a)–(17b):
  `sumRate_le_two_of_isPowerFeasible`, `exists_originalSumRateOptimal_planarAperture2D`,
  `exists_wmmseOptimal_planarAperture2D`.

## Formalization Notes

- Section III-B.3, Eq. (21a):
  `errata_p3_planarAperture2D_counterexample` establishes on the continuous 2D planar Lebesgue
  aperture `(planarAperture2D 1 1, planarApertureMeasure 1 1)` both the concrete inequalities
  between $\bm{\theta}^+$ and $\bm{\theta}^-$ and the non-existence of any pattern simultaneously
  solving literal Eq. (21a) maximization and minimizing $\sum_k \rho_k g_k(\bm{\theta})$.
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix ProbabilityTheory
open scoped ComplexOrder InnerProductSpace

/-! ### 1. Matrix Sherman–Morrison–Woodbury Identity for `totalCovMatrix` -/

/-- Exact rank-one Sherman–Morrison–Woodbury inverse of the total received covariance matrix
$\mathbf{C}_k = \mathbf{J}_k + \bm{\alpha}_k\bm{\alpha}_k^{\mathrm{H}}$:
$\mathbf{C}_k^{-1} = \mathbf{J}_k^{-1} - (1 + \mathrm{SINR}_k)^{-1}
(\mathbf{J}_k^{-1}\bm{\alpha}_k)(\mathbf{J}_k^{-1}\bm{\alpha}_k)^{\mathrm{H}}$ for
$\sigma \neq 0$. -/
theorem totalCovMatrix_inv_eq_sub_smul_outerProd {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) :
    (totalCovMatrix μ S_T G θ σ k)⁻¹ =
      (interferenceNoiseCov μ S_T G θ σ k)⁻¹ -
        ((1 + userSINR μ S_T G θ σ k : ℝ) : ℂ)⁻¹ •
          outerProd
            (matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k))
            (matVecMul (interferenceNoiseCov μ S_T G θ σ k)⁻¹ (alphaVec μ S_T G θ k)) := by
  let J := interferenceNoiseCov μ S_T G θ σ k
  let α := alphaVec μ S_T G θ k
  have hJ : J.PosDef := posDef_interferenceNoiseCov μ S_T G θ hσ k
  have hJH : J⁻¹.IsHermitian := isHermitian_inv_interferenceNoiseCov μ S_T G θ σ k
  rw [totalCovMatrix_eq_interferenceNoiseCov_add, outerProd_def]
  change (J + Matrix.vecMulVec α.ofLp (star α.ofLp))⁻¹ = _
  rw [hJ.inv_add_vecMulVec_self_star α.ofLp]
  have hdot :
      (1 : ℂ) + star α.ofLp ⬝ᵥ (J⁻¹ *ᵥ α.ofLp) =
        ((1 + userSINR μ S_T G θ σ k : ℝ) : ℂ) := by
    rw [← inner_matVecMul_eq_dotProduct, inner_inv_interferenceNoiseCov_self_eq_userSINR]
    push_cast
    rfl
  have hvec :
      Matrix.vecMulVec (J⁻¹ *ᵥ α.ofLp) (star α.ofLp ᵥ* J⁻¹) =
        outerProd (matVecMul J⁻¹ α) (matVecMul J⁻¹ α) := by
    rw [outerProd_def]
    have hrow : star α.ofLp ᵥ* J⁻¹ = star (matVecMul J⁻¹ α).ofLp := by
      ext j
      simp only [vecMul, dotProduct, Pi.star_apply, matVecMul_apply, mulVec, star_sum,
        star_mul']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : J⁻¹ i j = star (J⁻¹ j i) := by
        have h := congrFun (congrFun hJH.eq i) j
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hij, mul_comm]
    rw [hrow, matVecMul_def]
  rw [hdot, hvec]

/-! ### 2. Probabilistic Derivation of `userMSE` (Section III-B, Eq. (18)) -/

private theorem integrable_sum_mul_conj_left {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (a : ι₁ → ℂ) (b : ι₂ → ℂ) (u : Ω → ι₁ → ℂ) (v : Ω → ι₂ → ℂ)
    (huv : ∀ i j, Integrable (fun ω ↦ u ω i * star (v ω j)) P) :
    Integrable
      (fun ω ↦ (∑ i ∈ s₁, a i * u ω i) * star (∑ j ∈ s₂, b j * v ω j)) P := by
  have heq :
      (fun ω ↦ (∑ i ∈ s₁, a i * u ω i) * star (∑ j ∈ s₂, b j * v ω j)) =
        fun ω ↦ ∑ i ∈ s₁, ∑ j ∈ s₂, (a i * star (b j)) * (u ω i * star (v ω j)) := by
    ext ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul']
    ring
  rw [heq]
  refine integrable_finsetSum s₁ fun i _ ↦ integrable_finsetSum s₂ fun j _ ↦ ?_
  exact (huv i j).const_mul (a i * star (b j))

private theorem integral_sum_mul_conj_left {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (a : ι₁ → ℂ) (b : ι₂ → ℂ) (u : Ω → ι₁ → ℂ) (v : Ω → ι₂ → ℂ)
    (huv : ∀ i j, Integrable (fun ω ↦ u ω i * star (v ω j)) P) :
    (∫ ω, (∑ i ∈ s₁, a i * u ω i) * star (∑ j ∈ s₂, b j * v ω j) ∂P) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, (a i * star (b j)) * ∫ ω, u ω i * star (v ω j) ∂P := by
  have heq :
      (fun ω ↦ (∑ i ∈ s₁, a i * u ω i) * star (∑ j ∈ s₂, b j * v ω j)) =
        fun ω ↦ ∑ i ∈ s₁, ∑ j ∈ s₂, (a i * star (b j)) * (u ω i * star (v ω j)) := by
    ext ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul']
    ring
  rw [heq, MeasureTheory.integral_finsetSum s₁ fun i _ ↦
    integrable_finsetSum s₂ fun j _ ↦ (huv i j).const_mul (a i * star (b j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum s₂ fun j _ ↦ (huv i j).const_mul (a i * star (b j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact MeasureTheory.integral_const_mul (a i * star (b j)) (fun ω ↦ u ω i * star (v ω j))

/-- General second-order probabilistic derivation of `userMSE` (Section III-B, Eq. (18)):
for any uncorrelated unit-variance symbols $\mathbf{x}$ and zero-cross-covariance additive noise
$\mathbf{n}_k$ with covariance $\sigma^2 \mathbf{I}_3$, the expected squared decoding error
$\mathbb{E}[|\langle \bm{\psi}_k, \mathbf{y}_k \rangle_{\mathbb{C}} - x_k|^2]$ equals
`userMSE`. -/
theorem integral_norm_combiner_receivedSignal_sub_eq_userMSE {K : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K)
    (hInt : ∀ j : Fin K, IntegrableOn (fun s ↦ matVecMul (G k s) (θ j s)) S_T μ)
    (x : Ω → Fin K → ℂ) (n : Ω → Fin K → EuclideanSpace ℂ (Fin 3))
    (hx_mem : ∀ j : Fin K, MemLp (fun ω ↦ x ω j) 2 P)
    (hn_mem : ∀ i : Fin 3, MemLp (fun ω ↦ n ω k i) 2 P)
    (hx_cov : ∀ i j : Fin K, ∫ ω, x ω i * star (x ω j) ∂P = if i = j then 1 else 0)
    (hn_cov : ∀ i l : Fin 3,
      ∫ ω, n ω k i * star (n ω k l) ∂P = if i = l then (σ ^ 2 : ℂ) else 0)
    (hxn : ∀ (j : Fin K) (i : Fin 3), ∫ ω, x ω j * star (n ω k i) ∂P = 0) :
    ∫ ω, ‖⟪ψ k, receivedSignal μ S_T G θ (x ω) (n ω) k⟫_ℂ - x ω k‖ ^ 2 ∂P =
      userMSE μ S_T G θ σ ψ k := by
  let g : Fin K → EuclideanSpace ℂ (Fin 3) := fun j ↦ channelGainVec μ S_T (G k) (θ j)
  let c : Fin K → ℂ := fun j ↦ if j = k then ⟪ψ k, g k⟫_ℂ - 1 else ⟪ψ k, g j⟫_ℂ
  let d : Fin 3 → ℂ := fun i ↦ star (ψ k i)
  let A : Ω → ℂ := fun ω ↦ ∑ j : Fin K, c j * x ω j
  let B : Ω → ℂ := fun ω ↦ ∑ i : Fin 3, d i * n ω k i
  have herr : ∀ ω : Ω,
      ⟪ψ k, receivedSignal μ S_T G θ (x ω) (n ω) k⟫_ℂ - x ω k = A ω + B ω := by
    intro ω
    rw [receivedSignal_eq_desired_add_interference_add_noise μ S_T G θ (x ω) (n ω) k hInt,
      desiredSignal_def, interferenceSignal_def]
    change ⟪ψ k, x ω k • g k + (∑ j ∈ Finset.univ.erase k, x ω j • g j) + n ω k⟫_ℂ - x ω k = _
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ x ω j • g j) (Finset.mem_univ k),
      inner_add_right, inner_sum]
    have h1 :
        (∑ j : Fin K, ⟪ψ k, x ω j • g j⟫_ℂ) - x ω k = A ω := by
      dsimp only [A]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ⟪ψ k, x ω j • g j⟫_ℂ) (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ c j * x ω j) (Finset.mem_univ k)]
      have hterm :
          ∑ j ∈ Finset.univ.erase k, ⟪ψ k, x ω j • g j⟫_ℂ =
            ∑ j ∈ Finset.univ.erase k, c j * x ω j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        rw [inner_smul_right, mul_comm]
        simp [c, hjk]
      rw [hterm, inner_smul_right]
      simp only [c, ↓reduceIte]
      ring
    have h2 : ⟪ψ k, n ω k⟫_ℂ = B ω := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply]
      simp only [d]
      ring
    rw [← h1, ← h2]
    ring
  have hxx_int : ∀ i j : Fin K, Integrable (fun ω ↦ x ω i * star (x ω j)) P :=
    fun i j ↦ (hx_mem i).integrable_mul (hx_mem j).star
  have hnn_int : ∀ i l : Fin 3, Integrable (fun ω ↦ n ω k i * star (n ω k l)) P :=
    fun i l ↦ (hn_mem i).integrable_mul (hn_mem l).star
  have hxn_int : ∀ (j : Fin K) (i : Fin 3),
      Integrable (fun ω ↦ x ω j * star (n ω k i)) P :=
    fun j i ↦ (hx_mem j).integrable_mul (hn_mem i).star
  have hnx_int : ∀ (i : Fin 3) (j : Fin K),
      Integrable (fun ω ↦ n ω k i * star (x ω j)) P :=
    fun i j ↦ (hn_mem i).integrable_mul (hx_mem j).star
  have hAA_int : Integrable (fun ω ↦ A ω * star (A ω)) P :=
    integrable_sum_mul_conj_left Finset.univ Finset.univ c c x x hxx_int
  have hAB_int : Integrable (fun ω ↦ A ω * star (B ω)) P :=
    integrable_sum_mul_conj_left Finset.univ Finset.univ c d x (fun ω ↦ n ω k) hxn_int
  have hBA_int : Integrable (fun ω ↦ B ω * star (A ω)) P :=
    integrable_sum_mul_conj_left Finset.univ Finset.univ d c (fun ω ↦ n ω k) x hnx_int
  have hBB_int : Integrable (fun ω ↦ B ω * star (B ω)) P :=
    integrable_sum_mul_conj_left Finset.univ Finset.univ d d (fun ω ↦ n ω k) (fun ω ↦ n ω k)
      hnn_int
  have hsum_int :
      Integrable (fun ω ↦ (A ω + B ω) * star (A ω + B ω)) P := by
    have heq :
        (fun ω ↦ (A ω + B ω) * star (A ω + B ω)) =
          fun ω ↦
            (A ω * star (A ω) + A ω * star (B ω)) + (B ω * star (A ω) + B ω * star (B ω)) := by
      ext ω
      simp only [star_add]
      ring
    rw [heq]
    exact (hAA_int.add hAB_int).add (hBA_int.add hBB_int)
  have hAA_val :
      (∫ ω, A ω * star (A ω) ∂P) = ∑ j : Fin K, c j * star (c j) := by
    rw [integral_sum_mul_conj_left Finset.univ Finset.univ c c x x hxx_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hx_cov, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hAB_val : (∫ ω, A ω * star (B ω) ∂P) = 0 := by
    rw [integral_sum_mul_conj_left Finset.univ Finset.univ c d x (fun ω ↦ n ω k) hxn_int]
    simp only [hxn, mul_zero, Finset.sum_const_zero]
  have hnx_zero : ∀ (i : Fin 3) (j : Fin K), ∫ ω, n ω k i * star (x ω j) ∂P = 0 := by
    intro i j
    have heq : (fun ω ↦ n ω k i * star (x ω j)) =
        fun ω ↦ starRingEnd ℂ (x ω j * star (n ω k i)) := by
      ext ω
      simp [mul_comm]
    rw [heq, integral_conj, hxn j i, map_zero]
  have hBA_val : (∫ ω, B ω * star (A ω) ∂P) = 0 := by
    rw [integral_sum_mul_conj_left Finset.univ Finset.univ d c (fun ω ↦ n ω k) x hnx_int]
    simp only [hnx_zero, mul_zero, Finset.sum_const_zero]
  have hBB_val :
      (∫ ω, B ω * star (B ω) ∂P) = (∑ i : Fin 3, d i * star (d i)) * (σ ^ 2 : ℂ) := by
    rw [integral_sum_mul_conj_left Finset.univ Finset.univ d d (fun ω ↦ n ω k) (fun ω ↦ n ω k)
      hnn_int]
    simp only [hn_cov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_mul]
  have htot_val :
      (∫ ω, (A ω + B ω) * star (A ω + B ω) ∂P) =
        (∑ j : Fin K, c j * star (c j)) + (∑ i : Fin 3, d i * star (d i)) * (σ ^ 2 : ℂ) := by
    have heq :
        (fun ω ↦ (A ω + B ω) * star (A ω + B ω)) =
          fun ω ↦
            (A ω * star (A ω) + A ω * star (B ω)) + (B ω * star (A ω) + B ω * star (B ω)) := by
      ext ω
      simp only [star_add]
      ring
    have h12 : Integrable (fun ω ↦ A ω * star (A ω) + A ω * star (B ω)) P :=
      hAA_int.add hAB_int
    have h34 : Integrable (fun ω ↦ B ω * star (A ω) + B ω * star (B ω)) P :=
      hBA_int.add hBB_int
    rw [heq, integral_add h12 h34, integral_add hAA_int hAB_int, integral_add hBA_int hBB_int,
      hAA_val, hAB_val, hBA_val, hBB_val, add_zero, zero_add]
  have hre_int :
      (∫ ω, ‖A ω + B ω‖ ^ 2 ∂P) =
        ((∫ ω, (A ω + B ω) * star (A ω + B ω) ∂P)).re := by
    have hnorm : (fun ω ↦ ‖A ω + B ω‖ ^ 2) =
        fun ω ↦ Complex.reCLM ((A ω + B ω) * star (A ω + B ω)) := by
      ext ω
      rw [Complex.reCLM_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hnorm, Complex.reCLM.integral_comp_comm hsum_int, Complex.reCLM_apply]
  have hfin_eq :
      (∑ j : Fin K, c j * star (c j)).re +
          ((∑ i : Fin 3, d i * star (d i)) * (σ ^ 2 : ℂ)).re =
        userMSE μ S_T G θ σ ψ k := by
    rw [Complex.re_sum]
    have hc_sum :
        (∑ j : Fin K, (c j * star (c j)).re) =
          ‖(1 : ℂ) - ⟪ψ k, g k⟫_ℂ‖ ^ 2 +
            ∑ j ∈ Finset.univ.erase k, ‖⟪ψ k, g j⟫_ℂ‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (c j * star (c j)).re) (Finset.mem_univ k)]
      congr 1
      · simp only [c, ↓reduceIte, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq, norm_sub_rev]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        dsimp only [c]
        rw [ite_eq_right hjk, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
    have hd_sum :
        ((∑ i : Fin 3, d i * star (d i)) * (σ ^ 2 : ℂ)).re = σ ^ 2 * ‖ψ k‖ ^ 2 := by
      have hcast :
          (∑ i : Fin 3, d i * star (d i)) = ((∑ i : Fin 3, ‖ψ k i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [d, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_conj]
      rw [hcast, ← EuclideanSpace.norm_sq_eq (ψ k), ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_comm]
    rw [hc_sum, hd_sum, userMSE_def]
  have hcongr :
      (∫ ω, ‖⟪ψ k, receivedSignal μ S_T G θ (x ω) (n ω) k⟫_ℂ - x ω k‖ ^ 2 ∂P) =
        ∫ ω, ‖A ω + B ω‖ ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [herr ω])
  rw [hcongr, hre_int, htot_val, Complex.add_re, hfin_eq]

/-- Joint product probability measure for independent standard proper complex Gaussian transmit
symbols $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ and independent proper complex
Gaussian additive noise vectors $\mathbf{n}_k \sim \mathcal{CN}(\mathbf{0}, \sigma^2
\mathbf{I}_3)$ ($k = 1, \dots, K$). -/
@[nolint defsWithUnderscore]
noncomputable def symbolNoiseMeasure (K : ℕ) (σ : ℝ) :
    Measure ((Fin K → ℂ) × (Fin K → Fin 3 → ℂ)) :=
  (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin K) (Fin K) ℂ)).prod
    (Measure.pi fun _ : Fin K ↦
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))

theorem symbolNoiseMeasure_def (K : ℕ) (σ : ℝ) :
    symbolNoiseMeasure K σ =
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin K) (Fin K) ℂ)).prod
        (Measure.pi fun _ : Fin K ↦
          TauCeti.Probability.properComplexGaussianMeasure 0
            ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) :=
  (rfl)

instance isProbabilityMeasure_symbolNoiseMeasure (K : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (symbolNoiseMeasure K σ) := by
  rw [symbolNoiseMeasure_def]
  infer_instance

/-- **Proper Complex Gaussian Instantiation of Eq. (18)**:
Under `symbolNoiseMeasure K σ` (independent $\mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ symbols and
independent $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_3)$ receiver noises), the expected
squared decoding error $\mathbb{E}_{\mathbf{x},\mathbf{n}}[|\hat{x}_k - x_k|^2]$ equals
`userMSE`. -/
theorem properComplexGaussian_userMSE_eq {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K)
    (hInt : ∀ j : Fin K, IntegrableOn (fun s ↦ matVecMul (G k s) (θ j s)) S_T μ) :
    ∫ ω,
        ‖⟪ψ k,
          receivedSignal μ S_T G θ ω.1 (fun j ↦ WithLp.toLp 2 (ω.2 j)) k⟫_ℂ - ω.1 k‖ ^ 2
          ∂symbolNoiseMeasure K σ =
      userMSE μ S_T G θ σ ψ k := by
  let νₓ : Measure (Fin K → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin K) (Fin K) ℂ)
  let νₙ₀ : Measure (Fin 3 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
  let νₙ : Measure (Fin K → Fin 3 → ℂ) := Measure.pi fun _ : Fin K ↦ νₙ₀
  have hP_eq : symbolNoiseMeasure K σ = νₓ.prod νₙ := symbolNoiseMeasure_def K σ
  have hmp_fst : MeasurePreserving Prod.fst (νₓ.prod νₙ) νₓ := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd (νₓ.prod νₙ) νₙ := measurePreserving_snd
  have hmp_eval : MeasurePreserving (fun f : Fin K → Fin 3 → ℂ ↦ f k) νₙ νₙ₀ :=
    measurePreserving_eval (fun _ : Fin K ↦ νₙ₀) k
  have hx_mem : ∀ j : Fin K, MemLp (fun ω : (Fin K → ℂ) × (Fin K → Fin 3 → ℂ) ↦ ω.1 j)
      2 (symbolNoiseMeasure K σ) := by
    intro j
    rw [hP_eq]
    exact (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      (1 : Matrix (Fin K) (Fin K) ℂ) j 2 (by simp)).comp_measurePreserving hmp_fst
  have hn_mem : ∀ i : Fin 3,
      MemLp (fun ω : (Fin K → ℂ) × (Fin K → Fin 3 → ℂ) ↦ (WithLp.toLp 2 (ω.2 k)) i)
        2 (symbolNoiseMeasure K σ) := by
    intro i
    rw [hP_eq]
    have h0 := (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i 2
      (by simp)).comp_measurePreserving hmp_eval
    exact h0.comp_measurePreserving hmp_snd
  have hx_cov : ∀ i j : Fin K,
      ∫ ω : (Fin K → ℂ) × (Fin K → Fin 3 → ℂ), ω.1 i * star (ω.1 j) ∂symbolNoiseMeasure K σ =
        if i = j then 1 else 0 := by
    intro i j
    rw [hP_eq]
    have heq :
        (fun ω : (Fin K → ℂ) × (Fin K → Fin 3 → ℂ) ↦ ω.1 i * star (ω.1 j)) =
          fun ω ↦ (ω.1 i * star (ω.1 j)) * (1 : ℂ) := by
      ext ω
      exact (mul_one _).symm
    rw [heq, MeasureTheory.integral_prod_mul (fun z : Fin K → ℂ ↦ z i * star (z j))
      (fun _ : Fin K → Fin 3 → ℂ ↦ (1 : ℂ))]
    have h1 : (∫ _ : Fin K → Fin 3 → ℂ, (1 : ℂ) ∂νₙ) = 1 := by simp
    rw [h1, mul_one]
    have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin K → ℂ) (Matrix.PosDef.one.posSemidef) i j
    simpa [Matrix.one_apply] using h
  have hn_cov : ∀ i l : Fin 3,
      ∫ ω : (Fin K → ℂ) × (Fin K → Fin 3 → ℂ),
          (WithLp.toLp 2 (ω.2 k)) i * star ((WithLp.toLp 2 (ω.2 k)) l) ∂symbolNoiseMeasure K σ =
        if i = l then (σ ^ 2 : ℂ) else 0 := by
    intro i l
    rw [hP_eq]
    have heq :
        (fun ω : (Fin K → ℂ) × (Fin K → Fin 3 → ℂ) ↦
            (WithLp.toLp 2 (ω.2 k)) i * star ((WithLp.toLp 2 (ω.2 k)) l)) =
          fun ω ↦ (1 : ℂ) * (ω.2 k i * star (ω.2 k l)) := by
      ext ω
      exact (one_mul _).symm
    rw [heq, MeasureTheory.integral_prod_mul (fun _ : Fin K → ℂ ↦ (1 : ℂ))
      (fun w : Fin K → Fin 3 → ℂ ↦ w k i * star (w k l))]
    have h1 : (∫ _ : Fin K → ℂ, (1 : ℂ) ∂νₓ) = 1 := by simp
    rw [h1, one_mul]
    have hm : AEStronglyMeasurable (fun z : Fin 3 → ℂ ↦ z i * star (z l))
        (Measure.map (fun f : Fin K → Fin 3 → ℂ ↦ f k) νₙ) := by
      rw [hmp_eval.map_eq]
      exact ((continuous_apply i).mul
        (continuous_star.comp (continuous_apply l))).aestronglyMeasurable
    change ∫ w : Fin K → Fin 3 → ℂ, (fun z : Fin 3 → ℂ ↦ z i * star (z l)) (w k) ∂νₙ = _
    rw [← integral_map hmp_eval.measurable.aemeasurable hm, hmp_eval.map_eq]
    have hpsd : ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ)
    have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin 3 → ℂ) hpsd i l
    simpa [Matrix.smul_apply, Matrix.one_apply, Complex.real_smul] using h
  have hxn : ∀ (j : Fin K) (i : Fin 3),
      ∫ ω : (Fin K → ℂ) × (Fin K → Fin 3 → ℂ),
          ω.1 j * star ((WithLp.toLp 2 (ω.2 k)) i) ∂symbolNoiseMeasure K σ = 0 := by
    intro j i
    rw [hP_eq]
    change ∫ ω : (Fin K → ℂ) × (Fin K → Fin 3 → ℂ),
      ω.1 j * star (ω.2 k i) ∂(νₓ.prod νₙ) = 0
    rw [MeasureTheory.integral_prod_mul (fun z : Fin K → ℂ ↦ z j)
      (fun w : Fin K → Fin 3 → ℂ ↦ star (w k i))]
    have hmean_j : (∫ z : Fin K → ℂ, z j ∂νₓ) = 0 := by
      have hid_int : Integrable (fun z : Fin K → ℂ ↦ z) νₓ := by
        have hsum :
            (fun z : Fin K → ℂ ↦ z) = fun z ↦ ∑ l : Fin K, z l • Pi.single l (1 : ℂ) := by
          ext z l
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hsum]
        refine integrable_finsetSum Finset.univ fun l _ ↦ ?_
        have hl : Integrable (fun z : Fin K → ℂ ↦ z l) νₓ :=
          (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
            (1 : Matrix (Fin K) (Fin K) ℂ) l 1 (by simp)).integrable le_rfl
        exact hl.smul_const (Pi.single l (1 : ℂ) : Fin K → ℂ)
      have hcomm := (ContinuousLinearMap.proj j : (Fin K → ℂ) →L[ℝ] ℂ).integral_comp_comm hid_int
      have h0 : (∫ z : Fin K → ℂ, z ∂νₓ) = 0 :=
        TauCeti.Probability.integral_id_properComplexGaussianMeasure 0
          (1 : Matrix (Fin K) (Fin K) ℂ)
      change (∫ z : Fin K → ℂ, (ContinuousLinearMap.proj j : (Fin K → ℂ) →L[ℝ] ℂ) z ∂νₓ) = 0
      rw [hcomm, h0, map_zero]
    rw [hmean_j, zero_mul]
  exact integral_norm_combiner_receivedSignal_sub_eq_userMSE (symbolNoiseMeasure K σ)
    μ S_T G θ σ ψ k hInt Prod.fst (fun ω j ↦ WithLp.toLp 2 (ω.2 j))
    hx_mem hn_mem hx_cov hn_cov hxn

/-! ### 3. Continuous 2D Planar Aperture Counterexample to Eq. (21a) -/

/-- **Continuous 2D Planar Aperture $\mathcal{P}_3$ Sign-Convention Counterexample**:
On the genuine continuous 2D Lebesgue aperture `(planarAperture2D 1 1, planarApertureMeasure 1 1)`
with area $A_{\mathrm{T}} = 1$ (zero Dirac measures), the constant patterns
$\bm{\theta}^+ = \mathbf{e}_0$ and $\bm{\theta}^- = -\mathbf{e}_0$ both satisfy the unit power
budget, $\bm{\theta}^-$ achieves strictly larger $\rho_0 g_0$ than $\bm{\theta}^+$ while giving
strictly smaller $R_{\mathrm{sum}}'$ and strictly larger MSE, and **no** pattern family can
simultaneously satisfy `IsPatternSubproblemLiteralMax` and `IsPatternSubproblemOptimal`. -/
theorem errata_p3_planarAperture2D_counterexample :
    let S_T : Set (EuclideanSpace ℝ (Fin 3)) := planarAperture2D 1 1
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := planarApertureMeasure 1 1
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
    let G : Fin 1 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ := fun _ _ ↦ 1
    let ρ : Fin 1 → ℝ := fun _ ↦ 1
    let ψ : Fin 1 → EuclideanSpace ℂ (Fin 3) := fun _ ↦ e₀
    let θ_plus : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun _ _ ↦ e₀
    let θ_minus : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun _ _ ↦ -e₀
    μ.real S_T = 1 ∧
      (∀ k : Fin 1, 0 < ρ k) ∧
      IsPowerFeasible μ S_T 1 θ_plus ∧
      IsPowerFeasible μ S_T 1 θ_minus ∧
      (∑ k : Fin 1, ρ k * patternSubObjG μ S_T G ψ θ_plus k) <
        (∑ k : Fin 1, ρ k * patternSubObjG μ S_T G ψ θ_minus k) ∧
      wmmseObjective μ S_T G θ_minus 1 ρ ψ < wmmseObjective μ S_T G θ_plus 1 ρ ψ ∧
      userMSE μ S_T G θ_plus 1 ψ 0 < userMSE μ S_T G θ_minus 1 ψ 0 ∧
      ¬ ∃ θ_max,
        IsPatternSubproblemLiteralMax μ S_T G 1 ρ ψ θ_max ∧
          IsPatternSubproblemOptimal μ S_T G 1 ρ ψ θ_max := by
  dsimp only
  let S_T : Set (EuclideanSpace ℝ (Fin 3)) := planarAperture2D 1 1
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := planarApertureMeasure 1 1
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let G : Fin 1 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ := fun _ _ ↦ 1
  let ρ : Fin 1 → ℝ := fun _ ↦ 1
  let ψ : Fin 1 → EuclideanSpace ℂ (Fin 3) := fun _ ↦ e₀
  let θ_plus : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun _ _ ↦ e₀
  let θ_minus : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun _ _ ↦ -e₀
  have hS : μ.real S_T = 1 := by
    simpa [S_T, μ] using planarApertureMeasure_real_planarAperture2D (L_x := 1) (L_y := 1)
      zero_le_one zero_le_one
  obtain ⟨hρ, hfeas_plus, hfeas_minus, hg_lt, hobj_lt, hmse_lt⟩ :=
    errata_p3_max_vs_min_counterexample μ S_T hS
  refine ⟨hS, hρ, hfeas_plus, hfeas_minus, hg_lt, hobj_lt, hmse_lt, ?_⟩
  rintro ⟨θ_max, hlit, hopt⟩
  have h1 :
      (∑ k : Fin 1, ρ k * patternSubObjG μ S_T G ψ θ_minus k) ≤
        ∑ k : Fin 1, ρ k * patternSubObjG μ S_T G ψ θ_max k :=
    ((isPatternSubproblemLiteralMax_iff μ S_T G 1 ρ ψ θ_max).mp hlit).2 θ_minus hfeas_minus
  have h2 :
      (∑ k : Fin 1, ρ k * patternSubObjG μ S_T G ψ θ_max k) ≤
        ∑ k : Fin 1, ρ k * patternSubObjG μ S_T G ψ θ_plus k :=
    ((isPatternSubproblemOptimal_iff μ S_T G 1 ρ ψ θ_max).mp hopt).2 θ_plus hfeas_plus
  linarith

/-! ### 4. Intended-Domain Global Optimality Witnesses on `planarAperture2D 1 1` -/

/-- Orthogonal 2D planar Fourier mode channels $\mathbf{G}_k(\mathbf{s}) =
\overline{\Psi_{\mathbf{m}_k}(\mathbf{s})}\,\mathbf{I}_3$ on `(planarAperture2D 1 1,
planarApertureMeasure 1 1)` with $\mathbf{m}_0 = (0, 0, 0)$ and $\mathbf{m}_1 = (-1, 0, 0)$. -/
@[nolint defsWithUnderscore]
noncomputable def planarTwoUserGreen (k : Fin 2) (s : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  star (fourierBasis3D 1 ![1, 1, 1] (![![0, 0, 0], ![-1, 0, 0]] k) s) •
    (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem planarTwoUserGreen_def (k : Fin 2) (s : EuclideanSpace ℝ (Fin 3)) :
    planarTwoUserGreen k s =
      star (fourierBasis3D 1 ![1, 1, 1] (![![0, 0, 0], ![-1, 0, 0]] k) s) •
        (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
  (rfl)

/-- Globally optimal orthogonal Fourier pattern profile
$\bm{\theta}_k^{\mathrm{opt}}(\mathbf{s}) = \Psi_{\mathbf{m}_k}(\mathbf{s})\,\mathbf{e}_k$
for `planarTwoUserGreen` on `(planarAperture2D 1 1, planarApertureMeasure 1 1)` with total
power $2$. -/
@[nolint defsWithUnderscore]
noncomputable def planarTwoUserOptPattern (k : Fin 2) (s : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  fourierBasis3D 1 ![1, 1, 1] (![![0, 0, 0], ![-1, 0, 0]] k) s •
    EuclideanSpace.single (Fin.castLT k (by omega) : Fin 3) (1 : ℂ)

theorem planarTwoUserOptPattern_def (k : Fin 2) (s : EuclideanSpace ℝ (Fin 3)) :
    planarTwoUserOptPattern k s =
      fourierBasis3D 1 ![1, 1, 1] (![![0, 0, 0], ![-1, 0, 0]] k) s •
        EuclideanSpace.single (Fin.castLT k (by omega) : Fin 3) (1 : ℂ) :=
  (rfl)

private theorem norm_alphaVec_planarTwoUserGreen_sq_le_patternPower (k : Fin 2)
    {θ : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp (θ k) 2 ((planarApertureMeasure 1 1).restrict (planarAperture2D 1 1))) :
    ‖alphaVec (planarApertureMeasure 1 1) (planarAperture2D 1 1) planarTwoUserGreen θ k‖ ^ 2 ≤
      patternPower (planarApertureMeasure 1 1) (planarAperture2D 1 1) (θ k) := by
  let S_T := planarAperture2D 1 1
  let μ := planarApertureMeasure 1 1
  let φ := fourierBasis3D 1 ![1, 1, 1] (![![0, 0, 0], ![-1, 0, 0]] k)
  have hφ_norm : ∀ s, ‖star (φ s)‖ = 1 := fun s ↦ by
    rw [norm_star, norm_fourierBasis3D (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hμS : μ.real S_T = 1 :=
    (planarApertureMeasure_real_planarAperture2D zero_le_one zero_le_one).trans (one_mul 1)
  have hInt_norm : IntegrableOn (fun s ↦ ‖θ k s‖) S_T μ :=
    (hθ.integrable one_le_two).norm
  have hInt_sq : IntegrableOn (fun s ↦ ‖θ k s‖ ^ 2) S_T μ :=
    integrableOn_norm_sq_of_memLp hθ
  have hm_nonneg : 0 ≤ ∫ s in S_T, ‖θ k s‖ ∂μ :=
    MeasureTheory.integral_nonneg fun s ↦ norm_nonneg _
  let m : ℝ := ∫ s in S_T, ‖θ k s‖ ∂μ
  have hInt_const : IntegrableOn (fun _ ↦ m ^ 2) S_T μ := integrable_const (m ^ 2)
  have hcs_integrand :
      0 ≤ ∫ s in S_T, (‖θ k s‖ - m) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun s ↦ sq_nonneg _
  have hexp :
      (∫ s in S_T, (‖θ k s‖ - m) ^ 2 ∂μ) =
        patternPower μ S_T (θ k) - m ^ 2 := by
    have hfun :
        (fun s ↦ (‖θ k s‖ - m) ^ 2) =
          fun s ↦ ‖θ k s‖ ^ 2 - 2 * m * ‖θ k s‖ + m ^ 2 := by
      ext s
      ring
    have h12 : IntegrableOn (fun s ↦ ‖θ k s‖ ^ 2 - 2 * m * ‖θ k s‖) S_T μ :=
      hInt_sq.sub (hInt_norm.const_mul (2 * m))
    rw [hfun, MeasureTheory.integral_add h12 hInt_const,
      MeasureTheory.integral_sub hInt_sq (hInt_norm.const_mul (2 * m)),
      MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul, hμS,
      patternPower_def]
    ring
  have hm_sq : m ^ 2 ≤ patternPower μ S_T (θ k) := by linarith
  have hα_eq :
      alphaVec μ S_T planarTwoUserGreen θ k = ∫ s in S_T, star (φ s) • θ k s ∂μ := by
    rw [alphaVec_def, channelGainVec_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [planarTwoUserGreen_def, matVecMul_smul_left, matVecMul_one]
  have hα_le : ‖alphaVec μ S_T planarTwoUserGreen θ k‖ ≤ m := by
    rw [hα_eq]
    calc
      ‖∫ s in S_T, star (φ s) • θ k s ∂μ‖
          ≤ ∫ s in S_T, ‖star (φ s) • θ k s‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ s in S_T, ‖θ k s‖ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [norm_smul, hφ_norm s, one_mul]
  have hα_sq : ‖alphaVec μ S_T planarTwoUserGreen θ k‖ ^ 2 ≤ m ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hα_le 2
  exact hα_sq.trans hm_sq

/-- Sharp global sum-rate upper bound $R_{\mathrm{sum}}(\bm{\theta}) \le 2$ for
`planarTwoUserGreen` on `(planarAperture2D 1 1, planarApertureMeasure 1 1)` over all
$P_{\mathrm{T}} = 2$ power-feasible pattern profiles $\bm{\theta}$. -/
theorem sumRate_le_two_of_isPowerFeasible
    {θ : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hfeas : IsPowerFeasible (planarApertureMeasure 1 1) (planarAperture2D 1 1) 2 θ) :
    sumRate (planarApertureMeasure 1 1) (planarAperture2D 1 1) planarTwoUserGreen θ 1 ≤ 2 := by
  let S_T := planarAperture2D 1 1
  let μ := planarApertureMeasure 1 1
  let p : Fin 2 → ℝ := fun k ↦ patternPower μ S_T (θ k)
  have hp0_nonneg : 0 ≤ p 0 := patternPower_nonneg μ S_T (θ 0)
  have hp1_nonneg : 0 ≤ p 1 := patternPower_nonneg μ S_T (θ 1)
  have hpow : p 0 + p 1 ≤ 2 := by
    have h := totalTransmitPower_le_of_isPowerFeasible hfeas
    rwa [totalTransmitPower_def, Fin.sum_univ_two] at h
  have hα0 : ‖alphaVec μ S_T planarTwoUserGreen θ 0‖ ^ 2 ≤ p 0 :=
    norm_alphaVec_planarTwoUserGreen_sq_le_patternPower 0 (memLp_of_isPowerFeasible hfeas 0)
  have hα1 : ‖alphaVec μ S_T planarTwoUserGreen θ 1‖ ^ 2 ≤ p 1 :=
    norm_alphaVec_planarTwoUserGreen_sq_le_patternPower 1 (memLp_of_isPowerFeasible hfeas 1)
  have hrate :
      sumRate μ S_T planarTwoUserGreen θ 1 ≤
        Real.logb 2 (1 + p 0) + Real.logb 2 (1 + p 1) := by
    calc
      sumRate μ S_T planarTwoUserGreen θ 1
          ≤ interferenceFreeSumRate μ S_T planarTwoUserGreen θ 1 :=
            sumRate_le_interferenceFreeSumRate μ S_T planarTwoUserGreen θ one_ne_zero
      _ = Real.logb 2 (1 + ‖alphaVec μ S_T planarTwoUserGreen θ 0‖ ^ 2 / 1 ^ 2) +
            Real.logb 2 (1 + ‖alphaVec μ S_T planarTwoUserGreen θ 1‖ ^ 2 / 1 ^ 2) := by
          rw [interferenceFreeSumRate_def, Fin.sum_univ_two,
            interferenceFreeUserRate_def, interferenceFreeUserRate_def]
      _ ≤ Real.logb 2 (1 + p 0) + Real.logb 2 (1 + p 1) := by
          refine add_le_add ?_ ?_
          · exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
          · exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hamgm : (1 + p 0) * (1 + p 1) ≤ 4 := by
    nlinarith [sq_nonneg (p 0 - p 1)]
  have hlog :
      Real.logb 2 (1 + p 0) + Real.logb 2 (1 + p 1) ≤ 2 := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    calc
      Real.logb 2 ((1 + p 0) * (1 + p 1)) ≤ Real.logb 2 4 :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hamgm
      _ = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
        simp
  exact hrate.trans hlog

/-- The orthogonal two-mode pattern profile `planarTwoUserOptPattern` is power-feasible with
budget $P_{\mathrm{T}} = 2$ and attains the sharp sum-rate $R_{\mathrm{sum}} = 2$ on
`(planarAperture2D 1 1, planarApertureMeasure 1 1)`. -/
theorem isPowerFeasible_and_sumRate_planarTwoUserOptPattern :
    IsPowerFeasible (planarApertureMeasure 1 1) (planarAperture2D 1 1) 2
        planarTwoUserOptPattern ∧
      sumRate (planarApertureMeasure 1 1) (planarAperture2D 1 1)
        planarTwoUserGreen planarTwoUserOptPattern 1 = 2 := by
  let S_T := planarAperture2D 1 1
  let μ := planarApertureMeasure 1 1
  let mMode : Fin 2 → Fin 3 → ℤ := ![![0, 0, 0], ![-1, 0, 0]]
  have hμS : μ.real S_T = 1 :=
    (planarApertureMeasure_real_planarAperture2D zero_le_one zero_le_one).trans (one_mul 1)
  have hμ_ne_top : μ S_T ≠ ⊤ := measure_ne_top μ S_T
  have hm_mem : ∀ k : Fin 2, mMode k ∈ {n : Fin 3 → ℤ | n 2 = 0} := fun k ↦ by
    fin_cases k <;> rfl
  have hm_ne : mMode 0 ≠ mMode 1 := by
    intro h
    have h0 := congrFun h 0
    simp [mMode] at h0
  have hortho_set := isOrthonormalModeSet_planarApertureMeasure (L_x := 1) (L_y := 1)
    (L_z := 1) (A_T := 1) zero_lt_one zero_lt_one (by norm_num)
  have hgain : ∀ k j : Fin 2,
      channelGainVec μ S_T (planarTwoUserGreen k) (planarTwoUserOptPattern j) =
        if k = j then EuclideanSpace.single (Fin.castLT j (by omega) : Fin 3) (1 : ℂ) else 0 := by
    intro k j
    let ej : EuclideanSpace ℂ (Fin 3) :=
      EuclideanSpace.single (Fin.castLT j (by omega) : Fin 3) (1 : ℂ)
    have hintegrand :
        (fun s ↦ matVecMul (planarTwoUserGreen k s) (planarTwoUserOptPattern j s)) =
          fun s ↦
            (star (fourierBasis3D 1 ![1, 1, 1] (mMode k) s) *
              fourierBasis3D 1 ![1, 1, 1] (mMode j) s) • ej := by
      ext s
      rw [planarTwoUserGreen_def, planarTwoUserOptPattern_def, matVecMul_smul_left, matVecMul_one,
        smul_smul]
    rw [channelGainVec_def, hintegrand, integral_smul_const]
    have hint := (isOrthonormalModeSet_def _ _ _ _ _).mp hortho_set
      (mMode k) (hm_mem k) (mMode j) (hm_mem j)
    change (∫ s in S_T,
        star (fourierBasis3D 1 ![1, 1, 1] (mMode k) s) *
          fourierBasis3D 1 ![1, 1, 1] (mMode j) s ∂μ) • ej = _
    rw [hint]
    have hk_eq : mMode k = mMode j ↔ k = j := by
      fin_cases k <;> fin_cases j
      · simp
      · simp [hm_ne]
      · simp [hm_ne.symm]
      · simp
    simp only [hk_eq]
    split_ifs <;> simp [ej]
  have hmemLp : ∀ k : Fin 2, MemLp (planarTwoUserOptPattern k) 2 (μ.restrict S_T) := by
    intro k
    have hcont : Continuous (planarTwoUserOptPattern k) := by
      have hφ : Continuous (fourierBasis3D 1 ![1, 1, 1] (mMode k)) := by
        have hfun : fourierBasis3D 1 ![1, 1, 1] (mMode k) = fun s ↦
            (1 / (Real.sqrt 1 : ℂ)) * Complex.exp
              (Complex.I * 2 * (Real.pi : ℂ) * ∑ i : Fin 3,
                ((mMode k i : ℝ) / ![1, 1, 1] i * s i : ℂ)) :=
          funext (fourierBasis3D_def 1 ![1, 1, 1] (mMode k))
        rw [hfun]
        refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
        refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        exact continuous_const.mul
          (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i))
      have hpat : planarTwoUserOptPattern k = fun s ↦
          fourierBasis3D 1 ![1, 1, 1] (mMode k) s •
            EuclideanSpace.single (Fin.castLT k (by omega) : Fin 3) (1 : ℂ) :=
        funext (planarTwoUserOptPattern_def k)
      rw [hpat]
      exact hφ.smul continuous_const
    refine memLp_two_of_continuous_bound hμ_ne_top hcont 1 fun s ↦ ?_
    rw [planarTwoUserOptPattern_def, norm_smul,
      norm_fourierBasis3D (by norm_num : (0 : ℝ) < 1), PiLp.norm_single]
    norm_num
  have hpow_le : totalTransmitPower μ S_T planarTwoUserOptPattern ≤ 2 := by
    rw [totalTransmitPower_def, Fin.sum_univ_two]
    have hpat : ∀ k : Fin 2, patternPower μ S_T (planarTwoUserOptPattern k) = 1 := by
      intro k
      rw [patternPower_def]
      have hnorm_sq : (fun s ↦ ‖planarTwoUserOptPattern k s‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext s
        rw [planarTwoUserOptPattern_def, norm_smul,
          norm_fourierBasis3D (by norm_num : (0 : ℝ) < 1), PiLp.norm_single]
        norm_num
      rw [hnorm_sq, MeasureTheory.setIntegral_const, smul_eq_mul, hμS]
      norm_num
    rw [hpat 0, hpat 1]
    norm_num
  have hfeas : IsPowerFeasible μ S_T 2 planarTwoUserOptPattern :=
    (isPowerFeasible_iff μ S_T 2 planarTwoUserOptPattern).mpr ⟨hmemLp, hpow_le⟩
  have hrate : sumRate μ S_T planarTwoUserGreen planarTwoUserOptPattern 1 = 2 := by
    rw [sumRate_def, Fin.sum_univ_two]
    have hk_rate : ∀ k : Fin 2,
        userRate μ S_T planarTwoUserGreen planarTwoUserOptPattern 1 k = 1 := by
      intro k
      have hortho : ∀ j ∈ Finset.univ.erase k,
          channelGainVec μ S_T (planarTwoUserGreen k) (planarTwoUserOptPattern j) = 0 := by
        intro j hj
        have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [hgain k j, ite_eq_right hkj]
      rw [userRate_eq_interferenceFreeUserRate_of_ortho μ S_T planarTwoUserGreen
        planarTwoUserOptPattern one_ne_zero k hortho, interferenceFreeUserRate_def, alphaVec_def,
        hgain k k, ite_eq_left rfl, PiLp.norm_single]
      norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    rw [hk_rate 0, hk_rate 1]
    norm_num
  exact ⟨hfeas, hrate⟩

/-- **Intended-Domain Non-Vacuity for Original Problem $\mathcal{P}_o$ on
`planarAperture2D 1 1`**:
There exists a concrete continuous 2D channel family $\mathbf{G}$ and power-feasible pattern
profile $\bm{\theta}_{\mathrm{opt}}$ achieving global optimality `IsOriginalSumRateOptimal` on
`(planarAperture2D 1 1, planarApertureMeasure 1 1)` with strictly positive sum-rate ($2 > 0$). -/
theorem exists_originalSumRateOptimal_planarAperture2D :
    ∃ (G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
      (θ_opt : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)),
      IsOriginalSumRateOptimal (planarApertureMeasure 1 1) (planarAperture2D 1 1)
        G 1 2 θ_opt ∧
        0 < sumRate (planarApertureMeasure 1 1) (planarAperture2D 1 1) G θ_opt 1 := by
  refine ⟨planarTwoUserGreen, planarTwoUserOptPattern, ?_, ?_⟩
  · refine (isOriginalSumRateOptimal_iff _ _ _ _ _ _).mpr
      ⟨isPowerFeasible_and_sumRate_planarTwoUserOptPattern.1, fun θ hθ ↦ ?_⟩
    rw [isPowerFeasible_and_sumRate_planarTwoUserOptPattern.2]
    exact sumRate_le_two_of_isPowerFeasible hθ
  · rw [isPowerFeasible_and_sumRate_planarTwoUserOptPattern.2]
    norm_num

/-- **Intended-Domain Non-Vacuity for WMMSE Problem $\mathcal{P}_1$ on `planarAperture2D 1 1`**:
There exists a concrete continuous 2D channel family $\mathbf{G}$ and globally optimal WMMSE
triple $(\bm{\rho}_{\mathrm{opt}}, \bm{\psi}_{\mathrm{opt}}, \bm{\theta}_{\mathrm{opt}})$ on
`(planarAperture2D 1 1, planarApertureMeasure 1 1)` achieving strictly positive WMMSE
objective. -/
theorem exists_wmmseOptimal_planarAperture2D :
    ∃ (G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
      (ρ_opt : Fin 2 → ℝ) (ψ_opt : Fin 2 → EuclideanSpace ℂ (Fin 3))
      (θ_opt : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)),
      IsWmmseOptimal (planarApertureMeasure 1 1) (planarAperture2D 1 1)
        G 1 2 ρ_opt ψ_opt θ_opt ∧
        0 < wmmseObjective (planarApertureMeasure 1 1) (planarAperture2D 1 1)
          G θ_opt 1 ρ_opt ψ_opt := by
  obtain ⟨G, θ_opt, hopt, hpos⟩ := exists_originalSumRateOptimal_planarAperture2D
  let ψ_opt := mmseCombiner (planarApertureMeasure 1 1) (planarAperture2D 1 1) G θ_opt 1
  let ρ_opt := optWeight (planarApertureMeasure 1 1) (planarAperture2D 1 1) G θ_opt 1 ψ_opt
  refine ⟨G, ρ_opt, ψ_opt, θ_opt, ?_, ?_⟩
  · exact (isOriginalSumRateOptimal_iff_isWmmseOptimal
      (planarApertureMeasure 1 1) (planarAperture2D 1 1) G one_ne_zero 2 θ_opt).mp hopt
  · rw [wmmseObjective_mmse_eq_sumRate
      (planarApertureMeasure 1 1) (planarAperture2D 1 1) G θ_opt one_ne_zero]
    exact hpos

/-- **Intended-Domain Non-Vacuity for Repaired Subproblem $\mathcal{P}_3$ on
`planarAperture2D 1 1`**:
There exists a concrete continuous 2D channel family $\mathbf{G}$, positive weights
$\bm{\rho} > 0$, combiners $\bm{\psi}$, and pattern profile $\bm{\theta}_{\mathrm{opt}}$
satisfying `IsPatternSubproblemOptimal` on `(planarAperture2D 1 1, planarApertureMeasure 1 1)`. -/
theorem exists_patternSubproblemOptimal_planarAperture2D :
    ∃ (G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
      (ρ : Fin 2 → ℝ) (ψ : Fin 2 → EuclideanSpace ℂ (Fin 3))
      (θ_opt : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)),
      (∀ k, 0 < ρ k) ∧
        IsPatternSubproblemOptimal (planarApertureMeasure 1 1) (planarAperture2D 1 1)
          G 2 ρ ψ θ_opt := by
  obtain ⟨G, ρ_opt, ψ_opt, θ_opt, hwmmse, _⟩ := exists_wmmseOptimal_planarAperture2D
  obtain ⟨hρ, hfeas, hmax⟩ := (isWmmseOptimal_iff _ _ _ _ _ _ _ _).mp hwmmse
  refine ⟨G, ρ_opt, ψ_opt, θ_opt, hρ, ?_⟩
  exact (isPatternSubproblemOptimal_iff_max_wmmseObjective
    (planarApertureMeasure 1 1) (planarAperture2D 1 1) G 1 2 ρ_opt ψ_opt θ_opt).mpr
    ⟨hfeas, fun θ hθ ↦ hmax ρ_opt ψ_opt θ hρ hθ⟩

end Papers.arxiv_2203_14264
