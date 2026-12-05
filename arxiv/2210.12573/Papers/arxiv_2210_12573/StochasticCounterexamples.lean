module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_12573.Stochastic

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic `nlTGCR` Counterexamples and Multi-Step Witness (`arXiv:2210.12573v1`)

Probability-space counterexamples on `boolUnifMeasure` and an infinite-horizon product-measure
witness on `EuclideanSpace ℝ (Fin 2)` for Section 3.2.2 (`method.tex`, lines 374–392) and Appendix
B.4 (`supplement.tex`, lines 864–948) of `arXiv:2210.12573v1`, proved under standard Lean axioms
inside `namespace Papers.«arxiv-2210.12573»`.

## Main declarations & source correspondence

- Uniform two-point probability measure on `Bool`: `boolUnifMeasure`,
  `isProbabilityMeasure_boolUnifMeasure`.
- Probability-space counterexamples on `boolUnifMeasure`:
  `unbiased_hessian_unsquared_variance_counterexample` (`A_4` / `E_4`),
  `stochastic_nlTgcr_noisy_grad_counterexample` (`C > 0`),
  `stochastic_nlTgcr_batch_power_counterexample` (`16 * σ ^ 2 / μ_β ^ 2 ≤ β`),
  `stochastic_nlTgcr_eta_scaling_counterexample` (`η ≤ μ_β / (4 * L)`), and
  `stochastic_nlTgcr_proof_mu_substitution_counterexample` (`supplement.tex` lines 917–920).
- Multi-step `Measure.infinitePi` intended-domain witness for
  `stochastic_nlTgcr_linear_convergence`: `exists_stochastic_nlTgcr_witness_fin2`.
-/

public section

namespace Papers.arxiv_2210_12573

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  RealInnerProductSpace

/-! ### 1. Internal Matrix and Measurability Helpers -/

section Helpers

private lemma inner_posSemidef_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ I) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hM).2 v.ofLp
  rwa [show ⟪v, M.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) from by
    simpa [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M v v]

private lemma eigenvalues_ge_of_smul_one_le {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ_β : ℝ} (hSymm : H.IsSymm) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) (j : I) :
    μ_β ≤ (Matrix.isHermitian_iff_isSymm.2 hSymm).eigenvalues j := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis j
  have hnn := inner_posSemidef_nonneg (Matrix.le_iff.1 hLow) b
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    show (1 : Matrix I I ℝ).toEuclideanLin b = b from WithLp.ofLp_injective 2 (by simp),
    hH.toEuclideanLin_eigenvectorBasis j] at hnn
  change 0 ≤ ⟪b, hH.eigenvalues j • b - μ_β • b⟫_ℝ at hnn
  rw [← sub_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 j] at hnn; linarith

private lemma eigenvalues_le_of_le_smul_one {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {L_β : ℝ} (hSymm : H.IsSymm) (hUpp : H ≤ L_β • (1 : Matrix I I ℝ)) (j : I) :
    (Matrix.isHermitian_iff_isSymm.2 hSymm).eigenvalues j ≤ L_β := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis j
  have hnn := inner_posSemidef_nonneg (Matrix.le_iff.1 hUpp) b
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    show (1 : Matrix I I ℝ).toEuclideanLin b = b from WithLp.ofLp_injective 2 (by simp),
    hH.toEuclideanLin_eigenvectorBasis j] at hnn
  change 0 ≤ ⟪b, L_β • b - hH.eigenvalues j • b⟫_ℝ at hnn
  rw [← sub_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 j] at hnn; linarith

private lemma posDef_of_smul_one_le {I : Type*} [Finite I] [DecidableEq I] {H : Matrix I I ℝ}
    {μ_β : ℝ} (hSymm : H.IsSymm) (hμ : 0 < μ_β) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) :
    H.PosDef := by
  cases nonempty_fintype I
  exact (Matrix.isHermitian_iff_isSymm.2 hSymm).posDef_iff_eigenvalues_pos.2 fun j ↦
    hμ.trans_le (eigenvalues_ge_of_smul_one_le hSymm hLow j)

private lemma isUnit_of_smul_one_le {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℝ}
    {μ_β : ℝ} (hSymm : H.IsSymm) (hμ : 0 < μ_β) (hLow : μ_β • (1 : Matrix I I ℝ) ≤ H) : IsUnit H :=
  (posDef_of_smul_one_le hSymm hμ hLow).isUnit

private lemma norm_sq_eq_sum_repr_sq {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (u : EuclideanSpace ℝ I) :
    ‖u‖ ^ 2 = ∑ j : I, (b.repr u j) ^ 2 := by
  conv_lhs => rw [← real_inner_self_eq_norm_sq, ← b.sum_repr u]
  rw [b.orthonormal.inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

private lemma inv_toEuclideanLin_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hUnit : IsUnit H) (u : EuclideanSpace ℝ I) :
    H⁻¹.toEuclideanLin (H.toEuclideanLin u) = u :=
  WithLp.ofLp_injective 2 <| by change H⁻¹ *ᵥ (H *ᵥ u.ofLp) = u.ofLp; rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul H (H.isUnit_iff_isUnit_det.1 hUnit), Matrix.one_mulVec]

private lemma toEuclideanLin_inv_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hUnit : IsUnit H) (u : EuclideanSpace ℝ I) :
    H.toEuclideanLin (H⁻¹.toEuclideanLin u) = u :=
  WithLp.ofLp_injective 2 <| by change H *ᵥ (H⁻¹ *ᵥ u.ofLp) = u.ofLp; rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.1 hUnit), Matrix.one_mulVec]

private lemma norm_toEuclideanLin_le_of_loewner_sandwich {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {μ L : ℝ} (hSymm : H.IsSymm) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hLow : μ • (1 : Matrix I I ℝ) ≤ H) (hUpp : H ≤ L • (1 : Matrix I I ℝ))
    (u : EuclideanSpace ℝ I) : ‖H.toEuclideanLin u‖ ≤ L * ‖u‖ := by
  set hH := Matrix.isHermitian_iff_isSymm.2 hSymm; set b := hH.eigenvectorBasis
  have hHu : H.toEuclideanLin u = ∑ j : I, (hH.eigenvalues j * b.repr u j) • b j := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, show H.toEuclideanLin (b j) = hH.eigenvalues j • b j from
      hH.toEuclideanLin_eigenvectorBasis j, smul_smul, mul_comm]
  have hnHu : ‖H.toEuclideanLin u‖ ^ 2 = ∑ j : I, (hH.eigenvalues j) ^ 2 * (b.repr u j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hHu, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).1 ?_
  rw [hnHu, mul_pow, norm_sq_eq_sum_repr_sq b u, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hμ.trans (eigenvalues_ge_of_smul_one_le hSymm hLow j))
      (eigenvalues_le_of_le_smul_one hSymm hUpp j) 2) (sq_nonneg _)

private lemma measurable_euclidean_of_continuous {I : Type*} [Finite I]
    {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I} (hF : Continuous F) : Measurable F := by
  cases nonempty_fintype I
  have hg := (EuclideanSpace.equiv I ℝ).continuous.comp
    (hF.comp (EuclideanSpace.equiv I ℝ).symm.continuous)
  exact ((WithLp.measurable_toLp 2 (I → ℝ)).comp
    (measurable_pi_iff.2 fun i ↦ ((continuous_apply i).comp hg).measurable)).comp
    (WithLp.measurable_ofLp 2 (I → ℝ))

end Helpers

/-! ### 2. Probability-Space Counterexamples on `boolUnifMeasure` -/

/-- Uniform two-point probability measure `(1 / 2) • δ_true + (1 / 2) • δ_false` on `Bool`. -/
@[expose] noncomputable def boolUnifMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- `boolUnifMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_boolUnifMeasure : IsProbabilityMeasure boolUnifMeasure := by
  refine ⟨?_⟩; simp only [boolUnifMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two

local instance instIsProbabilityMeasureBoolUnif : IsProbabilityMeasure boolUnifMeasure :=
  isProbabilityMeasure_boolUnifMeasure

section Counterexamples

private lemma memLp_boolUnifMeasure {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    MemLp f 2 boolUnifMeasure := by
  rw [boolUnifMeasure, memLp_add_measure]
  exact ⟨(memLp_dirac (by simp)).smul_measure (by simp),
    (memLp_dirac (by simp)).smul_measure (by simp)⟩

private lemma integral_boolUnifMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂boolUnifMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have hft : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hff : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have ht : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    ((memLp_dirac (by simp)).smul_measure (by simp)).integrable one_le_two
  have hf : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    ((memLp_dirac (by simp)).smul_measure (by simp)).integrable one_le_two
  rw [boolUnifMeasure, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, show (2⁻¹ : ℝ≥0∞).toReal = (1 / 2 : ℝ) by
      rw [ENNReal.toReal_inv]; norm_num]

private lemma posSemidef_diagonal_of_nonneg {n : Type*} [Finite n] [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (Matrix.diagonal w).PosSemidef := by
  have := Fintype.ofFinite n; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_diagonal w), fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ (mul_nonneg (hw i) (sq_nonneg (x i))).trans_eq (by ring)

private lemma diagonal_le_diagonal {n : Type*} [Finite n] [DecidableEq n] {u v : n → ℝ}
    (h : ∀ i, u i ≤ v i) : Matrix.diagonal u ≤ Matrix.diagonal v := by
  rw [Matrix.le_iff, show Matrix.diagonal v - Matrix.diagonal u =
    Matrix.diagonal (fun i ↦ v i - u i) from by ext i j; by_cases hij : i = j <;> simp [hij]]
  exact posSemidef_diagonal_of_nonneg fun i ↦ sub_nonneg.2 (h i)

private lemma smul_one_eq_diagonal {n : Type*} [DecidableEq n] (c : ℝ) :
    c • (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ ↦ c) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma smul_one_le_smul_one {n : Type*} [Finite n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) : a • (1 : Matrix n n ℝ) ≤ b • (1 : Matrix n n ℝ) := by
  simpa only [smul_one_eq_diagonal] using diagonal_le_diagonal fun _ ↦ hab

private lemma smul_one_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ)
    (u : EuclideanSpace ℝ n) : (c • (1 : Matrix n n ℝ)).toEuclideanLin u = c • u :=
  WithLp.ofLp_injective 2 (by simp)

/-- Counterexample on `(Bool, boolUnifMeasure)` showing that the un-squared Hessian condition
`‖∫ ω, (J_ξ ω - J) ∂P‖ ≤ σ` holds with `σ = 0` for a non-constant unbiased SPD Hessian estimator
`J_ξ ∈ [10 • 1, 30 • 1]`, while `∫ ω, ‖(J_ξ ω - J) v‖ ∂P = 10 > (0 / √1) * ‖v‖`. -/
theorem unbiased_hessian_unsquared_variance_counterexample :
    let J : Matrix (Fin 1) (Fin 1) ℝ := (20 : ℝ) • 1
    let J_sample : Bool → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ω ↦ if ω then (30 : ℝ) • 1 else (10 : ℝ) • 1
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsProbabilityMeasure boolUnifMeasure ∧
      (∀ ω, (J_sample ω).IsSymm ∧ (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ J_sample ω ∧
        J_sample ω ≤ (30 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ∫ ω, J_sample ω ∂boolUnifMeasure = J ∧
      ‖∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_sample ω - J) ∂boolUnifMeasure‖ ≤ (0 : ℝ) ∧
      (0 : ℝ) / Real.sqrt 1 * ‖v‖ < ∫ ω, ‖(J_sample ω - J).toEuclideanLin v‖ ∂boolUnifMeasure := by
  intro J J_sample v; have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨isProbabilityMeasure_boolUnifMeasure, ?_, ?_, ?_, ?_⟩
  · intro ω; cases ω <;> exact ⟨by ext i j; fin_cases i; fin_cases j; simp [J_sample],
      smul_one_le_smul_one (by norm_num), smul_one_le_smul_one (by norm_num)⟩
  · rw [integral_boolUnifMeasure]; ext i j; fin_cases i; fin_cases j; simp [J_sample, J]; norm_num
  · rw [integral_boolUnifMeasure, show (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ)
        (J_sample true - J) + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (J_sample false - J) = 0
      from by ext u i; fin_cases i; simp [J_sample, J]; ring, norm_zero]
  · rw [integral_boolUnifMeasure]
    have ht : (J_sample true - J).toEuclideanLin v = (10 : ℝ) • v := by
      rw [show J_sample true - J = (10 : ℝ) • 1 by
        dsimp only [J_sample, J]; simp [← sub_smul]; norm_num]
      exact smul_one_toEuclideanLin 10 v
    have hf : (J_sample false - J).toEuclideanLin v = (-10 : ℝ) • v := by
      rw [show J_sample false - J = (-10 : ℝ) • 1 by
        dsimp only [J_sample, J]; simp [← sub_smul]; norm_num]
      exact smul_one_toEuclideanLin (-10) v
    rw [ht, hf, norm_smul, norm_smul, hv]; norm_num

/-- Counterexample on `(Bool, boolUnifMeasure)` showing that nonzero gradient variance `C = 1 > 0`
with finite gradient batch `b_0 = 1` violates `(3 / 4)` contraction from non-root initial iterate
`x_0 = (1 / 10) • e_0 ≠ xStar = 0` (`0 < ∫ ω, ‖x_0 ω - xStar‖ ∂P ≤ μ / (2 * M * γ)`), while
satisfying all remaining standing hypotheses `A_1`–`A_5` (`μ = L = μ_β = L_β = M = C = γ = 1`,
`σ = η = 0`, `b_0 = β = 1`). -/
theorem stochastic_nlTgcr_noisy_grad_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let g0 : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ if ω then e0 else -e0
    let J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let J_ξ : EuclideanSpace ℝ (Fin 1) → Bool → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let F_ξ : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) := fun z b ↦ z + g0 b
    let ξ : Fin 1 → Bool → Bool := fun _ ω ↦ ω
    let ζ : Fin 1 → Bool → Bool := fun _ ω ↦ ω
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x0 : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 10 : ℝ) • e0
    let d0 : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ -((1 / 10 : ℝ) • e0 + g0 ω)
    let x1 : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ x0 ω + d0 ω
    let μ : ℝ := 1; let L : ℝ := 1; let μ_β : ℝ := 1; let L_β : ℝ := 1
    let M : ℝ := 1; let C : ℝ := 1; let γ : ℝ := 1; let σ : ℝ := 0; let η : ℝ := 0
    IsProbabilityMeasure boolUnifMeasure ∧
      16 * σ ^ 2 / μ ≤ ((1 : ℕ) : ℝ) ∧ 16 * σ ^ 2 / μ_β ^ 2 ≤ ((1 : ℕ) : ℝ) ∧
      η ≤ μ_β / (4 * L) ∧ η < 1 ∧
      F xStar = 0 ∧ (∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z) ∧
      x0 ⟂ᵢ[boolUnifMeasure] (fun ω j ↦ ξ j ω) ∧
      (Pairwise fun i j ↦ ξ i ⟂ᵢ[boolUnifMeasure] ξ j) ∧
      (∀ z j, ∫ ω, F_ξ z (ξ j ω) ∂boolUnifMeasure = F z) ∧
      (∀ z j, (TauCeti.covMatrix (boolUnifMeasure.map (fun ω ↦ F_ξ z (ξ j ω)))).trace ≤
        C ^ 2) ∧
      (∀ z, (J z).IsSymm ∧ μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ J z ∧
        J z ≤ L • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖) ∧
      (∀ x ω, (batchHessAvg J_ξ ζ x ω).IsSymm ∧
        μ_β • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ batchHessAvg J_ξ ζ x ω ∧
        batchHessAvg J_ξ ζ x ω ≤ L_β • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      x0 ⟂ᵢ[boolUnifMeasure] (fun ω j ↦ ζ j ω) ∧
      (Pairwise fun i j ↦ ζ i ⟂ᵢ[boolUnifMeasure] ζ j) ∧
      (∀ z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω)) ∂boolUnifMeasure =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) ∧
      (∀ z j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω) - J z)‖ ^ 2 ∂boolUnifMeasure ≤
        σ ^ 2) ∧
      ∫ ω, ‖x0 ω - xStar‖ ^ 2 ∂boolUnifMeasure ≤
        γ * (∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure) ^ 2 ∧
      0 < ∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure ∧
      (∀ ω, ‖x0 ω - xStar‖ ≤ μ / (2 * M * γ)) ∧
      (∀ ω, SatisfiesResidualCheck (fun _ ↦ batchGradAvg F_ξ ξ (x0 ω) ω)
        (batchHessAvg J_ξ ζ (x0 ω) ω).toEuclideanLin η (x0 ω) (d0 ω)) ∧
      (3 / 4 : ℝ) * ∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure <
        ∫ ω, ‖x1 ω - xStar‖ ∂boolUnifMeasure := by
  intro F e0 g0 J J_ξ F_ξ ξ ζ xStar x0 d0 x1 μ L μ_β L_β M C γ σ η
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hx0_norm (ω : Bool) : ‖x0 ω - xStar‖ = 1 / 10 := by
    simp [x0, xStar, norm_smul, he0]
  have hx0_int : ∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure = 1 / 10 := by
    simp_rw [hx0_norm]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hgrad_unb (z : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
      ∫ ω, F_ξ z (ξ j ω) ∂boolUnifMeasure = F z := by
    rw [integral_boolUnifMeasure]
    simp only [ξ, F_ξ, g0, ↓reduceIte, Bool.false_eq_true, smul_add, smul_neg]
    rw [← add_assoc, add_right_comm ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • e0) ((1 / 2 : ℝ) • z),
      ← add_smul, add_halves, one_smul, add_assoc, add_neg_cancel, add_zero]; rfl
  have hH_eq (x : EuclideanSpace ℝ (Fin 1)) (ω : Bool) : batchHessAvg J_ξ ζ x ω = 1 := by
    simp [batchHessAvg_def, J_ξ]
  have hgrad_eq (ω : Bool) : batchGradAvg F_ξ ξ (x0 ω) ω = (1 / 10 : ℝ) • e0 + g0 ω := by
    simp [batchGradAvg_def, F_ξ, ξ, x0]
  refine ⟨isProbabilityMeasure_boolUnifMeasure, by dsimp only [σ, μ]; norm_num,
    by dsimp only [σ, μ_β]; norm_num, by dsimp only [η, μ_β, L]; norm_num,
    by dsimp only [η]; norm_num, rfl, ?_, indepFun_const_left ((1 / 10 : ℝ) • e0) _,
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, hgrad_unb, ?_, ?_, ?_, ?_,
    indepFun_const_left ((1 / 10 : ℝ) • e0) _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; convert hasFDerivAt_id z; ext u i; simp [J]
  · intro z j
    rw [← integral_norm_sub_sq_eq_trace_covMatrix_map (memLp_boolUnifMeasure _) (hgrad_unb z j),
      integral_boolUnifMeasure]
    simp only [F_ξ, ξ, g0, F, id_eq, add_sub_cancel_left, ↓reduceIte, Bool.false_eq_true,
      norm_neg, he0, one_pow, smul_eq_mul, C]; norm_num
  · intro z; exact ⟨Matrix.isSymm_one, by simp [J, μ], by simp [J, L]⟩
  · intro y z; simp [J, M, norm_nonneg]
  · intro x ω; rw [hH_eq x ω]; exact ⟨Matrix.isSymm_one, by simp [μ_β], by simp [L_β]⟩
  · intro z j; dsimp only [J_ξ, J]; rw [integral_const, probReal_univ, one_smul]
  · intro z j; simp [J_ξ, J, σ]
  · simp_rw [hx0_norm]
    rw [integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
    norm_num [γ]
  · rw [hx0_int]; norm_num
  · intro ω; rw [hx0_norm ω]; dsimp only [μ, M, γ]; norm_num
  · intro ω; rw [satisfiesResidualCheck_iff, hgrad_eq ω, hH_eq (x0 ω) ω,
      show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (d0 ω) = d0 ω from
        WithLp.ofLp_injective 2 (by simp)]
    simp [d0, η]
  · rw [hx0_int, integral_boolUnifMeasure]
    have hx1_eq (ω : Bool) : x1 ω = -g0 ω := by
      dsimp only [x1, x0, d0]; abel
    simp only [hx1_eq, g0, xStar, ↓reduceIte, Bool.false_eq_true, sub_zero, neg_neg, norm_neg,
      he0, smul_eq_mul]
    norm_num

/-- Counterexample on `(Bool, boolUnifMeasure)` showing that even with `C = 0` and `η = 0`,
`β ≥ 16 * σ ^ 2 / μ` (instead of `16 * σ ^ 2 / μ_β ^ 2`) fails `(3 / 4)` contraction, while
satisfying all remaining standing hypotheses `A_1`–`A_5` (`μ = L = 6 / 100`, `μ_β = 1 / 100`,
`L_β = 11 / 100`, `M = 1`, `σ = 1 / 20`, `C = 0`, `γ = 1`, `η = 0`, `b_0 = β = 1`). -/
theorem stochastic_nlTgcr_batch_power_counterexample :
    let J_const : Matrix (Fin 1) (Fin 1) ℝ := (6 / 100 : ℝ) • 1
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ J_const.toEuclideanLin x
    let J_fn : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ J_const
    let H0 : Bool → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ω ↦ if ω then (1 / 100 : ℝ) • 1 else (11 / 100 : ℝ) • 1
    let F_ξ : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) := fun z _ ↦ F z
    let J_ξ : EuclideanSpace ℝ (Fin 1) → Bool → Matrix (Fin 1) (Fin 1) ℝ := fun _ b ↦ H0 b
    let ξ : Fin 1 → Bool → Bool := fun _ ω ↦ ω
    let ζ : Fin 1 → Bool → Bool := fun _ ω ↦ ω
    let xInit : EuclideanSpace ℝ (Fin 1) := (3 / 100 : ℝ) • EuclideanSpace.single 0 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x0 : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ xInit
    let d0 : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ -(H0 ω)⁻¹.toEuclideanLin (F xInit)
    let x1 : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ x0 ω + d0 ω
    let μ : ℝ := 6 / 100; let L : ℝ := 6 / 100; let μ_β : ℝ := 1 / 100; let L_β : ℝ := 11 / 100
    let M : ℝ := 1; let σ : ℝ := 1 / 20; let C : ℝ := 0; let γ : ℝ := 1; let η : ℝ := 0
    IsProbabilityMeasure boolUnifMeasure ∧
      16 * σ ^ 2 / μ ≤ ((1 : ℕ) : ℝ) ∧ η ≤ μ_β / (4 * L) ∧ η < 1 ∧
      F xStar = 0 ∧ (∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J_fn z)) z) ∧
      x0 ⟂ᵢ[boolUnifMeasure] (fun ω j ↦ ξ j ω) ∧
      (Pairwise fun i j ↦ ξ i ⟂ᵢ[boolUnifMeasure] ξ j) ∧
      (∀ z j, ∫ ω, F_ξ z (ξ j ω) ∂boolUnifMeasure = F z) ∧
      (∀ z j, (TauCeti.covMatrix (boolUnifMeasure.map (fun ω ↦ F_ξ z (ξ j ω)))).trace ≤
        C ^ 2) ∧
      (∀ z, (J_fn z).IsSymm ∧ μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ J_fn z ∧
        J_fn z ≤ L • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_fn y - J_fn z)‖ ≤ M * ‖y - z‖) ∧
      (∀ x ω, (batchHessAvg J_ξ ζ x ω).IsSymm ∧
        μ_β • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ batchHessAvg J_ξ ζ x ω ∧
        batchHessAvg J_ξ ζ x ω ≤ L_β • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      x0 ⟂ᵢ[boolUnifMeasure] (fun ω j ↦ ζ j ω) ∧
      (Pairwise fun i j ↦ ζ i ⟂ᵢ[boolUnifMeasure] ζ j) ∧
      (∀ z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω)) ∂boolUnifMeasure =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (J_fn z)) ∧
      (∀ z j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω) - J_fn z)‖ ^ 2
        ∂boolUnifMeasure ≤ σ ^ 2) ∧
      ∫ ω, ‖x0 ω - xStar‖ ^ 2 ∂boolUnifMeasure ≤
        γ * (∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure) ^ 2 ∧
      ‖xInit - xStar‖ ≤ μ / (2 * M * γ) ∧
      (∀ ω, SatisfiesResidualCheck F (batchHessAvg J_ξ ζ xInit ω).toEuclideanLin η xInit (d0 ω)) ∧
      (3 / 4 : ℝ) * ∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure <
        ∫ ω, ‖x1 ω - xStar‖ ∂boolUnifMeasure := by
  intro J_const F J_fn H0 F_ξ J_ξ ξ ζ xInit xStar x0 d0 x1 μ L μ_β L_β M σ C γ η
  have hxInit_norm : ‖xInit‖ = 3 / 100 := by simp [xInit, norm_smul]
  have hH_eq (x : EuclideanSpace ℝ (Fin 1)) (ω : Bool) : batchHessAvg J_ξ ζ x ω = H0 ω := by
    simp [batchHessAvg_def, ζ, J_ξ]
  have hH_symm (ω : Bool) : (H0 ω).IsSymm := by
    cases ω <;> (ext i j; fin_cases i; fin_cases j; simp [H0])
  have hH_low (ω : Bool) : μ_β • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ H0 ω := by
    cases ω <;> exact smul_one_le_smul_one (by norm_num)
  have hH_upp (ω : Bool) : H0 ω ≤ L_β • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    cases ω <;> exact smul_one_le_smul_one (by norm_num)
  have hgrad_unb (z : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
      ∫ ω, F_ξ z (ξ j ω) ∂boolUnifMeasure = F z := by
    dsimp only [F_ξ]; rw [integral_const, probReal_univ, one_smul]
  refine ⟨isProbabilityMeasure_boolUnifMeasure, by dsimp only [σ, μ]; norm_num,
    by dsimp only [η, μ_β, L]; norm_num, by dsimp only [η]; norm_num,
    by simp [F, xStar], fun _ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) J_const).hasFDerivAt,
    indepFun_const_left xInit _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    hgrad_unb, ?_, ?_, ?_, fun x ω ↦ by rw [hH_eq x ω]; exact ⟨hH_symm ω, hH_low ω, hH_upp ω⟩,
    indepFun_const_left xInit _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    ?_, ?_, ?_, by rw [sub_zero, hxInit_norm]; dsimp only [μ, M, γ]; norm_num, ?_, ?_⟩
  · intro z j
    rw [← integral_norm_sub_sq_eq_trace_covMatrix_map (memLp_boolUnifMeasure _) (hgrad_unb z j)]
    simp [F_ξ, C]
  · intro z
    exact ⟨by ext i j; fin_cases i; fin_cases j; simp [J_fn, J_const],
      by dsimp only [J_fn, μ]; exact le_rfl, by dsimp only [J_fn, L]; exact le_rfl⟩
  · intro y z; simp [J_fn, M, norm_nonneg]
  · intro z j; rw [integral_boolUnifMeasure]; ext u i; fin_cases i
    simp [ζ, J_ξ, H0, J_fn, J_const]; ring
  · intro z j; rw [integral_boolUnifMeasure]
    have hnorm (b : Bool) :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z b - J_fn z)‖ = 1 / 20 := by
      have hd : J_ξ z b - J_fn z =
          Matrix.diagonal (fun _ ↦ if b then (-1 / 20 : ℝ) else 1 / 20) := by
        cases b <;> (ext i j; fin_cases i; fin_cases j; simp [J_ξ, H0, J_fn, J_const]; norm_num)
      rw [Matrix.l2_opNorm_toEuclideanCLM, hd, Matrix.l2_opNorm_diagonal]
      cases b <;> simp [pi_norm_const]
    dsimp only [ζ]; rw [hnorm true, hnorm false]; dsimp only [σ]; norm_num
  · simp only [x0, xStar, sub_zero, γ]
    rw [integral_const, integral_const, probReal_univ, one_smul, one_smul, one_mul]
  · intro ω; rw [hH_eq xInit ω, satisfiesResidualCheck_iff]
    have hUnit := isUnit_of_smul_one_le (hH_symm ω) (by dsimp only [μ_β]; positivity) (hH_low ω)
    change ‖(H0 ω).toEuclideanLin (-(H0 ω)⁻¹.toEuclideanLin (F xInit)) + F xInit‖ ≤ η * ‖F xInit‖
    rw [map_neg, toEuclideanLin_inv_toEuclideanLin hUnit, neg_add_cancel, norm_zero]
    simp [η]
  · rw [integral_boolUnifMeasure, integral_boolUnifMeasure]
    have hFx : F xInit = (6 / 100 : ℝ) • xInit := smul_one_toEuclideanLin (6 / 100) xInit
    have hmul_t : (H0 true).toEuclideanLin ((6 : ℝ) • xInit) = F xInit := by
      change ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin _ = _
      rw [smul_one_toEuclideanLin (1 / 100), hFx, smul_smul]; norm_num
    have hd_true : d0 true = (-(6 : ℝ)) • xInit := by
      have hu :=
        isUnit_of_smul_one_le (hH_symm true) (by dsimp only [μ_β]; positivity) (hH_low true)
      change -(H0 true)⁻¹.toEuclideanLin (F xInit) = _
      rw [← hmul_t, inv_toEuclideanLin_toEuclideanLin hu, neg_smul]
    have hmul_f : (H0 false).toEuclideanLin ((6 / 11 : ℝ) • xInit) = F xInit := by
      change ((11 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin _ = _
      rw [smul_one_toEuclideanLin (11 / 100), hFx, smul_smul]; norm_num
    have hd_false : d0 false = (-(6 / 11 : ℝ)) • xInit := by
      have hu :=
        isUnit_of_smul_one_le (hH_symm false) (by dsimp only [μ_β]; positivity) (hH_low false)
      change -(H0 false)⁻¹.toEuclideanLin (F xInit) = _
      rw [← hmul_f, inv_toEuclideanLin_toEuclideanLin hu, neg_smul]
    have hx1_true : ‖x1 true‖ = 15 / 100 := by
      change ‖xInit + d0 true‖ = _
      rw [hd_true, show xInit + (-(6 : ℝ)) • xInit = (-5 : ℝ) • xInit by
        rw [show (-5 : ℝ) = 1 + -(6 : ℝ) by norm_num, add_smul, one_smul], norm_smul, hxInit_norm]
      norm_num
    have hx1_false : ‖x1 false‖ = 15 / 1100 := by
      change ‖xInit + d0 false‖ = _
      rw [hd_false, show xInit + (-(6 / 11 : ℝ)) • xInit = (5 / 11 : ℝ) • xInit by
        rw [show (5 / 11 : ℝ) = 1 + -(6 / 11 : ℝ) by norm_num, add_smul, one_smul],
        norm_smul, hxInit_norm]
      norm_num
    simp only [x0, xStar, sub_zero, hx1_true, hx1_false, hxInit_norm, smul_eq_mul]; norm_num

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` over `(Bool, boolUnifMeasure)` showing that
`η ≤ 1 / (4 * L)` instead of `η ≤ μ_β / (4 * L)` fails `(3 / 4)` expected-error contraction,
while satisfying all remaining standing hypotheses `A_1`–`A_5` (`μ = μ_β = 1 / 10`, `L = L_β = 1`,
`M = 1`, `C = σ = 0`, `γ = 1`, `η = 1 / (4 * L)`, `b_0 = β = 1`). -/
theorem stochastic_nlTgcr_eta_scaling_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x
    let J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A
    let F_ξ : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun z _ ↦ F z
    let J_ξ : EuclideanSpace ℝ (Fin 2) → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ A
    let ξ : Fin 1 → Bool → Bool := fun _ ω ↦ ω
    let ζ : Fin 1 → Bool → Bool := fun _ ω ↦ ω
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let c : ℝ := 1 / 40
    let x0 : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![c, c]
    let d0 : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(3 / 2) * c, -c]
    let x1 : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦ x0 ω + d0 ω
    let μ : ℝ := 1 / 10; let μ_β : ℝ := 1 / 10; let L : ℝ := 1; let L_β : ℝ := 1
    let M : ℝ := 1; let C : ℝ := 0; let σ : ℝ := 0; let γ : ℝ := 1; let η : ℝ := 1 / (4 * L)
    IsProbabilityMeasure boolUnifMeasure ∧
      16 * σ ^ 2 / μ ≤ ((1 : ℕ) : ℝ) ∧ 16 * σ ^ 2 / μ_β ^ 2 ≤ ((1 : ℕ) : ℝ) ∧
      η ≤ 1 / (4 * L) ∧ η < 1 ∧
      F xStar = 0 ∧ (∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z) ∧
      x0 ⟂ᵢ[boolUnifMeasure] (fun ω j ↦ ξ j ω) ∧
      (Pairwise fun i j ↦ ξ i ⟂ᵢ[boolUnifMeasure] ξ j) ∧
      (∀ z j, ∫ ω, F_ξ z (ξ j ω) ∂boolUnifMeasure = F z) ∧
      (∀ z j, (TauCeti.covMatrix (boolUnifMeasure.map (fun ω ↦ F_ξ z (ξ j ω)))).trace ≤
        C ^ 2) ∧
      (∀ z, (J z).IsSymm ∧ μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ J z ∧
        J z ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖) ∧
      (∀ x ω, (batchHessAvg J_ξ ζ x ω).IsSymm ∧
        μ_β • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ batchHessAvg J_ξ ζ x ω ∧
        batchHessAvg J_ξ ζ x ω ≤ L_β • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      x0 ⟂ᵢ[boolUnifMeasure] (fun ω j ↦ ζ j ω) ∧
      (Pairwise fun i j ↦ ζ i ⟂ᵢ[boolUnifMeasure] ζ j) ∧
      (∀ z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω)) ∂boolUnifMeasure =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) ∧
      (∀ z j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ j ω) - J z)‖ ^ 2 ∂boolUnifMeasure ≤
        σ ^ 2) ∧
      ∫ ω, ‖x0 ω - xStar‖ ^ 2 ∂boolUnifMeasure ≤
        γ * (∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure) ^ 2 ∧
      (∀ ω, ‖x0 ω - xStar‖ ≤ μ / (2 * M * γ) ∧
        SatisfiesResidualCheck F (batchHessAvg J_ξ ζ (x0 ω) ω).toEuclideanLin η (x0 ω) (d0 ω)) ∧
      (3 / 4 : ℝ) * ∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure <
        ∫ ω, ‖x1 ω - xStar‖ ∂boolUnifMeasure := by
  intro A F J F_ξ J_ξ ξ ζ xStar c x0 d0 x1 μ μ_β L L_β M C σ γ η
  set v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, c]
  set p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2) * c, -c]
  have hv0_sq : ‖v0‖ ^ 2 = 2 * c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v0]; ring
  have hv0_le : ‖v0‖ ≤ μ / (2 * M * γ) :=
    (sq_le_sq₀ (norm_nonneg _) (by dsimp only [μ, M, γ]; positivity)).1
      (by rw [hv0_sq]; dsimp only [c, μ, M, γ]; norm_num)
  have hH_eq (x : EuclideanSpace ℝ (Fin 2)) (ω : Bool) : batchHessAvg J_ξ ζ x ω = A := by
    simp [batchHessAvg_def, J_ξ]
  have hA_low : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [smul_one_eq_diagonal]; exact diagonal_le_diagonal fun i ↦ by fin_cases i <;> norm_num [μ]
  have hA_upp : A ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [smul_one_eq_diagonal]; exact diagonal_le_diagonal fun i ↦ by fin_cases i <;> norm_num [L]
  have hres : ‖A.toEuclideanLin p0 + F v0‖ ≤ η * ‖F v0‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by dsimp only [η, L]; positivity)).1 (by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp [A, F, v0, p0, c, η, L, Matrix.mulVec_diagonal]; norm_num)
  have hexp : (3 / 4 : ℝ) * ‖v0‖ < ‖v0 + p0‖ := by
    have hlt : ((3 / 4 : ℝ) * ‖v0‖) ^ 2 < ‖v0 + p0‖ ^ 2 := by
      rw [mul_pow, hv0_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v0, p0, c]; norm_num
    by_contra! hle; linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
  have hgrad_unb (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
      ∫ ω, F_ξ z (ξ j ω) ∂boolUnifMeasure = F z := by
    dsimp only [F_ξ]; rw [integral_const, probReal_univ, one_smul]
  refine ⟨isProbabilityMeasure_boolUnifMeasure, by dsimp only [σ, μ]; norm_num,
    by dsimp only [σ, μ_β]; norm_num, le_rfl, by dsimp only [η, L]; norm_num,
    by simp [F, xStar], fun _ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt,
    indepFun_const_left v0 _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    hgrad_unb, ?_, fun _ ↦ ⟨Matrix.isSymm_diagonal _, hA_low, hA_upp⟩,
    fun y z ↦ by simp [J, M, norm_nonneg],
    fun x ω ↦ by rw [hH_eq x ω]; exact ⟨Matrix.isSymm_diagonal _, hA_low, hA_upp⟩,
    indepFun_const_left v0 _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun z j ↦ by dsimp only [J_ξ, J]; rw [integral_const, probReal_univ, one_smul],
    fun z j ↦ by simp [J_ξ, J, σ],
    by
      simp only [x0, xStar, sub_zero, γ]
      rw [integral_const, integral_const, probReal_univ, one_smul, one_smul, one_mul],
    fun ω ↦ ⟨by simpa [xStar] using hv0_le, by
      rw [hH_eq (x0 ω) ω, satisfiesResidualCheck_iff]; exact hres⟩, ?_⟩
  · intro z j
    rw [← integral_norm_sub_sq_eq_trace_covMatrix_map (memLp_boolUnifMeasure _) (hgrad_unb z j)]
    simp [F_ξ, C]
  · rw [integral_boolUnifMeasure, integral_boolUnifMeasure]
    change (3 / 4 : ℝ) * ((1 / 2 : ℝ) • ‖v0 - 0‖ + (1 / 2 : ℝ) • ‖v0 - 0‖) <
      (1 / 2 : ℝ) • ‖(v0 + p0) - 0‖ + (1 / 2 : ℝ) • ‖(v0 + p0) - 0‖
    simp only [sub_zero, smul_eq_mul]; linarith

private noncomputable def initRadJ (z : ℝ) : ℝ :=
  if z ≤ 0 then 3 / 2 else if z ≤ 1 then 3 / 2 - (1 / 2) * z else 1

private noncomputable def initRadF (z : ℝ) : ℝ :=
  if z ≤ 0 then (3 / 2) * z else if z ≤ 1 then (3 / 2) * z - (1 / 4) * z ^ 2 else z + 1 / 4

private lemma initRadJ_bounds (z : ℝ) : 1 ≤ initRadJ z ∧ initRadJ z ≤ 3 / 2 := by
  dsimp only [initRadJ]; split_ifs <;> constructor <;> linarith

private lemma abs_initRadJ_sub_le (y z : ℝ) : |initRadJ y - initRadJ z| ≤ (1 / 2) * |y - z| := by
  obtain ⟨_, _⟩ := abs_le.1 (le_refl |y - z|)
  dsimp only [initRadJ]; split_ifs <;> (rw [abs_le]; constructor) <;> linarith

private lemma abs_initRadF_taylor_le (y z : ℝ) :
    |initRadF y - initRadF z - initRadJ z * (y - z)| ≤ (1 / 4) * (y - z) ^ 2 := by
  dsimp only [initRadF, initRadJ]; split_ifs <;> (rw [abs_le]; constructor)
  all_goals nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (y - 1), sq_nonneg (z - 1),
    sq_nonneg (y - z)]

private lemma norm_fin1_eq_abs (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u.ofLp 0| :=
  (sq_eq_sq₀ (norm_nonneg u) (abs_nonneg _)).1
    (by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Fin.default_eq_zero, Real.norm_eq_abs])

private lemma opNorm_smul_one_fin1 (c : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ = |c| := by
  rw [Matrix.l2_opNorm_toEuclideanCLM, smul_one_eq_diagonal, Matrix.l2_opNorm_diagonal,
    pi_norm_const, Real.norm_eq_abs]

/-- Unbiased witness on `EuclideanSpace ℝ (Fin 1)` over `(Bool, boolUnifMeasure)` (`β = 1`,
`μ = 1`, `μ_β = 4 / 5`, `L = 3 / 2`, `L_β = 17 / 10`, `M = 1 / 2`, `σ = 1 / 5`, `γ = 1`,
`η = 2 / 15`) satisfying unbiasedness `∫ ω, J_ξ x (ζ j ω) ∂boolUnifMeasure = J x`, both literal and
repaired `β`, `η`, and `σ` bounds, and `∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure = μ / (2 * M * γ)`,
refuting the proof step in `supplement.tex` lines 917–920 (`9 / 20 < 9 / 16`) and showing that the
three-term `1 / μ_β` upper bound exceeds `3 / 4` (`3 / 4 < 13 / 16`). -/
theorem stochastic_nlTgcr_proof_mu_substitution_counterexample :
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦
      (if x.ofLp 0 ≤ 0 then (3 / 2) * x.ofLp 0
        else if x.ofLp 0 ≤ 1 then (3 / 2) * x.ofLp 0 - (1 / 4) * x.ofLp 0 ^ 2
        else x.ofLp 0 + 1 / 4) • e0
    let J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦
      (if x.ofLp 0 ≤ 0 then (3 / 2 : ℝ) else if x.ofLp 0 ≤ 1 then 3 / 2 - (1 / 2) * x.ofLp 0
        else 1) • 1
    let J_ξ : EuclideanSpace ℝ (Fin 1) → Bool → Matrix (Fin 1) (Fin 1) ℝ := fun x b ↦
      J x + (if b then (-1 / 5 : ℝ) else 1 / 5) • 1
    let ζ : Fin 1 → Bool → Bool := fun _ ω ↦ ω; let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x0 : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e0
    let μ_β : ℝ := 4 / 5; let μ : ℝ := 1; let L : ℝ := 3 / 2; let L_β : ℝ := 17 / 10
    let M : ℝ := 1 / 2; let σ : ℝ := 1 / 5; let γ : ℝ := 1; let η : ℝ := 2 / 15
    IsProbabilityMeasure boolUnifMeasure ∧
      16 * σ ^ 2 / μ ≤ ((1 : ℕ) : ℝ) ∧ 16 * σ ^ 2 / μ_β ^ 2 ≤ ((1 : ℕ) : ℝ) ∧
      η ≤ 1 / (4 * L) ∧ η ≤ μ_β / (4 * L) ∧
      F xStar = 0 ∧ (∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x) ∧
      (∀ x, (J x).IsSymm ∧ μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ J x ∧
        J x ≤ L • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ x y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x - J y)‖ ≤ M * ‖x - y‖) ∧
      (∀ x ω, (batchHessAvg J_ξ ζ x ω).IsSymm ∧
        μ_β • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ batchHessAvg J_ξ ζ x ω ∧
        batchHessAvg J_ξ ζ x ω ≤ L_β • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      J_ξ 0 true ≠ J_ξ 0 false ∧ x0 ⟂ᵢ[boolUnifMeasure] (fun ω j ↦ ζ j ω) ∧
      (Pairwise fun i j ↦ ζ i ⟂ᵢ[boolUnifMeasure] ζ j) ∧
      (∀ x j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω)) ∂boolUnifMeasure =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) ∧
      (∀ x j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ x (ζ j ω) - J x)‖ ^ 2 ∂boolUnifMeasure ≤
        σ ^ 2) ∧
      ∫ ω, ‖x0 ω - xStar‖ ^ 2 ∂boolUnifMeasure ≤ γ * (∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure) ^ 2 ∧
      ∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure = μ / (2 * M * γ) ∧
      (1 / μ) * (M / 2 * ‖e0 - xStar‖ ^ 2 + (σ / Real.sqrt 1) * ‖e0 - xStar‖) <
        (1 / μ_β) * (M / 2 * ‖e0 - xStar‖ ^ 2 +
          ∫ ω, ‖(batchHessAvg J_ξ ζ e0 ω - J e0).toEuclideanLin (e0 - xStar)‖ ∂boolUnifMeasure) ∧
      (3 / 4 : ℝ) < M * γ / (2 * μ_β) * ∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure +
        σ / (μ_β * Real.sqrt 1) + η * L / μ_β := by
  intro e0 F J J_ξ ζ xStar x0 μ_β μ L L_β M σ γ η
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he0_0 : e0.ofLp 0 = 1 := by simp [e0]
  have hu_eq (u : EuclideanSpace ℝ (Fin 1)) : u = (u.ofLp 0) • e0 :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [e0])
  have hF_eq (x : EuclideanSpace ℝ (Fin 1)) : F x = initRadF (x.ofLp 0) • e0 := rfl
  have hJ_eq (x : EuclideanSpace ℝ (Fin 1)) : J x = initRadJ (x.ofLp 0) • 1 := rfl
  have hH_eq (x : EuclideanSpace ℝ (Fin 1)) (ω : Bool) : batchHessAvg J_ξ ζ x ω =
      (initRadJ (x.ofLp 0) + if ω then (-1 / 5 : ℝ) else 1 / 5) • 1 := by
    ext i j; fin_cases i; fin_cases j; cases ω <;> simp [batchHessAvg_def, ζ, J_ξ, hJ_eq]
  have hx0_int : ∫ ω, ‖x0 ω - xStar‖ ∂boolUnifMeasure = 1 := by
    rw [integral_boolUnifMeasure]; simp [x0, xStar, he0]; norm_num
  refine ⟨isProbabilityMeasure_boolUnifMeasure, by dsimp only [σ, μ]; norm_num,
    by dsimp only [σ, μ_β]; norm_num, by dsimp only [η, L]; norm_num,
    by dsimp only [η, μ_β, L]; norm_num, by simp [F, xStar], ?_, ?_, ?_, ?_, ?_,
    indepFun_const_left e0 _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hasFDerivAt_iff_tendsto]
    have hrem (y : EuclideanSpace ℝ (Fin 1)) :
        ‖y - x‖⁻¹ * ‖F y - F x - (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) (y - x)‖ ≤
          (1 / 4) * ‖y - x‖ := by
      have hvec : F y - F x - (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) (y - x) =
          (initRadF (y.ofLp 0) - initRadF (x.ofLp 0) -
            initRadJ (x.ofLp 0) * (y.ofLp 0 - x.ofLp 0)) • e0 := by
        rw [hF_eq, hF_eq, hJ_eq, Matrix.toEuclideanCLM_apply, smul_one_toEuclideanLin,
          hu_eq (y - x), smul_smul]; simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_smul]
      have hle : ‖F y - F x - (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) (y - x)‖ ≤
          (1 / 4) * ‖y - x‖ ^ 2 := by
        rw [hvec, norm_smul, Real.norm_eq_abs, he0, mul_one, norm_fin1_eq_abs]
        simpa only [WithLp.ofLp_sub, Pi.sub_apply, sq_abs] using
          abs_initRadF_taylor_le (y.ofLp 0) (x.ofLp 0)
      rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
      · rw [← h0]; simp
      · exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)).trans_eq
          (by have := hpos.ne'; field_simp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (((continuous_id.sub (continuous_const (y := x))).norm).const_mul
        (1 / 4 : ℝ)).tendsto x) (fun _ ↦ by positivity) hrem
  · intro x; rw [hJ_eq]; obtain ⟨hge, hle⟩ := initRadJ_bounds (x.ofLp 0)
    exact ⟨by ext i j; fin_cases i; fin_cases j; simp, smul_one_le_smul_one hge,
      smul_one_le_smul_one hle⟩
  · intro x y; rw [hJ_eq, hJ_eq, ← sub_smul, opNorm_smul_one_fin1, norm_fin1_eq_abs]
    simpa only [M, WithLp.ofLp_sub, Pi.sub_apply] using abs_initRadJ_sub_le (x.ofLp 0) (y.ofLp 0)
  · intro x ω; rw [hH_eq x ω]; obtain ⟨hge, hle⟩ := initRadJ_bounds (x.ofLp 0)
    cases ω <;> exact ⟨by ext i j; fin_cases i; fin_cases j; simp,
      smul_one_le_smul_one (by dsimp only [μ_β]; simp; linarith),
      smul_one_le_smul_one (by dsimp only [L_β]; simp; linarith)⟩
  · intro heq; have h00 := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) heq
    simp [J_ξ] at h00; norm_num at h00
  · intro x j; rw [integral_boolUnifMeasure]; ext u i; fin_cases i; simp [ζ, J_ξ]; ring
  · intro x j; rw [integral_boolUnifMeasure]
    have hsub (b : Bool) : J_ξ x b - J x = (if b then (-1 / 5 : ℝ) else 1 / 5) • 1 := by
      dsimp only [J_ξ]; abel
    dsimp only [ζ]; rw [hsub true, hsub false, opNorm_smul_one_fin1, opNorm_smul_one_fin1]
    dsimp only [σ]; norm_num
  · rw [integral_boolUnifMeasure, hx0_int]; simp [x0, xStar, he0, γ]; norm_num
  · rw [hx0_int]; dsimp only [μ, M, γ]; norm_num
  · rw [integral_boolUnifMeasure]
    have hJe0 : J e0 = (1 : ℝ) • 1 := by rw [hJ_eq, he0_0]; norm_num [initRadJ]
    rw [hH_eq e0 true, hH_eq e0 false, he0_0, hJe0, show initRadJ 1 = 1 by norm_num [initRadJ]]
    simp only [↓reduceIte, Bool.false_eq_true, xStar, sub_zero, ← sub_smul, smul_one_toEuclideanLin,
      norm_smul, he0, mul_one, Real.sqrt_one, div_one, smul_eq_mul, μ, μ_β, M, σ]; norm_num
  · rw [hx0_int, Real.sqrt_one]; dsimp only [M, γ, μ_β, σ, η, L]; norm_num

end Counterexamples

/-! ### 3. Multi-Step Intended-Domain Witness on `Measure.infinitePi` -/

section MultiStepWitness

private noncomputable def witnessSwapU (b : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if b then 1 else Matrix.of ![![0, 1], ![1, 0]]

private lemma norm_witnessSwapU_toEuclideanLin (b : Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(witnessSwapU b).toEuclideanLin v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  cases b <;> simp [witnessSwapU, Matrix.mulVec, dotProduct]; ring

private noncomputable def witnessXHist :
    ∀ n : ℕ, (Set.Iio n → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => WithLp.toLp 2 ![1 / 4, 0]
  | n + 1, h =>
    (1 / 64 : ℝ) • (witnessSwapU (h ⟨n, Set.mem_Iio.2 (Nat.lt_succ_self n)⟩ 0)).toEuclideanLin
      (witnessXHist n fun k ↦ h ⟨k.1, Nat.lt_succ_of_lt k.2⟩)

private lemma measurable_witnessXHist : ∀ n : ℕ, Measurable (witnessXHist n)
  | 0 => measurable_const
  | n + 1 => by
    have hprev := (measurable_witnessXHist n).comp (measurable_pi_iff.2 fun k ↦ measurable_pi_apply
      (a := (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Set.Iio (n + 1))) (X := fun _ ↦ Fin 2 → Bool))
    have hcoin : MeasurableSet {h : Set.Iio (n + 1) → Fin 2 → Bool |
        h ⟨n, Set.mem_Iio.2 (Nat.lt_succ_self n)⟩ 0 = true} := by
      have hf : Measurable (fun h : Set.Iio (n + 1) → Fin 2 → Bool ↦
          h ⟨n, Set.mem_Iio.2 (Nat.lt_succ_self n)⟩ 0) := (measurable_pi_apply (0 : Fin 2)).comp
        (measurable_pi_apply (⟨n, Set.mem_Iio.2 (Nat.lt_succ_self n)⟩ : Set.Iio (n + 1)))
      simpa only [Set.preimage, Set.mem_singleton_iff] using hf (MeasurableSet.singleton true)
    have hm (b : Bool) := (measurable_euclidean_of_continuous (((Matrix.toEuclideanCLM (𝕜 := ℝ)
      (witnessSwapU b)).continuous).const_smul (1 / 64 : ℝ))).comp hprev
    rw [show witnessXHist (n + 1) = fun h : Set.Iio (n + 1) → Fin 2 → Bool ↦
        if h ⟨n, Set.mem_Iio.2 (Nat.lt_succ_self n)⟩ 0 = true then
          (1 / 64 : ℝ) • (witnessSwapU true).toEuclideanLin (witnessXHist n fun k ↦
            h ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
        else (1 / 64 : ℝ) • (witnessSwapU false).toEuclideanLin (witnessXHist n fun k ↦
            h ⟨k.1, Nat.lt_succ_of_lt k.2⟩) from funext fun h ↦ by
      dsimp only [witnessXHist]; cases h ⟨n, Set.mem_Iio.2 (Nat.lt_succ_self n)⟩ 0 <;> rfl]
    exact Measurable.ite hcoin (hm true) (hm false)

/-- Infinite-horizon multi-step intended-domain witness on `EuclideanSpace ℝ (Fin 2)` over
`P = Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun _ : Fin 2 ↦ boolUnifMeasure))` (`β = 2`),
satisfying the full hypothesis bundle and conclusions of `stochastic_nlTgcr_linear_convergence` with
distinct Jacobian eigenvalues `0 < μ_β < μ < L < L_β` and genuinely random `batchHessAvg` and
iterates across all steps `n : ℕ`. -/
theorem exists_stochastic_nlTgcr_witness_fin2 :
    let P : Measure (ℕ → Fin 2 → Bool) :=
      Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun _ : Fin 2 ↦ boolUnifMeasure))
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (J_ξ : EuclideanSpace ℝ (Fin 2) → Bool → Matrix (Fin 2) (Fin 2) ℝ)
      (ζ : ℕ → Fin 2 → (ℕ → Fin 2 → Bool) → Bool)
      (x d : ℕ → (ℕ → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)) (μ L M μ_β L_β σ γ η : ℝ),
      IsProbabilityMeasure P ∧
      0 < μ_β ∧ μ_β < μ ∧ μ < L ∧ L < L_β ∧ 0 < M ∧ 0 < σ ∧ 0 < γ ∧ 0 < η ∧
      16 * σ ^ 2 / μ_β ^ 2 ≤ ((2 : ℕ) : ℝ) ∧ η ≤ μ_β / (4 * L) ∧
      F 0 = 0 ∧ (∀ z, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z) ∧
      (∀ z, (J z).IsSymm ∧ μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ J z ∧
        J z ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ y z, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ M * ‖y - z‖) ∧
      (∀ n ω, (batchHessAvg J_ξ (ζ n) (x n ω) ω).IsSymm ∧
        μ_β • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ batchHessAvg J_ξ (ζ n) (x n ω) ω ∧
        batchHessAvg J_ξ (ζ n) (x n ω) ω ≤ L_β • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ n, x n ⟂ᵢ[P] (fun ω j ↦ ζ n j ω)) ∧ (∀ n, Pairwise fun i j ↦ ζ n i ⟂ᵢ[P] ζ n j) ∧
      (∀ n z j, ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω)) ∂P =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) ∧
      (∀ n z j, ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω) - J z)‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      (∀ n, ∫ ω, ‖x n ω - 0‖ ^ 2 ∂P ≤ γ * (∫ ω, ‖x n ω - 0‖ ∂P) ^ 2) ∧
      ∫ ω, ‖x 0 ω - 0‖ ∂P ≤ μ_β / (2 * M * γ) ∧ (∀ ω, x 0 ω ≠ 0) ∧ J_ξ 0 true ≠ J_ξ 0 false ∧
      x 1 (fun _ _ ↦ true) ≠ x 1 (fun _ _ ↦ false) ∧ (∀ n ω, x (n + 1) ω = x n ω + d n ω) ∧
      (∀ n ω, SatisfiesResidualCheck F
        (batchHessAvg J_ξ (ζ n) (x n ω) ω).toEuclideanLin η (x n ω) (d n ω)) ∧
      (∀ n, ∫ ω, ‖x (n + 1) ω - 0‖ ∂P ≤ (3 / 4 : ℝ) * ∫ ω, ‖x n ω - 0‖ ∂P) ∧
      Tendsto (fun n ↦ ∫ ω, ‖x n ω - 0‖ ∂P) atTop (𝓝 0) := by
  intro P; let Ω := ℕ → Fin 2 → Bool
  let μStep : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ boolUnifMeasure)
  have hμ_eq : μStep = Measure.infinitePi (fun _ : Fin 2 ↦ boolUnifMeasure) :=
    (Measure.infinitePi_eq_pi _).symm
  have hProbStep : IsProbabilityMeasure μStep := hμ_eq ▸ inferInstance
  have hProbP : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ μStep); infer_instance
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(7 / 2 : ℝ), 9 / 2]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ A.toEuclideanLin z
  let J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let δ : Bool → ℝ := fun b ↦ if b then 1 / 2 else -1 / 2
  let J_ξ : EuclideanSpace ℝ (Fin 2) → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun z b ↦ J z + δ b • D
  let ζ : ℕ → Fin 2 → Ω → Bool := fun n j ω ↦ ω n j
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ witnessXHist n ((Set.Iio n).domRestrict ω)
  let d : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    (1 / 64 : ℝ) • (witnessSwapU (ζ n 0 ω)).toEuclideanLin (x n ω) - x n ω
  have hx_step (n : ℕ) (ω : Ω) : x (n + 1) ω = x n ω + d n ω := by
    change (1 / 64 : ℝ) • (witnessSwapU (ω n 0)).toEuclideanLin (x n ω) = x n ω + d n ω
    dsimp only [d, ζ]; abel
  have hx_norm (n : ℕ) (ω : Ω) : ‖x n ω‖ = (1 / 64 : ℝ) ^ n * (1 / 4 : ℝ) := by
    induction n with
    | zero =>
      dsimp only [x, witnessXHist]; rw [pow_zero, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num)
    | succ n ih =>
      change ‖(1 / 64 : ℝ) • (witnessSwapU (ω n 0)).toEuclideanLin (x n ω)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_witnessSwapU_toEuclideanLin, ih,
        pow_succ']; ring
  have hζ_meas (n : ℕ) (j : Fin 2) : Measurable (ζ n j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply n)
  have hMap_step (n : ℕ) : P.map (fun ω : Ω ↦ ω n) = μStep :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μStep) n
  have hMap_coin (n : ℕ) (j : Fin 2) : P.map (ζ n j) = boolUnifMeasure := by
    change P.map ((fun f : Fin 2 → Bool ↦ f j) ∘ fun ω : Ω ↦ ω n) = boolUnifMeasure
    rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply n), hMap_step n, hμ_eq]
    exact Measure.infinitePi_map_eval (fun _ : Fin 2 ↦ boolUnifMeasure) j
  have hIndep_step (n : ℕ) : x n ⟂ᵢ[P] (fun ω j ↦ ζ n j ω) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μStep)
      (Set.disjoint_singleton_right.2 (Nat.lt_irrefl n))).comp (measurable_witnessXHist n)
      (measurable_pi_apply (⟨n, rfl⟩ : ({n} : Set ℕ)))
  have hIndep_batch (n : ℕ) : Pairwise fun i j ↦ ζ n i ⟂ᵢ[P] ζ n j := by
    intro i j hij
    have hi_step : (fun u : Fin 2 → Bool ↦ u i) ⟂ᵢ[μStep] (fun u : Fin 2 → Bool ↦ u j) := by
      rw [hμ_eq]; exact (iIndepFun_infinitePi (P := fun _ : Fin 2 ↦ boolUnifMeasure)
        (X := fun _ b ↦ b) fun _ ↦ measurable_id).indepFun hij
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hi_step ⊢; intro s t hs ht
    have hpre (k : Fin 2) (u : Set Bool) (hu : MeasurableSet u) :
        P (ζ n k ⁻¹' u) = μStep ((fun w : Fin 2 → Bool ↦ w k) ⁻¹' u) := by
      rw [← hMap_step n, Measure.map_apply (measurable_pi_apply n) (measurable_pi_apply k hu)]; rfl
    rw [hpre i s hs, hpre j t ht, ← hi_step s t hs ht, ← hMap_step n,
      Measure.map_apply (measurable_pi_apply n)
        ((measurable_pi_apply i hs).inter (measurable_pi_apply j ht))]; rfl
  have hRoot : F 0 = 0 := by simp [F]
  have hDeriv (z) : HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J z)) z :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt
  have hJ_symm (z) : (J z).IsSymm := Matrix.isSymm_diagonal _
  have hJ_low (z) : (7 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ J z := by
    rw [smul_one_eq_diagonal]; exact diagonal_le_diagonal fun i ↦ by fin_cases i <;> norm_num [A]
  have hJ_upp (z) : J z ≤ (9 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [smul_one_eq_diagonal]; exact diagonal_le_diagonal fun i ↦ by fin_cases i <;> norm_num [A]
  have hLipJ (y z) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y - J z)‖ ≤ (1 : ℝ) * ‖y - z‖ := by
    simp [J, norm_nonneg]
  have hH_diag (n : ℕ) (ω : Ω) : batchHessAvg J_ξ (ζ n) (x n ω) ω =
      Matrix.diagonal ![7 / 2 + (2 : ℝ)⁻¹ * (δ (ω n 0) + δ (ω n 1)),
        9 / 2 - (2 : ℝ)⁻¹ * (δ (ω n 0) + δ (ω n 1))] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [batchHessAvg_def, Fin.sum_univ_two, J_ξ, J, A, D, ζ] <;> ring
  have hH_symm (n : ℕ) (ω : Ω) : (batchHessAvg J_ξ (ζ n) (x n ω) ω).IsSymm :=
    (hH_diag n ω).symm ▸ Matrix.isSymm_diagonal _
  have hH_low (n : ℕ) (ω : Ω) :
      (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ batchHessAvg J_ξ (ζ n) (x n ω) ω := by
    rw [hH_diag, smul_one_eq_diagonal]; refine diagonal_le_diagonal fun i ↦ ?_
    cases ω n 0 <;> cases ω n 1 <;> fin_cases i <;> simp [δ] <;> norm_num
  have hH_upp (n : ℕ) (ω : Ω) :
      batchHessAvg J_ξ (ζ n) (x n ω) ω ≤ (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hH_diag, smul_one_eq_diagonal]; refine diagonal_le_diagonal fun i ↦ ?_
    cases ω n 0 <;> cases ω n 1 <;> fin_cases i <;> simp [δ] <;> norm_num
  have hRes (n : ℕ) (ω : Ω) : SatisfiesResidualCheck F
      (batchHessAvg J_ξ (ζ n) (x n ω) ω).toEuclideanLin (1 / 6 : ℝ) (x n ω) (d n ω) := by
    rw [satisfiesResidualCheck_iff]; set H := batchHessAvg J_ξ (ζ n) (x n ω) ω; set u := x n ω
    have hrew : H.toEuclideanLin (d n ω) + F u =
        (1 / 64 : ℝ) • H.toEuclideanLin ((witnessSwapU (ζ n 0 ω)).toEuclideanLin u) -
          (H - A).toEuclideanLin u := by
      dsimp only [d, F]; rw [map_sub, map_smul, map_sub, LinearMap.sub_apply]; abel
    have h1 : ‖(1 / 64 : ℝ) • H.toEuclideanLin ((witnessSwapU (ζ n 0 ω)).toEuclideanLin u)‖ ≤
        (5 / 64 : ℝ) * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hle := norm_toEuclideanLin_le_of_loewner_sandwich (hH_symm n ω) (by positivity)
        (by positivity) (hH_low n ω) (hH_upp n ω) ((witnessSwapU (ζ n 0 ω)).toEuclideanLin u)
      rw [norm_witnessSwapU_toEuclideanLin] at hle; linarith
    have h2 : ‖(H - A).toEuclideanLin u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
      set t : ℝ := (2 : ℝ)⁻¹ * (δ (ω n 0) + δ (ω n 1))
      have ht : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        dsimp only [t, δ]; cases ω n 0 <;> cases ω n 1 <;> norm_num
      have hsub : H - A = Matrix.diagonal ![t, -t] := by
        dsimp only [H]; rw [hH_diag]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, t]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [hsub, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
    have hFu : (7 / 2 : ℝ) * ‖u‖ ≤ ‖F u‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp only [F, A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
    rw [hrew]; linarith [norm_nonneg u, norm_sub_le ((1 / 64 : ℝ) • H.toEuclideanLin
      ((witnessSwapU (ζ n 0 ω)).toEuclideanLin u)) ((H - A).toEuclideanLin u)]
  have hJξ_meas : Measurable (uncurry J_ξ) := by
    have hb : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × Bool | p.2 = true} := by
      simpa [Set.preimage] using measurable_snd (MeasurableSet.singleton true)
    rw [show uncurry J_ξ = fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
        if p.2 = true then J_ξ 0 true else J_ξ 0 false from funext fun ⟨_, b⟩ ↦ by cases b <;> rfl]
    exact Measurable.ite hb measurable_const measurable_const
  let cCLM (b : Bool) := Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ 0 b)
  have hsm_cCLM : StronglyMeasurable cCLM := by
    have hb : MeasurableSet {b : Bool | b = true} := by
      convert MeasurableSet.singleton true using 1; ext b; simp
    rw [show cCLM = fun b : Bool ↦ if b = true then cCLM true else cCLM false from
      funext fun b ↦ by cases b <;> rfl]
    exact stronglyMeasurable_const.ite hb stronglyMeasurable_const
  have hHess_L2 (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
      MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω))) 2 P :=
    (memLp_map_measure_iff hsm_cCLM.aestronglyMeasurable (hζ_meas n j).aemeasurable).1
      (by rw [hMap_coin n j]; exact memLp_boolUnifMeasure cCLM)
  have hHess_unb (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
      ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω)) ∂P =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (J z) := by
    change ∫ ω, cCLM (ζ n j ω) ∂P = _
    rw [← integral_map (hζ_meas n j).aemeasurable hsm_cCLM.aestronglyMeasurable, hMap_coin n j,
      integral_boolUnifMeasure]
    ext u i; fin_cases i <;> simp [cCLM, J_ξ, J, A, D, δ, Matrix.mulVec_diagonal] <;> ring
  have hHess_var (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
      ∫ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω) - J z)‖ ^ 2 ∂P ≤ (1 / 2 : ℝ) ^ 2 := by
    have hpt (ω : Ω) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J_ξ z (ζ n j ω) - J z)‖ ^ 2 =
        (1 / 2 : ℝ) ^ 2 := by
      have hsub : J_ξ z (ζ n j ω) - J z = Matrix.diagonal ![δ (ζ n j ω), -δ (ζ n j ω)] := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [J_ξ, D]
      rw [Matrix.l2_opNorm_toEuclideanCLM, hsub, Matrix.l2_opNorm_diagonal]
      have hn : ‖![δ (ζ n j ω), -δ (ζ n j ω)]‖ = 1 / 2 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_) ?_
        · cases ζ n j ω <;> fin_cases i <;> simp [δ]
        · rcases Bool.dichotomy (ζ n j ω) with hb | hb <;>
            simpa [hb, δ] using norm_le_pi_norm ![δ (ζ n j ω), -δ (ζ n j ω)] 0
      rw [hn]
    simp_rw [hpt]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hx_meas (n : ℕ) : Measurable (x n) :=
    (measurable_witnessXHist n).comp (Set.measurable_restrict (Set.Iio n))
  have hErr_L2 (n : ℕ) : MemLp (fun ω ↦ x n ω - 0) 2 P := by
    have hasm : AEStronglyMeasurable (fun ω ↦ x n ω - 0) P :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_stronglyMeasurable
        (measurable_pi_iff.2 fun i ↦ ((measurable_pi_apply i).comp
          (WithLp.measurable_ofLp 2 (Fin 2 → ℝ))).comp (hx_meas n)).stronglyMeasurable
        |>.aestronglyMeasurable).sub aestronglyMeasurable_const
    exact (memLp_two_iff_integrable_sq_norm hasm).2
      ((integrable_const (((1 / 64 : ℝ) ^ n * (1 / 4 : ℝ)) ^ 2)).congr
        (Eventually.of_forall fun ω ↦ by simp [hx_norm n ω]))
  have hMoment (n : ℕ) : ∫ ω, ‖x n ω - 0‖ ^ 2 ∂P ≤ (1 : ℝ) * (∫ ω, ‖x n ω - 0‖ ∂P) ^ 2 := by
    simp_rw [sub_zero, hx_norm n]; simp [probReal_univ]
  have hInit : ∫ ω, ‖x 0 ω - 0‖ ∂P ≤ (3 : ℝ) / (2 * (1 : ℝ) * (1 : ℝ)) := by
    simp_rw [sub_zero, hx_norm 0]; rw [integral_const, probReal_univ, smul_eq_mul]; norm_num
  have hconv := stochastic_nlTgcr_linear_convergence (μ := 7 / 2) (L := 9 / 2) (M := 1) (μ_β := 3)
    (σ := 1 / 2) (γ := 1) (η := 1 / 6) (β := 2) (ηSeq := fun _ ↦ 1 / 6) (xStar := 0) (P := P)
    (J_ξ := J_ξ) (ζ := ζ) (x := x) (d := d) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
    (by norm_num) hRoot hDeriv hJ_symm hJ_low hJ_upp hLipJ hx_step hErr_L2 hH_symm hH_low hRes
    hJξ_meas (fun n j ↦ (hζ_meas n j).aemeasurable) hIndep_step hIndep_batch hHess_L2 hHess_unb
    hHess_var hMoment (hInit.trans (le_max_left _ _))
  refine ⟨F, J, J_ξ, ζ, x, d, 7 / 2, 9 / 2, 1, 3, 5, 1 / 2, 1, 1 / 6, hProbP, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hRoot, hDeriv, fun z ↦ ⟨hJ_symm z, hJ_low z, hJ_upp z⟩, hLipJ,
    fun n ω ↦ ⟨hH_symm n ω, hH_low n ω, hH_upp n ω⟩, hIndep_step, hIndep_batch, hHess_unb,
    hHess_var, hMoment, hInit, ?_, ?_, ?_, hx_step, hRes, hconv.1, hconv.2⟩
  · intro ω h0; have hnorm := hx_norm 0 ω; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  · intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [J_ξ, J, A, D, δ] at h00; norm_num at h00
  · intro heq; have h0 := congrFun (congrArg (WithLp.ofLp (p := 2)) heq) 0
    simp [x, witnessXHist, witnessSwapU] at h0
end MultiStepWitness
end Papers.arxiv_2210_12573
