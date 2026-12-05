module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė, "Single-Pass
   Nyström Approximation in Mixed Precision", arXiv:2205.13355 (v3),
   https://arxiv.org/abs/2205.13355, DOI: https://doi.org/10.1137/22m154079x. Original paper
   copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13355.FinitePrecisionError
public import Papers.arxiv_2205_13355.PreconditioningBounds

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Finite-Precision Nyström Counterexamples and Pipeline Witness

Compiling counterexamples on genuine IEEE floating-point and Gaussian random-matrix carriers,
together with a joint end-to-end mixed-precision Nyström and split-preconditioning pipeline
witness, for Section 3.1 (Theorem 3.1) and supplementary unshifted perturbation bounds of Erin
Carson and Ieva Daužickaitė, *Single-Pass Nyström Approximation in Mixed Precision*
(`arXiv:2205.13355v3`, `main_arxiv.tex`).

## Main declarations

- **Theorem 3.1 IEEE `binary16` counterexample**:
  `exists_counterexample_precondCondSpdUpperBound_flMatMul_fin_four` (refutes eq. (3.6) and
  Appendix B eq. (B.11) on a `4 × 4` strictly positive definite `binary16`-representable matrix `A`
  with rank-`2` `FloatingPoint.flMatMul` Nyström approximation and `IsLeast (Set.range θ) (1/64)`).
- **End-to-end joint mixed-precision Nyström & preconditioning witness**:
  `exists_joint_mixed_precision_nystrom_witness`.
- **Supplementary unshifted perturbation counterexamples**:
  `exists_counterexample_firstOrder_bound_fin_two`,
  `exists_counterexample_finitePrecisionError_alpha_inv_fin_two`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace NNReal

/-! ### 1. Compiling Counterexamples on Genuine Carriers -/

section ErrataCounterexamples

private lemma abs_entry_le_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hop := (LinearMap.toContinuousLinearMap (toEuclideanLin M)).le_opNorm ej
  rw [show ‖ej‖ = 1 by simp [ej, PiLp.norm_single], mul_one] at hop
  have hcoord : |(toEuclideanLin M ej).ofLp i| ≤ ‖toEuclideanLin M ej‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (toEuclideanLin M ej) i
  have happ : (toEuclideanLin M ej).ofLp i = M i j := by
    simp [ej, toEuclideanLin, toLpLin_apply]
  exact (happ ▸ hcoord).trans hop

private lemma singularValues_zero_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    (toEuclideanLin M).singularValues 0 = |M 0 0| := by
  rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  change ‖M‖ = |M 0 0|
  rw [show M = diagonal ![M 0 0] by ext i j; fin_cases i; fin_cases j; simp, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (![M 0 0] : Fin 1 → ℝ) 0)
  fin_cases i; simp [Real.norm_eq_abs]

private lemma norm_eq_one_of_transpose_mul_self_eq_one {m : ℕ} {Q : Matrix (Fin m) (Fin 1) ℝ}
    (hQ : Qᵀ * Q = 1) : ‖Q‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg Q) zero_le_one).mp <| by
    have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]; simp
    rw [sq, ← l2_opNorm_conjTranspose_mul_self Q, conjTranspose_eq_transpose_of_trivial, hQ, h1,
      one_pow]

private lemma isBinaryFloat_binary16_of_mem {x : ℝ}
    (hx : x = 0 ∨ x = 1081 ∨ x = 1440 ∨ x = 1921) :
    FloatingPoint.IsBinaryFloat FloatingPoint.binary16Precision x := by
  rw [show FloatingPoint.binary16Precision = 11 from rfl, FloatingPoint.isBinaryFloat_iff]
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨10, 1081, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨10, 1440, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨10, 1921, by norm_num, by norm_num, by norm_num⟩

/-- **Deterministic IEEE `binary16` counterexample to the unguarded first-order deterministic
Nyström bound**: there exist a `2 × 2` strictly positive definite matrix `A` whose entries are
exact IEEE `binary16` floats (`∀ i j, IsBinaryFloat binary16Precision (A i j)`, with
`‖A‖ = 3001 < 65504`), an orthonormal `2 × 1` sketch `G = Q` (`orthonormalFactor _ G = Q`), and
valid IEEE `binary16` `flMatMul` rounding schedules `|δ|, |η| ≤ FloatingPoint.binary16UnitRoundoff`
such that `perturbedNystromGram A Q Δ` is strictly positive definite, yet
`‖A - perturbedPsdNystromApprox A Q Δ‖` strictly exceeds the unguarded `ratio * (2 + ratio)`
first-order bound. -/
theorem exists_counterexample_firstOrder_bound_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hApd : A.PosDef) (G : Matrix (Fin 2) (Fin 1) ℝ)
      (δ η : Fin 2 → Fin 1 → Fin 2 → ℝ),
      (∀ i j, FloatingPoint.IsBinaryFloat FloatingPoint.binary16Precision (A i j)) ∧
      ‖A‖ < 65504 ∧ Gᵀ * G = 1 ∧ orthonormalFactor (by decide : 1 ≤ 2) G = G ∧
      0 < (toEuclideanLin ((topEigenvectors hApd.posSemidef (by decide : 1 ≤ 2))ᵀ *
            G)).singularValues 0 ∧
      (∀ i j m, |δ i j m| ≤ FloatingPoint.binary16UnitRoundoff) ∧
      (∀ i j m, |η i j m| ≤ FloatingPoint.binary16UnitRoundoff) ∧
      let Q := orthonormalFactor (by decide : 1 ≤ 2) G
      let Δ := FloatingPoint.flMatMul A Q δ η - A * Q
      (perturbedNystromGram A Q Δ).PosDef ∧
      let ratio := Real.sqrt (l2PinvCondNumber (A.truncatedSVD 1)) * ‖G‖ /
        (toEuclideanLin ((topEigenvectors hApd.posSemidef (by decide : 1 ≤ 2))ᵀ *
          G)).singularValues 0
      ‖A - psdNystromApprox A Q‖ +
          nystromFinPrecEstimate (Real.sqrt 1) 2 FloatingPoint.binary16UnitRoundoff A *
            ratio * (2 + ratio) <
        ‖A - perturbedPsdNystromApprox A Q Δ‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1921 : ℝ), 1440], ![1440, 1081]]
  have hA_bf : ∀ i j, FloatingPoint.IsBinaryFloat FloatingPoint.binary16Precision (A i j) :=
    fun i j ↦ isBinaryFloat_binary16_of_mem (by fin_cases i <;> fin_cases j <;> simp [A])
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(4 / 5 : ℝ), -3 / 5], ![3 / 5, 4 / 5]]
  have hPtP : Pᵀ * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hPPt : P * Pᵀ = 1 := _root_.mul_eq_one_comm.mp hPtP
  have hA_decomp : A = P * diagonal ![(3001 : ℝ), 1] * Pᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_two] <;> norm_num
  have hApd : A.PosDef := by
    rw [show A = (Pᵀ)ᴴ * diagonal ![(3001 : ℝ), 1] * Pᵀ by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hA_decomp]]
    exact (PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num).conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr (isUnit_iff_exists_inv'.mpr ⟨P, hPPt⟩))
  have hP_mem : P ∈ unitaryGroup (Fin 2) ℝ := mem_unitaryGroup_iff'.mpr
    (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hPtP)
  have hPt_mem : Pᵀ ∈ unitaryGroup (Fin 2) ℝ := mem_unitaryGroup_iff'.mpr (by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      using hPPt)
  have hA_sv0 : (toEuclideanLin A).singularValues 0 = 3001 := by
    simpa using singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A
      ![(3001 : ℝ), 1] (fun i ↦ by fin_cases i <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
      ⟨P, hP_mem⟩ ⟨Pᵀ, hPt_mem⟩ hA_decomp ⟨0, by decide⟩
  have hA_norm : ‖A‖ = 3001 :=
    (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin A)).trans hA_sv0
  have hcond : l2PinvCondNumber (A.truncatedSVD 1) = 1 := by
    rw [l2PinvCondNumber_truncatedSVD (by decide) (by rw [hA_sv0]; norm_num), hA_norm, hA_sv0]
    norm_num
  let q0 : ℝ := -7701 / 12701
  let q1 : ℝ := 10100 / 12701
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![q0], ![q1]]
  have hGtG : Gᵀ * G = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [G, q0, q1, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hG_norm : ‖G‖ = 1 := norm_eq_one_of_transpose_mul_self_eq_one hGtG
  have hortho_G : orthonormalFactor (by decide : 1 ≤ 2) G = G := by
    obtain ⟨hmul, _⟩ := orthonormalFactor_mul_sqrt (by decide : 1 ≤ 2) (hGtG ▸ PosDef.one)
    have hsqrt1 : CFC.sqrt (Gᵀ * G) = 1 := by
      rw [hGtG, CFC.sqrt_eq_iff 1 1 PosSemidef.one.nonneg PosSemidef.one.nonneg, Matrix.mul_one]
    rwa [hsqrt1, Matrix.mul_one] at hmul
  let W₁ := topEigenvectors hApd.posSemidef (by decide : 1 ≤ 2)
  have hW₁_sv : (toEuclideanLin (W₁ᵀ * G)).singularValues 0 = 504 / 63505 := by
    let U := sortedEigenmatrix hApd.posSemidef
    have hAU : A * U = U * diagonal (fun i : Fin 2 ↦ (toEuclideanLin A).singularValues i) := by
      calc A * U = U * diagonal (fun i : Fin 2 ↦ (toEuclideanLin A).singularValues i) *
            (Uᵀ * U) := by
            conv_lhs => rw [sortedEigenmatrix_spec hApd.posSemidef]
            simp only [U, Matrix.mul_assoc]
        _ = _ := by rw [transpose_sortedEigenmatrix_mul_self, Matrix.mul_one]
    have hw_eq0 : 1921 * W₁ 0 0 + 1440 * W₁ 1 0 = 3001 * W₁ 0 0 := by
      have h0 := congr_fun₂ hAU 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal] at h0
      simp only [Fin.val_zero, hA_sv0, mul_comm (U 0 0)] at h0
      simpa [A, W₁, U, topEigenvectors_def] using h0
    have hw_unit : W₁ 0 0 ^ 2 + W₁ 1 0 ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using
        congr_fun₂ (transpose_topEigenvectors_mul_self hApd.posSemidef (by decide : 1 ≤ 2)) 0 0
    have hw_rel : W₁ 0 0 = (4 / 3 : ℝ) * W₁ 1 0 := by linarith
    have hw1_sq : W₁ 1 0 ^ 2 = (3 / 5 : ℝ) ^ 2 := by rw [hw_rel] at hw_unit; nlinarith
    rw [singularValues_zero_fin_one]
    have hdot : (W₁ᵀ * G) 0 0 = W₁ 0 0 * q0 + W₁ 1 0 * q1 := by
      simp [G, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hdot, hw_rel]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw1_sq with hpos | hneg
    · rw [hpos]; norm_num [q0, q1]
    · rw [hneg]; norm_num [q0, q1]
  let r : ℝ :=
    ((191797321 / 161315401 : ℝ) - 1 / 10000) / (448205173321 / 161315401 : ℝ)
  have hr_pos : 0 < r := by norm_num [r]
  have hr_le : r ≤ FloatingPoint.binary16UnitRoundoff := by
    rw [FloatingPoint.binary16UnitRoundoff_eq]; norm_num [r]
  let δ : Fin 2 → Fin 1 → Fin 2 → ℝ := fun i _ m ↦ if i = m then -r else r
  let η : Fin 2 → Fin 1 → Fin 2 → ℝ := 0
  have hδ_bound : ∀ i j m, |δ i j m| ≤ FloatingPoint.binary16UnitRoundoff := fun i _ m ↦ by
    dsimp only [δ]; split_ifs
    · rw [abs_neg, abs_of_pos hr_pos]; exact hr_le
    · rw [abs_of_pos hr_pos]; exact hr_le
  have hη_bound : ∀ i j m, |η i j m| ≤ FloatingPoint.binary16UnitRoundoff := fun _ _ _ ↦ by
    dsimp only [η]; simp [FloatingPoint.binary16UnitRoundoff_eq]
  let Δ : Matrix (Fin 2) (Fin 1) ℝ := FloatingPoint.flMatMul A G δ η - A * G
  have hΔ_eq : Δ = Matrix.of ![![(-1921 * q0 + 1440 * q1) * r],
      ![(1440 * q0 - 1081 * q1) * r]] := by
    ext i j; fin_cases j
    dsimp only [Δ, η]; rw [Matrix.sub_apply, FloatingPoint.flMatMul_apply, FloatingPoint.flDot_def]
    change FloatingPoint.flSum _ 0 - (A * G) i 0 = _
    rw [FloatingPoint.flSum_zero_pert]
    fin_cases i <;> simp [A, G, δ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hB_eq : perturbedNystromGram A G Δ = (1 / 10000 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [perturbedNystromGram_def, symmetrizedSketchPerturb_def, hΔ_eq]
    ext i j; fin_cases i; fin_cases j
    simp [A, G, q0, q1, r, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hB_pd : (perturbedNystromGram A G Δ).PosDef :=
    hB_eq ▸ PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10000)
  have hB_inv : (perturbedNystromGram A G Δ)⁻¹ =
      (10000 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_eq_right_inv (by rw [hB_eq, smul_mul_smul_comm, one_mul]; norm_num)
  have hlhs_gt : (3000000 : ℝ) < ‖A - perturbedPsdNystromApprox A G Δ‖ := by
    refine lt_of_lt_of_le ?_ (abs_entry_le_l2_opNorm (A - perturbedPsdNystromApprox A G Δ) 0 0)
    rw [perturbedPsdNystromApprox_eq_inv hB_pd.isUnit, hB_inv, hΔ_eq]
    simp only [A, G, q0, q1, r, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, transpose_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    norm_num
  have hrhs_lt : ‖A - psdNystromApprox A G‖ +
      nystromFinPrecEstimate (Real.sqrt 1) 2 FloatingPoint.binary16UnitRoundoff A *
        (Real.sqrt (l2PinvCondNumber (A.truncatedSVD 1)) * ‖G‖ /
          (toEuclideanLin (W₁ᵀ * G)).singularValues 0) *
        (2 + Real.sqrt (l2PinvCondNumber (A.truncatedSVD 1)) * ‖G‖ /
          (toEuclideanLin (W₁ᵀ * G)).singularValues 0) < 3000000 := by
    have herr_le : ‖A - psdNystromApprox A G‖ ≤ 3001 := by
      rw [← psdNystromError_def, ← hA_norm]; exact l2_opNorm_psdNystromError_le hApd.posSemidef G
    have hsqrt2 : Real.sqrt (2 : ℕ) ≤ 3 / 2 := by rw [Nat.cast_ofNat, Real.sqrt_le_iff]; norm_num
    rw [nystromFinPrecEstimate_def, Real.sqrt_one, FloatingPoint.highamTildeGamma_one,
      FloatingPoint.gammaConst_def, FloatingPoint.binary16UnitRoundoff_eq, hcond, Real.sqrt_one,
      hG_norm, hW₁_sv, hA_norm]
    set K : ℝ := ((2 : ℝ) * (1 / 2048 : ℝ) / (1 - (2 : ℝ) * (1 / 2048 : ℝ))) * 3001 *
      (1 * 1 / (504 / 63505)) * (2 + 1 * 1 / (504 / 63505))
    have hK_nn : 0 ≤ K := by dsimp only [K]; norm_num
    have hmul_le : Real.sqrt (2 : ℕ) * ((2 : ℝ) * (1 / 2048 : ℝ) /
          (1 - (2 : ℝ) * (1 / 2048 : ℝ))) * 3001 *
        (1 * 1 / (504 / 63505)) * (2 + 1 * 1 / (504 / 63505)) ≤ (3 / 2) * K := by
      dsimp only [K]; nlinarith
    have hnum_lt : (3001 : ℝ) + (3 / 2) * K < 3000000 := by dsimp only [K]; norm_num
    linarith
  refine ⟨A, hApd, G, δ, η, hA_bf, by rw [hA_norm]; norm_num, hGtG, hortho_G,
    by rw [hW₁_sv]; norm_num, hδ_bound, hη_bound, ?_⟩
  dsimp only; simp only [hortho_G]
  exact ⟨hB_pd, hrhs_lt.trans hlhs_gt⟩

private lemma inv_sqrt_two_pi_ge_third_and_exp_one_le_three :
    (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ ∧ Real.exp 1 ≤ 3 := by
  have h2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by linarith [Real.pi_lt_four]⟩
  exact ⟨by simpa only [one_div] using
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) h2pi,
    le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))⟩

private lemma gaussianReal_Ioc_lower {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    β / 9 ≤ (gaussianReal 0 1).real (Set.Ioc 0 β) := by
  obtain ⟨hinv, he3⟩ := inv_sqrt_two_pi_ge_third_and_exp_one_le_three
  have hpdf_lb : ∀ x ∈ Set.Ioc 0 β, (1 / 9 : ℝ) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hx_sq : -(x ^ 2 / 2) ≥ -1 := by
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
    have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg]; simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos 1) he3
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(x ^ 2 / 2)) := h1.trans (Real.exp_le_exp.mpr hx_sq)
    nlinarith
  have hint : β * (1 / 9) ≤ ∫ x in Set.Ioc 0 β, gaussianPDFReal 0 1 x := by
    calc β * (1 / 9) = (1 / 9 : ℝ) * volume.real (Set.Ioc 0 β) := by
          rw [Real.volume_real_Ioc_of_le hβ0.le, sub_zero, mul_comm]
      _ ≤ ∫ x in Set.Ioc 0 β, gaussianPDFReal 0 1 x :=
          setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne hpdf_lb
            (integrable_gaussianPDFReal 0 1).integrableOn
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  linarith

private lemma gaussianReal_Ioi_one_lower :
    (1 / 27 : ℝ) ≤ (gaussianReal 0 1).real (Set.Ioi 1) := by
  obtain ⟨hinv, he3⟩ := inv_sqrt_two_pi_ge_third_and_exp_one_le_three
  have h1 := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) 1 (s := 1) (t := 1) zero_le_one
  rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
    TauCeti.Probability.gaussianPDFReal_zero_one] at h1
  have hexp_ge : (1 / 9 : ℝ) ≤ Real.exp (-(2 ^ 2 / 2 : ℝ)) := by
    rw [show -((2 : ℝ) ^ 2 / 2) = -((2 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg,
      Real.exp_nat_mul]
    simpa only [one_div] using
      one_div_le_one_div_of_le (sq_pos_of_pos (Real.exp_pos 1)) (by nlinarith [Real.exp_pos 1])
  exact (by nlinarith : (1 / 27 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 ^ 2 / 2))).trans
    h1

private noncomputable def halfOnesMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![1, 1]]

private noncomputable def hadamardOrtho : Matrix (Fin 2) (Fin 2) ℝ :=
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  Matrix.of ![![s2, s2], ![s2, -s2]]

private lemma halfOnesMatrix_props :
    let A := halfOnesMatrix
    let U := hadamardOrtho
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A.PosSemidef ∧ A.IsSymm ∧ A ≠ 0 ∧ ‖A‖ = 1 ∧
      l2PinvCondNumber (A.truncatedSVD 1) = 1 ∧
      ∀ ⦃p : ℕ⦄, 1 ≤ p → ∀ i j, FloatingPoint.IsBinaryFloat p (A i j) := by
  let A := halfOnesMatrix
  let U := hadamardOrtho
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  have hs2_sq : s2 ^ 2 = 1 / 2 := by
    dsimp only [s2]; rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hUtU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, hadamardOrtho, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination 2 * hs2_sq
  have hUUt : U * Uᵀ = 1 := _root_.mul_eq_one_comm.mp hUtU
  have hA_decomp : A = U * diagonal ![(1 : ℝ), 0] * Uᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, halfOnesMatrix, U, hadamardOrtho, Matrix.mul_apply, vecMul_diagonal,
        Fin.sum_univ_two] <;>
      linear_combination -hs2_sq
  have hA_psd : A.PosSemidef := by
    rw [show A = (Uᵀ)ᴴ * diagonal ![(1 : ℝ), 0] * Uᵀ by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hA_decomp]]
    exact (PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num).mul_mul_conjTranspose_same U
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A, halfOnesMatrix] using congr_fun₂ h 0 0
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℝ := mem_unitaryGroup_iff'.mpr
    (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hUtU)
  have hUt_mem : Uᵀ ∈ unitaryGroup (Fin 2) ℝ := mem_unitaryGroup_iff'.mpr (by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      using hUUt)
  have hA_sv0 : (toEuclideanLin A).singularValues 0 = 1 := by
    simpa using singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A ![(1 : ℝ), 0]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
      ⟨U, hU_mem⟩ ⟨Uᵀ, hUt_mem⟩ hA_decomp ⟨0, by decide⟩
  have hA_norm : ‖A‖ = 1 :=
    (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin A)).trans hA_sv0
  have hcond : l2PinvCondNumber (A.truncatedSVD 1) = 1 := by
    rw [l2PinvCondNumber_truncatedSVD (by decide) (by rw [hA_sv0]; norm_num), hA_norm, hA_sv0]
    norm_num
  have hA_float : ∀ ⦃p : ℕ⦄, 1 ≤ p → ∀ i j, FloatingPoint.IsBinaryFloat p (A i j) :=
    fun p hp i j ↦ by
      have hentry : A i j = (2 : ℝ) ^ (-1 : ℤ) := by
        fin_cases i <;> fin_cases j <;> simp [A, halfOnesMatrix]
      rw [hentry]; exact FloatingPoint.isBinaryFloat_zpow_two hp (-1)
  exact ⟨hUtU, hUUt, hA_psd, hA_psd.isHermitian.isSymm, hA_ne, hA_norm, hcond, hA_float⟩

private noncomputable def halfOnesDelta (u_p : ℝ) (G : Matrix (Fin 2) (Fin 1) ℝ) :
    Matrix (Fin 2) (Fin 1) ℝ :=
  let Q := orthonormalFactor (by decide : 1 ≤ 2) G
  FloatingPoint.flMatMul halfOnesMatrix Q (fun i _ r ↦ if i = r then u_p else -u_p) 0 -
    halfOnesMatrix * Q

private lemma halfOnesDelta_eq_and_gram_posDef {u_p : ℝ} (hu_pos : 0 < u_p) (hu1 : u_p ≤ 1)
    (G : Matrix (Fin 2) (Fin 1) ℝ) :
    let q := orthonormalFactor (by decide : 1 ≤ 2) G
    halfOnesDelta u_p G = Matrix.of
      ![![(u_p / 2) * (q 0 0 - q 1 0)], ![-(u_p / 2) * (q 0 0 - q 1 0)]] ∧
    perturbedNystromGram halfOnesMatrix q (halfOnesDelta u_p G) =
      (((q 0 0 + q 1 0) ^ 2 / 2 + u_p * (q 0 0 - q 1 0) ^ 2 / 2) : ℝ) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    (perturbedNystromGram halfOnesMatrix q (halfOnesDelta u_p G)).PosDef := by
  let q := orthonormalFactor (by decide : 1 ≤ 2) G
  have hΔ : halfOnesDelta u_p G = Matrix.of
      ![![(u_p / 2) * (q 0 0 - q 1 0)], ![-(u_p / 2) * (q 0 0 - q 1 0)]] := by
    ext i j; fin_cases j
    dsimp only [halfOnesDelta]
    rw [Matrix.sub_apply, FloatingPoint.flMatMul_apply, FloatingPoint.flDot_def]
    change FloatingPoint.flSum _ 0 - (halfOnesMatrix * q) i 0 = _
    rw [FloatingPoint.flSum_zero_pert]
    fin_cases i <;> simp [halfOnesMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hgram : perturbedNystromGram halfOnesMatrix q (halfOnesDelta u_p G) =
      (((q 0 0 + q 1 0) ^ 2 / 2 + u_p * (q 0 0 - q 1 0) ^ 2 / 2) : ℝ) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [perturbedNystromGram_def, symmetrizedSketchPerturb_def, hΔ]
    ext i j; fin_cases i; fin_cases j; simp [halfOnesMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hunit : q 0 0 ^ 2 + q 1 0 ^ 2 = 1 := by
    simpa [q, Matrix.mul_apply, Fin.sum_univ_two, sq] using
      congr_fun₂ (transpose_orthonormalFactor_mul_self (by decide : 1 ≤ 2) G) 0 0
  have hsum_sq : (q 0 0 + q 1 0) ^ 2 + (q 0 0 - q 1 0) ^ 2 = 2 := by linarith
  exact ⟨hΔ, hgram, hgram ▸ PosDef.one.smul
    (hu_pos.trans_le (by nlinarith [sq_nonneg (q 0 0 + q 1 0)]))⟩

private lemma halfOnesMatrix_badEvent_error_lb {u_p β : ℝ} (hu_pos : 0 < u_p) (hu1 : u_p ≤ 1)
    {G : Matrix (Fin 2) (Fin 1) ℝ} (hz1_pos : 0 < (hadamardOrthoᵀ * G) 0 0)
    (hz1_le : (hadamardOrthoᵀ * G) 0 0 ≤ β) (hz2_gt : 1 < (hadamardOrthoᵀ * G) 1 0) :
    let Q := orthonormalFactor (by decide : 1 ≤ 2) G
    psdNystromApprox halfOnesMatrix Q = halfOnesMatrix ∧
      u_p / (β ^ 2 + u_p) ≤
        ‖halfOnesMatrix - perturbedPsdNystromApprox halfOnesMatrix Q (halfOnesDelta u_p G)‖ := by
  let A := halfOnesMatrix
  let U := hadamardOrtho
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  have hs2_sq : s2 ^ 2 = 1 / 2 := by
    dsimp only [s2]; rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  let u₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![s2], ![s2]]
  let u₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![s2], ![-s2]]
  have hu₁_tr_u₁ : u₁ᵀ * u₁ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [u₁, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination 2 * hs2_sq
  have hu₁_tr_u₂ : u₁ᵀ * u₂ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [u₁, u₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_rank1 : A = u₁ * u₁ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, halfOnesMatrix, u₁, Matrix.mul_apply] <;>
      linear_combination -hs2_sq
  obtain ⟨hUtU, hUUt, _, _, _, _, _, _⟩ := halfOnesMatrix_props
  obtain ⟨hΔ_eval, hgram_formula, hgram_pd⟩ := halfOnesDelta_eq_and_gram_posDef hu_pos hu1 G
  let Q := orthonormalFactor (by decide : 1 ≤ 2) G
  set z1 : ℝ := (Uᵀ * G) 0 0
  set z2 : ℝ := (Uᵀ * G) 1 0
  have hG_from_z : G = U * Matrix.of ![![z1], ![z2]] := by
    have h2 : Matrix.of ![![z1], ![z2]] = Uᵀ * G := by ext i j; fin_cases j; fin_cases i <;> rfl
    rw [h2, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
  have hG_lin : G = z1 • u₁ + z2 • u₂ := by
    rw [hG_from_z]; ext i j; fin_cases j; fin_cases i <;>
      simp [U, hadamardOrtho, s2, u₁, u₂, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let r_G : ℝ := Real.sqrt (z1 ^ 2 + z2 ^ 2)
  have hrG_pos : 0 < r_G := Real.sqrt_pos.mpr (by nlinarith)
  have hGtG_r : Gᵀ * G = (r_G ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have htr : Gᵀ * G = (Matrix.of ![![z1], ![z2]])ᵀ * (Uᵀ * U) * Matrix.of ![![z1], ![z2]] := by
      conv_lhs => rw [hG_from_z]
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [htr, hUtU, Matrix.mul_one, Real.sq_sqrt (by positivity)]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hGtG_pd : (Gᵀ * G).PosDef := hGtG_r ▸ PosDef.one.smul (sq_pos_of_pos hrG_pos)
  have hQ_scale : Q = r_G⁻¹ • G := by
    obtain ⟨hmul, _⟩ := orthonormalFactor_mul_sqrt (by decide : 1 ≤ 2) hGtG_pd
    have hsqrt_G : CFC.sqrt (Gᵀ * G) = r_G • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [CFC.sqrt_eq_iff _ _ hGtG_pd.posSemidef.nonneg
        (PosDef.one.smul hrG_pos).posSemidef.nonneg, hGtG_r, smul_mul_smul_comm, one_mul, sq]
    rw [hsqrt_G, Matrix.mul_smul, Matrix.mul_one] at hmul
    simpa only [Q, inv_smul_smul₀ hrG_pos.ne'] using congrArg (fun M ↦ r_G⁻¹ • M) hmul
  have hQ_lin : Q = (r_G⁻¹ * z1) • u₁ + (r_G⁻¹ * z2) • u₂ := by
    rw [hQ_scale, hG_lin, smul_add, smul_smul, smul_smul]
  have hAQ_eq : A * Q = (r_G⁻¹ * z1) • u₁ := by
    rw [hA_rank1, hQ_lin, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc,
      hu₁_tr_u₁, Matrix.mul_one, Matrix.mul_assoc, hu₁_tr_u₂, Matrix.mul_zero, smul_zero, add_zero]
  have hΔ_lin : halfOnesDelta u_p G = (u_p * r_G⁻¹ * z2) • u₂ := by
    rw [hΔ_eval, show orthonormalFactor (by decide : 1 ≤ 2) G = Q from rfl, hQ_lin]
    ext i j; fin_cases j; fin_cases i <;> simp [u₁, u₂] <;> ring
  have hq1_sq : (Q 0 0 + Q 1 0) ^ 2 / 2 = (r_G⁻¹ * z1) ^ 2 := by
    have h0 := congr_fun₂ hQ_lin 0 0
    have h1 := congr_fun₂ hQ_lin 1 0
    simp only [Matrix.add_apply, Matrix.smul_apply, u₁, u₂, of_apply, cons_val_zero, cons_val_one,
      smul_eq_mul] at h0 h1
    rw [h0, h1]; linear_combination 2 * (r_G⁻¹ * z1) ^ 2 * hs2_sq
  have hq2_sq : (Q 0 0 - Q 1 0) ^ 2 / 2 = (r_G⁻¹ * z2) ^ 2 := by
    have h0 := congr_fun₂ hQ_lin 0 0
    have h1 := congr_fun₂ hQ_lin 1 0
    simp only [Matrix.add_apply, Matrix.smul_apply, u₁, u₂, of_apply, cons_val_zero, cons_val_one,
      smul_eq_mul] at h0 h1
    rw [h0, h1]; linear_combination 2 * (r_G⁻¹ * z2) ^ 2 * hs2_sq
  have hexact_A : psdNystromApprox A Q = A := by
    have hQAQ : Qᵀ * A * Q = ((r_G⁻¹ * z1) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.mul_assoc, hAQ_eq, hQ_lin, transpose_add, transpose_smul, transpose_smul,
        Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        hu₁_tr_u₁, smul_smul, sq]
      have hu₂_tr_u₁ : u₂ᵀ * u₁ = 0 := by
        rw [← transpose_zero, ← hu₁_tr_u₂, transpose_mul, transpose_transpose]
      rw [hu₂_tr_u₁, smul_zero, smul_zero, add_zero]
    have hc_pos : 0 < (r_G⁻¹ * z1) ^ 2 := by positivity
    have hQAQ_inv : (Qᵀ * A * Q)⁻¹ = ((r_G⁻¹ * z1) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      inv_eq_right_inv (by rw [hQAQ, smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hc_pos.ne',
        one_smul])
    rw [psdNystromApprox_def, IsUnit.pinv_eq_inv (hQAQ ▸ PosDef.one.smul hc_pos).isUnit,
      hQAQ_inv, hAQ_eq, transpose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [show r_G⁻¹ * z1 * (((r_G⁻¹ * z1) ^ 2)⁻¹ * (r_G⁻¹ * z1)) = 1 by
      rw [mul_comm (((r_G⁻¹ * z1) ^ 2)⁻¹), ← mul_assoc, ← sq, mul_inv_cancel₀ hc_pos.ne'],
      one_smul, ← hA_rank1]
  refine ⟨hexact_A, ?_⟩
  let M_err := A - perturbedPsdNystromApprox A Q (halfOnesDelta u_p G)
  have hu₁_norm : ‖u₁‖ = 1 := norm_eq_one_of_transpose_mul_self_eq_one hu₁_tr_u₁
  have hu₁t_norm : ‖u₁ᵀ‖ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (l2_opNorm_conjTranspose u₁).trans hu₁_norm
  have hproj_le : |(u₁ᵀ * M_err * u₁) 0 0| ≤ ‖M_err‖ :=
    (abs_entry_le_l2_opNorm _ 0 0).trans <|
      (l2_opNorm_mul _ _).trans <| (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
        (norm_nonneg _)).trans_eq (by rw [hu₁t_norm, hu₁_norm, one_mul, mul_one])
  let bg : ℝ := r_G⁻¹ ^ 2 * (z1 ^ 2 + u_p * z2 ^ 2)
  have hbg_pos : 0 < bg := by positivity
  have hgram_bg : perturbedNystromGram A Q (halfOnesDelta u_p G) =
      bg • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show perturbedNystromGram A Q (halfOnesDelta u_p G) = _ from hgram_formula]
    congr 1; change (Q 0 0 + Q 1 0) ^ 2 / 2 + u_p * (Q 0 0 - Q 1 0) ^ 2 / 2 = bg
    rw [mul_div_assoc, hq1_sq, hq2_sq]; dsimp only [bg]; ring
  have hgram_inv : (perturbedNystromGram A Q (halfOnesDelta u_p G))⁻¹ =
      bg⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_eq_right_inv (by rw [hgram_bg, smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hbg_pos.ne',
      one_smul])
  have hu₁Y : u₁ᵀ * (A * Q + halfOnesDelta u_p G) =
      (r_G⁻¹ * z1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hAQ_eq, hΔ_lin, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hu₁_tr_u₁,
      hu₁_tr_u₂, smul_zero, add_zero]
  have hYu₁ : (A * Q + halfOnesDelta u_p G)ᵀ * u₁ =
      (r_G⁻¹ * z1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simpa only [transpose_mul, transpose_transpose, transpose_smul, transpose_one] using
      congrArg transpose hu₁Y
  have hproj_val : (u₁ᵀ * M_err * u₁) 0 0 = u_p * z2 ^ 2 / (z1 ^ 2 + u_p * z2 ^ 2) := by
    dsimp only [M_err]
    rw [Matrix.mul_sub, Matrix.sub_mul, perturbedPsdNystromApprox_eq_inv hgram_pd.isUnit, hgram_inv]
    have h1 : u₁ᵀ * A * u₁ = 1 := by
      rw [hA_rank1, ← Matrix.mul_assoc, hu₁_tr_u₁, Matrix.one_mul, hu₁_tr_u₁]
    have h2 : u₁ᵀ * ((A * Q + halfOnesDelta u_p G) * (bg⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (A * Q + halfOnesDelta u_p G)ᵀ) * u₁ =
        ((r_G⁻¹ * z1) ^ 2 * bg⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      calc u₁ᵀ * ((A * Q + halfOnesDelta u_p G) * (bg⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
              (A * Q + halfOnesDelta u_p G)ᵀ) * u₁
          = (u₁ᵀ * (A * Q + halfOnesDelta u_p G)) * (bg⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
              ((A * Q + halfOnesDelta u_p G)ᵀ * u₁) := by simp only [Matrix.mul_assoc]
        _ = ((r_G⁻¹ * z1) ^ 2 * bg⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
            rw [hu₁Y, hYu₁, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, one_mul]
            congr 1; ring
    rw [h1, h2, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    dsimp only [bg]
    have hr_ne : r_G⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hrG_pos.ne')
    have hden_ne : z1 ^ 2 + u_p * z2 ^ 2 ≠ 0 := by positivity
    field_simp [hr_ne, hden_ne]; ring
  have hrat_mono : u_p / (β ^ 2 + u_p) ≤ u_p * z2 ^ 2 / (z1 ^ 2 + u_p * z2 ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hz1_sq : z1 ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hz1_pos.le hz1_le 2
    have hz2_sq : 1 ≤ z2 ^ 2 := by nlinarith
    have h1 : z1 ^ 2 ≤ z2 ^ 2 * β ^ 2 := by nlinarith
    nlinarith
  exact (hrat_mono.trans_eq hproj_val.symm).trans ((le_abs_self _).trans hproj_le)

private lemma exists_alpha_inv_counterexample_params {c₁ c : ℝ} (hc₁ : 0 < c₁) (hc : 0 < c) :
    ∃ (α t β : ℝ) (p : ℕ),
      0 < α ∧ 0 ≤ t ∧ 0 < β ∧ β ≤ 1 ∧ 1 ≤ p ∧
      c * (2 : ℝ) * FloatingPoint.unitRoundoff p < 1 ∧
      Real.exp (-t ^ 2 / 2) + c₁ * α < β / 243 ∧
      α⁻¹ * Real.sqrt 2 * (1 : ℝ) * (Real.sqrt 2 + Real.sqrt 1 + t) ^ 2 *
          FloatingPoint.highamTildeGamma c 2 (FloatingPoint.unitRoundoff p) <
        FloatingPoint.unitRoundoff p / (β ^ 2 + FloatingPoint.unitRoundoff p) := by
  let C' : ℝ := max c₁ 1
  have hC_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right c₁ 1)
  have hc₁_le_C : c₁ ≤ C' := le_max_left c₁ 1
  let m : ℝ := 2 + 108000 * C' / c₁ + 256000 * c * C'
  have hm_ge2 : 2 ≤ m := by
    have h1 : 0 ≤ 108000 * C' / c₁ := by positivity
    have h2 : 0 ≤ 256000 * c * C' := by positivity
    dsimp only [m]; linarith
  have hm_pos : 0 < m := by linarith
  let β : ℝ := 1 / m ^ 4
  have hβ_pos : 0 < β := by positivity
  have hβ_le1 : β ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  let α : ℝ := β / (500 * C')
  have hα_pos : 0 < α := div_pos hβ_pos (by positivity)
  obtain ⟨p, hp_gt⟩ := exists_nat_gt (max 1 (max (4 * c) (m ^ 8)))
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) < p := (le_max_left 1 _).trans_lt hp_gt
    exact_mod_cast Nat.one_le_of_lt (by exact_mod_cast (show (0 : ℝ) < p by linarith))
  set u_p : ℝ := FloatingPoint.unitRoundoff p
  have hu_pos : 0 < u_p := FloatingPoint.unitRoundoff_pos p
  have hu_lt_inv : u_p < ((p : ℝ))⁻¹ := by
    rw [show u_p = ((2 : ℝ) ^ p)⁻¹ by
      dsimp only [u_p]; rw [FloatingPoint.unitRoundoff_def, _root_.zpow_neg, zpow_natCast]]
    exact inv_strictAnti₀ (by exact_mod_cast hp1) (by exact_mod_cast Nat.lt_two_pow_self (n := p))
  have hcu_le : c * (2 : ℝ) * u_p ≤ 1 / 2 := by
    have h4c : 4 * c < (p : ℝ) := ((le_max_left _ _).trans (le_max_right 1 _)).trans_lt hp_gt
    calc c * 2 * u_p ≤ c * 2 * (4 * c)⁻¹ :=
          mul_le_mul_of_nonneg_left (hu_lt_inv.le.trans (inv_anti₀ (by positivity) h4c.le))
            (by positivity)
      _ = 1 / 2 := by field_simp [hc.ne']; ring
  have hu_lt_β2 : u_p < β ^ 2 := by
    have hm8 : m ^ 8 < (p : ℝ) := ((le_max_right _ _).trans (le_max_right 1 _)).trans_lt hp_gt
    simpa only [β, one_div, inv_pow, ← pow_mul] using
      hu_lt_inv.trans_le (inv_anti₀ (by positivity) hm8.le)
  have hlhs_strict : (m ^ 8 / 2) * u_p < u_p / (β ^ 2 + u_p) := by
    refine (le_of_eq ?_).trans_lt
      (div_lt_div_of_pos_left hu_pos (by positivity) (by linarith : β ^ 2 + u_p < 2 * β ^ 2))
    dsimp only [β]; field_simp [hm_pos.ne']
  have hrhs_upper : α⁻¹ * Real.sqrt 2 * (1 : ℝ) * (Real.sqrt 2 + Real.sqrt 1 + m) ^ 2 *
      FloatingPoint.highamTildeGamma c 2 u_p ≤ (64000 * c * C' * m ^ 6) * u_p := by
    rw [Real.sqrt_one, mul_one]
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have ht_le : Real.sqrt 2 + 1 + m ≤ 4 * m := by linarith
    have ht_sq : (Real.sqrt 2 + 1 + m) ^ 2 ≤ 16 * m ^ 2 :=
      (pow_le_pow_left₀ (by positivity) ht_le 2).trans_eq (by ring)
    have hgam_le : FloatingPoint.highamTildeGamma c 2 u_p ≤ 4 * c * u_p := by
      rw [FloatingPoint.highamTildeGamma_def, Nat.cast_ofNat,
        div_le_iff₀ (by linarith [hcu_le] : 0 < 1 - c * 2 * u_p)]
      have hhalf : (1 / 2 : ℝ) ≤ 1 - c * 2 * u_p := by linarith [hcu_le]
      have h4cu : 0 ≤ 4 * c * u_p := by positivity
      nlinarith
    rw [show α⁻¹ = 500 * C' * m ^ 4 by dsimp only [α, β]; field_simp [hm_pos.ne', hC_pos.ne']]
    have h2 : (500 * C' * m ^ 4 * Real.sqrt 2) * (Real.sqrt 2 + 1 + m) ^ 2 ≤
        (500 * C' * m ^ 4 * 2) * (16 * m ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq2 (by positivity)) ht_sq (by positivity)
        (by positivity)
    have hcu_lt1 : c * ((2 : ℕ) : ℝ) * u_p < 1 := by rw [Nat.cast_ofNat]; linarith [hcu_le]
    exact (mul_le_mul h2 hgam_le
      (FloatingPoint.highamTildeGamma_nonneg hc.le hu_pos.le hcu_lt1)
      (by positivity)).trans_eq (by ring)
  have hcoeff_lt : (64000 * c * C' * m ^ 6) * u_p < (m ^ 8 / 2) * u_p := by
    refine mul_lt_mul_of_pos_right ?_ hu_pos
    have hm_gt : 128000 * c * C' < m := by
      have hdiv : 0 < 108000 * C' / c₁ := by positivity
      have hcc : 0 < c * C' := by positivity
      dsimp only [m]; linarith
    have hm2_gt : 128000 * c * C' < m ^ 2 := hm_gt.trans_le (by nlinarith)
    have hstep : 128000 * c * C' * m ^ 6 < m ^ 2 * m ^ 6 :=
      mul_lt_mul_of_pos_right hm2_gt (by positivity)
    have hpow : m ^ 2 * m ^ 6 = m ^ 8 := by ring
    linarith
  have hfail_ub : Real.exp (-m ^ 2 / 2) + c₁ * α ≤ β / 250 := by
    have hexp_lb : m ^ 6 / 216 ≤ Real.exp (m ^ 2 / 2) := by
      have hlin : m ^ 2 / 6 ≤ Real.exp (m ^ 2 / 6) :=
        (le_add_of_nonneg_right zero_le_one).trans
          (by simpa only [add_comm] using Real.add_one_le_exp (m ^ 2 / 6))
      calc m ^ 6 / 216 = (m ^ 2 / 6) ^ 3 := by ring
        _ ≤ (Real.exp (m ^ 2 / 6)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
        _ = Real.exp (m ^ 2 / 2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp_ub : Real.exp (-m ^ 2 / 2) ≤ 216 / m ^ 6 := by
      rw [neg_div, Real.exp_neg]
      simpa only [one_div, inv_div] using one_div_le_one_div_of_le (by positivity) hexp_lb
    have h216_le : 216 / m ^ 6 ≤ β / 500 := by
      dsimp only [β]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm_gt : 108000 ≤ m := by
        have hdiv_ge : 108000 ≤ 108000 * C' / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
        have hcc : 0 ≤ 256000 * c * C' := by positivity
        dsimp only [m]; linarith
      have h108 : 108000 ≤ m ^ 2 := by nlinarith
      have hm4_pos : 0 ≤ m ^ 4 := by positivity
      have hstep : 108000 * m ^ 4 ≤ m ^ 2 * m ^ 4 := mul_le_mul_of_nonneg_right h108 hm4_pos
      have hm6 : m ^ 2 * m ^ 4 = m ^ 6 := by ring
      linarith
    have hc₁α_le : c₁ * α ≤ β / 500 := by
      dsimp only [α]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : (500 * β) * c₁ ≤ (500 * β) * C' :=
        mul_le_mul_of_nonneg_left hc₁_le_C (by positivity)
      linarith
    linarith
  exact ⟨α, m, β, p, hα_pos, hm_pos.le, hβ_pos, hβ_le1, hp1, by linarith [hcu_le],
    hfail_ub.trans_lt (by linarith), (hrhs_upper.trans_lt hcoeff_lt).trans hlhs_strict⟩

/-- **Universal-`c₁` probabilistic Gaussian counterexample to the linear `α⁻¹` finite-precision
Nyström error exponent**: on the binary-exact `2 × 2` symmetric positive semidefinite matrix
`A = (1 / 2) • ![![1, 1], ![1, 1]]` (`∀ p ≥ 1, IsBinaryFloat p (A i j)`), for **every** constant
`c₁ > 0` and **every** Higham constant `c > 0`, there exist `α > 0`, `t ≥ 0`, integer precision
`p ≥ 1` (`u_p = FloatingPoint.unitRoundoff p`, `c * 2 * u_p < 1`), and measurable `flMatMul`
schedules `|δ|, |η| ≤ u_p` such that `(perturbedNystromGram A (Q G) (Δ G)).PosDef` holds for **all**
`G`, yet the Gaussian failure probability of the linear-`α⁻¹` bound strictly exceeds
`exp (-t² / 2) + c₁ * α`. -/
theorem exists_counterexample_finitePrecisionError_alpha_inv_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ A.IsSymm ∧ A ≠ 0 ∧ ‖A‖ = 1 ∧ l2PinvCondNumber (A.truncatedSVD 1) = 1 ∧
      (∀ ⦃p : ℕ⦄, 1 ≤ p → ∀ i j, FloatingPoint.IsBinaryFloat p (A i j)) ∧
      ∀ ⦃c₁ c : ℝ⦄, 0 < c₁ → 0 < c →
        ∃ (α t : ℝ) (p : ℕ) (δ η : Matrix (Fin 2) (Fin 1) ℝ → Fin 2 → Fin 1 → Fin 2 → ℝ),
          0 < α ∧ 0 ≤ t ∧ 1 ≤ p ∧
          c * (2 : ℝ) * FloatingPoint.unitRoundoff p < 1 ∧
          (∀ i j m, Measurable fun G ↦ δ G i j m) ∧
          (∀ i j m, Measurable fun G ↦ η G i j m) ∧
          (∀ G i j m, |δ G i j m| ≤ FloatingPoint.unitRoundoff p) ∧
          (∀ G i j m, |η G i j m| ≤ FloatingPoint.unitRoundoff p) ∧
          (∀ G, (perturbedNystromGram A (orthonormalFactor (by decide : 1 ≤ 2) G)
            (FloatingPoint.flMatMul A (orthonormalFactor (by decide : 1 ≤ 2) G) (δ G) (η G) -
              A * orthonormalFactor (by decide : 1 ≤ 2) G)).PosDef) ∧
          Real.exp (-t ^ 2 / 2) + c₁ * α <
            (TauCeti.Probability.stdGaussianMatrix 2 1).real
              {G | ‖A - psdNystromApprox A (orthonormalFactor (by decide : 1 ≤ 2) G)‖ +
                  α⁻¹ * Real.sqrt 2 * (1 : ℝ) * (Real.sqrt 2 + Real.sqrt 1 + t) ^ 2 *
                    FloatingPoint.highamTildeGamma c 2 (FloatingPoint.unitRoundoff p) * ‖A‖ *
                    l2PinvCondNumber (A.truncatedSVD 1) <
                ‖A - perturbedPsdNystromApprox A (orthonormalFactor (by decide : 1 ≤ 2) G)
                  (FloatingPoint.flMatMul A (orthonormalFactor (by decide : 1 ≤ 2) G) (δ G) (η G) -
                    A * orthonormalFactor (by decide : 1 ≤ 2) G)‖} := by
  obtain ⟨hUtU, _, hA_psd, hA_symm, hA_ne, hA_norm, hcond, hA_float⟩ := halfOnesMatrix_props
  refine ⟨halfOnesMatrix, hA_psd, hA_symm, hA_ne, hA_norm, hcond, hA_float, ?_⟩
  intro c₁ c hc₁ hc
  obtain ⟨α, t, β, p, hα_pos, ht_nn, hβ_pos, hβ_le1, hp1, hcu_lt1, hfail_lt, hparam_lt⟩ :=
    exists_alpha_inv_counterexample_params hc₁ hc
  set u_p : ℝ := FloatingPoint.unitRoundoff p
  have hu_pos : 0 < u_p := FloatingPoint.unitRoundoff_pos p
  have hu1 : u_p ≤ 1 := (FloatingPoint.unitRoundoff_le_half hp1).trans (by norm_num)
  let δ : Matrix (Fin 2) (Fin 1) ℝ → Fin 2 → Fin 1 → Fin 2 → ℝ :=
    fun _ i _ r ↦ if i = r then u_p else -u_p
  let η : Matrix (Fin 2) (Fin 1) ℝ → Fin 2 → Fin 1 → Fin 2 → ℝ := 0
  have hδ_le : ∀ G i j r, |δ G i j r| ≤ u_p := fun _ i _ r ↦ by
    dsimp only [δ]; split_ifs <;> simp [abs_of_pos hu_pos]
  have hη_le : ∀ G i j r, |η G i j r| ≤ u_p := fun _ _ _ _ ↦ by
    dsimp only [η]; simp [hu_pos.le]
  have hΔ_eq : ∀ G,
      FloatingPoint.flMatMul halfOnesMatrix (orthonormalFactor (by decide : 1 ≤ 2) G) (δ G) (η G) -
        halfOnesMatrix * orthonormalFactor (by decide : 1 ≤ 2) G = halfOnesDelta u_p G :=
    fun _ ↦ rfl
  refine ⟨α, t, p, δ, η, hα_pos, ht_nn, hp1, hcu_lt1, fun _ _ _ ↦ measurable_const,
    fun _ _ _ ↦ measurable_const, hδ_le, hη_le, ?_, ?_⟩
  · intro G; rw [hΔ_eq]; exact (halfOnesDelta_eq_and_gram_posDef hu_pos hu1 G).2.2
  · simp_rw [hΔ_eq]
    let rot : Matrix (Fin 2) (Fin 1) ℝ → ℝ × ℝ :=
      fun G ↦ ((hadamardOrthoᵀ * G) 0 0, (hadamardOrthoᵀ * G) 1 0)
    let E : Set (Matrix (Fin 2) (Fin 1) ℝ) := rot ⁻¹' (Set.Ioc 0 β ×ˢ Set.Ioi 1)
    have hE_sub : E ⊆ {G | ‖halfOnesMatrix -
          psdNystromApprox halfOnesMatrix (orthonormalFactor (by decide : 1 ≤ 2) G)‖ +
        α⁻¹ * Real.sqrt 2 * (1 : ℝ) * (Real.sqrt 2 + Real.sqrt 1 + t) ^ 2 *
          FloatingPoint.highamTildeGamma c 2 u_p * ‖halfOnesMatrix‖ *
          l2PinvCondNumber (halfOnesMatrix.truncatedSVD 1) <
        ‖halfOnesMatrix - perturbedPsdNystromApprox halfOnesMatrix
          (orthonormalFactor (by decide : 1 ≤ 2) G) (halfOnesDelta u_p G)‖} := fun G hG ↦ by
      obtain ⟨⟨hz1_pos, hz1_le⟩, hz2_gt⟩ := Set.mem_preimage.mp hG
      obtain ⟨hexact_A, herr_lb⟩ :=
        halfOnesMatrix_badEvent_error_lb hu_pos hu1 hz1_pos hz1_le (Set.mem_Ioi.mp hz2_gt)
      refine Set.mem_ofPred.mpr ?_
      rw [hexact_A, sub_self, norm_zero, zero_add, hA_norm, hcond, mul_one, mul_one]
      exact hparam_lt.trans_le herr_lb
    have hE_prob : β / 243 ≤ (TauCeti.Probability.stdGaussianMatrix 2 1).real E := by
      let e1 : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun M ↦ M 0 0
      have he1 : MeasurePreserving e1 (TauCeti.Probability.stdGaussianMatrix 1 1)
          (gaussianReal 0 1) :=
        (measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)).comp
          (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 1)
      have hmp_rot : MeasurePreserving rot (TauCeti.Probability.stdGaussianMatrix 2 1)
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        ((he1.prod he1).comp
          (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 1 1)).comp
          (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := 1) hUtU)
      have hE_eq : (TauCeti.Probability.stdGaussianMatrix 2 1).real E =
          (gaussianReal 0 1).real (Set.Ioc 0 β) * (gaussianReal 0 1).real (Set.Ioi 1) := by
        rw [measureReal_def,
          hmp_rot.measure_preimage (measurableSet_Ioc.prod measurableSet_Ioi).nullMeasurableSet,
          Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      rw [hE_eq]
      nlinarith [gaussianReal_Ioc_lower hβ_pos hβ_le1, gaussianReal_Ioi_one_lower]
    exact hfail_lt.trans_le (hE_prob.trans (measureReal_mono hE_sub))

private lemma norm_eq_one_of_ortho_four {V : Matrix (Fin 4) (Fin 4) ℝ} (hVtV : Vᵀ * V = 1) :
    ‖V‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg V) zero_le_one).mp <| by
    have h1 : ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ = 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]; simp
    rw [sq, ← l2_opNorm_conjTranspose_mul_self V, conjTranspose_eq_transpose_of_trivial, hVtV, h1,
      one_pow]

private lemma norm_conj_ortho_diagonal_four {V : Matrix (Fin 4) (Fin 4) ℝ} (hVtV : Vᵀ * V = 1)
    (hVVt : V * Vᵀ = 1) (d : Fin 4 → ℝ) :
    ‖V * diagonal d * Vᵀ‖ = ‖diagonal d‖ := by
  have hV1 : ‖V‖ = 1 := norm_eq_one_of_ortho_four hVtV
  have hVt1 : ‖Vᵀ‖ = 1 := norm_eq_one_of_ortho_four (by rw [transpose_transpose]; exact hVVt)
  refine le_antisymm ?_ ?_
  · calc ‖V * diagonal d * Vᵀ‖ ≤ ‖V * diagonal d‖ * ‖Vᵀ‖ := l2_opNorm_mul _ _
      _ ≤ ‖V‖ * ‖diagonal d‖ * ‖Vᵀ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul V (diagonal d)) (norm_nonneg _)
      _ = ‖diagonal d‖ := by rw [hV1, hVt1, one_mul, mul_one]
  · have hrev : diagonal d = Vᵀ * (V * diagonal d * Vᵀ) * V := by
      calc diagonal d = (Vᵀ * V) * diagonal d * (Vᵀ * V) := by rw [hVtV, one_mul, mul_one]
        _ = Vᵀ * (V * diagonal d * Vᵀ) * V := by simp only [Matrix.mul_assoc]
    calc ‖diagonal d‖ = ‖Vᵀ * (V * diagonal d * Vᵀ) * V‖ := by rw [← hrev]
      _ ≤ ‖Vᵀ * (V * diagonal d * Vᵀ)‖ * ‖V‖ := l2_opNorm_mul _ _
      _ ≤ ‖Vᵀ‖ * ‖V * diagonal d * Vᵀ‖ * ‖V‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖V * diagonal d * Vᵀ‖ := by rw [hV1, hVt1, one_mul, mul_one]

private lemma minMaxEigenvalue_conj_ortho_diagonal_four {V M : Matrix (Fin 4) (Fin 4) ℝ}
    (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1) {d : Fin 4 → ℝ} (hM : M = V * diagonal d * Vᵀ)
    (hS : M.IsSymm) {lo hi : ℝ} (hlo : ∀ i, lo ≤ d i) (hhi : ∀ i, d i ≤ hi)
    {ilo ihi : Fin 4} (hd_lo : d ilo = lo) (hd_hi : d ihi = hi) :
    hS.minEigenvalue = lo ∧ hS.maxEigenvalue = hi := by
  have hdot_quad : ∀ c : Fin 4 → ℝ,
      dotProduct (Vᵀ *ᵥ c) (Vᵀ *ᵥ c) = dotProduct c c ∧
      dotProduct c (M *ᵥ c) = ∑ i : Fin 4, d i * (Vᵀ *ᵥ c) i ^ 2 := fun c ↦ by
    have hnorm : dotProduct (Vᵀ *ᵥ c) (Vᵀ *ᵥ c) = dotProduct c c := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hVVt, one_mulVec]
    have hquad : dotProduct c (M *ᵥ c) = ∑ i : Fin 4, d i * (Vᵀ *ᵥ c) i ^ 2 := by
      rw [hM, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      simp only [mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact ⟨hnorm, hquad⟩
  have heig : ∀ idx : Fin 4, hS.minEigenvalue ≤ d idx ∧ d idx ≤ hS.maxEigenvalue := fun idx ↦ by
    let v : Fin 4 → ℝ := V *ᵥ Pi.single idx 1
    have hv_tr : Vᵀ *ᵥ v = Pi.single idx 1 := by
      dsimp only [v]; rw [mulVec_mulVec, hVtV, one_mulVec]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have : (Vᵀ *ᵥ v) idx = 0 := by rw [h0, mulVec_zero]; rfl
      rw [hv_tr, Pi.single_eq_same] at this; exact one_ne_zero this
    have hMv : M *ᵥ v = d idx • v := by
      rw [hM, ← mulVec_mulVec, ← mulVec_mulVec, hv_tr]
      have hdiag : diagonal d *ᵥ Pi.single idx (1 : ℝ) = d idx • Pi.single idx 1 := by
        ext j; simp [mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
      rw [hdiag, mulVec_smul]
    exact hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hMv
  refine ⟨le_antisymm (hd_lo ▸ (heig ilo).1)
    (hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_),
    le_antisymm (hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_)
      (hd_hi ▸ (heig ihi).2)⟩
  · obtain ⟨hn, hq⟩ := hdot_quad c
    rw [hq, ← hn]
    calc lo * dotProduct (Vᵀ *ᵥ c) (Vᵀ *ᵥ c)
        = ∑ i : Fin 4, lo * (Vᵀ *ᵥ c) i ^ 2 := by
            simp only [dotProduct, Finset.mul_sum, sq]
      _ ≤ ∑ i : Fin 4, d i * (Vᵀ *ᵥ c) i ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  · obtain ⟨hn, hq⟩ := hdot_quad c
    rw [hq, ← hn]
    calc ∑ i : Fin 4, d i * (Vᵀ *ᵥ c) i ^ 2
        ≤ ∑ i : Fin 4, hi * (Vᵀ *ᵥ c) i ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)
      _ = hi * dotProduct (Vᵀ *ᵥ c) (Vᵀ *ᵥ c) := by
            simp only [dotProduct, Finset.mul_sum, sq]

private noncomputable def flPrecondA : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
  ![![(1921 : ℝ), 1440, 0, 0], ![1440, 1081, 0, 0],
    ![0, 0, 1921, 1440], ![0, 0, 1440, 1081]]

private noncomputable def flPrecondV : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
  ![![(4 / 5 : ℝ), -3 / 5, 0, 0], ![3 / 5, 4 / 5, 0, 0],
    ![0, 0, 4 / 5, -3 / 5], ![0, 0, 3 / 5, 4 / 5]]

private noncomputable def flPrecondG : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of
  ![![(-3 / 5 : ℝ), 0], ![4 / 5, 0], ![0, -3 / 5], ![0, 4 / 5]]

private noncomputable def flPrecondδ : Fin 4 → Fin 2 → Fin 4 → ℝ := fun i j m ↦
  if i = 0 ∧ j = 0 ∧ m = 0 then 24 / 96025
  else if i = 0 ∧ j = 0 ∧ m = 1 then -24 / 96025
  else if i = 1 ∧ j = 0 ∧ m = 0 then -24 / 54025
  else if i = 1 ∧ j = 0 ∧ m = 1 then 24 / 54025
  else if i = 2 ∧ j = 1 ∧ m = 2 then -63 / 245824
  else if i = 2 ∧ j = 1 ∧ m = 3 then 63 / 245824
  else if i = 3 ∧ j = 1 ∧ m = 2 then 63 / 138304
  else if i = 3 ∧ j = 1 ∧ m = 3 then -63 / 138304
  else 0

private lemma flPrecondδ_bound (i : Fin 4) (j : Fin 2) (m : Fin 4) :
    |flPrecondδ i j m| ≤ FloatingPoint.binary16UnitRoundoff := by
  rw [FloatingPoint.binary16UnitRoundoff_eq]
  fin_cases i <;> fin_cases j <;> fin_cases m <;> dsimp only [flPrecondδ] <;> norm_num

private lemma flPrecond_ortho_and_decomp :
    flPrecondVᵀ * flPrecondV = 1 ∧
    flPrecondA = flPrecondV * diagonal ![(3001 : ℝ), 1, 3001, 1] * flPrecondVᵀ ∧
    flPrecondGᵀ * flPrecondG = 1 ∧
    flPrecondA * flPrecondG = flPrecondG ∧
    (∀ d : Fin 2 → ℝ, flPrecondG * diagonal d * flPrecondGᵀ =
      flPrecondV * diagonal ![0, d 0, 0, d 1] * flPrecondVᵀ) := by
  refine ⟨?_, ?_, ?_, ?_, fun d ↦ ?_⟩
  · ext i j; simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [flPrecondV] <;> norm_num
  · ext i j; rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [flPrecondA, flPrecondV] <;> norm_num
  · ext i j; simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [flPrecondG] <;> norm_num
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [flPrecondA, flPrecondG] <;> norm_num
  · ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, transpose_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [flPrecondG, flPrecondV]

private lemma flPrecond_flMatMul_eq :
    FloatingPoint.flMatMul flPrecondA flPrecondG flPrecondδ 0 =
      flPrecondG * diagonal ![(49 / 25 : ℝ), 1 / 64] := by
  ext i j
  rw [FloatingPoint.flMatMul_apply, FloatingPoint.flDot_def]
  change FloatingPoint.flSum _ 0 = _
  rw [FloatingPoint.flSum_zero_pert, Matrix.mul_diagonal]
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [flPrecondA, flPrecondG, flPrecondδ] <;> norm_num

/-- **IEEE `binary16` `FloatingPoint.flMatMul` low-rank (`k = 2 < 4 = n`) counterexample to
Theorem 3.1's unscaled SPD bound**: there exist a `4 × 4` strictly positive definite matrix `A`
with `binary16`-exact entries (`∀ i j, IsBinaryFloat binary16Precision (A i j)`, `‖A‖ = 3001 <
65504`), an orthonormal `4 × 2` sketch `G = Q` (`orthonormalFactor _ G = Q`), IEEE `binary16`
rounding schedules `|δ|, |η| ≤ binary16UnitRoundoff`, and orthonormal eigenvectors `Û` with
strictly decreasing positive Ritz values `θ = ![49 / 25, 1 / 64]`
(`IsLeast (Set.range θ) (1 / 64)`) such that `perturbedNystromGram A Q Δ` is positive definite,
`perturbedPsdNystromApprox A Q Δ = Û * diagonal θ * Ûᵀ`, and both eq. (B.11) and
eq. (3.6) fail strictly. -/
theorem exists_counterexample_precondCondSpdUpperBound_flMatMul_fin_four :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (hApd : A.PosDef) (G Û : Matrix (Fin 4) (Fin 2) ℝ)
      (θ : Fin 2 → ℝ) (δ η : Fin 4 → Fin 2 → Fin 4 → ℝ)
      (hÛ : Ûᵀ * Û = 1) (hθ : ∀ i, (1 / 64 : ℝ) ≤ θ i),
      (∀ i j, FloatingPoint.IsBinaryFloat FloatingPoint.binary16Precision (A i j)) ∧
      ‖A‖ < 65504 ∧ Gᵀ * G = 1 ∧ orthonormalFactor (by decide : 2 ≤ 4) G = G ∧
      StrictAnti θ ∧ IsLeast (Set.range θ) (1 / 64 : ℝ) ∧ (∀ i, 0 < θ i) ∧
      (∀ i j m, |δ i j m| ≤ FloatingPoint.binary16UnitRoundoff) ∧
      (∀ i j m, |η i j m| ≤ FloatingPoint.binary16UnitRoundoff) ∧
      let Q := orthonormalFactor (by decide : 2 ≤ 4) G
      let Δ := FloatingPoint.flMatMul A Q δ η - A * Q
      let E := psdNystromError A Q
      let ℰ := psdNystromFiniteError A Q Δ
      (perturbedNystromGram A Q Δ).PosDef ∧
      perturbedPsdNystromApprox A Q Δ = Û * diagonal θ * Ûᵀ ∧
      E.PosSemidef ∧ ℰ.IsSymm ∧ A = Û * diagonal θ * Ûᵀ + E + ℰ ∧
      ((posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd le_rfl)
        hÛ (by norm_num : (0 : ℝ) < 1 / 64 + 0) hθ).isHermitian.isSymm.minEigenvalue)⁻¹ >
          1 / (1 / 64 + 0) + (‖ℰ‖ + 1) / (hApd.isHermitian.isSymm.minEigenvalue + 0) ∧
      (posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd le_rfl)
        hÛ (by norm_num : (0 : ℝ) < 1 / 64 + 0) hθ).spectralCond >
          precondCondSpdUpperBound (1 / 64) 0 hApd.isHermitian.isSymm.minEigenvalue ‖E‖ ‖ℰ‖ := by
  obtain ⟨hVtV, hA_decomp, hGtG, hAG, hG_diag⟩ := flPrecond_ortho_and_decomp
  have hVVt : flPrecondV * flPrecondVᵀ = 1 := _root_.mul_eq_one_comm.mp hVtV
  have hA_bf : ∀ i j,
      FloatingPoint.IsBinaryFloat FloatingPoint.binary16Precision (flPrecondA i j) :=
    fun i j ↦ isBinaryFloat_binary16_of_mem (by fin_cases i <;> fin_cases j <;> simp [flPrecondA])
  have hApd : flPrecondA.PosDef := by
    rw [show flPrecondA = (flPrecondVᵀ)ᴴ * diagonal ![(3001 : ℝ), 1, 3001, 1] * flPrecondVᵀ by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hA_decomp]]
    exact (PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num).conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr (isUnit_iff_exists_inv'.mpr ⟨flPrecondV, hVVt⟩))
  have hA_norm : ‖flPrecondA‖ = 3001 := by
    rw [hA_decomp, norm_conj_ortho_diagonal_four hVtV hVVt, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦
      by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![(3001 : ℝ), 1, 3001, 1] : Fin 4 → ℝ) 0)
  have hA_min : hApd.isHermitian.isSymm.minEigenvalue = 1 :=
    (minMaxEigenvalue_conj_ortho_diagonal_four hVtV hVVt hA_decomp hApd.isHermitian.isSymm
      (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
      (ilo := 1) (ihi := 0) rfl rfl).1
  have hortho_G : orthonormalFactor (by decide : 2 ≤ 4) flPrecondG = flPrecondG := by
    obtain ⟨hmul, _⟩ := orthonormalFactor_mul_sqrt (by decide : 2 ≤ 4) (hGtG ▸ PosDef.one)
    have hsqrt1 : CFC.sqrt (flPrecondGᵀ * flPrecondG) = 1 := by
      rw [hGtG, CFC.sqrt_eq_iff 1 1 PosSemidef.one.nonneg PosSemidef.one.nonneg, Matrix.mul_one]
    rwa [hsqrt1, Matrix.mul_one] at hmul
  let θ : Fin 2 → ℝ := ![49 / 25, 1 / 64]
  have hθ : ∀ i, (1 / 64 : ℝ) ≤ θ i := fun i ↦ by fin_cases i <;> dsimp [θ] <;> norm_num
  have hθ_anti : StrictAnti θ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [θ] at hab ⊢; norm_num
  have hθ_least : IsLeast (Set.range θ) (1 / 64 : ℝ) :=
    ⟨⟨1, by simp [θ]⟩, by rintro _ ⟨i, rfl⟩; exact hθ i⟩
  have hθ_pos : ∀ i, 0 < θ i := fun i ↦ by fin_cases i <;> dsimp [θ] <;> norm_num
  have hη_bound : ∀ i j m, |(0 : Fin 4 → Fin 2 → Fin 4 → ℝ) i j m| ≤
      FloatingPoint.binary16UnitRoundoff := fun _ _ _ ↦ by
    simp [FloatingPoint.binary16UnitRoundoff_eq]
  let Δ : Matrix (Fin 4) (Fin 2) ℝ :=
    FloatingPoint.flMatMul flPrecondA flPrecondG flPrecondδ 0 - flPrecondA * flPrecondG
  have hŶ_eq : flPrecondA * flPrecondG + Δ = flPrecondG * diagonal θ := by
    dsimp only [Δ, θ]; rw [add_sub_cancel, flPrecond_flMatMul_eq]
  have hΔ_eq : Δ = flPrecondG * diagonal ![(24 / 25 : ℝ), -63 / 64] := by
    calc Δ = (flPrecondA * flPrecondG + Δ) - flPrecondA * flPrecondG := by abel
      _ = flPrecondG * diagonal θ - flPrecondG * diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
          rw [hŶ_eq, hAG, diagonal_one, Matrix.mul_one]
      _ = flPrecondG * diagonal ![(24 / 25 : ℝ), -63 / 64] := by
          rw [← Matrix.mul_sub, diagonal_sub]
          rw [show (fun i : Fin 2 ↦ θ i - 1) = ![(24 / 25 : ℝ), -63 / 64] from
            funext fun i ↦ by fin_cases i <;> dsimp [θ] <;> norm_num]
  have hQAQ : flPrecondGᵀ * flPrecondA * flPrecondG = 1 := by rw [Matrix.mul_assoc, hAG, hGtG]
  have hGΔ : flPrecondGᵀ * Δ = diagonal ![(24 / 25 : ℝ), -63 / 64] := by
    rw [hΔ_eq, ← Matrix.mul_assoc, hGtG, Matrix.one_mul]
  have hB_eq : perturbedNystromGram flPrecondA flPrecondG Δ = diagonal θ := by
    have hΔG : Δᵀ * flPrecondG = diagonal ![(24 / 25 : ℝ), -63 / 64] := by
      rw [← transpose_transpose (Δᵀ * flPrecondG), transpose_mul, transpose_transpose, hGΔ,
        diagonal_transpose]
    rw [perturbedNystromGram_def, symmetrizedSketchPerturb_def, hQAQ, hGΔ, hΔG]
    ext i j; fin_cases i <;> fin_cases j <;> simp [θ] <;> norm_num
  have hB_pd : (perturbedNystromGram flPrecondA flPrecondG Δ).PosDef :=
    hB_eq ▸ PosDef.diagonal hθ_pos
  have hB_inv : (perturbedNystromGram flPrecondA flPrecondG Δ)⁻¹ = diagonal ![(25 / 49 : ℝ), 64] :=
    inv_eq_right_inv (by
      rw [hB_eq, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
      fin_cases i <;> dsimp [θ] <;> norm_num)
  have hpert_eq : perturbedPsdNystromApprox flPrecondA flPrecondG Δ =
      flPrecondG * diagonal θ * flPrecondGᵀ := by
    rw [perturbedPsdNystromApprox_eq_inv hB_pd.isUnit, hŶ_eq, hB_inv, transpose_mul,
      diagonal_transpose]
    calc flPrecondG * diagonal θ * diagonal ![(25 / 49 : ℝ), 64] * (diagonal θ * flPrecondGᵀ)
        = flPrecondG * (diagonal θ * diagonal ![(25 / 49 : ℝ), 64] * diagonal θ) * flPrecondGᵀ := by
            simp only [Matrix.mul_assoc]
      _ = flPrecondG * diagonal θ * flPrecondGᵀ := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          rw [show (fun i : Fin 2 ↦ θ i * ![(25 / 49 : ℝ), 64] i * θ i) = θ from
            funext fun i ↦ by fin_cases i <;> dsimp [θ] <;> norm_num]
  have hGGt : flPrecondG * flPrecondGᵀ = flPrecondV * diagonal ![(0 : ℝ), 1, 0, 1] * flPrecondVᵀ :=
    by simpa [diagonal_one, Matrix.mul_one] using hG_diag (fun _ ↦ 1)
  have hAN_eq : psdNystromApprox flPrecondA flPrecondG = flPrecondG * flPrecondGᵀ := by
    rw [psdNystromApprox_def, hQAQ, Matrix.pinv_one, hAG, Matrix.mul_one]
  have hE_decomp : psdNystromError flPrecondA flPrecondG =
      flPrecondV * diagonal ![(3001 : ℝ), 0, 3001, 0] * flPrecondVᵀ := by
    rw [psdNystromError_def, hAN_eq, hA_decomp, hGGt, ← sub_mul, ← mul_sub, diagonal_sub]
    rw [show (fun i : Fin 4 ↦ ![(3001 : ℝ), 1, 3001, 1] i - ![(0 : ℝ), 1, 0, 1] i) =
      ![(3001 : ℝ), 0, 3001, 0] from funext fun i ↦ by fin_cases i <;> simp]
  have hE_norm : ‖psdNystromError flPrecondA flPrecondG‖ = 3001 := by
    rw [hE_decomp, norm_conj_ortho_diagonal_four hVtV hVVt, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦
      by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![(3001 : ℝ), 0, 3001, 0] : Fin 4 → ℝ) 0)
  have hℰ_decomp : psdNystromFiniteError flPrecondA flPrecondG Δ =
      flPrecondV * diagonal ![(0 : ℝ), -24 / 25, 0, 63 / 64] * flPrecondVᵀ := by
    rw [psdNystromFiniteError_def, hAN_eq, hpert_eq, hGGt, hG_diag θ, ← sub_mul, ← mul_sub,
      diagonal_sub]
    rw [show (fun i : Fin 4 ↦ ![(0 : ℝ), 1, 0, 1] i - ![0, θ 0, 0, θ 1] i) =
      ![(0 : ℝ), -24 / 25, 0, 63 / 64] from funext fun i ↦ by
        fin_cases i <;> simp [θ] <;> norm_num]
  have hℰ_norm : ‖psdNystromFiniteError flPrecondA flPrecondG Δ‖ = 63 / 64 := by
    rw [hℰ_decomp, norm_conj_ortho_diagonal_four hVtV hVVt, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦
      by fin_cases i <;> simp <;> norm_num)
      (by simpa [abs_of_pos] using
        norm_le_pi_norm (![(0 : ℝ), -24 / 25, 0, 63 / 64] : Fin 4 → ℝ) 3)
  have hℰ_symm : (psdNystromFiniteError flPrecondA flPrecondG Δ).IsSymm :=
    isSymm_psdNystromFiniteError hApd.isHermitian.isSymm flPrecondG Δ
  have hsqrt_eq : CFC.sqrt (nystromLMPInv flPrecondG θ (1 / 64) 0) =
      flPrecondV * diagonal ![(1 : ℝ), 5 / 56, 1, 1] * flPrecondVᵀ := by
    have hd : ∀ i, 0 < θ i + 0 := fun i ↦ by simpa using hθ_pos i
    have hsq_fn : (fun i ↦ Real.sqrt (((1 / 64 : ℝ) + 0) * (θ i + 0)⁻¹)) = ![5 / 56, 1] := by
      ext i; fin_cases i
      · change Real.sqrt ((1 / 64 + 0) * (49 / 25 + 0)⁻¹) = 5 / 56
        rw [show ((1 / 64 : ℝ) + 0) * (49 / 25 + 0)⁻¹ = (5 / 56) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      · simp [θ]
    have hV1 : (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        flPrecondV * diagonal (fun _ ↦ 1) * flPrecondVᵀ := by
      rw [diagonal_one, Matrix.mul_one, hVVt]
    rw [cfcSqrt_nystromLMPInv hGtG (by norm_num) hd, hsq_fn, hGGt, hG_diag]
    nth_rw 1 [hV1]
    rw [← sub_mul, ← mul_sub, diagonal_sub, ← add_mul, ← mul_add, diagonal_add]
    rw [show (fun i : Fin 4 ↦ (1 - ![(0 : ℝ), 1, 0, 1] i) +
      ![0, ![(5 / 56 : ℝ), 1] 0, 0, ![(5 / 56 : ℝ), 1] 1] i) = ![(1 : ℝ), 5 / 56, 1, 1] from
        funext fun i ↦ by fin_cases i <;> simp]
  have hsplit_decomp : splitPrecondShifted flPrecondA flPrecondG θ (1 / 64) 0 =
      flPrecondV * diagonal ![(3001 : ℝ), 25 / 3136, 3001, 1] * flPrecondVᵀ := by
    have hmul : ∀ d₁ d₂ : Fin 4 → ℝ,
        (flPrecondV * diagonal d₁ * flPrecondVᵀ) * (flPrecondV * diagonal d₂ * flPrecondVᵀ) =
          flPrecondV * diagonal (fun i ↦ d₁ i * d₂ i) * flPrecondVᵀ := fun d₁ d₂ ↦ by
      calc (flPrecondV * diagonal d₁ * flPrecondVᵀ) * (flPrecondV * diagonal d₂ * flPrecondVᵀ)
          = flPrecondV * (diagonal d₁ * (flPrecondVᵀ * flPrecondV) * diagonal d₂) *
              flPrecondVᵀ := by simp only [Matrix.mul_assoc]
        _ = flPrecondV * diagonal (fun i ↦ d₁ i * d₂ i) * flPrecondVᵀ := by
              rw [hVtV, Matrix.mul_one, diagonal_mul_diagonal]
    rw [splitPrecondShifted_def, zero_smul, add_zero, hsqrt_eq, hA_decomp, hmul, hmul]
    rw [show (fun i : Fin 4 ↦ (![(1 : ℝ), 5 / 56, 1, 1] i * ![(3001 : ℝ), 1, 3001, 1] i) *
      ![(1 : ℝ), 5 / 56, 1, 1] i) = ![(3001 : ℝ), 25 / 3136, 3001, 1] from
        funext fun i ↦ by fin_cases i <;> simp; norm_num]
  set hPD := posDef_splitPrecondShifted
    (posDef_shifted_of_posDef hApd le_rfl) hGtG (by norm_num : (0 : ℝ) < 1 / 64 + 0) hθ
  obtain ⟨hmin_split, hmax_split⟩ := minMaxEigenvalue_conj_ortho_diagonal_four hVtV hVVt
    hsplit_decomp hPD.isHermitian.isSymm
    (fun i ↦ by fin_cases i <;> simp <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp; norm_num) (ilo := 1) (ihi := 0) rfl rfl
  refine ⟨flPrecondA, hApd, flPrecondG, flPrecondG, θ, flPrecondδ, 0, hGtG, hθ, hA_bf,
    by rw [hA_norm]; norm_num, hGtG, hortho_G, hθ_anti, hθ_least, hθ_pos, flPrecondδ_bound,
    hη_bound, ?_⟩
  dsimp only; simp only [hortho_G]
  refine ⟨hB_pd, hpert_eq, posSemidef_psdNystromError hApd.posSemidef flPrecondG, hℰ_symm,
    ?_, ?_, ?_⟩
  · rw [← hpert_eq, add_psdNystromError_add_psdNystromFiniteError]
  · rw [hmin_split, hA_min, hℰ_norm]; norm_num
  · rw [PosDef.spectralCond_def, hmax_split, hmin_split, precondCondSpdUpperBound_def,
      hA_min, hE_norm, hℰ_norm]; norm_num

end ErrataCounterexamples

/-! ### 2. End-to-End Mixed-Precision Nyström & Preconditioning Pipeline Witness -/

section JointPipelineWitness

/-- **Joint end-to-end mixed-precision Nyström and split-preconditioning pipeline witness**:
on the `4 × 4` strictly positive definite matrix `A = diagonal ![16, 8, 2, 1]` (`n = 4, k = 2`) in
IEEE `binary32` (`u_p = FloatingPoint.binary32UnitRoundoff = 2⁻²⁴`) with `t = 2`, `α = 1 / 10`, and
regularization shift `μ = 1`:
1. The Gaussian failure probability bound `exp (-t² / 2) + exp 1 * α` is strictly `< 1`.
2. Both `1 ≤ nystromSketchScale 4 2 A 2 (1 / 10)` and the Banach small-perturbation bound `≤ 1 / 2`
   hold simultaneously, so `measureReal_perturbedPsdNystromApprox_flMatMul_error_gt_le` applies
   non-vacuously to every IEEE `binary32`-bounded rounding schedule `(δ, η)`.
3. On the concrete rank-`2` sketch `Q` and `binary32` perturbation `Δ`, the perturbed Nyström
   decomposition `A = Q * diagonal θ * Qᵀ + psdNystromError A Q + psdNystromFiniteError A Q Δ`
   satisfies `psdNystromFiniteError A Q Δ ≠ 0`, `‖psdNystromFiniteError A Q Δ‖ < 1`, and both
   two-sided and SPD split-preconditioned condition number bounds from `PreconditioningBounds`. -/
theorem exists_joint_mixed_precision_nystrom_witness :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (hApd : A.PosDef),
      0 < (toEuclideanLin A).singularValues (2 - 1) ∧
      l2PinvCondNumber (A.truncatedSVD 2) = 2 ∧
      Real.exp (-(2 : ℝ) ^ 2 / 2) + Real.exp 1 * (1 / 10) < 1 ∧
      1 ≤ nystromSketchScale 4 2 A 2 (1 / 10) ∧
      (1 / 10 : ℝ)⁻¹ ^ 2 * Real.sqrt 4 * (2 : ℝ) * (Real.sqrt 4 + Real.sqrt 2 + 2) ^ 2 *
          FloatingPoint.highamTildeGamma (Real.sqrt 2) 4 FloatingPoint.binary32UnitRoundoff *
          l2PinvCondNumber (A.truncatedSVD 2) ≤ 1 / 2 ∧
      (∀ (δ η : Matrix (Fin 4) (Fin 2) ℝ → Fin 4 → Fin 2 → Fin 4 → ℝ),
        (∀ G i j m, |δ G i j m| ≤ FloatingPoint.binary32UnitRoundoff) →
        (∀ G i j m, |η G i j m| ≤ FloatingPoint.binary32UnitRoundoff) →
        (TauCeti.Probability.stdGaussianMatrix 4 2).real
            {G | ‖A - psdNystromApprox A (orthonormalFactor (by decide : 2 ≤ 4) G)‖ +
                7 * (1 / 10 : ℝ)⁻¹ ^ 2 * Real.sqrt 4 * (2 : ℝ) *
                  (Real.sqrt 4 + Real.sqrt 2 + 2) ^ 2 *
                  FloatingPoint.highamTildeGamma (Real.sqrt 2) 4
                    FloatingPoint.binary32UnitRoundoff * ‖A‖ *
                  l2PinvCondNumber (A.truncatedSVD 2) <
              ‖A - perturbedPsdNystromApprox A (orthonormalFactor (by decide : 2 ≤ 4) G)
                (FloatingPoint.flMatMul A (orthonormalFactor (by decide : 2 ≤ 4) G) (δ G) (η G) -
                  A * orthonormalFactor (by decide : 2 ≤ 4) G)‖} ≤
          Real.exp (-(2 : ℝ) ^ 2 / 2) + Real.exp 1 * (1 / 10)) ∧
      ∃ (Q Δ : Matrix (Fin 4) (Fin 2) ℝ) (θ : Fin 2 → ℝ) (lam_k : ℝ)
        (hQtQ : Qᵀ * Q = 1) (hlam1 : 1 ≤ lam_k + 1) (hθ : ∀ i, lam_k ≤ θ i),
        psdNystromFiniteError A Q Δ ≠ 0 ∧ ‖psdNystromFiniteError A Q Δ‖ < 1 ∧
        perturbedPsdNystromApprox A Q Δ = Q * diagonal θ * Qᵀ ∧
        (posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd zero_le_one)
          hQtQ (by linarith) hθ).spectralCond ∈
          Set.Icc
            (precondCondLowerBound lam_k 1 hApd.isHermitian.isSymm.minEigenvalue
              ‖psdNystromFiniteError A Q Δ‖)
            (min (precondCondUpperBound lam_k 1 ‖psdNystromError A Q‖
                ‖psdNystromFiniteError A Q Δ‖)
              (precondCondSpdUpperBound lam_k 1 hApd.isHermitian.isSymm.minEigenvalue
                ‖psdNystromError A Q‖ ‖psdNystromFiniteError A Q Δ‖)) := by
  let w : Fin 4 → ℝ := ![(16 : ℝ), 8, 2, 1]
  let A : Matrix (Fin 4) (Fin 4) ℝ := diagonal w
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [w]
  have hA_sv : ∀ i : Fin 4, (toEuclideanLin A).singularValues i = w i := fun i ↦
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A w
      (fun j ↦ by fin_cases j <;> norm_num [w])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [w] at hab ⊢ <;> norm_num)
      1 1 (by simp [A]) i
  have hσ0 : (toEuclideanLin A).singularValues 0 = 16 := by simpa [w] using hA_sv ⟨0, by decide⟩
  have hσ1 : (toEuclideanLin A).singularValues 1 = 8 := by simpa [w] using hA_sv ⟨1, by decide⟩
  have hA_norm : ‖A‖ = 16 :=
    (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin A)).trans hσ0
  have hcond : l2PinvCondNumber (A.truncatedSVD 2) = 2 := by
    rw [l2PinvCondNumber_truncatedSVD (by decide) (by rw [hσ1]; norm_num), hA_norm, hσ1]; norm_num
  have hprob_lt1 : Real.exp (-(2 : ℝ) ^ 2 / 2) + Real.exp 1 * (1 / 10) < 1 := by
    have he_gt2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h4_le : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
    have hexp_m2 : Real.exp (-(2 : ℝ) ^ 2 / 2) ≤ 1 / 4 := by
      rw [show -(2 : ℝ) ^ 2 / 2 = -((2 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4_le
    linarith
  have hscale_ge1 : 1 ≤ nystromSketchScale 4 2 A 2 (1 / 10) :=
    one_le_nystromSketchScale_of_le_two (by decide) (by decide)
      (fun h0 ↦ by simpa [A, w] using congr_fun₂ h0 0 0) (by norm_num) (by norm_num) (by norm_num)
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hnu_lt1 : Real.sqrt 2 * (4 : ℝ) * FloatingPoint.binary32UnitRoundoff < 1 := by
    rw [FloatingPoint.binary32UnitRoundoff_eq]; nlinarith
  have hsmall : (1 / 10 : ℝ)⁻¹ ^ 2 * Real.sqrt 4 * (2 : ℝ) * (Real.sqrt 4 + Real.sqrt 2 + 2) ^ 2 *
      FloatingPoint.highamTildeGamma (Real.sqrt 2) 4 FloatingPoint.binary32UnitRoundoff *
      l2PinvCondNumber (A.truncatedSVD 2) ≤ 1 / 2 := by
    rw [hsq4, hcond, FloatingPoint.highamTildeGamma_def, Nat.cast_ofNat,
      FloatingPoint.binary32UnitRoundoff_eq]
    have hsum_sq : (2 + Real.sqrt 2 + 2) ^ 2 ≤ 36 :=
      (pow_le_pow_left₀ (by positivity) (by linarith : 2 + Real.sqrt 2 + 2 ≤ 6) 2).trans_eq
        (by norm_num)
    have hgam_le : Real.sqrt 2 * 4 * (1 / 16777216 : ℝ) /
        (1 - Real.sqrt 2 * 4 * (1 / 16777216 : ℝ)) ≤ 16 * (1 / 16777216 : ℝ) := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith [Real.sqrt_nonneg 2]
    have hgam_nn : 0 ≤ Real.sqrt 2 * 4 * (1 / 16777216 : ℝ) /
        (1 - Real.sqrt 2 * 4 * (1 / 16777216 : ℝ)) := div_nonneg (by positivity) (by nlinarith)
    have h1 : (1 / 10 : ℝ)⁻¹ ^ 2 * 2 * 2 * (2 + Real.sqrt 2 + 2) ^ 2 ≤
        (1 / 10 : ℝ)⁻¹ ^ 2 * 2 * 2 * 36 := by nlinarith
    have h2 := mul_le_mul h1 hgam_le hgam_nn (by positivity)
    exact (by nlinarith : (1 / 10 : ℝ)⁻¹ ^ 2 * 2 * 2 * (2 + Real.sqrt 2 + 2) ^ 2 *
      (Real.sqrt 2 * 4 * (1 / 16777216 : ℝ) / (1 - Real.sqrt 2 * 4 * (1 / 16777216 : ℝ))) * 2 ≤
      (1 / 10 : ℝ)⁻¹ ^ 2 * 2 * 2 * 36 * (16 * (1 / 16777216 : ℝ)) * 2).trans (by norm_num)
  have hfl_bound : ∀ (δ η : Matrix (Fin 4) (Fin 2) ℝ → Fin 4 → Fin 2 → Fin 4 → ℝ),
      (∀ G i j m, |δ G i j m| ≤ FloatingPoint.binary32UnitRoundoff) →
      (∀ G i j m, |η G i j m| ≤ FloatingPoint.binary32UnitRoundoff) →
      (TauCeti.Probability.stdGaussianMatrix 4 2).real
          {G | ‖A - psdNystromApprox A (orthonormalFactor (by decide : 2 ≤ 4) G)‖ +
              7 * (1 / 10 : ℝ)⁻¹ ^ 2 * Real.sqrt 4 * (2 : ℝ) *
                (Real.sqrt 4 + Real.sqrt 2 + 2) ^ 2 *
                FloatingPoint.highamTildeGamma (Real.sqrt 2) 4
                  FloatingPoint.binary32UnitRoundoff * ‖A‖ *
                l2PinvCondNumber (A.truncatedSVD 2) <
            ‖A - perturbedPsdNystromApprox A (orthonormalFactor (by decide : 2 ≤ 4) G)
              (FloatingPoint.flMatMul A (orthonormalFactor (by decide : 2 ≤ 4) G) (δ G) (η G) -
                A * orthonormalFactor (by decide : 2 ≤ 4) G)‖} ≤
        Real.exp (-(2 : ℝ) ^ 2 / 2) + Real.exp 1 * (1 / 10) := fun δ η hδ hη ↦
    measureReal_perturbedPsdNystromApprox_flMatMul_error_gt_le (by decide) (by decide)
      hApd.posSemidef (by rw [hσ1]; norm_num) (by norm_num) (by norm_num)
      (by rw [FloatingPoint.binary32UnitRoundoff_eq]; positivity)
      (by simpa using hnu_lt1) hscale_ge1 hsmall δ η hδ hη
  let Q : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
  let eps : ℝ := FloatingPoint.binary32UnitRoundoff
  have heps_val : eps = 1 / 16777216 := FloatingPoint.binary32UnitRoundoff_eq
  let Δ : Matrix (Fin 4) (Fin 2) ℝ := eps • Q
  let θ : Fin 2 → ℝ := ![16 + eps, 8 + eps]
  let lam_k : ℝ := 8 + eps
  have hlam_ge1 : 1 ≤ lam_k + 1 := by dsimp only [lam_k]; rw [heps_val]; norm_num
  have hθ_ge : ∀ i : Fin 2, lam_k ≤ θ i := fun i ↦ by
    fin_cases i <;> dsimp only [lam_k, θ] <;> simp; norm_num
  have hQAQ : Qᵀ * A * Q = diagonal ![(16 : ℝ), 8] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, w, Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hQAQ_mul : Qᵀ * A * Q * diagonal ![(1 / 16 : ℝ), 1 / 8] = 1 := by
    rw [hQAQ, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> norm_num
  have hQAQ_inv : (Qᵀ * A * Q)⁻¹ = diagonal ![(1 / 16 : ℝ), 1 / 8] := inv_eq_right_inv hQAQ_mul
  have hAN_eq : psdNystromApprox A Q = diagonal ![(16 : ℝ), 8, 0, 0] := by
    rw [psdNystromApprox_def, IsUnit.pinv_eq_inv (isUnit_iff_exists_inv.mpr ⟨_, hQAQ_mul⟩),
      hQAQ_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, w, Q, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  have hB_eq : perturbedNystromGram A Q Δ = diagonal θ := by
    rw [perturbedNystromGram_def, symmetrizedSketchPerturb_def, hQAQ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Δ, θ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring
  have hB_mul : perturbedNystromGram A Q Δ * diagonal (fun i ↦ (θ i)⁻¹) = 1 := by
    rw [hB_eq, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    fin_cases i <;> simp [θ, heps_val] <;> norm_num
  have hB_inv : (perturbedNystromGram A Q Δ)⁻¹ = diagonal fun i ↦ (θ i)⁻¹ :=
    inv_eq_right_inv hB_mul
  have hpert_eq : perturbedPsdNystromApprox A Q Δ = Q * diagonal θ * Qᵀ := by
    rw [perturbedPsdNystromApprox_eq_inv (isUnit_iff_exists_inv.mpr ⟨_, hB_mul⟩), hB_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, w, Q, Δ, θ, heps_val, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_four,
        Fin.sum_univ_two]
  have hfe_eq : psdNystromFiniteError A Q Δ = diagonal ![-eps, -eps, 0, 0] := by
    rw [psdNystromFiniteError_def, hAN_eq, hpert_eq]
    ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [Q, θ]
  have hfe_ne : psdNystromFiniteError A Q Δ ≠ 0 := fun h0 ↦ by
    have := congr_fun₂ h0 0 0; rw [hfe_eq] at this; simp [heps_val] at this
  have hfe_norm : ‖psdNystromFiniteError A Q Δ‖ < 1 := by
    rw [hfe_eq, l2_opNorm_diagonal]
    have hle : ‖(![-eps, -eps, (0 : ℝ), 0] : Fin 4 → ℝ)‖ ≤ eps :=
      (pi_norm_le_iff_of_nonneg (by rw [heps_val]; positivity)).mpr fun i ↦ by
        fin_cases i <;> simp [heps_val]
    exact hle.trans_lt (by rw [heps_val]; norm_num)
  have hDecomp : A = Q * diagonal θ * Qᵀ + psdNystromError A Q + psdNystromFiniteError A Q Δ := by
    rw [← hpert_eq, add_psdNystromError_add_psdNystromFiniteError]
  have hlam_nn : 0 ≤ lam_k := by dsimp only [lam_k]; rw [heps_val]; positivity
  have hlam_pos : 0 < lam_k + 1 := by linarith
  have hIcc := spectralCond_mem_Icc_precondCondBounds hApd.isHermitian.isSymm
    (posDef_shifted_of_posDef hApd zero_le_one) (posSemidef_psdNystromError hApd.posSemidef Q)
    hDecomp hQtQ hlam_nn hlam_pos hθ_ge hfe_norm
  have hSpd := spectralCond_le_precondCondSpdUpperBound hApd
    (posSemidef_psdNystromError hApd.posSemidef Q) hDecomp hQtQ zero_le_one hlam_nn hlam_pos
    hθ_ge (Or.inl hlam_ge1)
  exact ⟨A, hApd, by rw [hσ1]; norm_num, hcond, hprob_lt1, hscale_ge1, hsmall, hfl_bound,
    Q, Δ, θ, lam_k, hQtQ, hlam_ge1, hθ_ge, hfe_ne, hfe_norm, hpert_eq, hIcc.1,
    le_min hIcc.2 hSpd⟩

end JointPipelineWitness

end Papers.arxiv_2205_13355
