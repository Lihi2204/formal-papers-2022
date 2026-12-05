module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TemperedFourier
public import Papers.arxiv_2212_06932.OscillatoryGaussian
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Counterexamples to Appendix B Regularity Claims (Propositions B.6 and B.8)

Explicit counterexamples showing that the smoothness/continuity claims in Appendix B of Klyuev and
Raman, *Multiplication Kernels for the Analytic Langlands Program in Genus Zero*,
`arXiv:2212.06932`, fail as stated when the symmetric invertible matrix `A` has zero diagonal
(`n = 2`, `A = offDiag2`):
* **Gaussian approximate identity** (`gaussianApproxId`,
  `tendsto_apply_gaussianApproxId_of_isRepresentedBy`): if `paperFourierDist T` is represented by
  `g` continuous at `0`, then `T (x ↦ exp(-c ‖x‖²)) → g 0` as `c → 0⁺`.
* **Counterexample to Proposition B.8** (`prop_smooth_fourier_counterexample` and `complexBilin` /
  `𝓕` / `𝓕⁻` variants): for `A = offDiag2` and `s₁ = s₂ = -1 ∈ ℂ \ 2ℤ`, the real Gaussian pairing
  diverges to `+∞` like `(2 π² / 5) log(π / (4 c))`, ruling out continuity at `0`.
* **Proposition B.6 divergence & counterexample** (`propDefineg_regularized_integral_diverges`,
  `laplacian_quadExpE_neg_offDiag2_inv`, `propDefineg_half_tail_not_integrable`,
  `propDefineg_counterexample` and variants): the regularized integral tails cannot simultaneously
  converge, and at `s₁ = s₂ = 1` the real Gaussian pairing diverges to `-∞` as `c → 0⁺`.
All proofs use only standard Lean axioms.
-/

public section
namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution Matrix
open Set (Ioo Ioi Ici Ico uIcc_of_le Ioo_subset_Icc_self indicator_of_mem indicator_of_notMem
  inter_eq_right mem_Ioi mem_prod)
open Real (sin cos tan arctan sqrt log)
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff Laplacian

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private lemma re_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

/-! ### Part 1: The Anti-Diagonal Matrix `offDiag2` -/

section OffDiag2

/-- The `2 × 2` symmetric invertible complex matrix with zero diagonal and unit off-diagonal
entries. -/
def offDiag2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = j then 0 else 1
@[simp] theorem offDiag2_apply (i j : Fin 2) : offDiag2 i j = if i = j then 0 else 1 := by rfl
theorem offDiag2_isSymm : offDiag2.IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, offDiag2_apply, eq_comm]
theorem offDiag2_det : offDiag2.det = -1 := by rw [Matrix.det_fin_two]; simp [offDiag2_apply]
theorem offDiag2_det_ne_zero : offDiag2.det ≠ 0 := by rw [offDiag2_det]; norm_num
theorem isUnit_offDiag2_det : IsUnit offDiag2.det := isUnit_iff_ne_zero.mpr offDiag2_det_ne_zero
theorem offDiag2_diag (i : Fin 2) : offDiag2 i i = 0 := by simp [offDiag2_apply]
theorem offDiag2_mul_self : offDiag2 * offDiag2 = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [offDiag2_apply]
theorem offDiag2_inv : offDiag2⁻¹ = offDiag2 := by
  have h : offDiag2⁻¹ * (offDiag2 * offDiag2) = offDiag2⁻¹ * 1 := by rw [offDiag2_mul_self]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul offDiag2 isUnit_offDiag2_det, Matrix.one_mul,
    Matrix.mul_one] at h; exact h.symm
theorem quadExpE_offDiag2 (x : EuclideanSpace ℂ (Fin 2)) :
    quadExpE offDiag2 x = Complex.exp (4 * Complex.I * ((x 0 * x 1).im : ℂ)) := by
  rw [quadExpE_apply]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, x i * offDiag2 i j * x j) = 2 * (x 0 * x 1) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [offDiag2_apply]; ring
  rw [hsum]; congr 1; apply Complex.ext <;> simp; ring
theorem quadExpE_neg_offDiag2_inv (x : EuclideanSpace ℂ (Fin 2)) :
    quadExpE (-offDiag2⁻¹) x = Complex.exp (-4 * Complex.I * ((x 0 * x 1).im : ℂ)) := by
  rw [offDiag2_inv, quadExpE_apply]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, x i * (-offDiag2) i j * x j) = -(2 * (x 0 * x 1)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [offDiag2_apply]; ring
  rw [hsum]; congr 1; apply Complex.ext <;> simp; ring
end OffDiag2

/-! ### Part 2: Gaussian Approximate Identity Convergence -/

section GaussianApproxId
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Normalized Schwartz Gaussian approximate identity on `E` whose paper Fourier transform is
`x ↦ exp(-c ‖x‖²)`. -/
noncomputable def gaussianApproxId (c : ℝ) (hc : 0 < c) : 𝓢(E, ℂ) :=
  (((4 * Real.pi * c) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    SchwartzMap.gaussian (V := E) (b := (((4 * c)⁻¹ : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity)
theorem gaussianApproxId_apply (c : ℝ) (hc : 0 < c) (y : E) :
    gaussianApproxId c hc y =
      (((4 * Real.pi * c) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(((4 * c)⁻¹ : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2) := by
  change (((4 * Real.pi * c) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
      SchwartzMap.gaussian (V := E) (b := (((4 * c)⁻¹ : ℝ) : ℂ)) _ y = _
  rw [SchwartzMap.gaussian_apply, smul_eq_mul]
private lemma gaussianApproxId_eq_ofReal (c : ℝ) (hc : 0 < c) (y : E) :
    gaussianApproxId c hc y = (((4 * π * c) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-((4 * c)⁻¹ * ‖y‖ ^ 2)) : ℝ) : ℂ) := by
  rw [gaussianApproxId_apply, Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem paperFourierSchwartz_gaussianApproxId (c : ℝ) (hc : 0 < c) (x : E) :
    paperFourierSchwartz (gaussianApproxId c hc) x = Complex.exp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  rw [paperFourierSchwartz_eq_fourierInv]
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (((4 * c)⁻¹ : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity)
  have hsmul : (𝓕⁻ (gaussianApproxId c hc : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) ((2 * π)⁻¹ • x) =
      (((4 * π * c) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕⁻ g : 𝓢(E, ℂ)) ((2 * π)⁻¹ • x) :=
    congrArg (fun u : 𝓢(E, ℂ) => u ((2 * π)⁻¹ • x))
      (map_smul (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)) _ g)
  rw [hsmul, SchwartzMap.fourierInv_gaussian]
  have hpi : (0 : ℝ) < 4 * π * c := by positivity
  have hpow : (((4 * π * c) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      ((π : ℂ) / (((4 * c)⁻¹ : ℝ) : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) = 1 := by
    rw [show (π : ℂ) / (((4 * c)⁻¹ : ℝ) : ℂ) = ((4 * π * c : ℝ) : ℂ) by
        push_cast; rw [div_inv_eq_mul]; ring,
      show (Module.finrank ℝ E / 2 : ℂ) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cpow hpi.le, ← Complex.ofReal_mul, ← Real.rpow_add hpi,
      show -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  rw [← mul_assoc, hpow, one_mul]; congr 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * π)⁻¹)]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
theorem integral_gaussianApproxId (c : ℝ) (hc : 0 < c) : ∫ y : E, gaussianApproxId c hc y = 1 := by
  rw [← paperFourierSchwartz_zero_apply, paperFourierSchwartz_gaussianApproxId]; simp
private lemma integral_norm_gaussianApproxId (c : ℝ) (hc : 0 < c) :
    ∫ y : E, ‖gaussianApproxId c hc y‖ = 1 := by
  have hre : ∀ y : E, ‖gaussianApproxId c hc y‖ = (gaussianApproxId c hc y).re := fun y => by
    rw [gaussianApproxId_eq_ofReal c hc y, Complex.norm_real, Complex.ofReal_re,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))]
  simp_rw [hre]
  rw [← re_integral_eq ((gaussianApproxId c hc).integrable (μ := volume)),
    integral_gaussianApproxId c hc, Complex.one_re]

private lemma tendsto_rpow_mul_exp_neg_div_zero (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun c : ℝ => (4 * π * c) ^ (-(d : ℝ) / 2) * Real.exp (-(δ ^ 2 / (8 * c))))
      (𝓝[>] 0) (𝓝 0) := by
  have hconst := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < δ ^ 2 / 8)
      tendsto_inv_nhdsGT_zero)).const_mul ((4 * π) ^ (-(d : ℝ) / 2) * (δ ^ 2 / 8) ^ (-(d : ℝ)))
  rw [mul_zero] at hconst
  refine squeeze_zero' (by
      filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)) ?_ hconst
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with c ⟨hc0, hc1⟩
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) hc0.le,
    show -(δ ^ 2 / (8 * c)) = -((δ ^ 2 / 8) * c⁻¹) by ring]
  have hc_pow : c ^ (-(d : ℝ) / 2) ≤ (c⁻¹) ^ d := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hc0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (by linarith)
  have hmul : (δ ^ 2 / 8) ^ (-(d : ℝ)) * ((δ ^ 2 / 8) * c⁻¹) ^ d = (c⁻¹) ^ d := by
    rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast (δ ^ 2 / 8) d,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]
  dsimp only [Function.comp_apply]
  rw [show (4 * π) ^ (-(d : ℝ) / 2) * (δ ^ 2 / 8) ^ (-(d : ℝ)) *
      (((δ ^ 2 / 8) * c⁻¹) ^ d * Real.exp (-((δ ^ 2 / 8) * c⁻¹))) =
      (4 * π) ^ (-(d : ℝ) / 2) * (c⁻¹) ^ d * Real.exp (-((δ ^ 2 / 8) * c⁻¹)) by rw [← hmul]; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc_pow (Real.rpow_nonneg (by positivity) _)) (Real.exp_nonneg _)

/-- If the paper Fourier transform of `T : 𝓢'(E, ℂ)` is represented by a function `g` continuous
at `0`, then the Gaussian-regularized pairings `T (x ↦ exp(-c ‖x‖²))` converge to `g 0` as
`c → 0⁺`. -/
theorem tendsto_apply_gaussianApproxId_of_isRepresentedBy
    {T : 𝓢'(E, ℂ)} {g : E → ℂ} (hrep : IsRepresentedBy (paperFourierDist T) g)
    (hcont : ContinuousAt g 0) :
    Tendsto (fun c : ℝ => if hc : 0 < c then T (paperFourierSchwartz (gaussianApproxId c hc))
      else 0) (𝓝[>] 0) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let g14 : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := ((1 / 4 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; norm_num)
  let tail (y : E) : ℝ := ‖g y - g 0‖ * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)
  have hg14_int : Integrable tail volume := by
    refine ((hrep.integrable_mul g14).sub
      ((g14.integrable (μ := volume)).const_mul (g 0))).norm.congr
      (Filter.Eventually.of_forall fun y => ?_)
    change ‖g y * g14 y - g 0 * g14 y‖ = _; rw [← sub_mul, norm_mul]; congr 1
    change ‖SchwartzMap.gaussian (V := E) (b := ((1 / 4 : ℝ) : ℂ)) _ y‖ = _
    rw [SchwartzMap.gaussian_apply, Complex.norm_exp]; simp [Complex.mul_re, ← Complex.ofReal_pow]
  set M : ℝ := ∫ y : E, tail y
  have htail_lim := (tendsto_rpow_mul_exp_neg_div_zero (Module.finrank ℝ E) hδ).mul_const M
  rw [zero_mul] at htail_lim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    htail_lim.eventually (gt_mem_nhds (half_pos hε))] with c ⟨hc0, hc12⟩ hctail
  split_ifs with hc0'
  · rw [dist_eq_norm]; let φ : 𝓢(E, ℂ) := gaussianApproxId c hc0'
    have hpair : T (paperFourierSchwartz φ) - g 0 = ∫ y : E, (g y - g 0) * φ y := by
      conv_lhs =>
        rw [show T (paperFourierSchwartz φ) = ∫ y : E, g y * φ y by
            rw [← paperFourierDist_apply, hrep.apply_eq],
          show g 0 = ∫ y : E, g 0 * φ y by
            rw [integral_const_mul, integral_gaussianApproxId c hc0', mul_one]]
      rw [← integral_sub (hrep.integrable_mul φ) ((φ.integrable (μ := volume)).const_mul (g 0))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => (sub_mul _ _ _).symm)
    set κ : ℝ := (4 * π * c) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    set α : ℝ := κ * Real.exp (-(δ ^ 2 / (8 * c)))
    have hκ_nn : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
    have hpt : ∀ y : E, ‖(g y - g 0) * φ y‖ ≤ (ε / 2) * ‖φ y‖ + α * tail y := fun y => by
      rw [norm_mul]; by_cases hy : ‖y‖ < δ
      · have hgy : ‖g y - g 0‖ < ε / 2 := by
          simpa [dist_eq_norm] using hδ_ball (by simpa [dist_eq_norm] using hy)
        have ht : 0 ≤ α * tail y :=
          mul_nonneg (mul_nonneg hκ_nn (Real.exp_nonneg _)) (by dsimp [tail]; positivity)
        linarith [mul_le_mul_of_nonneg_right hgy.le (norm_nonneg (φ y))]
      · push Not at hy
        have hnorm_g : ‖φ y‖ = κ * Real.exp (-((4 * c)⁻¹ * ‖y‖ ^ 2)) := by
          rw [gaussianApproxId_eq_ofReal c hc0' y, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg hκ_nn (Real.exp_nonneg _))]
        have hexp_le : Real.exp (-((4 * c)⁻¹ * ‖y‖ ^ 2)) ≤
            Real.exp (-(δ ^ 2 / (8 * c))) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hcoef : 1 / (8 * c) ≤ (4 * c)⁻¹ - 1 / 4 := by
            have : (4 * c)⁻¹ - 1 / 4 - 1 / (8 * c) = (1 - 2 * c) / (8 * c) := by
              field_simp [hc0.ne']; ring
            linarith [div_nonneg (by linarith : 0 ≤ 1 - 2 * c) (by positivity : 0 ≤ 8 * c)]
          linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg δ),
            mul_le_mul_of_nonneg_left (show δ ^ 2 ≤ ‖y‖ ^ 2 by nlinarith)
              (by linarith [show (0 : ℝ) < 1 / (8 * c) by positivity] : 0 ≤ (4 * c)⁻¹ - 1 / 4),
            show δ ^ 2 / (8 * c) = (1 / (8 * c)) * δ ^ 2 by ring]
        have h1 : ‖g y - g 0‖ * ‖φ y‖ ≤ α * tail y := by
          rw [hnorm_g, show α * tail y = ‖g y - g 0‖ *
            (κ * (Real.exp (-(δ ^ 2 / (8 * c))) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2))) by
              dsimp [α, tail]; ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hκ_nn) (norm_nonneg _)
        linarith [show 0 ≤ (ε / 2) * ‖φ y‖ by positivity]
    have hint_l : Integrable (fun y : E => ‖(g y - g 0) * φ y‖) volume :=
      ((hrep.integrable_mul φ).sub ((φ.integrable (μ := volume)).const_mul (g 0))).norm.congr
        (Filter.Eventually.of_forall fun y => by change ‖g y * φ y - g 0 * φ y‖ = _; rw [← sub_mul])
    have hint_r1 := (φ.integrable (μ := volume)).norm.const_mul (ε / 2)
    have hbound : ‖∫ y : E, (g y - g 0) * φ y‖ ≤ ε / 2 + α * M :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono hint_l (hint_r1.add (hg14_int.const_mul α)) hpt).trans_eq <| by
          dsimp only [Pi.add_apply]; rw [integral_add hint_r1 (hg14_int.const_mul α),
            integral_const_mul, integral_const_mul, integral_norm_gaussianApproxId c hc0', mul_one]
    rw [hpair]; linarith
  · exact (hc0' hc0).elim

end GaussianApproxId

/-! ### Part 3: Helper Integrals and Counterexample to Proposition B.8 -/

section CounterexampleB8

private noncomputable def e2Meas : (ℂ × ℂ) ≃ᵐ E2 :=
  (MeasurableEquiv.finTwoArrow (α := ℂ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℂ))

private noncomputable def e2Iso : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] E2 where
  toFun p := WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2]
  invFun x := WithLp.toLp 2 (x 0, x 1)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    let v : E2 := WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2]
    change ‖v‖ = ‖p‖
    have h1 : ‖v‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]; rfl
    have h2 : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg v, norm_nonneg p]

private lemma e2Meas_mp : MeasurePreserving e2Meas volume volume := by
  rw [show (e2Meas : ℂ × ℂ → E2) = e2Iso ∘ WithLp.toLp 2 by ext p i; fin_cases i <;> rfl]
  exact e2Iso.measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ)
private lemma euclid2_norm_sq (x : E2) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
private lemma proj0_cont : Continuous (fun x : E2 => x 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℂ] ℂ).continuous
private lemma proj1_cont : Continuous (fun x : E2 => x 1) :=
  (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℂ] ℂ).continuous
private lemma hasTemperateGrowth_norm_sq_proj (i : Fin 2) :
    (fun x : E2 => ‖x i‖ ^ 2).HasTemperateGrowth := by
  have hi : (fun x : E2 => x i).HasTemperateGrowth :=
    ((EuclideanSpace.proj i : E2 →L[ℂ] ℂ).restrictScalars ℝ).hasTemperateGrowth
  rw [show (fun x : E2 => ‖x i‖ ^ 2) = fun x => (x i).re ^ 2 + (x i).im ^ 2 by
    ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
  exact ((Complex.reCLM.hasTemperateGrowth.comp hi).pow 2).add
    ((Complex.imCLM.hasTemperateGrowth.comp hi).pow 2)
private lemma polarCoord_target_eq : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
private lemma measurableSet_polarCoord_target : MeasurableSet polarCoord.target :=
  measurableSet_Ioi.prod measurableSet_Ioo

private lemma integrable_inv_norm_mul_radial {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ r : ℝ, 0 ≤ f r) (hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    Integrable (fun z : ℂ => ‖z‖⁻¹ * f ‖z‖) volume := by
  refine ⟨((continuous_norm.measurable.inv).mul (hf_meas.comp continuous_norm.measurable)
    ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg z)) (hf_nn ‖z‖)),
    ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ENNReal.ofReal (‖Complex.polarCoord.symm p‖⁻¹ * f ‖Complex.polarCoord.symm p‖) =
      ENNReal.ofReal (f p.1) := fun p hp => by
    rw [smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hp.1,
      ← ENNReal.ofReal_mul hp.1.le, ← mul_assoc, mul_inv_cancel₀ hp.1.ne', one_mul]
  rw [setLIntegral_congr_fun measurableSet_polarCoord_target hcongr, polarCoord_target_eq,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f p.1))
      (ENNReal.continuous_ofReal.measurable.comp (hf_meas.comp measurable_fst)).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (by fun_prop : Measurable fun x => ENNReal.ofReal (f x))]
  refine ENNReal.mul_lt_top ?_ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  exact (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall hf_nn)).mp hf_int.hasFiniteIntegral

private lemma integrable_inv_norm_mul_exp {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ => ‖z‖⁻¹ * Real.exp (-c * ‖z‖ ^ 2)) volume :=
  integrable_inv_norm_mul_radial (by fun_prop) (fun _ => Real.exp_nonneg _)
    (integrable_exp_neg_mul_sq hc).integrableOn
private lemma integrable_norm_mul_exp {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ => ‖z‖ * Real.exp (-c * ‖z‖ ^ 2)) volume := by
  refine Integrable.mono' ((integrable_inv_norm_mul_exp (half_pos hc)).const_mul (2 / c))
    (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]; by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hmul : (c / 2) * ‖z‖ ^ 2 * Real.exp (-c * ‖z‖ ^ 2) ≤ Real.exp (-(c / 2) * ‖z‖ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right (show (c / 2) * ‖z‖ ^ 2 ≤ Real.exp ((c / 2) * ‖z‖ ^ 2)
        by linarith [Real.add_one_le_exp ((c / 2) * ‖z‖ ^ 2)]) (Real.exp_nonneg (-c * ‖z‖ ^ 2))
      rwa [← Real.exp_add, show (c / 2) * ‖z‖ ^ 2 + -c * ‖z‖ ^ 2 = -(c / 2) * ‖z‖ ^ 2 by ring] at h1
    rw [show ‖z‖ * Real.exp (-c * ‖z‖ ^ 2) =
        ((2 / c) * ‖z‖⁻¹) * ((c / 2) * ‖z‖ ^ 2 * Real.exp (-c * ‖z‖ ^ 2)) by
      field_simp [hc.ne', hpos.ne'], mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (norm_nonneg z))) (by positivity)
private lemma polar_quad_im (r₁ θ₁ r₂ θ₂ : ℝ) :
    (Complex.polarCoord.symm (r₁, θ₁) * Complex.polarCoord.symm (r₂, θ₂)).im =
      r₁ * r₂ * sin (θ₁ + θ₂) := by
  rw [Complex.polarCoord_symm_apply, Complex.polarCoord_symm_apply, Real.sin_add]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul, sub_zero]
  ring
private lemma integral_inv_sq_add_sin_sq_half_pi {c β : ℝ} (hc : 0 < c) :
    ∫ ψ in (0 : ℝ)..(π / 2), c / (2 * (c ^ 2 + β ^ 2 * sin ψ ^ 2)) =
      π / (4 * sqrt (c ^ 2 + β ^ 2)) := by
  set r : ℝ := sqrt (c ^ 2 + β ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = c ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  let f (ψ : ℝ) : ℝ := c / (2 * (c ^ 2 + β ^ 2 * sin ψ ^ 2))
  let F (ψ : ℝ) : ℝ := (1 / (2 * r)) * arctan ((r / c) * tan ψ)
  have hf_cont : Continuous f := by
    have : ∀ ψ : ℝ, 2 * (c ^ 2 + β ^ 2 * sin ψ ^ 2) ≠ 0 := fun _ => by positivity
    fun_prop (disch := assumption)
  have hderiv : ∀ ψ ∈ Ico (0 : ℝ) (π / 2), HasDerivAt F (f ψ) ψ := fun ψ hψ => by
    have hcos_pos : 0 < cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
    refine (((Real.hasDerivAt_arctan ((r / c) * tan ψ)).comp ψ ((Real.hasDerivAt_tan
      hcos_pos.ne').const_mul (r / c))).const_mul (1 / (2 * r))).congr_deriv ?_
    dsimp [f]; rw [Real.tan_eq_sin_div_cos]
    have hden : 0 < c ^ 2 + β ^ 2 * sin ψ ^ 2 := by positivity
    have hden2 : 0 < 1 + (r / c * (sin ψ / cos ψ)) ^ 2 := by positivity
    field_simp [hc.ne', hr_pos.ne', hcos_pos.ne', hden.ne', hden2.ne']
    nlinarith [hr_sq, Real.cos_sq_add_sin_sq ψ]
  have htan_top : Tendsto tan (𝓝[<] (π / 2)) atTop := by
    have hsin : Tendsto sin (𝓝[<] (π / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds
    have hcos : Tendsto cos (𝓝[<] (π / 2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within cos (by
        simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT Real.pi_div_two_pos] with t ht
            exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
    exact (Filter.Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos)).congr
      fun t => by dsimp only [Function.comp_apply]; rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have hlim_rhs : Tendsto F (𝓝[<] (π / 2)) (𝓝 (π / (4 * r))) := by
    have h3 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < r / c) htan_top)).const_mul (1 / (2 * r))
    rwa [show (1 / (2 * r)) * (π / 2) = π / (4 * r) by ring] at h3
  refine tendsto_nhds_unique (((intervalIntegral.continuous_primitive
    (fun a b => hf_cont.intervalIntegrable a b) 0).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_) hlim_rhs
  filter_upwards [Ioo_mem_nhdsLT Real.pi_div_two_pos] with t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := f) (a := 0) (b := t)
    (fun ψ hψ => hderiv ψ ⟨(uIcc_of_le ht.1.le ▸ hψ).1,
      lt_of_le_of_lt (uIcc_of_le ht.1.le ▸ hψ).2 ht.2⟩) (hf_cont.intervalIntegrable 0 t),
    show F 0 = 0 by simp [F], sub_zero]
private lemma integral_inv_sq_add_sin_sq_neg_pi_pi {c β : ℝ} (hc : 0 < c) (θ₁ : ℝ) :
    ∫ θ₂ in Ioo (-π) π, c / (2 * (c ^ 2 + β ^ 2 * sin (θ₁ + θ₂) ^ 2)) =
      π / sqrt (c ^ 2 + β ^ 2) := by
  let g (ψ : ℝ) : ℝ := c / (2 * (c ^ 2 + β ^ 2 * sin ψ ^ 2))
  have hg_per : Function.Periodic g π := fun ψ => by dsimp [g]; rw [Real.sin_add_pi, neg_sq]
  have hg_per2 : Function.Periodic g (2 * π) := fun ψ => by
    rw [show ψ + 2 * π = (ψ + π) + π by ring, hg_per, hg_per]
  have hg_cont : Continuous g := by
    have : ∀ ψ : ℝ, 2 * (c ^ 2 + β ^ 2 * sin ψ ^ 2) ≠ 0 := fun _ => by positivity
    fun_prop (disch := assumption)
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  change ∫ θ₂ in (-π)..π, g (θ₁ + θ₂) = _
  rw [show (fun θ₂ => g (θ₁ + θ₂)) = (fun θ₂ => g (θ₂ + θ₁)) from by ext x; rw [add_comm],
    intervalIntegral.integral_comp_add_right]
  have hshift : ∫ ψ in (-π + θ₁)..(π + θ₁), g ψ = ∫ ψ in (-π)..π, g ψ := by
    simpa [show -π + θ₁ + 2 * π = π + θ₁ by ring, show -π + 2 * π = π by ring] using
      hg_per2.intervalIntegral_add_eq (-π + θ₁) (-π)
  have hneg : ∫ ψ in (-π)..(0 : ℝ), g ψ = ∫ ψ in (0 : ℝ)..π, g ψ := by
    simpa [show -π + π = 0 by ring, zero_add] using hg_per.intervalIntegral_add_eq (-π) 0
  have hsub := intervalIntegral.integral_comp_sub_left g π (a := 0) (b := π / 2)
  rw [show (fun ψ => g (π - ψ)) = g from funext fun ψ => by dsimp [g]; rw [Real.sin_pi_sub],
    show π - π / 2 = π / 2 by ring, sub_zero] at hsub
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _), hneg,
    ← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
    ← hsub, integral_inv_sq_add_sin_sq_half_pi hc]; ring

/-- The integrand `|x₁|⁻¹ |x₂|⁻¹ E(offDiag2, x)` on `EuclideanSpace ℂ (Fin 2)` corresponding to
`s₁ = s₂ = -1`. -/
noncomputable def twistedNegOneIntegrand (x : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ((‖x 0‖ : ℝ) : ℂ)⁻¹ * ((‖x 1‖ : ℝ) : ℂ)⁻¹ * quadExpE offDiag2 x
theorem twistedNegOneIntegrand_apply (x : EuclideanSpace ℂ (Fin 2)) :
    twistedNegOneIntegrand x =
      ((‖x 0‖ : ℝ) : ℂ)⁻¹ * ((‖x 1‖ : ℝ) : ℂ)⁻¹ * quadExpE offDiag2 x := by rfl
private lemma measurable_twistedNegOneIntegrand : Measurable twistedNegOneIntegrand :=
  ((Complex.continuous_ofReal.comp proj0_cont.norm).measurable.inv.mul
    (Complex.continuous_ofReal.comp proj1_cont.norm).measurable.inv).mul (measurable_quadExpE _)
private lemma norm_twistedNegOneIntegrand (x : E2) :
    ‖twistedNegOneIntegrand x‖ = ‖x 0‖⁻¹ * ‖x 1‖⁻¹ := by
  dsimp [twistedNegOneIntegrand]
  rw [norm_mul, norm_mul, norm_quadExpE, mul_one, norm_inv, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
private noncomputable def negOneWeight (x : E2) : ℂ :=
  ((1 + ‖x 0‖ ^ 2 : ℝ) : ℂ) * ((1 + ‖x 1‖ ^ 2 : ℝ) : ℂ)
private lemma negOneWeight_hasTemperateGrowth : negOneWeight.HasTemperateGrowth :=
  (Complex.ofRealCLM.hasTemperateGrowth.comp
    ((Function.HasTemperateGrowth.const (1 : ℝ)).add (hasTemperateGrowth_norm_sq_proj 0))).mul
    (Complex.ofRealCLM.hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const (1 : ℝ)).add (hasTemperateGrowth_norm_sq_proj 1)))
private lemma negOneWeight_ne_zero (x : E2) : negOneWeight x ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr (by positivity))
private lemma twistedNegOne_weighted_integrable :
    Integrable (fun x : E2 => (negOneWeight x)⁻¹ * twistedNegOneIntegrand x) volume := by
  rw [← e2Meas_mp.integrable_comp_emb e2Meas.measurableEmbedding]
  have h1 : Integrable (fun z : ℂ => ‖z‖⁻¹ * (1 + ‖z‖ ^ 2)⁻¹) volume :=
    integrable_inv_norm_mul_radial (by fun_prop) (fun _ => by positivity)
      integrable_inv_one_add_sq.integrableOn
  refine (h1.mul_prod h1).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (((((Complex.continuous_ofReal.comp (continuous_const.add (proj0_cont.norm.pow 2))).mul
      (Complex.continuous_ofReal.comp (continuous_const.add (proj1_cont.norm.pow 2)))
      ).measurable.inv).mul measurable_twistedNegOneIntegrand).comp
      e2Meas.measurable).aestronglyMeasurable
  · dsimp only [Function.comp_apply]; rw [norm_mul, norm_inv, norm_twistedNegOneIntegrand]
    change (‖((1 + ‖p.1‖ ^ 2 : ℝ) : ℂ) * ((1 + ‖p.2‖ ^ 2 : ℝ) : ℂ)‖)⁻¹ * (‖p.1‖⁻¹ * ‖p.2‖⁻¹) ≤ _
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_inv]
    ring_nf; exact le_rfl
/-- Tempered distribution on `EuclideanSpace ℂ (Fin 2)` represented by `twistedNegOneIntegrand`. -/
noncomputable def twistedNegOneDist : 𝓢'(EuclideanSpace ℂ (Fin 2), ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ negOneWeight
    (integrableToDist (fun x => (negOneWeight x)⁻¹ * twistedNegOneIntegrand x)
      twistedNegOne_weighted_integrable)
theorem isRepresentedBy_twistedNegOneDist :
    IsRepresentedBy twistedNegOneDist twistedNegOneIntegrand := by
  have hrep_w := isRepresentedBy_integrableToDist _ twistedNegOne_weighted_integrable
  rw [isRepresentedBy_iff]; refine ⟨?_, fun h => ?_⟩
  · rw [locallyIntegrable_iff]; intro K hK
    have hcont_w : Continuous negOneWeight :=
      (Complex.continuous_ofReal.comp (continuous_const.add (proj0_cont.norm.pow 2))).mul
        (Complex.continuous_ofReal.comp (continuous_const.add (proj1_cont.norm.pow 2)))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_w.continuousOn
    have hcancel : ∀ x, negOneWeight x * ((negOneWeight x)⁻¹ * twistedNegOneIntegrand x) =
        twistedNegOneIntegrand x := fun x => by
      rw [← mul_assoc, mul_inv_cancel₀ (negOneWeight_ne_zero x), one_mul]
    refine (twistedNegOne_weighted_integrable.norm.const_mul (max C 0)).integrableOn.mono'
      ((hcont_w.aestronglyMeasurable.mul twistedNegOne_weighted_integrable.aestronglyMeasurable
        ).congr (Filter.Eventually.of_forall hcancel)).restrict ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    conv_lhs => rw [← hcancel x]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
  · let wh : 𝓢(E2, ℂ) := SchwartzMap.smulLeftCLM ℂ negOneWeight h
    have hEq : ∀ x, ((negOneWeight x)⁻¹ * twistedNegOneIntegrand x) * wh x =
        twistedNegOneIntegrand x * h x := fun x => by
      dsimp [wh]; rw [SchwartzMap.smulLeftCLM_apply_apply negOneWeight_hasTemperateGrowth,
        smul_eq_mul, show (negOneWeight x)⁻¹ * twistedNegOneIntegrand x * (negOneWeight x * h x) =
          ((negOneWeight x)⁻¹ * negOneWeight x) * (twistedNegOneIntegrand x * h x) by ring,
        inv_mul_cancel₀ (negOneWeight_ne_zero x), one_mul]
    refine ⟨(hrep_w.integrable_mul wh).congr (Filter.Eventually.of_forall hEq), ?_⟩
    rw [twistedNegOneDist, TemperedDistribution.smulLeftCLM_apply_apply, hrep_w.apply_eq wh]
    exact integral_congr_ae (Filter.Eventually.of_forall hEq)
private lemma cexp_twoParam_eq_ofReal (c₁ c₂ : ℝ) (x : E2) :
    Complex.exp (-(c₁ : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c₂ : ℂ) * (‖x 1‖ : ℂ) ^ 2) =
      ((Real.exp (-c₁ * ‖x 0‖ ^ 2 - c₂ * ‖x 1‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring
private lemma integrable_twistedNegOne_exp {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Integrable (fun x : E2 => twistedNegOneIntegrand x *
      Complex.exp (-(c₁ : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c₂ : ℂ) * (‖x 1‖ : ℂ) ^ 2)) volume := by
  rw [← e2Meas_mp.integrable_comp_emb e2Meas.measurableEmbedding]
  refine ((integrable_inv_norm_mul_exp hc₁).mul_prod (integrable_inv_norm_mul_exp hc₂)).mono' ?_
    (Filter.Eventually.of_forall fun p => ?_)
  · exact ((measurable_twistedNegOneIntegrand.mul (Complex.continuous_exp.comp
      ((continuous_const.mul ((Complex.continuous_ofReal.comp proj0_cont.norm).pow 2)).sub
        (continuous_const.mul ((Complex.continuous_ofReal.comp proj1_cont.norm).pow 2)))
      ).measurable).comp e2Meas.measurable).aestronglyMeasurable
  · dsimp only [Function.comp_apply]
    rw [norm_mul, norm_twistedNegOneIntegrand, cexp_twoParam_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    change ‖p.1‖⁻¹ * ‖p.2‖⁻¹ * Real.exp (-c₁ * ‖p.1‖ ^ 2 - c₂ * ‖p.2‖ ^ 2) ≤ _
    rw [show -c₁ * ‖p.1‖ ^ 2 - c₂ * ‖p.2‖ ^ 2 = (-c₁ * ‖p.1‖ ^ 2) + (-c₂ * ‖p.2‖ ^ 2) by ring,
      Real.exp_add]; ring_nf; exact le_rfl
private lemma twistedNegOne_twoParam_eq_diag {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∫ x : E2, twistedNegOneIntegrand x *
        Complex.exp (-(c₁ : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c₂ : ℂ) * (‖x 1‖ : ℂ) ^ 2)) =
    ∫ x : E2, twistedNegOneIntegrand x *
        Complex.exp (-((sqrt (c₁ * c₂) : ℝ) : ℂ) * (‖x 0‖ : ℂ) ^ 2 -
          ((sqrt (c₁ * c₂) : ℝ) : ℂ) * (‖x 1‖ : ℂ) ^ 2) := by
  set c : ℝ := sqrt (c₁ * c₂); have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
  set lam : ℝ := (c₂ / c₁) ^ (1 / 4 : ℝ); have hlam : 0 < lam := by positivity
  have hlam_sq : lam ^ 2 = sqrt (c₂ / c₁) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hc1_lam : c₁ * lam ^ 2 = c := by
    rw [show c₁ * lam ^ 2 = sqrt (c₁ ^ 2) * sqrt (c₂ / c₁) by rw [Real.sqrt_sq hc₁.le, hlam_sq],
      ← Real.sqrt_mul (sq_nonneg c₁)]; congr 1; field_simp [hc₁.ne']
  have hc2_lam : c₂ * (lam⁻¹) ^ 2 = c := by
    rw [show c₂ * (lam⁻¹) ^ 2 = sqrt (c₂ ^ 2) * sqrt ((c₂ / c₁)⁻¹) by
        rw [Real.sqrt_sq hc₂.le, inv_pow, hlam_sq, Real.sqrt_inv],
      ← Real.sqrt_mul (sq_nonneg c₂)]; congr 1; field_simp [hc₂.ne']
  have hint : ∀ {a b : ℝ}, 0 < a → 0 < b → Integrable (fun p : ℂ × ℂ =>
      twistedNegOneIntegrand (e2Meas p) * Complex.exp (-(a : ℂ) * (‖(e2Meas p) 0‖ : ℂ) ^ 2 -
        (b : ℂ) * (‖(e2Meas p) 1‖ : ℂ) ^ 2)) (volume.prod volume) := fun ha hb => by
    rw [← Measure.volume_eq_prod]
    exact (e2Meas_mp.integrable_comp_emb e2Meas.measurableEmbedding).mpr
      (integrable_twistedNegOne_exp ha hb)
  rw [← e2Meas_mp.integral_comp' _, ← e2Meas_mp.integral_comp' _, Measure.volume_eq_prod,
    integral_prod _ (hint hc₁ hc₂), integral_prod _ (hint hc hc)]
  have hsc : ∀ (r : ℝ) (hr : 0 < r) (g : ℂ → ℂ),
      ∫ z : ℂ, g z = (r ^ Module.finrank ℝ ℂ) • ∫ z : ℂ, g (r • z) := fun r hr g => by
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume) g r (hR := hr.le),
      smul_smul, mul_inv_cancel₀ (pow_pos hr _).ne', one_smul]
  rw [hsc lam hlam, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z₁ => ?_)
  dsimp only; rw [hsc lam⁻¹ (inv_pos.mpr hlam), smul_smul, inv_pow,
    mul_inv_cancel₀ (pow_pos hlam _).ne', one_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z₂ => ?_)
  dsimp only [twistedNegOneIntegrand]; rw [quadExpE_offDiag2, quadExpE_offDiag2]
  change ((‖lam • z₁‖ : ℝ) : ℂ)⁻¹ * ((‖lam⁻¹ • z₂‖ : ℝ) : ℂ)⁻¹ *
      Complex.exp (4 * Complex.I * (((lam • z₁) * (lam⁻¹ • z₂)).im : ℂ)) *
      Complex.exp (-(c₁ : ℂ) * (‖lam • z₁‖ : ℂ) ^ 2 - (c₂ : ℂ) * (‖lam⁻¹ • z₂‖ : ℂ) ^ 2) =
    ((‖z₁‖ : ℝ) : ℂ)⁻¹ * ((‖z₂‖ : ℝ) : ℂ)⁻¹ * Complex.exp (4 * Complex.I * ((z₁ * z₂).im : ℂ)) *
      Complex.exp (-(c : ℂ) * (‖z₁‖ : ℂ) ^ 2 - (c : ℂ) * (‖z₂‖ : ℂ) ^ 2)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), Complex.real_smul, Complex.real_smul]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rw [show ((lam : ℂ) * z₁) * (((lam⁻¹ : ℝ) : ℂ) * z₂) = z₁ * z₂ by push_cast; field_simp [hlamC],
    show ((lam * ‖z₁‖ : ℝ) : ℂ)⁻¹ * ((lam⁻¹ * ‖z₂‖ : ℝ) : ℂ)⁻¹ =
        ((‖z₁‖ : ℝ) : ℂ)⁻¹ * ((‖z₂‖ : ℝ) : ℂ)⁻¹ by
      push_cast; rw [mul_inv, mul_inv, inv_inv]; field_simp [hlamC],
    show -(c₁ : ℂ) * ((lam * ‖z₁‖ : ℝ) : ℂ) ^ 2 - (c₂ : ℂ) * ((lam⁻¹ * ‖z₂‖ : ℝ) : ℂ) ^ 2 =
        -(c : ℂ) * (‖z₁‖ : ℂ) ^ 2 - (c : ℂ) * (‖z₂‖ : ℂ) ^ 2 by
      have hc1' : (c₁ : ℂ) * (lam : ℂ) ^ 2 = (c : ℂ) := by exact_mod_cast hc1_lam
      have hc2' : (c₂ : ℂ) * ((lam⁻¹ : ℝ) : ℂ) ^ 2 = (c : ℂ) := by exact_mod_cast hc2_lam
      push_cast at hc2' ⊢; linear_combination -(‖z₁‖ : ℂ) ^ 2 * hc1' - (‖z₂‖ : ℂ) ^ 2 * hc2']

private lemma twistedNegOne_diag_re_eq {c : ℝ} (hc : 0 < c) :
    (∫ x : E2, twistedNegOneIntegrand x *
        Complex.exp (-(c : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c : ℂ) * (‖x 1‖ : ℂ) ^ 2)).re =
      2 * π ^ 2 * ∫ φ in (0 : ℝ)..(π / 2), (sqrt (c ^ 2 + 4 * sin (2 * φ) ^ 2))⁻¹ := by
  let μI := volume.restrict (Ioi (0 : ℝ)); let μA := volume.restrict (Ioo (-π) π)
  let μR := μI.prod μI; let μT := μA.prod μA; let I₀ := Ioo (0 : ℝ) (π / 2)
  let z (φ θ₁ θ₂ : ℝ) : ℂ := (c : ℂ) - (2 * sin (2 * φ) * sin (θ₁ + θ₂) : ℝ) * Complex.I
  let w (φ θ₁ θ₂ : ℝ) : ℂ := 2 * z φ θ₁ θ₂
  let qRe (φ θ₁ θ₂ : ℝ) : ℝ := c / (2 * (c ^ 2 + 4 * sin (2 * φ) ^ 2 * sin (θ₁ + θ₂) ^ 2))
  let F (t r : ℝ × ℝ) : ℂ := Complex.exp (4 * Complex.I * ((r.1 * r.2 * sin (t.1 + t.2) : ℝ) : ℂ) -
    (c : ℂ) * (r.1 : ℂ) ^ 2 - (c : ℂ) * (r.2 : ℂ) ^ 2)
  have hTgt : volume.restrict polarCoord.target = μI.prod μA := by
    rw [polarCoord_target_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hvol_I₀ : volume I₀ ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hF_int : Integrable (Function.uncurry F) (μT.prod μR) := by
    have hA : Integrable (fun _ : ℝ => (1 : ℝ)) μA :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    have hG := (integrable_exp_neg_mul_sq hc).integrableOn (s := Ioi (0 : ℝ))
    have hdom : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.exp (-c * q.2.1 ^ 2) * Real.exp (-c * q.2.2 ^ 2)) (μT.prod μR) := by
      simpa [one_mul] using (hA.mul_prod hA).mul_prod (hG.mul_prod hG)
    refine hdom.mono' (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨t, r⟩ => ?_)
    dsimp only [Function.uncurry, F]; rw [Complex.norm_exp, ← Real.exp_add]
    refine le_of_eq (congrArg Real.exp ?_)
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, sq]; ring
  have hJ_polar : (∫ x : E2, twistedNegOneIntegrand x *
        Complex.exp (-(c : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c : ℂ) * (‖x 1‖ : ℂ) ^ 2)) =
      ∫ t, (∫ r, F t r ∂μR) ∂μT := by
    have hint_c : Integrable (fun p : ℂ × ℂ => twistedNegOneIntegrand (e2Meas p) *
        Complex.exp (-(c : ℂ) * (‖(e2Meas p) 0‖ : ℂ) ^ 2 - (c : ℂ) * (‖(e2Meas p) 1‖ : ℂ) ^ 2))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (e2Meas_mp.integrable_comp_emb e2Meas.measurableEmbedding).mpr
        (integrable_twistedNegOne_exp hc hc)
    rw [← e2Meas_mp.integral_comp' _, Measure.volume_eq_prod, integral_prod _ hint_c,
      ← Complex.integral_comp_polarCoord_symm]
    have hstep : (∫ p₁ in polarCoord.target, p₁.1 • ∫ z₂ : ℂ,
          twistedNegOneIntegrand (e2Meas (Complex.polarCoord.symm p₁, z₂)) *
            Complex.exp (-(c : ℂ) * (‖(e2Meas (Complex.polarCoord.symm p₁, z₂)) 0‖ : ℂ) ^ 2 -
              (c : ℂ) * (‖(e2Meas (Complex.polarCoord.symm p₁, z₂)) 1‖ : ℂ) ^ 2)) =
        ∫ p₁ in polarCoord.target, ∫ p₂ in polarCoord.target, F (p₁.2, p₂.2) (p₁.1, p₂.1) := by
      refine setIntegral_congr_fun measurableSet_polarCoord_target fun p₁ hp₁ => ?_
      rw [← Complex.integral_comp_polarCoord_symm, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_polarCoord_target fun p₂ hp₂ => ?_
      dsimp only [twistedNegOneIntegrand, F]; rw [quadExpE_offDiag2]
      let u₁ := Complex.polarCoord.symm p₁; let u₂ := Complex.polarCoord.symm p₂
      change p₁.1 • (p₂.1 • (((‖u₁‖ : ℝ) : ℂ)⁻¹ * ((‖u₂‖ : ℝ) : ℂ)⁻¹ *
          Complex.exp (4 * Complex.I * ((u₁ * u₂).im : ℂ)) *
          Complex.exp (-(c : ℂ) * (‖u₁‖ : ℂ) ^ 2 - (c : ℂ) * (‖u₂‖ : ℂ) ^ 2))) = _
      rw [Complex.norm_polarCoord_symm, Complex.norm_polarCoord_symm, abs_of_pos hp₁.1,
        abs_of_pos hp₂.1, polar_quad_im, smul_smul, Complex.real_smul,
        mul_assoc ((p₁.1 : ℂ)⁻¹ * (p₂.1 : ℂ)⁻¹), ← Complex.exp_add, ← mul_assoc,
        show ((p₁.1 * p₂.1 : ℝ) : ℂ) * ((p₁.1 : ℂ)⁻¹ * (p₂.1 : ℂ)⁻¹) = 1 by
          rw [Complex.ofReal_mul]
          field_simp [Complex.ofReal_ne_zero.mpr hp₁.1.ne', Complex.ofReal_ne_zero.mpr hp₂.1.ne'],
        one_mul]; congr 1; ring
    rw [hstep]
    let idR := MeasurableEquiv.refl ℝ
    let pA1 := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ × ℝ)
    let pA2 := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
    let eSwap : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
      ((((pA1.trans (idR.prodCongr pA2.symm)).trans
        (idR.prodCongr ((MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).prodCongr idR))).trans
        (idR.prodCongr pA2)).trans pA1.symm).trans
        (MeasurableEquiv.prodComm (α := ℝ × ℝ) (β := ℝ × ℝ))
    have heSwap_mp : MeasurePreserving eSwap
        ((volume.restrict polarCoord.target).prod (volume.restrict polarCoord.target))
        (μT.prod μR) := by
      rw [hTgt]
      have mpI := MeasurePreserving.id μI
      exact Measure.measurePreserving_swap.comp (((measurePreserving_prodAssoc μI μI μT).symm _
        ).comp ((mpI.prod (measurePreserving_prodAssoc μI μA μA)).comp ((mpI.prod
          (Measure.measurePreserving_swap.prod (MeasurePreserving.id μA))).comp ((mpI.prod
            ((measurePreserving_prodAssoc μA μI μA).symm _)).comp
            (measurePreserving_prodAssoc μI μA (μI.prod μA))))))
    have hSwap_int : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F (q.1.2, q.2.2) (q.1.1, q.2.1))
        ((volume.restrict polarCoord.target).prod (volume.restrict polarCoord.target)) :=
      (heSwap_mp.integrable_comp_emb eSwap.measurableEmbedding).mpr hF_int
    rw [← integral_prod _ hSwap_int]
    change ∫ q, Function.uncurry F (eSwap q) ∂_ = _
    rw [heSwap_mp.integral_comp' _, integral_prod _ hF_int]; rfl
  rw [hJ_polar]
  have hinner_eval : ∀ t : ℝ × ℝ, ∫ r, F t r ∂μR = ∫ φ in I₀, (w φ t.1 t.2)⁻¹ := fun t => by
    have hμR : μR = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      dsimp [μR, μI]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hμR, ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      ← integral_comp_polarCoord_symm]
    have hset : ∀ q ∈ polarCoord.target,
        q.1 • (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (F t) (polarCoord.symm q) =
          (Ioi (0 : ℝ) ×ˢ I₀).indicator
            (fun q => (q.1 : ℂ) * Complex.exp (-z q.2 t.1 t.2 * (q.1 : ℂ) ^ 2)) q := fun q hq => by
      have hiff : polarCoord.symm q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔ q ∈ Ioi (0 : ℝ) ×ˢ I₀ := by
        simp only [mem_prod, mem_Ioi, polarCoord_symm_apply, hq.1, true_and]
        refine ⟨fun ⟨hcos, hsin⟩ => ⟨?_, ?_⟩, fun ⟨h0, hpi2⟩ =>
          ⟨mul_pos hq.1 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi2⟩),
           mul_pos hq.1 (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))⟩⟩
        · by_contra h; push Not at h
          linarith [pos_of_mul_pos_right hsin hq.1.le,
            Real.sin_nonpos_of_nonpos_of_neg_pi_le h hq.2.1.le]
        · by_contra h; push Not at h
          linarith [pos_of_mul_pos_right hcos hq.1.le,
            Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hq.2.2, Real.pi_pos])]
      by_cases hmem : q ∈ Ioi (0 : ℝ) ×ˢ I₀
      · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mpr hmem), Complex.real_smul]
        congr 1; dsimp [F, z]; rw [polarCoord_symm_apply]; congr 1
        have hsq : ((q.1 * cos q.2 : ℝ) : ℂ) ^ 2 + ((q.1 * sin q.2 : ℝ) : ℂ) ^ 2 = (q.1 : ℂ) ^ 2 :=
          by norm_cast; nlinarith [Real.cos_sq_add_sin_sq q.2]
        have hsin2 : ((2 * sin (2 * q.2) * sin (t.1 + t.2) : ℝ) : ℂ) * (q.1 : ℂ) ^ 2 =
            4 * (((q.1 * cos q.2) * (q.1 * sin q.2) * sin (t.1 + t.2) : ℝ) : ℂ) := by
          norm_cast; rw [Real.sin_two_mul]; ring
        linear_combination -(c : ℂ) * hsq - Complex.I * hsin2
      · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hiff.mp hmem), smul_zero]
    rw [setIntegral_congr_fun measurableSet_polarCoord_target hset,
      setIntegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo), polarCoord_target_eq,
      inter_eq_right.mpr (show Ioi (0 : ℝ) ×ˢ I₀ ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π from fun q hq =>
        ⟨hq.1, by linarith [hq.2.1, Real.pi_pos], by linarith [hq.2.2, Real.pi_pos]⟩),
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hint_pol : Integrable (fun q : ℝ × ℝ => (q.1 : ℂ) *
        Complex.exp (-z q.2 t.1 t.2 * (q.1 : ℂ) ^ 2)) (μI.prod (volume.restrict I₀)) := by
      have h1 : IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-c * ρ ^ 2)) (Ioi 0) volume :=
        ((integrable_rpow_mul_exp_neg_mul_sq hc (s := 1) (by norm_num)).integrableOn
          (s := Ioi (0 : ℝ))).congr_fun (fun ρ _ => by dsimp only; rw [Real.rpow_one])
          measurableSet_Ioi
      have hdom : Integrable (fun q : ℝ × ℝ => q.1 * Real.exp (-c * q.1 ^ 2))
          (μI.prod (volume.restrict I₀)) := by
        simpa [mul_one] using h1.mul_prod (integrableOn_const (C := (1 : ℝ)) hvol_I₀)
      refine hdom.mono' (by fun_prop : Continuous fun q : ℝ × ℝ => _).aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.1.le, Complex.norm_exp,
        show (-z q.2 t.1 t.2 * (q.1 : ℂ) ^ 2).re = -c * q.1 ^ 2 by
          dsimp [z]; rw [← Complex.ofReal_pow]
          simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring]
    rw [integral_prod_symm _ hint_pol]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    dsimp only [μI, w]; refine integral_mul_cexp_neg_mul_sq ?_
    simp only [z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]; linarith
  simp_rw [hinner_eval]
  have hre_den : ∀ φ θ₁ θ₂, (w φ θ₁ θ₂).re = 2 * c := fun φ θ₁ θ₂ => by
    simp only [w, z, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hw_ne : ∀ φ θ₁ θ₂, w φ θ₁ θ₂ ≠ 0 := fun φ θ₁ θ₂ h0 => by
    have h := congrArg Complex.re h0; rw [hre_den] at h; simp at h; linarith
  have hcont_inv : Continuous (fun q : (ℝ × ℝ) × ℝ => (w q.2 q.1.1 q.1.2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun q => hw_ne q.2 q.1.1 q.1.2
  have hfin_T : IsFiniteMeasure μT := by dsimp [μT, μA]; infer_instance
  have hint_t : Integrable (fun t : ℝ × ℝ => ∫ φ in I₀, (w φ t.1 t.2)⁻¹) μT := by
    refine Integrable.of_bound (StronglyMeasurable.integral_prod_right
      hcont_inv.stronglyMeasurable).aestronglyMeasurable ((π / 2) * (2 * c)⁻¹)
      (Filter.Eventually.of_forall fun t => (norm_integral_le_integral_norm _).trans ?_)
    refine (setIntegral_mono_on ((hcont_inv.comp (continuous_const.prodMk continuous_id)
      ).norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (C := (2 * c)⁻¹) hvol_I₀)
      measurableSet_Ioo fun φ _ => ?_).trans_eq (by rw [setIntegral_const, Measure.real,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal Real.pi_div_two_pos.le, smul_eq_mul])
    dsimp only [Function.comp_apply, id_eq]; rw [norm_inv]; refine inv_anti₀ (by positivity) ?_
    have hle := Complex.re_le_norm (w φ t.1 t.2); rwa [hre_den] at hle
  rw [re_integral_eq hint_t]
  have hre_inner : ∀ t : ℝ × ℝ, (∫ φ in I₀, (w φ t.1 t.2)⁻¹).re = ∫ φ in I₀, qRe φ t.1 t.2 := by
    intro t
    have hI : IntegrableOn (fun φ : ℝ => (w φ t.1 t.2)⁻¹) I₀ volume :=
      (hcont_inv.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [re_integral_eq hI]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    rw [Complex.inv_re, div_eq_div_iff (Complex.normSq_pos.mpr (hw_ne φ t.1 t.2)).ne'
      (by positivity), Complex.normSq_apply]
    simp only [w, z, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]; ring
  simp_rw [hre_inner]
  have hbd_re : ∀ φ θ₁ θ₂, ‖qRe φ θ₁ θ₂‖ ≤ (2 * c)⁻¹ := fun φ θ₁ θ₂ => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_left hc.le (by positivity : 0 < 2 * c ^ 2)
      (by nlinarith [sq_nonneg (sin (2 * φ) * sin (θ₁ + θ₂))])).trans_eq (by field_simp [hc.ne'])
  have hcont_re : Continuous (fun q : (ℝ × ℝ) × ℝ => qRe q.2 q.1.1 q.1.2) := by
    dsimp only [qRe]
    have : ∀ q : (ℝ × ℝ) × ℝ, 2 * (c ^ 2 + 4 * sin (2 * q.2) ^ 2 * sin (q.1.1 + q.1.2) ^ 2) ≠ 0 :=
      fun _ => by positivity
    fun_prop (disch := assumption)
  rw [integral_integral_swap (Integrable.of_bound hcont_re.aestronglyMeasurable
    (2 * c)⁻¹ (Filter.Eventually.of_forall fun q => hbd_re q.2 q.1.1 q.1.2))]
  have hinner_T : ∀ φ : ℝ, (∫ t, qRe φ t.1 t.2 ∂μT) =
      2 * π ^ 2 * (sqrt (c ^ 2 + 4 * sin (2 * φ) ^ 2))⁻¹ := fun φ => by
    have hIT : Integrable (fun t : ℝ × ℝ => qRe φ t.1 t.2) μT :=
      Integrable.of_bound (hcont_re.comp (continuous_id.prodMk continuous_const)
        ).aestronglyMeasurable (2 * c)⁻¹ (Filter.Eventually.of_forall fun t => hbd_re φ t.1 t.2)
    rw [integral_prod _ hIT]
    have hθ₂ : ∀ θ₁ : ℝ, ∫ θ₂ in Ioo (-π) π, qRe φ θ₁ θ₂ =
        π / sqrt (c ^ 2 + 4 * sin (2 * φ) ^ 2) := fun θ₁ => by
      dsimp only [qRe]; rw [← show (2 * sin (2 * φ)) ^ 2 = 4 * sin (2 * φ) ^ 2 by ring]
      exact integral_inv_sq_add_sin_sq_neg_pi_pi hc θ₁
    dsimp only [μA]; simp_rw [hθ₂]; rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ π - -π), smul_eq_mul]; ring
  simp_rw [hinner_T]; rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]

/-- Exact elliptic-integral formula for the real part of the two-parameter Gaussian pairing of
`twistedNegOneIntegrand`. -/
theorem twistedNegOne_twoParam_re_eq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∫ x : EuclideanSpace ℂ (Fin 2), twistedNegOneIntegrand x *
        Complex.exp (-(c₁ : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c₂ : ℂ) * (‖x 1‖ : ℂ) ^ 2)).re =
      2 * Real.pi ^ 2 *
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (Real.sqrt (c₁ * c₂ + 4 * Real.sin (2 * φ) ^ 2))⁻¹ := by
  rw [twistedNegOne_twoParam_eq_diag hc₁ hc₂,
    twistedNegOne_diag_re_eq (Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)),
    Real.sq_sqrt (mul_pos hc₁ hc₂).le]

/-- Logarithmic divergence lower bound for the Gaussian pairing of `twistedNegOneDist`. -/
theorem twistedNegOne_gaussianApproxId_re_ge {c : ℝ} (hc0 : 0 < c) (hc12 : c ≤ 1 / 2) :
    (2 * Real.pi ^ 2 / 5) * Real.log (Real.pi / (4 * c)) ≤
      (twistedNegOneDist (paperFourierSchwartz (gaussianApproxId c hc0))).re := by
  have hpair : twistedNegOneDist (paperFourierSchwartz (gaussianApproxId c hc0)) =
      ∫ x : E2, twistedNegOneIntegrand x *
        Complex.exp (-(c : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c : ℂ) * (‖x 1‖ : ℂ) ^ 2) := by
    rw [isRepresentedBy_twistedNegOneDist.apply_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp_rw [paperFourierSchwartz_gaussianApproxId]; congr 2
    have hnorm : (‖x‖ : ℂ) ^ 2 = (‖x 0‖ : ℂ) ^ 2 + (‖x 1‖ : ℂ) ^ 2 := by
      exact_mod_cast euclid2_norm_sq x
    rw [hnorm]; ring
  rw [hpair, twistedNegOne_twoParam_re_eq hc0 hc0, show c * c = c ^ 2 from (sq c).symm]
  have hc_lt : c < π / 4 := by linarith [Real.pi_gt_three]
  let f (φ : ℝ) : ℝ := (sqrt (c ^ 2 + 4 * sin (2 * φ) ^ 2))⁻¹
  have hcont : Continuous f := by
    have : ∀ φ : ℝ, sqrt (c ^ 2 + 4 * sin (2 * φ) ^ 2) ≠ 0 :=
      fun _ => (Real.sqrt_pos.mpr (by positivity)).ne'
    fun_prop (disch := assumption)
  have hsplit : ∫ φ in c..(π / 4), f φ ≤ ∫ φ in (0 : ℝ)..(π / 2), f φ := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := π / 4)
        (hcont.intervalIntegrable 0 (π / 4)) (hcont.intervalIntegrable (π / 4) (π / 2)),
      intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := c)
        (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c (π / 4)),
      intervalIntegral.integral_nonneg (μ := volume) hc0.le (f := f) fun φ _ => by
        dsimp [f]; positivity,
      intervalIntegral.integral_nonneg (μ := volume) (by linarith [Real.pi_pos] : π / 4 ≤ π / 2)
        (f := f) fun φ _ => by dsimp [f]; positivity]
  have hlow : (1 / 5 : ℝ) * log (π / (4 * c)) ≤ ∫ φ in c..(π / 4), f φ := by
    rw [← show ∫ φ in c..(π / 4), (5 * φ)⁻¹ = (1 / 5 : ℝ) * log (π / (4 * c)) by
      rw [show (fun φ : ℝ => (5 * φ)⁻¹) = fun φ => (1 / 5 : ℝ) * φ⁻¹ from by
          ext φ; rw [mul_inv]; ring, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hc0 (by positivity : (0 : ℝ) < π / 4), div_div]]
    refine intervalIntegral.integral_mono_on hc_lt.le ?_ (hcont.intervalIntegrable _ _)
      fun φ hφ => ?_
    · refine ContinuousOn.intervalIntegrable (μ := volume) ?_; rw [uIcc_of_le hc_lt.le]
      exact ContinuousOn.inv₀ (continuous_const.mul continuous_id).continuousOn fun φ hφ =>
        mul_ne_zero (by norm_num) (lt_of_lt_of_le hc0 hφ.1).ne'
    · have hφ_pos : 0 < φ := lt_of_lt_of_le hc0 hφ.1
      have hsin_nn : 0 ≤ sin (2 * φ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ.2, Real.pi_pos])
      refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) <|
        (Real.sqrt_le_sqrt (by nlinarith [hφ.1, Real.sin_le (by linarith : (0 : ℝ) ≤ 2 * φ)])
          ).trans_eq (Real.sqrt_sq (by positivity))
  calc (2 * π ^ 2 / 5) * log (π / (4 * c))
      = 2 * π ^ 2 * ((1 / 5 : ℝ) * log (π / (4 * c))) := by ring
    _ ≤ 2 * π ^ 2 * ∫ φ in (0 : ℝ)..(π / 2), f φ :=
        mul_le_mul_of_nonneg_left (hlow.trans hsplit) (by positivity)

private lemma not_exists_rep_complexBilin_of_paper {T : 𝓢'(E2, ℂ)}
    (h : ¬ ∃ g : E2 → ℂ, IsRepresentedBy (paperFourierDist T) g ∧ ContinuousAt g 0) :
    ¬ ∃ g : E2 → ℂ, IsRepresentedBy (complexBilinFourierDist 2 T) g ∧ ContinuousAt g 0 := by
  rintro ⟨g, hrep, hcont⟩
  refine h ⟨fun y => g ((4 : ℝ)⁻¹ • swapReImVec 2 y),
    (isRepresentedBy_complexBilinFourierDist_iff_paperFourierDist _ _).mp hrep,
    ContinuousAt.comp (f := fun y : E2 => (4 : ℝ)⁻¹ • swapReImVec 2 y) (by simpa using hcont)
      ((continuous_const_smul (4 : ℝ)⁻¹).comp (swapReImVec 2).continuous).continuousAt⟩
private lemma not_exists_rep_fourierInv_of_paper {T : 𝓢'(E2, ℂ)}
    (h : ¬ ∃ g : E2 → ℂ, IsRepresentedBy (paperFourierDist T) g ∧ ContinuousAt g 0) :
    ¬ ∃ g : E2 → ℂ, IsRepresentedBy (𝓕⁻ T) g ∧ ContinuousAt g 0 := by
  rintro ⟨g, hrep, hcont⟩
  refine h ⟨fun y => g ((2 * π)⁻¹ • y), ?_, ContinuousAt.comp (f := fun y : E2 => (2 * π)⁻¹ • y)
    (by simpa using hcont) (continuous_const_smul (2 * π)⁻¹).continuousAt⟩
  rw [isRepresentedBy_paperFourierDist_iff_fourierInv]
  exact hrep.congr_ae (Filter.Eventually.of_forall fun ξ => by
    dsimp only; rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul])
private lemma not_exists_rep_fourier_of_fourierInv {T : 𝓢'(E2, ℂ)}
    (h : ¬ ∃ g : E2 → ℂ, IsRepresentedBy (𝓕⁻ T) g ∧ ContinuousAt g 0) :
    ¬ ∃ g : E2 → ℂ, IsRepresentedBy (𝓕 T) g ∧ ContinuousAt g 0 := by
  rintro ⟨g, hrep, hcont⟩
  exact h ⟨fun ξ => g (-ξ), (isRepresentedBy_fourier_iff_fourierInv _ _).mp hrep,
    ContinuousAt.comp (f := fun ξ : E2 => -ξ) (by simpa using hcont) continuous_neg.continuousAt⟩
private lemma not_exists_rep_of_log_div {T : 𝓢'(E2, ℂ)} {s a b : ℝ}
    (ha : 0 < a) (hbd : ∀ {c : ℝ} (hc0 : 0 < c), c ≤ 1 / 2 →
      b + a * log (π / (4 * c)) ≤ s * (T (paperFourierSchwartz (gaussianApproxId c hc0))).re) :
    ¬ ∃ g : E2 → ℂ, IsRepresentedBy (paperFourierDist T) g ∧ ContinuousAt g 0 := by
  rintro ⟨g, hrep, hcont⟩
  have hlim := ((Complex.continuous_re.tendsto (g 0)).comp
    (tendsto_apply_gaussianApproxId_of_isRepresentedBy hrep hcont)).const_mul s
  have hdiv : Tendsto (fun c : ℝ => b + a * log (π / (4 * c))) (𝓝[>] 0) atTop := by
    have h2 := Filter.Tendsto.const_mul_atTop ha (Real.tendsto_log_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < π / 4) tendsto_inv_nhdsGT_zero))
    exact (h2.atTop_add (tendsto_const_nhds (x := b))).congr fun c => by
      dsimp only [Function.comp_apply]; rw [show π / 4 * c⁻¹ = π / (4 * c) by ring]; ring
  have htop : Tendsto (fun c : ℝ => s *
      (if hc : 0 < c then T (paperFourierSchwartz (gaussianApproxId c hc)) else 0).re)
      (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with c ⟨hc0, hc12⟩
      split_ifs with hc0'
      · exact hbd hc0' hc12.le
      · exact (hc0' hc0).elim) hdiv
  exact not_tendsto_nhds_of_tendsto_atTop htop (s * (g 0).re) hlim

/-- Counterexample to the smoothness claim for the Fourier transform of `|x₁|⁻¹ |x₂|⁻¹ E(A, x)`
at `n = 2`, `A = offDiag2` (symmetric, invertible, zero diagonal), and `s₁ = s₂ = -1 ∈ ℂ \ 2ℤ`:
the paper Fourier transform is not represented by any function continuous at `0`. -/
theorem prop_smooth_fourier_counterexample :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        IsRepresentedBy (paperFourierDist twistedNegOneDist) g ∧ ContinuousAt g 0 :=
  not_exists_rep_of_log_div (s := 1) (b := 0) (by positivity : 0 < 2 * π ^ 2 / 5)
    fun hc0 hc12 => by simpa using twistedNegOne_gaussianApproxId_re_ge hc0 hc12
/-- Same counterexample under the complex-bilinear Fourier convention. -/
theorem prop_smooth_fourier_counterexample_complexBilin :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        IsRepresentedBy (complexBilinFourierDist 2 twistedNegOneDist) g ∧ ContinuousAt g 0 :=
  not_exists_rep_complexBilin_of_paper prop_smooth_fourier_counterexample
/-- Same counterexample under Mathlib's inverse Fourier transform `𝓕⁻`. -/
theorem prop_smooth_fourier_counterexample_fourierInv :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        IsRepresentedBy (𝓕⁻ twistedNegOneDist) g ∧ ContinuousAt g 0 :=
  not_exists_rep_fourierInv_of_paper prop_smooth_fourier_counterexample
/-- Same counterexample under Mathlib's forward Fourier transform `𝓕`. -/
theorem prop_smooth_fourier_counterexample_fourier :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        IsRepresentedBy (𝓕 twistedNegOneDist) g ∧ ContinuousAt g 0 :=
  not_exists_rep_fourier_of_fourierInv prop_smooth_fourier_counterexample_fourierInv

end CounterexampleB8

/-! ### Part 4A: Divergence of the Regularized Integral in Proposition B.6 -/

section PropDefinegDivergence

/-- A radial power `‖z‖ ^ α` on `{z : ℂ | 1 ≤ ‖z‖}` is integrable if and only if `α < -2`. -/
theorem integrableOn_norm_rpow_Ici_one_iff (α : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ α) {z : ℂ | 1 ≤ ‖z‖} volume ↔ α < -2 := by
  have hnn : ∀ z : ℂ, 0 ≤ ‖z‖ ^ α := fun z => Real.rpow_nonneg (norm_nonneg z) α
  have hnn_r : ∀ᵐ r ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ r ^ (α + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (lt_trans zero_lt_one hr).le _
  have hlint : ∫⁻ z in {z : ℂ | 1 ≤ ‖z‖}, ENNReal.ofReal (‖z‖ ^ α) =
      (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (α + 1))) * ENNReal.ofReal (2 * π) := by
    rw [← lintegral_indicator (measurableSet_le measurable_const continuous_norm.measurable),
      ← Complex.lintegral_comp_polarCoord_symm]
    have hcongr : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • {z : ℂ | 1 ≤ ‖z‖}.indicator
          (fun z => ENNReal.ofReal (‖z‖ ^ α)) (Complex.polarCoord.symm p) =
        (Ici (1 : ℝ) ×ˢ Ioo (-π) π).indicator (fun p => ENNReal.ofReal (p.1 ^ (α + 1))) p :=
      fun p hp => by
        have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
        by_cases h1 : 1 ≤ p.1
        · rw [indicator_of_mem (show 1 ≤ ‖Complex.polarCoord.symm p‖ by rw [hnorm]; exact h1),
            indicator_of_mem (⟨h1, hp.2⟩ : p ∈ Ici 1 ×ˢ Ioo (-π) π), smul_eq_mul, hnorm,
            ← ENNReal.ofReal_mul hp.1.le, Real.rpow_add hp.1, Real.rpow_one, mul_comm]
        · rw [indicator_of_notMem (show ¬ 1 ≤ ‖Complex.polarCoord.symm p‖ by rw [hnorm]; exact h1),
            indicator_of_notMem (fun h : p ∈ Ici 1 ×ˢ Ioo (-π) π => h1 h.1), smul_zero]
    rw [setLIntegral_congr_fun measurableSet_polarCoord_target hcongr,
      setLIntegral_indicator (measurableSet_Ici.prod measurableSet_Ioo), polarCoord_target_eq,
      Set.inter_eq_left.mpr (show Ici (1 : ℝ) ×ˢ Ioo (-π) π ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π from
        fun p hp => ⟨lt_of_lt_of_le zero_lt_one hp.1, hp.2⟩),
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _
        (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ (α + 1))).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [lintegral_mul_const _ (by fun_prop), setLIntegral_congr Ioi_ae_eq_Ici.symm,
      show π - -π = 2 * π by ring]
  refine ⟨fun hint => ?_, fun hlt => ?_⟩
  · have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn), hlint] at hfin
    have hfin' : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (α + 1)) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'] at hfin
      exact lt_irrefl ⊤ hfin
    linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp
      ⟨(measurable_id.pow_const (α + 1)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hnn_r).mpr hfin'⟩]
  · have hfin_r := (hasFiniteIntegral_iff_ofReal hnn_r).mp
      ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith : α + 1 < -1)).hasFiniteIntegral
    refine ⟨(continuous_norm.measurable.pow_const α).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).mpr ?_⟩
    rw [hlint]; exact ENNReal.mul_lt_top hfin_r ENNReal.ofReal_lt_top

/-- Divergence of the regularized integral in the zero-diagonal case: for any `s₁, s₂ ∈ ℂ` and any
regularization orders `m₁, m₂ ∈ ℕ` with `2 m₁ > Re s₁` and `2 m₂ > Re s₂`, the two mixed
partition-of-unity tails `|x₂|^{2 m₁ - 2 - s₂}` and `|x₁|^{2 m₂ - 2 - s₁}` cannot both be
integrable on `{z : ℂ | 1 ≤ ‖z‖}`. -/
theorem propDefineg_regularized_integral_diverges
    {s₁ s₂ : ℂ} {m₁ m₂ : ℕ} (hm₁ : s₁.re < 2 * (m₁ : ℝ)) (hm₂ : s₂.re < 2 * (m₂ : ℝ)) :
    ¬ (IntegrableOn (fun z : ℂ => ((‖z‖ : ℝ) : ℂ) ^ (2 * (m₁ : ℂ) - 2 - s₂))
          {z : ℂ | 1 ≤ ‖z‖} volume ∧
       IntegrableOn (fun z : ℂ => ((‖z‖ : ℝ) : ℂ) ^ (2 * (m₂ : ℂ) - 2 - s₁))
          {z : ℂ | 1 ≤ ‖z‖} volume) := by
  rintro ⟨h1, h2⟩
  have hnorm_eq : ∀ w : ℂ, IntegrableOn (fun z : ℂ => ((‖z‖ : ℝ) : ℂ) ^ w)
      {z : ℂ | 1 ≤ ‖z‖} volume → w.re < -2 := fun w hw =>
    (integrableOn_norm_rpow_Ici_one_iff w.re).mp (IntegrableOn.congr_fun hw.norm
      (fun z hz => Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hz) w)
      (measurableSet_le measurable_const continuous_norm.measurable))
  have hlt1 := hnorm_eq _ h1; have hlt2 := hnorm_eq _ h2
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hlt1 hlt2; linarith

/-- Explicit `x₁`-Laplacian of `E(-offDiag2⁻¹, (x₁, x₂))`: differentiating in `x₁` pulls down
the off-diagonal factor `-16 ‖x₂‖²`, increasing the growth at infinity in `x₂`. -/
theorem laplacian_quadExpE_neg_offDiag2_inv (z w : ℂ) :
    Δ (fun u : ℂ => quadExpE (-offDiag2⁻¹) (WithLp.toLp 2 ![u, w])) z =
      -16 * ((‖w‖ ^ 2 : ℝ) : ℂ) * quadExpE (-offDiag2⁻¹) (WithLp.toLp 2 ![z, w]) := by
  let L : ℂ →L[ℝ] ℂ := (-4 * Complex.I) • (Complex.ofRealCLM.comp
    (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip w)))
  have hL_apply : ∀ u : ℂ, L u = -4 * Complex.I * ((u * w).im : ℂ) := fun u => by
    change (-4 * Complex.I) • (((u * w).im : ℝ) : ℂ) = _; rw [smul_eq_mul]
  have hf_eq : (fun u : ℂ => quadExpE (-offDiag2⁻¹) (WithLp.toLp 2 ![u, w])) =
      fun u => Complex.exp (L u) := funext fun u => by rw [quadExpE_neg_offDiag2_inv, hL_apply]; rfl
  rw [hf_eq]
  have hfd_has : ∀ u : ℂ, HasFDerivAt (fun x : ℂ => Complex.exp (L x))
      ((Complex.exp (L u)) • L) u := fun u => by
    have h1 := ((Complex.hasDerivAt_exp (L u)).hasFDerivAt.restrictScalars ℝ).comp u L.hasFDerivAt
    rwa [show (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L u))).restrictScalars
        ℝ).comp L) = (Complex.exp (L u)) • L by
      ext v; change L v * Complex.exp (L u) = Complex.exp (L u) * L v; ring] at h1
  have hfd_fun : fderiv ℝ (fun x : ℂ => Complex.exp (L x)) = fun u => (Complex.exp (L u)) • L :=
    funext fun u => (hfd_has u).fderiv
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun x : ℂ => Complex.exp (L x))) z := by
    rw [hfd_fun, show (fun u : ℂ => (Complex.exp (L u)) • L) =
        fun u => (Complex.exp (L u)).re • L + (Complex.exp (L u)).im • (Complex.I • L) by
      ext u v; change (Complex.exp (L u)) * L v =
        ((Complex.exp (L u)).re : ℂ) * L v + ((Complex.exp (L u)).im : ℂ) * (Complex.I * L v)
      rw [← mul_assoc, ← add_mul, Complex.re_add_im]]
    exact ((Complex.reCLM.differentiableAt.comp z (hfd_has z).differentiableAt).smul
      (differentiableAt_const L)).add ((Complex.imCLM.differentiableAt.comp z
        (hfd_has z).differentiableAt).smul (differentiableAt_const (Complex.I • L)))
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdiff, hfd_fun]
  have hdir : ∀ v : ℂ, fderiv ℝ (fun u : ℂ => ((Complex.exp (L u)) • L) v) z v =
      (L v) ^ 2 * Complex.exp (L z) := fun v => by
    change fderiv ℝ (⇑((ContinuousLinearMap.mul ℝ ℂ).flip (L v)) ∘ fun x => Complex.exp (L x)) z v =
      _
    rw [(((ContinuousLinearMap.mul ℝ ℂ).flip (L v)).hasFDerivAt.comp z (hfd_has z)).fderiv]
    change (Complex.exp (L z) * L v) * L v = _; ring
  rw [hdir 1, hdir Complex.I, hL_apply 1, hL_apply Complex.I]
  simp only [one_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, congrFun hf_eq z]; push_cast
  linear_combination 16 * ((w.re : ℂ) ^ 2 + (w.im : ℂ) ^ 2) * Complex.exp (L z) * Complex.I_sq

/-- Explicit tail divergence at `s₁ = s₂ = 1/2`, `m = 1`: after applying `Δ_{x₁}` to
`E(-offDiag2⁻¹, (x₁, x₂))` and multiplying by `|x₂|^{-2 - 1/2}`, the resulting integrand in `x₂`
has norm `16 ‖x₂‖^{-1/2}`, which is not integrable on `{w : ℂ | 1 ≤ ‖w‖}`. -/
theorem propDefineg_half_tail_not_integrable (z : ℂ) :
    ¬ IntegrableOn (fun w : ℂ => ((‖w‖ : ℝ) : ℂ) ^ (-(2 : ℂ) - (1 / 2 : ℂ)) *
        Δ (fun u : ℂ => quadExpE (-offDiag2⁻¹) (WithLp.toLp 2 ![u, w])) z)
      {w : ℂ | 1 ≤ ‖w‖} volume := by
  intro hint
  have hmeas : MeasurableSet {w : ℂ | 1 ≤ ‖w‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hnorm : IntegrableOn (fun w : ℂ => (16 : ℝ) * ‖w‖ ^ (-(1 / 2 : ℝ)))
      {w : ℂ | 1 ≤ ‖w‖} volume := IntegrableOn.congr_fun hint.norm (fun w hw => by
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw
    rw [laplacian_quadExpE_neg_offDiag2_inv, norm_mul, norm_mul, norm_mul, norm_quadExpE, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hw_pos,
      show (-(2 : ℂ) - (1 / 2 : ℂ)).re = -(5 / 2 : ℝ) by norm_num, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two ‖w‖,
      show ‖w‖ ^ (-(5 / 2 : ℝ)) * (16 * ‖w‖ ^ (2 : ℝ)) =
        16 * (‖w‖ ^ (-(5 / 2 : ℝ)) * ‖w‖ ^ (2 : ℝ)) by ring, ← Real.rpow_add hw_pos]
    congr 2; norm_num) hmeas
  have hlt := (integrableOn_norm_rpow_Ici_one_iff (-(1 / 2 : ℝ))).mp (IntegrableOn.congr_fun
    (hnorm.const_mul (16 : ℝ)⁻¹) (fun w _ => inv_mul_cancel_left₀ (by norm_num : (16 : ℝ) ≠ 0) _)
    hmeas)
  norm_num at hlt

end PropDefinegDivergence

/-! ### Part 4B: Counterexample to Proposition B.6 at `s₁ = s₂ = 1` -/

section CounterexampleB6
/-- The integrand `|x₁| |x₂| E(offDiag2, x)` on `EuclideanSpace ℂ (Fin 2)` corresponding to
`s₁ = s₂ = 1` (`Re s_i = 1 > 0`, `s_i ∉ 2ℤ`). -/
noncomputable def twistedPosOneIntegrand (x : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ((‖x 0‖ : ℝ) : ℂ) * ((‖x 1‖ : ℝ) : ℂ) * quadExpE offDiag2 x
theorem twistedPosOneIntegrand_apply (x : EuclideanSpace ℂ (Fin 2)) :
    twistedPosOneIntegrand x =
      ((‖x 0‖ : ℝ) : ℂ) * ((‖x 1‖ : ℝ) : ℂ) * quadExpE offDiag2 x := by rfl
private lemma continuous_twistedPosOneIntegrand : Continuous twistedPosOneIntegrand :=
  ((Complex.continuous_ofReal.comp proj0_cont.norm).mul
    (Complex.continuous_ofReal.comp proj1_cont.norm)).mul (continuous_quadExpE offDiag2)
private noncomputable def posOneWeight (x : E2) : ℂ := ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)
private lemma posOneWeight_ne_zero (x : E2) : posOneWeight x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)
private lemma posOneWeight_hasTemperateGrowth : posOneWeight.HasTemperateGrowth := by
  rw [show posOneWeight = fun x => ((1 + (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) : ℝ) : ℂ) by
    ext x; dsimp [posOneWeight]; rw [euclid2_norm_sq]]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp ((Function.HasTemperateGrowth.const (1 : ℝ)).add
    ((hasTemperateGrowth_norm_sq_proj 0).add (hasTemperateGrowth_norm_sq_proj 1)))
private lemma twistedPosOne_weighted_aesm :
    AEStronglyMeasurable (fun x : E2 => (posOneWeight x)⁻¹ * twistedPosOneIntegrand x) volume :=
  (((Complex.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
    posOneWeight_ne_zero).mul continuous_twistedPosOneIntegrand).aestronglyMeasurable
private lemma twistedPosOne_weighted_bdd :
    ∃ C : ℝ, ∀ x : E2, ‖(posOneWeight x)⁻¹ * twistedPosOneIntegrand x‖ ≤ C :=
  ⟨1, fun x => by
    dsimp [posOneWeight, twistedPosOneIntegrand]
    rw [norm_mul, norm_inv, norm_mul, norm_mul, norm_quadExpE, mul_one, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _), ← div_eq_inv_mul]
    exact (div_le_one (by positivity)).mpr
      (by nlinarith [euclid2_norm_sq x, sq_nonneg (‖x 0‖ - ‖x 1‖)])⟩
/-- Tempered distribution on `EuclideanSpace ℂ (Fin 2)` represented by `twistedPosOneIntegrand`. -/
noncomputable def twistedPosOneDist : 𝓢'(EuclideanSpace ℂ (Fin 2), ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ posOneWeight
    (boundedToDist (fun x => (posOneWeight x)⁻¹ * twistedPosOneIntegrand x)
      twistedPosOne_weighted_aesm twistedPosOne_weighted_bdd)
theorem isRepresentedBy_twistedPosOneDist :
    IsRepresentedBy twistedPosOneDist twistedPosOneIntegrand := by
  have hrep_w := isRepresentedBy_boundedToDist _ twistedPosOne_weighted_aesm
    twistedPosOne_weighted_bdd
  rw [isRepresentedBy_iff]
  refine ⟨continuous_twistedPosOneIntegrand.locallyIntegrable, fun h => ?_⟩
  let wh : 𝓢(E2, ℂ) := SchwartzMap.smulLeftCLM ℂ posOneWeight h
  have hEq : ∀ x : E2, ((posOneWeight x)⁻¹ * twistedPosOneIntegrand x) * wh x =
      twistedPosOneIntegrand x * h x := fun x => by
    dsimp [wh]; rw [SchwartzMap.smulLeftCLM_apply_apply posOneWeight_hasTemperateGrowth,
      smul_eq_mul, show (posOneWeight x)⁻¹ * twistedPosOneIntegrand x * (posOneWeight x * h x) =
        ((posOneWeight x)⁻¹ * posOneWeight x) * (twistedPosOneIntegrand x * h x) by ring,
      inv_mul_cancel₀ (posOneWeight_ne_zero x), one_mul]
  refine ⟨(hrep_w.integrable_mul wh).congr (Filter.Eventually.of_forall hEq), ?_⟩
  rw [twistedPosOneDist, TemperedDistribution.smulLeftCLM_apply_apply, hrep_w.apply_eq wh]
  exact integral_congr_ae (Filter.Eventually.of_forall hEq)
private lemma inv_mul_sq_self (r : ℝ) : r⁻¹ * r ^ 2 = r := by
  by_cases hr : r = 0 <;> [simp [hr]; field_simp [hr]]
private lemma abs_re_twistedNegOne_le (x : E2) :
    |(twistedNegOneIntegrand x).re| ≤ ‖x 0‖⁻¹ * ‖x 1‖⁻¹ :=
  (Complex.abs_re_le_norm _).trans_eq (norm_twistedNegOneIntegrand x)
private lemma rpow_neg_three_halves_eq {u : ℝ} (hu : 0 < u) :
    u ^ (-(3 / 2 : ℝ)) = u / u ^ (5 / 2 : ℝ) := by
  symm; rw [div_eq_mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_one_add' hu.le (by norm_num)]
  congr 1; norm_num
private lemma re_mul_cexp_twoParam (c₁ c₂ : ℝ) (z : ℂ) (x : E2) :
    (z * Complex.exp (-(c₁ : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c₂ : ℂ) * (‖x 1‖ : ℂ) ^ 2)).re =
      z.re * Real.exp (-c₁ * ‖x 0‖ ^ 2 - c₂ * ‖x 1‖ ^ 2) := by
  rw [cexp_twoParam_eq_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
private lemma twistedNegOne_twoParam_re_integral {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∫ x : E2, twistedNegOneIntegrand x *
        Complex.exp (-(c₁ : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c₂ : ℂ) * (‖x 1‖ : ℂ) ^ 2)).re =
      ∫ x : E2, (twistedNegOneIntegrand x).re * Real.exp (-c₁ * ‖x 0‖ ^ 2 - c₂ * ‖x 1‖ ^ 2) := by
  rw [re_integral_eq (integrable_twistedNegOne_exp hc₁ hc₂)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => re_mul_cexp_twoParam c₁ c₂ _ x)
private lemma integrable_twistedNegOne_re_exp {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Integrable (fun x : E2 =>
      (twistedNegOneIntegrand x).re * Real.exp (-c₁ * ‖x 0‖ ^ 2 - c₂ * ‖x 1‖ ^ 2)) volume :=
  ((integrable_twistedNegOne_exp hc₁ hc₂).re).congr
    (Filter.Eventually.of_forall fun x => re_mul_cexp_twoParam c₁ c₂ _ x)
private lemma cont_sin_sq_rpow {a : ℝ} (ha : 0 < a) (p : ℝ) :
    Continuous fun φ : ℝ => (a + 4 * sin (2 * φ) ^ 2) ^ p :=
  Continuous.rpow (continuous_const.add (continuous_const.mul ((Real.continuous_sin.comp
    (continuous_const.mul continuous_id)).pow 2))) continuous_const fun _ => Or.inl (by positivity)
private lemma cont_posOne_integrand {a : ℝ} (ha : 0 < a) :
    Continuous fun φ : ℝ => (a - 8 * sin (2 * φ) ^ 2) / (a + 4 * sin (2 * φ) ^ 2) ^ (5 / 2 : ℝ) :=
  Continuous.div (continuous_const.sub (continuous_const.mul ((Real.continuous_sin.comp
    (continuous_const.mul continuous_id)).pow 2))) (cont_sin_sq_rpow ha _)
    fun _ => (Real.rpow_pos_of_pos (by positivity) _).ne'
private lemma abs_re_negOne_mul_exp_le {a₁ a₂ b₁ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (x : E2) :
    ‖(-((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2)) *
        Real.exp (-b₁ * ‖x 0‖ ^ 2 - b₂ * ‖x 1‖ ^ 2)‖ ≤
      (‖x 0‖ * Real.exp (-a₁ * ‖x 0‖ ^ 2)) * (‖x 1‖⁻¹ * Real.exp (-a₂ * ‖x 1‖ ^ 2)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖x 0‖),
    abs_of_nonneg (Real.exp_nonneg _)]
  have hexp : Real.exp (-b₁ * ‖x 0‖ ^ 2 - b₂ * ‖x 1‖ ^ 2) ≤
      Real.exp (-a₁ * ‖x 0‖ ^ 2) * Real.exp (-a₂ * ‖x 1‖ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖])
  have hle := mul_le_mul (mul_le_mul_of_nonneg_right (abs_re_twistedNegOne_le x) (sq_nonneg ‖x 0‖))
    hexp (by positivity) (by positivity)
  rwa [show ‖x 0‖⁻¹ * ‖x 1‖⁻¹ * ‖x 0‖ ^ 2 *
      (Real.exp (-a₁ * ‖x 0‖ ^ 2) * Real.exp (-a₂ * ‖x 1‖ ^ 2)) =
      ((‖x 0‖⁻¹ * ‖x 0‖ ^ 2) * Real.exp (-a₁ * ‖x 0‖ ^ 2)) *
        (‖x 1‖⁻¹ * Real.exp (-a₂ * ‖x 1‖ ^ 2)) by ring, inv_mul_sq_self] at hle
private lemma abs_re_negOne_mul_sq_sq_exp_le {a₁ a₂ b₁ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (x : E2) : ‖((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2) *
        Real.exp (-b₁ * ‖x 0‖ ^ 2 - b₂ * ‖x 1‖ ^ 2)‖ ≤
      (‖x 0‖ * Real.exp (-a₁ * ‖x 0‖ ^ 2)) * (‖x 1‖ * Real.exp (-a₂ * ‖x 1‖ ^ 2)) := by
  have h0 := mul_le_mul_of_nonneg_right (abs_re_negOne_mul_exp_le h₁ h₂ x) (sq_nonneg ‖x 1‖)
  rw [Real.norm_eq_abs, abs_mul, abs_neg] at h0
  rw [Real.norm_eq_abs, show ((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2) *
      Real.exp (-b₁ * ‖x 0‖ ^ 2 - b₂ * ‖x 1‖ ^ 2) =
      ((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2) *
        Real.exp (-b₁ * ‖x 0‖ ^ 2 - b₂ * ‖x 1‖ ^ 2) * ‖x 1‖ ^ 2 by ring,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x 1‖)]
  rwa [show (‖x 0‖ * Real.exp (-a₁ * ‖x 0‖ ^ 2)) * (‖x 1‖⁻¹ * Real.exp (-a₂ * ‖x 1‖ ^ 2)) *
      ‖x 1‖ ^ 2 = (‖x 0‖ * Real.exp (-a₁ * ‖x 0‖ ^ 2)) *
        ((‖x 1‖⁻¹ * ‖x 1‖ ^ 2) * Real.exp (-a₂ * ‖x 1‖ ^ 2)) by ring, inv_mul_sq_self] at h0

/-- Mixed differentiation identity giving the real part of the Gaussian pairing of
`twistedPosOneDist` as an explicit integral over `[0, π / 4]`. -/
theorem twistedPosOne_gaussianApproxId_re_eq {c : ℝ} (hc : 0 < c) :
    (twistedPosOneDist (paperFourierSchwartz (gaussianApproxId c hc))).re =
      Real.pi ^ 2 * ∫ φ in (0 : ℝ)..(Real.pi / 4),
        (c ^ 2 - 8 * Real.sin (2 * φ) ^ 2) /
          (c ^ 2 + 4 * Real.sin (2 * φ) ^ 2) ^ (5 / 2 : ℝ) := by
  let I₀ : Set ℝ := Ioo (0 : ℝ) (π / 2)
  let exp2 (a b : ℝ) (x : E2) : ℝ := Real.exp (-a * ‖x 0‖ ^ 2 - b * ‖x 1‖ ^ 2)
  let den (a φ : ℝ) : ℝ := a + 4 * sin (2 * φ) ^ 2
  have hvol_Ioo : volume I₀ ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hprod : ∀ {f g : ℂ → ℝ}, Integrable f volume → Integrable g volume →
      Integrable (fun x : E2 => f (x 0) * g (x 1)) volume := fun hf hg =>
    (e2Meas_mp.integrable_comp_emb e2Meas.measurableEmbedding).mp
      (by rw [Measure.volume_eq_prod]; exact hf.mul_prod hg)
  have hstep1 : ∀ c₂ : ℝ, 0 < c₂ →
      ∫ x : E2, (-((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2)) * exp2 c c₂ x =
        -(π ^ 2) * c₂ * ∫ φ in (0 : ℝ)..(π / 2), (den (c * c₂) φ) ^ (-(3 / 2 : ℝ)) := by
    intro c₂ hc₂
    let F_lhs (c₁ : ℝ) (x : E2) := (twistedNegOneIntegrand x).re * exp2 c₁ c₂ x
    let F'_lhs (c₁ : ℝ) (x : E2) := (-((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2)) * exp2 c₁ c₂ x
    have hF_int : Integrable (F_lhs c) volume := integrable_twistedNegOne_re_exp hc hc₂
    have hd_lhs : HasDerivAt (fun c₁ => ∫ x, F_lhs c₁ x) (∫ x, F'_lhs c x) c := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F_lhs) (F' := F'_lhs)
        (s := Ioi (c / 2)) (Ioi_mem_nhds (half_lt_self hc))
        (by filter_upwards [Ioi_mem_nhds hc] with c₁ hc₁
            exact (integrable_twistedNegOne_re_exp hc₁ hc₂).aestronglyMeasurable)
        hF_int ((hF_int.aestronglyMeasurable.mul
          ((proj0_cont.norm.pow 2).neg.aestronglyMeasurable)).congr
          (Filter.Eventually.of_forall fun x => by dsimp [F_lhs, F'_lhs]; ring))
        (Filter.Eventually.of_forall fun x c₁ hc₁ =>
          abs_re_negOne_mul_exp_le (mem_Ioi.mp hc₁).le le_rfl x)
        (hprod (integrable_norm_mul_exp (half_pos hc)) (integrable_inv_norm_mul_exp hc₂)) ?_).2
      filter_upwards with x; intro c₁ _
      have h1 : HasDerivAt (fun t => -t * ‖x 0‖ ^ 2 - c₂ * ‖x 1‖ ^ 2) (-‖x 0‖ ^ 2) c₁ := by
        simpa using ((hasDerivAt_id c₁).neg.mul_const (‖x 0‖ ^ 2)).sub_const (c₂ * ‖x 1‖ ^ 2)
      exact ((h1.exp).const_mul (twistedNegOneIntegrand x).re).congr_deriv
        (by dsimp [F'_lhs, exp2]; ring)
    let F_rhs (c₁ φ : ℝ) := (den (c₁ * c₂) φ) ^ (-(1 / 2 : ℝ))
    let F'_rhs (c₁ φ : ℝ) := -(1 / 2 : ℝ) * c₂ * (den (c₁ * c₂) φ) ^ (-(3 / 2 : ℝ))
    let B1 : ℝ := (1 / 2 : ℝ) * c₂ * ((c / 2) * c₂) ^ (-(3 / 2 : ℝ))
    have hd_rhs : HasDerivAt (fun c₁ => ∫ φ in I₀, F_rhs c₁ φ) (∫ φ in I₀, F'_rhs c φ) c := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F_rhs) (F' := F'_rhs)
        (s := Ioi (c / 2)) (bound := fun _ => B1) (Ioi_mem_nhds (half_lt_self hc))
        (by filter_upwards [Ioi_mem_nhds hc] with c₁ hc₁
            exact (cont_sin_sq_rpow (mul_pos hc₁ hc₂) _).aestronglyMeasurable)
        ((cont_sin_sq_rpow (mul_pos hc hc₂) _).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (continuous_const.mul (cont_sin_sq_rpow (mul_pos hc hc₂) _)).aestronglyMeasurable
        ?_ (integrableOn_const hvol_Ioo) ?_).2
      · filter_upwards with φ; intro c₁ hc₁
        have hc1_pos : 0 < c₁ := lt_trans (half_pos hc) (mem_Ioi.mp hc₁)
        dsimp only [F'_rhs, B1, den]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hc₂.le,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith [mem_Ioi.mp hc₁, sq_nonneg (sin (2 * φ))]) (by norm_num)) (by positivity)
      · filter_upwards with φ; intro c₁ hc₁
        have hc1_pos : 0 < c₁ := lt_trans (half_pos hc) (mem_Ioi.mp hc₁)
        have hlin : HasDerivAt (fun t => den (t * c₂) φ) c₂ c₁ := by
          simpa [den] using ((hasDerivAt_id c₁).mul_const c₂).add_const (4 * sin (2 * φ) ^ 2)
        refine (hlin.rpow_const (p := -(1 / 2 : ℝ))
          (Or.inl (by dsimp [den]; positivity : 0 < den (c₁ * c₂) φ).ne')).congr_deriv ?_
        dsimp only [F'_rhs]; rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
    rw [hd_lhs.unique ((hd_rhs.const_mul (2 * π ^ 2)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hc] with c₁ hc₁
      rw [← twistedNegOne_twoParam_re_integral hc₁ hc₂, twistedNegOne_twoParam_re_eq hc₁ hc₂,
        intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      have hc1_pos : 0 < c₁ := hc₁
      dsimp only [F_rhs, den]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]))]
    simp only [F'_rhs, integral_const_mul]; dsimp only [I₀]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    ring
  let G_lhs (c₂ : ℝ) (x : E2) := (-((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2)) * exp2 c c₂ x
  let G'_lhs (c₂ : ℝ) (x : E2) :=
    ((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2) * exp2 c c₂ x
  have hG_meas : ∀ᶠ c₂ in 𝓝 c, AEStronglyMeasurable (G_lhs c₂) volume := by
    filter_upwards [Ioi_mem_nhds hc] with c₂ hc₂
    exact ((integrable_twistedNegOne_re_exp hc hc₂).aestronglyMeasurable.mul
      ((proj0_cont.norm.pow 2).neg.aestronglyMeasurable)).congr
      (Filter.Eventually.of_forall fun x => by dsimp [G_lhs, exp2]; ring)
  have hG_int : Integrable (G_lhs c) volume :=
    (hprod (integrable_norm_mul_exp hc) (integrable_inv_norm_mul_exp hc)).mono'
      hG_meas.self_of_nhds
      (Filter.Eventually.of_forall fun x => abs_re_negOne_mul_exp_le le_rfl le_rfl x)
  have hG'_eq : ∀ x : E2, G'_lhs c x = (twistedPosOneIntegrand x).re * exp2 c c x := fun x => by
    dsimp only [G'_lhs, twistedNegOneIntegrand, twistedPosOneIntegrand]
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [show ‖x 0‖⁻¹ * ‖x 1‖⁻¹ * (quadExpE offDiag2 x).re * ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 * exp2 c c x =
        (‖x 0‖⁻¹ * ‖x 0‖ ^ 2) * (‖x 1‖⁻¹ * ‖x 1‖ ^ 2) * (quadExpE offDiag2 x).re * exp2 c c x by
      ring, inv_mul_sq_self, inv_mul_sq_self]
  have hG'_meas : AEStronglyMeasurable (G'_lhs c) volume := by
    rw [funext hG'_eq]
    exact ((Complex.continuous_re.comp continuous_twistedPosOneIntegrand).mul
      (Real.continuous_exp.comp ((continuous_const.mul (proj0_cont.norm.pow 2)).sub
        (continuous_const.mul (proj1_cont.norm.pow 2))))).aestronglyMeasurable
  have hd2_lhs : HasDerivAt (fun c₂ => ∫ x, G_lhs c₂ x) (∫ x, G'_lhs c x) c := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G_lhs) (F' := G'_lhs)
      (s := Ioi (c / 2)) (Ioi_mem_nhds (half_lt_self hc)) hG_meas hG_int hG'_meas
      (Filter.Eventually.of_forall fun x c₂ hc₂ =>
        abs_re_negOne_mul_sq_sq_exp_le le_rfl (mem_Ioi.mp hc₂).le x)
      (hprod (integrable_norm_mul_exp hc) (integrable_norm_mul_exp (half_pos hc))) ?_).2
    filter_upwards with x; intro c₂ _
    have h1 : HasDerivAt (fun t => -c * ‖x 0‖ ^ 2 - t * ‖x 1‖ ^ 2) (-‖x 1‖ ^ 2) c₂ := by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id c₂).mul_const (‖x 1‖ ^ 2)).const_sub (-c * ‖x 0‖ ^ 2)
    exact ((h1.exp).const_mul (-((twistedNegOneIntegrand x).re * ‖x 0‖ ^ 2))).congr_deriv
      (by dsimp [G'_lhs, exp2]; ring)
  let G_rhs (c₂ φ : ℝ) := -(π ^ 2) * c₂ * (den (c * c₂) φ) ^ (-(3 / 2 : ℝ))
  let G'_rhs (c₂ φ : ℝ) :=
    (π ^ 2 / 2) * (c * c₂ - 8 * sin (2 * φ) ^ 2) / (den (c * c₂) φ) ^ (5 / 2 : ℝ)
  let B2 : ℝ := (π ^ 2 / 2) * (2 * c ^ 2 + 8) / (c * (c / 2)) ^ (5 / 2 : ℝ)
  have hd2_rhs : HasDerivAt (fun c₂ => ∫ φ in I₀, G_rhs c₂ φ) (∫ φ in I₀, G'_rhs c φ) c := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G_rhs) (F' := G'_rhs)
      (s := Ioo (c / 2) (2 * c)) (bound := fun _ => B2)
      (Ioo_mem_nhds (half_lt_self hc) (by linarith))
      (by filter_upwards [Ioi_mem_nhds hc] with c₂ hc₂
          exact (continuous_const.mul (cont_sin_sq_rpow (mul_pos hc hc₂) _)).aestronglyMeasurable)
      ((continuous_const.mul (cont_sin_sq_rpow (mul_pos hc hc) _)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      ((continuous_const.mul (cont_posOne_integrand (mul_pos hc hc))).congr fun φ => by
        dsimp [G'_rhs, den]; rw [mul_div_assoc]).aestronglyMeasurable
      ?_ (integrableOn_const hvol_Ioo) ?_).2
    · filter_upwards with φ; intro c₂ hc₂
      have hc2_pos : 0 < c₂ := lt_trans (half_pos hc) hc₂.1
      dsimp only [G'_rhs, B2, den]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π ^ 2 / 2),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hnum : |c * c₂ - 8 * sin (2 * φ) ^ 2| ≤ 2 * c ^ 2 + 8 := by
        rw [abs_le]; constructor <;>
          nlinarith [hc₂.1, hc₂.2, Real.sin_sq_le_one (2 * φ), sq_nonneg (sin (2 * φ))]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
        (by positivity) (Real.rpow_le_rpow (by positivity)
          (by nlinarith [hc₂.1, sq_nonneg (sin (2 * φ))]) (by norm_num))
    · filter_upwards with φ; intro c₂ hc₂
      have hc2_pos : 0 < c₂ := lt_trans (half_pos hc) hc₂.1
      set u : ℝ := den (c * c₂) φ; have hu : 0 < u := by dsimp [u, den]; positivity
      have hlin : HasDerivAt (fun t => den (c * t) φ) c c₂ := by
        simpa [den] using ((hasDerivAt_id c₂).const_mul c).add_const (4 * sin (2 * φ) ^ 2)
      refine (((hasDerivAt_id c₂).const_mul (-(π ^ 2))).mul
        (hlin.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hu.ne'))).congr_deriv ?_
      dsimp only [G'_rhs, id]
      rw [rpow_neg_three_halves_eq hu, show u ^ (-(3 / 2 : ℝ) - 1) = (u ^ (5 / 2 : ℝ))⁻¹ by
        rw [← Real.rpow_neg hu.le]; congr 1; norm_num]
      dsimp only [u, den]; field_simp [(Real.rpow_pos_of_pos hu _).ne']; ring
  have hpair_pos : (twistedPosOneDist (paperFourierSchwartz (gaussianApproxId c hc))).re =
      ∫ x, G'_lhs c x := by
    rw [isRepresentedBy_twistedPosOneDist.apply_eq,
      re_integral_eq (isRepresentedBy_twistedPosOneDist.integrable_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [hG'_eq, paperFourierSchwartz_gaussianApproxId]
    have hnorm : (‖x‖ : ℂ) ^ 2 = (‖x 0‖ : ℂ) ^ 2 + (‖x 1‖ : ℂ) ^ 2 := by
      exact_mod_cast euclid2_norm_sq x
    rw [show -(c : ℂ) * (‖x‖ : ℂ) ^ 2 = -(c : ℂ) * (‖x 0‖ : ℂ) ^ 2 - (c : ℂ) * (‖x 1‖ : ℂ) ^ 2 by
      rw [hnorm]; ring, re_mul_cexp_twoParam]
  rw [hpair_pos, hd2_lhs.unique (hd2_rhs.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hc] with c₂ hc₂
    rw [hstep1 c₂ hc₂, intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul])),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  let hφ (φ : ℝ) := (c ^ 2 - 8 * sin (2 * φ) ^ 2) / (den (c ^ 2) φ) ^ (5 / 2 : ℝ)
  rw [show (fun φ => G'_rhs c φ) = fun φ => (π ^ 2 / 2) * hφ φ from by
    ext φ; dsimp [G'_rhs, hφ]; rw [show c * c = c ^ 2 from (sq c).symm, mul_div_assoc],
    intervalIntegral.integral_const_mul]
  have hh_cont : Continuous hφ := cont_posOne_integrand (sq_pos_of_pos hc)
  have hsub := intervalIntegral.integral_comp_sub_left hφ (π / 2) (a := 0) (b := π / 4)
  rw [show (fun φ => hφ (π / 2 - φ)) = hφ from funext fun φ => by
      dsimp [hφ, den]; rw [show 2 * (π / 2 - φ) = π - 2 * φ by ring, Real.sin_pi_sub],
    show π / 2 - π / 4 = π / 4 by ring, sub_zero] at hsub
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4)
    (hh_cont.intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _), ← hsub]; ring

/-- Logarithmic divergence to `-∞` for the real part of the Gaussian pairing of
`twistedPosOneDist`. -/
theorem twistedPosOne_gaussianApproxId_re_le {c : ℝ} (hc0 : 0 < c) (hc12 : c ≤ 1 / 2) :
    (twistedPosOneDist (paperFourierSchwartz (gaussianApproxId c hc0))).re ≤
      Real.pi ^ 2 * (33 / 16 - (7 / 6250 : ℝ) * Real.log (Real.pi / (4 * c))) := by
  rw [twistedPosOne_gaussianApproxId_re_eq hc0]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let d (φ : ℝ) := c ^ 2 + 4 * sin (2 * φ) ^ 2
  let h (φ : ℝ) := (c ^ 2 - 8 * sin (2 * φ) ^ 2) / (d φ) ^ (5 / 2 : ℝ)
  let h1 (φ : ℝ) := cos (2 * φ) * h φ; let h2 (φ : ℝ) := (1 - cos (2 * φ)) * h φ
  have hh_cont : Continuous h := cont_posOne_integrand (sq_pos_of_pos hc0)
  have hcos_c : Continuous fun φ : ℝ => cos (2 * φ) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hh1_cont : Continuous h1 := hcos_c.mul hh_cont
  have hh2_cont : Continuous h2 := (continuous_const.sub hcos_c).mul hh_cont
  have h1cos_eq : ∀ φ : ℝ, 1 - cos (2 * φ) = 2 * sin φ ^ 2 := fun φ => by
    rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq φ]
  change ∫ φ in (0 : ℝ)..(π / 4), h φ ≤ _
  rw [show (fun φ => h φ) = fun φ => h1 φ + h2 φ from by ext φ; dsimp [h1, h2]; ring,
    intervalIntegral.integral_add (hh1_cont.intervalIntegrable _ _)
      (hh2_cont.intervalIntegrable _ _)]
  have hpart1 : ∫ φ in (0 : ℝ)..(π / 4), h1 φ ≤ 1 / 16 := by
    let P (φ : ℝ) := (1 / 2 : ℝ) * sin (2 * φ) * (d φ) ^ (-(3 / 2 : ℝ))
    have hP_deriv : ∀ φ : ℝ, HasDerivAt P (h1 φ) φ := fun φ => by
      have hu : HasDerivAt (fun t => sin (2 * t)) (2 * cos (2 * φ)) φ :=
        ((Real.hasDerivAt_sin (2 * φ)).comp φ ((hasDerivAt_id φ).const_mul 2)).congr_deriv (by ring)
      have hv : HasDerivAt d (16 * sin (2 * φ) * cos (2 * φ)) φ :=
        (((hu.pow 2).const_mul 4).const_add (c ^ 2)).congr_deriv (by ring)
      have hu_pos : 0 < d φ := by dsimp [d]; positivity
      refine ((hu.const_mul (1 / 2 : ℝ)).mul
        (hv.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hu_pos.ne'))).congr_deriv ?_
      dsimp only [h1, h]
      rw [rpow_neg_three_halves_eq hu_pos, show (d φ) ^ (-(3 / 2 : ℝ) - 1) = ((d φ) ^ (5 / 2 : ℝ))⁻¹
        by rw [← Real.rpow_neg hu_pos.le]; congr 1; norm_num]
      dsimp only [d]; field_simp [(Real.rpow_pos_of_pos hu_pos _).ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hP_deriv φ)
      (hh1_cont.intervalIntegrable _ _), show P 0 = 0 by simp [P], sub_zero]
    dsimp only [P, d]
    rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, mul_one, one_pow, mul_one]
    have h4 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith [h4, Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4)
      (by linarith [sq_nonneg c] : (4 : ℝ) ≤ c ^ 2 + 4) (by norm_num : -(3 / 2 : ℝ) ≤ 0)]
  have hc_lt : c < π / 4 := by linarith [Real.pi_gt_three]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (hh2_cont.intervalIntegrable _ _) (hh2_cont.intervalIntegrable _ _)]
  have hpart2a : ∫ φ in (0 : ℝ)..c, h2 φ ≤ 2 := by
    refine (intervalIntegral.integral_mono_on hc0.le (hh2_cont.intervalIntegrable _ _)
      intervalIntegrable_const (g := fun _ => 2 / c) fun φ hφ => ?_).trans_eq <| by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hc0.ne']
    dsimp only [h2, h, d]; rw [← mul_div_assoc]
    have h1cos_le : 1 - cos (2 * φ) ≤ 2 * c ^ 2 := by
      rw [h1cos_eq]; nlinarith [hφ.2, Real.sin_le hφ.1,
        Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, hc_lt, Real.pi_pos])]
    have h1cos_nn : 0 ≤ 1 - cos (2 * φ) := by rw [h1cos_eq]; positivity
    have hden : c ^ 5 ≤ (c ^ 2 + 4 * sin (2 * φ) ^ 2) ^ (5 / 2 : ℝ) := by
      rw [show c ^ 5 = (c ^ 2) ^ (5 / 2 : ℝ) by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc0.le, ← Real.rpow_natCast c 5]; norm_num]
      exact Real.rpow_le_rpow (sq_nonneg c) (by linarith [sq_nonneg (sin (2 * φ))]) (by norm_num)
    by_cases hsign : (1 - cos (2 * φ)) * (c ^ 2 - 8 * sin (2 * φ) ^ 2) ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hsign (by positivity)).trans (by positivity)
    · push Not at hsign
      exact (div_le_div₀ (by positivity)
        (show (1 - cos (2 * φ)) * (c ^ 2 - 8 * sin (2 * φ) ^ 2) ≤ 2 * c ^ 4 by
          nlinarith [sq_nonneg (sin (2 * φ)), sq_nonneg c])
        (by positivity) hden).trans_eq (by field_simp [hc0.ne'])
  have hpart2b : ∫ φ in c..(π / 4), h2 φ ≤ -(7 / 6250 : ℝ) * log (π / (4 * c)) := by
    rw [← show ∫ φ in c..(π / 4), -(7 / 6250 : ℝ) * φ⁻¹ = -(7 / 6250 : ℝ) * log (π / (4 * c)) by
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos hc0 (by positivity : (0 : ℝ) < π / 4), div_div]]
    refine intervalIntegral.integral_mono_on hc_lt.le
      (hh2_cont.intervalIntegrable _ _) ?_ fun φ hφ => ?_
    · refine ContinuousOn.intervalIntegrable (μ := volume) ?_; rw [uIcc_of_le hc_lt.le]
      exact continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun φ hφ =>
        (lt_of_lt_of_le hc0 hφ.1).ne')
    · dsimp only [h2, h, d]; rw [← mul_div_assoc]
      have hφ_pos : 0 < φ := lt_of_lt_of_le hc0 hφ.1
      have hsin2_ge : φ ≤ sin (2 * φ) := by
        nlinarith [Real.mul_le_sin (x := 2 * φ) (by linarith) (by linarith [hφ.2]),
          (one_le_div Real.pi_pos).mpr Real.pi_lt_four.le,
          show (2 / π) * (2 * φ) = (4 / π) * φ by ring]
      have hsin1_ge : φ / 2 ≤ sin φ := by
        nlinarith [Real.mul_le_sin (x := φ) hφ_pos.le (by linarith [hφ.2, Real.pi_pos]),
          show (1 / 2 : ℝ) ≤ 2 / π from
            (div_le_div_iff₀ (by norm_num) Real.pi_pos).mpr (by linarith [Real.pi_lt_four])]
      have h1cos_ge : φ ^ 2 / 2 ≤ 1 - cos (2 * φ) := by rw [h1cos_eq]; nlinarith
      have hprod_le : (1 - cos (2 * φ)) * (c ^ 2 - 8 * sin (2 * φ) ^ 2) ≤ -(7 / 2 : ℝ) * φ ^ 4 := by
        nlinarith [mul_le_mul_of_nonneg_left (show c ^ 2 - 8 * sin (2 * φ) ^ 2 ≤ -(7 * φ ^ 2)
          by nlinarith [hφ.1]) (by linarith [sq_nonneg φ] : 0 ≤ 1 - cos (2 * φ))]
      have hden_le : (c ^ 2 + 4 * sin (2 * φ) ^ 2) ^ (5 / 2 : ℝ) ≤ 3125 * φ ^ 5 := by
        refine (Real.rpow_le_rpow (by positivity) (show c ^ 2 + 4 * sin (2 * φ) ^ 2 ≤ (5 * φ) ^ 2
          by nlinarith [hφ.1, Real.sin_le (by linarith : (0 : ℝ) ≤ 2 * φ)])
          (by norm_num : (0 : ℝ) ≤ 5 / 2)).trans_eq ?_
        rw [← Real.rpow_natCast (5 * φ) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have hden_pos : 0 < (c ^ 2 + 4 * sin (2 * φ) ^ 2) ^ (5 / 2 : ℝ) := by positivity
      calc (1 - cos (2 * φ)) * (c ^ 2 - 8 * sin (2 * φ) ^ 2) /
            (c ^ 2 + 4 * sin (2 * φ) ^ 2) ^ (5 / 2 : ℝ)
          ≤ (-(7 / 2 : ℝ) * φ ^ 4) / (c ^ 2 + 4 * sin (2 * φ) ^ 2) ^ (5 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hprod_le hden_pos.le
        _ ≤ (-(7 / 2 : ℝ) * φ ^ 4) / (3125 * φ ^ 5) := by
            rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ = -(7 / 6250 : ℝ) * φ⁻¹ := by field_simp [hφ_pos.ne']; ring
  linarith

/-- Counterexample to the continuity/smoothness claim for the Fourier transform of
`|x₁| |x₂| E(A, x)` at `n = 2`, `A = offDiag2` (symmetric, invertible, zero diagonal), and
`s₁ = s₂ = 1` (`Re s_i = 1 > 0`, `s_i ∉ 2ℤ`): the paper Fourier transform is not represented by
any function continuous at `0`. -/
theorem propDefineg_counterexample :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        IsRepresentedBy (paperFourierDist twistedPosOneDist) g ∧ ContinuousAt g 0 :=
  not_exists_rep_of_log_div (s := -1) (b := -(π ^ 2 * (33 / 16)))
    (by positivity : 0 < π ^ 2 * (7 / 6250 : ℝ)) fun hc0 hc12 => by
      linarith [twistedPosOne_gaussianApproxId_re_le hc0 hc12]
/-- Same counterexample under the complex-bilinear Fourier convention. -/
theorem propDefineg_counterexample_complexBilin :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        IsRepresentedBy (complexBilinFourierDist 2 twistedPosOneDist) g ∧ ContinuousAt g 0 :=
  not_exists_rep_complexBilin_of_paper propDefineg_counterexample
/-- Same counterexample under Mathlib's inverse Fourier transform `𝓕⁻`. -/
theorem propDefineg_counterexample_fourierInv :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        IsRepresentedBy (𝓕⁻ twistedPosOneDist) g ∧ ContinuousAt g 0 :=
  not_exists_rep_fourierInv_of_paper propDefineg_counterexample
/-- Same counterexample under Mathlib's forward Fourier transform `𝓕`. -/
theorem propDefineg_counterexample_fourier :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        IsRepresentedBy (𝓕 twistedPosOneDist) g ∧ ContinuousAt g 0 :=
  not_exists_rep_fourier_of_fourierInv propDefineg_counterexample_fourierInv

end CounterexampleB6

end Papers.arxiv_2212_06932
