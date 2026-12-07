module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Miaowen Wen, Ertugrul Basar,
   George C. Alexandropoulos, Kyeong Jin Kim, H. Vincent Poor, "Channel Estimation and Multipath
   Diversity Reception for RIS-Empowered Broadband Wireless Systems Based on Cyclic-Prefixed
   Single-Carrier Transmission", arXiv:2201.02053 (v2), https://arxiv.org/abs/2201.02053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02053.PairwiseError
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Performance Analysis: Unconditional PEP, BER Union Bound, and Diversity Order

Formalizes Section III-B and Remark 1 of Li et al. (`arXiv:2201.02053v2`): Mallik's complex
Nakagami-$m$ parameters and unitary transforms, noncentral complex Gaussian MGF and phase
invariance, Chiani's bound, non-vacuous unconditional PEP bounds, BER union bound, and Remark 1.

## Main declarations

- `Papers.arxiv_2201_02053.mallikMeanX`, `Papers.arxiv_2201_02053.mallikMeanX_def`,
  `Papers.arxiv_2201_02053.mallikMeanY`, `Papers.arxiv_2201_02053.mallikMeanY_def`,
  `Papers.arxiv_2201_02053.mallikSpread`, `Papers.arxiv_2201_02053.mallikSpread_def`,
  `Papers.arxiv_2201_02053.mallikSpread_nonneg`,
  `Papers.arxiv_2201_02053.mallik_total_power_eq_omega`,
  `Papers.arxiv_2201_02053.transformedTap_hasLaw_properComplexGaussian`,
  `Papers.arxiv_2201_02053.transformedTap_diag_cov_eq`,
  `Papers.arxiv_2201_02053.transformedTap_re_im_laws`,
  `Papers.arxiv_2201_02053.transformedTap_iIndepFun_of_const_spread`,
  `Papers.arxiv_2201_02053.nakagamiApproxMGF`, `Papers.arxiv_2201_02053.nakagamiApproxMGF_def`,
  `Papers.arxiv_2201_02053.mgf_normSq_complexGaussian`,
  `Papers.arxiv_2201_02053.phase_invariance_inner_normSq`,
  `Papers.arxiv_2201_02053.gaussianQ_le_chiani_bound`,
  `Papers.arxiv_2201_02053.unconditional_pep_chiani_expectation`,
  `Papers.arxiv_2201_02053.unconditional_pep_chernoff_bound`,
  `Papers.arxiv_2201_02053.unconditional_pep_chiani_high_snr_bound`,
  `Papers.arxiv_2201_02053.nonvacuous_properComplexGaussian_chiani_model`,
  `Papers.arxiv_2201_02053.berUnionBound`, `Papers.arxiv_2201_02053.berUnionBound_def`,
  `Papers.arxiv_2201_02053.berUnionBound_nonneg`, `Papers.arxiv_2201_02053.berUnionBound_mono`,
  `Papers.arxiv_2201_02053.average_ber_le_berUnionBound`,
  `Papers.arxiv_2201_02053.allOnes_allNegOnes_gram_rank_one`,
  `Papers.arxiv_2201_02053.distinct_psk_gram_rank_ge_one`,
  `Papers.arxiv_2201_02053.min_diversity_order_eq_one`.

## Source correspondence

- `CPSC-RIS.tex`, Section III (`L248-L290`), eqs. `(25)`–`(27)`
  and Remark 1.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_02053

/-! ### Mallik Complex Nakagami Approximation and Transformed Tap Laws (`L249-L254`) -/

/-- Mallik real-part Gaussian mean `μ_X = √(√(1 - 1/m)) * √Ω * cos φ` (`CPSC-RIS.tex`, L249). -/
noncomputable def mallikMeanX (m Ω φ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (1 - 1 / m)) * Real.sqrt Ω * Real.cos φ

theorem mallikMeanX_def (m Ω φ : ℝ) :
    mallikMeanX m Ω φ = Real.sqrt (Real.sqrt (1 - 1 / m)) * Real.sqrt Ω * Real.cos φ := by rfl

/-- Mallik imaginary-part Gaussian mean `μ_Y = √(√(1 - 1/m)) * √Ω * sin φ`
(`CPSC-RIS.tex`, L249). -/
noncomputable def mallikMeanY (m Ω φ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (1 - 1 / m)) * Real.sqrt Ω * Real.sin φ

theorem mallikMeanY_def (m Ω φ : ℝ) :
    mallikMeanY m Ω φ = Real.sqrt (Real.sqrt (1 - 1 / m)) * Real.sqrt Ω * Real.sin φ := by rfl

/-- Mallik diffuse spreading parameter `Ω_s = Ω * (1 - √(1 - 1/m))` (`CPSC-RIS.tex`, L249). -/
noncomputable def mallikSpread (m Ω : ℝ) : ℝ := Ω * (1 - Real.sqrt (1 - 1 / m))

theorem mallikSpread_def (m Ω : ℝ) :
    mallikSpread m Ω = Ω * (1 - Real.sqrt (1 - 1 / m)) := by rfl

theorem mallikSpread_nonneg {m Ω : ℝ} (hm : 1 ≤ m) (hΩ : 0 ≤ Ω) : 0 ≤ mallikSpread m Ω := by
  rw [mallikSpread_def]; have : 0 ≤ 1 / m := by positivity
  exact mul_nonneg hΩ (sub_nonneg.mpr (Real.sqrt_le_one.mpr (by linarith)))

/-- Total fading power conservation `μ_X² + μ_Y² + Ω_s = Ω` (`CPSC-RIS.tex`, L249). -/
theorem mallik_total_power_eq_omega {m Ω φ : ℝ} (hm : 1 ≤ m) (hΩ : 0 ≤ Ω) :
    mallikMeanX m Ω φ ^ 2 + mallikMeanY m Ω φ ^ 2 + mallikSpread m Ω = Ω := by
  rw [mallikMeanX_def, mallikMeanY_def, mallikSpread_def]
  have hsq1 : Real.sqrt (Real.sqrt (1 - 1 / m)) ^ 2 = Real.sqrt (1 - 1 / m) := Real.sq_sqrt
    (by rw [← Real.sqrt_zero]
        exact Real.sqrt_le_sqrt (sub_nonneg.mpr (div_le_self zero_le_one hm)))
  calc _ = Real.sqrt (Real.sqrt (1 - 1 / m)) ^ 2 * Real.sqrt Ω ^ 2 *
          (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Ω * (1 - Real.sqrt (1 - 1 / m)) := by ring
    _ = Ω := by rw [hsq1, Real.sq_sqrt hΩ, Real.cos_sq_add_sin_sq]; ring

section
open scoped ComplexOrder

private lemma posSemidef_diagonal_ofReal {ι : Type*} [DecidableEq ι] {Ω_s : ι → ℝ}
    (hΩ : ∀ l : ι, 0 ≤ Ω_s l) : (Matrix.diagonal fun l ↦ (Ω_s l : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun l ↦ RCLike.ofReal_nonneg.mpr (hΩ l)

/-- **Transformed Tap Complex Gaussian Law** (`CPSC-RIS.tex`, L249-L250):
if `g_eq'` has law `CN(μ, diag(Ω_s))`, then `U *ᵥ g_eq'` has law `CN(U *ᵥ μ, U diag(Ω_s) Uᴴ)`. -/
theorem transformedTap_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L_s : ℕ} {g_eq' : Ω → Fin L_s → ℂ} {μ : Fin L_s → ℂ} {Ω_s : Fin L_s → ℝ}
    (hΩ : ∀ l : Fin L_s, 0 ≤ Ω_s l) (hg : HasLaw g_eq'
      (TauCeti.Probability.properComplexGaussianMeasure μ (Matrix.diagonal fun l ↦ (Ω_s l : ℂ))) P)
    (U : Matrix (Fin L_s) (Fin L_s) ℂ) :
    HasLaw (fun ω ↦ U *ᵥ g_eq' ω) (TauCeti.Probability.properComplexGaussianMeasure (U *ᵥ μ)
      (U * Matrix.diagonal (fun l ↦ (Ω_s l : ℂ)) * Uᴴ)) P := by
  simpa only [add_zero] using
    hg.affine_properComplexGaussianMeasure (posSemidef_diagonal_ofReal hΩ) U 0

/-- Diagonal covariance entry `(U * diag(Ω_s) * Uᴴ)_{l,l} = ∑ l', ‖U_{l,l'}‖² Ω_s(l')`
(`CPSC-RIS.tex`, L250). -/
theorem transformedTap_diag_cov_eq {L_s : ℕ} (U : Matrix (Fin L_s) (Fin L_s) ℂ)
    (Ω_s : Fin L_s → ℝ) (l : Fin L_s) :
    (U * Matrix.diagonal (fun l' ↦ (Ω_s l' : ℂ)) * Uᴴ) l l =
      ((∑ l' : Fin L_s, ‖U l l'‖ ^ 2 * Ω_s l' : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]; ring

/-- **Componentwise Real/Imaginary Gaussian Laws and Independence** (`CPSC-RIS.tex`, L250):
the real and imaginary parts of `(U *ᵥ g_eq') l` are independent real Gaussians with means
`Re((U *ᵥ μ) l)`, `Im((U *ᵥ μ) l)` and variance `(∑ l', ‖U l l'‖² Ω_s l') / 2`. -/
theorem transformedTap_re_im_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L_s : ℕ} {g_eq' : Ω → Fin L_s → ℂ} {μ : Fin L_s → ℂ} {Ω_s : Fin L_s → ℝ}
    {U : Matrix (Fin L_s) (Fin L_s) ℂ} (hΩ : ∀ l : Fin L_s, 0 ≤ Ω_s l)
    (hg_tilde : HasLaw (fun ω ↦ U *ᵥ g_eq' ω) (TauCeti.Probability.properComplexGaussianMeasure
      (U *ᵥ μ) (U * Matrix.diagonal (fun l ↦ (Ω_s l : ℂ)) * Uᴴ)) P) (l : Fin L_s) :
    let v : ℝ≥0 := NNReal.mk ((∑ l' : Fin L_s, ‖U l l'‖ ^ 2 * Ω_s l') / 2)
      (div_nonneg (Finset.sum_nonneg fun l' _ ↦ mul_nonneg (sq_nonneg _) (hΩ l')) zero_le_two)
    HasLaw (fun ω ↦ ((U *ᵥ g_eq' ω) l).re) (gaussianReal ((U *ᵥ μ) l).re v) P ∧
    HasLaw (fun ω ↦ ((U *ᵥ g_eq' ω) l).im) (gaussianReal ((U *ᵥ μ) l).im v) P ∧
    IndepFun (fun ω ↦ ((U *ᵥ g_eq' ω) l).re) (fun ω ↦ ((U *ᵥ g_eq' ω) l).im) P := by
  intro v; let _ := hg_tilde.hasGaussianLaw.isProbabilityMeasure
  have hpair := hg_tilde.re_im_sub_eval_properComplexGaussianMeasure
    ((posSemidef_diagonal_ofReal hΩ).mul_mul_conjTranspose_same U) l
  rw [show (((U * Matrix.diagonal (fun l' ↦ (Ω_s l' : ℂ)) * Uᴴ) l l).re / 2).toNNReal = v from by
    ext; rw [transformedTap_diag_cov_eq, Complex.ofReal_re]; exact Real.coe_toNNReal _ v.2] at hpair
  have hfst : HasLaw (fun ω ↦ ((U *ᵥ g_eq' ω) l).re - ((U *ᵥ μ) l).re) (gaussianReal 0 v) P :=
    (HasLaw.mk measurable_fst.aemeasurable (by simp [Measure.map_fst_prod])).comp hpair
  have hsnd : HasLaw (fun ω ↦ ((U *ᵥ g_eq' ω) l).im - ((U *ᵥ μ) l).im) (gaussianReal 0 v) P :=
    (HasLaw.mk measurable_snd.aemeasurable (by simp [Measure.map_snd_prod])).comp hpair
  have hsh {X : Ω → ℝ} {m : ℝ} (hX : HasLaw (fun ω ↦ X ω - m) (gaussianReal 0 v) P) :
      HasLaw X (gaussianReal m v) P := by
    simpa [Function.comp_def, sub_add_cancel] using (HasLaw.mk (measurable_id.add_const m
      ).aemeasurable (by simpa [add_comm] using
        TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v m 1)).comp hX
  refine ⟨hsh hfst, hsh hsnd, ?_⟩
  simpa [Function.comp_def, sub_add_cancel] using ((indepFun_iff_hasLaw_prodMk_prod hfst
    hsnd).mpr hpair).comp (measurable_id.add_const ((U *ᵥ μ) l).re)
      (measurable_id.add_const ((U *ᵥ μ) l).im)

private lemma covariance_inner_properComplexGaussianMeasure_eq_zero {L_s : ℕ}
    (m : Fin L_s → ℂ) {C : Matrix (Fin L_s) (Fin L_s) ℂ} (hC : C.PosSemidef)
    {i j : Fin L_s} (hCij : C i j = 0) (x y : ℂ) :
    cov[fun z : Fin L_s → ℂ ↦ ⟪x, z i⟫, fun z : Fin L_s → ℂ ↦ ⟪y, z j⟫;
      TauCeti.Probability.properComplexGaussianMeasure m C] = 0 := by
  let ν := TauCeti.Probability.properComplexGaussianMeasure m C
  have hm (k : Fin L_s) (w : ℂ) : ∫ z : Fin L_s → ℂ, ⟪w, z k⟫ ∂ν = ⟪w, m k⟫ := by
    simpa [ν] using IsGaussian.integral_dual (μ := ν)
      ((innerSL ℝ w).comp (ContinuousLinearMap.proj k))
  rw [ProbabilityTheory.covariance, hm i x, hm j y]
  have h1 := (TauCeti.Probability.integrable_mul_sub_properComplexGaussianMeasure m C i j
    ).mul_const (star x * star y)
  have h2 := (TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure m C i j
    ).mul_const (star x * y)
  simp_rw [show ∀ z : Fin L_s → ℂ, (⟪x, z i⟫ - ⟪x, m i⟫) * (⟪y, z j⟫ - ⟪y, m j⟫) =
      (1 / 2 : ℝ) * (((z i - m i) * (z j - m j) * (star x * star y)).re +
        ((z i - m i) * star (z j - m j) * (star x * y)).re) from fun z ↦ by
    rw [← inner_sub_right, ← inner_sub_right]
    simp only [Complex.inner, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring, ← RCLike.re_eq_complex_re]
  rw [integral_const_mul, integral_add h1.re h2.re, integral_re h1, integral_re h2,
    integral_mul_const, integral_mul_const,
    TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure m hC i j,
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure m hC i j, hCij]; simp

/-- **Joint Independence of Unitary-Transformed Taps under Common Spread** (`CPSC-RIS.tex`, L250):
when `Ω_s l = Ω₀` (`0 ≤ Ω₀`) for all `l` and `U * Uᴴ = 1`, the components `(U *ᵥ g_eq') l` are
jointly independent across `l : Fin L_s`. -/
theorem transformedTap_iIndepFun_of_const_spread {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L_s : ℕ} {g_eq' : Ω → Fin L_s → ℂ} {μ : Fin L_s → ℂ} {Ω_s : Fin L_s → ℝ} {Ω₀ : ℝ}
    (hΩ₀ : 0 ≤ Ω₀) (hΩ : ∀ l : Fin L_s, Ω_s l = Ω₀) (hg : HasLaw g_eq'
      (TauCeti.Probability.properComplexGaussianMeasure μ (Matrix.diagonal fun l ↦ (Ω_s l : ℂ))) P)
    {U : Matrix (Fin L_s) (Fin L_s) ℂ} (hU : U * Uᴴ = 1) :
    iIndepFun (fun l ω ↦ (U *ᵥ g_eq' ω) l) P := by
  have hUg := transformedTap_hasLaw_properComplexGaussian (fun l ↦ hΩ l ▸ hΩ₀) hg U
  rw [show U * Matrix.diagonal (fun l ↦ (Ω_s l : ℂ)) * Uᴴ =
      (Ω₀ : ℂ) • (1 : Matrix (Fin L_s) (Fin L_s) ℂ) by
    rw [show Matrix.diagonal (fun l ↦ (Ω_s l : ℂ)) = (Ω₀ : ℂ) • 1 from by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hΩ],
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]] at hUg
  refine ProbabilityTheory.HasGaussianLaw.iIndepFun_of_covariance_inner hUg.hasGaussianLaw
    fun i j hij x y ↦ ?_
  have hcov := hUg.covariance_comp (f := fun z : Fin L_s → ℂ ↦ ⟪x, z i⟫)
    (g := fun z : Fin L_s → ℂ ↦ ⟪y, z j⟫)
    ((innerSL ℝ x).continuous.comp (continuous_apply i)).aemeasurable
    ((innerSL ℝ y).continuous.comp (continuous_apply j)).aemeasurable
  exact (show cov[(fun z : Fin L_s → ℂ ↦ ⟪x, z i⟫) ∘ fun ω ↦ U *ᵥ g_eq' ω,
      (fun z : Fin L_s → ℂ ↦ ⟪y, z j⟫) ∘ fun ω ↦ U *ᵥ g_eq' ω; P] = _ from hcov).trans
    (covariance_inner_properComplexGaussianMeasure_eq_zero (U *ᵥ μ)
      (Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr hΩ₀)) (by simp [hij]) x y)

end

/-! ### Noncentral Complex Gaussian MGF and Phase Invariance (Section III, eq. `(25)`) -/

/-- Closed-form MGF `M_l(t) = (1 - t Ω_s)⁻¹ exp(t |μ|² / (1 - t Ω_s))`
(`CPSC-RIS.tex`, eq. `(25)`). -/
noncomputable def nakagamiApproxMGF (μ_X μ_Y Ω_s t : ℝ) : ℝ :=
  (1 - t * Ω_s)⁻¹ * Real.exp (t * (μ_X ^ 2 + μ_Y ^ 2) / (1 - t * Ω_s))

theorem nakagamiApproxMGF_def (μ_X μ_Y Ω_s t : ℝ) :
    nakagamiApproxMGF μ_X μ_Y Ω_s t =
      (1 - t * Ω_s)⁻¹ * Real.exp (t * (μ_X ^ 2 + μ_Y ^ 2) / (1 - t * Ω_s)) := by rfl

private lemma integral_exp_mul_sq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ Ω_s t : ℝ} (hΩ : 0 < Ω_s) (ht : t * Ω_s < 1)
    (hX : HasLaw X (gaussianReal μ (NNReal.mk (Ω_s / 2) (by positivity))) P) :
    Integrable (fun ω ↦ Real.exp (t * X ω ^ 2)) P ∧
      ∫ ω, Real.exp (t * X ω ^ 2) ∂P =
        (1 - t * Ω_s) ^ (-1 / 2 : ℝ) * Real.exp (t * μ ^ 2 / (1 - t * Ω_s)) := by
  let σ := Real.sqrt (Ω_s / 2); let Z : Ω → ℝ := fun ω ↦ σ⁻¹ * X ω; let s := t * Ω_s / 2
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = Ω_s / 2 := Real.sq_sqrt (by positivity)
  have hs_lt : s < 2⁻¹ := by dsimp only [s]; linarith
  have hZ_law : HasLaw Z (gaussianReal (σ⁻¹ * μ) 1) P := by
    have hm := (hasLaw_map
      (by fun_prop : Measurable fun x : ℝ ↦ 0 + σ⁻¹ * x).aemeasurable).fun_comp hX
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, zero_add,
      show NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg _) * NNReal.mk (Ω_s / 2) (by positivity) = 1 from by
        ext; simp [hσ_sq, hΩ.ne']] at hm; simpa [Z] using hm
  have hfun : ∀ ω : Ω, Real.exp (t * X ω ^ 2) = Real.exp (s * Z ω ^ 2) := fun ω ↦ by
    rw [show X ω = σ * Z ω by dsimp only [Z]; field_simp [hσ.ne']]
    dsimp only [s]; rw [mul_pow, ← mul_assoc, hσ_sq]; congr 1; ring
  have hint_z : Integrable (fun z : ℝ ↦ Real.exp (s * z ^ 2)) (gaussianReal (σ⁻¹ * μ) 1) := by
    by_cases hs0 : s ≤ 0
    · exact Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg hs0 (sq_nonneg _))
    · push Not at hs0; let s' := (s + 2⁻¹) / 2; let δ := s' - s; let c := σ⁻¹ * μ
      have hδ : 0 < δ := by dsimp only [δ, s']; linarith
      have hdom : Integrable (fun z : ℝ ↦ Real.exp (s' * z ^ 2)) (gaussianReal 0 1) := by
        simpa only [integrableExpSet, Set.mem_ofPred_eq, one_mul] using
          (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 s').mpr
            (by dsimp only [s']; linarith)
      rw [show gaussianReal (σ⁻¹ * μ) 1 = (gaussianReal 0 1).map (· + c) from by simpa [add_comm]
          using (TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 c 1).symm,
        integrable_map_measure (by fun_prop) (by fun_prop)]
      refine (hdom.const_mul (Real.exp (s * c ^ 2 + (s * c) ^ 2 / δ))).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hδ.le (sq_nonneg (z - s * c / δ)),
        show s' * z ^ 2 - s * (z + c) ^ 2 =
          δ * (z - s * c / δ) ^ 2 - (s * c ^ 2 + (s * c) ^ 2 / δ) from by
          { field_simp [hδ.ne']; dsimp only [δ]; ring }])
  refine ⟨by simp_rw [hfun]; exact hZ_law.integrable_comp hint_z, ?_⟩
  simp_rw [hfun]; rw [show (fun ω ↦ Real.exp (s * Z ω ^ 2)) =
    (fun z : ℝ ↦ Real.exp (s * z ^ 2)) ∘ Z from rfl, hZ_law.integral_comp (by fun_prop)]
  have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one (σ⁻¹ * μ) hs_lt
  change ∫ x : ℝ, Real.exp (s * x ^ 2) ∂gaussianReal (σ⁻¹ * μ) 1 = _ at hmgf
  rw [hmgf, show 1 - 2 * s = 1 - t * Ω_s by dsimp only [s]; ring,
    show (σ⁻¹ * μ) ^ 2 * s / (1 - t * Ω_s) = t * μ ^ 2 / (1 - t * Ω_s) by
      dsimp only [s]; rw [mul_pow, inv_pow, hσ_sq]
      field_simp [hΩ.ne', (show 1 - t * Ω_s ≠ 0 by linarith)]]

/-- **Noncentral Complex Gaussian Squared-Modulus MGF** (`CPSC-RIS.tex`, Section III, eq. `(25)`):
for independent real Gaussians `X ~ N(μ_X, Ω_s / 2)` and `Y ~ N(μ_Y, Ω_s / 2)` with `0 < Ω_s`, and
`t * Ω_s < 1`, the MGF of `X² + Y²` is `(1 - t Ω_s)⁻¹ exp(t (μ_X² + μ_Y²) / (1 - t Ω_s))`. -/
theorem mgf_normSq_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μ_X μ_Y Ω_s t : ℝ} (hΩ : 0 < Ω_s) (ht : t * Ω_s < 1)
    (hX : HasLaw X (gaussianReal μ_X (NNReal.mk (Ω_s / 2) (by positivity))) P)
    (hY : HasLaw Y (gaussianReal μ_Y (NNReal.mk (Ω_s / 2) (by positivity))) P)
    (hindep : IndepFun X Y P) :
    ∫ ω, Real.exp (t * (X ω ^ 2 + Y ω ^ 2)) ∂P = nakagamiApproxMGF μ_X μ_Y Ω_s t := by
  obtain ⟨hX', vX⟩ := integral_exp_mul_sq_gaussianReal hΩ ht hX
  obtain ⟨hY', vY⟩ := integral_exp_mul_sq_gaussianReal hΩ ht hY
  have hm : Measurable fun x : ℝ ↦ Real.exp (t * x ^ 2) := by fun_prop
  have hprod : ∫ ω, Real.exp (t * (X ω ^ 2 + Y ω ^ 2)) ∂P =
      (∫ ω, Real.exp (t * X ω ^ 2) ∂P) * (∫ ω, Real.exp (t * Y ω ^ 2) ∂P) := by
    simp_rw [show ∀ ω, Real.exp (t * (X ω ^ 2 + Y ω ^ 2)) =
      Real.exp (t * X ω ^ 2) * Real.exp (t * Y ω ^ 2) from fun ω ↦ by rw [← Real.exp_add]; ring_nf]
    exact (hindep.comp hm hm).integral_fun_mul_eq_mul_integral
      hX'.aestronglyMeasurable hY'.aestronglyMeasurable
  have ha : 0 < 1 - t * Ω_s := by linarith
  rw [hprod, vX, vY, nakagamiApproxMGF_def, mul_mul_mul_comm, ← Real.rpow_add ha,
    show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← Real.exp_add]
  congr 2; ring

/-- **Phase Invariance of the Noncentral Mean Term** (`CPSC-RIS.tex`, Section III, line 254):
when `μ l = r l * exp(j φ)` has a common phase angle `φ`, `‖∑ l, u l * μ l‖²` equals
`‖∑ l, u l * r l‖²` and is therefore independent of `φ`. -/
theorem phase_invariance_inner_normSq {L_s : ℕ} (u : Fin L_s → ℂ) (r : Fin L_s → ℝ) (φ : ℝ) :
    ‖∑ l : Fin L_s, u l * ((r l : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 =
      ‖∑ l : Fin L_s, u l * (r l : ℂ)‖ ^ 2 := by
  rw [show (∑ l : Fin L_s, u l * ((r l : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
      (∑ l : Fin L_s, u l * (r l : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) from by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring,
    norm_mul, mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### Chiani Bound and Non-Vacuous Unconditional PEP Bounds (`CPSC-RIS.tex`, eq. `(26)`) -/

private lemma pi_bounds_aux :
    (2539 / 1000 : ℝ) < 8 / Real.pi ∧ (2505 / 1000 : ℝ) < Real.sqrt (2 * Real.pi) :=
  ⟨by rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d2],
    by rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d2]⟩

private lemma gaussianQ_le_mitrinovic_exp {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.gaussianQ x ≤
      2 / (Real.sqrt (2 * Real.pi) * (x + Real.sqrt (x ^ 2 + 8 / Real.pi))) *
        Real.exp (-x ^ 2 / 2) := by
  have h1 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h2 : 0 < x + Real.sqrt (x ^ 2 + 8 / Real.pi) := by positivity
  exact (ProbabilityTheory.gaussianQ_le_mitrinovic hx).trans_eq (by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]; field_simp [h1.ne', h2.ne'])

private lemma exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp u * (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hg : ∀ u : ℝ, HasDerivAt g (Real.exp u * (-u ^ 3 / 6)) u := fun u ↦
    ((Real.hasDerivAt_exp u).fun_mul ((((hasDerivAt_const u 1).fun_sub (hasDerivAt_id' u)).fun_add
      ((hasDerivAt_pow 2 u).div_const 2)).fun_sub
        ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun u _ ↦ (Real.continuous_exp.mul (by fun_prop)).continuousWithinAt)
    (fun u _ ↦ (hg u).hasDerivWithinAt) fun u hu ↦ mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_nonneg u) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg
        (by rw [interior_Ici, Set.mem_Ioi] at hu; exact hu.le) 3)) (by norm_num))
  have hg_le : g t ≤ 1 := (hanti le_rfl ht ht).trans_eq (by simp [g])
  rwa [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t), mul_comm]

private def chianiListValid (a bmax : ℝ) : List (ℝ × ℝ × ℝ) → Prop
  | [] => bmax ≤ a
  | (b, r1, r2) :: rest =>
      a ≤ b ∧ b ^ 2 ≤ 48 ∧ 0 < r1 ∧ r1 ^ 2 ≤ a ^ 2 + 2539 / 1000 ∧
        2 ≤ (2505 / 1000 * (a + r1)) * r2 ∧
        r2 ≤ 1 / 12 + (1 / 4) *
          (1 - b ^ 2 / 48 + (b ^ 2 / 48) ^ 2 / 2 - (b ^ 2 / 48) ^ 3 / 6) ^ 8 ∧
        chianiListValid b bmax rest

private lemma chiani_list_step {x bmax : ℝ} (hxb : x < bmax) (L : List (ℝ × ℝ × ℝ)) :
    ∀ a : ℝ, 0 ≤ a → a ≤ x → chianiListValid a bmax L →
      ProbabilityTheory.gaussianQ x ≤
        (1 / 12 : ℝ) * Real.exp (-x ^ 2 / 2) + (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2 / 3) := by
  induction L with
  | nil => intro a _ hax hbad; dsimp only [chianiListValid] at hbad; linarith
  | cons hd tl ih =>
    rcases hd with ⟨b, r1, r2⟩
    intro a ha hax ⟨hab, hb48, hr1_pos, hr1_sq, hdiv, hr2, hrest⟩
    by_cases hle : x ≤ b
    · obtain ⟨hpi, h2pi⟩ := pi_bounds_aux
      have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
      have hden0 : 0 < a + Real.sqrt (a ^ 2 + 8 / Real.pi) := by positivity
      have hr1_le : r1 ≤ Real.sqrt (a ^ 2 + 8 / Real.pi) :=
        (Real.le_sqrt hr1_pos.le (by positivity)).mpr (by linarith)
      have hprod : 2505 / 1000 * (a + r1) ≤
          Real.sqrt (2 * Real.pi) * (a + Real.sqrt (a ^ 2 + 8 / Real.pi)) := by nlinarith
      have hr2_nn : 0 ≤ r2 := by nlinarith
      have hstep : 2 / (Real.sqrt (2 * Real.pi) * (x + Real.sqrt (x ^ 2 + 8 / Real.pi))) ≤
          1 / 12 + (1 / 4) *
            (1 - b ^ 2 / 48 + (b ^ 2 / 48) ^ 2 / 2 - (b ^ 2 / 48) ^ 3 / 6) ^ 8 :=
        (div_le_div_of_nonneg_left zero_le_two (mul_pos hsqrt hden0)
          (mul_le_mul_of_nonneg_left (add_le_add hax (Real.sqrt_le_sqrt (by nlinarith)))
            hsqrt.le)).trans (((div_le_iff₀ (mul_pos hsqrt hden0)).mpr (by nlinarith)).trans hr2)
      let t : ℝ := b ^ 2 / 48
      have hpoly_nn : 0 ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
        have : 0 ≤ t ^ 2 * (3 - t) := mul_nonneg (sq_nonneg _) (by dsimp only [t]; linarith)
        dsimp only [t] at *; linarith
      have hexp8 : (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ^ 8 ≤ Real.exp (-x ^ 2 / 6) := by
        refine (pow_le_pow_left₀ hpoly_nn (exp_neg_ge_cubic (by dsimp only [t]; positivity))
          8).trans ?_
        have hsq : x ^ 2 ≤ b ^ 2 := by nlinarith [ha.trans hab]
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by dsimp only [t]; linarith)
      refine (gaussianQ_le_mitrinovic_exp (ha.trans hax)).trans ((mul_le_mul_of_nonneg_right
        hstep (Real.exp_nonneg _)).trans ?_)
      rw [show Real.exp (-2 * x ^ 2 / 3) = Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 6) from by
        rw [← Real.exp_add]; congr 1; ring]
      dsimp only [t] at hexp8; nlinarith [Real.exp_nonneg (-x ^ 2 / 2)]
    · exact ih b (ha.trans hab) (le_of_not_ge hle) hrest

/-- **Chiani Two-Term Exponential Upper Bound** (`CPSC-RIS.tex`, Section III, line 254):
for `1 ≤ x` (the high-SNR regime; note that at `x = 0`, `Q(0) = 1/2 > 1/3`),
`Q(x) ≤ (1 / 12) exp(-x² / 2) + (1 / 4) exp(-2 x² / 3)`. -/
theorem gaussianQ_le_chiani_bound {x : ℝ} (hx : 1 ≤ x) :
    ProbabilityTheory.gaussianQ x ≤
      (1 / 12 : ℝ) * Real.exp (-x ^ 2 / 2) + (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2 / 3) := by
  by_cases htail : 467 / 100 ≤ x
  · obtain ⟨hpi, h2pi⟩ := pi_bounds_aux
    have hsq : (49343 / 10000 : ℝ) ≤ Real.sqrt (x ^ 2 + 8 / Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
    have hden : 0 < Real.sqrt (2 * Real.pi) * (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
      positivity
    linarith [(gaussianQ_le_mitrinovic_exp (by linarith)).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hden).mpr (by nlinarith) : 2 / (Real.sqrt (2 * Real.pi) *
        (x + Real.sqrt (x ^ 2 + 8 / Real.pi))) ≤ 1 / 12) (Real.exp_nonneg _)),
      show (0 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2 / 3) by positivity]
  · push Not at htail
    refine chiani_list_step htail
      [(123/100, 1881/1000, 693/2500), (8/5, 503/250, 2463/10000), (41/20, 1129/500, 207/1000),
       (249/100, 649/250, 1719/10000), (143/50, 739/250, 1467/10000), (79/25, 3273/1000, 651/5000),
       (341/100, 3539/1000, 149/1250), (181/50, 3763/1000, 557/5000), (381/100, 791/200, 527/5000),
       (4, 4129/1000, 503/5000), (421/100, 861/200, 481/5000), (9/2, 4501/1000, 917/10000),
       (467/100, 4773/1000, 861/10000)]
      1 zero_le_one hx (by simp only [chianiListValid]; norm_num)

private lemma exp_neg_sum_div_eq_prod {L_s : ℕ} (z : Fin L_s → ℂ) (d : Fin L_s → ℝ)
    {N_0 : ℝ} (hN_0 : 0 < N_0) (k : ℝ) (hk : k ≠ 0) :
    Real.exp (-(∑ l : Fin L_s, d l * ‖z l‖ ^ 2) / (k * N_0)) =
      ∏ l : Fin L_s, Real.exp (-(d l / (k * N_0)) * ‖z l‖ ^ 2) := by
  rw [← Real.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; have := mul_ne_zero hk hN_0.ne'; field_simp

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L_s : ℕ}
  (g_tilde : Ω → Fin L_s → ℂ) (d μ_X μ_Y Ω_s : Fin L_s → ℝ) {N_0 : ℝ} (hN_0 : 0 < N_0)
  (hd : ∀ l, 0 ≤ d l) (hΩ : ∀ l, 0 < Ω_s l)
  (h_re : ∀ l, HasLaw (fun ω ↦ (g_tilde ω l).re)
    (gaussianReal (μ_X l) (NNReal.mk (Ω_s l / 2) (div_nonneg (hΩ l).le zero_le_two))) P)
  (h_im : ∀ l, HasLaw (fun ω ↦ (g_tilde ω l).im)
    (gaussianReal (μ_Y l) (NNReal.mk (Ω_s l / 2) (div_nonneg (hΩ l).le zero_le_two))) P)
  (h_re_im : ∀ l, IndepFun (fun ω ↦ (g_tilde ω l).re) (fun ω ↦ (g_tilde ω l).im) P)
  (h_taps : iIndepFun (fun l ω ↦ g_tilde ω l) P)

include hΩ h_re h_im

private lemma gaussianQ_sqrt_sum_integrable (d' : Fin L_s → ℝ) (N₀ : ℝ) :
    AEStronglyMeasurable (fun ω ↦ ∑ l : Fin L_s, d' l * ‖g_tilde ω l‖ ^ 2) P ∧
      Integrable (fun ω ↦ ProbabilityTheory.gaussianQ
        (Real.sqrt ((∑ l : Fin L_s, d' l * ‖g_tilde ω l‖ ^ 2) / (2 * N₀)))) P := by
  have haes : AEStronglyMeasurable (fun ω ↦ ∑ l : Fin L_s, d' l * ‖g_tilde ω l‖ ^ 2) P :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      ((((Complex.continuous_ofReal.measurable.comp_aemeasurable (h_re l).aemeasurable
        ).aestronglyMeasurable.add ((Complex.continuous_ofReal.measurable.comp_aemeasurable
          (h_im l).aemeasurable).aestronglyMeasurable.mul_const Complex.I)).congr
          (Filter.Eventually.of_forall fun ω ↦ by
            simp only [Pi.add_apply, Function.comp_apply, Complex.re_add_im])).norm.pow 2
        ).const_mul _
  refine ⟨haes, Integrable.of_bound (ProbabilityTheory.continuous_gaussianQ
    |>.comp_aestronglyMeasurable (Real.continuous_sqrt.comp_aestronglyMeasurable (by
      simp_rw [div_eq_mul_inv]; exact haes.mul_const _))) 1 (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (ProbabilityTheory.gaussianQ_nonneg _)]
    exact (ProbabilityTheory.gaussianQ_lt_one _).le)⟩

include h_re_im h_taps

private lemma integral_prod_exp_complexGaussian (c : Fin L_s → ℝ) (hc : ∀ l, 0 ≤ c l) :
    Integrable (fun ω ↦ ∏ l : Fin L_s, Real.exp (-c l * ‖g_tilde ω l‖ ^ 2)) P ∧
      ∫ ω, (∏ l : Fin L_s, Real.exp (-c l * ‖g_tilde ω l‖ ^ 2)) ∂P =
        ∏ l : Fin L_s, nakagamiApproxMGF (μ_X l) (μ_Y l) (Ω_s l) (-c l) := by
  let f : Fin L_s → Ω → ℝ := fun l ω ↦ Real.exp (-c l * ‖g_tilde ω l‖ ^ 2)
  have hf_norm : ∀ l ω, f l ω =
      Real.exp (-c l * ((g_tilde ω l).re ^ 2 + (g_tilde ω l).im ^ 2)) := fun l ω ↦ by
    dsimp only [f]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  have hf_ht : ∀ l, (-c l) * Ω_s l < 1 := fun l ↦
    lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc l)) (hΩ l).le) zero_lt_one
  have hf_int : ∀ l, Integrable (f l) P := fun l ↦ by
    obtain ⟨h1, _⟩ := integral_exp_mul_sq_gaussianReal (hΩ l) (hf_ht l) (h_re l)
    obtain ⟨h2, _⟩ := integral_exp_mul_sq_gaussianReal (hΩ l) (hf_ht l) (h_im l)
    have hm : Measurable fun x : ℝ ↦ Real.exp ((-c l) * x ^ 2) := by fun_prop
    exact ((h_re_im l).comp hm hm).integrable_mul h1 h2 |>.congr (Filter.Eventually.of_forall
      fun ω ↦ by simp only [Pi.mul_apply, Function.comp_apply, hf_norm, mul_add, Real.exp_add])
  have hindep_f : iIndepFun f P := h_taps.comp (fun l z ↦ Real.exp (-c l * ‖z‖ ^ 2)) fun l ↦ by
    fun_prop
  refine ⟨Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod Finset.univ fun l _ ↦
      (hf_int l).aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun l _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
      Real.exp_le_one_iff]
    exact Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc l))
      (sq_nonneg _)), ?_⟩
  rw [show (fun ω ↦ ∏ l : Fin L_s, f l ω) = ∏ l : Fin L_s, f l from
      funext fun ω ↦ (Finset.prod_apply ω Finset.univ f).symm,
    hindep_f.integral_prod_eq_prod_integral (fun l ↦ (hf_int l).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_; simp_rw [hf_norm]
  exact mgf_normSq_complexGaussian (hΩ l) (hf_ht l) (h_re l) (h_im l) (h_re_im l)

include hN_0 hd

private lemma chiani_surrogate_spec :
    let surr : Ω → ℝ := fun ω ↦
      (1 / 12 : ℝ) * Real.exp (-(∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (4 * N_0)) +
      (1 / 4 : ℝ) * Real.exp (-(∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (3 * N_0))
    Integrable surr P ∧ ∫ ω, surr ω ∂P =
      (1 / 12 : ℝ) * ∏ l, nakagamiApproxMGF (μ_X l) (μ_Y l) (Ω_s l) (-d l / (4 * N_0)) +
      (1 / 4 : ℝ) * ∏ l, nakagamiApproxMGF (μ_X l) (μ_Y l) (Ω_s l) (-d l / (3 * N_0)) := by
  intro surr
  have hp (k : ℝ) (hk : 0 < k) := integral_prod_exp_complexGaussian g_tilde μ_X μ_Y Ω_s hΩ h_re
    h_im h_re_im h_taps (fun l ↦ d l / (k * N_0)) (fun l ↦ div_nonneg (hd l) (by positivity))
  obtain ⟨h1, v1⟩ := hp 4 (by norm_num); obtain ⟨h2, v2⟩ := hp 3 (by norm_num)
  rw [show surr = fun ω ↦ (1 / 12 : ℝ) * ∏ l, Real.exp (-(d l / (4 * N_0)) * ‖g_tilde ω l‖ ^ 2) +
      (1 / 4 : ℝ) * ∏ l, Real.exp (-(d l / (3 * N_0)) * ‖g_tilde ω l‖ ^ 2) from funext fun ω ↦ by
    dsimp only [surr]; rw [exp_neg_sum_div_eq_prod (g_tilde ω) d hN_0 4 (by norm_num),
      exp_neg_sum_div_eq_prod (g_tilde ω) d hN_0 3 (by norm_num)]]
  refine ⟨(h1.const_mul _).add (h2.const_mul _), ?_⟩
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    v1, v2]; simp only [neg_div]

/-- **Expected Chiani Two-Term Surrogate** (`CPSC-RIS.tex`, Section III, eq. `(26)`):
exact closed-form MGF product identity for the expectation of the Chiani two-term surrogate. -/
theorem unconditional_pep_chiani_expectation :
    ∫ ω, ((1 / 12 : ℝ) * Real.exp (-(∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (4 * N_0)) +
        (1 / 4 : ℝ) * Real.exp (-(∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (3 * N_0))) ∂P =
      (1 / 12 : ℝ) * ∏ l, nakagamiApproxMGF (μ_X l) (μ_Y l) (Ω_s l) (-d l / (4 * N_0)) +
      (1 / 4 : ℝ) * ∏ l, nakagamiApproxMGF (μ_X l) (μ_Y l) (Ω_s l) (-d l / (3 * N_0)) :=
  (chiani_surrogate_spec g_tilde d μ_X μ_Y Ω_s hN_0 hd hΩ h_re h_im h_re_im h_taps).2

/-- **Unconditional PEP Chernoff Upper Bound** (`CPSC-RIS.tex`, Section III, eqs. `(25)`–`(26)`):
holds unconditionally at all SNRs without any truncation hypothesis via
`ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two`. -/
theorem unconditional_pep_chernoff_bound :
    ∫ ω, ProbabilityTheory.gaussianQ
        (Real.sqrt ((∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0))) ∂P ≤
      (1 / 2 : ℝ) * ∏ l, nakagamiApproxMGF (μ_X l) (μ_Y l) (Ω_s l) (-d l / (4 * N_0)) := by
  let c₁ : Fin L_s → ℝ := fun l ↦ d l / (4 * N_0)
  obtain ⟨hint₁, hval₁⟩ := integral_prod_exp_complexGaussian g_tilde μ_X μ_Y Ω_s hΩ h_re h_im
    h_re_im h_taps c₁ (fun l ↦ div_nonneg (hd l) (by positivity))
  obtain ⟨_, hQ_int⟩ := gaussianQ_sqrt_sum_integrable g_tilde μ_X μ_Y Ω_s hΩ h_re h_im d N_0
  calc _ ≤ ∫ ω, (1 / 2 : ℝ) * ∏ l : Fin L_s, Real.exp (-c₁ l * ‖g_tilde ω l‖ ^ 2) ∂P :=
        integral_mono_ae hQ_int (hint₁.const_mul _) (Filter.Eventually.of_forall fun ω ↦ by
          have hdiv : 0 ≤ (∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0) :=
            div_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hd l) (sq_nonneg _)) (by positivity)
          have hch := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
            (Real.sqrt_nonneg ((∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0)))
          rw [Real.sq_sqrt hdiv, show -((∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0)) / 2 =
            -(∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (4 * N_0) by field_simp [hN_0.ne']; ring]
            at hch
          simpa [c₁, neg_div] using hch.trans_eq (congrArg ((1 / 2 : ℝ) * ·)
            (exp_neg_sum_div_eq_prod (g_tilde ω) d hN_0 4 (by norm_num))))
    _ = _ := by rw [integral_const_mul, hval₁]; simp only [c₁, neg_div]

/-- **Unconditional PEP High-SNR Event & Full-Integral Chiani Bound** (`CPSC-RIS.tex`, eq. `(26)`):
on `E = {ω | 2 N_0 ≤ ∑ l, d l ‖g_tilde ω l‖²}`, the set integral of the conditional PEP is at most
the Chiani MGF product, and the full expectation adds at most `(1 / 2) * P.real Eᶜ`. -/
theorem unconditional_pep_chiani_high_snr_bound :
    let E : Set Ω := {ω | 2 * N_0 ≤ ∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2}
    let rhs : ℝ :=
      (1 / 12 : ℝ) * ∏ l, nakagamiApproxMGF (μ_X l) (μ_Y l) (Ω_s l) (-d l / (4 * N_0)) +
      (1 / 4 : ℝ) * ∏ l, nakagamiApproxMGF (μ_X l) (μ_Y l) (Ω_s l) (-d l / (3 * N_0))
    (∫ ω in E, ProbabilityTheory.gaussianQ
        (Real.sqrt ((∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0))) ∂P ≤ rhs) ∧
    (∫ ω, ProbabilityTheory.gaussianQ
        (Real.sqrt ((∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0))) ∂P ≤
      rhs + (1 / 2 : ℝ) * P.real Eᶜ) := by
  intro E rhs
  obtain ⟨hs_int, hs_val⟩ :=
    chiani_surrogate_spec g_tilde d μ_X μ_Y Ω_s hN_0 hd hΩ h_re h_im h_re_im h_taps
  obtain ⟨haes, hQ_int⟩ := gaussianQ_sqrt_sum_integrable g_tilde μ_X μ_Y Ω_s hΩ h_re h_im d N_0
  have hE_null : NullMeasurableSet E P := nullMeasurableSet_le aemeasurable_const haes.aemeasurable
  have hE : ∫ ω in E, ProbabilityTheory.gaussianQ
      (Real.sqrt ((∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0))) ∂P ≤ rhs := by
    refine (setIntegral_mono_on₀ hQ_int.integrableOn hs_int.integrableOn hE_null fun ω hω ↦ ?_
      ).trans ((setIntegral_le_integral hs_int (Filter.Eventually.of_forall fun _ ↦
        by positivity)).trans_eq hs_val)
    have hdiv : 0 ≤ (∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0) :=
      div_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hd l) (sq_nonneg _)) (by positivity)
    have hch := gaussianQ_le_chiani_bound ((Real.le_sqrt zero_le_one hdiv).mpr
      (by rw [one_pow, le_div_iff₀ (by positivity), one_mul]; exact hω))
    rwa [Real.sq_sqrt hdiv,
      show -((∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0)) / 2 =
        -(∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (4 * N_0) by field_simp [hN_0.ne']; ring,
      show -2 * ((∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (2 * N_0)) / 3 =
        -(∑ l : Fin L_s, d l * ‖g_tilde ω l‖ ^ 2) / (3 * N_0) by field_simp [hN_0.ne']] at hch
  rw [← integral_add_compl₀ hE_null hQ_int]; refine ⟨hE, add_le_add hE ?_⟩
  simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on₀ hQ_int.integrableOn
    (integrable_const _).integrableOn hE_null.compl fun ω _ ↦
    (ProbabilityTheory.antitone_gaussianQ (Real.sqrt_nonneg _)).trans_eq
      ProbabilityTheory.gaussianQ_zero

end

/-- **Joint Non-Vacuity Witness for the Unconditional Chiani PEP Model**:
an explicit non-degenerate proper complex Gaussian model (`L_s = 2`, `Ω_s = 2`, `N_0 = 1`, `d = 4`,
mean `μ = (1, 1)`) satisfying all hypotheses of `unconditional_pep_chiani_expectation`,
`unconditional_pep_chernoff_bound`, and `unconditional_pep_chiani_high_snr_bound` jointly. -/
theorem nonvacuous_properComplexGaussian_chiani_model :
    let μ : Fin 2 → ℂ := fun _ ↦ (1 : ℂ)
    let Ω_s : Fin 2 → ℝ := fun _ ↦ 2
    let d : Fin 2 → ℝ := fun _ ↦ 4
    let N_0 : ℝ := 1
    let P : Measure (Fin 2 → ℂ) :=
      TauCeti.Probability.properComplexGaussianMeasure μ (Matrix.diagonal fun l ↦ (Ω_s l : ℂ))
    IsProbabilityMeasure P ∧ 0 < N_0 ∧ (∀ l, 0 ≤ d l) ∧ (∀ l, 0 < Ω_s l) ∧
      (∀ l, HasLaw (fun ω : Fin 2 → ℂ ↦ (ω l).re)
        (gaussianReal (μ l).re (NNReal.mk (Ω_s l / 2) (by positivity))) P) ∧
      (∀ l, HasLaw (fun ω : Fin 2 → ℂ ↦ (ω l).im)
        (gaussianReal (μ l).im (NNReal.mk (Ω_s l / 2) (by positivity))) P) ∧
      (∀ l, IndepFun (fun ω : Fin 2 → ℂ ↦ (ω l).re) (fun ω : Fin 2 → ℂ ↦ (ω l).im) P) ∧
      iIndepFun (fun l (ω : Fin 2 → ℂ) ↦ ω l) P ∧
      (∫ ω : Fin 2 → ℂ, ProbabilityTheory.gaussianQ
          (Real.sqrt ((∑ l : Fin 2, d l * ‖ω l‖ ^ 2) / (2 * N_0))) ∂P ≤
        (1 / 12 : ℝ) * ∏ l, nakagamiApproxMGF (μ l).re (μ l).im (Ω_s l) (-d l / (4 * N_0)) +
        (1 / 4 : ℝ) * ∏ l, nakagamiApproxMGF (μ l).re (μ l).im (Ω_s l) (-d l / (3 * N_0)) +
        (1 / 2 : ℝ) * P.real {ω : Fin 2 → ℂ | ∑ l : Fin 2, d l * ‖ω l‖ ^ 2 < 2 * N_0}) := by
  intro μ Ω_s d N_0 P; let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hid0 : HasLaw (fun ω : Fin 2 → ℂ ↦ ω) P P := ⟨aemeasurable_id, Measure.map_id⟩
  have hlaws := fun l ↦ transformedTap_re_im_laws (fun _ ↦ by norm_num : ∀ l, 0 ≤ Ω_s l)
    (by simpa only [I₂, Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one] using hid0 : HasLaw (fun ω : Fin 2 → ℂ ↦ I₂ *ᵥ ω)
        (TauCeti.Probability.properComplexGaussianMeasure (I₂ *ᵥ μ)
          (I₂ * Matrix.diagonal (fun l ↦ (Ω_s l : ℂ)) * I₂ᴴ)) P) l
  have hv_eq (l : Fin 2) : NNReal.mk ((∑ l' : Fin 2, ‖I₂ l l'‖ ^ 2 * Ω_s l') / 2)
      (div_nonneg (Finset.sum_nonneg fun l' _ ↦ mul_nonneg (sq_nonneg _) (by norm_num))
        zero_le_two) = NNReal.mk (Ω_s l / 2) (by positivity) := by
    ext; fin_cases l <;> simp [I₂, Matrix.one_apply, Ω_s]
  have hre (l : Fin 2) := by simpa only [I₂, Matrix.one_mulVec, hv_eq l] using (hlaws l).1
  have him (l : Fin 2) := by simpa only [I₂, Matrix.one_mulVec, hv_eq l] using (hlaws l).2.1
  have hre_im (l : Fin 2) := by simpa only [I₂, Matrix.one_mulVec] using (hlaws l).2.2
  have htaps : iIndepFun (fun l (ω : Fin 2 → ℂ) ↦ ω l) P := by
    simpa only [I₂, Matrix.one_mulVec] using transformedTap_iIndepFun_of_const_spread (Ω₀ := 2)
      (by norm_num) (fun _ ↦ rfl) hid0 (U := I₂) (by simp [I₂])
  have hbound := (unconditional_pep_chiani_high_snr_bound (fun ω ↦ ω) d (fun l ↦ (μ l).re)
    (fun l ↦ (μ l).im) Ω_s zero_lt_one (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    hre him hre_im htaps).2
  rw [show {ω : Fin 2 → ℂ | 2 * N_0 ≤ ∑ l : Fin 2, d l * ‖ω l‖ ^ 2}ᶜ =
      {ω : Fin 2 → ℂ | ∑ l : Fin 2, d l * ‖ω l‖ ^ 2 < 2 * N_0} from by ext ω; simp [not_le]]
    at hbound
  exact ⟨TauCeti.Probability.isProbabilityMeasure_properComplexGaussianMeasure μ _,
    zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ by norm_num, hre, him, hre_im, htaps, hbound⟩

/-! ### BER Union Bound and Remark 1: Diversity Order Equal to 1 (`eq. (27)`, `L268-L288`) -/

/-- **BER Union Bound** (`CPSC-RIS.tex`, Section III, eq. `(27)`):
`P_e ≤ (1 / (b * 2^b)) * ∑_X ∑_{X_hat} Pr(X → X_hat) * ξ(X, X_hat)`. -/
noncomputable def berUnionBound {α : Type*} [Fintype α] (b : ℕ)
    (pep : α → α → ℝ) (bitErrors : α → α → ℕ) : ℝ :=
  ((b : ℝ) * (2 : ℝ) ^ b)⁻¹ * ∑ x : α, ∑ x_hat : α, pep x x_hat * (bitErrors x x_hat : ℝ)

theorem berUnionBound_def {α : Type*} [Fintype α] (b : ℕ) (pep : α → α → ℝ)
    (bitErrors : α → α → ℕ) : berUnionBound b pep bitErrors =
      ((b : ℝ) * (2 : ℝ) ^ b)⁻¹ * ∑ x : α, ∑ x_hat : α, pep x x_hat * (bitErrors x x_hat : ℝ) :=
  by rfl

theorem berUnionBound_nonneg {α : Type*} [Fintype α] (b : ℕ) (pep : α → α → ℝ)
    (bitErrors : α → α → ℕ) (hpep : ∀ x x_hat, 0 ≤ pep x x_hat) :
    0 ≤ berUnionBound b pep bitErrors :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun x_hat _ ↦ mul_nonneg (hpep x x_hat) (Nat.cast_nonneg _))

theorem berUnionBound_mono {α : Type*} [Fintype α] (b : ℕ) (pep₁ pep₂ : α → α → ℝ)
    (bitErrors : α → α → ℕ) (hzero : ∀ x : α, bitErrors x x = 0)
    (hpep : ∀ x x_hat, x ≠ x_hat → pep₁ x x_hat ≤ pep₂ x x_hat) :
    berUnionBound b pep₁ bitErrors ≤ berUnionBound b pep₂ bitErrors := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x_hat _ ↦ ?_)
    (inv_nonneg.mpr (by positivity))
  by_cases hxx : x = x_hat
  · subst hxx; simp [hzero x]
  · exact mul_le_mul_of_nonneg_right (hpep x x_hat hxx) (Nat.cast_nonneg _)

/-- **Average BER Union Bound Inequality** (`CPSC-RIS.tex`, Section III, eq. `(27)`):
when `bitErrors x x = 0` and `P.real {ω | detected x ω = x_hat} ≤ pep x x_hat` for `x ≠ x_hat`,
the average BER across all codewords is at most `berUnionBound b pep bitErrors`. -/
theorem average_ber_le_berUnionBound {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (b : ℕ) (detected : α → Ω → α) (hmeas : ∀ x, Measurable (detected x))
    (pep : α → α → ℝ) (bitErrors : α → α → ℕ) (hdiag : ∀ x, bitErrors x x = 0)
    (hpep : ∀ x x_hat, x ≠ x_hat → P.real {ω | detected x ω = x_hat} ≤ pep x x_hat) :
    ((b : ℝ) * (2 : ℝ) ^ b)⁻¹ * ∑ x : α, ∫ ω, (bitErrors x (detected x ω) : ℝ) ∂P ≤
      berUnionBound b pep bitErrors := by
  classical
  rw [berUnionBound_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
  have hpoint : (fun ω : Ω ↦ (bitErrors x (detected x ω) : ℝ)) = fun ω ↦ ∑ x_hat : α,
      (bitErrors x x_hat : ℝ) * ((detected x ⁻¹' {x_hat}).indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω; rw [Finset.sum_eq_single (detected x ω)]
    · simp
    · intro x_hat _ hne; simp [Set.indicator_of_notMem, hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hpoint, integral_finsetSum _ fun x_hat _ ↦ ((integrable_const (1 : ℝ)).indicator
    ((hmeas x) (measurableSet_singleton x_hat))).const_mul _]
  refine Finset.sum_le_sum fun x_hat _ ↦ ?_
  rw [integral_const_mul, integral_indicator ((hmeas x) (measurableSet_singleton x_hat)),
    setIntegral_const, smul_eq_mul, mul_one, mul_comm]
  rcases eq_or_ne x x_hat with rfl | hne
  · simp [hdiag]
  · exact mul_le_mul_of_nonneg_right (hpep x x_hat hne) (Nat.cast_nonneg _)

private lemma one_le_rank_of_ne_zero {m n : Type*} [Fintype n] {B : Matrix m n ℂ} (hB : B ≠ 0) :
    1 ≤ B.rank := by
  obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra h; push Not at h; exact hB (Matrix.ext fun i j ↦ h i j)
  exact ((Matrix.rank_of_det_ne_zero (by simpa using hij)).trans Fintype.card_unit).symm.trans_le
    (Matrix.rank_submatrix_le B (fun _ : Unit ↦ i) (fun _ : Unit ↦ j))

section
open scoped ComplexOrder

/-- **Remark 1 — Rank-1 Error Event Witness** (`CPSC-RIS.tex`, Section III, lines 268–288):
for `Even M`, `2 ≤ M`, `1 ≤ L_s`, the all-`1` and all-`(-1)` `M`-PSK vectors `x` and `x_hat` are
distinct and have active-tap Gram matrix rank `1`. -/
theorem allOnes_allNegOnes_gram_rank_one {N M L_s : ℕ} [NeZero N]
    (hM_even : Even M) (hM_ge : 2 ≤ M) (hLs : 1 ≤ L_s) (ι : Fin L_s ↪ ZMod N) :
    let x : ZMod N → ℂ := fun _ ↦ pskSymbol M 0
    let x_hat : ZMod N → ℂ := fun _ ↦ pskSymbol M (M / 2)
    IsPSKVector M x ∧ IsPSKVector M x_hat ∧ x ≠ x_hat ∧
      (activeTapGram (Matrix.circulant x - Matrix.circulant x_hat) ι).rank = 1 := by
  intro x x_hat
  have hx1 : ∀ n, x n = 1 := fun _ ↦ pskSymbol_zero M
  have hxh_neg1 : ∀ n, x_hat n = -1 := fun _ ↦ by
    dsimp only [x_hat]; obtain ⟨k, hk⟩ := hM_even
    have hM : (M : ℂ) = 2 * (k : ℂ) := by rw [hk]; push_cast; ring
    rw [pskSymbol_def, show M / 2 = k by omega,
      show 2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ) = Real.pi * Complex.I by
        rw [hM]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℂ) ≠ 0)],
      Complex.exp_pi_mul_I]
  let B := activeTapSubmatrix (Matrix.circulant x - Matrix.circulant x_hat) ι
  have hB : B = Matrix.vecMulVec (fun _ : ZMod N ↦ (2 : ℂ)) (fun _ : Fin L_s ↦ (1 : ℂ)) := by
    ext i l; simp [B, activeTapSubmatrix_apply, Matrix.sub_apply, Matrix.circulant_apply,
      Matrix.vecMulVec_apply, hx1, hxh_neg1]; norm_num
  refine ⟨by rw [isPSKVector_def]; exact fun _ ↦ ⟨⟨0, by omega⟩, rfl⟩,
    by rw [isPSKVector_def]; exact fun _ ↦ ⟨⟨M / 2, by omega⟩, rfl⟩, fun heq ↦ by
      have := congr_fun heq 0; rw [hx1 0, hxh_neg1 0] at this; norm_num at this, ?_⟩
  rw [activeTapGram_def, Matrix.rank_conjTranspose_mul_self B]
  exact le_antisymm (hB ▸ Matrix.rank_vecMulVec_le _ _) (one_le_rank_of_ne_zero fun h0 ↦ by
    have h00 : B 0 ⟨0, by omega⟩ = 0 := congr_fun (congr_fun h0 0) ⟨0, by omega⟩
    rw [hB] at h00; simp [Matrix.vecMulVec_apply] at h00)

/-- **Remark 1 — Lower Bound on Active-Tap Gram Matrix Rank** (`CPSC-RIS.tex`, Section III, L268):
for `x ≠ x_hat` and `1 ≤ L_s`, the active-tap Gram matrix has rank at least `1`. -/
theorem distinct_psk_gram_rank_ge_one {N L_s : ℕ} [NeZero N]
    {x x_hat : ZMod N → ℂ} (hne : x ≠ x_hat) (hLs : 1 ≤ L_s) (ι : Fin L_s ↪ ZMod N) :
    1 ≤ (activeTapGram (Matrix.circulant x - Matrix.circulant x_hat) ι).rank := by
  rw [activeTapGram_def, Matrix.rank_conjTranspose_mul_self]
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hne; let l₀ : Fin L_s := ⟨0, by omega⟩
  exact one_le_rank_of_ne_zero fun h0 ↦ hd <| by
    simpa [activeTapSubmatrix_apply, Matrix.sub_apply, Matrix.circulant_apply,
      add_sub_cancel_right, sub_eq_zero] using congr_fun (congr_fun h0 (d + ι l₀)) l₀

end

/-- **Remark 1 — Exact Minimum Diversity Order** (`CPSC-RIS.tex`, Section III, lines 268–288):
for every `Even M`, `2 ≤ M`, and `1 ≤ L_s`, the minimum active-tap Gram matrix rank over distinct
valid `M`-PSK symbol vector pairs equals `1`. -/
theorem min_diversity_order_eq_one {N M L_s : ℕ} [NeZero N]
    (hM_even : Even M) (hM_ge : 2 ≤ M) (hLs : 1 ≤ L_s) (ι : Fin L_s ↪ ZMod N) :
    sInf {r : ℕ | ∃ x x_hat : ZMod N → ℂ,
      IsPSKVector M x ∧ IsPSKVector M x_hat ∧ x ≠ x_hat ∧
        (activeTapGram (Matrix.circulant x - Matrix.circulant x_hat) ι).rank = r} = 1 := by
  obtain ⟨hx, hxh, hne, hrank⟩ := allOnes_allNegOnes_gram_rank_one hM_even hM_ge hLs ι
  have hmem : 1 ∈ {r : ℕ | ∃ x x_hat : ZMod N → ℂ, IsPSKVector M x ∧ IsPSKVector M x_hat ∧
      x ≠ x_hat ∧ (activeTapGram (Matrix.circulant x - Matrix.circulant x_hat) ι).rank = r} :=
    ⟨_, _, hx, hxh, hne, hrank⟩
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ fun _ ⟨_, _, _, _, hxy, hEq⟩ ↦
    hEq ▸ distinct_psk_gram_rank_ge_one hxy hLs ι)

end Papers.arxiv_2201_02053

end
