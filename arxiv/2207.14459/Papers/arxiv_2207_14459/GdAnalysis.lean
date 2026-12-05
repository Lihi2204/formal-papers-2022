module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, and
Xuan-Nam Tran, "Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus
ML receivers", arXiv:2207.14459 (v1, 2022), https://arxiv.org/abs/2207.14459.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.ExponentialMax
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2207_14459.BerFramework
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import PaperLib.Probability.Distributions.NoncentralChiSquared
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# Greedy Detector IEP and True-Channel Gain MGF Analysis for MCIK-OFDM-SC

This module formalizes the probabilistic analysis of the post-combining greedy detector (GD)
under selection combining (SC) and channel state information (CSI) uncertainty from Section III-B
and Appendix B of `arXiv:2207.14459v1`, using standard Lean axioms.

## Main declarations

- Instantaneous GD IEP and phase rotation: `instIepGdTerm`, `instIepGd`, `normSq_exp_neg_I_mul`,
  `normSq_rotated_channel_eq`, `complexGaussianScalarMeasure`,
  `complexGaussianScalarMeasure_rotation`, `complexGaussianScalarMeasure_zero`.
- Conditional noncentral $\chi_2^2(\lambda)$ gain law and MGF: `noncentralGainZ`,
  `scaledNoncentralGainZ`, `noncentralityLambda`, `mgfScaledNoncentralZ`, `mgfCondTrueGain`,
  `hasLaw_scaledNoncentralGainZ`, `mgf_scaledNoncentralGainZ`, `lemma2_mgf_condTrueGain`.
- Unconditional true-channel gain MGF and SC branch independence: `mgfTrueGain`,
  `integral_exponentialMaxMeasure_mgfCondTrueGain`, `integrable_exp_mul_trueGain_of_indepFun`,
  `mgf_trueGain_of_indepFun`, `indepFun_scSelectedBranch_error`.
- Average GD IEP expectation, invariance, high-SNR limit, and non-vacuity:
  `avgIepGd_eq_sum_mgfTrueGain`, `integral_instIepGd_eq_avgIepGd`,
  `integral_instIepGd_channel_eq_avgIepGd`, `mgfTrueGain_one_antenna`,
  `avgIepGd_one_antenna_indep_epsSq`, `tendsto_avgIepGd_atTop_nhds_zero`,
  `exists_gd_channel_witness`.

## Source correspondence

- Section III-B (`MCIK_SC.tex`, lines 452–536): `instIepGd`, phase
  rotation, iterated-expectation MGF, Lemma 2
  (`lemma2_mgf_condTrueGain`), unconditional gain MGF (`mgfTrueGain`,
  `mgf_trueGain_of_indepFun`), average GD IEP
  (`integral_instIepGd_eq_avgIepGd`), $L = 1$ invariance, high-SNR limit.
- Appendix B (`MCIK_SC.tex`, lines 924–948): `noncentralGainZ`, `scaledNoncentralGainZ`,
  `hasLaw_scaledNoncentralGainZ`, `mgf_scaledNoncentralGainZ`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2207_14459

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder NNReal

/-! ### Instantaneous GD IEP and Circularly Symmetric Phase Rotation -/

/-- Individual summand in the instantaneous greedy detector index error probability
for subcarrier gain $\nu$, index $i$, and average active SNR $\bar{\gamma}$. -/
noncomputable def instIepGdTerm (N K i : ℕ) (gammaBar nu : ℝ) : ℝ :=
  ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) / ((i : ℝ) + 1)) *
    Real.exp (-((i : ℝ) * gammaBar * nu / ((i : ℝ) + 1)))
theorem instIepGdTerm_def (N K i : ℕ) (gammaBar nu : ℝ) :
    instIepGdTerm N K i gammaBar nu =
      ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) / ((i : ℝ) + 1)) *
        Real.exp (-((i : ℝ) * gammaBar * nu / ((i : ℝ) + 1))) := by rfl

/-- Instantaneous greedy detector index error probability conditioned on the post-combining
subcarrier channel gains $\nu_\alpha = |h(\alpha)|^2$. -/
noncomputable def instIepGd {N : ℕ} (K : ℕ) (gammaBar : ℝ) (nu : Fin N → ℝ) : ℝ :=
  ((K : ℝ) / (N : ℝ)) *
    ∑ a : Fin N, ∑ i ∈ Finset.Icc 1 (N - K), instIepGdTerm N K i gammaBar (nu a)
theorem instIepGd_def {N : ℕ} (K : ℕ) (gammaBar : ℝ) (nu : Fin N → ℝ) :
    instIepGd K gammaBar nu =
      ((K : ℝ) / (N : ℝ)) *
        ∑ a : Fin N, ∑ i ∈ Finset.Icc 1 (N - K), instIepGdTerm N K i gammaBar (nu a) := by rfl

/-- Multiplying a complex number by $e^{-i\phi}$ preserves its squared modulus. -/
theorem normSq_exp_neg_I_mul (phi : ℝ) (z : ℂ) :
    Complex.normSq (Complex.exp (-(phi : ℂ) * Complex.I) * z) = Complex.normSq z := by
  rw [map_mul, Complex.normSq_eq_norm_sq,
    show -(phi : ℂ) * Complex.I = ((-phi : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]; ring

/-- Factoring $e^{i\phi}$ out of $e^{i\phi}|\hat{h}| + e$ preserves squared magnitude:
$|e^{i\phi}|\hat{h}| + e|^2 = ||\hat{h}| + e^{-i\phi} e|^2$. -/
theorem normSq_rotated_channel_eq (phi hHatAbs : ℝ) (e : ℂ) :
    Complex.normSq (Complex.exp ((phi : ℂ) * Complex.I) * (hHatAbs : ℂ) + e) =
      Complex.normSq ((hHatAbs : ℂ) + Complex.exp (-(phi : ℂ) * Complex.I) * e) := by
  have hfac : Complex.exp ((phi : ℂ) * Complex.I) * (hHatAbs : ℂ) + e =
      Complex.exp ((phi : ℂ) * Complex.I) *
        ((hHatAbs : ℂ) + Complex.exp (-(phi : ℂ) * Complex.I) * e) := by
    rw [mul_add, ← mul_assoc, ← Complex.exp_add,
      show (phi : ℂ) * Complex.I + -(phi : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, one_mul]
  rw [hfac, map_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; ring

/-- Scalar circularly symmetric proper complex Gaussian measure $\mathcal{CN}(0, \epsilon^2)$
defined as the coordinate pushforward of the one-dimensional proper complex Gaussian law. -/
noncomputable def complexGaussianScalarMeasure (epsSq : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    ((epsSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)
theorem complexGaussianScalarMeasure_def (epsSq : ℝ) :
    complexGaussianScalarMeasure epsSq =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((epsSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0) := by rfl

/-- The scalar proper complex Gaussian measure $\mathcal{CN}(0, \epsilon^2)$ is a probability
measure for every $\epsilon^2 \in \mathbb{R}$. -/
instance isProbabilityMeasure_complexGaussianScalarMeasure (epsSq : ℝ) :
    IsProbabilityMeasure (complexGaussianScalarMeasure epsSq) := by
  rw [complexGaussianScalarMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr inferInstance

/-- Circular symmetry of $\mathcal{CN}(0, \epsilon^2)$: multiplying by $e^{-i\phi}$ preserves
`complexGaussianScalarMeasure epsSq`. -/
theorem complexGaussianScalarMeasure_rotation (epsSq phi : ℝ) :
    (complexGaussianScalarMeasure epsSq).map
        (fun e : ℂ ↦ Complex.exp (-(phi : ℂ) * Complex.I) * e) =
      complexGaussianScalarMeasure epsSq := by
  let u : ℂ := Complex.exp (-(phi : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [show -(phi : ℂ) * Complex.I = ((-phi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcomp : (fun e : ℂ ↦ u * e) ∘ (fun z : Fin 1 → ℂ ↦ z 0) =
      (fun z : Fin 1 → ℂ ↦ z 0) ∘ (fun z : Fin 1 → ℂ ↦ u • z) := by
    funext z; simp [smul_eq_mul]
  change (complexGaussianScalarMeasure epsSq).map (fun e : ℂ ↦ u * e) = _
  rw [complexGaussianScalarMeasure_def,
    Measure.map_map (measurable_const_mul u) (measurable_pi_apply (0 : Fin 1)), hcomp,
    ← Measure.map_map (measurable_pi_apply (0 : Fin 1)) (measurable_const_smul u),
    properComplexGaussianMeasure_centered_rotation _ hu]

/-- At zero variance ($\epsilon^2 = 0$), `complexGaussianScalarMeasure 0` is `Measure.dirac 0`. -/
theorem complexGaussianScalarMeasure_zero :
    complexGaussianScalarMeasure 0 = Measure.dirac 0 := by
  rw [complexGaussianScalarMeasure_def]; simp [properComplexGaussianMeasure_zero, Measure.map_dirac]

/-! ### Conditional Gain Noncentral Chi-Squared Law and MGF -/

/-- Squared magnitude $Z = (b + c)^2 + d^2$ of $b + (c + i d)$ for real $b, c, d$. -/
def noncentralGainZ (b c d : ℝ) : ℝ := (b + c) ^ 2 + d ^ 2
theorem noncentralGainZ_def (b c d : ℝ) : noncentralGainZ b c d = (b + c) ^ 2 + d ^ 2 := by rfl

/-- Scaled squared magnitude $Z' = 2 Z / \epsilon^2$ normalized to a noncentral chi-squared
variable with two degrees of freedom. -/
noncomputable def scaledNoncentralGainZ (eps b c d : ℝ) : ℝ := 2 * noncentralGainZ b c d / eps ^ 2
theorem scaledNoncentralGainZ_def (eps b c d : ℝ) :
    scaledNoncentralGainZ eps b c d = 2 * noncentralGainZ b c d / eps ^ 2 := by rfl

/-- Noncentrality parameter $\lambda = 2 b^2 / \epsilon^2$ of the scaled conditional gain. -/
noncomputable def noncentralityLambda (eps b : ℝ) : ℝ := 2 * b ^ 2 / eps ^ 2
theorem noncentralityLambda_def (eps b : ℝ) :
    noncentralityLambda eps b = 2 * b ^ 2 / eps ^ 2 := by rfl

/-- Closed-form MGF $\mathcal{M}_{Z'}(t) = \exp((2 b^2 t / \epsilon^2) / (1 - 2t)) / (1 - 2t)$ of
the scaled noncentral chi-squared gain $Z'$. -/
noncomputable def mgfScaledNoncentralZ (eps b t : ℝ) : ℝ :=
  Real.exp ((2 * b ^ 2 * t / eps ^ 2) / (1 - 2 * t)) / (1 - 2 * t)
theorem mgfScaledNoncentralZ_def (eps b t : ℝ) :
    mgfScaledNoncentralZ eps b t =
      Real.exp ((2 * b ^ 2 * t / eps ^ 2) / (1 - 2 * t)) / (1 - 2 * t) := by rfl

/-- Expresses `mgfScaledNoncentralZ` in terms of `noncentralityLambda`. -/
theorem mgfScaledNoncentralZ_eq_noncentralityLambda (eps b t : ℝ) :
    mgfScaledNoncentralZ eps b t =
      Real.exp (noncentralityLambda eps b * t / (1 - 2 * t)) / (1 - 2 * t) := by
  rw [mgfScaledNoncentralZ_def, noncentralityLambda_def]; congr 2; ring

/-- Conditional MGF $\mathcal{M}_{|h_0 + e|^2}(t) = \exp(\hat{\nu} t / (1 - \epsilon^2 t)) /
(1 - \epsilon^2 t)$ of the true channel gain given estimated gain $\hat{\nu} = |h_0|^2$. -/
noncomputable def mgfCondTrueGain (nuHat epsSq t : ℝ) : ℝ :=
  Real.exp (nuHat * t / (1 - epsSq * t)) / (1 - epsSq * t)
theorem mgfCondTrueGain_def (nuHat epsSq t : ℝ) :
    mgfCondTrueGain nuHat epsSq t =
      Real.exp (nuHat * t / (1 - epsSq * t)) / (1 - epsSq * t) := by rfl

/-- Expanding $|b + z|^2$ in real and imaginary parts gives `noncentralGainZ b z.re z.im`. -/
theorem normSq_add_complex_eq_noncentralGainZ (b : ℝ) (z : ℂ) :
    Complex.normSq ((b : ℂ) + z) = noncentralGainZ b z.re z.im := by
  rw [noncentralGainZ_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]; ring

/-- The scaled conditional gain decomposes as $[\sqrt{2}(b + c)/\epsilon]^2 +
(\sqrt{2} d / \epsilon)^2$. -/
theorem scaledNoncentralGainZ_eq_sum_sq (eps b c d : ℝ) :
    scaledNoncentralGainZ eps b c d =
      (Real.sqrt 2 * (b + c) / eps) ^ 2 + (Real.sqrt 2 * d / eps) ^ 2 := by
  rw [scaledNoncentralGainZ_def, noncentralGainZ_def, div_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Rescaling $t \mapsto \epsilon^2 t / 2$ turns `mgfScaledNoncentralZ` into `mgfCondTrueGain`. -/
theorem mgfScaledNoncentralZ_half_eps_sq {eps : ℝ} (heps : eps ≠ 0) (b t : ℝ) :
    mgfScaledNoncentralZ eps b (eps ^ 2 * t / 2) = mgfCondTrueGain (b ^ 2) (eps ^ 2) t := by
  rw [mgfScaledNoncentralZ_def, mgfCondTrueGain_def]
  have hepsSq : eps ^ 2 ≠ 0 := pow_ne_zero 2 heps
  rw [show 1 - 2 * (eps ^ 2 * t / 2) = 1 - eps ^ 2 * t by ring,
    show 2 * b ^ 2 * (eps ^ 2 * t / 2) / eps ^ 2 = b ^ 2 * t by field_simp [hepsSq]]

private lemma normSq_noncentrality_nonneg (h0 : ℂ) (eps : ℝ) :
    0 ≤ 2 * Complex.normSq h0 / eps ^ 2 :=
  div_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg h0)) (sq_nonneg eps)

private lemma map_add_complexGaussianScalarMeasure (h0 : ℂ) {eps : ℝ} (heps : 0 < eps) :
    (complexGaussianScalarMeasure (eps ^ 2)).map (fun e : ℂ ↦ Complex.normSq (h0 + e)) =
      (noncentralChiSquaredMeasure 2
        (NNReal.mk (2 * Complex.normSq h0 / eps ^ 2) (normSq_noncentrality_nonneg h0 eps))).map
        ((eps ^ 2 / 2) * ·) := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := ((eps ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hC : C.PosSemidef := by
    rw [show C = Matrix.diagonal (fun _ : Fin 1 ↦ ((eps ^ 2 : ℝ) : ℂ)) by
      ext i j; fin_cases i; fin_cases j; simp [C], Matrix.posSemidef_diagonal_iff]
    exact fun _ ↦ Complex.le_def.mpr
      ⟨by rw [Complex.ofReal_re]; exact sq_nonneg eps, by rw [Complex.zero_im, Complex.ofReal_im]⟩
  have hshift := map_affine_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC
    (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ h0)
  simp only [Matrix.one_mulVec, zero_add, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one] at hshift
  have hiso := ProbabilityTheory.map_sum_norm_sq_properComplexGaussianMeasure_isotropic
    (fun _ : Fin 1 ↦ h0) heps
  have hC_eq : C = ((eps : ℂ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; simp [C, Complex.real_smul]
  have hcomp : (fun e : ℂ ↦ Complex.normSq (h0 + e)) ∘ (fun z : Fin 1 → ℂ ↦ z 0) =
      (fun z : Fin 1 → ℂ ↦ ∑ i : Fin 1, ‖z i‖ ^ 2) ∘
        (fun z : Fin 1 → ℂ ↦ z + fun _ : Fin 1 ↦ h0) := by
    funext z; simp [Complex.sq_norm, add_comm]
  rw [complexGaussianScalarMeasure_def,
    Measure.map_map (by fun_prop : Measurable (fun e : ℂ ↦ Complex.normSq (h0 + e)))
      (measurable_pi_apply (0 : Fin 1)), hcomp,
    ← Measure.map_map (by fun_prop : Measurable (fun z : Fin 1 → ℂ ↦ ∑ i : Fin 1, ‖z i‖ ^ 2))
      (by fun_prop : Measurable (fun z : Fin 1 → ℂ ↦ z + fun _ : Fin 1 ↦ h0))]
  change ((properComplexGaussianMeasure 0 C).map (fun z : Fin 1 → ℂ ↦ z + fun _ ↦ h0)).map
      (fun z ↦ ∑ i : Fin 1, ‖z i‖ ^ 2) = _
  rw [hshift, hC_eq, hiso]
  congr 1
  rw [show (2 * Fintype.card (Fin 1) : ℝ) = (2 : ℝ) by norm_num,
    show (⟨2 * (∑ _i : Fin 1, ‖h0‖ ^ 2) / eps ^ 2, by positivity⟩ : ℝ≥0) =
      NNReal.mk (2 * Complex.normSq h0 / eps ^ 2) (normSq_noncentrality_nonneg h0 eps) by
      ext; simp [Complex.sq_norm]]

private lemma hasLaw_normSq_add_complexGaussian_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {eps : ℝ} (heps : 0 < eps) (h0 : ℂ) {e : Ω → ℂ}
    (he : HasLaw e (complexGaussianScalarMeasure (eps ^ 2)) P) :
    HasLaw (fun ω ↦ Complex.normSq (h0 + e ω))
      ((noncentralChiSquaredMeasure 2
        (NNReal.mk (2 * Complex.normSq h0 / eps ^ 2) (normSq_noncentrality_nonneg h0 eps))).map
        ((eps ^ 2 / 2) * ·)) P :=
  (⟨by fun_prop, map_add_complexGaussianScalarMeasure h0 heps⟩ :
    HasLaw (fun z : ℂ ↦ Complex.normSq (h0 + z)) _ (complexGaussianScalarMeasure (eps ^ 2))).comp he

/-- For $\epsilon > 0$ and $\tilde{e} \sim \mathcal{CN}(0, \epsilon^2)$, the scaled conditional
gain $Z' = 2((b + \mathrm{Re}\,\tilde{e})^2 + (\mathrm{Im}\,\tilde{e})^2) / \epsilon^2$
follows the noncentral chi-squared law with $2$ degrees of freedom and noncentrality
$\lambda = 2 b^2 / \epsilon^2$. -/
theorem hasLaw_scaledNoncentralGainZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : ℝ} (heps : 0 < eps) (b : ℝ) {eTilde : Ω → ℂ}
    (he : HasLaw eTilde (complexGaussianScalarMeasure (eps ^ 2)) P) :
    HasLaw (fun ω ↦ scaledNoncentralGainZ eps b (eTilde ω).re (eTilde ω).im)
      (noncentralChiSquaredMeasure 2 ⟨2 * b ^ 2 / eps ^ 2, by positivity⟩) P := by
  have hepsSq : eps ^ 2 ≠ 0 := pow_ne_zero 2 heps.ne'
  rw [show (fun ω ↦ scaledNoncentralGainZ eps b (eTilde ω).re (eTilde ω).im) =
      (fun x : ℝ ↦ (2 / eps ^ 2) * x) ∘ (fun ω ↦ Complex.normSq ((b : ℂ) + eTilde ω)) by
    funext ω; simp [scaledNoncentralGainZ_def, normSq_add_complex_eq_noncentralGainZ]; ring]
  refine (⟨by fun_prop, ?_⟩ : HasLaw (fun x : ℝ ↦ (2 / eps ^ 2) * x) _ _).comp
    (hasLaw_normSq_add_complexGaussian_pos heps (b : ℂ) he)
  rw [Measure.map_map (measurable_const_mul _) (measurable_const_mul _),
    show (fun x : ℝ ↦ (2 / eps ^ 2) * x) ∘ (fun x : ℝ ↦ (eps ^ 2 / 2) * x) = id by
      funext x; simp only [Function.comp_apply, id_eq]; field_simp [hepsSq], Measure.map_id]
  congr 1; apply NNReal.eq; simp [Complex.normSq_ofReal, sq]; rfl

/-- For $\epsilon > 0$, $\tilde{e} \sim \mathcal{CN}(0, \epsilon^2)$, and $t < 1 / 2$, the MGF of
the scaled conditional gain $Z'$ equals `mgfScaledNoncentralZ eps b t`. -/
theorem mgf_scaledNoncentralGainZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : ℝ} (heps : 0 < eps) (b : ℝ) {t : ℝ} (ht : t < 1 / 2) {eTilde : Ω → ℂ}
    (he : HasLaw eTilde (complexGaussianScalarMeasure (eps ^ 2)) P) :
    mgf (fun ω ↦ scaledNoncentralGainZ eps b (eTilde ω).re (eTilde ω).im) P t =
      mgfScaledNoncentralZ eps b t := by
  let l : ℝ≥0 := ⟨2 * b ^ 2 / eps ^ 2, by positivity⟩
  have hlaw : HasLaw (fun ω ↦ scaledNoncentralGainZ eps b (eTilde ω).re (eTilde ω).im)
      (noncentralChiSquaredMeasure 2 l) P := hasLaw_scaledNoncentralGainZ heps b he
  rw [← mgf_id_map hlaw.aemeasurable, hlaw.map_eq,
    mgf_id_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2) l (by linarith),
    mgfScaledNoncentralZ_def,
    show (1 - 2 * t) ^ (-(2 / 2 : ℝ)) = (1 - 2 * t)⁻¹ by norm_num [Real.rpow_neg_one],
    div_eq_mul_inv, mul_comm]
  congr 2
  change (2 * b ^ 2 / eps ^ 2) * t / (1 - 2 * t) = (2 * b ^ 2 * t / eps ^ 2) / (1 - 2 * t); ring

/-- Exponential integrability of $t |h_0 + e|^2$ for $e \sim \mathcal{CN}(0, \epsilon^2)$
whenever $\epsilon^2 \ge 0$ and $\epsilon^2 t < 1$. -/
theorem integrable_exp_mul_normSq_add_complexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {epsSq t : ℝ} (heps0 : 0 ≤ epsSq) (ht : epsSq * t < 1) (h0 : ℂ)
    {e : Ω → ℂ} (he : HasLaw e (complexGaussianScalarMeasure epsSq) P) :
    Integrable (fun ω ↦ Real.exp (t * Complex.normSq (h0 + e ω))) P := by
  have : IsProbabilityMeasure P := he.isProbabilityMeasure
  rcases heps0.eq_or_lt with rfl | hpos
  · rw [complexGaussianScalarMeasure_zero] at he
    refine (integrable_const (Real.exp (t * Complex.normSq h0))).congr ?_
    filter_upwards [he.ae_eq_of_dirac] with ω hω; simp [hω]
  · let eps : ℝ := Real.sqrt epsSq
    have heps : 0 < eps := Real.sqrt_pos.mpr hpos
    rw [← Real.sq_sqrt hpos.le] at he ht
    let l : ℝ≥0 := NNReal.mk (2 * Complex.normSq h0 / eps ^ 2) (normSq_noncentrality_nonneg h0 eps)
    have hint_nc := integrable_exp_mul_noncentralChiSquaredMeasure (k := 2) l
      (by linarith : t * (eps ^ 2 / 2) < 2⁻¹)
    refine (hasLaw_normSq_add_complexGaussian_pos heps h0 he).integrable_comp
      (f := fun y : ℝ ↦ Real.exp (t * y)) ?_
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    convert hint_nc using 1; funext x; simp [Function.comp_apply, mul_assoc]

/-- Conditional MGF of $|h_0 + e|^2$ for $e \sim \mathcal{CN}(0, \epsilon^2)$: whenever
$\epsilon^2 \ge 0$ and $\epsilon^2 t < 1$, the MGF equals `mgfCondTrueGain (Complex.normSq h0)
epsSq t`. -/
theorem lemma2_mgf_condTrueGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {epsSq t : ℝ} (heps0 : 0 ≤ epsSq) (ht : epsSq * t < 1) (h0 : ℂ) {e : Ω → ℂ}
    (he : HasLaw e (complexGaussianScalarMeasure epsSq) P) :
    mgf (fun ω ↦ Complex.normSq (h0 + e ω)) P t = mgfCondTrueGain (Complex.normSq h0) epsSq t := by
  have : IsProbabilityMeasure P := he.isProbabilityMeasure
  rcases heps0.eq_or_lt with rfl | hpos
  · rw [complexGaussianScalarMeasure_zero] at he
    rw [mgf_congr (by filter_upwards [he.ae_eq_of_dirac] with ω hω; simp [hω] :
        (fun ω ↦ Complex.normSq (h0 + e ω)) =ᵐ[P] fun _ ↦ Complex.normSq h0),
      mgf_const, mgfCondTrueGain_def]; simp [mul_comm]
  · let eps : ℝ := Real.sqrt epsSq
    have heps : 0 < eps := Real.sqrt_pos.mpr hpos
    rw [← Real.sq_sqrt hpos.le] at he ht ⊢
    let l : ℝ≥0 := NNReal.mk (2 * Complex.normSq h0 / eps ^ 2) (normSq_noncentrality_nonneg h0 eps)
    have hlaw_norm := hasLaw_normSq_add_complexGaussian_pos heps h0 he
    rw [← mgf_id_map hlaw_norm.aemeasurable, hlaw_norm.map_eq, mgf_map (by fun_prop) (by fun_prop)]
    change mgf (fun x : ℝ ↦ (eps ^ 2 / 2) * x) (noncentralChiSquaredMeasure 2 l) t = _
    rw [mgf_const_mul]
    change mgf id (noncentralChiSquaredMeasure 2 l) ((eps ^ 2 / 2) * t) = _
    rw [mgf_id_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2) l (by linarith),
      mgfCondTrueGain_def, show 1 - 2 * ((eps ^ 2 / 2) * t) = 1 - eps ^ 2 * t by ring,
      show (1 - eps ^ 2 * t) ^ (-(2 / 2 : ℝ)) = (1 - eps ^ 2 * t)⁻¹ by
        norm_num [Real.rpow_neg_one], div_eq_mul_inv, mul_comm]
    congr 2
    have hepsSq0 : eps ^ 2 ≠ 0 := pow_ne_zero 2 heps.ne'
    have harg : (2 * Complex.normSq h0 / eps ^ 2) * ((eps ^ 2 / 2) * t) / (1 - eps ^ 2 * t) =
        Complex.normSq h0 * t / (1 - eps ^ 2 * t) := by field_simp [hepsSq0]
    exact harg

/-- Specialization of `lemma2_mgf_condTrueGain` to a real baseline amplitude $b = |\hat{h}|$. -/
theorem lemma2_mgf_condTrueGain_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {epsSq t : ℝ} (heps0 : 0 ≤ epsSq) (ht : epsSq * t < 1) (b : ℝ) {e : Ω → ℂ}
    (he : HasLaw e (complexGaussianScalarMeasure epsSq) P) :
    mgf (fun ω ↦ Complex.normSq ((b : ℂ) + e ω)) P t = mgfCondTrueGain (b ^ 2) epsSq t := by
  simpa [Complex.normSq_ofReal, sq] using lemma2_mgf_condTrueGain heps0 ht (b : ℂ) he

/-! ### Unconditional True-Channel Gain MGF under Selection Combining -/

/-- Closed-form unconditional MGF $\mathcal{M}_\nu(t)$ of the SC-selected true channel gain
$\nu = |h|^2$ with $L$ receive antennas and CSI error variance $\epsilon^2$. -/
noncomputable def mgfTrueGain (L : ℕ) (epsSq t : ℝ) : ℝ :=
  (Nat.factorial L : ℝ) /
    ((1 - epsSq * t) * ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - (1 - epsSq) * t / (1 - epsSq * t)))
theorem mgfTrueGain_def (L : ℕ) (epsSq t : ℝ) :
    mgfTrueGain L epsSq t = (Nat.factorial L : ℝ) /
      ((1 - epsSq * t) * ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - (1 - epsSq) * t / (1 - epsSq * t))) := by
  rfl

/-- Factors `mgfTrueGain` as $(1 - \epsilon^2 t)^{-1}$ times the MGF of the SC-selected
estimated channel gain evaluated at $t / (1 - \epsilon^2 t)$. -/
theorem mgfTrueGain_eq_div_mul_mgfEstGain (L : ℕ) (epsSq t : ℝ) :
    mgfTrueGain L epsSq t = (1 / (1 - epsSq * t)) * ((Nat.factorial L : ℝ) /
      ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - (1 - epsSq) * (t / (1 - epsSq * t)))) := by
  rw [mgfTrueGain_def, div_mul_div_comm, one_mul]
  congr 2; refine Finset.prod_congr rfl fun l _ ↦ ?_; rw [mul_div_assoc]

private lemma mgfCondTrueGain_eq_const_mul_exp (epsSq t : ℝ) :
    (fun x : ℝ ↦ mgfCondTrueGain x epsSq t) =
      fun x : ℝ ↦ (1 - epsSq * t)⁻¹ * Real.exp ((t / (1 - epsSq * t)) * x) := by
  funext x; rw [mgfCondTrueGain_def, div_eq_mul_inv, mul_comm]; congr 2; ring

/-- Integrating `mgfCondTrueGain x epsSq t` against `exponentialMaxMeasure L (1 / (1 - epsSq))`
yields `mgfTrueGain L epsSq t`. -/
theorem integral_exponentialMaxMeasure_mgfCondTrueGain {L : ℕ} (hL : 1 ≤ L)
    {epsSq t : ℝ} (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (ht : t < 1) :
    ∫ x, mgfCondTrueGain x epsSq t ∂(exponentialMaxMeasure L (1 / (1 - epsSq))) =
      mgfTrueGain L epsSq t := by
  have h1e : 0 < 1 - epsSq := sub_pos.mpr heps1
  have hr : 0 < 1 / (1 - epsSq) := one_div_pos.mpr h1e
  have hs : t / (1 - epsSq * t) < 1 / (1 - epsSq) := by
    rw [div_lt_div_iff₀ (by nlinarith) h1e]; nlinarith
  rw [mgfCondTrueGain_eq_const_mul_exp, integral_const_mul]
  change (1 - epsSq * t)⁻¹ *
      mgf id (exponentialMaxMeasure L (1 / (1 - epsSq))) (t / (1 - epsSq * t)) = _
  rw [mgf_id_exponentialMaxMeasure hL hr hs, mgfTrueGain_eq_div_mul_mgfEstGain,
    one_div (1 - epsSq * t), one_div (1 - epsSq)]
  congr 2; refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [div_inv_eq_mul, mul_comm (t / (1 - epsSq * t))]

/-- Density-integral form of `integral_exponentialMaxMeasure_mgfCondTrueGain` on $(0, \infty)$. -/
theorem setIntegral_Ioi_exponentialMaxPDFReal_mgfCondTrueGain {L : ℕ} (hL : 1 ≤ L)
    {epsSq t : ℝ} (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (ht : t < 1) :
    ∫ x in Set.Ioi (0 : ℝ),
        exponentialMaxPDFReal L (1 / (1 - epsSq)) x * mgfCondTrueGain x epsSq t =
      mgfTrueGain L epsSq t := by
  rw [← integral_exponentialMaxMeasure_eq_Ioi (one_div_pos.mpr (sub_pos.mpr heps1)),
    integral_exponentialMaxMeasure_mgfCondTrueGain hL heps0 heps1 ht]

/-- Exponential integrability of the true post-combining channel gain $t |h(\alpha)|^2$ when
$\hat{h}$ and $e$ are independent with $|\hat{h}|^2 \sim \mathrm{ExpMax}(L, (1 - \epsilon^2)^{-1})$
and $e \sim \mathcal{CN}(0, \epsilon^2)$. -/
theorem integrable_exp_mul_trueGain_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {epsSq t : ℝ} (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (ht : t < 1)
    {hHat e : Ω → ℂ} (hindep : IndepFun hHat e P) (hhHatMeas : AEMeasurable hHat P)
    (hhHatLaw : HasLaw (fun ω ↦ Complex.normSq (hHat ω))
      (exponentialMaxMeasure L (1 / (1 - epsSq))) P)
    (heLaw : HasLaw e (complexGaussianScalarMeasure epsSq) P) :
    Integrable (fun ω ↦ Real.exp (t * Complex.normSq (hHat ω + e ω))) P := by
  have : IsProbabilityMeasure P := heLaw.isProbabilityMeasure
  let μh : Measure ℂ := P.map hHat; let μe : Measure ℂ := complexGaussianScalarMeasure epsSq
  have : IsProbabilityMeasure μh := (Measure.isProbabilityMeasure_map_iff hhHatMeas).mpr ‹_›
  have hpairLaw : HasLaw (fun ω ↦ (hHat ω, e ω)) (μh.prod μe) P :=
    (indepFun_iff_hasLaw_prodMk_prod ⟨hhHatMeas, rfl⟩ heLaw).mp hindep
  let f : ℂ × ℂ → ℝ := fun p ↦ Real.exp (t * Complex.normSq (p.1 + p.2))
  have h1e : 0 < 1 - epsSq := sub_pos.mpr heps1
  have hr : 0 < 1 / (1 - epsSq) := one_div_pos.mpr h1e
  have heps_t : epsSq * t < 1 := by nlinarith
  have hs : t / (1 - epsSq * t) < 1 / (1 - epsSq) := by
    rw [div_lt_div_iff₀ (by linarith) h1e]; nlinarith
  refine hpairLaw.integrable_comp (f := f) ?_
  rw [integrable_prod_iff (by fun_prop : Continuous f).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun h0 ↦
    integrable_exp_mul_normSq_add_complexGaussian heps0 heps_t h0
      ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
  rw [show (fun h0 : ℂ ↦ ∫ e0, ‖f (h0, e0)‖ ∂μe) =
      fun h0 : ℂ ↦ mgfCondTrueGain (Complex.normSq h0) epsSq t from funext fun h0 ↦ by
    simp_rw [f, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact lemma2_mgf_condTrueGain heps0 heps_t h0 ⟨aemeasurable_id, Measure.map_id⟩]
  have hμh_norm : μh.map Complex.normSq = exponentialMaxMeasure L (1 / (1 - epsSq)) := by
    dsimp [μh]; rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hhHatMeas]
    exact hhHatLaw.map_eq
  have hint_exp : Integrable (fun x : ℝ ↦ mgfCondTrueGain x epsSq t)
      (exponentialMaxMeasure L (1 / (1 - epsSq))) := by
    rw [mgfCondTrueGain_eq_const_mul_exp]
    exact (integrable_exp_mul_exponentialMaxMeasure hr hs).const_mul _
  rwa [← hμh_norm, integrable_map_measure (by fun_prop) (by fun_prop)] at hint_exp

/-- Full probabilistic iterated-expectation theorem for the SC-selected true channel gain:
whenever $\hat{h}$ and $e$ are independent with $|\hat{h}|^2 \sim \mathrm{ExpMax}(L,
(1 - \epsilon^2)^{-1})$ and $e \sim \mathcal{CN}(0, \epsilon^2)$, the MGF of $|\hat{h} + e|^2$
equals `mgfTrueGain L epsSq t` for every $t < 1$. -/
theorem mgf_trueGain_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {epsSq t : ℝ} (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (ht : t < 1)
    {hHat e : Ω → ℂ} (hindep : IndepFun hHat e P) (hhHatMeas : AEMeasurable hHat P)
    (hhHatLaw : HasLaw (fun ω ↦ Complex.normSq (hHat ω))
      (exponentialMaxMeasure L (1 / (1 - epsSq))) P)
    (heLaw : HasLaw e (complexGaussianScalarMeasure epsSq) P) :
    mgf (fun ω ↦ Complex.normSq (hHat ω + e ω)) P t = mgfTrueGain L epsSq t := by
  have : IsProbabilityMeasure P := heLaw.isProbabilityMeasure
  let μh : Measure ℂ := P.map hHat; let μe : Measure ℂ := complexGaussianScalarMeasure epsSq
  have : IsProbabilityMeasure μh := (Measure.isProbabilityMeasure_map_iff hhHatMeas).mpr ‹_›
  have hpairLaw : HasLaw (fun ω ↦ (hHat ω, e ω)) (μh.prod μe) P :=
    (indepFun_iff_hasLaw_prodMk_prod ⟨hhHatMeas, rfl⟩ heLaw).mp hindep
  let f : ℂ × ℂ → ℝ := fun p ↦ Real.exp (t * Complex.normSq (p.1 + p.2))
  have hf_cont : Continuous f := by fun_prop
  have hf_prod : Integrable f (μh.prod μe) := by
    rw [← hpairLaw.map_eq,
      integrable_map_measure hf_cont.aestronglyMeasurable hpairLaw.aemeasurable]
    exact integrable_exp_mul_trueGain_of_indepFun heps0 heps1 ht hindep hhHatMeas hhHatLaw heLaw
  rw [show mgf (fun ω ↦ Complex.normSq (hHat ω + e ω)) P t = ∫ p, f p ∂(μh.prod μe) from
      hpairLaw.integral_comp hf_cont.aestronglyMeasurable,
    integral_prod f hf_prod,
    show (fun h0 : ℂ ↦ ∫ e0, f (h0, e0) ∂μe) =
      fun h0 : ℂ ↦ mgfCondTrueGain (Complex.normSq h0) epsSq t from funext fun h0 ↦
      lemma2_mgf_condTrueGain heps0 (by nlinarith) h0 ⟨aemeasurable_id, Measure.map_id⟩]
  have hnorm_law : HasLaw Complex.normSq (exponentialMaxMeasure L (1 / (1 - epsSq))) μh :=
    ⟨by fun_prop, by
      dsimp [μh]; rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hhHatMeas]
      exact hhHatLaw.map_eq⟩
  have hg_cont : Continuous (fun x : ℝ ↦ mgfCondTrueGain x epsSq t) := by
    rw [mgfCondTrueGain_eq_const_mul_exp]; fun_prop
  change ∫ h0, ((fun x : ℝ ↦ mgfCondTrueGain x epsSq t) ∘ Complex.normSq) h0 ∂μh = _
  rw [hnorm_law.integral_comp hg_cont.aestronglyMeasurable,
    integral_exponentialMaxMeasure_mgfCondTrueGain hL heps0 heps1 ht]

private lemma measurable_firstMaxBranch {L : ℕ} [NeZero L] :
    ∃ g : (Fin L → ℂ) → Fin L, Measurable g ∧
      ∀ h : Fin L → ℂ, ∀ l : Fin L, Complex.normSq (h l) ≤ Complex.normSq (h (g h)) := by
  classical
  let P : (Fin L → ℂ) → Fin L → Prop := fun h l ↦
    ∀ l' : Fin L, Complex.normSq (h l') ≤ Complex.normSq (h l)
  have hne : ∀ h : Fin L → ℂ, (Finset.univ.filter (P h)).Nonempty := fun h ↦ by
    obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ
      (fun l : Fin L ↦ Complex.normSq (h l)) Finset.univ_nonempty
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, fun l' ↦ hl l' (Finset.mem_univ l')⟩⟩
  let g : (Fin L → ℂ) → Fin L := fun h ↦ (Finset.univ.filter (P h)).min' (hne h)
  have hPmeas : ∀ l : Fin L, MeasurableSet {h : Fin L → ℂ | P h l} := fun l ↦ by
    rw [show {h : Fin L → ℂ | P h l} =
      ⋂ l' : Fin L, {h : Fin L → ℂ | Complex.normSq (h l') ≤ Complex.normSq (h l)} by
      ext h; simp [P]]
    exact MeasurableSet.iInter fun l' ↦ measurableSet_le (by fun_prop) (by fun_prop)
  refine ⟨g, fun s _ ↦ ?_, fun h ↦ (Finset.mem_filter.mp (Finset.min'_mem _ (hne h))).2⟩
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun l₀ _ ↦ ?_
  rw [show g ⁻¹' {l₀} =
      {h : Fin L → ℂ | P h l₀} ∩ ⋂ l' ∈ {l : Fin L | l < l₀}, ({h : Fin L → ℂ | P h l'}ᶜ) by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_compl_iff, g, Finset.min'_eq_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun l' hl' hP ↦ not_le_of_gt hl' (h2 l' hP)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun l' hP ↦ le_of_not_gt fun hlt ↦ h2 l' hlt hP⟩⟩]
  exact (hPmeas l₀).inter (MeasurableSet.biInter (Set.to_countable _) fun l' _ ↦ (hPmeas l').compl)

/-- If the $L$-branch estimation error vector $e$ is independent of the $L$-branch channel
estimate vector $\hat{h}$ with identical marginals $\mathcal{CN}(0, \epsilon^2)$ and almost
surely no branch ties, then the SC-selected branch error $e_{l^*}(\omega)$ has law
$\mathcal{CN}(0, \epsilon^2)$ and is independent of $\hat{h}$. -/
theorem indepFun_scSelectedBranch_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} [NeZero L] {epsSq : ℝ} {hHat e : Fin L → Ω → ℂ}
    (hhMeas : AEMeasurable (fun ω l ↦ hHat l ω) P)
    (heMeas : AEMeasurable (fun ω l ↦ e l ω) P)
    (hindep : IndepFun (fun ω l ↦ hHat l ω) (fun ω l ↦ e l ω) P)
    (heLaw : ∀ l : Fin L, HasLaw (e l) (complexGaussianScalarMeasure epsSq) P)
    (hnotie : ∀ l₁ l₂ : Fin L, l₁ ≠ l₂ →
      P {ω | Complex.normSq (hHat l₁ ω) = Complex.normSq (hHat l₂ ω)} = 0) :
    HasLaw (fun ω ↦ e (scSelectedBranch (fun l (_ : Fin 1) ↦ hHat l ω) 0) ω)
        (complexGaussianScalarMeasure epsSq) P ∧
      IndepFun (fun ω l ↦ hHat l ω)
        (fun ω ↦ e (scSelectedBranch (fun l (_ : Fin 1) ↦ hHat l ω) 0) ω) P := by
  have : IsProbabilityMeasure P := (heLaw 0).isProbabilityMeasure
  obtain ⟨g, hgMeas, hgMax⟩ := measurable_firstMaxBranch (L := L)
  let H : Ω → Fin L → ℂ := fun ω l ↦ hHat l ω; let E : Ω → Fin L → ℂ := fun ω l ↦ e l ω
  let μH : Measure (Fin L → ℂ) := P.map H; let μE : Measure (Fin L → ℂ) := P.map E
  let μ : Measure ℂ := complexGaussianScalarMeasure epsSq
  have : IsProbabilityMeasure μH := (Measure.isProbabilityMeasure_map_iff hhMeas).mpr ‹_›
  have : IsProbabilityMeasure μE := (Measure.isProbabilityMeasure_map_iff heMeas).mpr ‹_›
  have hpairLaw : HasLaw (fun ω ↦ (H ω, E ω)) (μH.prod μE) P :=
    (indepFun_iff_hasLaw_prodMk_prod ⟨hhMeas, rfl⟩ ⟨heMeas, rfl⟩).mp hindep
  have hsel_ae :
      (fun ω ↦ scSelectedBranch (fun l (_ : Fin 1) ↦ hHat l ω) 0) =ᵐ[P] fun ω ↦ g (H ω) := by
    have hnt : ∀ᵐ ω ∂P, ∀ l₁ l₂ : Fin L, l₁ ≠ l₂ →
        Complex.normSq (hHat l₁ ω) ≠ Complex.normSq (hHat l₂ ω) := by
      rw [ae_all_iff]; intro l₁; rw [ae_all_iff]; intro l₂
      by_cases h12 : l₁ = l₂
      · exact Filter.Eventually.of_forall fun _ hne ↦ absurd h12 hne
      · rw [ae_iff]; simpa [h12] using hnotie l₁ l₂ h12
    filter_upwards [hnt] with ω hω
    by_contra hne
    exact hω _ _ hne (le_antisymm
      (hgMax (H ω) (scSelectedBranch (fun l (_ : Fin 1) ↦ hHat l ω) 0))
      ((isScSelectedBranch_iff _ _ _).mp
        (isScSelectedBranch_scSelectedBranch (fun l (_ : Fin 1) ↦ hHat l ω) 0) (g (H ω))))
  let Φ : (Fin L → ℂ) × (Fin L → ℂ) → (Fin L → ℂ) × ℂ := fun p ↦ (p.1, p.2 (g p.1))
  have hΦMeas : Measurable Φ := measurable_fst.prodMk
    ((measurable_from_prod_countable_right (f := fun q : Fin L × (Fin L → ℂ) ↦ q.2 q.1)
      fun l ↦ measurable_pi_apply l).comp ((hgMeas.comp measurable_fst).prodMk measurable_snd))
  have hmapΦ : (μH.prod μE).map Φ = μH.prod μ := by
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_; symm
    rw [Measure.map_apply hΦMeas (hA.prod hB), Measure.prod_apply (hΦMeas (hA.prod hB))]
    have hsec : ∀ h : Fin L → ℂ,
        μE (Prod.mk h ⁻¹' (Φ ⁻¹' (A ×ˢ B))) = Set.indicator A (fun _ ↦ μ B) h := fun h ↦ by
      by_cases hh : h ∈ A
      · rw [Set.indicator_of_mem hh,
          show Prod.mk h ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = (fun v : Fin L → ℂ ↦ v (g h)) ⁻¹' B by
            ext v; simp [Φ, hh], ← Measure.map_apply (measurable_pi_apply (g h)) hB]
        dsimp [μE, E]
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply (g h)).aemeasurable heMeas]
        exact congrArg (fun m : Measure ℂ ↦ m B) (heLaw (g h)).map_eq
      · rw [Set.indicator_of_notMem hh,
          show Prod.mk h ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ∅ by ext v; simp [Φ, hh], measure_empty]
    simp_rw [hsec]; rw [lintegral_indicator hA, setLIntegral_const, mul_comm]
  have hpair_sc : HasLaw (fun ω ↦ (H ω, e (scSelectedBranch (fun l (_ : Fin 1) ↦ hHat l ω) 0) ω))
      (μH.prod μ) P :=
    (⟨hΦMeas.comp_aemeasurable hpairLaw.aemeasurable, by
      change P.map (Φ ∘ fun ω ↦ (H ω, E ω)) = μH.prod μ
      rw [← AEMeasurable.map_map_of_aemeasurable hΦMeas.aemeasurable hpairLaw.aemeasurable,
        hpairLaw.map_eq, hmapΦ]⟩ : HasLaw (fun ω ↦ (H ω, E ω (g (H ω)))) (μH.prod μ) P).congr
      (by filter_upwards [hsel_ae] with ω hω; simp [E, hω])
  have hselLaw : HasLaw (fun ω ↦ e (scSelectedBranch (fun l (_ : Fin 1) ↦ hHat l ω) 0) ω) μ P :=
    (⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩ :
      HasLaw (Prod.snd : (Fin L → ℂ) × ℂ → ℂ) μ (μH.prod μ)).comp hpair_sc
  exact ⟨hselLaw, (indepFun_iff_hasLaw_prodMk_prod ⟨hhMeas, rfl⟩ hselLaw).mpr hpair_sc⟩

/-! ### Average GD IEP, Single-Antenna Invariance, and High-SNR Vanishing -/

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧ ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]; exact ⟨hfa.add h1, by rw [integral_add hfa h1, h2]⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Expresses `avgIepGd` in terms of `mgfTrueGain` at $t_i = -i \bar{\gamma} / (i + 1)$. -/
theorem avgIepGd_eq_sum_mgfTrueGain (N K L : ℕ) {epsSq gammaBar : ℝ}
    (heps0 : 0 ≤ epsSq) (hg : 0 ≤ gammaBar) :
    avgIepGd N K L epsSq gammaBar =
      (K : ℝ) * ∑ i ∈ Finset.Icc 1 (N - K),
        ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) / ((i : ℝ) + 1)) *
          mgfTrueGain L epsSq (-((i : ℝ) * gammaBar / ((i : ℝ) + 1))) := by
  rw [avgIepGd_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mgfTrueGain_def]
  have hi1_ne : (i : ℝ) + 1 ≠ 0 := by positivity
  have hd_ne : (i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar ≠ 0 := by positivity
  have h1et : 1 - epsSq * (-((i : ℝ) * gammaBar / ((i : ℝ) + 1))) =
      ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar) / ((i : ℝ) + 1) := by field_simp [hi1_ne]; ring
  have hprod : ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - (1 - epsSq) * (-((i : ℝ) * gammaBar /
        ((i : ℝ) + 1))) / (1 - epsSq * (-((i : ℝ) * gammaBar / ((i : ℝ) + 1))))) =
      ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + (1 - epsSq) * (i : ℝ) * gammaBar /
        ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar)) :=
    Finset.prod_congr rfl fun l _ ↦ by rw [h1et]; field_simp [hi1_ne, hd_ne]; ring
  rw [hprod, h1et]; field_simp [hi1_ne, hd_ne]

/-- Averaging `instIepGd` over subcarrier gains whose MGF equals `mgfTrueGain L epsSq` yields
the closed-form average GD IEP `avgIepGd`. -/
theorem integral_instIepGd_eq_avgIepGd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K L : ℕ} (hN : 1 ≤ N) {epsSq gammaBar : ℝ} (heps0 : 0 ≤ epsSq) (hg : 0 ≤ gammaBar)
    {nu : Fin N → Ω → ℝ}
    (hint : ∀ (a : Fin N) (t : ℝ), t < 1 → Integrable (fun ω ↦ Real.exp (t * nu a ω)) P)
    (hmgf : ∀ (a : Fin N) (t : ℝ), t < 1 → mgf (nu a) P t = mgfTrueGain L epsSq t) :
    ∫ ω, instIepGd K gammaBar (fun a ↦ nu a ω) ∂P = avgIepGd N K L epsSq gammaBar := by
  have ht_lt : ∀ i : ℕ, -((i : ℝ) * gammaBar / ((i : ℝ) + 1)) < 1 := fun i ↦ by
    have : 0 ≤ (i : ℝ) * gammaBar / ((i : ℝ) + 1) := by positivity
    linarith
  have hrew : ∀ (a : Fin N) (i : ℕ), (fun ω ↦ instIepGdTerm N K i gammaBar (nu a ω)) =
      fun ω ↦ ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) / ((i : ℝ) + 1)) *
        Real.exp (-((i : ℝ) * gammaBar / ((i : ℝ) + 1)) * nu a ω) := fun a i ↦ by
    funext ω; rw [instIepGdTerm_def]; congr 2; ring
  have hterm_int : ∀ (a : Fin N) (i : ℕ),
      Integrable (fun ω ↦ instIepGdTerm N K i gammaBar (nu a ω)) P := fun a i ↦ by
    rw [hrew a i]; exact (hint a _ (ht_lt i)).const_mul _
  simp_rw [instIepGd_def]
  rw [integral_const_mul,
    (integrable_and_integral_finset_sum _ fun a _ ↦
      (integrable_and_integral_finset_sum _ fun i _ ↦ hterm_int a i).1).2]
  have hinner : ∀ a : Fin N,
      ∫ ω, ∑ i ∈ Finset.Icc 1 (N - K), instIepGdTerm N K i gammaBar (nu a ω) ∂P =
        ∑ i ∈ Finset.Icc 1 (N - K),
          ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) / ((i : ℝ) + 1)) *
            mgfTrueGain L epsSq (-((i : ℝ) * gammaBar / ((i : ℝ) + 1))) := fun a ↦ by
    rw [(integrable_and_integral_finset_sum _ fun i _ ↦ hterm_int a i).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrew a i, integral_const_mul]; exact congrArg _ (hmgf a _ (ht_lt i))
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    avgIepGd_eq_sum_mgfTrueGain N K L heps0 hg, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Channel-level corollary: for independent post-combining channel estimates and estimation
errors across subcarriers, the expectation of `instIepGd` equals `avgIepGd`. -/
theorem integral_instIepGd_channel_eq_avgIepGd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) {epsSq gammaBar : ℝ}
    (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 ≤ gammaBar)
    {hHat e : Fin N → Ω → ℂ}
    (hindep : ∀ a : Fin N, IndepFun (hHat a) (e a) P)
    (hhHatMeas : ∀ a : Fin N, AEMeasurable (hHat a) P)
    (hhHatLaw : ∀ a : Fin N, HasLaw (fun ω ↦ Complex.normSq (hHat a ω))
      (exponentialMaxMeasure L (1 / (1 - epsSq))) P)
    (heLaw : ∀ a : Fin N, HasLaw (e a) (complexGaussianScalarMeasure epsSq) P) :
    ∫ ω, instIepGd K gammaBar (fun a ↦ Complex.normSq (hHat a ω + e a ω)) ∂P =
      avgIepGd N K L epsSq gammaBar :=
  integral_instIepGd_eq_avgIepGd hN heps0 hg
    (fun a _ ht ↦ integrable_exp_mul_trueGain_of_indepFun heps0 heps1 ht
      (hindep a) (hhHatMeas a) (hhHatLaw a) (heLaw a))
    (fun a _ ht ↦ mgf_trueGain_of_indepFun hL heps0 heps1 ht
      (hindep a) (hhHatMeas a) (hhHatLaw a) (heLaw a))

/-- For $L = 1$, `mgfTrueGain` simplifies to $1 / (1 - t)$, independent of $\epsilon^2$. -/
theorem mgfTrueGain_one_antenna {epsSq t : ℝ} (hden : 1 - epsSq * t ≠ 0) :
    mgfTrueGain 1 epsSq t = 1 / (1 - t) := by
  rw [mgfTrueGain_def]
  simp only [Nat.factorial_one, Nat.cast_one, Finset.Icc_self, Finset.prod_singleton]
  rw [show (1 - epsSq * t) * ((1 : ℝ) - (1 - epsSq) * t / (1 - epsSq * t)) = 1 - t by
    field_simp [hden]; ring]

/-- For $L = 1$, `avgIepGd` reduces to the single-antenna formula independent of $\epsilon^2$. -/
theorem avgIepGd_one_antenna_eq (N K : ℕ) {epsSq gammaBar : ℝ}
    (heps0 : 0 ≤ epsSq) (hg : 0 ≤ gammaBar) :
    avgIepGd N K 1 epsSq gammaBar =
      (K : ℝ) * ∑ i ∈ Finset.Icc 1 (N - K),
        ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ)) /
          ((i : ℝ) + 1 + (i : ℝ) * gammaBar) := by
  rw [avgIepGd_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, Finset.Icc_self, Finset.prod_singleton]
  have hd_ne : (i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar ≠ 0 := by positivity
  rw [show ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar) *
      (1 + (1 - epsSq) * (i : ℝ) * gammaBar / ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar)) =
      (i : ℝ) + 1 + (i : ℝ) * gammaBar by field_simp [hd_ne]; ring]

/-- For $L = 1$, `avgIepGd` is completely independent of $\epsilon^2 \ge 0$. -/
theorem avgIepGd_one_antenna_indep_epsSq (N K : ℕ) {epsSq₁ epsSq₂ gammaBar : ℝ}
    (h1 : 0 ≤ epsSq₁) (h2 : 0 ≤ epsSq₂) (hg : 0 ≤ gammaBar) :
    avgIepGd N K 1 epsSq₁ gammaBar = avgIepGd N K 1 epsSq₂ gammaBar := by
  rw [avgIepGd_one_antenna_eq N K h1 hg, avgIepGd_one_antenna_eq N K h2 hg]

/-- For $L \ge 1$ and $\epsilon^2 \in [0, 1]$ (including $\epsilon^2 = 1$), `avgIepGd` tends
to $0$ as $\bar{\gamma} \to \infty$. -/
theorem tendsto_avgIepGd_atTop_nhds_zero (N K : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {epsSq : ℝ} (heps0 : 0 ≤ epsSq) (heps1 : epsSq ≤ 1) :
    Filter.Tendsto (fun gammaBar ↦ avgIepGd N K L epsSq gammaBar) Filter.atTop (nhds 0) := by
  have hsum : Filter.Tendsto (fun gammaBar : ℝ ↦ ∑ i ∈ Finset.Icc 1 (N - K),
      ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ)) /
        (((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar) * ∏ l ∈ Finset.Icc 1 L,
          ((l : ℝ) + (1 - epsSq) * (i : ℝ) * gammaBar /
            ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar)))) Filter.atTop (nhds 0) := by
    refine tendsto_finset_sum_zero _ fun i hi ↦ ?_
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    let C : ℝ := (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ)
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop
      (Filter.tendsto_atTop_add_const_left Filter.atTop ((i : ℝ) + 1)
        (Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < (i : ℝ) by linarith) Filter.tendsto_id)))
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with gammaBar hg
    set d : ℝ := (i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar
    set c : ℝ := (1 - epsSq) * (i : ℝ) * gammaBar / d
    have h1e : 0 ≤ 1 - epsSq := sub_nonneg.mpr heps1
    have hd_pos : 0 < d := by positivity
    have hc_nonneg : 0 ≤ c := by positivity
    have hprod_ge : 1 + c ≤ ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩), Nat.cast_one]
      have hrest : ∀ s : Finset ℕ, (∀ l ∈ s, 1 ≤ (l : ℝ) + c) → 1 ≤ ∏ l ∈ s, ((l : ℝ) + c) := by
        intro s; induction s using Finset.induction_on with
        | empty => exact fun _ ↦ by simp
        | @insert a s ha ih =>
          intro hs; rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_insert_self a s))
            (ih fun l hl ↦ hs l (Finset.mem_insert_of_mem hl))
      have := hrest ((Finset.Icc 1 L).erase 1) fun l hl ↦ by
        have h1 : (1 : ℝ) ≤ (l : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hl)).1
        linarith
      nlinarith
    have hden_ge : (i : ℝ) + 1 + (i : ℝ) * gammaBar ≤ d * ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c) := by
      have : (i : ℝ) + 1 + (i : ℝ) * gammaBar = d * (1 + c) := by
        dsimp [c, d]; field_simp [hd_pos.ne']; ring
      linarith [mul_le_mul_of_nonneg_left hprod_ge hd_pos.le]
    have hbase_pos : 0 < (i : ℝ) + 1 + (i : ℝ) * gammaBar := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hbase_pos hden_ge), abs_mul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_left (by positivity : 0 ≤ C) hbase_pos hden_ge
  simpa [avgIepGd_def] using hsum.const_mul (K : ℝ)

/-! ### Non-Vacuity Witness for the GD Channel Model -/

/-- Non-vacuity witness showing that the probabilistic channel hypotheses of
`mgf_trueGain_of_indepFun` are jointly satisfiable for $L = 2$ and $\epsilon^2 = 1 / 5$. -/
theorem exists_gd_channel_witness :
    ∃ (P : Measure (ℝ × ℂ)) (hHat e : ℝ × ℂ → ℂ),
      IsProbabilityMeasure P ∧ IndepFun hHat e P ∧ AEMeasurable hHat P ∧
      HasLaw (fun ω ↦ Complex.normSq (hHat ω))
        (exponentialMaxMeasure 2 (1 / (1 - (1 / 5 : ℝ)))) P ∧
      HasLaw e (complexGaussianScalarMeasure (1 / 5)) P := by
  let μ₁ : Measure ℝ := exponentialMaxMeasure 2 (1 / (1 - (1 / 5 : ℝ)))
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_exponentialMaxMeasure (by decide) (by norm_num)
  let P : Measure (ℝ × ℂ) := μ₁.prod (complexGaussianScalarMeasure (1 / 5))
  let hHat : ℝ × ℂ → ℂ := fun p ↦ (Real.sqrt p.1 : ℂ); let e : ℝ × ℂ → ℂ := fun p ↦ p.2
  have hfst : HasLaw (Prod.fst : ℝ × ℂ → ℝ) μ₁ P := ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hlaw_e : HasLaw e (complexGaussianScalarMeasure (1 / 5)) P :=
    ⟨measurable_snd.aemeasurable, by simp [e, P]⟩
  have hmp : MeasurePreserving (Prod.fst : ℝ × ℂ → ℝ) P μ₁ := ⟨measurable_fst, by simp [P]⟩
  exact ⟨P, hHat, e, inferInstance,
    ((indepFun_iff_hasLaw_prodMk_prod hfst hlaw_e).mpr ⟨aemeasurable_id, Measure.map_id⟩).comp
      (Complex.continuous_ofReal.measurable.comp Real.continuous_sqrt.measurable) measurable_id,
    (by fun_prop : Continuous hHat).aemeasurable, hfst.congr (by
      filter_upwards [hmp.quasiMeasurePreserving.ae ae_pos_exponentialMaxMeasure] with ω hω
      simp [hHat, Complex.normSq_ofReal, Real.mul_self_sqrt hω.le]), hlaw_e⟩

end Papers.arxiv_2207_14459

end
