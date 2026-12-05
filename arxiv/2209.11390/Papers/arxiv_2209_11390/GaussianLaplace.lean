module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Hong Wang, Yaru Fu, Guanghua
   Yang, Shaodan Ma, Xinrong Ye, "Outage Performance and Optimal Design of MIMO-NOMA Enhanced
   Small Cell Networks With Imperfect Channel-State Information", arXiv:2209.11390 (v1),
   https://arxiv.org/abs/2209.11390. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2209_11390.Defs
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Algebraic SINR Reductions, Complex Gaussian Quadratic-Form Integrals, and Laplace Transforms

Formalization of Sections III.A.1 and III.B.1–2 of Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang,
Shaodan Ma, and Xinrong Ye, *Outage Performance and Optimal Design of MIMO-NOMA Enhanced Small
Cell Networks With Imperfect Channel-State Information* (`arXiv:2209.11390v1`), under standard
Lean axioms. Covers algebraic SINR quadratic-form reductions (eqs. (14)–(15), (34), and refutation
of the reversed signs in eqs. (52)–(53)), complex Gaussian Laplace/MGF formulas (eqs. (18),
(20)–(21), (63)–(64)), near-user bivariate completion of the square and spectral simplification
(eqs. (39)–(47)), and Bromwich inversion for the conditional far-user success probability (21).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11390

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

/-! ### 1. Algebraic SINR Reductions (eqs. (14)–(15), (34), (52)–(53)) -/

/-- Scalar completing-the-square identity `β_{k̃}^2 |x|^2 + β_k^2 |μ + x|^2 = |β_k^2 μ + x|^2 +
β_k^2 β_{k̃}^2 |μ|^2` under `β_k^2 + β_{k̃}^2 = 1` (Section III.A.1). -/
theorem noma_scalar_sq_identity {βk βtk : ℝ} (hβ : βk ^ 2 + βtk ^ 2 = 1) (μ x : ℂ) :
    βtk ^ 2 * ‖x‖ ^ 2 + βk ^ 2 * ‖μ + x‖ ^ 2 =
      ‖((βk ^ 2 : ℝ) : ℂ) * μ + x‖ ^ 2 + βk ^ 2 * βtk ^ 2 * ‖μ‖ ^ 2 := by
  have htk : βtk ^ 2 = 1 - βk ^ 2 := by linarith
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [htk]; ring

private lemma projMean_add_error {N M K : ℕ} (u : Fin N → ℂ)
    (Hhat E : Matrix (Fin N) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) (i : Fin K) :
    projMean u (Hhat + E) V i = projMean u Hhat V i + projError u E V i := by
  simp [projMean_apply, projError_apply, Matrix.add_mulVec, dotProduct_add]

private lemma sum_norm_sq_nuShift1 {K : ℕ} (k : Fin K) (βk : ℝ) (μ χ : Fin K → ℂ) :
    ∑ i : Fin K, ‖χ i + nuShift1 k βk μ i‖ ^ 2 =
      ‖((βk ^ 2 : ℝ) : ℂ) * μ k + χ k‖ ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖μ i + χ i‖ ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact congrArg₂ (· + ·) (by simp [nuShift1_apply, add_comm])
    (Finset.sum_congr rfl fun i hi ↦ by simp [nuShift1_apply, (Finset.mem_erase.mp hi).1, add_comm])

private lemma sum_norm_sq_nuShift2 {K : ℕ} (k : Fin K) (μ χ : Fin K → ℂ) :
    ∑ i : Fin K, ‖χ i + nuShift2 k μ i‖ ^ 2 =
      ‖χ k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖μ i + χ i‖ ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact congrArg₂ (· + ·) (by simp [nuShift2_apply])
    (Finset.sum_congr rfl fun i hi ↦ by simp [nuShift2_apply, (Finset.mem_erase.mp hi).1, add_comm])

private lemma le_logb_two_one_add_div_iff {R num denom : ℝ} (hnum : 0 ≤ num) (hdenom : 0 < denom) :
    R ≤ Real.logb 2 (1 + num / denom) ↔ ((2 : ℝ) ^ R - 1) * denom ≤ num := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith [div_nonneg hnum hdenom.le])]
  exact ⟨fun h ↦ (le_div_iff₀ hdenom).mp (by linarith),
    fun h ↦ by linarith [(le_div_iff₀ hdenom).mpr h]⟩

/-- Algebraic reduction of the far-message decoding event `log₂(1 + SINR_{k̃}) ≥ R_{k̃}` to the
shifted quadratic form `‖χ + ν₁‖^2 ≤ τ_{k̃} - I / (P ℓ(d))` (eqs. (14)–(15)). -/
theorem sinrFarMessage_ge_iff {N M K : ℕ} {P α d βk βtk Ival σSq Rtk : ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hR : 0 < Rtk)
    (k : Fin K) (u : Fin N → ℂ) (Hhat E : Matrix (Fin N) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ)
    (hdenom : 0 < P * pathLoss α d *
      (‖projError u E V k‖ ^ 2 * βtk ^ 2 +
        ‖projMean u (Hhat + E) V k‖ ^ 2 * βk ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2) +
      Ival + effNoiseVar σSq u) :
    Rtk ≤ Real.logb 2 (1 + sinrFarMessage P α d βk βtk Ival σSq k u Hhat E V) ↔
      ∑ i : Fin K, ‖projError u E V i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2 ≤
        tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) -
          Ival / (P * pathLoss α d) := by
  have hpl0 : 0 < pathLoss α d := by rw [pathLoss_apply]; exact Real.rpow_pos_of_pos hd _
  have h2R : 0 < (2 : ℝ) ^ Rtk - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hmul : 0 < ((2 : ℝ) ^ Rtk - 1) * (P * pathLoss α d) := mul_pos h2R (mul_pos hP hpl0)
  rw [sinrFarMessage_def, le_logb_two_one_add_div_iff (by positivity) hdenom]
  simp_rw [projMean_add_error]
  have hid := noma_scalar_sq_identity hβ (projMean u Hhat V k) (projError u E V k)
  rw [tauFar_apply, tauBarFar_apply]
  have hclear : ((2 : ℝ) ^ Rtk - 1) * (P * pathLoss α d) *
      ((1 / ((2 : ℝ) ^ Rtk - 1) - βk ^ 2) * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 -
        effNoiseVar σSq u / (P * pathLoss α d) - Ival / (P * pathLoss α d)) =
      P * pathLoss α d * ‖projMean u Hhat V k‖ ^ 2 * βtk ^ 2 - ((2 : ℝ) ^ Rtk - 1) *
        (P * pathLoss α d * (βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) +
          effNoiseVar σSq u + Ival) := by field_simp [h2R.ne', hP.ne', hpl0.ne']; ring
  have hdiff : ((2 : ℝ) ^ Rtk - 1) * (P * pathLoss α d * (‖projError u E V k‖ ^ 2 * βtk ^ 2 +
        ‖projMean u Hhat V k + projError u E V k‖ ^ 2 * βk ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u Hhat V i + projError u E V i‖ ^ 2) +
        Ival + effNoiseVar σSq u) =
      ((2 : ℝ) ^ Rtk - 1) * (P * pathLoss α d) *
        (∑ i : Fin K, ‖projError u E V i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2) +
      ((2 : ℝ) ^ Rtk - 1) * (P * pathLoss α d * (βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) +
        effNoiseVar σSq u + Ival) := by
    rw [sum_norm_sq_nuShift1]; linear_combination ((2 : ℝ) ^ Rtk - 1) * (P * pathLoss α d) * hid
  rw [hdiff]
  exact ⟨fun h ↦ (mul_le_mul_iff_right₀ hmul).mp (by rw [hclear]; linarith),
    fun h ↦ by have := (mul_le_mul_iff_right₀ hmul).mpr h; rw [hclear] at this; linarith⟩

/-- Equivalent form of `sinrFarMessage_ge_iff` written with `thetaCond` (eq. (34), first line). -/
theorem sinrFarMessage_ge_iff_theta {N M K : ℕ} {P α d βk βtk Ival σSq Rtk : ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hR : 0 < Rtk)
    (k : Fin K) (u : Fin N → ℂ) (Hhat E : Matrix (Fin N) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ)
    (hdenom : 0 < P * pathLoss α d *
      (‖projError u E V k‖ ^ 2 * βtk ^ 2 +
        ‖projMean u (Hhat + E) V k‖ ^ 2 * βk ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2) +
      Ival + effNoiseVar σSq u) :
    Rtk ≤ Real.logb 2 (1 + sinrFarMessage P α d βk βtk Ival σSq k u Hhat E V) ↔
      ∑ i : Fin K, ‖projError u E V i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2 ≤
        thetaCond Rtk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) -
          βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 -
          Ival / (P * pathLoss α d) := by
  rw [sinrFarMessage_ge_iff hβ hP hd hR k u Hhat E V hdenom,
    show tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) =
        thetaCond Rtk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) -
          βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 by
      simp only [tauFar_apply, tauBarFar_apply, thetaCond_apply, thetaBar_apply]; ring]

/-- Algebraic reduction of the near-user own-message decoding event `log₂(1 + SINR_k) ≥ R_k`
to the shifted quadratic form `‖χ + ν₂‖^2 ≤ θ_k - I / (P ℓ(d))` (eq. (34), second line). -/
theorem sinrNearOwn_ge_iff {N M K : ℕ} {P α d βk Ival σSq Rk : ℝ}
    (hP : 0 < P) (hd : 0 < d) (hR : 0 < Rk)
    (k : Fin K) (u : Fin N → ℂ) (Hhat E : Matrix (Fin N) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ)
    (hdenom : 0 < P * pathLoss α d *
      (‖projError u E V k‖ ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2) +
      Ival + effNoiseVar σSq u) :
    Rk ≤ Real.logb 2 (1 + sinrNearOwn P α d βk Ival σSq k u Hhat E V) ↔
      ∑ i : Fin K, ‖projError u E V i + nuShift2 k (projMean u Hhat V) i‖ ^ 2 ≤
        thetaCond Rk βk P α d (effNoiseVar σSq u) (projMean u Hhat V k) -
          Ival / (P * pathLoss α d) := by
  have hpl0 : 0 < pathLoss α d := by rw [pathLoss_apply]; exact Real.rpow_pos_of_pos hd _
  have h2R : 0 < (2 : ℝ) ^ Rk - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hmul : 0 < ((2 : ℝ) ^ Rk - 1) * (P * pathLoss α d) := mul_pos h2R (mul_pos hP hpl0)
  rw [sinrNearOwn_def, le_logb_two_one_add_div_iff (by positivity) hdenom]
  simp_rw [projMean_add_error]
  have hsum := sum_norm_sq_nuShift2 k (projMean u Hhat V) (projError u E V)
  rw [thetaCond_apply, thetaBar_apply]
  have hclear : ((2 : ℝ) ^ Rk - 1) * (P * pathLoss α d) *
      (‖projMean u Hhat V k‖ ^ 2 * βk ^ 2 / ((2 : ℝ) ^ Rk - 1) -
        effNoiseVar σSq u / (P * pathLoss α d) - Ival / (P * pathLoss α d)) =
      P * pathLoss α d * ‖projMean u Hhat V k‖ ^ 2 * βk ^ 2 -
        ((2 : ℝ) ^ Rk - 1) * (effNoiseVar σSq u + Ival) := by
    field_simp [h2R.ne', hP.ne', hpl0.ne']; ring
  exact ⟨fun h ↦ (mul_le_mul_iff_right₀ hmul).mp (by rw [hsum, hclear]; linarith),
    fun h ↦ by have := (mul_le_mul_iff_right₀ hmul).mpr h; rw [hsum, hclear] at this; linarith⟩

private lemma noma_ce_values :
    (Real.sqrt 3 / 2) ^ 2 = 3 / 4 ∧
      projMean (![1] : Fin 1 → ℂ) !![2] !![1] 0 = 2 ∧
      projError (![1] : Fin 1 → ℂ) !![0] !![1] 0 = 0 ∧
      effNoiseVar (1 / 16 : ℝ) (![1] : Fin 1 → ℂ) = 1 / 16 ∧
      pathLoss (3 : ℝ) 1 = 1 :=
  ⟨by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    by simp [projMean_apply, dotProduct, Matrix.mulVec],
    by simp [projError_apply, dotProduct, Matrix.mulVec],
    by simp [effNoiseVar_apply], by simp [pathLoss_apply]⟩

/-- Refutation of the reversed inequality sign `≥` printed in eq. (53) (`eqn:pkhup_rew1`): on a
valid MIMO-NOMA instance, `R_k ≤ log₂(1 + SINR_k)` holds while `‖χ + ν₂‖^2 < θ_k - I_k / (P ℓ(d))`.
The sharp corrected equivalence is `sinrNearOwn_ge_iff`. -/
theorem not_sinrNearOwn_ge_iff_reversed :
    ¬ (∀ (P α d βk βtk Ival σSq Rk : ℝ) (u : Fin 1 → ℂ)
        (Hhat E : Matrix (Fin 1) (Fin 1) ℂ) (V : Matrix (Fin 1) (Fin 1) ℂ),
        0 < P → 2 < α → 0 < d → 0 < Rk → 0 < βk → 0 < βtk → βk ^ 2 + βtk ^ 2 = 1 →
        0 ≤ Ival → 0 < σSq → u ≠ 0 →
        (Rk ≤ Real.logb 2 (1 + sinrNearOwn P α d βk Ival σSq 0 u Hhat E V) ↔
          thetaCond Rk βk P α d (effNoiseVar σSq u) (projMean u Hhat V 0) -
            Ival / (P * pathLoss α d) ≤
          ∑ i : Fin 1, ‖projError u E V i + nuShift2 0 (projMean u Hhat V) i‖ ^ 2)) := by
  intro h; obtain ⟨hsq3, hμ, hχ, heff, hpl⟩ := noma_ce_values
  have hrev := (h 1 3 1 (1 / 2) (Real.sqrt 3 / 2) 0 (1 / 16) 1 ![1] !![2] !![0] !![1]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by linarith) (by norm_num) (by norm_num) (fun hu ↦ by simpa using congr_fun hu 0)).mp (by
    rw [sinrNearOwn_ge_iff (by norm_num) (by norm_num) (by norm_num) 0 _ _ _ _
      (by rw [hχ, heff, hpl]; simp), Fin.sum_univ_one]
    simp only [thetaCond_apply, thetaBar_apply, nuShift2_apply, ↓reduceIte, hμ, hχ, heff, hpl]
    norm_num)
  rw [Fin.sum_univ_one] at hrev; simp only [thetaCond_apply, thetaBar_apply, nuShift2_apply,
    ↓reduceIte, hμ, hχ, heff, hpl] at hrev; norm_num at hrev

/-- Refutation of the reversed inequality sign `≥` printed in eq. (52) (`eqn:pkhup_rew0`): on a
valid MIMO-NOMA instance, `R_{k̃} ≤ log₂(1 + SINR_{k → k̃})` holds while
`‖χ + ν₁‖^2 < θ_{k̃} - β_k^2 β_{k̃}^2 |μ_k|^2 - I_k / (P ℓ(d))`.
The sharp corrected equivalence is `sinrFarMessage_ge_iff_theta`. -/
theorem not_sinrFarMessage_ge_iff_reversed :
    ¬ (∀ (P α d βk βtk Ival σSq Rtk : ℝ) (u : Fin 1 → ℂ)
        (Hhat E : Matrix (Fin 1) (Fin 1) ℂ) (V : Matrix (Fin 1) (Fin 1) ℂ),
        0 < P → 2 < α → 0 < d → 0 < Rtk → 0 < βk → 0 < βtk → βk ^ 2 + βtk ^ 2 = 1 →
        0 ≤ Ival → 0 < σSq → u ≠ 0 →
        (Rtk ≤ Real.logb 2 (1 + sinrFarMessage P α d βk βtk Ival σSq 0 u Hhat E V) ↔
          thetaCond Rtk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V 0) -
            βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V 0‖ ^ 2 -
            Ival / (P * pathLoss α d) ≤
          ∑ i : Fin 1, ‖projError u E V i + nuShift1 0 βk (projMean u Hhat V) i‖ ^ 2)) := by
  intro h; obtain ⟨hsq3, hμ, hχ, heff, hpl⟩ := noma_ce_values
  have hβ : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by linarith
  have hrev := (h 1 3 1 (1 / 2) (Real.sqrt 3 / 2) 0 (1 / 16) 1 ![1] !![2] !![0] !![1]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hβ
    (by norm_num) (by norm_num) (fun hu ↦ by simpa using congr_fun hu 0)).mp (by
    rw [sinrFarMessage_ge_iff_theta hβ (by norm_num) (by norm_num) (by norm_num) 0 _ _ _ _
      (by rw [projMean_add_error, hμ, hχ, heff, hpl]; simp; norm_num), Fin.sum_univ_one]
    simp only [thetaCond_apply, thetaBar_apply, nuShift1_apply, ↓reduceIte, hμ, hχ, heff, hpl, hsq3]
    norm_num)
  rw [Fin.sum_univ_one] at hrev; simp only [thetaCond_apply, thetaBar_apply, nuShift1_apply,
    ↓reduceIte, hμ, hχ, heff, hpl, hsq3] at hrev; norm_num at hrev

/-! ### 2. Complex Gaussian Quadratic-Form Integrals & MGF (eqs. (18), (20)–(21), (63)–(64)) -/

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hz)

private lemma one_add_mul_re_pos {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ) :
    0 < (1 + z * (δ : ℂ)).re := by
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]; linarith [mul_pos hz hδ]

private lemma one_add_mul_ne_zero {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ) :
    1 + z * (δ : ℂ) ≠ 0 := ne_zero_of_re_pos (one_add_mul_re_pos hz hδ)

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma unitary_mul_conjTranspose_eq_one {K : ℕ} {Ψ : Matrix (Fin K) (Fin K) ℂ}
    (hΨ : Ψᴴ * Ψ = 1) : Ψ * Ψᴴ = 1 := by
  have hdet : IsUnit Ψ.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 : Ψᴴ.det * Ψ.det = 1 := by rw [← Matrix.det_mul, hΨ, Matrix.det_one]
    simp [h0] at h1
  have hinv : Ψᴴ = Ψ⁻¹ := by
    rw [← Matrix.mul_one Ψᴴ, ← Matrix.mul_nonsing_inv Ψ hdet, ← Matrix.mul_assoc, hΨ, one_mul]
  rw [hinv, Matrix.mul_nonsing_inv Ψ hdet]

private lemma det_unitary_diag {K : ℕ} {Ψ : Matrix (Fin K) (Fin K) ℂ}
    (hΨ : Ψᴴ * Ψ = 1) (d : Fin K → ℂ) :
    (Ψ * Matrix.diagonal d * Ψᴴ).det = ∏ i : Fin K, d i := by
  have hdetΨ : Ψ.det * Ψᴴ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_conjTranspose_eq_one hΨ, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  linear_combination (∏ i : Fin K, d i) * hdetΨ

private lemma unitary_diag_inv {K : ℕ} {Ψ : Matrix (Fin K) (Fin K) ℂ} {d : Fin K → ℂ}
    (hΨ : Ψᴴ * Ψ = 1) (hd : ∀ i, d i ≠ 0) :
    (Ψ * Matrix.diagonal d * Ψᴴ)⁻¹ = Ψ * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Ψᴴ := by
  refine Matrix.inv_eq_right_inv ?_
  have h1 : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply, hd]
  calc (Ψ * Matrix.diagonal d * Ψᴴ) * (Ψ * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Ψᴴ)
      = Ψ * (Matrix.diagonal d * (Ψᴴ * Ψ) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Ψᴴ := by
        simp [Matrix.mul_assoc]
    _ = 1 := by rw [hΨ, mul_one, h1, mul_one, unitary_mul_conjTranspose_eq_one hΨ]

private lemma posDef_diagonal_ofReal {K : ℕ} {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i) :
    (Matrix.diagonal fun i : Fin K ↦ (δ i : ℂ)).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ Complex.zero_lt_real.mpr (hδ i)

private lemma posDef_smul_one_add_inv {K : ℕ} {covMat : Matrix (Fin K) (Fin K) ℂ}
    (hC : covMat.PosDef) {a : ℝ} (ha : 0 < a) :
    (((a : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) + covMat⁻¹).PosDef := by
  rw [show ((a : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) = Matrix.diagonal fun _ : Fin K ↦ (a : ℂ)
    by ext i j; by_cases h : i = j <;> simp [h]]
  exact (posDef_diagonal_ofReal fun _ ↦ ha).add hC.inv

private lemma posDef_det_ne_zero {K : ℕ} {M : Matrix (Fin K) (Fin K) ℂ} (hM : M.PosDef) :
    M.det ≠ 0 := fun h0 ↦ by
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hpos := hM.dotProduct_mulVec_pos hx0
  rw [hMx, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

private lemma integrable_cexp_quadratic_1d {b : ℂ} (hb : b.re < 0) (c d : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (b * (x : ℂ) ^ 2 + c * (x : ℂ) + d)) volume := by
  have hpos : 0 < -b.re := by linarith
  refine (((integrable_exp_neg_mul_sq hpos).comp_sub_right (c.re / (2 * (-b.re)))).const_mul
    (Real.exp (d.re + c.re ^ 2 / (4 * (-b.re))))).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ le_of_eq ?_)
  rw [Complex.norm_exp, ← Real.exp_add]; congr 1; rw [← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]; field_simp [(ne_of_lt hb), hpos.ne']; ring

private lemma complex_gaussian_1d_integrable_and_eq {δ : ℝ} (hδ : 0 < δ) (ζ s : ℂ)
    (hs : 0 < (1 + s * (δ : ℂ)).re) :
    Integrable (fun z : ℂ ↦
        Complex.exp (-s * ((‖z + ζ‖ ^ 2 : ℝ) : ℂ) - ((δ⁻¹ : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) /
          (((Real.pi * δ : ℝ) : ℂ))) volume ∧
      ∫ z : ℂ,
          Complex.exp (-s * ((‖z + ζ‖ ^ 2 : ℝ) : ℂ) - ((δ⁻¹ : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) /
            (((Real.pi * δ : ℝ) : ℂ)) =
        Complex.exp (-(s * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) / (1 + s * (δ : ℂ))) / (1 + s * (δ : ℂ)) := by
  set b : ℂ := -(s + ((δ⁻¹ : ℝ) : ℂ))
  have hb : b.re < 0 := by
    simp only [b, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    have hdiv := div_pos (by simpa [Complex.add_re, Complex.mul_re] using hs : 0 < 1 + s.re * δ) hδ
    rw [add_div, mul_div_cancel_right₀ _ hδ.ne', one_div] at hdiv; linarith
  have hb_ne : b ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hb)
  have h1sδ_ne : 1 + s * (δ : ℂ) ≠ 0 := ne_zero_of_re_pos hs
  have h1sδ_ne' : s * (δ : ℂ) + 1 ≠ 0 := by rwa [add_comm]
  have hδc_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hπc_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let gx : ℝ → ℂ := fun x ↦
    Complex.exp (b * (x : ℂ) ^ 2 + (-2 * s * (ζ.re : ℂ)) * (x : ℂ) + (-s * (ζ.re : ℂ) ^ 2))
  let gy : ℝ → ℂ := fun y ↦
    Complex.exp (b * (y : ℂ) ^ 2 + (-2 * s * (ζ.im : ℂ)) * (y : ℂ) + (-s * (ζ.im : ℂ) ^ 2))
  have hmp := Complex.volume_preserving_equiv_real_prod
  rw [show (fun z : ℂ ↦
      Complex.exp (-s * ((‖z + ζ‖ ^ 2 : ℝ) : ℂ) - ((δ⁻¹ : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) /
        (((Real.pi * δ : ℝ) : ℂ))) =
      fun z : ℂ ↦ (gx z.re * gy z.im) / ((Real.pi * δ : ℝ) : ℂ) by
    ext z; congr 1; dsimp only [gx, gy]; rw [← Complex.exp_add]; congr 1
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_add, Complex.ofReal_mul, b]; ring]
  refine ⟨?_, ?_⟩
  · exact (show Integrable (fun z : ℂ ↦ gx z.re * gy z.im) volume by
      simpa [Function.comp_def, Complex.measurableEquivRealProd_apply] using
        hmp.integrable_comp_of_integrable
          ((integrable_cexp_quadratic_1d hb ..).mul_prod
            (integrable_cexp_quadratic_1d hb ..))).div_const _
  · rw [integral_div, show ∫ z : ℂ, gx z.re * gy z.im =
        ∫ p : ℝ × ℝ, gx p.1 * gy p.2 ∂(volume.prod volume) by
      simpa [Function.comp_def, Complex.measurableEquivRealProd_apply, Measure.volume_eq_prod] using
        hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding
          (fun p : ℝ × ℝ ↦ gx p.1 * gy p.2),
      MeasureTheory.integral_prod_mul, integral_cexp_quadratic hb, integral_cexp_quadratic hb]
    have hsum_ne : s + (δ : ℂ)⁻¹ ≠ 0 := fun h0 ↦ hb_ne (by
      simp only [b, Complex.ofReal_inv]; linear_combination -h0)
    rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ (div_ne_zero hπc_ne (neg_ne_zero.mpr hb_ne)),
      show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one, ← Complex.exp_add,
      show (-s * (ζ.re : ℂ) ^ 2 - (-2 * s * (ζ.re : ℂ)) ^ 2 / (4 * b)) +
          (-s * (ζ.im : ℂ) ^ 2 - (-2 * s * (ζ.im : ℂ)) ^ 2 / (4 * b)) =
          -(s * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) / (1 + s * (δ : ℂ)) by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.ofReal_add, Complex.ofReal_mul,
          b, Complex.ofReal_inv]; field_simp [hsum_ne, h1sδ_ne, h1sδ_ne', hδc_ne]; ring]
    simp only [b, neg_neg, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [hsum_ne, h1sδ_ne, h1sδ_ne', hδc_ne, hπc_ne]; ring

private lemma diag_complex_gaussian_integrable_and_eq {K : ℕ} {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i)
    (ζ : Fin K → ℂ) (s : ℂ) (hs : ∀ i, 0 < (1 + s * (δ i : ℂ)).re) :
    Integrable (fun x : Fin K → ℂ ↦ Complex.exp (-s * ((∑ i, ‖x i + ζ i‖ ^ 2 : ℝ) : ℂ)))
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (Matrix.diagonal fun i ↦ (δ i : ℂ))) ∧
      ∫ x : Fin K → ℂ, Complex.exp (-s * ((∑ i, ‖x i + ζ i‖ ^ 2 : ℝ) : ℂ))
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0
            (Matrix.diagonal fun i ↦ (δ i : ℂ))) =
        (∏ i : Fin K, Complex.exp (-(s * ((‖ζ i‖ ^ 2 : ℝ) : ℂ)) / (1 + s * (δ i : ℂ)))) /
          ∏ i : Fin K, (1 + s * (δ i : ℂ)) := by
  set D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun i ↦ (δ i : ℂ)
  have hD : D.PosDef := posDef_diagonal_ofReal hδ
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hD]
  let fi : Fin K → ℂ → ℂ := fun i z ↦
    Complex.exp (-s * ((‖z + ζ i‖ ^ 2 : ℝ) : ℂ) - ((δ i)⁻¹ : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) /
      (((Real.pi * δ i : ℝ) : ℂ))
  have hfi : ∀ i, Integrable (fi i) volume ∧ ∫ z : ℂ, fi i z =
      Complex.exp (-(s * ((‖ζ i‖ ^ 2 : ℝ) : ℂ)) / (1 + s * (δ i : ℂ))) / (1 + s * (δ i : ℂ)) :=
    fun i ↦ by simpa [fi, Complex.ofReal_inv] using
      complex_gaussian_1d_integrable_and_eq (hδ i) (ζ i) s (hs i)
  have hpdf_eq : ∀ x : Fin K → ℂ,
      (TauCeti.Probability.properComplexGaussianPDFReal 0 D x : ℂ) *
        Complex.exp (-s * ((∑ i, ‖x i + ζ i‖ ^ 2 : ℝ) : ℂ)) = ∏ i : Fin K, fi i (x i) := fun x ↦ by
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 x hD,
      show (star (x - 0) ⬝ᵥ D⁻¹ *ᵥ (x - 0)).re = ∑ i : Fin K, (δ i)⁻¹ * ‖x i‖ ^ 2 by
        rw [sub_zero, show D⁻¹ = Matrix.diagonal fun i ↦ ((δ i : ℂ)⁻¹) by
          simpa [D] using unitary_diag_inv (Ψ := 1) (by simp)
            (fun i ↦ Complex.ofReal_ne_zero.mpr (hδ i).ne')]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_left_comm, star_mul_self_eq_norm_sq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            Complex.ofReal_re],
      show D.det.re = ∏ i : Fin K, δ i by
        rw [Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re], Fintype.card_fin]
    simp only [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
    rw [div_mul_eq_mul_div, ← Complex.exp_add, Finset.prod_div_distrib, ← Complex.exp_sum]
    refine congrArg₂ (· / ·) (congrArg Complex.exp ?_)
      (by simp [Complex.ofReal_mul, Finset.prod_mul_distrib])
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.ofReal_inv]; ring
  have hlt_top : ∀ᵐ x ∂volume, TauCeti.Probability.properComplexGaussianPDF 0 D x < ⊤ :=
    Filter.Eventually.of_forall fun x ↦
      (TauCeti.Probability.properComplexGaussianPDF_ne_top 0 D x).lt_top
  refine ⟨?_, ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul₀'
      (TauCeti.Probability.measurable_properComplexGaussianPDF 0 D).aemeasurable hlt_top]
    refine Integrable.congr (f := fun x : Fin K → ℂ ↦ ∏ i : Fin K, fi i (x i))
      ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩ (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [← hpdf_eq x, TauCeti.Probability.toReal_properComplexGaussianPDF,
          Complex.real_smul])
    change ∫⁻ x : Fin K → ℂ, ‖∏ i : Fin K, fi i (x i)‖ₑ ∂(Measure.pi fun _ ↦ volume) < ⊤
    simp_rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ norm_nonneg _),
      ofReal_norm]
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ volume)
      (fun i ↦ (Continuous.measurable (by fun_prop)).eNorm)]
    exact ENNReal.prod_lt_top fun i _ ↦ (hfi i).1.2
  · rw [integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_properComplexGaussianPDF 0 D) hlt_top]
    simp_rw [TauCeti.Probability.toReal_properComplexGaussianPDF, Complex.real_smul, hpdf_eq]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    simp_rw [fun i ↦ (hfi i).2, Finset.prod_div_distrib]

private lemma sum_norm_sq_unitary_mulVec {K : ℕ} {Ψ : Matrix (Fin K) (Fin K) ℂ}
    (hΨ : Ψᴴ * Ψ = 1) (w : Fin K → ℂ) :
    ∑ i : Fin K, ‖(Ψ *ᵥ w) i‖ ^ 2 = ∑ i : Fin K, ‖w i‖ ^ 2 := by
  have hdot : ∀ v : Fin K → ℂ, (star v ⬝ᵥ v).re = ∑ i : Fin K, ‖v i‖ ^ 2 := fun v ↦ by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
  rw [← hdot (Ψ *ᵥ w), ← hdot w, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hΨ, Matrix.one_mulVec]

/-- Unified Laplace/MGF integral of a shifted complex Gaussian quadratic form under unitary
diagonalization `covMat = Ψ * diag(δ) * Ψᴴ` whenever `∀ i, 0 < (1 + s * δ i).re`. -/
theorem complexGaussian_quadForm_laplace_of_re_pos {K : ℕ} {covMat Ψ : Matrix (Fin K) (Fin K) ℂ}
    {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (ν : Fin K → ℂ) (s : ℂ) (hs : ∀ i, 0 < (1 + s * (δ i : ℂ)).re) :
    Integrable (fun x : Fin K → ℂ ↦ Complex.exp (-s * ((∑ i, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ)))
        (TauCeti.Probability.properComplexGaussianMeasure 0 covMat) ∧
      ∫ x : Fin K → ℂ, Complex.exp (-s * ((∑ i, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ))
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat) =
        (∏ i : Fin K, Complex.exp (-(s * ((‖(Ψᴴ *ᵥ ν) i‖ ^ 2 : ℝ) : ℂ)) / (1 + s * (δ i : ℂ)))) /
          ∏ i : Fin K, (1 + s * (δ i : ℂ)) := by
  set D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun i ↦ (δ i : ℂ)
  have hmap : (TauCeti.Probability.properComplexGaussianMeasure 0 D).map (fun y ↦ Ψ *ᵥ y) =
      TauCeti.Probability.properComplexGaussianMeasure 0 covMat := by
    simpa [hspec] using TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
      (posDef_diagonal_ofReal hδ).posSemidef Ψ 0
  have hmeas_Ψ : Measurable (fun y : Fin K → ℂ ↦ Ψ *ᵥ y) :=
    (Matrix.mulVecLin Ψ).continuous_of_finiteDimensional.measurable
  have hnorm_eq : ∀ y : Fin K → ℂ,
      ∑ i : Fin K, ‖(Ψ *ᵥ y) i + ν i‖ ^ 2 = ∑ i : Fin K, ‖y i + (Ψᴴ *ᵥ ν) i‖ ^ 2 := fun y ↦ by
    simp_rw [show ∀ i, (Ψ *ᵥ y) i + ν i = (Ψ *ᵥ (y + Ψᴴ *ᵥ ν)) i by
      intro i; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, unitary_mul_conjTranspose_eq_one hΨ,
        Matrix.one_mulVec, Pi.add_apply]]
    exact sum_norm_sq_unitary_mulVec hΨ (y + Ψᴴ *ᵥ ν)
  have hdiag := diag_complex_gaussian_integrable_and_eq hδ (Ψᴴ *ᵥ ν) s hs
  have hcont : Continuous (fun x : Fin K → ℂ ↦
      Complex.exp (-s * ((∑ i, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ))) := by fun_prop
  rw [← hmap]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hcont.aestronglyMeasurable hmeas_Ψ.aemeasurable]
    exact hdiag.1.congr (Filter.Eventually.of_forall fun y ↦ by
      simp only [Function.comp_apply, hnorm_eq])
  · rw [integral_map hmeas_Ψ.aemeasurable hcont.aestronglyMeasurable]
    simp_rw [hnorm_eq]; exact hdiag.2

/-- Spectral Laplace transform of a shifted complex Gaussian quadratic form for `0 < s.re`
(eqs. (18), (20)–(21)). -/
theorem complexGaussian_quadForm_laplace {K : ℕ} {covMat Ψ : Matrix (Fin K) (Fin K) ℂ}
    {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (ν : Fin K → ℂ) {s : ℂ} (hs : 0 < s.re) :
    ∫ x : Fin K → ℂ, Complex.exp (-s * ((∑ i, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ))
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat) =
      (∏ i : Fin K, Complex.exp (-(s * ((‖(Ψᴴ *ᵥ ν) i‖ ^ 2 : ℝ) : ℂ)) / (1 + s * (δ i : ℂ)))) /
        ∏ i : Fin K, (1 + s * (δ i : ℂ)) :=
  (complexGaussian_quadForm_laplace_of_re_pos hδ hΨ hspec ν s
    fun i ↦ one_add_mul_re_pos hs (hδ i)).2

/-- Determinant identities `det(Σ) * det(s I + Σ⁻¹) = det(I + s Σ) = ∏ i, (1 + s δ_i)` (eqs. (18),
(21)). -/
theorem det_one_add_smul_covMat {K : ℕ} {covMat Ψ : Matrix (Fin K) (Fin K) ℂ}
    {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ) (s : ℂ) :
    covMat.det * (s • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat⁻¹).det =
        (1 + s • covMat).det ∧
      (1 + s • covMat).det = ∏ i : Fin K, (1 + s * (δ i : ℂ)) := by
  have hdetC_ne : covMat.det ≠ 0 := by
    rw [hspec, det_unitary_diag hΨ]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hδ i).ne'
  refine ⟨by rw [← Matrix.det_mul, mul_add, Matrix.mul_smul, mul_one,
      Matrix.mul_nonsing_inv covMat (isUnit_iff_ne_zero.mpr hdetC_ne), add_comm], ?_⟩
  rw [show (1 : Matrix (Fin K) (Fin K) ℂ) + s • covMat =
      Ψ * Matrix.diagonal (fun i ↦ 1 + s * (δ i : ℂ)) * Ψᴴ by
    rw [show Matrix.diagonal (fun i : Fin K ↦ 1 + s * (δ i : ℂ)) =
        1 + s • Matrix.diagonal (fun i ↦ (δ i : ℂ)) by
        ext i j; by_cases hij : i = j <;> simp [hij],
      mul_add, add_mul, mul_one, unitary_mul_conjTranspose_eq_one hΨ, Matrix.mul_smul,
      Matrix.smul_mul, hspec], det_unitary_diag hΨ]

/-- Matrix form of the shifted complex Gaussian Laplace transform (eq. (18)):
`E[exp(-s ‖χ + ν‖^2)] = exp(-νᴴ (s⁻¹ I + Σ)⁻¹ ν) / det(I + s Σ)`. -/
theorem complexGaussian_quadForm_laplace_matrix {K : ℕ} {covMat Ψ : Matrix (Fin K) (Fin K) ℂ}
    {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (ν : Fin K → ℂ) {s : ℂ} (hs : 0 < s.re) :
    ∫ x : Fin K → ℂ, Complex.exp (-s * ((∑ i, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ))
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat) =
      Complex.exp (-(star ν ⬝ᵥ (s⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat)⁻¹ *ᵥ ν)) /
        (1 + s • covMat).det := by
  rw [complexGaussian_quadForm_laplace hδ hΨ hspec ν hs,
    (det_one_add_smul_covMat hδ hΨ hspec s).2, ← Complex.exp_sum]
  congr 2
  have hs_ne := ne_zero_of_re_pos hs
  have h1sδ_ne : ∀ i, 1 + s * (δ i : ℂ) ≠ 0 := fun i ↦ one_add_mul_ne_zero hs (hδ i)
  have hM : s⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat =
      Ψ * Matrix.diagonal (fun i ↦ s⁻¹ + (δ i : ℂ)) * Ψᴴ := by
    rw [show Matrix.diagonal (fun i : Fin K ↦ s⁻¹ + (δ i : ℂ)) =
        s⁻¹ • 1 + Matrix.diagonal (fun i ↦ (δ i : ℂ)) by
        ext i j; by_cases hij : i = j <;> simp [hij],
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      unitary_mul_conjTranspose_eq_one hΨ, hspec]
  have hd_ne : ∀ i, s⁻¹ + (δ i : ℂ) ≠ 0 := fun i h0 ↦ h1sδ_ne i (by
    simpa [mul_add, mul_inv_cancel₀ hs_ne] using congr_arg (s * ·) h0)
  set E : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun i ↦ s / (1 + s * (δ i : ℂ))
  have hMinv : (s⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat)⁻¹ = Ψ * E * Ψᴴ := by
    rw [hM, unitary_diag_inv hΨ hd_ne]; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [E, Matrix.diagonal_apply_eq]; field_simp [hs_ne, h1sδ_ne i]
    · simp [E, hij]
  rw [hMinv, show star ν ⬝ᵥ (Ψ * E * Ψᴴ) *ᵥ ν = star (Ψᴴ *ᵥ ν) ⬝ᵥ E *ᵥ (Ψᴴ *ᵥ ν) by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
  simp only [dotProduct, E, Matrix.mulVec_diagonal, Pi.star_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_div]; congr 1; rw [mul_left_comm, star_mul_self_eq_norm_sq]; ring

/-- Integrability of `x ↦ exp(s ‖x + ν‖^2)` under `CN(0, covMat)` whenever `∀ i, s * δ i < 1`
(used in Section IV Chernoff bounds, eqs. (63)–(64), (68)–(69)). -/
theorem complexGaussian_quadForm_mgf_integrable {K : ℕ} {covMat Ψ : Matrix (Fin K) (Fin K) ℂ}
    {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (ν : Fin K → ℂ) {s : ℝ} (hs : ∀ i, s * δ i < 1) :
    Integrable (fun x : Fin K → ℂ ↦ Real.exp (s * ∑ i : Fin K, ‖x i + ν i‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure 0 covMat) := by
  refine (complexGaussian_quadForm_laplace_of_re_pos hδ hΨ hspec ν ((-s : ℝ) : ℂ) fun i ↦ by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]; linarith [hs i]).1.re.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  change (Complex.exp (-((-s : ℝ) : ℂ) * ((∑ i : Fin K, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ))).re = _
  rw [show -((-s : ℝ) : ℂ) * ((∑ i : Fin K, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ) =
    ((s * ∑ i : Fin K, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Exact real moment-generating function of a shifted complex Gaussian quadratic form
(eqs. (63)–(64), (68)–(69)): `E[exp(s ‖χ + ν‖^2)]` equals
`exp(-(∑ log(1 - s δ_i) + ∑ s |ζ_i|^2 / (s δ_i - 1)))`. -/
theorem complexGaussian_quadForm_mgf {K : ℕ} {covMat Ψ : Matrix (Fin K) (Fin K) ℂ}
    {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (ν : Fin K → ℂ) {s : ℝ} (hs : ∀ i, s * δ i < 1) :
    ∫ x : Fin K → ℂ, Real.exp (s * ∑ i : Fin K, ‖x i + ν i‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat) =
      Real.exp (-(∑ i : Fin K, Real.log (1 - s * δ i) +
        ∑ i : Fin K, s * ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (s * δ i - 1))) := by
  have hlap := (complexGaussian_quadForm_laplace_of_re_pos hδ hΨ hspec ν ((-s : ℝ) : ℂ) fun i ↦ by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]; linarith [hs i]).2
  rw [show ∫ x : Fin K → ℂ, Real.exp (s * ∑ i : Fin K, ‖x i + ν i‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat) =
      (∫ x : Fin K → ℂ, Complex.exp (-((-s : ℝ) : ℂ) * ((∑ i : Fin K, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ))
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat)).re by
    rw [show (fun x : Fin K → ℂ ↦
          Complex.exp (-((-s : ℝ) : ℂ) * ((∑ i : Fin K, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ))) =
        fun x ↦ Complex.ofRealCLM (Real.exp (s * ∑ i : Fin K, ‖x i + ν i‖ ^ 2)) by
      ext x; simp only [Complex.ofRealCLM_apply, Complex.ofReal_exp]; congr 1; push_cast; ring,
      Complex.ofRealCLM.integral_comp_comm
        (complexGaussian_quadForm_mgf_integrable hδ hΨ hspec ν hs),
      Complex.ofRealCLM_apply, Complex.ofReal_re], hlap,
    show (∏ i : Fin K, Complex.exp (-(((-s : ℝ) : ℂ) * ((‖(Ψᴴ *ᵥ ν) i‖ ^ 2 : ℝ) : ℂ)) /
          (1 + ((-s : ℝ) : ℂ) * (δ i : ℂ)))) =
        ((∏ i : Fin K, Real.exp (s * ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (1 - s * δ i)) : ℝ) : ℂ) by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
    show (∏ i : Fin K, (1 + ((-s : ℝ) : ℂ) * (δ i : ℂ))) = ((∏ i : Fin K, (1 - s * δ i) : ℝ) : ℂ) by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring,
    ← Complex.ofReal_div, Complex.ofReal_re,
    show (∏ i : Fin K, (1 - s * δ i)) = Real.exp (∑ i : Fin K, Real.log (1 - s * δ i)) by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (by linarith [hs i])).symm,
    ← Real.exp_sum, ← Real.exp_sub]
  congr 1; rw [show ∑ i : Fin K, s * ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (1 - s * δ i) =
      -(∑ i : Fin K, s * ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (s * δ i - 1)) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      field_simp [show s * δ i - 1 ≠ 0 by linarith [hs i], show 1 - s * δ i ≠ 0 by linarith [hs i]]
      ring]; ring

/-! ### 3. Near-User Bivariate Quadratic Form & Spectral Simplification (eqs. (39)–(47)) -/

/-- Diagonal matrix identity `A(s, t) + B(s, t) = (s + t) I` under `β_k^2 + β_{k̃}^2 = 1`
(eqs. (39)–(40)). -/
theorem diagA_add_diagB {K : ℕ} (k : Fin K) {βk βtk : ℝ} (hβ : βk ^ 2 + βtk ^ 2 = 1) (s t : ℂ) :
    diagA k βk s t + diagB k βtk s t = (s + t) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  rw [diagA_def, diagB_def]; ext i j; by_cases hij : i = j
  · subst hij; by_cases hik : i = k
    · subst hik; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, ↓reduceIte,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hβc : ((βk ^ 2 : ℝ) : ℂ) + ((βtk ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hβ
      linear_combination s * hβc
    · simp [hik]
  · simp [hij]

/-- Completion of the square for the bivariate near-user quadratic form (eq. (42) /
`eqn:identity_important`, for real `0 < s`, `0 < t` and positive definite `covMat`). -/
theorem bivariate_quadForm_complete_square {K : ℕ} (k : Fin K) {βk βtk : ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (μ x : Fin K → ℂ)
    {covMat : Matrix (Fin K) (Fin K) ℂ} (hC : covMat.PosDef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let sc : ℂ := (s : ℂ)
    let tc : ℂ := (t : ℂ)
    let Ξ : Matrix (Fin K) (Fin K) ℂ := (sc + tc) • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat⁻¹
    let ν : Fin K → ℂ := Ξ⁻¹ *ᵥ (diagA k βk sc tc *ᵥ μ)
    star (x + μ) ⬝ᵥ diagA k βk sc tc *ᵥ (x + μ) +
        star x ⬝ᵥ (diagB k βtk sc tc + covMat⁻¹) *ᵥ x =
      star (x + ν) ⬝ᵥ Ξ *ᵥ (x + ν) + phiQuad k βk βtk μ covMat sc tc := by
  intro sc tc Ξ ν
  have hΞ_pd : Ξ.PosDef := by
    simpa [Ξ, show sc + tc = ((s + t : ℝ) : ℂ) by simp [sc, tc]] using
      posDef_smul_one_add_inv hC (by linarith : 0 < s + t)
  have hΞ_det : IsUnit Ξ.det := isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hΞ_pd)
  have hΞ_mul_inv : Ξ * Ξ⁻¹ = 1 := Matrix.mul_nonsing_inv Ξ hΞ_det
  have hΞ_inv_mul : Ξ⁻¹ * Ξ = 1 := Matrix.nonsing_inv_mul Ξ hΞ_det
  have hA_herm : (diagA k βk sc tc).IsHermitian := by
    rw [diagA_def, Matrix.isHermitian_diagonal_iff]
    intro i; by_cases hi : i = k <;> simp [hi, sc, tc, IsSelfAdjoint, star_mul']
  have hAB : diagA k βk sc tc + (diagB k βtk sc tc + covMat⁻¹) = Ξ := by
    rw [← add_assoc, diagA_add_diagB k hβ sc tc]
  have hν_left : ∀ w : Fin K → ℂ, star ν ⬝ᵥ Ξ *ᵥ w = star μ ⬝ᵥ diagA k βk sc tc *ᵥ w := fun w ↦ by
    rw [show star ν = star μ ᵥ* (diagA k βk sc tc * Ξ⁻¹) by
      dsimp only [ν]; rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hA_herm.eq,
        hΞ_pd.inv.isHermitian.eq],
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hΞ_inv_mul, mul_one]
  rw [show phiQuad k βk βtk μ covMat sc tc =
      star μ ⬝ᵥ diagA k βk sc tc *ᵥ μ -
        star μ ⬝ᵥ (diagA k βk sc tc * Ξ⁻¹ * diagA k βk sc tc) *ᵥ μ by
    rw [phiQuad_def, eq_sub_of_add_eq' hAB, mul_sub, Matrix.mul_assoc (diagA k βk sc tc) Ξ⁻¹ Ξ,
      hΞ_inv_mul, mul_one, Matrix.sub_mulVec, dotProduct_sub]]
  simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [hν_left x, show star x ⬝ᵥ Ξ *ᵥ ν = star x ⬝ᵥ diagA k βk sc tc *ᵥ μ by
    dsimp only [ν]; rw [Matrix.mulVec_mulVec, hΞ_mul_inv, Matrix.one_mulVec],
    show star ν ⬝ᵥ Ξ *ᵥ ν = star μ ⬝ᵥ (diagA k βk sc tc * Ξ⁻¹ * diagA k βk sc tc) *ᵥ μ by
      rw [hν_left ν]; dsimp only [ν]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]]
  have hquad_x : star x ⬝ᵥ diagA k βk sc tc *ᵥ x +
      star x ⬝ᵥ (diagB k βtk sc tc + covMat⁻¹) *ᵥ x = star x ⬝ᵥ Ξ *ᵥ x := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hAB]
  linear_combination hquad_x

/-- Spectral simplification of `φ(s, t)` (`eqn:phi_simp`, line 552). -/
theorem phiQuad_eq_spectral_sum {K : ℕ} (k : Fin K) (βk βtk : ℝ) (μ : Fin K → ℂ)
    {covMat Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ}
    (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    {s t : ℂ} (hne : ∀ i, 1 + (s + t) * (δ i : ℂ) ≠ 0) :
    phiQuad k βk βtk μ covMat s t =
      ∑ i : Fin K,
        ((star μ ⬝ᵥ diagA k βk s t *ᵥ fun r ↦ Ψ r i) *
          ((δ i : ℂ) * (star (fun r ↦ Ψ r i) ⬝ᵥ diagB k βtk s t *ᵥ μ) +
            (star (fun r ↦ Ψ r i) ⬝ᵥ μ))) /
        (1 + (s + t) * (δ i : ℂ)) := by
  have hδc_ne : ∀ i, (δ i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hδ i).ne'
  have hCinv : covMat⁻¹ = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)⁻¹) * Ψᴴ := by
    rw [hspec]; exact unitary_diag_inv hΨ hδc_ne
  have hΞ : (s + t) • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat⁻¹ =
      Ψ * Matrix.diagonal (fun i ↦ (s + t) + (δ i : ℂ)⁻¹) * Ψᴴ := by
    rw [show Matrix.diagonal (fun i : Fin K ↦ (s + t) + (δ i : ℂ)⁻¹) =
        (s + t) • 1 + Matrix.diagonal (fun i ↦ (δ i : ℂ)⁻¹) by
        ext i j; by_cases h : i = j <;> simp [h],
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      unitary_mul_conjTranspose_eq_one hΨ, hCinv]
  have hdΞ_ne : ∀ i, (s + t) + (δ i : ℂ)⁻¹ ≠ 0 := fun i h0 ↦ hne i (by
    have hm := congr_arg (· * (δ i : ℂ)) h0
    simp only [add_mul, inv_mul_cancel₀ (hδc_ne i), zero_mul] at hm; linear_combination hm)
  set A := diagA k βk s t; set B := diagB k βtk s t
  set D1 : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun i ↦ (δ i : ℂ) / (1 + (s + t) * (δ i : ℂ))
  set D2 : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun i ↦ (1 : ℂ) / (1 + (s + t) * (δ i : ℂ))
  have hΞinv : ((s + t) • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat⁻¹)⁻¹ = Ψ * D1 * Ψᴴ := by
    rw [hΞ, unitary_diag_inv hΨ hdΞ_ne]; congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [D1, Matrix.diagonal_apply_eq]
      rw [inv_eq_iff_eq_inv, inv_div, add_div, mul_div_cancel_right₀ _ (hδc_ne i), one_div,
        add_comm]
    · simp [D1, h]
  have hmid : D1 * Ψᴴ * (B + covMat⁻¹) = D1 * Ψᴴ * B + D2 * Ψᴴ := by
    rw [mul_add, hCinv]; congr 1
    calc D1 * Ψᴴ * (Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)⁻¹) * Ψᴴ)
        = (D1 * (Ψᴴ * Ψ) * Matrix.diagonal (fun i ↦ (δ i : ℂ)⁻¹)) * Ψᴴ := by simp [Matrix.mul_assoc]
      _ = D2 * Ψᴴ := by
          rw [hΨ, mul_one]; congr 1; rw [Matrix.diagonal_mul_diagonal]; ext i j
          by_cases h : i = j
          · subst h; simp only [D2, Matrix.diagonal_apply_eq]; field_simp [hδc_ne i, hne i]
          · simp [D2, h]
  rw [phiQuad_def, hΞinv, show A * (Ψ * D1 * Ψᴴ) * (B + covMat⁻¹) =
      (A * Ψ) * (D1 * Ψᴴ * B + D2 * Ψᴴ) by
    rw [← hmid]; simp [Matrix.mul_assoc], ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  change ∑ i : Fin K, (star μ ᵥ* (A * Ψ)) i * ((D1 * Ψᴴ * B + D2 * Ψᴴ) *ᵥ μ) i = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.add_mulVec, Pi.add_apply,
    show (star μ ᵥ* (A * Ψ)) i = star μ ⬝ᵥ A *ᵥ fun r ↦ Ψ r i by
      simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum],
    show ((D1 * Ψᴴ * B) *ᵥ μ) i =
      ((δ i : ℂ) / (1 + (s + t) * (δ i : ℂ))) * (star (fun r ↦ Ψ r i) ⬝ᵥ B *ᵥ μ) by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; dsimp only [D1]; rw [Matrix.mulVec_diagonal]
      congr 1; rw [← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply],
    show ((D2 * Ψᴴ) *ᵥ μ) i = ((1 : ℂ) / (1 + (s + t) * (δ i : ℂ))) * (star (fun r ↦ Ψ r i) ⬝ᵥ μ) by
      rw [← Matrix.mulVec_mulVec]; dsimp only [D2]; rw [Matrix.mulVec_diagonal]; congr 1]
  ring

private lemma isHermitian_quad_re_eq {K : ℕ} {M : Matrix (Fin K) (Fin K) ℂ}
    (hM : M.IsHermitian) (x : Fin K → ℂ) :
    ((star x ⬝ᵥ M *ᵥ x).re : ℂ) = star x ⬝ᵥ M *ᵥ x :=
  Complex.conj_eq_iff_re.mp (by
    rw [← Complex.star_def, show star (star x ⬝ᵥ M *ᵥ x) = star (M *ᵥ x) ⬝ᵥ x by
      simp [dotProduct, mul_comm], Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec])

private lemma quadForm_near_decomp {K : ℕ} (k : Fin K) (βk βtk : ℝ) (μ x : Fin K → ℂ) (s t : ℂ) :
    star (x + μ) ⬝ᵥ diagA k βk s t *ᵥ (x + μ) + star x ⬝ᵥ diagB k βtk s t *ᵥ x =
      s * ((βtk ^ 2 * ‖x k‖ ^ 2 + βk ^ 2 * ‖μ k + x k‖ ^ 2 +
            ∑ i ∈ Finset.univ.erase k, ‖μ i + x i‖ ^ 2 : ℝ) : ℂ) +
      t * ((‖x k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖μ i + x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [diagA_def, diagB_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hk : star (x k + μ k) * (s * ((βk ^ 2 : ℝ) : ℂ) * (x k + μ k)) +
      star (x k) * ((s * ((βtk ^ 2 : ℝ) : ℂ) + t) * x k) =
      s * (((βtk ^ 2 * ‖x k‖ ^ 2 + βk ^ 2 * ‖μ k + x k‖ ^ 2 : ℝ) : ℂ)) +
        t * ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star (x k + μ k) * (s * ((βk ^ 2 : ℝ) : ℂ) * (x k + μ k)) =
          s * ((βk ^ 2 : ℝ) : ℂ) * (star (μ k + x k) * (μ k + x k)) by
          rw [add_comm (x k) (μ k)]; ring,
      show star (x k) * ((s * ((βtk ^ 2 : ℝ) : ℂ) + t) * x k) =
        (s * ((βtk ^ 2 : ℝ) : ℂ) + t) * (star (x k) * x k) by ring,
      star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]; push_cast; ring
  have hrest : ∑ i ∈ Finset.univ.erase k,
      (star (x i + μ i) * ((if i = k then s * ((βk ^ 2 : ℝ) : ℂ) else s + t) * (x i + μ i)) +
        star (x i) * ((if i = k then s * ((βtk ^ 2 : ℝ) : ℂ) + t else 0) * x i)) =
      (s + t) * ((∑ i ∈ Finset.univ.erase k, ‖μ i + x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte, zero_mul, mul_zero, add_zero]
    rw [show star (x i + μ i) * ((s + t) * (x i + μ i)) =
      (s + t) * (star (μ i + x i) * (μ i + x i)) by rw [add_comm (x i) (μ i)]; ring,
      star_mul_self_eq_norm_sq]
  simp only [↓reduceIte, hk, hrest]; push_cast; ring

private lemma nearUser_bivariate_gaussian_integral_real {K : ℕ} (k : Fin K) {βk βtk : ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (μ : Fin K → ℂ)
    {covMat Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ}
    (hC : covMat.PosDef) (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ x : Fin K → ℂ,
        Complex.exp (-(star (x + μ) ⬝ᵥ diagA k βk (s : ℂ) (t : ℂ) *ᵥ (x + μ) +
          star x ⬝ᵥ diagB k βtk (s : ℂ) (t : ℂ) *ᵥ x))
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat) =
      Complex.exp (-phiQuad k βk βtk μ covMat (s : ℂ) (t : ℂ)) /
        ∏ i : Fin K, (1 + ((s : ℂ) + (t : ℂ)) * (δ i : ℂ)) := by
  set sc : ℂ := (s : ℂ); set tc : ℂ := (t : ℂ)
  set Ξ : Matrix (Fin K) (Fin K) ℂ := (sc + tc) • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat⁻¹
  set ν : Fin K → ℂ := Ξ⁻¹ *ᵥ (diagA k βk sc tc *ᵥ μ)
  have hΞ_pd : Ξ.PosDef := by
    simpa [Ξ, show sc + tc = ((s + t : ℝ) : ℂ) by simp [sc, tc]] using
      posDef_smul_one_add_inv hC (by linarith : 0 < s + t)
  have hΞinv_pd : Ξ⁻¹.PosDef := hΞ_pd.inv
  have hC_ne : covMat.det ≠ 0 := posDef_det_ne_zero hC
  have hΞ_ne : Ξ.det ≠ 0 := posDef_det_ne_zero hΞ_pd
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hC,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_properComplexGaussianPDF 0 covMat)
      (Filter.Eventually.of_forall fun x ↦
        (TauCeti.Probability.properComplexGaussianPDF_ne_top 0 covMat x).lt_top)]
  have hdetC_eq : (covMat.det.re : ℂ) = covMat.det := by
    rw [hspec, det_unitary_diag hΨ, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hdetΞ_prod := det_one_add_smul_covMat hδ hΨ hspec (sc + tc)
  have hdetΞ_real : (Ξ.det.re : ℂ) = Ξ.det := by
    have h1 : covMat.det * Ξ.det = ((∏ i : Fin K, (1 + (s + t) * δ i) : ℝ) : ℂ) := by
      rw [hdetΞ_prod.1, hdetΞ_prod.2, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [sc, tc]
    rw [show Ξ.det = (((∏ i : Fin K, (1 + (s + t) * δ i)) / covMat.det.re : ℝ) : ℂ) by
      rw [Complex.ofReal_div, hdetC_eq, eq_div_iff hC_ne, mul_comm, h1], Complex.ofReal_re]
  have hdetΞinv : (Ξ⁻¹.det.re : ℂ) = Ξ⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← hdetΞ_real, ← Complex.ofReal_inv,
      Complex.ofReal_re]
  have hintegrand : ∀ x : Fin K → ℂ,
      (TauCeti.Probability.properComplexGaussianPDF 0 covMat x).toReal •
        Complex.exp (-(star (x + μ) ⬝ᵥ diagA k βk sc tc *ᵥ (x + μ) +
          star x ⬝ᵥ diagB k βtk sc tc *ᵥ x)) =
      (Complex.exp (-phiQuad k βk βtk μ covMat sc tc) / (covMat.det * Ξ.det)) *
        Complex.ofRealCLM (TauCeti.Probability.properComplexGaussianPDFReal (-ν) Ξ⁻¹ x) :=
    fun x ↦ by
    rw [TauCeti.Probability.toReal_properComplexGaussianPDF, Complex.real_smul,
      Complex.ofRealCLM_apply, TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 x hC,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef (-ν) x hΞinv_pd]
    have hquadΞ_re : ((star (x - -ν) ⬝ᵥ (Ξ⁻¹)⁻¹ *ᵥ (x - -ν)).re : ℂ) =
        star (x + ν) ⬝ᵥ Ξ *ᵥ (x + ν) := by
      rw [sub_neg_eq_add, Matrix.nonsing_inv_nonsing_inv Ξ (isUnit_iff_ne_zero.mpr hΞ_ne)]
      exact isHermitian_quad_re_eq hΞ_pd.isHermitian (x + ν)
    have hcs := bivariate_quadForm_complete_square k hβ μ x hC hs ht
    have hsplit : star x ⬝ᵥ (diagB k βtk sc tc + covMat⁻¹) *ᵥ x =
        star x ⬝ᵥ diagB k βtk sc tc *ᵥ x + star x ⬝ᵥ covMat⁻¹ *ᵥ x := by
      rw [Matrix.add_mulVec, dotProduct_add]
    simp only [sub_zero, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_pow, isHermitian_quad_re_eq hC.inv.isHermitian x,
      hquadΞ_re, hdetC_eq, hdetΞinv]
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_mul_eq_mul_div, ← Complex.exp_add,
      show -(star x ⬝ᵥ covMat⁻¹ *ᵥ x) +
          -(star (x + μ) ⬝ᵥ diagA k βk sc tc *ᵥ (x + μ) + star x ⬝ᵥ diagB k βtk sc tc *ᵥ x) =
          -phiQuad k βk βtk μ covMat sc tc + -(star (x + ν) ⬝ᵥ Ξ *ᵥ (x + ν)) by
        linear_combination -hcs + hsplit, Complex.exp_add]
    field_simp [(pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) :
      ((Real.pi : ℂ) ^ Fintype.card (Fin K)) ≠ 0), hC_ne, hΞ_ne]
  simp_rw [hintegrand]
  rw [integral_const_mul, Complex.ofRealCLM.integral_comp_comm
      (TauCeti.Probability.integrable_properComplexGaussianPDFReal (-ν) Ξ⁻¹),
    TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one (-ν) hΞinv_pd,
    Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, hdetΞ_prod.1, hdetΞ_prod.2]

private lemma differentiableOn_prob_laplace_param {α : Type*} [MeasurableSpace α]
    (Pμ : Measure α) [IsProbabilityMeasure Pμ] {Q1 Q2 : α → ℝ}
    (hQ1_meas : Measurable Q1) (hQ2_meas : Measurable Q2)
    (hQ1_nn : ∀ x, 0 ≤ Q1 x) (hQ2_nn : ∀ x, 0 ≤ Q2 x) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ x, Complex.exp (-(z * (Q1 x : ℂ) + w * (Q2 x : ℂ))) ∂Pμ)
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀; change 0 < z₀.re at hz₀
  set ε : ℝ := z₀.re / 2
  have hε : 0 < ε := half_pos hz₀
  let F : ℂ → α → ℂ := fun z x ↦ Complex.exp (-(z * (Q1 x : ℂ) + w * (Q2 x : ℂ)))
  have hmeasF : ∀ z, AEStronglyMeasurable (F z) Pμ := fun z ↦
    (Complex.continuous_exp.measurable.comp (((measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp hQ1_meas)).add (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp hQ2_meas))).neg)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z x ↦ -(Q1 x : ℂ) * F z x)
    (Metric.ball_mem_nhds z₀ hε) (Filter.Eventually.of_forall hmeasF) ?_ ?_ ?_
    (integrable_const ε⁻¹) ?_).2.differentiableAt.differentiableWithinAt
  · refine (integrable_const (1 : ℝ)).mono' (hmeasF z₀) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [Complex.norm_exp, show (-(z₀ * (Q1 x : ℂ) + w * (Q2 x : ℂ))).re =
      -(z₀.re * Q1 x + w.re * Q2 x) by simp [Complex.mul_re]]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hQ1_nn x, hQ2_nn x])
  · exact ((Complex.continuous_ofReal.measurable.comp hQ1_meas).neg.aestronglyMeasurable).mul
      (hmeasF z₀)
  · refine Filter.Eventually.of_forall fun x z hz ↦ ?_
    have hball : ‖z - z₀‖ < z₀.re / 2 := by simpa [Complex.dist_eq, ε] using Metric.mem_ball.mp hz
    have hdist : |z.re - z₀.re| ≤ ‖z - z₀‖ := by simpa using Complex.abs_re_le_norm (z - z₀)
    have hz_re : ε ≤ z.re := by dsimp only [ε]; linarith [(abs_le.mp hdist).1]
    dsimp only [F]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hQ1_nn x), Complex.norm_exp,
      show (-(z * (Q1 x : ℂ) + w * (Q2 x : ℂ))).re = -(z.re * Q1 x + w.re * Q2 x) by
        simp [Complex.mul_re]]
    refine le_trans (mul_le_mul_of_nonneg_left (show Real.exp (-(z.re * Q1 x + w.re * Q2 x)) ≤
      Real.exp (-(ε * Q1 x)) from Real.exp_le_exp.mpr (by nlinarith [hQ1_nn x, hQ2_nn x]))
      (hQ1_nn x)) ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc Q1 x = ε⁻¹ * (ε * Q1 x) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * Real.exp (ε * Q1 x) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (ε * Q1 x)]) (inv_nonneg.mpr hε.le)
  · refine Filter.Eventually.of_forall fun x z _ ↦ ?_
    have hexp := (((by simpa using (hasDerivAt_id z).mul_const (Q1 x : ℂ) :
      HasDerivAt (fun u : ℂ ↦ u * (Q1 x : ℂ)) (Q1 x : ℂ) z).add_const
        (w * (Q2 x : ℂ))).fun_neg).cexp
    rwa [mul_comm (F z x)] at hexp

private lemma eq_on_rightHalfPlane_of_eq_posReal {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (hreal : ∀ r : ℝ, 0 < r → f (r : ℂ) = g (r : ℂ)) :
    Set.EqOn f g {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := fun a ha b hb x y hx hy hxy ↦ by
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im] at ha hb ⊢
    rcases eq_or_lt_of_le hx with rfl | hx'
    · rw [show y = 1 by linarith]; linarith
    · nlinarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (hf.analyticOnNhd hopen) (hg.analyticOnNhd hopen) hconv.isPreconnected (z₀ := (1 : ℂ))
    (by simp) ?_
  rw [Filter.frequently_iff]; intro U hU
  rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨ε, hε, hsub⟩
  refine ⟨((1 + ε / 2 : ℝ) : ℂ), hsub ⟨?_, fun heq ↦ by
    have := congr_arg Complex.re heq; simp at this; linarith⟩, hreal (1 + ε / 2) (by linarith)⟩
  rw [Metric.mem_ball, Complex.dist_eq,
    show (((1 + ε / 2 : ℝ) : ℂ) - 1) = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

private lemma differentiableOn_spectral_rhs {K : ℕ} (k : Fin K) (βk βtk : ℝ) (μ : Fin K → ℂ)
    {Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i)
    {fs ft : ℂ → ℂ} (hfs : Differentiable ℂ fs) (hft : Differentiable ℂ ft)
    (hpos : ∀ z : ℂ, 0 < z.re → 0 < (fs z + ft z).re) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦
        Complex.exp (-(∑ i : Fin K,
          ((star μ ⬝ᵥ diagA k βk (fs z) (ft z) *ᵥ fun r ↦ Ψ r i) *
            ((δ i : ℂ) * (star (fun r ↦ Ψ r i) ⬝ᵥ diagB k βtk (fs z) (ft z) *ᵥ μ) +
              (star (fun r ↦ Ψ r i) ⬝ᵥ μ))) /
          (1 + (fs z + ft z) * (δ i : ℂ)))) /
        ∏ i : Fin K, (1 + (fs z + ft z) * (δ i : ℂ)))
      {z : ℂ | 0 < z.re} := by
  intro z hz
  have hne : ∀ i, 1 + (fs z + ft z) * (δ i : ℂ) ≠ 0 :=
    fun i ↦ one_add_mul_ne_zero (hpos z hz) (hδ i)
  have hA_diff : ∀ i, DifferentiableAt ℂ
      (fun u ↦ star μ ⬝ᵥ diagA k βk (fs u) (ft u) *ᵥ fun r ↦ Ψ r i) z := fun i ↦ by
    simp only [diagA_def, dotProduct, Matrix.mulVec_diagonal]
    exact DifferentiableAt.fun_sum fun j _ ↦ by
      by_cases hj : j = k <;> simp only [hj, ↓reduceIte] <;> fun_prop
  have hB_diff : ∀ i, DifferentiableAt ℂ
      (fun u ↦ star (fun r ↦ Ψ r i) ⬝ᵥ diagB k βtk (fs u) (ft u) *ᵥ μ) z := fun i ↦ by
    simp only [diagB_def, dotProduct, Matrix.mulVec_diagonal]
    exact DifferentiableAt.fun_sum fun j _ ↦ by
      by_cases hj : j = k <;> simp only [hj, ↓reduceIte] <;> fun_prop
  have h1st : ∀ i, DifferentiableAt ℂ (fun u ↦ 1 + (fs u + ft u) * (δ i : ℂ)) z :=
    fun i ↦ by fun_prop
  exact (((DifferentiableAt.fun_sum fun i _ ↦
      ((hA_diff i).mul (((differentiableAt_const _).mul (hB_diff i)).add
        (differentiableAt_const _))).div (h1st i) (hne i)).neg.cexp).div
    (DifferentiableAt.fun_finsetProd fun i _ ↦ h1st i)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i)).differentiableWithinAt

/-- Complex Gaussian bivariate quadratic-form integral on `0 < s.re, 0 < t.re` (`eqn:kappa_rewri`,
lines 536–537), proved on positive reals via completion of the square and extended by the identity
theorem. -/
theorem nearUser_bivariate_gaussian_integral {K : ℕ} (k : Fin K) {βk βtk : ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (μ : Fin K → ℂ)
    {covMat Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ}
    (hC : covMat.PosDef) (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    ∫ x : Fin K → ℂ,
        Complex.exp (-(star (x + μ) ⬝ᵥ diagA k βk s t *ᵥ (x + μ) +
          star x ⬝ᵥ diagB k βtk s t *ᵥ x))
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat) =
      Complex.exp (-phiQuad k βk βtk μ covMat s t) /
        ∏ i : Fin K, (1 + (s + t) * (δ i : ℂ)) := by
  let Q1 : (Fin K → ℂ) → ℝ := fun x ↦
    βtk ^ 2 * ‖x k‖ ^ 2 + βk ^ 2 * ‖μ k + x k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖μ i + x i‖ ^ 2
  let Q2 : (Fin K → ℂ) → ℝ := fun x ↦ ‖x k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖μ i + x i‖ ^ 2
  have hQ1_m : Measurable Q1 := Continuous.measurable (by fun_prop)
  have hQ2_m : Measurable Q2 := Continuous.measurable (by fun_prop)
  let rhs : ℂ → ℂ → ℂ := fun z w ↦
    Complex.exp (-(∑ i : Fin K,
      ((star μ ⬝ᵥ diagA k βk z w *ᵥ fun r ↦ Ψ r i) *
        ((δ i : ℂ) * (star (fun r ↦ Ψ r i) ⬝ᵥ diagB k βtk z w *ᵥ μ) +
          (star (fun r ↦ Ψ r i) ⬝ᵥ μ))) / (1 + (z + w) * (δ i : ℂ)))) /
    ∏ i : Fin K, (1 + (z + w) * (δ i : ℂ))
  have hne_st : ∀ z w : ℂ, 0 < z.re → 0 < w.re → ∀ i, 1 + (z + w) * (δ i : ℂ) ≠ 0 :=
    fun z w hz hw i ↦ one_add_mul_ne_zero (by simp only [Complex.add_re]; linarith) (hδ i)
  rw [show Complex.exp (-phiQuad k βk βtk μ covMat s t) /
      ∏ i : Fin K, (1 + (s + t) * (δ i : ℂ)) = rhs s t by
    dsimp only [rhs]; rw [← phiQuad_eq_spectral_sum k βk βtk μ hδ hΨ hspec (hne_st s t hs ht)]]
  have hstep1 : ∀ tr : ℝ, 0 < tr →
      ∫ x : Fin K → ℂ,
          Complex.exp (-(star (x + μ) ⬝ᵥ diagA k βk s (tr : ℂ) *ᵥ (x + μ) +
            star x ⬝ᵥ diagB k βtk s (tr : ℂ) *ᵥ x))
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat) = rhs s (tr : ℂ) := by
    intro tr htr
    have htr_re : 0 < ((tr : ℂ)).re := by simpa using htr
    have hdiffL : DifferentiableOn ℂ (fun z : ℂ ↦ ∫ x : Fin K → ℂ,
        Complex.exp (-(star (x + μ) ⬝ᵥ diagA k βk z (tr : ℂ) *ᵥ (x + μ) +
          star x ⬝ᵥ diagB k βtk z (tr : ℂ) *ᵥ x))
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat)) {z : ℂ | 0 < z.re} := by
      convert differentiableOn_prob_laplace_param
        (TauCeti.Probability.properComplexGaussianMeasure 0 covMat) hQ1_m hQ2_m
        (fun _ ↦ by dsimp only [Q1]; positivity) (fun _ ↦ by dsimp only [Q2]; positivity)
        htr_re using 2 with z
      congr 1; ext x; rw [quadForm_near_decomp]
    have hdiffR : DifferentiableOn ℂ (fun z ↦ rhs z (tr : ℂ)) {z : ℂ | 0 < z.re} :=
      differentiableOn_spectral_rhs k βk βtk μ hδ differentiable_id (differentiable_const _)
        fun z hz ↦ by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    refine eq_on_rightHalfPlane_of_eq_posReal hdiffL hdiffR (fun sr hsr ↦ ?_) hs
    rw [nearUser_bivariate_gaussian_integral_real k hβ μ hC hδ hΨ hspec hsr htr]
    dsimp only [rhs]
    rw [← phiQuad_eq_spectral_sum k βk βtk μ hδ hΨ hspec
      (hne_st (sr : ℂ) (tr : ℂ) (by simpa using hsr) htr_re)]
  have hdiffL2 : DifferentiableOn ℂ (fun w : ℂ ↦ ∫ x : Fin K → ℂ,
      Complex.exp (-(star (x + μ) ⬝ᵥ diagA k βk s w *ᵥ (x + μ) +
        star x ⬝ᵥ diagB k βtk s w *ᵥ x))
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat)) {w : ℂ | 0 < w.re} := by
    convert differentiableOn_prob_laplace_param
      (TauCeti.Probability.properComplexGaussianMeasure 0 covMat) hQ2_m hQ1_m
      (fun _ ↦ by dsimp only [Q2]; positivity) (fun _ ↦ by dsimp only [Q1]; positivity)
      hs using 2 with w
    congr 1; ext x; rw [quadForm_near_decomp, add_comm]
  have hdiffR2 : DifferentiableOn ℂ (fun w ↦ rhs s w) {w : ℂ | 0 < w.re} :=
    differentiableOn_spectral_rhs k βk βtk μ hδ (differentiable_const _) differentiable_id
      fun w hw ↦ by simp only [Complex.add_re]; linarith
  exact eq_on_rightHalfPlane_of_eq_posReal hdiffL2 hdiffR2 hstep1 ht

/-! ### 4. Laplace Transform & Bromwich Inversion Formulas (eqs. (21) & (47)) -/

/-- Half-plane analyticity and quadratic decay `HasHalfPlaneDecay 0 0` of the far-user Laplace
integrand `laplaceFar` (eq. (21)). -/
theorem laplaceFar_hasHalfPlaneDecay {K : ℕ} (hK : 0 < K) {δ : Fin K → ℝ} (hδ : ∀ i, 0 < δ i)
    (ζ : Fin K → ℂ) {lamB ω d α : ℝ} (hlam : 0 ≤ lamB) (hω : 0 ≤ ω) (hα : 2 < α) :
    HasHalfPlaneDecay 0 0 (laplaceFar δ ζ lamB ω d α) := by
  rw [hasHalfPlaneDecay_iff]
  have h1sδ_ne : ∀ z : ℂ, 0 < z.re → ∀ i, 1 + z * (δ i : ℂ) ≠ 0 :=
    fun z hz i ↦ one_add_mul_ne_zero hz (hδ i)
  refine ⟨fun z hz ↦ ?_, fun σ₁ hσ₁ ↦ ?_⟩
  · have hden_ne : z * ∏ i : Fin K, (1 + z * (δ i : ℂ)) ≠ 0 :=
      mul_ne_zero (ne_zero_of_re_pos hz) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h1sδ_ne z hz i)
    rw [show laplaceFar δ ζ lamB ω d α = fun s ↦
      ((∏ i : Fin K, Complex.exp (-(s * ((‖ζ i‖ ^ 2 : ℝ) : ℂ)) / (1 + s * (δ i : ℂ)))) *
        Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) /
      (s * ∏ i : Fin K, (1 + s * (δ i : ℂ))) by ext s; exact laplaceFar_def ..]
    exact (((DifferentiableAt.fun_finsetProd fun i _ ↦
        ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ -(s * ((‖ζ i‖ ^ 2 : ℝ) : ℂ))) z).div
          (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ 1 + s * (δ i : ℂ)) z)
          (h1sδ_ne z hz i)).cexp).fun_mul
      (((differentiableAt_const _).fun_mul
        (differentiableAt_fun_id.cpow_const (Or.inl hz))).cexp)).fun_div
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ s * ∏ i : Fin K, (1 + s * (δ i : ℂ))) z)
      hden_ne).differentiableWithinAt
  · let i₀ : Fin K := ⟨0, hK⟩
    have hδ0 : 0 < δ i₀ := hδ i₀
    refine ⟨((1 + σ₁) / σ₁) ^ 2 / δ i₀, by positivity, fun z hz ↦ ?_⟩
    have hz_re : 0 < z.re := lt_of_lt_of_le hσ₁ hz
    have hz_ne := ne_zero_of_re_pos hz_re
    have hnorm_ge : σ₁ ≤ ‖z‖ := le_trans hz (Complex.re_le_norm z)
    rw [laplaceFar_def, norm_div, norm_mul, norm_mul, norm_prod, norm_prod]
    have hprod_le : (∏ i : Fin K,
        ‖Complex.exp (-(z * ((‖ζ i‖ ^ 2 : ℝ) : ℂ)) / (1 + z * (δ i : ℂ)))‖) ≤ 1 :=
      (Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
        (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
          le_trans (mul_le_mul_of_nonneg_right ha.2 hb.1) (by simpa using hb.2)⟩)
        ⟨zero_le_one, le_rfl⟩ (fun i _ ↦ ⟨norm_nonneg _, by
          rw [Complex.norm_exp, Real.exp_le_one_iff,
            show -(z * ((‖ζ i‖ ^ 2 : ℝ) : ℂ)) / (1 + z * (δ i : ℂ)) =
              -((‖ζ i‖ ^ 2 : ℝ) : ℂ) * (z / (1 + z * (δ i : ℂ))) by ring]
          have hdiv_re : 0 ≤ (z / (1 + z * (δ i : ℂ))).re := by
            rw [Complex.div_re, ← add_div]; refine div_nonneg ?_ (Complex.normSq_nonneg _)
            simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im,
              Complex.mul_im, zero_add]; nlinarith [hδ i, sq_nonneg z.re, sq_nonneg z.im]
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, neg_mul]; nlinarith [sq_nonneg ‖ζ i‖]⟩)).2
    have hexp2_le :
        ‖Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * z ^ ((2 / α : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hcpow_re : 0 ≤ (z ^ ((2 / α : ℝ) : ℂ)).re := by
        rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re,
          show (Complex.log z * ((2 / α : ℝ) : ℂ)).im = (2 / α) * z.arg by
            simp [Complex.mul_im, Complex.log_im, mul_comm]]
        refine mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)).le
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) (by linarith))]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          ((div_lt_one (by linarith)).mpr hα).le (abs_nonneg _))
          (by simpa using Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re))
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, neg_mul]; nlinarith [show 0 ≤ Real.pi * lamB * ω * d ^ 2 by positivity]
    have hge_one : ∀ i : Fin K, 1 ≤ ‖1 + z * (δ i : ℂ)‖ := fun i ↦
      le_trans (by simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]; linarith [mul_pos hz_re (hδ i)])
        (Complex.re_le_norm _)
    have hprod_ge : ‖1 + z * (δ i₀ : ℂ)‖ ≤ ∏ i : Fin K, ‖1 + z * (δ i : ℂ)‖ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      exact le_mul_of_one_le_right (norm_nonneg _) (Finset.prod_induction _
        (fun x : ℝ ↦ (1 : ℝ) ≤ x) (fun _ _ _ _ ↦ by nlinarith) le_rfl fun i _ ↦ hge_one i)
    have hdi0_le : δ i₀ * ‖z‖ ≤ ‖1 + z * (δ i₀ : ℂ)‖ := by
      have hsq : (δ i₀ * ‖z‖) ^ 2 ≤ ‖1 + z * (δ i₀ : ℂ)‖ ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
          zero_add]; nlinarith [hδ0]
      nlinarith [norm_nonneg (1 + z * (δ i₀ : ℂ)), mul_nonneg hδ0.le (norm_nonneg z)]
    have hden_ge : δ i₀ * (σ₁ / (1 + σ₁)) ^ 2 * (1 + ‖z‖) ^ 2 ≤
        ‖z‖ * ∏ i : Fin K, ‖1 + z * (δ i : ℂ)‖ := by
      have h2 := pow_le_pow_left₀ (by positivity) (show (σ₁ / (1 + σ₁)) * (1 + ‖z‖) ≤ ‖z‖ by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith) 2
      calc δ i₀ * (σ₁ / (1 + σ₁)) ^ 2 * (1 + ‖z‖) ^ 2
          = δ i₀ * ((σ₁ / (1 + σ₁)) * (1 + ‖z‖)) ^ 2 := by ring
        _ ≤ ‖z‖ * (δ i₀ * ‖z‖) := by nlinarith [mul_le_mul_of_nonneg_left h2 hδ0.le]
        _ ≤ ‖z‖ * ∏ i : Fin K, ‖1 + z * (δ i : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (le_trans hdi0_le hprod_ge) (norm_nonneg z)
    refine (le_trans (div_le_div_of_nonneg_right (by
        nlinarith [Finset.prod_nonneg (s := Finset.univ) (fun i _ ↦ norm_nonneg
          (Complex.exp (-(z * ((‖ζ i‖ ^ 2 : ℝ) : ℂ)) / (1 + z * (δ i : ℂ))))),
          norm_nonneg (Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) *
            z ^ ((2 / α : ℝ) : ℂ)))])
      (mul_pos (norm_pos_iff.mpr hz_ne) (Finset.prod_pos fun i _ ↦ by linarith [hge_one i])).le)
      (one_div_le_one_div_of_le (by positivity) hden_ge)).trans (le_of_eq ?_)
    field_simp [hσ₁.ne', (show 1 + σ₁ ≠ 0 by linarith), hδ0.ne',
      (show (1 + ‖z‖) ^ 2 ≠ 0 by positivity)]

private lemma integral_Ioi_ite_cexp_neg_mul {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 ≤ a) :
    ∫ τ in Set.Ioi (0 : ℝ), (if a ≤ τ then Complex.exp (-s * (τ : ℂ)) else 0) =
      s⁻¹ * Complex.exp (-s * (a : ℂ)) := by
  have hs_ne := ne_zero_of_re_pos hs
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ici a =ᵐ[volume] Set.Ioi a := by
    rcases eq_or_lt_of_le ha with rfl | hpos
    · rw [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
    · rw [show Set.Ioi (0 : ℝ) ∩ Set.Ici a = Set.Ici a by
        ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici, and_iff_right_iff_imp]
        intro hle; linarith]; exact Ioi_ae_eq_Ici.symm
  rw [show (fun τ : ℝ ↦ if a ≤ τ then Complex.exp (-s * (τ : ℂ)) else 0) =
      Set.indicator (Set.Ici a) (fun τ ↦ Complex.exp (-s * (τ : ℂ))) by ext τ; simp [Set.indicator],
    setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset]
  let f : ℝ → ℂ := fun τ ↦ -s⁻¹ * Complex.exp (-s * (τ : ℂ))
  have hderiv : ∀ τ ∈ Set.Ici a, HasDerivAt f (Complex.exp (-s * (τ : ℂ))) τ := fun τ _ ↦ by
    have h2 := ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-s) :
      HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) τ).cexp).const_mul (-s⁻¹)
    rwa [show -s⁻¹ * (Complex.exp (-s * (τ : ℂ)) * (-s)) = Complex.exp (-s * (τ : ℂ)) by
      field_simp [hs_ne]] at h2
  have hint : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ))) (Set.Ioi a) :=
    (integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) a).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun τ ↦ by rw [Complex.norm_exp]; simp [Complex.mul_re])
  have htend : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [show ∀ τ : ℝ, ‖f τ‖ = ‖s⁻¹‖ * Real.exp (-s.re * τ) by
      intro τ; simp [f, Complex.norm_exp, Complex.mul_re]]
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith : -s.re < 0) tendsto_id)).const_mul ‖s⁻¹‖
  simpa [f] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

private lemma integral_Ioi_cexp_neg_mul_prob_inter {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas] {E : Set Ω} (hE : MeasurableSet E)
    {Z : Ω → ℝ} (hZ : Measurable Z) (hZ_nn : ∀ o, 0 ≤ Z o) {s : ℂ} (hs : 0 < s.re) :
    ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) *
        ((Pmeas.real (E ∩ {o | Z o ≤ τ}) : ℝ) : ℂ) =
      s⁻¹ * ∫ o, Set.indicator E (fun o ↦ Complex.exp (-s * (Z o : ℂ))) o ∂Pmeas := by
  classical
  simp_rw [show ∀ τ : ℝ, Complex.exp (-s * (τ : ℂ)) * ((Pmeas.real (E ∩ {o | Z o ≤ τ}) : ℝ) : ℂ) =
      ∫ o, (if o ∈ E ∧ Z o ≤ τ then Complex.exp (-s * (τ : ℂ)) else 0) ∂Pmeas by
    intro τ; rw [show ((Pmeas.real (E ∩ {o | Z o ≤ τ}) : ℝ) : ℂ) =
        ∫ o, Set.indicator (E ∩ {o | Z o ≤ τ}) (fun _ ↦ (1 : ℂ)) o ∂Pmeas by
      rw [integral_indicator_const (1 : ℂ) (hE.inter (measurableSet_le hZ measurable_const)),
        Complex.real_smul, mul_one], ← integral_const_mul]
    congr 1; ext o; by_cases h : o ∈ E ∧ Z o ≤ τ <;> simp [Set.indicator, h]]
  have hint : Integrable (fun p : ℝ × Ω ↦
      if p.2 ∈ E ∧ Z p.2 ≤ p.1 then Complex.exp (-s * (p.1 : ℂ)) else 0)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod Pmeas) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).mul_prod
      (integrable_const (1 : ℝ))).mono'
      ((Measurable.ite ((measurable_snd hE).inter (measurableSet_le (hZ.comp measurable_snd)
        measurable_fst)) (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)))
        measurable_const).aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ by
          split_ifs <;> simp [Complex.norm_exp, Complex.mul_re, (Real.exp_pos _).le])
  rw [MeasureTheory.integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o ↦ ?_)
  by_cases ho : o ∈ E
  · simpa [Set.indicator, ho] using integral_Ioi_ite_cexp_neg_mul hs (hZ_nn o)
  · simp [Set.indicator, ho]

/-- Laplace transform of the CDF of a nonnegative random variable `X ≥ 0`:
`∫_{0}^{∞} e^{-s τ} P(X ≤ τ) dτ = s⁻¹ E[e^{-s X}]` for `0 < s.re`. -/
theorem laplace_cdf_nonneg_eq {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] {X : Ω → ℝ} (hX : AEMeasurable X Pmeas) (hX_nn : ∀ ω, 0 ≤ X ω)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * ((Pmeas.real {ω | X ω ≤ τ} : ℝ) : ℂ) =
      s⁻¹ * ∫ ω, Complex.exp (-s * (X ω : ℂ)) ∂Pmeas := by
  let X' : Ω → ℝ := fun ω ↦ max 0 (hX.mk X ω)
  have hXX' : X =ᵐ[Pmeas] X' := hX.ae_eq_mk.mono fun ω hω ↦ by
    dsimp only [X']; rw [← hω, max_eq_right (hX_nn ω)]
  simp_rw [show ∀ τ : ℝ, Pmeas.real {ω | X ω ≤ τ} = Pmeas.real {ω | X' ω ≤ τ} from
      fun τ ↦ measureReal_congr (hXX'.mono fun ω hω ↦ by simp [hω]),
    show ∫ ω, Complex.exp (-s * (X ω : ℂ)) ∂Pmeas = ∫ ω, Complex.exp (-s * (X' ω : ℂ)) ∂Pmeas from
      integral_congr_ae (hXX'.mono fun ω hω ↦ by simp [hω])]
  simpa [Set.univ_inter] using integral_Ioi_cexp_neg_mul_prob_inter Pmeas MeasurableSet.univ
    (Z := X') (measurable_const.max hX.measurable_mk) (fun _ ↦ le_max_left _ _) hs

private lemma volume_norm_sq_add_eq_zero {K : ℕ} (hK : 0 < K) (ν : Fin K → ℂ) (t : ℝ) :
    volume {x : Fin K → ℂ | ∑ i : Fin K, ‖x i + ν i‖ ^ 2 = t} = 0 := by
  by_cases ht : t < 0
  · rw [show {x : Fin K → ℂ | ∑ i : Fin K, ‖x i + ν i‖ ^ 2 = t} = ∅ by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖x i + ν i‖],
      measure_empty]
  · push Not at ht; let e := TauCeti.complexToRealEuclidean (Fin K)
    have hpre : {x : Fin K → ℂ | ∑ i : Fin K, ‖x i + ν i‖ ^ 2 = t} =
        e ⁻¹' Metric.sphere (-(e ν)) (Real.sqrt t) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_sphere, dist_eq_norm,
        sub_neg_eq_add, ← map_add]
      have hnorm : ‖e (x + ν)‖ ^ 2 = ∑ i : Fin K, ‖x i + ν i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean]
        simp only [dotProduct, Pi.star_apply, Pi.add_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
      exact ⟨fun h ↦ by nlinarith [hnorm, Real.sq_sqrt ht, norm_nonneg (e (x + ν)),
          Real.sqrt_nonneg t], fun h ↦ by rw [← hnorm, h, Real.sq_sqrt ht]⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin K ⊕ Fin K)) :=
      ⟨⟨0, EuclideanSpace.single (Sum.inl ⟨0, hK⟩) 1, fun h0 ↦ by
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin K ⊕ Fin K) ↦ v (Sum.inl ⟨0, hK⟩)) h0⟩⟩
    rw [hpre, (TauCeti.volume_preserving_complexToRealEuclidean (ι := Fin K)).measure_preimage
      Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
    exact MeasureTheory.Measure.addHaar_sphere volume (-(e ν)) (Real.sqrt t)

private lemma continuous_cdf_of_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] {Z : Ω → ℝ} (hZ : AEMeasurable Z Pmeas)
    (hzero : ∀ τ : ℝ, Pmeas {ω | Z ω = τ} = 0) :
    Continuous (fun τ : ℝ ↦ Pmeas.real {ω | Z ω ≤ τ}) := by
  let Z' : Ω → ℝ := hZ.mk Z; have hZ'_m : Measurable Z' := hZ.measurable_mk
  have hZZ' : Z =ᵐ[Pmeas] Z' := hZ.ae_eq_mk
  rw [show (fun τ : ℝ ↦ Pmeas.real {ω | Z ω ≤ τ}) = fun τ ↦ Pmeas.real {ω | Z' ω ≤ τ} by
    ext τ; exact measureReal_congr (hZZ'.mono fun ω hω ↦ by simp [hω])]
  have hzero' : ∀ τ : ℝ, Pmeas {ω | Z' ω = τ} = 0 := fun τ ↦ by
    rw [← measure_congr (hZZ'.mono fun ω hω ↦ by simp [hω] : ({ω | Z ω = τ} : Set Ω) =ᵐ[Pmeas] _)]
    exact hzero τ
  let F : ℝ → ℝ := fun τ ↦ Pmeas.real {ω | Z' ω ≤ τ}
  have hmono : Monotone F := fun _ _ hab ↦ measureReal_mono fun _ hω ↦ le_trans hω hab
  rw [continuous_iff_continuousAt]; intro τ
  have hstep : ∀ {m n : ℕ}, m ≤ n → (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := fun hmn ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hright : Tendsto (fun n : ℕ ↦ F (τ + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F τ)) := by
    have htend := tendsto_measure_iInter_atTop (μ := Pmeas)
      (s := fun n : ℕ ↦ {ω | Z' ω ≤ τ + 1 / ((n : ℝ) + 1)})
      (fun n ↦ (measurableSet_le hZ'_m measurable_const).nullMeasurableSet)
      (fun _ _ hmn _ (hω : Z' _ ≤ _) ↦ le_trans hω (by linarith [hstep hmn]))
      ⟨0, measure_ne_top Pmeas _⟩
    rw [show (⋂ n : ℕ, {ω | Z' ω ≤ τ + 1 / ((n : ℝ) + 1)}) = {ω | Z' ω ≤ τ} by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun h n ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); linarith [h n]] at htend
    exact (ENNReal.continuousAt_toReal (measure_ne_top Pmeas _)).tendsto.comp htend
  have hleft : Tendsto (fun n : ℕ ↦ F (τ - 1 / ((n : ℝ) + 1))) atTop (𝓝 (F τ)) := by
    have htend := tendsto_measure_iUnion_atTop (μ := Pmeas)
      (s := fun n : ℕ ↦ {ω | Z' ω ≤ τ - 1 / ((n : ℝ) + 1)})
      (fun _ _ hmn _ (hω : Z' _ ≤ _) ↦ le_trans hω (by linarith [hstep hmn]))
    rw [show (⋃ n : ℕ, {ω | Z' ω ≤ τ - 1 / ((n : ℝ) + 1)}) = {ω | Z' ω < τ} by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity],
        fun hlt ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨n, by linarith⟩,
      show Pmeas {ω | Z' ω < τ} = Pmeas {ω | Z' ω ≤ τ} by
        rw [show {ω | Z' ω ≤ τ} = {ω | Z' ω < τ} ∪ {ω | Z' ω = τ} by ext ω; simp [le_iff_lt_or_eq],
          measure_union (Set.disjoint_left.mpr fun _ hlt heq ↦ ne_of_lt hlt heq)
            (measurableSet_eq_fun hZ'_m measurable_const), hzero' τ, add_zero]] at htend
    exact (ENNReal.continuousAt_toReal (measure_ne_top Pmeas _)).tendsto.comp htend
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hright) ε hε
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hleft) ε hε
  set N : ℕ := max N1 N2; refine ⟨1 / ((N : ℝ) + 1), by positivity, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢; change |F t - F τ| < ε
  have h1 := (abs_lt.mp (by simpa only [Real.dist_eq] using hN1 N (le_max_left _ _))).2
  have h2 := (abs_lt.mp (by simpa only [Real.dist_eq] using hN2 N (le_max_right _ _))).1
  exact abs_lt.mpr ⟨by linarith [hmono (by linarith [(abs_lt.mp ht).1] : τ - 1 / (N + 1) ≤ t)],
    by linarith [hmono (by linarith [(abs_lt.mp ht).2] : t ≤ τ + 1 / (N + 1))]⟩

private lemma integral_mul_cexp_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [TopologicalSpace α] [BorelSpace α] {Pmeas : Measure Ω} {μ₀ : Measure α} {χ : Ω → α}
    {Y : Ω → ℝ} {f : α → ℂ} (z : ℂ) (hχ : HasLaw χ μ₀ Pmeas) (hY : Measurable Y)
    (hindep : IndepFun χ Y Pmeas) (hf : Continuous f) :
    ∫ o, f (χ o) * Complex.exp (-z * (Y o : ℂ)) ∂Pmeas =
      (∫ x, f x ∂μ₀) * ∫ o, Complex.exp (-z * (Y o : ℂ)) ∂Pmeas := by
  have hge : Measurable (fun y : ℝ ↦ Complex.exp (-z * (y : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable)
  have hind : IndepFun (fun o ↦ f (χ o)) (fun o ↦ Complex.exp (-z * (Y o : ℂ))) Pmeas :=
    hindep.comp hf.measurable hge
  rw [hind.integral_fun_mul_eq_mul_integral
    (hf.measurable.comp_aemeasurable hχ.aemeasurable).aestronglyMeasurable
    (hge.comp hY).aestronglyMeasurable]
  congr 1; simpa [Function.comp_def] using hχ.integral_comp hf.aestronglyMeasurable

/-- Bromwich inversion formula for the conditional far-user success probability (eq. (21)):
for `χ ~ CN(0, covMat)` independent of nonnegative `Y` with shot-noise Laplace transform
`exp(-π λ_b ω d^2 s^(2/α))`, `q(τ) = P(‖χ + ν‖^2 + Y ≤ τ)` equals
`bromwichHalfPlaneReal cTilde (laplaceFar δ (Ψᴴ *ᵥ ν) lamB ω d α) τ` for `0 < cTilde, 0 < τ`. -/
theorem farSuccessProb_eq_bromwich {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] {K : ℕ} (hK : 0 < K)
    {covMat Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ}
    (hC : covMat.PosDef) (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (ν : Fin K → ℂ) {lamB ω d α cTilde τ : ℝ}
    (hlam : 0 ≤ lamB) (hω : 0 ≤ ω) (hα : 2 < α) (hc : 0 < cTilde) (hτ : 0 < τ)
    {χ : Ω → Fin K → ℂ} {Y : Ω → ℝ}
    (hχ_law : HasLaw χ (TauCeti.Probability.properComplexGaussianMeasure 0 covMat) Pmeas)
    (hY_meas : Measurable Y) (hY_nn : ∀ o, 0 ≤ Y o) (hindep : IndepFun χ Y Pmeas)
    (hY_lap : ∀ s : ℂ, 0 < s.re →
      ∫ o, Complex.exp (-s * (Y o : ℂ)) ∂Pmeas =
        Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) :
    Pmeas.real {o | (∑ i : Fin K, ‖χ o i + ν i‖ ^ 2) + Y o ≤ τ} =
      bromwichHalfPlaneReal cTilde (laplaceFar δ (Ψᴴ *ᵥ ν) lamB ω d α) τ := by
  let Q : (Fin K → ℂ) → ℝ := fun x ↦ ∑ i : Fin K, ‖x i + ν i‖ ^ 2
  have hQ_m : Measurable Q := Continuous.measurable (by fun_prop)
  let Z : Ω → ℝ := fun o ↦ Q (χ o) + Y o
  have hZ_aem : AEMeasurable Z Pmeas :=
    (hQ_m.comp_aemeasurable hχ_law.aemeasurable).add hY_meas.aemeasurable
  have hZ_nn : ∀ o, 0 ≤ Z o :=
    fun o ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hY_nn o)
  have hzero : ∀ t : ℝ, Pmeas {o | Z o = t} = 0 := fun t ↦ by
    let S : Set ((Fin K → ℂ) × ℝ) := {p | Q p.1 + p.2 = t}
    have hS : MeasurableSet S :=
      measurableSet_eq_fun ((hQ_m.comp measurable_fst).add measurable_snd) measurable_const
    rw [show Pmeas {o | Z o = t} = (Pmeas.map (fun o ↦ (χ o, Y o))) S from
        (Measure.map_apply_of_aemeasurable
          (hχ_law.aemeasurable.prodMk hY_meas.aemeasurable) hS).symm,
      (indepFun_iff_map_prod_eq_prod_map_map hχ_law.aemeasurable hY_meas.aemeasurable).mp hindep,
      hχ_law.map_eq, Measure.prod_apply_symm hS]
    have hinner : ∀ y : ℝ,
        TauCeti.Probability.properComplexGaussianMeasure 0 covMat ((fun x ↦ (x, y)) ⁻¹' S) = 0 :=
      fun y ↦ by
        rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hC]
        refine withDensity_absolutelyContinuous _ _ ?_
        rw [show ((fun x ↦ (x, y)) ⁻¹' S) = {x : Fin K → ℂ | ∑ i : Fin K, ‖x i + ν i‖ ^ 2 = t - y}
          by ext x; simp [S, Q, eq_sub_iff_add_eq]]
        exact volume_norm_sq_add_eq_zero hK ν (t - y)
    simp [hinner]
  let f : ℝ → ℝ := fun t ↦ Pmeas.real {o | Z o ≤ t}
  let g : ℝ → ℝ := bromwichHalfPlaneReal cTilde (laplaceFar δ (Ψᴴ *ᵥ ν) lamB ω d α)
  have hdecay := laplaceFar_hasHalfPlaneDecay hK hδ (Ψᴴ *ᵥ ν) (d := d) hlam hω hα
  have hf_int : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * f t) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (continuous_cdf_of_measure_eq_zero Pmeas hZ_aem hzero).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg measureReal_nonneg]
    simpa [show -(1 * t) = -1 * t by ring] using
      mul_le_mul_of_nonneg_left (by simp [f] : f t ≤ 1) (Real.exp_pos _).le
  have hlap : ∀ r ≥ (1 : ℝ),
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r * t)) * f t =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r * t)) * g t := fun r hr ↦ by
    have hr_pos : 0 < r := by linarith
    have hr_re : 0 < ((r : ℂ)).re := by simpa using hr_pos
    have hlap_f := laplace_cdf_nonneg_eq Pmeas hZ_aem hZ_nn hr_re
    have hint_Z : ∫ o, Complex.exp (-(r : ℂ) * (Z o : ℂ)) ∂Pmeas =
        (∫ x : Fin K → ℂ, Complex.exp (-(r : ℂ) * ((∑ i : Fin K, ‖x i + ν i‖ ^ 2 : ℝ) : ℂ))
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 covMat)) *
        (∫ o, Complex.exp (-(r : ℂ) * (Y o : ℂ)) ∂Pmeas) := by
      simp_rw [show ∀ o, Complex.exp (-(r : ℂ) * (Z o : ℂ)) =
        Complex.exp (-(r : ℂ) * (Q (χ o) : ℂ)) * Complex.exp (-(r : ℂ) * (Y o : ℂ)) by
        intro o; rw [← Complex.exp_add]; congr 1; simp only [Z, Complex.ofReal_add]; ring]
      exact integral_mul_cexp_of_indepFun (f := fun x ↦ Complex.exp (-(r : ℂ) * (Q x : ℂ)))
        (r : ℂ) hχ_law hY_meas hindep (by fun_prop)
    rw [hint_Z, complexGaussian_quadForm_laplace hδ hΨ hspec ν hr_re,
      hY_lap (r : ℂ) hr_re] at hlap_f
    rw [show ((r : ℂ)⁻¹ *
        (((∏ i : Fin K, Complex.exp (-((r : ℂ) * ((‖(Ψᴴ *ᵥ ν) i‖ ^ 2 : ℝ) : ℂ)) /
              (1 + (r : ℂ) * (δ i : ℂ)))) / ∏ i : Fin K, (1 + (r : ℂ) * (δ i : ℂ))) *
          Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ ((2 / α : ℝ) : ℂ)))) =
        laplaceFar δ (Ψᴴ *ᵥ ν) lamB ω d α (r : ℂ) by
      rw [laplaceFar_def, div_mul_eq_mul_div, ← one_div, div_mul_div_comm, one_mul]] at hlap_f
    rw [show ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r * t)) * f t =
        (laplaceFar δ (Ψᴴ *ᵥ ν) lamB ω d α (r : ℂ)).re by
      rw [← hlap_f, show (fun t : ℝ ↦ Complex.exp (-(r : ℂ) * (t : ℂ)) *
          ((Pmeas.real {o | Z o ≤ t} : ℝ) : ℂ)) =
          fun t ↦ Complex.ofRealCLM (Real.exp (-(r * t)) * f t) by
        ext t; simp only [f, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; push_cast; ring,
        Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_neg_mul_of_le hf_int hr),
        Complex.ofRealCLM_apply, Complex.ofReal_re]]
    simpa [g, neg_mul] using
      (integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdecay hc hr_pos).symm
  exact eq_of_laplace_eq_of_continuousOn
    (continuous_cdf_of_measure_eq_zero Pmeas hZ_aem hzero).continuousOn
    (continuous_bromwichHalfPlaneReal hdecay hc).continuousOn hf_int
    (by simpa [neg_mul] using
      integrableOn_exp_neg_mul_bromwichHalfPlaneReal hdecay hc (by norm_num : (0 : ℝ) < 1)) hlap hτ

private lemma laplace_joint_cdf_nonneg_eq {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] {Z1 Z2 : Ω → ℝ}
    (hZ1 : AEMeasurable Z1 Pmeas) (hZ2 : AEMeasurable Z2 Pmeas)
    (hZ1_nn : ∀ o, 0 ≤ Z1 o) (hZ2_nn : ∀ o, 0 ≤ Z2 o)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    ∫ θ1 in Set.Ioi (0 : ℝ), ∫ θ2 in Set.Ioi (0 : ℝ),
        Complex.exp (-s * (θ1 : ℂ) - t * (θ2 : ℂ)) *
          ((Pmeas.real {o | Z1 o ≤ θ1 ∧ Z2 o ≤ θ2} : ℝ) : ℂ) =
      (s * t)⁻¹ * ∫ o, Complex.exp (-s * (Z1 o : ℂ) - t * (Z2 o : ℂ)) ∂Pmeas := by
  let Z1' : Ω → ℝ := fun o ↦ max 0 (hZ1.mk Z1 o); let Z2' : Ω → ℝ := fun o ↦ max 0 (hZ2.mk Z2 o)
  have hZ1'_m : Measurable Z1' := measurable_const.max hZ1.measurable_mk
  have hZ2'_m : Measurable Z2' := measurable_const.max hZ2.measurable_mk
  have h12 : (Z1 =ᵐ[Pmeas] Z1') ∧ (Z2 =ᵐ[Pmeas] Z2') :=
    ⟨hZ1.ae_eq_mk.mono fun o ho ↦ by dsimp only [Z1']; rw [← ho, max_eq_right (hZ1_nn o)],
     hZ2.ae_eq_mk.mono fun o ho ↦ by dsimp only [Z2']; rw [← ho, max_eq_right (hZ2_nn o)]⟩
  simp_rw [show ∀ θ1 θ2 : ℝ, Pmeas.real {o | Z1 o ≤ θ1 ∧ Z2 o ≤ θ2} =
        Pmeas.real {o | Z1' o ≤ θ1 ∧ Z2' o ≤ θ2} from
      fun θ1 θ2 ↦ measureReal_congr ((h12.1.and h12.2).mono fun o ⟨h1, h2⟩ ↦ by simp [h1, h2]),
    show ∫ o, Complex.exp (-s * (Z1 o : ℂ) - t * (Z2 o : ℂ)) ∂Pmeas =
        ∫ o, Complex.exp (-s * (Z1' o : ℂ) - t * (Z2' o : ℂ)) ∂Pmeas from
      integral_congr_ae ((h12.1.and h12.2).mono fun o ⟨h1, h2⟩ ↦ by simp [h1, h2]),
    show ∀ θ1 : ℝ, ∫ θ2 in Set.Ioi (0 : ℝ), Complex.exp (-s * (θ1 : ℂ) - t * (θ2 : ℂ)) *
          ((Pmeas.real {o | Z1' o ≤ θ1 ∧ Z2' o ≤ θ2} : ℝ) : ℂ) =
        ∫ o, (if Z1' o ≤ θ1 then
          Complex.exp (-s * (θ1 : ℂ)) * (t⁻¹ * Complex.exp (-t * (Z2' o : ℂ))) else 0) ∂Pmeas by
      intro θ1; simp_rw [show ∀ θ2 : ℝ, Complex.exp (-s * (θ1 : ℂ) - t * (θ2 : ℂ)) *
          ((Pmeas.real {o | Z1' o ≤ θ1 ∧ Z2' o ≤ θ2} : ℝ) : ℂ) =
          Complex.exp (-s * (θ1 : ℂ)) * (Complex.exp (-t * (θ2 : ℂ)) *
            ((Pmeas.real ({o | Z1' o ≤ θ1} ∩ {o | Z2' o ≤ θ2}) : ℝ) : ℂ)) by
        intro θ2; rw [sub_eq_add_neg, ← neg_mul, Complex.exp_add, mul_assoc]; rfl,
        integral_const_mul]
      rw [integral_Ioi_cexp_neg_mul_prob_inter Pmeas (measurableSet_le hZ1'_m measurable_const)
        hZ2'_m (fun _ ↦ le_max_left _ _) ht, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun o ↦ ?_)
      by_cases h : Z1' o ≤ θ1 <;> simp [Set.indicator, h]]
  have hswap2 : Integrable (fun p : ℝ × Ω ↦ if Z1' p.2 ≤ p.1 then
      Complex.exp (-s * (p.1 : ℂ)) * (t⁻¹ * Complex.exp (-t * (Z2' p.2 : ℂ))) else 0)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod Pmeas) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).mul_prod
      (integrable_const ‖t⁻¹‖)).mono'
      ((Measurable.ite (measurableSet_le (hZ1'_m.comp measurable_snd) measurable_fst)
        ((Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
          (measurable_const.mul (Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (hZ2'_m.comp measurable_snd)))))) measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
        show (-s * (p.1 : ℂ)).re = -s.re * p.1 by simp [Complex.mul_re],
        show (-t * (Z2' p.2 : ℂ)).re = -t.re * Z2' p.2 by simp [Complex.mul_re]]
      simpa using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [le_max_left 0 (hZ2.mk Z2 p.2)]))
        (norm_nonneg t⁻¹)) (Real.exp_pos _).le
    · rw [norm_zero]; positivity
  rw [MeasureTheory.integral_integral_swap hswap2]
  simp_rw [show ∀ o : Ω, ∫ θ1 in Set.Ioi (0 : ℝ), (if Z1' o ≤ θ1 then
        Complex.exp (-s * (θ1 : ℂ)) * (t⁻¹ * Complex.exp (-t * (Z2' o : ℂ))) else 0) =
      (s * t)⁻¹ * Complex.exp (-s * (Z1' o : ℂ) - t * (Z2' o : ℂ)) by
    intro o; rw [show (fun θ1 : ℝ ↦ if Z1' o ≤ θ1 then
        Complex.exp (-s * (θ1 : ℂ)) * (t⁻¹ * Complex.exp (-t * (Z2' o : ℂ))) else 0) =
        fun θ1 ↦ (if Z1' o ≤ θ1 then Complex.exp (-s * (θ1 : ℂ)) else 0) *
          (t⁻¹ * Complex.exp (-t * (Z2' o : ℂ))) by ext θ1; split_ifs <;> simp,
      integral_mul_const, integral_Ioi_ite_cexp_neg_mul hs (a := Z1' o) (le_max_left _ _),
      mul_inv, sub_eq_add_neg, Complex.exp_add]; ring, integral_const_mul]

/-- Bivariate Laplace transform of the near-user joint conditional success probability (eq. (47)):
for `χ ~ CN(0, covMat)` independent of nonnegative `Y` with shot-noise Laplace transform
`exp(-π λ_b ω d^2 s^(2/α))`, the bivariate Laplace transform of
`P(Q₁(χ) + Y ≤ θ₁ ∧ Q₂(χ) + Y ≤ θ₂)` equals `laplaceNear k βk βtk μ Ψ δ lamB ω d α s t`. -/
theorem nearSuccessProb_bivariate_laplace {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] {K : ℕ} (k : Fin K) {βk βtk : ℝ} (hβ : βk ^ 2 + βtk ^ 2 = 1)
    (μ : Fin K → ℂ) {covMat Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ}
    (hC : covMat.PosDef) (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covMat = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    {lamB ω d α : ℝ} {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re)
    {χ : Ω → Fin K → ℂ} {Y : Ω → ℝ}
    (hχ_law : HasLaw χ (TauCeti.Probability.properComplexGaussianMeasure 0 covMat) Pmeas)
    (hY_meas : Measurable Y) (hY_nn : ∀ o, 0 ≤ Y o) (hindep : IndepFun χ Y Pmeas)
    (hY_lap : ∀ z : ℂ, 0 < z.re →
      ∫ o, Complex.exp (-z * (Y o : ℂ)) ∂Pmeas =
        Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * z ^ ((2 / α : ℝ) : ℂ))) :
    ∫ θ1 in Set.Ioi (0 : ℝ), ∫ θ2 in Set.Ioi (0 : ℝ),
        Complex.exp (-s * (θ1 : ℂ) - t * (θ2 : ℂ)) *
          ((Pmeas.real {o |
            (βtk ^ 2 * ‖χ o k‖ ^ 2 + βk ^ 2 * ‖μ k + χ o k‖ ^ 2 +
                ∑ i ∈ Finset.univ.erase k, ‖μ i + χ o i‖ ^ 2) + Y o ≤ θ1 ∧
            (‖χ o k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖μ i + χ o i‖ ^ 2) + Y o ≤ θ2} : ℝ) : ℂ) =
      laplaceNear k βk βtk μ Ψ δ lamB ω d α s t := by
  let Q1 : (Fin K → ℂ) → ℝ := fun x ↦
    βtk ^ 2 * ‖x k‖ ^ 2 + βk ^ 2 * ‖μ k + x k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖μ i + x i‖ ^ 2
  let Q2 : (Fin K → ℂ) → ℝ := fun x ↦ ‖x k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖μ i + x i‖ ^ 2
  have hQ1_m : Measurable Q1 := Continuous.measurable (by fun_prop)
  have hQ2_m : Measurable Q2 := Continuous.measurable (by fun_prop)
  rw [laplace_joint_cdf_nonneg_eq Pmeas (Z1 := fun o ↦ Q1 (χ o) + Y o)
    (Z2 := fun o ↦ Q2 (χ o) + Y o)
    ((hQ1_m.comp_aemeasurable hχ_law.aemeasurable).add hY_meas.aemeasurable)
    ((hQ2_m.comp_aemeasurable hχ_law.aemeasurable).add hY_meas.aemeasurable)
    (fun o ↦ add_nonneg (by dsimp only [Q1]; positivity) (hY_nn o))
    (fun o ↦ add_nonneg (by dsimp only [Q2]; positivity) (hY_nn o)) hs ht]
  let fχ : (Fin K → ℂ) → ℂ := fun x ↦
    Complex.exp (-(star (x + μ) ⬝ᵥ diagA k βk s t *ᵥ (x + μ) + star x ⬝ᵥ diagB k βtk s t *ᵥ x))
  have hfχ_cont : Continuous fχ := by
    rw [show fχ = fun x ↦ Complex.exp (-(s * (Q1 x : ℂ) + t * (Q2 x : ℂ))) by
      ext x; dsimp only [fχ]; rw [quadForm_near_decomp]]; fun_prop
  simp_rw [show ∀ o, Complex.exp (-s * ((Q1 (χ o) + Y o : ℝ) : ℂ) -
        t * ((Q2 (χ o) + Y o : ℝ) : ℂ)) = fχ (χ o) * Complex.exp (-(s + t) * (Y o : ℂ)) by
    intro o; dsimp only [fχ]; rw [quadForm_near_decomp, ← Complex.exp_add]
    congr 1; dsimp only [Q1, Q2]; push_cast; ring]
  have hst_re : 0 < (s + t).re := by simp only [Complex.add_re]; linarith
  rw [integral_mul_cexp_of_indepFun (s + t) hχ_law hY_meas hindep hfχ_cont,
    nearUser_bivariate_gaussian_integral k hβ μ hC hδ hΨ hspec hs ht,
    phiQuad_eq_spectral_sum k βk βtk μ hδ hΨ hspec (fun i ↦ one_add_mul_ne_zero hst_re (hδ i)),
    hY_lap (s + t) hst_re, laplaceNear_def, div_mul_eq_mul_div, ← Complex.exp_add,
    ← one_div, div_mul_div_comm, one_mul]
  congr 2; ring

end Papers.arxiv_2209_11390
