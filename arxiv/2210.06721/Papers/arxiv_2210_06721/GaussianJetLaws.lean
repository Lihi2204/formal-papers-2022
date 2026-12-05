module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06721.GaussianSeriesCov

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Independence.Integration

/-!
# Proper Complex Gaussian Jet Laws and Coordinate Splittings

This module formalizes the holomorphic critical-point 2-jet covariance law (Remark 1), the
`diag(1, 2, 1)` weighted Chern 3-jet law, the `diag(2, 3, 1)` weighted bi-entire 3-jet law, and
nonvanishing independent coordinate splittings for conditional Kac–Rice density calculations in
Luis Daniel Abreu, *Local maxima of white noise spectrograms and Gaussian Entire Functions*
(`arXiv:2210.06721`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.06721».holCritCov`, `Papers.«arxiv-2210.06721».seriesCov_holDerivCoef`,
  `Papers.«arxiv-2210.06721».det_holCritCov`,
  `Papers.«arxiv-2210.06721».holCritCov_det_div_var_sq`,
  `Papers.«arxiv-2210.06721».posDef_holCritCov`, `Papers.«arxiv-2210.06721».holDerivJet`,
  `Papers.«arxiv-2210.06721».hasLaw_holDerivJet`: exact holomorphic 2-jet proper complex Gaussian
  law and Remark 1 ratio identity.
* `Papers.«arxiv-2210.06721».weightedChernJet`, `Papers.«arxiv-2210.06721».posDef_diagonal_121`,
  `Papers.«arxiv-2210.06721».hasLaw_weightedChernJet`,
  `Papers.«arxiv-2210.06721».weightedBiEntireJet`,
  `Papers.«arxiv-2210.06721».posDef_diagonal_231`,
  `Papers.«arxiv-2210.06721».hasLaw_weightedBiEntireJet`: exact proper complex Gaussian 3-jet laws
  with diagonal covariances `diag(1, 2, 1)` and `diag(2, 3, 1)`.
* `Papers.«arxiv-2210.06721».dropCoord`, `Papers.«arxiv-2210.06721».insertCoord`,
  `Papers.«arxiv-2210.06721».indepFun_eval_dropCoord`,
  `Papers.«arxiv-2210.06721».map_dropCoord_whiteNoiseMeasure`,
  `Papers.«arxiv-2210.06721».chernSplitH1`, `Papers.«arxiv-2210.06721».chernSplitH0`,
  `Papers.«arxiv-2210.06721».gefSplitH0`, `Papers.«arxiv-2210.06721».holDerivSplitH1`:
  independent coordinate-splitting decompositions for nondegenerate zero-locus conditioning.

## Source correspondence

* Section 2.2, Section 3, Remark 1 (`21136FIN.tex:512-525`): `holCritCov`, `hasLaw_holDerivJet`,
  `holCritCov_det_div_var_sq`.
* Section 4 (`21136FIN.tex:640-760`): `weightedChernJet`, `hasLaw_weightedChernJet`,
  `chernSplitH1`, `chernSplitH0`, `gefSplitH0`, `holDerivSplitH1`.
* Section 5.4 (`21136FIN.tex:1410-1470`): `weightedBiEntireJet`, `hasLaw_weightedBiEntireJet`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2210_06721

private lemma mul_conj_ofReal_sq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-! ### 1. Holomorphic 2-Jet, Weighted Chern 3-Jet, and Bi-Entire 3-Jet Laws -/

/-- Exact `2 × 2` covariance matrix of the holomorphic derivative 2-jet `(F'(z), F''(z))` at `z`. -/
def holCritCov (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(((1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ),
        z * (((2 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ)],
      ![conj z * (((2 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ),
        (((2 + 4 * ‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ)]]

/-- Unapplied definitional unfolding of `holCritCov`. -/
theorem holCritCov_def (z : ℂ) :
    holCritCov z = Matrix.of
      ![![(((1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ),
          z * (((2 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ)],
        ![conj z * (((2 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ),
          (((2 + 4 * ‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ)]] := by rfl

/-- Entrywise evaluation of `holCritCov`. -/
@[simp, grind =]
theorem holCritCov_apply (z : ℂ) (i j : Fin 2) :
    holCritCov z i j =
      (Matrix.of
        ![![(((1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ),
            z * (((2 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ)],
          ![conj z * (((2 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ),
            (((2 + 4 * ‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ)]]) i j := by rfl

/-- The series covariance of `(d₁(z), d₂(z))` equals `holCritCov z`. -/
theorem seriesCov_holDerivCoef (z : ℂ) :
    seriesCov (fun k : ℕ ↦ ![holDerivCoef1 z k, holDerivCoef2 z k]) = holCritCov z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [seriesCov_apply, holCritCov_apply, Matrix.of_apply, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [tsum_holDerivCoef1_mul_conj, mul_conj_ofReal_sq, ← Complex.ofReal_exp]
    push_cast; rfl
  · rw [tsum_holDerivCoef1_mul_conj_holDerivCoef2, mul_conj_ofReal_sq, ← Complex.ofReal_exp]
    push_cast; ring
  · rw [tsum_holDerivCoef2_mul_conj_holDerivCoef1, mul_conj_ofReal_sq, ← Complex.ofReal_exp]
    push_cast; ring
  · rw [tsum_holDerivCoef2_mul_conj, mul_conj_ofReal_sq, ← Complex.ofReal_exp]
    push_cast; ring

/-- Determinant of `holCritCov z` equals `(1 + (1 + ‖z‖²)²) * exp(2 ‖z‖²)`. -/
theorem det_holCritCov (z : ℂ) :
    (holCritCov z).det =
      (((1 + (1 + ‖z‖ ^ 2) ^ 2) * Real.exp (2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [holCritCov_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := mul_conj_ofReal_sq z
  have hexp : Real.exp (‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) = Real.exp (2 * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (((1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) *
          (((2 + 4 * ‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) -
        z * (((2 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) *
          (conj z * (((2 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ))
      = (((1 + ‖z‖ ^ 2) * (2 + 4 * ‖z‖ ^ 2 + ‖z‖ ^ 4) *
            (Real.exp (‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2)) : ℝ) : ℂ) -
          (z * conj z) * (((2 + ‖z‖ ^ 2) ^ 2 *
            (Real.exp (‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2)) : ℝ) : ℂ) := by push_cast; ring
    _ = (((1 + (1 + ‖z‖ ^ 2) ^ 2) * Real.exp (2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
        rw [hzz, hexp]; push_cast; ring

/-- Remark 1 ratio identity: the Kac–Rice critical-point density ratio of `F'` satisfies
`det(holCritCov z).re / (holCritCov z 0 0).re ^ 2 = 1 + (1 + ‖z‖ ^ 2)⁻¹ ^ 2`. -/
theorem holCritCov_det_div_var_sq (z : ℂ) :
    (holCritCov z).det.re / ((holCritCov z) 0 0).re ^ 2 = 1 + (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
  rw [det_holCritCov, Complex.ofReal_re]
  simp only [holCritCov_apply, Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_re]
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hexp : Real.exp (2 * ‖z‖ ^ 2) = Real.exp (‖z‖ ^ 2) ^ 2 := by
    rw [sq (Real.exp (‖z‖ ^ 2)), ← Real.exp_add]; congr 1; ring
  have hepos : Real.exp (‖z‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [hexp, mul_pow]
  field_simp [h1.ne', hepos]
  ring

/-- `holCritCov z` is Hermitian positive definite for every `z : ℂ`. -/
theorem posDef_holCritCov (z : ℂ) : (holCritCov z).PosDef := by
  have hpsd : (holCritCov z).PosSemidef := by
    rw [← seriesCov_holDerivCoef z]
    refine posSemidef_seriesCov fun i ↦ ?_
    fin_cases i
    · exact summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z)
    · exact summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  have h00_pos : (0 : ℝ) < (1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) := by positivity
  have hschur_pos : (0 : ℝ) < (1 + (1 + ‖z‖ ^ 2) ^ 2) / (1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) := by
    positivity
  have hq : star x ⬝ᵥ (holCritCov z) *ᵥ x =
      ((((1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2)) *
          ‖x 0 + z * (((2 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * x 1‖ ^ 2 +
        ((1 + (1 + ‖z‖ ^ 2) ^ 2) / (1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2)) *
          ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      holCritCov_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast
    rw [← Complex.mul_conj' (x 0 + _), ← Complex.mul_conj' (x 1)]
    have hzz' : z * conj z = (‖z‖ : ℂ) ^ 2 := Complex.mul_conj' z
    simp only [map_add, map_mul, map_div₀, map_ofNat, map_one, map_pow, Complex.conj_ofReal]
    have h1c : (1 : ℂ) + (‖z‖ : ℂ) ^ 2 ≠ 0 := by
      have : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
      simpa [Complex.ofReal_pow] using this
    field_simp [h1c]
    rw [show (‖z‖ : ℂ) ^ 4 = ((‖z‖ : ℂ) ^ 2) ^ 2 by ring, ← hzz']
    ring
  rw [hq, Complex.pos_iff]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    have hnorm0 : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    simp only [hx1, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hnorm1 : 0 < ‖x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx1)
    have hterm0 : 0 ≤ ((1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2)) *
        ‖x 0 + z * (((2 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * x 1‖ ^ 2 := by positivity
    linarith [mul_pos hschur_pos hnorm1]

/-- Holomorphic derivative 2-jet `(F'(z), F''(z))` of `gef a` at `z`. -/
def holDerivJet (a : ℕ → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  ![deriv (gef a) z, deriv (deriv (gef a)) z]

/-- Unapplied definitional unfolding of `holDerivJet`. -/
theorem holDerivJet_def (a : ℕ → ℂ) :
    holDerivJet a = fun z ↦ ![deriv (gef a) z, deriv (deriv (gef a)) z] := by rfl

/-- Pointwise evaluation of `holDerivJet`. -/
@[simp, grind =]
theorem holDerivJet_apply (a : ℕ → ℂ) (z : ℂ) :
    holDerivJet a z = ![deriv (gef a) z, deriv (deriv (gef a)) z] := by rfl

/-- Exact proper complex Gaussian law of the holomorphic 2-jet `(F'(z), F''(z))` with covariance
`holCritCov z`. -/
theorem hasLaw_holDerivJet (z : ℂ) :
    HasLaw (fun a : ℕ → ℂ ↦ holDerivJet a z)
      (properComplexGaussianMeasure 0 (holCritCov z)) whiteNoiseMeasure := by
  have hseries := hasLaw_tsum_properComplexGaussian_of_rapidDecay
    (v := fun k : ℕ ↦ ![holDerivCoef1 z k, holDerivCoef2 z k]) (fun i N ↦ by
      fin_cases i
      · exact rapidDecay_holDerivCoef1 z N
      · exact rapidDecay_holDerivCoef2 z N)
  rw [seriesCov_holDerivCoef z] at hseries
  refine hseries.congr (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
  ext i
  fin_cases i
  · simp only [holDerivJet_apply, Fin.mk_zero, Matrix.cons_val_zero, deriv_gef ha z,
      holDerivCoef1_apply]
  · simp only [holDerivJet_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      deriv_deriv_gef ha z, holDerivCoef2_apply]

/-- Weighted Chern 3-jet `e^{-‖z‖²/2} (∇'_z F(z), (∇'_z)² F(z), -F(z))` of `gef a` at `z`. -/
def weightedChernJet (a : ℕ → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (gef a) z,
    ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
    ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]

/-- Unapplied definitional unfolding of `weightedChernJet`. -/
theorem weightedChernJet_def (a : ℕ → ℂ) :
    weightedChernJet a = fun z ↦
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (gef a) z,
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] := by rfl

/-- Pointwise evaluation of `weightedChernJet`. -/
@[simp, grind =]
theorem weightedChernJet_apply (a : ℕ → ℂ) (z : ℂ) :
    weightedChernJet a z =
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (gef a) z,
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] := by rfl

/-- Positive definiteness of `Matrix.diagonal ![(1 : ℂ), 2, 1]`. -/
theorem posDef_diagonal_121 : (Matrix.diagonal ![(1 : ℂ), 2, 1]).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [Complex.pos_iff]

private lemma chernRaise_chernRaise_gef_eq_tsum {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    chernRaise (chernRaise (gef a)) z = ∑' k : ℕ, a k * fockCoef2 z k := by
  rw [chernRaise_chernRaise_of_differentiable (differentiable_gef ha) z,
    deriv_deriv_gef ha z, deriv_gef ha z, gef_apply]
  have h2 := summable_gef_deriv2_term ha z
  have h1 := (summable_gef_deriv_term ha z).mul_left (2 * conj z)
  have h0 := (summable_gef_term ha z).mul_left (conj z ^ 2)
  rw [← tsum_mul_left, ← tsum_mul_left, ← h2.tsum_sub h1, ← (h2.sub h1).tsum_add h0]
  refine tsum_congr fun k ↦ ?_
  simp only [fockCoef2_apply]; ring

/-- Exact proper complex Gaussian law of `weightedChernJet a z`: centered with diagonal covariance
`diag(1, 2, 1)` for every `z : ℂ`. -/
theorem hasLaw_weightedChernJet (z : ℂ) :
    HasLaw (fun a : ℕ → ℂ ↦ weightedChernJet a z)
      (properComplexGaussianMeasure 0 (Matrix.diagonal ![(1 : ℂ), 2, 1])) whiteNoiseMeasure := by
  let w : ℂ := ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)
  let v : ℕ → Fin 3 → ℂ := fun k ↦ ![w * fockCoef1 z k, w * fockCoef2 z k, w * (-fockCoef0 z k)]
  have hw_sq : w * conj w = ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    simp only [w, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hw_exp : w * conj w * ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) = 1 := by
    rw [hw_sq, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  have hcov : seriesCov v = Matrix.diagonal ![(1 : ℂ), 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [seriesCov_apply, v, Matrix.diagonal_apply, Fin.reduceFinMk, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ↓reduceIte, map_mul, map_neg]
    · calc ∑' k : ℕ, w * fockCoef1 z k * (conj w * conj (fockCoef1 z k))
          = (w * conj w) * ∑' k : ℕ, fockCoef1 z k * conj (fockCoef1 z k) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
        _ = (w * conj w) * ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) := by
            rw [tsum_fockCoef1_mul_conj, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero,
              Complex.ofReal_one, one_mul, mul_conj_ofReal_sq z, Complex.ofReal_exp]
        _ = 1 := hw_exp
    · calc ∑' k : ℕ, w * fockCoef1 z k * (conj w * conj (fockCoef2 z k))
          = (w * conj w) * ∑' k : ℕ, fockCoef1 z k * conj (fockCoef2 z k) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
        _ = 0 := by rw [tsum_fockCoef1_mul_conj_fockCoef2, mul_zero]
    · calc ∑' k : ℕ, w * fockCoef1 z k * (conj w * -conj (fockCoef0 z k))
          = (w * conj w) * ∑' k : ℕ, fockCoef1 z k * conj (-fockCoef0 z k) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp; ring
        _ = 0 := by rw [tsum_fockCoef1_mul_conj_neg_fockCoef0, mul_zero]
    · have h := congrArg Complex.conjCLE (tsum_fockCoef1_mul_conj_fockCoef2 z)
      rw [Complex.conjCLE.map_tsum, map_zero] at h
      calc ∑' k : ℕ, w * fockCoef2 z k * (conj w * conj (fockCoef1 z k))
          = (w * conj w) * ∑' k : ℕ, Complex.conjCLE (fockCoef1 z k * conj (fockCoef2 z k)) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp; ring
        _ = 0 := by rw [h, mul_zero]
    · calc ∑' k : ℕ, w * fockCoef2 z k * (conj w * conj (fockCoef2 z k))
          = (w * conj w) * ∑' k : ℕ, ((‖fockCoef2 z k‖ ^ 2 : ℝ) : ℂ) := by
            rw [← tsum_mul_left]
            exact tsum_congr fun k ↦ by rw [← mul_conj_ofReal_sq]; ring
        _ = (w * conj w) * ((2 * Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_tsum, tsum_norm_fockCoef2_sq]
        _ = 2 := by
            rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
            linear_combination 2 * hw_exp
    · calc ∑' k : ℕ, w * fockCoef2 z k * (conj w * -conj (fockCoef0 z k))
          = (w * conj w) * ∑' k : ℕ, fockCoef2 z k * conj (-fockCoef0 z k) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp; ring
        _ = 0 := by rw [tsum_fockCoef2_mul_conj_neg_fockCoef0, mul_zero]
    · have h := congrArg Complex.conjCLE (tsum_fockCoef1_mul_conj_neg_fockCoef0 z)
      rw [Complex.conjCLE.map_tsum, map_zero] at h
      calc ∑' k : ℕ, w * -fockCoef0 z k * (conj w * conj (fockCoef1 z k))
          = (w * conj w) * ∑' k : ℕ,
              Complex.conjCLE (fockCoef1 z k * conj (-fockCoef0 z k)) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp; ring
        _ = 0 := by rw [h, mul_zero]
    · have h := congrArg Complex.conjCLE (tsum_fockCoef2_mul_conj_neg_fockCoef0 z)
      rw [Complex.conjCLE.map_tsum, map_zero] at h
      calc ∑' k : ℕ, w * -fockCoef0 z k * (conj w * conj (fockCoef2 z k))
          = (w * conj w) * ∑' k : ℕ,
              Complex.conjCLE (fockCoef2 z k * conj (-fockCoef0 z k)) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp; ring
        _ = 0 := by rw [h, mul_zero]
    · calc ∑' k : ℕ, w * -fockCoef0 z k * (conj w * -conj (fockCoef0 z k))
          = (w * conj w) * ∑' k : ℕ, fockCoef0 z k * conj (fockCoef0 z k) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
        _ = (w * conj w) * ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) := by
            rw [tsum_fockCoef0_mul_conj, mul_conj_ofReal_sq z, Complex.ofReal_exp]
        _ = 1 := hw_exp
  have hseries := hasLaw_tsum_properComplexGaussian_of_rapidDecay (v := v) fun i N ↦ by
    fin_cases i
    · simpa [v, norm_mul, mul_left_comm] using (rapidDecay_fockCoef1 z N).mul_left ‖w‖
    · simpa [v, norm_mul, mul_left_comm] using (rapidDecay_fockCoef2 z N).mul_left ‖w‖
    · simpa [v, norm_mul, norm_neg, mul_left_comm] using (rapidDecay_fockCoef0 z N).mul_left ‖w‖
  rw [hcov] at hseries
  refine hseries.congr (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
  ext i
  fin_cases i
  · simp only [weightedChernJet_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
      chernRaise_gef_eq_chernCritFun ha z, chernCritFun_apply, v, w]
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by simp [fockCoef1_apply]; ring
  · simp only [weightedChernJet_apply, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
      chernRaise_chernRaise_gef_eq_tsum ha z, v, w]
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  · simp only [weightedChernJet_apply, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, gef_apply, v, w]
    rw [← tsum_neg, ← tsum_mul_left]; exact tsum_congr fun k ↦ by simp [fockCoef0_apply]; ring

/-- Weighted bi-entire 3-jet `e^{-‖z‖²/2} (F(z), ∇'_z F(z), ∇''_z F(z))` for the independent
bi-entire Gaussian field `F(z) = gef a⁰ z + chernRaise (gef a¹) z`. -/
def weightedBiEntireJet (p : (ℕ → ℂ) × (ℕ → ℂ)) (z : ℂ) : Fin 3 → ℂ :=
  ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (gef p.1 z + chernRaise (gef p.2) z),
    ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
      (chernRaise (gef p.1) z + chernRaise (chernRaise (gef p.2)) z),
    ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef p.2 z)]

/-- Unapplied definitional unfolding of `weightedBiEntireJet`. -/
theorem weightedBiEntireJet_def (p : (ℕ → ℂ) × (ℕ → ℂ)) :
    weightedBiEntireJet p = fun z ↦
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (gef p.1 z + chernRaise (gef p.2) z),
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
          (chernRaise (gef p.1) z + chernRaise (chernRaise (gef p.2)) z),
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef p.2 z)] := by rfl

/-- Pointwise evaluation of `weightedBiEntireJet`. -/
@[simp, grind =]
theorem weightedBiEntireJet_apply (p : (ℕ → ℂ) × (ℕ → ℂ)) (z : ℂ) :
    weightedBiEntireJet p z =
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (gef p.1 z + chernRaise (gef p.2) z),
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
          (chernRaise (gef p.1) z + chernRaise (chernRaise (gef p.2)) z),
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef p.2 z)] := by rfl

/-- Positive definiteness of `Matrix.diagonal ![(2 : ℂ), 3, 1]`. -/
theorem posDef_diagonal_231 : (Matrix.diagonal ![(2 : ℂ), 3, 1]).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [Complex.pos_iff]

/-- Exact proper complex Gaussian law of `weightedBiEntireJet p z` under
`whiteNoiseMeasure.prod whiteNoiseMeasure`: centered with covariance `diag(2, 3, 1)`. -/
theorem hasLaw_weightedBiEntireJet (z : ℂ) :
    HasLaw (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ weightedBiEntireJet p z)
      (properComplexGaussianMeasure 0 (Matrix.diagonal ![(2 : ℂ), 3, 1]))
      (whiteNoiseMeasure.prod whiteNoiseMeasure) := by
  let w : ℂ := ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)
  let Z0 : (ℕ → ℂ) → Fin 3 → ℂ := fun a ↦ ![w * gef a z, w * chernRaise (gef a) z, 0]
  have hw_sq : w * conj w = ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    simp only [w, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hw_exp : w * conj w * ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) = 1 := by
    rw [hw_sq, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  have hZ0_law : HasLaw Z0
      (properComplexGaussianMeasure 0 (Matrix.diagonal ![(1 : ℂ), 1, 0])) whiteNoiseMeasure := by
    let v : ℕ → Fin 3 → ℂ := fun k ↦ ![w * fockCoef0 z k, w * fockCoef1 z k, 0]
    have hcov : seriesCov v = Matrix.diagonal ![(1 : ℂ), 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [seriesCov_apply, v, Matrix.diagonal_apply, Fin.reduceFinMk, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, ↓reduceIte, map_mul, map_zero, mul_zero, zero_mul, tsum_zero]
      · calc ∑' k : ℕ, w * fockCoef0 z k * (conj w * conj (fockCoef0 z k))
            = (w * conj w) * ∑' k : ℕ, fockCoef0 z k * conj (fockCoef0 z k) := by
              rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
          _ = 1 := by
              rw [tsum_fockCoef0_mul_conj, mul_conj_ofReal_sq z, ← Complex.ofReal_exp, hw_exp]
      · have h := congrArg Complex.conjCLE (tsum_fockCoef1_mul_conj_fockCoef0 z)
        rw [Complex.conjCLE.map_tsum, map_zero] at h
        calc ∑' k : ℕ, w * fockCoef0 z k * (conj w * conj (fockCoef1 z k))
            = (w * conj w) * ∑' k : ℕ,
                Complex.conjCLE (fockCoef1 z k * conj (fockCoef0 z k)) := by
              rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp; ring
          _ = 0 := by rw [h, mul_zero]
      · calc ∑' k : ℕ, w * fockCoef1 z k * (conj w * conj (fockCoef0 z k))
            = (w * conj w) * ∑' k : ℕ, fockCoef1 z k * conj (fockCoef0 z k) := by
              rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
          _ = 0 := by rw [tsum_fockCoef1_mul_conj_fockCoef0, mul_zero]
      · calc ∑' k : ℕ, w * fockCoef1 z k * (conj w * conj (fockCoef1 z k))
            = (w * conj w) * ∑' k : ℕ, fockCoef1 z k * conj (fockCoef1 z k) := by
              rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
          _ = 1 := by
              rw [tsum_fockCoef1_mul_conj, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero,
                Complex.ofReal_one, one_mul, mul_conj_ofReal_sq z, ← Complex.ofReal_exp, hw_exp]
    have hseries := hasLaw_tsum_properComplexGaussian_of_rapidDecay (v := v) fun i N ↦ by
      fin_cases i
      · simpa [v, norm_mul, mul_left_comm] using (rapidDecay_fockCoef0 z N).mul_left ‖w‖
      · simpa [v, norm_mul, mul_left_comm] using (rapidDecay_fockCoef1 z N).mul_left ‖w‖
      · simp [v]
    rw [hcov] at hseries
    refine hseries.congr (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
    ext i
    fin_cases i
    · simp only [Z0, Fin.reduceFinMk, Matrix.cons_val_zero, gef_apply, v, w]
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by simp [fockCoef0_apply]; ring
    · simp only [Z0, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
        chernRaise_gef_eq_chernCritFun ha z, chernCritFun_apply, v, w]
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by simp [fockCoef1_apply]; ring
    · simp [Z0, v]
  have hfst : HasLaw (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ Z0 p.1)
      (properComplexGaussianMeasure 0 (Matrix.diagonal ![(1 : ℂ), 1, 0]))
      (whiteNoiseMeasure.prod whiteNoiseMeasure) :=
    hZ0_law.comp ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hsnd : HasLaw (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ weightedChernJet p.2 z)
      (properComplexGaussianMeasure 0 (Matrix.diagonal ![(1 : ℂ), 2, 1]))
      (whiteNoiseMeasure.prod whiteNoiseMeasure) :=
    (hasLaw_weightedChernJet z).comp ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hind : IndepFun (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ Z0 p.1)
      (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ weightedChernJet p.2 z)
      (whiteNoiseMeasure.prod whiteNoiseMeasure) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hfst.aemeasurable hsnd.aemeasurable,
      hfst.map_eq, hsnd.map_eq, ← hZ0_law.map_eq, ← (hasLaw_weightedChernJet z).map_eq]
    let f₁ := hZ0_law.aemeasurable.mk Z0
    let f₂ := (hasLaw_weightedChernJet z).aemeasurable.mk (fun a ↦ weightedChernJet a z)
    have hf₁ : Z0 =ᵐ[whiteNoiseMeasure] f₁ := hZ0_law.aemeasurable.ae_eq_mk
    have hf₂ : (fun a ↦ weightedChernJet a z) =ᵐ[whiteNoiseMeasure] f₂ :=
      (hasLaw_weightedChernJet z).aemeasurable.ae_eq_mk
    have hprod_ae : (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ (Z0 p.1, weightedChernJet p.2 z)) =ᵐ[
        whiteNoiseMeasure.prod whiteNoiseMeasure] Prod.map f₁ f₂ := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf₁,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hf₂] with p hp₁ hp₂
      exact Prod.ext hp₁ hp₂
    rw [Measure.map_congr hprod_ae, Measure.map_congr hf₁, Measure.map_congr hf₂,
      Measure.map_prod_map _ _ hZ0_law.aemeasurable.measurable_mk
        (hasLaw_weightedChernJet z).aemeasurable.measurable_mk]
  have hpsd0 : (Matrix.diagonal ![(1 : ℂ), 1, 0]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [Complex.nonneg_iff]
  have hadd := hasLaw_add_of_indep_properComplexGaussian hfst hsnd hind hpsd0
    posDef_diagonal_121.posSemidef
  have hdiag : Matrix.diagonal ![(1 : ℂ), 1, 0] + Matrix.diagonal ![(1 : ℂ), 2, 1] =
      Matrix.diagonal ![(2 : ℂ), 3, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hfun : (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ Z0 p.1 + weightedChernJet p.2 z) =
      fun p ↦ weightedBiEntireJet p z := by
    funext p i
    fin_cases i <;> simp [Z0, weightedChernJet_apply, weightedBiEntireJet_apply, w, mul_add]
  rwa [hdiag, hfun] at hadd

/-! ### 2. Coordinate Splitting and Local Nonvanishing Decompositions -/

/-- Drop coordinate `j` from a sequence `a : ℕ → ℂ`. -/
def dropCoord (j : ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k < j then a k else a (k + 1)

/-- Unapplied definitional unfolding of `dropCoord`. -/
theorem dropCoord_def (j : ℕ) (a : ℕ → ℂ) :
    dropCoord j a = fun k ↦ if k < j then a k else a (k + 1) := by rfl

/-- Pointwise evaluation of `dropCoord`. -/
@[simp, grind =]
theorem dropCoord_apply (j : ℕ) (a : ℕ → ℂ) (k : ℕ) :
    dropCoord j a k = if k < j then a k else a (k + 1) := by rfl

/-- Insert value `x : ℂ` at coordinate `j` of a sequence `b : ℕ → ℂ`. -/
def insertCoord (j : ℕ) (x : ℂ) (b : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k < j then b k else if k = j then x else b (k - 1)

/-- Unapplied definitional unfolding of `insertCoord`. -/
theorem insertCoord_def (j : ℕ) (x : ℂ) (b : ℕ → ℂ) :
    insertCoord j x b = fun k ↦ if k < j then b k else if k = j then x else b (k - 1) := by rfl

/-- Pointwise evaluation of `insertCoord`. -/
@[simp, grind =]
theorem insertCoord_apply (j : ℕ) (x : ℂ) (b : ℕ → ℂ) (k : ℕ) :
    insertCoord j x b k = if k < j then b k else if k = j then x else b (k - 1) := by rfl

/-- Reinserting `a j` into `dropCoord j a` recovers `a`. -/
@[simp, grind =]
theorem insertCoord_dropCoord (j : ℕ) (a : ℕ → ℂ) :
    insertCoord j (a j) (dropCoord j a) = a := by
  funext k
  simp only [insertCoord_apply, dropCoord_apply]
  split_ifs with h1 h2 h3
  · rfl
  · subst h2; rfl
  · omega
  · congr 1; omega

/-- Dropping coordinate `j` after inserting `x` at `j` recovers `b`. -/
@[simp, grind =]
theorem dropCoord_insertCoord (j : ℕ) (x : ℂ) (b : ℕ → ℂ) :
    dropCoord j (insertCoord j x b) = b := by
  funext k
  simp only [dropCoord_apply, insertCoord_apply]
  split_ifs <;> first | rfl | omega

/-- Inserting a coordinate preserves temperedness. -/
theorem isTemperedSeq_insertCoord {j : ℕ} {x : ℂ} {b : ℕ → ℂ} (hb : IsTemperedSeq b) :
    IsTemperedSeq (insertCoord j x b) := by
  rw [isTemperedSeq_iff] at hb ⊢
  rcases hb with ⟨C, N, hC⟩
  refine ⟨max (max C 0) ‖x‖, N, fun k ↦ ?_⟩
  simp only [insertCoord_apply]
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ N := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  split_ifs with hk1 hk2
  · exact (hC k).trans (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (le_max_left _ _))
      (by positivity))
  · exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) h1)
  · have hk_le : ((k - 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : k - 1 ≤ k := Nat.sub_le k 1
      linarith [Nat.cast_le (α := ℝ).mpr this]
    have hpow : (((k - 1 : ℕ) : ℝ) + 1) ^ N ≤ ((k : ℝ) + 1) ^ N :=
      pow_le_pow_left₀ (by positivity) hk_le N
    exact (hC (k - 1)).trans ((mul_le_mul (le_max_left C 0) hpow (by positivity)
      (le_max_right C 0)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

/-- Dropping a coordinate preserves temperedness. -/
theorem isTemperedSeq_dropCoord {j : ℕ} {a : ℕ → ℂ} (ha : IsTemperedSeq a) :
    IsTemperedSeq (dropCoord j a) := by
  rw [isTemperedSeq_iff] at ha ⊢
  rcases ha with ⟨C, N, hC⟩
  refine ⟨max C 0 * (2 : ℝ) ^ N, N, fun k ↦ ?_⟩
  simp only [dropCoord_apply]
  have hk_le : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  split_ifs with hk
  · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    calc ‖a k‖ ≤ max C 0 * ((k : ℝ) + 1) ^ N :=
          (hC k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ ≤ (max C 0 * (2 : ℝ) ^ N) * ((k : ℝ) + 1) ^ N := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (by positivity) h2) (le_max_right _ _)
  · calc ‖a (k + 1)‖ ≤ max C 0 * (((k + 1 : ℕ) : ℝ) + 1) ^ N :=
          (hC (k + 1)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ ≤ max C 0 * (2 * ((k : ℝ) + 1)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_le N) (le_max_right _ _)
      _ = max C 0 * (2 : ℝ) ^ N * ((k : ℝ) + 1) ^ N := by rw [mul_pow]; ring

/-- Measurability of `dropCoord j`. -/
theorem measurable_dropCoord (j : ℕ) : Measurable (dropCoord j) :=
  Measurable.of_eval fun k ↦ by
    simp only [dropCoord_apply]
    split_ifs <;> exact measurable_pi_apply _

/-- Measurability of `b ↦ insertCoord j x b`. -/
theorem measurable_insertCoord (j : ℕ) (x : ℂ) : Measurable (insertCoord j x) :=
  Measurable.of_eval fun k ↦ by
    simp only [insertCoord_apply]
    split_ifs
    · exact measurable_pi_apply k
    · exact measurable_const
    · exact measurable_pi_apply (k - 1)

private def skipIdx (j : ℕ) (k : ℕ) : ℕ :=
  if k < j then k else k + 1

private lemma skipIdx_injective (j : ℕ) : Function.Injective (skipIdx j) := by
  intro k₁ k₂ h
  simp only [skipIdx] at h
  split_ifs at h <;> omega

private lemma disjoint_range_const_skipIdx (j : ℕ) :
    Disjoint (Set.range fun _ : Unit ↦ j) (Set.range (skipIdx j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, rfl⟩ ⟨k, hk⟩
  simp only [skipIdx] at hk
  split_ifs at hk <;> omega

/-- Joint distribution of `(a j, dropCoord j a)` under `whiteNoiseMeasure` is the product
`stdComplexGaussianMeasure.prod whiteNoiseMeasure`. -/
theorem map_eval_dropCoord_whiteNoiseMeasure (j : ℕ) :
    whiteNoiseMeasure.map (fun a : ℕ → ℂ ↦ (a j, dropCoord j a)) =
      stdComplexGaussianMeasure.prod whiteNoiseMeasure := by
  have hpair := infinitePi_map_pair_comp (fun _ : ℕ ↦ stdComplexGaussianMeasure)
    (e := fun _ : Unit ↦ j) (skipIdx_injective j) (disjoint_range_const_skipIdx j)
  let φ : (Unit → ℂ) × (ℕ → ℂ) → ℂ × (ℕ → ℂ) := fun p ↦ (p.1 (), p.2)
  have hφ : Measurable φ := ((measurable_pi_apply ()).comp measurable_fst).prodMk measurable_snd
  have hskip_meas : Measurable (fun x : ℕ → ℂ ↦ fun k ↦ x (skipIdx j k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (skipIdx j k)
  have hconst_meas : Measurable (fun x : ℕ → ℂ ↦ fun _ : Unit ↦ x j) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply j
  have hmap := congrArg (Measure.map φ) hpair
  rw [Measure.map_map hφ (hconst_meas.prodMk hskip_meas)] at hmap
  have hcomp : φ ∘ (fun x : ℕ → ℂ ↦ (fun _ : Unit ↦ x j, fun k ↦ x (skipIdx j k))) =
      fun a : ℕ → ℂ ↦ (a j, dropCoord j a) := by
    funext a
    refine Prod.ext rfl (funext fun k ↦ ?_)
    simp only [φ, Function.comp_apply, skipIdx, dropCoord_apply]
    split_ifs <;> rfl
  have hrhs : ((Measure.infinitePi (fun _ : ℕ ↦ stdComplexGaussianMeasure)).map
      (fun x _ ↦ x j)).map (fun f : Unit → ℂ ↦ f ()) = stdComplexGaussianMeasure := by
    rw [Measure.map_map (measurable_pi_apply ()) hconst_meas]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ stdComplexGaussianMeasure) j
  rw [whiteNoiseMeasure_def, ← hcomp]
  refine hmap.trans ?_
  have hprod : (((Measure.infinitePi (fun _ : ℕ ↦ stdComplexGaussianMeasure)).map
      fun x (_ : Unit) ↦ x j).prod
      (Measure.infinitePi fun _ : ℕ ↦ stdComplexGaussianMeasure)).map φ =
      (((Measure.infinitePi (fun _ : ℕ ↦ stdComplexGaussianMeasure)).map
          fun x (_ : Unit) ↦ x j).map (fun f : Unit → ℂ ↦ f ())).prod
        ((Measure.infinitePi fun _ : ℕ ↦ stdComplexGaussianMeasure).map id) :=
    (Measure.map_prod_map _ _ (measurable_pi_apply ()) measurable_id).symm
  rw [hprod, hrhs, Measure.map_id]

/-- Dropping coordinate `j` preserves `whiteNoiseMeasure`. -/
theorem map_dropCoord_whiteNoiseMeasure (j : ℕ) :
    whiteNoiseMeasure.map (dropCoord j) = whiteNoiseMeasure := by
  have h := congrArg (Measure.map Prod.snd) (map_eval_dropCoord_whiteNoiseMeasure j)
  rw [Measure.map_map measurable_snd ((measurable_pi_apply j).prodMk (measurable_dropCoord j)),
    Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- Under `whiteNoiseMeasure`, coordinate `a j` is independent of the remaining sequence
`dropCoord j a`. -/
theorem indepFun_eval_dropCoord (j : ℕ) :
    IndepFun (fun a : ℕ → ℂ ↦ a j) (dropCoord j) whiteNoiseMeasure := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable
    (measurable_dropCoord j).aemeasurable, map_eval_dropCoord_whiteNoiseMeasure j,
    (hasLaw_eval_whiteNoiseMeasure j).map_eq, map_dropCoord_whiteNoiseMeasure j]

private lemma tsum_insertCoord_split {j : ℕ} {a : ℕ → ℂ} {φ : ℕ → ℂ}
    (hsum : Summable (fun k : ℕ ↦ a k * φ k)) :
    ∑' k : ℕ, a k * φ k = a j * φ j + ∑' k : ℕ, insertCoord j 0 (dropCoord j a) k * φ k := by
  have hzero : Summable (fun k : ℕ ↦ if k = j then a j * φ j else 0) :=
    (hasSum_ite_eq j (a j * φ j)).summable
  have hterm : ∀ k : ℕ, a k * φ k =
      (if k = j then a j * φ j else 0) + insertCoord j 0 (dropCoord j a) k * φ k := fun k ↦ by
    simp only [insertCoord_apply, dropCoord_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hlt : k < j
      · simp [hkj, hlt]
      · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkj)
        have hsub_not_lt : ¬(k - 1 < j) := by omega
        have hsub_add : k - 1 + 1 = k := by omega
        simp [hkj, hlt, hsub_not_lt, hsub_add]
  have hrem : Summable (fun k : ℕ ↦ insertCoord j 0 (dropCoord j a) k * φ k) := by
    refine (hsum.sub hzero).congr fun k ↦ ?_
    rw [hterm k]; ring
  have hadd : (fun k : ℕ ↦ a k * φ k) =
      fun k ↦ (if k = j then a j * φ j else 0) + insertCoord j 0 (dropCoord j a) k * φ k :=
    funext hterm
  rw [hadd, hzero.tsum_add hrem, tsum_ite_eq]

/-- Remainder function `H₁(υ, z)` for isolating coordinate `a 1` from `chernRaise (gef a) z` on
the disk `Metric.ball (0 : ℂ) (3 / 4)`. -/
def chernSplitH1 (υ : ℕ → ℂ) (z : ℂ) : ℂ :=
  -(chernCritFun (insertCoord 1 0 υ) z) / (1 - ((‖z‖ ^ 2 : ℝ) : ℂ))

/-- Unapplied definitional unfolding of `chernSplitH1`. -/
theorem chernSplitH1_def (υ : ℕ → ℂ) :
    chernSplitH1 υ = fun z ↦ -(chernCritFun (insertCoord 1 0 υ) z) /
      (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `chernSplitH1`. -/
@[simp, grind =]
theorem chernSplitH1_apply (υ : ℕ → ℂ) (z : ℂ) :
    chernSplitH1 υ z = -(chernCritFun (insertCoord 1 0 υ) z) / (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Remainder function `H₀(υ, z)` for isolating coordinate `a 0` from `chernRaise (gef a) z` on
the exterior domain `{z : ℂ | 1 / 2 < ‖z‖}`. -/
def chernSplitH0 (υ : ℕ → ℂ) (z : ℂ) : ℂ :=
  -(chernCritFun (insertCoord 0 0 υ) z) / (-conj z)

/-- Unapplied definitional unfolding of `chernSplitH0`. -/
theorem chernSplitH0_def (υ : ℕ → ℂ) :
    chernSplitH0 υ = fun z ↦ -(chernCritFun (insertCoord 0 0 υ) z) / (-conj z) := by rfl

/-- Pointwise evaluation of `chernSplitH0`. -/
@[simp, grind =]
theorem chernSplitH0_apply (υ : ℕ → ℂ) (z : ℂ) :
    chernSplitH0 υ z = -(chernCritFun (insertCoord 0 0 υ) z) / (-conj z) := by rfl

/-- Remainder function `H_gef(υ, z)` for isolating coordinate `a 0` from `gef a z` on `ℂ`. -/
def gefSplitH0 (υ : ℕ → ℂ) (z : ℂ) : ℂ :=
  -gef (insertCoord 0 0 υ) z

/-- Unapplied definitional unfolding of `gefSplitH0`. -/
theorem gefSplitH0_def (υ : ℕ → ℂ) :
    gefSplitH0 υ = fun z ↦ -gef (insertCoord 0 0 υ) z := by rfl

/-- Pointwise evaluation of `gefSplitH0`. -/
@[simp, grind =]
theorem gefSplitH0_apply (υ : ℕ → ℂ) (z : ℂ) :
    gefSplitH0 υ z = -gef (insertCoord 0 0 υ) z := by rfl

/-- Remainder function `H_hol(υ, z)` for isolating coordinate `a 1` from `deriv (gef a) z`
on `ℂ`. -/
def holDerivSplitH1 (υ : ℕ → ℂ) (z : ℂ) : ℂ :=
  -(∑' k : ℕ, insertCoord 1 0 υ k * holDerivCoef1 z k)

/-- Unapplied definitional unfolding of `holDerivSplitH1`. -/
theorem holDerivSplitH1_def (υ : ℕ → ℂ) :
    holDerivSplitH1 υ = fun z ↦ -(∑' k : ℕ, insertCoord 1 0 υ k * holDerivCoef1 z k) := by rfl

/-- Pointwise evaluation of `holDerivSplitH1`. -/
@[simp, grind =]
theorem holDerivSplitH1_apply (υ : ℕ → ℂ) (z : ℂ) :
    holDerivSplitH1 υ z = -(∑' k : ℕ, insertCoord 1 0 υ k * holDerivCoef1 z k) := by rfl

/-- On `Metric.ball (0 : ℂ) (3 / 4)`, `1 - (‖z‖ ^ 2 : ℂ) ≠ 0`. -/
theorem one_sub_norm_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (3 / 4)) :
    (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  rw [mem_ball_zero_iff] at hz
  have hreal : (1 : ℝ) - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  exact_mod_cast hreal

/-- Coordinate-1 splitting of `chernRaise (gef a) z` on `Metric.ball (0 : ℂ) (3 / 4)`. -/
theorem chernRaise_gef_split_one {a : ℕ → ℂ} (ha : IsTemperedSeq a) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (3 / 4)) :
    chernRaise (gef a) z =
      (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) * (a 1 - chernSplitH1 (dropCoord 1 a) z) := by
  have hne := one_sub_norm_sq_ne_zero_of_mem_ball hz
  rw [chernRaise_gef_eq_chernCritFun ha z, chernCritFun_apply,
    tsum_insertCoord_split (j := 1) (summable_chernCritFun_term ha z)]
  have hc1 : (((1 : ℕ) : ℂ) * z ^ (1 - 1) - conj z * z ^ 1) /
      ((Real.sqrt ((1 : ℕ).factorial : ℝ) : ℝ) : ℂ) = 1 - ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, pow_one, Nat.factorial_one, Real.sqrt_one,
      Complex.ofReal_one, div_one, one_mul]
    rw [mul_comm (conj z) z, mul_conj_ofReal_sq]
  rw [hc1, chernSplitH1_apply, chernCritFun_apply]
  field_simp [hne]
  ring

/-- `C¹` smoothness of `chernSplitH1 υ` on `Metric.ball (0 : ℂ) (3 / 4)` for tempered `υ`. -/
theorem contDiffOn_chernSplitH1 {υ : ℕ → ℂ} (hυ : IsTemperedSeq υ) :
    ContDiffOn ℝ 1 (chernSplitH1 υ) (Metric.ball (0 : ℂ) (3 / 4)) := by
  have hins : IsTemperedSeq (insertCoord 1 0 υ) := isTemperedSeq_insertCoord hυ
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ -(chernCritFun (insertCoord 1 0 υ) z)) := by
    have heq : chernCritFun (insertCoord 1 0 υ) = chernRaise (gef (insertCoord 1 0 υ)) :=
      funext fun z ↦ (chernRaise_gef_eq_chernCritFun hins z).symm
    rw [heq]
    exact (contDiff_chernRaise_gef hins).neg
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
    have heq : (fun z : ℂ ↦ (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ)) = fun z ↦ 1 - z * conj z :=
      funext fun z ↦ by rw [mul_conj_ofReal_sq]
    rw [heq]
    exact contDiff_const.sub (contDiff_id.mul Complex.conjCLE.contDiff)
  have hle : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  rw [chernSplitH1_def]
  simp_rw [div_eq_mul_inv]
  exact ((hnum.of_le hle).contDiffOn).mul
    (((hden.of_le hle).contDiffOn).inv fun z hz ↦ one_sub_norm_sq_ne_zero_of_mem_ball hz)

/-- Pointwise measurability of `υ ↦ chernSplitH1 υ z`. -/
theorem measurable_chernSplitH1 (z : ℂ) : Measurable (fun υ : ℕ → ℂ ↦ chernSplitH1 υ z) := by
  simp_rw [chernSplitH1_apply]
  exact ((measurable_chernCritFun z).comp (measurable_insertCoord 1 0)).neg.div measurable_const

/-- Coordinate-0 splitting of `chernRaise (gef a) z` on `{z : ℂ | 1 / 2 < ‖z‖}`. -/
theorem chernRaise_gef_split_zero {a : ℕ → ℂ} (ha : IsTemperedSeq a) {z : ℂ}
    (hz : z ∈ {w : ℂ | (1 : ℝ) / 2 < ‖w‖}) :
    chernRaise (gef a) z = (-conj z) * (a 0 - chernSplitH0 (dropCoord 0 a) z) := by
  have hz0 : z ≠ 0 := by
    intro h; change (1 : ℝ) / 2 < ‖z‖ at hz; rw [h, norm_zero] at hz; norm_num at hz
  have hne : -conj z ≠ 0 := neg_ne_zero.mpr (by simpa using hz0)
  rw [chernRaise_gef_eq_chernCritFun ha z, chernCritFun_apply,
    tsum_insertCoord_split (j := 0) (summable_chernCritFun_term ha z)]
  have hc0 : (((0 : ℕ) : ℂ) * z ^ (0 - 1) - conj z * z ^ 0) /
      ((Real.sqrt ((0 : ℕ).factorial : ℝ) : ℝ) : ℂ) = -conj z := by
    simp
  rw [hc0, chernSplitH0_apply, chernCritFun_apply, mul_sub, mul_div_cancel₀ _ hne]
  ring

/-- `C¹` smoothness of `chernSplitH0 υ` on `{z : ℂ | 1 / 2 < ‖z‖}` for tempered `υ`. -/
theorem contDiffOn_chernSplitH0 {υ : ℕ → ℂ} (hυ : IsTemperedSeq υ) :
    ContDiffOn ℝ 1 (chernSplitH0 υ) {w : ℂ | (1 : ℝ) / 2 < ‖w‖} := by
  have hins : IsTemperedSeq (insertCoord 0 0 υ) := isTemperedSeq_insertCoord hυ
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ -(chernCritFun (insertCoord 0 0 υ) z)) := by
    have heq : chernCritFun (insertCoord 0 0 υ) = chernRaise (gef (insertCoord 0 0 υ)) :=
      funext fun z ↦ (chernRaise_gef_eq_chernCritFun hins z).symm
    rw [heq]
    exact (contDiff_chernRaise_gef hins).neg
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ -conj z) := Complex.conjCLE.contDiff.neg
  have hle : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  rw [chernSplitH0_def]
  simp_rw [div_eq_mul_inv]
  refine ((hnum.of_le hle).contDiffOn).mul (((hden.of_le hle).contDiffOn).inv fun z hz ↦ ?_)
  have hz0 : z ≠ 0 := by
    intro h; change (1 : ℝ) / 2 < ‖z‖ at hz; rw [h, norm_zero] at hz; norm_num at hz
  exact neg_ne_zero.mpr (by simpa using hz0)

/-- Pointwise measurability of `υ ↦ chernSplitH0 υ z`. -/
theorem measurable_chernSplitH0 (z : ℂ) : Measurable (fun υ : ℕ → ℂ ↦ chernSplitH0 υ z) := by
  simp_rw [chernSplitH0_apply]
  exact ((measurable_chernCritFun z).comp (measurable_insertCoord 0 0)).neg.div measurable_const

/-- Global coordinate-0 splitting of `gef a z` on `ℂ`. -/
theorem gef_split_zero {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    gef a z = a 0 - gefSplitH0 (dropCoord 0 a) z := by
  have hsum : Summable (fun k : ℕ ↦ a k * fockCoef0 z k) :=
    (summable_gef_term ha z).congr fun k ↦ by simp [fockCoef0_apply]; ring
  have hgef : gef a z = ∑' k : ℕ, a k * fockCoef0 z k := by
    rw [gef_apply]; exact tsum_congr fun k ↦ by simp [fockCoef0_apply]; ring
  rw [hgef, tsum_insertCoord_split (j := 0) hsum]
  have hc0 : fockCoef0 z 0 = 1 := by simp [fockCoef0_apply]
  have hrem : gef (insertCoord 0 0 (dropCoord 0 a)) z =
      ∑' k : ℕ, insertCoord 0 0 (dropCoord 0 a) k * fockCoef0 z k := by
    rw [gef_apply]; exact tsum_congr fun k ↦ by
      simp only [fockCoef0_apply]; ring
  rw [hc0, mul_one, gefSplitH0_apply, hrem]; ring

/-- Smoothness of `gefSplitH0 υ` on `ℂ` for tempered `υ`. -/
theorem contDiff_gefSplitH0 {υ : ℕ → ℂ} (hυ : IsTemperedSeq υ) :
    ContDiff ℝ (⊤ : ℕ∞) (gefSplitH0 υ) := by
  rw [gefSplitH0_def]
  exact (contDiff_gef (isTemperedSeq_insertCoord hυ)).neg

/-- Pointwise measurability of `υ ↦ gefSplitH0 υ z`. -/
theorem measurable_gefSplitH0 (z : ℂ) : Measurable (fun υ : ℕ → ℂ ↦ gefSplitH0 υ z) := by
  simp_rw [gefSplitH0_apply]
  exact ((measurable_gef z).comp (measurable_insertCoord 0 0)).neg

/-- Global coordinate-1 splitting of `deriv (gef a) z` on `ℂ`. -/
theorem deriv_gef_split_one {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    deriv (gef a) z = a 1 - holDerivSplitH1 (dropCoord 1 a) z := by
  have hsum : Summable (fun k : ℕ ↦ a k * holDerivCoef1 z k) :=
    (summable_gef_deriv_term ha z).congr fun k ↦ by simp [holDerivCoef1_apply]
  rw [deriv_gef ha z]
  have hrew : (∑' k : ℕ, a k * ((k : ℂ) * z ^ (k - 1) /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) = ∑' k : ℕ, a k * holDerivCoef1 z k :=
    tsum_congr fun k ↦ by simp [holDerivCoef1_apply]
  rw [hrew, tsum_insertCoord_split (j := 1) hsum]
  have hc1 : holDerivCoef1 z 1 = 1 := by simp [holDerivCoef1_apply]
  rw [hc1, mul_one, holDerivSplitH1_apply]; ring

/-- Smoothness of `holDerivSplitH1 υ` on `ℂ` for tempered `υ`. -/
theorem contDiff_holDerivSplitH1 {υ : ℕ → ℂ} (hυ : IsTemperedSeq υ) :
    ContDiff ℝ (⊤ : ℕ∞) (holDerivSplitH1 υ) := by
  have hins : IsTemperedSeq (insertCoord 1 0 υ) := isTemperedSeq_insertCoord hυ
  have heq : holDerivSplitH1 υ = fun z ↦ -deriv (gef (insertCoord 1 0 υ)) z := by
    funext z
    rw [holDerivSplitH1_apply, deriv_gef hins z]
    congr 1
    exact tsum_congr fun k ↦ by simp [holDerivCoef1_apply]
  rw [heq]
  exact (((differentiable_gef hins).deriv.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ).neg

/-- Pointwise measurability of `υ ↦ holDerivSplitH1 υ z`. -/
theorem measurable_holDerivSplitH1 (z : ℂ) :
    Measurable (fun υ : ℕ → ℂ ↦ holDerivSplitH1 υ z) := by
  have hrew : (fun υ : ℕ → ℂ ↦ holDerivSplitH1 υ z) =
      fun υ ↦ -whiteNoisePairing (insertCoord 1 0 υ) (holDerivCoef1 z) := by
    funext υ; simp [holDerivSplitH1_apply, whiteNoisePairing_apply]
  rw [hrew]
  exact ((measurable_whiteNoisePairing (holDerivCoef1 z)).comp (measurable_insertCoord 1 0)).neg

end Papers.arxiv_2210_06721
