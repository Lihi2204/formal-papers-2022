module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "MmWave 6D Radio Localization with a Snapshot Observation
   from a Single BS", arXiv:2204.05189 (v1), https://arxiv.org/abs/2204.05189. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05189.GeometryModel
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.VonMises.Basic
public import PaperLib.Analysis.Matrix.OrthogonalRiemannian
public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.InformationTheory.FisherInformation.Score.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Channel Parameter Likelihoods, `SO(3)` Manifold Optimization, and Von Mises Fisher Information

Formalizes Section III (`sec:Methodology`, Eqs. (7)–(15)) and the Von Mises Fisher information
identity of Section VI-B (`subsection: obtaining independent parameters`, Eq. (29)) from
Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, and Henk Wymeersch, *MmWave 6D
Radio Localization with a Snapshot Observation from a Single BS* (`arXiv:2204.05189v1`), proved
in Lean with standard Lean axioms.

## Main declarations

* `toaCovariance`, `toaLikelihood`, `toaCovariance_posDef`, `toaCovariance_inv`,
  `neg_log_toaLikelihood`: diagonal ToA covariance matrix, multivariate Gaussian ToA likelihood,
  positive definiteness, inverse, and negative log-likelihood expansion (Eq. (7)).
* `anglePairLikelihood`, `aoaLikelihood`, `aodLikelihood`, `jointMeasurementLikelihood`,
  `negLogLikelihood`, `likelihoodNormConst`, `jointMeasurementLikelihood_pos`,
  `neg_log_jointMeasurementLikelihood`, `jointMeasurementLikelihood_le_iff_negLogLikelihood_le`:
  Von Mises angle likelihoods, joint measurement likelihood, negative log-likelihood objective, and
  ML–NLL equivalence over `SO(3) × Euclidean` (Eqs. (8a)–(8b), (10), (12)).
* `so3TangentProj`, `so3TangentProj_eq`, `so3TangentProj_mem_stiefelTangentSubspace`,
  `inner_so3TangentProj_left`, `so3PolarRetractionMat`, `so3PolarRetraction`,
  `so3PolarRetractionMat_mem_specialOrthogonalGroup`, `so3PolarRetractionMat_eq_stiefelPolarFactor`,
  `riemannianGradientStep`, `alternatingRiemannianStep`: `SO(3)` tangent projection, polar
  retraction preservation of `SO(3)` (`det = 1`), Riemannian gradient step, and alternating
  coordinate descent step (Eqs. (13)–(15)).
* `integral_vonMises_score_eq_zero`, `integral_vonMises_score_sq`,
  `hasScoreAt_vonMisesMeasure`, `fisherInfo_vonMisesMeasure`: zero-mean score identity, exact
  Von Mises Fisher information `κ * I₁(κ) / I₀(κ)` (Eq. (29)), positivity, high-SNR bound, and
  DQM score / `InformationTheory.fisherInfo` evaluation.

## Source correspondence

* `main.tex` (, Eqs. (7)–(15), and
  ).

## Formalization Notes

None in Section III or Eq. (29); compiled discrepancies in Section IV and Appendix B are tracked
separately in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2204_05189

open MeasureTheory Filter Set Topology
open scoped Real Matrix InnerProductSpace ENNReal

/-! ### 1. Time-of-Arrival Multivariate Gaussian Likelihood (Eq. 7) -/

section ToALikelihood

/-- Diagonal ToA covariance matrix `Σ_τ = diag(σ₀², ..., σ_M²)`. -/
def toaCovariance {M : ℕ} (sigmaSq : Fin (M + 1) → ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.diagonal sigmaSq

/-- Definitional unfolding of `toaCovariance`. -/
theorem toaCovariance_def {M : ℕ} (sigmaSq : Fin (M + 1) → ℝ) :
    toaCovariance sigmaSq = Matrix.diagonal sigmaSq :=
  rfl

/-- Entrywise evaluation of `toaCovariance`. -/
@[simp, grind =]
theorem toaCovariance_apply {M : ℕ} (sigmaSq : Fin (M + 1) → ℝ) (i j : Fin (M + 1)) :
    toaCovariance sigmaSq i j = if i = j then sigmaSq i else 0 :=
  Matrix.diagonal_apply sigmaSq i j

/-- When every variance `sigmaSq m > 0`, `toaCovariance sigmaSq` is positive definite. -/
theorem toaCovariance_posDef {M : ℕ} {sigmaSq : Fin (M + 1) → ℝ}
    (hσ : ∀ m, 0 < sigmaSq m) :
    (toaCovariance sigmaSq).PosDef :=
  Matrix.PosDef.diagonal hσ

/-- Determinant of the diagonal ToA covariance matrix `∏ m, sigmaSq m`. -/
theorem toaCovariance_det {M : ℕ} (sigmaSq : Fin (M + 1) → ℝ) :
    (toaCovariance sigmaSq).det = ∏ m : Fin (M + 1), sigmaSq m :=
  Matrix.det_diagonal

/-- Strict positivity of `(toaCovariance sigmaSq).det` when `∀ m, 0 < sigmaSq m`. -/
theorem toaCovariance_det_pos {M : ℕ} {sigmaSq : Fin (M + 1) → ℝ}
    (hσ : ∀ m, 0 < sigmaSq m) :
    0 < (toaCovariance sigmaSq).det :=
  (toaCovariance_posDef hσ).det_pos

/-- Closed-form inverse `(toaCovariance sigmaSq)⁻¹ = diag(sigmaSq m ⁻¹)` for positive variances. -/
theorem toaCovariance_inv {M : ℕ} {sigmaSq : Fin (M + 1) → ℝ}
    (hσ : ∀ m, 0 < sigmaSq m) :
    (toaCovariance sigmaSq)⁻¹ = Matrix.diagonal (fun m ↦ (sigmaSq m)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [toaCovariance_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hσ i).ne']
  · simp [hij]

/-- Multivariate Gaussian ToA likelihood `p(τ̂ | τ)` from Eq. (7), evaluated via
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
noncomputable def toaLikelihood {M : ℕ} (sigmaSq : Fin (M + 1) → ℝ)
    (tauHat tau : Fin (M + 1) → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (WithLp.toLp 2 tau) (toaCovariance sigmaSq) (WithLp.toLp 2 tauHat)

/-- Definitional unfolding of `toaLikelihood`. -/
theorem toaLikelihood_def {M : ℕ} (sigmaSq : Fin (M + 1) → ℝ)
    (tauHat tau : Fin (M + 1) → ℝ) :
    toaLikelihood sigmaSq tauHat tau =
      TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 tau) (toaCovariance sigmaSq) (WithLp.toLp 2 tauHat) :=
  rfl

/-- Strict positivity of `toaLikelihood` when every variance is positive. -/
theorem toaLikelihood_pos {M : ℕ} {sigmaSq : Fin (M + 1) → ℝ}
    (hσ : ∀ m, 0 < sigmaSq m) (tauHat tau : Fin (M + 1) → ℝ) :
    0 < toaLikelihood sigmaSq tauHat tau :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos (toaCovariance_det_pos hσ) _ _

/-- Negative log-likelihood of the multivariate Gaussian ToA model:
`-log p(τ̂ | τ) = (1 / 2) ∑ (τ̂_m - τ_m)² / σ_m² + ((M + 1) / 2) log(2π) + (1 / 2) ∑ log(σ_m²)`. -/
theorem neg_log_toaLikelihood {M : ℕ} {sigmaSq : Fin (M + 1) → ℝ}
    (hσ : ∀ m, 0 < sigmaSq m) (tauHat tau : Fin (M + 1) → ℝ) :
    -Real.log (toaLikelihood sigmaSq tauHat tau) =
      (1 / 2 : ℝ) * ∑ m : Fin (M + 1), (tauHat m - tau m) ^ 2 / sigmaSq m +
        (((M + 1 : ℝ) / 2) * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * ∑ m : Fin (M + 1), Real.log (sigmaSq m)) := by
  have hdet_pos : 0 < (toaCovariance sigmaSq).det := toaCovariance_det_pos hσ
  have hquad :
      ⟪WithLp.toLp 2 tauHat - WithLp.toLp 2 tau,
        (toaCovariance sigmaSq)⁻¹.toEuclideanLin
          (WithLp.toLp 2 tauHat - WithLp.toLp 2 tau)⟫_ℝ =
        ∑ m : Fin (M + 1), (tauHat m - tau m) ^ 2 / sigmaSq m := by
    rw [toaCovariance_inv hσ, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlin :
        ((Matrix.diagonal (fun j ↦ (sigmaSq j)⁻¹)).toEuclideanLin
          (WithLp.toLp 2 tauHat - WithLp.toLp 2 tau)) m =
          (sigmaSq m)⁻¹ * (tauHat m - tau m) := by
      change (Matrix.diagonal (fun j ↦ (sigmaSq j)⁻¹) *ᵥ
        (WithLp.toLp 2 tauHat - WithLp.toLp 2 tau).ofLp) m = _
      rw [Matrix.mulVec_diagonal]
      rfl
    rw [hlin]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    ring
  rw [toaLikelihood_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hquad, toaCovariance_det]
  have h2pi_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin (M + 1)) : ℝ) / 2) := by positivity
  have hprod_pos : 0 < (∏ m : Fin (M + 1), sigmaSq m) :=
    Finset.prod_pos fun m _ ↦ hσ m
  have hrpow_pos : 0 < (∏ m : Fin (M + 1), sigmaSq m) ^ (-(1 : ℝ) / 2) := by positivity
  rw [Real.log_mul (mul_pos h2pi_pos hrpow_pos).ne' (Real.exp_pos _).ne',
    Real.log_mul h2pi_pos.ne' hrpow_pos.ne', Real.log_exp, Real.log_rpow (by positivity),
    Real.log_rpow hprod_pos, Real.log_prod fun m _ ↦ (hσ m).ne']
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ring

end ToALikelihood

/-! ### 2. Von Mises Angle Likelihoods, Joint Likelihood, and ML–NLL Equivalence (Eqs. 8, 10, 12) -/

section JointLikelihood

/-- Single-path factorized Von Mises angle likelihood `p(θ̂_m | θ_m)` (Eqs. (8a)–(8b)) for a
pair `(az, el)` using `TauCeti.Probability.vonMisesPDFReal`. -/
noncomputable def anglePairLikelihood (kappaAz kappaEl hatAz hatEl az el : ℝ) : ℝ :=
  TauCeti.Probability.vonMisesPDFReal
    (az : AddCircle (2 * Real.pi)) kappaAz (hatAz : AddCircle (2 * Real.pi)) *
  TauCeti.Probability.vonMisesPDFReal
    (el : AddCircle (2 * Real.pi)) kappaEl (hatEl : AddCircle (2 * Real.pi))

/-- Definitional unfolding of `anglePairLikelihood`. -/
theorem anglePairLikelihood_def (kappaAz kappaEl hatAz hatEl az el : ℝ) :
    anglePairLikelihood kappaAz kappaEl hatAz hatEl az el =
      TauCeti.Probability.vonMisesPDFReal
        (az : AddCircle (2 * Real.pi)) kappaAz (hatAz : AddCircle (2 * Real.pi)) *
      TauCeti.Probability.vonMisesPDFReal
        (el : AddCircle (2 * Real.pi)) kappaEl (hatEl : AddCircle (2 * Real.pi)) :=
  rfl

/-- Explicit exponential-Bessel formula for `anglePairLikelihood`. -/
theorem anglePairLikelihood_eq (kappaAz kappaEl hatAz hatEl az el : ℝ) :
    anglePairLikelihood kappaAz kappaEl hatAz hatEl az el =
      (Real.exp (kappaAz * Real.cos (hatAz - az)) / Real.besselI 0 kappaAz) *
      (Real.exp (kappaEl * Real.cos (hatEl - el)) / Real.besselI 0 kappaEl) := by
  rw [anglePairLikelihood_def,
    TauCeti.Probability.vonMisesPDFReal_coe_coe,
    TauCeti.Probability.vonMisesPDFReal_coe_coe]

/-- Positivity of `anglePairLikelihood` for all real parameters. -/
theorem anglePairLikelihood_pos (kappaAz kappaEl hatAz hatEl az el : ℝ) :
    0 < anglePairLikelihood kappaAz kappaEl hatAz hatEl az el :=
  mul_pos (TauCeti.Probability.vonMisesPDFReal_pos _ _ _)
    (TauCeti.Probability.vonMisesPDFReal_pos _ _ _)

/-- Factorized AoA likelihood `p(θ̂_A | θ_A)` across all `M + 1` paths (Eq. (10a)). -/
noncomputable def aoaLikelihood {M : ℕ}
    (kappaAz kappaEl hatAz hatEl az el : Fin (M + 1) → ℝ) : ℝ :=
  ∏ m : Fin (M + 1),
    anglePairLikelihood (kappaAz m) (kappaEl m) (hatAz m) (hatEl m) (az m) (el m)

/-- Definitional unfolding of `aoaLikelihood`. -/
theorem aoaLikelihood_def {M : ℕ}
    (kappaAz kappaEl hatAz hatEl az el : Fin (M + 1) → ℝ) :
    aoaLikelihood kappaAz kappaEl hatAz hatEl az el =
      ∏ m : Fin (M + 1),
        anglePairLikelihood (kappaAz m) (kappaEl m) (hatAz m) (hatEl m) (az m) (el m) :=
  rfl

/-- Factorized AoD likelihood `p(θ̂_D | θ_D)` across all `M + 1` paths (Eq. (10b)). -/
noncomputable def aodLikelihood {M : ℕ}
    (kappaAz kappaEl hatAz hatEl az el : Fin (M + 1) → ℝ) : ℝ :=
  ∏ m : Fin (M + 1),
    anglePairLikelihood (kappaAz m) (kappaEl m) (hatAz m) (hatEl m) (az m) (el m)

/-- Definitional unfolding of `aodLikelihood`. -/
theorem aodLikelihood_def {M : ℕ}
    (kappaAz kappaEl hatAz hatEl az el : Fin (M + 1) → ℝ) :
    aodLikelihood kappaAz kappaEl hatAz hatEl az el =
      ∏ m : Fin (M + 1),
        anglePairLikelihood (kappaAz m) (kappaEl m) (hatAz m) (hatEl m) (az m) (el m) :=
  rfl

/-- Positivity of `aoaLikelihood`. -/
theorem aoaLikelihood_pos {M : ℕ}
    (kappaAz kappaEl hatAz hatEl az el : Fin (M + 1) → ℝ) :
    0 < aoaLikelihood kappaAz kappaEl hatAz hatEl az el :=
  Finset.prod_pos fun _ _ ↦ anglePairLikelihood_pos _ _ _ _ _ _

/-- Positivity of `aodLikelihood`. -/
theorem aodLikelihood_pos {M : ℕ}
    (kappaAz kappaEl hatAz hatEl az el : Fin (M + 1) → ℝ) :
    0 < aodLikelihood kappaAz kappaEl hatAz hatEl az el :=
  Finset.prod_pos fun _ _ ↦ anglePairLikelihood_pos _ _ _ _ _ _

private lemma neg_log_angleProd {M : ℕ}
    (kappaAz kappaEl hatAz hatEl az el : Fin (M + 1) → ℝ) :
    -Real.log (∏ m : Fin (M + 1),
        anglePairLikelihood (kappaAz m) (kappaEl m) (hatAz m) (hatEl m) (az m) (el m)) =
      -(∑ m : Fin (M + 1),
        (kappaAz m * Real.cos (hatAz m - az m) + kappaEl m * Real.cos (hatEl m - el m))) +
        ∑ m : Fin (M + 1),
          (Real.log (Real.besselI 0 (kappaAz m)) + Real.log (Real.besselI 0 (kappaEl m))) := by
  have hterm : ∀ m : Fin (M + 1),
      Real.log (anglePairLikelihood (kappaAz m) (kappaEl m) (hatAz m) (hatEl m) (az m) (el m)) =
        (kappaAz m * Real.cos (hatAz m - az m) + kappaEl m * Real.cos (hatEl m - el m)) -
          (Real.log (Real.besselI 0 (kappaAz m)) + Real.log (Real.besselI 0 (kappaEl m))) := by
    intro m
    rw [anglePairLikelihood_eq]
    have hIaz : 0 < Real.besselI 0 (kappaAz m) := Real.besselI_zero_left_pos _
    have hIel : 0 < Real.besselI 0 (kappaEl m) := Real.besselI_zero_left_pos _
    rw [Real.log_mul (div_pos (Real.exp_pos _) hIaz).ne' (div_pos (Real.exp_pos _) hIel).ne',
      Real.log_div (Real.exp_pos _).ne' hIaz.ne', Real.log_div (Real.exp_pos _).ne' hIel.ne',
      Real.log_exp, Real.log_exp]
    ring
  rw [Real.log_prod fun m _ ↦ (anglePairLikelihood_pos _ _ _ _ _ _).ne']
  simp_rw [hterm, Finset.sum_sub_distrib]
  ring

/-- Joint measurement likelihood `p(η̂ | η(R_UE, ζ))` (Eq. (10)) evaluated at geometric
predictions `(aoaAz, aoaEl, aodAz, aodEl, toa)`. -/
noncomputable def jointMeasurementLikelihood {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ)
    (azAHat elAHat azDHat elDHat tauHat : Fin (M + 1) → ℝ)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) : ℝ :=
  aoaLikelihood kappaAaz kappaAel azAHat elAHat
      (aoaAz pBS pUE RUE pIP) (aoaEl pBS pUE RUE pIP) *
    aodLikelihood kappaDaz kappaDel azDHat elDHat
      (aodAz pBS pUE RBS pIP) (aodEl pBS pUE RBS pIP) *
    toaLikelihood sigmaSq tauHat (toa c pBS pUE pIP b)

/-- Definitional unfolding of `jointMeasurementLikelihood`. -/
theorem jointMeasurementLikelihood_def {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ)
    (azAHat elAHat azDHat elDHat tauHat : Fin (M + 1) → ℝ)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
        azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b =
      aoaLikelihood kappaAaz kappaAel azAHat elAHat
          (aoaAz pBS pUE RUE pIP) (aoaEl pBS pUE RUE pIP) *
        aodLikelihood kappaDaz kappaDel azDHat elDHat
          (aodAz pBS pUE RBS pIP) (aodEl pBS pUE RBS pIP) *
        toaLikelihood sigmaSq tauHat (toa c pBS pUE pIP b) :=
  rfl

/-- Strict positivity of `jointMeasurementLikelihood` under positive ToA variances. -/
theorem jointMeasurementLikelihood_pos {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel : Fin (M + 1) → ℝ)
    {sigmaSq : Fin (M + 1) → ℝ} (hσ : ∀ m, 0 < sigmaSq m)
    (azAHat elAHat azDHat elDHat tauHat : Fin (M + 1) → ℝ)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    0 < jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
      azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b :=
  mul_pos
    (mul_pos (aoaLikelihood_pos _ _ _ _ _ _) (aodLikelihood_pos _ _ _ _ _ _))
    (toaLikelihood_pos hσ _ _)

/-- Negative log-likelihood objective `L(R_UE, ζ)` from Eq. (12). -/
noncomputable def negLogLikelihood {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ)
    (azAHat elAHat azDHat elDHat tauHat : Fin (M + 1) → ℝ)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin (M + 1), (tauHat m - toa c pBS pUE pIP b m) ^ 2 / sigmaSq m -
    ∑ m : Fin (M + 1),
      (kappaAaz m * Real.cos (azAHat m - aoaAz pBS pUE RUE pIP m) +
        kappaAel m * Real.cos (elAHat m - aoaEl pBS pUE RUE pIP m)) -
    ∑ m : Fin (M + 1),
      (kappaDaz m * Real.cos (azDHat m - aodAz pBS pUE RBS pIP m) +
        kappaDel m * Real.cos (elDHat m - aodEl pBS pUE RBS pIP m))

/-- Definitional unfolding of `negLogLikelihood`. -/
theorem negLogLikelihood_def {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ)
    (azAHat elAHat azDHat elDHat tauHat : Fin (M + 1) → ℝ)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
        azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b =
      (1 / 2 : ℝ) * ∑ m : Fin (M + 1), (tauHat m - toa c pBS pUE pIP b m) ^ 2 / sigmaSq m -
        ∑ m : Fin (M + 1),
          (kappaAaz m * Real.cos (azAHat m - aoaAz pBS pUE RUE pIP m) +
            kappaAel m * Real.cos (elAHat m - aoaEl pBS pUE RUE pIP m)) -
        ∑ m : Fin (M + 1),
          (kappaDaz m * Real.cos (azDHat m - aodAz pBS pUE RBS pIP m) +
            kappaDel m * Real.cos (elDHat m - aodEl pBS pUE RBS pIP m)) :=
  rfl

/-- Parameter-independent normalization constant linking `-log p(η̂ | η)` and
`negLogLikelihood`. Depends only on `(kappaAaz, kappaAel, kappaDaz, kappaDel, sigmaSq)`. -/
noncomputable def likelihoodNormConst {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ) : ℝ :=
  ((M + 1 : ℝ) / 2) * Real.log (2 * Real.pi) +
    (1 / 2 : ℝ) * ∑ m : Fin (M + 1), Real.log (sigmaSq m) +
    ∑ m : Fin (M + 1),
      (Real.log (Real.besselI 0 (kappaAaz m)) + Real.log (Real.besselI 0 (kappaAel m))) +
    ∑ m : Fin (M + 1),
      (Real.log (Real.besselI 0 (kappaDaz m)) + Real.log (Real.besselI 0 (kappaDel m)))

/-- Definitional unfolding of `likelihoodNormConst`. -/
theorem likelihoodNormConst_def {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ) :
    likelihoodNormConst kappaAaz kappaAel kappaDaz kappaDel sigmaSq =
      ((M + 1 : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * ∑ m : Fin (M + 1), Real.log (sigmaSq m) +
        ∑ m : Fin (M + 1),
          (Real.log (Real.besselI 0 (kappaAaz m)) + Real.log (Real.besselI 0 (kappaAel m))) +
        ∑ m : Fin (M + 1),
          (Real.log (Real.besselI 0 (kappaDaz m)) + Real.log (Real.besselI 0 (kappaDel m))) :=
  rfl

/-- Exact decomposition `-log(jointMeasurementLikelihood) = negLogLikelihood + likelihoodNormConst`
(Eqs. (10)–(12)). -/
theorem neg_log_jointMeasurementLikelihood {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel : Fin (M + 1) → ℝ)
    {sigmaSq : Fin (M + 1) → ℝ} (hσ : ∀ m, 0 < sigmaSq m)
    (azAHat elAHat azDHat elDHat tauHat : Fin (M + 1) → ℝ)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    -Real.log (jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
        azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b) =
      negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
        azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b +
        likelihoodNormConst kappaAaz kappaAel kappaDaz kappaDel sigmaSq := by
  have h1 : 0 < aoaLikelihood kappaAaz kappaAel azAHat elAHat
      (aoaAz pBS pUE RUE pIP) (aoaEl pBS pUE RUE pIP) := aoaLikelihood_pos _ _ _ _ _ _
  have h2 : 0 < aodLikelihood kappaDaz kappaDel azDHat elDHat
      (aodAz pBS pUE RBS pIP) (aodEl pBS pUE RBS pIP) := aodLikelihood_pos _ _ _ _ _ _
  have h3 : 0 < toaLikelihood sigmaSq tauHat (toa c pBS pUE pIP b) := toaLikelihood_pos hσ _ _
  rw [jointMeasurementLikelihood_def,
    Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    aoaLikelihood_def, aodLikelihood_def]
  have haoa := neg_log_angleProd kappaAaz kappaAel azAHat elAHat
    (aoaAz pBS pUE RUE pIP) (aoaEl pBS pUE RUE pIP)
  have haod := neg_log_angleProd kappaDaz kappaDel azDHat elDHat
    (aodAz pBS pUE RBS pIP) (aodEl pBS pUE RBS pIP)
  have htoa := neg_log_toaLikelihood hσ tauHat (toa c pBS pUE pIP b)
  rw [negLogLikelihood_def, likelihoodNormConst_def]
  linarith

/-- **ML–NLL equivalence (Eq. (12))**: for any two candidate states `(pUE₁, RUE₁, pIP₁, b₁)` and
`(pUE₂, RUE₂, pIP₂, b₂)` on `SO(3) × ℝ^{3(M+1)+1}`, maximizing `jointMeasurementLikelihood` is
equivalent to minimizing `negLogLikelihood`. -/
theorem jointMeasurementLikelihood_le_iff_negLogLikelihood_le {M : ℕ}
    (kappaAaz kappaAel kappaDaz kappaDel : Fin (M + 1) → ℝ)
    {sigmaSq : Fin (M + 1) → ℝ} (hσ : ∀ m, 0 < sigmaSq m)
    (azAHat elAHat azDHat elDHat tauHat : Fin (M + 1) → ℝ)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE₁ pUE₂ : EuclideanSpace ℝ (Fin 3))
    (RUE₁ RUE₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP₁ pIP₂ : Fin M → EuclideanSpace ℝ (Fin 3)) (b₁ b₂ : ℝ) :
    jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
        azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE₁ RUE₁ pIP₁ b₁ ≤
      jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
        azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE₂ RUE₂ pIP₂ b₂ ↔
      negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
          azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE₂ RUE₂ pIP₂ b₂ ≤
        negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
          azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE₁ RUE₁ pIP₁ b₁ := by
  have hL1 := jointMeasurementLikelihood_pos kappaAaz kappaAel kappaDaz kappaDel hσ
    azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE₁ RUE₁ pIP₁ b₁
  have hL2 := jointMeasurementLikelihood_pos kappaAaz kappaAel kappaDaz kappaDel hσ
    azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE₂ RUE₂ pIP₂ b₂
  have hlog1 := neg_log_jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel hσ
    azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE₁ RUE₁ pIP₁ b₁
  have hlog2 := neg_log_jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel hσ
    azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE₂ RUE₂ pIP₂ b₂
  rw [← Real.log_le_log_iff hL1 hL2]
  constructor <;> intro h <;> linarith

end JointLikelihood

/-! ### 3. `SO(3)` Tangent Projection and Polar Retraction (Section III-B, Eqs. 13–15) -/

section SO3Manifold

open scoped Matrix.Norms.Frobenius

private lemma coe_mem_orthogonalGroup (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (X : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  X.2.1

private lemma coe_mem_stiefelMatrixSet (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (X : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 3) :=
  Matrix.mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mpr (coe_mem_orthogonalGroup X)

/-- Orthogonal projection `P_X(U)` onto the tangent space `T_X SO(3)` (Eq. (14a)), realized via
`Matrix.orthogonalRiemannianGrad`. -/
noncomputable def so3TangentProj (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.orthogonalRiemannianGrad (X : Matrix (Fin 3) (Fin 3) ℝ) U

/-- Definitional unfolding of `so3TangentProj`. -/
theorem so3TangentProj_def (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) :
    so3TangentProj X U = Matrix.orthogonalRiemannianGrad (X : Matrix (Fin 3) (Fin 3) ℝ) U :=
  rfl

/-- Closed-form skew-symmetric projection formula `P_X(U) = (1/2) • X (Xᵀ U - Uᵀ X)`
(Eq. (14a)). -/
theorem so3TangentProj_eq (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) :
    so3TangentProj X U =
      (1 / 2 : ℝ) •
        ((X : Matrix (Fin 3) (Fin 3) ℝ) *
          ((X : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * U - Uᵀ * (X : Matrix (Fin 3) (Fin 3) ℝ))) := by
  rw [so3TangentProj_def, Matrix.orthogonalRiemannianGrad_def, Matrix.mul_smul]

/-- Agreement of `so3TangentProj X U` with `Matrix.stiefelTangentProj (X : _) U`. -/
theorem so3TangentProj_eq_stiefelTangentProj (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) :
    so3TangentProj X U = Matrix.stiefelTangentProj (X : Matrix (Fin 3) (Fin 3) ℝ) U :=
  Matrix.orthogonalRiemannianGrad_eq_stiefelTangentProj (coe_mem_orthogonalGroup X) U

/-- `so3TangentProj X U` belongs to the Stiefel tangent subspace at `X`. -/
theorem so3TangentProj_mem_stiefelTangentSubspace (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) :
    so3TangentProj X U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.orthogonalRiemannianGrad_mem_stiefelTangentSubspace (coe_mem_orthogonalGroup X) U

/-- Metric projection property of `so3TangentProj` under the Frobenius inner product. -/
theorem inner_so3TangentProj_left (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) :
    ⟪so3TangentProj X U, V⟫_ℝ = ⟪U, V⟫_ℝ :=
  Matrix.inner_orthogonalRiemannianGrad_left (coe_mem_orthogonalGroup X) hV

/-- For every `n × n` real matrix `U`, `I + Uᵀ U` is strictly positive definite. -/
theorem posDef_one_add_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) :
    (1 + Uᵀ * U).PosDef := by
  have hsymm : (1 + Uᵀ * U).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.isSymm_one.add (Matrix.isSymm_transpose_mul_self U)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [star_trivial]
  have hxpos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    refine lt_of_lt_of_le (mul_self_pos.mpr hi) ?_
    exact Finset.single_le_sum (f := fun j ↦ x j * x j)
      (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
  have huxnn : 0 ≤ (U *ᵥ x) ⬝ᵥ (U *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((U *ᵥ x) i)
  linarith

/-- Polar retraction matrix `R_X(U) = (X + U) (I + Uᵀ U)^{-1/2}` on `SO(3)` (Eq. (14b)). -/
noncomputable def so3PolarRetractionMat (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((X : Matrix (Fin 3) (Fin 3) ℝ) + U) * Matrix.posSemidefRpow (-1 / 2 : ℝ) (1 + Uᵀ * U)

/-- Definitional unfolding of `so3PolarRetractionMat`. -/
theorem so3PolarRetractionMat_def (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) :
    so3PolarRetractionMat X U =
      ((X : Matrix (Fin 3) (Fin 3) ℝ) + U) * Matrix.posSemidefRpow (-1 / 2 : ℝ) (1 + Uᵀ * U) :=
  rfl

/-- Basepoint preservation `so3PolarRetractionMat X 0 = X`. -/
@[simp]
theorem so3PolarRetractionMat_zero (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3PolarRetractionMat X 0 = (X : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [so3PolarRetractionMat_def, add_zero, Matrix.transpose_zero, Matrix.zero_mul, add_zero,
    Matrix.posSemidefRpow_one_matrix, Matrix.mul_one]

/-- For every tangent vector `U ∈ T_X SO(3)`, `so3PolarRetractionMat X U ∈ O(3)`. -/
theorem so3PolarRetractionMat_mem_orthogonalGroup (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) :
    so3PolarRetractionMat X U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  set G : Matrix (Fin 3) (Fin 3) ℝ := 1 + Uᵀ * U
  have hG_pd : G.PosDef := posDef_one_add_transpose_mul U
  have hG_psd : G.PosSemidef := hG_pd.posSemidef
  have hA_symm : (Matrix.posSemidefRpow (-1 / 2 : ℝ) G).IsSymm :=
    Matrix.isSymm_posSemidefRpow (-1 / 2 : ℝ) G
  have hgram : ((X : Matrix (Fin 3) (Fin 3) ℝ) + U)ᵀ * ((X : Matrix (Fin 3) (Fin 3) ℝ) + U) = G :=
    Matrix.transpose_add_mul_add_of_mem_stiefelTangentSubspace (coe_mem_stiefelMatrixSet X) hU
  rw [so3PolarRetractionMat_def, Matrix.transpose_mul, hA_symm.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((X : Matrix (Fin 3) (Fin 3) ℝ) + U)ᵀ, hgram]
  nth_rw 2 [← Matrix.posSemidefRpow_one hG_pd.isHermitian]
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hG_psd,
    Matrix.posSemidefRpow_mul_posSemidefRpow hG_psd,
    show (-1 / 2 : ℝ) + (1 + -1 / 2) = 0 by ring,
    Matrix.posSemidefRpow_zero_of_posDef hG_pd]

private lemma smul_mem_stiefelTangentSubspace (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) (t : ℝ) :
    t • U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.mem_stiefelTangentSubspace_iff] at hU ⊢
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hU, smul_zero]

/-- For every tangent vector `U ∈ T_X SO(3)`, `det (so3PolarRetractionMat X U) = 1`. -/
theorem so3PolarRetractionMat_det_eq_one (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) :
    (so3PolarRetractionMat X U).det = 1 := by
  let f : ℝ → ℝ := fun t ↦ (so3PolarRetractionMat X (t • U)).det
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [zero_smul, so3PolarRetractionMat_zero]
    exact X.2.2
  have hf_sq : ∀ t : ℝ, f t = 1 ∨ f t = -1 := by
    intro t
    have horth := so3PolarRetractionMat_mem_orthogonalGroup X
      (smul_mem_stiefelTangentSubspace X hU t)
    have hmul := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp horth
    have hdet : f t * f t = 1 := by
      calc f t * f t = (so3PolarRetractionMat X (t • U))ᵀ.det *
            (so3PolarRetractionMat X (t • U)).det := by rw [Matrix.det_transpose]
        _ = ((so3PolarRetractionMat X (t • U))ᵀ * so3PolarRetractionMat X (t • U)).det :=
            (Matrix.det_mul _ _).symm
        _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hmul]
        _ = 1 := Matrix.det_one
    exact mul_self_eq_one_iff.mp hdet
  have hf_cont : Continuous f := by
    have hG_cont : Continuous fun t : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) + (t • U)ᵀ * (t • U) :=
      continuous_const.add
        ((continuous_id.smul continuous_const).matrix_transpose.matrix_mul
          (continuous_id.smul continuous_const))
    have hpow_cont : Continuous fun t : ℝ ↦
        Matrix.posSemidefRpow (-1 / 2 : ℝ) (1 + (t • U)ᵀ * (t • U)) :=
      (Matrix.continuousOn_posSemidefRpow_posDef (-1 / 2 : ℝ)).comp_continuous hG_cont
        fun t ↦ posDef_one_add_transpose_mul (t • U)
    exact ((continuous_const.add (continuous_id.smul continuous_const)).matrix_mul
      hpow_cont).matrix_det
  by_contra hne
  have hf1 : f 1 = -1 := (hf_sq 1).resolve_left (by simpa [f] using hne)
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf0, hf1]; norm_num
  obtain ⟨t, _, ht0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf_cont.continuousOn hmem
  rcases hf_sq t with h1 | h1 <;> linarith

/-- For every tangent vector `U ∈ T_X SO(3)`, `so3PolarRetractionMat X U ∈ SO(3)`. -/
theorem so3PolarRetractionMat_mem_specialOrthogonalGroup
    (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) :
    so3PolarRetractionMat X U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨so3PolarRetractionMat_mem_orthogonalGroup X hU, so3PolarRetractionMat_det_eq_one X hU⟩

/-- Polar retraction `R_X(U) ∈ SO(3)` as an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`
for `U ∈ T_X SO(3)` (Eq. (14b)). -/
noncomputable def so3PolarRetraction (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨so3PolarRetractionMat X U, so3PolarRetractionMat_mem_specialOrthogonalGroup X hU⟩

/-- Underlying matrix of `so3PolarRetraction`. -/
@[simp]
theorem coe_so3PolarRetraction (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) :
    (so3PolarRetraction X U hU : Matrix (Fin 3) (Fin 3) ℝ) = so3PolarRetractionMat X U :=
  rfl

/-- Basepoint preservation `so3PolarRetraction X 0 _ = X`. -/
@[simp]
theorem so3PolarRetraction_zero (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3PolarRetraction X 0 (Submodule.zero_mem _) = X := by
  ext i j
  simp [so3PolarRetraction]

/-- Agreement of `so3PolarRetractionMat X U` with `Matrix.stiefelPolarFactor ((X : _) + U)` for
every `U ∈ T_X SO(3)`. -/
theorem so3PolarRetractionMat_eq_stiefelPolarFactor
    (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) :
    so3PolarRetractionMat X U =
      Matrix.stiefelPolarFactor ((X : Matrix (Fin 3) (Fin 3) ℝ) + U) := by
  set A_mat : Matrix (Fin 3) (Fin 3) ℝ := (X : Matrix (Fin 3) (Fin 3) ℝ) + U
  set G : Matrix (Fin 3) (Fin 3) ℝ := 1 + Uᵀ * U
  have hG_pd : G.PosDef := posDef_one_add_transpose_mul U
  have hG_psd : G.PosSemidef := hG_pd.posSemidef
  have hgram : A_matᵀ * A_mat = G :=
    Matrix.transpose_add_mul_add_of_mem_stiefelTangentSubspace (coe_mem_stiefelMatrixSet X) hU
  let A := A_mat.toEuclideanLin
  let P := (Matrix.posSemidefRpow (1 / 2 : ℝ) G).toEuclideanLin
  have hP_pos : P.IsPositive := by
    have hpd : (Matrix.posSemidefRpow (1 / 2 : ℝ) G).PosDef :=
      Matrix.posSemidefRpow_posDef hG_pd (1 / 2 : ℝ)
    exact ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr hpd.isHermitian, fun x ↦ by
      rw [RCLike.re_to_real, real_inner_comm]
      have hinner : ⟪x, (Matrix.posSemidefRpow (1 / 2 : ℝ) G).toEuclideanLin x⟫_ℝ =
          x.ofLp ⬝ᵥ (Matrix.posSemidefRpow (1 / 2 : ℝ) G *ᵥ x.ofLp) := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rw [hinner]
      exact hpd.posSemidef.dotProduct_mulVec_nonneg x.ofLp⟩
  have hPP : P ∘ₗ P = A.adjoint ∘ₗ A := by
    rw [← Matrix.toLpLin_mul_same, Matrix.posSemidefRpow_mul_posSemidefRpow hG_psd,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Matrix.posSemidefRpow_one hG_pd.isHermitian, ← hgram]
    ext x i
    change ((A_matᵀ * A_mat) *ᵥ x.ofLp) i = (A.adjoint (A x)) i
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change ((A_matᵀ * A_mat) *ᵥ x.ofLp) i = (A_matᵀ *ᵥ (A_mat *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  have hAbs : A.operatorAbs = P := (hP_pos.eq_operatorAbs hPP).symm
  have hker : A.ker = ⊥ := by
    rw [← Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot]
    exact Matrix.rank_add_eq_card_of_mem_stiefelTangentSubspace (coe_mem_stiefelMatrixSet X) hU
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_stiefelPolarFactor]
  refine LinearMap.eq_polarFactor A ?_ fun x hx ↦ ?_
  · rw [hAbs, so3PolarRetractionMat_def]
    change ((A_mat * Matrix.posSemidefRpow (-1 / 2 : ℝ) G).toEuclideanLin) ∘ₗ
        (Matrix.posSemidefRpow (1 / 2 : ℝ) G).toEuclideanLin = A
    rw [← Matrix.toLpLin_mul_same, Matrix.mul_assoc,
      Matrix.posSemidefRpow_mul_posSemidefRpow hG_psd,
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Matrix.posSemidefRpow_zero_of_posDef hG_pd,
      Matrix.mul_one]
  · rw [hker, Submodule.mem_bot] at hx
    simp [hx]

/-- First-order polar retraction displacement bound `‖R_X(U) - X‖ ≤ ‖U‖` on `SO(3)`. -/
theorem norm_so3PolarRetractionMat_sub_le (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.stiefelTangentSubspace (X : Matrix (Fin 3) (Fin 3) ℝ)) :
    ‖so3PolarRetractionMat X U - (X : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ ‖U‖ := by
  rw [so3PolarRetractionMat_eq_stiefelPolarFactor X hU]
  exact Matrix.norm_stiefelPolarFactor_add_sub_le (coe_mem_stiefelMatrixSet X) hU

/-- One Riemannian gradient descent step on `SO(3)` (Eqs. (13)–(14)):
`R_X(-ε P_X(G)) ∈ SO(3)` for any ambient Euclidean gradient `G` and step size `ε`. -/
noncomputable def riemannianGradientStep (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (eps : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  so3PolarRetraction X (-(eps • so3TangentProj X G)) <| by
    rw [so3TangentProj_def, ← Matrix.orthogonalRiemannianGrad_smul_right,
      ← Matrix.orthogonalRiemannianGrad_neg_right]
    exact Matrix.orthogonalRiemannianGrad_mem_stiefelTangentSubspace (coe_mem_orthogonalGroup X) _

/-- Underlying `3 × 3` matrix formula for `riemannianGradientStep`. -/
theorem coe_riemannianGradientStep (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (eps : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (riemannianGradientStep X eps G : Matrix (Fin 3) (Fin 3) ℝ) =
      so3PolarRetractionMat X (-(eps • so3TangentProj X G)) :=
  rfl

/-- Zero step size leaves the `SO(3)` iterate unchanged. -/
@[simp]
theorem riemannianGradientStep_zero (X : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (G : Matrix (Fin 3) (Fin 3) ℝ) :
    riemannianGradientStep X 0 G = X := by
  ext i j
  simp [coe_riemannianGradientStep]

/-- One alternating Riemannian–Euclidean localization iteration (Section III-B2, Eq. (15)):
updates `R_UE` on `SO(3)` via `riemannianGradientStep` and updates Euclidean parameters
`(pUE, pIP, b)` given the new orientation `R_UE'`. -/
noncomputable def alternatingRiemannianStep {M : ℕ}
    (gradR : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      EuclideanSpace ℝ (Fin 3) → (Fin M → EuclideanSpace ℝ (Fin 3)) → ℝ →
      Matrix (Fin 3) (Fin 3) ℝ)
    (euclidStep : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      EuclideanSpace ℝ (Fin 3) → (Fin M → EuclideanSpace ℝ (Fin 3)) → ℝ →
      EuclideanSpace ℝ (Fin 3) × (Fin M → EuclideanSpace ℝ (Fin 3)) × ℝ)
    (eps : ℝ) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      EuclideanSpace ℝ (Fin 3) × (Fin M → EuclideanSpace ℝ (Fin 3)) × ℝ :=
  let RUE' := riemannianGradientStep RUE eps (gradR RUE pUE pIP b)
  (RUE', euclidStep RUE' pUE pIP b)

/-- The orientation component produced by `alternatingRiemannianStep` preserves `SO(3)`
and agrees with Eq. (15). -/
theorem alternatingRiemannianStep_fst {M : ℕ}
    (gradR : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      EuclideanSpace ℝ (Fin 3) → (Fin M → EuclideanSpace ℝ (Fin 3)) → ℝ →
      Matrix (Fin 3) (Fin 3) ℝ)
    (euclidStep : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      EuclideanSpace ℝ (Fin 3) → (Fin M → EuclideanSpace ℝ (Fin 3)) → ℝ →
      EuclideanSpace ℝ (Fin 3) × (Fin M → EuclideanSpace ℝ (Fin 3)) × ℝ)
    (eps : ℝ) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    ((alternatingRiemannianStep gradR euclidStep eps RUE pUE pIP b).1 :
        Matrix (Fin 3) (Fin 3) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (alternatingRiemannianStep gradR euclidStep eps RUE pUE pIP b).1 =
        riemannianGradientStep RUE eps (gradR RUE pUE pIP b) :=
  ⟨(riemannianGradientStep RUE eps (gradR RUE pUE pIP b)).2, rfl⟩

end SO3Manifold

/-! ### 4. Von Mises Fisher Information Identity (Section VI-B, Eq. 29) -/

section VonMisesFisherInfo

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma angle_sin_coe (x : ℝ) :
    Real.Angle.sin (x : AddCircle (2 * Real.pi)) = Real.sin x :=
  Real.Angle.sin_coe x

private lemma angle_cos_coe (x : ℝ) :
    Real.Angle.cos (x : AddCircle (2 * Real.pi)) = Real.cos x :=
  Real.Angle.cos_coe x

private lemma fourier_coe_eq_exp (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma fourier_one_coe_im (θ : AddCircle (2 * Real.pi)) :
    (fourier 1 θ).im = Real.Angle.sin θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [fourier_coe_eq_exp, angle_sin_coe]
    simp only [Int.cast_one, mul_one]
    rw [mul_comm Complex.I (x : ℂ), Complex.exp_ofReal_mul_I_im]

private lemma fourier_two_coe_re (θ : AddCircle (2 * Real.pi)) :
    (fourier 2 θ).re = Real.Angle.cos ((2 : ℤ) • θ) := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_zsmul, angle_cos_coe, fourier_coe_eq_exp]
    have hx : (2 : ℤ) • x = 2 * x := by simp [zsmul_eq_mul]
    rw [hx, show Complex.I * ((2 : ℤ) : ℂ) * (x : ℂ) = (((2 * x : ℝ) : ℂ)) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]

private lemma angle_sin_sq_eq (α : AddCircle (2 * Real.pi)) :
    Real.Angle.sin α ^ 2 = (1 - Real.Angle.cos ((2 : ℤ) • α)) / 2 := by
  induction α using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_zsmul, angle_sin_coe, angle_cos_coe]
    have hx : (2 : ℤ) • x = 2 * x := by simp [zsmul_eq_mul]
    rw [hx, Real.sin_sq, Real.cos_two_mul]
    ring

private lemma continuous_angle_sin :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦ Real.Angle.sin θ) := by
  have h : (fun θ : AddCircle (2 * Real.pi) ↦ Real.Angle.sin θ) =
      fun θ ↦ (fourier 1 θ).im := by
    funext θ
    exact (fourier_one_coe_im θ).symm
  rw [h]
  exact Complex.continuous_im.comp (fourier 1).continuous

private lemma integral_fourier_sub_vonMises (m : AddCircle (2 * Real.pi)) {κ : ℝ}
    (hκ : 0 ≤ κ) (n : ℤ) :
    ∫ θ : AddCircle (2 * Real.pi), fourier n (θ - m) ∂
        (TauCeti.Probability.vonMisesMeasure m κ) =
      (Real.besselI n.natAbs κ / Real.besselI 0 κ : ℝ) := by
  have hcongr : (fun θ : AddCircle (2 * Real.pi) ↦ fourier n (θ - m)) =
      fun θ ↦ fourier (-n) m * fourier n θ := by
    funext θ
    rw [sub_eq_add_neg, fourier_apply, smul_add, smul_neg, AddCircle.toCircle_add,
      Circle.coe_mul, ← fourier_apply, fourier_neg', mul_comm, ← fourier_neg]
  rw [hcongr, integral_const_mul, TauCeti.Probability.integral_fourier_vonMisesMeasure m hκ n]
  have hinv : fourier (-n) m * fourier n m = 1 := by
    rw [fourier_neg, fourier_apply, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  rw [← mul_assoc, hinv, one_mul]

/-- **Zero-mean score identity for the Von Mises distribution**:
`E[κ sin(θ - m)] = 0` for all `0 ≤ κ` and `m : AddCircle (2π)`. -/
theorem integral_vonMises_score_eq_zero (m : AddCircle (2 * Real.pi)) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ θ : AddCircle (2 * Real.pi), κ * Real.Angle.sin (θ - m) ∂
        (TauCeti.Probability.vonMisesMeasure m κ) = 0 := by
  let μ := TauCeti.Probability.vonMisesMeasure m κ
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ
  have hint : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ fourier 1 (θ - m)) μ :=
    ((fourier 1).continuous.comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have him : ∫ θ : AddCircle (2 * Real.pi), Real.Angle.sin (θ - m) ∂μ = 0 := by
    have h1 := congrArg Complex.im (integral_fourier_sub_vonMises m hκ 1)
    rw [← RCLike.im_to_complex, ← integral_im hint] at h1
    simp only [RCLike.im_to_complex] at h1
    have hcongr : (fun θ : AddCircle (2 * Real.pi) ↦ (fourier 1 (θ - m)).im) =
        fun θ : AddCircle (2 * Real.pi) ↦ Real.Angle.sin (θ - m) :=
      funext fun θ ↦ fourier_one_coe_im (θ - m)
    rw [hcongr] at h1
    simpa using h1
  rw [integral_const_mul, him, mul_zero]

/-- **Von Mises Fisher information identity (Eq. (29))**:
`E[(κ sin(θ - m))²] = κ * I₁(κ) / I₀(κ)` for all `0 ≤ κ` and `m : AddCircle (2π)`. -/
theorem integral_vonMises_score_sq (m : AddCircle (2 * Real.pi)) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ θ : AddCircle (2 * Real.pi), (κ * Real.Angle.sin (θ - m)) ^ 2 ∂
        (TauCeti.Probability.vonMisesMeasure m κ) =
      κ * Real.besselI 1 κ / Real.besselI 0 κ := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · simp
  let μ := TauCeti.Probability.vonMisesMeasure m κ
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ_pos.le
  have hint2 : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ fourier 2 (θ - m)) μ :=
    ((fourier 2).continuous.comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcos2 : ∫ θ : AddCircle (2 * Real.pi), Real.Angle.cos ((2 : ℤ) • (θ - m)) ∂μ =
      Real.besselI 2 κ / Real.besselI 0 κ := by
    have hre := congrArg Complex.re (integral_fourier_sub_vonMises m hκ_pos.le 2)
    rw [← RCLike.re_to_complex, ← integral_re hint2] at hre
    simp only [RCLike.re_to_complex] at hre
    have hcongr : (fun θ : AddCircle (2 * Real.pi) ↦ (fourier 2 (θ - m)).re) =
        fun θ : AddCircle (2 * Real.pi) ↦ Real.Angle.cos ((2 : ℤ) • (θ - m)) :=
      funext fun θ ↦ fourier_two_coe_re (θ - m)
    rw [hcongr] at hre
    simpa using hre
  have hint_cos : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      Real.Angle.cos ((2 : ℤ) • (θ - m))) μ := by
    have hcongr : (fun θ : AddCircle (2 * Real.pi) ↦ Real.Angle.cos ((2 : ℤ) • (θ - m))) =
        fun θ : AddCircle (2 * Real.pi) ↦ (fourier 2 (θ - m)).re :=
      funext fun θ ↦ (fourier_two_coe_re (θ - m)).symm
    rw [hcongr]
    exact (Complex.continuous_re.comp ((fourier 2).continuous.comp
      (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrewrite :
      (fun θ : AddCircle (2 * Real.pi) ↦ (κ * Real.Angle.sin (θ - m)) ^ 2) =
        fun θ : AddCircle (2 * Real.pi) ↦
          (κ ^ 2 / 2) * (1 - Real.Angle.cos ((2 : ℤ) • (θ - m))) := by
    funext θ
    rw [mul_pow, angle_sin_sq_eq]
    ring
  rw [hrewrite, integral_const_mul,
    integral_sub (integrable_const (1 : ℝ)) hint_cos, integral_const, probReal_univ,
    smul_eq_mul, mul_one, hcos2]
  have hrec := Real.besselI_sub_besselI 1 hκ_pos.ne'
  norm_num at hrec
  have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  calc (κ ^ 2 / 2) * (1 - Real.besselI 2 κ / Real.besselI 0 κ)
      = (κ ^ 2 / (2 * Real.besselI 0 κ)) * (Real.besselI 0 κ - Real.besselI 2 κ) := by
          field_simp [hI0]
    _ = (κ ^ 2 / (2 * Real.besselI 0 κ)) * (2 / κ * Real.besselI 1 κ) := by rw [hrec]
    _ = κ * Real.besselI 1 κ / Real.besselI 0 κ := by
          field_simp [hI0, hκ_ne]

/-- Positivity of the Von Mises Fisher information `κ * I₁(κ) / I₀(κ)` for `0 < κ`. -/
theorem vonMisesFisherInfo_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < κ * Real.besselI 1 κ / Real.besselI 0 κ :=
  div_pos (mul_pos hκ (Real.besselI_pos (by norm_num) hκ)) (Real.besselI_zero_left_pos κ)

/-- High-SNR bound (Section VI-B footnote): `I₁(κ) / I₀(κ) ≤ 1` and hence
`κ * I₁(κ) / I₀(κ) ≤ κ` for all `0 ≤ κ`. -/
theorem vonMisesFisherInfo_le {κ : ℝ} (hκ : 0 ≤ κ) :
    κ * Real.besselI 1 κ / Real.besselI 0 κ ≤ κ := by
  let μ := TauCeti.Probability.vonMisesMeasure (0 : AddCircle (2 * Real.pi)) κ
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hκ
  have hratio : Real.besselI 1 κ / Real.besselI 0 κ ≤ 1 := by
    rw [← TauCeti.Probability.norm_integral_fourier_one_vonMisesMeasure 0 hκ]
    calc ‖∫ θ, fourier 1 θ ∂μ‖
        ≤ ∫ θ, ‖fourier 1 θ‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ _ : AddCircle (2 * Real.pi), (1 : ℝ) ∂μ := by simp
      _ = 1 := by simp
  calc κ * Real.besselI 1 κ / Real.besselI 0 κ
      = κ * (Real.besselI 1 κ / Real.besselI 0 κ) := mul_div_assoc _ _ _
    _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hratio hκ
    _ = κ := mul_one κ

/-- The Von Mises score function `θ ↦ κ * sin (θ - m)`. -/
noncomputable def vonMisesScoreFun (κ : ℝ) (m θ : AddCircle (2 * Real.pi)) : ℝ :=
  κ * Real.Angle.sin (θ - m)

/-- Definitional unfolding of `vonMisesScoreFun`. -/
theorem vonMisesScoreFun_def (κ : ℝ) (m θ : AddCircle (2 * Real.pi)) :
    vonMisesScoreFun κ m θ = κ * Real.Angle.sin (θ - m) :=
  rfl

/-- Square-integrability of the Von Mises score function under `vonMisesMeasure m κ`. -/
theorem memLp_vonMisesScoreFun (κ : ℝ) (hκ : 0 ≤ κ) (m : AddCircle (2 * Real.pi)) :
    MemLp (vonMisesScoreFun κ m) 2 (TauCeti.Probability.vonMisesMeasure m κ) := by
  have : IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure m κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ
  have hcont : Continuous (vonMisesScoreFun κ m) :=
    continuous_const.mul (continuous_angle_sin.comp (continuous_id.sub continuous_const))
  exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma sqrt_vonMisesPDFReal_taylor (κ m₀ x h : ℝ) :
    let c₀ := (Real.sqrt (Real.besselI 0 κ))⁻¹
    let φ := fun t : ℝ ↦ c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀ - t))
    |φ h - φ 0 - h * (c₀ * ((κ / 2) * Real.sin (x - m₀)) *
        Real.exp ((κ / 2) * Real.cos (x - m₀)))| ≤
      (c₀ * (|κ| / 2 + (|κ| / 2) ^ 2) * Real.exp (|κ| / 2)) * h ^ 2 := by
  intro c₀ φ
  let φ' : ℝ → ℝ := fun t ↦
    c₀ * ((κ / 2) * Real.sin (x - m₀ - t)) * Real.exp ((κ / 2) * Real.cos (x - m₀ - t))
  let φ'' : ℝ → ℝ := fun t ↦
    c₀ * (-(κ / 2) * Real.cos (x - m₀ - t) + ((κ / 2) * Real.sin (x - m₀ - t)) ^ 2) *
      Real.exp ((κ / 2) * Real.cos (x - m₀ - t))
  let C : ℝ := c₀ * (|κ| / 2 + (|κ| / 2) ^ 2) * Real.exp (|κ| / 2)
  have hc₀ : 0 ≤ c₀ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := by positivity
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ x - m₀ - u) (-1) t :=
      (hasDerivAt_id t).const_sub (x - m₀)
    have hcos : HasDerivAt (fun u : ℝ ↦ (κ / 2) * Real.cos (x - m₀ - u))
        ((κ / 2) * (-Real.sin (x - m₀ - t) * (-1))) t :=
      ((Real.hasDerivAt_cos (x - m₀ - t)).comp t hsub).const_mul (κ / 2)
    have hexp := hcos.exp.const_mul c₀
    refine hexp.congr_deriv ?_
    dsimp [φ']
    ring
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ x - m₀ - u) (-1) t :=
      (hasDerivAt_id t).const_sub (x - m₀)
    have hsin : HasDerivAt (fun u : ℝ ↦ c₀ * ((κ / 2) * Real.sin (x - m₀ - u)))
        (c₀ * ((κ / 2) * (Real.cos (x - m₀ - t) * (-1)))) t :=
      (((Real.hasDerivAt_sin (x - m₀ - t)).comp t hsub).const_mul (κ / 2)).const_mul c₀
    have hcos : HasDerivAt (fun u : ℝ ↦ (κ / 2) * Real.cos (x - m₀ - u))
        ((κ / 2) * (-Real.sin (x - m₀ - t) * (-1))) t :=
      ((Real.hasDerivAt_cos (x - m₀ - t)).comp t hsub).const_mul (κ / 2)
    have hprod := hsin.mul hcos.exp
    refine hprod.congr_deriv ?_
    dsimp [φ'']
    ring
  have hφ''_bound : ∀ t : ℝ, |φ'' t| ≤ C := fun t ↦ by
    have hcos1 : |Real.cos (x - m₀ - t)| ≤ 1 := Real.abs_cos_le_one _
    have hsin1 : |Real.sin (x - m₀ - t)| ≤ 1 := Real.abs_sin_le_one _
    have hexp_le : Real.exp ((κ / 2) * Real.cos (x - m₀ - t)) ≤ Real.exp (|κ| / 2) := by
      refine Real.exp_le_exp.mpr ?_
      calc (κ / 2) * Real.cos (x - m₀ - t)
          ≤ |(κ / 2) * Real.cos (x - m₀ - t)| := le_abs_self _
        _ = (|κ| / 2) * |Real.cos (x - m₀ - t)| := by rw [abs_mul, abs_div, abs_two]
        _ ≤ (|κ| / 2) * 1 := mul_le_mul_of_nonneg_left hcos1 (by positivity)
        _ = |κ| / 2 := mul_one _
    have hmid_le : |-(κ / 2) * Real.cos (x - m₀ - t) +
        ((κ / 2) * Real.sin (x - m₀ - t)) ^ 2| ≤ |κ| / 2 + (|κ| / 2) ^ 2 := by
      calc |-(κ / 2) * Real.cos (x - m₀ - t) + ((κ / 2) * Real.sin (x - m₀ - t)) ^ 2|
          ≤ |-(κ / 2) * Real.cos (x - m₀ - t)| +
              |((κ / 2) * Real.sin (x - m₀ - t)) ^ 2| := abs_add_le _ _
        _ = (|κ| / 2) * |Real.cos (x - m₀ - t)| +
              ((|κ| / 2) * |Real.sin (x - m₀ - t)|) ^ 2 := by
            rw [abs_mul, abs_neg, abs_div, abs_two, abs_pow, abs_mul, abs_div, abs_two]
        _ ≤ (|κ| / 2) * 1 + ((|κ| / 2) * 1) ^ 2 := by gcongr
        _ = |κ| / 2 + (|κ| / 2) ^ 2 := by ring
    dsimp [φ'', C]
    rw [abs_mul, abs_mul, abs_of_nonneg hc₀, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmid_le hc₀) hexp_le
      (Real.exp_pos _).le (by positivity)
  have hφ'_lip : ∀ t : ℝ, |φ' t - φ' 0| ≤ C * |t| := fun t ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hφ'_deriv u).hasDerivWithinAt)
      (fun u _ ↦ by simpa [Real.norm_eq_abs] using hφ''_bound u)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    simpa [Real.norm_eq_abs, sub_zero] using h
  let g : ℝ → ℝ := fun t ↦ φ t - φ 0 - t * φ' 0
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (φ' t - φ' 0) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ φ u - φ 0) (φ' t) t := (hφ_deriv t).sub_const (φ 0)
    have h2 : HasDerivAt (fun u : ℝ ↦ u * φ' 0) (φ' 0) t := by
      simpa using (hasDerivAt_id t).mul_const (φ' 0)
    exact h1.sub h2
  have hg_bound : ∀ t ∈ Set.uIcc (0 : ℝ) h, |φ' t - φ' 0| ≤ C * |h| := fun t ht ↦ by
    have ht_le : |t| ≤ |h| := by
      rcases le_total 0 h with hh | hh
      · rw [Set.uIcc_of_le hh] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hh]
        exact ht.2
      · rw [Set.uIcc_of_ge hh] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hh]
        linarith [ht.1]
    exact (hφ'_lip t).trans (mul_le_mul_of_nonneg_left ht_le hC)
  have hg_diff := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hg_bound t ht)
    (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hg_diff
  have hgh : g h = φ h - φ 0 - h * (c₀ * ((κ / 2) * Real.sin (x - m₀)) *
      Real.exp ((κ / 2) * Real.cos (x - m₀))) := by
    dsimp [g, φ']
    simp only [sub_zero]
  rw [← hgh]
  calc |g h| ≤ C * |h| * |h| := hg_diff
    _ = C * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Quadratic-mean differentiability (DQM) score of the Von Mises location family**:
for any `0 ≤ κ` and `m₀ : ℝ`, `t ↦ vonMisesMeasure (t : AddCircle (2π)) κ` has score
`θ ↦ κ sin(θ - m₀)` in `L²` at `m₀`. -/
theorem hasScoreAt_vonMisesMeasure {κ : ℝ} (hκ : 0 ≤ κ) (m₀ : ℝ) :
    InformationTheory.HasScoreAt
      (fun t : ℝ ↦ TauCeti.Probability.vonMisesMeasure (t : AddCircle (2 * Real.pi)) κ)
      m₀
      ((memLp_vonMisesScoreFun κ hκ (m₀ : AddCircle (2 * Real.pi))).toLp
        (vonMisesScoreFun κ (m₀ : AddCircle (2 * Real.pi)))) := by
  let P : ℝ → Measure (AddCircle (2 * Real.pi)) :=
    fun t ↦ TauCeti.Probability.vonMisesMeasure (t : AddCircle (2 * Real.pi)) κ
  have : IsProbabilityMeasure (P m₀) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure _ hκ
  let s := vonMisesScoreFun κ (m₀ : AddCircle (2 * Real.pi))
  let u := (memLp_vonMisesScoreFun κ hκ (m₀ : AddCircle (2 * Real.pi))).toLp s
  rw [InformationTheory.hasScoreAt_iff_hasDQMScoreAt, MeasureTheory.hasDQMScoreAt_iff]
  refine ⟨by simp, Eventually.of_forall fun h ↦
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure _ hκ, ?_⟩
  let ν : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let c₀ : ℝ := (Real.sqrt (Real.besselI 0 κ))⁻¹
  let C : ℝ := c₀ * (|κ| / 2 + (|κ| / 2) ^ 2) * Real.exp (|κ| / 2)
  have hP_ac : ∀ t : ℝ, P t ≪ ν := fun t ↦ by
    dsimp [P, ν]
    rw [TauCeti.Probability.vonMisesMeasure_of_nonneg hκ]
    exact withDensity_absolutelyContinuous ν _
  have hs_meas : Measurable s :=
    (continuous_const.mul (continuous_angle_sin.comp
      (continuous_id.sub continuous_const))).measurable
  have hu_ae : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[ν] s := by
    have hP0 := MemLp.coeFn_toLp (memLp_vonMisesScoreFun κ hκ (m₀ : AddCircle (2 * Real.pi)))
    have hset : P m₀ {θ | u θ ≠ s θ} = 0 := ae_iff.mp hP0
    have hset_wd :
        ν.withDensity (TauCeti.Probability.vonMisesPDF (m₀ : AddCircle (2 * Real.pi)) κ)
          {θ | u θ ≠ s θ} = 0 := by
      simpa only [P, ν, TauCeti.Probability.vonMisesMeasure_of_nonneg hκ] using hset
    have hne_meas : MeasurableSet {θ : AddCircle (2 * Real.pi) | u θ ≠ s θ} :=
      (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable hs_meas).compl
    have hl : ∫⁻ θ in {θ | u θ ≠ s θ},
        TauCeti.Probability.vonMisesPDF (m₀ : AddCircle (2 * Real.pi)) κ θ ∂ν = 0 := by
      rwa [withDensity_apply _ hne_meas] at hset_wd
    have hae_pos : ∀ θ,
        0 < TauCeti.Probability.vonMisesPDF (m₀ : AddCircle (2 * Real.pi)) κ θ := fun θ ↦ by
      rw [TauCeti.Probability.vonMisesPDF_def]
      exact ENNReal.ofReal_pos.mpr (TauCeti.Probability.vonMisesPDFReal_pos _ _ _)
    have hle := (setLIntegral_eq_zero_iff' hne_meas
      (TauCeti.Probability.measurable_vonMisesPDF _ _).aemeasurable).mp hl
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun θ (hθ : u θ ≠ s θ) ↦ ?_) hle
    exact not_imp.mpr ⟨hθ, (hae_pos θ).ne'⟩
  have hrem_le : ∀ h : ℝ,
      MeasureTheory.dqmRemainderSq (P m₀) (P (m₀ + h)) h u ≤ C ^ 2 * h ^ 4 := by
    intro h
    have : IsProbabilityMeasure (P (m₀ + h)) :=
      TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure _ hκ
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac (hP_ac m₀) (hP_ac (m₀ + h)) h u]
    have hrn0 := TauCeti.Probability.rnDeriv_vonMisesMeasure (m₀ : AddCircle (2 * Real.pi)) hκ
    have hrnh := TauCeti.Probability.rnDeriv_vonMisesMeasure
      ((m₀ + h : ℝ) : AddCircle (2 * Real.pi)) hκ
    have hae : (fun θ ↦
        (√(((P (m₀ + h)).rnDeriv ν θ).toReal) - √(((P m₀).rnDeriv ν θ).toReal) -
          (h / 2) * u θ * √(((P m₀).rnDeriv ν θ).toReal)) ^ 2) ≤ᵐ[ν]
        fun _ ↦ C ^ 2 * h ^ 4 := by
      filter_upwards [hrn0, hrnh, hu_ae] with θ h0 hh hus
      have h0' : ((P m₀).rnDeriv ν θ).toReal =
          TauCeti.Probability.vonMisesPDFReal (m₀ : AddCircle (2 * Real.pi)) κ θ := by
        dsimp [P, ν]
        rw [h0, TauCeti.Probability.toReal_vonMisesPDF]
      have hh' : ((P (m₀ + h)).rnDeriv ν θ).toReal =
          TauCeti.Probability.vonMisesPDFReal ((m₀ + h : ℝ) : AddCircle (2 * Real.pi)) κ θ := by
        dsimp [P, ν]
        change ((TauCeti.Probability.vonMisesMeasure ((m₀ + h : ℝ) : AddCircle (2 * Real.pi))
          κ).rnDeriv ν θ).toReal = _
        rw [hh, TauCeti.Probability.toReal_vonMisesPDF]
        rfl
      rw [h0', hh', hus]
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have hsub0 : Real.cos (x - m₀) =
          Function.Periodic.lift (Real.cos_periodic)
            ((x : AddCircle (2 * Real.pi)) - (m₀ : AddCircle (2 * Real.pi))) := by
        rw [← AddCircle.coe_sub, Function.Periodic.lift_coe]
      have hsubh : Real.cos (x - m₀ - h) =
          Function.Periodic.lift (Real.cos_periodic)
            ((x : AddCircle (2 * Real.pi)) - ((m₀ + h : ℝ) : AddCircle (2 * Real.pi))) := by
        rw [show x - m₀ - h = x - (m₀ + h) by ring, ← AddCircle.coe_sub,
          Function.Periodic.lift_coe]
      have hsqrt_eq : ∀ y : ℝ,
          √(Real.exp (κ * y) / Real.besselI 0 κ) = c₀ * Real.exp ((κ / 2) * y) := fun y ↦ by
        rw [Real.sqrt_div (Real.exp_pos _).le, div_eq_mul_inv, mul_comm, ← Real.exp_half]
        dsimp [c₀]
        congr 2
        ring
      have hs0 : √(TauCeti.Probability.vonMisesPDFReal (m₀ : AddCircle (2 * Real.pi)) κ
          (x : AddCircle (2 * Real.pi))) =
          c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀)) := by
        rw [TauCeti.Probability.vonMisesPDFReal_def]
        dsimp only
        rw [← hsub0, hsqrt_eq]
      have hsh : √(TauCeti.Probability.vonMisesPDFReal
          ((m₀ + h : ℝ) : AddCircle (2 * Real.pi)) κ (x : AddCircle (2 * Real.pi))) =
          c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀ - h)) := by
        rw [TauCeti.Probability.vonMisesPDFReal_def]
        dsimp only
        rw [← hsubh, hsqrt_eq]
      have hs_val : s (x : AddCircle (2 * Real.pi)) = κ * Real.sin (x - m₀) := by
        dsimp [s, vonMisesScoreFun]
        rw [← AddCircle.coe_sub, angle_sin_coe]
      rw [hs0, hsh, hs_val]
      have htay := sqrt_vonMisesPDFReal_taylor κ m₀ x h
      dsimp only at htay
      simp only [sub_zero] at htay
      have hrewrite_diff :
          c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀ - h)) -
              c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀)) -
              (h / 2) * (κ * Real.sin (x - m₀)) *
                (c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀))) =
            c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀ - h)) -
              c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀)) -
              h * (c₀ * ((κ / 2) * Real.sin (x - m₀)) *
                Real.exp ((κ / 2) * Real.cos (x - m₀))) := by ring
      rw [hrewrite_diff, ← sq_abs]
      calc |c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀ - h)) -
            c₀ * Real.exp ((κ / 2) * Real.cos (x - m₀)) -
            h * (c₀ * ((κ / 2) * Real.sin (x - m₀)) *
              Real.exp ((κ / 2) * Real.cos (x - m₀)))| ^ 2
          ≤ (C * h ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htay 2
        _ = C ^ 2 * h ^ 4 := by ring
    have hint_lhs : Integrable (fun θ ↦
        (√(((P (m₀ + h)).rnDeriv ν θ).toReal) - √(((P m₀).rnDeriv ν θ).toReal) -
          (h / 2) * u θ * √(((P m₀).rnDeriv ν θ).toReal)) ^ 2) ν := by
      have haesm : AEStronglyMeasurable (fun θ ↦
          (√(((P (m₀ + h)).rnDeriv ν θ).toReal) - √(((P m₀).rnDeriv ν θ).toReal) -
            (h / 2) * u θ * √(((P m₀).rnDeriv ν θ).toReal)) ^ 2) ν := by
        have hm1 : Measurable fun θ ↦ √(((P (m₀ + h)).rnDeriv ν θ).toReal) :=
          Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
        have hm0 : Measurable fun θ ↦ √(((P m₀).rnDeriv ν θ).toReal) :=
          Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
        have hu_sm : AEStronglyMeasurable (u : AddCircle (2 * Real.pi) → ℝ) ν :=
          (Lp.stronglyMeasurable u).aestronglyMeasurable
        exact (((hm1.aestronglyMeasurable.sub hm0.aestronglyMeasurable).sub
          ((hu_sm.const_mul (h / 2)).mul hm0.aestronglyMeasurable)).pow 2)
      refine (integrable_const (C ^ 2 * h ^ 4)).mono' haesm ?_
      filter_upwards [hae] with θ hθ
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    calc ∫ θ, (√(((P (m₀ + h)).rnDeriv ν θ).toReal) - √(((P m₀).rnDeriv ν θ).toReal) -
            (h / 2) * u θ * √(((P m₀).rnDeriv ν θ).toReal)) ^ 2 ∂ν
        ≤ ∫ _ : AddCircle (2 * Real.pi), C ^ 2 * h ^ 4 ∂ν :=
          integral_mono_ae hint_lhs (integrable_const _) hae
      _ = C ^ 2 * h ^ 4 := by simp [ν]
  have hlim : Tendsto (fun h : ℝ ↦ C ^ 2 * h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun h : ℝ ↦ C ^ 2 * h ^ 2) :=
      continuous_const.mul (continuous_id.pow 2)
    simpa using (hcont.continuousWithinAt (s := {(0 : ℝ)}ᶜ) (x := 0)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun h ↦
    mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _)) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  calc h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P m₀) (P (m₀ + h)) h u
      ≤ h⁻¹ ^ 2 * (C ^ 2 * h ^ 4) := mul_le_mul_of_nonneg_left (hrem_le h) (sq_nonneg _)
    _ = C ^ 2 * h ^ 2 := by field_simp [hh]

/-- **Fisher information evaluation for the Von Mises location family (Eq. (29))**:
`InformationTheory.fisherInfo (fun t ↦ vonMisesMeasure t κ) m₀` equals
`ENNReal.ofReal (κ * I₁(κ) / I₀(κ))`. -/
theorem fisherInfo_vonMisesMeasure {κ : ℝ} (hκ : 0 ≤ κ) (m₀ : ℝ) :
    InformationTheory.fisherInfo
        (fun t : ℝ ↦ TauCeti.Probability.vonMisesMeasure (t : AddCircle (2 * Real.pi)) κ) m₀ =
      ENNReal.ofReal (κ * Real.besselI 1 κ / Real.besselI 0 κ) := by
  have hs := hasScoreAt_vonMisesMeasure hκ m₀
  have h1 := hs.fisherInfo_eq
  have h2 := hs.toReal_fisherInfo_eq_integral_sq
  have h3 := hs.toReal_fisherInfo
  have heq : ‖(memLp_vonMisesScoreFun κ hκ (m₀ : AddCircle (2 * Real.pi))).toLp
      (vonMisesScoreFun κ (m₀ : AddCircle (2 * Real.pi)))‖ ^ 2 =
      κ * Real.besselI 1 κ / Real.besselI 0 κ := by
    rw [← h3, h2]
    have hae := MemLp.coeFn_toLp
      (memLp_vonMisesScoreFun κ hκ (m₀ : AddCircle (2 * Real.pi)))
    rw [integral_congr_ae (hae.mono fun θ hθ ↦ by rw [hθ])]
    exact integral_vonMises_score_sq (m₀ : AddCircle (2 * Real.pi)) hκ
  rw [h1, heq]

end VonMisesFisherInfo

end Papers.arxiv_2204_05189
