module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.EntropyTriangle
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.MinimumEntropy
public import Papers.arxiv_2202_10906.ModelProperties
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Boltzmann H-Theorem and Equilibrium Characterization for Diatomic ES-BGK

Formalizes the dimensional ES-BGK kinetic equation, Boltzmann entropy flux, target entropy
monotonicity, collision entropy production non-positivity, space-time entropy balance, and
Maxwellian equilibrium characterization (`prop:theoH`, `eq: cinetique`, `eq-Hineg`, `eq-condZ`)
of Mathiaud, Mieussens, and Pfeiffer (`arXiv:2202.10906v1`).

## Main declarations

- `esbgkKineticEquation`, `boltzmannEntropyFlux`.
- Moment and target identification for `RealizesMoments`: `massDensity_of_realizes`,
  `bulkVelocity_of_realizes`, `tempTensor_of_realizes`, `trTemp_of_realizes`,
  `rotTemp_of_realizes`, `vibTemp_of_realizes`, `esbgkTarget_of_realizes`.
- Target entropy monotonicity: `minEntropyValue_esbgkTarget_le`,
  `boltzmannEntropy_esbgkTarget_le`.
- H-theorem and equilibrium characterization: `entropyProduction_nonpos`,
  `hTheorem_entropy_balance_and_dissipation`, `esbgkTarget_localMaxwellian`,
  `entropyProduction_localMaxwellian`, `entropyProduction_eq_zero_iff_ae`,
  `entropyProduction_eq_zero_iff`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
   (line 500), , ,
  , , ,
  (lines 800–862).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2202_10906

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-! ### 1. Dimensional Kinetic Equation, Entropy Flux, and Moment Extraction -/

/-- Dimensional diatomic ES-BGK kinetic equation
`∂_t f + v · ∇_x f = (1 / τ) (𝒢[f] - f)` at `(t, x, v, ε, i)` (Eq. `eq: cinetique`). -/
def esbgkKineticEquation (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : Prop :=
  deriv (fun s ↦ f s x v ε i) t +
    ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single a 1) =
    (1 / τ) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i - f t x v ε i)

theorem esbgkKineticEquation_def (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    esbgkKineticEquation δ R T₀ Pr τ Zrot Zvib τc f t x v ε i ↔
      deriv (fun s ↦ f s x v ε i) t +
        ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single a 1) =
        (1 / τ) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i - f t x v ε i) := by
  rfl

@[simp, grind =]
theorem esbgkKineticEquation_iff (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    esbgkKineticEquation δ R T₀ Pr τ Zrot Zvib τc f t x v ε i ↔
      deriv (fun s ↦ f s x v ε i) t +
        ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single a 1) =
        (1 / τ) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i - f t x v ε i) := by
  rfl

/-- Boltzmann kinetic entropy flux vector
`⟨v (f log(f / ε^{δ/2 - 1}) - f)⟩_{v,ε,i}` (Eq. `eq-Hineg`). -/
def boltzmannEntropyFlux (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦
    kineticIntegral (fun v ε i ↦
      v a * (f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i))

theorem boltzmannEntropyFlux_def (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    boltzmannEntropyFlux δ f = WithLp.toLp 2 fun a ↦
      kineticIntegral (fun v ε i ↦
        v a * (f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i)) := by
  rfl

@[simp, grind =]
theorem boltzmannEntropyFlux_apply (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (a : Fin 3) :
    boltzmannEntropyFlux δ f a =
      kineticIntegral (fun v ε i ↦
        v a * (f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i)) := by
  rfl

/-- Mass density extracted from `RealizesMoments`. -/
theorem massDensity_of_realizes {δ R T₀ ρ : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    {Θ : Matrix (Fin 3) (Fin 3) ℝ} {Trot Tvib : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    massDensity f = ρ := by
  rw [massDensity_apply, hφ.mass_eq]

/-- Bulk velocity extracted from `RealizesMoments`. -/
theorem bulkVelocity_of_realizes {δ R T₀ ρ : ℝ} (hρ : ρ ≠ 0) {u : EuclideanSpace ℝ (Fin 3)}
    {Θ : Matrix (Fin 3) (Fin 3) ℝ} {Trot Tvib : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    bulkVelocity f = u := by
  ext a
  rw [bulkVelocity_apply, massDensity_of_realizes hφ, momentumDensity_apply, hφ.mom_eq a,
    inv_mul_cancel_left₀ hρ]

/-- Temperature covariance tensor extracted from `RealizesMoments`. -/
theorem tempTensor_of_realizes {δ R T₀ ρ : ℝ} (hρ : ρ ≠ 0) {u : EuclideanSpace ℝ (Fin 3)}
    {Θ : Matrix (Fin 3) (Fin 3) ℝ} {Trot Tvib : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    tempTensor f = Θ := by
  ext a b
  rw [tempTensor_apply, massDensity_of_realizes hφ, pressureTensor_apply,
    bulkVelocity_of_realizes hρ hφ, hφ.cov_eq a b, inv_mul_cancel_left₀ hρ]

/-- Translational temperature extracted from `RealizesMoments`. -/
theorem trTemp_of_realizes {δ R T₀ ρ Ttr : ℝ} (hR : R ≠ 0) (hρ : ρ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    (htrace : Θ.trace = 3 * R * Ttr) {Trot Tvib : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    trTemp R f = Ttr := by
  have htr := trace_tempTensor hR fun a ↦ by
    rw [bulkVelocity_of_realizes hρ hφ]; exact hφ.int_cov a a
  rw [tempTensor_of_realizes hρ hφ, htrace] at htr
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hR) htr.symm

/-- Rotational temperature extracted from `RealizesMoments`. -/
theorem rotTemp_of_realizes {δ R T₀ ρ : ℝ} (hδ : δ ≠ 0) (hR : R ≠ 0) (hρ : ρ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ} {Trot Tvib : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    rotTemp δ R f = Trot := by
  rw [rotTemp_apply, specificRotEnergy_apply, massDensity_of_realizes hφ, hφ.rot_eq,
    inv_mul_cancel_left₀ hρ, eRotInv_eRot hδ hR]

/-- Vibrational temperature extracted from `RealizesMoments`. -/
theorem vibTemp_of_realizes {δ R T₀ ρ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ} {Trot Tvib : ℝ}
    (hTvib : 0 < Tvib) {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    vibTemp R T₀ f = Tvib := by
  rw [vibTemp_apply, specificVibEnergy_apply, massDensity_of_realizes hφ, hφ.vib_eq,
    inv_mul_cancel_left₀ hρ, eVibInv_eVib hR hT₀ hTvib]

private lemma eqTemp_of_realizes {δ R T₀ ρ Ttr Trot Tvib : ℝ}
    (hR : 0 < R) (hρ : ρ ≠ 0)
    {u : Vec3} {Θ : Mat3} (htrace : Θ.trace = 3 * R * Ttr)
    {f : Vec3 → ℝ → ℕ → ℝ} (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    eqTemp δ R T₀ f = eTotInv δ R T₀ (eTr R Ttr + eRot δ R Trot + eVib R T₀ Tvib) := by
  have htr_int : HasKineticIntegrals
      (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i) := by
    rw [bulkVelocity_of_realizes hρ hφ, show (fun v ε i ↦ (1 / 2) * ‖v - u‖ ^ 2 * f v ε i) =
        fun v ε i ↦ (1 / 2) * ((v 0 - u 0) * (v 0 - u 0) * f v ε i +
          (v 1 - u 1) * (v 1 - u 1) * f v ε i + (v 2 - u 2) * (v 2 - u 2) * f v ε i) by
      ext v ε i; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply]; ring]
    exact (((hφ.int_cov 0 0).add (hφ.int_cov 1 1)).add (hφ.int_cov 2 2)).const_mul (1 / 2)
  rw [eqTemp_apply, specificInternalEnergy_eq_add htr_int hφ.int_rot hφ.int_vib,
    ← eTr_eTrInv hR.ne' (E := specificTrEnergy f), ← trTemp_apply,
    trTemp_of_realizes hR.ne' hρ htrace hφ, specificRotEnergy_apply, specificVibEnergy_apply,
    massDensity_of_realizes hφ, hφ.rot_eq, hφ.vib_eq, inv_mul_cancel_left₀ hρ,
    inv_mul_cancel_left₀ hρ]

/-- Identification of the ES-BGK target Gaussian `𝒢[f]` for `f` realizing `(ρ, u, Θ, Trot, Tvib)`.
-/
theorem esbgkTarget_of_realizes {δ R T₀ ρ Pr τ Zrot Zvib τc Ttr Trot Tvib : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    (htrace : Θ.trace = 3 * R * Ttr) (hTvib : 0 < Tvib)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f =
      esbgkGaussianParam δ R T₀ ρ u
        (relaxationTensorPi R Pr Ttr
          (relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib) Θ)
        (relaxationTempRot δ R τ Zrot τc Ttr Trot)
        (relaxationTempVib R T₀ τ Zvib τc Ttr Tvib) := by
  ext v ε i
  rw [esbgkTarget_apply, massDensity_of_realizes hφ, bulkVelocity_of_realizes hρ hφ,
    tempTensor_of_realizes hρ hφ, trTemp_of_realizes hR.ne' hρ htrace hφ,
    rotTemp_of_realizes hδ.ne' hR.ne' hρ hφ, vibTemp_of_realizes hR hT₀ hρ hTvib hφ]

/-! ### 2. Entropy Monotonicity of the ES-BGK Target (Eqs. `eq-HGf`, `eq-conds1`, `eq-conds2`) -/

/-- Minimum entropy comparison `S(ρ, u, Π, T_{rot}^{rel}, T_{vib}^{rel}) ≤
S(ρ, u, Θ, T_{rot}, T_{vib})` (Eqs. `eq-conds1`–`eq-conds2`). -/
theorem minEntropyValue_esbgkTarget_le {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr) :
    minEntropyValue δ R T₀ ρ
      (relaxationTensorPi R Pr Ttr
        (relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib) Θ)
      (relaxationTempRot δ R τ Zrot τc Ttr Trot)
      (relaxationTempVib R T₀ τ Zvib τc Ttr Tvib) ≤
      minEntropyValue δ R T₀ ρ Θ Trot Tvib := by
  let TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
  let TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  let TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  let PiMat := relaxationTensorPi R Pr Ttr TtrRel Θ
  obtain ⟨_, hEvibRel, _⟩ :=
    relaxationEnergies_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hener
  obtain ⟨_, _, hTtrRel⟩ :=
    relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hener
  have hPiMat : PiMat.PosDef :=
    relaxationTensorPi_posDef hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hPr hΘ htrace
      hener hpi
  have hdet := det_tempTensor_div_det_relaxationTensorPi_le hδ hR hT₀ hTtr hTrot hTvib hτ
    hZrot hZvib hτc hPr hΘ htrace hener hpi
  have htri := entropyAlongParams_zero_le_of_triangle (Ttr := Ttr) (Trot := Trot) (Tvib := Tvib)
    hδ hδ_le hR hT₀ hTtr hTrot hTvib (by positivity) (by positivity) hZ
  have heTr_pos : 0 < eTr R Ttr := eTr_pos hR hTtr
  have heTrRel_pos : 0 < eTr R TtrRel := eTr_pos hR hTtrRel
  have hlog_det :
      Real.log Θ.det - Real.log PiMat.det ≤
        3 * (Real.log (eTr R Ttr) - Real.log (eTr R TtrRel)) := by
    have hlog := Real.log_le_log (div_pos hΘ.det_pos hPiMat.det_pos) hdet
    rw [Real.log_div hΘ.det_pos.ne' hPiMat.det_pos.ne',
      Real.log_pow, Real.log_div heTr_pos.ne' heTrRel_pos.ne'] at hlog
    rw [Nat.cast_ofNat] at hlog; exact hlog
  have hsTr_ineq :
      sTr R ((3 / 2) * Θ.det ^ ((1 : ℝ) / 3)) - sTr R (eTr R Ttr) ≤
        sTr R ((3 / 2) * PiMat.det ^ ((1 : ℝ) / 3)) - sTr R (eTr R TtrRel) := by
    simp only [sTr_apply]
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hΘ.det_pos _).ne',
      Real.log_rpow hΘ.det_pos,
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hPiMat.det_pos _).ne',
      Real.log_rpow hPiMat.det_pos]
    nlinarith
  have htri_expanded :
      sTr R (eTr R Ttr) + sRot δ R (eRot δ R Trot) + sVib R T₀ (eVib R T₀ Tvib) ≤
        sTr R (eTr R TtrRel) + sRot δ R (eRot δ R TrotRel) + sVib R T₀ (eVib R T₀ TvibRel) := by
    simp only [entropyAlongParams_apply, totalEntropyConstDensity_apply] at htri
    rw [show eTr R Ttr + 0 * (eRot δ R Trot - eRot δ R Ttr) +
          0 * (eVib R T₀ Tvib - eVib R T₀ Ttr) = eTr R Ttr by ring,
      show 0 * eRot δ R Ttr + (1 - 0) * eRot δ R Trot = eRot δ R Trot by ring,
      show 0 * eVib R T₀ Ttr + (1 - 0) * eVib R T₀ Tvib = eVib R T₀ Tvib by ring,
      show eTr R Ttr + (τ / (Zrot * τc)) * (eRot δ R Trot - eRot δ R Ttr) +
          (τ / (Zvib * τc)) * (eVib R T₀ Tvib - eVib R T₀ Ttr) = eTr R TtrRel by
        dsimp [TtrRel]; rw [relaxationTempTr_apply, eTr_eTrInv hR.ne', relaxationEnergyTr_apply]
        ring,
      show (τ / (Zrot * τc)) * eRot δ R Ttr + (1 - τ / (Zrot * τc)) * eRot δ R Trot =
          eRot δ R TrotRel by
        dsimp [TrotRel]
        rw [relaxationTempRot_apply, eRot_eRotInv hδ.ne' hR.ne', relaxationEnergyRot_apply]; ring,
      show (τ / (Zvib * τc)) * eVib R T₀ Ttr + (1 - τ / (Zvib * τc)) * eVib R T₀ Tvib =
          eVib R T₀ TvibRel by
        dsimp [TvibRel]
        rw [relaxationTempVib_apply, eVib_eVibInv hR hT₀ hEvibRel, relaxationEnergyVib_apply]
        ring] at htri
    exact htri
  simp only [minEntropyValue_apply, totalEntropyConstDensity_apply]
  have hρR : 0 ≤ ρ / R := by positivity
  nlinarith

/-- Target entropy inequality `ℍ(𝒢[f]) ≤ ℍ(f)` for any distribution realizing
`(ρ, u, Θ, T_{rot}, T_{vib})` (Eq. `eq-HGf`). -/
theorem boltzmannEntropy_esbgkTarget_le {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hφ_pos : ∀ v ε i, 0 < ε → 0 < f v ε i)
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f) :
    boltzmannEntropy δ (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f) ≤ boltzmannEntropy δ f := by
  let TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
  let TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  let TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  let PiMat := relaxationTensorPi R Pr Ttr TtrRel Θ
  obtain ⟨hTrotRel, hTvibRel, _⟩ :=
    relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hener
  have hPiMat : PiMat.PosDef :=
    relaxationTensorPi_posDef hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hPr hΘ htrace
      hener hpi
  rw [esbgkTarget_of_realizes hδ hR hT₀ hρ.ne' htrace hTvib hφ,
    boltzmannEntropy_esbgkGaussianParam_eq hδ hR hT₀ hρ u hPiMat hTrotRel hTvibRel]
  exact le_trans
    (minEntropyValue_esbgkTarget_le hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ hZrot hZvib hτc hPr
      hener hpi hZ hΘ htrace)
    (boltzmannEntropy_ge_minEntropyValue hδ hR hT₀ hρ u hΘ hTrot hTvib hφ_pos hφ)

/-! ### 3. Collision Entropy Production Non-Positivity and H-Theorem (`prop:theoH`, `eq-Hineg`) -/

private lemma kineticIntegral_prod {A : Vec3 → ℝ} (hA : Integrable A)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Ioi 0)) {C : ℕ → ℝ} (hC : Summable C) :
    HasKineticIntegrals (fun v ε i ↦ A v * B ε * C i) ∧
      kineticIntegral (fun v ε i ↦ A v * B ε * C i) =
        (∫ v, A v) * (∫ ε in Ioi (0 : ℝ), B ε) * ∑' i : ℕ, C i := by
  have h1 : ∀ (i : ℕ) (v : Vec3),
      ∫ ε in Ioi (0 : ℝ), A v * B ε * C i = (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε := fun i v ↦ by
    rw [show (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε by ext ε; ring,
      integral_const_mul]
  have h2 : ∀ i : ℕ,
      ∫ v : Vec3, (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε =
        ((∫ v, A v) * ∫ ε in Ioi (0 : ℝ), B ε) * C i := fun i ↦ by
    rw [show (fun v : Vec3 ↦ (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε) =
        fun v ↦ (C i * ∫ ε in Ioi (0 : ℝ), B ε) * A v by ext v; ring, integral_const_mul]; ring
  refine ⟨⟨fun i v ↦ ?_, fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [show (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε by ext ε; ring]
    exact hB.const_mul (A v * C i)
  · simp_rw [h1]
    rw [show (fun v : Vec3 ↦ (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε) =
        fun v ↦ (C i * ∫ ε in Ioi (0 : ℝ), B ε) * A v by ext v; ring]
    exact hA.const_mul _
  · simp_rw [h1, h2]; exact hC.mul_left _
  · rw [kineticIntegral_apply]; simp_rw [h1, h2]; exact tsum_mul_left

private lemma integrableOn_esbgkGaussianRot {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) :
    IntegrableOn (esbgkGaussianRot δ R T) (Ioi 0) :=
  by_contra fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [integral_undef h] using integral_esbgkGaussianRot hδ hR hT)

private lemma integrableOn_energy_esbgkGaussianRot {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT : 0 < T) :
    IntegrableOn (fun ε ↦ ε * esbgkGaussianRot δ R T ε) (Ioi 0) :=
  by_contra fun h ↦ (eRot_pos hδ hR hT).ne'
    (by simpa [integral_undef h] using integral_energy_esbgkGaussianRot hδ hR hT)

private lemma summable_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    Summable (esbgkGaussianVib T₀ T) := by
  set q := Real.exp (-T₀ / T)
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  rw [show esbgkGaussianVib T₀ T = fun i : ℕ ↦ (1 - q) * q ^ i by
    ext i; rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]; congr 2; ring]
  exact (summable_geometric_of_norm_lt_one hnorm).mul_left (1 - q)

private lemma summable_coe_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    Summable (fun i : ℕ ↦ (i : ℝ) * esbgkGaussianVib T₀ T i) := by
  set q := Real.exp (-T₀ / T)
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  rw [show (fun i : ℕ ↦ (i : ℝ) * esbgkGaussianVib T₀ T i) =
      fun i : ℕ ↦ (1 - q) * ((i : ℝ) * q ^ i) by
    ext i; rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]
    rw [show -(i : ℝ) * (T₀ / T) = (i : ℝ) * (-T₀ / T) by ring]; ring]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 - q)

private lemma integrable_outer_esbgkGaussianTr (ρ : ℝ) (u : Vec3)
    {Pi : Mat3} (hPi : Pi.PosDef) (a b : Fin 3) :
    Integrable (fun v ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
  have hid : MemLp id 2 (multivariateGaussian u Pi) := IsGaussian.memLp_two_id
  have hab : Integrable (fun x : Vec3 ↦ (x a - u a) * (x b - u b))
      (multivariateGaussian u Pi) :=
    ((hid.eval_piLp a).sub (memLp_const (u a))).integrable_mul
      ((hid.eval_piLp b).sub (memLp_const (u b)))
  rw [hm, integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF u Pi)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u Pi))] at hab
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hab
  rw [show (fun v : Vec3 ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) =
      fun v ↦ ρ * ((v a - u a) * (v b - u b) *
        TauCeti.Probability.multivariateGaussianPDFReal u Pi v) by
    ext v; rw [esbgkGaussianTr_apply]; ring]
  exact hab.const_mul ρ

private lemma inner_toEuclideanLin_eq_sum (M : Mat3) (w : Vec3) :
    ⟪w, M.toEuclideanLin w⟫ = ∑ a : Fin 3, ∑ b : Fin 3, M a b * (w a * w b) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (M.toEuclideanLin w).ofLp a * w.ofLp a = ∑ b : Fin 3, M a b * (w.ofLp a * w.ofLp b)
  have hmul : (M.toEuclideanLin w).ofLp a = ∑ b : Fin 3, M a b * w.ofLp b := rfl
  rw [hmul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma esbgkGaussianParam_pos {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hρ : 0 < ρ) (u : Vec3) {Pi : Mat3} (hPi : Pi.PosDef) {TrotRel TvibRel : ℝ}
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) (v : Vec3) {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    0 < esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i := by
  rw [esbgkGaussianParam_apply, esbgkGaussianTr_eq_formula ρ u hPi v,
    esbgkGaussianRot_of_pos hε, esbgkGaussianVib_apply]
  have hdet2pi : 0 < ((2 * Real.pi) • Pi).det := by
    rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (by positivity) hPi.det_pos
  have hgam : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (half_pos hδ)
  have hrt : 0 < R * TrotRel := mul_pos hR hTrot
  have hq1 : Real.exp (-T₀ / TvibRel) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hTvib)
  positivity

private lemma hasKineticIntegrals_entropy_esbgkGaussianParam {δ R T₀ ρ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ) (u : Vec3)
    {Pi : Mat3} (hPi : Pi.PosDef) {TrotRel TvibRel : ℝ}
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) :
    HasKineticIntegrals (fun v ε i ↦
      esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i *
        Real.log (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i / ε ^ (δ / 2 - 1)) -
      esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) := by
  let G : Vec3 → ℝ → ℕ → ℝ := fun v ε i ↦
    esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel i
  have hG_eq : esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel = G := by
    ext v ε i; exact esbgkGaussianParam_apply δ R T₀ ρ u Pi TrotRel TvibRel v ε i
  let c₀ : ℝ :=
    Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Pi.det -
      Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (R * TrotRel) +
      Real.log (1 - Real.exp (-T₀ / TvibRel)) - 1
  have htr0 := integrable_esbgkGaussianTr ρ u hPi
  have hrot0 := integrableOn_esbgkGaussianRot hδ hR hTrot
  have hvib0 := summable_esbgkGaussianVib hT₀ hTvib
  have hint_quad : Integrable (fun v ↦ ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ *
      esbgkGaussianTr ρ u Pi v) := by
    rw [show (fun v : Vec3 ↦ ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u Pi v) =
        fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3,
          Pi⁻¹ a b * ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) by
      ext v; rw [inner_toEuclideanLin_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; simp only [PiLp.sub_apply]; ring]
    exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_outer_esbgkGaussianTr ρ u hPi a b).const_mul (Pi⁻¹ a b)
  have hcomb : HasKineticIntegrals (fun v ε i ↦
      (c₀ * G v ε i - (1 / 2) * (⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * G v ε i)) -
        ((R * TrotRel)⁻¹ * (ε * G v ε i) + (T₀ / TvibRel) * ((i : ℝ) * G v ε i))) := by
    have h1 : HasKineticIntegrals (fun v ε i ↦ c₀ * G v ε i) :=
      (kineticIntegral_prod htr0 hrot0 hvib0).1.const_mul c₀
    have h2 : HasKineticIntegrals (fun v ε i ↦
        (1 / 2) * (⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * G v ε i)) := by
      convert (kineticIntegral_prod hint_quad hrot0 hvib0).1.const_mul (1 / 2) using 1
      ext v ε i; dsimp [G]; ring
    have h3 : HasKineticIntegrals (fun v ε i ↦ (R * TrotRel)⁻¹ * (ε * G v ε i)) := by
      convert (kineticIntegral_prod htr0 (integrableOn_energy_esbgkGaussianRot hδ hR hTrot)
        hvib0).1.const_mul (R * TrotRel)⁻¹ using 1
      ext v ε i; dsimp [G]; ring
    have h4 : HasKineticIntegrals (fun v ε i ↦ (T₀ / TvibRel) * ((i : ℝ) * G v ε i)) := by
      convert (kineticIntegral_prod htr0 hrot0
        (summable_coe_esbgkGaussianVib hT₀ hTvib)).1.const_mul (T₀ / TvibRel) using 1
      ext v ε i; dsimp [G]; ring
    exact (h1.sub h2).sub (h3.add h4)
  have hpt : ∀ v ε i, 0 < ε →
      G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i =
      (c₀ * G v ε i - (1 / 2) * (⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * G v ε i)) -
        ((R * TrotRel)⁻¹ * (ε * G v ε i) + (T₀ / TvibRel) * ((i : ℝ) * G v ε i)) := by
    intro v ε i hε
    have hgam : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (half_pos hδ)
    have hrt : 0 < R * TrotRel := mul_pos hR hTrot
    have h1q : 0 < 1 - Real.exp (-T₀ / TvibRel) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hTvib))
    have hdet2pi : 0 < ((2 * Real.pi) • Pi).det := by
      rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (by positivity) hPi.det_pos
    have htr_pos : 0 < esbgkGaussianTr ρ u Pi v := by
      rw [esbgkGaussianTr_eq_formula ρ u hPi v]; positivity
    have hrot_pos : 0 < esbgkGaussianRot δ R TrotRel ε := by
      rw [esbgkGaussianRot_of_pos hε]; positivity
    have hvib_pos : 0 < esbgkGaussianVib T₀ TvibRel i := by
      rw [esbgkGaussianVib_apply]; positivity
    have hquot : G v ε i / ε ^ (δ / 2 - 1) =
        esbgkGaussianTr ρ u Pi v * (esbgkGaussianRot δ R TrotRel ε / ε ^ (δ / 2 - 1)) *
          esbgkGaussianVib T₀ TvibRel i := by dsimp [G]; ring
    rw [hquot, Real.log_mul (mul_pos htr_pos (div_pos hrot_pos
        (Real.rpow_pos_of_pos hε _))).ne' hvib_pos.ne',
      Real.log_mul htr_pos.ne' (div_pos hrot_pos (Real.rpow_pos_of_pos hε _)).ne',
      show Real.log (esbgkGaussianTr ρ u Pi v) =
          Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Pi.det -
            (1 / 2) * ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ by
        rw [esbgkGaussianTr_eq_formula ρ u hPi v,
          Real.log_mul (div_pos hρ (Real.sqrt_pos.mpr hdet2pi)).ne' (Real.exp_pos _).ne',
          Real.log_div hρ.ne' (Real.sqrt_pos.mpr hdet2pi).ne', Real.log_exp,
          Matrix.det_smul, Fintype.card_fin,
          Real.log_sqrt (mul_nonneg (by positivity) hPi.det_pos.le),
          Real.log_mul (by positivity) hPi.det_pos.ne', Real.log_pow, Nat.cast_ofNat]; ring,
      show Real.log (esbgkGaussianRot δ R TrotRel ε / ε ^ (δ / 2 - 1)) =
          -Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (R * TrotRel) - ε / (R * TrotRel) by
        rw [esbgkGaussianRot_of_pos hε,
          show (1 / Real.Gamma (δ / 2)) / (R * TrotRel) ^ (δ / 2) * ε ^ ((δ - 2) / 2) *
              Real.exp (-ε / (R * TrotRel)) / ε ^ (δ / 2 - 1) =
            ((Real.Gamma (δ / 2))⁻¹ * ((R * TrotRel) ^ (δ / 2))⁻¹) *
              Real.exp (-ε / (R * TrotRel)) by
            rw [show (δ - 2) / 2 = δ / 2 - 1 by ring]
            field_simp [hgam.ne', (Real.rpow_pos_of_pos hrt _).ne',
              (Real.rpow_pos_of_pos hε _).ne'],
          Real.log_mul (mul_pos (inv_pos.mpr hgam)
            (inv_pos.mpr (Real.rpow_pos_of_pos hrt _))).ne' (Real.exp_pos _).ne',
          Real.log_mul (inv_pos.mpr hgam).ne' (inv_pos.mpr (Real.rpow_pos_of_pos hrt _)).ne',
          Real.log_inv, Real.log_inv, Real.log_rpow hrt, Real.log_exp]; ring,
      show Real.log (esbgkGaussianVib T₀ TvibRel i) =
          Real.log (1 - Real.exp (-T₀ / TvibRel)) - (i : ℝ) * (T₀ / TvibRel) by
        rw [esbgkGaussianVib_apply, Real.log_mul h1q.ne' (Real.exp_pos _).ne', Real.log_exp]; ring]
    dsimp [G, c₀]; ring
  rw [hG_eq]
  refine ⟨fun i v ↦ (hcomb.rot_integrable i v).congr_fun (fun ε hε ↦ (hpt v ε i hε).symm)
    measurableSet_Ioi, fun i ↦ ?_, ?_⟩
  · have hfn : (fun v ↦ ∫ ε in Ioi (0 : ℝ), G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) -
        G v ε i) = fun v ↦ ∫ ε in Ioi (0 : ℝ),
        (c₀ * G v ε i - (1 / 2) * (⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * G v ε i)) -
          ((R * TrotRel)⁻¹ * (ε * G v ε i) + (T₀ / TvibRel) * ((i : ℝ) * G v ε i)) :=
      funext fun v ↦ setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ hpt v ε i hε
    rw [hfn]; exact hcomb.vel_integrable i
  · have hfn : (fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ),
        G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i) =
        fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ),
          (c₀ * G v ε i - (1 / 2) * (⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ * G v ε i)) -
            ((R * TrotRel)⁻¹ * (ε * G v ε i) + (T₀ / TvibRel) * ((i : ℝ) * G v ε i)) :=
      funext fun i ↦ congr_arg _ (funext fun v ↦
        setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ hpt v ε i hε)
    rw [hfn]; exact hcomb.vib_summable

private lemma bregman_properties {g f c : ℝ} (hg : 0 < g) (hf : 0 < f) (hc : 0 < c) :
    0 ≤ (g * Real.log (g / c) - g) - (f * Real.log (f / c) - f) -
        (g - f) * Real.log (f / c) ∧
      ((g * Real.log (g / c) - g) - (f * Real.log (f / c) - f) -
        (g - f) * Real.log (f / c) = 0 ↔ f = g) := by
  have hy : 0 < f / g := div_pos hf hg
  have hid :
      (g * Real.log (g / c) - g) - (f * Real.log (f / c) - f) - (g - f) * Real.log (f / c) =
        g * ((f / g - 1) - Real.log (f / g)) := by
    rw [Real.log_div hg.ne' hc.ne', Real.log_div hf.ne' hc.ne', Real.log_div hf.ne' hg.ne']
    field_simp [hg.ne']; ring
  rw [hid]
  refine ⟨mul_nonneg hg.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hy)), ?_⟩
  rw [mul_eq_zero, or_iff_right hg.ne', sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [div_self hf.ne', Real.log_one, sub_self]⟩
  have h1 : f / g = 1 := by
    by_contra hy1
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hy1)
    rw [h, Real.exp_log hy] at hlt; linarith
  exact (div_eq_one_iff_eq hg.ne').mp h1

private lemma bregman_kineticIntegral_setup
    {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : Vec3} {Θ : Mat3} {f : Vec3 → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hφ_pos : ∀ v ε i, 0 < ε → 0 < f v ε i)
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f)
    (hG_log : HasKineticIntegrals (fun v ε i ↦
      esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)))) :
    let G := esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f
    let Δ : Vec3 → ℝ → ℕ → ℝ := fun v ε i ↦
      (G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i) -
        (f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i) -
        (G v ε i - f v ε i) * Real.log (f v ε i / ε ^ (δ / 2 - 1))
    HasKineticIntegrals Δ ∧
      (∀ v ε i, 0 < ε → 0 ≤ Δ v ε i) ∧
      (∀ v ε i, 0 < ε → (Δ v ε i = 0 ↔ f v ε i = G v ε i)) ∧
      kineticIntegral Δ = boltzmannEntropy δ G - boltzmannEntropy δ f -
        τ * entropyProduction δ R T₀ Pr τ Zrot Zvib τc f := by
  intro G Δ
  let TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
  let TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  let TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  let PiMat := relaxationTensorPi R Pr Ttr TtrRel Θ
  obtain ⟨hTrotRel, hTvibRel, _⟩ :=
    relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hener
  have hPiMat : PiMat.PosDef :=
    relaxationTensorPi_posDef hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hPr hΘ htrace
      hener hpi
  have hG_eq : G = esbgkGaussianParam δ R T₀ ρ u PiMat TrotRel TvibRel :=
    esbgkTarget_of_realizes hδ hR hT₀ hρ.ne' htrace hTvib hφ
  have hG_ent : HasKineticIntegrals
      (fun v ε i ↦ G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i) := by
    rw [hG_eq]
    exact hasKineticIntegrals_entropy_esbgkGaussianParam hδ hR hT₀ hρ u hPiMat hTrotRel hTvibRel
  have hdiff_log : HasKineticIntegrals
      (fun v ε i ↦ (G v ε i - f v ε i) * Real.log (f v ε i / ε ^ (δ / 2 - 1))) := by
    rw [show (fun v ε i ↦ (G v ε i - f v ε i) * Real.log (f v ε i / ε ^ (δ / 2 - 1))) =
        fun v ε i ↦ G v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) -
          ((f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i) + f v ε i) by
      ext v ε i; ring]
    exact hG_log.sub (hφ.int_entropy.add hφ.int_mass)
  have hG_pos : ∀ v ε i, 0 < ε → 0 < G v ε i := fun v ε i hε ↦ by
    rw [hG_eq]; exact esbgkGaussianParam_pos hδ hR hT₀ hρ u hPiMat hTrotRel hTvibRel v hε i
  refine ⟨(hG_ent.sub hφ.int_entropy).sub hdiff_log,
    fun v ε i hε ↦
      (bregman_properties (hG_pos v ε i hε) (hφ_pos v ε i hε) (Real.rpow_pos_of_pos hε _)).1,
    fun v ε i hε ↦
      (bregman_properties (hG_pos v ε i hε) (hφ_pos v ε i hε) (Real.rpow_pos_of_pos hε _)).2, ?_⟩
  dsimp only [Δ]
  rw [kineticIntegral_sub (hG_ent.sub hφ.int_entropy) hdiff_log,
    kineticIntegral_sub hG_ent hφ.int_entropy, ← boltzmannEntropy_apply, ← boltzmannEntropy_apply]
  have hprod : kineticIntegral
      (fun v ε i ↦ (G v ε i - f v ε i) * Real.log (f v ε i / ε ^ (δ / 2 - 1))) =
      τ * entropyProduction δ R T₀ Pr τ Zrot Zvib τc f := by
    rw [entropyProduction_apply, ← kineticIntegral_const_mul]
    congr 1; ext v ε i; dsimp only [G]; rw [esbgkCollisionOp_apply]; field_simp [hτ.ne']
  rw [hprod]

/-- Collision entropy production non-positivity `⟨Q(f) log(f / ε^{δ/2 - 1})⟩_{v,ε,i} ≤ 0`
(Proposition `prop:theoH`, Eq. `eq-Hineg`). -/
theorem entropyProduction_nonpos {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hφ_pos : ∀ v ε i, 0 < ε → 0 < f v ε i)
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f)
    (hG_log : HasKineticIntegrals (fun v ε i ↦
      esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)))) :
    entropyProduction δ R T₀ Pr τ Zrot Zvib τc f ≤ 0 := by
  let Δ : Vec3 → ℝ → ℕ → ℝ := fun v ε i ↦
    (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i *
        Real.log (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i / ε ^ (δ / 2 - 1)) -
      esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) -
      (f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i) -
      (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i - f v ε i) *
        Real.log (f v ε i / ε ^ (δ / 2 - 1))
  obtain ⟨_, hΔ_nonneg, _, hΔ_eq⟩ := bregman_kineticIntegral_setup hδ hR hT₀ hρ hTtr hTrot
    hTvib hτ hZrot hZvib hτc hPr hener hpi hΘ htrace hφ_pos hφ hG_log
  change kineticIntegral Δ = _ at hΔ_eq
  have hΔ_int_nonneg : 0 ≤ kineticIntegral Δ := by
    rw [kineticIntegral_apply]
    exact tsum_nonneg fun i ↦ integral_nonneg fun v ↦
      setIntegral_nonneg measurableSet_Ioi fun ε hε ↦ hΔ_nonneg v ε i hε
  have hHGf := boltzmannEntropy_esbgkTarget_le hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ.le
    hZrot hZvib hτc hPr hener hpi hZ hΘ htrace hφ_pos hφ
  exact nonpos_of_mul_nonpos_right (by linarith) hτ

private lemma kineticIntegral_congr_Ioi {φ ψ : Vec3 → ℝ → ℕ → ℝ}
    (h : ∀ (v : Vec3) (ε : ℝ) (i : ℕ), 0 < ε → φ v ε i = ψ v ε i) :
    kineticIntegral φ = kineticIntegral ψ := by
  rw [kineticIntegral_apply, kineticIntegral_apply]
  refine tsum_congr fun i ↦ integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  exact setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ h v ε i hε

private lemma hasDerivAt_entropyIntegrand {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    HasDerivAt (fun x ↦ x * Real.log (x / c) - x) (Real.log (u / c)) u := by
  have hdiv : HasDerivAt (fun x ↦ x / c) (1 / c) u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const c⁻¹
  have hlog : HasDerivAt (fun x ↦ Real.log (x / c)) ((1 / c) / (u / c)) u :=
    hdiv.log (div_pos hu hc).ne'
  refine (((hasDerivAt_id u).mul hlog).sub (hasDerivAt_id u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  change 1 * Real.log (u / c) + u * (1 / c / (u / c)) - 1 = Real.log (u / c)
  field_simp [hu.ne', hc.ne']; ring

/-- Space-time entropy balance and H-theorem dissipation inequality:
`∂_t ℍ(f) + ∇_x · ⟨v (f log(f / ε^{δ/2 - 1}) - f)⟩_{v,ε,i} =`
`⟨Q(f) log(f / ε^{δ/2 - 1})⟩_{v,ε,i} ≤ 0` (Proposition `prop:theoH`, Eq. `eq-Hineg`). -/
theorem hTheorem_entropy_balance_and_dissipation
    {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hkin : ∀ v ε i, esbgkKineticEquation δ R T₀ Pr τ Zrot Zvib τc f t x v ε i)
    (hf_pos : ∀ v ε i, 0 < ε → 0 < f t x v ε i)
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib (f t x))
    (hG_log : HasKineticIntegrals (fun v ε i ↦
      esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i *
        Real.log (f t x v ε i / ε ^ (δ / 2 - 1))))
    (hdt : ∀ v ε i, 0 < ε → DifferentiableAt ℝ (fun s ↦ f s x v ε i) t)
    (hdx : ∀ v ε i, 0 < ε → DifferentiableAt ℝ (fun y ↦ f t y v ε i) x)
    (hdt_int : HasKineticIntegrals (fun v ε i ↦
      Real.log (f t x v ε i / ε ^ (δ / 2 - 1)) * deriv (fun s ↦ f s x v ε i) t))
    (hdx_int : ∀ b : Fin 3, HasKineticIntegrals (fun v ε i ↦
      Real.log (f t x v ε i / ε ^ (δ / 2 - 1)) * v b *
        fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1)))
    (hcomm_dt : deriv (fun s ↦ boltzmannEntropy δ (f s x)) t =
      kineticIntegral (fun v ε i ↦
        deriv (fun s ↦ f s x v ε i * Real.log (f s x v ε i / ε ^ (δ / 2 - 1)) - f s x v ε i) t))
    (hcomm_dx : ∀ b : Fin 3,
      fderiv ℝ (fun y ↦ boltzmannEntropyFlux δ (f t y) b) x (EuclideanSpace.single b 1) =
        kineticIntegral (fun v ε i ↦
          fderiv ℝ (fun y ↦
            v b * (f t y v ε i * Real.log (f t y v ε i / ε ^ (δ / 2 - 1)) - f t y v ε i))
            x (EuclideanSpace.single b 1))) :
    (deriv (fun s ↦ boltzmannEntropy δ (f s x)) t +
        spatialDiv (fun y ↦ boltzmannEntropyFlux δ (f t y)) x =
      entropyProduction δ R T₀ Pr τ Zrot Zvib τc (f t x)) ∧
    (deriv (fun s ↦ boltzmannEntropy δ (f s x)) t +
        spatialDiv (fun y ↦ boltzmannEntropyFlux δ (f t y)) x ≤ 0) := by
  have hdt_eq : deriv (fun s ↦ boltzmannEntropy δ (f s x)) t =
      kineticIntegral (fun v ε i ↦
        Real.log (f t x v ε i / ε ^ (δ / 2 - 1)) * deriv (fun s ↦ f s x v ε i) t) := by
    rw [hcomm_dt]
    refine kineticIntegral_congr_Ioi fun v ε i hε ↦ ?_
    exact ((hasDerivAt_entropyIntegrand (hf_pos v ε i hε)
      (Real.rpow_pos_of_pos hε (δ / 2 - 1))).comp t (hdt v ε i hε).hasDerivAt).deriv
  have hdx_eq : ∀ b : Fin 3,
      fderiv ℝ (fun y ↦ boltzmannEntropyFlux δ (f t y) b) x (EuclideanSpace.single b 1) =
        kineticIntegral (fun v ε i ↦
          Real.log (f t x v ε i / ε ^ (δ / 2 - 1)) * v b *
            fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1)) := by
    intro b; rw [hcomm_dx b]
    refine kineticIntegral_congr_Ioi fun v ε i hε ↦ ?_
    have hmul := (((hasDerivAt_entropyIntegrand (hf_pos v ε i hε)
      (Real.rpow_pos_of_pos hε (δ / 2 - 1))).comp_hasFDerivAt x
      (hdx v ε i hε).hasFDerivAt).const_mul (v b)).fderiv
    change fderiv ℝ (fun y ↦ v b * (f t y v ε i * Real.log (f t y v ε i / ε ^ (δ / 2 - 1)) -
      f t y v ε i)) x = v b • (Real.log (f t x v ε i / ε ^ (δ / 2 - 1)) •
      fderiv ℝ (fun y ↦ f t y v ε i) x) at hmul
    rw [hmul]; simp only [smul_apply, smul_eq_mul]; ring
  have hbal : deriv (fun s ↦ boltzmannEntropy δ (f s x)) t +
      spatialDiv (fun y ↦ boltzmannEntropyFlux δ (f t y)) x =
      entropyProduction δ R T₀ Pr τ Zrot Zvib τc (f t x) := by
    rw [spatialDiv_apply, Fin.sum_univ_three, ← add_assoc, ← add_assoc, hdt_eq, hdx_eq 0,
      hdx_eq 1, hdx_eq 2, ← kineticIntegral_add hdt_int (hdx_int 0),
      ← kineticIntegral_add (hdt_int.add (hdx_int 0)) (hdx_int 1),
      ← kineticIntegral_add ((hdt_int.add (hdx_int 0)).add (hdx_int 1)) (hdx_int 2),
      entropyProduction_apply]
    congr 1; ext v ε i
    have hk := hkin v ε i
    rw [esbgkKineticEquation_iff, Fin.sum_univ_three] at hk
    rw [esbgkCollisionOp_apply]
    linear_combination Real.log (f t x v ε i / ε ^ (δ / 2 - 1)) * hk
  exact ⟨hbal, hbal ▸ entropyProduction_nonpos hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ
    hZrot hZvib hτc hPr hener hpi hZ hΘ htrace hf_pos hφ hG_log⟩

/-! ### 4. Equilibrium Characterization `entropyProduction ... f = 0 ↔ f = ℳ[f]` (`prop:theoH`) -/

private lemma kineticIntegral_congr_ae {φ ψ : Vec3 → ℝ → ℕ → ℝ}
    (h : ∀ i : ℕ, ∀ᵐ v : Vec3, ∀ᵐ ε ∂(volume.restrict (Ioi (0 : ℝ))), φ v ε i = ψ v ε i) :
    kineticIntegral φ = kineticIntegral ψ := by
  rw [kineticIntegral_apply, kineticIntegral_apply]
  refine tsum_congr fun i ↦ integral_congr_ae ?_
  filter_upwards [h i] with v hv
  exact integral_congr_ae hv

private lemma moments_esbgkGaussianParam {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) (u : Vec3) {Pi : Mat3} (hPi : Pi.PosDef) {TrotRel TvibRel : ℝ}
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) :
    let G := esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel
    kineticIntegral G = ρ ∧
      (∀ a : Fin 3, kineticIntegral (fun v ε i ↦ v a * G v ε i) = ρ * u a) ∧
      (∀ a b : Fin 3, HasKineticIntegrals (fun v ε i ↦ (v a - u a) * (v b - u b) * G v ε i) ∧
        kineticIntegral (fun v ε i ↦ (v a - u a) * (v b - u b) * G v ε i) = ρ * Pi a b) ∧
      kineticIntegral (fun v ε i ↦ ε * G v ε i) = ρ * eRot δ R TrotRel ∧
      kineticIntegral (fun v ε i ↦ (i : ℝ) * R * T₀ * G v ε i) = ρ * eVib R T₀ TvibRel := by
  intro G
  have htr0 := integrable_esbgkGaussianTr ρ u hPi
  have hrot0 := integrableOn_esbgkGaussianRot hδ hR hTrot
  have hvib0 := summable_esbgkGaussianVib hT₀ hTvib
  refine ⟨?_, fun a ↦ ?_, fun a b ↦ ?_, ?_, ?_⟩
  · rw [show G = fun v ε i ↦
        esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel i
        by ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply],
      (kineticIntegral_prod htr0 hrot0 hvib0).2, integral_esbgkGaussianTr ρ u hPi,
      integral_esbgkGaussianRot hδ hR hTrot, tsum_esbgkGaussianVib hT₀ hTvib]; ring
  · have hint_va : Integrable (fun v ↦ v a * esbgkGaussianTr ρ u Pi v) := by
      have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
      have hid : Integrable (fun v : Vec3 ↦ v a) (multivariateGaussian u Pi) :=
        ((IsGaussian.memLp_two_id).integrable one_le_two).eval_piLp a
      rw [hm, integrable_withDensity_iff_integrable_smul'
        (TauCeti.Probability.measurable_multivariateGaussianPDF u Pi)
        (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u Pi))]
        at hid
      simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at hid
      rw [show (fun v : Vec3 ↦ v a * esbgkGaussianTr ρ u Pi v) =
          fun v ↦ ρ * (TauCeti.Probability.multivariateGaussianPDFReal u Pi v * v a) by
        ext v; rw [esbgkGaussianTr_apply]; ring]
      exact hid.const_mul ρ
    rw [show (fun v ε i ↦ v a * G v ε i) = fun v ε i ↦
        (v a * esbgkGaussianTr ρ u Pi v) * esbgkGaussianRot δ R TrotRel ε *
          esbgkGaussianVib T₀ TvibRel i by
          ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply]; ring,
      (kineticIntegral_prod hint_va hrot0 hvib0).2, integral_coord_esbgkGaussianTr ρ u hPi a,
      integral_esbgkGaussianRot hδ hR hTrot, tsum_esbgkGaussianVib hT₀ hTvib]; ring
  · rw [show (fun v ε i ↦ (v a - u a) * (v b - u b) * G v ε i) = fun v ε i ↦
        ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) *
          esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel i by
      ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply]; ring]
    obtain ⟨hi, hv⟩ := kineticIntegral_prod
      (integrable_outer_esbgkGaussianTr ρ u hPi a b) hrot0 hvib0
    exact ⟨hi, by rw [hv, integral_outer_esbgkGaussianTr ρ u hPi a b,
      integral_esbgkGaussianRot hδ hR hTrot, tsum_esbgkGaussianVib hT₀ hTvib]; ring⟩
  · rw [show (fun v ε i ↦ ε * G v ε i) = fun v ε i ↦
        esbgkGaussianTr ρ u Pi v * (ε * esbgkGaussianRot δ R TrotRel ε) *
          esbgkGaussianVib T₀ TvibRel i by
          ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply]; ring,
      (kineticIntegral_prod htr0 (integrableOn_energy_esbgkGaussianRot hδ hR hTrot) hvib0).2,
      integral_esbgkGaussianTr ρ u hPi, integral_energy_esbgkGaussianRot hδ hR hTrot,
      tsum_esbgkGaussianVib hT₀ hTvib]; ring
  · have hvib_eq : (∑' i : ℕ, (i : ℝ) * esbgkGaussianVib T₀ TvibRel i) =
        (R * T₀)⁻¹ * eVib R T₀ TvibRel := by
      rw [← tsum_energy_esbgkGaussianVib (R := R) hT₀ hTvib, ← tsum_mul_left]
      congr 1; ext i; field_simp [hR.ne', hT₀.ne']
    rw [show (fun (v : Vec3) (ε : ℝ) (i : ℕ) ↦ (i : ℝ) * R * T₀ * G v ε i) =
        fun (v : Vec3) (ε : ℝ) (i : ℕ) ↦ (R * T₀) *
          (esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε *
            ((i : ℝ) * esbgkGaussianVib T₀ TvibRel i)) by
        ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply]; ring,
      kineticIntegral_const_mul,
      (kineticIntegral_prod htr0 hrot0 (summable_coe_esbgkGaussianVib hT₀ hTvib)).2,
      integral_esbgkGaussianTr ρ u hPi, integral_esbgkGaussianRot hδ hR hTrot, mul_one, hvib_eq]
    field_simp [hR.ne', hT₀.ne']

/-- The local Maxwellian `ℳ[ρ, u, T_{eq}]` is a fixed point of the ES-BGK target operator `𝒢`. -/
theorem esbgkTarget_localMaxwellian {δ R T₀ ρ : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    {Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hTeq : 0 < Teq)
    (Pr τ Zrot Zvib τc : ℝ) :
    esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (localMaxwellianParam δ R T₀ ρ u Teq) =
      localMaxwellianParam δ R T₀ ρ u Teq := by
  let Pi : Mat3 := (R * Teq) • (1 : Mat3)
  have hPi : Pi.PosDef := Matrix.PosDef.one.smul (mul_pos hR hTeq)
  set M := localMaxwellianParam δ R T₀ ρ u Teq
  have hM_eq : M = esbgkGaussianParam δ R T₀ ρ u Pi Teq Teq := by
    ext v ε i; dsimp [M]; rw [localMaxwellianParam_apply]
  obtain ⟨hm_eq, hv_eq, hc_eq, hr_eq, hvb_eq⟩ :=
    moments_esbgkGaussianParam (ρ := ρ) hδ hR hT₀ u hPi hTeq hTeq
  rw [← hM_eq] at hm_eq hv_eq hc_eq hr_eq hvb_eq
  have hmass : massDensity M = ρ := by rw [massDensity_apply]; exact hm_eq
  have hvel : bulkVelocity M = u := by
    ext a; rw [bulkVelocity_apply, hmass, momentumDensity_apply, hv_eq a,
      inv_mul_cancel_left₀ hρ.ne']
  have hΘM : tempTensor M = Pi := by
    ext a b; rw [tempTensor_apply, hmass, pressureTensor_apply, hvel, (hc_eq a b).2,
      inv_mul_cancel_left₀ hρ.ne']
  have hTtrM : trTemp R M = Teq := by
    have htr := trace_tempTensor hR.ne' fun a ↦ by rw [hvel]; exact (hc_eq a a).1
    rw [hΘM] at htr
    dsimp [Pi] at htr
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    have htr' : 3 * R * Teq = 3 * R * trTemp R M := by
      simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using htr
    exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) hR.ne') htr').symm
  have hTrotM : rotTemp δ R M = Teq := by
    rw [rotTemp_apply, specificRotEnergy_apply, hmass, hr_eq, inv_mul_cancel_left₀ hρ.ne',
      eRotInv_eRot hδ.ne' hR.ne']
  have hTvibM : vibTemp R T₀ M = Teq := by
    rw [vibTemp_apply, specificVibEnergy_apply, hmass, hvb_eq, inv_mul_cancel_left₀ hρ.ne',
      eVibInv_eVib hR hT₀ hTeq]
  ext v ε i
  rw [esbgkTarget_apply, hmass, hvel, hΘM, hTtrM, hTrotM, hTvibM,
    relaxationTempRot_apply, relaxationEnergyRot_apply, sub_self, mul_zero, add_zero,
    eRotInv_eRot hδ.ne' hR.ne',
    relaxationTempVib_apply, relaxationEnergyVib_apply, sub_self, mul_zero, add_zero,
    eVibInv_eVib hR hT₀ hTeq,
    relaxationTempTr_apply, relaxationEnergyTr_apply, sub_self, mul_zero, sub_self, mul_zero,
    sub_zero, sub_zero, eTrInv_eTr hR.ne',
    relaxationTensorPi_apply, sub_self, smul_zero, add_zero, ← hM_eq]

/-- Collision entropy production of any local Maxwellian vanishes identically. -/
theorem entropyProduction_localMaxwellian {δ R T₀ ρ : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    {Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hTeq : 0 < Teq)
    (Pr τ Zrot Zvib τc : ℝ) :
    entropyProduction δ R T₀ Pr τ Zrot Zvib τc (localMaxwellianParam δ R T₀ ρ u Teq) = 0 := by
  rw [entropyProduction_apply, show (fun v ε i ↦
      esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc (localMaxwellianParam δ R T₀ ρ u Teq) v ε i *
        Real.log (localMaxwellianParam δ R T₀ ρ u Teq v ε i / ε ^ (δ / 2 - 1))) =
      fun _ _ _ ↦ 0 by
    ext v ε i
    rw [esbgkCollisionOp_apply,
      esbgkTarget_localMaxwellian u hδ hR hT₀ hρ hTeq Pr τ Zrot Zvib τc,
      sub_self, mul_zero, zero_mul],
    kineticIntegral_apply]
  simp

private lemma esbgkTarget_congr_ae {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f g : Vec3 → ℝ → ℕ → ℝ}
    (h : ∀ i : ℕ, ∀ᵐ v : Vec3, ∀ᵐ ε ∂(volume.restrict (Ioi (0 : ℝ))), f v ε i = g v ε i) :
    esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f = esbgkTarget δ R T₀ Pr τ Zrot Zvib τc g := by
  have hmul : ∀ (w : Vec3 → ℝ → ℕ → ℝ),
      kineticIntegral (fun v ε i ↦ w v ε i * f v ε i) =
      kineticIntegral (fun v ε i ↦ w v ε i * g v ε i) := fun w ↦ by
    refine kineticIntegral_congr_ae fun i ↦ ?_
    filter_upwards [h i] with v hv
    filter_upwards [hv] with ε hε
    rw [hε]
  have hmass : massDensity f = massDensity g := by
    rw [massDensity_apply, massDensity_apply]; exact kineticIntegral_congr_ae h
  have hvel : bulkVelocity f = bulkVelocity g := by
    ext a; rw [bulkVelocity_apply, bulkVelocity_apply, hmass, momentumDensity_apply,
      momentumDensity_apply, hmul (fun v _ _ ↦ v a)]
  have hΘ : tempTensor f = tempTensor g := by
    ext a b; rw [tempTensor_apply, tempTensor_apply, hmass, pressureTensor_apply,
      pressureTensor_apply, hvel, hmul (fun v _ _ ↦ (v a - bulkVelocity g a) * (v b -
        bulkVelocity g b))]
  have hTtr : trTemp R f = trTemp R g := by
    rw [trTemp_apply, trTemp_apply, specificTrEnergy_apply, specificTrEnergy_apply, hmass, hvel,
      hmul (fun v _ _ ↦ (1 / 2) * ‖v - bulkVelocity g‖ ^ 2)]
  have hTrot : rotTemp δ R f = rotTemp δ R g := by
    rw [rotTemp_apply, rotTemp_apply, specificRotEnergy_apply, specificRotEnergy_apply, hmass,
      hmul (fun _ ε _ ↦ ε)]
  have hTvib : vibTemp R T₀ f = vibTemp R T₀ g := by
    rw [vibTemp_apply, vibTemp_apply, specificVibEnergy_apply, specificVibEnergy_apply, hmass,
      hmul (fun _ _ i ↦ (i : ℝ) * R * T₀)]
  ext v ε i
  rw [esbgkTarget_apply, esbgkTarget_apply, hmass, hvel, hΘ, hTtr, hTrot, hTvib]

/-- A.e. equilibrium characterization: collision entropy production vanishes if and only if `f`
agrees almost everywhere on `ℝ³ × (0, ∞) × ℕ` with the local Maxwellian `ℳ[f]`
(Proposition `prop:theoH`, second sentence). -/
theorem entropyProduction_eq_zero_iff_ae
    {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hφ_pos : ∀ v ε i, 0 < ε → 0 < f v ε i)
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f)
    (hG_log : HasKineticIntegrals (fun v ε i ↦
      esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)))) :
    entropyProduction δ R T₀ Pr τ Zrot Zvib τc f = 0 ↔
      ∀ i : ℕ, ∀ᵐ v : EuclideanSpace ℝ (Fin 3), ∀ᵐ ε ∂(volume.restrict (Ioi (0 : ℝ))),
        f v ε i = localMaxwellianParam δ R T₀ (massDensity f) (bulkVelocity f)
          (eqTemp δ R T₀ f) v ε i := by
  have hPr_ne : Pr ≠ 0 := (by linarith [hPr.1] : 0 < Pr).ne'
  have hmass : massDensity f = ρ := massDensity_of_realizes hφ
  have hvel : bulkVelocity f = u := bulkVelocity_of_realizes hρ.ne' hφ
  have heqT_eq : eqTemp δ R T₀ f = eTotInv δ R T₀ (eTr R Ttr + eRot δ R Trot + eVib R T₀ Tvib) :=
    eqTemp_of_realizes hR hρ.ne' htrace hφ
  have heqT_pos : 0 < eqTemp δ R T₀ f := by
    rw [heqT_eq]
    exact eTotInv_pos hδ hR hT₀
      (add_pos (add_pos (eTr_pos hR hTtr) (eRot_pos hδ hR hTrot)) (eVib_pos hR hT₀ hTvib))
  refine ⟨fun hzero ↦ ?_, fun hae ↦ ?_⟩
  · let G := esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f
    let TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
    let TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
    let TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
    let PiMat := relaxationTensorPi R Pr Ttr TtrRel Θ
    obtain ⟨_, hEvibRel, _⟩ :=
      relaxationEnergies_pos hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hener
    obtain ⟨hTrotRel, hTvibRel, _⟩ :=
      relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hener
    have hPiMat : PiMat.PosDef :=
      relaxationTensorPi_posDef hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hPr hΘ htrace
        hener hpi
    have hG_eq : G = esbgkGaussianParam δ R T₀ ρ u PiMat TrotRel TvibRel :=
      esbgkTarget_of_realizes hδ hR hT₀ hρ.ne' htrace hTvib hφ
    let Δ : Vec3 → ℝ → ℕ → ℝ := fun v ε i ↦
      (G v ε i * Real.log (G v ε i / ε ^ (δ / 2 - 1)) - G v ε i) -
        (f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i) -
        (G v ε i - f v ε i) * Real.log (f v ε i / ε ^ (δ / 2 - 1))
    obtain ⟨hΔ_int, hΔ_nonneg, hΔ_iff, hΔ_eq⟩ := bregman_kineticIntegral_setup hδ hR hT₀ hρ hTtr
      hTrot hTvib hτ hZrot hZvib hτc hPr hener hpi hΘ htrace hφ_pos hφ hG_log
    change HasKineticIntegrals Δ at hΔ_int
    change ∀ v ε i, 0 < ε → 0 ≤ Δ v ε i at hΔ_nonneg
    change ∀ v ε i, 0 < ε → (Δ v ε i = 0 ↔ f v ε i = G v ε i) at hΔ_iff
    change kineticIntegral Δ = _ at hΔ_eq
    have hHGf := boltzmannEntropy_esbgkTarget_le hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ.le
      hZrot hZvib hτc hPr hener hpi hZ hΘ htrace hφ_pos hφ
    have hΔ_zero : kineticIntegral Δ = 0 :=
      le_antisymm (by rw [hΔ_eq, hzero, mul_zero, sub_zero]; linarith) (by
        rw [kineticIntegral_apply]
        exact tsum_nonneg fun i ↦ integral_nonneg fun v ↦
          setIntegral_nonneg measurableSet_Ioi fun ε hε ↦ hΔ_nonneg v ε i hε)
    have hfG_ae : ∀ i : ℕ, ∀ᵐ v : Vec3, ∀ᵐ ε ∂(volume.restrict (Ioi (0 : ℝ))),
        f v ε i = G v ε i := fun i ↦ by
      have hi0 : (∫ v : Vec3, ∫ ε in Ioi (0 : ℝ), Δ v ε i) = 0 := by
        have hi_le : (∫ v : Vec3, ∫ ε in Ioi (0 : ℝ), Δ v ε i) ≤ kineticIntegral Δ := by
          rw [kineticIntegral_apply]
          exact hΔ_int.vib_summable.le_tsum i fun j _ ↦
            integral_nonneg fun v ↦ setIntegral_nonneg measurableSet_Ioi fun ε hε ↦
              hΔ_nonneg v ε j hε
        exact le_antisymm (hi_le.trans hΔ_zero.le) (integral_nonneg fun v ↦
          setIntegral_nonneg measurableSet_Ioi fun ε hε ↦ hΔ_nonneg v ε i hε)
      have hv0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun v ↦
        setIntegral_nonneg measurableSet_Ioi fun ε hε ↦ hΔ_nonneg v ε i hε)
        (hΔ_int.vel_integrable i)).mp hi0
      filter_upwards [hv0] with v hv
      have hε0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun ε hε ↦ hΔ_nonneg v ε i hε)
        (hΔ_int.rot_integrable i v)).mp hv
      filter_upwards [hε0, ae_restrict_mem measurableSet_Ioi] with ε hε_zero hε_pos
      exact (hΔ_iff v ε i hε_pos).mp hε_zero
    obtain ⟨_, _, hG_cov, hG_rot, hG_vib⟩ :=
      moments_esbgkGaussianParam (ρ := ρ) hδ hR hT₀ u hPiMat hTrotRel hTvibRel
    have hae_mul : ∀ (w : Vec3 → ℝ → ℕ → ℝ),
        kineticIntegral (fun v ε i ↦ w v ε i * f v ε i) =
        kineticIntegral (fun v ε i ↦ w v ε i * G v ε i) := fun w ↦
      kineticIntegral_congr_ae fun i ↦ by
        filter_upwards [hfG_ae i] with v hv; filter_upwards [hv] with ε hε; rw [hε]
    have hTrot_eq : Trot = TrotRel := by
      have hmom := hae_mul fun _ ε _ ↦ ε
      rw [hφ.rot_eq, hG_eq, hG_rot] at hmom
      have he := mul_left_cancel₀ hρ.ne' hmom
      rw [← eRotInv_eRot hδ.ne' hR.ne' (T := Trot), he, eRotInv_eRot hδ.ne' hR.ne']
    have hTtr_eq_Trot : Ttr = Trot := by
      have he : eRot δ R TrotRel = eRot δ R Trot := by rw [hTrot_eq]
      dsimp [TrotRel] at he
      rw [relaxationTempRot_apply, eRot_eRotInv hδ.ne' hR.ne', relaxationEnergyRot_apply,
        eRot_apply, eRot_apply] at he
      have hdiff : Ttr - Trot = 0 :=
        mul_left_cancel₀ (by positivity : (τ / (Zrot * τc)) * ((δ / 2) * R) ≠ 0) (by linarith)
      linarith
    have hTvib_eq : Tvib = TvibRel := by
      have hmom := hae_mul fun _ _ i ↦ (i : ℝ) * R * T₀
      rw [hφ.vib_eq, hG_eq, hG_vib] at hmom
      have he := mul_left_cancel₀ hρ.ne' hmom
      rw [← eVibInv_eVib hR hT₀ hTvib, he, eVibInv_eVib hR hT₀ hTvibRel]
    have hTtr_eq_Tvib : Ttr = Tvib := by
      have he : eVib R T₀ TvibRel = eVib R T₀ Tvib := by rw [hTvib_eq]
      dsimp [TvibRel] at he
      rw [relaxationTempVib_apply, eVib_eVibInv hR hT₀ hEvibRel, relaxationEnergyVib_apply] at he
      have he2 : eVib R T₀ Ttr = eVib R T₀ Tvib :=
        sub_eq_zero.mp (mul_left_cancel₀ (by positivity : τ / (Zvib * τc) ≠ 0) (by linarith))
      rw [← eVibInv_eVib hR hT₀ hTtr, he2, eVibInv_eVib hR hT₀ hTvib]
    have hTtrRel_eq : TtrRel = Ttr := by
      dsimp [TtrRel]
      rw [relaxationTempTr_apply, relaxationEnergyTr_apply, ← hTtr_eq_Trot, ← hTtr_eq_Tvib,
        sub_self, mul_zero, sub_self, mul_zero, sub_zero, sub_zero, eTrInv_eTr hR.ne']
    have hΘ_eq_PiMat : Θ = PiMat := by
      ext a b
      have hmom := hae_mul fun v _ _ ↦ (v a - u a) * (v b - u b)
      rw [hφ.cov_eq a b, hG_eq, (hG_cov a b).2] at hmom
      exact mul_left_cancel₀ hρ.ne' hmom
    have hΘ_iso : Θ = (R * Ttr) • (1 : Mat3) := by
      ext a b
      have hab := congr_arg (fun M : Mat3 ↦ M a b) hΘ_eq_PiMat
      dsimp [PiMat] at hab
      rw [relaxationTensorPi_apply, hTtrRel_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, smul_eq_mul] at hab
      simp only [Matrix.smul_apply, smul_eq_mul] at hab ⊢
      have hdiff : Θ a b - (R * Ttr) * (1 : Mat3) a b = 0 :=
        mul_left_cancel₀ (one_div_ne_zero hPr_ne) (by
          rw [show (1 / Pr) * (Θ a b - (R * Ttr) * (1 : Mat3) a b) =
              Θ a b - ((R * Ttr) * (1 : Mat3) a b +
                ((Pr - 1) / Pr) * (Θ a b - (R * Ttr) * (1 : Mat3) a b)) by
            field_simp [hPr_ne]; ring]; linarith)
      linarith
    have heqT_eq_Ttr : eqTemp δ R T₀ f = Ttr := by
      rw [heqT_eq, ← hTtr_eq_Trot, ← hTtr_eq_Tvib, ← eTot_apply, eTotInv_eTot hδ hR hT₀ hTtr]
    have hG_maxw : G = localMaxwellianParam δ R T₀ (massDensity f) (bulkVelocity f)
        (eqTemp δ R T₀ f) := by
      ext v ε i
      rw [hG_eq, hmass, hvel, heqT_eq_Ttr, ← hΘ_eq_PiMat, hΘ_iso, ← hTrot_eq, ← hTtr_eq_Trot,
        ← hTvib_eq, ← hTtr_eq_Tvib, ← localMaxwellianParam_apply]
    simpa [hG_maxw] using hfG_ae
  · have htarget : esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f =
        localMaxwellianParam δ R T₀ (massDensity f) (bulkVelocity f) (eqTemp δ R T₀ f) := by
      rw [esbgkTarget_congr_ae hae, hmass, hvel,
        esbgkTarget_localMaxwellian u hδ hR hT₀ hρ heqT_pos Pr τ Zrot Zvib τc]
    rw [entropyProduction_apply, show kineticIntegral (fun v ε i ↦
        esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i *
          Real.log (f v ε i / ε ^ (δ / 2 - 1))) = kineticIntegral (fun _ _ _ ↦ 0) by
      refine kineticIntegral_congr_ae fun i ↦ ?_
      filter_upwards [hae i] with v hv
      filter_upwards [hv] with ε hε
      rw [esbgkCollisionOp_apply, htarget, hε, sub_self, mul_zero, zero_mul],
      kineticIntegral_apply]
    simp

private lemma continuousOn_localMaxwellian {δ R T₀ ρ : ℝ} (u : Vec3) {Teq : ℝ}
    (hR : 0 < R) (hTeq : 0 < Teq) (i : ℕ) :
    ContinuousOn (fun p : Vec3 × ℝ ↦ localMaxwellianParam δ R T₀ ρ u Teq p.1 p.2 i)
      (univ ×ˢ Ioi 0) := by
  let Pi : Mat3 := (R * Teq) • (1 : Mat3)
  have hPi : Pi.PosDef := Matrix.PosDef.one.smul (mul_pos hR hTeq)
  let cTr : ℝ := ρ / Real.sqrt (((2 * Real.pi) • Pi).det)
  let cRot : ℝ := (1 / Real.Gamma (δ / 2)) / (R * Teq) ^ (δ / 2)
  have hquad_cont : Continuous (fun v : Vec3 ↦ ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫) := by
    rw [show (fun v : Vec3 ↦ ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫) =
        fun v : Vec3 ↦ ∑ a : Fin 3, ∑ b : Fin 3, Pi⁻¹ a b * ((v a - u a) * (v b - u b)) by
      ext v; exact inner_toEuclideanLin_eq_sum Pi⁻¹ (v - u)]
    simp only [Fin.sum_univ_three]
    have hc : ∀ a : Fin 3, Continuous (fun v : Vec3 ↦ v a - u a) := fun a ↦
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.sub continuous_const
    fun_prop
  have hcont : ContinuousOn (fun p : Vec3 × ℝ ↦
      (cTr * Real.exp (-(1 / 2) * ⟪p.1 - u, Pi⁻¹.toEuclideanLin (p.1 - u)⟫)) *
        (cRot * p.2 ^ ((δ - 2) / 2) * Real.exp (-p.2 / (R * Teq))) *
        esbgkGaussianVib T₀ Teq i) (univ ×ˢ Ioi 0) := by
    refine ((Continuous.continuousOn (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (hquad_cont.comp continuous_fst))))).mul
      ((continuousOn_const.mul ((continuousOn_snd (s := univ ×ˢ Ioi (0 : ℝ))).rpow_const
        fun _ hp ↦ Or.inl hp.2.ne')).mul (Real.continuous_exp.comp
          (continuous_snd.neg.div_const (R * Teq))).continuousOn)).mul continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  rw [localMaxwellianParam_apply, esbgkGaussianParam_apply,
    esbgkGaussianTr_eq_formula ρ u hPi p.1, esbgkGaussianRot_of_pos hp.2]

/-- Pointwise equilibrium characterization: for `f` continuous on `ℝ³ × (0, ∞)` and vanishing on
`ε ≤ 0`, collision entropy production vanishes if and only if `f = ℳ[f]` everywhere
(Proposition `prop:theoH`, second sentence). -/
theorem entropyProduction_eq_zero_iff
    {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hφ_pos : ∀ v ε i, 0 < ε → 0 < f v ε i)
    (hf_cont : ∀ i : ℕ, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f p.1 p.2 i)
      (univ ×ˢ Ioi 0))
    (hf_nonpos : ∀ v ε i, ε ≤ 0 → f v ε i = 0)
    (hφ : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f)
    (hG_log : HasKineticIntegrals (fun v ε i ↦
      esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)))) :
    entropyProduction δ R T₀ Pr τ Zrot Zvib τc f = 0 ↔
      f = localMaxwellianParam δ R T₀ (massDensity f) (bulkVelocity f) (eqTemp δ R T₀ f) := by
  rw [entropyProduction_eq_zero_iff_ae hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ
    hZrot hZvib hτc hPr hener hpi hZ hΘ htrace hφ_pos hφ hG_log]
  set M := localMaxwellianParam δ R T₀ (massDensity f) (bulkVelocity f) (eqTemp δ R T₀ f)
  have heqT_pos : 0 < eqTemp δ R T₀ f := by
    rw [eqTemp_of_realizes hR hρ.ne' htrace hφ]
    exact eTotInv_pos hδ hR hT₀
      (add_pos (add_pos (eTr_pos hR hTtr) (eRot_pos hδ hR hTrot)) (eVib_pos hR hT₀ hTvib))
  refine ⟨fun hae ↦ ?_, fun hfeq i ↦ Filter.Eventually.of_forall fun v ↦
    Filter.Eventually.of_forall fun ε ↦ congr_fun (congr_fun (congr_fun hfeq v) ε) i⟩
  ext v ε i
  rcases le_or_gt ε 0 with hε | hε
  · rw [hf_nonpos v ε i hε]
    have hrot0 : esbgkGaussianRot δ R (eqTemp δ R T₀ f) ε = 0 := by
      rw [esbgkGaussianRot_def, ite_eq_right_iff]; exact fun hlt ↦ (not_lt_of_ge hε hlt).elim
    dsimp [M]; rw [localMaxwellianParam_apply, esbgkGaussianParam_apply, hrot0, mul_zero, zero_mul]
  · have hM_cont := continuousOn_localMaxwellian (δ := δ) (T₀ := T₀) (ρ := massDensity f)
      (bulkVelocity f) hR heqT_pos i
    have hv_ae : (fun v' ↦ f v' ε i) =ᵐ[volume] (fun v' ↦ M v' ε i) := by
      filter_upwards [hae i] with v' hv'
      exact MeasureTheory.Measure.eqOn_of_ae_eq hv'
        ((hf_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
          fun ε' hε' ↦ ⟨mem_univ v', hε'⟩)
        (hM_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun ε' hε' ↦ ⟨mem_univ v', hε'⟩)
        (by rw [isOpen_Ioi.interior_eq]; exact subset_closure) hε
    exact congr_fun (MeasureTheory.Measure.eq_of_ae_eq hv_ae
      (continuousOn_univ.mp ((hf_cont i).comp (continuous_id.prodMk continuous_const).continuousOn
        fun v' _ ↦ ⟨mem_univ v', hε⟩))
      (continuousOn_univ.mp (hM_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun v' _ ↦ ⟨mem_univ v', hε⟩))) v

end Papers.arxiv_2202_10906
