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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Thermodynamic Internal Energies, Specific Heats, and Entropies of Diatomic Gases

Formalizes Section 2 (`sec:thermo`) and Appendix A (`app:evibconvex`) of Mathiaud, Mieussens,
and Pfeiffer (`arXiv:2202.10906v1`): equilibrium specific internal energies `eTr`, `eRot`, `eVib`,
and `eTot`, their inverse energy-to-temperature functions `eTrInv`, `eRotInv`, `eVibInv`, and
`eTotInv`, constant-volume specific heats `cvTr`, `cvRot`, `cvVib`, `cvTot`, constant-pressure
specific heat `cpTot`, adiabatic index `adiabaticIndex`, vibrational degrees of freedom `vibDof`,
convexity and monotonicity properties of `eVib` and `cvVib`, and specific entropies `sTr`, `sRot`,
`sVib`, and `totalEntropyConstDensity`.

## Main declarations

- Equilibrium energies and inverses: `eTr`, `eRot`, `eVib`, `eTot`, `eTrInv`, `eRotInv`,
  `eVibInv`, `eTotInv`, `eTr_eTrInv`, `eTrInv_eTr`, `eRot_eRotInv`, `eRotInv_eRot`,
  `eVib_eVibInv`, `eVibInv_eVib`, `eTot_eTotInv`, `eTotInv_eTot`.
- Specific heats and vibrational convexity: `cvTr`, `cvRot`, `cvVib`, `cvTot`, `cpTot`,
  `adiabaticIndex`, `vibDof`, `hasDerivAt_eVib`, `hasDerivAt_cvVib`, `cvVib_pos`,
  `cvVib_lt_gasConst`, `strictMonoOn_cvVib`, `strictConvexOn_eVib`, `cvVib_secant_mono`.
- Specific entropies and concavity: `sTr`, `sRot`, `sVib`, `totalEntropyConstDensity`,
  `hasDerivAt_sTr`, `hasDerivAt_sRot`, `hasDerivAt_sVib`, `strictConcaveOn_sTr`,
  `strictConcaveOn_sRot`, `strictConcaveOn_sVib`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , , ,
  , , , ,
  , , , .

## Formalization notes

None.
-/

public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2202_10906

/-! ### 1. Equilibrium Specific Internal Energies -/

/-- Translational specific internal energy `e_{tr}(T) = (3/2) R T` (Eq. `eq-etr_erot`). -/
def eTr (R T : ℝ) : ℝ := (3 / 2) * R * T

theorem eTr_def (R T : ℝ) : eTr R T = (3 / 2) * R * T := by rfl

@[simp, grind =]
theorem eTr_apply (R T : ℝ) : eTr R T = (3 / 2) * R * T := by rfl

/-- Rotational specific internal energy `e_{rot}(T) = (δ/2) R T` (Eq. `eq-etr_erot`). -/
def eRot (δ R T : ℝ) : ℝ := (δ / 2) * R * T

theorem eRot_def (δ R T : ℝ) : eRot δ R T = (δ / 2) * R * T := by rfl

@[simp, grind =]
theorem eRot_apply (δ R T : ℝ) : eRot δ R T = (δ / 2) * R * T := by rfl

/-- Vibrational specific internal energy `e_{vib}(T) = R T₀ / (exp(T₀ / T) - 1)` for a harmonic
oscillator model (Eq. `eq-etr_erot`). -/
def eVib (R T₀ T : ℝ) : ℝ := R * T₀ / (Real.exp (T₀ / T) - 1)

theorem eVib_def (R T₀ T : ℝ) : eVib R T₀ T = R * T₀ / (Real.exp (T₀ / T) - 1) := by rfl

@[simp, grind =]
theorem eVib_apply (R T₀ T : ℝ) : eVib R T₀ T = R * T₀ / (Real.exp (T₀ / T) - 1) := by rfl

/-- Total equilibrium specific internal energy `e(T) = e_{tr}(T) + e_{rot}(T) + e_{vib}(T)`
(Eq. `eq-e`). -/
def eTot (δ R T₀ T : ℝ) : ℝ := eTr R T + eRot δ R T + eVib R T₀ T

theorem eTot_def (δ R T₀ T : ℝ) : eTot δ R T₀ T = eTr R T + eRot δ R T + eVib R T₀ T := by rfl

@[simp, grind =]
theorem eTot_apply (δ R T₀ T : ℝ) : eTot δ R T₀ T = eTr R T + eRot δ R T + eVib R T₀ T := by rfl

/-- Translational energy is positive for positive gas constant and temperature. -/
theorem eTr_pos {R T : ℝ} (hR : 0 < R) (hT : 0 < T) : 0 < eTr R T := by
  rw [eTr_apply]
  positivity

/-- Rotational energy is positive for positive rotational degrees of freedom, gas constant, and
temperature. -/
theorem eRot_pos {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) : 0 < eRot δ R T := by
  rw [eRot_apply]
  positivity

/-- Vibrational energy is positive for positive gas constant, characteristic vibrational
temperature, and temperature. -/
theorem eVib_pos {R T₀ T : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) : 0 < eVib R T₀ T := by
  rw [eVib_apply]
  have h1 : 0 < Real.exp (T₀ / T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT))
  positivity

/-- Total equilibrium energy is positive for positive parameters and temperature. -/
theorem eTot_pos {δ R T₀ T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    0 < eTot δ R T₀ T := by
  rw [eTot_apply]
  exact add_pos (add_pos (eTr_pos hR hT) (eRot_pos hδ hR hT)) (eVib_pos hR hT₀ hT)

/-- Effective vibrational number of degrees of freedom `δ_v(T) = 2 (T₀ / T) / (exp(T₀ / T) - 1)`
satisfying `e_{vib}(T) = (δ_v(T) / 2) R T` (Eq. `eq-deltav`). -/
def vibDof (T₀ T : ℝ) : ℝ := (2 * T₀ / T) / (Real.exp (T₀ / T) - 1)

theorem vibDof_def (T₀ T : ℝ) : vibDof T₀ T = (2 * T₀ / T) / (Real.exp (T₀ / T) - 1) := by rfl

@[simp, grind =]
theorem vibDof_apply (T₀ T : ℝ) : vibDof T₀ T = (2 * T₀ / T) / (Real.exp (T₀ / T) - 1) := by rfl

/-- Relation `e_{vib}(T) = (δ_v(T) / 2) R T` for `T ≠ 0` (Eq. `eq-deltav`). -/
theorem eVib_eq_vibDof {R T₀ T : ℝ} (hT : T ≠ 0) :
    eVib R T₀ T = (vibDof T₀ T / 2) * R * T := by
  rw [eVib_apply, vibDof_apply]
  field_simp [hT]

/-! ### 2. Inverse Energy-to-Temperature Functions -/

/-- Inverse translational energy function `e_{tr}^{-1}(E) = (2 / (3 R)) E`
(Eq. `eq-inv_etrrotvib`). -/
def eTrInv (R E : ℝ) : ℝ := (2 / (3 * R)) * E

theorem eTrInv_def (R E : ℝ) : eTrInv R E = (2 / (3 * R)) * E := by rfl

@[simp, grind =]
theorem eTrInv_apply (R E : ℝ) : eTrInv R E = (2 / (3 * R)) * E := by rfl

/-- Inverse rotational energy function `e_{rot}^{-1}(E) = (2 / (δ R)) E`
(Eq. `eq-inv_etrrotvib`). -/
def eRotInv (δ R E : ℝ) : ℝ := (2 / (δ * R)) * E

theorem eRotInv_def (δ R E : ℝ) : eRotInv δ R E = (2 / (δ * R)) * E := by rfl

@[simp, grind =]
theorem eRotInv_apply (δ R E : ℝ) : eRotInv δ R E = (2 / (δ * R)) * E := by rfl

/-- Inverse vibrational energy function `e_{vib}^{-1}(E) = T₀ / log(1 + R T₀ / E)`
(Eq. `eq-inv_etrrotvib`). -/
def eVibInv (R T₀ E : ℝ) : ℝ := T₀ / Real.log (1 + R * T₀ / E)

theorem eVibInv_def (R T₀ E : ℝ) : eVibInv R T₀ E = T₀ / Real.log (1 + R * T₀ / E) := by rfl

@[simp, grind =]
theorem eVibInv_apply (R T₀ E : ℝ) : eVibInv R T₀ E = T₀ / Real.log (1 + R * T₀ / E) := by rfl

/-- Right inverse identity `e_{tr}(e_{tr}^{-1}(E)) = E` (Eq. `eq-inv_etrrotvib`). -/
theorem eTr_eTrInv {R E : ℝ} (hR : R ≠ 0) : eTr R (eTrInv R E) = E := by
  rw [eTr_apply, eTrInv_apply]
  field_simp [hR]

/-- Left inverse identity `e_{tr}^{-1}(e_{tr}(T)) = T` (Eq. `eq-inv_etrrotvib`). -/
theorem eTrInv_eTr {R T : ℝ} (hR : R ≠ 0) : eTrInv R (eTr R T) = T := by
  rw [eTr_apply, eTrInv_apply]
  field_simp [hR]

/-- Right inverse identity `e_{rot}(e_{rot}^{-1}(E)) = E` (Eq. `eq-inv_etrrotvib`). -/
theorem eRot_eRotInv {δ R E : ℝ} (hδ : δ ≠ 0) (hR : R ≠ 0) : eRot δ R (eRotInv δ R E) = E := by
  rw [eRot_apply, eRotInv_apply]
  field_simp [hδ, hR]

/-- Left inverse identity `e_{rot}^{-1}(e_{rot}(T)) = T` (Eq. `eq-inv_etrrotvib`). -/
theorem eRotInv_eRot {δ R T : ℝ} (hδ : δ ≠ 0) (hR : R ≠ 0) : eRotInv δ R (eRot δ R T) = T := by
  rw [eRot_apply, eRotInv_apply]
  field_simp [hδ, hR]

/-- Positivity of `e_{vib}^{-1}(E)` for `E > 0`. -/
theorem eVibInv_pos {R T₀ E : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hE : 0 < E) :
    0 < eVibInv R T₀ E := by
  rw [eVibInv_apply]
  have hlog : 0 < Real.log (1 + R * T₀ / E) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  positivity

/-- Right inverse identity `e_{vib}(e_{vib}^{-1}(E)) = E` for `E > 0` (Eq. `eq-inv_etrrotvib`). -/
theorem eVib_eVibInv {R T₀ E : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hE : 0 < E) :
    eVib R T₀ (eVibInv R T₀ E) = E := by
  have h1 : 0 < 1 + R * T₀ / E := by positivity
  have hlog_pos : 0 < Real.log (1 + R * T₀ / E) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hdiv : T₀ / (T₀ / Real.log (1 + R * T₀ / E)) = Real.log (1 + R * T₀ / E) := by
    field_simp [hT₀.ne', hlog_pos.ne']
  rw [eVib_apply, eVibInv_apply, hdiv, Real.exp_log h1, add_sub_cancel_left]
  field_simp [hR.ne', hT₀.ne', hE.ne']

/-- Left inverse identity `e_{vib}^{-1}(e_{vib}(T)) = T` for `T > 0` (Eq. `eq-inv_etrrotvib`). -/
theorem eVibInv_eVib {R T₀ T : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    eVibInv R T₀ (eVib R T₀ T) = T := by
  have hexp : 1 < Real.exp (T₀ / T) := Real.one_lt_exp_iff.mpr (div_pos hT₀ hT)
  have hsub : Real.exp (T₀ / T) - 1 ≠ 0 := (sub_pos.mpr hexp).ne'
  rw [eVib_apply, eVibInv_apply]
  have harg : 1 + R * T₀ / (R * T₀ / (Real.exp (T₀ / T) - 1)) = Real.exp (T₀ / T) := by
    field_simp [hR.ne', hT₀.ne', hsub]
    ring
  rw [harg, Real.log_exp]
  field_simp [hT₀.ne', hT.ne']

/-! ### 3. Specific Heats and Vibrational Convexity -/

/-- Translational specific heat at constant volume `c_v^{tr} = (3/2) R` (Eq. `eq-cvtrrot`). -/
def cvTr (R : ℝ) : ℝ := (3 / 2) * R

theorem cvTr_def (R : ℝ) : cvTr R = (3 / 2) * R := by rfl

@[simp, grind =]
theorem cvTr_apply (R : ℝ) : cvTr R = (3 / 2) * R := by rfl

/-- Rotational specific heat at constant volume `c_v^{rot} = (δ/2) R` (Eq. `eq-cvtrrot`). -/
def cvRot (δ R : ℝ) : ℝ := (δ / 2) * R

theorem cvRot_def (δ R : ℝ) : cvRot δ R = (δ / 2) * R := by rfl

@[simp, grind =]
theorem cvRot_apply (δ R : ℝ) : cvRot δ R = (δ / 2) * R := by rfl

/-- Vibrational specific heat at constant volume
`c_v^{vib}(T) = R (T₀ / T)^2 exp(T₀ / T) / (exp(T₀ / T) - 1)^2` (Eq. `eq-icvib`). -/
def cvVib (R T₀ T : ℝ) : ℝ :=
  R * (T₀ ^ 2 / T ^ 2) * (Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 2)

theorem cvVib_def (R T₀ T : ℝ) :
    cvVib R T₀ T = R * (T₀ ^ 2 / T ^ 2) * (Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 2) := by
  rfl

@[simp, grind =]
theorem cvVib_apply (R T₀ T : ℝ) :
    cvVib R T₀ T = R * (T₀ ^ 2 / T ^ 2) * (Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 2) := by
  rfl

/-- Total specific heat at constant volume `c_v(T) = c_v^{tr} + c_v^{rot} + c_v^{vib}(T)`. -/
def cvTot (δ R T₀ T : ℝ) : ℝ := cvTr R + cvRot δ R + cvVib R T₀ T

theorem cvTot_def (δ R T₀ T : ℝ) : cvTot δ R T₀ T = cvTr R + cvRot δ R + cvVib R T₀ T := by rfl

@[simp, grind =]
theorem cvTot_apply (δ R T₀ T : ℝ) : cvTot δ R T₀ T = cvTr R + cvRot δ R + cvVib R T₀ T := by rfl

/-- Specific heat at constant pressure `c_p(T) = c_v(T) + R` (Prop. `prop:Euler`). -/
def cpTot (δ R T₀ T : ℝ) : ℝ := cvTot δ R T₀ T + R

theorem cpTot_def (δ R T₀ T : ℝ) : cpTot δ R T₀ T = cvTot δ R T₀ T + R := by rfl

@[simp, grind =]
theorem cpTot_apply (δ R T₀ T : ℝ) : cpTot δ R T₀ T = cvTot δ R T₀ T + R := by rfl

/-- Ratio of specific heats `γ(T) = c_p(T) / c_v(T)` (Prop. `prop:Euler`). -/
def adiabaticIndex (δ R T₀ T : ℝ) : ℝ := cpTot δ R T₀ T / cvTot δ R T₀ T

theorem adiabaticIndex_def (δ R T₀ T : ℝ) :
    adiabaticIndex δ R T₀ T = cpTot δ R T₀ T / cvTot δ R T₀ T := by rfl

@[simp, grind =]
theorem adiabaticIndex_apply (δ R T₀ T : ℝ) :
    adiabaticIndex δ R T₀ T = cpTot δ R T₀ T / cvTot δ R T₀ T := by rfl

/-- Positivity of `c_v^{vib}(T)` for `T > 0`. -/
theorem cvVib_pos {R T₀ T : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    0 < cvVib R T₀ T := by
  rw [cvVib_apply]
  have h1 : 0 < Real.exp (T₀ / T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT))
  positivity

/-- Positivity of `c_v(T)` for `T > 0`. -/
theorem cvTot_pos {δ R T₀ T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    0 < cvTot δ R T₀ T := by
  rw [cvTot_apply, cvTr_apply, cvRot_apply]
  have hv := cvVib_pos hR hT₀ hT
  positivity

private lemma mul_exp_half_lt_exp_sub_one {x : ℝ} (hx : 0 < x) :
    x * Real.exp (x / 2) < Real.exp x - 1 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t * Real.exp (t / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro t _
      refine ContinuousAt.continuousWithinAt ?_
      dsimp [g]
      fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hd1 : HasDerivAt (fun s ↦ Real.exp s - 1) (Real.exp t) t :=
        (Real.hasDerivAt_exp t).sub_const 1
      have hd_half : HasDerivAt (fun s ↦ s / 2) (1 / 2) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 : ℝ)⁻¹
      have hde_half : HasDerivAt (fun s ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t :=
        (Real.hasDerivAt_exp (t / 2)).comp t hd_half |> fun h ↦ h.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hd2 : HasDerivAt (fun s ↦ s * Real.exp (s / 2))
          (1 * Real.exp (t / 2) + t * (Real.exp (t / 2) * (1 / 2))) t :=
        (hasDerivAt_id t).mul hde_half
      have hdg : HasDerivAt g (Real.exp t - (1 * Real.exp (t / 2) +
          t * (Real.exp (t / 2) * (1 / 2)))) t := hd1.sub hd2
      rw [hdg.deriv]
      have he2 : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
        rw [← Real.exp_add]; ring_nf
      have hexp_gt : 1 + t / 2 < Real.exp (t / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (half_pos ht_pos).le 3
        simp [Finset.sum_range_succ] at hsum
        have hpos : 0 < (t / 2) ^ 2 / 2 := div_pos (sq_pos_of_pos (half_pos ht_pos)) zero_lt_two
        linarith
      have hexp_pos : 0 < Real.exp (t / 2) := Real.exp_pos _
      nlinarith
  have hgx : 0 < g x := by
    have := hg_mono (le_refl (0 : ℝ)) (le_of_lt hx) hx
    rwa [hg0] at this
  dsimp [g] at hgx
  linarith

private lemma sq_mul_exp_lt_exp_sub_one_sq {x : ℝ} (hx : 0 < x) :
    x ^ 2 * Real.exp x < (Real.exp x - 1) ^ 2 := by
  have h2 : 0 < Real.exp (x / 2) := Real.exp_pos _
  have h3 : x * Real.exp (x / 2) < Real.exp x - 1 := mul_exp_half_lt_exp_sub_one hx
  have hsq : (x * Real.exp (x / 2)) ^ 2 < (Real.exp x - 1) ^ 2 :=
    sq_lt_sq.mpr (by
      rw [abs_of_pos (mul_pos hx h2), abs_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))]
      exact h3)
  have hlhs : (x * Real.exp (x / 2)) ^ 2 = x ^ 2 * Real.exp x := by
    calc
      (x * Real.exp (x / 2)) ^ 2 = x ^ 2 * (Real.exp (x / 2) * Real.exp (x / 2)) := by ring
      _ = x ^ 2 * Real.exp x := by rw [← Real.exp_add]; ring_nf
  rwa [hlhs] at hsq

/-- For all `T > 0`, `c_v^{vib}(T) < R` (Section 2.2 and Appendix A, `app:evibconvex`). -/
theorem cvVib_lt_gasConst {R T₀ T : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    cvVib R T₀ T < R := by
  rw [cvVib_apply]
  have hx : 0 < T₀ / T := div_pos hT₀ hT
  have hden : 0 < (Real.exp (T₀ / T) - 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
  have hineq := sq_mul_exp_lt_exp_sub_one_sq hx
  rw [div_pow] at hineq
  have hfrac : (T₀ ^ 2 / T ^ 2) * (Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 2) < 1 := by
    rw [mul_div_assoc', div_lt_one hden]
    exact hineq
  calc
    R * (T₀ ^ 2 / T ^ 2) * (Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 2)
      = R * ((T₀ ^ 2 / T ^ 2) * (Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 2)) := by ring
    _ < R * 1 := mul_lt_mul_of_pos_left hfrac hR
    _ = R := mul_one R

/-- Derivative of `e_{vib}` with respect to `T > 0` is `c_v^{vib}(T)` (Eq. `eq-icvib`). -/
theorem hasDerivAt_eVib {R T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (eVib R T₀) (cvVib R T₀ T) T := by
  have hsub_ne : Real.exp (T₀ / T) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT))).ne'
  have hdiv : HasDerivAt (fun t ↦ T₀ / t) (-T₀ / T ^ 2) T := by
    have h1 := (hasDerivAt_inv hT.ne').const_mul T₀
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · ring
    · field_simp [hT.ne']
  have hexp0 : HasDerivAt (fun t ↦ Real.exp (T₀ / t)) (Real.exp (T₀ / T) * (-T₀ / T ^ 2)) T :=
    ((Real.hasDerivAt_exp (T₀ / T)).comp T hdiv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hexp : HasDerivAt (fun t ↦ Real.exp (T₀ / t) - 1)
      (Real.exp (T₀ / T) * (-T₀ / T ^ 2)) T := hexp0.sub_const 1
  have hquot : HasDerivAt (fun t ↦ (R * T₀) / (Real.exp (T₀ / t) - 1))
      ((0 * (Real.exp (T₀ / T) - 1) - (R * T₀) * (Real.exp (T₀ / T) * (-T₀ / T ^ 2))) /
        (Real.exp (T₀ / T) - 1) ^ 2) T :=
    (hasDerivAt_const T (R * T₀)).div hexp hsub_ne
  refine (hquot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · exact (eVib_apply R T₀ t).symm
  · rw [cvVib_apply]
    field_simp [hT.ne', hsub_ne]
    ring

private lemma exp_sub_one_lt_mul_exp_add_one {u : ℝ} (hu : 0 < u) :
    Real.exp (2 * u) - 1 < u * (Real.exp (2 * u) + 1) := by
  let g : ℝ → ℝ := fun t ↦ t * (Real.exp (2 * t) + 1) - (Real.exp (2 * t) - 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro t _
      refine ContinuousAt.continuousWithinAt ?_
      dsimp [g]
      fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hd2t : HasDerivAt (fun s ↦ 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
      have hde : HasDerivAt (fun s ↦ Real.exp (2 * s)) (Real.exp (2 * t) * (2 * 1)) t :=
        ((Real.hasDerivAt_exp (2 * t)).comp t hd2t).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hd1 : HasDerivAt (fun s ↦ s * (Real.exp (2 * s) + 1))
          (1 * (Real.exp (2 * t) + 1) + t * (Real.exp (2 * t) * (2 * 1))) t :=
        (hasDerivAt_id t).mul (hde.add_const 1)
      have hd2 : HasDerivAt (fun s ↦ Real.exp (2 * s) - 1) (Real.exp (2 * t) * (2 * 1)) t :=
        hde.sub_const 1
      have hdg : HasDerivAt g
          ((1 * (Real.exp (2 * t) + 1) + t * (Real.exp (2 * t) * (2 * 1))) -
            Real.exp (2 * t) * (2 * 1)) t := hd1.sub hd2
      rw [hdg.deriv]
      have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
      have hne : -2 * t ≠ 0 := by linarith
      have hstrict : -2 * t + 1 < Real.exp (-2 * t) := Real.add_one_lt_exp hne
      have hmul' := mul_lt_mul_of_pos_right hstrict hexp_pos
      have he0 : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
        rw [← Real.exp_add]; simp
      linarith [add_mul (-2 * t) 1 (Real.exp (2 * t))]
  have hgu : 0 < g u := by
    have := hg_mono (le_refl (0 : ℝ)) (le_of_lt hu) hu
    rwa [hg0] at this
  dsimp [g] at hgu
  linarith

/-- Derivative of `c_v^{vib}` with respect to `T > 0` (Appendix A, `app:evibconvex`). -/
theorem hasDerivAt_cvVib {R T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (cvVib R T₀)
      (R * T₀ ^ 2 / T ^ 3 * Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 3 *
        ((T₀ / T) * (Real.exp (T₀ / T) + 1) - 2 * (Real.exp (T₀ / T) - 1))) T := by
  have hsub_ne : Real.exp (T₀ / T) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT))).ne'
  have hdiv : HasDerivAt (fun t ↦ T₀ / t) (-T₀ / T ^ 2) T := by
    have h := (hasDerivAt_inv hT.ne').const_mul T₀
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · ring
    · field_simp [hT.ne']
  have h1 : HasDerivAt (fun t ↦ R * (T₀ ^ 2 / t ^ 2))
      ((0 * T ^ 2 - (R * T₀ ^ 2) * (2 * T ^ (2 - 1))) / (T ^ 2) ^ 2) T := by
    have hq := (hasDerivAt_const T (R * T₀ ^ 2)).div (hasDerivAt_pow 2 T) (pow_ne_zero 2 hT.ne')
    exact hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)
  have hexp : HasDerivAt (fun t ↦ Real.exp (T₀ / t))
      (Real.exp (T₀ / T) * (-T₀ / T ^ 2)) T :=
    ((Real.hasDerivAt_exp (T₀ / T)).comp T hdiv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsub : HasDerivAt (fun t ↦ Real.exp (T₀ / t) - 1)
      (Real.exp (T₀ / T) * (-T₀ / T ^ 2)) T := hexp.sub_const 1
  have hden : HasDerivAt (fun t ↦ (Real.exp (T₀ / t) - 1) ^ 2)
      ((Real.exp (T₀ / T) * (-T₀ / T ^ 2)) * (Real.exp (T₀ / T) - 1) +
        (Real.exp (T₀ / T) - 1) * (Real.exp (T₀ / T) * (-T₀ / T ^ 2))) T :=
    (hsub.mul hsub).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)
  have h2 : HasDerivAt (fun t ↦ Real.exp (T₀ / t) / (Real.exp (T₀ / t) - 1) ^ 2)
      ((Real.exp (T₀ / T) * (-T₀ / T ^ 2) * (Real.exp (T₀ / T) - 1) ^ 2 -
        Real.exp (T₀ / T) * ((Real.exp (T₀ / T) * (-T₀ / T ^ 2)) * (Real.exp (T₀ / T) - 1) +
          (Real.exp (T₀ / T) - 1) * (Real.exp (T₀ / T) * (-T₀ / T ^ 2)))) /
        ((Real.exp (T₀ / T) - 1) ^ 2) ^ 2) T :=
    hexp.div hden (pow_ne_zero 2 hsub_ne)
  have hprod := h1.mul h2
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · exact (cvVib_apply R T₀ t).symm
  · field_simp [hT.ne', hsub_ne]
    ring

/-- `c_v^{vib}` is strictly increasing on `(0, ∞)` (Appendix A, `app:evibconvex`). -/
theorem strictMonoOn_cvVib {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) :
    StrictMonoOn (cvVib R T₀) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_cvVib hT₀ hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    rw [(hasDerivAt_cvVib hT₀ hx_pos).deriv]
    have hpos1 : 0 < Real.exp (T₀ / x) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hx_pos))
    have hu : 0 < T₀ / (2 * x) := div_pos hT₀ (mul_pos zero_lt_two hx_pos)
    have hhyp := exp_sub_one_lt_mul_exp_add_one hu
    have h2u : 2 * (T₀ / (2 * x)) = T₀ / x := by ring
    rw [h2u] at hhyp
    have hhyp2 : 2 * (Real.exp (T₀ / x) - 1) < (T₀ / x) * (Real.exp (T₀ / x) + 1) := by
      have hmul := mul_lt_mul_of_pos_left hhyp zero_lt_two
      have hrewrite : 2 * (T₀ / (2 * x) * (Real.exp (T₀ / x) + 1)) =
          (T₀ / x) * (Real.exp (T₀ / x) + 1) := by
        field_simp [hx_pos.ne']
      linarith
    have hfac : 0 < (T₀ / x) * (Real.exp (T₀ / x) + 1) - 2 * (Real.exp (T₀ / x) - 1) :=
      sub_pos.mpr hhyp2
    have hpref : 0 < R * T₀ ^ 2 / x ^ 3 * Real.exp (T₀ / x) / (Real.exp (T₀ / x) - 1) ^ 3 :=
      div_pos (mul_pos (div_pos (mul_pos hR (sq_pos_of_pos hT₀)) (pow_pos hx_pos 3))
        (Real.exp_pos _)) (pow_pos hpos1 3)
    exact mul_pos hpref hfac

/-- `e_{vib}` is strictly convex on `(0, ∞)` (Appendix A, `app:evibconvex`). -/
theorem strictConvexOn_eVib {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) :
    StrictConvexOn ℝ (Ioi 0) (eVib R T₀) := by
  have hf : ContinuousOn (eVib R T₀) (Ioi 0) := fun x hx ↦
    (hasDerivAt_eVib hT₀ hx).continuousAt.continuousWithinAt
  have hderiv : StrictMonoOn (deriv (eVib R T₀)) (interior (Ioi 0)) := by
    rw [interior_Ioi]
    have heq : EqOn (deriv (eVib R T₀)) (cvVib R T₀) (Ioi 0) := fun x hx ↦
      (hasDerivAt_eVib hT₀ hx).deriv
    exact (strictMonoOn_cvVib hR hT₀).congr heq.symm
  exact hderiv.strictConvexOn_of_deriv (convex_Ioi 0) hf

/-- Secant slope monotonicity for `c_v^{vib}` from convexity of `e_{vib}`
(Appendix A, `app:evibconvex`, lines 1591–1601): if `0 < T_{tr} ≤ T_{vib}^{rel} < T_{vib}` and
`c_v^{vib}(T_1) = (e_{vib}(T_{vib}) - e_{vib}(T_{tr})) / (T_{vib} - T_{tr})`,
`c_v^{vib}(T_2) = (e_{vib}(T_{vib}) - e_{vib}(T_{vib}^{rel})) / (T_{vib} - T_{vib}^{rel})`,
then `c_v^{vib}(T_1) ≤ c_v^{vib}(T_2)`. -/
theorem cvVib_secant_mono {R T₀ Ttr TvibRel Tvib T₁ T₂ : ℝ}
    (hR : 0 < R) (hT₀ : 0 < T₀) (hTtr : 0 < Ttr)
    (h1 : Ttr ≤ TvibRel) (h2 : TvibRel < Tvib)
    (hT₁ : cvVib R T₀ T₁ = (eVib R T₀ Tvib - eVib R T₀ Ttr) / (Tvib - Ttr))
    (hT₂ : cvVib R T₀ T₂ = (eVib R T₀ Tvib - eVib R T₀ TvibRel) / (Tvib - TvibRel)) :
    cvVib R T₀ T₁ ≤ cvVib R T₀ T₂ := by
  rw [hT₁, hT₂]
  rcases eq_or_lt_of_le h1 with rfl | h1_lt
  · exact le_rfl
  · have hconv := (strictConvexOn_eVib hR hT₀).convexOn
    have hTvib : Tvib ∈ Ioi (0 : ℝ) := lt_trans (lt_trans hTtr h1_lt) h2
    exact hconv.secant_mono_aux3 hTtr hTvib h1_lt h2

/-- Total equilibrium energy `eTot` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_eTot {δ R T₀ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) :
    StrictMonoOn (eTot δ R T₀) (Ioi 0) := by
  have heVib_mono : StrictMonoOn (eVib R T₀) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro x hx; exact (hasDerivAt_eVib hT₀ hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioi] at hx
      rw [(hasDerivAt_eVib hT₀ hx).deriv]; exact cvVib_pos hR hT₀ hx
  intro a ha b hb hab
  simp only [eTot_apply, eTr_apply, eRot_apply]
  have h1 : (3 / 2) * R * a < (3 / 2) * R * b := mul_lt_mul_of_pos_left hab (by positivity)
  have h2 : (δ / 2) * R * a < (δ / 2) * R * b := mul_lt_mul_of_pos_left hab (by positivity)
  have h3 : eVib R T₀ a < eVib R T₀ b := heVib_mono ha hb hab
  linarith

/-- Existence and uniqueness of equilibrium temperature `T_{eq} > 0` solving `e(T_{eq}) = E` for
any `E > 0` (Eq. `eq-inv_e`). -/
theorem existsUnique_eTot_eq {δ R T₀ E : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hE : 0 < E) :
    ∃! T : ℝ, 0 < T ∧ eTot δ R T₀ T = E := by
  have hcont : ContinuousOn (eTot δ R T₀) (Ioi 0) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hfun : eTot δ R T₀ = fun s ↦ (3 / 2) * R * s + (δ / 2) * R * s + eVib R T₀ s := by
      ext s; simp [eTot_apply]
    rw [hfun]
    exact ((continuousAt_id.const_mul _).add (continuousAt_id.const_mul _)).add
      (hasDerivAt_eVib hT₀ ht).continuousAt
  let T₁ := min 1 (E / ((3 + δ) * R))
  have hT₁_pos : 0 < T₁ := lt_min zero_lt_one (by positivity)
  have hT₁_le : eTot δ R T₀ T₁ ≤ E := by
    have hev : eVib R T₀ T₁ ≤ R * T₁ := by
      have hexp : 1 + T₀ / T₁ ≤ Real.exp (T₀ / T₁) := by
        linarith [Real.add_one_le_exp (T₀ / T₁)]
      have hsub : T₀ / T₁ ≤ Real.exp (T₀ / T₁) - 1 := by linarith
      rw [eVib_apply, div_le_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT₁_pos)))]
      calc
        R * T₀ = (R * T₁) * (T₀ / T₁) := by field_simp [hT₁_pos.ne']
        _ ≤ (R * T₁) * (Real.exp (T₀ / T₁) - 1) := mul_le_mul_of_nonneg_left hsub (by positivity)
    calc
      eTot δ R T₀ T₁ = (3 / 2) * R * T₁ + (δ / 2) * R * T₁ + eVib R T₀ T₁ := by
        simp [eTot_apply]
      _ ≤ (3 / 2) * R * T₁ + (δ / 2) * R * T₁ + R * T₁ := by linarith
      _ = ((5 + δ) / 2) * R * T₁ := by ring
      _ ≤ ((3 + δ) * R) * T₁ := by
        have : ((5 + δ) / 2) * R ≤ (3 + δ) * R := by nlinarith
        exact mul_le_mul_of_nonneg_right this hT₁_pos.le
      _ ≤ ((3 + δ) * R) * (E / ((3 + δ) * R)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = E := mul_div_cancel₀ E (by positivity)
  let T₂ := max 1 (2 * E / ((3 + δ) * R))
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT₂_ge : E ≤ eTot δ R T₀ T₂ := by
    have hev_pos : 0 < eVib R T₀ T₂ := eVib_pos hR hT₀ hT₂_pos
    calc
      E = ((3 + δ) * R) * (2 * E / ((3 + δ) * R)) / 2 := by
        field_simp [hR.ne', (by linarith : 3 + δ ≠ 0)]
      _ ≤ ((3 + δ) * R) * T₂ / 2 := by
        have := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (2 * E / ((3 + δ) * R)))
          (show 0 ≤ (3 + δ) * R by positivity)
        linarith
      _ = (3 / 2) * R * T₂ + (δ / 2) * R * T₂ := by ring
      _ ≤ eTot δ R T₀ T₂ := by simp only [eTot_apply, eTr_apply, eRot_apply]; linarith
  have hle12 : T₁ ≤ T₂ := le_trans (min_le_left _ _) (le_max_left _ _)
  obtain ⟨T, hTmem, hTeq⟩ := intermediate_value_Icc hle12
    (hcont.mono (Icc_subset_Ioi_iff hle12 |>.mpr hT₁_pos)) ⟨hT₁_le, hT₂_ge⟩
  have hTpos : 0 < T := lt_of_lt_of_le hT₁_pos hTmem.1
  refine ⟨T, ⟨hTpos, hTeq⟩, ?_⟩
  intro T' ⟨hT'pos, hT'eq⟩
  exact (strictMonoOn_eTot hδ hR hT₀).injOn hT'pos hTpos (hT'eq.trans hTeq.symm)

/-- Inverse total energy function `e^{-1}(E)` defined for `E > 0` as the unique `T > 0` with
`e(T) = E` (Eq. `eq-inv_e`). -/
def eTotInv (δ R T₀ E : ℝ) : ℝ :=
  if h : 0 < δ ∧ 0 < R ∧ 0 < T₀ ∧ 0 < E then
    Classical.choose (existsUnique_eTot_eq h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Positivity of `e^{-1}(E)` for `E > 0`. -/
theorem eTotInv_pos {δ R T₀ E : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hE : 0 < E) :
    0 < eTotInv δ R T₀ E := by
  have h : 0 < δ ∧ 0 < R ∧ 0 < T₀ ∧ 0 < E := ⟨hδ, hR, hT₀, hE⟩
  have heq : eTotInv δ R T₀ E = Classical.choose (existsUnique_eTot_eq hδ hR hT₀ hE) := by
    unfold eTotInv
    split_ifs
    rfl
  rw [heq]
  exact (Classical.choose_spec (existsUnique_eTot_eq hδ hR hT₀ hE)).1.1

/-- Right inverse identity `e(e^{-1}(E)) = E` for `E > 0` (Eq. `eq-inv_e`). -/
theorem eTot_eTotInv {δ R T₀ E : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hE : 0 < E) :
    eTot δ R T₀ (eTotInv δ R T₀ E) = E := by
  have h : 0 < δ ∧ 0 < R ∧ 0 < T₀ ∧ 0 < E := ⟨hδ, hR, hT₀, hE⟩
  have heq : eTotInv δ R T₀ E = Classical.choose (existsUnique_eTot_eq hδ hR hT₀ hE) := by
    unfold eTotInv
    split_ifs
    rfl
  rw [heq]
  exact (Classical.choose_spec (existsUnique_eTot_eq hδ hR hT₀ hE)).1.2

/-- Left inverse identity `e^{-1}(e(T)) = T` for `T > 0` (Eq. `eq-inv_e`). -/
theorem eTotInv_eTot {δ R T₀ T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hT : 0 < T) :
    eTotInv δ R T₀ (eTot δ R T₀ T) = T := by
  have hE : 0 < eTot δ R T₀ T := eTot_pos hδ hR hT₀ hT
  have h : 0 < δ ∧ 0 < R ∧ 0 < T₀ ∧ 0 < eTot δ R T₀ T := ⟨hδ, hR, hT₀, hE⟩
  have heq : eTotInv δ R T₀ (eTot δ R T₀ T) =
      Classical.choose (existsUnique_eTot_eq hδ hR hT₀ hE) := by
    unfold eTotInv
    split_ifs
    rfl
  rw [heq]
  exact ((Classical.choose_spec (existsUnique_eTot_eq hδ hR hT₀ hE)).2 T ⟨hT, rfl⟩).symm

/-! ### 4. Specific Entropies at Constant Density -/

/-- Translational specific entropy `s_{tr}(E) = (3/2) R log E` (Eq. `eq-entropies`). -/
def sTr (R E : ℝ) : ℝ := (3 / 2) * R * Real.log E

theorem sTr_def (R E : ℝ) : sTr R E = (3 / 2) * R * Real.log E := by rfl

@[simp, grind =]
theorem sTr_apply (R E : ℝ) : sTr R E = (3 / 2) * R * Real.log E := by rfl

/-- Rotational specific entropy `s_{rot}(E) = (δ/2) R log E` (Eq. `eq-entropies`). -/
def sRot (δ R E : ℝ) : ℝ := (δ / 2) * R * Real.log E

theorem sRot_def (δ R E : ℝ) : sRot δ R E = (δ / 2) * R * Real.log E := by rfl

@[simp, grind =]
theorem sRot_apply (δ R E : ℝ) : sRot δ R E = (δ / 2) * R * Real.log E := by rfl

/-- Vibrational specific entropy
`s_{vib}(E) = R (log(1 + E / (R T₀)) + (E / (R T₀)) log(1 + R T₀ / E))` (Eq. `eq-entropies`). -/
def sVib (R T₀ E : ℝ) : ℝ :=
  R * (Real.log (1 + E / (R * T₀)) + (E / (R * T₀)) * Real.log (1 + R * T₀ / E))

theorem sVib_def (R T₀ E : ℝ) :
    sVib R T₀ E = R * (Real.log (1 + E / (R * T₀)) + (E / (R * T₀)) * Real.log (1 + R * T₀ / E)) :=
  by rfl

@[simp, grind =]
theorem sVib_apply (R T₀ E : ℝ) :
    sVib R T₀ E = R * (Real.log (1 + E / (R * T₀)) + (E / (R * T₀)) * Real.log (1 + R * T₀ / E)) :=
  by rfl

/-- Total specific entropy at constant density `𝒮(E₁, E₂, E₃) = s_{tr}(E₁) + s_{rot}(E₂) +
s_{vib}(E₃)` (Eq. `eq-S`). -/
def totalEntropyConstDensity (δ R T₀ E₁ E₂ E₃ : ℝ) : ℝ :=
  sTr R E₁ + sRot δ R E₂ + sVib R T₀ E₃

theorem totalEntropyConstDensity_def (δ R T₀ E₁ E₂ E₃ : ℝ) :
    totalEntropyConstDensity δ R T₀ E₁ E₂ E₃ = sTr R E₁ + sRot δ R E₂ + sVib R T₀ E₃ := by rfl

@[simp, grind =]
theorem totalEntropyConstDensity_apply (δ R T₀ E₁ E₂ E₃ : ℝ) :
    totalEntropyConstDensity δ R T₀ E₁ E₂ E₃ = sTr R E₁ + sRot δ R E₂ + sVib R T₀ E₃ := by rfl

/-- Derivative `ds_{tr}(E)/dE = 1 / e_{tr}^{-1}(E)` for `E > 0` (Section 2.2). -/
theorem hasDerivAt_sTr {R E : ℝ} (hR : R ≠ 0) (hE : 0 < E) :
    HasDerivAt (sTr R) (1 / eTrInv R E) E := by
  have hd := (Real.hasDerivAt_log hE.ne').const_mul ((3 / 2) * R)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · exact (sTr_apply R x).symm
  · rw [eTrInv_apply]
    field_simp [hR, hE.ne']

/-- Derivative `ds_{rot}(E)/dE = 1 / e_{rot}^{-1}(E)` for `E > 0` (Section 2.2). -/
theorem hasDerivAt_sRot {δ R E : ℝ} (hδ : δ ≠ 0) (hR : R ≠ 0) (hE : 0 < E) :
    HasDerivAt (sRot δ R) (1 / eRotInv δ R E) E := by
  have hd := (Real.hasDerivAt_log hE.ne').const_mul ((δ / 2) * R)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · exact (sRot_apply δ R x).symm
  · rw [eRotInv_apply]
    field_simp [hδ, hR, hE.ne']

/-- Derivative `ds_{vib}(E)/dE = 1 / e_{vib}^{-1}(E)` for `E > 0` (Section 2.2). -/
theorem hasDerivAt_sVib {R T₀ E : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) (hE : 0 < E) :
    HasDerivAt (sVib R T₀) (1 / eVibInv R T₀ E) E := by
  have hc : 0 < R * T₀ := mul_pos hR hT₀
  have h1 : 0 < 1 + E / (R * T₀) := by positivity
  have h2 : 0 < 1 + R * T₀ / E := by positivity
  have hd_lin : HasDerivAt (fun x ↦ x / (R * T₀)) (1 * (R * T₀)⁻¹) E :=
    ((hasDerivAt_id E).mul_const (R * T₀)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)
  have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x / (R * T₀)))
      ((1 * (R * T₀)⁻¹) / (1 + E / (R * T₀))) E :=
    (hd_lin.const_add 1).log h1.ne'
  have hd2 : HasDerivAt (fun x ↦ Real.log (1 + R * T₀ / x))
      (((R * T₀) * -(E ^ 2)⁻¹) / (1 + R * T₀ / E)) E := by
    have hlin : HasDerivAt (fun x ↦ 1 + R * T₀ / x) ((R * T₀) * -(E ^ 2)⁻¹) E :=
      (((hasDerivAt_inv hE.ne').const_mul (R * T₀)).const_add 1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ring)
    exact hlin.log h2.ne'
  have hd_prod := hd_lin.mul hd2
  have htot := (hd1.add hd_prod).const_mul R
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · exact (sVib_apply R T₀ x).symm
  · rw [eVibInv_apply]
    field_simp [hR.ne', hT₀.ne', hE.ne', (by positivity : R * T₀ + E ≠ 0),
      (by positivity : E + R * T₀ ≠ 0)]
    ring

/-- `s_{tr}` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_sTr {R : ℝ} (hR : 0 < R) : StrictConcaveOn ℝ (Ioi 0) (sTr R) := by
  have hf : ContinuousOn (sTr R) (Ioi 0) := fun x hx ↦
    (hasDerivAt_sTr hR.ne' hx).continuousAt.continuousWithinAt
  have hderiv : StrictAntiOn (deriv (sTr R)) (interior (Ioi 0)) := by
    rw [interior_Ioi]
    have heq : EqOn (deriv (sTr R)) (fun E ↦ (3 / 2) * R / E) (Ioi 0) := by
      intro x hx
      have hx_pos : 0 < x := hx
      rw [(hasDerivAt_sTr hR.ne' hx_pos).deriv, eTrInv_apply]
      field_simp [hR.ne', hx_pos.ne']
    refine StrictAntiOn.congr ?_ heq.symm
    intro a ha b _ hab
    have ha_pos : 0 < a := ha
    exact div_lt_div_of_pos_left (by positivity) ha_pos hab
  exact hderiv.strictConcaveOn_of_deriv (convex_Ioi 0) hf

/-- `s_{rot}` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_sRot {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    StrictConcaveOn ℝ (Ioi 0) (sRot δ R) := by
  have hf : ContinuousOn (sRot δ R) (Ioi 0) := fun x hx ↦
    (hasDerivAt_sRot hδ.ne' hR.ne' hx).continuousAt.continuousWithinAt
  have hderiv : StrictAntiOn (deriv (sRot δ R)) (interior (Ioi 0)) := by
    rw [interior_Ioi]
    have heq : EqOn (deriv (sRot δ R)) (fun E ↦ (δ / 2) * R / E) (Ioi 0) := by
      intro x hx
      have hx_pos : 0 < x := hx
      rw [(hasDerivAt_sRot hδ.ne' hR.ne' hx_pos).deriv, eRotInv_apply]
      field_simp [hδ.ne', hR.ne', hx_pos.ne']
    refine StrictAntiOn.congr ?_ heq.symm
    intro a ha b _ hab
    have ha_pos : 0 < a := ha
    exact div_lt_div_of_pos_left (by positivity) ha_pos hab
  exact hderiv.strictConcaveOn_of_deriv (convex_Ioi 0) hf

/-- `s_{vib}` is strictly concave on `(0, ∞)` (Step 1 of `prop:theoH`). -/
theorem strictConcaveOn_sVib {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) :
    StrictConcaveOn ℝ (Ioi 0) (sVib R T₀) := by
  have hf : ContinuousOn (sVib R T₀) (Ioi 0) := fun x hx ↦
    (hasDerivAt_sVib hR hT₀ hx).continuousAt.continuousWithinAt
  have hderiv : StrictAntiOn (deriv (sVib R T₀)) (interior (Ioi 0)) := by
    rw [interior_Ioi]
    have heq : EqOn (deriv (sVib R T₀)) (fun E ↦ Real.log (1 + R * T₀ / E) / T₀) (Ioi 0) := by
      intro x hx
      rw [(hasDerivAt_sVib hR hT₀ hx).deriv, eVibInv_apply]
      field_simp [hT₀.ne']
    refine StrictAntiOn.congr ?_ heq.symm
    intro a ha b hb hab
    have ha_pos : 0 < a := ha
    have hb_pos : 0 < b := hb
    have hb' : 0 < 1 + R * T₀ / b := add_pos zero_lt_one (div_pos (mul_pos hR hT₀) hb_pos)
    have hfrac : R * T₀ / b < R * T₀ / a := div_lt_div_of_pos_left (mul_pos hR hT₀) ha_pos hab
    exact div_lt_div_of_pos_right (Real.log_lt_log hb' (by linarith)) hT₀
  exact hderiv.strictConcaveOn_of_deriv (convex_Ioi 0) hf

end Papers.arxiv_2202_10906
