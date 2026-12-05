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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Well-Posedness, Determinant Inequality, and Hierarchy of Conditions

Formalizes Sections 4.2 (`subsec:def_model`), 4.4 (hierarchy of conditions), and Appendix B
(`subsec:ineqthetapi`) of Mathiaud, Mieussens, and Pfeiffer (`arXiv:2202.10906v1`):

1. **Positivity of relaxation energies and positive definiteness of `Pi`**
   (`prop:pos_ener`, `eq-erelpositive`, `pipositive`, `condpi`):
   `RelaxationEnergyPosCond`, `relaxationEnergies_pos`, `relaxationTemps_pos`,
   `RelaxationTensorPosCond`, and `relaxationTensorPi_posDef`.
2. **Appendix B determinant inequality** (`subsec:ineqthetapi`, `ineqthetapi`,
   `eq-inegthetapi`): `det_tempTensor_div_det_relaxationTensorPi_le`.
3. **Hierarchy of admissibility conditions** (Section 4.4, lines 1066–1088):
   `relaxationTensorPosCond_implies_energy_bound` and
   `entropyRateCond_implies_relaxationBounds`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , , ,
  ,  (lines 627–719, 1064–1089,
  1604–1665).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2202_10906

/-! ### 1. Positivity of Relaxation Energies and Positive Definiteness of `Pi` (Section 4.2) -/

/-- Sufficient conditions ensuring positivity of the translational, rotational, and vibrational
relaxation energies (Eq. `eq-erelpositive`). -/
def RelaxationEnergyPosCond (δ R T₀ τ Zrot Zvib τc Ttr : ℝ) : Prop :=
  (τ / (Zrot * τc) < 1) ∧ (τ / (Zvib * τc) < 1) ∧
    ((τ / (Zrot * τc)) * (cvRot δ R / cvTr R) +
      (τ / (Zvib * τc)) * (cvVib R T₀ Ttr / cvTr R) < 1)

theorem RelaxationEnergyPosCond_def (δ R T₀ τ Zrot Zvib τc Ttr : ℝ) :
    RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr ↔
      (τ / (Zrot * τc) < 1) ∧ (τ / (Zvib * τc) < 1) ∧
        ((τ / (Zrot * τc)) * (cvRot δ R / cvTr R) +
          (τ / (Zvib * τc)) * (cvVib R T₀ Ttr / cvTr R) < 1) := by
  rfl

@[simp, grind =]
theorem RelaxationEnergyPosCond_apply (δ R T₀ τ Zrot Zvib τc Ttr : ℝ) :
    RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr =
      ((τ / (Zrot * τc) < 1) ∧ (τ / (Zvib * τc) < 1) ∧
        ((τ / (Zrot * τc)) * (cvRot δ R / cvTr R) +
          (τ / (Zvib * τc)) * (cvVib R T₀ Ttr / cvTr R) < 1)) := by
  rfl

/-- Mean-value theorem representation `e_{vib}(T_{tr}) - e_{vib}(T_{vib}) = c_v^{vib}(T_1)
(T_{tr} - T_{vib})` for an intermediate temperature `T_1` between `T_{tr}` and `T_{vib}`
(Eq. `eq-cond1`). -/
private lemma exists_eVib_sub_eq_cvVib_mul {R T₀ Ttr Tvib : ℝ}
    (hT₀ : 0 < T₀) (hTtr : 0 < Ttr) (hTvib : 0 < Tvib) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ min Ttr Tvib ≤ T₁ ∧ T₁ ≤ max Ttr Tvib ∧
      eVib R T₀ Ttr - eVib R T₀ Tvib = cvVib R T₀ T₁ * (Ttr - Tvib) := by
  rcases lt_trichotomy Tvib Ttr with hlt | heq | hgt
  · have hcont : ContinuousOn (eVib R T₀) (Icc Tvib Ttr) := fun x hx ↦
      (hasDerivAt_eVib hT₀ (lt_of_lt_of_le hTvib hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo Tvib Ttr, HasDerivAt (eVib R T₀) (cvVib R T₀ x) x := fun x hx ↦
      hasDerivAt_eVib hT₀ (lt_trans hTvib hx.1)
    obtain ⟨T₁, hT₁mem, hslope⟩ := exists_hasDerivAt_eq_slope (eVib R T₀) (cvVib R T₀) hlt
      hcont hderiv
    refine ⟨T₁, lt_trans hTvib hT₁mem.1, ?_, ?_, ?_⟩
    · exact le_trans (min_le_right _ _) hT₁mem.1.le
    · exact le_trans hT₁mem.2.le (le_max_left _ _)
    · have hne : Ttr - Tvib ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope, div_mul_cancel₀ _ hne]
  · exact ⟨Ttr, hTtr, by simp [heq], by simp [heq], by rw [heq]; ring⟩
  · have hcont : ContinuousOn (eVib R T₀) (Icc Ttr Tvib) := fun x hx ↦
      (hasDerivAt_eVib hT₀ (lt_of_lt_of_le hTtr hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo Ttr Tvib, HasDerivAt (eVib R T₀) (cvVib R T₀ x) x := fun x hx ↦
      hasDerivAt_eVib hT₀ (lt_trans hTtr hx.1)
    obtain ⟨T₁, hT₁mem, hslope⟩ := exists_hasDerivAt_eq_slope (eVib R T₀) (cvVib R T₀) hgt
      hcont hderiv
    refine ⟨T₁, lt_trans hTtr hT₁mem.1, ?_, ?_, ?_⟩
    · exact le_trans (min_le_left _ _) hT₁mem.1.le
    · exact le_trans hT₁mem.2.le (le_max_right _ _)
    · have hne : Tvib - Ttr ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have hmul : cvVib R T₀ T₁ * (Tvib - Ttr) = eVib R T₀ Tvib - eVib R T₀ Ttr := by
        rw [hslope, div_mul_cancel₀ _ hne]
      linarith

/-- Unified MVT four-case positivity inequality shared by `prop:pos_ener` (`C = 1`) and
`pipositive` (`C = (3 / Pr) * (Pr - 2 / 3)`). -/
private lemma weighted_temp_comb_pos {δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib C : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hC : (τ / (Zrot * τc)) * (cvRot δ R / cvTr R) +
      (τ / (Zvib * τc)) * (cvVib R T₀ Ttr / cvTr R) < C) :
    0 < C * Ttr - (τ / (Zrot * τc)) * (cvRot δ R / cvTr R) * (Ttr - Trot) -
      (τ / (Zvib * τc)) * ((eVib R T₀ Ttr - eVib R T₀ Tvib) / cvTr R) := by
  obtain ⟨T₁, hT₁_pos, _, hT₁_le_max, hMVT⟩ := exists_eVib_sub_eq_cvVib_mul hT₀ hTtr hTvib
  set θrot := τ / (Zrot * τc)
  set θvib := τ / (Zvib * τc)
  set a := θrot * (cvRot δ R / cvTr R)
  set b := θvib * (cvVib R T₀ T₁ / cvTr R)
  set bTr := θvib * (cvVib R T₀ Ttr / cvTr R)
  have hcvTr_pos : 0 < cvTr R := by rw [cvTr_apply]; positivity
  have hcvRot_pos : 0 < cvRot δ R := by rw [cvRot_apply]; positivity
  have hcvVib₁_pos : 0 < cvVib R T₀ T₁ := cvVib_pos hR hT₀ hT₁_pos
  have hcvVibTr_pos : 0 < cvVib R T₀ Ttr := cvVib_pos hR hT₀ hTtr
  have hθrot_nn : 0 ≤ θrot := by positivity
  have hθvib_nn : 0 ≤ θvib := by positivity
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have hbTr_nn : 0 ≤ bTr := by positivity
  have hC_pos : 0 < C := lt_of_le_of_lt (add_nonneg ha_nn hbTr_nn) hC
  have hrewrite :
      C * Ttr - θrot * (cvRot δ R / cvTr R) * (Ttr - Trot) -
        θvib * ((eVib R T₀ Ttr - eVib R T₀ Tvib) / cvTr R) =
      C * Ttr - a * (Ttr - Trot) - b * (Ttr - Tvib) := by
    rw [hMVT]
    dsimp [a, b]
    ring
  rw [hrewrite]
  have hb_le_bTr_of_le : Tvib ≤ Ttr → b ≤ bTr := by
    intro hle
    have hT₁_le : T₁ ≤ Ttr := le_trans hT₁_le_max (max_eq_left hle).le
    have hcv_le : cvVib R T₀ T₁ ≤ cvVib R T₀ Ttr :=
      (strictMonoOn_cvVib hR hT₀).monotoneOn hT₁_pos hTtr hT₁_le
    dsimp [b, bTr]
    gcongr
  rcases le_or_gt 0 (Ttr - Trot) with hrot_sign | hrot_sign <;>
    rcases le_or_gt 0 (Ttr - Tvib) with hvib_sign | hvib_sign
  · have hb_le : b ≤ bTr := hb_le_bTr_of_le (by linarith)
    have hab_lt : a + b < C := by linarith
    have hid : C * Ttr - a * (Ttr - Trot) - b * (Ttr - Tvib) =
        (C - a - b) * Ttr + a * Trot + b * Tvib := by ring
    rw [hid]
    have h1 : 0 < (C - a - b) * Ttr := mul_pos (by linarith) hTtr
    have h2 : 0 ≤ a * Trot := mul_nonneg ha_nn hTrot.le
    have h3 : 0 ≤ b * Tvib := mul_nonneg hb_nn hTvib.le
    linarith
  · have ha_lt : a < C := by linarith
    have hid : C * Ttr - a * (Ttr - Trot) - b * (Ttr - Tvib) =
        (C - a) * Ttr + a * Trot + b * (Tvib - Ttr) := by ring
    rw [hid]
    have h1 : 0 < (C - a) * Ttr := mul_pos (by linarith) hTtr
    have h2 : 0 ≤ a * Trot := mul_nonneg ha_nn hTrot.le
    have h3 : 0 ≤ b * (Tvib - Ttr) := mul_nonneg hb_nn (by linarith)
    linarith
  · have hb_le : b ≤ bTr := hb_le_bTr_of_le (by linarith)
    have hb_lt : b < C := by linarith
    have hid : C * Ttr - a * (Ttr - Trot) - b * (Ttr - Tvib) =
        (C - b) * Ttr + b * Tvib + a * (Trot - Ttr) := by ring
    rw [hid]
    have h1 : 0 < (C - b) * Ttr := mul_pos (by linarith) hTtr
    have h2 : 0 ≤ b * Tvib := mul_nonneg hb_nn hTvib.le
    have h3 : 0 ≤ a * (Trot - Ttr) := mul_nonneg ha_nn (by linarith)
    linarith
  · have h1 : 0 < C * Ttr := mul_pos hC_pos hTtr
    have h2 : a * (Ttr - Trot) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_nn hrot_sign.le
    have h3 : b * (Ttr - Tvib) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb_nn hvib_sign.le
    linarith

/-- Positivity of the rotational, vibrational, and translational relaxation energies under
condition `eq-erelpositive` (Proposition `prop:pos_ener`). -/
theorem relaxationEnergies_pos {δ R T₀ Ttr Trot Tvib τ Zrot Zvib τc : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hcond : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr) :
    0 < relaxationEnergyRot δ R τ Zrot τc Ttr Trot ∧
      0 < relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib ∧
      0 < relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib := by
  obtain ⟨hrot_lt, hvib_lt, hsum_lt⟩ := hcond
  have hθrot_nn : 0 ≤ τ / (Zrot * τc) := by positivity
  have hθvib_nn : 0 ≤ τ / (Zvib * τc) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [relaxationEnergyRot_apply]
    have hcomb : eRot δ R Trot + (τ / (Zrot * τc)) * (eRot δ R Ttr - eRot δ R Trot) =
        (τ / (Zrot * τc)) * eRot δ R Ttr + (1 - τ / (Zrot * τc)) * eRot δ R Trot := by ring
    rw [hcomb]
    have h1 : 0 ≤ (τ / (Zrot * τc)) * eRot δ R Ttr :=
      mul_nonneg hθrot_nn (eRot_pos hδ hR hTtr).le
    have h2 : 0 < (1 - τ / (Zrot * τc)) * eRot δ R Trot :=
      mul_pos (sub_pos.mpr hrot_lt) (eRot_pos hδ hR hTrot)
    linarith
  · rw [relaxationEnergyVib_apply]
    have hcomb : eVib R T₀ Tvib + (τ / (Zvib * τc)) * (eVib R T₀ Ttr - eVib R T₀ Tvib) =
        (τ / (Zvib * τc)) * eVib R T₀ Ttr + (1 - τ / (Zvib * τc)) * eVib R T₀ Tvib := by ring
    rw [hcomb]
    have h1 : 0 ≤ (τ / (Zvib * τc)) * eVib R T₀ Ttr :=
      mul_nonneg hθvib_nn (eVib_pos hR hT₀ hTtr).le
    have h2 : 0 < (1 - τ / (Zvib * τc)) * eVib R T₀ Tvib :=
      mul_pos (sub_pos.mpr hvib_lt) (eVib_pos hR hT₀ hTvib)
    linarith
  · have hcomb := weighted_temp_comb_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hsum_lt
    have hcvTr_pos : 0 < cvTr R := by rw [cvTr_apply]; positivity
    have hid : relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib =
        cvTr R * (1 * Ttr - (τ / (Zrot * τc)) * (cvRot δ R / cvTr R) * (Ttr - Trot) -
          (τ / (Zvib * τc)) * ((eVib R T₀ Ttr - eVib R T₀ Tvib) / cvTr R)) := by
      rw [relaxationEnergyTr_apply, eTr_apply, eRot_apply, eRot_apply, cvTr_apply, cvRot_apply]
      field_simp [hR.ne']
    rw [hid]
    exact mul_pos hcvTr_pos hcomb

/-- Positivity of the rotational, vibrational, and translational relaxation temperatures under
condition `eq-erelpositive` (Corollary of Proposition `prop:pos_ener`). -/
theorem relaxationTemps_pos {δ R T₀ Ttr Trot Tvib τ Zrot Zvib τc : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hcond : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr) :
    0 < relaxationTempRot δ R τ Zrot τc Ttr Trot ∧
      0 < relaxationTempVib R T₀ τ Zvib τc Ttr Tvib ∧
      0 < relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib := by
  obtain ⟨hErot, hEvib, hEtr⟩ :=
    relaxationEnergies_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hcond
  refine ⟨?_, ?_, ?_⟩
  · rw [relaxationTempRot_apply, eRotInv_apply]
    positivity
  · rw [relaxationTempVib_apply]
    exact eVibInv_pos hR hT₀ hEvib
  · rw [relaxationTempTr_apply, eTrInv_apply]
    positivity

/-- Sufficient condition ensuring positive definiteness of the relaxation tensor `Pi`
(Eq. `condpi`). -/
def RelaxationTensorPosCond (δ R T₀ Pr τ Zrot Zvib τc Ttr : ℝ) : Prop :=
  (τ / (Zrot * τc)) * (cvRot δ R / cvTr R) +
    (τ / (Zvib * τc)) * (cvVib R T₀ Ttr / cvTr R) < (3 / Pr) * (Pr - 2 / 3)

theorem RelaxationTensorPosCond_def (δ R T₀ Pr τ Zrot Zvib τc Ttr : ℝ) :
    RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr ↔
      (τ / (Zrot * τc)) * (cvRot δ R / cvTr R) +
        (τ / (Zvib * τc)) * (cvVib R T₀ Ttr / cvTr R) < (3 / Pr) * (Pr - 2 / 3) := by
  rfl

@[simp, grind =]
theorem RelaxationTensorPosCond_apply (δ R T₀ Pr τ Zrot Zvib τc Ttr : ℝ) :
    RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr =
      ((τ / (Zrot * τc)) * (cvRot δ R / cvTr R) +
        (τ / (Zvib * τc)) * (cvVib R T₀ Ttr / cvTr R) < (3 / Pr) * (Pr - 2 / 3)) := by
  rfl

/-- Lower-bound positivity `0 < R T_{tr}^{rel} + ((Pr - 1) / Pr) (2 R T_{tr})` deduced from
`RelaxationTensorPosCond` (Eqs. `eq-minlambdaiPi` and `eq-cond2`). -/
private lemma relaxationTensorPi_minEig_lower_pos
    {δ R T₀ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr) :
    0 < R * relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib +
      ((Pr - 1) / Pr) * (2 * R * Ttr) := by
  have hPr_pos : 0 < Pr := by linarith [hPr.1]
  have hcomb := weighted_temp_comb_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hpi
  have hid :
      R * relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib +
        ((Pr - 1) / Pr) * (2 * R * Ttr) =
      R * (((3 / Pr) * (Pr - 2 / 3)) * Ttr -
        (τ / (Zrot * τc)) * (cvRot δ R / cvTr R) * (Ttr - Trot) -
        (τ / (Zvib * τc)) * ((eVib R T₀ Ttr - eVib R T₀ Tvib) / cvTr R)) := by
    rw [relaxationTempTr_apply, eTrInv_apply, relaxationEnergyTr_apply, eTr_apply, eRot_apply,
      eRot_apply, cvTr_apply, cvRot_apply]
    field_simp [hR.ne', hPr_pos.ne']
    ring
  rw [hid]
  exact mul_pos hR hcomb

/-- Factorization `relaxationTensorPi R Pr Ttr TtrRel Θ = s • (1 - c • Θ)` with `s > 0` and
`c ≥ 0` for `2 / 3 < Pr ≤ 1`. -/
private lemma relaxationTensorPi_eq_smul_one_sub {R Pr Ttr TtrRel : ℝ}
    (hR : 0 < R) (hTtr : 0 < Ttr) (hTtrRel : 0 < TtrRel)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1) (Θ : Matrix (Fin 3) (Fin 3) ℝ) :
    let s := R * TtrRel - ((Pr - 1) / Pr) * (R * Ttr)
    let c := -((Pr - 1) / Pr) / s
    0 < s ∧ 0 ≤ c ∧
      relaxationTensorPi R Pr Ttr TtrRel Θ = s • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - c • Θ) := by
  have hPr_pos : 0 < Pr := by linarith [hPr.1]
  have halpha_nonpos : (Pr - 1) / Pr ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hPr.2) hPr_pos.le
  set s := R * TtrRel - ((Pr - 1) / Pr) * (R * Ttr)
  have hs_pos : 0 < s := by
    have h1 : 0 < R * TtrRel := mul_pos hR hTtrRel
    have h2 : ((Pr - 1) / Pr) * (R * Ttr) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg halpha_nonpos (mul_pos hR hTtr).le
    dsimp [s]
    linarith
  set c := -((Pr - 1) / Pr) / s
  have hc_nonneg : 0 ≤ c := div_nonneg (neg_nonneg.mpr halpha_nonpos) hs_pos.le
  refine ⟨hs_pos, hc_nonneg, ?_⟩
  ext i j
  simp only [relaxationTensorPi_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hsc : s * c = -((Pr - 1) / Pr) := mul_div_cancel₀ _ hs_pos.ne'
  split_ifs with hij
  · subst hij
    calc
      R * TtrRel * 1 + ((Pr - 1) / Pr) * (Θ i i - R * Ttr * 1)
        = s - (s * c) * Θ i i := by dsimp [s]; rw [hsc]; ring
      _ = s * (1 - c * Θ i i) := by ring
  · field_simp [hs_pos.ne']
    ring

/-- Positive definiteness of the relaxation tensor `Pi` under conditions `eq-erelpositive` and
`condpi` (Proposition `pipositive`). -/
theorem relaxationTensorPi_posDef {δ R T₀ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr) :
    (relaxationTensorPi R Pr Ttr
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib) Θ).PosDef := by
  set TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  have hTtrRel : 0 < TtrRel :=
    (relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hener).2.2
  have hmin := relaxationTensorPi_minEig_lower_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib
    hτc hPr hpi
  obtain ⟨hs_pos, _, hfac⟩ := relaxationTensorPi_eq_smul_one_sub hR hTtr hTtrRel hPr Θ
  rw [hfac]
  refine Matrix.PosDef.smul ?_ hs_pos
  rw [hΘ.1.posDef_one_sub_smul_iff]
  intro j
  have hsum_eig : hΘ.1.eigenvalues 0 + hΘ.1.eigenvalues 1 + hΘ.1.eigenvalues 2 = 3 * R * Ttr := by
    have ht := hΘ.1.trace_eq_sum_eigenvalues
    rw [htrace, Fin.sum_univ_three] at ht
    exact ht.symm
  have heig_lt : hΘ.1.eigenvalues j < 3 * R * Ttr := by
    have h0 := hΘ.eigenvalues_pos 0
    have h1 := hΘ.eigenvalues_pos 1
    have h2 := hΘ.eigenvalues_pos 2
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl <;> linarith
  set s := R * TtrRel - ((Pr - 1) / Pr) * (R * Ttr)
  have hcs : (-((Pr - 1) / Pr) / s) * hΘ.1.eigenvalues j < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hs_pos]
    have hbound : -((Pr - 1) / Pr) * hΘ.1.eigenvalues j ≤ -((Pr - 1) / Pr) * (3 * R * Ttr) :=
      mul_le_mul_of_nonneg_left heig_lt.le (by
        have hPr_pos : 0 < Pr := by linarith [hPr.1]
        exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hPr.2) hPr_pos.le))
    dsimp [s] at hmin ⊢
    linarith
  exact hcs

/-! ### 2. Determinant Inequality for `Θ` and `Pi` (Appendix B) -/

/-- Three-variable cyclic Jensen concavity inequality for `Real.log` used in Appendix B
(`eq-inegthetapi4`–`eq-inegthetapi5`). -/
private lemma log_prod_le_log_convex_cyclic {μ₀ μ₁ μ₂ α : ℝ}
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hsum : μ₀ + μ₁ + μ₂ = 3) (hα_lo : -1 / 2 < α) (hα_hi : α ≤ 1) :
    μ₀ * μ₁ * μ₂ ≤ (1 + α * (μ₀ - 1)) * (1 + α * (μ₁ - 1)) * (1 + α * (μ₂ - 1)) := by
  set w₁ := (1 - α) / 3
  set w₂ := (1 - α) / 3
  set w₃ := (1 + 2 * α) / 3
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; linarith
  have hw₃ : 0 ≤ w₃ := by dsimp [w₃]; linarith
  have hw_sum : w₁ + w₂ + w₃ = 1 := by dsimp [w₁, w₂, w₃]; ring
  have hconc : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hjensen (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      w₁ * Real.log a + w₂ * Real.log b + w₃ * Real.log c ≤
        Real.log (w₁ * a + w₂ * b + w₃ * c) := by
    let w : Fin 3 → ℝ := ![w₁, w₂, w₃]
    let p : Fin 3 → ℝ := ![a, b, c]
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> simpa [w]
    have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [Fin.sum_univ_three, w, hw_sum]
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ Ioi (0 : ℝ) := by
      intro i _
      fin_cases i <;> simpa [p]
    have hle := hconc.le_map_sum h0 h1 hmem
    simpa [Fin.sum_univ_three, w, p, smul_eq_mul] using hle
  have hcyc₀ : w₁ * μ₁ + w₂ * μ₂ + w₃ * μ₀ = 1 + α * (μ₀ - 1) := by
    dsimp [w₁, w₂, w₃]; linear_combination ((1 - α) / 3) * hsum
  have hcyc₁ : w₁ * μ₂ + w₂ * μ₀ + w₃ * μ₁ = 1 + α * (μ₁ - 1) := by
    dsimp [w₁, w₂, w₃]; linear_combination ((1 - α) / 3) * hsum
  have hcyc₂ : w₁ * μ₀ + w₂ * μ₁ + w₃ * μ₂ = 1 + α * (μ₂ - 1) := by
    dsimp [w₁, w₂, w₃]; linear_combination ((1 - α) / 3) * hsum
  have h0 := hjensen μ₁ μ₂ μ₀ hμ₁ hμ₂ hμ₀
  have h1 := hjensen μ₂ μ₀ μ₁ hμ₂ hμ₀ hμ₁
  have h2 := hjensen μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂
  rw [hcyc₀] at h0
  rw [hcyc₁] at h1
  rw [hcyc₂] at h2
  have hlog_sum :
      Real.log μ₀ + Real.log μ₁ + Real.log μ₂ ≤
        Real.log (1 + α * (μ₀ - 1)) + Real.log (1 + α * (μ₁ - 1)) +
          Real.log (1 + α * (μ₂ - 1)) := by
    have hlin :
        (w₁ * Real.log μ₁ + w₂ * Real.log μ₂ + w₃ * Real.log μ₀) +
        (w₁ * Real.log μ₂ + w₂ * Real.log μ₀ + w₃ * Real.log μ₁) +
        (w₁ * Real.log μ₀ + w₂ * Real.log μ₁ + w₃ * Real.log μ₂) =
        (w₁ + w₂ + w₃) * (Real.log μ₀ + Real.log μ₁ + Real.log μ₂) := by ring
    rw [hw_sum, one_mul] at hlin
    linarith
  have hpos₀ : 0 < 1 + α * (μ₀ - 1) := by
    rw [← hcyc₀]
    have h3 : 0 < w₃ * μ₀ := mul_pos (by dsimp [w₃]; linarith) hμ₀
    nlinarith
  have hpos₁ : 0 < 1 + α * (μ₁ - 1) := by
    rw [← hcyc₁]
    have h3 : 0 < w₃ * μ₁ := mul_pos (by dsimp [w₃]; linarith) hμ₁
    nlinarith
  have hpos₂ : 0 < 1 + α * (μ₂ - 1) := by
    rw [← hcyc₂]
    have h3 : 0 < w₃ * μ₂ := mul_pos (by dsimp [w₃]; linarith) hμ₂
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_sum
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log hμ₀, Real.exp_log hμ₁, Real.exp_log hμ₂,
    Real.exp_log hpos₀, Real.exp_log hpos₁, Real.exp_log hpos₂] at hexp
  exact hexp

/-- Determinant inequality `det(Θ) / det(Pi) ≤ (e_{tr}(T_{tr}) / e_{tr}(T_{tr}^{rel}))^3`
(Appendix B, `subsec:ineqthetapi`, Eqs. `ineqthetapi` and `eq-inegthetapi`). -/
theorem det_tempTensor_div_det_relaxationTensorPi_le
    {δ R T₀ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr) :
    Θ.det / (relaxationTensorPi R Pr Ttr
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib) Θ).det ≤
      (eTr R Ttr / eTr R (relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib)) ^ 3 := by
  set TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  have hTtrRel : 0 < TtrRel :=
    (relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hener).2.2
  have hPr_pos : 0 < Pr := by linarith [hPr.1]
  have hRTtr_pos : 0 < R * Ttr := mul_pos hR hTtr
  have hRTtrRel_pos : 0 < R * TtrRel := mul_pos hR hTtrRel
  set μ : Fin 3 → ℝ := fun i ↦ hΘ.1.eigenvalues i / (R * Ttr)
  set α : ℝ := ((Pr - 1) / Pr) * (Ttr / TtrRel)
  have hμ_pos : ∀ i : Fin 3, 0 < μ i := fun i ↦ div_pos (hΘ.eigenvalues_pos i) hRTtr_pos
  have hμ_sum : μ 0 + μ 1 + μ 2 = 3 := by
    have ht := hΘ.1.trace_eq_sum_eigenvalues
    rw [htrace, Fin.sum_univ_three] at ht
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    dsimp [μ]
    rw [← add_div, ← add_div, ← ht]
    field_simp [hR.ne', hTtr.ne']
  have hα_nonpos : α ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hPr.2) hPr_pos.le)
      (div_pos hTtr hTtrRel).le
  have hα_lo : -1 / 2 < α := by
    have hmin := relaxationTensorPi_minEig_lower_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib
      hτc hPr hpi
    have hdiv : 0 < (R * TtrRel + ((Pr - 1) / Pr) * (2 * R * Ttr)) / (R * TtrRel) :=
      div_pos hmin hRTtrRel_pos
    have hid : (R * TtrRel + ((Pr - 1) / Pr) * (2 * R * Ttr)) / (R * TtrRel) = 1 + 2 * α := by
      dsimp [α]
      field_simp [hR.ne', hTtrRel.ne', hPr_pos.ne']
    rw [hid] at hdiv
    linarith
  have hprod_ineq := log_prod_le_log_convex_cyclic (hμ_pos 0) (hμ_pos 1) (hμ_pos 2)
    hμ_sum hα_lo (le_trans hα_nonpos zero_le_one)
  have hΘ_det : Θ.det = (R * Ttr) ^ 3 * (μ 0 * μ 1 * μ 2) := by
    rw [hΘ.1.det_eq_prod_eigenvalues, Fin.prod_univ_three]
    dsimp [μ]
    field_simp [hR.ne', hTtr.ne']
  obtain ⟨hs_pos, _, hfac⟩ := relaxationTensorPi_eq_smul_one_sub hR hTtr hTtrRel hPr Θ
  set s := R * TtrRel - ((Pr - 1) / Pr) * (R * Ttr)
  set c := -((Pr - 1) / Pr) / s
  have hPi_det :
      (relaxationTensorPi R Pr Ttr TtrRel Θ).det =
        (R * TtrRel) ^ 3 * ((1 + α * (μ 0 - 1)) * (1 + α * (μ 1 - 1)) * (1 + α * (μ 2 - 1))) := by
    rw [hfac, Matrix.det_smul, Fintype.card_fin, hΘ.1.det_one_sub_smul, Fin.prod_univ_three]
    have hfac_i (i : Fin 3) :
        s * (1 - c * hΘ.1.eigenvalues i) = (R * TtrRel) * (1 + α * (μ i - 1)) := by
      have hsc : s * (c * hΘ.1.eigenvalues i) = -((Pr - 1) / Pr) * hΘ.1.eigenvalues i := by
        dsimp [c]
        rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne']
      rw [mul_sub, mul_one, hsc]
      dsimp [s, α, μ]
      field_simp [hR.ne', hTtr.ne', hTtrRel.ne', hPr_pos.ne']
      ring
    calc
      s ^ 3 * ((1 - c * hΘ.1.eigenvalues 0) * (1 - c * hΘ.1.eigenvalues 1) *
          (1 - c * hΘ.1.eigenvalues 2))
        = (s * (1 - c * hΘ.1.eigenvalues 0)) * (s * (1 - c * hΘ.1.eigenvalues 1)) *
            (s * (1 - c * hΘ.1.eigenvalues 2)) := by ring
      _ = ((R * TtrRel) * (1 + α * (μ 0 - 1))) * ((R * TtrRel) * (1 + α * (μ 1 - 1))) *
            ((R * TtrRel) * (1 + α * (μ 2 - 1))) := by rw [hfac_i 0, hfac_i 1, hfac_i 2]
      _ = (R * TtrRel) ^ 3 *
            ((1 + α * (μ 0 - 1)) * (1 + α * (μ 1 - 1)) * (1 + α * (μ 2 - 1))) := by ring
  have hpos_rhs :
      0 < (R * TtrRel) ^ 3 *
        ((1 + α * (μ 0 - 1)) * (1 + α * (μ 1 - 1)) * (1 + α * (μ 2 - 1))) := by
    have hmul_pos : 0 < μ 0 * μ 1 * μ 2 := mul_pos (mul_pos (hμ_pos 0) (hμ_pos 1)) (hμ_pos 2)
    exact mul_pos (pow_pos hRTtrRel_pos 3) (lt_of_lt_of_le hmul_pos hprod_ineq)
  have heTr_ratio : (eTr R Ttr / eTr R TtrRel) ^ 3 = (R * Ttr) ^ 3 / (R * TtrRel) ^ 3 := by
    rw [eTr_apply, eTr_apply]
    have hdiv : ((3 / 2) * R * Ttr) / ((3 / 2) * R * TtrRel) = (R * Ttr) / (R * TtrRel) := by
      field_simp [hR.ne', hTtrRel.ne']
    rw [hdiv, div_pow]
  rw [hΘ_det, hPi_det, heTr_ratio, div_le_div_iff₀ hpos_rhs (pow_pos hRTtrRel_pos 3)]
  have hmul_nonneg : 0 ≤ (R * Ttr) ^ 3 * (R * TtrRel) ^ 3 := by positivity
  calc
    (R * Ttr) ^ 3 * (μ 0 * μ 1 * μ 2) * (R * TtrRel) ^ 3
      = ((R * Ttr) ^ 3 * (R * TtrRel) ^ 3) * (μ 0 * μ 1 * μ 2) := by ring
    _ ≤ ((R * Ttr) ^ 3 * (R * TtrRel) ^ 3) *
          ((1 + α * (μ 0 - 1)) * (1 + α * (μ 1 - 1)) * (1 + α * (μ 2 - 1))) :=
        mul_le_mul_of_nonneg_left hprod_ineq hmul_nonneg
    _ = (R * Ttr) ^ 3 *
          ((R * TtrRel) ^ 3 *
            ((1 + α * (μ 0 - 1)) * (1 + α * (μ 1 - 1)) * (1 + α * (μ 2 - 1)))) := by ring

/-! ### 3. Hierarchy of Admissibility Conditions (Section 4.4) -/

/-- For `2 / 3 < Pr ≤ 1`, the positive-definiteness condition `condpi` for `Pi` implies the
third energy-positivity bound in `eq-erelpositive` (Section 4.4, lines 1071–1074). -/
theorem relaxationTensorPosCond_implies_energy_bound {δ R T₀ Pr τ Zrot Zvib τc Ttr : ℝ}
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr) :
    (τ / (Zrot * τc)) * (cvRot δ R / cvTr R) +
      (τ / (Zvib * τc)) * (cvVib R T₀ Ttr / cvTr R) < 1 := by
  have hPr_pos : 0 < Pr := by linarith [hPr.1]
  have hrhs : (3 / Pr) * (Pr - 2 / 3) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hPr_pos]
    linarith [hPr.2]
  exact lt_of_lt_of_le hpi hrhs

/-- The H-theorem relaxation-rate bound `τ / (Z_{rot} τ_c) + τ / (Z_{vib} τ_c) ≤ 3 / 5`
implies the first two constraints `τ / (Z_{rot} τ_c) < 1` and `τ / (Z_{vib} τ_c) < 1` of
`eq-erelpositive` (Section 4.4, lines 1076–1078). -/
theorem entropyRateCond_implies_relaxationBounds {τ Zrot Zvib τc : ℝ}
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5) :
    τ / (Zrot * τc) < 1 ∧ τ / (Zvib * τc) < 1 := by
  have h1 : 0 ≤ τ / (Zrot * τc) := by positivity
  have h2 : 0 ≤ τ / (Zvib * τc) := by positivity
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2202_10906
