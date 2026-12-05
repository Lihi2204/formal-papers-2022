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
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Comparison with the Polyatomic ES-BGK Model of Andriès et al.

Formalizes Section 4.5 (`subsec:compAndries`) of Mathiaud, Mieussens, and Pfeiffer
(`arXiv:2202.10906v1`): equivalence with the polyatomic ES-BGK model of Andriès et al. under
modified parameters `θ̃` and `ν̃`, a counterexample documenting the sign typo in `ms.tex` lines
1212 and 1225, and the rotational relaxation time ratio `Z_{rot} τ (3 + δ) / 3`.

## Main declarations

- `relaxationTempTrRotOnly`, `andriesPi`, `andriesTempRotRel`, `andriesTempEq`,
  `andriesModifiedTheta`, `andriesModifiedNu`.
- `esbgk_eq_andries_modified`, `andriesModifiedNu_literal_sign_discrepancy`,
  `esbgkRotOnly_rot_relaxation_rate`, `andries_rot_relaxation_rate`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , ,
  , , ,
   (lines 1170–1271).

## Formalization notes

- In `ms.tex` (`arXiv:2202.10906v1`), Section 4.5, Eq. `eq-nuthetaAndries` (line 1212) and the
  Proposition at line 1225 write `(1 - \theta)\nu = 1/\mathrm{Pr} - 1` and
  `(1 - \tilde{\theta})\tilde{\nu} = 1/\mathrm{Pr} - 1` instead of `1 - 1/\mathrm{Pr} =
  (\mathrm{Pr} - 1)/\mathrm{Pr}`. With the literal sign `1/\mathrm{Pr} - 1`, the coefficient
  of `\Theta` in Eq. `eq-PiAndries` is `(1 - \mathrm{Pr})/\mathrm{Pr}`, which disagrees with
  `(\mathrm{Pr} - 1)/\mathrm{Pr}` in Eq. `eq-defPi` whenever `\mathrm{Pr} \neq 1` and
  `\Theta \neq R T_{tr} I` (witnessed by `andriesModifiedNu_literal_sign_discrepancy`). Defining
  `andriesModifiedNu` via `(1 - \tilde{\theta})\tilde{\nu} = 1 - 1/\mathrm{Pr}` restores the
  exact identity in `esbgk_eq_andries_modified`.
-/

public section

noncomputable section

open Real Set Filter Topology Matrix

namespace Papers.arxiv_2202_10906

/-! ### 1. Comparison with the Polyatomic ES-BGK Model of Andriès et al. (Section 4.5) -/

/-- Translational relaxation temperature `T_{tr}^{rel}` in the translation-rotation specialization
without vibrational modes (Eq. `eq-ESBGKrotP2`). -/
def relaxationTempTrRotOnly (δ R τ Zrot τc Ttr Trot : ℝ) : ℝ :=
  eTrInv R (eTr R Ttr - (τ / (Zrot * τc)) * (eRot δ R Ttr - eRot δ R Trot))

theorem relaxationTempTrRotOnly_def (δ R τ Zrot τc Ttr Trot : ℝ) :
    relaxationTempTrRotOnly δ R τ Zrot τc Ttr Trot =
      eTrInv R (eTr R Ttr - (τ / (Zrot * τc)) * (eRot δ R Ttr - eRot δ R Trot)) := by
  rfl

@[simp, grind =]
theorem relaxationTempTrRotOnly_apply (δ R τ Zrot τc Ttr Trot : ℝ) :
    relaxationTempTrRotOnly δ R τ Zrot τc Ttr Trot =
      eTrInv R (eTr R Ttr - (τ / (Zrot * τc)) * (eRot δ R Ttr - eRot δ R Trot)) := by
  rfl

/-- Relaxation tensor `Π = (1 - θ)((1 - ν) R T_{tr} I + ν Θ) + θ R T_{eq} I` in the
polyatomic ES-BGK model of Andriès et al. (Eq. `eq-PiAndries`). -/
def andriesPi (R θ ν Ttr Teq : ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - θ) • ((1 - ν) • ((R * Ttr) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + ν • Θ) +
    (θ * R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem andriesPi_def (R θ ν Ttr Teq : ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) :
    andriesPi R θ ν Ttr Teq Θ =
      (1 - θ) • ((1 - ν) • ((R * Ttr) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + ν • Θ) +
        (θ * R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

@[simp, grind =]
theorem andriesPi_apply (R θ ν Ttr Teq : ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) :
    andriesPi R θ ν Ttr Teq Θ =
      (1 - θ) • ((1 - ν) • ((R * Ttr) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + ν • Θ) +
        (θ * R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

/-- Rotational relaxation temperature `T_{rot}^{rel} = θ T_{eq} + (1 - θ) T_{rot}` in the
polyatomic ES-BGK model of Andriès et al. (Eq. `eq-TrotrelAndries`). -/
def andriesTempRotRel (θ Teq Trot : ℝ) : ℝ :=
  θ * Teq + (1 - θ) * Trot

theorem andriesTempRotRel_def (θ Teq Trot : ℝ) :
    andriesTempRotRel θ Teq Trot = θ * Teq + (1 - θ) * Trot := by
  rfl

@[simp, grind =]
theorem andriesTempRotRel_apply (θ Teq Trot : ℝ) :
    andriesTempRotRel θ Teq Trot = θ * Teq + (1 - θ) * Trot := by
  rfl

/-- Equilibrium temperature `T_{eq} = (3 T_{tr} + δ T_{rot}) / (3 + δ)` for a polyatomic gas
with `δ` rotational degrees of freedom (Eq. `eq-TeqAndries`). -/
def andriesTempEq (δ Ttr Trot : ℝ) : ℝ :=
  (3 * Ttr + δ * Trot) / (3 + δ)

theorem andriesTempEq_def (δ Ttr Trot : ℝ) :
    andriesTempEq δ Ttr Trot = (3 * Ttr + δ * Trot) / (3 + δ) := by
  rfl

@[simp, grind =]
theorem andriesTempEq_apply (δ Ttr Trot : ℝ) :
    andriesTempEq δ Ttr Trot = (3 * Ttr + δ * Trot) / (3 + δ) := by
  rfl

/-- Modified Andriès parameter `θ̃ = ((3 + δ) / 3) (τ / τ_c) (1 / Z_{rot})`
(Section 4.5, line 1224). -/
def andriesModifiedTheta (δ τ Zrot τc : ℝ) : ℝ :=
  ((3 + δ) / 3) * (τ / τc) * (1 / Zrot)

theorem andriesModifiedTheta_def (δ τ Zrot τc : ℝ) :
    andriesModifiedTheta δ τ Zrot τc = ((3 + δ) / 3) * (τ / τc) * (1 / Zrot) := by
  rfl

@[simp, grind =]
theorem andriesModifiedTheta_apply (δ τ Zrot τc : ℝ) :
    andriesModifiedTheta δ τ Zrot τc = ((3 + δ) / 3) * (τ / τc) * (1 / Zrot) := by
  rfl

/-- Modified Andriès parameter `ν̃ = (1 - 1 / Pr) / (1 - θ̃)` satisfying
`(1 - θ̃) ν̃ = 1 - 1 / Pr = (Pr - 1) / Pr` (Section 4.5, line 1225, corrected sign). -/
def andriesModifiedNu (δ Pr τ Zrot τc : ℝ) : ℝ :=
  (1 - 1 / Pr) / (1 - andriesModifiedTheta δ τ Zrot τc)

theorem andriesModifiedNu_def (δ Pr τ Zrot τc : ℝ) :
    andriesModifiedNu δ Pr τ Zrot τc =
      (1 - 1 / Pr) / (1 - andriesModifiedTheta δ τ Zrot τc) := by
  rfl

@[simp, grind =]
theorem andriesModifiedNu_apply (δ Pr τ Zrot τc : ℝ) :
    andriesModifiedNu δ Pr τ Zrot τc =
      (1 - 1 / Pr) / (1 - andriesModifiedTheta δ τ Zrot τc) := by
  rfl

/-- Equivalence of the translation-rotation specialization (`eq-ESBGKrotP1`–`eq-ESBGKrotP2`)
with the Andriès et al. model (`eq-PiAndries`–`eq-TrotrelAndries`) under the modified
coefficients `θ̃` and `ν̃` (Section 4.5, Proposition at line 1218). -/
theorem esbgk_eq_andries_modified {δ R Pr τ Zrot τc Ttr Trot : ℝ}
    (Θ : Matrix (Fin 3) (Fin 3) ℝ)
    (hδ : δ ≠ 0) (hδ3 : 3 + δ ≠ 0) (hR : R ≠ 0) (hPr : Pr ≠ 0)
    (hZrot : Zrot ≠ 0) (hτc : τc ≠ 0)
    (hθ : 1 - andriesModifiedTheta δ τ Zrot τc ≠ 0) :
    relaxationTensorPi R Pr Ttr (relaxationTempTrRotOnly δ R τ Zrot τc Ttr Trot) Θ =
      andriesPi R (andriesModifiedTheta δ τ Zrot τc) (andriesModifiedNu δ Pr τ Zrot τc)
        Ttr (andriesTempEq δ Ttr Trot) Θ ∧
    relaxationTempRot δ R τ Zrot τc Ttr Trot =
      andriesTempRotRel (andriesModifiedTheta δ τ Zrot τc) (andriesTempEq δ Ttr Trot) Trot := by
  refine ⟨?_, ?_⟩
  · have hθν :
        (1 - andriesModifiedTheta δ τ Zrot τc) * andriesModifiedNu δ Pr τ Zrot τc =
          1 - 1 / Pr := by
      rw [andriesModifiedNu_apply]
      exact mul_div_cancel₀ _ hθ
    ext i j
    simp only [relaxationTensorPi_apply, relaxationTempTrRotOnly_apply, eTrInv_apply, eTr_apply,
      eRot_apply, andriesPi_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      have hlin :
          (1 - andriesModifiedTheta δ τ Zrot τc) *
              ((1 - andriesModifiedNu δ Pr τ Zrot τc) * (R * Ttr * 1) +
                andriesModifiedNu δ Pr τ Zrot τc * Θ i i) +
            andriesModifiedTheta δ τ Zrot τc * R * andriesTempEq δ Ttr Trot * 1 =
          ((1 - andriesModifiedTheta δ τ Zrot τc) -
              (1 - andriesModifiedTheta δ τ Zrot τc) * andriesModifiedNu δ Pr τ Zrot τc) *
              (R * Ttr) +
            ((1 - andriesModifiedTheta δ τ Zrot τc) * andriesModifiedNu δ Pr τ Zrot τc) * Θ i i +
            andriesModifiedTheta δ τ Zrot τc * R * andriesTempEq δ Ttr Trot := by ring
      rw [hlin, hθν, andriesModifiedTheta_apply, andriesTempEq_apply]
      field_simp [hδ3, hR, hPr, hZrot, hτc]
      ring
    · have hlin :
          (1 - andriesModifiedTheta δ τ Zrot τc) *
              ((1 - andriesModifiedNu δ Pr τ Zrot τc) * (R * Ttr * 0) +
                andriesModifiedNu δ Pr τ Zrot τc * Θ i j) +
            andriesModifiedTheta δ τ Zrot τc * R * andriesTempEq δ Ttr Trot * 0 =
          ((1 - andriesModifiedTheta δ τ Zrot τc) * andriesModifiedNu δ Pr τ Zrot τc) * Θ i j := by
        ring
      rw [hlin, hθν]
      field_simp [hPr]
      ring
  · simp only [relaxationTempRot_apply, eRotInv_apply, relaxationEnergyRot_apply, eRot_apply,
      andriesTempRotRel_apply, andriesModifiedTheta_apply, andriesTempEq_apply]
    field_simp [hδ, hδ3, hR, hZrot, hτc]
    ring

/-- Counterexample demonstrating the sign discrepancy in `ms.tex` (`arXiv:2202.10906v1`,
lines 1212 and 1225): using `(1 / Pr - 1) / (1 - θ̃)` instead of `(1 - 1 / Pr) / (1 - θ̃)`
yields an unequal relaxation tensor at `Pr = 3 / 4`, `R = 1`, `δ = 2`, `τ = 1`, `Zrot = 5`,
`τc = 1`, `Ttr = 1`, `Trot = 1`, and physical anisotropic `Θ = diag(1 / 2, 1, 3 / 2)` with
`Θ.PosDef` and `Θ.trace = 3 * R * Ttr`. -/
theorem andriesModifiedNu_literal_sign_discrepancy :
    let Θ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 1, 3 / 2]
    Θ.PosDef ∧ Θ.trace = 3 * 1 * 1 ∧
      andriesPi 1 (andriesModifiedTheta 2 1 5 1)
        ((1 / (3 / 4 : ℝ) - 1) / (1 - andriesModifiedTheta 2 1 5 1))
        1 (andriesTempEq 2 1 1) Θ ≠
      relaxationTensorPi 1 (3 / 4) 1 (relaxationTempTrRotOnly 2 1 1 5 1 1 1) Θ := by
  intro Θ
  refine ⟨Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    by simp [Θ, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num, ?_⟩
  intro h
  have h00 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  simp only [Θ, andriesPi_apply, andriesModifiedTheta_apply, andriesTempEq_apply,
    relaxationTensorPi_apply, relaxationTempTrRotOnly_apply, eTrInv_apply, eTr_apply,
    eRot_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.cons_val_zero, ↓reduceIte, smul_eq_mul] at h00
  norm_num at h00

/-- Rotational relaxation rate in the space-homogeneous translation-rotation specialization
`eq-ESBGKrotP1`–`eq-ESBGKrotP2`: `dT_{rot}/dt = (1 / (Z_{rot} τ_c))(T_{tr} - T_{rot})`
(Section 4.5, Proposition at line 1243, Eq. `eq-Taurot`, part 1). -/
theorem esbgkRotOnly_rot_relaxation_rate {δ R τ Zrot τc t : ℝ}
    {Ttr Trot : ℝ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hτ : τ ≠ 0) (hZrot : Zrot ≠ 0) (hτc : τc ≠ 0)
    (hrot : HasDerivAt (fun s ↦ eRot δ R (Trot s))
      ((1 / τ) * (eRot δ R (relaxationTempRot δ R τ Zrot τc (Ttr t) (Trot t)) -
        eRot δ R (Trot t))) t) :
    HasDerivAt Trot ((1 / (Zrot * τc)) * (Ttr t - Trot t)) t := by
  have hscaled := hrot.const_mul (2 / (δ * R))
  refine (hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [eRot_apply]
    field_simp [hδ.ne', hR.ne']
  · simp only [relaxationTempRot_apply, eRotInv_apply, relaxationEnergyRot_apply, eRot_apply]
    field_simp [hδ.ne', hR.ne', hτ, hZrot, hτc]
    ring

/-- Rotational relaxation rate in the space-homogeneous polyatomic ES-BGK model of Andriès et
al.: `dT_{rot}/dt = (1 / (Z_{rot} τ (3 + δ) / 3))(T_{tr} - T_{rot})`
(Section 4.5, Proposition at line 1243, Eq. `eq-Taurot`, part 2). -/
theorem andries_rot_relaxation_rate {δ R τ Zrot t : ℝ}
    {Ttr Trot : ℝ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hτ : τ ≠ 0) (hZrot : Zrot ≠ 0)
    (hrot : HasDerivAt (fun s ↦ eRot δ R (Trot s))
      ((1 / τ) * (eRot δ R (andriesTempRotRel (1 / Zrot) (andriesTempEq δ (Ttr t) (Trot t))
        (Trot t)) - eRot δ R (Trot t))) t) :
    HasDerivAt Trot ((1 / (Zrot * τ * (3 + δ) / 3)) * (Ttr t - Trot t)) t := by
  have hδ3 : 3 + δ ≠ 0 := by linarith
  have hscaled := hrot.const_mul (2 / (δ * R))
  refine (hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [eRot_apply]
    field_simp [hδ.ne', hR.ne']
  · simp only [andriesTempRotRel_apply, andriesTempEq_apply, eRot_apply]
    field_simp [hδ.ne', hδ3, hR.ne', hτ, hZrot]
    ring

end Papers.arxiv_2202_10906
