module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changrim Ahn, André LeClair, "On the
   classification of UV completions of integrable $T \bar{T}$ deformations of CFT",
   arXiv:2205.10905 (v2), https://arxiv.org/abs/2205.10905, DOI:
   https://doi.org/10.1007/JHEP08(2022)179. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Burgers Equation and Massless TBA for $T\bar{T}_1$ Deformations

Formalization of the inviscid Burgers ground-state energy formula, its UV square-root
singularity threshold, and its derivation from the massless thermodynamic Bethe ansatz (TBA)
equations under a pure $T\bar{T}_1$ deformation, verified under standard Lean axioms.

## Main declarations

* `couplingDimless`, `dimlessScale`, `scalingCentralCharge`, `burgersEnergy`: the
  dimensionless $T\bar{T}_1$ coupling, scaling variable, scaling central charge, and ground-state
  energy on a cylinder of circumference $R$.
* `burgersEnergy_quadratic`, `burgersEnergy_pde`: quadratic energy equation and inviscid Burgers
  partial differential equation $\partial_\alpha E + E\,\partial_R E = 0$.
* `uv_singularity_threshold`, `not_singularity_threshold_without_cIR`: sharp UV square-root
  singularity threshold $R^2 < 2\pi |\alpha| c_{\mathrm{IR}} / 3$ and counterexample when the
  central charge factor is omitted.
* `tbaL`, `tbaConv`, `IsMasslessTBASolution`, `tbaGroundEnergy`: massless TBA convolution
  system with explicit integrability conditions and ground-state energy functional.
* `tbaGroundEnergy_eq_twice_right`, `ttbar1_shifted_radius`, `ttbar1_reproduces_burgers`,
  `literal_twoPi_shift_ne_burgers`: reduction of the pure $T\bar{T}_1$ TBA to the undeformed
  CFT TBA at shifted radius $\tilde{R} = R - \alpha_1 E_0$, recovery of the Burgers energy, and
  refutation of the spurious $2\pi$ factor in the literal shifted-radius equation.

## Source correspondence

* Section 1, eqs. (399), (409), (416), (421), and line 424 of `AhnAndreFINAL2.tex`:
  `couplingDimless`, `dimlessScale`, `scalingCentralCharge`, `burgersEnergy`,
  `burgersEnergy_pde`, and `uv_singularity_threshold`.
* Section 4.1, eqs. (858)-(909) of `AhnAndreFINAL2.tex`: `ttbar1SRL`, `ttbar1SLR`, `tbaL`,
  `tbaConv`, `IsMasslessTBASolution`, `tbaGroundEnergy`, `tbaGroundEnergy_eq_twice_right`,
  `ttbar1_shifted_radius`, and `ttbar1_reproduces_burgers`.

## Formalization notes

* Line 424 of `AhnAndreFINAL2.tex` states the UV singularity threshold for $\alpha < 0$ and
  $c_{\mathrm{IR}} > 0$ as $R^2 < 2\pi |\alpha| / 3$, omitting $c_{\mathrm{IR}}$. The sharp
  threshold is $R^2 < 2\pi |\alpha| c_{\mathrm{IR}} / 3$ (`uv_singularity_threshold`), with
  counterexample at $c_{\mathrm{IR}} = 1/2$, $\alpha = -1$, $R = \sqrt{\pi/2}$
  (`not_singularity_threshold_without_cIR`).
* Eqs. (902) and (907) of `AhnAndreFINAL2.tex` write $\tilde{R} = R - 2\pi\alpha_1 E_0(R)$ with a
  spurious factor of $2\pi$ already absorbed into the convolution normalization
  $(G \star L)(\theta) = \int_{-\infty}^\infty G(\theta - \theta') L(\theta') \, d\theta' /
  (2\pi)$. The exact shift is $\tilde{R} = R - \alpha_1 E_0(R)$ (`ttbar1_shifted_radius`),
  which reproduces the Burgers formula (`ttbar1_reproduces_burgers`), whereas the literal $2\pi$
  formula does not (`literal_twoPi_shift_ne_burgers`).
-/

public section

namespace Papers.arxiv_2205_10905

open MeasureTheory

noncomputable section

/-! ### Section 1: Burgers energy formula and UV singularity -/

/-- Dimensionless coupling parameter `g = -α * M ^ 2` for a mass scale `M` and `T\bar{T}_1`
coupling `α`. -/
def couplingDimless (M α : ℝ) : ℝ := -α * M ^ 2

theorem couplingDimless_def (M α : ℝ) : couplingDimless M α = -α * M ^ 2 := (rfl)

@[simp]
theorem couplingDimless_apply (M α : ℝ) : couplingDimless M α = -α * M ^ 2 := (rfl)

/-- Dimensionless scaling variable `h = g / (M * R) ^ 2`. -/
def dimlessScale (g M R : ℝ) : ℝ := g / (M * R) ^ 2

theorem dimlessScale_def (g M R : ℝ) : dimlessScale g M R = g / (M * R) ^ 2 := (rfl)

@[simp]
theorem dimlessScale_apply (g M R : ℝ) : dimlessScale g M R = g / (M * R) ^ 2 := (rfl)

/-- Identification of the dimensionless scaling parameter `h = -α / R ^ 2` for `M ≠ 0`. -/
theorem dimlessScale_couplingDimless {M α R : ℝ} (hM : M ≠ 0) :
    dimlessScale (couplingDimless M α) M R = -α / R ^ 2 := by
  rw [dimlessScale_apply, couplingDimless_apply]
  by_cases hR : R = 0
  · simp [hR]
  · field_simp [hM, hR]

/-- Effective scaling central charge under a pure `T\bar{T}_1` deformation. -/
def scalingCentralCharge (cIR h : ℝ) : ℝ :=
  2 * cIR / (1 + Real.sqrt (1 - 2 * Real.pi * h * cIR / 3))

theorem scalingCentralCharge_def (cIR h : ℝ) :
    scalingCentralCharge cIR h = 2 * cIR / (1 + Real.sqrt (1 - 2 * Real.pi * h * cIR / 3)) :=
  (rfl)

@[simp]
theorem scalingCentralCharge_apply (cIR h : ℝ) :
    scalingCentralCharge cIR h = 2 * cIR / (1 + Real.sqrt (1 - 2 * Real.pi * h * cIR / 3)) :=
  (rfl)

/-- At `h = 0`, the scaling central charge equals `cIR`. -/
theorem scalingCentralCharge_zero (cIR : ℝ) : scalingCentralCharge cIR 0 = cIR := by
  rw [scalingCentralCharge_apply]
  norm_num

/-- Invariance of the scaling central charge with respect to the mass scale `M ≠ 0`. -/
theorem scalingCentralCharge_eq_at_dimlessScale {cIR M α R : ℝ} (hM : M ≠ 0) :
    scalingCentralCharge cIR (dimlessScale (couplingDimless M α) M R) =
      scalingCentralCharge cIR (-α / R ^ 2) := by
  rw [dimlessScale_couplingDimless hM]

/-- Ground-state energy `E(R)` on a cylinder of circumference `R` from the Burgers solution. -/
def burgersEnergy (cIR α R : ℝ) : ℝ :=
  -(Real.pi / 6) * scalingCentralCharge cIR (-α / R ^ 2) / R

theorem burgersEnergy_def (cIR α R : ℝ) :
    burgersEnergy cIR α R = -(Real.pi / 6) * scalingCentralCharge cIR (-α / R ^ 2) / R := (rfl)

@[simp]
theorem burgersEnergy_apply (cIR α R : ℝ) :
    burgersEnergy cIR α R = -(Real.pi / 6) * scalingCentralCharge cIR (-α / R ^ 2) / R := (rfl)

/-- At zero `T\bar{T}_1` coupling `α = 0`, `burgersEnergy` reduces to the CFT Casimir energy. -/
theorem burgersEnergy_zero_alpha (cIR R : ℝ) :
    burgersEnergy cIR 0 R = -(Real.pi * cIR) / (6 * R) := by
  rw [burgersEnergy_apply, neg_zero, zero_div, scalingCentralCharge_zero]
  ring

private lemma disc_eq (cIR α R : ℝ) :
    1 - 2 * Real.pi * (-α / R ^ 2) * cIR / 3 = 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2) := by
  ring

private lemma sqrt_add_one_pos (x : ℝ) : 0 < 1 + Real.sqrt x := by
  have h := Real.sqrt_nonneg x
  linarith

/-- Exact formula for the shifted radius `R - α * E` on the Burgers branch. -/
theorem burgersEnergy_shift_eq {cIR α R : ℝ} (hR : 0 < R)
    (hdisc : 0 ≤ 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) :
    R - α * burgersEnergy cIR α R =
      R * (1 + Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2))) / 2 := by
  rw [burgersEnergy_apply, scalingCentralCharge_apply, disc_eq]
  set S := Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2))
  have hS1 : 1 + S ≠ 0 := (sqrt_add_one_pos _).ne'
  have hSsq : S ^ 2 = 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2) := Real.sq_sqrt hdisc
  have hR0 : R ≠ 0 := hR.ne'
  have hmul : 2 * Real.pi * α * cIR = 3 * R ^ 2 * (S ^ 2 - 1) := by
    rw [hSsq]
    field_simp [hR0]
    ring
  calc
    R - α * (-(Real.pi / 6) * (2 * cIR / (1 + S)) / R)
        = R + 2 * Real.pi * α * cIR / (6 * R * (1 + S)) := by
          field_simp [hR0, hS1]
          ring
    _ = R + 3 * R ^ 2 * (S ^ 2 - 1) / (6 * R * (1 + S)) := by rw [hmul]
    _ = R * (1 + S) / 2 := by
          field_simp [hR0, hS1]
          ring

/-- On the regular domain, the shifted radius `R - α * E` strictly exceeds `R / 2`. -/
theorem burgersEnergy_shift_gt_half {cIR α R : ℝ} (hR : 0 < R)
    (hdisc : 0 < 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) :
    R / 2 < R - α * burgersEnergy cIR α R := by
  rw [burgersEnergy_shift_eq hR hdisc.le]
  have hS : 0 < Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) :=
    Real.sqrt_pos.mpr hdisc
  nlinarith

/-- The Burgers ground-state energy satisfies the implicit CFT shifted-radius relation and the
quadratic equation `α * E ^ 2 - R * E = π * cIR / 6`. -/
theorem burgersEnergy_quadratic {cIR α R : ℝ} (hR : 0 < R)
    (hdisc : 0 < 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) :
    let E := burgersEnergy cIR α R
    E = -(Real.pi * cIR) / (6 * (R - α * E)) ∧ α * E ^ 2 - R * E = Real.pi * cIR / 6 := by
  dsimp only
  set E := burgersEnergy cIR α R
  have hshift := burgersEnergy_shift_eq hR hdisc.le
  have hshift_pos : 0 < R - α * E := by
    linarith [burgersEnergy_shift_gt_half hR hdisc]
  have hS1 : 1 + Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) ≠ 0 :=
    (sqrt_add_one_pos _).ne'
  have hR0 : R ≠ 0 := hR.ne'
  have heq : E = -(Real.pi * cIR) / (6 * (R - α * E)) := by
    rw [hshift]
    dsimp [E]
    rw [burgersEnergy_apply, scalingCentralCharge_apply, disc_eq]
    field_simp [hR0, hS1]
  refine ⟨heq, ?_⟩
  have hden : 6 * (R - α * E) ≠ 0 := by positivity
  calc
    α * E ^ 2 - R * E = -E * (R - α * E) := by ring
    _ = -(-(Real.pi * cIR) / (6 * (R - α * E))) * (R - α * E) := by rw [← heq]
    _ = Real.pi * cIR / 6 := by
          field_simp [hshift_pos.ne']

/-- Partial derivative of `burgersEnergy cIR · R` with respect to `α`. -/
theorem hasDerivAt_burgersEnergy_alpha {cIR α R : ℝ} (hR : 0 < R)
    (hdisc : 0 < 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) :
    HasDerivAt (fun a ↦ burgersEnergy cIR a R)
      ((Real.pi * cIR) ^ 2 /
        (9 * R ^ 3 * Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) *
          (1 + Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2))) ^ 2)) α := by
  have hfun : (fun a ↦ burgersEnergy cIR a R) =
      fun a ↦ -(Real.pi * cIR) / (3 * R) /
        (1 + Real.sqrt (1 + 2 * Real.pi * a * cIR / (3 * R ^ 2))) := by
    ext a
    rw [burgersEnergy_apply, scalingCentralCharge_apply, disc_eq]
    ring
  rw [hfun]
  set D : ℝ → ℝ := fun a ↦ 1 + 2 * Real.pi * a * cIR / (3 * R ^ 2)
  have hD : HasDerivAt D (2 * Real.pi * cIR / (3 * R ^ 2)) α := by
    have ha : HasDerivAt (fun a : ℝ ↦ (2 * Real.pi * cIR / (3 * R ^ 2)) * a)
        (2 * Real.pi * cIR / (3 * R ^ 2)) α := by
      simpa using (hasDerivAt_id α).const_mul (2 * Real.pi * cIR / (3 * R ^ 2))
    have hD_eq : D = fun a ↦ 1 + (2 * Real.pi * cIR / (3 * R ^ 2)) * a := by
      ext a
      dsimp [D]
      ring
    rw [hD_eq]
    exact ha.const_add 1
  have hsqrt := hD.sqrt hdisc.ne'
  have hden := (hasDerivAt_const α (1 : ℝ)).add hsqrt
  have hnum := hasDerivAt_const α (-(Real.pi * cIR) / (3 * R))
  have hdiv := hnum.div hden (sqrt_add_one_pos _).ne'
  refine hdiv.congr_deriv ?_
  dsimp [D]
  set S := Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2))
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
  have hS1 : 1 + S ≠ 0 := (sqrt_add_one_pos _).ne'
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hR0, hS, hS1]
  ring

/-- Partial derivative of `burgersEnergy cIR α ·` with respect to `R`. -/
theorem hasDerivAt_burgersEnergy_R {cIR α R : ℝ} (hR : 0 < R)
    (hdisc : 0 < 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) :
    HasDerivAt (fun r ↦ burgersEnergy cIR α r)
      (Real.pi * cIR /
        (3 * R ^ 2 * Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) *
          (1 + Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2))))) R := by
  have hfun : (fun r ↦ burgersEnergy cIR α r) =
      fun r ↦ -(Real.pi * cIR / 3) /
        (r * (1 + Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * r ^ 2)))) := by
    ext r
    rw [burgersEnergy_apply, scalingCentralCharge_apply, disc_eq]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hfun]
  set D : ℝ → ℝ := fun r ↦ 1 + 2 * Real.pi * α * cIR / (3 * r ^ 2)
  have hsq : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2) (3 * (2 * R ^ (2 - 1))) R :=
    (hasDerivAt_pow 2 R).const_mul 3
  have hq : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * α * cIR / (3 * r ^ 2))
      ((0 * (3 * R ^ 2) - 2 * Real.pi * α * cIR * (3 * (2 * R ^ (2 - 1)))) /
        (3 * R ^ 2) ^ 2) R :=
    (hasDerivAt_const R (2 * Real.pi * α * cIR)).div hsq (by positivity)
  have hD : HasDerivAt D
      ((0 * (3 * R ^ 2) - 2 * Real.pi * α * cIR * (3 * (2 * R ^ (2 - 1)))) /
        (3 * R ^ 2) ^ 2) R :=
    hq.const_add 1
  have hsqrt := hD.sqrt hdisc.ne'
  have hone : HasDerivAt (fun r ↦ 1 + Real.sqrt (D r))
      (0 + (0 * (3 * R ^ 2) - 2 * Real.pi * α * cIR * (3 * (2 * R ^ (2 - 1)))) /
        (3 * R ^ 2) ^ 2 / (2 * Real.sqrt (D R))) R :=
    (hasDerivAt_const R (1 : ℝ)).add hsqrt
  have hprod := (hasDerivAt_id R).mul hone
  have hR0 : R ≠ 0 := hR.ne'
  have hS1 : 1 + Real.sqrt (D R) ≠ 0 := (sqrt_add_one_pos _).ne'
  have hdiv := (hasDerivAt_const R (-(Real.pi * cIR / 3))).div hprod (mul_ne_zero hR0 hS1)
  refine hdiv.congr_deriv ?_
  dsimp [D, id]
  set S := Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2))
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
  have hSsq : S ^ 2 = 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2) := Real.sq_sqrt hdisc.le
  have hmul : 2 * Real.pi * α * cIR = 3 * R ^ 2 * (S ^ 2 - 1) := by
    rw [hSsq]
    field_simp [hR0]
    ring
  have hS1' : 1 + S ≠ 0 := hS1
  have hprod_val :
      1 * (1 + S) + R * ((0 + (0 * (3 * R ^ 2) - 2 * Real.pi * α * cIR *
        (3 * (2 * R ^ (2 - 1)))) / (3 * R ^ 2) ^ 2 / (2 * S))) = (1 + S) / S := by
    rw [hmul]
    field_simp [hR0, hS]
    ring
  rw [hprod_val]
  field_simp [hR0, hS, hS1']
  ring

/-- Inviscid Burgers equation `∂_α E + E * ∂_R E = 0` on the regular domain. -/
theorem burgersEnergy_pde {cIR α R : ℝ} (hR : 0 < R)
    (hdisc : 0 < 1 + 2 * Real.pi * α * cIR / (3 * R ^ 2)) :
    deriv (fun a ↦ burgersEnergy cIR a R) α +
      burgersEnergy cIR α R * deriv (fun r ↦ burgersEnergy cIR α r) R = 0 := by
  rw [(hasDerivAt_burgersEnergy_alpha hR hdisc).deriv,
    (hasDerivAt_burgersEnergy_R hR hdisc).deriv, burgersEnergy_apply,
    scalingCentralCharge_apply, disc_eq]
  set S := Real.sqrt (1 + 2 * Real.pi * α * cIR / (3 * R ^ 2))
  have hS : S ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
  have hS1 : 1 + S ≠ 0 := (sqrt_add_one_pos _).ne'
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hR0, hS, hS1]
  ring

/-- Sharp UV square-root singularity threshold for `α < 0`, `cIR > 0`, and `R > 0`. -/
theorem uv_singularity_threshold {cIR α R : ℝ} (hα : α < 0) (hc : 0 < cIR) (hR : 0 < R) :
    1 - 2 * Real.pi * (-α / R ^ 2) * cIR / 3 < 0 ↔
      R ^ 2 < 2 * Real.pi * |α| * cIR / 3 := by
  rw [abs_of_neg hα]
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hT : 0 < 2 * Real.pi * (-α) * cIR / 3 := by
    have hneg : 0 < -α := neg_pos.mpr hα
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have h_id : 1 - 2 * Real.pi * (-α / R ^ 2) * cIR / 3 =
      (2 * Real.pi * (-α) * cIR / 3) * ((2 * Real.pi * (-α) * cIR / 3)⁻¹ - (R ^ 2)⁻¹) := by
    field_simp [hR2.ne', hT.ne', hα.ne]
    ring
  rw [h_id, mul_neg_iff]
  constructor
  · rintro (⟨_, hsub⟩ | ⟨hTneg, _⟩)
    · exact (inv_lt_inv₀ hT hR2).mp (sub_neg.mp hsub)
    · linarith
  · intro hlt
    left
    exact ⟨hT, sub_neg.mpr ((inv_lt_inv₀ hT hR2).mpr hlt)⟩

/-- Counterexample showing that omitting `cIR` from the UV singularity threshold fails for
`cIR = 1/2`, `α = -1`, and `R = √(π / 2)`. -/
theorem not_singularity_threshold_without_cIR :
    let cIR : ℝ := 1 / 2
    let α : ℝ := -1
    let R : ℝ := Real.sqrt (Real.pi / 2)
    α < 0 ∧ 0 < cIR ∧ 0 < R ∧ R ^ 2 < 2 * Real.pi * |α| / 3 ∧
      0 < 1 - 2 * Real.pi * (-α / R ^ 2) * cIR / 3 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR2 : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  refine ⟨by norm_num, by norm_num, Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
  · rw [hR2, show |(-1 : ℝ)| = 1 by norm_num]
    linarith
  · rw [hR2]
    have hpi0 : Real.pi ≠ 0 := hpi.ne'
    have hval : 1 - 2 * Real.pi * (-(-1 : ℝ) / (Real.pi / 2)) * (1 / 2 : ℝ) / 3 = 1 / 3 := by
      field_simp [hpi0]
      norm_num
    rw [hval]
    norm_num

/-! ### Section 4.1: Massless TBA and pure `T\bar{T}_1` reduction -/

/-- Pure `T\bar{T}_1` right-left massless CDD factor `S^{RL}_{ab}(θ)`. -/
def ttbar1SRL (α₁ ma mb θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((-(α₁ * ma * mb) / 2 : ℝ) : ℂ) * Complex.exp θ))

theorem ttbar1SRL_def (α₁ ma mb θ : ℝ) :
    ttbar1SRL α₁ ma mb θ =
      Complex.exp (Complex.I * (((-(α₁ * ma * mb) / 2 : ℝ) : ℂ) * Complex.exp θ)) := (rfl)

@[simp]
theorem ttbar1SRL_apply (α₁ ma mb θ : ℝ) :
    ttbar1SRL α₁ ma mb θ =
      Complex.exp (Complex.I * (((-(α₁ * ma * mb) / 2 : ℝ) : ℂ) * Complex.exp θ)) := (rfl)

/-- Pure `T\bar{T}_1` left-right massless CDD factor `S^{LR}_{ab}(θ)`. -/
def ttbar1SLR (α₁ ma mb θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((-(α₁ * ma * mb) / 2 : ℝ) : ℂ) * Complex.exp (-θ)))

theorem ttbar1SLR_def (α₁ ma mb θ : ℝ) :
    ttbar1SLR α₁ ma mb θ =
      Complex.exp (-Complex.I * (((-(α₁ * ma * mb) / 2 : ℝ) : ℂ) * Complex.exp (-θ))) := (rfl)

@[simp]
theorem ttbar1SLR_apply (α₁ ma mb θ : ℝ) :
    ttbar1SLR α₁ ma mb θ =
      Complex.exp (-Complex.I * (((-(α₁ * ma * mb) / 2 : ℝ) : ℂ) * Complex.exp (-θ))) := (rfl)

/-- Crossing/unitarity relation `S^{LR}_{ab}(θ) * S^{RL}_{ab}(-θ) = 1`. -/
theorem ttbar1SLR_mul_ttbar1SRL_neg (α₁ ma mb θ : ℝ) :
    ttbar1SLR α₁ ma mb θ * ttbar1SRL α₁ ma mb (-θ) = 1 := by
  rw [ttbar1SLR_apply, ttbar1SRL_apply, ← Complex.exp_add]
  simp

private lemma hasDerivAt_complex_exp_ofReal (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (t : ℂ)) (Complex.exp (θ : ℂ)) θ :=
  (Complex.hasDerivAt_exp (θ : ℂ)).comp_ofReal

/-- Logarithmic derivative `-i ∂_θ log S^{RL}_{ab}(θ)` yields `-(α₁ * ma * mb) / 2 * exp θ`. -/
theorem ttbar1SRL_logDeriv (α₁ ma mb θ : ℝ) :
    -Complex.I * deriv (ttbar1SRL α₁ ma mb) θ / ttbar1SRL α₁ ma mb θ =
      ((-(α₁ * ma * mb) / 2 * Real.exp θ : ℝ) : ℂ) := by
  set c : ℂ := Complex.I * ((-(α₁ * ma * mb) / 2 : ℝ) : ℂ)
  have hphase : HasDerivAt (fun t : ℝ ↦ c * Complex.exp (t : ℂ))
      (c * Complex.exp (θ : ℂ)) θ :=
    (hasDerivAt_complex_exp_ofReal θ).const_mul c
  have hS : HasDerivAt (ttbar1SRL α₁ ma mb)
      (Complex.exp (c * Complex.exp (θ : ℂ)) * (c * Complex.exp (θ : ℂ))) θ := by
    have hfun : ttbar1SRL α₁ ma mb = fun t : ℝ ↦ Complex.exp (c * Complex.exp (t : ℂ)) := by
      ext t
      rw [ttbar1SRL_apply]
      simp [c, mul_assoc]
    rw [hfun]
    exact (Complex.hasDerivAt_exp (c * Complex.exp (θ : ℂ))).comp θ hphase
  have hSval : Complex.exp (c * Complex.exp (θ : ℂ)) = ttbar1SRL α₁ ma mb θ := by
    rw [ttbar1SRL_apply]
    simp [c, mul_assoc]
  rw [hS.deriv, hSval]
  have hne : ttbar1SRL α₁ ma mb θ ≠ 0 := Complex.exp_ne_zero _
  field_simp [hne]
  simp only [c]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (↑α₁ * ↑ma * ↑mb * Complex.exp (θ : ℂ) / 2) * hI

/-- Logarithmic derivative `-i ∂_θ log S^{LR}_{ab}(θ)` yields `-(α₁ * ma * mb) / 2 * exp(-θ)`. -/
theorem ttbar1SLR_logDeriv (α₁ ma mb θ : ℝ) :
    -Complex.I * deriv (ttbar1SLR α₁ ma mb) θ / ttbar1SLR α₁ ma mb θ =
      ((-(α₁ * ma * mb) / 2 * Real.exp (-θ) : ℝ) : ℂ) := by
  set c : ℂ := -Complex.I * ((-(α₁ * ma * mb) / 2 : ℝ) : ℂ)
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) θ := (hasDerivAt_id θ).neg
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((-t : ℝ) : ℂ))
      (-Complex.exp ((-θ : ℝ) : ℂ)) θ :=
    ((Complex.hasDerivAt_exp ((-θ : ℝ) : ℂ)).scomp θ hneg.ofReal_comp).congr_deriv
      (by simp)
  have hphase : HasDerivAt (fun t : ℝ ↦ c * Complex.exp ((-t : ℝ) : ℂ))
      (c * (-Complex.exp ((-θ : ℝ) : ℂ))) θ :=
    hexp.const_mul c
  have hS : HasDerivAt (ttbar1SLR α₁ ma mb)
      (Complex.exp (c * Complex.exp ((-θ : ℝ) : ℂ)) *
        (c * (-Complex.exp ((-θ : ℝ) : ℂ)))) θ := by
    have hfun : ttbar1SLR α₁ ma mb =
        fun t : ℝ ↦ Complex.exp (c * Complex.exp ((-t : ℝ) : ℂ)) := by
      ext t
      rw [ttbar1SLR_apply]
      simp [c, mul_assoc]
    rw [hfun]
    exact (Complex.hasDerivAt_exp (c * Complex.exp ((-θ : ℝ) : ℂ))).comp θ hphase
  have hSval : Complex.exp (c * Complex.exp ((-θ : ℝ) : ℂ)) = ttbar1SLR α₁ ma mb θ := by
    rw [ttbar1SLR_apply]
    simp [c, mul_assoc]
  rw [hS.deriv, hSval]
  have hne : ttbar1SLR α₁ ma mb θ ≠ 0 := Complex.exp_ne_zero _
  field_simp [hne]
  simp only [c]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (↑α₁ * ↑ma * ↑mb * Complex.exp (-(θ : ℂ)) / 2) * hI

/-- Fermionic TBA pseudo-energy weight function `L(x) = log (1 + exp (-x))`. -/
def tbaL (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

theorem tbaL_def (x : ℝ) : tbaL x = Real.log (1 + Real.exp (-x)) := (rfl)

@[simp]
theorem tbaL_apply (x : ℝ) : tbaL x = Real.log (1 + Real.exp (-x)) := (rfl)

/-- Massless TBA convolution `(G ⋆ L)(θ) = ∫ θ', G (θ - θ') * L θ' / (2 * π)`. -/
def tbaConv (G L : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ θ' : ℝ, G (θ - θ') * L θ' / (2 * Real.pi)

theorem tbaConv_def (G L : ℝ → ℝ) (θ : ℝ) :
    tbaConv G L θ = ∫ θ' : ℝ, G (θ - θ') * L θ' / (2 * Real.pi) := (rfl)

@[simp]
theorem tbaConv_apply (G L : ℝ → ℝ) (θ : ℝ) :
    tbaConv G L θ = ∫ θ' : ℝ, G (θ - θ') * L θ' / (2 * Real.pi) := (rfl)

theorem tbaConv_zero (L : ℝ → ℝ) (θ : ℝ) : tbaConv (fun _ ↦ 0) L θ = 0 := by
  simp [tbaConv_apply]

/-- Solution predicate for the coupled massless TBA equations with explicit convolution
integrability hypotheses. -/
def IsMasslessTBASolution {n : ℕ} (mhat : Fin n → ℝ) (R : ℝ)
    (GRR GLL GRL GLR : Fin n → Fin n → ℝ → ℝ) (εR εL : Fin n → ℝ → ℝ) : Prop :=
  (∀ a θ, εR a θ = mhat a * R / 2 * Real.exp θ -
      ∑ b, (tbaConv (GRR a b) (fun θ' ↦ tbaL (εR b θ')) θ +
        tbaConv (GRL a b) (fun θ' ↦ tbaL (εL b θ')) θ)) ∧
  (∀ a θ, εL a θ = mhat a * R / 2 * Real.exp (-θ) -
      ∑ b, (tbaConv (GLL a b) (fun θ' ↦ tbaL (εL b θ')) θ +
        tbaConv (GLR a b) (fun θ' ↦ tbaL (εR b θ')) θ)) ∧
  (∀ a b θ, Integrable (fun θ' ↦ GRR a b (θ - θ') * tbaL (εR b θ') / (2 * Real.pi))) ∧
  (∀ a b θ, Integrable (fun θ' ↦ GRL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi))) ∧
  (∀ a b θ, Integrable (fun θ' ↦ GLL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi))) ∧
  (∀ a b θ, Integrable (fun θ' ↦ GLR a b (θ - θ') * tbaL (εR b θ') / (2 * Real.pi)))

theorem isMasslessTBASolution_def {n : ℕ} (mhat : Fin n → ℝ) (R : ℝ)
    (GRR GLL GRL GLR : Fin n → Fin n → ℝ → ℝ) (εR εL : Fin n → ℝ → ℝ) :
    IsMasslessTBASolution mhat R GRR GLL GRL GLR εR εL =
      ((∀ a θ, εR a θ = mhat a * R / 2 * Real.exp θ -
          ∑ b, (tbaConv (GRR a b) (fun θ' ↦ tbaL (εR b θ')) θ +
            tbaConv (GRL a b) (fun θ' ↦ tbaL (εL b θ')) θ)) ∧
      (∀ a θ, εL a θ = mhat a * R / 2 * Real.exp (-θ) -
          ∑ b, (tbaConv (GLL a b) (fun θ' ↦ tbaL (εL b θ')) θ +
            tbaConv (GLR a b) (fun θ' ↦ tbaL (εR b θ')) θ)) ∧
      (∀ a b θ, Integrable (fun θ' ↦ GRR a b (θ - θ') * tbaL (εR b θ') / (2 * Real.pi))) ∧
      (∀ a b θ, Integrable (fun θ' ↦ GRL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi))) ∧
      (∀ a b θ, Integrable (fun θ' ↦ GLL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi))) ∧
      (∀ a b θ, Integrable (fun θ' ↦ GLR a b (θ - θ') * tbaL (εR b θ') / (2 * Real.pi)))) :=
  (rfl)

@[simp]
theorem isMasslessTBASolution_iff {n : ℕ} (mhat : Fin n → ℝ) (R : ℝ)
    (GRR GLL GRL GLR : Fin n → Fin n → ℝ → ℝ) (εR εL : Fin n → ℝ → ℝ) :
    IsMasslessTBASolution mhat R GRR GLL GRL GLR εR εL ↔
      ((∀ a θ, εR a θ = mhat a * R / 2 * Real.exp θ -
          ∑ b, (tbaConv (GRR a b) (fun θ' ↦ tbaL (εR b θ')) θ +
            tbaConv (GRL a b) (fun θ' ↦ tbaL (εL b θ')) θ)) ∧
      (∀ a θ, εL a θ = mhat a * R / 2 * Real.exp (-θ) -
          ∑ b, (tbaConv (GLL a b) (fun θ' ↦ tbaL (εL b θ')) θ +
            tbaConv (GLR a b) (fun θ' ↦ tbaL (εR b θ')) θ)) ∧
      (∀ a b θ, Integrable (fun θ' ↦ GRR a b (θ - θ') * tbaL (εR b θ') / (2 * Real.pi))) ∧
      (∀ a b θ, Integrable (fun θ' ↦ GRL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi))) ∧
      (∀ a b θ, Integrable (fun θ' ↦ GLL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi))) ∧
      (∀ a b θ, Integrable (fun θ' ↦ GLR a b (θ - θ') * tbaL (εR b θ') / (2 * Real.pi)))) :=
  Iff.rfl

/-- Ground-state energy functional `E_0(R)` from the massless TBA pseudo-energies. -/
def tbaGroundEnergy {n : ℕ} (mhat : Fin n → ℝ) (εR εL : Fin n → ℝ → ℝ) : ℝ :=
  -∑ a, (mhat a / (4 * Real.pi)) *
    ∫ θ : ℝ, (Real.exp θ * tbaL (εR a θ) + Real.exp (-θ) * tbaL (εL a θ))

theorem tbaGroundEnergy_def {n : ℕ} (mhat : Fin n → ℝ) (εR εL : Fin n → ℝ → ℝ) :
    tbaGroundEnergy mhat εR εL =
      -∑ a, (mhat a / (4 * Real.pi)) *
        ∫ θ : ℝ, (Real.exp θ * tbaL (εR a θ) + Real.exp (-θ) * tbaL (εL a θ)) := (rfl)

@[simp]
theorem tbaGroundEnergy_apply {n : ℕ} (mhat : Fin n → ℝ) (εR εL : Fin n → ℝ → ℝ) :
    tbaGroundEnergy mhat εR εL =
      -∑ a, (mhat a / (4 * Real.pi)) *
        ∫ θ : ℝ, (Real.exp θ * tbaL (εR a θ) + Real.exp (-θ) * tbaL (εL a θ)) := (rfl)

private lemma integral_comp_neg_real (f : ℝ → ℝ) :
    (∫ θ : ℝ, f (-θ)) = ∫ θ : ℝ, f θ := by
  have hemb : MeasurableEmbedding (fun θ : ℝ ↦ -θ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  calc
    (∫ θ : ℝ, f (-θ)) = ∫ θ : ℝ, f θ ∂(Measure.map (fun θ : ℝ ↦ -θ) volume) :=
      (hemb.integral_map f).symm
    _ = ∫ θ : ℝ, f θ := by rw [Measure.map_neg_eq_self (volume : Measure ℝ)]

private lemma integrable_comp_neg_iff_real (f : ℝ → ℝ) :
    Integrable (fun θ : ℝ ↦ f (-θ)) ↔ Integrable f := by
  have hemb : MeasurableEmbedding (fun θ : ℝ ↦ -θ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have h1 : Integrable (fun θ : ℝ ↦ f (-θ)) ↔
      Integrable f (Measure.map (fun θ : ℝ ↦ -θ) volume) :=
    hemb.integrable_map_iff.symm
  rwa [Measure.map_neg_eq_self (volume : Measure ℝ)] at h1

/-- Reflection symmetry of the massless TBA system: if `GLL = GRR`, `GRR` is even, and
`GLR(θ) = GRL(-θ)`, then `(εL(-·), εR(-·))` also solves the TBA system. -/
theorem IsMasslessTBASolution.flip {n : ℕ} {mhat : Fin n → ℝ} {R : ℝ}
    {GRR GLL GRL GLR : Fin n → Fin n → ℝ → ℝ} {εR εL : Fin n → ℝ → ℝ}
    (hGRR_GLL : GLL = GRR) (hGRR_even : ∀ a b θ, GRR a b (-θ) = GRR a b θ)
    (hGLR : ∀ a b θ, GLR a b θ = GRL a b (-θ))
    (hsol : IsMasslessTBASolution mhat R GRR GLL GRL GLR εR εL) :
    IsMasslessTBASolution mhat R GRR GLL GRL GLR
      (fun a θ ↦ εL a (-θ)) (fun a θ ↦ εR a (-θ)) := by
  rcases (isMasslessTBASolution_iff _ _ _ _ _ _ _ _).mp hsol with
    ⟨hR, hL, hiRR, hiRL, hiLL, hiLR⟩
  refine (isMasslessTBASolution_iff _ _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a θ
    rw [hL a (-θ), neg_neg]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    · rw [tbaConv_apply, tbaConv_apply, ← integral_comp_neg_real]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
      dsimp only
      rw [hGRR_GLL, show -θ - (-θ') = -(θ - θ') by ring, hGRR_even]
    · rw [tbaConv_apply, tbaConv_apply, ← integral_comp_neg_real]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
      dsimp only
      rw [show -θ - (-θ') = -(θ - θ') by ring, hGLR, neg_neg]
  · intro a θ
    rw [hR a (-θ)]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    · rw [tbaConv_apply, tbaConv_apply, ← integral_comp_neg_real]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
      dsimp only
      rw [hGRR_GLL, show -θ - (-θ') = -(θ - θ') by ring, hGRR_even]
    · rw [tbaConv_apply, tbaConv_apply, ← integral_comp_neg_real]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
      dsimp only
      rw [hGLR, show -θ - (-θ') = -(θ - θ') by ring]
  · intro a b θ
    rw [← integrable_comp_neg_iff_real]
    have hfun : (fun θ' : ℝ ↦ GRR a b (θ - -θ') * tbaL (εL b (- -θ')) / (2 * Real.pi)) =
        fun θ' ↦ GLL a b (-θ - θ') * tbaL (εL b θ') / (2 * Real.pi) := by
      ext θ'
      rw [hGRR_GLL, show θ - -θ' = -(-θ - θ') by ring, hGRR_even, neg_neg]
    rw [hfun]
    exact hiLL a b (-θ)
  · intro a b θ
    rw [← integrable_comp_neg_iff_real]
    have hfun : (fun θ' : ℝ ↦ GRL a b (θ - -θ') * tbaL (εR b (- -θ')) / (2 * Real.pi)) =
        fun θ' ↦ GLR a b (-θ - θ') * tbaL (εR b θ') / (2 * Real.pi) := by
      ext θ'
      rw [show θ - -θ' = -(-θ - θ') by ring, ← hGLR, neg_neg]
    rw [hfun]
    exact hiLR a b (-θ)
  · intro a b θ
    rw [← integrable_comp_neg_iff_real]
    have hfun : (fun θ' : ℝ ↦ GLL a b (θ - -θ') * tbaL (εR b (- -θ')) / (2 * Real.pi)) =
        fun θ' ↦ GRR a b (-θ - θ') * tbaL (εR b θ') / (2 * Real.pi) := by
      ext θ'
      rw [hGRR_GLL, show θ - -θ' = -(-θ - θ') by ring, hGRR_even, neg_neg]
    rw [hfun]
    exact hiRR a b (-θ)
  · intro a b θ
    rw [← integrable_comp_neg_iff_real]
    have hfun : (fun θ' : ℝ ↦ GLR a b (θ - -θ') * tbaL (εL b (- -θ')) / (2 * Real.pi)) =
        fun θ' ↦ GRL a b (-θ - θ') * tbaL (εL b θ') / (2 * Real.pi) := by
      ext θ'
      rw [hGLR, show -(θ - -θ') = -θ - θ' by ring, neg_neg]
    rw [hfun]
    exact hiRL a b (-θ)

/-- Under left-right reflection symmetry `εL a θ = εR a (-θ)`, the left and right
contributions to `tbaGroundEnergy` are equal. -/
theorem tbaGroundEnergy_eq_twice_right {n : ℕ} (mhat : Fin n → ℝ) (εR εL : Fin n → ℝ → ℝ)
    (hε : ∀ a θ, εL a θ = εR a (-θ))
    (hint : ∀ a, Integrable (fun θ : ℝ ↦ Real.exp θ * tbaL (εR a θ))) :
    tbaGroundEnergy mhat εR εL =
      -∑ a, (mhat a / (2 * Real.pi)) * ∫ θ : ℝ, Real.exp θ * tbaL (εR a θ) := by
  rw [tbaGroundEnergy_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hintR := hint a
  have hintL : Integrable (fun θ : ℝ ↦ Real.exp (-θ) * tbaL (εL a θ)) := by
    have hfun : (fun θ : ℝ ↦ Real.exp (-θ) * tbaL (εL a θ)) =
        fun θ ↦ Real.exp (-θ) * tbaL (εR a (-θ)) := by
      ext θ
      rw [hε a θ]
    rw [hfun]
    exact (integrable_comp_neg_iff_real (fun θ ↦ Real.exp θ * tbaL (εR a θ))).mpr hintR
  have heqL : (∫ θ : ℝ, Real.exp (-θ) * tbaL (εL a θ)) =
      ∫ θ : ℝ, Real.exp θ * tbaL (εR a θ) := by
    have hfun : (fun θ : ℝ ↦ Real.exp (-θ) * tbaL (εL a θ)) =
        fun θ ↦ Real.exp (-θ) * tbaL (εR a (-θ)) := by
      ext θ
      rw [hε a θ]
    rw [hfun]
    exact integral_comp_neg_real (fun θ ↦ Real.exp θ * tbaL (εR a θ))
  rw [integral_add hintR hintL, heqL, ← two_mul]
  ring

private lemma ttbar1_right_integrable {n : ℕ} {mhat : Fin n → ℝ} {α₁ : ℝ}
    {GRL : Fin n → Fin n → ℝ → ℝ} {εR εL : Fin n → ℝ → ℝ}
    (hGRL : ∀ a b θ, GRL a b θ = -(α₁ * mhat a * mhat b) / 2 * Real.exp θ)
    (hεL : ∀ a θ, εL a θ = εR a (-θ))
    (hiRL : ∀ a b θ, Integrable (fun θ' ↦ GRL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi)))
    {a b : Fin n} (hcoeff : α₁ * mhat a * mhat b ≠ 0) :
    Integrable (fun θ : ℝ ↦ Real.exp θ * tbaL (εR b θ)) := by
  have hi0 := hiRL a b 0
  have hfun : (fun θ' : ℝ ↦ GRL a b (0 - θ') * tbaL (εL b θ') / (2 * Real.pi)) =
      fun θ' ↦ (-(α₁ * mhat a * mhat b) / (4 * Real.pi)) *
        (Real.exp (-θ') * tbaL (εR b (-θ'))) := by
    ext θ'
    rw [hGRL, zero_sub, hεL b θ']
    ring
  rw [hfun] at hi0
  have hc0 : -(α₁ * mhat a * mhat b) / (4 * Real.pi) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hcoeff) (mul_ne_zero (by norm_num) Real.pi_pos.ne')
  have hneg := (integrable_const_mul_iff (Ne.isUnit hc0) _).mp hi0
  exact (integrable_comp_neg_iff_real (fun θ ↦ Real.exp θ * tbaL (εR b θ))).mp hneg

private lemma ttbar1_conv_RL_eq {n : ℕ} {mhat : Fin n → ℝ} {α₁ : ℝ}
    {GRL : Fin n → Fin n → ℝ → ℝ} {εR εL : Fin n → ℝ → ℝ}
    (hGRL : ∀ a b θ, GRL a b θ = -(α₁ * mhat a * mhat b) / 2 * Real.exp θ)
    (hεL : ∀ a θ, εL a θ = εR a (-θ))
    (hiRL : ∀ a b θ, Integrable (fun θ' ↦ GRL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi)))
    (a b : Fin n) (θ : ℝ) :
    tbaConv (GRL a b) (fun θ' ↦ tbaL (εL b θ')) θ =
      (mhat a * α₁ / 2 * Real.exp θ) * (-(mhat b / (4 * Real.pi)) *
        ∫ θ' : ℝ, (Real.exp θ' * tbaL (εR b θ') + Real.exp (-θ') * tbaL (εL b θ'))) := by
  by_cases hcoeff : α₁ * mhat a * mhat b = 0
  · have hGRL0 : ∀ θ', GRL a b θ' = 0 := fun θ' ↦ by rw [hGRL, hcoeff]; ring
    rw [tbaConv_apply]
    simp only [hGRL0, zero_mul, zero_div, integral_zero]
    rcases mul_eq_zero.mp hcoeff with ha1 | hm
    · rcases mul_eq_zero.mp ha1 with hα | hma
      · simp [hα]
      · simp [hma]
    · simp [hm]
  · have hintR := ttbar1_right_integrable hGRL hεL hiRL hcoeff
    have hintL : Integrable (fun θ' : ℝ ↦ Real.exp (-θ') * tbaL (εL b θ')) := by
      have hfun : (fun θ' : ℝ ↦ Real.exp (-θ') * tbaL (εL b θ')) =
          fun θ' ↦ Real.exp (-θ') * tbaL (εR b (-θ')) := by
        ext θ'
        rw [hεL b θ']
      rw [hfun]
      exact (integrable_comp_neg_iff_real (fun θ' ↦ Real.exp θ' * tbaL (εR b θ'))).mpr hintR
    have heqL : (∫ θ' : ℝ, Real.exp (-θ') * tbaL (εL b θ')) =
        ∫ θ' : ℝ, Real.exp θ' * tbaL (εR b θ') := by
      have hfun : (fun θ' : ℝ ↦ Real.exp (-θ') * tbaL (εL b θ')) =
          fun θ' ↦ Real.exp (-θ') * tbaL (εR b (-θ')) := by
        ext θ'
        rw [hεL b θ']
      rw [hfun]
      exact integral_comp_neg_real (fun θ' ↦ Real.exp θ' * tbaL (εR b θ'))
    rw [tbaConv_apply]
    have hfun : (fun θ' : ℝ ↦ GRL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi)) =
        fun θ' ↦ (-(α₁ * mhat a * mhat b) / (4 * Real.pi) * Real.exp θ) *
          (Real.exp (-θ') * tbaL (εL b θ')) := by
      ext θ'
      rw [hGRL, sub_eq_add_neg, Real.exp_add]
      ring
    rw [hfun, integral_const_mul, integral_add hintR hintL, heqL, ← two_mul]
    ring

private lemma ttbar1_conv_LR_eq {n : ℕ} {mhat : Fin n → ℝ} {α₁ : ℝ}
    {GRL GLR : Fin n → Fin n → ℝ → ℝ} {εR εL : Fin n → ℝ → ℝ}
    (hGRL : ∀ a b θ, GRL a b θ = -(α₁ * mhat a * mhat b) / 2 * Real.exp θ)
    (hGLR : ∀ a b θ, GLR a b θ = GRL a b (-θ))
    (hεL : ∀ a θ, εL a θ = εR a (-θ))
    (hiRL : ∀ a b θ, Integrable (fun θ' ↦ GRL a b (θ - θ') * tbaL (εL b θ') / (2 * Real.pi)))
    (a b : Fin n) (θ : ℝ) :
    tbaConv (GLR a b) (fun θ' ↦ tbaL (εR b θ')) θ =
      (mhat a * α₁ / 2 * Real.exp (-θ)) * (-(mhat b / (4 * Real.pi)) *
        ∫ θ' : ℝ, (Real.exp θ' * tbaL (εR b θ') + Real.exp (-θ') * tbaL (εL b θ'))) := by
  by_cases hcoeff : α₁ * mhat a * mhat b = 0
  · have hGLR0 : ∀ θ', GLR a b θ' = 0 := fun θ' ↦ by rw [hGLR, hGRL, hcoeff]; ring
    rw [tbaConv_apply]
    simp only [hGLR0, zero_mul, zero_div, integral_zero]
    rcases mul_eq_zero.mp hcoeff with ha1 | hm
    · rcases mul_eq_zero.mp ha1 with hα | hma
      · simp [hα]
      · simp [hma]
    · simp [hm]
  · have hintR := ttbar1_right_integrable hGRL hεL hiRL hcoeff
    have hintL : Integrable (fun θ' : ℝ ↦ Real.exp (-θ') * tbaL (εL b θ')) := by
      have hfun : (fun θ' : ℝ ↦ Real.exp (-θ') * tbaL (εL b θ')) =
          fun θ' ↦ Real.exp (-θ') * tbaL (εR b (-θ')) := by
        ext θ'
        rw [hεL b θ']
      rw [hfun]
      exact (integrable_comp_neg_iff_real (fun θ' ↦ Real.exp θ' * tbaL (εR b θ'))).mpr hintR
    have heqL : (∫ θ' : ℝ, Real.exp (-θ') * tbaL (εL b θ')) =
        ∫ θ' : ℝ, Real.exp θ' * tbaL (εR b θ') := by
      have hfun : (fun θ' : ℝ ↦ Real.exp (-θ') * tbaL (εL b θ')) =
          fun θ' ↦ Real.exp (-θ') * tbaL (εR b (-θ')) := by
        ext θ'
        rw [hεL b θ']
      rw [hfun]
      exact integral_comp_neg_real (fun θ' ↦ Real.exp θ' * tbaL (εR b θ'))
    rw [tbaConv_apply]
    have hfun : (fun θ' : ℝ ↦ GLR a b (θ - θ') * tbaL (εR b θ') / (2 * Real.pi)) =
        fun θ' ↦ (-(α₁ * mhat a * mhat b) / (4 * Real.pi) * Real.exp (-θ)) *
          (Real.exp θ' * tbaL (εR b θ')) := by
      ext θ'
      rw [hGLR, hGRL, show -(θ - θ') = -θ + θ' by ring, Real.exp_add]
      ring
    rw [hfun, integral_const_mul, integral_add hintR hintL, heqL, ← two_mul]
    ring

/-- Under a pure `T\bar{T}_1` deformation, the massless TBA system reduces identically to the
undeformed CFT TBA system at the shifted radius `R - α₁ * E₀` (with no factor of `2π`). -/
theorem ttbar1_shifted_radius {n : ℕ} {mhat : Fin n → ℝ} {R α₁ : ℝ}
    {GRR GLL GRL GLR : Fin n → Fin n → ℝ → ℝ} {εR εL : Fin n → ℝ → ℝ}
    (hGRL : ∀ a b θ, GRL a b θ = -(α₁ * mhat a * mhat b) / 2 * Real.exp θ)
    (hGLR : ∀ a b θ, GLR a b θ = GRL a b (-θ))
    (hεL : ∀ a θ, εL a θ = εR a (-θ))
    (hsol : IsMasslessTBASolution mhat R GRR GLL GRL GLR εR εL) :
    IsMasslessTBASolution mhat (R - α₁ * tbaGroundEnergy mhat εR εL)
      GRR GLL (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) εR εL := by
  rcases (isMasslessTBASolution_iff _ _ _ _ _ _ _ _).mp hsol with
    ⟨hR, hL, hiRR, hiRL, hiLL, _⟩
  refine (isMasslessTBASolution_iff _ _ _ _ _ _ _ _).mpr ⟨?_, ?_, hiRR, ?_, hiLL, ?_⟩
  · intro a θ
    have hsum : ∑ b, tbaConv (GRL a b) (fun θ' ↦ tbaL (εL b θ')) θ =
        (mhat a * α₁ / 2 * Real.exp θ) * tbaGroundEnergy mhat εR εL := by
      simp_rw [ttbar1_conv_RL_eq hGRL hεL hiRL a _ θ, ← Finset.mul_sum, neg_mul,
        Finset.sum_neg_distrib, tbaGroundEnergy_apply]
    rw [hR a θ]
    simp_rw [tbaConv_zero, add_zero, Finset.sum_add_distrib]
    rw [hsum]
    ring
  · intro a θ
    have hsum : ∑ b, tbaConv (GLR a b) (fun θ' ↦ tbaL (εR b θ')) θ =
        (mhat a * α₁ / 2 * Real.exp (-θ)) * tbaGroundEnergy mhat εR εL := by
      simp_rw [ttbar1_conv_LR_eq hGRL hGLR hεL hiRL a _ θ, ← Finset.mul_sum, neg_mul,
        Finset.sum_neg_distrib, tbaGroundEnergy_apply]
    rw [hL a θ]
    simp_rw [tbaConv_zero, add_zero, Finset.sum_add_distrib]
    rw [hsum]
    ring
  · intro a b θ
    simp
  · intro a b θ
    simp

/-- Non-vacuity witness: free massless TBA system (`GRR = GLL = GRL = GLR = 0`) is inhabited
for nonzero mass parameters and positive radius. -/
theorem isMasslessTBASolution_free_witness (R : ℝ) :
    let mhat : Fin 1 → ℝ := fun _ ↦ 1
    let εR : Fin 1 → ℝ → ℝ := fun _ θ ↦ 1 / 2 * R * Real.exp θ
    let εL : Fin 1 → ℝ → ℝ := fun _ θ ↦ 1 / 2 * R * Real.exp (-θ)
    (∀ a θ, εL a θ = εR a (-θ)) ∧
      IsMasslessTBASolution mhat R
        (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) εR εL := by
  dsimp only
  refine ⟨fun _ _ ↦ rfl, (isMasslessTBASolution_iff _ _ _ _ _ _ _ _).mpr ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ θ
    simp
    ring
  · intro _ θ
    simp
    ring
  all_goals
    intro _ _ _
    simp

/-- Characterization of the two algebraic branches of the shifted-radius equation
`E₀ = -(π * cIR) / (6 * (R - α₁ * E₀))`. -/
theorem ttbar1_quadratic_branches {cIR α₁ R E₀ : ℝ} (hR : 0 < R)
    (hdisc : 0 < 1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))
    (hden : R - α₁ * E₀ ≠ 0)
    (heq : E₀ = -(Real.pi * cIR) / (6 * (R - α₁ * E₀))) :
    R - α₁ * E₀ = R * (1 + Real.sqrt (1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))) / 2 ∨
      R - α₁ * E₀ = R * (1 - Real.sqrt (1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))) / 2 := by
  set S := Real.sqrt (1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))
  set y := R - α₁ * E₀
  have hSsq : S ^ 2 = 1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2) := Real.sq_sqrt hdisc.le
  have hy2 : y ^ 2 - R * y = α₁ * Real.pi * cIR / 6 := by
    have h6y : 6 * y ≠ 0 := mul_ne_zero (by norm_num) hden
    have hprod : 6 * E₀ * y = -(Real.pi * cIR) := by
      rw [heq]
      field_simp [hden]
    calc
      y ^ 2 - R * y = -(α₁ * E₀) * y := by dsimp [y]; ring
      _ = -(α₁ / 6) * (6 * E₀ * y) := by ring
      _ = -(α₁ / 6) * -(Real.pi * cIR) := by rw [hprod]
      _ = α₁ * Real.pi * cIR / 6 := by ring
  have hsq : (y - R / 2) ^ 2 = (R * S / 2) ^ 2 := by
    calc
      (y - R / 2) ^ 2 = (y ^ 2 - R * y) + R ^ 2 / 4 := by ring
      _ = α₁ * Real.pi * cIR / 6 + R ^ 2 / 4 := by rw [hy2]
      _ = R ^ 2 * (1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2)) / 4 := by
            field_simp [hR.ne']
            ring
      _ = R ^ 2 * S ^ 2 / 4 := by rw [← hSsq]
      _ = (R * S / 2) ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
  · left; linarith
  · right; linarith

/-- Under the physical branch condition `R / 2 ≤ R - α₁ * E₀`, the shifted-radius energy
equation uniquely reproduces the Burgers formula. -/
theorem ttbar1_reproduces_burgers {cIR α₁ R E₀ : ℝ} (hR : 0 < R)
    (hdisc : 0 < 1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))
    (hbranch : R / 2 ≤ R - α₁ * E₀)
    (heq : E₀ = -(Real.pi * cIR) / (6 * (R - α₁ * E₀))) :
    E₀ = burgersEnergy cIR α₁ R := by
  have hden : R - α₁ * E₀ ≠ 0 := by linarith
  have hS : 0 < Real.sqrt (1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2)) :=
    Real.sqrt_pos.mpr hdisc
  rcases ttbar1_quadratic_branches hR hdisc hden heq with hplus | hminus
  · have hshift := burgersEnergy_shift_eq hR hdisc.le
    rw [heq, hplus, ← hshift]
    exact (burgersEnergy_quadratic hR hdisc).1.symm
  · exfalso
    have hlt : R * (1 - Real.sqrt (1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))) / 2 < R / 2 := by
      nlinarith
    linarith

/-- For `α₁ ≥ 0` and `E₀ ≤ 0`, the physical branch condition `R / 2 ≤ R - α₁ * E₀` holds
automatically, so `E₀` equals `burgersEnergy cIR α₁ R`. -/
theorem ttbar1_reproduces_burgers_of_nonneg {cIR α₁ R E₀ : ℝ} (hα : 0 ≤ α₁) (hR : 0 < R)
    (hdisc : 0 < 1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))
    (hE : E₀ ≤ 0) (heq : E₀ = -(Real.pi * cIR) / (6 * (R - α₁ * E₀))) :
    E₀ = burgersEnergy cIR α₁ R := by
  have hbranch : R / 2 ≤ R - α₁ * E₀ := by nlinarith
  exact ttbar1_reproduces_burgers hR hdisc hbranch heq

/-- For `α₁ ≥ 0`, `cIR ≥ 0`, and `0 < R - α₁ * E₀`, the shifted-radius equation uniquely
selects `burgersEnergy cIR α₁ R`. -/
theorem ttbar1_reproduces_burgers_of_nonneg_cIR {cIR α₁ R E₀ : ℝ} (hα : 0 ≤ α₁)
    (hc : 0 ≤ cIR) (hR : 0 < R) (hpos : 0 < R - α₁ * E₀)
    (hdisc : 0 < 1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))
    (heq : E₀ = -(Real.pi * cIR) / (6 * (R - α₁ * E₀))) :
    E₀ = burgersEnergy cIR α₁ R := by
  have hE : E₀ ≤ 0 := by
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  exact ttbar1_reproduces_burgers_of_nonneg hα hR hdisc hE heq

/-- For negative `α₁`, the second quadratic branch can also satisfy `E₀ ≤ 0` and
`0 < R - α₁ * E₀`, explaining why the `1 + √...` branch condition `R / 2 ≤ R - α₁ * E₀` is
needed in general. -/
theorem ttbar1_negative_alpha_spurious_root :
    let cIR : ℝ := 1
    let α₁ : ℝ := -1
    let R : ℝ := 2
    let E₀ : ℝ := -1 - Real.sqrt (1 - Real.pi / 6)
    0 < 1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2) ∧ E₀ ≤ 0 ∧ 0 < R - α₁ * E₀ ∧
      E₀ = -(Real.pi * cIR) / (6 * (R - α₁ * E₀)) ∧ E₀ ≠ burgersEnergy cIR α₁ R := by
  dsimp only
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 6 := by linarith [Real.pi_lt_four]
  have hDpos : 0 < 1 - Real.pi / 6 := by linarith
  have hDlt : 1 - Real.pi / 6 < 1 := by linarith [Real.pi_pos]
  have hSpos : 0 < Real.sqrt (1 - Real.pi / 6) := Real.sqrt_pos.mpr hDpos
  have hSlt : Real.sqrt (1 - Real.pi / 6) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hSsq : Real.sqrt (1 - Real.pi / 6) ^ 2 = 1 - Real.pi / 6 := Real.sq_sqrt hDpos.le
  have hshift_pos : 0 < 2 - (-1 : ℝ) * (-1 - Real.sqrt (1 - Real.pi / 6)) := by linarith
  refine ⟨by linarith, by linarith, hshift_pos, ?_, ?_⟩
  · have h6 : 6 * (2 - (-1 : ℝ) * (-1 - Real.sqrt (1 - Real.pi / 6))) ≠ 0 := by positivity
    rw [eq_div_iff h6]
    nlinarith [hSsq]
  · intro heq
    have hgt := burgersEnergy_shift_gt_half (cIR := 1) (α := -1) (R := 2) (by norm_num)
      (by linarith)
    rw [← heq] at hgt
    linarith

/-- Refutation of the spurious `2π` factor in the literal shifted-radius equation
`E₀ = -(π * cIR) / (6 * (R - 2 * π * α₁ * E₀))`. -/
theorem literal_twoPi_shift_ne_burgers {cIR α₁ R E₀ : ℝ} (hc : cIR ≠ 0) (hα : α₁ ≠ 0)
    (hR : 0 < R) (hdisc : 0 < 1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2))
    (hlit : E₀ = -(Real.pi * cIR) / (6 * (R - 2 * Real.pi * α₁ * E₀))) :
    E₀ ≠ burgersEnergy cIR α₁ R := by
  intro heq
  subst heq
  set E := burgersEnergy cIR α₁ R
  have hE0 : E ≠ 0 := by
    dsimp [E]
    rw [burgersEnergy_apply, scalingCentralCharge_apply, disc_eq]
    have hS1 : 1 + Real.sqrt (1 + 2 * Real.pi * α₁ * cIR / (3 * R ^ 2)) ≠ 0 :=
      (sqrt_add_one_pos _).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hpi (by norm_num)))
      (div_ne_zero (mul_ne_zero (by norm_num) hc) hS1)) hR.ne'
  have hquad := (burgersEnergy_quadratic hR hdisc).1
  have hshift1 : R - α₁ * E ≠ 0 :=
    (lt_trans (by positivity) (burgersEnergy_shift_gt_half hR hdisc)).ne'
  have hshift2 : R - 2 * Real.pi * α₁ * E ≠ 0 := by
    intro h0
    rw [h0, mul_zero, div_zero] at hlit
    exact hE0 hlit
  have hden_eq : 6 * (R - 2 * Real.pi * α₁ * E) = 6 * (R - α₁ * E) := by
    have h1 : E * (6 * (R - 2 * Real.pi * α₁ * E)) = -(Real.pi * cIR) := by
      conv_lhs => arg 1; rw [hlit]
      exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hshift2)
    have hquad' : E = -(Real.pi * cIR) / (6 * (R - α₁ * E)) := hquad
    have h2 : E * (6 * (R - α₁ * E)) = -(Real.pi * cIR) := by
      conv_lhs => arg 1; rw [hquad']
      exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hshift1)
    exact mul_left_cancel₀ hE0 (h1.trans h2.symm)
  have h2pi : 2 * Real.pi = 1 := by
    have hdiff : (2 * Real.pi - 1) * (α₁ * E) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hpi1 | hαE
    · linarith
    · exfalso
      rcases mul_eq_zero.mp hαE with h1 | h2
      · exact hα h1
      · exact hE0 h2
  linarith [Real.pi_gt_three]

/-- Non-vacuous witness of the literal `2π`-shifted equation at `cIR = 1`, `α₁ = 1`, `R = 1`
demonstrating that its physical solution differs from `burgersEnergy 1 1 1`. -/
theorem literal_twoPi_shift_ne_burgers_witness :
    ∃ E₀ : ℝ, E₀ ≤ 0 ∧ 0 < 1 - 2 * Real.pi * 1 * E₀ ∧
      E₀ = -(Real.pi * 1) / (6 * (1 - 2 * Real.pi * 1 * E₀)) ∧
      E₀ ≠ burgersEnergy 1 1 1 := by
  refine ⟨burgersEnergy 1 (2 * Real.pi) 1, ?_, ?_, ?_, ?_⟩
  · rw [burgersEnergy_apply, scalingCentralCharge_apply, div_one]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  · have hdisc2 : 0 < 1 + 2 * Real.pi * (2 * Real.pi) * 1 / (3 * 1 ^ 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hshift := burgersEnergy_shift_gt_half (cIR := 1) (α := 2 * Real.pi) (R := 1)
      one_pos hdisc2
    linarith
  · have hdisc2 : 0 < 1 + 2 * Real.pi * (2 * Real.pi) * 1 / (3 * 1 ^ 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    simpa [mul_assoc] using (burgersEnergy_quadratic one_pos hdisc2).1
  · have hdisc2 : 0 < 1 + 2 * Real.pi * (2 * Real.pi) * 1 / (3 * 1 ^ 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hquad2 := (burgersEnergy_quadratic one_pos hdisc2).1
    have hdisc1 : 0 < 1 + 2 * Real.pi * 1 * 1 / (3 * 1 ^ 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    exact literal_twoPi_shift_ne_burgers one_ne_zero one_ne_zero one_pos hdisc1
      (by simpa [mul_assoc] using hquad2)

end

end Papers.arxiv_2205_10905
