module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07324.FloquetBloch

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Piecewise-Constant Media, Local Defects, and Su–Schrieffer–Heeger Models

Explicit piecewise-constant transfer matrices `T_c(r, l, ω)`, locally perturbed periodic media,
periodic and dislocated Su–Schrieffer–Heeger (SSH) media, SSH interface transfer matrices with
equal-diagonal and zero-diagonal perturbation lemmas (Lemmas 5 and 6), and double-defect
rainbow-filtering transfer matrices.

## Main declarations

* `Papers.arxiv_2202_07324.piecewiseConstTransferMat`,
  `Papers.arxiv_2202_07324.det_piecewiseConstTransferMat`,
  `Papers.arxiv_2202_07324.piecewiseConstTransferMat_mul`,
  `Papers.arxiv_2202_07324.piecewiseConstTransferMat_neg_len`,
  `Papers.arxiv_2202_07324.helmholtzSymmetryMat_mul_piecewiseConstTransferMat`,
  `Papers.arxiv_2202_07324.continuousAt_piecewiseConstTransferMat`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_eq_piecewiseConst`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn`.
* `Papers.arxiv_2202_07324.localPeriodicMedium`, `Papers.arxiv_2202_07324.localDefectMedium`,
  `Papers.arxiv_2202_07324.isPeriodicSymmetricMedium_localPeriodicMedium`,
  `Papers.arxiv_2202_07324.localPointDefectTransferMat`,
  `Papers.arxiv_2202_07324.localDefect_transferMatrix_entries`,
  `Papers.arxiv_2202_07324.localDefect_transferMatrix_sub_apply_zero_zero`.
* `Papers.arxiv_2202_07324.sshUnitCellSpeed`, `Papers.arxiv_2202_07324.sshPeriodicMedium`,
  `Papers.arxiv_2202_07324.isPeriodicSymmetricMedium_sshPeriodicMedium`,
  `Papers.arxiv_2202_07324.sshTransferMat`,
  `Papers.arxiv_2202_07324.exists_band_touching_sshPeriodicMedium_half`,
  `Papers.arxiv_2202_07324.sshDislocatedMedium`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_sshDislocatedMedium_defect`.
* `Papers.arxiv_2202_07324.sshInterfaceMedium`, `Papers.arxiv_2202_07324.sshInterfaceTA`,
  `Papers.arxiv_2202_07324.sshInterfaceTB`, `Papers.arxiv_2202_07324.lem_Tequal_sshInterface`,
  `Papers.arxiv_2202_07324.sshInterfaceTA_apply_zero_zero_eq`,
  `Papers.arxiv_2202_07324.lem_Pzero_sshInterface`,
  `Papers.arxiv_2202_07324.sshInterface_P_diag_eq_zero`.
* `Papers.arxiv_2202_07324.rainbowDoubleDefectTransferMat`,
  `Papers.arxiv_2202_07324.det_rainbowDoubleDefectTransferMat`,
  `Papers.arxiv_2202_07324.rainbowDoubleDefect_secular_iff`.

## Source correspondence

Formalization of `SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`),
Sections 2.5 (, `\eqref{eq:c_defect}`, `\eqref{eq:T_PointDefect}`,
`\eqref{T_piecewise}`, lines 375–459), 2.6 (, `\eqref{eq:c_SSH}`,
`\eqref{eq:c_SSH_dislocated}`, lines 462–576), 3.1, 3.3–3.4 (`\eqref{eq:c_SSH_interface}`, Lemma 5
, Lemma 6 , `\eqref{eq:TA}`, `\eqref{eq:TA_full}`,
lines 598–765), and 4 (, lines 767–781).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

section Helpers

private lemma isInvSqLocIntegrable_of_measurable_bound {c : ℝ → ℝ} (hm : Measurable c)
    {M : ℝ} (hM : ∀ x : ℝ, (c x)⁻¹ ^ 2 ≤ M) : IsInvSqLocIntegrable c := by
  intro a b _
  have hint : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max M 0)).mono'
      (hm.inv.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hM x).trans (le_max_left M 0)
  exact ⟨hint.aestronglyMeasurable, hint⟩

end Helpers

/-! ### 1. Piecewise-Constant Layer Transfer Matrix `T_c(r, l, ω)` -/

section PiecewiseConstTransfer

/-- Layer transfer matrix `T_c(r, l, ω)` of a constant medium `c ≡ r⁻¹` of length `l`. -/
@[expose] noncomputable def piecewiseConstTransferMat (r l ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos (r * l * ω) | 0, 1 => Real.sin (r * l * ω) / (r * ω)
    | 1, 0 => -(r * ω) * Real.sin (r * l * ω) | 1, 1 => Real.cos (r * l * ω)

theorem piecewiseConstTransferMat_def (r l ω : ℝ) :
    piecewiseConstTransferMat r l ω = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos (r * l * ω) | 0, 1 => Real.sin (r * l * ω) / (r * ω)
      | 1, 0 => -(r * ω) * Real.sin (r * l * ω) | 1, 1 => Real.cos (r * l * ω) := rfl

@[simp, grind =] theorem piecewiseConstTransferMat_apply_zero_zero (r l ω : ℝ) :
    piecewiseConstTransferMat r l ω 0 0 = Real.cos (r * l * ω) := rfl

@[simp, grind =] theorem piecewiseConstTransferMat_apply_zero_one (r l ω : ℝ) :
    piecewiseConstTransferMat r l ω 0 1 = Real.sin (r * l * ω) / (r * ω) := rfl

@[simp, grind =] theorem piecewiseConstTransferMat_apply_one_zero (r l ω : ℝ) :
    piecewiseConstTransferMat r l ω 1 0 = -(r * ω) * Real.sin (r * l * ω) := rfl

@[simp, grind =] theorem piecewiseConstTransferMat_apply_one_one (r l ω : ℝ) :
    piecewiseConstTransferMat r l ω 1 1 = Real.cos (r * l * ω) := rfl

@[simp] theorem piecewiseConstTransferMat_zero_len (r ω : ℝ) :
    piecewiseConstTransferMat r 0 ω = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem piecewiseConstTransferMat_diag (r l ω : ℝ) :
    piecewiseConstTransferMat r l ω 0 0 = piecewiseConstTransferMat r l ω 1 1 := rfl

/-- Unimodularity `det T_c(r, l, ω) = 1`. -/
theorem det_piecewiseConstTransferMat (r l ω : ℝ) :
    (piecewiseConstTransferMat r l ω).det = 1 := by
  by_cases h : r * ω = 0
  · have harg : r * l * ω = 0 := by linear_combination l * h
    rw [Matrix.det_fin_two]; simp [harg]
  · have hr : r ≠ 0 := left_ne_zero_of_mul h
    have hω : ω ≠ 0 := right_ne_zero_of_mul h
    rw [Matrix.det_fin_two]; simp only [piecewiseConstTransferMat_apply_zero_zero,
      piecewiseConstTransferMat_apply_zero_one, piecewiseConstTransferMat_apply_one_zero,
      piecewiseConstTransferMat_apply_one_one]; field_simp
    linear_combination Real.cos_sq_add_sin_sq (r * l * ω)

/-- Multiplicative semigroup law `T_c(r, l₁, ω) * T_c(r, l₂, ω) = T_c(r, l₁ + l₂, ω)`. -/
theorem piecewiseConstTransferMat_mul (r l₁ l₂ ω : ℝ) :
    piecewiseConstTransferMat r l₁ ω * piecewiseConstTransferMat r l₂ ω =
      piecewiseConstTransferMat r (l₁ + l₂) ω := by
  by_cases h : r * ω = 0
  · have ha₁ : r * l₁ * ω = 0 := by linear_combination l₁ * h
    have ha₂ : r * l₂ * ω = 0 := by linear_combination l₂ * h
    have ha₃ : r * (l₁ + l₂) * ω = 0 := by linear_combination (l₁ + l₂) * h
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha₁, ha₂, ha₃]
  · have hr : r ≠ 0 := left_ne_zero_of_mul h
    have hω : ω ≠ 0 := right_ne_zero_of_mul h
    have harg : r * (l₁ + l₂) * ω = r * l₁ * ω + r * l₂ * ω := by ring
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
      Matrix.mul_apply, Fin.sum_univ_two, piecewiseConstTransferMat_apply_zero_zero,
      piecewiseConstTransferMat_apply_zero_one, piecewiseConstTransferMat_apply_one_zero,
      piecewiseConstTransferMat_apply_one_one, harg]
    · rw [Real.cos_add]; field_simp; ring
    · rw [Real.sin_add]; field_simp; ring
    · rw [Real.sin_add]; ring
    · rw [Real.cos_add]; field_simp; ring

/-- Negating the layer length inverts `piecewiseConstTransferMat`. -/
theorem piecewiseConstTransferMat_neg_len (r l ω : ℝ) :
    piecewiseConstTransferMat r (-l) ω = (piecewiseConstTransferMat r l ω)⁻¹ :=
  (Matrix.inv_eq_left_inv (by
    rw [piecewiseConstTransferMat_mul, neg_add_cancel, piecewiseConstTransferMat_zero_len])).symm

/-- Conjugation by `helmholtzSymmetryMat` negates the layer length (and inverts `T_c`). -/
theorem helmholtzSymmetryMat_mul_piecewiseConstTransferMat (r l ω : ℝ) :
    helmholtzSymmetryMat * piecewiseConstTransferMat r l ω * helmholtzSymmetryMat =
      piecewiseConstTransferMat r (-l) ω := by
  rw [helmholtzSymmetryMat_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Real.cos_neg, Real.sin_neg, neg_div]

/-- Continuity of `ω ↦ piecewiseConstTransferMat r l ω` at nonzero frequency `ω` (`r ≠ 0`). -/
theorem continuousAt_piecewiseConstTransferMat {r l ω : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) :
    ContinuousAt (fun ω' ↦ piecewiseConstTransferMat r l ω') ω := by
  change ContinuousAt (fun ω' i j ↦ piecewiseConstTransferMat r l ω' i j) ω
  rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
  have harg : Continuous fun ω' ↦ r * l * ω' := continuous_const.mul continuous_id
  fin_cases i <;> fin_cases j
  · exact (Real.continuous_cos.comp harg).continuousAt
  · exact ((Real.continuous_sin.comp harg).continuousAt).div
      (continuous_const.mul continuous_id).continuousAt (mul_ne_zero hr hω)
  · exact ((continuous_const.mul continuous_id).neg.mul
      (Real.continuous_sin.comp harg)).continuousAt
  · exact (Real.continuous_cos.comp harg).continuousAt

/-- Exact transfer matrix of the constant wave speed `fun _ ↦ r⁻¹` (`r ≠ 0`, `ω ≠ 0`). -/
theorem helmholtzTransferMatrix_eq_piecewiseConst {r ω a b : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) :
    helmholtzTransferMatrix (fun _ ↦ r⁻¹) ω a b = piecewiseConstTransferMat r (b - a) ω := by
  rw [helmholtzTransferMatrix_const (inv_ne_zero hr) hω]; ext i j
  have hκ : ω / r⁻¹ = r * ω := by rw [div_inv_eq_mul, mul_comm]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
    piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one, hκ] <;>
    ring_nf

/-- Transfer matrix on `[a, b]` when `c = r⁻¹` a.e. on `[a, b]` (`a ≤ b`, `r ≠ 0`, `ω ≠ 0`). -/
theorem helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn {c : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) {r ω a b : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) (hab : a ≤ b)
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), c x = r⁻¹) :
    helmholtzTransferMatrix c ω a b = piecewiseConstTransferMat r (b - a) ω := by
  rw [helmholtzTransferMatrix_congr_ae hc (isInvSqLocIntegrable_const r⁻¹) ω a b (by
    rw [min_eq_left hab, max_eq_right hab]; exact h.mono fun x hx ↦ by simp [hx]),
    helmholtzTransferMatrix_eq_piecewiseConst hr hω]

/-- Transfer matrix on `[a, b]` when `c x = r⁻¹` on `(a, b)` (`a ≤ b`, `r ≠ 0`, `ω ≠ 0`). -/
theorem helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo {c : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) {r ω a b : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, c x = r⁻¹) :
    helmholtzTransferMatrix c ω a b = piecewiseConstTransferMat r (b - a) ω := by
  refine helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn hc hr hω hab ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h)

private lemma helmholtzTransferMatrix_three_layers {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    {r R ω a₀ a₁ a₂ a₃ : ℝ} (hr : 0 < r) (hR : 0 < R) (hω : ω ≠ 0)
    (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃)
    (hc1 : ∀ t ∈ Ioo a₀ a₁, c t = r⁻¹) (hc2 : ∀ t ∈ Ioo a₁ a₂, c t = R⁻¹)
    (hc3 : ∀ t ∈ Ioo a₂ a₃, c t = r⁻¹) :
    helmholtzTransferMatrix c ω a₀ a₃ = piecewiseConstTransferMat r (a₃ - a₂) ω *
      piecewiseConstTransferMat R (a₂ - a₁) ω * piecewiseConstTransferMat r (a₁ - a₀) ω := by
  rw [helmholtzTransferMatrix_cocycle hc ω a₀ a₂ a₃,
    helmholtzTransferMatrix_cocycle hc ω a₀ a₁ a₂,
    helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo hc hr.ne' hω h23 hc3,
    helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo hc hR.ne' hω h12 hc2,
    helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo hc hr.ne' hω h01 hc1, Matrix.mul_assoc]

private lemma helmholtzTransferMatrix_five_layers {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    {r ω a₀ a₁ a₂ a₃ a₄ a₅ : ℝ} (hr : 0 < r) (hω : ω ≠ 0)
    (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄) (h45 : a₄ ≤ a₅)
    (hc1 : ∀ t ∈ Ioo a₀ a₁, c t = 1) (hc2 : ∀ t ∈ Ioo a₁ a₂, c t = r⁻¹)
    (hc3 : ∀ t ∈ Ioo a₂ a₃, c t = 1) (hc4 : ∀ t ∈ Ioo a₃ a₄, c t = r⁻¹)
    (hc5 : ∀ t ∈ Ioo a₄ a₅, c t = 1) :
    helmholtzTransferMatrix c ω a₀ a₅ =
      piecewiseConstTransferMat 1 (a₅ - a₄) ω * piecewiseConstTransferMat r (a₄ - a₃) ω *
      piecewiseConstTransferMat 1 (a₃ - a₂) ω * piecewiseConstTransferMat r (a₂ - a₁) ω *
      piecewiseConstTransferMat 1 (a₁ - a₀) ω := by
  rw [helmholtzTransferMatrix_cocycle hc ω a₀ a₄ a₅,
    helmholtzTransferMatrix_cocycle hc ω a₀ a₃ a₄,
    helmholtzTransferMatrix_cocycle hc ω a₀ a₂ a₃,
    helmholtzTransferMatrix_cocycle hc ω a₀ a₁ a₂,
    helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo hc one_ne_zero hω h45
      (fun t ht ↦ by rw [inv_one]; exact hc5 t ht),
    helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo hc hr.ne' hω h34 hc4,
    helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo hc one_ne_zero hω h23
      (fun t ht ↦ by rw [inv_one]; exact hc3 t ht),
    helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo hc hr.ne' hω h12 hc2,
    helmholtzTransferMatrix_eq_piecewiseConst_of_eqOn_Ioo hc one_ne_zero hω h01
      (fun t ht ↦ by rw [inv_one]; exact hc1 t ht)]
  simp only [Matrix.mul_assoc]

end PiecewiseConstTransfer

/-! ### 2. Local Perturbation Medium -/

section LocalDefect

/-- Unperturbed `2`-periodic symmetric medium equal to `1` on `[2n - 1/2, 2n + 1/2)` and `r⁻¹` on
`[2n + 1/2, 2n + 3/2)` (`\eqref{eq:c_defect}` with `R = r`). -/
@[expose] noncomputable def localPeriodicMedium (r x : ℝ) : ℝ :=
  if x - 2 * ⌊(x + 1 / 2) / 2⌋ < 1 / 2 then 1 else r⁻¹

theorem localPeriodicMedium_def (r : ℝ) :
    localPeriodicMedium r =
      fun x : ℝ ↦ if x - 2 * ⌊(x + 1 / 2) / 2⌋ < 1 / 2 then 1 else r⁻¹ := rfl

@[simp, grind =] theorem localPeriodicMedium_apply (r x : ℝ) :
    localPeriodicMedium r x = if x - 2 * ⌊(x + 1 / 2) / 2⌋ < 1 / 2 then 1 else r⁻¹ := rfl

/-- Locally perturbed medium `c_{R-r}` replacing `r⁻¹` with `R⁻¹` on `[1/2, 3/2)`
(`\eqref{eq:c_defect}`). -/
@[expose] noncomputable def localDefectMedium (r R x : ℝ) : ℝ :=
  if 1 / 2 ≤ x ∧ x < 3 / 2 then R⁻¹ else localPeriodicMedium r x

theorem localDefectMedium_def (r R : ℝ) :
    localDefectMedium r R = fun x : ℝ ↦
      if 1 / 2 ≤ x ∧ x < 3 / 2 then R⁻¹ else localPeriodicMedium r x := rfl

@[simp, grind =] theorem localDefectMedium_apply (r R x : ℝ) :
    localDefectMedium r R x =
      if 1 / 2 ≤ x ∧ x < 3 / 2 then R⁻¹ else localPeriodicMedium r x := rfl

private lemma measurable_localPeriodicMedium (r : ℝ) : Measurable (localPeriodicMedium r) := by
  have hm_floor : Measurable fun x : ℝ ↦ (⌊(x + 1 / 2) / 2⌋ : ℝ) :=
    Monotone.measurable fun x y hxy ↦ Int.cast_le.mpr (Int.floor_mono (by linarith))
  have hm_fl : Measurable fun x : ℝ ↦ x - 2 * (⌊(x + 1 / 2) / 2⌋ : ℝ) :=
    measurable_id.sub (measurable_const.mul hm_floor)
  exact Measurable.ite (measurableSet_lt hm_fl measurable_const) measurable_const measurable_const

theorem isInvSqLocIntegrable_localPeriodicMedium (r : ℝ) :
    IsInvSqLocIntegrable (localPeriodicMedium r) := by
  refine isInvSqLocIntegrable_of_measurable_bound (measurable_localPeriodicMedium r)
    (M := max 1 (r ^ 2)) fun x ↦ ?_
  simp only [localPeriodicMedium_apply]; split_ifs <;> simp

theorem isInvSqLocIntegrable_localDefectMedium (r R : ℝ) :
    IsInvSqLocIntegrable (localDefectMedium r R) := by
  refine isInvSqLocIntegrable_of_measurable_bound
    (Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const
      (measurable_localPeriodicMedium r)) (M := max 1 (max (r ^ 2) (R ^ 2))) fun x ↦ ?_
  simp only [localDefectMedium_apply, localPeriodicMedium_apply]
  split_ifs <;> simp [le_max_of_le_right]

theorem localPeriodicMedium_add_two_int (r : ℝ) (n : ℤ) (x : ℝ) :
    localPeriodicMedium r (n * 2 + x) = localPeriodicMedium r x := by
  have harg : (n * 2 + x + 1 / 2) / 2 = (n : ℝ) + (x + 1 / 2) / 2 := by ring
  simp only [localPeriodicMedium_apply, harg, Int.floor_intCast_add, Int.cast_add]
  rw [show n * 2 + x - 2 * ((n : ℝ) + ⌊(x + 1 / 2) / 2⌋) =
    x - 2 * ⌊(x + 1 / 2) / 2⌋ by ring]

private lemma localPeriodicMedium_eq_one_of_Ioo_left {r t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    localPeriodicMedium r t = 1 := by
  have hfl : ⌊(t + 1 / 2) / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  simp only [localPeriodicMedium_apply, hfl, Int.cast_zero, mul_zero, sub_zero]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht1 h

private lemma localPeriodicMedium_eq_inv_of_Ioo_mid {r t : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 3 / 2) :
    localPeriodicMedium r t = r⁻¹ := by
  have hfl : ⌊(t + 1 / 2) / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  simp only [localPeriodicMedium_apply, hfl, Int.cast_zero, mul_zero, sub_zero]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht1.le)

private lemma localPeriodicMedium_eq_one_of_Ioo_right {r t : ℝ} (ht2 : 3 / 2 < t) (ht3 : t < 2) :
    localPeriodicMedium r t = 1 := by
  have hfl : ⌊(t + 1 / 2) / 2⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  simp only [localPeriodicMedium_apply, hfl, Int.cast_one]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : t - 2 * 1 < 1 / 2) h

/-- `localPeriodicMedium r` is a `2`-periodic symmetric medium for every `0 < r`. -/
theorem isPeriodicSymmetricMedium_localPeriodicMedium {r : ℝ} (hr : 0 < r) :
    IsPeriodicSymmetricMedium (localPeriodicMedium r) 2 := by
  refine ⟨by norm_num, isInvSqLocIntegrable_localPeriodicMedium r,
    Eventually.of_forall fun x ↦ ?_,
    fun n ↦ Eventually.of_forall fun t ↦ by rw [localPeriodicMedium_add_two_int], ?_⟩
  · simp only [localPeriodicMedium_apply]; split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero hr.ne'
  · have hne1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), t ≠ 1 / 2 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
    have hne2 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), t ≠ 3 / 2 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne1, hne2] with t ht h1 h2
    have hsym : localPeriodicMedium r t = localPeriodicMedium r (2 - t) := by
      rcases lt_or_gt_of_ne h1 with ht1 | ht1
      · rw [localPeriodicMedium_eq_one_of_Ioo_left ht.1 ht1,
          localPeriodicMedium_eq_one_of_Ioo_right (by linarith) (by linarith [ht.1])]
      · rcases lt_or_gt_of_ne h2 with ht2 | ht2
        · rw [localPeriodicMedium_eq_inv_of_Ioo_mid ht1 ht2,
            localPeriodicMedium_eq_inv_of_Ioo_mid (by linarith) (by linarith)]
        · rw [localPeriodicMedium_eq_one_of_Ioo_right ht2 ht.2,
            localPeriodicMedium_eq_one_of_Ioo_left (by linarith [ht.2]) (by linarith)]
    rw [hsym]

/-- Unit-cell transfer matrix `T(ω) = T_c(1, 1/2, ω) T_c(r, 1, ω) T_c(1, 1/2, ω)`
(`\eqref{eq:T_PointDefect}`). -/
@[expose] noncomputable def localPointDefectTransferMat (r ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  piecewiseConstTransferMat 1 (1 / 2) ω *
  piecewiseConstTransferMat r 1 ω *
  piecewiseConstTransferMat 1 (1 / 2) ω

theorem localPointDefectTransferMat_def (r ω : ℝ) :
    localPointDefectTransferMat r ω = piecewiseConstTransferMat 1 (1 / 2) ω *
      piecewiseConstTransferMat r 1 ω * piecewiseConstTransferMat 1 (1 / 2) ω := rfl

/-- Explicit unit-cell transfer matrix of `localPeriodicMedium r` on `[0, 2]`. -/
theorem helmholtzTransferMatrix_localPeriodicMedium_cell {r ω : ℝ} (hr : 0 < r) (hω : ω ≠ 0) :
    helmholtzTransferMatrix (localPeriodicMedium r) ω 0 2 = localPointDefectTransferMat r ω := by
  rw [helmholtzTransferMatrix_three_layers (isInvSqLocIntegrable_localPeriodicMedium r)
      (a₁ := 1 / 2) (a₂ := 3 / 2) one_pos hr hω (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by rw [inv_one]; exact localPeriodicMedium_eq_one_of_Ioo_left hx.1 hx.2)
      (fun x hx ↦ localPeriodicMedium_eq_inv_of_Ioo_mid hx.1 hx.2)
      (fun x hx ↦ by rw [inv_one]; exact localPeriodicMedium_eq_one_of_Ioo_right hx.1 hx.2)]
  norm_num [localPointDefectTransferMat_def]

/-- Explicit defect-cell transfer matrix `D^L = localPointDefectTransferMat R ω` of
`localDefectMedium r R` on `[0, 2]`. -/
theorem helmholtzTransferMatrix_localDefectMedium_cell {r R ω : ℝ} (hR : 0 < R) (hω : ω ≠ 0) :
    helmholtzTransferMatrix (localDefectMedium r R) ω 0 2 = localPointDefectTransferMat R ω := by
  rw [helmholtzTransferMatrix_three_layers (isInvSqLocIntegrable_localDefectMedium r R)
      (a₁ := 1 / 2) (a₂ := 3 / 2) one_pos hR hω (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        rw [mem_Ioo] at hx
        rw [localDefectMedium_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [hx.2, h.1]),
          inv_one]
        exact localPeriodicMedium_eq_one_of_Ioo_left hx.1 hx.2)
      (fun x hx ↦ by
        rw [mem_Ioo] at hx
        rw [localDefectMedium_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx.1.le, hx.2⟩ h)])
      (fun x hx ↦ by
        rw [mem_Ioo] at hx
        rw [localDefectMedium_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [hx.1, h.2]),
          inv_one]
        exact localPeriodicMedium_eq_one_of_Ioo_right hx.1 hx.2)]
  norm_num [localPointDefectTransferMat_def]

/-- Explicit entry formulas `(435)–(441)` for `localPointDefectTransferMat r ω`. -/
theorem localDefect_transferMatrix_entries {r ω : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) :
    let T := localPointDefectTransferMat r ω
    let t12 := (1 / ω) * (Real.sin ω * Real.cos (r * ω) +
      ((1 - r ^ 2) / (2 * r) + (1 + r ^ 2) / (2 * r) * Real.cos ω) * Real.sin (r * ω))
    T 0 0 = Real.cos ω * Real.cos (r * ω) -
        (r ^ 2 + 1) / (2 * r) * Real.sin ω * Real.sin (r * ω) ∧
      T 0 1 = t12 ∧ T 1 0 = -(ω ^ 2) * t12 + ω * ((1 - r ^ 2) / r) * Real.sin (r * ω) ∧
      T 1 1 = Real.cos ω * Real.cos (r * ω) -
        (r ^ 2 + 1) / (2 * r) * Real.sin ω * Real.sin (r * ω) := by
  intro T t12
  have hcos_w : Real.cos ω = Real.cos (ω / 2) ^ 2 - Real.sin (ω / 2) ^ 2 := by
    have h := Real.cos_two_mul (ω / 2); have hpy := Real.sin_sq_add_cos_sq (ω / 2)
    rw [show 2 * (ω / 2) = ω by ring] at h; linarith
  have hsin_w : Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) := by
    have h := Real.sin_two_mul (ω / 2); rwa [show 2 * (ω / 2) = ω by ring] at h
  have hpy : Real.sin (ω / 2) ^ 2 + Real.cos (ω / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω / 2)
  have ha1 : 1 * (1 / 2 : ℝ) * ω = ω / 2 := by ring
  have ha2 : r * 1 * ω = r * ω := by ring
  have h00 : T 0 0 = Real.cos ω * Real.cos (r * ω) -
      (r ^ 2 + 1) / (2 * r) * Real.sin ω * Real.sin (r * ω) := by
    dsimp only [T]; simp only [localPointDefectTransferMat_def, Matrix.mul_apply, Fin.sum_univ_two,
      piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
      piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one, ha1, ha2]
    rw [hcos_w, hsin_w]; field_simp [hr, hω]; ring
  have h11 : T 1 1 = T 0 0 := by
    dsimp only [T]; simp only [localPointDefectTransferMat_def, Matrix.mul_apply, Fin.sum_univ_two,
      piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
      piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one, ha1, ha2]
    field_simp [hr, hω]; ring
  have h01 : T 0 1 = t12 := by
    dsimp only [T, t12]; simp only [localPointDefectTransferMat_def, Matrix.mul_apply,
      Fin.sum_univ_two, piecewiseConstTransferMat_apply_zero_zero,
      piecewiseConstTransferMat_apply_zero_one, piecewiseConstTransferMat_apply_one_zero,
      piecewiseConstTransferMat_apply_one_one, ha1, ha2]
    rw [hcos_w, hsin_w]; field_simp [hr, hω]; rw [mul_comm ω r]
    linear_combination (1 - r ^ 2) * Real.sin (r * ω) * hpy
  have h10 : T 1 0 = -(ω ^ 2) * t12 + ω * ((1 - r ^ 2) / r) * Real.sin (r * ω) := by
    dsimp only [T, t12]; simp only [localPointDefectTransferMat_def, Matrix.mul_apply,
      Fin.sum_univ_two, piecewiseConstTransferMat_apply_zero_zero,
      piecewiseConstTransferMat_apply_zero_one, piecewiseConstTransferMat_apply_one_zero,
      piecewiseConstTransferMat_apply_one_one, ha1, ha2]
    rw [hcos_w, hsin_w]; field_simp [hr, hω]; rw [mul_comm ω r]
    linear_combination (1 - r ^ 2) * Real.sin (r * ω) * hpy
  exact ⟨h00, h01, h10, h11.trans h00⟩

/-- Exact diagonal difference `(D^L)_{11}(ω) - (T)_{11}(ω)` from `\eqref{eq:T_PointDefect}`
(equation `(446)`). -/
theorem localDefect_transferMatrix_sub_apply_zero_zero {r R ω : ℝ}
    (hr : r ≠ 0) (hR : R ≠ 0) (hω : ω ≠ 0) :
    (localPointDefectTransferMat R ω) 0 0 - (localPointDefectTransferMat r ω) 0 0 =
      Real.cos ω * Real.cos (R * ω) - (R ^ 2 + 1) / (2 * R) * Real.sin ω * Real.sin (R * ω) -
        Real.cos ω * Real.cos (r * ω) + (r ^ 2 + 1) / (2 * r) * Real.sin ω * Real.sin (r * ω) := by
  rw [(localDefect_transferMatrix_entries hR hω).1, (localDefect_transferMatrix_entries hr hω).1]
  ring

end LocalDefect

/-! ### 3. Su–Schrieffer–Heeger Periodic and Dislocated Media -/

section SSHMedia

/-- Unit-cell wave speed on `[0, 1)` for the Su–Schrieffer–Heeger medium `\eqref{eq:c_SSH}`. -/
@[expose] noncomputable def sshUnitCellSpeed (r d a t : ℝ) : ℝ :=
  if t ∈ Ico ((1 - d - a) / 2) ((1 - d + a) / 2) ∨
      t ∈ Ico ((1 + d - a) / 2) ((1 + d + a) / 2) then r⁻¹ else 1

theorem sshUnitCellSpeed_def (r d a : ℝ) :
    sshUnitCellSpeed r d a = fun t : ℝ ↦
      if t ∈ Ico ((1 - d - a) / 2) ((1 - d + a) / 2) ∨
        t ∈ Ico ((1 + d - a) / 2) ((1 + d + a) / 2) then r⁻¹ else 1 := rfl

@[simp, grind =] theorem sshUnitCellSpeed_apply (r d a t : ℝ) :
    sshUnitCellSpeed r d a t =
      if t ∈ Ico ((1 - d - a) / 2) ((1 - d + a) / 2) ∨
        t ∈ Ico ((1 + d - a) / 2) ((1 + d + a) / 2) then r⁻¹ else 1 := rfl

/-- `1`-periodic Su–Schrieffer–Heeger wave speed `c_0(x)` (`\eqref{eq:c_SSH}`). -/
@[expose] noncomputable def sshPeriodicMedium (r d a x : ℝ) : ℝ :=
  sshUnitCellSpeed r d a (x - ⌊x⌋)

theorem sshPeriodicMedium_def (r d a : ℝ) :
    sshPeriodicMedium r d a = fun x : ℝ ↦ sshUnitCellSpeed r d a (x - ⌊x⌋) := rfl

@[simp, grind =] theorem sshPeriodicMedium_apply (r d a x : ℝ) :
    sshPeriodicMedium r d a x = sshUnitCellSpeed r d a (x - ⌊x⌋) := rfl

private lemma measurable_sshPeriodicMedium (r d a : ℝ) : Measurable (sshPeriodicMedium r d a) := by
  have hm_frac : Measurable fun x : ℝ ↦ x - (⌊x⌋ : ℝ) :=
    measurable_id.sub (Monotone.measurable fun x y hxy ↦ Int.cast_le.mpr (Int.floor_mono hxy))
  exact Measurable.ite (hm_frac (measurableSet_Ico.union measurableSet_Ico))
    measurable_const measurable_const

theorem isInvSqLocIntegrable_sshPeriodicMedium (r d a : ℝ) :
    IsInvSqLocIntegrable (sshPeriodicMedium r d a) := by
  refine isInvSqLocIntegrable_of_measurable_bound (measurable_sshPeriodicMedium r d a)
    (M := max 1 (r ^ 2)) fun x ↦ ?_
  simp only [sshPeriodicMedium_apply, sshUnitCellSpeed_apply]; split_ifs <;> simp

theorem sshPeriodicMedium_add_int (r d a : ℝ) (n : ℤ) (x : ℝ) :
    sshPeriodicMedium r d a (n + x) = sshPeriodicMedium r d a x := by
  simp only [sshPeriodicMedium_apply, Int.floor_intCast_add, Int.cast_add]; ring_nf

/-- Reflection symmetry of `sshUnitCellSpeed r d a` away from layer interfaces. -/
theorem sshUnitCellSpeed_one_sub {r d a t : ℝ}
    (h1 : t ≠ (1 - d - a) / 2) (h2 : t ≠ (1 - d + a) / 2)
    (h3 : t ≠ (1 + d - a) / 2) (h4 : t ≠ (1 + d + a) / 2) :
    sshUnitCellSpeed r d a (1 - t) = sshUnitCellSpeed r d a t := by
  simp only [sshUnitCellSpeed_apply, mem_Ico]
  refine ite_congr (propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · right; exact ⟨by linarith, lt_of_le_of_ne (by linarith : t ≤ (1 + d + a) / 2) h4⟩
    · left; exact ⟨by linarith, lt_of_le_of_ne (by linarith : t ≤ (1 - d + a) / 2) h2⟩
  · rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · right; exact ⟨by linarith, lt_of_le_of_ne (by linarith : 1 - t ≤ (1 + d + a) / 2)
        (fun eq ↦ h1 (by linarith))⟩
    · left; exact ⟨by linarith, lt_of_le_of_ne (by linarith : 1 - t ≤ (1 - d + a) / 2)
        (fun eq ↦ h3 (by linarith))⟩

/-- `sshPeriodicMedium r d a` is a `1`-periodic symmetric medium for `0 < r`. -/
theorem isPeriodicSymmetricMedium_sshPeriodicMedium {r d a : ℝ} (hr : 0 < r) :
    IsPeriodicSymmetricMedium (sshPeriodicMedium r d a) 1 := by
  refine ⟨zero_lt_one, isInvSqLocIntegrable_sshPeriodicMedium r d a,
    Eventually.of_forall fun x ↦ ?_,
    fun n ↦ Eventually.of_forall fun t ↦ by rw [mul_one, sshPeriodicMedium_add_int], ?_⟩
  · simp only [sshPeriodicMedium_apply, sshUnitCellSpeed_apply]; split_ifs
    · exact inv_ne_zero hr.ne'
    · exact one_ne_zero
  · have hne1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ (1 - d - a) / 2 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
    have hne2 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ (1 - d + a) / 2 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
    have hne3 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ (1 + d - a) / 2 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
    have hne4 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ (1 + d + a) / 2 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne1, hne2, hne3, hne4] with
      t ht h1 h2 h3 h4
    have hfl_t : ⌊t⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
    have hfl_s : ⌊1 - t⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.2], by norm_num; linarith [ht.1]⟩
    simp only [sshPeriodicMedium_apply, hfl_t, hfl_s, Int.cast_zero, sub_zero]
    rw [sshUnitCellSpeed_one_sub h1 h2 h3 h4]

private lemma sshPeriodicMedium_eq_one_of_not_mem {r d a t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h1 : ¬ (t ∈ Ico ((1 - d - a) / 2) ((1 - d + a) / 2)))
    (h2 : ¬ (t ∈ Ico ((1 + d - a) / 2) ((1 + d + a) / 2))) : sshPeriodicMedium r d a t = 1 := by
  have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  simp only [sshPeriodicMedium_apply, hfl, Int.cast_zero, sub_zero, sshUnitCellSpeed_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨h1, h2⟩)

private lemma sshPeriodicMedium_eq_inv_of_mem {r d a t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h : t ∈ Ico ((1 - d - a) / 2) ((1 - d + a) / 2) ∨
      t ∈ Ico ((1 + d - a) / 2) ((1 + d + a) / 2)) : sshPeriodicMedium r d a t = r⁻¹ := by
  have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  simp only [sshPeriodicMedium_apply, hfl, Int.cast_zero, sub_zero, sshUnitCellSpeed_apply]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Unit-cell transfer matrix `(474)` of the Su–Schrieffer–Heeger periodic medium. -/
@[expose] noncomputable def sshTransferMat (r d a ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω *
  piecewiseConstTransferMat r a ω *
  piecewiseConstTransferMat 1 (d - a) ω *
  piecewiseConstTransferMat r a ω *
  piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω

theorem sshTransferMat_def (r d a ω : ℝ) :
    sshTransferMat r d a ω = piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω *
      piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 (d - a) ω *
      piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω := rfl

/-- Explicit unit-cell transfer matrix `(474)` of `sshPeriodicMedium r d a` on `[0, 1]`. -/
theorem helmholtzTransferMatrix_sshPeriodicMedium_cell {r d a ω : ℝ}
    (hr : 0 < r) (ha : 0 < a) (had : a < d) (hd : d < 1 - a) (hω : ω ≠ 0) :
    helmholtzTransferMatrix (sshPeriodicMedium r d a) ω 0 1 = sshTransferMat r d a ω := by
  set x₁ := (1 - d - a) / 2; set x₂ := (1 - d + a) / 2
  set x₃ := (1 + d - a) / 2; set x₄ := (1 + d + a) / 2
  rw [helmholtzTransferMatrix_five_layers (isInvSqLocIntegrable_sshPeriodicMedium r d a)
      (a₁ := x₁) (a₂ := x₂) (a₃ := x₃) (a₄ := x₄) hr hω
      (by dsimp only [x₁]; linarith) (by dsimp only [x₁, x₂]; linarith)
      (by dsimp only [x₂, x₃]; linarith) (by dsimp only [x₃, x₄]; linarith)
      (by dsimp only [x₄]; linarith)
      (fun t ht ↦ by dsimp only [x₁] at ht
                     exact sshPeriodicMedium_eq_one_of_not_mem ht.1 (by linarith [ht.2])
                       (fun h ↦ by linarith [ht.2, h.1]) (fun h ↦ by linarith [ht.2, h.1]))
      (fun t ht ↦ by dsimp only [x₁, x₂] at ht
                     exact sshPeriodicMedium_eq_inv_of_mem (by linarith [ht.1])
                       (by linarith [ht.2]) (Or.inl ⟨ht.1.le, ht.2⟩))
      (fun t ht ↦ by dsimp only [x₂, x₃] at ht
                     exact sshPeriodicMedium_eq_one_of_not_mem (by linarith [ht.1])
                       (by linarith [ht.2]) (fun h ↦ by linarith [ht.1, h.2])
                       (fun h ↦ by linarith [ht.2, h.1]))
      (fun t ht ↦ by dsimp only [x₃, x₄] at ht
                     exact sshPeriodicMedium_eq_inv_of_mem (by linarith [ht.1])
                       (by linarith [ht.2]) (Or.inr ⟨ht.1.le, ht.2⟩))
      (fun t ht ↦ by dsimp only [x₄] at ht
                     exact sshPeriodicMedium_eq_one_of_not_mem (by linarith [ht.1]) ht.2
                       (fun h ↦ by linarith [ht.1, h.2]) (fun h ↦ by linarith [ht.1, h.2])),
    sshTransferMat_def]
  rw [show x₁ - 0 = (1 - d - a) / 2 by simp [x₁], show x₂ - x₁ = a by simp [x₁, x₂]; ring,
    show x₃ - x₂ = d - a by simp [x₂, x₃]; ring, show x₄ - x₃ = a by simp [x₃, x₄]; ring,
    show 1 - x₄ = (1 - d - a) / 2 by simp [x₄]; ring]

/-- At `d = 1 / 2`, the SSH unit-cell transfer matrix is the square of the half-cell matrix. -/
theorem sshTransferMat_half_eq_sq (r a ω : ℝ) :
    sshTransferMat r (1 / 2) a ω =
      (piecewiseConstTransferMat 1 ((1 / 2 - a) / 2) ω *
        piecewiseConstTransferMat r a ω *
        piecewiseConstTransferMat 1 ((1 / 2 - a) / 2) ω) ^ 2 := by
  have h1 : (1 - (1 / 2 : ℝ) - a) / 2 = (1 / 2 - a) / 2 := by ring
  have hmid : piecewiseConstTransferMat 1 ((1 / 2 : ℝ) - a) ω =
      piecewiseConstTransferMat 1 ((1 / 2 - a) / 2) ω *
        piecewiseConstTransferMat 1 ((1 / 2 - a) / 2) ω := by
    rw [piecewiseConstTransferMat_mul]; congr 1; ring
  rw [sshTransferMat_def, h1, hmid, sq]; simp only [Matrix.mul_assoc]

/-- Band-gap closing at `d = 1 / 2`: there exists `ω > 0` where `(T(ω)).trace = -2` and
`ω ∈ blochSpectrum (sshPeriodicMedium r (1 / 2) a) 1` (the first two Bloch bands touch). -/
theorem exists_band_touching_sshPeriodicMedium_half {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (ha2 : a < 1 / 2) :
    ∃ ω : ℝ, 0 < ω ∧
      (helmholtzTransferMatrix (sshPeriodicMedium r (1 / 2) a) ω 0 1).trace = -2 ∧
      ω ∈ blochSpectrum (sshPeriodicMedium r (1 / 2) a) 1 := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦
    piecewiseConstTransferMat 1 ((1 / 2 - a) / 2) ω *
    piecewiseConstTransferMat r a ω *
    piecewiseConstTransferMat 1 ((1 / 2 - a) / 2) ω
  let f : ℝ → ℝ := fun ω ↦ (M ω) 0 0
  have hf_eq : f = fun ω ↦ Real.cos ((1 / 2 - a) * ω) * Real.cos (r * a * ω) -
      (r ^ 2 + 1) / (2 * r) * Real.sin ((1 / 2 - a) * ω) * Real.sin (r * a * ω) := by
    funext ω; by_cases hω0 : ω = 0
    · subst hω0; simp only [f, M, Matrix.mul_apply, Fin.sum_univ_two,
        piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
        piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one,
        mul_zero, Real.cos_zero, Real.sin_zero]; norm_num
    · have hcos : Real.cos ((1 / 2 - a) * ω) =
          Real.cos (((1 / 2 - a) / 2) * ω) ^ 2 - Real.sin (((1 / 2 - a) / 2) * ω) ^ 2 := by
        have h := Real.cos_two_mul (((1 / 2 - a) / 2) * ω)
        have hpy := Real.sin_sq_add_cos_sq (((1 / 2 - a) / 2) * ω)
        rw [show 2 * (((1 / 2 - a) / 2) * ω) = (1 / 2 - a) * ω by ring] at h; linarith
      have hsin : Real.sin ((1 / 2 - a) * ω) =
          2 * Real.sin (((1 / 2 - a) / 2) * ω) * Real.cos (((1 / 2 - a) / 2) * ω) := by
        have h := Real.sin_two_mul (((1 / 2 - a) / 2) * ω)
        rwa [show 2 * (((1 / 2 - a) / 2) * ω) = (1 / 2 - a) * ω by ring] at h
      simp only [f, M, Matrix.mul_apply, Fin.sum_univ_two,
        piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
        piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one, one_mul]
      rw [hcos, hsin]; field_simp [hr.ne', hω0]; ring
  have hcont : Continuous f := by
    rw [hf_eq]
    have hg1 : Continuous fun ω ↦ (1 / 2 - a) * ω := continuous_const.mul continuous_id
    have hg2 : Continuous fun ω ↦ r * a * ω := continuous_const.mul continuous_id
    exact ((Real.continuous_cos.comp hg1).mul (Real.continuous_cos.comp hg2)).sub
      ((continuous_const.mul (Real.continuous_sin.comp hg1)).mul (Real.continuous_sin.comp hg2))
  have hf0 : f 0 = 1 := by rw [hf_eq]; simp
  have hL_pos : 0 < 1 / 2 - a + r * a := by nlinarith
  let ω₁ := Real.pi / (1 / 2 - a + r * a)
  have hω₁_pos : 0 < ω₁ := div_pos Real.pi_pos hL_pos
  have hf1 : f ω₁ ≤ 0 := by
    rw [hf_eq]
    set θ₁ := (1 / 2 - a) * ω₁; set θ₂ := r * a * ω₁
    have hθ₁_pos : 0 < θ₁ := mul_pos (by linarith) hω₁_pos
    have hθ₂_pos : 0 < θ₂ := mul_pos (mul_pos hr ha) hω₁_pos
    have hθsum : θ₁ + θ₂ = Real.pi := by
      simp only [θ₁, θ₂, ω₁]; rw [← add_mul, mul_div_cancel₀ Real.pi hL_pos.ne']
    dsimp only [θ₁, θ₂] at hθ₁_pos hθ₂_pos hθsum
    have hs1 : 0 ≤ Real.sin θ₁ := (Real.sin_pos_of_mem_Ioo ⟨hθ₁_pos, by linarith⟩).le
    have hs2 : 0 ≤ Real.sin θ₂ := (Real.sin_pos_of_mem_Ioo ⟨hθ₂_pos, by linarith⟩).le
    have hcos_sum : Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ = -1 := by
      rw [← Real.cos_add, hθsum, Real.cos_pi]
    have hcoeff : 1 ≤ (r ^ 2 + 1) / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (r - 1)]
    have hmul_nonneg : 0 ≤ ((r ^ 2 + 1) / (2 * r) - 1) * (Real.sin θ₁ * Real.sin θ₂) :=
      mul_nonneg (by linarith) (mul_nonneg hs1 hs2)
    linarith
  obtain ⟨ω, hω_mem, hfω⟩ :=
    intermediate_value_Icc' hω₁_pos.le hcont.continuousOn ⟨hf1, by linarith⟩
  have hω_ne : ω ≠ 0 := by rintro rfl; linarith [hf0, hfω]
  have hM_diag : (M ω) 1 1 = (M ω) 0 0 := by
    simp only [M, Matrix.mul_apply, Fin.sum_univ_two,
      piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
      piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one]; ring
  have hM_det : (M ω).det = 1 := by
    simp only [M, Matrix.det_mul, det_piecewiseConstTransferMat, mul_one]
  have hsq_tr : ((M ω) ^ 2).trace = -2 := by
    rw [sq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hd : (M ω) 0 0 * (M ω) 1 1 - (M ω) 0 1 * (M ω) 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hM_det
    have h00 : (M ω) 0 0 = 0 := hfω
    have h11 : (M ω) 1 1 = 0 := hM_diag.trans hfω
    rw [h00, h11] at hd ⊢; linarith
  have htr : (helmholtzTransferMatrix (sshPeriodicMedium r (1 / 2) a) ω 0 1).trace = -2 := by
    rw [helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha ha2 (by linarith) hω_ne,
      sshTransferMat_half_eq_sq]
    exact hsq_tr
  refine ⟨ω, lt_of_le_of_ne hω_mem.1 hω_ne.symm, htr, ?_⟩
  rw [mem_blochSpectrum_iff_abs_trace_le_two (isInvSqLocIntegrable_sshPeriodicMedium r (1 / 2) a),
    htr]; norm_num

/-- Dislocated Su–Schrieffer–Heeger medium `c_l(x)` (`\eqref{eq:c_SSH_dislocated}`). -/
@[expose] noncomputable def sshDislocatedMedium (r d a l x : ℝ) : ℝ :=
  if x < (1 - d + a) / 2 then sshPeriodicMedium r d a x
  else if x < (1 + d - a) / 2 + l then 1
  else sshPeriodicMedium r d a (x - l)

theorem sshDislocatedMedium_def (r d a l : ℝ) :
    sshDislocatedMedium r d a l = fun x : ℝ ↦
      if x < (1 - d + a) / 2 then sshPeriodicMedium r d a x
      else if x < (1 + d - a) / 2 + l then 1
      else sshPeriodicMedium r d a (x - l) := rfl

@[simp, grind =] theorem sshDislocatedMedium_apply (r d a l x : ℝ) :
    sshDislocatedMedium r d a l x =
      if x < (1 - d + a) / 2 then sshPeriodicMedium r d a x
      else if x < (1 + d - a) / 2 + l then 1
      else sshPeriodicMedium r d a (x - l) := rfl

theorem isInvSqLocIntegrable_sshDislocatedMedium (r d a l : ℝ) :
    IsInvSqLocIntegrable (sshDislocatedMedium r d a l) := by
  have hm1 := measurable_sshPeriodicMedium r d a
  refine isInvSqLocIntegrable_of_measurable_bound
    (Measurable.ite measurableSet_Iio hm1
      (Measurable.ite measurableSet_Iio measurable_const
        (hm1.comp (measurable_id.sub measurable_const))))
    (M := max 1 (r ^ 2)) fun x ↦ ?_
  simp only [sshDislocatedMedium_apply, sshPeriodicMedium_apply, sshUnitCellSpeed_apply]
  split_ifs <;> simp

/-- Defect-region transfer matrix of `sshDislocatedMedium r d a l` across `[0, 1 + l]`. -/
theorem helmholtzTransferMatrix_sshDislocatedMedium_defect {r d a l ω : ℝ}
    (hr : 0 < r) (ha : 0 < a) (had : a < d) (hd : d < 1 - a) (hl : 0 ≤ l) (hω : ω ≠ 0) :
    helmholtzTransferMatrix (sshDislocatedMedium r d a l) ω 0 (1 + l) =
      piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω *
      piecewiseConstTransferMat r a ω *
      piecewiseConstTransferMat 1 (d - a + l) ω *
      piecewiseConstTransferMat r a ω *
      piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω := by
  set x₁ := (1 - d - a) / 2; set x₂ := (1 - d + a) / 2
  set x₃ := (1 + d - a) / 2 + l; set x₄ := (1 + d + a) / 2 + l
  rw [helmholtzTransferMatrix_five_layers (isInvSqLocIntegrable_sshDislocatedMedium r d a l)
      (a₁ := x₁) (a₂ := x₂) (a₃ := x₃) (a₄ := x₄) hr hω
      (by dsimp only [x₁]; linarith) (by dsimp only [x₁, x₂]; linarith)
      (by dsimp only [x₂, x₃]; linarith) (by dsimp only [x₃, x₄]; linarith)
      (by dsimp only [x₄]; linarith)
      (fun t ht ↦ by dsimp only [x₁] at ht
                     rw [sshDislocatedMedium_apply,
                       ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.2]) h)]
                     exact sshPeriodicMedium_eq_one_of_not_mem ht.1 (by linarith [ht.2])
                       (fun h ↦ by linarith [ht.2, h.1]) (fun h ↦ by linarith [ht.2, h.1]))
      (fun t ht ↦ by dsimp only [x₁, x₂] at ht
                     rw [sshDislocatedMedium_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]
                     exact sshPeriodicMedium_eq_inv_of_mem (by linarith [ht.1])
                       (by linarith [ht.2]) (Or.inl ⟨ht.1.le, ht.2⟩))
      (fun t ht ↦ by dsimp only [x₂, x₃] at ht
                     rw [sshDislocatedMedium_apply,
                       ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht.1.le)),
                       ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)])
      (fun t ht ↦ by dsimp only [x₃, x₄] at ht
                     rw [sshDislocatedMedium_apply,
                       ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (by linarith [ht.1]))),
                       ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht.1.le))]
                     exact sshPeriodicMedium_eq_inv_of_mem (by linarith [ht.1])
                       (by linarith [ht.2]) (Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun t ht ↦ by dsimp only [x₄] at ht
                     rw [sshDislocatedMedium_apply,
                       ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (by linarith [ht.1]))),
                       ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (by linarith [ht.1])))]
                     exact sshPeriodicMedium_eq_one_of_not_mem (by linarith [ht.1])
                       (by linarith [ht.2]) (fun h ↦ by linarith [ht.1, h.2])
                       (fun h ↦ by linarith [ht.1, h.2]))]
  rw [show x₁ - 0 = (1 - d - a) / 2 by simp [x₁], show x₂ - x₁ = a by simp [x₁, x₂]; ring,
    show x₃ - x₂ = d - a + l by simp [x₂, x₃]; ring, show x₄ - x₃ = a by simp [x₃, x₄]; ring,
    show (1 + l) - x₄ = (1 - d - a) / 2 by simp [x₄]; ring]

end SSHMedia

/-! ### 4. Su–Schrieffer–Heeger Interface Medium and Lemmas 5–6 -/

section SSHInterface

/-- Semi-infinite Su–Schrieffer–Heeger interface medium `c_ε(x)` (`\eqref{eq:c_SSH_interface}`):
parameter `d = 1/2 - ε` for `x < 0` and `d = 1/2 + ε` for `x ≥ 0`. -/
@[expose] noncomputable def sshInterfaceMedium (r a eps x : ℝ) : ℝ :=
  if x < 0 then sshPeriodicMedium r (1 / 2 - eps) a x else sshPeriodicMedium r (1 / 2 + eps) a x

theorem sshInterfaceMedium_def (r a eps : ℝ) :
    sshInterfaceMedium r a eps = fun x : ℝ ↦
      if x < 0 then sshPeriodicMedium r (1 / 2 - eps) a x
      else sshPeriodicMedium r (1 / 2 + eps) a x := rfl

@[simp, grind =] theorem sshInterfaceMedium_apply (r a eps x : ℝ) :
    sshInterfaceMedium r a eps x =
      if x < 0 then sshPeriodicMedium r (1 / 2 - eps) a x
      else sshPeriodicMedium r (1 / 2 + eps) a x := rfl

theorem isInvSqLocIntegrable_sshInterfaceMedium (r a eps : ℝ) :
    IsInvSqLocIntegrable (sshInterfaceMedium r a eps) := by
  refine isInvSqLocIntegrable_of_measurable_bound
    (Measurable.ite measurableSet_Iio (measurable_sshPeriodicMedium r (1 / 2 - eps) a)
      (measurable_sshPeriodicMedium r (1 / 2 + eps) a))
    (M := max 1 (r ^ 2)) fun x ↦ ?_
  simp only [sshInterfaceMedium_apply, sshPeriodicMedium_apply, sshUnitCellSpeed_apply]
  split_ifs <;> simp

/-- Left-medium unit-cell transfer matrix `T_A` (`\eqref{eq:TA}` at `d = 1/2`). -/
@[expose] noncomputable def sshInterfaceTA (r a eps ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  piecewiseConstTransferMat 1 ((1 / 2 + eps - a) / 2) ω *
  piecewiseConstTransferMat r a ω *
  piecewiseConstTransferMat 1 (1 / 2 - eps - a) ω *
  piecewiseConstTransferMat r a ω *
  piecewiseConstTransferMat 1 ((1 / 2 + eps - a) / 2) ω

theorem sshInterfaceTA_def (r a eps ω : ℝ) :
    sshInterfaceTA r a eps ω = piecewiseConstTransferMat 1 ((1 / 2 + eps - a) / 2) ω *
      piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 (1 / 2 - eps - a) ω *
      piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 ((1 / 2 + eps - a) / 2) ω := rfl

/-- Right-medium unit-cell transfer matrix `T_B` obtained by `ε ↦ -ε`. -/
@[expose] noncomputable def sshInterfaceTB (r a eps ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  piecewiseConstTransferMat 1 ((1 / 2 - eps - a) / 2) ω *
  piecewiseConstTransferMat r a ω *
  piecewiseConstTransferMat 1 (1 / 2 + eps - a) ω *
  piecewiseConstTransferMat r a ω *
  piecewiseConstTransferMat 1 ((1 / 2 - eps - a) / 2) ω

theorem sshInterfaceTB_def (r a eps ω : ℝ) :
    sshInterfaceTB r a eps ω = piecewiseConstTransferMat 1 ((1 / 2 - eps - a) / 2) ω *
      piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 (1 / 2 + eps - a) ω *
      piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 ((1 / 2 - eps - a) / 2) ω := rfl

theorem sshInterfaceTB_eq_sshInterfaceTA_neg (r a eps ω : ℝ) :
    sshInterfaceTB r a eps ω = sshInterfaceTA r a (-eps) ω := by
  simp only [sshInterfaceTB_def, sshInterfaceTA_def]; ring_nf

theorem sshInterfaceTA_eq_sshTransferMat (r a eps ω : ℝ) :
    sshInterfaceTA r a eps ω = sshTransferMat r (1 / 2 - eps) a ω := by
  simp only [sshInterfaceTA_def, sshTransferMat_def]; ring_nf

theorem sshInterfaceTB_eq_sshTransferMat (r a eps ω : ℝ) :
    sshInterfaceTB r a eps ω = sshTransferMat r (1 / 2 + eps) a ω := by
  simp only [sshInterfaceTB_def, sshTransferMat_def]; ring_nf

/-- Left unit-cell transfer matrix of `sshInterfaceMedium r a eps` across `[-1, 0]`. -/
theorem helmholtzTransferMatrix_sshInterfaceMedium_left {r a eps ω : ℝ}
    (hr : 0 < r) (ha : 0 < a) (heps : |eps| < 1 / 2 - a) (hω : ω ≠ 0) :
    helmholtzTransferMatrix (sshInterfaceMedium r a eps) ω (-1) 0 = sshInterfaceTA r a eps ω := by
  obtain ⟨hneg, hpos⟩ := abs_lt.mp heps
  have hmed := isPeriodicSymmetricMedium_sshPeriodicMedium (d := 1 / 2 - eps) (a := a) hr
  have hcongr : helmholtzTransferMatrix (sshInterfaceMedium r a eps) ω (-1) 0 =
      helmholtzTransferMatrix (sshPeriodicMedium r (1 / 2 - eps) a) ω (-1) 0 := by
    refine helmholtzTransferMatrix_congr_ae (isInvSqLocIntegrable_sshInterfaceMedium r a eps)
      hmed.2.1 ω (-1) 0 ?_
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num),
      ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [sshInterfaceMedium_apply, hx.2]
  rw [hcongr, show (-1 : ℝ) = (-1 : ℤ) * (1 : ℝ) by norm_num,
    show (0 : ℝ) = ((-1 : ℤ) + 1) * (1 : ℝ) by norm_num, hmed.transfer_period ω (-1),
    helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha (by linarith) (by linarith) hω,
    sshInterfaceTA_eq_sshTransferMat]

/-- Right unit-cell transfer matrix of `sshInterfaceMedium r a eps` across `[0, 1]`. -/
theorem helmholtzTransferMatrix_sshInterfaceMedium_right {r a eps ω : ℝ}
    (hr : 0 < r) (ha : 0 < a) (heps : |eps| < 1 / 2 - a) (hω : ω ≠ 0) :
    helmholtzTransferMatrix (sshInterfaceMedium r a eps) ω 0 1 = sshInterfaceTB r a eps ω := by
  obtain ⟨hneg, hpos⟩ := abs_lt.mp heps
  have hmed := isPeriodicSymmetricMedium_sshPeriodicMedium (d := 1 / 2 + eps) (a := a) hr
  have hcongr : helmholtzTransferMatrix (sshInterfaceMedium r a eps) ω 0 1 =
      helmholtzTransferMatrix (sshPeriodicMedium r (1 / 2 + eps) a) ω 0 1 := by
    refine helmholtzTransferMatrix_congr_ae (isInvSqLocIntegrable_sshInterfaceMedium r a eps)
      hmed.2.1 ω 0 1 ?_
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [sshInterfaceMedium_apply, not_lt.mpr hx.1.le]
  rw [hcongr,
    helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha (by linarith) (by linarith) hω,
    sshInterfaceTB_eq_sshTransferMat]

private lemma symm_five_product_diag_eq (l₁ a l₂ r ω : ℝ) :
    let M := piecewiseConstTransferMat 1 l₁ ω * piecewiseConstTransferMat r a ω *
      piecewiseConstTransferMat 1 l₂ ω * piecewiseConstTransferMat r a ω *
      piecewiseConstTransferMat 1 l₁ ω
    M 0 0 = M 1 1 := by
  intro M
  have hdet : M.det = 1 := by simp only [M, Matrix.det_mul, det_piecewiseConstTransferMat, mul_one]
  have hconj : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      helmholtzSymmetryMat * (X * Y) * helmholtzSymmetryMat =
        (helmholtzSymmetryMat * X * helmholtzSymmetryMat) *
        (helmholtzSymmetryMat * Y * helmholtzSymmetryMat) := fun X Y ↦ by
    have hsq : helmholtzSymmetryMat * (X * (helmholtzSymmetryMat * helmholtzSymmetryMat) * Y) *
        helmholtzSymmetryMat = (helmholtzSymmetryMat * X * helmholtzSymmetryMat) *
        (helmholtzSymmetryMat * Y * helmholtzSymmetryMat) := by simp only [Matrix.mul_assoc]
    simpa only [helmholtzSymmetryMat_sq, mul_one] using hsq
  have hA := helmholtzSymmetryMat_mul_piecewiseConstTransferMat 1 l₁ ω
  have hB := helmholtzSymmetryMat_mul_piecewiseConstTransferMat r a ω
  have hC := helmholtzSymmetryMat_mul_piecewiseConstTransferMat 1 l₂ ω
  rw [piecewiseConstTransferMat_neg_len] at hA hB hC
  have hsym : helmholtzSymmetryMat * M * helmholtzSymmetryMat = M⁻¹ := by
    simp only [M, hconj, hA, hB, hC, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) (hsym.trans (by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]))
  rw [Matrix.adjugate_fin_two, helmholtzSymmetryMat_def] at h00
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00

/-- **Lemma 5.** For all `r, a, ε, ω ∈ ℝ`, `(T_A)_{1,1} = (T_A)_{2,2}` and
`(T_B)_{1,1} = (T_B)_{2,2}`. -/
theorem lem_Tequal_sshInterface (r a eps ω : ℝ) :
    (sshInterfaceTA r a eps ω) 0 0 = (sshInterfaceTA r a eps ω) 1 1 ∧
      (sshInterfaceTB r a eps ω) 0 0 = (sshInterfaceTB r a eps ω) 1 1 :=
  ⟨symm_five_product_diag_eq _ _ _ _ _, symm_five_product_diag_eq _ _ _ _ _⟩

/-- Explicit trigonometric expansion `\eqref{eq:TA_full}` of `(T_A)_{11}`. -/
theorem sshInterfaceTA_apply_zero_zero_eq {r a eps ω : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) :
    let α := (1 / 2 + eps - a) * ω
    let β := (1 / 2 - eps - a) * ω
    let γ := r * a * ω
    (sshInterfaceTA r a eps ω) 0 0 =
      (1 / (2 * r ^ 2)) * (
        2 * r ^ 2 * Real.cos β * Real.cos α * Real.cos (2 * γ)
        - 2 * r ^ 2 * Real.sin β * Real.sin α * Real.cos γ ^ 2
        + Real.sin β * Real.sin α * Real.sin γ ^ 2
        + r ^ 4 * Real.sin β * Real.sin α * Real.sin γ ^ 2
        - r * Real.cos α * Real.sin β * Real.sin (2 * γ)
        - r * Real.cos β * Real.sin α * Real.sin (2 * γ)
        - r ^ 3 * Real.cos α * Real.sin β * Real.sin (2 * γ)
        - r ^ 3 * Real.cos β * Real.sin α * Real.sin (2 * γ)) := by
  intro α β γ
  have hcos_a : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul (α / 2); have hpy := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h; linarith
  have hsin_a : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have h := Real.sin_two_mul (α / 2); rwa [show 2 * (α / 2) = α by ring] at h
  have hcos_2g : Real.cos (2 * γ) = Real.cos γ ^ 2 - Real.sin γ ^ 2 := by
    have h := Real.cos_two_mul γ; have hpy := Real.sin_sq_add_cos_sq γ; linarith
  have hsin_2g : Real.sin (2 * γ) = 2 * Real.sin γ * Real.cos γ := Real.sin_two_mul γ
  have ha_half : 1 * ((1 / 2 + eps - a) / 2) * ω = α / 2 := by simp [α]; ring
  have hb_eq : 1 * (1 / 2 - eps - a) * ω = β := by simp [β]
  have hg_eq : r * a * ω = γ := rfl
  simp only [sshInterfaceTA_def, Matrix.mul_apply, Fin.sum_univ_two,
    piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
    piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one,
    ha_half, hb_eq, hg_eq]
  rw [hcos_a, hsin_a, hcos_2g, hsin_2g]; field_simp [hr, hω]; ring

/-- **Lemma 6.** For all `r, a, ε, ω ∈ ℝ`, `(T_B)_{1,1} = (T_A)_{1,1}` and
`(T_B)_{2,2} = (T_A)_{2,2}`. -/
theorem lem_Pzero_sshInterface (r a eps ω : ℝ) :
    (sshInterfaceTB r a eps ω) 0 0 = (sshInterfaceTA r a eps ω) 0 0 ∧
      (sshInterfaceTB r a eps ω) 1 1 = (sshInterfaceTA r a eps ω) 1 1 := by
  have h00 : (sshInterfaceTB r a eps ω) 0 0 = (sshInterfaceTA r a eps ω) 0 0 := by
    by_cases h0 : r * ω = 0
    · have h1 : r * a * ω = 0 := by linear_combination a * h0
      have hB : piecewiseConstTransferMat r a ω = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
      simp only [sshInterfaceTB_def, sshInterfaceTA_def, hB, mul_one,
        piecewiseConstTransferMat_mul]
      congr 1; ring
    · have hr : r ≠ 0 := left_ne_zero_of_mul h0
      have hω : ω ≠ 0 := right_ne_zero_of_mul h0
      rw [sshInterfaceTB_eq_sshInterfaceTA_neg, sshInterfaceTA_apply_zero_zero_eq hr hω,
        sshInterfaceTA_apply_zero_zero_eq hr hω]
      have hα : (1 / 2 + -eps - a) * ω = (1 / 2 - eps - a) * ω := by ring
      have hβ : (1 / 2 - -eps - a) * ω = (1 / 2 + eps - a) * ω := by ring
      rw [hα, hβ]; ring
  have h11 : (sshInterfaceTB r a eps ω) 1 1 = (sshInterfaceTA r a eps ω) 1 1 := by
    rw [← (lem_Tequal_sshInterface r a eps ω).2, ← (lem_Tequal_sshInterface r a eps ω).1, h00]
  exact ⟨h00, h11⟩

/-- Corollary of Lemma 6: if `ε • P = T_B - T_A` with `ε ≠ 0`, then `P_{1,1} = P_{2,2} = 0`. -/
theorem sshInterface_P_diag_eq_zero {r a eps ω : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (heps : eps ≠ 0) (hP : eps • P = sshInterfaceTB r a eps ω - sshInterfaceTA r a eps ω) :
    P 0 0 = 0 ∧ P 1 1 = 0 := by
  obtain ⟨h00, h11⟩ := lem_Pzero_sshInterface r a eps ω
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hP
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hP
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, h00, h11, sub_self,
    mul_eq_zero, heps, false_or] at h0 h1
  exact ⟨h0, h1⟩

end SSHInterface

/-! ### 5. Multi-Defect Rainbow-Filtering Transfer Matrix -/

section RainbowFiltering

/-- Composite transfer matrix `D₂ * T^N * D₁` across two defects `D₁, D₂` separated by `N`
unperturbed unit cells. -/
@[expose] def rainbowDoubleDefectTransferMat (T D₁ D₂ : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  D₂ * T ^ N * D₁

theorem rainbowDoubleDefectTransferMat_def (T D₁ D₂ : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) :
    rainbowDoubleDefectTransferMat T D₁ D₂ N = D₂ * T ^ N * D₁ := rfl

@[simp, grind =] theorem rainbowDoubleDefectTransferMat_apply
    (T D₁ D₂ : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) :
    rainbowDoubleDefectTransferMat T D₁ D₂ N = D₂ * T ^ N * D₁ := rfl

/-- Unimodularity `det(D₂ * T^N * D₁) = 1` when `T`, `D₁`, and `D₂` are unimodular. -/
theorem det_rainbowDoubleDefectTransferMat {T D₁ D₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T.det = 1) (hD₁ : D₁.det = 1) (hD₂ : D₂.det = 1) (N : ℕ) :
    (rainbowDoubleDefectTransferMat T D₁ D₂ N).det = 1 := by
  simp [Matrix.det_mul, Matrix.det_pow, hT, hD₁, hD₂]

/-- Transfer matrix across `[x₀, x₀ + (N + 2) * h]` for a double-defect medium with defect
matrices `D₁` on `[x₀, x₀ + h]` and `D₂` on `[x₀ + (N + 1) * h, x₀ + (N + 2) * h]` separated by
`N` periodic cells of `(c₀, h)`. -/
theorem helmholtzTransferMatrix_doubleDefect {c c₀ : ℝ → ℝ} {h ω x₀ : ℝ}
    (hc : IsInvSqLocIntegrable c) (hmed : IsPeriodicSymmetricMedium c₀ h) (N : ℕ)
    (hbg : ∀ k : ℕ, k < N →
      ∀ᵐ t ∂volume.restrict (Icc 0 h),
        (c (x₀ + ((k + 1 : ℕ) : ℝ) * h + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2) :
    rainbowDoubleDefectTransferMat (helmholtzTransferMatrix c₀ ω 0 h)
      (helmholtzTransferMatrix c ω x₀ (x₀ + h))
      (helmholtzTransferMatrix c ω (x₀ + ((N + 1 : ℕ) : ℝ) * h)
        (x₀ + ((N + 2 : ℕ) : ℝ) * h)) N =
      helmholtzTransferMatrix c ω x₀ (x₀ + ((N + 2 : ℕ) : ℝ) * h) := by
  have hmid : ∀ m : ℕ, m ≤ N →
      helmholtzTransferMatrix c ω (x₀ + h) (x₀ + ((m + 1 : ℕ) : ℝ) * h) =
        (helmholtzTransferMatrix c₀ ω 0 h) ^ m := by
    intro m hm; induction m with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hm
      have hcell : helmholtzTransferMatrix c ω (x₀ + ((k + 1 : ℕ) : ℝ) * h)
          (x₀ + ((k + 2 : ℕ) : ℝ) * h) = helmholtzTransferMatrix c₀ ω 0 h := by
        have hsh := helmholtzTransferMatrix_shift hc hmed.2.1 ω
          (x₀ + ((k + 1 : ℕ) : ℝ) * h) hmed.1.le (by
            filter_upwards [hbg k hk_lt] with t ht; simpa only [add_comm t] using ht)
        rwa [show 0 + (x₀ + ((k + 1 : ℕ) : ℝ) * h) = x₀ + ((k + 1 : ℕ) : ℝ) * h by ring,
          show h + (x₀ + ((k + 1 : ℕ) : ℝ) * h) = x₀ + ((k + 2 : ℕ) : ℝ) * h by
            push_cast; ring] at hsh
      rw [helmholtzTransferMatrix_cocycle hc ω (x₀ + h) (x₀ + ((k + 1 : ℕ) : ℝ) * h)
        (x₀ + ((k + 2 : ℕ) : ℝ) * h), hcell, ih (Nat.le_of_lt hk_lt), pow_succ']
  rw [rainbowDoubleDefectTransferMat_def, ← hmid N le_rfl,
    ← helmholtzTransferMatrix_cocycle hc ω (x₀ + h) (x₀ + ((N + 1 : ℕ) : ℝ) * h)
      (x₀ + ((N + 2 : ℕ) : ℝ) * h),
    ← helmholtzTransferMatrix_cocycle hc ω x₀ (x₀ + h) (x₀ + ((N + 2 : ℕ) : ℝ) * h)]

/-- Two-defect secular determinant condition: `(D₂ T^N D₁) (S v₁)` is collinear with `v₁` (`v₁ ≠ 0`)
if and only if their `2 × 2` determinant vanishes. -/
theorem rainbowDoubleDefect_secular_iff {T D₁ D₂ : Matrix (Fin 2) (Fin 2) ℝ} {N : ℕ}
    {v₁ : Fin 2 → ℝ} (hv₁ : v₁ ≠ 0) :
    (∃ α : ℝ, rainbowDoubleDefectTransferMat T D₁ D₂ N *ᵥ (helmholtzSymmetryMat *ᵥ v₁) =
        α • v₁) ↔
      v₁ 0 * (rainbowDoubleDefectTransferMat T D₁ D₂ N *ᵥ (helmholtzSymmetryMat *ᵥ v₁)) 1 -
        v₁ 1 * (rainbowDoubleDefectTransferMat T D₁ D₂ N *ᵥ
          (helmholtzSymmetryMat *ᵥ v₁)) 0 = 0 := by
  set w := rainbowDoubleDefectTransferMat T D₁ D₂ N *ᵥ (helmholtzSymmetryMat *ᵥ v₁)
  refine ⟨fun ⟨α, hw⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · have h0 := congrFun hw 0; have h1 := congrFun hw 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1; rw [h0, h1]; ring
  · by_cases hv0 : v₁ 0 = 0
    · have hv1 : v₁ 1 ≠ 0 := fun hc ↦ hv₁ (by ext i; fin_cases i <;> assumption)
      have hw0 : w 0 = 0 := by
        rw [hv0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left hv1
      refine ⟨w 1 / v₁ 1, ?_⟩; ext i; fin_cases i <;> simp [hv0, hw0, div_mul_cancel₀ _ hv1]
    · refine ⟨w 0 / v₁ 0, ?_⟩; ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hv0]
      · simp only [Pi.smul_apply, smul_eq_mul]; change w 1 = w 0 / v₁ 0 * v₁ 1
        rw [div_mul_eq_mul_div, ← show w 1 * v₁ 0 = w 0 * v₁ 1 by linarith,
          mul_div_cancel_right₀ _ hv0]

/-- Eigenbasis propagation across `N` unperturbed unit cells in a double-defect medium. -/
theorem rainbowDoubleDefect_eigenbasis_expansion {T D₁ D₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ α₁ β₁ : ℝ} {v₁ v₂ : Fin 2 → ℝ}
    (hv₁ : T *ᵥ v₁ = lam₁ • v₁) (hv₂ : T *ᵥ v₂ = lam₂ • v₂)
    (hD₁ : D₁ *ᵥ (helmholtzSymmetryMat *ᵥ v₁) = α₁ • v₁ + β₁ • v₂) (N : ℕ) :
    rainbowDoubleDefectTransferMat T D₁ D₂ N *ᵥ (helmholtzSymmetryMat *ᵥ v₁) =
      (α₁ * lam₁ ^ N) • (D₂ *ᵥ v₁) + (β₁ * lam₂ ^ N) • (D₂ *ᵥ v₂) := by
  have hpow : ∀ {v : Fin 2 → ℝ} {lam : ℝ}, T *ᵥ v = lam • v → (T ^ N) *ᵥ v = (lam ^ N) • v := by
    intro v lam hv; induction N with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ',
        mul_comm (lam ^ k) lam]
  rw [rainbowDoubleDefectTransferMat_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD₁,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hpow hv₁, hpow hv₂]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_smul]

end RainbowFiltering

end Papers.arxiv_2202_07324
