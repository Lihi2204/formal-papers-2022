module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi, "On the degree of
   approximation of continuous functions by a linear transformation of their Fourier series",
   arXiv:2202.00148, https://arxiv.org/abs/2202.00148, DOI: https://doi.org/10.46298/cm.9273.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi,
"On the degree of approximation of continuous functions by a linear transformation of their Fourier
series", arXiv:2202.00148 (v1), https://arxiv.org/abs/2202.00148 (Communications in Mathematics 30
(2022), no. 1, 37-53, DOI: 10.46298/cm.9273). Original paper copyright (c) 2022 Xhevat Z. Krasniqi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Analysis.Fourier.Modulus
public import Papers.arxiv_2202_00148.Defs

/-!
# Modulus of Continuity, Mediate Functions, and Weighted Variation Matrix Classes

This module develops the uniform modulus of continuity `ω(δ, f)`, Lipschitz-Hölder classes
`Lip(α)`, mediate-function growth hypotheses, monotone/Leindler (`RBVS`/`HBVS`)/Krasniqi weighted
row-variation matrix classes, Nörlund and Riesz means, and the canonical Lipschitz mediate function
for Xhevat Z. Krasniqi, *On the degree of approximation of continuous functions by a linear
transformation of their Fourier series* (`arXiv:2202.00148v1`).

## Main declarations

* `Papers.arxiv_2202_00148.modulusOfContinuity`, `Papers.arxiv_2202_00148.IsPeriodicLipschitz`,
  `Papers.arxiv_2202_00148.IsMediateUpperBoundOn`,
  `Papers.arxiv_2202_00148.IsMediateUpperBound`,
  `Papers.arxiv_2202_00148.IsLocalMediateUpperBound`,
  `Papers.arxiv_2202_00148.IsMediateIntegralBoundOn`,
  `Papers.arxiv_2202_00148.IsMediateIntegralBound`,
  `Papers.arxiv_2202_00148.IsLocalMediateIntegralBound`: modulus of continuity `ω(δ, f)`,
  Lipschitz-Hölder classes `Lip(α)`, and mediate-function integral conditions.
* `Papers.arxiv_2202_00148.IsLowerTriangular`, `Papers.arxiv_2202_00148.IsNonnegMatrix`,
  `Papers.arxiv_2202_00148.IsNormalizedMatrix`, `Papers.arxiv_2202_00148.IsNondecRowMatrix`,
  `Papers.arxiv_2202_00148.IsNonincRowMatrix`, `Papers.arxiv_2202_00148.IsRBVS`,
  `Papers.arxiv_2202_00148.IsHBVS`, `Papers.arxiv_2202_00148.IsRowRBVMatrix`,
  `Papers.arxiv_2202_00148.IsRowHBVMatrix`, `Papers.arxiv_2202_00148.weightedTerm`,
  `Papers.arxiv_2202_00148.IsWeightedRowHBV`, `Papers.arxiv_2202_00148.IsWeightedRowRBV`,
  `Papers.arxiv_2202_00148.IsWeightedRowHBVRow`,
  `Papers.arxiv_2202_00148.IsWeightedRowRBVRow`, `Papers.arxiv_2202_00148.rowPartialSum`:
  classical monotone, Leindler `RBVS`/`HBVS`, and Lenski–Szal / Krasniqi weighted variation
  conditions, together with their `β = 0` and `(k + 1)^{-β} a_{n,k}` comparison relations.
* `Papers.arxiv_2202_00148.weightPartialSum`, `Papers.arxiv_2202_00148.norlundMatrix`,
  `Papers.arxiv_2202_00148.norlundMean`, `Papers.arxiv_2202_00148.rieszMatrix`,
  `Papers.arxiv_2202_00148.rieszMean`, `Papers.arxiv_2202_00148.lipschitzMediateFun`:
  Nörlund means `N_n(f)`, Riesz means `R_n(f)`, and the Lipschitz mediate function `H(u)`.

## Source correspondence

* `648-Krasniqi-1.tex` (Section 1, lines 28–130):
  * Modulus of continuity `ω(δ, f)` (line 28) — `modulusOfContinuity`.
  * `\eqref{eq11}`, `\eqref{eq12}`, `\eqref{eq18}` — `IsNonnegMatrix`, `IsNormalizedMatrix`,
    `IsNondecRowMatrix`, `IsNonincRowMatrix`.
  * `\eqref{eq13}`, `\eqref{eq14}` — `IsMediateUpperBoundOn`, `IsMediateUpperBound`,
    `IsLocalMediateUpperBound`, `IsMediateIntegralBoundOn`, `IsMediateIntegralBound`,
    `IsLocalMediateIntegralBound`.
  * `RBVS`, `HBVS`, `\eqref{eq23}`, `\eqref{eq24}` (lines 88–106) — `IsRBVS`, `IsHBVS`,
    `IsRowRBVMatrix`, `IsRowHBVMatrix`.
  * `\eqref{star}`, `\eqref{starstar}` and Remark 1.6 (lines 114–130) — `weightedTerm`,
    `IsWeightedRowHBV`, `IsWeightedRowRBV`, `invPowWeightedMatrix`,
    `isWeightedRowHBV_zero_iff`, `isWeightedRowRBV_zero_iff`,
    `isRowHBVMatrix_of_isNondecRowMatrix`, `isRowRBVMatrix_of_isNonincRowMatrix`,
    `isWeightedRowHBV_of_isRowHBVMatrix_invPowWeightedMatrix`,
    `isRowRBVMatrix_invPowWeightedMatrix_of_isWeightedRowRBV`,
    `isWeightedRowHBVRow_of_isHBVS_invPowWeightedMatrix`,
    `isRBVS_invPowWeightedMatrix_of_isWeightedRowRBVRow`.
* Section 2–4 partial sums, Nörlund, Riesz, and Lipschitz definitions (lines 179, 457–515):
  * `rowPartialSum`, `weightPartialSum`, `norlundMatrix`, `norlundMean`, `rieszMatrix`,
    `rieszMean`, `IsPeriodicLipschitz`, `lipschitzMediateFun`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2202_00148

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! ### 1. Modulus of Continuity, Lipschitz Classes, and Mediate Functions -/

/-- Uniform modulus of continuity `ω(δ, f)` of `f : C(AddCircle (2 * π), ℝ)` at scale `δ : ℝ`. -/
def modulusOfContinuity (f : C(Circle2Pi, ℝ)) (δ : ℝ) : ℝ := AddCircle.supModulus (⇑f) δ

theorem modulusOfContinuity_def (f : C(Circle2Pi, ℝ)) (δ : ℝ) :
    modulusOfContinuity f δ = AddCircle.supModulus (⇑f) δ := by rfl

private lemma isBounded_range_circleMap (f : C(Circle2Pi, ℝ)) :
    Bornology.IsBounded (Set.range (⇑f)) := (isCompact_range f.continuous).isBounded

theorem modulusOfContinuity_nonneg (f : C(Circle2Pi, ℝ)) (δ : ℝ) : 0 ≤ modulusOfContinuity f δ :=
  AddCircle.supModulus_nonneg (⇑f) δ
theorem modulusOfContinuity_of_nonpos (f : C(Circle2Pi, ℝ)) {δ : ℝ} (hδ : δ ≤ 0) :
    modulusOfContinuity f δ = 0 := AddCircle.supModulus_of_nonpos (⇑f) hδ
@[simp, grind =] theorem modulusOfContinuity_zero (f : C(Circle2Pi, ℝ)) :
    modulusOfContinuity f 0 = 0 := AddCircle.supModulus_zero (⇑f)
@[simp, grind =] theorem modulusOfContinuity_zero_fun (δ : ℝ) : modulusOfContinuity 0 δ = 0 :=
  AddCircle.supModulus_zero_fun δ
@[simp] theorem modulusOfContinuity_const (c : ℝ) (δ : ℝ) :
    modulusOfContinuity (ContinuousMap.const _ c) δ = 0 := AddCircle.supModulus_const c δ

/-- Monotonicity of `δ ↦ modulusOfContinuity f δ` on `ℝ`. -/
theorem modulusOfContinuity_mono (f : C(Circle2Pi, ℝ)) : Monotone (modulusOfContinuity f) :=
  AddCircle.supModulus_mono (isBounded_range_circleMap f)

/-- Scale subadditivity of `modulusOfContinuity f` for `0 ≤ δ₁`, `0 ≤ δ₂`. -/
theorem modulusOfContinuity_add_le (f : C(Circle2Pi, ℝ)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hδ₂ : 0 ≤ δ₂) :
    modulusOfContinuity f (δ₁ + δ₂) ≤ modulusOfContinuity f δ₁ + modulusOfContinuity f δ₂ :=
  AddCircle.supModulus_add_le (isBounded_range_circleMap f) hδ₁ hδ₂

/-- Vanishing `modulusOfContinuity f δ → 0` as `δ → 0`. -/
theorem tendsto_modulusOfContinuity_nhds_zero (f : C(Circle2Pi, ℝ)) :
    Tendsto (modulusOfContinuity f) (𝓝 0) (𝓝 0) :=
  AddCircle.tendsto_supModulus_nhds_zero f.continuous

/-- Pointwise difference bound `|f x - f y| ≤ modulusOfContinuity f δ` when `0 ≤ δ` and
`dist x y ≤ δ`. -/
theorem abs_sub_le_modulusOfContinuity (f : C(Circle2Pi, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    {x y : Circle2Pi} (hxy : dist x y ≤ δ) : |f x - f y| ≤ modulusOfContinuity f δ :=
  Real.norm_eq_abs (f x - f y) ▸
    AddCircle.norm_sub_le_supModulus (isBounded_range_circleMap f) hδ hxy

private lemma norm_coe_twoPi_le_abs (t : ℝ) : ‖(t : Circle2Pi)‖ ≤ |t| := by
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi)) (m := t))

theorem abs_add_coe_sub_le_modulusOfContinuity (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) (t : ℝ) :
    |f (x + (t : Circle2Pi)) - f x| ≤ modulusOfContinuity f |t| :=
  abs_sub_le_modulusOfContinuity f (abs_nonneg t) (by
    simpa only [dist_eq_norm, add_sub_cancel_left] using norm_coe_twoPi_le_abs t)

/-- Bound `|symDiff f x t| ≤ modulusOfContinuity f t` for all `0 ≤ t`. -/
theorem abs_symDiff_le_modulusOfContinuity (f : C(Circle2Pi, ℝ)) (x : Circle2Pi) {t : ℝ}
    (ht : 0 ≤ t) : |symDiff f x t| ≤ modulusOfContinuity f t := by
  have h₁ := abs_add_coe_sub_le_modulusOfContinuity f x t
  have h₂ := abs_add_coe_sub_le_modulusOfContinuity f x (-t)
  rw [QuotientAddGroup.mk_neg, ← sub_eq_add_neg, abs_neg] at h₂
  rw [abs_of_nonneg ht] at h₁ h₂
  rw [show symDiff f x t =
      (1 / 2 : ℝ) * ((f (x + (t : Circle2Pi)) - f x) + (f (x - (t : Circle2Pi)) - f x)) by
        rw [symDiff_def]; ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  linarith [abs_add_le (f (x + (t : Circle2Pi)) - f x) (f (x - (t : Circle2Pi)) - f x)]

/-- Equivalence between `modulusOfContinuity f δ` (`0 ≤ δ`) and the real-shift supremum
`sup_{|h| ≤ δ, x ∈ ℝ} |f(x + h) - f(x)|`. -/
theorem modulusOfContinuity_eq_sSup_shift (f : C(Circle2Pi, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    modulusOfContinuity f δ =
      sSup {r : ℝ | ∃ x h : ℝ, |h| ≤ δ ∧
        r = |f ((x + h : ℝ) : Circle2Pi) - f (x : Circle2Pi)|} := by
  set S : Set ℝ := {r : ℝ | ∃ x h : ℝ, |h| ≤ δ ∧
    r = |f ((x + h : ℝ) : Circle2Pi) - f (x : Circle2Pi)|}
  have hbdd : BddAbove S := ⟨2 * ‖f‖, by
    rintro _ ⟨x, h, -, rfl⟩
    have h₁ : |f ((x + h : ℝ) : Circle2Pi)| ≤ ‖f‖ := Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _
    have h₂ : |f (x : Circle2Pi)| ≤ ‖f‖ := Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _
    linarith [abs_sub (f ((x + h : ℝ) : Circle2Pi)) (f (x : Circle2Pi))]⟩
  refine le_antisymm ?_ (Real.sSup_le ?_ (modulusOfContinuity_nonneg f δ))
  · rw [modulusOfContinuity_def, AddCircle.supModulus_def, max_eq_right hδ]
    refine Real.sSup_le ?_ (le_csSup hbdd ⟨0, 0, by simpa using hδ, by simp⟩)
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩; dsimp only
    induction v using QuotientAddGroup.induction_on with | H x =>
    obtain ⟨h, hh_coe, hh_abs, -⟩ := AddCircle.exists_coe_eq_and_abs_eq_norm (u - (x : Circle2Pi))
    have hu_eq : u = ((x + h : ℝ) : Circle2Pi) := by
      rw [QuotientAddGroup.mk_add, hh_coe, add_sub_cancel]
    exact le_csSup hbdd ⟨x, h, hh_abs.trans_le (dist_eq_norm u _ ▸ huv), by
      rw [hu_eq, Real.norm_eq_abs]⟩
  · rintro _ ⟨x, h, hh, rfl⟩
    rw [QuotientAddGroup.mk_add]
    exact (abs_add_coe_sub_le_modulusOfContinuity f _ h).trans (modulusOfContinuity_mono f hh)

/-- `modulusOfContinuity f` is interval-integrable on `a..b` for all `a, b : ℝ`. -/
theorem intervalIntegrable_modulusOfContinuity (f : C(Circle2Pi, ℝ)) (a b : ℝ) :
    IntervalIntegrable (modulusOfContinuity f) MeasureTheory.volume a b :=
  (modulusOfContinuity_mono f).intervalIntegrable

/-- `t ↦ modulusOfContinuity f t / t ^ 2` is interval-integrable on `u..v` for `0 < u`, `0 < v`. -/
theorem intervalIntegrable_modulusOfContinuity_div_sq (f : C(Circle2Pi, ℝ)) {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) :
    IntervalIntegrable (fun t ↦ modulusOfContinuity f t / t ^ 2) MeasureTheory.volume u v := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc u v) :=
    (continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 ((lt_min hu hv).trans_le ht.1).ne'
  simpa only [div_eq_mul_inv] using
    (intervalIntegrable_modulusOfContinuity f u v).mul_continuousOn hcont

/-- Periodic Lipschitz-Hölder class `Lip(α)` on `C(AddCircle (2 * π), ℝ)`. -/
def IsPeriodicLipschitz (α : ℝ) (f : C(Circle2Pi, ℝ)) : Prop :=
  ∃ C > 0, ∀ δ ≥ 0, modulusOfContinuity f δ ≤ C * δ ^ α

theorem isPeriodicLipschitz_def (α : ℝ) (f : C(Circle2Pi, ℝ)) :
    IsPeriodicLipschitz α f ↔ ∃ C > 0, ∀ δ ≥ 0, modulusOfContinuity f δ ≤ C * δ ^ α := by rfl

/-- For `0 ≤ α`, `IsPeriodicLipschitz α f` is equivalent to `|f x - f y| ≤ C * dist x y ^ α`. -/
theorem isPeriodicLipschitz_iff_abs_sub_le {α : ℝ} (hα : 0 ≤ α) (f : C(Circle2Pi, ℝ)) :
    IsPeriodicLipschitz α f ↔ ∃ C > 0, ∀ x y : Circle2Pi, |f x - f y| ≤ C * dist x y ^ α := by
  refine ⟨fun ⟨C, hC, hmod⟩ ↦ ⟨C, hC, fun x y ↦
    (abs_sub_le_modulusOfContinuity f dist_nonneg le_rfl).trans (hmod (dist x y) dist_nonneg)⟩,
    fun ⟨C, hC, hxy⟩ ↦ ⟨C, hC, fun δ hδ ↦ ?_⟩⟩
  rw [modulusOfContinuity_def]
  exact AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow hα hC.le
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using hxy x y) hδ

/-- Lifting a Hölder-continuous `2π`-periodic `g : ℝ → ℝ` yields `IsPeriodicLipschitz α`. -/
theorem isPeriodicLipschitz_liftTwoPiPeriodic {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C) {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hcont : Continuous g)
    (hholder : ∀ x y : ℝ, |g x - g y| ≤ C * |x - y| ^ α) :
    IsPeriodicLipschitz α (liftTwoPiPeriodic g hper hcont) := by
  rw [isPeriodicLipschitz_iff_abs_sub_le hα]
  refine ⟨C, hC, fun u v ↦ ?_⟩
  induction v using QuotientAddGroup.induction_on with | H y =>
  obtain ⟨h, hh_coe, hh_abs, -⟩ := AddCircle.exists_coe_eq_and_abs_eq_norm (u - (y : Circle2Pi))
  have hu : u = ((y + h : ℝ) : Circle2Pi) := by
    rw [QuotientAddGroup.mk_add, hh_coe, add_sub_cancel]
  rw [hu, liftTwoPiPeriodic_coe, liftTwoPiPeriodic_coe, dist_eq_norm, QuotientAddGroup.mk_add,
    add_sub_cancel_left, hh_coe, ← hh_abs]
  simpa only [add_sub_cancel_left] using hholder (y + h) y

/-- Mediate-function tail-integral upper bound `∫_u^π t^{-2} ω(t, f) dt ≤ C * H(u)` on `(0, δ₀]`. -/
def IsMediateUpperBoundOn (f : C(Circle2Pi, ℝ)) (H : ℝ → ℝ) (δ₀ : ℝ) : Prop :=
  ∃ C > 0, ∀ u ∈ Set.Ioc 0 δ₀, ∫ t in u..Real.pi, modulusOfContinuity f t / t ^ 2 ≤ C * H u

theorem isMediateUpperBoundOn_def (f : C(Circle2Pi, ℝ)) (H : ℝ → ℝ) (δ₀ : ℝ) :
    IsMediateUpperBoundOn f H δ₀ ↔ ∃ C > 0, ∀ u ∈ Set.Ioc 0 δ₀,
      ∫ t in u..Real.pi, modulusOfContinuity f t / t ^ 2 ≤ C * H u := by rfl

/-- Global mediate-function upper bound on `(0, π]`. -/
def IsMediateUpperBound (f : C(Circle2Pi, ℝ)) (H : ℝ → ℝ) : Prop :=
  IsMediateUpperBoundOn f H Real.pi

theorem isMediateUpperBound_def (f : C(Circle2Pi, ℝ)) (H : ℝ → ℝ) :
    IsMediateUpperBound f H ↔ IsMediateUpperBoundOn f H Real.pi := by rfl

/-- Asymptotic right-neighborhood (`u → 0⁺`) mediate-function upper bound. -/
def IsLocalMediateUpperBound (f : C(Circle2Pi, ℝ)) (H : ℝ → ℝ) : Prop :=
  ∃ δ₀ > 0, IsMediateUpperBoundOn f H δ₀

theorem isLocalMediateUpperBound_def (f : C(Circle2Pi, ℝ)) (H : ℝ → ℝ) :
    IsLocalMediateUpperBound f H ↔ ∃ δ₀ > 0, IsMediateUpperBoundOn f H δ₀ := by rfl

theorem IsMediateUpperBoundOn.mono {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ} {δ₁ δ₂ : ℝ}
    (h : IsMediateUpperBoundOn f H δ₂) (hδ : δ₁ ≤ δ₂) : IsMediateUpperBoundOn f H δ₁ :=
  let ⟨C, hC, hbound⟩ := h; ⟨C, hC, fun u hu ↦ hbound u ⟨hu.1, hu.2.trans hδ⟩⟩

theorem IsMediateUpperBound.toLocal {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (h : IsMediateUpperBound f H) : IsLocalMediateUpperBound f H := ⟨Real.pi, Real.pi_pos, h⟩

/-- Mediate-function prefix-integral growth condition on `(0, δ₀]`: `H ≥ 0`, interval-integrable on
`0..t`, and `∫_0^t H(u) du ≤ C * (t * H t)` for all `t ∈ (0, δ₀]`. -/
def IsMediateIntegralBoundOn (H : ℝ → ℝ) (δ₀ : ℝ) : Prop :=
  (∀ u ∈ Set.Ioc 0 δ₀, 0 ≤ H u) ∧
    (∀ t ∈ Set.Ioc 0 δ₀, IntervalIntegrable H MeasureTheory.volume 0 t) ∧
    ∃ C > 0, ∀ t ∈ Set.Ioc 0 δ₀, ∫ u in (0 : ℝ)..t, H u ≤ C * (t * H t)

theorem isMediateIntegralBoundOn_def (H : ℝ → ℝ) (δ₀ : ℝ) :
    IsMediateIntegralBoundOn H δ₀ ↔
      (∀ u ∈ Set.Ioc 0 δ₀, 0 ≤ H u) ∧
        (∀ t ∈ Set.Ioc 0 δ₀, IntervalIntegrable H MeasureTheory.volume 0 t) ∧
        ∃ C > 0, ∀ t ∈ Set.Ioc 0 δ₀, ∫ u in (0 : ℝ)..t, H u ≤ C * (t * H t) := by rfl

/-- Global mediate-function prefix-integral condition on `(0, π]`. -/
def IsMediateIntegralBound (H : ℝ → ℝ) : Prop := IsMediateIntegralBoundOn H Real.pi

theorem isMediateIntegralBound_def (H : ℝ → ℝ) :
    IsMediateIntegralBound H ↔ IsMediateIntegralBoundOn H Real.pi := by rfl

/-- Asymptotic right-neighborhood (`t → 0⁺`) mediate-function prefix-integral condition. -/
def IsLocalMediateIntegralBound (H : ℝ → ℝ) : Prop := ∃ δ₀ > 0, IsMediateIntegralBoundOn H δ₀

theorem isLocalMediateIntegralBound_def (H : ℝ → ℝ) :
    IsLocalMediateIntegralBound H ↔ ∃ δ₀ > 0, IsMediateIntegralBoundOn H δ₀ := by rfl

theorem IsMediateIntegralBoundOn.mono {H : ℝ → ℝ} {δ₁ δ₂ : ℝ}
    (h : IsMediateIntegralBoundOn H δ₂) (hδ : δ₁ ≤ δ₂) : IsMediateIntegralBoundOn H δ₁ :=
  let ⟨hnonneg, hint, C, hC, hbound⟩ := h
  ⟨fun u hu ↦ hnonneg u ⟨hu.1, hu.2.trans hδ⟩, fun t ht ↦ hint t ⟨ht.1, ht.2.trans hδ⟩,
    C, hC, fun t ht ↦ hbound t ⟨ht.1, ht.2.trans hδ⟩⟩

theorem IsMediateIntegralBound.toLocal {H : ℝ → ℝ} (h : IsMediateIntegralBound H) :
    IsLocalMediateIntegralBound H := ⟨Real.pi, Real.pi_pos, h⟩

/-! ### 2. Matrix Classes, Sequence Variation Classes, and Weighted Conditions -/

/-- Lower-triangularity of an infinite real matrix `a : ℕ → ℕ → ℝ` (`a_{n,k} = 0` for `n < k`). -/
def IsLowerTriangular (a : ℕ → ℕ → ℝ) : Prop := ∀ n k : ℕ, n < k → a n k = 0

theorem isLowerTriangular_def (a : ℕ → ℕ → ℝ) :
    IsLowerTriangular a ↔ ∀ n k : ℕ, n < k → a n k = 0 := by rfl
theorem IsLowerTriangular.succ_eq_zero {a : ℕ → ℕ → ℝ} (ha : IsLowerTriangular a) (n : ℕ) :
    a n (n + 1) = 0 := ha n (n + 1) (Nat.lt_succ_self n)

/-- Entrywise nonnegativity `a_{n,k} ≥ 0` of `a : ℕ → ℕ → ℝ`. -/
def IsNonnegMatrix (a : ℕ → ℕ → ℝ) : Prop := ∀ n k : ℕ, 0 ≤ a n k

theorem isNonnegMatrix_def (a : ℕ → ℕ → ℝ) : IsNonnegMatrix a ↔ ∀ n k : ℕ, 0 ≤ a n k := by rfl

theorem isNonnegMatrix_iff_forall_le_of_isLowerTriangular {a : ℕ → ℕ → ℝ}
    (ha : IsLowerTriangular a) : IsNonnegMatrix a ↔ ∀ n : ℕ, ∀ k ≤ n, 0 ≤ a n k :=
  ⟨fun h n k _ ↦ h n k, fun h n k ↦
    (le_or_gt k n).elim (h n k) fun hnk ↦ by rw [ha n k hnk]⟩

/-- Row-sum normalization `∑_{k = 0}^n a_{n,k} = 1` for every `n : ℕ`. -/
def IsNormalizedMatrix (a : ℕ → ℕ → ℝ) : Prop := ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), a n k = 1

theorem isNormalizedMatrix_def (a : ℕ → ℕ → ℝ) :
    IsNormalizedMatrix a ↔ ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), a n k = 1 := by rfl

/-- Every entry `a n k` (`k ≤ n`) of a nonnegative row-normalized matrix satisfies `a n k ≤ 1`. -/
theorem entry_le_one_of_isNormalizedMatrix {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a)
    (hnorm : IsNormalizedMatrix a) {n k : ℕ} (hk : k ≤ n) : a n k ≤ 1 := by
  rw [← hnorm n]
  exact Finset.single_le_sum (fun j _ ↦ hnn n j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Partial row sum `A_{n,τ} = ∑_{r = 0}^τ a_{n,r}`. -/
def rowPartialSum (a : ℕ → ℕ → ℝ) (n τ : ℕ) : ℝ := ∑ r ∈ Finset.range (τ + 1), a n r

theorem rowPartialSum_def (a : ℕ → ℕ → ℝ) (n τ : ℕ) :
    rowPartialSum a n τ = ∑ r ∈ Finset.range (τ + 1), a n r := by rfl
@[simp, grind =] theorem rowPartialSum_zero_right (a : ℕ → ℕ → ℝ) (n : ℕ) :
    rowPartialSum a n 0 = a n 0 := by simp [rowPartialSum]
theorem rowPartialSum_succ (a : ℕ → ℕ → ℝ) (n τ : ℕ) :
    rowPartialSum a n (τ + 1) = rowPartialSum a n τ + a n (τ + 1) :=
  Finset.sum_range_succ (a n) (τ + 1)
theorem rowPartialSum_nonneg {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a) (n τ : ℕ) :
    0 ≤ rowPartialSum a n τ := Finset.sum_nonneg fun r _ ↦ hnn n r
theorem rowPartialSum_mono {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a) (n : ℕ) :
    Monotone (rowPartialSum a n) := fun _ _ h₁₂ ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h₁₂))
    fun r _ _ ↦ hnn n r

/-- For a lower-triangular row-normalized matrix, `rowPartialSum a n τ = 1` whenever `n ≤ τ`. -/
theorem rowPartialSum_eq_one_of_ge {a : ℕ → ℕ → ℝ} (hlt : IsLowerTriangular a)
    (hnorm : IsNormalizedMatrix a) {n τ : ℕ} (h : n ≤ τ) : rowPartialSum a n τ = 1 := by
  rw [rowPartialSum_def, ← hnorm n]
  exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun r _ hr ↦
    hlt n r (by simp only [Finset.mem_range, not_lt] at hr; omega)).symm

/-- Row-wise nondecreasing condition `a_{n,k} ≤ a_{n,k+1}` for `0 ≤ k < n`. -/
def IsNondecRowMatrix (a : ℕ → ℕ → ℝ) : Prop := ∀ n k : ℕ, k < n → a n k ≤ a n (k + 1)

theorem isNondecRowMatrix_def (a : ℕ → ℕ → ℝ) :
    IsNondecRowMatrix a ↔ ∀ n k : ℕ, k < n → a n k ≤ a n (k + 1) := by rfl

/-- Row-wise nonincreasing condition `a_{n,k+1} ≤ a_{n,k}` for `0 ≤ k < n`. -/
def IsNonincRowMatrix (a : ℕ → ℕ → ℝ) : Prop := ∀ n k : ℕ, k < n → a n (k + 1) ≤ a n k

theorem isNonincRowMatrix_def (a : ℕ → ℕ → ℝ) :
    IsNonincRowMatrix a ↔ ∀ n k : ℕ, k < n → a n (k + 1) ≤ a n k := by rfl

/-- Leindler's class `RBVS` of rest bounded variation sequences. -/
def IsRBVS (c : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ c n) ∧ Tendsto c atTop (𝓝 0) ∧
    ∃ K > 0, ∀ m : ℕ, Summable (fun j : ℕ ↦ |c (m + j) - c (m + j + 1)|) ∧
      (∑' j : ℕ, |c (m + j) - c (m + j + 1)|) ≤ K * c m

theorem isRBVS_def (c : ℕ → ℝ) :
    IsRBVS c ↔ (∀ n : ℕ, 0 ≤ c n) ∧ Tendsto c atTop (𝓝 0) ∧
      ∃ K > 0, ∀ m : ℕ, Summable (fun j : ℕ ↦ |c (m + j) - c (m + j + 1)|) ∧
        (∑' j : ℕ, |c (m + j) - c (m + j + 1)|) ≤ K * c m := by rfl

/-- Leindler's class `HBVS` of head bounded variation sequences. -/
def IsHBVS (c : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ c n) ∧
    ∃ K > 0, (∀ m : ℕ, ∑ k ∈ Finset.range m, |c k - c (k + 1)| ≤ K * c m) ∨
      ∃ N : ℕ, c N ≠ 0 ∧ (∀ k : ℕ, N < k → c k = 0) ∧
        ∀ m ≤ N, ∑ k ∈ Finset.range m, |c k - c (k + 1)| ≤ K * c m

theorem isHBVS_def (c : ℕ → ℝ) :
    IsHBVS c ↔ (∀ n : ℕ, 0 ≤ c n) ∧
      ∃ K > 0, (∀ m : ℕ, ∑ k ∈ Finset.range m, |c k - c (k + 1)| ≤ K * c m) ∨
        ∃ N : ℕ, c N ≠ 0 ∧ (∀ k : ℕ, N < k → c k = 0) ∧
          ∀ m ≤ N, ∑ k ∈ Finset.range m, |c k - c (k + 1)| ≤ K * c m := by rfl

/-- Uniform row rest-bounded-variation matrix condition across all `n` and `0 ≤ m ≤ n`. -/
def IsRowRBVMatrix (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n,
    Summable (fun j : ℕ ↦ |a n (m + j) - a n (m + j + 1)|) ∧
      (∑' j : ℕ, |a n (m + j) - a n (m + j + 1)|) ≤ K * a n m

theorem isRowRBVMatrix_def (a : ℕ → ℕ → ℝ) :
    IsRowRBVMatrix a ↔ ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n,
      Summable (fun j : ℕ ↦ |a n (m + j) - a n (m + j + 1)|) ∧
        (∑' j : ℕ, |a n (m + j) - a n (m + j + 1)|) ≤ K * a n m := by rfl

/-- Uniform row head-bounded-variation matrix condition across all `n` and `0 ≤ m ≤ n`. -/
def IsRowHBVMatrix (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n, ∑ k ∈ Finset.range m, |a n k - a n (k + 1)| ≤ K * a n m

theorem isRowHBVMatrix_def (a : ℕ → ℕ → ℝ) :
    IsRowHBVMatrix a ↔
      ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n, ∑ k ∈ Finset.range m, |a n k - a n (k + 1)| ≤ K * a n m := by
  rfl

/-- Weighted first-difference magnitude
`(k + 1)^β * |a_{n,k} / (k + 1)^β - a_{n,k+1} / (k + 2)^β|`. -/
def weightedTerm (β : ℝ) (a : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ β * |a n k / ((k : ℝ) + 1) ^ β - a n (k + 1) / ((k : ℝ) + 2) ^ β|

theorem weightedTerm_def (β : ℝ) (a : ℕ → ℕ → ℝ) (n k : ℕ) :
    weightedTerm β a n k =
      ((k : ℝ) + 1) ^ β * |a n k / ((k : ℝ) + 1) ^ β - a n (k + 1) / ((k : ℝ) + 2) ^ β| := by rfl
theorem weightedTerm_nonneg (β : ℝ) (a : ℕ → ℕ → ℝ) (n k : ℕ) : 0 ≤ weightedTerm β a n k :=
  mul_nonneg (Real.rpow_nonneg (by positivity) β) (abs_nonneg _)
@[simp, grind =] theorem weightedTerm_zero_left (a : ℕ → ℕ → ℝ) (n k : ℕ) :
    weightedTerm 0 a n k = |a n k - a n (k + 1)| := by simp [weightedTerm]

theorem weightedTerm_eq_zero_of_gt {a : ℕ → ℕ → ℝ} (ha : IsLowerTriangular a) (β : ℝ) {n k : ℕ}
    (hk : n < k) : weightedTerm β a n k = 0 := by
  simp only [weightedTerm_def, ha n k hk, ha n (k + 1) (Nat.lt_succ_of_lt hk), zero_div, sub_zero,
    abs_zero, mul_zero]

/-- On the diagonal of a lower-triangular matrix, `weightedTerm β a n n = |a n n|`. -/
theorem weightedTerm_diag_of_isLowerTriangular {a : ℕ → ℕ → ℝ} (ha : IsLowerTriangular a) (β : ℝ)
    (n : ℕ) : weightedTerm β a n n = |a n n| := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
  rw [weightedTerm_def, ha.succ_eq_zero n, zero_div, sub_zero, abs_div, abs_of_pos hpos,
    mul_div_cancel₀ _ hpos.ne']

theorem summable_weightedTerm_of_isLowerTriangular {a : ℕ → ℕ → ℝ} (ha : IsLowerTriangular a)
    (β : ℝ) (n m : ℕ) : Summable (fun j : ℕ ↦ weightedTerm β a n (m + j)) :=
  summable_of_ne_finset_zero (s := Finset.range (n + 1 - m)) fun _ hj ↦
    weightedTerm_eq_zero_of_gt ha β (by rw [Finset.mem_range, not_lt] at hj; omega)

/-- For a lower-triangular matrix, `∑_{j = 0}^∞ weightedTerm β a n (m + j)` equals
`∑_{k = m}^n weightedTerm β a n k`. -/
theorem tsum_weightedTerm_eq_sum_Ico {a : ℕ → ℕ → ℝ} (ha : IsLowerTriangular a) (β : ℝ)
    (n m : ℕ) :
    (∑' j : ℕ, weightedTerm β a n (m + j)) = ∑ k ∈ Finset.Ico m (n + 1), weightedTerm β a n k := by
  rw [tsum_eq_sum (s := Finset.range (n + 1 - m)) fun j hj ↦
    weightedTerm_eq_zero_of_gt ha β (by rw [Finset.mem_range, not_lt] at hj; omega)]
  refine Finset.sum_nbij (fun j ↦ m + j) ?_ (fun _ _ _ _ h ↦ Nat.add_left_cancel h) ?_
    (fun _ _ ↦ rfl)
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
  · intro k hk; rw [Finset.mem_coe, Finset.mem_Ico] at hk
    exact ⟨k - m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩

theorem tsum_weightedTerm_diag_of_isLowerTriangular {a : ℕ → ℕ → ℝ} (ha : IsLowerTriangular a)
    (β : ℝ) (n : ℕ) : (∑' j : ℕ, weightedTerm β a n (n + j)) = |a n n| := by
  rw [tsum_weightedTerm_eq_sum_Ico ha β n n, Nat.Ico_succ_singleton, Finset.sum_singleton,
    weightedTerm_diag_of_isLowerTriangular ha β n]

/-- Fixed-row weighted head-bounded-variation condition at row `n`. -/
def IsWeightedRowHBVRow (β : ℝ) (a : ℕ → ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ K > 0, ∀ m ≤ n, ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ K * a n m

theorem isWeightedRowHBVRow_def (β : ℝ) (a : ℕ → ℕ → ℝ) (n : ℕ) :
    IsWeightedRowHBVRow β a n ↔
      ∃ K > 0, ∀ m ≤ n, ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ K * a n m := by rfl

/-- Fixed-row weighted rest-bounded-variation condition at row `n`. -/
def IsWeightedRowRBVRow (β : ℝ) (a : ℕ → ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ K > 0, ∀ m ≤ n, Summable (fun j : ℕ ↦ weightedTerm β a n (m + j)) ∧
    (∑' j : ℕ, weightedTerm β a n (m + j)) ≤ K * a n m

theorem isWeightedRowRBVRow_def (β : ℝ) (a : ℕ → ℕ → ℝ) (n : ℕ) :
    IsWeightedRowRBVRow β a n ↔ ∃ K > 0, ∀ m ≤ n,
      Summable (fun j : ℕ ↦ weightedTerm β a n (m + j)) ∧
        (∑' j : ℕ, weightedTerm β a n (m + j)) ≤ K * a n m := by rfl

/-- Uniform weighted head-bounded-variation matrix condition across all rows `n` and `0 ≤ m ≤ n`. -/
def IsWeightedRowHBV (β : ℝ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n, ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ K * a n m

theorem isWeightedRowHBV_def (β : ℝ) (a : ℕ → ℕ → ℝ) :
    IsWeightedRowHBV β a ↔
      ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n, ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ K * a n m := by rfl

/-- Uniform weighted rest-bounded-variation matrix condition across all rows `n` and `0 ≤ m ≤ n`. -/
def IsWeightedRowRBV (β : ℝ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n, Summable (fun j : ℕ ↦ weightedTerm β a n (m + j)) ∧
    (∑' j : ℕ, weightedTerm β a n (m + j)) ≤ K * a n m

theorem isWeightedRowRBV_def (β : ℝ) (a : ℕ → ℕ → ℝ) :
    IsWeightedRowRBV β a ↔ ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n,
      Summable (fun j : ℕ ↦ weightedTerm β a n (m + j)) ∧
        (∑' j : ℕ, weightedTerm β a n (m + j)) ≤ K * a n m := by rfl

theorem IsWeightedRowHBV.row {β : ℝ} {a : ℕ → ℕ → ℝ} (h : IsWeightedRowHBV β a) (n : ℕ) :
    IsWeightedRowHBVRow β a n := let ⟨K, hK, hb⟩ := h; ⟨K, hK, hb n⟩
theorem IsWeightedRowRBV.row {β : ℝ} {a : ℕ → ℕ → ℝ} (h : IsWeightedRowRBV β a) (n : ℕ) :
    IsWeightedRowRBVRow β a n := let ⟨K, hK, hb⟩ := h; ⟨K, hK, hb n⟩

/-- Finite-sum characterization of `IsWeightedRowRBV` for lower-triangular matrices. -/
theorem isWeightedRowRBV_iff_sum_Ico {a : ℕ → ℕ → ℝ} (ha : IsLowerTriangular a) (β : ℝ) :
    IsWeightedRowRBV β a ↔
      ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n, ∑ k ∈ Finset.Ico m (n + 1), weightedTerm β a n k ≤ K * a n m := by
  rw [isWeightedRowRBV_def]
  exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun n m hm ↦
      tsum_weightedTerm_eq_sum_Ico ha β n m ▸ (h n m hm).2⟩,
    fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun n m hm ↦ ⟨summable_weightedTerm_of_isLowerTriangular ha β n m,
      (tsum_weightedTerm_eq_sum_Ico ha β n m).trans_le (h n m hm)⟩⟩⟩

/-- At `β = 0`, `IsWeightedRowHBV 0 a` coincides with Leindler's `IsRowHBVMatrix a`. -/
@[simp, grind =] theorem isWeightedRowHBV_zero_iff (a : ℕ → ℕ → ℝ) :
    IsWeightedRowHBV 0 a ↔ IsRowHBVMatrix a := by simp [IsWeightedRowHBV, IsRowHBVMatrix]

/-- At `β = 0`, `IsWeightedRowRBV 0 a` coincides with Leindler's `IsRowRBVMatrix a`. -/
@[simp, grind =] theorem isWeightedRowRBV_zero_iff (a : ℕ → ℕ → ℝ) :
    IsWeightedRowRBV 0 a ↔ IsRowRBVMatrix a := by simp [IsWeightedRowRBV, IsRowRBVMatrix]

theorem isRowRBVMatrix_iff_sum_Ico {a : ℕ → ℕ → ℝ} (ha : IsLowerTriangular a) :
    IsRowRBVMatrix a ↔
      ∃ K > 0, ∀ n : ℕ, ∀ m ≤ n,
        ∑ k ∈ Finset.Ico m (n + 1), |a n k - a n (k + 1)| ≤ K * a n m := by
  rw [← isWeightedRowRBV_zero_iff, isWeightedRowRBV_iff_sum_Ico ha 0]; simp

/-- Nonnegative matrices with nondecreasing rows satisfy `IsRowHBVMatrix` (with `K = 1`). -/
theorem isRowHBVMatrix_of_isNondecRowMatrix {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a)
    (hmono : IsNondecRowMatrix a) : IsRowHBVMatrix a := by
  refine ⟨1, zero_lt_one, fun n m hm ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.range m, |a n k - a n (k + 1)| = a n (k + 1) - a n k := fun k hk ↦ by
    rw [abs_sub_comm, abs_of_nonneg
      (sub_nonneg.mpr (hmono n k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm)))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (a n)]; linarith [hnn n 0]

/-- Lower-triangular nonnegative matrices with nonincreasing rows satisfy `IsRowRBVMatrix`
(with `K = 1`). -/
theorem isRowRBVMatrix_of_isNonincRowMatrix {a : ℕ → ℕ → ℝ} (hlt : IsLowerTriangular a)
    (hnn : IsNonnegMatrix a) (hmono : IsNonincRowMatrix a) : IsRowRBVMatrix a := by
  rw [isRowRBVMatrix_iff_sum_Ico hlt]
  refine ⟨1, zero_lt_one, fun n m hm ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.Ico m (n + 1), |a n k - a n (k + 1)| = (-a n (k + 1)) - (-a n k) := by
    intro k hk
    have hnonneg : 0 ≤ a n k - a n (k + 1) := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2) with hkn | rfl
      · exact sub_nonneg.mpr (hmono n k hkn)
      · rw [hlt.succ_eq_zero k, sub_zero]; exact hnn k k
    rw [abs_of_nonneg hnonneg]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hm),
    Finset.sum_range_sub (fun k ↦ -a n k), Finset.sum_range_sub (fun k ↦ -a n k),
    hlt.succ_eq_zero n]
  linarith

/-- Inverse-power rescaled matrix `(k + 1)^{-β} * a_{n,k}` for the Lenski–Szal comparison. -/
def invPowWeightedMatrix (β : ℝ) (a : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ := a n k / ((k : ℝ) + 1) ^ β

theorem invPowWeightedMatrix_def (β : ℝ) (a : ℕ → ℕ → ℝ) (n k : ℕ) :
    invPowWeightedMatrix β a n k = a n k / ((k : ℝ) + 1) ^ β := by rfl

private lemma sum_weightedTerm_le_of_invPow {β K : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ} {n m : ℕ}
    (hb : ∑ k ∈ Finset.range m,
      |invPowWeightedMatrix β a n k - invPowWeightedMatrix β a n (k + 1)| ≤
        K * invPowWeightedMatrix β a n m) :
    ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ K * a n m := by
  have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
  have hle : ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ ((m : ℝ) + 1) ^ β *
      ∑ k ∈ Finset.range m,
        |invPowWeightedMatrix β a n k - invPowWeightedMatrix β a n (k + 1)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [weightedTerm_def, invPowWeightedMatrix_def, invPowWeightedMatrix_def,
      show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (by linarith [show (k : ℝ) ≤ m from Nat.cast_le.mpr (Finset.mem_range.mp hk).le]) hβ)
      (abs_nonneg _)
  exact (hle.trans (mul_le_mul_of_nonneg_left hb hpos.le)).trans_eq
    (by rw [invPowWeightedMatrix_def]; field_simp [hpos.ne'])

private lemma summable_and_tsum_invPow_le {β K : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ} {n m : ℕ}
    (hsum : Summable fun j : ℕ ↦ weightedTerm β a n (m + j))
    (htsum : (∑' j : ℕ, weightedTerm β a n (m + j)) ≤ K * a n m) :
    Summable (fun j : ℕ ↦
      |invPowWeightedMatrix β a n (m + j) - invPowWeightedMatrix β a n (m + j + 1)|) ∧
      (∑' j : ℕ, |invPowWeightedMatrix β a n (m + j) - invPowWeightedMatrix β a n (m + j + 1)|) ≤
        K * invPowWeightedMatrix β a n m := by
  have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
  have hdom (j : ℕ) :
      |invPowWeightedMatrix β a n (m + j) - invPowWeightedMatrix β a n (m + j + 1)| ≤
        (((m : ℝ) + 1) ^ β)⁻¹ * weightedTerm β a n (m + j) := by
    rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm, weightedTerm_def, invPowWeightedMatrix_def,
      invPowWeightedMatrix_def,
      show ((m + j + 1 : ℕ) : ℝ) + 1 = ((m + j : ℕ) : ℝ) + 2 by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right m j)) 1) hβ) (abs_nonneg _)
  have hsum_inv := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdom (hsum.mul_left _)
  refine ⟨hsum_inv, ?_⟩
  calc
    (∑' j : ℕ, |invPowWeightedMatrix β a n (m + j) - invPowWeightedMatrix β a n (m + j + 1)|)
        ≤ ∑' j : ℕ, (((m : ℝ) + 1) ^ β)⁻¹ * weightedTerm β a n (m + j) :=
          Summable.tsum_le_tsum hdom hsum_inv (hsum.mul_left _)
    _ = (((m : ℝ) + 1) ^ β)⁻¹ * ∑' j : ℕ, weightedTerm β a n (m + j) := tsum_mul_left
    _ ≤ (((m : ℝ) + 1) ^ β)⁻¹ * (K * a n m) :=
          mul_le_mul_of_nonneg_left htsum (inv_nonneg.mpr hpos.le)
    _ = K * invPowWeightedMatrix β a n m := by
          rw [invPowWeightedMatrix_def]; field_simp [hpos.ne']

/-- If `(k + 1)^{-β} a_{n,k}` satisfies `IsRowHBVMatrix` (`0 ≤ β`), then `a` satisfies
`IsWeightedRowHBV β a`. -/
theorem isWeightedRowHBV_of_isRowHBVMatrix_invPowWeightedMatrix {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (h : IsRowHBVMatrix (invPowWeightedMatrix β a)) : IsWeightedRowHBV β a :=
  let ⟨K, hK, hb⟩ := h; ⟨K, hK, fun n m hm ↦ sum_weightedTerm_le_of_invPow hβ (hb n m hm)⟩

/-- If `a` satisfies `IsWeightedRowRBV β a` (`0 ≤ β`), then `(k + 1)^{-β} a_{n,k}` satisfies
`IsRowRBVMatrix`. -/
theorem isRowRBVMatrix_invPowWeightedMatrix_of_isWeightedRowRBV {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (h : IsWeightedRowRBV β a) : IsRowRBVMatrix (invPowWeightedMatrix β a) :=
  let ⟨K, hK, hb⟩ := h
  ⟨K, hK, fun n m hm ↦ summable_and_tsum_invPow_le hβ (hb n m hm).1 (hb n m hm).2⟩

/-- Sequence-level Lenski–Szal implication: for row `n` with `a n n ≠ 0` and `0 ≤ β`,
`IsHBVS (invPowWeightedMatrix β a n)` implies `IsWeightedRowHBVRow β a n`. -/
theorem isWeightedRowHBVRow_of_isHBVS_invPowWeightedMatrix {β : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ}
    {n : ℕ} (hann : a n n ≠ 0) (h : IsHBVS (invPowWeightedMatrix β a n)) :
    IsWeightedRowHBVRow β a n := by
  obtain ⟨-, K, hK, hbranch⟩ := h
  refine ⟨K, hK, fun m hm ↦ sum_weightedTerm_le_of_invPow hβ ?_⟩
  rcases hbranch with hall | ⟨N, -, hN_zero, hleN⟩
  · exact hall m
  · have hn_le_N : n ≤ N := by
      by_contra hlt_N
      have hzero := hN_zero n (Nat.lt_of_not_ge hlt_N)
      rw [invPowWeightedMatrix_def, div_eq_zero_iff] at hzero
      exact hzero.elim hann (Real.rpow_pos_of_pos (by positivity) β).ne'
    exact hleN m (hm.trans hn_le_N)

/-- Sequence-level dual implication: for a lower-triangular nonnegative matrix `a` and `0 ≤ β`,
`IsWeightedRowRBVRow β a n` implies `IsRBVS (invPowWeightedMatrix β a n)`. -/
theorem isRBVS_invPowWeightedMatrix_of_isWeightedRowRBVRow {β : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) {n : ℕ} (h : IsWeightedRowRBVRow β a n) :
    IsRBVS (invPowWeightedMatrix β a n) := by
  obtain ⟨K, hK, hbound⟩ := h
  refine ⟨fun k ↦ div_nonneg (hnn n k) (Real.rpow_nonneg (by positivity) β), ?_, K, hK, fun m ↦ ?_⟩
  · refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ ?_
    rw [invPowWeightedMatrix_def, hlt n k (by omega), zero_div]
  · rcases le_or_gt m n with hmn | hnm
    · exact summable_and_tsum_invPow_le hβ (hbound m hmn).1 (hbound m hmn).2
    · have hzero : (fun j : ℕ ↦
          |invPowWeightedMatrix β a n (m + j) - invPowWeightedMatrix β a n (m + j + 1)|) = 0 := by
        ext j; simp [invPowWeightedMatrix_def, hlt n (m + j) (by omega),
          hlt n (m + j + 1) (by omega)]
      rw [hzero, invPowWeightedMatrix_def, hlt n m hnm, zero_div, mul_zero]
      exact ⟨summable_zero, by change (∑' _ : ℕ, (0 : ℝ)) ≤ 0; rw [tsum_zero]⟩

/-! ### 3. Nörlund Means, Riesz Means, and Lipschitz Mediate Function -/

/-- Partial weight sum `P_n = ∑_{k = 0}^n p_k` of a sequence `p : ℕ → ℝ`. -/
def weightPartialSum (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), p k

theorem weightPartialSum_def (p : ℕ → ℝ) (n : ℕ) :
    weightPartialSum p n = ∑ k ∈ Finset.range (n + 1), p k := by rfl
@[simp, grind =] theorem weightPartialSum_zero (p : ℕ → ℝ) : weightPartialSum p 0 = p 0 := by
  simp [weightPartialSum]
theorem weightPartialSum_succ (p : ℕ → ℝ) (n : ℕ) :
    weightPartialSum p (n + 1) = weightPartialSum p n + p (n + 1) :=
  Finset.sum_range_succ p (n + 1)
theorem weightPartialSum_nonneg {p : ℕ → ℝ} (hp : ∀ k : ℕ, 0 ≤ p k) (n : ℕ) :
    0 ≤ weightPartialSum p n := Finset.sum_nonneg fun k _ ↦ hp k
theorem weightPartialSum_pos {p : ℕ → ℝ} (hp : ∀ k : ℕ, 0 ≤ p k) {n : ℕ}
    (hne : weightPartialSum p n ≠ 0) : 0 < weightPartialSum p n :=
  lt_of_le_of_ne (weightPartialSum_nonneg hp n) hne.symm

/-- Nörlund lower-triangular matrix `a_{n,k} = p_{n - k} / P_n` for `0 ≤ k ≤ n` and `0`
otherwise. -/
def norlundMatrix (p : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then p (n - k) / weightPartialSum p n else 0

theorem norlundMatrix_def (p : ℕ → ℝ) (n k : ℕ) :
    norlundMatrix p n k = if k ≤ n then p (n - k) / weightPartialSum p n else 0 := by rfl
theorem norlundMatrix_of_le (p : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    norlundMatrix p n k = p (n - k) / weightPartialSum p n := by simp [norlundMatrix, hk]
@[simp, grind =] theorem norlundMatrix_of_gt (p : ℕ → ℝ) {n k : ℕ} (hk : n < k) :
    norlundMatrix p n k = 0 := by simp [norlundMatrix, not_le.mpr hk]
@[simp, grind =] theorem norlundMatrix_zero_right (p : ℕ → ℝ) (n : ℕ) :
    norlundMatrix p n 0 = p n / weightPartialSum p n := by simp [norlundMatrix]
@[simp, grind =] theorem norlundMatrix_diag (p : ℕ → ℝ) (n : ℕ) :
    norlundMatrix p n n = p 0 / weightPartialSum p n := by simp [norlundMatrix]

@[simp] theorem isLowerTriangular_norlundMatrix (p : ℕ → ℝ) :
    IsLowerTriangular (norlundMatrix p) := fun _ _ hk ↦ norlundMatrix_of_gt p hk

theorem isNonnegMatrix_norlundMatrix {p : ℕ → ℝ} (hp : ∀ k : ℕ, 0 ≤ p k) :
    IsNonnegMatrix (norlundMatrix p) := fun n k ↦ by
  by_cases hk : k ≤ n
  · rw [norlundMatrix_of_le p hk]; exact div_nonneg (hp _) (weightPartialSum_nonneg hp n)
  · rw [norlundMatrix_of_gt p (not_le.mp hk)]

/-- When `weightPartialSum p n ≠ 0` for all `n`, `norlundMatrix p` has unit row sums. -/
theorem isNormalizedMatrix_norlundMatrix {p : ℕ → ℝ} (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0) :
    IsNormalizedMatrix (norlundMatrix p) := fun n ↦ by
  have hcongr : ∑ k ∈ Finset.range (n + 1), norlundMatrix p n k =
      (∑ k ∈ Finset.range (n + 1), p (n - k)) / weightPartialSum p n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk ↦
      norlundMatrix_of_le p (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hrefl : ∑ k ∈ Finset.range (n + 1), p (n - k) = weightPartialSum p n := by
    rw [weightPartialSum_def]
    simpa only [Nat.succ_sub_succ_eq_sub, tsub_zero] using Finset.sum_range_reflect p (n + 1)
  rw [hcongr, hrefl, div_self (hP n)]

/-- Nörlund mean `N_n(f)` of the Fourier partial sums of `f : C(AddCircle (2 * π), ℝ)`. -/
def norlundMean (p : ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ)) : C(Circle2Pi, ℝ) :=
  matrixTransform (norlundMatrix p) n f

theorem norlundMean_def (p : ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ)) :
    norlundMean p n f = matrixTransform (norlundMatrix p) n f := by rfl

@[simp, grind =] theorem norlundMean_apply (p : ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ))
    (x : Circle2Pi) :
    norlundMean p n f x =
      (weightPartialSum p n)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), p (n - k) * fourierPartialSum k f x := by
  rw [norlundMean_def, matrixTransform_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [norlundMatrix_of_le p (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]; ring

/-- Riesz lower-triangular matrix `a_{n,k} = p_k / P_n` for `0 ≤ k ≤ n` and `0` otherwise. -/
def rieszMatrix (p : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then p k / weightPartialSum p n else 0

theorem rieszMatrix_def (p : ℕ → ℝ) (n k : ℕ) :
    rieszMatrix p n k = if k ≤ n then p k / weightPartialSum p n else 0 := by rfl
theorem rieszMatrix_of_le (p : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    rieszMatrix p n k = p k / weightPartialSum p n := by simp [rieszMatrix, hk]
@[simp, grind =] theorem rieszMatrix_of_gt (p : ℕ → ℝ) {n k : ℕ} (hk : n < k) :
    rieszMatrix p n k = 0 := by simp [rieszMatrix, not_le.mpr hk]
@[simp, grind =] theorem rieszMatrix_zero_right (p : ℕ → ℝ) (n : ℕ) :
    rieszMatrix p n 0 = p 0 / weightPartialSum p n := by simp [rieszMatrix]
@[simp, grind =] theorem rieszMatrix_diag (p : ℕ → ℝ) (n : ℕ) :
    rieszMatrix p n n = p n / weightPartialSum p n := by simp [rieszMatrix]

@[simp] theorem isLowerTriangular_rieszMatrix (p : ℕ → ℝ) : IsLowerTriangular (rieszMatrix p) :=
  fun _ _ hk ↦ rieszMatrix_of_gt p hk

theorem isNonnegMatrix_rieszMatrix {p : ℕ → ℝ} (hp : ∀ k : ℕ, 0 ≤ p k) :
    IsNonnegMatrix (rieszMatrix p) := fun n k ↦ by
  by_cases hk : k ≤ n
  · rw [rieszMatrix_of_le p hk]; exact div_nonneg (hp _) (weightPartialSum_nonneg hp n)
  · rw [rieszMatrix_of_gt p (not_le.mp hk)]

/-- When `weightPartialSum p n ≠ 0` for all `n`, `rieszMatrix p` has unit row sums. -/
theorem isNormalizedMatrix_rieszMatrix {p : ℕ → ℝ} (hP : ∀ n : ℕ, weightPartialSum p n ≠ 0) :
    IsNormalizedMatrix (rieszMatrix p) := fun n ↦ by
  have hcongr : ∑ k ∈ Finset.range (n + 1), rieszMatrix p n k =
      weightPartialSum p n / weightPartialSum p n := by
    rw [weightPartialSum_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk ↦
      rieszMatrix_of_le p (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [hcongr, div_self (hP n)]

/-- Riesz mean `R_n(f)` of the Fourier partial sums of `f : C(AddCircle (2 * π), ℝ)`. -/
def rieszMean (p : ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ)) : C(Circle2Pi, ℝ) :=
  matrixTransform (rieszMatrix p) n f

theorem rieszMean_def (p : ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ)) :
    rieszMean p n f = matrixTransform (rieszMatrix p) n f := by rfl

@[simp, grind =] theorem rieszMean_apply (p : ℕ → ℝ) (n : ℕ) (f : C(Circle2Pi, ℝ))
    (x : Circle2Pi) :
    rieszMean p n f x =
      (weightPartialSum p n)⁻¹ * ∑ k ∈ Finset.range (n + 1), p k * fourierPartialSum k f x := by
  rw [rieszMean_def, matrixTransform_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [rieszMatrix_of_le p (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]; ring

/-- Canonical Lipschitz mediate function `H(u)` associated to `Lip(α)` (`0 < α ≤ 1`):
`u ^ (α - 1)` when `α ≠ 1`, and `log (π / u)` when `α = 1`. -/
def lipschitzMediateFun (α : ℝ) (u : ℝ) : ℝ :=
  if α = 1 then Real.log (Real.pi / u) else u ^ (α - 1)

theorem lipschitzMediateFun_def (α : ℝ) (u : ℝ) :
    lipschitzMediateFun α u = if α = 1 then Real.log (Real.pi / u) else u ^ (α - 1) := by rfl
@[simp, grind =] theorem lipschitzMediateFun_one (u : ℝ) :
    lipschitzMediateFun 1 u = Real.log (Real.pi / u) := by simp [lipschitzMediateFun]
@[simp, grind =] theorem lipschitzMediateFun_of_ne_one {α : ℝ} (hα : α ≠ 1) (u : ℝ) :
    lipschitzMediateFun α u = u ^ (α - 1) := by simp [lipschitzMediateFun, hα]

end Papers.arxiv_2202_00148
