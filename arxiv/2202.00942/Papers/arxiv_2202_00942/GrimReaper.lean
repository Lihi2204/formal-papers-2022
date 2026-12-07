module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong and Hojoo Lee,
"Length-minimizing level curves via calibrations", arXiv:2202.00942 (v2),
https://arxiv.org/abs/2202.00942. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_00942.CalibrationCriterion

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Grim Reaper Calibration for the Translating Soliton Length Density `e^y`

This module formalizes the grim reaper calibration example of Kwong and Lee (`arXiv:2202.00942v2`,
lines 370–392 of `main.tex`):

1. **Domains and level-set formulation**: on the open half-strip
   `grimReaperHalfStrip = (0, π / 2) × (0, ∞)` and on every bounded box
   `grimReaperBox ρ = (0, π / 2) × (0, ρ)` (`0 < ρ`), the right half of the grim reaper curve
   `y = -ln(cos x)` coincides with the zero level set of
   `grimReaperLevelFn (x, y) = x - arccos(e^{-y})`.
2. **Orthogonal calibration and `e^y` length density**: the function
   `grimReaperCalibFn (x, y) = x + √(e^{2y} - 1) - arccos(e^{-y})` is smooth (`C^∞`) on
   `grimReaperHalfStrip` with `⟪∇ grimReaperCalibFn, ∇ grimReaperLevelFn⟫ = 0` and
   `‖∇ grimReaperCalibFn (x, y)‖ = e^y`.
3. **Weighted length minimization**: every regular (or injective) `C¹` arc lying in
   `{grimReaperLevelFn = 0}` inside `grimReaperHalfStrip` or `grimReaperBox ρ` minimizes
   `e^y`-weighted arc length among all fixed-endpoint `C¹` competitors in the domain, concretely
   realized by the parameterized grim reaper curve `grimReaperCurve t = (t, -ln(cos t))` on
   `[a, b] ⊆ (0, π / 2)`.

## Main declarations

* `grimReaperDensity`, `grimReaperHalfStrip`, `isOpen_grimReaperHalfStrip`, `grimReaperBox`,
  `isOpen_grimReaperBox`, `grimReaperBox_subset_halfStrip`: length density `e^y` and open domains.
* `grimReaperLevelFn`, `grimReaperCalibFn`, `grimReaperLevelFn_eq_zero_iff`,
  `contDiffOn_grimReaperLevelFn`, `contDiffOn_grimReaperCalibFn`,
  `gradient_grimReaperLevelFn`, `gradient_grimReaperCalibFn`,
  `inner_gradient_grimReaperCalibFn_levelFn`, `norm_gradient_grimReaperCalibFn`:
  level and calibration potentials, explicit-graph equivalence, and gradient identities.
* `weightedLength_grimReaper_le`, `weightedLength_grimReaper_le_injOn`,
  `weightedLength_grimReaperBox_le`, `grimReaperCurve`, `isRegularC1CurveOn_grimReaperCurve`,
  `grimReaperLevelFn_grimReaperCurve`, `weightedLength_grimReaperCurve_le`,
  `weightedLength_grimReaperCurve_box_le`:
  weighted length-minimization theorems and parameterized half grim reaper minimizer.

## Source correspondence

* `arXiv:2202.00942v2`, Grim reaper length density `e^y` (lines 370–392 of `main.tex`):
  `grimReaperDensity`, `grimReaperBox`, `grimReaperLevelFn`, `grimReaperCalibFn`,
  `grimReaperLevelFn_eq_zero_iff`, `gradient_grimReaperLevelFn`, `gradient_grimReaperCalibFn`,
  `inner_gradient_grimReaperCalibFn_levelFn`, `norm_gradient_grimReaperCalibFn`,
  `weightedLength_grimReaper_le`, `weightedLength_grimReaperBox_le`,
  `weightedLength_grimReaperCurve_le`, `weightedLength_grimReaperCurve_box_le`.

-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_00942

local notation "E2" => EuclideanSpace ℝ (Fin 2)

section GrimReaper

/-- Grim reaper length density `e^y` on `EuclideanSpace ℝ (Fin 2)`. -/
def grimReaperDensity (p : E2) : ℝ := Real.exp (p 1)

/-- Unfolding identity for `grimReaperDensity`. -/
theorem grimReaperDensity_def (p : E2) : grimReaperDensity p = Real.exp (p 1) := rfl

@[simp, grind =] theorem grimReaperDensity_apply (p : E2) :
    grimReaperDensity p = Real.exp (p 1) := rfl

/-- Positivity of `grimReaperDensity` everywhere on `ℝ²`. -/
theorem grimReaperDensity_pos (p : E2) : 0 < grimReaperDensity p := Real.exp_pos (p 1)

/-- The open half-strip `(0, π / 2) × (0, ∞)` containing the right half of the grim reaper. -/
def grimReaperHalfStrip : Set E2 := {p | 0 < p 0 ∧ p 0 < Real.pi / 2 ∧ 0 < p 1}

/-- Unfolding identity for `grimReaperHalfStrip`. -/
theorem grimReaperHalfStrip_def :
    grimReaperHalfStrip = {p : E2 | 0 < p 0 ∧ p 0 < Real.pi / 2 ∧ 0 < p 1} := rfl

@[simp, grind =] theorem mem_grimReaperHalfStrip {p : E2} :
    p ∈ grimReaperHalfStrip ↔ 0 < p 0 ∧ p 0 < Real.pi / 2 ∧ 0 < p 1 := Iff.rfl

/-- Openness of `grimReaperHalfStrip`. -/
theorem isOpen_grimReaperHalfStrip : IsOpen grimReaperHalfStrip := by
  have hc0 : Continuous (fun p : E2 ↦ p 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  have hc1 : Continuous (fun p : E2 ↦ p 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  exact (isOpen_lt continuous_const hc0).inter
    ((isOpen_lt hc0 continuous_const).inter (isOpen_lt continuous_const hc1))

/-- The bounded open rectangle `(0, π / 2) × (0, ρ)` (`0 < ρ`). -/
def grimReaperBox (ρ : ℝ) : Set E2 :=
  {p | 0 < p 0 ∧ p 0 < Real.pi / 2 ∧ 0 < p 1 ∧ p 1 < ρ}

/-- Unfolding identity for `grimReaperBox`. -/
theorem grimReaperBox_def (ρ : ℝ) :
    grimReaperBox ρ = {p : E2 | 0 < p 0 ∧ p 0 < Real.pi / 2 ∧ 0 < p 1 ∧ p 1 < ρ} := rfl

@[simp, grind =] theorem mem_grimReaperBox {ρ : ℝ} {p : E2} :
    p ∈ grimReaperBox ρ ↔ 0 < p 0 ∧ p 0 < Real.pi / 2 ∧ 0 < p 1 ∧ p 1 < ρ := Iff.rfl

/-- Openness of `grimReaperBox ρ`. -/
theorem isOpen_grimReaperBox (ρ : ℝ) : IsOpen (grimReaperBox ρ) := by
  have hc0 : Continuous (fun p : E2 ↦ p 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  have hc1 : Continuous (fun p : E2 ↦ p 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  exact (isOpen_lt continuous_const hc0).inter
    ((isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)))

/-- `grimReaperBox ρ` is a subset of `grimReaperHalfStrip`. -/
theorem grimReaperBox_subset_halfStrip (ρ : ℝ) : grimReaperBox ρ ⊆ grimReaperHalfStrip :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- Level-set function `g(x, y) = x - arccos(e^{-y})` defining the right half of the grim reaper
in `(0, π / 2) × (0, ∞)`. -/
def grimReaperLevelFn (p : E2) : ℝ := p 0 - Real.arccos (Real.exp (-p 1))

/-- Unfolding identity for `grimReaperLevelFn`. -/
theorem grimReaperLevelFn_def (p : E2) :
    grimReaperLevelFn p = p 0 - Real.arccos (Real.exp (-p 1)) := rfl

@[simp, grind =] theorem grimReaperLevelFn_apply (p : E2) :
    grimReaperLevelFn p = p 0 - Real.arccos (Real.exp (-p 1)) := rfl

/-- Calibration function `f(x, y) = x + √(e^{2y} - 1) - arccos(e^{-y})` orthogonal to
`grimReaperLevelFn` on `grimReaperHalfStrip`. -/
def grimReaperCalibFn (p : E2) : ℝ :=
  p 0 + Real.sqrt (Real.exp (2 * p 1) - 1) - Real.arccos (Real.exp (-p 1))

/-- Unfolding identity for `grimReaperCalibFn`. -/
theorem grimReaperCalibFn_def (p : E2) :
    grimReaperCalibFn p =
      p 0 + Real.sqrt (Real.exp (2 * p 1) - 1) - Real.arccos (Real.exp (-p 1)) := rfl

@[simp, grind =] theorem grimReaperCalibFn_apply (p : E2) :
    grimReaperCalibFn p =
      p 0 + Real.sqrt (Real.exp (2 * p 1) - 1) - Real.arccos (Real.exp (-p 1)) := rfl

/-- On `grimReaperHalfStrip`, the level-set condition `grimReaperLevelFn (x, y) = 0` is equivalent
to the explicit soliton graph equation `y = -ln(cos x)`. -/
theorem grimReaperLevelFn_eq_zero_iff {p : E2} (hp : p ∈ grimReaperHalfStrip) :
    grimReaperLevelFn p = 0 ↔ p 1 = -Real.log (Real.cos (p 0)) := by
  have hx_nonneg : 0 ≤ p 0 := hp.1.le
  have hx_le_pi : p 0 ≤ Real.pi := by linarith [hp.2.1]
  have hcos_pos : 0 < Real.cos (p 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1], hp.2.1⟩
  have hexp_pos : 0 < Real.exp (-p 1) := Real.exp_pos _
  have hexp_lt_one : Real.exp (-p 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hp.2.2])
  rw [grimReaperLevelFn_def, sub_eq_zero]
  constructor
  · intro h
    have hcos : Real.exp (-p 1) = Real.cos (p 0) := by
      rw [h, Real.cos_arccos (by linarith) hexp_lt_one.le]
    have hlog := congrArg Real.log hcos
    rw [Real.log_exp] at hlog
    linarith
  · intro hy
    have hexp : Real.exp (-p 1) = Real.cos (p 0) := by
      rw [hy, neg_neg, Real.exp_log hcos_pos]
    rw [hexp, Real.arccos_cos hx_nonneg hx_le_pi]

private theorem exp_neg_mem_compl_pm_one {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ∈ ({-1, 1}ᶜ : Set ℝ) := by
  have h1 : 0 < Real.exp (-y) := Real.exp_pos _
  have h2 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp [show Real.exp (-y) ≠ -1 by linarith, h2.ne]

private theorem exp_two_mul_sub_one_pos {y : ℝ} (hy : 0 < y) :
    0 < Real.exp (2 * y) - 1 := by
  have h1 : 1 < Real.exp (2 * y) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith

/-- Smoothness (`C^n` for every `n`, in particular `C¹` and `C²`) of `grimReaperLevelFn` on
`grimReaperHalfStrip`. -/
theorem contDiffOn_grimReaperLevelFn {n : ℕ∞ω} :
    ContDiffOn ℝ n grimReaperLevelFn grimReaperHalfStrip := by
  have he : ContDiffOn ℝ n (fun p : E2 ↦ Real.exp (-p 1)) grimReaperHalfStrip :=
    (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg).contDiffOn
  have harccos : ContDiffOn ℝ n (fun p : E2 ↦ Real.arccos (Real.exp (-p 1))) grimReaperHalfStrip :=
    Real.contDiffOn_arccos.comp he fun _ hp ↦ exp_neg_mem_compl_pm_one hp.2.2
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.sub harccos

/-- Smoothness (`C^n` for every `n`, in particular `C¹` and `C²`) of `grimReaperCalibFn` on
`grimReaperHalfStrip`. -/
theorem contDiffOn_grimReaperCalibFn {n : ℕ∞ω} :
    ContDiffOn ℝ n grimReaperCalibFn grimReaperHalfStrip := by
  have he2 : ContDiffOn ℝ n (fun p : E2 ↦ Real.exp (2 * p 1) - 1) grimReaperHalfStrip :=
    ((Real.contDiff_exp.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).sub
      contDiff_const).contDiffOn
  have hrad : ContDiffOn ℝ n (fun p : E2 ↦ Real.sqrt (Real.exp (2 * p 1) - 1))
      grimReaperHalfStrip :=
    he2.sqrt fun _ hp ↦ (exp_two_mul_sub_one_pos hp.2.2).ne'
  have he : ContDiffOn ℝ n (fun p : E2 ↦ Real.exp (-p 1)) grimReaperHalfStrip :=
    (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg).contDiffOn
  have harccos : ContDiffOn ℝ n (fun p : E2 ↦ Real.arccos (Real.exp (-p 1))) grimReaperHalfStrip :=
    Real.contDiffOn_arccos.comp he fun _ hp ↦ exp_neg_mem_compl_pm_one hp.2.2
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.add hrad).sub harccos

private theorem hasDerivAt_neg_arccos_exp_neg {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun s : ℝ ↦ -Real.arccos (Real.exp (-s)))
      (-1 / Real.sqrt (Real.exp (2 * y) - 1)) y := by
  have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos _
  have hexp_lt : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-y)) y :=
    ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg).congr_deriv (by ring)
  have hcomp := (Real.hasDerivAt_arccos (by linarith) hexp_lt.ne).comp y he_d
  have hrad_pos : 0 < Real.exp (2 * y) - 1 := exp_two_mul_sub_one_pos hy
  have h1e_pos : 0 < 1 - Real.exp (-y) ^ 2 := by nlinarith
  have hs1_ne : Real.sqrt (1 - Real.exp (-y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1e_pos).ne'
  have hmul_rad : Real.exp y * Real.sqrt (1 - Real.exp (-y) ^ 2) =
      Real.sqrt (Real.exp (2 * y) - 1) := by
    rw [← Real.sqrt_sq (Real.exp_pos y).le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    have hsq : Real.exp y ^ 2 * Real.exp (-y) ^ 2 = 1 := by
      rw [← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_pow]
    have h2y : Real.exp y ^ 2 = Real.exp (2 * y) := by
      rw [← Real.exp_nat_mul]; congr 1
    linarith
  refine hcomp.neg.congr_deriv ?_
  have hexp_inv : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
  rw [← hmul_rad, hexp_inv]
  field_simp [(Real.exp_pos y).ne', hs1_ne]

/-- Exact Euclidean gradient of `grimReaperLevelFn` on `grimReaperHalfStrip`. -/
theorem gradient_grimReaperLevelFn {p : E2} (hp : p ∈ grimReaperHalfStrip) :
    gradient grimReaperLevelFn p =
      euclid2 1 (-1 / Real.sqrt (Real.exp (2 * p 1) - 1)) := by
  have heq : grimReaperLevelFn = fun q : E2 ↦ q 0 + (-Real.arccos (Real.exp (-q 1))) := by
    ext q; simp [sub_eq_add_neg]
  rw [heq]
  exact gradient_add_sep (hasDerivAt_id (p 0)) (hasDerivAt_neg_arccos_exp_neg hp.2.2)

/-- Exact Euclidean gradient of `grimReaperCalibFn` on `grimReaperHalfStrip`. -/
theorem gradient_grimReaperCalibFn {p : E2} (hp : p ∈ grimReaperHalfStrip) :
    gradient grimReaperCalibFn p =
      euclid2 1 (Real.sqrt (Real.exp (2 * p 1) - 1)) := by
  have hrad_pos : 0 < Real.exp (2 * p 1) - 1 := exp_two_mul_sub_one_pos hp.2.2
  have hs_ne : Real.sqrt (Real.exp (2 * p 1) - 1) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have heq : grimReaperCalibFn = fun q : E2 ↦
      q 0 + (Real.sqrt (Real.exp (2 * q 1) - 1) + (-Real.arccos (Real.exp (-q 1)))) := by
    ext q; simp; ring
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s) - 1) (2 * Real.exp (2 * p 1)) (p 1) := by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (p 1) := by
      simpa using (hasDerivAt_id (p 1)).const_mul (2 : ℝ)
    simpa [mul_comm] using ((Real.hasDerivAt_exp (2 * p 1)).comp (p 1) hmul).sub_const 1
  have hrad_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (Real.exp (2 * s) - 1))
      (Real.exp (2 * p 1) / Real.sqrt (Real.exp (2 * p 1) - 1)) (p 1) :=
    (he2.sqrt hrad_pos.ne').congr_deriv (by field_simp [hs_ne])
  have hy_eq : Real.exp (2 * p 1) / Real.sqrt (Real.exp (2 * p 1) - 1) +
      -1 / Real.sqrt (Real.exp (2 * p 1) - 1) = Real.sqrt (Real.exp (2 * p 1) - 1) := by
    have hsq : Real.sqrt (Real.exp (2 * p 1) - 1) ^ 2 = Real.exp (2 * p 1) - 1 :=
      Real.sq_sqrt hrad_pos.le
    field_simp [hs_ne]
    linarith
  rw [heq]
  exact gradient_add_sep (hasDerivAt_id (p 0))
    ((hrad_d.add (hasDerivAt_neg_arccos_exp_neg hp.2.2)).congr_deriv hy_eq)

/-- Orthogonality `⟪∇ grimReaperCalibFn, ∇ grimReaperLevelFn⟫ = 0` on `grimReaperHalfStrip`. -/
theorem inner_gradient_grimReaperCalibFn_levelFn {p : E2} (hp : p ∈ grimReaperHalfStrip) :
    inner ℝ (gradient grimReaperCalibFn p) (gradient grimReaperLevelFn p) = 0 := by
  have hs_ne : Real.sqrt (Real.exp (2 * p 1) - 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (exp_two_mul_sub_one_pos hp.2.2)).ne'
  rw [gradient_grimReaperCalibFn hp, gradient_grimReaperLevelFn hp, inner_euclid2]
  field_simp [hs_ne]; ring

/-- Norm identity `‖∇ grimReaperCalibFn (x, y)‖ = e^y` on `grimReaperHalfStrip`. -/
theorem norm_gradient_grimReaperCalibFn {p : E2} (hp : p ∈ grimReaperHalfStrip) :
    ‖gradient grimReaperCalibFn p‖ = grimReaperDensity p := by
  have hrad_pos : 0 < Real.exp (2 * p 1) - 1 := exp_two_mul_sub_one_pos hp.2.2
  rw [gradient_grimReaperCalibFn hp, norm_euclid2, grimReaperDensity_def,
    Real.sq_sqrt hrad_pos.le, one_pow, add_sub_cancel,
    show (2 : ℝ) * p 1 = (p 1) * 2 by ring, Real.exp_mul, Real.rpow_two,
    Real.sqrt_sq (Real.exp_pos (p 1)).le]

/-- Strict positivity of `‖∇ grimReaperCalibFn‖` on `grimReaperHalfStrip`. -/
theorem norm_gradient_grimReaperCalibFn_pos {p : E2} (hp : p ∈ grimReaperHalfStrip) :
    0 < ‖gradient grimReaperCalibFn p‖ := by
  rw [norm_gradient_grimReaperCalibFn hp]; exact grimReaperDensity_pos p

/-- Strict positivity of `‖∇ grimReaperLevelFn‖` on `grimReaperHalfStrip`. -/
theorem norm_gradient_grimReaperLevelFn_pos {p : E2} (hp : p ∈ grimReaperHalfStrip) :
    0 < ‖gradient grimReaperLevelFn p‖ := by
  rw [gradient_grimReaperLevelFn hp, norm_euclid2]
  exact Real.sqrt_pos.mpr (by positivity)

private theorem weightedLength_grimReaper_congr {Y : ℝ → E2} {u v : ℝ} (huv : u ≤ v)
    (hmaps : MapsTo Y (Icc u v) grimReaperHalfStrip) :
    weightedLength grimReaperDensity Y u v =
      weightedLength (fun p ↦ ‖gradient grimReaperCalibFn p‖) Y u v := by
  rw [weightedLength_def, weightedLength_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le huv] at ht
  rw [norm_gradient_grimReaperCalibFn (hmaps ht)]

/-- **Weighted length minimization for grim reaper level curves on `(0, π / 2) × (0, ∞)`**: any
regular `C¹` curve `Xstar` in `grimReaperHalfStrip` lying in `{grimReaperLevelFn = 0}` minimizes
`e^y`-weighted arc length among all fixed-endpoint `C¹` competitors in `grimReaperHalfStrip`. -/
theorem weightedLength_grimReaper_le {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsRegularC1CurveOn grimReaperHalfStrip Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, grimReaperLevelFn (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn grimReaperHalfStrip X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength grimReaperDensity Xstar a b ≤ weightedLength grimReaperDensity X c d := by
  have hXstar_c1 := isRegularC1CurveOn_iff.mp hXstar
  have hX_c1 := isC1CurveOn_iff.mp hX
  rw [weightedLength_grimReaper_congr hXstar_c1.1.le hXstar_c1.2.2.1,
    weightedLength_grimReaper_congr hX_c1.1 hX_c1.2.2]
  exact weightedLength_le_of_orthogonal_gradient isOpen_grimReaperHalfStrip
    contDiffOn_grimReaperCalibFn contDiffOn_grimReaperLevelFn
    (fun _ hp ↦ inner_gradient_grimReaperCalibFn_levelFn hp)
    (fun _ hp ↦ norm_gradient_grimReaperCalibFn_pos hp)
    (fun _ hp ↦ norm_gradient_grimReaperLevelFn_pos hp) hXstar
    (fun t ht ↦ (hlevel t ht).trans (hlevel a (left_mem_Icc.mpr hXstar_c1.1.le)).symm)
    hX hXc hXd

/-- **Weighted length minimization for simple (injective) `C¹` grim reaper level curves** on
`grimReaperHalfStrip`. -/
theorem weightedLength_grimReaper_le_injOn {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsC1CurveOn grimReaperHalfStrip Xstar a b) (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, grimReaperLevelFn (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn grimReaperHalfStrip X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength grimReaperDensity Xstar a b ≤ weightedLength grimReaperDensity X c d := by
  have hXstar_c1 := isC1CurveOn_iff.mp hXstar
  have hX_c1 := isC1CurveOn_iff.mp hX
  rw [weightedLength_grimReaper_congr hXstar_c1.1 hXstar_c1.2.2,
    weightedLength_grimReaper_congr hX_c1.1 hX_c1.2.2]
  exact weightedLength_le_of_orthogonal_gradient_injOn isOpen_grimReaperHalfStrip
    contDiffOn_grimReaperCalibFn contDiffOn_grimReaperLevelFn
    (fun _ hp ↦ inner_gradient_grimReaperCalibFn_levelFn hp)
    (fun _ hp ↦ norm_gradient_grimReaperCalibFn_pos hp)
    (fun _ hp ↦ norm_gradient_grimReaperLevelFn_pos hp) hXstar hinj
    (fun t ht ↦ (hlevel t ht).trans (hlevel a (left_mem_Icc.mpr hXstar_c1.1)).symm)
    hX hXc hXd

/-- **Weighted length minimization on the bounded box `(0, π / 2) × (0, ρ)`**: for any `ρ : ℝ`,
every regular `C¹` curve `Xstar` in `grimReaperBox ρ` lying in `{grimReaperLevelFn = 0}`
minimizes `e^y`-weighted arc length among all fixed-endpoint `C¹` curves in `grimReaperBox ρ`. -/
theorem weightedLength_grimReaperBox_le (ρ : ℝ) {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsRegularC1CurveOn (grimReaperBox ρ) Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, grimReaperLevelFn (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (grimReaperBox ρ) X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength grimReaperDensity Xstar a b ≤ weightedLength grimReaperDensity X c d := by
  have hsub := grimReaperBox_subset_halfStrip ρ
  have hreg' : IsRegularC1CurveOn grimReaperHalfStrip Xstar a b :=
    ⟨hXstar.1, hXstar.2.1, hXstar.2.2.1.mono_right hsub, hXstar.2.2.2⟩
  have hX' : IsC1CurveOn grimReaperHalfStrip X c d := ⟨hX.1, hX.2.1, hX.2.2.mono_right hsub⟩
  exact weightedLength_grimReaper_le hreg' hlevel hX' hXc hXd

/-- Parameterized right half of the grim reaper `t ↦ (t, -ln(cos t))` for `t ∈ (0, π / 2)`. -/
def grimReaperCurve (t : ℝ) : E2 := euclid2 t (-Real.log (Real.cos t))

/-- Unfolding identity for `grimReaperCurve`. -/
theorem grimReaperCurve_def (t : ℝ) : grimReaperCurve t = euclid2 t (-Real.log (Real.cos t)) := rfl

@[simp, grind =] theorem grimReaperCurve_zero (t : ℝ) : grimReaperCurve t 0 = t := rfl

@[simp, grind =] theorem grimReaperCurve_one (t : ℝ) :
    grimReaperCurve t 1 = -Real.log (Real.cos t) := rfl

/-- For `t ∈ (0, π / 2)`, `grimReaperCurve t` lies in `grimReaperHalfStrip`. -/
theorem grimReaperCurve_mem_halfStrip {t : ℝ} (ht1 : 0 < t) (ht2 : t < Real.pi / 2) :
    grimReaperCurve t ∈ grimReaperHalfStrip := by
  have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht2⟩
  have hcos_lt : Real.cos t < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht1.le, by linarith⟩ ht1
  refine ⟨ht1, ht2, ?_⟩
  rw [grimReaperCurve_one]
  exact neg_pos.mpr (Real.log_neg hcos_pos hcos_lt)

/-- For `t ∈ (0, π / 2)`, `grimReaperCurve t` satisfies
`grimReaperLevelFn (grimReaperCurve t) = 0`. -/
theorem grimReaperLevelFn_grimReaperCurve {t : ℝ} (ht1 : 0 < t) (ht2 : t < Real.pi / 2) :
    grimReaperLevelFn (grimReaperCurve t) = 0 :=
  (grimReaperLevelFn_eq_zero_iff (grimReaperCurve_mem_halfStrip ht1 ht2)).mpr rfl

/-- For `0 < a < b < π / 2`, `grimReaperCurve` is a regular `C¹` curve in `grimReaperHalfStrip`. -/
theorem isRegularC1CurveOn_grimReaperCurve {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < Real.pi / 2) :
    IsRegularC1CurveOn grimReaperHalfStrip grimReaperCurve a b := by
  have hcos_ne : ∀ t ∈ Icc a b, Real.cos t ≠ 0 := fun t ht ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.trans_le ht.1], (ht.2.trans_lt hb)⟩).ne'
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt grimReaperCurve (euclid2 1 (Real.sin t / Real.cos t)) t := fun t ht ↦ by
    have hlog : HasDerivAt (fun s : ℝ ↦ -Real.log (Real.cos s)) (Real.sin t / Real.cos t) t := by
      have h1 := ((Real.hasDerivAt_cos t).log (hcos_ne t ht)).neg
      exact h1.congr_deriv (by ring)
    exact hasDerivAt_euclid2 (hasDerivAt_id t) hlog
  have hcont : ContinuousOn (fun t : ℝ ↦ euclid2 1 (Real.sin t / Real.cos t)) (Icc a b) :=
    fun t ht ↦
      (contDiffAt_euclid2 (n := 1) contDiffAt_const
        (Real.contDiff_sin.contDiffAt.div Real.contDiff_cos.contDiffAt
          (hcos_ne t ht))).continuousAt.continuousWithinAt
  refine isRegularC1CurveOn_of_hasDerivAt hab hderiv hcont
    (fun t ht ↦ grimReaperCurve_mem_halfStrip (ha.trans_le ht.1) (ht.2.trans_lt hb))
    fun _ _ h0 ↦ ?_
  have h := congrArg (fun p : E2 ↦ p 0) h0; norm_num at h

/-- **Parameterized grim reaper minimality on `(0, π / 2) × (0, ∞)`**: for `0 < a < b < π / 2`,
`grimReaperCurve` on `[a, b]` minimizes `e^y`-weighted arc length among all `C¹` curves in
`grimReaperHalfStrip` sharing its endpoints. -/
theorem weightedLength_grimReaperCurve_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < Real.pi / 2) {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn grimReaperHalfStrip X c d)
    (hXc : X c = grimReaperCurve a) (hXd : X d = grimReaperCurve b) :
    weightedLength grimReaperDensity grimReaperCurve a b ≤ weightedLength grimReaperDensity X c d :=
  weightedLength_grimReaper_le (isRegularC1CurveOn_grimReaperCurve ha hab hb)
    (fun _ ht ↦ grimReaperLevelFn_grimReaperCurve (ha.trans_le ht.1) (ht.2.trans_lt hb))
    hX hXc hXd

/-- **Parameterized grim reaper minimality on `(0, π / 2) × (0, ρ)`**: for `0 < a < b < π / 2` and
`-ln(cos b) < ρ`, `grimReaperCurve` on `[a, b]` lies in `grimReaperBox ρ` and minimizes
`e^y`-weighted arc length among all `C¹` curves in `grimReaperBox ρ` sharing its endpoints. -/
theorem weightedLength_grimReaperCurve_box_le {ρ a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < Real.pi / 2) (hρ : -Real.log (Real.cos b) < ρ)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (grimReaperBox ρ) X c d)
    (hXc : X c = grimReaperCurve a) (hXd : X d = grimReaperCurve b) :
    weightedLength grimReaperDensity grimReaperCurve a b ≤
      weightedLength grimReaperDensity X c d := by
  have hreg := isRegularC1CurveOn_grimReaperCurve ha hab hb
  have hmaps_box : MapsTo grimReaperCurve (Icc a b) (grimReaperBox ρ) := fun t ht ↦ by
    have hm := hreg.2.2.1 ht
    refine ⟨hm.1, hm.2.1, hm.2.2, ?_⟩
    rw [grimReaperCurve_one]
    have hcos_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩
    have hcos_le : Real.cos b ≤ Real.cos t :=
      Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans_le ht.1).le (by linarith) ht.2
    linarith [Real.log_le_log hcos_pos hcos_le]
  exact weightedLength_grimReaperBox_le ρ ⟨hab, hreg.2.1, hmaps_box, hreg.2.2.2⟩
    (fun _ ht ↦ grimReaperLevelFn_grimReaperCurve (ha.trans_le ht.1) (ht.2.trans_lt hb))
    hX hXc hXd

end GrimReaper

end Papers.arxiv_2202_00942

end
