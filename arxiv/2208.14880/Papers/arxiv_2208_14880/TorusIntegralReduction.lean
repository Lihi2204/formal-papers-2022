module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Beiner, Nancy Mae Eagles, William
   Verreault, Runyue Wang, "A counterexample to symmetry of $L^p$ norms of eigenfunctions",
   arXiv:2208.14880 (v1), https://arxiv.org/abs/2208.14880. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14880.CounterexampleEigenfunction

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Torus Integral Reduction for the 3-Torus Counterexample

This module reduces three-dimensional Haar integrals of the counterexample Laplace eigenfunction
`Papers.arxiv_2208_14880.counterexamplePsi` on `UnitAddTorus (Fin 3)` to one-dimensional
integrals over `v ∈ [0, 1 / 2]` of the inner angular moments `innerPosMoment`, `innerNegMoment`,
and `innerTotalMoment`.

## Main declarations

* `Papers.arxiv_2208_14880.shearEquiv`,
  `Papers.arxiv_2208_14880.measurePreserving_shearEquiv`,
  `Papers.arxiv_2208_14880.phi2Torus`, `Papers.arxiv_2208_14880.phi2Torus_def`,
  `Papers.arxiv_2208_14880.integral_comp_counterexamplePsi_eq_phi2Torus`: volume-preserving
  shear reduction from `UnitAddTorus (Fin 3)` to `UnitAddCircle × UnitAddCircle`.
* `Papers.arxiv_2208_14880.integral_phi2Torus_eq`,
  `Papers.arxiv_2208_14880.integral_comp_counterexamplePsi_eq`: periodic shift and reflection
  symmetry reduction to `[0, 1 / 2] × [0, π]`.
* `Papers.arxiv_2208_14880.innerPolyP`, `Papers.arxiv_2208_14880.innerPolyQ`,
  `Papers.arxiv_2208_14880.innerPosMoment`, `Papers.arxiv_2208_14880.innerNegMoment`,
  `Papers.arxiv_2208_14880.innerTotalMoment`: polynomial coefficients and angular moments,
  with `posMeasure_univ_real_eq`, `integral_pos_pow_eq`, and `integral_neg_pow_eq`.
* `Papers.arxiv_2208_14880.innerPosMoment_monoOn`,
  `Papers.arxiv_2208_14880.innerNegMoment_antiOn`,
  `Papers.arxiv_2208_14880.intervalIntegrable_innerPosMoment`,
  `Papers.arxiv_2208_14880.intervalIntegrable_innerNegMoment`: monotonicity, antitonicity, and
  interval integrability.

## Source correspondence

* `main.tex` (Section 3, `lem:estimates`): reduction of the
  3-torus positive and negative part integrals to 1D slice moments and their monotonicity on
  `[0, 1 / 2]` and `[1 / 6, 1 / 2]`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14880

open Filter MeasureTheory Set TauCeti UnitAddTorus
open scoped Real Topology

/-! ### Shearing Reduction to `UnitAddCircle × UnitAddCircle` -/

section ShearReduction

/-- Volume-preserving shear homeomorphism on `UnitAddTorus (Fin 3)` sending
`z ↦ (z₀ + z₂, z₁ - z₂, z₂)` with inverse `w ↦ (w₀ - w₂, w₁ + w₂, w₂)`. -/
@[expose] def shearEquiv : UnitAddTorus (Fin 3) ≃ₜ UnitAddTorus (Fin 3) where
  toFun z i := match i with | 0 => z 0 + z 2 | 1 => z 1 - z 2 | 2 => z 2
  invFun w i := match i with | 0 => w 0 - w 2 | 1 => w 1 + w 2 | 2 => w 2
  left_inv z := by ext i; fin_cases i <;> dsimp <;> abel
  right_inv w := by ext i; fin_cases i <;> dsimp <;> abel
  continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop

@[simp] theorem shearEquiv_apply_zero (z : UnitAddTorus (Fin 3)) : shearEquiv z 0 = z 0 + z 2 := rfl
@[simp] theorem shearEquiv_apply_one (z : UnitAddTorus (Fin 3)) : shearEquiv z 1 = z 1 - z 2 := rfl
@[simp] theorem shearEquiv_apply_two (z : UnitAddTorus (Fin 3)) : shearEquiv z 2 = z 2 := rfl
@[simp] theorem shearEquiv_symm_apply_zero (w : UnitAddTorus (Fin 3)) :
    shearEquiv.symm w 0 = w 0 - w 2 := rfl
@[simp] theorem shearEquiv_symm_apply_one (w : UnitAddTorus (Fin 3)) :
    shearEquiv.symm w 1 = w 1 + w 2 := rfl
@[simp] theorem shearEquiv_symm_apply_two (w : UnitAddTorus (Fin 3)) :
    shearEquiv.symm w 2 = w 2 := rfl

/-- `shearEquiv` preserves Haar `volume` on `UnitAddTorus (Fin 3)`. -/
theorem measurePreserving_shearEquiv :
    MeasurePreserving shearEquiv (volume : Measure (UnitAddTorus (Fin 3)))
      (volume : Measure (UnitAddTorus (Fin 3))) := by
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ UnitAddCircle) 2
  have he₂ : MeasurePreserving e₂ (volume : Measure (UnitAddTorus (Fin 3)))
      ((volume : Measure UnitAddCircle).prod (volume : Measure (Fin 2 → UnitAddCircle))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ UnitAddCircle) 2
  let g : UnitAddCircle → (Fin 2 → UnitAddCircle) → (Fin 2 → UnitAddCircle) :=
    fun t w j ↦ match j with | 0 => w 0 + t | 1 => w 1 - t
  have hg_meas : Measurable (Function.uncurry g) := Continuous.measurable <|
    continuous_pi fun j ↦ by fin_cases j <;> dsimp [Function.uncurry_def, g] <;> fun_prop
  have hg_mp : ∀ t : UnitAddCircle, MeasurePreserving (g t)
      (volume : Measure (Fin 2 → UnitAddCircle)) (volume : Measure (Fin 2 → UnitAddCircle)) :=
    fun t ↦ by
      let φ : Fin 2 → UnitAddCircle → UnitAddCircle :=
        fun j ↦ match j with | 0 => (· + t) | 1 => (· - t)
      have hφ : ∀ j : Fin 2, MeasurePreserving (φ j) volume volume := fun j ↦ by
        fin_cases j
        · exact measurePreserving_add_right (volume : Measure UnitAddCircle) t
        · exact measurePreserving_sub_right (volume : Measure UnitAddCircle) t
      exact (measurePreserving_pi _ _ hφ).congr (by fun_prop)
        (Eventually.of_forall fun w ↦ by ext j; fin_cases j <;> rfl)
  have hskew : MeasurePreserving
      (fun p : UnitAddCircle × (Fin 2 → UnitAddCircle) ↦ (p.1, g p.1 p.2)) volume volume :=
    (MeasurePreserving.id _).skew_product hg_meas (Eventually.of_forall fun t ↦ (hg_mp t).map_eq)
  refine ((he₂.symm e₂).comp (hskew.comp he₂)).congr shearEquiv.continuous.measurable
    (Eventually.of_forall fun z ↦ ?_)
  ext i; fin_cases i
  · change Fin.insertNth (α := fun _ : Fin 3 ↦ UnitAddCircle) 2 (z 2)
      (g (z 2) (Fin.removeNth 2 z)) (Fin.succAbove 2 0) = z 0 + z 2
    rw [Fin.insertNth_apply_succAbove]; rfl
  · change Fin.insertNth (α := fun _ : Fin 3 ↦ UnitAddCircle) 2 (z 2)
      (g (z 2) (Fin.removeNth 2 z)) (Fin.succAbove 2 1) = z 1 - z 2
    rw [Fin.insertNth_apply_succAbove]; rfl
  · change Fin.insertNth (α := fun _ : Fin 3 ↦ UnitAddCircle) 2 (z 2)
      (g (z 2) (Fin.removeNth 2 z)) 2 = z 2
    rw [Fin.insertNth_apply_same]

/-- Two-variable reduction of `counterexamplePsi` on `UnitAddCircle × UnitAddCircle`:
`φ(u, v) = sin(2π(u + v)) - cos(2πv) - sin(2πu)`. -/
@[expose] def phi2Torus (u v : UnitAddCircle) : ℝ :=
  (fourier (1 : ℤ) (u + v)).im - (fourier (1 : ℤ) v).re - (fourier (1 : ℤ) u).im

/-- Unfolding lemma for `Papers.arxiv_2208_14880.phi2Torus`. -/
theorem phi2Torus_def (u v : UnitAddCircle) :
    phi2Torus u v =
      (fourier (1 : ℤ) (u + v)).im - (fourier (1 : ℤ) v).re - (fourier (1 : ℤ) u).im := rfl

/-- Continuity of `phi2Torus` on `UnitAddCircle × UnitAddCircle`. -/
theorem continuous_phi2Torus :
    Continuous (fun p : UnitAddCircle × UnitAddCircle ↦ phi2Torus p.1 p.2) := by
  simp_rw [phi2Torus_def]; fun_prop

/-- Measurability of `phi2Torus` on `UnitAddCircle × UnitAddCircle`. -/
theorem measurable_phi2Torus :
    Measurable (fun p : UnitAddCircle × UnitAddCircle ↦ phi2Torus p.1 p.2) :=
  continuous_phi2Torus.measurable

/-- Evaluating `counterexamplePsi` along `shearEquiv.symm` eliminates the third coordinate. -/
@[simp]
theorem counterexamplePsi_shearEquiv_symm (w : UnitAddTorus (Fin 3)) :
    counterexamplePsi (shearEquiv.symm w) = phi2Torus (w 0) (w 1) := by
  rw [counterexamplePsi_def, phi2Torus_def, shearEquiv_symm_apply_zero,
    shearEquiv_symm_apply_one, shearEquiv_symm_apply_two]
  rw [show (w 0 - w 2) + (w 1 + w 2) = w 0 + w 1 by abel,
    show (w 1 + w 2) - w 2 = w 1 by abel, show (w 0 - w 2) + w 2 = w 0 by abel]

/-- Integral reduction from `UnitAddTorus (Fin 3)` to `UnitAddCircle × UnitAddCircle` for any
measurable test function `Φ : ℝ → ℝ`. -/
theorem integral_comp_counterexamplePsi_eq_phi2Torus {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∫ z : UnitAddTorus (Fin 3), Φ (counterexamplePsi z) ∂volume =
      ∫ p : UnitAddCircle × UnitAddCircle, Φ (phi2Torus p.1 p.2) ∂volume := by
  have hsymm := measurePreserving_shearEquiv.symm shearEquiv.toMeasurableEquiv
  have h1 : ∫ z : UnitAddTorus (Fin 3), Φ (counterexamplePsi z) ∂volume =
      ∫ w : UnitAddTorus (Fin 3), Φ (phi2Torus (w 0) (w 1)) ∂volume := by
    rw [← hsymm.integral_comp' (f := shearEquiv.symm.toMeasurableEquiv)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only [Homeomorph.toMeasurableEquiv_coe]; rw [counterexamplePsi_shearEquiv_symm])
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have hpair : MeasurePreserving (fun w : UnitAddTorus (Fin 3) ↦ (w 0, w 1))
      (volume : Measure (UnitAddTorus (Fin 3)))
      (volume : Measure (UnitAddCircle × UnitAddCircle)) :=
    TauCeti.measurePreserving_eval_pair (fun _ : Fin 3 ↦ (volume : Measure UnitAddCircle))
      (by decide)
  have hmeas : AEStronglyMeasurable
      (fun p : UnitAddCircle × UnitAddCircle ↦ Φ (phi2Torus p.1 p.2)) volume :=
    (hΦ.comp measurable_phi2Torus).aestronglyMeasurable
  rw [h1, ← hpair.map_eq, integral_map hpair.measurable.aemeasurable (by rwa [hpair.map_eq])]

end ShearReduction

/-! ### Periodic Shift and Reflection Symmetry Reduction to `[0, 1 / 2] × [0, π]` -/

section SymmetryReduction

private lemma fourier_one_coe (t : ℝ) :
    fourier (1 : ℤ) (t : UnitAddCircle) =
      Real.cos (2 * π * t) + Real.sin (2 * π * t) * Complex.I := by
  simp only [fourier_coe_apply, Int.cast_one]
  rw [show (2 * ↑π * Complex.I * 1 * ↑t / ↑(1 : ℝ) : ℂ) = ↑(2 * π * t) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Lifting `phi2Torus` to `(ℝ × ℝ)` and rewriting `sin(2π(t + v)) - sin(2πt)` via
`Real.sin_sub_sin`. -/
theorem phi2Torus_coe (t v : ℝ) :
    phi2Torus (t : UnitAddCircle) (v : UnitAddCircle) =
      2 * Real.sin (π * v) * Real.cos (2 * π * (t + v / 2)) - Real.cos (2 * π * v) := by
  rw [phi2Torus_def, ← QuotientAddGroup.mk_add]
  change (fourier (1 : ℤ) ((t + v : ℝ) : UnitAddCircle)).im -
      (fourier (1 : ℤ) (v : UnitAddCircle)).re -
      (fourier (1 : ℤ) (t : UnitAddCircle)).im = _
  simp only [fourier_one_coe, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  have hsin : Real.sin (2 * π * (t + v)) - Real.sin (2 * π * t) =
      2 * Real.sin (π * v) * Real.cos (2 * π * (t + v / 2)) := by
    rw [Real.sin_sub_sin, show (2 * π * (t + v) + 2 * π * t) / 2 = 2 * π * (t + v / 2) by ring,
      show (2 * π * (t + v) - 2 * π * t) / 2 = π * v by ring]
  linarith

/-- Pointwise range bound `-3 / 2 ≤ 2 sin(π v) cos θ - cos(2π v) ≤ 3` for all `v, θ : ℝ`. -/
theorem sin_cos_mem_Icc (v θ : ℝ) :
    2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v) ∈ Set.Icc (-(3 / 2 : ℝ)) 3 := by
  have hcos2 : Real.cos (2 * π * v) = 1 - 2 * Real.sin (π * v) ^ 2 := by
    rw [show 2 * π * v = 2 * (π * v) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (π * v)]
  have hs_le := Real.abs_sin_le_one (π * v)
  have hsc : |Real.sin (π * v) * Real.cos θ| ≤ |Real.sin (π * v)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hsc_bounds := abs_le.1 hsc; have hs_bounds := abs_le.1 hs_le; rw [hcos2]
  exact ⟨by rw [← sq_abs (Real.sin (π * v))]; nlinarith [sq_nonneg (|Real.sin (π * v)| - 1 / 2)],
    by nlinarith [hsc_bounds.2, (sq_le_one_iff_abs_le_one (Real.sin (π * v))).2 hs_le]⟩

/-- Global range bound `-3 / 2 ≤ phi2Torus u v ≤ 3` for all `u, v : UnitAddCircle`. -/
theorem phi2Torus_mem_Icc (u v : UnitAddCircle) :
    phi2Torus u v ∈ Set.Icc (-(3 / 2 : ℝ)) 3 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective v
  rw [phi2Torus_coe]; exact sin_cos_mem_Icc y (2 * π * (t + y / 2))

/-- Any measurable real function bounded in absolute value by `C` is interval integrable on
`a..b`. -/
theorem intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hbd : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)

/-- Strong measurability in `v` of the normalized `θ ∈ [0, π]` slice integral of a measurable
function `Φ`. -/
theorem stronglyMeasurable_intervalIntegral_pi {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    StronglyMeasurable (fun v : ℝ ↦ (1 / π) * ∫ θ in (0 : ℝ)..π,
      Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))) := by
  have hm : StronglyMeasurable (Function.uncurry fun v θ : ℝ ↦
      Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))) :=
    (hΦ.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      2 * Real.sin (π * p.1) * Real.cos p.2 - Real.cos (2 * π * p.1)).measurable).stronglyMeasurable
  have heq : (fun v : ℝ ↦ ∫ θ in (0 : ℝ)..π,
      Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))) = fun v : ℝ ↦
      ∫ θ, Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))
        ∂(volume.restrict (Set.Ioc 0 π)) := by
    ext v; exact intervalIntegral.integral_of_le Real.pi_pos.le
  exact (heq ▸ hm.integral_prod_right
    (ν := (volume : Measure ℝ).restrict (Set.Ioc 0 π))).const_mul (1 / π)

private lemma intervalIntegral_zero_one_symm {h : ℝ → ℝ} {C : ℝ} (hm : Measurable h)
    (hbd : ∀ x, |h x| ≤ C) (hsym : ∀ x, h (1 - x) = h x) :
    ∫ x in (0 : ℝ)..1, h x = 2 * ∫ x in (0 : ℝ)..(1 / 2), h x := by
  have hi1 := intervalIntegrable_of_measurable_bounded hm hbd 0 (1 / 2)
  have hi2 := intervalIntegrable_of_measurable_bounded hm hbd (1 / 2) 1
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hrefl : ∫ x in (1 / 2)..1, h x = ∫ x in (0 : ℝ)..(1 / 2), h x := by
    have hcomp := intervalIntegral.integral_comp_sub_left h 1 (a := 1 / 2) (b := 1)
    rw [show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun x _ ↦ (hsym x).symm
  rw [hsplit, hrefl]; ring

/-- Two-torus integral reduction to `[0, 1 / 2] × [0, π]` for any measurable function `Φ` bounded
on `[-3 / 2, 3]`. -/
theorem integral_phi2Torus_eq {Φ : ℝ → ℝ} {C : ℝ} (hΦ : Measurable Φ)
    (hbd : ∀ x ∈ Set.Icc (-(3 / 2 : ℝ)) 3, |Φ x| ≤ C) :
    ∫ p : UnitAddCircle × UnitAddCircle, Φ (phi2Torus p.1 p.2) ∂volume =
      2 * ∫ v in (0 : ℝ)..(1 / 2), (1 / π) * ∫ θ in (0 : ℝ)..π,
        Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) := by
  have hint_prod : Integrable
      (fun p : UnitAddCircle × UnitAddCircle ↦ Φ (phi2Torus p.1 p.2)) volume :=
    (integrable_const C).mono' (hΦ.comp measurable_phi2Torus).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using hbd _ (phi2Torus_mem_Icc p.1 p.2))
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  have hinner (v : ℝ) :
      (∫ u : UnitAddCircle, Φ (phi2Torus u (v : UnitAddCircle))) =
        (1 / π) * ∫ θ in (0 : ℝ)..π,
          Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) := by
    let f : ℝ → ℝ := fun t ↦ Φ (phi2Torus (t : UnitAddCircle) (v : UnitAddCircle))
    have hf_per : Function.Periodic f 1 := fun t ↦ by
      have hcoe : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
      simp only [f, QuotientAddGroup.mk_add, hcoe, add_zero]
    rw [← UnitAddCircle.intervalIntegral_preimage 0]
    change (∫ t in (0 : ℝ)..(0 + 1), f t) = _
    rw [hf_per.intervalIntegral_add_eq 0 (-v / 2)]
    simp_rw [show ∀ t, f t =
        Φ (2 * Real.sin (π * v) * Real.cos (2 * π * (t + v / 2)) - Real.cos (2 * π * v))
      from fun t ↦ by simp only [f, phi2Torus_coe]]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun s ↦ Φ (2 * Real.sin (π * v) * Real.cos (2 * π * s) - Real.cos (2 * π * v)))
      (v / 2) (a := -v / 2) (b := -v / 2 + 1)
    rw [show -v / 2 + v / 2 = 0 by ring, show -v / 2 + 1 + v / 2 = 1 by ring] at hshift
    rw [hshift]
    let g : ℝ → ℝ := fun s ↦
      Φ (2 * Real.sin (π * v) * Real.cos (2 * π * s) - Real.cos (2 * π * v))
    have hg_meas : Measurable g := hΦ.comp (by fun_prop)
    have hhalf := intervalIntegral_zero_one_symm (C := C) hg_meas
      (fun s ↦ hbd _ (sin_cos_mem_Icc v (2 * π * s))) fun s ↦ by
        dsimp only [g]; rw [show 2 * π * (1 - s) = 2 * π - 2 * π * s by ring, Real.cos_two_pi_sub]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun θ ↦ Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)))
      (show (2 * π : ℝ) ≠ 0 by positivity) (a := 0) (b := 1 / 2)
    rw [show 2 * π * 0 = 0 by ring, show 2 * π * (1 / 2 : ℝ) = π by ring] at hmul
    change (∫ s in (0 : ℝ)..1, g s) = _
    rw [hhalf]; change 2 * ∫ s in (0 : ℝ)..(1 / 2),
      Φ (2 * Real.sin (π * v) * Real.cos (2 * π * s) - Real.cos (2 * π * v)) = _
    rw [hmul, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  let H : ℝ → ℝ := fun v ↦ (1 / π) * ∫ θ in (0 : ℝ)..π,
    Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))
  rw [intervalIntegral.integral_congr fun v _ ↦ hinner v]
  change ∫ v in (0 : ℝ)..1, H v = 2 * ∫ v in (0 : ℝ)..(1 / 2), H v
  refine intervalIntegral_zero_one_symm (C := C)
    (stronglyMeasurable_intervalIntegral_pi hΦ).measurable (fun v ↦ ?_) fun v ↦ ?_
  · dsimp only [H]; rw [abs_mul, abs_of_nonneg (by positivity)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
      (C := C) (f := fun θ ↦ Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)))
      fun θ _ ↦ by simpa [Real.norm_eq_abs] using hbd _ (sin_cos_mem_Icc v θ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 Real.pi_pos.le), sub_zero] at hle
    calc 1 / π * |∫ θ in (0 : ℝ)..π, _| ≤ 1 / π * (C * π) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C := by field_simp [Real.pi_ne_zero]
  · dsimp only [H]; rw [intervalIntegral.integral_congr fun θ _ ↦ ?_]
    rw [show π * (1 - v) = π - π * v by ring, Real.sin_pi_sub,
      show 2 * π * (1 - v) = 2 * π - 2 * π * v by ring, Real.cos_two_pi_sub]

/-- Complete reduction of `∫ z : UnitAddTorus (Fin 3), Φ (counterexamplePsi z)` to a 1D integral
over `[0, 1 / 2] × [0, π]` for any measurable `Φ` bounded on `[-3 / 2, 3]`. -/
theorem integral_comp_counterexamplePsi_eq {Φ : ℝ → ℝ} {C : ℝ} (hΦ : Measurable Φ)
    (hbd : ∀ x ∈ Set.Icc (-(3 / 2 : ℝ)) 3, |Φ x| ≤ C) :
    ∫ z : UnitAddTorus (Fin 3), Φ (counterexamplePsi z) ∂volume =
      2 * ∫ v in (0 : ℝ)..(1 / 2), (1 / π) * ∫ θ in (0 : ℝ)..π,
        Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) :=
  (integral_comp_counterexamplePsi_eq_phi2Torus hΦ).trans (integral_phi2Torus_eq hΦ hbd)

end SymmetryReduction

/-! ### 1D Inner Moment Functions and Polynomial Coefficients -/

section InnerMoments

/-- Polynomial coefficient of `arccos(b / a)` in the closed form of `∫_0^{arccos(b / a)}
(a cos θ - b)^p dθ` for `0 ≤ p ≤ 4`. -/
@[expose] def innerPolyP (p : ℕ) (a b : ℝ) : ℝ :=
  match p with
  | 0 => 1 | 1 => -b | 2 => a ^ 2 / 2 + b ^ 2 | 3 => -3 / 2 * a ^ 2 * b - b ^ 3
  | 4 => 3 / 8 * a ^ 4 + 3 * a ^ 2 * b ^ 2 + b ^ 4 | _ => 0

/-- Unfolding lemma for `Papers.arxiv_2208_14880.innerPolyP`. -/
theorem innerPolyP_def (p : ℕ) (a b : ℝ) :
    innerPolyP p a b = match p with
      | 0 => 1 | 1 => -b | 2 => a ^ 2 / 2 + b ^ 2 | 3 => -3 / 2 * a ^ 2 * b - b ^ 3
      | 4 => 3 / 8 * a ^ 4 + 3 * a ^ 2 * b ^ 2 + b ^ 4 | _ => 0 := rfl

/-- Polynomial coefficient of `sin(arccos(b / a))` in the closed form of `∫_0^{arccos(b / a)}
(a cos θ - b)^p dθ` for `0 ≤ p ≤ 4`. -/
@[expose] def innerPolyQ (p : ℕ) (a b : ℝ) : ℝ :=
  match p with
  | 0 => 0 | 1 => a | 2 => -3 / 2 * a * b | 3 => 2 / 3 * a ^ 3 + 11 / 6 * a * b ^ 2
  | 4 => -55 / 24 * a ^ 3 * b - 25 / 12 * a * b ^ 3 | _ => 0

/-- Unfolding lemma for `Papers.arxiv_2208_14880.innerPolyQ`. -/
theorem innerPolyQ_def (p : ℕ) (a b : ℝ) :
    innerPolyQ p a b = match p with
      | 0 => 0 | 1 => a | 2 => -3 / 2 * a * b | 3 => 2 / 3 * a ^ 3 + 11 / 6 * a * b ^ 2
      | 4 => -55 / 24 * a ^ 3 * b - 25 / 12 * a * b ^ 3 | _ => 0 := rfl

/-- Inner angular `p`-th moment of the positive part at slice `v`. -/
@[expose] def innerPosMoment (p : ℕ) (v : ℝ) : ℝ :=
  (1 / π) * ∫ θ in (0 : ℝ)..π,
    if 0 < 2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v) then
      (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) ^ p else 0

/-- Unfolding lemma for `Papers.arxiv_2208_14880.innerPosMoment`. -/
theorem innerPosMoment_def (p : ℕ) (v : ℝ) :
    innerPosMoment p v = (1 / π) * ∫ θ in (0 : ℝ)..π,
      if 0 < 2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v) then
        (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) ^ p else 0 := rfl

/-- Inner angular `p`-th moment of the negative part at slice `v`. -/
@[expose] def innerNegMoment (p : ℕ) (v : ℝ) : ℝ :=
  (1 / π) * ∫ θ in (0 : ℝ)..π,
    if 2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v) < 0 then
      (-(2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))) ^ p else 0

/-- Unfolding lemma for `Papers.arxiv_2208_14880.innerNegMoment`. -/
theorem innerNegMoment_def (p : ℕ) (v : ℝ) :
    innerNegMoment p v = (1 / π) * ∫ θ in (0 : ℝ)..π,
      if 2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v) < 0 then
        (-(2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))) ^ p else 0 := rfl

/-- Total inner angular `p`-th moment at slice `v`. -/
@[expose] def innerTotalMoment (p : ℕ) (v : ℝ) : ℝ :=
  (1 / π) * ∫ θ in (0 : ℝ)..π, (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) ^ p

/-- Unfolding lemma for `Papers.arxiv_2208_14880.innerTotalMoment`. -/
theorem innerTotalMoment_def (p : ℕ) (v : ℝ) :
    innerTotalMoment p v = (1 / π) * ∫ θ in (0 : ℝ)..π,
      (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) ^ p := rfl

end InnerMoments

/-! ### Moment Reductions, Monotonicity, and Interval Integrability -/

section ReductionAndMonotonicity

private lemma integral_restrict_psi_eq {S : Set (UnitAddTorus (Fin 3))}
    (hS : MeasurableSet S) {f : UnitAddTorus (Fin 3) → ℝ} {Φ : ℝ → ℝ} {C : ℝ}
    (hΦ : Measurable Φ) (hbd : ∀ x ∈ Set.Icc (-(3 / 2 : ℝ)) 3, |Φ x| ≤ C)
    (heq : ∀ z, S.indicator f z = Φ (counterexamplePsi z)) :
    ∫ z, f z ∂((volume : Measure (UnitAddTorus (Fin 3))).restrict S) =
      2 * ∫ v in (0 : ℝ)..(1 / 2), (1 / π) * ∫ θ in (0 : ℝ)..π,
        Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) := by
  rw [← integral_indicator hS, show S.indicator f = fun z ↦ Φ (counterexamplePsi z) from
    funext heq]
  exact integral_comp_counterexamplePsi_eq hΦ hbd

/-- Volume of the positive locus `{z | 0 < counterexamplePsi z}` as a 1D integral. -/
theorem volume_real_pos_eq :
    (volume : Measure (UnitAddTorus (Fin 3))).real {z | 0 < counterexamplePsi z} =
      2 * ∫ v in (0 : ℝ)..(1 / 2), innerPosMoment 0 v := by
  let Φ : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  have hvol : (volume : Measure (UnitAddTorus (Fin 3))).real {z | 0 < counterexamplePsi z} =
      ∫ z, (1 : ℝ) ∂((volume : Measure (UnitAddTorus (Fin 3))).restrict
        {z | 0 < counterexamplePsi z}) := by rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [hvol, integral_restrict_psi_eq
      (isOpen_lt continuous_const continuous_counterexamplePsi).measurableSet
      (measurable_const.ite measurableSet_Ioi measurable_const : Measurable Φ)
      (C := 1) (fun x _ ↦ by split_ifs <;> norm_num)
      (fun z ↦ by simp [Set.indicator_apply, Set.mem_ofPred_eq])]
  simp_rw [innerPosMoment_def, pow_zero]

/-- Total mass of `counterexamplePosMeasure` as a 1D integral of `innerPosMoment 0`. -/
theorem posMeasure_univ_real_eq :
    counterexamplePosMeasure.real Set.univ = 2 * ∫ v in (0 : ℝ)..(1 / 2), innerPosMoment 0 v := by
  rw [counterexamplePosMeasure_def, Measure.real_def, Measure.restrict_apply_univ]
  exact volume_real_pos_eq

/-- Integral of `ψ₊^p` over `UnitAddTorus (Fin 3)` reduced to
`2 * ∫ v in 0..(1 / 2), innerPosMoment p v`. -/
theorem integral_pos_pow_eq (p : ℕ) :
    ∫ z, counterexamplePsi z ^ (p : ℝ) ∂counterexamplePosMeasure =
      2 * ∫ v in (0 : ℝ)..(1 / 2), innerPosMoment p v := by
  let Φ : ℝ → ℝ := fun x ↦ if 0 < x then x ^ p else 0
  rw [counterexamplePosMeasure_def]
  exact integral_restrict_psi_eq
    (isOpen_lt continuous_const continuous_counterexamplePsi).measurableSet
    ((measurable_id.pow_const p).ite measurableSet_Ioi measurable_const : Measurable Φ)
    (C := (3 : ℝ) ^ p) (fun x hx ↦ by
      split_ifs with h
      · rw [abs_of_nonneg (pow_nonneg h.le p)]; exact pow_le_pow_left₀ h.le hx.2 p
      · rw [abs_zero]; positivity)
    fun z ↦ by
      by_cases hz : 0 < counterexamplePsi z
      · rw [Set.indicator_of_mem (show z ∈ {w | 0 < counterexamplePsi w} from hz),
          Real.rpow_natCast]; simp [hz]
      · rw [Set.indicator_of_notMem (show z ∉ {w | 0 < counterexamplePsi w} from hz)]; simp [hz]

/-- Integral of `ψ₋^p` over `UnitAddTorus (Fin 3)` reduced to
`2 * ∫ v in 0..(1 / 2), innerNegMoment p v`. -/
theorem integral_neg_pow_eq (p : ℕ) :
    ∫ z, (-counterexamplePsi z) ^ (p : ℝ) ∂counterexampleNegMeasure =
      2 * ∫ v in (0 : ℝ)..(1 / 2), innerNegMoment p v := by
  let Ψ : ℝ → ℝ := fun x ↦ if x < 0 then (-x) ^ p else 0
  rw [counterexampleNegMeasure_def]
  exact integral_restrict_psi_eq
    (isOpen_lt continuous_counterexamplePsi continuous_const).measurableSet
    ((measurable_id.neg.pow_const p).ite measurableSet_Iio measurable_const : Measurable Ψ)
    (C := (3 : ℝ) ^ p) (fun x hx ↦ by
      split_ifs with h
      · have hnn := neg_nonneg.2 h.le
        rw [abs_of_nonneg (pow_nonneg hnn p)]; exact pow_le_pow_left₀ hnn (by linarith [hx.1]) p
      · rw [abs_zero]; positivity)
    fun z ↦ by
      by_cases hz : counterexamplePsi z < 0
      · rw [Set.indicator_of_mem (show z ∈ {w | counterexamplePsi w < 0} from hz),
          Real.rpow_natCast]; simp [hz]
      · rw [Set.indicator_of_notMem (show z ∉ {w | counterexamplePsi w < 0} from hz)]; simp [hz]

/-- Double-angle identity `cos(2π v) = 1 - 2 sin(π v)^2`. -/
theorem cos_two_pi_eq (v : ℝ) : Real.cos (2 * π * v) = 1 - 2 * Real.sin (π * v) ^ 2 := by
  rw [show 2 * π * v = 2 * (π * v) by ring, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (π * v)]

private lemma slice_integrable_ite (p : ℕ) (v : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (hbd : ∀ x ∈ Set.Icc (-(3 / 2 : ℝ)) 3, |Φ x| ≤ (3 : ℝ) ^ p) :
    IntervalIntegrable
      (fun θ ↦ Φ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))) volume 0 π :=
  intervalIntegrable_of_measurable_bounded (C := (3 : ℝ) ^ p)
    (hΦ.comp (by fun_prop)) (fun θ ↦ hbd _ (sin_cos_mem_Icc v θ)) 0 π

/-- Interval integrability on `0..π` of the positive-part angular integrand at slice `v`. -/
theorem slice_integrable_pos (p : ℕ) (v : ℝ) :
    IntervalIntegrable
      (fun θ ↦ if 0 < 2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v) then
        (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) ^ p else 0) volume 0 π :=
  slice_integrable_ite p v
    (((by fun_prop : Measurable fun x : ℝ ↦ x ^ p)).ite measurableSet_Ioi measurable_const)
    fun x hx ↦ by
      split_ifs with h
      exacts [by rw [abs_of_nonneg (pow_nonneg h.le p)]; exact pow_le_pow_left₀ h.le hx.2 p,
        by rw [abs_zero]; positivity]

private lemma slice_integrable_neg (p : ℕ) (v : ℝ) :
    IntervalIntegrable
      (fun θ ↦ if 2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v) < 0 then
        (-(2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))) ^ p else 0) volume 0 π :=
  slice_integrable_ite p v
    (((by fun_prop : Measurable fun x : ℝ ↦ (-x) ^ p)).ite measurableSet_Iio measurable_const)
    fun x hx ↦ by
      split_ifs with h
      · have hnn := neg_nonneg.2 h.le
        rw [abs_of_nonneg (pow_nonneg hnn p)]; exact pow_le_pow_left₀ hnn (by linarith [hx.1]) p
      · rw [abs_zero]; positivity

/-- Interval integrability on `0..π` of the total `p`-th power angular integrand at slice `v`. -/
theorem slice_integrable_total (p : ℕ) (v : ℝ) :
    IntervalIntegrable
      (fun θ ↦ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) ^ p) volume 0 π :=
  slice_integrable_ite p v (by fun_prop : Measurable fun x : ℝ ↦ x ^ p) fun x hx ↦ by
    change |x ^ p| ≤ (3 : ℝ) ^ p; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [hx.1], hx.2⟩) p

private lemma slice_val_le {s₁ s₂ θ : ℝ} (h12 : s₁ ≤ s₂) (hsum : 0 ≤ Real.cos θ + s₁ + s₂) :
    2 * s₁ * Real.cos θ - (1 - 2 * s₁ ^ 2) ≤ 2 * s₂ * Real.cos θ - (1 - 2 * s₂ ^ 2) := by
  have hdiff : (2 * s₂ * Real.cos θ - (1 - 2 * s₂ ^ 2)) -
      (2 * s₁ * Real.cos θ - (1 - 2 * s₁ ^ 2)) = 2 * (s₂ - s₁) * (Real.cos θ + s₁ + s₂) := by ring
  nlinarith [sub_nonneg.2 h12]

private lemma sin_monoOn_pi {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hv : v₁ ≤ v₂) : Real.sin (π * v₁) ≤ Real.sin (π * v₂) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos, hv₁.1])
    (by nlinarith [Real.pi_pos, hv₂.2]) (mul_le_mul_of_nonneg_left hv Real.pi_pos.le)

/-- Monotonicity of `innerPosMoment p` on `[0, 1 / 2]` for every `p : ℕ`. -/
theorem innerPosMoment_monoOn (p : ℕ) : MonotoneOn (innerPosMoment p) (Set.Icc 0 (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hv
  simp only [innerPosMoment_def]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono Real.pi_pos.le
    (slice_integrable_pos p v₁) (slice_integrable_pos p v₂) fun θ ↦ ?_) (by positivity)
  set s₁ := Real.sin (π * v₁); set s₂ := Real.sin (π * v₂)
  have hs₁_nn : 0 ≤ s₁ := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hv₁.1) (by nlinarith [Real.pi_pos, hv₁.2])
  have hs₁₂ : s₁ ≤ s₂ := sin_monoOn_pi hv₁ hv₂ hv
  have hs₂_nn : 0 ≤ s₂ := hs₁_nn.trans hs₁₂
  rw [cos_two_pi_eq v₁, cos_two_pi_eq v₂]
  change (if 0 < 2 * s₁ * Real.cos θ - (1 - 2 * s₁ ^ 2) then
      (2 * s₁ * Real.cos θ - (1 - 2 * s₁ ^ 2)) ^ p else 0) ≤
    if 0 < 2 * s₂ * Real.cos θ - (1 - 2 * s₂ ^ 2) then
      (2 * s₂ * Real.cos θ - (1 - 2 * s₂ ^ 2)) ^ p else 0
  by_cases h1 : 0 < 2 * s₁ * Real.cos θ - (1 - 2 * s₁ ^ 2)
  · have hs₁_pos : 0 < s₁ := hs₁_nn.lt_of_ne' fun h0 ↦ by rw [h0] at h1; linarith
    have hle := slice_val_le hs₁₂ (by
      have hmul : 0 < 2 * s₁ * (Real.cos θ + s₁ + s₂) := by nlinarith [mul_nonneg hs₁_nn hs₂_nn]
      nlinarith)
    have h2 : 0 < 2 * s₂ * Real.cos θ - (1 - 2 * s₂ ^ 2) := lt_of_lt_of_le h1 hle
    simp only [h1, h2, ↓reduceIte]; exact pow_le_pow_left₀ h1.le hle p
  · simp only [h1, ↓reduceIte]; split_ifs with h2; exacts [pow_nonneg h2.le p, le_rfl]

/-- Antitonicity of `innerNegMoment p` on `[1 / 6, 1 / 2]` for every `p : ℕ`. -/
theorem innerNegMoment_antiOn (p : ℕ) :
    AntitoneOn (innerNegMoment p) (Set.Icc (1 / 6) (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hv; simp only [innerNegMoment_def]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono Real.pi_pos.le
    (slice_integrable_neg p v₂) (slice_integrable_neg p v₁) fun θ ↦ ?_) (by positivity)
  set s₁ := Real.sin (π * v₁); set s₂ := Real.sin (π * v₂)
  have hs₁_ge : 1 / 2 ≤ s₁ := by
    rw [show (1 / 2 : ℝ) = Real.sin (π * (1 / 6)) by
      rw [show π * (1 / 6 : ℝ) = π / 6 by ring, Real.sin_pi_div_six]]
    exact sin_monoOn_pi ⟨by norm_num, by norm_num⟩ ⟨by linarith [hv₁.1], hv₁.2⟩ hv₁.1
  have hs₁₂ := sin_monoOn_pi ⟨by linarith [hv₁.1], hv₁.2⟩ ⟨by linarith [hv₂.1], hv₂.2⟩ hv
  have hle := slice_val_le hs₁₂ (by linarith [Real.neg_one_le_cos θ, hs₁_ge, hs₁₂])
  rw [cos_two_pi_eq v₁, cos_two_pi_eq v₂]
  change (if 2 * s₂ * Real.cos θ - (1 - 2 * s₂ ^ 2) < 0 then
      (-(2 * s₂ * Real.cos θ - (1 - 2 * s₂ ^ 2))) ^ p else 0) ≤
    if 2 * s₁ * Real.cos θ - (1 - 2 * s₁ ^ 2) < 0 then
      (-(2 * s₁ * Real.cos θ - (1 - 2 * s₁ ^ 2))) ^ p else 0
  split_ifs with h2 h1 h1
  · exact pow_le_pow_left₀ (neg_nonneg.2 h2.le) (by linarith) p
  · exact absurd (lt_of_le_of_lt hle h2) h1
  · exact pow_nonneg (neg_nonneg.2 h1.le) p
  · exact le_rfl

/-- `innerPosMoment p` is interval integrable on `[0, 1 / 2]`. -/
theorem intervalIntegrable_innerPosMoment (p : ℕ) :
    IntervalIntegrable (innerPosMoment p) volume 0 (1 / 2) :=
  ((Set.uIcc_of_le (by norm_num) : Set.uIcc (0 : ℝ) (1 / 2) = Set.Icc 0 (1 / 2)) ▸
    innerPosMoment_monoOn p).intervalIntegrable

/-- `innerNegMoment p` is interval integrable on `[1 / 6, 1 / 2]`. -/
theorem intervalIntegrable_innerNegMoment (p : ℕ) :
    IntervalIntegrable (innerNegMoment p) volume (1 / 6) (1 / 2) :=
  ((Set.uIcc_of_le (by norm_num) : Set.uIcc (1 / 6 : ℝ) (1 / 2) = Set.Icc (1 / 6) (1 / 2)) ▸
    innerNegMoment_antiOn p).intervalIntegrable

end ReductionAndMonotonicity

end Papers.arxiv_2208_14880
