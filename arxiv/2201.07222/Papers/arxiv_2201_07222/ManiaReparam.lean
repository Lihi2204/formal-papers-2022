module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.ManiaExamples

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Constructive Speed Reparametrization and Energy Blowup in Manià's Example

This module formalizes Section 5, Example 5.2 (`\label{ex:maniabisbis}`) of Carlo Mariconda,
*Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals with state
constraints* (`arXiv:2201.07222v1`), proved under standard Lean axioms.

When Manià's integrand `(z³ - s)² v⁶` is factored into the autonomous velocity Lagrangian
`Λ(s, z, v) = v⁶` (`maniaVelLag`) and the state-time weight `Ψ(s, z) = (z³ - s)²` (`maniaStatePsi`),
neither `inf Ψ(s, y(s)) > 0` nor `Λ(s, y(s), y'(s)) ∈ L¹([0, 1])` holds along the singular curve
`y(s) = s^{1/3}` (`maniaCurve`). Following the constructive speed-truncation recipe of Step ix′ and
Step x′ of Theorem 3.2 produces a family of `ν`-Lipschitz trajectories `y_ν = maniaReparam ν` via
the explicit time-reparametrization `φ_ν = maniaPhi ν` and its restricted inverse
`ψ_ν = maniaPsiInv ν`. Although `y_ν → y` in `W^{1,1}([0, 1])`, the factored energy blows up as
`F(y_ν) ≥ 68 ν^{3/2} / (945 √3) → +∞`.

## Main declarations

* `Papers.«arxiv-2201.07222».maniaVelLag`, `Papers.«arxiv-2201.07222».maniaStatePsi`,
  `Papers.«arxiv-2201.07222».factoredEnergy_maniaVelLag_eq`,
  `Papers.«arxiv-2201.07222».not_integrableOn_maniaVelLag_maniaCurve`:
  the velocity/state factorization `Λ(s, z, v) = v⁶`, `Ψ(s, z) = (z³ - s)²`, equivalence of the
  two factored energies on `[0, 1]`, and non-integrability of `(y'(s))⁶ = s⁻⁴ / 729` on `[0, 1]`.
* `Papers.«arxiv-2201.07222».maniaTauZero`, `Papers.«arxiv-2201.07222».maniaPhi`,
  `Papers.«arxiv-2201.07222».maniaReparamSwitch`, `Papers.«arxiv-2201.07222».maniaReparamShift`,
  `Papers.«arxiv-2201.07222».maniaPsiInv`, `Papers.«arxiv-2201.07222».maniaReparam`:
  the speed-truncation threshold `τ₀(ν) = (1 / (3 ν))^{3/2}`, the constructive reparametrization
  map `φ_ν`, the transition time `s₀(ν) = 1 / (√3 ν^{3/2})`, the shift
  `c₀(ν) = 2 / (3 √3 ν^{3/2})`, the restricted inverse `ψ_ν`, and the resulting curves `y_ν`.
* `Papers.«arxiv-2201.07222».one_lt_maniaPhi_one`,
  `Papers.«arxiv-2201.07222».maniaPhi_maniaPsiInv`,
  `Papers.«arxiv-2201.07222».maniaReparam_eq_maniaCurve_maniaPsiInv`,
  `Papers.«arxiv-2201.07222».maniaReparam_one_lt_one`:
  `1 < φ_ν(1)`, the right-inverse identity `φ_ν(ψ_ν(s)) = s` on `[0, 1]`, the composition identity
  `y_ν(s) = y(ψ_ν(s))` on `[0, 1]`, and the terminal undershoot `y_ν(1) < 1` for `ν ≥ 2`.
* `Papers.«arxiv-2201.07222».lipschitzOnWith_maniaReparam`,
  `Papers.«arxiv-2201.07222».tendstoInW1pInterval_maniaReparam`,
  `Papers.«arxiv-2201.07222».factoredEnergy_maniaReparam_ge`,
  `Papers.«arxiv-2201.07222».factoredEnergy_maniaReparam_gt`,
  `Papers.«arxiv-2201.07222».tendsto_factoredEnergy_maniaReparam_atTop`:
  `ν`-Lipschitz regularity of `y_ν`, convergence `y_{k+2} → y` in `W^{1,1}([0, 1]; ℝ¹)`, the exact
  linear-phase energy bound `68 ν^{3/2} / (945 √3) ≤ F(y_ν)` (strict `<` for `ν ≥ 2`), and energy
  blowup `F(y_{k+2}) → +∞`.

## Formalization notes

* Example 5.2 (`Lavrentiev_1DIM_CONVEX2.tex:1567`) prints
  `F(y_ν) ≥ ∫₀¹ (y_ν³(s) - s)² (y_ν'(s))⁶ ds = 68 ν^{3/2} / (945 √3)`. The value
  `68 ν^{3/2} / (945 √3)` is the exact integral over the linear phase `[0, s₀(ν)]`, while for
  `ν ≥ 2` we have `s₀(ν) < 1` and strictly positive integrand on `(s₀(ν), 1)`, so
  `68 ν^{3/2} / (945 √3) < F(y_ν)` holds strictly (`factoredEnergy_maniaReparam_gt`).

## Source correspondence

* Section 5, Example 5.2 (`\label{ex:maniabisbis}`):
  `maniaVelLag`, `maniaStatePsi`, `factoredEnergy_maniaVelLag_eq`,
  `not_integrableOn_maniaVelLag_maniaCurve`, `maniaTauZero`, `maniaPhi`, `maniaPhi_zero`,
  `maniaPhi_tauZero`, `one_lt_maniaPhi_one`, `maniaReparamSwitch`, `maniaReparamShift`,
  `maniaPsiInv`, `maniaPhi_maniaPsiInv`, `maniaReparam`, `maniaReparam_zero`,
  `maniaReparam_eq_maniaCurve_maniaPsiInv`, `maniaReparam_one_lt_one`,
  `lipschitzOnWith_maniaReparam`, `tendstoInW1pInterval_maniaReparam`,
  `factoredEnergy_maniaReparam_ge`, `factoredEnergy_maniaReparam_gt`,
  `tendsto_factoredEnergy_maniaReparam_atTop`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section ConstructiveReparametrization

private def singleFin1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))

private lemma singleFin1CLM_apply (x : ℝ) :
    singleFin1CLM x = EuclideanSpace.single 0 x := by
  ext i
  fin_cases i
  simp [singleFin1CLM]

private def coordFin1CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 ↦ ℝ)

private lemma single_fin1_coord0 (x : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) x) 0 = x := by
  simp

private lemma ite_true {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ (h hp).elim

private lemma ite_false {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ (hp h).elim

private lemma norm_single_fin1 (x : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 1) x‖ = |x| := by
  simp

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hv : v = EuclideanSpace.single 0 (v 0) := by
    ext i
    fin_cases i
    simp
  conv_lhs => rw [hv]
  exact norm_single_fin1 (v 0)

private lemma deriv_coord0 (z : ℝ → EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    deriv (fun t ↦ z t 0) s = deriv z s 0 := by
  by_cases hz : DifferentiableAt ℝ z s
  · exact (coordFin1CLM.hasFDerivAt.comp_hasDerivAt s hz.hasDerivAt).deriv
  · have hu : ¬ DifferentiableAt ℝ (fun t ↦ z t 0) s := by
      intro h
      have heq : singleFin1CLM ∘ (fun t ↦ z t 0) = z := by
        ext t i
        fin_cases i
        simp [singleFin1CLM_apply]
      exact hz (heq ▸ singleFin1CLM.differentiableAt.comp s h)
    simp [deriv_zero_of_not_differentiableAt hz, deriv_zero_of_not_differentiableAt hu]

private lemma rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma pow_three_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

private lemma lipschitz_rpow_one_third_ge {a : ℝ} (ha : 0 < a) {x y : ℝ}
    (hx : a ≤ x) (hy : a ≤ y) :
    |x ^ (1 / 3 : ℝ) - y ^ (1 / 3 : ℝ)| ≤
      (1 / (3 * (a ^ (1 / 3 : ℝ)) ^ 2)) * |x - y| := by
  set c : ℝ := a ^ (1 / 3 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha _
  set u : ℝ := x ^ (1 / 3 : ℝ)
  set v : ℝ := y ^ (1 / 3 : ℝ)
  have hu_ge : c ≤ u := Real.rpow_le_rpow ha.le hx (by norm_num)
  have hv_ge : c ≤ v := Real.rpow_le_rpow ha.le hy (by norm_num)
  have hquad_ge : 3 * c ^ 2 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith
  have hquad_pos : 0 < u ^ 2 + u * v + v ^ 2 := by nlinarith [sq_pos_of_pos hc_pos]
  have hprod : |u - v| * (3 * c ^ 2) ≤ |x - y| := by
    calc
      |u - v| * (3 * c ^ 2)
        ≤ |u - v| * (u ^ 2 + u * v + v ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_ge (abs_nonneg _)
      _ = |(u - v) * (u ^ 2 + u * v + v ^ 2)| := by
          rw [abs_mul, abs_of_pos hquad_pos]
      _ = |u ^ 3 - v ^ 3| := by ring_nf
      _ = |x - y| := by
          rw [rpow_one_third_pow_three (ha.le.trans hx),
            rpow_one_third_pow_three (ha.le.trans hy)]
  have h3c2_pos : 0 < 3 * c ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h3c2_pos]
  exact hprod

private lemma rpow_three_halves {ν : ℝ} (hν : 0 < ν) :
    ν ^ (3 / 2 : ℝ) = ν * Real.sqrt ν := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hν, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-! ### 1. Velocity/State Factorization and Failure of Integrability -/

/-- Velocity factor `Λ(s, z, v) = (v 0)⁶` in the alternative factorization of Manià's integrand. -/
noncomputable def maniaVelLag
    (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((ω.2.2 0) ^ 6)

theorem maniaVelLag_def :
    maniaVelLag = fun ω ↦ ENNReal.ofReal ((ω.2.2 0) ^ 6) := by
  rfl

@[simp, grind =]
theorem maniaVelLag_apply (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    maniaVelLag ω = ENNReal.ofReal ((ω.2.2 0) ^ 6) := by
  rfl

/-- State-time weight `Ψ(s, z) = ((z 0)³ - s)²` in the alternative factorization of Manià's
integrand. -/
noncomputable def maniaStatePsi (p : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (((p.2 0) ^ 3 - p.1) ^ 2)

theorem maniaStatePsi_def :
    maniaStatePsi = fun p ↦ ENNReal.ofReal (((p.2 0) ^ 3 - p.1) ^ 2) := by
  rfl

@[simp, grind =]
theorem maniaStatePsi_apply (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    maniaStatePsi p = ENNReal.ofReal (((p.2 0) ^ 3 - p.1) ^ 2) := by
  rfl

/-- Equivalence of the two factored representations `(maniaVelLag, maniaStatePsi)` and
`(maniaLag, maniaPsi)` of Manià's functional on `[0, 1]`. -/
theorem factoredEnergy_maniaVelLag_eq (y : ℝ → EuclideanSpace ℝ (Fin 1)) :
    factoredEnergy 0 1 maniaVelLag maniaStatePsi y =
      factoredEnergy 0 1 maniaLag maniaPsi y := by
  simp only [factoredEnergy_apply, maniaVelLag_apply, maniaStatePsi_apply, maniaLag_apply,
    maniaPsi_apply, mul_one]
  refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Along `maniaCurve`, the autonomous velocity factor `(maniaVelLag (s, y s, y' s)).toReal =
(y'(s))⁶ = s⁻⁴ / 729` is not integrable on `[0, 1]`. -/
theorem not_integrableOn_maniaVelLag_maniaCurve :
    ¬ IntegrableOn (fun s ↦ (maniaVelLag (s, maniaCurve s, deriv maniaCurve s)).toReal)
        (Icc 0 1) volume := by
  intro hint
  set M : ℝ := ∫ s in Icc (0 : ℝ) 1,
    (maniaVelLag (s, maniaCurve s, deriv maniaCurve s)).toReal
  set δ : ℝ := min (1 / 2) ((2187 * (max 0 M + 1) + 1) ^ (-(1 / 3 : ℝ)))
  have hbase_ge : 1 ≤ 2187 * (max 0 M + 1) + 1 := by linarith [le_max_left 0 M]
  have hbase_pos : 0 < 2187 * (max 0 M + 1) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hbase_pos _)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_one : δ < 1 := by linarith
  have hle_M :
      (∫ s in Ioc δ 1, (maniaVelLag (s, maniaCurve s, deriv maniaCurve s)).toReal) ≤ M := by
    refine setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    have hsub : Ioc δ 1 ⊆ Icc 0 1 :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc hδ_pos.le le_rfl)
    exact Filter.Eventually.of_forall hsub
  have hval_Ioo :
      (∫ s in Ioc δ 1, (maniaVelLag (s, maniaCurve s, deriv maniaCurve s)).toReal) =
        (1 / 729 : ℝ) * ((δ ^ (-3 : ℝ) - 1) / 3) := by
    rw [integral_Ioc_eq_integral_Ioo]
    have hcongr :
        (∫ s in Ioo δ 1, (maniaVelLag (s, maniaCurve s, deriv maniaCurve s)).toReal) =
          ∫ s in Ioo δ 1, (1 / 729 : ℝ) * s ^ (-4 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := hδ_pos.trans hs.1
      rw [maniaVelLag_apply, deriv_maniaCurve_of_pos hs_pos, single_fin1_coord0,
        ENNReal.toReal_ofReal (by positivity), mul_pow,
        ← Real.rpow_natCast (s ^ (-(2 / 3 : ℝ))) 6, ← Real.rpow_mul hs_pos.le]
      norm_num
    have hnot_mem : (0 : ℝ) ∉ uIcc δ 1 := by
      rw [uIcc_of_le hδ_lt_one.le]
      exact fun h0 ↦ hδ_pos.not_ge h0.1
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_lt_one.le,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, hnot_mem⟩)]
    have hexp : (-4 : ℝ) + 1 = -3 := by norm_num
    rw [hexp, Real.one_rpow]
    ring
  rw [hval_Ioo] at hle_M
  have hδ_le_rpow : δ ≤ (2187 * (max 0 M + 1) + 1) ^ (-(1 / 3 : ℝ)) := min_le_right _ _
  have hδ_inv3 : 2187 * (max 0 M + 1) + 1 ≤ δ ^ (-3 : ℝ) := by
    have hmono := Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le_rpow (by norm_num : (-3 : ℝ) ≤ 0)
    rwa [← Real.rpow_mul hbase_pos.le, show (-(1 / 3 : ℝ)) * (-3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hmono
  linarith [le_max_right 0 M]

/-! ### 2. Explicit Speed-Truncation Reparametrization `φ_ν`, Inverse `ψ_ν`, and Curves `y_ν` -/

/-- Speed-truncation threshold `τ₀(ν) = (1 / (3 ν))^{3/2}` where `y'(τ) = ν` along `maniaCurve`. -/
noncomputable def maniaTauZero (ν : ℝ) : ℝ :=
  (1 / (3 * ν)) ^ (3 / 2 : ℝ)

theorem maniaTauZero_def :
    maniaTauZero = fun ν ↦ (1 / (3 * ν)) ^ (3 / 2 : ℝ) := by
  rfl

@[simp, grind =]
theorem maniaTauZero_apply (ν : ℝ) :
    maniaTauZero ν = (1 / (3 * ν)) ^ (3 / 2 : ℝ) := by
  rfl

/-- Constructive time-reparametrization `φ_ν` from Step ix′ of Theorem 3.2 applied to
`maniaCurve`, equal to `τ^{1/3} / ν` for `τ < τ₀(ν)` and `τ + τ₀(ν)^{1/3} / ν - τ₀(ν)` for
`τ ≥ τ₀(ν)`. -/
noncomputable def maniaPhi (ν τ : ℝ) : ℝ :=
  if τ < maniaTauZero ν then τ ^ (1 / 3 : ℝ) / ν
  else τ + (maniaTauZero ν) ^ (1 / 3 : ℝ) / ν - maniaTauZero ν

theorem maniaPhi_def :
    maniaPhi = fun ν τ ↦
      if τ < maniaTauZero ν then τ ^ (1 / 3 : ℝ) / ν
      else τ + (maniaTauZero ν) ^ (1 / 3 : ℝ) / ν - maniaTauZero ν := by
  rfl

@[simp, grind =]
theorem maniaPhi_apply (ν τ : ℝ) :
    maniaPhi ν τ =
      if τ < maniaTauZero ν then τ ^ (1 / 3 : ℝ) / ν
      else τ + (maniaTauZero ν) ^ (1 / 3 : ℝ) / ν - maniaTauZero ν := by
  rfl

/-- Transition time `s₀(ν) = 1 / (√3 ν^{3/2})` of the constructive speed reparametrization in
Manià's example. -/
noncomputable def maniaReparamSwitch (ν : ℝ) : ℝ :=
  1 / (Real.sqrt 3 * ν ^ (3 / 2 : ℝ))

theorem maniaReparamSwitch_def :
    maniaReparamSwitch = fun ν ↦ 1 / (Real.sqrt 3 * ν ^ (3 / 2 : ℝ)) := by
  rfl

@[simp, grind =]
theorem maniaReparamSwitch_apply (ν : ℝ) :
    maniaReparamSwitch ν = 1 / (Real.sqrt 3 * ν ^ (3 / 2 : ℝ)) := by
  rfl

/-- Time shift `c₀(ν) = 2 / (3 √3 ν^{3/2})` of the constructive speed reparametrization in Manià's
example. -/
noncomputable def maniaReparamShift (ν : ℝ) : ℝ :=
  2 / (3 * Real.sqrt 3 * ν ^ (3 / 2 : ℝ))

theorem maniaReparamShift_def :
    maniaReparamShift = fun ν ↦ 2 / (3 * Real.sqrt 3 * ν ^ (3 / 2 : ℝ)) := by
  rfl

@[simp, grind =]
theorem maniaReparamShift_apply (ν : ℝ) :
    maniaReparamShift ν = 2 / (3 * Real.sqrt 3 * ν ^ (3 / 2 : ℝ)) := by
  rfl

/-- Restricted inverse `ψ_ν` of `maniaPhi ν` on `[0, 1]`, equal to `(ν s)³` on `[0, s₀(ν))` and
`s - c₀(ν)` on `[s₀(ν), 1]`. -/
noncomputable def maniaPsiInv (ν s : ℝ) : ℝ :=
  if s < maniaReparamSwitch ν then (ν * s) ^ 3
  else s - maniaReparamShift ν

theorem maniaPsiInv_def :
    maniaPsiInv = fun ν s ↦
      if s < maniaReparamSwitch ν then (ν * s) ^ 3
      else s - maniaReparamShift ν := by
  rfl

@[simp, grind =]
theorem maniaPsiInv_apply (ν s : ℝ) :
    maniaPsiInv ν s =
      if s < maniaReparamSwitch ν then (ν * s) ^ 3
      else s - maniaReparamShift ν := by
  rfl

/-- Constructive `ν`-Lipschitz reparametrization `y_ν` on `[0, 1]`, linear with slope `ν` on
`(-∞, s₀(ν))` and equal to `(s - c₀(ν))^{1/3}` on `[s₀(ν), +∞)`. -/
noncomputable def maniaReparam (ν s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0
    (if s < maniaReparamSwitch ν then ν * s else (s - maniaReparamShift ν) ^ (1 / 3 : ℝ))

theorem maniaReparam_def :
    maniaReparam = fun ν s ↦ EuclideanSpace.single (0 : Fin 1)
      (if s < maniaReparamSwitch ν then ν * s else (s - maniaReparamShift ν) ^ (1 / 3 : ℝ)) := by
  rfl

@[simp, grind =]
theorem maniaReparam_apply (ν s : ℝ) :
    maniaReparam ν s = EuclideanSpace.single 0
      (if s < maniaReparamSwitch ν then ν * s else (s - maniaReparamShift ν) ^ (1 / 3 : ℝ)) := by
  rfl

private lemma maniaTauZero_pos {ν : ℝ} (hν : 0 < ν) : 0 < maniaTauZero ν := by
  rw [maniaTauZero_apply]
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma maniaReparamSwitch_pos {ν : ℝ} (hν : 0 < ν) : 0 < maniaReparamSwitch ν := by
  rw [maniaReparamSwitch_apply]
  exact div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos hν _))

private lemma maniaReparamShift_pos {ν : ℝ} (hν : 0 < ν) : 0 < maniaReparamShift ν := by
  rw [maniaReparamShift_apply]
  exact div_pos (by norm_num)
    (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
      (Real.rpow_pos_of_pos hν _))

private lemma maniaTauZero_eq {ν : ℝ} (hν : 0 < ν) :
    maniaTauZero ν = 1 / (3 * Real.sqrt 3 * ν ^ (3 / 2 : ℝ)) := by
  have h3ν : 0 ≤ 3 * ν := by positivity
  rw [maniaTauZero_apply, Real.div_rpow zero_le_one h3ν, Real.one_rpow,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hν.le, rpow_three_halves (by norm_num : (0 : ℝ) < 3),
    mul_assoc]

private lemma maniaTauZero_rpow_one_third_div {ν : ℝ} (hν : 0 < ν) :
    (maniaTauZero ν) ^ (1 / 3 : ℝ) / ν = maniaReparamSwitch ν := by
  have hbase : 0 ≤ 1 / (3 * ν) := by positivity
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtν_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  rw [maniaTauZero_apply, ← Real.rpow_mul hbase,
    show (3 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
    maniaReparamSwitch_apply, rpow_three_halves hν]
  field_simp [hν.ne', hsqrt3_pos.ne', hsqrtν_pos.ne']

private lemma maniaTauZero_offset_eq_shift {ν : ℝ} (hν : 0 < ν) :
    (maniaTauZero ν) ^ (1 / 3 : ℝ) / ν - maniaTauZero ν = maniaReparamShift ν := by
  have hden : 0 < Real.sqrt 3 * ν ^ (3 / 2 : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos hν _)
  rw [maniaTauZero_rpow_one_third_div hν, maniaTauZero_eq hν,
    maniaReparamSwitch_apply, maniaReparamShift_apply]
  field_simp [hden.ne']
  ring

private lemma maniaReparamSwitch_sub_shift {ν : ℝ} (hν : 0 < ν) :
    maniaReparamSwitch ν - maniaReparamShift ν = maniaTauZero ν := by
  linarith [maniaTauZero_rpow_one_third_div hν, maniaTauZero_offset_eq_shift hν]

private lemma maniaReparamSwitch_lt_one {ν : ℝ} (hν : 2 ≤ ν) : maniaReparamSwitch ν < 1 := by
  have hν_pos : 0 < ν := by linarith
  rw [maniaReparamSwitch_apply, rpow_three_halves hν_pos, div_lt_one
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos hν_pos (Real.sqrt_pos.mpr hν_pos)))]
  have hsqrt3 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have hsqrtν : 1 ≤ Real.sqrt ν := Real.one_le_sqrt.mpr (by linarith)
  have hν_sqrt : 2 ≤ ν * Real.sqrt ν := by nlinarith
  nlinarith

private lemma maniaReparam_match_at_switch {ν : ℝ} (hν : 0 < ν) :
    (maniaReparamSwitch ν - maniaReparamShift ν) ^ (1 / 3 : ℝ) =
      ν * maniaReparamSwitch ν := by
  rw [maniaReparamSwitch_sub_shift hν]
  exact ((div_eq_iff hν.ne').mp (maniaTauZero_rpow_one_third_div hν)).trans (mul_comm _ _)

/-- For `ν > 0`, the time-reparametrization satisfies the initial condition `φ_ν(0) = 0`. -/
theorem maniaPhi_zero {ν : ℝ} (hν : 0 < ν) : maniaPhi ν 0 = 0 := by
  rw [maniaPhi_apply, ite_true (maniaTauZero_pos hν), Real.zero_rpow (by norm_num), zero_div]

/-- At the threshold `τ₀(ν)`, `maniaPhi ν` equals the transition time `maniaReparamSwitch ν`. -/
theorem maniaPhi_tauZero {ν : ℝ} (hν : 0 < ν) :
    maniaPhi ν (maniaTauZero ν) = maniaReparamSwitch ν := by
  rw [maniaPhi_apply, ite_false (lt_irrefl _)]
  linarith [maniaTauZero_rpow_one_third_div hν]

/-- For `ν ≥ 2`, the terminal reparametrized time strictly exceeds `1`: `1 < maniaPhi ν 1`. -/
theorem one_lt_maniaPhi_one {ν : ℝ} (hν : 2 ≤ ν) : 1 < maniaPhi ν 1 := by
  have hν_pos : 0 < ν := by linarith
  have hc₀_pos : 0 < maniaReparamShift ν := maniaReparamShift_pos hν_pos
  have hτ_lt : maniaTauZero ν < 1 := by
    linarith [maniaReparamSwitch_sub_shift hν_pos, maniaReparamSwitch_lt_one hν]
  rw [maniaPhi_apply, ite_false hτ_lt.not_gt]
  linarith [maniaTauZero_offset_eq_shift hν_pos]

/-- On `[0, 1]` for `ν ≥ 2`, `maniaPsiInv ν` is a right inverse of `maniaPhi ν`:
`maniaPhi ν (maniaPsiInv ν s) = s`. -/
theorem maniaPhi_maniaPsiInv {ν s : ℝ} (hν : 2 ≤ ν) (hs : s ∈ Icc 0 1) :
    maniaPhi ν (maniaPsiInv ν s) = s := by
  have hν_pos : 0 < ν := by linarith
  by_cases hlt : s < maniaReparamSwitch ν
  · have hτ_cube : (ν * maniaReparamSwitch ν) ^ 3 = maniaTauZero ν := by
      have hr : (maniaTauZero ν) ^ (1 / 3 : ℝ) = ν * maniaReparamSwitch ν :=
        ((div_eq_iff hν_pos.ne').mp (maniaTauZero_rpow_one_third_div hν_pos)).trans (mul_comm _ _)
      rw [← hr, rpow_one_third_pow_three (maniaTauZero_pos hν_pos).le]
    have hpsi_lt : (ν * s) ^ 3 < maniaTauZero ν :=
      hτ_cube ▸ (Odd.strictMono_pow (by decide : Odd 3)) (mul_lt_mul_of_pos_left hlt hν_pos)
    rw [maniaPsiInv_apply, ite_true hlt, maniaPhi_apply, ite_true hpsi_lt,
      pow_three_rpow_one_third (mul_nonneg hν_pos.le hs.1), mul_div_cancel_left₀ s hν_pos.ne']
  · have hge : maniaReparamSwitch ν ≤ s := not_lt.mp hlt
    have hτ_le : maniaTauZero ν ≤ s - maniaReparamShift ν := by
      linarith [maniaReparamSwitch_sub_shift hν_pos]
    rw [maniaPsiInv_apply, ite_false hlt, maniaPhi_apply, ite_false (not_lt.mpr hτ_le)]
    linarith [maniaTauZero_offset_eq_shift hν_pos]

/-- For `ν > 0`, `maniaReparam ν` satisfies the initial condition `y_ν(0) = 0`. -/
theorem maniaReparam_zero {ν : ℝ} (hν : 0 < ν) : maniaReparam ν 0 = 0 := by
  ext i
  fin_cases i
  rw [maniaReparam_apply, ite_true (maniaReparamSwitch_pos hν), mul_zero]
  simp

/-- On `[0, 1]` for `ν ≥ 2`, `maniaReparam ν` is the composition `maniaCurve ∘ maniaPsiInv ν`
from Step x′ of Theorem 3.2. -/
theorem maniaReparam_eq_maniaCurve_maniaPsiInv {ν s : ℝ} (hν : 2 ≤ ν) (hs : s ∈ Icc 0 1) :
    maniaReparam ν s = maniaCurve (maniaPsiInv ν s) := by
  have hν_pos : 0 < ν := by linarith
  by_cases hlt : s < maniaReparamSwitch ν
  · have hnonneg : 0 ≤ (ν * s) ^ 3 := pow_nonneg (mul_nonneg hν_pos.le hs.1) 3
    rw [maniaReparam_apply, ite_true hlt, maniaPsiInv_apply, ite_true hlt,
      maniaCurve_apply, ite_true hnonneg, pow_three_rpow_one_third (mul_nonneg hν_pos.le hs.1)]
  · have hge : maniaReparamSwitch ν ≤ s := not_lt.mp hlt
    have hτ_pos : 0 < maniaTauZero ν := maniaTauZero_pos hν_pos
    have hsub_nonneg : 0 ≤ s - maniaReparamShift ν := by
      linarith [maniaReparamSwitch_sub_shift hν_pos]
    rw [maniaReparam_apply, ite_false hlt, maniaPsiInv_apply, ite_false hlt,
      maniaCurve_apply, ite_true hsub_nonneg]

/-- For `ν ≥ 2`, the terminal value of `maniaReparam ν` strictly undershoots `1`:
`maniaReparam ν 1 0 < 1`. -/
theorem maniaReparam_one_lt_one {ν : ℝ} (hν : 2 ≤ ν) : maniaReparam ν 1 0 < 1 := by
  have hν_pos : 0 < ν := by linarith
  have hs₀_lt : maniaReparamSwitch ν < 1 := maniaReparamSwitch_lt_one hν
  have hc₀_pos : 0 < maniaReparamShift ν := maniaReparamShift_pos hν_pos
  have hτ_pos : 0 < maniaTauZero ν := maniaTauZero_pos hν_pos
  have hsub_nonneg : 0 ≤ 1 - maniaReparamShift ν := by
    linarith [maniaReparamSwitch_sub_shift hν_pos]
  rw [maniaReparam_apply, ite_false hs₀_lt.not_gt, single_fin1_coord0]
  calc
    (1 - maniaReparamShift ν) ^ (1 / 3 : ℝ)
      < (1 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow hsub_nonneg (by linarith) (by norm_num)
    _ = 1 := Real.one_rpow _

/-! ### 3. Lipschitz Regularity, `W^{1,1}` Convergence, and Energy Blowup -/

/-- For `ν ≥ 2`, `maniaReparam ν` is `ν`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_maniaReparam {ν : ℝ} (hν : 2 ≤ ν) :
    LipschitzOnWith (Real.toNNReal ν) (maniaReparam ν) (Icc 0 1) := by
  have hν_pos : 0 < ν := by linarith
  set s₀ : ℝ := maniaReparamSwitch ν
  set c₀ : ℝ := maniaReparamShift ν
  let g : ℝ → ℝ := fun s ↦ if s < s₀ then ν * s else (s - c₀) ^ (1 / 3 : ℝ)
  have hg_s₀ : g s₀ = ν * s₀ := by
    dsimp [g]
    rw [ite_false (lt_irrefl s₀)]
    exact maniaReparam_match_at_switch hν_pos
  have hg_le : ∀ s : ℝ, s ≤ s₀ → g s = ν * s := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hlt
    · exact hg_s₀
    · dsimp [g]; rw [ite_true hlt]
  have hg_ge : ∀ s : ℝ, s₀ ≤ s → g s = (s - c₀) ^ (1 / 3 : ℝ) := by
    intro s hs
    dsimp [g]; rw [ite_false (not_lt.mpr hs)]
  have hbase_pos : 0 < s₀ - c₀ := by
    dsimp [s₀, c₀]
    rw [maniaReparamSwitch_sub_shift hν_pos]
    exact maniaTauZero_pos hν_pos
  have hlip_right : ∀ x y : ℝ, s₀ ≤ x → s₀ ≤ y → |g x - g y| ≤ ν * |x - y| := by
    intro x y hx hy
    rw [hg_ge x hx, hg_ge y hy]
    have hstep := lipschitz_rpow_one_third_ge hbase_pos
      (sub_le_sub_right hx c₀) (sub_le_sub_right hy c₀)
    have hconst : 1 / (3 * ((s₀ - c₀) ^ (1 / 3 : ℝ)) ^ 2) = ν := by
      dsimp [s₀, c₀]
      rw [maniaReparam_match_at_switch hν_pos]
      have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsqrtν_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν_pos
      have hlin : ν * maniaReparamSwitch ν = 1 / (Real.sqrt 3 * Real.sqrt ν) := by
        rw [maniaReparamSwitch_apply, rpow_three_halves hν_pos]
        field_simp [hν_pos.ne', hsqrt3_pos.ne', hsqrtν_pos.ne']
      rw [hlin, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt hν_pos.le]
      field_simp [hν_pos.ne']
    rw [hconst, sub_sub_sub_cancel_right] at hstep
    exact hstep
  have hlip_all : ∀ x y : ℝ, |g x - g y| ≤ ν * |x - y| := by
    have hord : ∀ x y : ℝ, x ≤ y → |g y - g x| ≤ ν * (y - x) := by
      intro x y hxy
      by_cases hy_le : y ≤ s₀
      · rw [hg_le x (hxy.trans hy_le), hg_le y hy_le, ← mul_sub, abs_mul,
          abs_of_pos hν_pos, abs_of_nonneg (sub_nonneg.mpr hxy)]
      · push Not at hy_le
        by_cases hx_ge : s₀ ≤ x
        · simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using hlip_right y x hy_le.le hx_ge
        · push Not at hx_ge
          calc
            |g y - g x| ≤ |g y - g s₀| + |g s₀ - g x| := abs_sub_le (g y) (g s₀) (g x)
            _ ≤ ν * |y - s₀| + ν * |s₀ - x| := by
              refine add_le_add (hlip_right y s₀ hy_le.le le_rfl) ?_
              rw [hg_s₀, hg_le x hx_ge.le, ← mul_sub, abs_mul, abs_of_pos hν_pos]
            _ = ν * (y - x) := by
              rw [abs_of_pos (sub_pos.mpr hy_le), abs_of_pos (sub_pos.mpr hx_ge)]
              ring
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hord x y hxy
    · simpa [abs_of_nonneg (sub_nonneg.mpr hyx)] using hord y x hyx
  refine LipschitzOnWith.of_dist_le' fun x _ y _ ↦ ?_
  rw [dist_eq_norm, maniaReparam_apply, maniaReparam_apply,
    ← singleFin1CLM_apply, ← singleFin1CLM_apply, ← singleFin1CLM.map_sub,
    singleFin1CLM_apply, norm_single_fin1, Real.dist_eq]
  exact hlip_all x y

/-- The constructive reparametrization sequence `k ↦ maniaReparam (k + 2)` converges to
`maniaCurve` in `W^{1,1}([0, 1]; ℝ¹)`. -/
theorem tendstoInW1pInterval_maniaReparam :
    TendstoInW1pInterval 1 0 1 (fun k : ℕ ↦ maniaReparam ((k : ℝ) + 2)) maniaCurve := by
  let νSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  have hν_ge : ∀ k, 2 ≤ νSeq k := fun k ↦ by dsimp [νSeq]; linarith
  have hν_pos_seq : ∀ k, 0 < νSeq k := fun k ↦ by linarith [hν_ge k]
  have hν_atTop : Tendsto νSeq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsqrt_atTop : Tendsto (fun k ↦ Real.sqrt (νSeq k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hν_atTop
  have hlin_tendsto : Tendsto (fun k ↦ νSeq k * maniaReparamSwitch (νSeq k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ νSeq k * maniaReparamSwitch (νSeq k)) =
        fun k ↦ 1 / (Real.sqrt 3 * Real.sqrt (νSeq k)) := by
      ext k
      have hpos : 0 < νSeq k := hν_pos_seq k
      rw [maniaReparamSwitch_apply, rpow_three_halves hpos]
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsν : 0 < Real.sqrt (νSeq k) := Real.sqrt_pos.mpr hpos
      field_simp [hpos.ne', hs3.ne', hsν.ne']
    rw [heq]
    exact tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num)) hsqrt_atTop)
  have hs₀_tendsto : Tendsto (fun k ↦ maniaReparamSwitch (νSeq k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (maniaReparamSwitch_pos (hν_pos_seq k)).le)
      (fun k ↦ ?_) hlin_tendsto
    have hs₀_nonneg : 0 ≤ maniaReparamSwitch (νSeq k) := (maniaReparamSwitch_pos (hν_pos_seq k)).le
    nlinarith [hν_ge k]
  have hs₀_rpow_tendsto :
      Tendsto (fun k ↦ (maniaReparamSwitch (νSeq k)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      hs₀_tendsto.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hc₀_tendsto : Tendsto (fun k ↦ maniaReparamShift (νSeq k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ maniaReparamShift (νSeq k)) =
        fun k ↦ (2 / 3 : ℝ) * maniaReparamSwitch (νSeq k) := by
      ext k
      simp only [maniaReparamShift_apply, maniaReparamSwitch_apply]
      ring
    rw [heq]
    simpa using hs₀_tendsto.const_mul (2 / 3 : ℝ)
  have hc₀_rpow_tendsto :
      Tendsto (fun k ↦ (maniaReparamShift (νSeq k)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      hc₀_tendsto.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hlip_seq : ∀ k, IsLipschitzCurveOn 0 1 (maniaReparam (νSeq k)) :=
    fun k ↦ isLipschitzCurveOn_iff.mpr ⟨_, lipschitzOnWith_maniaReparam (hν_ge k)⟩
  refine tendstoInW1pInterval_of_tendstoUniformlyOn_of_integral_rpow le_rfl zero_le_one
    (fun k ↦ ((hlip_seq k).memW1pInterval (p := 1) zero_le_one).continuousOn zero_le_one)
    (memW1pInterval_maniaCurve.continuousOn zero_le_one)
    (fun k ↦ (memW1pInterval_iff.mp ((hlip_seq k).memW1pInterval (p := 1) zero_le_one)).2)
    (memW1pInterval_iff.mp memW1pInterval_maniaCurve).2
    ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hmax_tendsto : Tendsto (fun k ↦ max
        (νSeq k * maniaReparamSwitch (νSeq k) + (maniaReparamSwitch (νSeq k)) ^ (1 / 3 : ℝ))
        ((maniaReparamShift (νSeq k)) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (hlin_tendsto.add hs₀_rpow_tendsto).max hc₀_rpow_tendsto
    filter_upwards [hmax_tendsto.eventually (gt_mem_nhds hε)] with k hk s hs
    set ν : ℝ := νSeq k
    have hν2 : 2 ≤ ν := hν_ge k
    have hν_pos : 0 < ν := hν_pos_seq k
    set s₀ : ℝ := maniaReparamSwitch ν
    set c₀ : ℝ := maniaReparamShift ν
    rw [dist_comm, dist_eq_norm, maniaReparam_apply, maniaCurve_apply, ite_true hs.1,
      ← singleFin1CLM_apply, ← singleFin1CLM_apply, ← singleFin1CLM.map_sub,
      singleFin1CLM_apply, norm_single_fin1]
    refine (?_ : _ ≤ max (ν * s₀ + s₀ ^ (1 / 3 : ℝ)) (c₀ ^ (1 / 3 : ℝ))).trans_lt hk
    by_cases hlt : s < s₀
    · rw [ite_true hlt]
      refine (le_max_left _ _).trans' ?_
      calc
        |ν * s - s ^ (1 / 3 : ℝ)|
          ≤ |ν * s| + |s ^ (1 / 3 : ℝ)| := abs_sub _ _
        _ = ν * s + s ^ (1 / 3 : ℝ) := by
            rw [abs_of_nonneg (mul_nonneg hν_pos.le hs.1),
              abs_of_nonneg (Real.rpow_nonneg hs.1 _)]
        _ ≤ ν * s₀ + s₀ ^ (1 / 3 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hlt.le hν_pos.le)
              (Real.rpow_le_rpow hs.1 hlt.le (by norm_num))
    · rw [ite_false hlt]
      push Not at hlt
      refine (le_max_right _ _).trans' ?_
      have hc₀_pos : 0 < c₀ := maniaReparamShift_pos hν_pos
      have hτ_pos : 0 < maniaTauZero ν := maniaTauZero_pos hν_pos
      have hsub_pos : 0 < s - c₀ := by
        linarith [maniaReparamSwitch_sub_shift hν_pos]
      set u : ℝ := s ^ (1 / 3 : ℝ)
      set v : ℝ := (s - c₀) ^ (1 / 3 : ℝ)
      have hv_nonneg : 0 ≤ v := Real.rpow_nonneg hsub_pos.le _
      have hv_le_u : v ≤ u := Real.rpow_le_rpow hsub_pos.le (by linarith) (by norm_num)
      have hcube_diff : (u - v) ^ 3 ≤ c₀ := by
        have hid : u ^ 3 - v ^ 3 - (u - v) ^ 3 = 3 * u * v * (u - v) := by ring
        have hge : 0 ≤ 3 * u * v * (u - v) := by
          have hu_nonneg : 0 ≤ u := hv_nonneg.trans hv_le_u
          have huv : 0 ≤ u - v := sub_nonneg.mpr hv_le_u
          positivity
        have hu3 : u ^ 3 = s := rpow_one_third_pow_three hs.1
        have hv3 : v ^ 3 = s - c₀ := rpow_one_third_pow_three hsub_pos.le
        linarith
      have hrpow := Real.rpow_le_rpow (pow_nonneg (sub_nonneg.mpr hv_le_u) 3) hcube_diff
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [pow_three_rpow_one_third (sub_nonneg.mpr hv_le_u)] at hrpow
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv_le_u)]
      exact hrpow
  · have hub_tendsto : Tendsto (fun k ↦
        (νSeq k * maniaReparamSwitch (νSeq k) + (maniaReparamSwitch (νSeq k)) ^ (1 / 3 : ℝ)) +
          (((1 - maniaReparamShift (νSeq k)) ^ (1 / 3 : ℝ) -
              νSeq k * maniaReparamSwitch (νSeq k)) -
            (1 - (maniaReparamSwitch (νSeq k)) ^ (1 / 3 : ℝ)))) atTop (𝓝 0) := by
      have h1_sub : Tendsto (fun k ↦ (1 - maniaReparamShift (νSeq k)) ^ (1 / 3 : ℝ))
          atTop (𝓝 1) := by
        have hsub : Tendsto (fun k ↦ 1 - maniaReparamShift (νSeq k)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hc₀_tendsto
        simpa using hsub.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
      have hright : Tendsto (fun k ↦
          ((1 - maniaReparamShift (νSeq k)) ^ (1 / 3 : ℝ) -
              νSeq k * maniaReparamSwitch (νSeq k)) -
            (1 - (maniaReparamSwitch (νSeq k)) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa using (h1_sub.sub hlin_tendsto).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hs₀_rpow_tendsto)
      simpa using (hlin_tendsto.add hs₀_rpow_tendsto).add hright
    refine squeeze_zero
      (fun k ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity)
      (fun k ↦ ?_) hub_tendsto
    set ν : ℝ := νSeq k
    have hν2 : 2 ≤ ν := hν_ge k
    have hν_pos : 0 < ν := hν_pos_seq k
    set s₀ : ℝ := maniaReparamSwitch ν
    set c₀ : ℝ := maniaReparamShift ν
    have hs₀_pos : 0 < s₀ := maniaReparamSwitch_pos hν_pos
    have hs₀_lt : s₀ < 1 := maniaReparamSwitch_lt_one hν2
    simp_rw [Real.rpow_one]
    have hcount : ({0, s₀, 1} : Set ℝ).Countable := by simp
    have hae_split : (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo 0 s₀ ∪ Ioo s₀ 1) := by
      have hsub : Ioo 0 s₀ ∪ Ioo s₀ 1 ⊆ Icc 0 1 :=
        union_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀_lt.le))
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs₀_pos.le le_rfl))
      have hdiff_sub : Icc 0 1 \ (Ioo 0 s₀ ∪ Ioo s₀ 1) ⊆ {0, s₀, 1} := by
        intro s hs
        rcases hs with ⟨⟨hs0, hs1⟩, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases hs0.eq_or_lt with rfl | hs0_pos
        · left; rfl
        · rcases lt_trichotomy s s₀ with hlt | rfl | hgt
          · exact ((hnot.1.resolve_left hs0_pos.not_ge).not_gt hlt).elim
          · right; left; rfl
          · rcases hs1.eq_or_lt with rfl | hs1_lt
            · right; right; rfl
            · exact ((hnot.2.resolve_left hgt.not_ge).not_gt hs1_lt).elim
      exact ae_eq_set.mpr ⟨measure_mono_null hdiff_sub (hcount.measure_zero volume),
        by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
    have hint_diff : IntegrableOn (fun s ↦ ‖deriv (maniaReparam ν) s - deriv maniaCurve s‖)
        (Icc 0 1) volume :=
      ((((hlip_seq k).memW1pInterval (p := 1) zero_le_one).integrableOn_deriv le_rfl
        zero_le_one).sub (memW1pInterval_maniaCurve.integrableOn_deriv le_rfl zero_le_one)).norm
    have hdisj : Disjoint (Ioo 0 s₀) (Ioo s₀ 1) :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs1.2.not_gt hs2.1
    rw [setIntegral_congr_set hae_split,
      setIntegral_union hdisj measurableSet_Ioo
        (hint_diff.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀_lt.le)))
        (hint_diff.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs₀_pos.le le_rfl)))]
    refine add_le_add ?_ ?_
    · have hint_sum : IntegrableOn (fun s ↦ ν + (1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)))
          (Ioo 0 s₀) volume := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀_pos.le]
        exact intervalIntegrable_const.add
          ((intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))).const_mul _)
      have hle_left :
          (∫ s in Ioo 0 s₀, ‖deriv (maniaReparam ν) s - deriv maniaCurve s‖) ≤
            ∫ s in Ioo 0 s₀, (ν + (1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) := by
        refine setIntegral_mono_on
          (hint_diff.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀_lt.le)))
          hint_sum measurableSet_Ioo fun s hs ↦ ?_
        have hlin_deriv : HasDerivAt (maniaReparam ν) (EuclideanSpace.single 0 ν) s := by
          have hlin : HasDerivAt (fun r : ℝ ↦ ν * r) ν s :=
            ((hasDerivAt_id s).const_mul ν).congr_deriv (by ring)
          rw [← singleFin1CLM_apply]
          refine (singleFin1CLM.hasFDerivAt.comp_hasDerivAt s hlin).congr_of_eventuallyEq ?_
          filter_upwards [Iio_mem_nhds hs.2] with r hr
          rw [maniaReparam_apply, ite_true (mem_Iio.mp hr : r < maniaReparamSwitch ν),
            Function.comp_apply, singleFin1CLM_apply]
        calc
          ‖deriv (maniaReparam ν) s - deriv maniaCurve s‖
            ≤ ‖deriv (maniaReparam ν) s‖ + ‖deriv maniaCurve s‖ := norm_sub_le _ _
          _ = ν + (1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)) := by
              rw [hlin_deriv.deriv, deriv_maniaCurve_of_pos hs.1, norm_single_fin1,
                norm_single_fin1, abs_of_pos hν_pos,
                abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hs.1 _))]
      refine hle_left.trans_eq ?_
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs₀_pos.le,
        intervalIntegral.integral_add intervalIntegrable_const
          ((intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))).const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ)))]
      have hexp : -(2 / 3 : ℝ) + 1 = 1 / 3 := by ring
      rw [hexp, Real.zero_rpow (by norm_num)]
      ring
    · have hs₀_sub_pos : 0 < s₀ - c₀ := by
        dsimp [s₀, c₀]
        rw [maniaReparamSwitch_sub_shift hν_pos]
        exact maniaTauZero_pos hν_pos
      have hc₀_pos : 0 < c₀ := maniaReparamShift_pos hν_pos
      have hcongr_right :
          (∫ s in Ioo s₀ 1, ‖deriv (maniaReparam ν) s - deriv maniaCurve s‖) =
            ∫ s in Ioo s₀ 1,
              (deriv (fun t ↦ maniaReparam ν t 0) s - deriv (fun t ↦ maniaCurve t 0) s) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [deriv_coord0, deriv_coord0, norm_fin1_eq_abs, PiLp.sub_apply]
        have hs_sub_pos : 0 < s - c₀ := by linarith [hs.1]
        have hrep_deriv : HasDerivAt (maniaReparam ν)
            (EuclideanSpace.single 0 ((1 / 3 : ℝ) * (s - c₀) ^ (-(2 / 3 : ℝ)))) s := by
          have hexp : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by ring
          have hid : HasDerivAt (fun r : ℝ ↦ r - c₀) 1 s := (hasDerivAt_id' s).sub_const c₀
          have hsh : HasDerivAt (fun r : ℝ ↦ (r - c₀) ^ (1 / 3 : ℝ))
              ((1 / 3 : ℝ) * (s - c₀) ^ (-(2 / 3 : ℝ))) s :=
            (hid.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hs_sub_pos.ne')).congr_deriv
              (by rw [hexp, one_mul])
          rw [← singleFin1CLM_apply]
          refine (singleFin1CLM.hasFDerivAt.comp_hasDerivAt s hsh).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hs.1] with r hr
          rw [maniaReparam_apply,
            ite_false (not_lt.mpr (mem_Ioi.mp hr).le : ¬ r < maniaReparamSwitch ν),
            Function.comp_apply, singleFin1CLM_apply]
        have hge : deriv maniaCurve s 0 ≤ deriv (maniaReparam ν) s 0 := by
          rw [hrep_deriv.deriv, deriv_maniaCurve_of_pos (hs₀_pos.trans hs.1),
            single_fin1_coord0, single_fin1_coord0]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hs_sub_pos (by linarith) (by norm_num)) (by positivity)
        exact abs_of_nonneg (sub_nonneg.mpr hge)
      have hac1 : AbsolutelyContinuousOnInterval (fun t ↦ maniaReparam ν t 0) s₀ 1 := by
        have hlip1 : LipschitzOnWith (Real.toNNReal ν) (fun t ↦ maniaReparam ν t 0)
            (uIcc s₀ 1) := by
          rw [uIcc_of_le hs₀_lt.le]
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
          have hd := (lipschitzOnWith_maniaReparam hν2).dist_le_mul
            x ⟨hs₀_pos.le.trans hx.1, hx.2⟩ y ⟨hs₀_pos.le.trans hy.1, hy.2⟩
          rwa [dist_eq_norm, norm_fin1_eq_abs, PiLp.sub_apply, ← Real.dist_eq] at hd
        exact hlip1.absolutelyContinuousOnInterval
      have hac2 : AbsolutelyContinuousOnInterval (fun t ↦ maniaCurve t 0) s₀ 1 := by
        have hlip2 : LipschitzOnWith (Real.toNNReal (1 / (3 * (s₀ ^ (1 / 3 : ℝ)) ^ 2)))
            (fun t ↦ maniaCurve t 0) (uIcc s₀ 1) := by
          rw [uIcc_of_le hs₀_lt.le]
          refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
          rw [Real.dist_eq, Real.dist_eq, maniaCurve_apply, maniaCurve_apply,
            ite_true (hs₀_pos.le.trans hx.1), ite_true (hs₀_pos.le.trans hy.1),
            single_fin1_coord0, single_fin1_coord0]
          exact lipschitz_rpow_one_third_ge hs₀_pos hx.1 hy.1
        exact hlip2.absolutelyContinuousOnInterval
      rw [hcongr_right, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs₀_lt.le,
        intervalIntegral.integral_sub hac1.intervalIntegrable_deriv_of_finiteDimensional
          hac2.intervalIntegrable_deriv_of_finiteDimensional,
        hac1.integral_deriv_eq_sub_of_finiteDimensional,
        hac2.integral_deriv_eq_sub_of_finiteDimensional]
      have hv1 : maniaReparam ν 1 0 = (1 - c₀) ^ (1 / 3 : ℝ) := by
        rw [maniaReparam_apply, ite_false (hs₀_lt.not_gt : ¬ 1 < maniaReparamSwitch ν),
          single_fin1_coord0]
      have hvs₀ : maniaReparam ν s₀ 0 = ν * s₀ := by
        rw [maniaReparam_apply, ite_false (lt_irrefl (maniaReparamSwitch ν)), single_fin1_coord0]
        exact maniaReparam_match_at_switch hν_pos
      have hm1 : maniaCurve 1 0 = 1 := by simp
      have hms₀ : maniaCurve s₀ 0 = s₀ ^ (1 / 3 : ℝ) := by
        rw [maniaCurve_apply, ite_true hs₀_pos.le, single_fin1_coord0]
      rw [hv1, hvs₀, hm1, hms₀]

private lemma lintegral_maniaReparam_left {ν : ℝ} (hν : 0 < ν) :
    (∫⁻ s in Ioo 0 (maniaReparamSwitch ν),
      maniaLag (s, maniaReparam ν s, deriv (maniaReparam ν) s) *
        maniaPsi (s, maniaReparam ν s)) =
      ENNReal.ofReal (68 * ν ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3)) := by
  set s₀ : ℝ := maniaReparamSwitch ν
  have hs₀_pos : 0 < s₀ := maniaReparamSwitch_pos hν
  let P : ℝ → ℝ := fun s ↦ ν ^ 6 * (ν ^ 6 * s ^ 7 / 7 - 2 * ν ^ 3 * s ^ 5 / 5 + s ^ 3 / 3)
  let q : ℝ → ℝ := fun s ↦ ((ν * s) ^ 3 - s) ^ 2 * ν ^ 6
  have hP_deriv : ∀ s : ℝ, HasDerivAt P (q s) s := by
    intro s
    have hd7 : HasDerivAt (fun r : ℝ ↦ ν ^ 6 * r ^ 7 / 7) (ν ^ 6 * (7 * s ^ 6) / 7) s :=
      (((hasDerivAt_pow 7 s).const_mul (ν ^ 6)).div_const 7).congr_deriv (by ring)
    have hd5 : HasDerivAt (fun r : ℝ ↦ 2 * ν ^ 3 * r ^ 5 / 5)
        (2 * ν ^ 3 * (5 * s ^ 4) / 5) s :=
      (((hasDerivAt_pow 5 s).const_mul (2 * ν ^ 3)).div_const 5).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3) (3 * s ^ 2 / 3) s :=
      ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by ring)
    exact (((hd7.sub hd5).add hd3).const_mul (ν ^ 6)).congr_deriv (by dsimp [q]; ring)
  have hq_cont : Continuous q :=
    ((((continuous_const.mul continuous_id).pow 3).sub continuous_id).pow 2).mul continuous_const
  have hq_int_val : ∫ s in (0 : ℝ)..s₀, q s = 68 * ν ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP_deriv s)
      (hq_cont.intervalIntegrable 0 s₀)]
    have hP0 : P 0 = 0 := by simp [P]
    rw [hP0, sub_zero]
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hrpow_pos : 0 < ν ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hν _
    have hrpow_sq : (ν ^ (3 / 2 : ℝ)) ^ 2 = ν ^ 3 := by
      rw [← Real.rpow_natCast (ν ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hν.le,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hs₀_sq : ν ^ 3 * s₀ ^ 2 = 1 / 3 := by
      dsimp [s₀]
      rw [maniaReparamSwitch_apply]
      field_simp [hsqrt3_pos.ne', hrpow_pos.ne']
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hrpow_sq]
      ring
    have hν6_s₀3 : ν ^ 6 * s₀ ^ 3 = ν ^ (3 / 2 : ℝ) / (3 * Real.sqrt 3) := by
      have h1 : ν ^ 6 * s₀ ^ 3 = (ν ^ 3 * s₀ ^ 2) * (ν ^ 3 * s₀) := by ring
      rw [h1, hs₀_sq]
      dsimp [s₀]
      rw [maniaReparamSwitch_apply, ← hrpow_sq]
      field_simp [hsqrt3_pos.ne', hrpow_pos.ne']
    calc
      P s₀ = (ν ^ 6 * s₀ ^ 3) *
          ((ν ^ 3 * s₀ ^ 2) ^ 2 / 7 - 2 * (ν ^ 3 * s₀ ^ 2) / 5 + 1 / 3) := by
        dsimp [P]; ring
      _ = (ν ^ (3 / 2 : ℝ) / (3 * Real.sqrt 3)) * (68 / 315) := by
        rw [hν6_s₀3, hs₀_sq]
        norm_num
      _ = 68 * ν ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3) := by ring
  have hq_integrableOn : IntegrableOn q (Ioo 0 s₀) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀_pos.le).mp
      (hq_cont.intervalIntegrable 0 s₀)).mono_set Ioo_subset_Ioc_self
  symm
  calc
    ENNReal.ofReal (68 * ν ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3))
      = ENNReal.ofReal (∫ s in (0 : ℝ)..s₀, q s) := by rw [hq_int_val]
    _ = ENNReal.ofReal (∫ s in Ioo 0 s₀, q s) := by
        rw [intervalIntegral.integral_of_le hs₀_pos.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫⁻ s in Ioo 0 s₀, ENNReal.ofReal (q s) :=
        ofReal_integral_eq_lintegral_ofReal hq_integrableOn
          (Filter.Eventually.of_forall fun s ↦ by dsimp [q]; positivity)
    _ = ∫⁻ s in Ioo 0 s₀,
          maniaLag (s, maniaReparam ν s, deriv (maniaReparam ν) s) *
            maniaPsi (s, maniaReparam ν s) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hlin_deriv : HasDerivAt (maniaReparam ν) (EuclideanSpace.single 0 ν) s := by
          have hlin : HasDerivAt (fun r : ℝ ↦ ν * r) ν s :=
            ((hasDerivAt_id s).const_mul ν).congr_deriv (by ring)
          rw [← singleFin1CLM_apply]
          refine (singleFin1CLM.hasFDerivAt.comp_hasDerivAt s hlin).congr_of_eventuallyEq ?_
          filter_upwards [Iio_mem_nhds hs.2] with r hr
          rw [maniaReparam_apply, ite_true (mem_Iio.mp hr : r < maniaReparamSwitch ν),
            Function.comp_apply, singleFin1CLM_apply]
        have hc0 : maniaReparam ν s 0 = ν * s := by
          rw [maniaReparam_apply, ite_true (hs.2 : s < maniaReparamSwitch ν), single_fin1_coord0]
        rw [hlin_deriv.deriv, maniaLag_apply, maniaPsi_apply, mul_one, hc0, single_fin1_coord0]

/-- Exact `O(ν^{3/2})` energy lower bound `68 ν^{3/2} / (945 √3) ≤ F(maniaReparam ν)` for every
`ν ≥ 2`, obtained by integrating over the initial linear segment `[0, s₀(ν)]`. -/
theorem factoredEnergy_maniaReparam_ge {ν : ℝ} (hν : 2 ≤ ν) :
    ENNReal.ofReal (68 * ν ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3)) ≤
      factoredEnergy 0 1 maniaLag maniaPsi (maniaReparam ν) := by
  have hν_pos : 0 < ν := by linarith
  have hs₀_lt : maniaReparamSwitch ν < 1 := maniaReparamSwitch_lt_one hν
  rw [← lintegral_maniaReparam_left hν_pos, factoredEnergy_apply]
  exact lintegral_mono_set
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀_lt.le))

/-- Strict energy inequality `68 ν^{3/2} / (945 √3) < F(maniaReparam ν)` for every `ν ≥ 2`:
the constant `68 ν^{3/2} / (945 √3)` equals the integral on `[0, s₀(ν)]`, while `s₀(ν) < 1` and
the remaining interval `(s₀(ν), 1)` contributes a strictly positive integral. -/
theorem factoredEnergy_maniaReparam_gt {ν : ℝ} (hν : 2 ≤ ν) :
    ENNReal.ofReal (68 * ν ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3)) <
      factoredEnergy 0 1 maniaLag maniaPsi (maniaReparam ν) := by
  have hν_pos : 0 < ν := by linarith
  set s₀ : ℝ := maniaReparamSwitch ν
  set c₀ : ℝ := maniaReparamShift ν
  have hs₀_pos : 0 < s₀ := maniaReparamSwitch_pos hν_pos
  have hs₀_lt : s₀ < 1 := maniaReparamSwitch_lt_one hν
  have hc₀_pos : 0 < c₀ := maniaReparamShift_pos hν_pos
  have hτ_pos : 0 < maniaTauZero ν := maniaTauZero_pos hν_pos
  let f : ℝ → ℝ≥0∞ := fun s ↦
    maniaLag (s, maniaReparam ν s, deriv (maniaReparam ν) s) * maniaPsi (s, maniaReparam ν s)
  have hsplit : (∫⁻ s in Ioo 0 s₀, f s) + (∫⁻ s in Ioo s₀ 1, f s) ≤
      factoredEnergy 0 1 maniaLag maniaPsi (maniaReparam ν) := by
    have hdisj : Disjoint (Ioo 0 s₀) (Ioo s₀ 1) :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs1.2.not_gt hs2.1
    have hsub : Ioo 0 s₀ ∪ Ioo s₀ 1 ⊆ Icc 0 1 :=
      union_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀_lt.le))
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs₀_pos.le le_rfl))
    rw [← lintegral_union measurableSet_Ioo hdisj, factoredEnergy_apply]
    exact lintegral_mono_set hsub
  have hpos_right : 0 < ∫⁻ s in Ioo s₀ 1, f s := by
    let ε : ℝ := c₀ ^ 2 / 729
    have hε_pos : 0 < ε := by positivity
    have hconst_pos : 0 < ∫⁻ _ in Ioo s₀ 1, ENNReal.ofReal ε := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hε_pos.le]
      exact ENNReal.ofReal_pos.mpr (mul_pos hε_pos (sub_pos.mpr hs₀_lt))
    refine hconst_pos.trans_le (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_)
    have hs_sub_pos : 0 < s - c₀ := by
      linarith [hs.1, maniaReparamSwitch_sub_shift hν_pos]
    have hs_sub_lt_one : s - c₀ < 1 := by linarith [hs.2]
    have hrep_deriv : HasDerivAt (maniaReparam ν)
        (EuclideanSpace.single 0 ((1 / 3 : ℝ) * (s - c₀) ^ (-(2 / 3 : ℝ)))) s := by
      have hexp : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by ring
      have hid : HasDerivAt (fun r : ℝ ↦ r - c₀) 1 s := (hasDerivAt_id' s).sub_const c₀
      have hsh : HasDerivAt (fun r : ℝ ↦ (r - c₀) ^ (1 / 3 : ℝ))
          ((1 / 3 : ℝ) * (s - c₀) ^ (-(2 / 3 : ℝ))) s :=
        (hid.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hs_sub_pos.ne')).congr_deriv
          (by rw [hexp, one_mul])
      rw [← singleFin1CLM_apply]
      refine (singleFin1CLM.hasFDerivAt.comp_hasDerivAt s hsh).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      rw [maniaReparam_apply,
        ite_false (not_lt.mpr (mem_Ioi.mp hr).le : ¬ r < maniaReparamSwitch ν),
        Function.comp_apply, singleFin1CLM_apply]
    have hc0 : maniaReparam ν s 0 = (s - c₀) ^ (1 / 3 : ℝ) := by
      rw [maniaReparam_apply, ite_false hs.1.not_gt, single_fin1_coord0]
    have hcube : (maniaReparam ν s 0) ^ 3 - s = -c₀ := by
      rw [hc0, rpow_one_third_pow_three hs_sub_pos.le]
      ring
    have hrpow_ge : 1 ≤ (s - c₀) ^ (-(2 / 3 : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_nonpos hs_sub_pos hs_sub_lt_one.le
        (by norm_num : (-(2 / 3 : ℝ)) ≤ 0)
    have hpow6_ge : (1 / 729 : ℝ) ≤ ((1 / 3 : ℝ) * (s - c₀) ^ (-(2 / 3 : ℝ))) ^ 6 := by
      have h13 : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * (s - c₀) ^ (-(2 / 3 : ℝ)) := by nlinarith
      calc
        (1 / 729 : ℝ) = (1 / 3 : ℝ) ^ 6 := by norm_num
        _ ≤ ((1 / 3 : ℝ) * (s - c₀) ^ (-(2 / 3 : ℝ))) ^ 6 := by
            gcongr
    dsimp [f]
    rw [hrep_deriv.deriv, maniaLag_apply, maniaPsi_apply, mul_one, hcube, single_fin1_coord0]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : ε = (-c₀) ^ 2 * (1 / 729 : ℝ) := by dsimp [ε]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hpow6_ge (sq_nonneg _)
  calc
    ENNReal.ofReal (68 * ν ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3))
      = ∫⁻ s in Ioo 0 s₀, f s := (lintegral_maniaReparam_left hν_pos).symm
    _ < (∫⁻ s in Ioo 0 s₀, f s) + (∫⁻ s in Ioo s₀ 1, f s) := by
        refine ENNReal.lt_add_right ?_ hpos_right.ne'
        rw [lintegral_maniaReparam_left hν_pos]
        exact ENNReal.ofReal_ne_top
    _ ≤ factoredEnergy 0 1 maniaLag maniaPsi (maniaReparam ν) := hsplit

/-- Energy blowup `F(maniaReparam (k + 2)) → +∞` as `k → ∞`, demonstrating failure of energy
convergence along the constructive `W^{1,1}`-approximating sequence when `Λ(s, y, y') ∉ L¹`. -/
theorem tendsto_factoredEnergy_maniaReparam_atTop :
    Tendsto (fun k : ℕ ↦ factoredEnergy 0 1 maniaLag maniaPsi (maniaReparam ((k : ℝ) + 2)))
      atTop (𝓝 ⊤) := by
  have hreal_atTop : Tendsto
      (fun k : ℕ ↦ 68 * ((k : ℝ) + 2) ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3)) atTop atTop := by
    have hν : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hrpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ (3 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hν
    have hconst_pos : 0 < (68 : ℝ) / (945 * Real.sqrt 3) :=
      div_pos (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    have heq : (fun k : ℕ ↦ 68 * ((k : ℝ) + 2) ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3)) =
        fun k : ℕ ↦ ((68 : ℝ) / (945 * Real.sqrt 3)) * ((k : ℝ) + 2) ^ (3 / 2 : ℝ) := by
      ext k; ring
    rw [heq]
    exact Tendsto.const_mul_atTop hconst_pos hrpow
  have henn_top : Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (68 * ((k : ℝ) + 2) ^ (3 / 2 : ℝ) / (945 * Real.sqrt 3)))
      atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp hreal_atTop
  rw [ENNReal.tendsto_nhds_top_iff_nnreal] at henn_top ⊢
  intro x
  filter_upwards [henn_top x] with k hk
  exact hk.trans_le (factoredEnergy_maniaReparam_ge (by linarith))

end ConstructiveReparametrization

end Papers.arxiv_2201_07222
