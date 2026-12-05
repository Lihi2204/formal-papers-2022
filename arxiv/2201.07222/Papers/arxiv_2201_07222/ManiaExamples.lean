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

public import Papers.arxiv_2201_07222.DistanceAndGrowth

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Manià's Variational Problem, Sharpness of Condition (S), and Truncation Avoidance

This module formalizes Manià's classical variational example (Section 2.4, Example 2.3), the
necessity of the time-regularity Condition (S) omitted from the printed headers of Theorem 3.2,
Corollary 3.6, and Corollary 3.9, and right-endpoint avoidance of the Lavrentiev phenomenon by
singular truncation in Carlo Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non
autonomous functionals with state constraints* (`arXiv:2201.07222v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».maniaLag`, `Papers.«arxiv-2201.07222».maniaPsi`,
  `Papers.«arxiv-2201.07222».maniaCurve`, `Papers.«arxiv-2201.07222».memW1pInterval_maniaCurve`,
  `Papers.«arxiv-2201.07222».factoredEnergy_maniaCurve`,
  `Papers.«arxiv-2201.07222».not_isLipschitzCurveOn_maniaCurve`:
  Manià's integrand `Λ(s, z, v) = (z³ - s)² v⁶` with `Ψ ≡ 1`, the singular curve `y(s) = s^{1/3}`
  in `W^{1,1}([0, 1]) \ Lip([0, 1])`, and its zero energy.
* `Papers.«arxiv-2201.07222».mania_energy_ge_of_lipschitz`,
  `Papers.«arxiv-2201.07222».not_noLavrentievPhenomenon_mania_twoEndpoint`,
  `Papers.«arxiv-2201.07222».not_noLavrentievGapAt_mania_twoEndpoint`,
  `Papers.«arxiv-2201.07222».not_hasConditionSOn_maniaLag`,
  `Papers.«arxiv-2201.07222».exists_counterexample_omitted_conditionS`:
  strictly positive energy lower bound on two-endpoint Lipschitz trajectories, occurrence of the
  Lavrentiev gap and phenomenon for the two-endpoint problem, failure of Condition (S), and the
  counterexample to the printed headers of Theorem 3.2, Corollary 3.6, and Corollary 3.9 when
  Condition (S) is omitted.
* `Papers.«arxiv-2201.07222».maniaTruncSeq`,
  `Papers.«arxiv-2201.07222».noLavrentievGapAt_mania_rightEndpoint`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_mania_rightEndpoint`:
  truncation approximations `y_h(s) = max(1 / (h + 1), s)^{1/3}` and avoidance of the Lavrentiev
  gap and phenomenon for the terminal-endpoint problem.

## Source correspondence

* Section 2.4, Example 2.3 (`\label{ex:Mania1}`, `\eqref{tag:P01}`):
  `maniaLag`, `maniaPsi`, `maniaCurve`, `hasDerivAt_maniaCurve_of_pos`, `deriv_maniaCurve_of_pos`,
  `memW1pInterval_maniaCurve`, `factoredEnergy_maniaCurve`, `not_isLipschitzCurveOn_maniaCurve`,
  `mania_energy_ge_of_lipschitz`, `not_noLavrentievPhenomenon_mania_twoEndpoint`,
  `not_noLavrentievGapAt_mania_twoEndpoint`, `maniaTruncSeq`,
  `noLavrentievGapAt_mania_rightEndpoint`, `noLavrentievPhenomenon_mania_rightEndpoint`.
* Sections 3.1–3.2 (`\label{thm:Lav2}`, Remark 3.5, `\label{coro:Lav3}`, `\label{coro:Lav3real}`):
  `isFactoredLagrangianOn_mania`, `hasStructurePropsOn_maniaLag`, `hasConditionDOn_maniaLag`,
  `not_hasConditionSOn_maniaLag`, `exists_counterexample_omitted_conditionS`.

## Formalization notes

In Section 3.1 (`\label{thm:Lav2}`) and Section 3.2 (`\label{coro:Lav3}`, `\label{coro:Lav3real}`),
Condition (S) (`HasConditionSOn`) is omitted from the printed theorem headers, although Remark 3.5
and Step xvi of the proof of Theorem 3.2 explicitly rely on Condition (S). Setting `Λ = maniaLag`,
`Ψ = maniaPsi ≡ 1`, `y = maniaCurve`, and `d = euclidDistLike` on `[0, 1]` satisfies every printed
hypothesis of Theorem 3.2 (both claims), Corollary 3.6 (Claims 1–2), and Corollary 3.9, yet fails
`HasConditionSOn 1 0 1 maniaLag` and exhibits a strict Lavrentiev gap and phenomenon on the
two-endpoint class (`exists_counterexample_omitted_conditionS`).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Manià's Variational Problem and Singular Minimizer -/

section ManiaSetup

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

private lemma mul_pow_five_le_pow_six_add (c x : ℝ) :
    6 * c ^ 5 * x ≤ x ^ 6 + 5 * c ^ 6 := by
  have hsq : 0 ≤ (x - c) ^ 2 * ((x ^ 2 + c * x) ^ 2 + 2 * (c * x + c ^ 2) ^ 2 + 3 * c ^ 4) := by
    positivity
  linarith [show x ^ 6 + 5 * c ^ 6 - 6 * c ^ 5 * x =
      (x - c) ^ 2 * ((x ^ 2 + c * x) ^ 2 + 2 * (c * x + c ^ 2) ^ 2 + 3 * c ^ 4) by ring]

/-- The Lagrangian factor `Λ(s, z, v) = ((z 0)³ - s)² (v 0)⁶` of Manià's variational functional
on `[0, 1]`, valued in `ℝ≥0∞`. -/
noncomputable def maniaLag
    (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (((ω.2.1 0) ^ 3 - ω.1) ^ 2 * (ω.2.2 0) ^ 6)

theorem maniaLag_def :
    maniaLag = fun ω ↦ ENNReal.ofReal (((ω.2.1 0) ^ 3 - ω.1) ^ 2 * (ω.2.2 0) ^ 6) := by
  rfl

@[simp, grind =]
theorem maniaLag_apply (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    maniaLag ω = ENNReal.ofReal (((ω.2.1 0) ^ 3 - ω.1) ^ 2 * (ω.2.2 0) ^ 6) := by
  rfl

/-- The constant unit weight `Ψ(s, z) = 1` paired with `maniaLag`. -/
def maniaPsi (_ : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ := 1

theorem maniaPsi_def : maniaPsi = fun _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem maniaPsi_apply (p : ℝ × EuclideanSpace ℝ (Fin 1)) : maniaPsi p = 1 := by
  rfl

/-- Manià's singular trajectory `y(s) = s^{1/3}` for `s ≥ 0` (extended by `0` for `s < 0`). -/
noncomputable def maniaCurve (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (if 0 ≤ s then s ^ (1 / 3 : ℝ) else 0)

theorem maniaCurve_def :
    maniaCurve = fun s ↦ EuclideanSpace.single 0 (if 0 ≤ s then s ^ (1 / 3 : ℝ) else 0) := by
  rfl

@[simp, grind =]
theorem maniaCurve_apply (s : ℝ) :
    maniaCurve s = EuclideanSpace.single 0 (if 0 ≤ s then s ^ (1 / 3 : ℝ) else 0) := by
  rfl

/-- `maniaCurve` vanishes at the initial endpoint `s = 0`. -/
theorem maniaCurve_zero : maniaCurve 0 = 0 := by
  ext i
  fin_cases i
  simp

/-- `maniaCurve` takes the value `1` (in coordinate `0`) at the terminal endpoint `s = 1`. -/
theorem maniaCurve_one : maniaCurve 1 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  simp

/-- For `s > 0`, `maniaCurve` has derivative `(1 / 3) s^{-2/3}` in coordinate `0`. -/
theorem hasDerivAt_maniaCurve_of_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt maniaCurve (EuclideanSpace.single 0 ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)))) s := by
  have hexp : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by ring
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) s := by
    rw [← hexp]
    exact Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hs.ne')
  rw [← singleFin1CLM_apply]
  refine (singleFin1CLM.hasFDerivAt.comp_hasDerivAt s hpow).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr
  simp [maniaCurve_apply, singleFin1CLM_apply, hr.le]

/-- For `s > 0`, the derivative of `maniaCurve` at `s` is `(1 / 3) s^{-2/3}` in coordinate `0`. -/
theorem deriv_maniaCurve_of_pos {s : ℝ} (hs : 0 < s) :
    deriv maniaCurve s = EuclideanSpace.single 0 ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) :=
  (hasDerivAt_maniaCurve_of_pos hs).deriv

/-- `maniaCurve` belongs to `W^{1,1}([0, 1]; ℝ¹)`. -/
theorem memW1pInterval_maniaCurve : MemW1pInterval 1 0 1 maniaCurve := by
  let f' : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun s ↦ singleFin1CLM ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)))
  have hcont_real : ContinuousOn (fun s : ℝ ↦ if 0 ≤ s then s ^ (1 / 3 : ℝ) else 0) (Icc 0 1) := by
    refine (Continuous.continuousOn
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3))).congr ?_
    intro s hs
    simp [hs.1]
  have hcont : ContinuousOn maniaCurve (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (singleFin1CLM.continuous.comp_continuousOn hcont_real).congr fun s _ ↦ ?_
    simp [maniaCurve_apply, singleFin1CLM_apply]
  have hint_real : IntervalIntegrable (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)))
      volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))).const_mul _
  have hint : IntervalIntegrable f' volume 0 1 := by
    rw [intervalIntegrable_iff] at hint_real ⊢
    exact singleFin1CLM.integrable_comp hint_real
  have hac : AbsolutelyContinuousOnInterval maniaCurve 0 1 :=
    hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      (fun s hs ↦ by
        dsimp [f']
        rw [singleFin1CLM_apply]
        exact hasDerivAt_maniaCurve_of_pos (by simpa using hs.1.1))
      hint
  rw [memW1pInterval_iff, ENNReal.ofReal_one, memLp_one_iff_integrable]
  refine ⟨hac, ?_⟩
  have hint_Ioc : IntegrableOn f' (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
  have hint_Ioo : IntegrableOn f' (Ioo 0 1) volume :=
    hint_Ioc.mono_set Ioo_subset_Ioc_self
  have hint_deriv_Ioo : IntegrableOn (deriv maniaCurve) (Ioo 0 1) volume := by
    refine hint_Ioo.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    simp [f', singleFin1CLM_apply, deriv_maniaCurve_of_pos hs.1]
  rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc] at hint_deriv_Ioo

/-- `maniaCurve` has zero factored energy on `[0, 1]`. -/
theorem factoredEnergy_maniaCurve :
    factoredEnergy 0 1 maniaLag maniaPsi maniaCurve = 0 := by
  rw [factoredEnergy_apply]
  refine (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_).trans lintegral_zero
  have hc0 : maniaCurve s 0 = s ^ (1 / 3 : ℝ) := by simp [maniaCurve_apply, hs.1]
  rw [maniaLag_apply, maniaPsi_apply, hc0, rpow_one_third_pow_three hs.1]
  simp

/-- `maniaCurve` is not Lipschitz on `[0, 1]`. -/
theorem not_isLipschitzCurveOn_maniaCurve : ¬ IsLipschitzCurveOn 0 1 maniaCurve := by
  rw [isLipschitzCurveOn_iff]
  rintro ⟨K, hK⟩
  set M : ℝ := (K : ℝ) + 1
  have hM_ge : 1 ≤ M := by
    dsimp [M]
    linarith [NNReal.coe_nonneg K]
  have h2M_pos : 0 < 2 * M := by positivity
  set s : ℝ := (2 * M)⁻¹ ^ 3
  have hs_nonneg : 0 ≤ s := by positivity
  have hs_le_one : s ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr h2M_pos.le) (inv_le_one_of_one_le₀ (by linarith))
  have hdist := hK.dist_le_mul s ⟨hs_nonneg, hs_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
  have hval : maniaCurve s = EuclideanSpace.single 0 (2 * M)⁻¹ := by
    rw [maniaCurve_apply]
    simp only [hs_nonneg, ↓reduceIte, s]
    rw [pow_three_rpow_one_third (inv_nonneg.mpr h2M_pos.le)]
  rw [hval, maniaCurve_zero, dist_zero_right, norm_single_fin1,
    abs_of_pos (inv_pos.mpr h2M_pos), Real.dist_eq, sub_zero, abs_of_nonneg hs_nonneg] at hdist
  have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ (2 * M) ^ 3)
  have hleft : (2 * M) ^ 3 * (2 * M)⁻¹ = 4 * M ^ 2 := by
    field_simp [h2M_pos.ne']
    ring
  have hright : (2 * M) ^ 3 * ((K : ℝ) * s) = (K : ℝ) := by
    dsimp [s]
    field_simp [h2M_pos.ne']
  rw [hleft, hright] at hmul
  dsimp [M] at hmul
  nlinarith [NNReal.coe_nonneg K]

end ManiaSetup

/-! ### 2. Two-Endpoint Lavrentiev Phenomenon and Sharpness of Condition (S) -/

section LavrentievGapAndConditionS

/-- Uniform strictly positive energy lower bound on every Lipschitz trajectory on `[0, 1]`
connecting `0` to `1`: `1 / 93312 ≤ F(z)`. -/
theorem mania_energy_ge_of_lipschitz {z : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hz : IsLipschitzCurveOn 0 1 z) (hz0 : z 0 = 0) (hz1 : z 1 = EuclideanSpace.single 0 1) :
    ENNReal.ofReal (1 / 93312) ≤ factoredEnergy 0 1 maniaLag maniaPsi z := by
  obtain ⟨K, hK⟩ := isLipschitzCurveOn_iff.mp hz
  let u : ℝ → ℝ := fun s ↦ z s 0
  have hu0 : u 0 = 0 := by simp [u, hz0]
  have hu1 : u 1 = 1 := by simp [u, hz1]
  have hu_lip : LipschitzOnWith K u (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      have hd := hK.dist_le_mul x hx y hy
      rwa [dist_eq_norm, norm_fin1_eq_abs, PiLp.sub_apply, ← Real.dist_eq] at hd
  have hu_bound : ∀ s ∈ Icc (0 : ℝ) 1, |u s| ≤ (K : ℝ) * s := by
    intro s hs
    have hd := hu_lip.dist_le_mul s hs 0 ⟨le_rfl, zero_le_one⟩
    simpa [Real.dist_eq, hu0, abs_of_nonneg hs.1] using hd
  have hK_ge_one : 1 ≤ (K : ℝ) := by
    have h1 := hu_bound 1 ⟨zero_le_one, le_rfl⟩
    simpa [hu1] using h1
  set δ : ℝ := 1 / (2 * (K : ℝ) ^ 3)
  have hK3_ge_one : 1 ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK_ge_one
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu_cube_lt_on_Ioc : ∀ s ∈ Ioc (0 : ℝ) δ, (u s) ^ 3 < s / 2 := by
    intro s hs
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans (by linarith)⟩
    have hus_le : u s ≤ (K : ℝ) * s := (le_abs_self (u s)).trans (hu_bound s hs_Icc)
    have hcube_le : (u s) ^ 3 ≤ ((K : ℝ) * s) ^ 3 :=
      (Odd.strictMono_pow (by decide : Odd 3)).monotone hus_le
    have hKδ : (K : ℝ) ^ 3 * δ = 1 / 2 := by
      dsimp [δ]
      field_simp [(by positivity : (K : ℝ) ≠ 0)]
    have hs_sq_le : (K : ℝ) ^ 3 * s ^ 2 ≤ 1 / 4 := by
      calc
        (K : ℝ) ^ 3 * s ^ 2 ≤ (K : ℝ) ^ 3 * (δ * (1 / 2)) := by
          gcongr
          nlinarith [hs.1, hs.2, hδ_le_half]
        _ = ((K : ℝ) ^ 3 * δ) * (1 / 2) := by ring
        _ = 1 / 4 := by rw [hKδ]; norm_num
    have hKs3 : ((K : ℝ) * s) ^ 3 ≤ s / 4 := by
      calc
        ((K : ℝ) * s) ^ 3 = s * ((K : ℝ) ^ 3 * s ^ 2) := by ring
        _ ≤ s * (1 / 4) := mul_le_mul_of_nonneg_left hs_sq_le hs.1.le
        _ = s / 4 := by ring
    linarith [hs.1]
  let A : Set ℝ := {s ∈ Icc δ 1 | s / 2 ≤ (u s) ^ 3}
  have h1_mem_A : (1 : ℝ) ∈ A := ⟨⟨by linarith, le_rfl⟩, by simp [hu1]; norm_num⟩
  have hA_bdd : BddBelow A := ⟨δ, fun s hs ↦ hs.1.1⟩
  have hu_cont : ContinuousOn u (Icc δ 1) :=
    hu_lip.continuousOn.mono (Icc_subset_Icc hδ_pos.le le_rfl)
  have hA_closed : IsClosed A := by
    have hcont_diff : ContinuousOn (fun s : ℝ ↦ s / 2 - (u s) ^ 3) (Icc δ 1) :=
      (continuousOn_id.div_const 2).sub (hu_cont.pow 3)
    have heq : A = (fun s : ℝ ↦ s / 2 - (u s) ^ 3) ⁻¹' Iic 0 ∩ Icc δ 1 := by
      ext s
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos, and_comm]
    rw [heq, inter_comm]
    exact hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set b : ℝ := sInf A
  have hb_mem : b ∈ A := hA_closed.csInf_mem ⟨1, h1_mem_A⟩ hA_bdd
  have hb_ge_δ : δ ≤ b := hb_mem.1.1
  have hb_le_one : b ≤ 1 := hb_mem.1.2
  have hb_gt_δ : δ < b := by
    refine lt_of_le_of_ne hb_ge_δ fun h_eq ↦ ?_
    have hlt := hu_cube_lt_on_Ioc δ ⟨hδ_pos, le_rfl⟩
    rw [h_eq] at hlt
    exact hlt.not_ge hb_mem.2
  have hb_pos : 0 < b := hδ_pos.trans hb_gt_δ
  have hub_eq : (u b) ^ 3 = b / 2 := by
    refine le_antisymm ?_ hb_mem.2
    by_contra! hgt
    have hcont_at : ContinuousWithinAt (fun s : ℝ ↦ (u s) ^ 3 - s / 2) (Icc δ 1) b :=
      ((hu_cont.pow 3).sub (continuousOn_id.div_const 2)) b hb_mem.1
    have hpos_val : 0 < (u b) ^ 3 - b / 2 := sub_pos.mpr hgt
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.continuousWithinAt_iff.mp hcont_at ((u b) ^ 3 - b / 2) hpos_val
    set s' : ℝ := max δ (b - r / 2)
    have hs'_Icc : s' ∈ Icc δ 1 := ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
    have hs'_lt_b : s' < b := max_lt hb_gt_δ (by linarith)
    have hs'_dist : dist s' b < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt_b)]
      have hge : b - r / 2 ≤ s' := le_max_right _ _
      linarith
    have hdist_val := hr_ball hs'_Icc hs'_dist
    rw [Real.dist_eq] at hdist_val
    have hs'_mem : s' ∈ A := ⟨hs'_Icc, by linarith [(abs_lt.mp hdist_val).1]⟩
    exact hs'_lt_b.not_ge (csInf_le hA_bdd hs'_mem)
  have hu_lt_on_Ioo : ∀ s ∈ Ioo 0 b, (u s) ^ 3 < s / 2 := by
    intro s hs
    by_cases hsδ : s ≤ δ
    · exact hu_cube_lt_on_Ioc s ⟨hs.1, hsδ⟩
    · push Not at hsδ
      by_contra! hge
      have hsA : s ∈ A := ⟨⟨hsδ.le, hs.2.le.trans hb_le_one⟩, hge⟩
      exact hs.2.not_ge (csInf_le hA_bdd hsA)
  have hlag_factor_ge : ∀ s ∈ Icc (b / 2) b, b ^ 2 / 16 ≤ ((u s) ^ 3 - s) ^ 2 := by
    intro s hs
    have hcube_le : (u s) ^ 3 ≤ s / 2 := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact hub_eq.le
      · exact (hu_lt_on_Ioo s ⟨by linarith [hs.1], hlt⟩).le
    have hdiff_ge : b / 4 ≤ s - (u s) ^ 3 := by linarith [hs.1]
    nlinarith [hb_pos]
  have hub_pos : 0 < u b := by
    by_contra! hnonpos
    have hcube_nonpos : (u b) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) hnonpos
    linarith
  set w : ℝ := max 0 (u (b / 2))
  have hw_nonneg : 0 ≤ w := le_max_left _ _
  have hw_cube_le : w ^ 3 ≤ b / 4 := by
    dsimp [w]
    rcases le_total (u (b / 2)) 0 with hle | hge
    · rw [max_eq_left hle]
      linarith [hb_pos]
    · rw [max_eq_right hge]
      have hlt := hu_lt_on_Ioo (b / 2) ⟨by positivity, by linarith⟩
      linarith
  have hw_le_ub : w ≤ u b := by
    by_contra! hlt
    have hcube_lt : (u b) ^ 3 < w ^ 3 := Odd.strictMono_pow (by decide : Odd 3) hlt
    linarith
  have hquarter_le : b / 4 ≤ (u b - u (b / 2)) * (3 * (u b) ^ 2) := by
    calc
      b / 4 = b / 2 - b / 4 := by ring
      _ ≤ (u b) ^ 3 - w ^ 3 := by linarith
      _ = (u b - w) * ((u b) ^ 2 + u b * w + w ^ 2) := by ring
      _ ≤ (u b - w) * (3 * (u b) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hw_le_ub)
        nlinarith
      _ ≤ (u b - u (b / 2)) * (3 * (u b) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 (u (b / 2))]) (by positivity)
  have hinc_nonneg : 0 ≤ u b - u (b / 2) := by
    linarith [hw_le_ub, le_max_right 0 (u (b / 2))]
  have hinc_six_ge : b ^ 2 / 186624 ≤ (u b - u (b / 2)) ^ 6 := by
    have hcube_ineq : (b / 4) ^ 3 ≤ ((u b - u (b / 2)) * (3 * (u b) ^ 2)) ^ 3 :=
      (Odd.strictMono_pow (by decide : Odd 3)).monotone hquarter_le
    have hrhs_eq :
        ((u b - u (b / 2)) * (3 * (u b) ^ 2)) ^ 3 =
          27 * ((u b) ^ 3) ^ 2 * (u b - u (b / 2)) ^ 3 := by ring
    rw [hrhs_eq, hub_eq] at hcube_ineq
    have hpow3_ge : b / 432 ≤ (u b - u (b / 2)) ^ 3 := by
      have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
      have hscaled : b ^ 2 * (b / 432) ≤ b ^ 2 * (u b - u (b / 2)) ^ 3 := by linarith
      exact le_of_mul_le_mul_left hscaled hb2_pos
    have hsq_ineq : (b / 432) ^ 2 ≤ ((u b - u (b / 2)) ^ 3) ^ 2 := by
      nlinarith [hb_pos]
    linarith [show ((u b - u (b / 2)) ^ 3) ^ 2 = (u b - u (b / 2)) ^ 6 by ring,
      show (b / 432) ^ 2 = b ^ 2 / 186624 by ring]
  have hsub_Icc : Icc (b / 2) b ⊆ Icc 0 1 := Icc_subset_Icc (by positivity) hb_le_one
  have hu_ac : AbsolutelyContinuousOnInterval u (b / 2) b := by
    have hlip_sub : LipschitzOnWith K u (uIcc (b / 2) b) := by
      rw [uIcc_of_le (by linarith : b / 2 ≤ b)]
      exact hu_lip.mono hsub_Icc
    exact hlip_sub.absolutelyContinuousOnInterval
  have hftc : ∫ s in (b / 2)..b, deriv u s = u b - u (b / 2) :=
    hu_ac.integral_deriv_eq_sub_of_finiteDimensional
  have hderiv_bdd : ∀ᵐ s ∂volume.restrict (Ioc (b / 2) b), ‖deriv u s‖ ≤ (K : ℝ) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans_le hb_le_one⟩
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs01.1 hs01.2) hu_lip
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Ioc (b / 2) b)) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt measure_Ioc_lt_top⟩
  have hint_deriv : IntervalIntegrable (deriv u) volume (b / 2) b :=
    hu_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hint_pow6 : IntervalIntegrable (fun s ↦ (deriv u s) ^ 6) volume (b / 2) b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Integrable.of_bound ((aestronglyMeasurable_deriv u _).pow 6) ((K : ℝ) ^ 6) ?_
    filter_upwards [hderiv_bdd] with s hs
    rw [Real.norm_eq_abs] at hs
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 6
  set c : ℝ := (u b - u (b / 2)) / (b / 2)
  have hjensen : (u b - u (b / 2)) ^ 6 ≤ (b / 2) ^ 5 * ∫ s in (b / 2)..b, (deriv u s) ^ 6 := by
    have hpt : ∀ s, 6 * c ^ 5 * deriv u s ≤ (deriv u s) ^ 6 + 5 * c ^ 6 :=
      fun s ↦ mul_pow_five_le_pow_six_add c (deriv u s)
    have hint_lhs : IntervalIntegrable (fun s ↦ 6 * c ^ 5 * deriv u s) volume (b / 2) b :=
      hint_deriv.const_mul _
    have hint_rhs : IntervalIntegrable (fun s ↦ (deriv u s) ^ 6 + 5 * c ^ 6) volume (b / 2) b :=
      hint_pow6.add intervalIntegrable_const
    have hint_le := intervalIntegral.integral_mono_on (by linarith : b / 2 ≤ b)
      hint_lhs hint_rhs fun s _ ↦ hpt s
    rw [intervalIntegral.integral_const_mul, hftc,
      intervalIntegral.integral_add hint_pow6 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hlen : b - b / 2 = b / 2 := by ring
    have hcL : u b - u (b / 2) = c * (b / 2) := by
      dsimp [c]
      field_simp [hb_pos.ne']
    rw [hlen, hcL] at hint_le
    have hc6 : c ^ 6 * (b / 2) ≤ ∫ s in (b / 2)..b, (deriv u s) ^ 6 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hc6 (by positivity : 0 ≤ (b / 2) ^ 5)
    calc
      (u b - u (b / 2)) ^ 6 = (b / 2) ^ 5 * (c ^ 6 * (b / 2)) := by rw [hcL]; ring
      _ ≤ (b / 2) ^ 5 * ∫ s in (b / 2)..b, (deriv u s) ^ 6 := hmul
  have hint_scaled :
      1 / 93312 ≤ ∫ s in (b / 2)..b, (b ^ 2 / 16) * (deriv u s) ^ 6 := by
    rw [intervalIntegral.integral_const_mul]
    have hpos_L5 : 0 < (b / 2) ^ 5 := by positivity
    have hdiv_ge : (b ^ 2 / 186624) / (b / 2) ^ 5 ≤ ∫ s in (b / 2)..b, (deriv u s) ^ 6 := by
      rw [div_le_iff₀ hpos_L5]
      linarith
    calc
      (1 : ℝ) / 93312 ≤ 1 / (93312 * b) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      _ = (b ^ 2 / 16) * ((b ^ 2 / 186624) / (b / 2) ^ 5) := by
        field_simp [hb_pos.ne']
        ring
      _ ≤ (b ^ 2 / 16) * ∫ s in (b / 2)..b, (deriv u s) ^ 6 :=
        mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
  have hint_on_Ioc : IntegrableOn (fun s ↦ (b ^ 2 / 16) * (deriv u s) ^ 6) (Ioc (b / 2) b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hint_pow6.const_mul _)
  calc
    ENNReal.ofReal (1 / 93312)
      ≤ ENNReal.ofReal (∫ s in (b / 2)..b, (b ^ 2 / 16) * (deriv u s) ^ 6) :=
        ENNReal.ofReal_le_ofReal hint_scaled
    _ = ENNReal.ofReal (∫ s in Ioc (b / 2) b, (b ^ 2 / 16) * (deriv u s) ^ 6) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
    _ = ∫⁻ s in Ioc (b / 2) b, ENNReal.ofReal ((b ^ 2 / 16) * (deriv u s) ^ 6) :=
        ofReal_integral_eq_lintegral_ofReal hint_on_Ioc
          (Filter.Eventually.of_forall fun s ↦ by positivity)
    _ ≤ ∫⁻ s in Ioc (b / 2) b, maniaLag (s, z s, deriv z s) * maniaPsi (s, z s) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        simp only [maniaLag_apply, maniaPsi_apply, mul_one, ← deriv_coord0 z s]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hlag_factor_ge s ⟨hs.1.le, hs.2⟩) (by positivity))
    _ ≤ factoredEnergy 0 1 maniaLag maniaPsi z := by
        rw [factoredEnergy_apply]
        exact lintegral_mono_set (Ioc_subset_Icc_self.trans hsub_Icc)

/-- Occurrence of the Lavrentiev phenomenon in Manià's two-endpoint problem on `[0, 1]`. -/
theorem not_noLavrentievPhenomenon_mania_twoEndpoint :
    ¬ NoLavrentievPhenomenon 1 0 1 maniaLag maniaPsi
        (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ) := by
  rw [noLavrentievPhenomenon_iff]
  intro heq
  have hmem_W : maniaCurve ∈ {y | MemW1pInterval 1 0 1 y ∧
      y ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ} :=
    ⟨memW1pInterval_maniaCurve, mem_twoEndpointTraj_iff.mpr
      ⟨memW1pInterval_maniaCurve, maniaCurve_zero, maniaCurve_one, subset_univ _⟩⟩
  have hinf_W : sInf (factoredEnergy 0 1 maniaLag maniaPsi ''
      {y | MemW1pInterval 1 0 1 y ∧
        y ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ}) = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      sInf (factoredEnergy 0 1 maniaLag maniaPsi ''
          {y | MemW1pInterval 1 0 1 y ∧
            y ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ})
        ≤ factoredEnergy 0 1 maniaLag maniaPsi maniaCurve :=
          sInf_le (mem_image_of_mem (factoredEnergy 0 1 maniaLag maniaPsi) hmem_W)
      _ = 0 := factoredEnergy_maniaCurve
  have hinf_Lip : ENNReal.ofReal (1 / 93312) ≤
      sInf (factoredEnergy 0 1 maniaLag maniaPsi ''
        {y | IsLipschitzCurveOn 0 1 y ∧
          y ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ}) := by
    refine le_sInf fun val hval ↦ ?_
    rcases hval with ⟨z, ⟨hz_lip, hz_traj⟩, rfl⟩
    rcases mem_twoEndpointTraj_iff.mp hz_traj with ⟨-, hz0, hz1, -⟩
    exact mania_energy_ge_of_lipschitz hz_lip hz0 hz1
  rw [← heq, hinf_W] at hinf_Lip
  exact (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / 93312)).not_ge hinf_Lip

/-- Occurrence of the Lavrentiev gap at `maniaCurve` in Manià's two-endpoint problem on
`[0, 1]`. -/
theorem not_noLavrentievGapAt_mania_twoEndpoint :
    ¬ NoLavrentievGapAt 1 0 1 maniaLag maniaPsi
        (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ) maniaCurve := by
  rw [noLavrentievGapAt_iff]
  rintro ⟨ySeq, hseq, hlimsup, -⟩
  rw [factoredEnergy_maniaCurve] at hlimsup
  have hlt : Filter.limsup (fun h ↦ factoredEnergy 0 1 maniaLag maniaPsi (ySeq h)) atTop <
      ENNReal.ofReal (1 / 93312) :=
    hlimsup.trans_lt (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨h, hh⟩ := (Filter.eventually_lt_of_limsup_lt hlt).exists
  rcases hseq h with ⟨hlip, htraj⟩
  rcases mem_twoEndpointTraj_iff.mp htraj with ⟨-, hy0, hy1, -⟩
  exact hh.not_ge (mania_energy_ge_of_lipschitz hlip hy0 hy1)

/-- `(maniaLag, maniaPsi)` satisfies the Basic Assumptions `IsFactoredLagrangianOn 0 1`. -/
theorem isFactoredLagrangianOn_mania : IsFactoredLagrangianOn 0 1 maniaLag maniaPsi := by
  rw [isFactoredLagrangianOn_iff]
  have hcont_lag : Continuous (fun ω :
      ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (((ω.2.1 0) ^ 3 - ω.1) ^ 2 * (ω.2.2 0) ^ 6)) := by
    have hz0 : Continuous (fun ω :
        ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ω.2.1 0) :=
      coordFin1CLM.continuous.comp (continuous_fst.comp continuous_snd)
    have hv0 : Continuous (fun ω :
        ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ω.2.2 0) :=
      coordFin1CLM.continuous.comp (continuous_snd.comp continuous_snd)
    exact ((hz0.pow 3).sub continuous_fst |>.pow 2).mul (hv0.pow 6)
  refine ⟨ENNReal.measurable_ofReal.comp hcont_lag.measurable, measurable_const,
    fun _ _ _ _ _ _ ↦ ?_⟩
  simp [ENNReal.ofReal_lt_top]

/-- `maniaLag` satisfies the Structure Assumptions `HasStructurePropsOn 0 1`. -/
theorem hasStructurePropsOn_maniaLag : HasStructurePropsOn 0 1 maniaLag := by
  rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
  refine ⟨fun _ _ _ _ _ _ _ _ ↦ by simp [ENNReal.ofReal_lt_top],
    Filter.Eventually.of_forall fun s z v r₁ hr₁ r₂ hr₂ a ha b hb hab ↦ ?_⟩
  set C : ℝ := ((z 0) ^ 3 - s) ^ 2 * (v 0) ^ 6
  have hC : 0 ≤ C := by positivity
  set c : ℝ := a * r₁ + b * r₂
  have hc_pow : c ^ 6 ≤ a * r₁ ^ 6 + b * r₂ ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_pow_five_le_pow_six_add c r₁) ha
    have h2 := mul_le_mul_of_nonneg_left (mul_pow_five_le_pow_six_add c r₂) hb
    have hsum : 6 * c ^ 5 * (a * r₁ + b * r₂) ≤
        a * r₁ ^ 6 + b * r₂ ^ 6 + 5 * c ^ 6 * (a + b) := by linarith
    rw [show a * r₁ + b * r₂ = c from rfl, hab] at hsum
    linarith
  have hval : ∀ r : ℝ, maniaLag (s, z, r • v) = ENNReal.ofReal (C * r ^ 6) := by
    intro r
    simp only [maniaLag_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    dsimp [C]
    ring
  rw [hval c, hval r₁, hval r₂, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    C * c ^ 6 ≤ C * (a * r₁ ^ 6 + b * r₂ ^ 6) := mul_le_mul_of_nonneg_left hc_pow hC
    _ = a * (C * r₁ ^ 6) + b * (C * r₂ ^ 6) := by ring

/-- `maniaLag` satisfies compatibility Condition (D) with respect to `euclidDistLike` on
`[0, 1]`. -/
theorem hasConditionDOn_maniaLag : HasConditionDOn 0 1 maniaLag euclidDistLike := by
  refine hasConditionDOn_of_pos_setDistLike fun ω _ ↦ ?_
  have hempty : ambientDomCompl 0 1 maniaLag = ∅ := by
    ext ω'
    simp [ENNReal.ofReal_ne_top]
  simp [hempty]

/-- `maniaLag` fails the local time-Lipschitz Condition (S) for `p = 1` on `[0, 1]`. -/
theorem not_hasConditionSOn_maniaLag : ¬ HasConditionSOn 1 0 1 maniaLag := by
  rw [hasConditionSOn_iff]
  intro hS
  obtain ⟨κ, -, β, hβ, γ, -, εStar, hε, hae⟩ := hS 1 zero_le_one
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  have hae_Ioo : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ s₁ ∈ Icc (s - εStar) (s + εStar) ∩ Icc 0 1,
      ∀ s₂ ∈ Icc (s - εStar) (s + εStar) ∩ Icc 0 1,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ∀ v : EuclideanSpace ℝ (Fin 1), maniaLag (s, z, v) < ⊤ →
        |(maniaLag (s₂, z, v)).toReal - (maniaLag (s₁, z, v)).toReal| ≤
          (κ * (maniaLag (s, z, v)).toReal + β * ‖v‖ ^ (1 : ℝ) + γ s) * |s₂ - s₁| := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with s hs hsIoo
    exact hs (Ioo_subset_Icc_self hsIoo)
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := by
    rw [ae_neBot]
    simp
  obtain ⟨s, hsIoo, hs_ineq⟩ :=
    (Filter.eventually_and.mpr ⟨ae_restrict_mem measurableSet_Ioo, hae_Ioo⟩).exists
  set δ : ℝ := min εStar (1 - s)
  have hδ_pos : 0 < δ := lt_min hε (sub_pos.mpr hsIoo.2)
  have hs₁_mem : s ∈ Icc (s - εStar) (s + εStar) ∩ Icc 0 1 :=
    ⟨⟨by linarith, by linarith⟩, Ioo_subset_Icc_self hsIoo⟩
  have hs₂_mem : s + δ ∈ Icc (s - εStar) (s + εStar) ∩ Icc 0 1 :=
    ⟨⟨by linarith, by linarith [min_le_left εStar (1 - s)]⟩,
      ⟨by linarith [hsIoo.1], by linarith [min_le_right εStar (1 - s)]⟩⟩
  let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (s ^ (1 / 3 : ℝ))
  have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [z]
    rw [norm_single_fin1, abs_of_nonneg (Real.rpow_nonneg hsIoo.1.le _)]
    exact Real.rpow_le_one hsIoo.1.le hsIoo.2.le (by norm_num)
  set m : ℝ := max 1 ((β + |γ s| + 1) / δ)
  have hm_ge_one : 1 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge_one
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 m
  have hstep := hs_ineq s hs₁_mem (s + δ) hs₂_mem z hz_ball v ENNReal.ofReal_lt_top
  have hz3 : (z 0) ^ 3 = s := by
    have hz0 : z 0 = s ^ (1 / 3 : ℝ) := by simp [z]
    rw [hz0, rpow_one_third_pow_three hsIoo.1.le]
  have hlag_s : (maniaLag (s, z, v)).toReal = 0 := by
    simp [maniaLag_apply, hz3]
  have hlag_s₂ : (maniaLag (s + δ, z, v)).toReal = δ ^ 2 * m ^ 6 := by
    have hv0 : v 0 = m := by simp [v]
    rw [maniaLag_apply, ENNReal.toReal_ofReal (by positivity), hz3, hv0]
    ring
  have hv_norm : ‖v‖ ^ (1 : ℝ) = m := by
    rw [Real.rpow_one]
    dsimp [v]
    rw [norm_single_fin1, abs_of_pos hm_pos]
  rw [hlag_s, hlag_s₂, hv_norm, sub_zero, abs_of_pos (by positivity : 0 < δ ^ 2 * m ^ 6),
    add_sub_cancel_left, abs_of_pos hδ_pos] at hstep
  have hdiv : δ * m ^ 6 ≤ β * m + γ s := by
    have hscaled : (δ * m ^ 6) * δ ≤ (β * m + γ s) * δ := by linarith
    exact le_of_mul_le_mul_right hscaled hδ_pos
  have hm_bound : β + |γ s| + 1 ≤ δ * m := by
    have hle : (β + |γ s| + 1) / δ ≤ m := le_max_right _ _
    linarith [(div_le_iff₀ hδ_pos).mp hle]
  have hm6_ge : m ^ 2 ≤ m ^ 6 := by
    have hm4 : 1 ≤ m ^ 4 := one_le_pow₀ hm_ge_one
    nlinarith
  have hδm6 : (β + |γ s| + 1) * m ≤ δ * m ^ 6 := by
    calc
      (β + |γ s| + 1) * m ≤ (δ * m) * m := mul_le_mul_of_nonneg_right hm_bound hm_pos.le
      _ = δ * m ^ 2 := by ring
      _ ≤ δ * m ^ 6 := mul_le_mul_of_nonneg_left hm6_ge hδ_pos.le
  linarith [le_abs_self (γ s), mul_le_mul_of_nonneg_left hm_ge_one (abs_nonneg (γ s))]

/-- Sharpness of Condition (S) (`HasConditionSOn`): without `HasConditionSOn`, all printed
hypotheses of the non-occurrence theorems and corollaries on `[0, 1]` hold for Manià's real-valued
polynomial integrand with `Ψ ≡ 1` and `d = euclidDistLike`, yet both the Lavrentiev gap at
`maniaCurve` and the Lavrentiev phenomenon occur for the two-endpoint problem. -/
theorem exists_counterexample_omitted_conditionS :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      HasStructurePropsOn 0 1 Λ ∧
      HasConditionDOn 0 1 Λ euclidDistLike ∧
      (∀ ω, Λ ω < ⊤) ∧
      (∀ p, Ψ p < ⊤) ∧
      Continuous Ψ ∧
      (∀ p, Ψ p = 1) ∧
      (∀ K r : ℝ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ ω ∈ Icc (0 : ℝ) 1 ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) K ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r),
          Λ ω ≤ ENNReal.ofReal M) ∧
      y ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ ∧
      factoredEnergy 0 1 Λ Ψ y = 0 ∧
      IntegrableOn (fun s ↦ (Λ (s, y s, deriv y s)).toReal) (Icc 0 1) volume ∧
      ¬ HasConditionSOn 1 0 1 Λ ∧
      ¬ NoLavrentievGapAt 1 0 1 Λ Ψ
          (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ) y ∧
      ¬ NoLavrentievPhenomenon 1 0 1 Λ Ψ
          (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ) := by
  refine ⟨maniaLag, maniaPsi, maniaCurve,
    isFactoredLagrangianOn_mania,
    hasStructurePropsOn_maniaLag,
    hasConditionDOn_maniaLag,
    fun _ ↦ ENNReal.ofReal_lt_top,
    fun _ ↦ by simp,
    continuous_const,
    fun _ ↦ rfl,
    fun K r ↦ ?_,
    mem_twoEndpointTraj_iff.mpr
      ⟨memW1pInterval_maniaCurve, maniaCurve_zero, maniaCurve_one, subset_univ _⟩,
    factoredEnergy_maniaCurve,
    ?_,
    not_hasConditionSOn_maniaLag,
    not_noLavrentievGapAt_mania_twoEndpoint,
    not_noLavrentievPhenomenon_mania_twoEndpoint⟩
  · set K' : ℝ := max 0 K
    set r' : ℝ := max 0 r
    refine ⟨((K' ^ 3 + 1) ^ 2) * r' ^ 6, by positivity, fun ω hω ↦ ?_⟩
    rcases ω with ⟨s, z, v⟩
    rcases hω with ⟨hs, hz, hv⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs] at hz hv
    have hz_le : |z 0| ≤ K' := hz.trans (le_max_right 0 K)
    have hv_le : |v 0| ≤ r' := hv.trans (le_max_right 0 r)
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have hterm1 : ((z 0) ^ 3 - s) ^ 2 ≤ (K' ^ 3 + 1) ^ 2 := by
      have habs : |(z 0) ^ 3 - s| ≤ K' ^ 3 + 1 := by
        calc
          |(z 0) ^ 3 - s| ≤ |(z 0) ^ 3| + |s| := abs_sub _ _
          _ = |z 0| ^ 3 + |s| := by rw [abs_pow]
          _ ≤ K' ^ 3 + 1 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hz_le 3) hs_abs
      have hsq : |(z 0) ^ 3 - s| ^ 2 ≤ (K' ^ 3 + 1) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq
    have hterm2 : (v 0) ^ 6 ≤ r' ^ 6 := by
      have h6 : |v 0| ^ 6 ≤ r' ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hv_le 6
      rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (v 0) ^ 6)] at h6
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul hterm1 hterm2 (by positivity) (by positivity))
  · refine integrableOn_zero.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    have hc0 : maniaCurve s 0 = s ^ (1 / 3 : ℝ) := by simp [maniaCurve_apply, hs.1]
    rw [maniaLag_apply, hc0, rpow_one_third_pow_three hs.1]
    simp

end LavrentievGapAndConditionS

/-! ### 3. Right-Endpoint Avoidance of the Lavrentiev Phenomenon via Truncation -/

section RightEndpointAvoidance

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

/-- Singular-origin truncation sequence `y_h(s) = max(1 / (h + 1), s)^{1/3}` approximating
`maniaCurve` while preserving the terminal boundary condition `y_h(1) = 1`. -/
noncomputable def maniaTruncSeq (h : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0
    (if s ≤ 1 / ((h : ℝ) + 1) then (1 / ((h : ℝ) + 1)) ^ (1 / 3 : ℝ) else s ^ (1 / 3 : ℝ))

theorem maniaTruncSeq_def :
    maniaTruncSeq = fun (h : ℕ) (s : ℝ) ↦ EuclideanSpace.single (0 : Fin 1)
      (if s ≤ 1 / ((h : ℝ) + 1) then (1 / ((h : ℝ) + 1)) ^ (1 / 3 : ℝ) else s ^ (1 / 3 : ℝ)) := by
  rfl

@[simp, grind =]
theorem maniaTruncSeq_apply (h : ℕ) (s : ℝ) :
    maniaTruncSeq h s = EuclideanSpace.single 0
      (if s ≤ 1 / ((h : ℝ) + 1) then (1 / ((h : ℝ) + 1)) ^ (1 / 3 : ℝ) else s ^ (1 / 3 : ℝ)) := by
  rfl

private lemma maniaTruncSeq_eq_max_rpow (h : ℕ) (s : ℝ) :
    maniaTruncSeq h s =
      EuclideanSpace.single 0 ((max (1 / ((h : ℝ) + 1)) s) ^ (1 / 3 : ℝ)) := by
  rw [maniaTruncSeq_apply]
  congr 1
  split_ifs with hs
  · rw [max_eq_left hs]
  · rw [max_eq_right (not_le.mp hs).le]

/-- Every truncation `maniaTruncSeq h` satisfies the terminal boundary value `y_h(1) = 1`. -/
theorem maniaTruncSeq_one (h : ℕ) : maniaTruncSeq h 1 = EuclideanSpace.single 0 1 := by
  rw [maniaTruncSeq_eq_max_rpow]
  have ha_le : 1 / ((h : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  rw [max_eq_right ha_le, Real.one_rpow]

/-- Every truncation `maniaTruncSeq h` is Lipschitz on `[0, 1]`. -/
theorem isLipschitzCurveOn_maniaTruncSeq (h : ℕ) :
    IsLipschitzCurveOn 0 1 (maniaTruncSeq h) := by
  set a : ℝ := 1 / ((h : ℝ) + 1)
  have ha_pos : 0 < a := by positivity
  set L : ℝ := 1 / (3 * (a ^ (1 / 3 : ℝ)) ^ 2)
  have hL_nonneg : 0 ≤ L := by positivity
  rw [isLipschitzCurveOn_iff]
  refine ⟨Real.toNNReal L, LipschitzOnWith.of_dist_le' fun x _ y _ ↦ ?_⟩
  rw [maniaTruncSeq_eq_max_rpow, maniaTruncSeq_eq_max_rpow, dist_eq_norm,
    ← singleFin1CLM_apply, ← singleFin1CLM_apply, ← singleFin1CLM.map_sub,
    singleFin1CLM_apply, norm_single_fin1]
  calc
    |(max a x) ^ (1 / 3 : ℝ) - (max a y) ^ (1 / 3 : ℝ)|
      ≤ L * |max a x - max a y| :=
        lipschitz_rpow_one_third_ge ha_pos (le_max_left a x) (le_max_left a y)
    _ ≤ L * dist x y := by
        refine mul_le_mul_of_nonneg_left ?_ hL_nonneg
        simpa [Real.dist_eq] using
          ((LipschitzWith.const a).max LipschitzWith.id).dist_le_mul x y

/-- Every truncation `maniaTruncSeq h` has zero factored energy on `[0, 1]`. -/
theorem factoredEnergy_maniaTruncSeq (h : ℕ) :
    factoredEnergy 0 1 maniaLag maniaPsi (maniaTruncSeq h) = 0 := by
  set a : ℝ := 1 / ((h : ℝ) + 1)
  rw [factoredEnergy_apply]
  refine (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_).trans lintegral_zero
  by_cases hlt : s < a
  · have hconst : HasDerivAt (maniaTruncSeq h) 0 s := by
      refine (hasDerivAt_const s (EuclideanSpace.single 0 (a ^ (1 / 3 : ℝ)))).congr_of_eventuallyEq
        ?_
      filter_upwards [Iio_mem_nhds hlt] with r hr
      rw [maniaTruncSeq_eq_max_rpow, max_eq_left (hr.le : r ≤ a)]
    simp [hconst.deriv]
  · have hge : a ≤ s := not_lt.mp hlt
    have hc0 : maniaTruncSeq h s 0 = s ^ (1 / 3 : ℝ) := by
      rw [maniaTruncSeq_eq_max_rpow, max_eq_right hge]
      simp
    rw [maniaLag_apply, maniaPsi_apply, hc0, rpow_one_third_pow_three hs.1]
    simp

/-- The truncation sequence `maniaTruncSeq` converges to `maniaCurve` in `W^{1,1}([0, 1]; ℝ¹)`. -/
theorem tendstoInW1pInterval_maniaTruncSeq :
    TendstoInW1pInterval 1 0 1 maniaTruncSeq maniaCurve := by
  have ha_tendsto : Tendsto (fun h : ℕ ↦ (1 : ℝ) / ((h : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrpow_tendsto :
      Tendsto (fun h : ℕ ↦ ((1 : ℝ) / ((h : ℝ) + 1)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      ha_tendsto.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
  refine tendstoInW1pInterval_of_tendstoUniformlyOn_of_integral_rpow le_rfl zero_le_one
    (fun h ↦ ((isLipschitzCurveOn_maniaTruncSeq h).memW1pInterval (p := 1)
      zero_le_one).continuousOn zero_le_one)
    (memW1pInterval_maniaCurve.continuousOn zero_le_one)
    (fun h ↦ (memW1pInterval_iff.mp
      ((isLipschitzCurveOn_maniaTruncSeq h).memW1pInterval (p := 1) zero_le_one)).2)
    (memW1pInterval_iff.mp memW1pInterval_maniaCurve).2
    ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hrpow_tendsto.eventually (gt_mem_nhds hε)] with h hh s hs
    set a : ℝ := 1 / ((h : ℝ) + 1)
    rw [dist_comm, dist_eq_norm, maniaTruncSeq_eq_max_rpow, maniaCurve_apply]
    simp only [hs.1, ↓reduceIte]
    rw [← singleFin1CLM_apply, ← singleFin1CLM_apply, ← singleFin1CLM.map_sub,
      singleFin1CLM_apply, norm_single_fin1]
    by_cases hsa : s ≤ a
    · rw [max_eq_left hsa, abs_of_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow hs.1 hsa (by norm_num)))]
      exact (sub_le_self _ (Real.rpow_nonneg hs.1 _)).trans_lt hh
    · push Not at hsa
      rw [max_eq_right hsa.le, sub_self, abs_zero]
      exact hε
  · have h_int_eq : ∀ h : ℕ,
        (∫ s in Icc (0 : ℝ) 1, ‖deriv (maniaTruncSeq h) s - deriv maniaCurve s‖ ^ (1 : ℝ)) =
          ((1 : ℝ) / ((h : ℝ) + 1)) ^ (1 / 3 : ℝ) := by
      intro h
      set a : ℝ := 1 / ((h : ℝ) + 1)
      have ha_pos : 0 < a := by positivity
      have ha_le : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      simp_rw [Real.rpow_one]
      have hcount : ({0, a, 1} : Set ℝ).Countable := by simp
      have hae_split :
          (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo 0 a ∪ Ioo a 1) := by
        have hsub : Ioo 0 a ∪ Ioo a 1 ⊆ Icc 0 1 :=
          union_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha_le))
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha_pos.le le_rfl))
        have hdiff_sub : Icc 0 1 \ (Ioo 0 a ∪ Ioo a 1) ⊆ {0, a, 1} := by
          intro s hs
          rcases hs with ⟨⟨hs0, hs1⟩, hnot⟩
          simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
          simp only [mem_insert_iff, mem_singleton_iff]
          rcases hs0.eq_or_lt with rfl | hs0_pos
          · left; rfl
          · rcases lt_trichotomy s a with hlt | rfl | hgt
            · exact ((hnot.1.resolve_left hs0_pos.not_ge).not_gt hlt).elim
            · right; left; rfl
            · rcases hs1.eq_or_lt with rfl | hs1_lt
              · right; right; rfl
              · exact ((hnot.2.resolve_left hgt.not_ge).not_gt hs1_lt).elim
        exact ae_eq_set.mpr ⟨measure_mono_null hdiff_sub (hcount.measure_zero volume),
          by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
      have hint_diff : IntegrableOn (fun s ↦ ‖deriv (maniaTruncSeq h) s - deriv maniaCurve s‖)
          (Icc 0 1) volume := by
        have h1 := ((isLipschitzCurveOn_maniaTruncSeq h).memW1pInterval (p := 1)
          zero_le_one).integrableOn_deriv le_rfl zero_le_one
        have h2 := memW1pInterval_maniaCurve.integrableOn_deriv le_rfl zero_le_one
        exact (h1.sub h2).norm
      have hdisj : Disjoint (Ioo 0 a) (Ioo a 1) :=
        Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs1.2.not_gt hs2.1
      rw [setIntegral_congr_set hae_split,
        setIntegral_union hdisj measurableSet_Ioo
          (hint_diff.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha_le)))
          (hint_diff.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha_pos.le le_rfl)))]
      have hzero_right :
          (∫ s in Ioo a 1, ‖deriv (maniaTruncSeq h) s - deriv maniaCurve s‖) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have heq_nhds : maniaTruncSeq h =ᶠ[𝓝 s] maniaCurve := by
          filter_upwards [Ioi_mem_nhds hs.1] with r hr
          have hr0 : 0 ≤ r := ha_pos.le.trans hr.le
          rw [maniaTruncSeq_eq_max_rpow, max_eq_right (hr.le : a ≤ r), maniaCurve_apply]
          simp only [hr0, ↓reduceIte]
        simp [heq_nhds.deriv_eq]
      have hleft_eq :
          (∫ s in Ioo 0 a, ‖deriv (maniaTruncSeq h) s - deriv maniaCurve s‖) =
            a ^ (1 / 3 : ℝ) := by
        have hcongr :
            (∫ s in Ioo 0 a, ‖deriv (maniaTruncSeq h) s - deriv maniaCurve s‖) =
              ∫ s in Ioo 0 a, (1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hconst : HasDerivAt (maniaTruncSeq h) 0 s := by
            refine (hasDerivAt_const s
              (EuclideanSpace.single 0 (a ^ (1 / 3 : ℝ)))).congr_of_eventuallyEq ?_
            filter_upwards [Iio_mem_nhds hs.2] with r hr
            rw [maniaTruncSeq_eq_max_rpow, max_eq_left (hr.le : r ≤ a)]
          rw [hconst.deriv, zero_sub, norm_neg, deriv_maniaCurve_of_pos hs.1,
            norm_single_fin1,
            abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hs.1 _))]
        rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_pos.le,
          intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ)))]
        have hexp : -(2 / 3 : ℝ) + 1 = 1 / 3 := by ring
        rw [hexp, Real.zero_rpow (by norm_num)]
        ring
      rw [hleft_eq, hzero_right, add_zero]
    simp_rw [h_int_eq]
    exact hrpow_tendsto

/-- No Lavrentiev gap occurs at `maniaCurve` for the terminal-endpoint problem on `[0, 1]`. -/
theorem noLavrentievGapAt_mania_rightEndpoint :
    NoLavrentievGapAt 1 0 1 maniaLag maniaPsi
      (rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ) maniaCurve := by
  rw [noLavrentievGapAt_iff]
  refine ⟨maniaTruncSeq, fun h ↦ ⟨isLipschitzCurveOn_maniaTruncSeq h,
      mem_rightEndpointTraj_iff.mpr
        ⟨(isLipschitzCurveOn_maniaTruncSeq h).memW1pInterval (p := 1) zero_le_one,
          maniaTruncSeq_one h, subset_univ _⟩⟩,
    ?_, tendstoInW1pInterval_maniaTruncSeq⟩
  simp_rw [factoredEnergy_maniaTruncSeq, factoredEnergy_maniaCurve]
  simp

/-- No Lavrentiev phenomenon occurs for Manià's terminal-endpoint problem on `[0, 1]`. -/
theorem noLavrentievPhenomenon_mania_rightEndpoint :
    NoLavrentievPhenomenon 1 0 1 maniaLag maniaPsi
      (rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ) := by
  rw [noLavrentievPhenomenon_iff]
  have hmem_Lip : maniaTruncSeq 0 ∈
      {y | IsLipschitzCurveOn 0 1 y ∧
        y ∈ rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ} :=
    ⟨isLipschitzCurveOn_maniaTruncSeq 0,
      mem_rightEndpointTraj_iff.mpr
        ⟨(isLipschitzCurveOn_maniaTruncSeq 0).memW1pInterval (p := 1) zero_le_one,
          maniaTruncSeq_one 0, subset_univ _⟩⟩
  have hmem_W : maniaCurve ∈
      {y | MemW1pInterval 1 0 1 y ∧
        y ∈ rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ} :=
    ⟨memW1pInterval_maniaCurve,
      mem_rightEndpointTraj_iff.mpr ⟨memW1pInterval_maniaCurve, maniaCurve_one, subset_univ _⟩⟩
  have hW_zero : sInf (factoredEnergy 0 1 maniaLag maniaPsi ''
      {y | MemW1pInterval 1 0 1 y ∧
        y ∈ rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ}) = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      sInf (factoredEnergy 0 1 maniaLag maniaPsi ''
          {y | MemW1pInterval 1 0 1 y ∧
            y ∈ rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ})
        ≤ factoredEnergy 0 1 maniaLag maniaPsi maniaCurve :=
          sInf_le (mem_image_of_mem (factoredEnergy 0 1 maniaLag maniaPsi) hmem_W)
      _ = 0 := factoredEnergy_maniaCurve
  have hLip_zero : sInf (factoredEnergy 0 1 maniaLag maniaPsi ''
      {y | IsLipschitzCurveOn 0 1 y ∧
        y ∈ rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ}) = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      sInf (factoredEnergy 0 1 maniaLag maniaPsi ''
          {y | IsLipschitzCurveOn 0 1 y ∧
            y ∈ rightEndpointTraj 1 0 1 (EuclideanSpace.single 0 1) univ})
        ≤ factoredEnergy 0 1 maniaLag maniaPsi (maniaTruncSeq 0) :=
          sInf_le (mem_image_of_mem (factoredEnergy 0 1 maniaLag maniaPsi) hmem_Lip)
      _ = 0 := factoredEnergy_maniaTruncSeq 0
  rw [hW_zero, hLip_zero]

end RightEndpointAvoidance

end Papers.arxiv_2201_07222
