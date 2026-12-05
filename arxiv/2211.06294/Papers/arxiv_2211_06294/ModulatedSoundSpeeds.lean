module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_06294.ShearedGroupVelocity

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fictitious Acoustic Speed, Modulated Group Velocities `s_±`, and Cauchy–Schwarz Positivity

This module formalizes effective acoustic speeds, unit-cell Cauchy--Schwarz inequalities, and
subsonic denominator positivity from Section 4.5 (lines 676--693) of Nassar, Norris, and Huang
(`arXiv:2211.06294v1`) under standard Lean axioms:

1. **Effective acoustic speeds**: `fictitiousAcousticSpeed` (`ŝ = 1 / √(⟨ρ̄⟩ ⟨1 / k̄⟩)`),
   `effectiveSoundSpeed₀` (`ŝ₀ = 1 / √(⟨ρ⟩ ⟨1 / k⟩)`), `modulatedAcousticPlus` (`s_+`),
   `modulatedAcousticMinus` (`s_-`), and the `c = 0` reductions `s_±(0) = ±ŝ₀`.
2. **Unit-cell Cauchy--Schwarz bounds**: `cellAvg_mul_sq_le`, strict inequality
   `one_lt_cellAvg_mul_cellAvg_inv` for nonconstant positive profiles, and
   `cellAvg_soundSpeed_div_sq_le_fictitious` (`⟨s / (s^2 - c^2)⟩^2 ≤ ⟨ρ̄⟩ ⟨1 / k̄⟩`).
3. **Subsonic sign and ordering (`0 ≤ c < min s`)**: `fictitiousAcousticSpeed_mul_abs_lt_one`,
   denominator positivity (`modulatedAcousticPlus_denom_pos`, `modulatedAcousticMinus_denom_pos`),
   `modulatedAcousticPlus_pos`, and `modulatedAcousticMinus_lt_modulatedAcousticPlus`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 4.5
(lines 676--693).

## Formalization Notes

None in this module (Erratum 3 on `effectiveSoundSpeed₀` is proved in `AcousticCovariance`).
-/

public section

namespace Papers.arxiv_2211_06294

open Filter Topology

noncomputable section

/-! ### Section 4.5: Fictitious Acoustic Speed, `s_±`, and Cauchy–Schwarz Positivity -/

section AcousticGroupVelocities

/-- Fictitious non-modulated acoustic speed `ŝ = 1 / √(⟨ρ̄⟩ ⟨1 / k̄⟩)` (`main.tex`, line 677). -/
def fictitiousAcousticSpeed (k ρ : ℝ → ℝ) (L c : ℝ) : ℝ :=
  1 / Real.sqrt (cellAvg L (fictitiousDensity k ρ c) *
    cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹))

theorem fictitiousAcousticSpeed_def (k ρ : ℝ → ℝ) (L c : ℝ) :
    fictitiousAcousticSpeed k ρ L c =
      1 / Real.sqrt (cellAvg L (fictitiousDensity k ρ c) *
        cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)) := by rfl

@[simp, grind =] theorem fictitiousAcousticSpeed_apply (k ρ : ℝ → ℝ) (L c : ℝ) :
    fictitiousAcousticSpeed k ρ L c =
      1 / Real.sqrt (cellAvg L (fictitiousDensity k ρ c) *
        cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)) := by rfl

/-- Equivalence `1 / √(⟨ρ̄⟩ ⟨1/k̄⟩) = √(1 / (⟨ρ̄⟩ ⟨1/k̄⟩))`. -/
theorem fictitiousAcousticSpeed_eq_sqrt_inv (k ρ : ℝ → ℝ) (L c : ℝ) :
    fictitiousAcousticSpeed k ρ L c =
      Real.sqrt (1 / (cellAvg L (fictitiousDensity k ρ c) *
        cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹))) := by
  rw [fictitiousAcousticSpeed_apply, one_div, one_div, Real.sqrt_inv]

/-- Equivalence with the `-(1 / 2 : ℝ)` power whenever `0 ≤ ⟨ρ̄⟩ ⟨1 / k̄⟩`. -/
theorem fictitiousAcousticSpeed_eq_rpow {k ρ : ℝ → ℝ} {L c : ℝ}
    (hnonneg : 0 ≤ cellAvg L (fictitiousDensity k ρ c) *
      cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)) :
    fictitiousAcousticSpeed k ρ L c =
      (cellAvg L (fictitiousDensity k ρ c) *
        cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)) ^ (-(1 / 2 : ℝ)) := by
  rw [fictitiousAcousticSpeed_apply, one_div, Real.rpow_neg hnonneg, Real.sqrt_eq_rpow]

/-- Effective unmodulated speed of sound `ŝ₀ = 1 / √(⟨ρ⟩ ⟨1 / k⟩)` (repaired `main.tex:692`). -/
def effectiveSoundSpeed₀ (k ρ : ℝ → ℝ) (L : ℝ) : ℝ :=
  1 / Real.sqrt (cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹))

theorem effectiveSoundSpeed₀_def (k ρ : ℝ → ℝ) (L : ℝ) :
    effectiveSoundSpeed₀ k ρ L =
      1 / Real.sqrt (cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹)) := by rfl

@[simp, grind =] theorem effectiveSoundSpeed₀_apply (k ρ : ℝ → ℝ) (L : ℝ) :
    effectiveSoundSpeed₀ k ρ L =
      1 / Real.sqrt (cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹)) := by rfl

/-- Co-propagating acoustic group velocity `s_+` (`main.tex`, lines 681--684). -/
def modulatedAcousticPlus (k ρ : ℝ → ℝ) (L c : ℝ) : ℝ :=
  let sHat := fictitiousAcousticSpeed k ρ L c
  (c + sHat * cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) /
    (1 + sHat * cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))

theorem modulatedAcousticPlus_def (k ρ : ℝ → ℝ) (L c : ℝ) :
    modulatedAcousticPlus k ρ L c =
      (c + fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) /
        (1 + fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) := by rfl

@[simp, grind =] theorem modulatedAcousticPlus_apply (k ρ : ℝ → ℝ) (L c : ℝ) :
    modulatedAcousticPlus k ρ L c =
      (c + fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) /
        (1 + fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) := by rfl

/-- Counter-propagating acoustic group velocity `s_-` (`main.tex`, lines 681--684). -/
def modulatedAcousticMinus (k ρ : ℝ → ℝ) (L c : ℝ) : ℝ :=
  let sHat := fictitiousAcousticSpeed k ρ L c
  (c - sHat * cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) /
    (1 - sHat * cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))

theorem modulatedAcousticMinus_def (k ρ : ℝ → ℝ) (L c : ℝ) :
    modulatedAcousticMinus k ρ L c =
      (c - fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) /
        (1 - fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) := by rfl

@[simp, grind =] theorem modulatedAcousticMinus_apply (k ρ : ℝ → ℝ) (L c : ℝ) :
    modulatedAcousticMinus k ρ L c =
      (c - fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) /
        (1 - fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) := by rfl

/-- Positivity and square identity for `effectiveSoundSpeed₀`. -/
theorem effectiveSoundSpeed₀_pos {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    0 < effectiveSoundSpeed₀ k ρ L := by
  rw [effectiveSoundSpeed₀_apply]
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos (cellAvg_pos hL hρ_cont hρ_pos)
    (cellAvg_pos hL (hk_cont.inv₀ (fun x hx ↦ (hk_pos x hx).ne'))
      (fun x hx ↦ inv_pos.2 (hk_pos x hx)))))

theorem effectiveSoundSpeed₀_sq {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    effectiveSoundSpeed₀ k ρ L ^ 2 = (cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹))⁻¹ := by
  have hnonneg : 0 ≤ cellAvg L ρ * cellAvg L (fun x ↦ (k x)⁻¹) :=
    mul_nonneg (cellAvg_nonneg hL.le (fun x hx ↦ (hρ_pos x hx).le))
      (cellAvg_nonneg hL.le (fun x hx ↦ inv_nonneg.2 (hk_pos x hx).le))
  rw [effectiveSoundSpeed₀_apply, div_pow, one_pow, Real.sq_sqrt hnonneg, one_div]

/-- Positivity and square identity for `fictitiousAcousticSpeed` in the subsonic regime
`∀ x ∈ [0, L], |c| < s(x)`. -/
theorem fictitiousAcousticSpeed_pos {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    0 < fictitiousAcousticSpeed k ρ L c := by
  rw [fictitiousAcousticSpeed_apply]
  have h1 : 0 < cellAvg L (fictitiousDensity k ρ c) :=
    cellAvg_pos hL (continuousOn_fictitiousDensity hk_cont hρ_cont hk_pos hρ_pos hc)
      (fun x hx ↦ by
        rw [fictitiousDensity_apply]
        exact div_pos (mul_pos (hρ_pos x hx) (pow_pos (localSoundSpeed_pos (hk_pos x hx)
          (hρ_pos x hx)) 2)) (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)))
  have h2 : 0 < cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹) :=
    cellAvg_pos hL (continuousOn_fictitiousStiff_inv hk_cont hρ_cont hk_pos hρ_pos hc)
      (fun x hx ↦ by
        rw [fictitiousStiff_apply]
        exact inv_pos.2 (div_pos (mul_pos (hk_pos x hx)
          (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)))
          (pow_pos (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)) 2)))
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos h1 h2))

theorem fictitiousAcousticSpeed_sq {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    fictitiousAcousticSpeed k ρ L c ^ 2 =
      (cellAvg L (fictitiousDensity k ρ c) *
        cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹))⁻¹ := by
  have h1 : 0 ≤ cellAvg L (fictitiousDensity k ρ c) := cellAvg_nonneg hL.le fun x hx ↦ by
    rw [fictitiousDensity_apply]
    exact div_nonneg (mul_nonneg (hρ_pos x hx).le (sq_nonneg _))
      (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)).le
  have h2 : 0 ≤ cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹) :=
    cellAvg_nonneg hL.le fun x hx ↦ by
      rw [fictitiousStiff_apply]
      exact inv_nonneg.2 (div_nonneg (mul_nonneg (hk_pos x hx).le
        (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)).le) (sq_nonneg _))
  rw [fictitiousAcousticSpeed_apply, div_pow, one_pow, Real.sq_sqrt (mul_nonneg h1 h2), one_div]

/-- At `c = 0`, `fictitiousAcousticSpeed` reduces to `effectiveSoundSpeed₀`. -/
theorem fictitiousAcousticSpeed_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    fictitiousAcousticSpeed k ρ L 0 = effectiveSoundSpeed₀ k ρ L := by
  rw [fictitiousAcousticSpeed_apply, effectiveSoundSpeed₀_apply]
  have h1 : cellAvg L (fictitiousDensity k ρ 0) = cellAvg L ρ :=
    cellAvg_congr_Icc hL.le fun x hx ↦ by
      have hs := pow_ne_zero 2 (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)).ne'
      rw [fictitiousDensity_apply, sq 0, zero_mul, sub_zero, mul_div_cancel_right₀ _ hs]
  have h2 : cellAvg L (fun x ↦ (fictitiousStiff k ρ 0 x)⁻¹) = cellAvg L (fun x ↦ (k x)⁻¹) :=
    cellAvg_congr_Icc hL.le fun x hx ↦ by
      have hs := pow_ne_zero 2 (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)).ne'
      rw [fictitiousStiff_apply, sq 0, zero_mul, sub_zero, mul_div_cancel_right₀ _ hs]
  rw [h1, h2]

/-- At `c = 0`, `s_+(0) = +ŝ₀`. -/
theorem modulatedAcousticPlus_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    modulatedAcousticPlus k ρ L 0 = effectiveSoundSpeed₀ k ρ L := by
  rw [modulatedAcousticPlus_apply, fictitiousAcousticSpeed_zero hL hk_pos hρ_pos,
    cellAvg_soundSq_div_zero hL hk_pos hρ_pos, cellAvg_shearCoeff_zero]
  ring

/-- At `c = 0`, `s_-(0) = -ŝ₀`. -/
theorem modulatedAcousticMinus_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    modulatedAcousticMinus k ρ L 0 = -effectiveSoundSpeed₀ k ρ L := by
  rw [modulatedAcousticMinus_apply, fictitiousAcousticSpeed_zero hL hk_pos hρ_pos,
    cellAvg_soundSq_div_zero hL hk_pos hρ_pos, cellAvg_shearCoeff_zero]
  ring

/-- Unit-cell Cauchy--Schwarz inequality via quadratic nonnegativity
`0 ≤ cellAvg L (fun x ↦ (t * a x - b x)^2)`. -/
theorem cellAvg_mul_sq_le {L : ℝ} (hL : 0 < L) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc 0 L)) (hb : ContinuousOn b (Set.Icc 0 L)) :
    cellAvg L (fun x ↦ a x * b x) ^ 2 ≤
      cellAvg L (fun x ↦ a x ^ 2) * cellAvg L (fun x ↦ b x ^ 2) := by
  set A := cellAvg L (fun x ↦ a x ^ 2)
  set B := cellAvg L (fun x ↦ a x * b x)
  set C := cellAvg L (fun x ↦ b x ^ 2)
  have hA_nonneg : 0 ≤ A := cellAvg_nonneg hL.le (fun x _ ↦ sq_nonneg (a x))
  have ha2_int := (ha.fun_pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le
  have hab_int := (ha.fun_mul hb).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le
  have hb2_int := (hb.fun_pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t ↦ by
    have hnonneg := cellAvg_nonneg hL.le (fun x _ ↦ sq_nonneg (t * a x - b x))
    have hfun : (fun x ↦ (t * a x - b x) ^ 2) =
        fun x ↦ (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) + b x ^ 2 := by funext x; ring
    rw [hfun, cellAvg_add ((ha2_int.const_mul _).sub (hab_int.const_mul _)) hb2_int,
      cellAvg_sub (ha2_int.const_mul _) (hab_int.const_mul _),
      cellAvg_const_mul, cellAvg_const_mul] at hnonneg
    linarith
  by_cases hA : A = 0
  · have hB : B = 0 := by
      by_contra hB0
      have h := hquad ((C + 1) / (2 * B))
      rw [hA, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hB0)] at h
      linarith
    rw [hA, hB]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
    have hdisc := hquad (B / A)
    have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp] at hdisc
    have : 0 ≤ A * C - B ^ 2 := by
      nlinarith [mul_nonneg hdisc hA_pos.le, div_mul_cancel₀ (A * C - B ^ 2) hA_pos.ne']
    linarith

/-- Strict unit-cell Cauchy--Schwarz inequality for reciprocal positive functions: if `f` is
continuous, strictly positive, and nonconstant on `[0, L]`, then `1 < ⟨f⟩ * ⟨1 / f⟩`. -/
theorem one_lt_cellAvg_mul_cellAvg_inv {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 L)) (hf_pos : ∀ x ∈ Set.Icc 0 L, 0 < f x)
    (hf_nonconst : ∃ x₁ ∈ Set.Icc 0 L, ∃ x₂ ∈ Set.Icc 0 L, f x₁ ≠ f x₂) :
    1 < cellAvg L f * cellAvg L (fun x ↦ (f x)⁻¹) := by
  set A := cellAvg L f
  have hA_pos : 0 < A := cellAvg_pos hL hf_cont hf_pos
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hf_nonconst
  have hne_A : ∃ x₀ ∈ Set.Icc 0 L, f x₀ ≠ A := by
    by_contra hall; push Not at hall; exact hne ((hall x₁ hx₁).trans (hall x₂ hx₂).symm)
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne_A
  set g : ℝ → ℝ := fun x ↦ (Real.sqrt (f x) / A - (Real.sqrt (f x))⁻¹) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 L) :=
    ((hf_cont.sqrt.div_const A).fun_sub (hf_cont.sqrt.inv₀
      (fun x hx ↦ (Real.sqrt_pos.2 (hf_pos x hx)).ne'))).fun_pow 2
  have hg_pos : 0 < g x₀ := by
    have hsqrt_pos : 0 < Real.sqrt (f x₀) := Real.sqrt_pos.2 (hf_pos x₀ hx₀)
    refine sq_pos_of_ne_zero fun h0 ↦ hx₀_ne ?_
    have hmul : Real.sqrt (f x₀) ^ 2 = A := by
      rw [sub_eq_zero] at h0
      have h1 : Real.sqrt (f x₀) * Real.sqrt (f x₀) = A := by
        field_simp [hA_pos.ne', hsqrt_pos.ne'] at h0; linarith
      rwa [← sq] at h1
    rw [Real.sq_sqrt (hf_pos x₀ hx₀).le] at hmul; exact hmul
  have havg_pos : 0 < cellAvg L g :=
    cellAvg_pos_of_nonneg_exists hL hg_cont (fun x _ ↦ sq_nonneg _) ⟨x₀, hx₀, hg_pos⟩
  have hf_int := hf_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le
  have hinv_int : IntervalIntegrable (fun x ↦ (f x)⁻¹) MeasureTheory.volume 0 L := by
    have hc := hf_cont.inv₀ (fun x hx ↦ (hf_pos x hx).ne')
    rw [Pi.inv_def] at hc
    exact hc.intervalIntegrable_of_Icc hL.le
  have hconst_int := (continuousOn_const (c := 2 / A)).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) hL.le
  have hg_eq : cellAvg L g = cellAvg L (fun x ↦ f x / A ^ 2 - 2 / A + (f x)⁻¹) :=
    cellAvg_congr_Icc hL.le fun x hx ↦ by
      have hsqrt_pos : 0 < Real.sqrt (f x) := Real.sqrt_pos.2 (hf_pos x hx)
      have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt (hf_pos x hx).le
      dsimp only [g]
      rw [sub_sq, div_pow, inv_pow, hsq]
      field_simp [hA_pos.ne', hsqrt_pos.ne', (hf_pos x hx).ne']
  have h1 : (fun x ↦ f x / A ^ 2 - 2 / A + (f x)⁻¹) =
      fun x ↦ (A ^ 2)⁻¹ * f x - (fun _ ↦ 2 / A) x + (f x)⁻¹ := by funext x; ring
  rw [hg_eq, h1, cellAvg_add ((hf_int.const_mul _).sub hconst_int) hinv_int,
    cellAvg_sub (hf_int.const_mul _) hconst_int, cellAvg_const_mul,
    cellAvg_const hL.ne' (2 / A)] at havg_pos
  have hlt : 1 / A < cellAvg L (fun x ↦ (f x)⁻¹) := by
    have hA2 : (A ^ 2)⁻¹ * A - 2 / A = -(1 / A) := by field_simp [hA_pos.ne']; ring
    change 0 < (A ^ 2)⁻¹ * A - 2 / A + cellAvg L (fun x ↦ (f x)⁻¹) at havg_pos
    linarith
  simpa [one_div, mul_inv_cancel₀ hA_pos.ne'] using mul_lt_mul_of_pos_left hlt hA_pos

/-- Key Cauchy--Schwarz inequality for the fictitious medium (`main.tex:683`):
`⟨s / (s^2 - c^2)⟩^2 ≤ ⟨ρ̄⟩ ⟨1 / k̄⟩`. -/
theorem cellAvg_soundSpeed_div_sq_le_fictitious {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) ^ 2 ≤
      cellAvg L (fictitiousDensity k ρ c) * cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹) := by
  let a : ℝ → ℝ := fun x ↦ Real.sqrt (fictitiousDensity k ρ c x)
  let b : ℝ → ℝ := fun x ↦ Real.sqrt ((fictitiousStiff k ρ c x)⁻¹)
  have hcs := cellAvg_mul_sq_le hL
    (continuousOn_fictitiousDensity hk_cont hρ_cont hk_pos hρ_pos hc).sqrt
    (continuousOn_fictitiousStiff_inv hk_cont hρ_cont hk_pos hρ_pos hc).sqrt
  have hmul : cellAvg L (fun x ↦ a x * b x) =
      cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) :=
    cellAvg_congr_Icc hL.le fun x hx ↦ by
      have hk_p := hk_pos x hx; have hρ_p := hρ_pos x hx
      have hs_p := localSoundSpeed_pos hk_p hρ_p
      have hdiff := sq_sub_sq_pos_of_abs_lt hk_p hρ_p (hc x hx)
      have hkrho : ρ x / k x = (localSoundSpeed k ρ x ^ 2)⁻¹ := by
        rw [sq_localSoundSpeed hk_p.le hρ_p]; field_simp [hk_p.ne', hρ_p.ne']
      have hprod : fictitiousDensity k ρ c x * (fictitiousStiff k ρ c x)⁻¹ =
          (localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) ^ 2 := by
        rw [fictitiousDensity_apply, fictitiousStiff_apply]
        calc
          ρ x * localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) *
              (k x * (localSoundSpeed k ρ x ^ 2 - c ^ 2) / localSoundSpeed k ρ x ^ 2)⁻¹
              = (ρ x / k x) * (localSoundSpeed k ρ x ^ 2) ^ 2 /
                  (localSoundSpeed k ρ x ^ 2 - c ^ 2) ^ 2 := by
                field_simp [hk_p.ne', hρ_p.ne', hs_p.ne', hdiff.ne']
          _ = (localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) ^ 2 := by
                rw [hkrho]; field_simp [hs_p.ne', hdiff.ne']
      dsimp only [a, b]
      rw [← Real.sqrt_mul (by rw [fictitiousDensity_apply]; positivity), hprod,
        Real.sqrt_sq (div_nonneg hs_p.le hdiff.le)]
  have ha2 : cellAvg L (fun x ↦ a x ^ 2) = cellAvg L (fictitiousDensity k ρ c) :=
    cellAvg_congr_Icc hL.le fun x hx ↦ by
      dsimp only [a]; rw [Real.sq_sqrt]; rw [fictitiousDensity_apply]
      exact div_nonneg (mul_nonneg (hρ_pos x hx).le (sq_nonneg _))
        (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)).le
  have hb2 : cellAvg L (fun x ↦ b x ^ 2) = cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹) :=
    cellAvg_congr_Icc hL.le fun x hx ↦ by
      dsimp only [b]; rw [Real.sq_sqrt]; rw [fictitiousStiff_apply]
      exact inv_nonneg.2 (div_nonneg (mul_nonneg (hk_pos x hx).le
        (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)).le) (sq_nonneg _))
  rwa [hmul, ha2, hb2] at hcs

/-- Strict sub-unity bound `ŝ * |⟨c / (s^2 - c^2)⟩| < 1` in the subsonic regime `|c| < min s`. -/
theorem fictitiousAcousticSpeed_mul_abs_lt_one {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    fictitiousAcousticSpeed k ρ L c *
      |cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))| < 1 := by
  have hs_cont := continuousOn_localSoundSpeed hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
  have hden_cont := continuousOn_sq_sub_sq c hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
  have hden_ne : ∀ x ∈ Set.Icc 0 L, localSoundSpeed k ρ x ^ 2 - c ^ 2 ≠ 0 := fun x hx ↦
    (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)).ne'
  have hstep1 : |cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))| ≤
      cellAvg L (fun x ↦ |c| / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) :=
    (abs_cellAvg_le hL (continuousOn_const.div₀ hden_cont hden_ne)).trans_eq
      (cellAvg_congr_Icc hL.le fun x hx ↦ by
        change |c / _| = |c| / _
        rw [abs_div, abs_of_pos (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx))])
  have hstep2 : cellAvg L (fun x ↦ |c| / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) <
      cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) :=
    cellAvg_lt_of_lt hL (continuousOn_const.div₀ hden_cont hden_ne)
      (hs_cont.div₀ hden_cont hden_ne)
      fun x hx ↦ div_lt_div_of_pos_right (hc x hx)
        (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx))
  have hsHat_pos := fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc
  have hsHat_sq := fictitiousAcousticSpeed_sq hL hk_pos hρ_pos hc
  have hcs := cellAvg_soundSpeed_div_sq_le_fictitious hL hk_cont hρ_cont hk_pos hρ_pos hc
  have hsHat_mul_le :
      fictitiousAcousticSpeed k ρ L c *
        cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, hsHat_sq, one_pow]
    have hprod_pos : 0 < cellAvg L (fictitiousDensity k ρ c) *
        cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹) := by
      have hsqp := sq_pos_of_pos hsHat_pos; rw [hsHat_sq] at hsqp; exact inv_pos.1 hsqp
    exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hprod_pos.le)).trans_eq
      (inv_mul_cancel₀ hprod_pos.ne')
  exact (mul_lt_mul_of_pos_left (lt_of_le_of_lt hstep1 hstep2) hsHat_pos).trans_le hsHat_mul_le

/-- Positivity of the denominator `1 + ŝ ⟨c / (s^2 - c^2)⟩` of `modulatedAcousticPlus`. -/
theorem modulatedAcousticPlus_denom_pos {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    0 < 1 + fictitiousAcousticSpeed k ρ L c *
      cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by
  have hle : |fictitiousAcousticSpeed k ρ L c *
      cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))| < 1 := by
    rw [abs_mul, abs_of_pos (fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc)]
    exact fictitiousAcousticSpeed_mul_abs_lt_one hL hk_cont hρ_cont hk_pos hρ_pos hc
  linarith [(abs_lt.1 hle).1]

/-- Positivity of the denominator `1 - ŝ ⟨c / (s^2 - c^2)⟩` of `modulatedAcousticMinus`. -/
theorem modulatedAcousticMinus_denom_pos {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    0 < 1 - fictitiousAcousticSpeed k ρ L c *
      cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by
  have hle : |fictitiousAcousticSpeed k ρ L c *
      cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))| < 1 := by
    rw [abs_mul, abs_of_pos (fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc)]
    exact fictitiousAcousticSpeed_mul_abs_lt_one hL hk_cont hρ_cont hk_pos hρ_pos hc
  linarith [(abs_lt.1 hle).2]

/-- Strict positivity of `s_+` for `0 ≤ c < min s`. -/
theorem modulatedAcousticPlus_pos {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L) (hc0 : 0 ≤ c)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, c < localSoundSpeed k ρ x) :
    0 < modulatedAcousticPlus k ρ L c := by
  have hc_abs : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x := fun x hx ↦ by
    rw [abs_of_nonneg hc0]; exact hc x hx
  rw [modulatedAcousticPlus_apply]
  refine div_pos ?_ (modulatedAcousticPlus_denom_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs)
  have hsHat_pos := fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs
  have havg_pos :
      0 < cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) :=
    cellAvg_pos hL
      (((continuousOn_localSoundSpeed hk_cont hρ_cont
        (fun x hx ↦ (hρ_pos x hx).ne')).fun_pow 2).div₀
        (continuousOn_sq_sub_sq c hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne'))
        (fun x hx ↦ (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx)).ne'))
      (fun x hx ↦ div_pos (pow_pos (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)) 2)
        (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx)))
  linarith [mul_pos hsHat_pos havg_pos]

/-- Ordering `s_- < s_+` in the subsonic regime `0 ≤ c < min s`. -/
theorem modulatedAcousticMinus_lt_modulatedAcousticPlus {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hc0 : 0 ≤ c) (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, c < localSoundSpeed k ρ x) :
    modulatedAcousticMinus k ρ L c < modulatedAcousticPlus k ρ L c := by
  have hc_abs : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x := fun x hx ↦ by
    rw [abs_of_nonneg hc0]; exact hc x hx
  have hdp := modulatedAcousticPlus_denom_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs
  have hdm := modulatedAcousticMinus_denom_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs
  have hsHat_pos := fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs
  set A := cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  set B := cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  have hA_gt_cB : c * B < A := by
    have hden := continuousOn_sq_sub_sq c hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
    have hs := continuousOn_localSoundSpeed hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
    have hne : ∀ x ∈ Set.Icc 0 L, localSoundSpeed k ρ x ^ 2 - c ^ 2 ≠ 0 := fun x hx ↦
      (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx)).ne'
    have hlt := cellAvg_lt_of_lt hL ((continuousOn_const (c := c ^ 2)).div₀ hden hne)
      ((hs.fun_pow 2).div₀ hden hne)
      fun x hx ↦ div_lt_div_of_pos_right
        (by nlinarith [sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx)])
        (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx))
    rwa [cellAvg_sq_div_sq_sub_sq] at hlt
  rw [modulatedAcousticMinus_apply, modulatedAcousticPlus_apply]
  change (c - fictitiousAcousticSpeed k ρ L c * A) / (1 - fictitiousAcousticSpeed k ρ L c * B) <
    (c + fictitiousAcousticSpeed k ρ L c * A) / (1 + fictitiousAcousticSpeed k ρ L c * B)
  rw [div_lt_div_iff₀ hdm hdp]
  linarith [mul_pos (mul_pos two_pos hsHat_pos) (sub_pos.2 hA_gt_cB)]

end AcousticGroupVelocities

end

end Papers.arxiv_2211_06294
