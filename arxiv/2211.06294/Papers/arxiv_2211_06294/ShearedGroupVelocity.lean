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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2211_06294.ContinuumDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unit-Cell Average Helpers, Group-Velocity Shearing, and Parity Breaking

This module formalizes unit-cell integral API on `[0, L]` and Section 4.4 (lines 654--675) of
Nassar, Norris, and Huang (`arXiv:2211.06294v1`) under standard Lean axioms:

1. **Unit-cell average and subsonic regularity helpers**:
   linearity, positivity, monotonicity, congruence on `[0, L]`, triangle inequality
   `abs_cellAvg_le`, continuity and positive minimum `exists_min_localSoundSpeed` of
   `localSoundSpeed`, and subsonic regularity of `fictitiousDensity` and `fictitiousStiff`.
2. **Group-velocity shearing and parity breaking (Section 4.4)**:
   `shearedGroupVel`, exact chain-rule `HasDerivAt` formulas for real dispersion branches and
   inverse branches `ω(q)` (`hasDerivAt_realShearedWavenumber`, `hasDerivAt_realShearedFreq`,
   `hasDerivAt_realShearedFreq_of_inv`, `hasDerivAt_realShearedFreq_comp`), the parity-breaking
   algebraic identity `shearedGroupVel_add_neg`, and strict positivity `cellAvg_shearingCoeff_pos`
   of the shearing coefficient `⟨c / (s^2 - c^2)⟩` for `0 < c < min s`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 4.4
(lines 654--675).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Filter Topology

noncomputable section

/-! ### Unit-Cell Average and Subsonic Regularity Helpers -/

/-- Additivity of the unit-cell average `cellAvg L` for integrable functions on `[0, L]`. -/
theorem cellAvg_add {L : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 L)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 L) :
    cellAvg L (fun x ↦ f x + g x) = cellAvg L f + cellAvg L g := by
  simp only [cellAvg_apply]; rw [intervalIntegral.integral_add hf hg, mul_add]

/-- Linearity of `cellAvg L` under subtraction for integrable functions on `[0, L]`. -/
theorem cellAvg_sub {L : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 L)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 L) :
    cellAvg L (fun x ↦ f x - g x) = cellAvg L f - cellAvg L g := by
  simp only [cellAvg_apply]; rw [intervalIntegral.integral_sub hf hg, mul_sub]

/-- Scalar multiplication commutes with the unit-cell average `cellAvg L`. -/
theorem cellAvg_const_mul (L a : ℝ) (f : ℝ → ℝ) :
    cellAvg L (fun x ↦ a * f x) = a * cellAvg L f := by
  simp only [cellAvg_apply, intervalIntegral.integral_const_mul]; ring

/-- Negation commutes with the unit-cell average `cellAvg L`. -/
theorem cellAvg_neg (L : ℝ) (f : ℝ → ℝ) :
    cellAvg L (fun x ↦ -f x) = -cellAvg L f := by
  simpa only [neg_one_mul] using cellAvg_const_mul L (-1) f

/-- Nonnegativity of `cellAvg L f` for functions nonnegative on `[0, L]` (`0 ≤ L`). -/
theorem cellAvg_nonneg {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc 0 L, 0 ≤ f x) :
    0 ≤ cellAvg L f := by
  rw [cellAvg_apply]; exact mul_nonneg (inv_nonneg.2 hL) (intervalIntegral.integral_nonneg hL hf)

/-- Strict positivity of `cellAvg L f` for continuous strictly positive functions on `[0, L]`. -/
theorem cellAvg_pos {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc 0 L)) (hf : ∀ x ∈ Set.Icc 0 L, 0 < f x) :
    0 < cellAvg L f := by
  rw [cellAvg_apply]
  exact mul_pos (inv_pos.2 hL) (intervalIntegral.integral_pos hL hfc
    (fun x hx ↦ (hf x (Set.Ioc_subset_Icc_self hx)).le)
    ⟨0, Set.left_mem_Icc.2 hL.le, hf 0 (Set.left_mem_Icc.2 hL.le)⟩)

/-- Strict positivity of `cellAvg L f` when `f ≥ 0` on `[0, L]` and `0 < f x₀` at some point. -/
theorem cellAvg_pos_of_nonneg_exists {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc 0 L)) (hle : ∀ x ∈ Set.Icc 0 L, 0 ≤ f x)
    (hlt : ∃ x ∈ Set.Icc 0 L, 0 < f x) :
    0 < cellAvg L f := by
  rw [cellAvg_apply]
  exact mul_pos (inv_pos.2 hL)
    (intervalIntegral.integral_pos hL hfc (fun x hx ↦ hle x (Set.Ioc_subset_Icc_self hx)) hlt)

/-- Congruence of `cellAvg L` under pointwise equality on `[0, L]` (`0 ≤ L`). -/
theorem cellAvg_congr_Icc {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Icc 0 L, f x = g x) :
    cellAvg L f = cellAvg L g := by
  rw [cellAvg_apply, cellAvg_apply]; congr 1
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le hL]; exact hfg

/-- Monotonicity of `cellAvg L` for continuous functions ordered pointwise on `[0, L]`. -/
theorem cellAvg_mono_on {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) (hg : ContinuousOn g (Set.Icc 0 L))
    (hfg : ∀ x ∈ Set.Icc 0 L, f x ≤ g x) :
    cellAvg L f ≤ cellAvg L g := by
  rw [cellAvg_apply, cellAvg_apply]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hL
      (hf.intervalIntegrable_of_Icc hL) (hg.intervalIntegrable_of_Icc hL) hfg)
    (inv_nonneg.2 hL)

/-- Strict monotonicity of `cellAvg L` for continuous functions strictly ordered on `[0, L]`. -/
theorem cellAvg_lt_of_lt {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) (hg : ContinuousOn g (Set.Icc 0 L))
    (hfg : ∀ x ∈ Set.Icc 0 L, f x < g x) :
    cellAvg L f < cellAvg L g := by
  have hsub := cellAvg_pos hL (hg.fun_sub hf) (fun x hx ↦ sub_pos.2 (hfg x hx))
  rw [cellAvg_sub (hg.intervalIntegrable_of_Icc hL.le) (hf.intervalIntegrable_of_Icc hL.le)]
    at hsub
  linarith

/-- Triangle inequality `|cellAvg L f| ≤ cellAvg L |f|` for continuous functions on `[0, L]`. -/
theorem abs_cellAvg_le {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    |cellAvg L f| ≤ cellAvg L (fun x ↦ |f x|) := by
  refine abs_le.2 ⟨?_, cellAvg_mono_on hL.le hf hf.abs (fun x _ ↦ le_abs_self (f x))⟩
  rw [← neg_le, ← cellAvg_neg]
  exact cellAvg_mono_on hL.le hf.neg hf.abs (fun x _ ↦ neg_le_abs (f x))

/-- Continuity of `localSoundSpeed k ρ` on `s` when `k, ρ` are continuous and `ρ ≠ 0` on `s`. -/
theorem continuousOn_localSoundSpeed {k ρ : ℝ → ℝ} {s : Set ℝ}
    (hk : ContinuousOn k s) (hρ : ContinuousOn ρ s) (hρ_ne : ∀ x ∈ s, ρ x ≠ 0) :
    ContinuousOn (localSoundSpeed k ρ) s := by
  simpa only [localSoundSpeed_def] using (hk.div₀ hρ hρ_ne).sqrt

/-- Attainment of a strictly positive minimum `smin ≤ localSoundSpeed k ρ x` on `[0, L]`. -/
theorem exists_min_localSoundSpeed {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hk : ContinuousOn k (Set.Icc 0 L)) (hρ : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    ∃ smin > 0, ∀ x ∈ Set.Icc 0 L, smin ≤ localSoundSpeed k ρ x := by
  have hs := continuousOn_localSoundSpeed hk hρ (fun x hx ↦ (hρ_pos x hx).ne')
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hL) hs
  exact ⟨localSoundSpeed k ρ x₀, localSoundSpeed_pos (hk_pos x₀ hx₀) (hρ_pos x₀ hx₀),
    fun x hx ↦ hmin hx⟩

/-- Continuity of `x ↦ localSoundSpeed k ρ x ^ 2 - c ^ 2` on `[0, L]`. -/
theorem continuousOn_sq_sub_sq {k ρ : ℝ → ℝ} {L : ℝ} (c : ℝ)
    (hk : ContinuousOn k (Set.Icc 0 L)) (hρ : ContinuousOn ρ (Set.Icc 0 L))
    (hρ_ne : ∀ x ∈ Set.Icc 0 L, ρ x ≠ 0) :
    ContinuousOn (fun x ↦ localSoundSpeed k ρ x ^ 2 - c ^ 2) (Set.Icc 0 L) :=
  ((continuousOn_localSoundSpeed hk hρ hρ_ne).fun_pow 2).fun_sub continuousOn_const

/-- Subsonic denominator positivity `0 < s(x)^2 - c^2` when `|c| < s(x)`. -/
theorem sq_sub_sq_pos_of_abs_lt {k ρ : ℝ → ℝ} {c x : ℝ}
    (hk : 0 < k x) (hρ : 0 < ρ x) (hc : |c| < localSoundSpeed k ρ x) :
    0 < localSoundSpeed k ρ x ^ 2 - c ^ 2 := by
  have hs_pos := localSoundSpeed_pos hk hρ
  have h1 : -localSoundSpeed k ρ x < |c| :=
    lt_of_lt_of_le (neg_lt_zero.2 hs_pos) (abs_nonneg c)
  have hsq : c ^ 2 < localSoundSpeed k ρ x ^ 2 := by
    rw [← sq_abs c]; exact sq_lt_sq' h1 hc
  linarith

/-- Uniform lower bound `(3 / 4) * smin^2 ≤ s(x)^2 - c^2` for `|c| < smin / 2`. -/
theorem sq_sub_sq_ge_three_quarters {k ρ : ℝ → ℝ} {L smin c x : ℝ}
    (hsmin_pos : 0 < smin) (hsmin : ∀ y ∈ Set.Icc 0 L, smin ≤ localSoundSpeed k ρ y)
    (hc : |c| < smin / 2) (hx : x ∈ Set.Icc 0 L) :
    (3 / 4 : ℝ) * smin ^ 2 ≤ localSoundSpeed k ρ x ^ 2 - c ^ 2 := by
  have hsq1 : smin ^ 2 ≤ localSoundSpeed k ρ x ^ 2 :=
    sq_le_sq' (by linarith [hsmin_pos, hsmin x hx]) (hsmin x hx)
  have hsq2 : c ^ 2 ≤ (smin / 2) ^ 2 := by
    rw [← sq_abs c]; exact sq_le_sq' (by linarith [abs_nonneg c]) hc.le
  linarith

/-- Continuity of the fictitious density `fictitiousDensity k ρ c` on `[0, L]` for `|c| < s`. -/
theorem continuousOn_fictitiousDensity {k ρ : ℝ → ℝ} {L c : ℝ}
    (hk : ContinuousOn k (Set.Icc 0 L)) (hρ : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    ContinuousOn (fictitiousDensity k ρ c) (Set.Icc 0 L) := by
  have hs := continuousOn_localSoundSpeed hk hρ (fun x hx ↦ (hρ_pos x hx).ne')
  have hden := continuousOn_sq_sub_sq c hk hρ (fun x hx ↦ (hρ_pos x hx).ne')
  simpa only [fictitiousDensity_def] using (hρ.fun_mul (hs.fun_pow 2)).div₀ hden
    (fun x hx ↦ (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)).ne')

/-- Continuity of `(fictitiousStiff k ρ c ·)⁻¹` on `[0, L]` in the subsonic regime `|c| < s`. -/
theorem continuousOn_fictitiousStiff_inv {k ρ : ℝ → ℝ} {L c : ℝ}
    (hk : ContinuousOn k (Set.Icc 0 L)) (hρ : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    ContinuousOn (fun x ↦ (fictitiousStiff k ρ c x)⁻¹) (Set.Icc 0 L) := by
  have hs := continuousOn_localSoundSpeed hk hρ (fun x hx ↦ (hρ_pos x hx).ne')
  have hden := continuousOn_sq_sub_sq c hk hρ (fun x hx ↦ (hρ_pos x hx).ne')
  have hstiff : ContinuousOn (fictitiousStiff k ρ c) (Set.Icc 0 L) := by
    simpa only [fictitiousStiff_def] using (hk.fun_mul hden).div₀ (hs.fun_pow 2)
      (fun x hx ↦ pow_ne_zero 2 (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)).ne')
  refine hstiff.inv₀ (fun x hx ↦ ?_)
  rw [fictitiousStiff_apply]
  have hdiff_ne := (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)).ne'
  exact div_ne_zero (mul_ne_zero (hk_pos x hx).ne' hdiff_ne)
    (pow_ne_zero 2 (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)).ne')

/-- Evaluation `⟨s^2 / (s^2 - 0^2)⟩ = 1` at `c = 0` for positive `k, ρ` on `[0, L]`. -/
theorem cellAvg_soundSq_div_zero {k ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - 0 ^ 2)) = 1 := by
  calc
    cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - 0 ^ 2))
        = cellAvg L (fun _ ↦ (1 : ℝ)) := cellAvg_congr_Icc hL.le fun x hx ↦ by
          have hs := (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx)).ne'
          rw [zero_pow two_ne_zero, sub_zero, div_self (pow_ne_zero 2 hs)]
    _ = 1 := cellAvg_const hL.ne' 1

/-- Vanishing of the shearing average `⟨0 / (s^2 - 0^2)⟩ = 0` at `c = 0`. -/
theorem cellAvg_shearCoeff_zero (k ρ : ℝ → ℝ) (L : ℝ) :
    cellAvg L (fun x ↦ (0 : ℝ) / (localSoundSpeed k ρ x ^ 2 - 0 ^ 2)) = 0 := by
  simp [cellAvg_apply]

/-! ### Section 4.4: Group-Velocity Shearing and Parity Breaking -/

section GroupVelocityShearing

/-- Sheared group velocity of a dispersion branch `Ω(Q)` with local slope `vG = dΩ/dQ`:
`dω/dq = c + vG / (1 + ⟨c / (s^2 - c^2)⟩ * vG)`. -/
def shearedGroupVel (k ρ : ℝ → ℝ) (L c vG : ℝ) : ℝ :=
  c + vG / (1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG)

theorem shearedGroupVel_def (k ρ : ℝ → ℝ) (L c : ℝ) :
    shearedGroupVel k ρ L c = fun vG ↦
      c + vG / (1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG) := by
  rfl

@[simp, grind =] theorem shearedGroupVel_apply (k ρ : ℝ → ℝ) (L c vG : ℝ) :
    shearedGroupVel k ρ L c vG =
      c + vG / (1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG) := by
  rfl

/-- Exact algebraic relation `⟨c^2 / (s^2 - c^2)⟩ = c * ⟨c / (s^2 - c^2)⟩`. -/
theorem cellAvg_sq_div_sq_sub_sq (k ρ : ℝ → ℝ) (L c : ℝ) :
    cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
      c * cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by
  have hfun : (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
      fun x ↦ c * (c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by
    funext x; ring
  rw [hfun, cellAvg_const_mul]

/-- Along a differentiable dispersion branch `Q ↦ Ω Q` with `HasDerivAt Ω vG Q₀`, the real
sheared wavenumber `q(Q) = realShearedWavenumber k ρ L c (Ω Q) Q` has derivative
`1 + ⟨c / (s^2 - c^2)⟩ * vG` at `Q₀`. -/
theorem hasDerivAt_realShearedWavenumber {k ρ Ω : ℝ → ℝ} {L c vG Q₀ : ℝ}
    (hΩ : HasDerivAt Ω vG Q₀) :
    HasDerivAt (fun Q ↦ realShearedWavenumber k ρ L c (Ω Q) Q)
      (1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG) Q₀ := by
  set α := cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  have hfun : (fun Q ↦ realShearedWavenumber k ρ L c (Ω Q) Q) = fun Q ↦ Q + Ω Q * α := by
    funext Q; rw [realShearedWavenumber_apply]
  rw [hfun]
  convert (hasDerivAt_id' Q₀).fun_add (hΩ.mul_const α) using 1; ring

/-- Along a differentiable dispersion branch `Q ↦ Ω Q` with `HasDerivAt Ω vG Q₀`, the real
sheared frequency `ω(Q) = realShearedFreq k ρ L c (Ω Q) Q` has derivative
`vG * (1 + ⟨c^2 / (s^2 - c^2)⟩) + c` at `Q₀`. -/
theorem hasDerivAt_realShearedFreq {k ρ Ω : ℝ → ℝ} {L c vG Q₀ : ℝ}
    (hΩ : HasDerivAt Ω vG Q₀) :
    HasDerivAt (fun Q ↦ realShearedFreq k ρ L c (Ω Q) Q)
      (vG * (1 + cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) + c) Q₀ := by
  set β := cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  have hfun : (fun Q ↦ realShearedFreq k ρ L c (Ω Q) Q) = fun Q ↦ Ω Q * (1 + β) + c * Q := by
    funext Q; rw [realShearedFreq_apply]; ring
  rw [hfun]
  convert (hΩ.mul_const (1 + β)).fun_add ((hasDerivAt_id' Q₀).const_mul c) using 1; ring

/-- Exact group-velocity ratio `ω'(Q₀) / q'(Q₀) = shearedGroupVel k ρ L c vG` along a branch
`Q ↦ Ω Q` with `HasDerivAt Ω vG Q₀`, whenever `1 + ⟨c / (s^2 - c^2)⟩ * vG ≠ 0`. -/
theorem shearedGroupVel_eq_div_deriv {k ρ : ℝ → ℝ} (L c vG : ℝ)
    (hden : 1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG ≠ 0) :
    (vG * (1 + cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) + c) /
      (1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG) =
      shearedGroupVel k ρ L c vG := by
  rw [shearedGroupVel_apply, cellAvg_sq_div_sq_sub_sq]
  set α := cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  have hden' : 1 + α * vG ≠ 0 := hden
  rw [eq_comm, add_div' _ _ _ hden']
  congr 1; ring

/-- Inverse-branch chain rule: if `(Q_of_q, Ω_of_q)` locally parameterizes `realShearedWavenumber`
by `q` near `q₀` (`realShearedWavenumber k ρ L c (Ω_of_q q) (Q_of_q q) = q`) with
`HasDerivAt Q_of_q Q' q₀` and `HasDerivAt Ω_of_q (vG * Q') q₀` (e.g., `Ω_of_q = Ω ∘ Q_of_q`),
and `1 + ⟨c / (s^2 - c^2)⟩ * vG ≠ 0`, then `ω(q)` satisfies
`HasDerivAt (fun q ↦ realShearedFreq k ρ L c (Ω_of_q q) (Q_of_q q))
  (shearedGroupVel k ρ L c vG) q₀`. -/
theorem hasDerivAt_realShearedFreq_of_inv {k ρ Q_of_q Ω_of_q : ℝ → ℝ} {L c vG Q' q₀ : ℝ}
    (hQ : HasDerivAt Q_of_q Q' q₀) (hΩ : HasDerivAt Ω_of_q (vG * Q') q₀)
    (hinv : ∀ᶠ q in 𝓝 q₀, realShearedWavenumber k ρ L c (Ω_of_q q) (Q_of_q q) = q)
    (hden : 1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG ≠ 0) :
    HasDerivAt (fun q ↦ realShearedFreq k ρ L c (Ω_of_q q) (Q_of_q q))
      (shearedGroupVel k ρ L c vG) q₀ := by
  set α := cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  have hq : HasDerivAt (fun q ↦ realShearedWavenumber k ρ L c (Ω_of_q q) (Q_of_q q))
      (Q' * (1 + α * vG)) q₀ := by
    have hfun : (fun q ↦ realShearedWavenumber k ρ L c (Ω_of_q q) (Q_of_q q)) =
        fun q ↦ Q_of_q q + Ω_of_q q * α := by funext q; rw [realShearedWavenumber_apply]
    rw [hfun]; convert hQ.fun_add (hΩ.mul_const α) using 1; ring
  have hq_one : Q' * (1 + α * vG) = 1 :=
    hq.unique ((hasDerivAt_id q₀).congr_of_eventuallyEq hinv)
  have hω : HasDerivAt (fun q ↦ realShearedFreq k ρ L c (Ω_of_q q) (Q_of_q q))
      (vG * Q' * (1 + c * α) + c * Q') q₀ := by
    have hfun : (fun q ↦ realShearedFreq k ρ L c (Ω_of_q q) (Q_of_q q)) =
        fun q ↦ Ω_of_q q * (1 + c * α) + c * Q_of_q q := by
      funext q; rw [realShearedFreq_apply, cellAvg_sq_div_sq_sub_sq]; ring
    rw [hfun]; exact (hΩ.mul_const (1 + c * α)).fun_add (hQ.const_mul c)
  have hval : vG * Q' * (1 + c * α) + c * Q' = shearedGroupVel k ρ L c vG := by
    rw [shearedGroupVel_apply, eq_inv_of_mul_eq_one_left hq_one]
    change vG * (1 + α * vG)⁻¹ * (1 + c * α) + c * (1 + α * vG)⁻¹ = c + vG / (1 + α * vG)
    field_simp [show 1 + vG * α ≠ 0 by rwa [mul_comm]]; ring
  rwa [hval] at hω

/-- Composed inverse-branch specialization: if `Ω_of_q = Ω ∘ Q_of_q` with
`HasDerivAt Ω vG (Q_of_q q₀)` and `HasDerivAt Q_of_q Q' q₀`, then the sheared frequency has
derivative `shearedGroupVel k ρ L c vG` at `q₀`. -/
theorem hasDerivAt_realShearedFreq_comp {k ρ Ω Q_of_q : ℝ → ℝ} {L c vG Q' q₀ : ℝ}
    (hQ : HasDerivAt Q_of_q Q' q₀) (hΩ : HasDerivAt Ω vG (Q_of_q q₀))
    (hinv : ∀ᶠ q in 𝓝 q₀, realShearedWavenumber k ρ L c (Ω (Q_of_q q)) (Q_of_q q) = q)
    (hden : 1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG ≠ 0) :
    HasDerivAt (fun q ↦ realShearedFreq k ρ L c (Ω (Q_of_q q)) (Q_of_q q))
      (shearedGroupVel k ρ L c vG) q₀ :=
  hasDerivAt_realShearedFreq_of_inv hQ (hΩ.comp q₀ hQ) hinv hden

/-- Exact parity-breaking sum identity for symmetric fictitious slopes `±vG`:
`shearedGroupVel k ρ L c vG + shearedGroupVel k ρ L c (-vG) =
  2 * (c - α * (1 + c * α) * vG^2) / ((1 + α * vG) * (1 - α * vG))`
where `α = ⟨c / (s^2 - c^2)⟩`. -/
theorem shearedGroupVel_add_neg (k ρ : ℝ → ℝ) (L c vG : ℝ)
    (h1 : 1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG ≠ 0)
    (h2 : 1 - cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG ≠ 0) :
    let α := cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))
    shearedGroupVel k ρ L c vG + shearedGroupVel k ρ L c (-vG) =
      2 * (c - α * (1 + c * α) * vG ^ 2) / ((1 + α * vG) * (1 - α * vG)) := by
  intro α
  rw [shearedGroupVel_apply, shearedGroupVel_apply]
  have h2' : 1 + α * (-vG) = 1 - α * vG := by ring
  rw [show 1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * (-vG) = 1 - α * vG
    from h2']
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  calc
    (c + vG / (1 + α * vG) + (c + -vG / (1 - α * vG))) * ((1 + α * vG) * (1 - α * vG))
        = 2 * c * (1 + α * vG) * (1 - α * vG) +
            (vG / (1 + α * vG) * (1 + α * vG)) * (1 - α * vG) -
            (vG / (1 - α * vG) * (1 - α * vG)) * (1 + α * vG) := by ring
    _ = 2 * c * (1 + α * vG) * (1 - α * vG) + vG * (1 - α * vG) - vG * (1 + α * vG) := by
          rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2]
    _ = 2 * (c - α * (1 + c * α) * vG ^ 2) := by ring

/-- Parity breaking (`v_+(vG) ≠ -v_-(-vG)`) holds whenever `c - α * (1 + c * α) * vG^2 ≠ 0`. -/
theorem shearedGroupVel_add_neg_ne_zero (k ρ : ℝ → ℝ) (L c vG : ℝ)
    (h1 : 1 + cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG ≠ 0)
    (h2 : 1 - cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * vG ≠ 0)
    (hnum : c - cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) *
      (1 + c * cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) * vG ^ 2 ≠ 0) :
    shearedGroupVel k ρ L c vG + shearedGroupVel k ρ L c (-vG) ≠ 0 := by
  rw [shearedGroupVel_add_neg k ρ L c vG h1 h2]
  exact div_ne_zero (mul_ne_zero two_ne_zero hnum) (mul_ne_zero h1 h2)

/-- Strict positivity of `⟨c / (s^2 - c^2)⟩` for subsonic positive modulation speed `0 < c`. -/
theorem cellAvg_shearingCoeff_pos {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L) (hc0 : 0 < c)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, c < localSoundSpeed k ρ x) :
    0 < cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by
  have hc_abs : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x := fun x hx ↦ by
    rw [abs_of_pos hc0]; exact hc x hx
  have hden := continuousOn_sq_sub_sq c hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
  exact cellAvg_pos hL (continuousOn_const.div₀ hden
    (fun x hx ↦ (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx)).ne'))
    (fun x hx ↦ div_pos hc0 (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx)))

end GroupVelocityShearing

end

end Papers.arxiv_2211_06294
