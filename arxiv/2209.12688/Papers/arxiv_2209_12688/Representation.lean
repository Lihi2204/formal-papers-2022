module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "Univalency of
   certain transform of univalent functions", arXiv:2209.12688,
   https://arxiv.org/abs/2209.12688. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2209_12688.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.UnivalentFunctions.Dieudonne
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Schwarz Representation and Class $\mathcal{U}$ Transform Radii (`arXiv:2209.12688`)

This module formalizes the Schwarz representation formulas, the half-modulus radius properties
and sharpness for $f \in \mathcal{U}$, and the critical class-$\mathcal{U}$ radius on the range
$\frac{5}{4} \le |a_2| \le 2$ from M. Obradović and N. Tuneski, *"Univalency of certain transform
of univalent functions"* (`arXiv:2209.12688`, proved under standard Lean axioms).

## Main declarations

* `exists_schwarzMap_invRatio_eq_of_isAksentievClassU`,
  `exists_schwarzMap_obradovicTuneskiTransform_eq`: Schwarz representations of `invRatio f` and
  `obradovicTuneskiTransform f` for `f ∈ Complex.IsAksentievClassU`.
* `norm_a2_le_two_of_isAksentievClassU`: Bieberbach bound `‖Complex.taylorCoeffZero f 2‖ ≤ 2` for
  `f ∈ Complex.IsAksentievClassU`.
* `theoremA_partA`, `theoremA_partB_norm_logDeriv_sub_one_lt`, `theoremA_partB`,
  `theoremA_partC`, `theoremA_bestPossible`: bounded turning, logarithmic-derivative starlikeness,
  class-$\mathcal{U}$ membership on `|z| < ‖a₂‖ / 2`, and best-possible sharpness.
* `theorem1Radius`, `theorem1Radius_pos`, `theorem1Radius_lt_one`, `theorem1AuxPhi`, `theorem1`,
  `exists_theorem1_applicable`: the critical radius
  $\sqrt{(1 - |a_2| + \sqrt{|a_2|^2 + 2|a_2| - 3}) / 2}$ and membership of
  `obradovicTuneskiTransform f` in class $\mathcal{U}$ for $\frac{5}{4} \le |a_2| \le 2$.

## Source correspondence

In `main.tex`:

* `\label{eq 3}`, `\label{eq 4}` (`main.tex:243-252`):
  `exists_schwarzMap_invRatio_eq_of_isAksentievClassU`,
  `exists_schwarzMap_obradovicTuneskiTransform_eq`.
* Theorem A (`main.tex:229-238`): `norm_a2_le_two_of_isAksentievClassU`, `theoremA_partA`,
  `theoremA_partB_norm_logDeriv_sub_one_lt`, `theoremA_partB`, `theoremA_partC`,
  `theoremA_bestPossible`.
* `\label{th 1}`, `\label{eq 6}` (`main.tex:262-305`): `theorem1Radius`, `theorem1Radius_pos`,
  `theorem1Radius_lt_one`, `theorem1AuxPhi`, `theorem1AuxPhi_le_max`, `theorem1`,
  `exists_theorem1_applicable`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set PaperLib
open scoped Topology

namespace Papers.arxiv_2209_12688

/-! ### Schwarz representations for `Complex.IsAksentievClassU` -/

section SchwarzRepresentation

private lemma exists_schwarzMap_invRatio_strong {f : ℂ → ℂ}
    (hf : Complex.IsAksentievClassU f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        invRatio f z = 1 - Complex.taylorCoeffZero f 2 * z - z * ω z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, uOperator f z = z ^ 2 * deriv ω z := by
  have hfA : Complex.IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let q : ℂ → ℂ := invRatio f
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0_mem
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    differentiableOn_invRatio hfA fun _ hz ↦ hf.dslope_ne_zero hz
  have hq0 : q 0 = 1 := invRatio_zero_of_deriv_zero_eq_one hfA.deriv_zero
  have hdq0 : deriv q 0 = -a₂ := by
    rw [← Complex.taylorCoeffZero_one, taylorCoeffZero_invRatio_one hfA]
  let ψ : ℂ → ℂ := fun z ↦ 1 - a₂ * z - q z
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    ((differentiableOn_const 1).sub
      ((differentiableOn_const a₂).mul differentiableOn_id)).sub hq_diff
  have hψ0 : ψ 0 = 0 := by simp [ψ, hq0]
  have hdψ0 : deriv ψ 0 = 0 := by
    have hq_at0 := (hq_diff.differentiableAt h0_nhds).hasDerivAt
    have hψ_at0 : HasDerivAt ψ (0 - a₂ * 1 - deriv q 0) 0 :=
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
        ((hasDerivAt_id (0 : ℂ)).const_mul a₂)).sub hq_at0
    rw [hψ_at0.deriv, hdq0]
    ring
  let ω : ℂ → ℂ := dslope ψ 0
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope h0_nhds).mpr hψ_diff
  have hω0 : ω 0 = 0 := by dsimp only [ω]; rw [dslope_same, hdψ0]
  have hq_decomp : ∀ w : ℂ, q w = 1 - a₂ * w - w * ω w := fun w ↦ by
    have hs := sub_smul_dslope ψ 0 w
    rw [sub_zero, smul_eq_mul, hψ0, sub_zero] at hs
    change w * ω w = 1 - a₂ * w - q w at hs
    linear_combination hs
  have huOp : ∀ z ∈ Metric.ball (0 : ℂ) 1, uOperator f z = z ^ 2 * deriv ω z := fun z hz ↦ by
    let p : ℂ → ℂ := dslope f 0
    have hpz_ne : p z ≠ 0 := hf.dslope_ne_zero hz
    have hp_d := (hfA.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hf_d : HasDerivAt f (1 * p z + z * deriv p z) z :=
      ((hasDerivAt_id z).fun_mul hp_d).congr_of_eventuallyEq
        (Eventually.of_forall hfA.eq_mul_dslope)
    have hω_d := (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hq_d2 : HasDerivAt q (0 - a₂ * 1 - (1 * ω z + z * deriv ω z)) z :=
      (((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul a₂)).sub
        ((hasDerivAt_id z).fun_mul hω_d)).congr_of_eventuallyEq
        (Eventually.of_forall hq_decomp)
    have hdq_eq : -deriv p z / (p z) ^ 2 = -a₂ - ω z - z * deriv ω z := by
      linear_combination (hp_d.inv hpz_ne).unique hq_d2
    have hstep : deriv f z / (p z) ^ 2 = q z - z * (-deriv p z / (p z) ^ 2) := by
      rw [hf_d.deriv, one_mul]
      dsimp only [q, p]
      rw [invRatio_apply]
      field_simp [hpz_ne]
      ring
    rw [uOperator_apply, show dslope f 0 z = p z from rfl, hstep, hdq_eq, hq_decomp z]
    ring
  let Φ : ℂ → ℂ := fun z ↦ z ^ 2 * deriv ω z
  let Φ₁ : ℂ → ℂ := fun z ↦ z * deriv ω z
  have hω'_diff : DifferentiableOn ℂ (deriv ω) (Metric.ball 0 1) := hω_diff.deriv isOpen_ball
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) :=
    (differentiableOn_id.pow 2).mul hω'_diff
  have hΦ₁_diff : DifferentiableOn ℂ Φ₁ (Metric.ball 0 1) := differentiableOn_id.mul hω'_diff
  have hΦ_maps : MapsTo Φ (Metric.ball 0 1) (Metric.closedBall (Φ 0) 1) := fun z hz ↦ by
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rw [hΦ0, mem_closedBall_zero_iff]
    dsimp only [Φ]
    rw [← huOp z hz, uOperator_apply]
    exact (hf.norm_deriv_div_dslope_sq_sub_one_lt hz).le
  have hdΦ_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope Φ 0 z = Φ₁ z := fun z _ ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [dslope_same]
      have hd0 : HasDerivAt Φ 0 0 :=
        (((hasDerivAt_id (0 : ℂ)).pow 2).fun_mul
          (hω'_diff.differentiableAt h0_nhds).hasDerivAt).congr_deriv (by simp)
      rw [hd0.deriv]
      simp [Φ₁]
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp only [Φ, Φ₁, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero]
      field_simp [hz0]
  have hΦ₁_maps : MapsTo Φ₁ (Metric.ball 0 1) (Metric.closedBall (Φ₁ 0) 1) := fun z hz ↦ by
    have hΦ₁0 : Φ₁ 0 = 0 := by simp [Φ₁]
    rw [hΦ₁0, mem_closedBall_zero_iff, ← hdΦ_eq z hz]
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hΦ_diff hΦ_maps hz
  have hdΦ₁_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope Φ₁ 0 z = deriv ω z := fun z _ ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [dslope_same]
      exact (((hasDerivAt_id (0 : ℂ)).fun_mul
        (hω'_diff.differentiableAt h0_nhds).hasDerivAt).congr_deriv (by simp)).deriv
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp only [Φ₁, zero_mul, sub_zero]
      field_simp [hz0]
  have hderivω_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1 := fun z hz ↦ by
    rw [← hdΦ₁_eq z hz]
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hΦ₁_diff hΦ₁_maps hz
  have hω_maps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    have hnorm : ‖ω z - ω 0‖ ≤ 1 * ‖z - 0‖ :=
      (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun w hw ↦ hω_diff.differentiableAt (isOpen_ball.mem_nhds hw)) hderivω_le h0_mem hz
    rw [hω0, sub_zero, sub_zero, one_mul] at hnorm
    exact mem_ball_zero_iff.mpr (hnorm.trans_lt (mem_ball_zero_iff.mp hz))
  exact ⟨ω, Complex.isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω0⟩, hderivω_le,
    fun z _ ↦ hq_decomp z, huOp⟩

/-- Every `f ∈ Complex.IsAksentievClassU` admits a Schwarz map `ω` on `Metric.ball (0 : ℂ) 1`
such that `invRatio f z = 1 - Complex.taylorCoeffZero f 2 * z - z * ω z` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_schwarzMap_invRatio_eq_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : Complex.IsAksentievClassU f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        invRatio f z = 1 - Complex.taylorCoeffZero f 2 * z - z * ω z := by
  obtain ⟨ω, hω, _, hinv, _⟩ := exists_schwarzMap_invRatio_strong hf
  exact ⟨ω, hω, hinv⟩

/-- Every `f ∈ Complex.IsAksentievClassU` with `Complex.taylorCoeffZero f 2 ≠ 0` admits a Schwarz
map `ω` on `Metric.ball (0 : ℂ) 1` such that
`obradovicTuneskiTransform f z = z + (Complex.taylorCoeffZero f 2)⁻¹ * z * ω z` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_schwarzMap_obradovicTuneskiTransform_eq {f : ℂ → ℂ}
    (hf : Complex.IsAksentievClassU f) (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        obradovicTuneskiTransform f z = z + (Complex.taylorCoeffZero f 2)⁻¹ * z * ω z := by
  obtain ⟨ω, hω, hinv⟩ := exists_schwarzMap_invRatio_eq_of_isAksentievClassU hf
  refine ⟨ω, hω, fun z hz ↦ ?_⟩
  rw [obradovicTuneskiTransform_apply, hinv z hz]
  field_simp [ha₂]
  ring

private lemma obradovicTuneskiTransform_deriv_and_dslope {f ω : ℂ → ℂ}
    (hf : Complex.IsAksentievClassU f) (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0)
    (hω : Complex.IsSchwarzMap ω)
    (hinv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      invRatio f z = 1 - Complex.taylorCoeffZero f 2 * z - z * ω z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    obradovicTuneskiTransform f z = z + (Complex.taylorCoeffZero f 2)⁻¹ * z * ω z ∧
      deriv (obradovicTuneskiTransform f) z =
        1 + (Complex.taylorCoeffZero f 2)⁻¹ * (ω z + z * deriv ω z) ∧
      dslope (obradovicTuneskiTransform f) 0 z =
        1 + (Complex.taylorCoeffZero f 2)⁻¹ * ω z := by
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let g : ℂ → ℂ := obradovicTuneskiTransform f
  have hgA : Complex.IsNormalizedAnalytic g :=
    isNormalizedAnalytic_obradovicTuneskiTransform hf.isNormalizedAnalytic
      (fun _ hw ↦ hf.dslope_ne_zero hw) ha₂
  have hge : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w = w + a₂⁻¹ * (w * ω w) := fun w hw ↦ by
    dsimp only [g, a₂]
    rw [obradovicTuneskiTransform_apply, hinv w hw]
    field_simp [ha₂]
    ring
  have hderiv : deriv g z = 1 + a₂⁻¹ * (ω z + z * deriv ω z) := by
    have hev : g =ᶠ[𝓝 z] (fun w : ℂ ↦ w + a₂⁻¹ * (w * ω w)) :=
      (Set.EqOn.eventuallyEq_of_mem hge (isOpen_ball.mem_nhds hz))
    have hω_d := (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hG_d : HasDerivAt (fun w : ℂ ↦ w + a₂⁻¹ * (w * ω w))
        (1 + a₂⁻¹ * (1 * ω z + z * deriv ω z)) z :=
      (hasDerivAt_id z).add (((hasDerivAt_id z).fun_mul hω_d).const_mul a₂⁻¹)
    rw [hev.deriv_eq, hG_d.deriv, one_mul]
  have hdslope : dslope g 0 z = 1 + a₂⁻¹ * ω z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hgA.dslope_zero, hω.map_zero, mul_zero, add_zero]
    · rw [hgA.dslope_eq_div hz0, hge z hz]
      field_simp [hz0, ha₂]
  exact ⟨by simpa only [mul_assoc] using hge z hz, hderiv, hdslope⟩

end SchwarzRepresentation

/-! ### Half-modulus disc radii and best-possible sharpness -/

section HalfModulusRadii

/-- Every function `f ∈ Complex.IsAksentievClassU` satisfies the Bieberbach bound
`‖Complex.taylorCoeffZero f 2‖ ≤ 2`. -/
theorem norm_a2_le_two_of_isAksentievClassU {f : ℂ → ℂ} (hf : Complex.IsAksentievClassU f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ 2 := by
  rw [Complex.taylorCoeffZero_def, show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat]
  exact Complex.norm_iteratedDeriv_two_zero_div_two_le_two hf.isSchlicht

/-- For `f ∈ Complex.IsAksentievClassU` with `a₂ = Complex.taylorCoeffZero f 2 ≠ 0`, the transform
`obradovicTuneskiTransform f` has bounded turning (`|g'(z) - 1| < 1`) on the disc
`|z| < ‖a₂‖ / 2`. -/
theorem theoremA_partA {f : ℂ → ℂ} (hf : Complex.IsAksentievClassU f)
    (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0) :
    IsBoundedTurningOnBall (‖Complex.taylorCoeffZero f 2‖ / 2) (obradovicTuneskiTransform f) := by
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  have ha₂_pos : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂
  have ha₂_le : ‖a₂‖ ≤ 2 := norm_a2_le_two_of_isAksentievClassU hf
  have hr0 : 0 < ‖a₂‖ / 2 := half_pos ha₂_pos
  have hr1 : ‖a₂‖ / 2 ≤ 1 := by linarith
  have hgA : Complex.IsNormalizedAnalytic (obradovicTuneskiTransform f) :=
    isNormalizedAnalytic_obradovicTuneskiTransform hf.isNormalizedAnalytic
      (fun _ hw ↦ hf.dslope_ne_zero hw) ha₂
  obtain ⟨ω, hω, hderivω, hinv, _⟩ := exists_schwarzMap_invRatio_strong hf
  rw [isBoundedTurningOnBall_iff]
  refine ⟨hr0, hr1, hgA, fun z hz ↦ ?_⟩
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1 hz
  obtain ⟨_, hderiv, _⟩ := obradovicTuneskiTransform_deriv_and_dslope hf ha₂ hω hinv hz1
  rw [hderiv, add_sub_cancel_left, norm_mul, norm_inv]
  change ‖a₂‖⁻¹ * ‖ω z + z * deriv ω z‖ < 1
  have htri : ‖ω z + z * deriv ω z‖ ≤ 2 * ‖z‖ := by
    calc
      ‖ω z + z * deriv ω z‖ ≤ ‖ω z‖ + ‖z * deriv ω z‖ := norm_add_le _ _
      _ = ‖ω z‖ + ‖z‖ * ‖deriv ω z‖ := by rw [norm_mul]
      _ ≤ ‖z‖ + ‖z‖ * 1 :=
          add_le_add (hω.norm_le_norm hz1)
            (mul_le_mul_of_nonneg_left (hderivω z hz1) (norm_nonneg z))
      _ = 2 * ‖z‖ := by ring
  have hz_lt : ‖z‖ < ‖a₂‖ / 2 := mem_ball_zero_iff.mp hz
  calc
    ‖a₂‖⁻¹ * ‖ω z + z * deriv ω z‖ ≤ ‖a₂‖⁻¹ * (2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr ha₂_pos.le)
    _ < ‖a₂‖⁻¹ * (2 * (‖a₂‖ / 2)) :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr ha₂_pos)
    _ = 1 := by field_simp [ha₂_pos.ne']

/-- For `f ∈ Complex.IsAksentievClassU` with `a₂ = Complex.taylorCoeffZero f 2 ≠ 0` and any
nonzero `z` in `Metric.ball (0 : ℂ) (‖a₂‖ / 2)`, the transform `g = obradovicTuneskiTransform f`
satisfies `g z ≠ 0` and `‖z * deriv g z / g z - 1‖ < 1`. -/
theorem theoremA_partB_norm_logDeriv_sub_one_lt {f : ℂ → ℂ}
    (hf : Complex.IsAksentievClassU f) (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (‖Complex.taylorCoeffZero f 2‖ / 2)) (hz0 : z ≠ 0) :
    obradovicTuneskiTransform f z ≠ 0 ∧
      ‖z * deriv (obradovicTuneskiTransform f) z / obradovicTuneskiTransform f z - 1‖ < 1 := by
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  have ha₂_pos : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂
  have ha₂_le : ‖a₂‖ ≤ 2 := norm_a2_le_two_of_isAksentievClassU hf
  have hr1 : ‖a₂‖ / 2 ≤ 1 := by linarith
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1 hz
  have hz_lt : ‖z‖ < ‖a₂‖ / 2 := mem_ball_zero_iff.mp hz
  obtain ⟨ω, hω, hderivω, hinv, _⟩ := exists_schwarzMap_invRatio_strong hf
  obtain ⟨hg_eq, hderiv, _⟩ := obradovicTuneskiTransform_deriv_and_dslope hf ha₂ hω hinv hz1
  have hω_le : ‖ω z‖ ≤ ‖z‖ := hω.norm_le_norm hz1
  have hden_pos : 0 < ‖a₂‖ - ‖z‖ := by linarith
  have hden_lb : ‖a₂‖ - ‖z‖ ≤ ‖a₂ + ω z‖ := by
    have h1 : ‖a₂‖ - ‖-ω z‖ ≤ ‖a₂ - -ω z‖ := norm_sub_norm_le a₂ (-ω z)
    rw [norm_neg, sub_neg_eq_add] at h1
    linarith
  have hsum_pos : 0 < ‖a₂ + ω z‖ := lt_of_lt_of_le hden_pos hden_lb
  have hsum_ne : a₂ + ω z ≠ 0 := norm_pos_iff.mp hsum_pos
  have hgz_eq : obradovicTuneskiTransform f z = z * (a₂ + ω z) / a₂ := by
    rw [hg_eq]
    dsimp only [a₂]
    field_simp [ha₂]
  have hgz_ne : obradovicTuneskiTransform f z ≠ 0 := by
    rw [hgz_eq]
    exact div_ne_zero (mul_ne_zero hz0 hsum_ne) ha₂
  refine ⟨hgz_ne, ?_⟩
  have halg :
      z * deriv (obradovicTuneskiTransform f) z / obradovicTuneskiTransform f z - 1 =
        z * deriv ω z / (a₂ + ω z) := by
    rw [hderiv, hgz_eq]
    dsimp only [a₂] at hsum_ne ⊢
    field_simp [hz0, ha₂, hsum_ne]
    ring
  rw [halg, norm_div, norm_mul, div_lt_one hsum_pos]
  calc
    ‖z‖ * ‖deriv ω z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (hderivω z hz1) (norm_nonneg z)
    _ = ‖z‖ := mul_one _
    _ < ‖a₂‖ - ‖z‖ := by linarith
    _ ≤ ‖a₂ + ω z‖ := hden_lb

/-- For `f ∈ Complex.IsAksentievClassU` with `a₂ = Complex.taylorCoeffZero f 2 ≠ 0`, the transform
`obradovicTuneskiTransform f` is starlike univalent on the disc `|z| < ‖a₂‖ / 2`. -/
theorem theoremA_partB {f : ℂ → ℂ} (hf : Complex.IsAksentievClassU f)
    (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0) :
    IsStarlikeOnBall (‖Complex.taylorCoeffZero f 2‖ / 2) (obradovicTuneskiTransform f) := by
  have ha₂_pos : 0 < ‖Complex.taylorCoeffZero f 2‖ := norm_pos_iff.mpr ha₂
  have ha₂_le : ‖Complex.taylorCoeffZero f 2‖ ≤ 2 := norm_a2_le_two_of_isAksentievClassU hf
  exact isStarlikeOnBall_of_norm_logDeriv_sub_one_lt (half_pos ha₂_pos) (by linarith)
    (isNormalizedAnalytic_obradovicTuneskiTransform hf.isNormalizedAnalytic
      (fun _ hw ↦ hf.dslope_ne_zero hw) ha₂)
    fun _ hz hz0 ↦ theoremA_partB_norm_logDeriv_sub_one_lt hf ha₂ hz hz0

/-- Auxiliary rational function $\varphi(t) = (a r^2 - (a - 1 + r^2) t^2) / (a - t)^2$ controlling
the Aksentiev–Ozaki–Nunokawa operator of `obradovicTuneskiTransform f` via Dieudonné's Schwarz
estimate. -/
@[expose] noncomputable def theorem1AuxPhi (a r t : ℝ) : ℝ :=
  (a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) / (a - t) ^ 2

/-- Definitional formula for `theorem1AuxPhi`. -/
theorem theorem1AuxPhi_def (a r t : ℝ) :
    theorem1AuxPhi a r t = (a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) / (a - t) ^ 2 := by
  rfl

/-- Dieudonné upper bound for `‖uOperator (obradovicTuneskiTransform f) z‖` in terms of
`theorem1AuxPhi` whenever `z ∈ Metric.ball (0 : ℂ) 1` and `‖ω z‖ < ‖a₂‖`. -/
theorem norm_uOperator_obradovicTuneskiTransform_le {f ω : ℂ → ℂ}
    (hf : Complex.IsAksentievClassU f) (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0)
    (hω : Complex.IsSchwarzMap ω)
    (hinv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      invRatio f z = 1 - Complex.taylorCoeffZero f 2 * z - z * ω z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (ht : ‖ω z‖ < ‖Complex.taylorCoeffZero f 2‖) :
    dslope (obradovicTuneskiTransform f) 0 z ≠ 0 ∧
      ‖uOperator (obradovicTuneskiTransform f) z‖ ≤
        theorem1AuxPhi ‖Complex.taylorCoeffZero f 2‖ ‖z‖ ‖ω z‖ / (1 - ‖z‖ ^ 2) := by
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let a : ℝ := ‖a₂‖
  let r : ℝ := ‖z‖
  let t : ℝ := ‖ω z‖
  obtain ⟨_, hderiv, hdslope⟩ := obradovicTuneskiTransform_deriv_and_dslope hf ha₂ hω hinv hz
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hr_nonneg : 0 ≤ r := norm_nonneg z
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have htr : t ≤ r := hω.norm_le_norm hz
  have hsub_pos : 0 < a - t := sub_pos.mpr ht
  have hden_lb : a - t ≤ ‖a₂ + ω z‖ := by
    have h1 : ‖a₂‖ - ‖-ω z‖ ≤ ‖a₂ - -ω z‖ := norm_sub_norm_le a₂ (-ω z)
    simpa [a, t] using h1
  have hsum_pos : 0 < ‖a₂ + ω z‖ := lt_of_lt_of_le hsub_pos hden_lb
  have hsum_ne : a₂ + ω z ≠ 0 := norm_pos_iff.mp hsum_pos
  have hdslope_eq : dslope (obradovicTuneskiTransform f) 0 z = (a₂ + ω z) / a₂ := by
    rw [hdslope]
    dsimp only [a₂]
    field_simp [ha₂]
  have hdslope_ne : dslope (obradovicTuneskiTransform f) 0 z ≠ 0 := by
    rw [hdslope_eq]
    exact div_ne_zero hsum_ne ha₂
  refine ⟨hdslope_ne, ?_⟩
  have hu_eq : uOperator (obradovicTuneskiTransform f) z =
      (a₂ * (z * deriv ω z - ω z) - ω z ^ 2) / (a₂ + ω z) ^ 2 := by
    rw [uOperator_apply, hderiv, hdslope_eq]
    dsimp only [a₂] at hsum_ne ⊢
    field_simp [ha₂, hsum_ne]
    ring
  have hdieu : ‖z * deriv ω z - ω z‖ ≤ (r ^ 2 - t ^ 2) / (1 - r ^ 2) :=
    hω.norm_mul_deriv_sub_le hz
  have hnum_le :
      ‖a₂ * (z * deriv ω z - ω z) - ω z ^ 2‖ ≤
        (a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) / (1 - r ^ 2) := by
    calc
      ‖a₂ * (z * deriv ω z - ω z) - ω z ^ 2‖ ≤
          ‖a₂ * (z * deriv ω z - ω z)‖ + ‖ω z ^ 2‖ := norm_sub_le _ _
      _ = a * ‖z * deriv ω z - ω z‖ + t ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ a * ((r ^ 2 - t ^ 2) / (1 - r ^ 2)) + t ^ 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left hdieu (norm_nonneg a₂)) _
      _ = (a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) / (1 - r ^ 2) := by
          field_simp [h1r2_pos.ne']
          ring
  have hnum_nonneg : 0 ≤ (a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) / (1 - r ^ 2) :=
    le_trans (norm_nonneg _) hnum_le
  have hsq_le : (a - t) ^ 2 ≤ ‖a₂ + ω z‖ ^ 2 :=
    pow_le_pow_left₀ hsub_pos.le hden_lb 2
  rw [hu_eq, norm_div, norm_pow, theorem1AuxPhi_def, div_right_comm]
  calc
    ‖a₂ * (z * deriv ω z - ω z) - ω z ^ 2‖ / ‖a₂ + ω z‖ ^ 2 ≤
        ((a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) / (1 - r ^ 2)) / ‖a₂ + ω z‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ ≤ ((a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) / (1 - r ^ 2)) / (a - t) ^ 2 :=
        div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hsub_pos) hsq_le

/-- For `f ∈ Complex.IsAksentievClassU` with `0 < ‖Complex.taylorCoeffZero f 2‖ ≤ 1`, the transform
`obradovicTuneskiTransform f` belongs to class $\mathcal{U}$ on the disc
`|z| < ‖Complex.taylorCoeffZero f 2‖ / 2`. -/
theorem theoremA_partC {f : ℂ → ℂ} (hf : Complex.IsAksentievClassU f)
    (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0)
    (ha₂_le : ‖Complex.taylorCoeffZero f 2‖ ≤ 1) :
    IsAksentievClassUOnBall (‖Complex.taylorCoeffZero f 2‖ / 2) (obradovicTuneskiTransform f) := by
  let a : ℝ := ‖Complex.taylorCoeffZero f 2‖
  have ha_pos : 0 < a := norm_pos_iff.mpr ha₂
  have hr0 : 0 < a / 2 := half_pos ha_pos
  have hr1 : a / 2 ≤ 1 := by linarith
  have hgA : Complex.IsNormalizedAnalytic (obradovicTuneskiTransform f) :=
    isNormalizedAnalytic_obradovicTuneskiTransform hf.isNormalizedAnalytic
      (fun _ hw ↦ hf.dslope_ne_zero hw) ha₂
  obtain ⟨ω, hω, hinv⟩ := exists_schwarzMap_invRatio_eq_of_isAksentievClassU hf
  rw [isAksentievClassUOnBall_iff_uOperator hr0 hr1 hgA]
  intro z hz
  let r : ℝ := ‖z‖
  let t : ℝ := ‖ω z‖
  have hr_lt : r < a / 2 := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1 hz
  have htr : t ≤ r := hω.norm_le_norm hz1
  have ht_lt_a : t < a := by linarith
  obtain ⟨hdslope_ne, hu_le⟩ :=
    norm_uOperator_obradovicTuneskiTransform_le hf ha₂ hω hinv hz1 ht_lt_a
  refine ⟨hdslope_ne, lt_of_le_of_lt hu_le ?_⟩
  have hr_nonneg : 0 ≤ r := norm_nonneg z
  have ht_nonneg : 0 ≤ t := norm_nonneg (ω z)
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hat_pos : 0 < a - t := sub_pos.mpr ht_lt_a
  rw [theorem1AuxPhi_def, div_div, div_lt_one (mul_pos (sq_pos_of_pos hat_pos) h1r2_pos)]
  have hid :
      (a - t) ^ 2 * (1 - r ^ 2) - (a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) =
        a * ((1 - r ^ 2) * (a - 2 * r) + (r - t) * (2 * (1 - r ^ 2) - (r + t))) := by
    ring
  have h1 : 0 < (1 - r ^ 2) * (a - 2 * r) := mul_pos h1r2_pos (by linarith)
  have h2 : 0 ≤ (r - t) * (2 * (1 - r ^ 2) - (r + t)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hpos : 0 < (a - t) ^ 2 * (1 - r ^ 2) - (a * r ^ 2 - (a - 1 + r ^ 2) * t ^ 2) := by
    rw [hid]
    exact mul_pos ha_pos (add_pos_of_pos_of_nonneg h1 h2)
  linarith

private noncomputable def theoremAExtremal (a : ℝ) (z : ℂ) : ℂ :=
  z / (1 - (a : ℂ) * z + z ^ 2)

private lemma one_sub_mul_add_sq_ne_zero_of_mem_ball {a : ℝ} (ha_lo : -2 ≤ a) (ha_hi : a ≤ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - (a : ℂ) * z + z ^ 2 ≠ 0 := by
  let b : ℝ := Real.sqrt (4 - a ^ 2)
  have hb_sq : b ^ 2 = 4 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  let ζ₁ : ℂ := ((a / 2 : ℝ) : ℂ) + ((b / 2 : ℝ) : ℂ) * Complex.I
  let ζ₂ : ℂ := ((a / 2 : ℝ) : ℂ) - ((b / 2 : ℝ) : ℂ) * Complex.I
  have hfac : 1 - (a : ℂ) * z + z ^ 2 = (z - ζ₁) * (z - ζ₂) := by
    have hb_sqC : (b : ℂ) ^ 2 = 4 - (a : ℂ) ^ 2 := by exact_mod_cast hb_sq
    dsimp only [ζ₁, ζ₂]
    push_cast
    linear_combination -hb_sqC / 4 + ((b : ℂ) ^ 2 / 4) * Complex.I_sq
  intro h0
  rw [hfac, mul_eq_zero] at h0
  have hz_lt : ‖z‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
  rcases h0 with h1 | h2
  · have hzeq : z = ζ₁ := sub_eq_zero.mp h1
    have hnorm1 : ‖ζ₁‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      have hre : ζ₁.re = a / 2 := by simp [ζ₁]
      have him : ζ₁.im = b / 2 := by simp [ζ₁]
      rw [Complex.normSq_apply, hre, him]
      linarith [hb_sq]
    rw [hzeq, hnorm1] at hz_lt
    exact lt_irrefl 1 hz_lt
  · have hzeq : z = ζ₂ := sub_eq_zero.mp h2
    have hnorm2 : ‖ζ₂‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      have hre : ζ₂.re = a / 2 := by simp [ζ₂]
      have him : ζ₂.im = -(b / 2) := by simp [ζ₂]
      rw [Complex.normSq_apply, hre, him]
      linarith [hb_sq]
    rw [hzeq, hnorm2] at hz_lt
    exact lt_irrefl 1 hz_lt

private lemma isAksentievClassU_theoremAExtremal {a : ℝ} (ha_lo : -2 ≤ a) (ha_hi : a ≤ 2) :
    Complex.IsAksentievClassU (theoremAExtremal a) ∧
      Complex.taylorCoeffZero (theoremAExtremal a) 2 = (a : ℂ) := by
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (a : ℂ) * z + z ^ 2 ≠ 0 :=
    fun _ hz ↦ one_sub_mul_add_sq_ne_zero_of_mem_ball ha_lo ha_hi hz
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (theoremAExtremal a)
        ((1 - z ^ 2) / (1 - (a : ℂ) * z + z ^ 2) ^ 2) z := fun z hz ↦ by
    have hne := hden z hz
    have hq : HasDerivAt (fun w : ℂ ↦ 1 - (a : ℂ) * w + w ^ 2)
        (0 - (a : ℂ) * 1 + ((2 : ℕ) : ℂ) * z ^ (2 - 1) * 1) z :=
      (((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (a : ℂ))).add
        ((hasDerivAt_id z).pow 2))
    refine ((hasDerivAt_id z).div hq hne).congr_deriv ?_
    simp only [id_eq]
    field_simp [hne]
    ring
  have hfA : Complex.IsNormalizedAnalytic (theoremAExtremal a) := by
    refine Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt,
        by simp [theoremAExtremal], ?_⟩
    rw [(hd 0 (mem_ball_self one_pos)).deriv]
    norm_num
  have hfU : Complex.IsAksentievClassU (theoremAExtremal a) := by
    rw [Complex.isAksentievClassU_iff_punctured]
    refine ⟨hfA, fun z hz hz0 ↦ ?_⟩
    have hne := hden z hz
    refine ⟨div_ne_zero hz0 hne, ?_⟩
    have halg : (z / theoremAExtremal a z) ^ 2 * deriv (theoremAExtremal a) z - 1 = -z ^ 2 := by
      have hdiv : z / theoremAExtremal a z = 1 - (a : ℂ) * z + z ^ 2 := by
        dsimp only [theoremAExtremal]
        field_simp [hz0, hne]
      rw [hdiv, (hd z hz).deriv]
      field_simp [hne]
      ring
    rw [halg, norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
  have ha₂_eq : Complex.taylorCoeffZero (theoremAExtremal a) 2 = (a : ℂ) := by
    have hinv_ev : invRatio (theoremAExtremal a) =ᶠ[𝓝 0]
        (fun z : ℂ ↦ 1 - (a : ℂ) * z + z ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [invRatio_zero_of_deriv_zero_eq_one hfA.deriv_zero]
        ring
      · have hne := hden z hz
        rw [invRatio_eq_div hfA hz0]
        dsimp only [theoremAExtremal]
        field_simp [hz0, hne]
    have h1 := taylorCoeffZero_invRatio_one hfA
    rw [Complex.taylorCoeffZero_one, hinv_ev.deriv_eq] at h1
    have hd_inv : HasDerivAt (fun z : ℂ ↦ 1 - (a : ℂ) * z + z ^ 2) (-(a : ℂ)) 0 := by
      refine (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
        ((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ))).add
        ((hasDerivAt_id (0 : ℂ)).pow 2)).congr_deriv ?_
      simp
    rw [hd_inv.deriv] at h1
    exact neg_inj.mp h1.symm
  exact ⟨hfU, ha₂_eq⟩

/-- Best-possible sharpness of the disc radius `‖Complex.taylorCoeffZero f 2‖ / 2`: for every
`a ∈ (0, 2]`, there exists `f ∈ Complex.IsAksentievClassU` with
`‖Complex.taylorCoeffZero f 2‖ = a` such that for every `R > a / 2`,
`obradovicTuneskiTransform f` is not injective on `Metric.ball (0 : ℂ) R` (and hence fails
`IsBoundedTurningOnBall R`, `IsStarlikeOnBall R`, and `IsAksentievClassUOnBall R`). -/
theorem theoremA_bestPossible {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    ∃ f : ℂ → ℂ, Complex.IsAksentievClassU f ∧
      ‖Complex.taylorCoeffZero f 2‖ = a ∧
      ∀ R : ℝ, a / 2 < R →
        ¬ Set.InjOn (obradovicTuneskiTransform f) (Metric.ball 0 R) ∧
          ¬ IsBoundedTurningOnBall R (obradovicTuneskiTransform f) ∧
          ¬ IsStarlikeOnBall R (obradovicTuneskiTransform f) ∧
          ¬ IsAksentievClassUOnBall R (obradovicTuneskiTransform f) := by
  obtain ⟨hfU, ha₂_eq⟩ := isAksentievClassU_theoremAExtremal (by linarith : -2 ≤ a) ha2
  have hnorm_a₂ : ‖Complex.taylorCoeffZero (theoremAExtremal a) 2‖ = a := by
    rw [ha₂_eq, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  refine ⟨theoremAExtremal a, hfU, hnorm_a₂, fun R hR ↦ ?_⟩
  have hnot_inj : ¬ Set.InjOn (obradovicTuneskiTransform (theoremAExtremal a))
      (Metric.ball 0 R) := by
    intro hinj
    let δ : ℝ := min (a / 4) ((R - a / 2) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_le1 : δ ≤ a / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ (R - a / 2) / 2 := min_le_right _ _
    let x₁ : ℝ := a / 2 - δ
    let x₂ : ℝ := a / 2 + δ
    have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; linarith
    have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; linarith
    have hx₁_lt : x₁ < R := by dsimp only [x₁]; linarith
    have hx₂_lt : x₂ < R := by dsimp only [x₂]; linarith
    have hz₁_mem : (x₁ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx₁_pos.le]
      exact hx₁_lt
    have hz₂_mem : (x₂ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx₂_pos.le]
      exact hx₂_lt
    have heval : ∀ x : ℝ, 0 < x → (x - a / 2) ^ 2 = δ ^ 2 →
        obradovicTuneskiTransform (theoremAExtremal a) (x : ℂ) =
          (((a / 4 - δ ^ 2 / a) : ℝ) : ℂ) := by
      intro x hx hsq
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
      have hden_real : 0 < 1 - a * x + x ^ 2 := by
        have hid : 1 - a * x + x ^ 2 = (1 - a ^ 2 / 4) + (x - a / 2) ^ 2 := by ring
        rw [hid, hsq]
        nlinarith
      have hdenC : 1 - (a : ℂ) * (x : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast hden_real.ne'
      rw [obradovicTuneskiTransform_apply, ha₂_eq, invRatio_apply, dslope_of_ne _ hxC,
        slope_def_field]
      dsimp only [theoremAExtremal]
      simp only [zero_div, sub_zero]
      have hval : ((x : ℂ) / (1 - (a : ℂ) * (x : ℂ) + (x : ℂ) ^ 2) / (x : ℂ))⁻¹ =
          1 - (a : ℂ) * (x : ℂ) + (x : ℂ) ^ 2 := by
        field_simp [hxC, hdenC]
      rw [hval]
      have hnum : (1 - (a : ℂ) * (x : ℂ) + (x : ℂ) ^ 2 - 1) / -(a : ℂ) =
          (((x - x ^ 2 / a) : ℝ) : ℂ) := by
        push_cast
        field_simp [haC]
        ring
      rw [hnum]
      congr 1
      have hlin : x - x ^ 2 / a = a / 4 - (x - a / 2) ^ 2 / a := by
        field_simp [ha0.ne']
        ring
      rw [hlin, hsq]
    have hg1 := heval x₁ hx₁_pos (by dsimp [x₁]; ring)
    have hg2 := heval x₂ hx₂_pos (by dsimp [x₂]; ring)
    have heq_pts : (x₁ : ℂ) = (x₂ : ℂ) := hinj hz₁_mem hz₂_mem (hg1.trans hg2.symm)
    have hx_eq : x₁ = x₂ := Complex.ofReal_injective heq_pts
    dsimp only [x₁, x₂] at hx_eq
    linarith
  exact ⟨hnot_inj, fun h ↦ hnot_inj h.injOn, fun h ↦ hnot_inj h.injOn, fun h ↦ hnot_inj h.injOn⟩

end HalfModulusRadii

/-! ### Critical class-$\mathcal{U}$ radius for $\frac{5}{4} \le |a_2| \le 2$ -/

section LargeSecondCoefficient

/-- The critical disc radius $\sqrt{(1 - a + \sqrt{a^2 + 2a - 3}) / 2}$ on which
`obradovicTuneskiTransform f` belongs to class $\mathcal{U}$ when
`5 / 4 ≤ ‖Complex.taylorCoeffZero f 2‖ ≤ 2`. -/
@[expose] noncomputable def theorem1Radius (a : ℝ) : ℝ :=
  Real.sqrt ((1 - a + Real.sqrt (a ^ 2 + 2 * a - 3)) / 2)

/-- Definitional formula for `theorem1Radius`. -/
theorem theorem1Radius_def (a : ℝ) :
    theorem1Radius a = Real.sqrt ((1 - a + Real.sqrt (a ^ 2 + 2 * a - 3)) / 2) := by
  rfl

/-- For `5 / 4 ≤ a`, `theorem1Radius a` is strictly positive. -/
theorem theorem1Radius_pos {a : ℝ} (ha : 5 / 4 ≤ a) : 0 < theorem1Radius a := by
  rw [theorem1Radius_def]
  apply Real.sqrt_pos_of_pos
  have hlt : a - 1 < Real.sqrt (a ^ 2 + 2 * a - 3) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  linarith

/-- For `5 / 4 ≤ a`, `theorem1Radius a` is strictly less than `1`. -/
theorem theorem1Radius_lt_one {a : ℝ} (ha : 5 / 4 ≤ a) : theorem1Radius a < 1 := by
  rw [theorem1Radius_def]
  have hsqrt_lt : Real.sqrt (a ^ 2 + 2 * a - 3) < a + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have harg_lt : (1 - a + Real.sqrt (a ^ 2 + 2 * a - 3)) / 2 < 1 := by linarith
  calc
    Real.sqrt ((1 - a + Real.sqrt (a ^ 2 + 2 * a - 3)) / 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (by
          have h0 : a - 1 < Real.sqrt (a ^ 2 + 2 * a - 3) := by
            rw [Real.lt_sqrt (by linarith)]; nlinarith
          linarith) harg_lt
    _ = 1 := Real.sqrt_one

/-- For `1 < a`, `0 ≤ r < 1`, and `0 ≤ t ≤ r`, the auxiliary rational function
`theorem1AuxPhi a r t` is bounded above by `(a - 1 + r ^ 2) * r ^ 2 / ((a - 1) * (a + r ^ 2))`,
attained at `t₀ = r ^ 2 / (a - 1 + r ^ 2)` (which lies in `[0, r]` whenever `5 / 4 ≤ a`). -/
theorem theorem1AuxPhi_le_max {a r t : ℝ} (ha : 1 < a) (ht : t < a) :
    theorem1AuxPhi a r t ≤ (a - 1 + r ^ 2) * r ^ 2 / ((a - 1) * (a + r ^ 2)) := by
  have ha_pos : 0 < a := by linarith
  have ha1_pos : 0 < a - 1 := by linarith
  have har2_pos : 0 < a + r ^ 2 := by positivity
  have hat_pos : 0 < a - t := sub_pos.mpr ht
  have hdiff :
      (a - 1 + r ^ 2) * r ^ 2 / ((a - 1) * (a + r ^ 2)) - theorem1AuxPhi a r t =
        a * ((a - 1 + r ^ 2) * t - r ^ 2) ^ 2 /
          ((a - 1) * (a + r ^ 2) * (a - t) ^ 2) := by
    rw [theorem1AuxPhi_def]
    field_simp [ha1_pos.ne', har2_pos.ne', hat_pos.ne']
    ring
  have hnonneg :
      0 ≤ (a - 1 + r ^ 2) * r ^ 2 / ((a - 1) * (a + r ^ 2)) - theorem1AuxPhi a r t := by
    rw [hdiff]
    positivity
  linarith

/-- For every `f ∈ Complex.IsAksentievClassU` satisfying
`5 / 4 ≤ ‖Complex.taylorCoeffZero f 2‖`, the transform `obradovicTuneskiTransform f` belongs to
class $\mathcal{U}$ on the disc `|z| < theorem1Radius ‖Complex.taylorCoeffZero f 2‖` (note
`‖Complex.taylorCoeffZero f 2‖ ≤ 2` holds automatically by
`norm_a2_le_two_of_isAksentievClassU`). -/
theorem theorem1 {f : ℂ → ℂ} (hf : Complex.IsAksentievClassU f)
    (ha₂_lo : 5 / 4 ≤ ‖Complex.taylorCoeffZero f 2‖) :
    IsAksentievClassUOnBall (theorem1Radius ‖Complex.taylorCoeffZero f 2‖)
      (obradovicTuneskiTransform f) := by
  let a : ℝ := ‖Complex.taylorCoeffZero f 2‖
  have ha_pos : 0 < a := by linarith
  have ha₂_ne : Complex.taylorCoeffZero f 2 ≠ 0 := norm_pos_iff.mp ha_pos
  have hr0 : 0 < theorem1Radius a := theorem1Radius_pos ha₂_lo
  have hr1 : theorem1Radius a ≤ 1 := (theorem1Radius_lt_one ha₂_lo).le
  have hgA : Complex.IsNormalizedAnalytic (obradovicTuneskiTransform f) :=
    isNormalizedAnalytic_obradovicTuneskiTransform hf.isNormalizedAnalytic
      (fun _ hw ↦ hf.dslope_ne_zero hw) ha₂_ne
  obtain ⟨ω, hω, hinv⟩ := exists_schwarzMap_invRatio_eq_of_isAksentievClassU hf
  rw [isAksentievClassUOnBall_iff_uOperator hr0 hr1 hgA]
  intro z hz
  let r : ℝ := ‖z‖
  let t : ℝ := ‖ω z‖
  have hr_lt_R : r < theorem1Radius a := mem_ball_zero_iff.mp hz
  have hr_lt_one : r < 1 := lt_of_lt_of_le hr_lt_R hr1
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr_lt_one
  have htr : t ≤ r := hω.norm_le_norm hz1
  have ht_lt_a : t < a := by linarith
  obtain ⟨hdslope_ne, hu_le⟩ :=
    norm_uOperator_obradovicTuneskiTransform_le hf ha₂_ne hω hinv hz1 ht_lt_a
  refine ⟨hdslope_ne, ?_⟩
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z]
  have hphi_le :
      theorem1AuxPhi a r t / (1 - r ^ 2) ≤
        ((a - 1 + r ^ 2) * r ^ 2 / ((a - 1) * (a + r ^ 2))) / (1 - r ^ 2) :=
    div_le_div_of_nonneg_right (theorem1AuxPhi_le_max (by linarith) ht_lt_a) h1r2_pos.le
  refine lt_of_le_of_lt (hu_le.trans hphi_le) ?_
  have ha1_pos : 0 < a - 1 := by linarith
  have har2_pos : 0 < a + r ^ 2 := by positivity
  rw [div_div, div_lt_one (mul_pos (mul_pos ha1_pos har2_pos) h1r2_pos)]
  let S : ℝ := Real.sqrt (a ^ 2 + 2 * a - 3)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = a ^ 2 + 2 * a - 3 := Real.sq_sqrt (by nlinarith)
  have hR_sq : (theorem1Radius a) ^ 2 = (1 - a + S) / 2 := by
    rw [theorem1Radius_def]
    exact Real.sq_sqrt (by
      have h0 : a - 1 < S := by rw [Real.lt_sqrt (by linarith)]; nlinarith
      linarith)
  have hr2_lt : r ^ 2 < (1 - a + S) / 2 := by
    rw [← hR_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg z]) hr_lt_R
  have hfac :
      (a - 1 + r ^ 2) * r ^ 2 - (a - 1) * (a + r ^ 2) * (1 - r ^ 2) =
        a * ((r ^ 2 - (1 - a + S) / 2) * (r ^ 2 + (a - 1 + S) / 2)) := by
    have h1 : a * ((r ^ 2 - (1 - a + S) / 2) * (r ^ 2 + (a - 1 + S) / 2)) =
        a * (r ^ 4 + (a - 1) * r ^ 2 + (a ^ 2 - 2 * a + 1 - S ^ 2) / 4) := by
      ring
    rw [h1, hS_sq]
    ring
  have hprod_neg : (r ^ 2 - (1 - a + S) / 2) * (r ^ 2 + (a - 1 + S) / 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by nlinarith [sq_nonneg r])
  have hdiff_neg : (a - 1 + r ^ 2) * r ^ 2 - (a - 1) * (a + r ^ 2) * (1 - r ^ 2) < 0 := by
    rw [hfac]
    exact mul_neg_of_pos_of_neg ha_pos hprod_neg
  linarith

/-- Concrete intended-domain non-vacuity witness: the rational function
`z ↦ z / (1 - (3 / 2) * z + z ^ 2)` belongs to `Complex.IsAksentievClassU` with second Taylor
coefficient `a₂ = 3 / 2` (`5 / 4 ≤ ‖a₂‖ ≤ 2`) and nontrivial transform
`obradovicTuneskiTransform f` belonging to class $\mathcal{U}$ on
`Metric.ball (0 : ℂ) (theorem1Radius (3 / 2))`. -/
theorem exists_theorem1_applicable :
    ∃ f : ℂ → ℂ, Complex.IsAksentievClassU f ∧
      5 / 4 ≤ ‖Complex.taylorCoeffZero f 2‖ ∧
      ‖Complex.taylorCoeffZero f 2‖ ≤ 2 ∧
      IsAksentievClassUOnBall (theorem1Radius ‖Complex.taylorCoeffZero f 2‖)
        (obradovicTuneskiTransform f) := by
  obtain ⟨hfU, ha₂_eq⟩ := isAksentievClassU_theoremAExtremal (a := 3 / 2) (by norm_num)
    (by norm_num)
  have hnorm : ‖Complex.taylorCoeffZero (theoremAExtremal (3 / 2)) 2‖ = 3 / 2 := by
    rw [ha₂_eq]
    norm_num
  have hlo : 5 / 4 ≤ ‖Complex.taylorCoeffZero (theoremAExtremal (3 / 2)) 2‖ := by
    rw [hnorm]; norm_num
  have hhi : ‖Complex.taylorCoeffZero (theoremAExtremal (3 / 2)) 2‖ ≤ 2 := by
    rw [hnorm]; norm_num
  exact ⟨theoremAExtremal (3 / 2), hfU, hlo, hhi, theorem1 hfU hlo⟩

end LargeSecondCoefficient

end Papers.arxiv_2209_12688
