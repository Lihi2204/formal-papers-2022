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

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2209_12688.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Goodman Exterior Area Bound and Schlicht Transform Radius (`arXiv:2209.12688`)

This module formalizes the exterior area inequality for the reciprocal ratio `z / f(z)` of a
normalized schlicht function $f \in \mathcal{S}$, the radial series and unique-root analysis on
$(0, 1)$, and the univalence-in-$\mathcal{U}$ disc radius of the Obradović–Tuneski transform
$g(z) = ((z / f(z)) - 1) / (-a_2)$ for $f \in \mathcal{S}$ (`arXiv:2209.12688`, proved under
standard Lean axioms).

## Main declarations

* `invRatio_hasExteriorSchlichtExpansion_of_isSchlicht`,
  `summable_mul_norm_sq_invRatio_of_isSchlicht`,
  `tsum_mul_norm_sq_invRatio_le_one_of_isSchlicht`: exterior schlicht Laurent expansion of
  $\zeta \mapsto 1 / f(1 / \zeta)$ and Goodman's area inequality
  $\sum_{n=2}^\infty (n - 1) |b_n|^2 \le 1$ for $f \in \mathcal{S}$.
* `theorem3Lhs`, `theorem3Lhs_strictMonoOn`, `theorem3Lhs_continuousOn`,
  `tendsto_theorem3Lhs_nhdsWithin_one`, `hasSum_theorem3Lhs`: the radial function
  $(3 r^2 - 2 r^4) / (1 - r^2)^2 - \ln(1 - r^2)$, its monotonicity, continuity, boundary blow-up at
  $r \to 1^-$, and exact power-series representation on $[0, 1)$.
* `existsUnique_theorem3Radius`, `theorem3Radius`, `theorem3Radius_mem_Ioo`,
  `theorem3Lhs_theorem3Radius`, `theorem3Radius_strictMonoOn`: unique root $r_0 \in (0, 1)$ of
  `theorem3Lhs r = c` for $c > 0$.
* `theorem3`, `theorem3Radius_le_four_of_isSchlicht`,
  `isAksentievClassUOnBall_obradovicTuneskiTransform_koebeFun`, `exists_theorem3_applicable`:
  membership of `obradovicTuneskiTransform f` in `IsAksentievClassUOnBall` at radius
  `theorem3Radius (‖a₂‖ ^ 2)` for $f \in \mathcal{S}$ with $a_2 \ne 0$, Bieberbach range bound
  $r_0 \le \mathrm{theorem3Radius}(4)$, and Koebe non-vacuity witness.

## Source correspondence

In `main.tex`:

* `\label{eq 12}`: `invRatio_hasExteriorSchlichtExpansion_of_isSchlicht`,
  `summable_mul_norm_sq_invRatio_of_isSchlicht`, `tsum_mul_norm_sq_invRatio_le_one_of_isSchlicht`.
* `\label{eq 11}`: `theorem3Lhs`, `theorem3Lhs_def`, `theorem3Lhs_apply`, `theorem3Lhs_zero`,
  `theorem3Lhs_strictMonoOn`, `theorem3Lhs_continuousOn`, `tendsto_theorem3Lhs_nhdsWithin_one`,
  `hasSum_theorem3Lhs`, `existsUnique_theorem3Radius`, `theorem3Radius`,
  `theorem3Radius_mem_Ioo`, `theorem3Lhs_theorem3Radius`, `theorem3Radius_strictMonoOn`.
* `\label{th 3}`: `theorem3`, `theorem3Radius_le_four_of_isSchlicht`,
  `isAksentievClassUOnBall_obradovicTuneskiTransform_koebeFun`, `exists_theorem3_applicable`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set PaperLib
open scoped Topology

namespace Papers.arxiv_2209_12688

/-! ### Internal coefficient-sum helper for `Complex.IsAksentievClassU` -/

section CoeffClassUHelper

private lemma hasSum_dslope_sub_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)) (dslope f 0 z - 1) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hf.dslope_zero, sub_self]
    simp
  · have hshift := (hasSum_nat_add_iff' 2).mpr
      (Complex.hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
      Complex.taylorCoeffZero_zero, hf.map_zero, Complex.taylorCoeffZero_one, hf.deriv_zero,
      one_mul] at hshift
    have hmul := hshift.mul_left z⁻¹
    have hrhs : z⁻¹ * (f z - z) = dslope f 0 z - 1 := by
      rw [hf.dslope_eq_div hz0]
      field_simp [hz0]
    rw [hrhs] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rw [pow_succ' z (n + 1)]
    field_simp [hz0]

private lemma hasSum_deriv_sub_one_of_summable {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1))
      (deriv f z - 1) := by
  let F : ℕ → ℂ → ℂ := fun n w ↦ Complex.taylorCoeffZero f (n + 2) * w ^ (n + 2)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball 0 1) := fun n ↦
    (differentiableOn_const _).mul (differentiableOn_id.pow (n + 2))
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) 1 →
      ‖F n w‖ ≤ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    intro n w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hpow : ‖w‖ ^ (n + 2) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw_lt.le
    have hn1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    dsimp [F]
    rw [norm_mul, norm_pow]
    calc
      ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖w‖ ^ (n + 2)
        ≤ ‖Complex.taylorCoeffZero f (n + 2)‖ * 1 :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 1 * ‖Complex.taylorCoeffZero f (n + 2)‖ := by ring
      _ ≤ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ :=
          mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)
  have hhd := Complex.hasSum_deriv_of_summable_norm hsum hF_diff isOpen_ball hF_le hz
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, F n w) =ᶠ[𝓝 z] fun w : ℂ ↦ f w - w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hshift := (hasSum_nat_add_iff' 2).mpr
      (Complex.hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hw)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
      Complex.taylorCoeffZero_zero, hf.map_zero, Complex.taylorCoeffZero_one, hf.deriv_zero,
      one_mul] at hshift
    exact hshift.tsum_eq
  have hd_rhs : deriv (fun w : ℂ ↦ ∑' n : ℕ, F n w) z = deriv f z - 1 := by
    rw [hev.deriv_eq]
    have hdf := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hdf.sub (hasDerivAt_id z)).deriv
  rw [hd_rhs] at hhd
  refine hhd.congr_fun fun n ↦ ?_
  have hdFn : HasDerivAt (F n)
      (Complex.taylorCoeffZero f (n + 2) * (((n + 2 : ℕ) : ℂ) * z ^ (n + 1) * 1)) z :=
    ((hasDerivAt_id z).pow (n + 2)).const_mul (Complex.taylorCoeffZero f (n + 2))
  rw [hdFn.deriv]
  ring

private lemma isAksentievClassU_of_coeff_sum_le_one {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    Complex.IsAksentievClassU f := by
  have hpoint : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 ∧ ‖uOperator f z‖ < 1 := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let S : ℂ := dslope f 0 z - 1
    let T : ℂ := deriv f z - 1 - 2 * S
    have hS : HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)) S :=
      hasSum_dslope_sub_one hf hz
    have hD : HasSum
        (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1))
        (deriv f z - 1) :=
      hasSum_deriv_sub_one_of_summable hf hsum hz
    have hT : HasSum (fun n : ℕ ↦ (n : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)) T := by
      refine (hD.sub (hS.mul_left 2)).congr_fun fun n ↦ ?_
      push_cast
      ring
    have hpow_le : ∀ n : ℕ, ‖z‖ ^ (n + 1) ≤ ‖z‖ := fun n ↦ by
      calc
        ‖z‖ ^ (n + 1) = ‖z‖ ^ n * ‖z‖ := pow_succ _ _
        _ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz_lt.le) (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    have hSn_sum : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsum.mul_right ‖z‖)
      rw [norm_mul, norm_pow]
      have hn1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      calc
        ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1)
          ≤ ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ :=
            mul_le_mul_of_nonneg_left (hpow_le n) (norm_nonneg _)
        _ ≤ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [norm_nonneg (Complex.taylorCoeffZero f (n + 2))]) (norm_nonneg z)
    have hTn_sum :
        Summable (fun n : ℕ ↦ ‖(n : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsum.mul_right ‖z‖)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hn_le : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 2)
      calc
        (n : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1)
          ≤ (n : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ :=
            mul_le_mul_of_nonneg_left (hpow_le n) (by positivity)
        _ ≤ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hn_le (norm_nonneg _)) (norm_nonneg z)
    have hS_norm : ‖S‖ ≤ ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖ := by
      rw [← hS.tsum_eq]
      exact norm_tsum_le_tsum_norm hSn_sum
    have hT_norm :
        ‖T‖ ≤ ∑' n : ℕ, ‖(n : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖ := by
      rw [← hT.tsum_eq]
      exact norm_tsum_le_tsum_norm hTn_sum
    have hcomb : 2 * ‖S‖ + ‖T‖ < 1 := by
      have h1 : 2 * (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) +
          (∑' n : ℕ, ‖(n : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) ≤
          (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖) := by
        rw [← tsum_mul_left, ← Summable.tsum_add (hSn_sum.mul_left 2) hTn_sum]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) ((hSn_sum.mul_left 2).add hTn_sum)
          (hsum.mul_right ‖z‖)
        rw [norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have hfac : 2 * (‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1)) +
            (n : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) =
            (((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) * ‖z‖ ^ (n + 1) := by
          push_cast; ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (hpow_le n) (by positivity)
      have h2 :
          (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ * ‖z‖) ≤ ‖z‖ := by
        rw [tsum_mul_right]
        calc
          (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) * ‖z‖
            ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
          _ = ‖z‖ := one_mul _
      linarith
    have hdslope_eq : dslope f 0 z = 1 + S := by dsimp [S]; ring
    have h1_sub_le : 1 - ‖S‖ ≤ ‖dslope f 0 z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 + S‖ + ‖-S‖ := by
        simpa using norm_add_le (1 + S) (-S)
      rw [norm_one, norm_neg, ← hdslope_eq] at htri
      linarith
    have h1_sub_pos : 0 < 1 - ‖S‖ := by linarith [norm_nonneg T]
    have hdslope_pos : 0 < ‖dslope f 0 z‖ := h1_sub_pos.trans_le h1_sub_le
    have hdne : dslope f 0 z ≠ 0 := norm_pos_iff.mp hdslope_pos
    refine ⟨hdne, ?_⟩
    rw [uOperator_apply, div_sub_one (pow_ne_zero 2 hdne), norm_div, norm_pow,
      div_lt_one (sq_pos_of_pos hdslope_pos)]
    have hnum_eq : deriv f z - dslope f 0 z ^ 2 = T - S ^ 2 := by
      rw [hdslope_eq]; dsimp [T]; ring
    have hnum_le : ‖deriv f z - dslope f 0 z ^ 2‖ ≤ ‖T‖ + ‖S‖ ^ 2 := by
      rw [hnum_eq, ← norm_pow]
      exact norm_sub_le T (S ^ 2)
    have hden_ge : (1 - ‖S‖) ^ 2 ≤ ‖dslope f 0 z‖ ^ 2 :=
      pow_le_pow_left₀ h1_sub_pos.le h1_sub_le 2
    nlinarith
  exact isAksentievClassU_iff_uOperator.mpr
    ⟨hf, fun z hz ↦ (hpoint z hz).1, fun z hz ↦ (hpoint z hz).2⟩

end CoeffClassUHelper

/-! ### Goodman's exterior area inequality for `invRatio f` -/

section GoodmanExteriorArea

/-- For every normalized schlicht function `f ∈ Complex.IsSchlicht`, the reciprocal exterior map
`ζ ↦ (f ζ⁻¹)⁻¹` on `{ζ : ℂ | 1 < ‖ζ‖}` admits the injective holomorphic Laurent expansion
`ζ + b₁ + ∑' n, b_{n+2} ζ^{-(n+1)}`, where `b_k = Complex.taylorCoeffZero (invRatio f) k`. -/
theorem invRatio_hasExteriorSchlichtExpansion_of_isSchlicht {f : ℂ → ℂ}
    (hf : Complex.IsSchlicht f) :
    Complex.HasExteriorSchlichtExpansion (fun ζ : ℂ ↦ (f ζ⁻¹)⁻¹)
      (Complex.taylorCoeffZero (invRatio f) 1)
      (fun n : ℕ ↦ Complex.taylorCoeffZero (invRatio f) (n + 1)) := by
  have hfA : Complex.IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  have hinv_mem : MapsTo (fun ζ : ℂ ↦ ζ⁻¹) {z : ℂ | 1 < ‖z‖} (Metric.ball 0 1) := by
    intro ζ hζ
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have hf_inv_ne : ∀ ζ : ℂ, 1 < ‖ζ‖ → f ζ⁻¹ ≠ 0 := by
    intro ζ hζ h0
    have hζ0 : ζ⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hζ))
    exact hζ0 (hf.injOn (hinv_mem hζ) (mem_ball_self one_pos) (h0.trans hf.map_zero.symm))
  refine Complex.hasExteriorSchlichtExpansion_iff.mpr ⟨?_, ?_, ?_⟩
  · have hinv_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ⁻¹) {z : ℂ | 1 < ‖z‖} :=
      differentiableOn_inv.mono fun ζ hζ ↦ norm_pos_iff.mp (zero_lt_one.trans hζ)
    exact (hf.differentiableOn.comp hinv_diff hinv_mem).inv hf_inv_ne
  · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    exact inv_inj.mp (hf.injOn (hinv_mem hζ₁) (hinv_mem hζ₂) (inv_inj.mp heq))
  · intro ζ hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    have hζ_inv0 : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
    have hfζ : f ζ⁻¹ ≠ 0 := hf_inv_ne ζ hζ
    have hdiff_q : DifferentiableOn ℂ (invRatio f) (Metric.ball 0 1) :=
      differentiableOn_invRatio hfA fun w hw ↦ dslope_ne_zero_of_isSchlicht hf hw
    have hshift := (hasSum_nat_add_iff' 2).mpr
      (Complex.hasSum_taylorCoeffZero_mul_pow hdiff_q (hinv_mem hζ))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
      taylorCoeffZero_invRatio_zero hfA, invRatio_eq_div hfA hζ_inv0] at hshift
    have hmul := hshift.mul_left ζ
    have hrhs : ζ * (ζ⁻¹ / f ζ⁻¹ - (1 + Complex.taylorCoeffZero (invRatio f) 1 * ζ⁻¹)) =
        (f ζ⁻¹)⁻¹ - ζ - Complex.taylorCoeffZero (invRatio f) 1 := by
      field_simp [hζ0, hfζ]
      ring
    rw [hrhs] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rw [pow_succ (ζ⁻¹) (n + 1), zpow_neg, zpow_natCast, ← inv_pow]
    field_simp [hζ0]

/-- Summability of the weighted inverse-ratio coefficient series
`∑' n, (n + 1) * ‖taylorCoeffZero (invRatio f) (n + 2)‖ ^ 2` for `f ∈ Complex.IsSchlicht`. -/
theorem summable_mul_norm_sq_invRatio_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero (invRatio f) (n + 2)‖ ^ 2) :=
  (Complex.summable_mul_norm_sq_of_hasExteriorSchlichtExpansion
    (invRatio_hasExteriorSchlichtExpansion_of_isSchlicht hf)).congr fun n ↦ by
      rw [show n + 1 + 1 = n + 2 from rfl]

/-- Goodman's exterior area inequality for `invRatio f`: for every `f ∈ Complex.IsSchlicht`,
`∑' n, (n + 1) * ‖taylorCoeffZero (invRatio f) (n + 2)‖ ^ 2 ≤ 1`. -/
theorem tsum_mul_norm_sq_invRatio_le_one_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero (invRatio f) (n + 2)‖ ^ 2) ≤ 1 := by
  have h := Complex.tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion
    (invRatio_hasExteriorSchlichtExpansion_of_isSchlicht hf)
  rwa [tsum_congr fun n : ℕ ↦ by rw [show n + 1 + 1 = n + 2 from rfl]] at h

end GoodmanExteriorArea

/-! ### Radial function `theorem3Lhs` and unique root `theorem3Radius` -/

section RadialRootAnalysis

/-- The radial left-hand-side function `(3 * r ^ 2 - 2 * r ^ 4) / (1 - r ^ 2) ^ 2 -
Real.log (1 - r ^ 2)` governing the $\mathcal{U}$-radius of `obradovicTuneskiTransform f` for
`f ∈ Complex.IsSchlicht`. -/
@[expose] noncomputable def theorem3Lhs (r : ℝ) : ℝ :=
  (3 * r ^ 2 - 2 * r ^ 4) / (1 - r ^ 2) ^ 2 - Real.log (1 - r ^ 2)

/-- Definitional formula for `theorem3Lhs`. -/
theorem theorem3Lhs_def :
    theorem3Lhs = fun r : ℝ ↦ (3 * r ^ 2 - 2 * r ^ 4) / (1 - r ^ 2) ^ 2 - Real.log (1 - r ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `theorem3Lhs`. -/
@[simp, grind =]
theorem theorem3Lhs_apply (r : ℝ) :
    theorem3Lhs r = (3 * r ^ 2 - 2 * r ^ 4) / (1 - r ^ 2) ^ 2 - Real.log (1 - r ^ 2) :=
  rfl

/-- At `r = 0`, `theorem3Lhs 0 = 0`. -/
theorem theorem3Lhs_zero : theorem3Lhs 0 = 0 := by
  simp [theorem3Lhs_apply]

private lemma theorem3Lhs_eq_inv_sum {r : ℝ} (h : 1 - r ^ 2 ≠ 0) :
    theorem3Lhs r = ((1 - r ^ 2) ^ 2)⁻¹ + (1 - r ^ 2)⁻¹ - 2 - Real.log (1 - r ^ 2) := by
  rw [theorem3Lhs_apply]
  have hrat : (3 * r ^ 2 - 2 * r ^ 4) / (1 - r ^ 2) ^ 2 =
      ((1 - r ^ 2) ^ 2)⁻¹ + (1 - r ^ 2)⁻¹ - 2 := by
    field_simp [h]
    ring
  rw [hrat]

/-- `theorem3Lhs` is strictly increasing on `Set.Ico 0 1`. -/
theorem theorem3Lhs_strictMonoOn : StrictMonoOn theorem3Lhs (Set.Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.1, hr₂.1]
  have hv₂ : 0 < 1 - r₂ ^ 2 := by nlinarith [hr₂.1, hr₂.2]
  have hv₁ : 0 < 1 - r₁ ^ 2 := by linarith
  have hv_lt : 1 - r₂ ^ 2 < 1 - r₁ ^ 2 := by linarith
  have hv_sq_lt : (1 - r₂ ^ 2) ^ 2 < (1 - r₁ ^ 2) ^ 2 := by nlinarith
  rw [theorem3Lhs_eq_inv_sum hv₁.ne', theorem3Lhs_eq_inv_sum hv₂.ne']
  have hinv1 : (1 - r₁ ^ 2)⁻¹ < (1 - r₂ ^ 2)⁻¹ := inv_strictAnti₀ hv₂ hv_lt
  have hinv2 : ((1 - r₁ ^ 2) ^ 2)⁻¹ < ((1 - r₂ ^ 2) ^ 2)⁻¹ :=
    inv_strictAnti₀ (sq_pos_of_pos hv₂) hv_sq_lt
  have hlog : Real.log (1 - r₂ ^ 2) < Real.log (1 - r₁ ^ 2) := Real.log_lt_log hv₂ hv_lt
  linarith

/-- `theorem3Lhs` is continuous on `Set.Ico 0 1`. -/
theorem theorem3Lhs_continuousOn : ContinuousOn theorem3Lhs (Set.Ico 0 1) := by
  have h1mr : ContinuousOn (fun r : ℝ ↦ 1 - r ^ 2) (Set.Ico 0 1) :=
    continuousOn_const.sub (continuousOn_pow 2)
  have hne : ∀ r ∈ Set.Ico (0 : ℝ) 1, 1 - r ^ 2 ≠ 0 := fun r hr ↦ by nlinarith [hr.1, hr.2]
  refine (((continuousOn_const.mul (continuousOn_pow 2)).sub
    (continuousOn_const.mul (continuousOn_pow 4))).div (h1mr.pow 2) ?_).sub (h1mr.log hne)
  exact fun r hr ↦ pow_ne_zero 2 (hne r hr)

/-- As `r → 1⁻`, `theorem3Lhs r` tends to `+∞`. -/
theorem tendsto_theorem3Lhs_nhdsWithin_one :
    Filter.Tendsto theorem3Lhs (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ ↦ 1 - r ^ 2) 1 :=
        continuousAt_const.sub (continuousAt_id.pow 2)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      change 0 < 1 - r ^ 2
      nlinarith [hr.1, hr.2]
  have hinv : Tendsto (fun r : ℝ ↦ (1 - r ^ 2)⁻¹ - 2) (𝓝[<] (1 : ℝ)) atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_inv_nhdsGT_zero.comp hsub).atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hv : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hv_le : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  rw [theorem3Lhs_eq_inv_sum hv.ne']
  have hsq_pos : 0 ≤ ((1 - r ^ 2) ^ 2)⁻¹ := by positivity
  have hlog_nonpos : Real.log (1 - r ^ 2) ≤ 0 := Real.log_nonpos hv.le hv_le
  linarith

/-- Exact power-series expansion of `theorem3Lhs r` on `0 ≤ r < 1`:
`∑' n, (((n + 2)^2 / (n + 1)) * (r ^ 2) ^ (n + 1)) = theorem3Lhs r`. -/
theorem hasSum_theorem3Lhs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ)) * (r ^ 2) ^ (n + 1))
      (theorem3Lhs r) := by
  let u : ℝ := r ^ 2
  have hu0 : 0 ≤ u := sq_nonneg r
  have hu1 : u < 1 := by dsimp [u]; nlinarith
  have h1mu : 1 - u ≠ 0 := by linarith
  have hA : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * u ^ (n + 1)) (u / (1 - u) ^ 2) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one (r := u)
      (by rw [Real.norm_of_nonneg hu0]; exact hu1))
    simpa using h0
  have hB : HasSum (fun n : ℕ ↦ 2 * u ^ (n + 1)) (2 * u / (1 - u)) := by
    have h0 := (hasSum_geometric_of_lt_one hu0 hu1).mul_left (2 * u)
    rw [← div_eq_mul_inv] at h0
    refine h0.congr_fun fun n ↦ ?_
    rw [pow_succ' u n]
    ring
  have hC : HasSum (fun n : ℕ ↦ u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - u)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg hu0])
  have htot := (hA.add hB).add hC
  have hrhs : u / (1 - u) ^ 2 + 2 * u / (1 - u) + -Real.log (1 - u) = theorem3Lhs r := by
    rw [theorem3Lhs_apply]
    dsimp [u]
    have hrat : r ^ 2 / (1 - r ^ 2) ^ 2 + 2 * r ^ 2 / (1 - r ^ 2) =
        (3 * r ^ 2 - 2 * r ^ 4) / (1 - r ^ 2) ^ 2 := by
      field_simp [h1mu]
      ring
    linarith
  rw [hrhs] at htot
  refine htot.congr_fun fun n ↦ ?_
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hn2]
  field_simp [hm]
  ring

/-- For every `c > 0`, the equation `theorem3Lhs r = c` has a unique real root in `Set.Ioo 0 1`. -/
theorem existsUnique_theorem3Radius {c : ℝ} (hc : 0 < c) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ theorem3Lhs r = c := by
  obtain ⟨R, hRc, hRIoo⟩ :=
    ((tendsto_atTop.mp tendsto_theorem3Lhs_nhdsWithin_one c).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hcont : ContinuousOn theorem3Lhs (Set.Icc 0 R) :=
    theorem3Lhs_continuousOn.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hRIoo.2⟩
  obtain ⟨r, hrIcc, hrc⟩ :=
    intermediate_value_Icc hRIoo.1.le hcont ⟨by rw [theorem3Lhs_zero]; exact hc.le, hRc⟩
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hrIcc.1 with rfl | hpos
    · rw [theorem3Lhs_zero] at hrc
      linarith
    · exact hpos
  refine ⟨r, ⟨⟨hr_pos, hrIcc.2.trans_lt hRIoo.2⟩, hrc⟩, fun r' ⟨hr'Ioo, hr'c⟩ ↦ ?_⟩
  exact theorem3Lhs_strictMonoOn.injOn ⟨hr'Ioo.1.le, hr'Ioo.2⟩
    ⟨hr_pos.le, hrIcc.2.trans_lt hRIoo.2⟩ (hr'c.trans hrc.symm)

/-- The unique root in `(0, 1)` of `theorem3Lhs r = c` (taking value `0` when `c ≤ 0`). -/
@[expose] noncomputable def theorem3Radius (c : ℝ) : ℝ :=
  sInf {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧ theorem3Lhs r = c}

/-- Definitional formula for `theorem3Radius`. -/
theorem theorem3Radius_def :
    theorem3Radius = fun c : ℝ ↦ sInf {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧ theorem3Lhs r = c} :=
  rfl

/-- Pointwise evaluation formula for `theorem3Radius`. -/
theorem theorem3Radius_apply (c : ℝ) :
    theorem3Radius c = sInf {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧ theorem3Lhs r = c} :=
  rfl

private lemma theorem3Radius_spec {c : ℝ} (hc : 0 < c) :
    theorem3Radius c ∈ Set.Ioo (0 : ℝ) 1 ∧ theorem3Lhs (theorem3Radius c) = c := by
  obtain ⟨r₀, hr₀, huniq⟩ := existsUnique_theorem3Radius hc
  have hset : {r : ℝ | r ∈ Set.Ioo (0 : ℝ) 1 ∧ theorem3Lhs r = c} = {r₀} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hr₀, fun r hr ↦ huniq r hr⟩
  rw [theorem3Radius_apply, hset, csInf_singleton]
  exact hr₀

/-- For `c > 0`, `theorem3Radius c` lies in the open interval `Set.Ioo 0 1`. -/
theorem theorem3Radius_mem_Ioo {c : ℝ} (hc : 0 < c) :
    theorem3Radius c ∈ Set.Ioo (0 : ℝ) 1 :=
  (theorem3Radius_spec hc).1

/-- For `c > 0`, `theorem3Radius c` satisfies `theorem3Lhs (theorem3Radius c) = c`. -/
theorem theorem3Lhs_theorem3Radius {c : ℝ} (hc : 0 < c) :
    theorem3Lhs (theorem3Radius c) = c :=
  (theorem3Radius_spec hc).2

/-- Uniqueness characterization of `theorem3Radius c` for `c > 0`: any `r ∈ Set.Ioo 0 1` with
`theorem3Lhs r = c` equals `theorem3Radius c`. -/
theorem eq_theorem3Radius_of_mem_Ioo {c r : ℝ} (hc : 0 < c) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (heq : theorem3Lhs r = c) : r = theorem3Radius c := by
  obtain ⟨r₀, hr₀, huniq⟩ := existsUnique_theorem3Radius hc
  exact (huniq r ⟨hr, heq⟩).trans
    (huniq (theorem3Radius c) ⟨theorem3Radius_mem_Ioo hc, theorem3Lhs_theorem3Radius hc⟩).symm

/-- `theorem3Radius` is strictly increasing on `Set.Ioi 0`. -/
theorem theorem3Radius_strictMonoOn : StrictMonoOn theorem3Radius (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hr₁ := theorem3Radius_mem_Ioo hc₁
  have hr₂ := theorem3Radius_mem_Ioo hc₂
  by_contra hge
  push Not at hge
  have hmono : theorem3Lhs (theorem3Radius c₂) ≤ theorem3Lhs (theorem3Radius c₁) :=
    theorem3Lhs_strictMonoOn.monotoneOn ⟨hr₂.1.le, hr₂.2⟩ ⟨hr₁.1.le, hr₁.2⟩ hge
  rw [theorem3Lhs_theorem3Radius hc₁, theorem3Lhs_theorem3Radius hc₂] at hmono
  linarith

end RadialRootAnalysis

/-! ### Transform $\mathcal{U}$-radius for `Complex.IsSchlicht` and Koebe non-vacuity -/

section SchlichtTransformRadius

/-- For every normalized schlicht function `f ∈ Complex.IsSchlicht` with nonvanishing second Taylor
coefficient `a₂ = Complex.taylorCoeffZero f 2 ≠ 0`, the Obradović–Tuneski transform
`obradovicTuneskiTransform f` belongs to `IsAksentievClassUOnBall` on the disc of radius
`theorem3Radius (‖a₂‖ ^ 2)`. -/
theorem theorem3 {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0) :
    IsAksentievClassUOnBall (theorem3Radius (‖Complex.taylorCoeffZero f 2‖ ^ 2))
      (obradovicTuneskiTransform f) := by
  have hfA : Complex.IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
    fun _ hz ↦ dslope_ne_zero_of_isSchlicht hf hz
  let g : ℂ → ℂ := obradovicTuneskiTransform f
  have hgA : Complex.IsNormalizedAnalytic g :=
    isNormalizedAnalytic_obradovicTuneskiTransform hfA hne ha₂
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  have ha₂_pos : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂
  have hc : 0 < ‖a₂‖ ^ 2 := sq_pos_of_pos ha₂_pos
  set r : ℝ := theorem3Radius (‖a₂‖ ^ 2)
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := theorem3Radius_mem_Ioo hc
  obtain ⟨hr0, hr1⟩ := hr_mem
  have hr_eq : theorem3Lhs r = ‖a₂‖ ^ 2 := theorem3Lhs_theorem3Radius hc
  let h : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * g ((r : ℂ) * w)
  have hhA : Complex.IsNormalizedAnalytic h := isNormalizedAnalytic_rescale hr0 hr1.le hgA
  let b : ℕ → ℂ := Complex.taylorCoeffZero (invRatio f)
  let u : ℕ → ℝ := fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖b (n + 2)‖
  let v : ℕ → ℝ := fun n ↦ (((n + 2 : ℕ) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * r ^ (n + 1)
  have hfin_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero h (n + 2)‖ ≤ 1 := by
    intro N
    have hterm : ∀ n : ℕ,
        ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero h (n + 2)‖ = ‖a₂‖⁻¹ * (u n * v n) := by
      intro n
      have hc1 : Complex.taylorCoeffZero h (n + 2) =
          (b (n + 2) / (-a₂)) * (r : ℂ) ^ (n + 1) := by
        rw [taylorCoeffZero_rescale_succ hr0 hr1.le hgA (n + 1),
          taylorCoeffZero_obradovicTuneskiTransform_add_two hfA hne n]
      have hsq_ne : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by positivity)
      rw [hc1, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      dsimp [u, v]
      field_simp [ha₂_pos.ne', hsq_ne]
    have hu_sq : ∑ n ∈ Finset.range N, u n ^ 2 ≤ 1 := by
      have heq_u : ∀ n : ℕ, u n ^ 2 = ((n + 1 : ℕ) : ℝ) * ‖b (n + 2)‖ ^ 2 := fun n ↦ by
        dsimp [u]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc
        ∑ n ∈ Finset.range N, u n ^ 2
          = ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 2)‖ ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ heq_u n
        _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 2)‖ ^ 2 :=
            (summable_mul_norm_sq_invRatio_of_isSchlicht hf).sum_le_tsum (Finset.range N)
              fun n _ ↦ by positivity
        _ ≤ 1 := tsum_mul_norm_sq_invRatio_le_one_of_isSchlicht hf
    have hv_sq : ∑ n ∈ Finset.range N, v n ^ 2 ≤ ‖a₂‖ ^ 2 := by
      have heq_v : ∀ n : ℕ,
          v n ^ 2 = (((n + 2 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ)) * (r ^ 2) ^ (n + 1) := fun n ↦ by
        dsimp [v]
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
        ring
      have hsum_v := hasSum_theorem3Lhs hr0.le hr1
      calc
        ∑ n ∈ Finset.range N, v n ^ 2
          = ∑ n ∈ Finset.range N,
              (((n + 2 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ)) * (r ^ 2) ^ (n + 1) :=
            Finset.sum_congr rfl fun n _ ↦ heq_v n
        _ ≤ ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ)) * (r ^ 2) ^ (n + 1) :=
            hsum_v.summable.sum_le_tsum (Finset.range N) fun n _ ↦ by positivity
        _ = theorem3Lhs r := hsum_v.tsum_eq
        _ = ‖a₂‖ ^ 2 := hr_eq
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) u v
    have hsu : Real.sqrt (∑ n ∈ Finset.range N, u n ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hu_sq
    have hsv : Real.sqrt (∑ n ∈ Finset.range N, v n ^ 2) ≤ ‖a₂‖ := by
      simpa [Real.sqrt_sq ha₂_pos.le] using Real.sqrt_le_sqrt hv_sq
    calc
      ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero h (n + 2)‖
        = ∑ n ∈ Finset.range N, ‖a₂‖⁻¹ * (u n * v n) := Finset.sum_congr rfl fun n _ ↦ hterm n
      _ = ‖a₂‖⁻¹ * ∑ n ∈ Finset.range N, u n * v n := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖a₂‖⁻¹ * (Real.sqrt (∑ n ∈ Finset.range N, u n ^ 2) *
            Real.sqrt (∑ n ∈ Finset.range N, v n ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ ‖a₂‖⁻¹ * (1 * ‖a₂‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsu hsv (Real.sqrt_nonneg _) zero_le_one) (by positivity)
      _ = 1 := by rw [one_mul, inv_mul_cancel₀ ha₂_pos.ne']
  have hsummable :
      Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero h (n + 2)‖) :=
    summable_of_sum_range_le (fun n ↦ by positivity) hfin_le
  exact (isAksentievClassUOnBall_iff r g).mpr ⟨hr0, hr1.le, hgA,
    isAksentievClassU_of_coeff_sum_le_one hhA hsummable
      (hsummable.tsum_le_of_sum_range_le hfin_le)⟩

/-- By Bieberbach's second-coefficient bound `‖a₂‖ ≤ 2`, for every `f ∈ Complex.IsSchlicht` with
`a₂ ≠ 0`, the radius `theorem3Radius (‖a₂‖ ^ 2)` satisfies
`theorem3Radius (‖a₂‖ ^ 2) ≤ theorem3Radius 4`. -/
theorem theorem3Radius_le_four_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0) :
    theorem3Radius (‖Complex.taylorCoeffZero f 2‖ ^ 2) ≤ theorem3Radius 4 := by
  have ha₂_pos : 0 < ‖Complex.taylorCoeffZero f 2‖ := norm_pos_iff.mpr ha₂
  have hb : ‖Complex.taylorCoeffZero f 2‖ ≤ 2 := by
    rw [Complex.taylorCoeffZero_def, show (2 : ℕ).factorial = 2 by rfl, Nat.cast_ofNat]
    exact Complex.norm_iteratedDeriv_two_zero_div_two_le_two hf
  have hsq : ‖Complex.taylorCoeffZero f 2‖ ^ 2 ≤ 4 := by nlinarith
  exact theorem3Radius_strictMonoOn.monotoneOn (sq_pos_of_pos ha₂_pos) (by norm_num : (0 : ℝ) < 4)
    hsq

private lemma taylorCoeffZero_koebeFun_two :
    Complex.taylorCoeffZero Complex.koebeFun 2 = 2 := by
  rw [Complex.taylorCoeffZero_def, show (2 : ℕ).factorial = 2 by rfl, Nat.cast_ofNat]
  have h0 := Complex.iteratedDeriv_two_rotatedKoebeFun_zero 0
  rw [funext Complex.rotatedKoebeFun_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at h0
  exact h0

/-- Concrete specialization of `theorem3` to the Koebe function `Complex.koebeFun`, whose
Obradović–Tuneski transform belongs to `IsAksentievClassUOnBall (theorem3Radius 4)`. -/
theorem isAksentievClassUOnBall_obradovicTuneskiTransform_koebeFun :
    IsAksentievClassUOnBall (theorem3Radius 4)
      (obradovicTuneskiTransform Complex.koebeFun) := by
  have ha2 : Complex.taylorCoeffZero Complex.koebeFun 2 ≠ 0 := by
    rw [taylorCoeffZero_koebeFun_two]; norm_num
  have hthm := theorem3 Complex.isSchlicht_koebeFun ha2
  have hnorm : ‖Complex.taylorCoeffZero Complex.koebeFun 2‖ ^ 2 = 4 := by
    rw [taylorCoeffZero_koebeFun_two]; norm_num
  rwa [hnorm] at hthm

/-- Intended-domain non-vacuity witness for `theorem3`: `Complex.koebeFun` belongs to
`Complex.IsSchlicht`, has nonvanishing second Taylor coefficient, and its Obradović–Tuneski
transform belongs to `IsAksentievClassUOnBall` at `theorem3Radius (‖a₂‖ ^ 2)`. -/
theorem exists_theorem3_applicable :
    ∃ f : ℂ → ℂ, Complex.IsSchlicht f ∧ Complex.taylorCoeffZero f 2 ≠ 0 ∧
      IsAksentievClassUOnBall (theorem3Radius (‖Complex.taylorCoeffZero f 2‖ ^ 2))
        (obradovicTuneskiTransform f) := by
  have ha2 : Complex.taylorCoeffZero Complex.koebeFun 2 ≠ 0 := by
    rw [taylorCoeffZero_koebeFun_two]; norm_num
  exact ⟨Complex.koebeFun, Complex.isSchlicht_koebeFun, ha2,
    theorem3 Complex.isSchlicht_koebeFun ha2⟩

end SchlichtTransformRadius

end Papers.arxiv_2209_12688
