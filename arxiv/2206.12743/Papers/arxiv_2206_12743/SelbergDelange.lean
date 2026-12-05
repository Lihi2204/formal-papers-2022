module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12743.ContourLemmas
public import Papers.arxiv_2206_12743.EulerCofactor

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Analytic.Binomial

/-!
# Selberg–Delange Moment Asymptotics for $M_z(n)$ and $\widetilde{M}_z(n)$ (`arxiv-2206.12743`)

Uniform complex Selberg–Delange moment asymptotics for $M_z(n)$ and $\widetilde{M}_z(n)$ over
$\mathbb{F}_q[t]$ from Arghya Datta's
*On the distribution of polynomials having a given number of irreducible factors over finite fields*
(`arXiv:2206.12743`, `main-6.tex`), formalized under standard Lean
axioms uniformly in a minimum-factor-degree parameter `d₀ ≥ 1`, together with the rescaled Hankel
contour evaluation of the singular main term at $u = 1 / q$. Writing the leading factor as
`z * monicEulerH F z` (`= F_z(1 / q) * (Complex.Gamma z)⁻¹`) makes the analytic continuation across
all nonpositive integer poles of $\Gamma$ manifest.

## Main declarations

* `exists_norm_rescaledHankelMainTerm_sub_le`: rescaled $u = (1 - w / n) / q$ Hankel contour
  evaluation yielding $q^n n^{z - 1} ((\Gamma(z))^{-1} + O_{\eta, A}(1 / n))$.
* `exists_norm_degGeOmegaMoment_sub_le`: uniform complex moment error bound on closed disks
  `‖z‖ ≤ r < q ^ d₀` for any `d₀ ≥ 1`, valid across all nonpositive integer poles of $\Gamma$.
* `exists_norm_monicOmegaMoment_sub_le`, `monicOmegaMoment_uniform_asymptotic`,
  `monicOmegaMoment_asymptotic`: uniform complex moment error bounds and `IsBigO` formulations for
  $M_z(n)$ on `‖z‖ ≤ q - ε` and `‖z‖ < q`.
* `exists_norm_rootFreeOmegaMoment_sub_le`, `rootFreeOmegaMoment_uniform_asymptotic`,
  `rootFreeOmegaMoment_asymptotic`: uniform complex moment error bounds and `IsBigO` formulations
  for $\widetilde{M}_z(n)$ on `‖z‖ ≤ q ^ 2 - δ` and `‖z‖ < q ^ 2`, together with analyticity of
  $h(z)$.
* `im_iteratedDeriv_rootFreeEulerH_zero`, `ofReal_re_iteratedDeriv_rootFreeEulerH_zero`,
  `hasSum_re_taylorSeries_rootFreeEulerH`: reality of Maclaurin derivatives
  `iteratedDeriv m (rootFreeEulerH F) 0` and real Taylor expansion of `realRootFreeEulerH F`.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`):
  * `\label{la}` and `\label{lx}` (lines 175–179 & 327–362):
    `exists_norm_rescaledHankelMainTerm_sub_le`, `exists_norm_monicOmegaMoment_sub_le`,
    `monicOmegaMoment_uniform_asymptotic`, `monicOmegaMoment_asymptotic`.
  * `\label{lb}` and `\label{lh}` (lines 180–184 & 645–724):
    `exists_norm_rootFreeOmegaMoment_sub_le`, `rootFreeOmegaMoment_uniform_asymptotic`,
    `rootFreeOmegaMoment_asymptotic`.

## Formalization Notes

None.
-/

public section

open Filter Set Asymptotics
open scoped Real Topology NNReal ENNReal

namespace Papers.arxiv_2206_12743

open Polynomial

section MomentAsymptotics

variable {F : Type*} [Field F] [Finite F]

private lemma norm_cauchyPowerSeries_zero_coeff_le {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hg_cont : ContinuousOn g (Metric.sphere 0 R))
    (hg : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖g w‖ ≤ M) (k : ℕ) :
    ‖(cauchyPowerSeries g 0 R).coeff k‖ ≤ M * R⁻¹ ^ k := by
  have h1 : ‖(cauchyPowerSeries g 0 R).coeff k‖ = ‖cauchyPowerSeries g 0 R k‖ :=
    (FormalMultilinearSeries.norm_apply_eq_norm_coef (p := cauchyPowerSeries g 0 R) (n := k)).symm
  rw [h1]
  have h2 := norm_cauchyPowerSeries_le g 0 R k
  rw [abs_of_pos hR] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hint : IntervalIntegrable (fun θ : ℝ ↦ ‖g (circleMap 0 R θ)‖) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (hg_cont.comp (continuous_circleMap 0 R).continuousOn
      (fun θ _ ↦ circleMap_mem_sphere 0 hR.le θ)).norm.intervalIntegrable
  have hint_le : ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 R θ)‖ ≤
      ∫ _ : ℝ in 0..2 * Real.pi, M :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le hint intervalIntegrable_const
      fun θ _ ↦ hg _ (circleMap_mem_sphere 0 hR.le θ)
  calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 R θ)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, M :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [Real.pi_ne_zero]

private lemma exists_radius_in_degGeSelbergDelangeRegion {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < (Nat.card F : ℝ) ^ d₀) :
    ∃ R : ℝ, (Nat.card F : ℝ)⁻¹ < R ∧ R < (Nat.card F : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (∀ u z : ℂ, ‖u‖ ≤ R → ‖z‖ ≤ r → (u, z) ∈ degGeSelbergDelangeRegion F d₀) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hinv_lt_half : (Nat.card F : ℝ)⁻¹ < (Nat.card F : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (Nat.card F : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  set R₁ : ℝ := ((Nat.card F : ℝ)⁻¹ + (Nat.card F : ℝ) ^ (-(1 / 2 : ℝ))) / 2
  have hR₁_gt : (Nat.card F : ℝ)⁻¹ < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < (Nat.card F : ℝ) ^ (-(1 / 2 : ℝ)) := by dsimp [R₁]; linarith
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine ⟨R₁, hR₁_gt, hR₁_lt, fun u z hu hz ↦ ?_⟩
    have hz0 : z = 0 := norm_le_zero_iff.mp hz
    subst hz0
    rw [mem_degGeSelbergDelangeRegion]
    exact ⟨by simp, by simp, hu.trans_lt hR₁_lt⟩
  · set R₂ : ℝ := (r⁻¹) ^ ((d₀ : ℝ)⁻¹)
    have hr_inv_gt : (Nat.card F : ℝ)⁻¹ ^ d₀ < r⁻¹ := by
      rw [inv_pow]
      exact (inv_lt_inv₀ (pow_pos hq_pos _) hr_pos).mpr hr
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀
    have hR₂_gt : (Nat.card F : ℝ)⁻¹ < R₂ := by
      have h1 := Real.rpow_lt_rpow (by positivity) hr_inv_gt (inv_pos.mpr hd₀_pos)
      rwa [← Real.rpow_natCast ((Nat.card F : ℝ)⁻¹) d₀,
        ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hd₀_pos.ne', Real.rpow_one] at h1
    set R' : ℝ := ((Nat.card F : ℝ)⁻¹ + min R₁ R₂) / 2
    have hmin_gt : (Nat.card F : ℝ)⁻¹ < min R₁ R₂ := lt_min hR₁_gt hR₂_gt
    have hR'_gt : (Nat.card F : ℝ)⁻¹ < R' := by dsimp [R']; linarith
    have hR'_lt1 : R' < R₁ := by dsimp [R']; linarith [min_le_left R₁ R₂]
    have hR'_lt2 : R' < R₂ := by dsimp [R']; linarith [min_le_right R₁ R₂]
    have hR'_pos : 0 < R' := (inv_pos.mpr hq_pos).trans hR'_gt
    refine ⟨R', hR'_gt, hR'_lt1.trans hR₁_lt, fun u z hu hz ↦ ?_⟩
    rw [mem_degGeSelbergDelangeRegion]
    refine ⟨hz.trans_lt hr, ?_, hu.trans_lt (hR'_lt1.trans hR₁_lt)⟩
    have hR₂_pow : R₂ ^ (d₀ : ℝ) = r⁻¹ := by
      dsimp only [R₂]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd₀_pos.ne', Real.rpow_one]
    have hR'_pow : R' ^ d₀ < r⁻¹ := by
      have h1 := Real.rpow_lt_rpow hR'_pos.le hR'_lt2 hd₀_pos
      rwa [Real.rpow_natCast, hR₂_pow] at h1
    rw [norm_mul, norm_pow]
    calc ‖z‖ * ‖u‖ ^ d₀ ≤ r * R' ^ d₀ :=
          mul_le_mul hz (pow_le_pow_left₀ (norm_nonneg u) hu d₀) (by positivity) hr_pos.le
      _ < r * r⁻¹ := mul_lt_mul_of_pos_left hR'_pow hr_pos
      _ = 1 := mul_inv_cancel₀ hr_pos.ne'

private lemma pow_series_coeff_unique {a b : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : ∀ u ∈ Metric.ball (0 : ℂ) ρ, HasSum (fun n : ℕ ↦ a n * u ^ n) (∑' n : ℕ, b n * u ^ n))
    (hb : ∀ u ∈ Metric.ball (0 : ℂ) ρ, Summable (fun n : ℕ ↦ b n * u ^ n)) :
    a = b := by
  let pa : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  let pb : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b
  have hpa : HasFPowerSeriesAt (fun u : ℂ ↦ ∑' n : ℕ, b n * u ^ n) pa 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with u hu
    rw [zero_add]
    exact (ha u hu).congr_fun fun n ↦ by simp [pa, mul_comm]
  have hpb : HasFPowerSeriesAt (fun u : ℂ ↦ ∑' n : ℕ, b n * u ^ n) pb 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with u hu
    rw [zero_add]
    exact (hb u hu).hasSum.congr_fun fun n ↦ by simp [pb, mul_comm]
  exact (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ a b).mp
    (hpa.eq_formalMultilinearSeries hpb)

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -w) (by simpa using hw)

private lemma polyZeta_cpow_eq_inv_one_sub_cpow {u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (z : ℂ) :
    polyZeta F u ^ z = 1 / (1 - (Nat.card F : ℂ) * u) ^ z := by
  have hqu : ‖(Nat.card F : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]
    exact natCard_mul_lt_one_of_lt_inv hu
  have hslit := one_sub_mem_slitPlane hqu
  rw [polyZeta_def, one_div, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hslit)]

private lemma hasSum_polyZeta_cpow {u : ℂ} (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) (z : ℂ) :
    HasSum (fun n : ℕ ↦ Ring.multichoose z n * ((Nat.card F : ℂ) ^ n * u ^ n))
      (polyZeta F u ^ z) := by
  have hqu : ‖(Nat.card F : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]
    exact natCard_mul_lt_one_of_lt_inv hu
  rw [polyZeta_cpow_eq_inv_one_sub_cpow hu z]
  exact (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one hqu).congr_fun
    fun n ↦ by rw [mul_pow]

private lemma summable_norm_multichoose_mul_pow (w : ℂ) {v : ℂ} (hv : ‖v‖ < 1) :
    Summable (fun n : ℕ ↦ ‖Ring.multichoose w n * v ^ n‖) := by
  have hmem : v ∈ Metric.eball (0 : ℂ) 1 := by
    rwa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.coe_one,
      ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero w).r_le
  have hsum := (FormalMultilinearSeries.ofScalars ℂ
    fun n ↦ Ring.choose (w + n - 1) n).summable_norm_apply (Metric.eball_subset_eball h hmem)
  exact hsum.congr fun n ↦ by simp [Ring.multichoose_eq, mul_comm]

private lemma polyZeta_cpow_mul_cofactor_decomp {d₀ : ℕ} {z u : ℂ}
    (hu : ‖u‖ < (Nat.card F : ℝ)⁻¹) :
    polyZeta F u ^ z * degGeOmegaCofactor F d₀ z u =
      polyZeta F u ^ z * degGeOmegaCofactor F d₀ z (1 / (Nat.card F : ℂ)) -
        ((Nat.card F : ℂ))⁻¹ * polyZeta F u ^ (z - 1) *
          dslope (degGeOmegaCofactor F d₀ z) (1 / (Nat.card F : ℂ)) u := by
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hq_ne : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqu : ‖(Nat.card F : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]; exact natCard_mul_lt_one_of_lt_inv hu
  have hslit := one_sub_mem_slitPlane hqu
  have h1qu_ne : 1 - (Nat.card F : ℂ) * u ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hdslope : degGeOmegaCofactor F d₀ z u =
      degGeOmegaCofactor F d₀ z (1 / (Nat.card F : ℂ)) +
        (u - 1 / (Nat.card F : ℂ)) *
          dslope (degGeOmegaCofactor F d₀ z) (1 / (Nat.card F : ℂ)) u := by
    have h := sub_smul_dslope (degGeOmegaCofactor F d₀ z) (1 / (Nat.card F : ℂ)) u
    rw [smul_eq_mul] at h
    linear_combination -h
  have hzeta_rel : polyZeta F u ^ z * (u - 1 / (Nat.card F : ℂ)) =
      -((Nat.card F : ℂ))⁻¹ * polyZeta F u ^ (z - 1) := by
    have h_u_sub : u - 1 / (Nat.card F : ℂ) =
        -((Nat.card F : ℂ))⁻¹ * (1 - (Nat.card F : ℂ) * u) := by
      field_simp [hq_ne]; ring
    have h_cpow : (1 / (1 - (Nat.card F : ℂ) * u) ^ z) * (1 - (Nat.card F : ℂ) * u) =
        1 / (1 - (Nat.card F : ℂ) * u) ^ (z - 1) := by
      have hz_split : (1 - (Nat.card F : ℂ) * u) ^ z =
          (1 - (Nat.card F : ℂ) * u) ^ (z - 1) * (1 - (Nat.card F : ℂ) * u) := by
        calc (1 - (Nat.card F : ℂ) * u) ^ z
            = (1 - (Nat.card F : ℂ) * u) ^ ((z - 1) + 1) := by ring_nf
          _ = (1 - (Nat.card F : ℂ) * u) ^ (z - 1) * (1 - (Nat.card F : ℂ) * u) ^ (1 : ℂ) :=
              Complex.cpow_add _ _ h1qu_ne
          _ = (1 - (Nat.card F : ℂ) * u) ^ (z - 1) * (1 - (Nat.card F : ℂ) * u) := by
              rw [Complex.cpow_one]
      have hpow_ne : (1 - (Nat.card F : ℂ) * u) ^ (z - 1) ≠ 0 :=
        mt (Complex.cpow_eq_zero_iff _ _).mp fun h0 ↦ h1qu_ne h0.1
      rw [hz_split]
      field_simp [h1qu_ne, hpow_ne]
    rw [polyZeta_cpow_eq_inv_one_sub_cpow hu z, polyZeta_cpow_eq_inv_one_sub_cpow hu (z - 1),
      h_u_sub, ← mul_assoc, mul_right_comm _ (-((Nat.card F : ℂ))⁻¹), h_cpow, mul_comm]
  rw [hdslope, mul_add, ← mul_assoc, hzeta_rel, mul_assoc]
  ring

private lemma degGeOmegaMoment_eq_cofactor_eval_sub_conv {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    {R : ℝ} (hRq : (Nat.card F : ℝ)⁻¹ < R)
    {z : ℂ} (huz : ∀ u : ℂ, ‖u‖ ≤ R → (u, z) ∈ degGeSelbergDelangeRegion F d₀) (n : ℕ) :
    degGeOmegaMoment F d₀ z n =
      Ring.multichoose z n * (Nat.card F : ℂ) ^ n *
          degGeOmegaCofactor F d₀ z (1 / (Nat.card F : ℂ)) -
        ((Nat.card F : ℂ))⁻¹ *
          ∑ m ∈ Finset.range (n + 1),
            Ring.multichoose (z - 1) m *
              ((Nat.card F : ℂ) ^ m *
                (cauchyPowerSeries (dslope (degGeOmegaCofactor F d₀ z) (1 / (Nat.card F : ℂ)))
                  0 R).coeff (n - m)) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hR_pos : 0 < R := (inv_pos.mpr hq_pos).trans hRq
  set u₀ : ℂ := 1 / (Nat.card F : ℂ)
  have hu₀_ball : u₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [u₀]
    rw [one_div, norm_inv, Complex.norm_natCast]; exact hRq
  set f : ℂ → ℂ := degGeOmegaCofactor F d₀ z
  set g : ℂ → ℂ := dslope f u₀
  set c : ℕ → ℂ := fun k ↦ (cauchyPowerSeries g 0 R).coeff k
  let U : Set ℂ := (fun u : ℂ ↦ (u, z)) ⁻¹' degGeSelbergDelangeRegion F d₀
  have hU_open : IsOpen U :=
    (isOpen_degGeSelbergDelangeRegion F d₀).preimage (continuous_id.prodMk continuous_const)
  have hf_diff : DifferentiableOn ℂ f U :=
    (differentiableOn_degGeOmegaCofactor F hd₀).comp
      (differentiableOn_id.prodMk (differentiableOn_const z)) fun _ hu ↦ hu
  have hclosed_sub : Metric.closedBall (0 : ℂ) R ⊆ U := fun u hu ↦ huz u (by simpa using hu)
  have hg_diff : DifferentiableOn ℂ g U :=
    (Complex.differentiableOn_dslope
      (hU_open.mem_nhds (hclosed_sub (Metric.ball_subset_closedBall hu₀_ball)))).mpr hf_diff
  set R_nn : ℝ≥0 := ⟨R, hR_pos.le⟩
  have hR_nn_pos : 0 < R_nn := hR_pos
  have hg_fps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R_nn) 0 R_nn :=
    (hg_diff.mono hclosed_sub).hasFPowerSeriesOnBall hR_nn_pos
  set ρ : ℝ := (Nat.card F : ℝ)⁻¹ / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt_q : ρ < (Nat.card F : ℝ)⁻¹ := by dsimp [ρ]; linarith [inv_pos.mpr hq_pos]
  have hρ_lt_R : ρ < R := hρ_lt_q.trans hRq
  let b : ℕ → ℂ := fun k ↦
    Ring.multichoose z k * (Nat.card F : ℂ) ^ k * f u₀ -
      ((Nat.card F : ℂ))⁻¹ *
        ∑ m ∈ Finset.range (k + 1), Ring.multichoose (z - 1) m * ((Nat.card F : ℂ) ^ m * c (k - m))
  have hb_hasSum : ∀ u ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun k : ℕ ↦ b k * u ^ k) (degGeOmegaGenFun F d₀ z u) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu_inv : ‖u‖ < (Nat.card F : ℝ)⁻¹ := hu.trans hρ_lt_q
    have hu_R : ‖u‖ < R := hu.trans hρ_lt_R
    have huz_reg : (u, z) ∈ degGeSelbergDelangeRegion F d₀ := huz u hu_R.le
    have hzu : ‖z * u ^ d₀‖ < 1 := (mem_degGeSelbergDelangeRegion.mp huz_reg).2.1
    have hqu : ‖(Nat.card F : ℂ) * u‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast]; exact natCard_mul_lt_one_of_lt_inv hu_inv
    have hs1 : HasSum (fun k : ℕ ↦ (Ring.multichoose z k * (Nat.card F : ℂ) ^ k * f u₀) * u ^ k)
        (polyZeta F u ^ z * f u₀) := by
      have h := (hasSum_polyZeta_cpow (F := F) hu_inv z).mul_right (f u₀)
      exact h.congr_fun fun k ↦ by ring
    have hg_sum : HasSum (fun k : ℕ ↦ c k * u ^ k) (g u) := by
      have hue : u ∈ Metric.eball (0 : ℂ) R_nn := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
          ← NNReal.coe_lt_coe]
        exact hu_R
      have h := hg_fps.hasSum hue
      rw [zero_add] at h
      exact h.congr_fun fun k ↦ by
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]; rfl
    have hg_norm : Summable (fun k : ℕ ↦ ‖c k * u ^ k‖) := by
      have hue : u ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries g 0 R_nn).radius := by
        refine Metric.eball_subset_eball hg_fps.r_le ?_
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
          ← NNReal.coe_lt_coe]
        exact hu_R
      have h := (cauchyPowerSeries g 0 R_nn).summable_norm_apply hue
      exact h.congr fun k ↦ by
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]; rfl
    have hz1_sum : HasSum
        (fun m : ℕ ↦ Ring.multichoose (z - 1) m * ((Nat.card F : ℂ) * u) ^ m)
        (polyZeta F u ^ (z - 1)) := by
      exact (hasSum_polyZeta_cpow (F := F) hu_inv (z - 1)).congr_fun fun m ↦ by rw [mul_pow]
    have hz1_norm : Summable
        (fun m : ℕ ↦ ‖Ring.multichoose (z - 1) m * ((Nat.card F : ℂ) * u) ^ m‖) :=
      summable_norm_multichoose_mul_pow (z - 1) hqu
    have hconv_raw := hasSum_sum_range_mul_of_summable_norm hz1_norm hg_norm
    rw [hz1_sum.tsum_eq, hg_sum.tsum_eq] at hconv_raw
    have hconv : HasSum (fun k : ℕ ↦
        (((Nat.card F : ℂ))⁻¹ *
          ∑ m ∈ Finset.range (k + 1),
            Ring.multichoose (z - 1) m * ((Nat.card F : ℂ) ^ m * c (k - m))) * u ^ k)
        (((Nat.card F : ℂ))⁻¹ * polyZeta F u ^ (z - 1) * g u) := by
      rw [mul_assoc]
      refine (hconv_raw.mul_left ((Nat.card F : ℂ))⁻¹).congr_fun fun k ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hpow : u ^ k = u ^ m * u ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le hmk]
      rw [hpow, mul_pow]
      ring
    have hdiff := hs1.sub hconv
    rw [← polyZeta_cpow_mul_cofactor_decomp hu_inv,
      ← degGeOmegaGenFun_eq_polyZeta_cpow_mul_cofactor hd₀ hu_inv hzu] at hdiff
    exact hdiff.congr_fun fun k ↦ by dsimp only [b]; ring
  have hfun : (fun k : ℕ ↦ degGeOmegaMoment F d₀ z k) = b := by
    refine pow_series_coeff_unique hρ_pos (fun u hu ↦ ?_) (fun u hu ↦ (hb_hasSum u hu).summable)
    rw [(hb_hasSum u hu).tsum_eq]
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu_inv : ‖u‖ < (Nat.card F : ℝ)⁻¹ := hu.trans hρ_lt_q
    have huz_reg : (u, z) ∈ degGeSelbergDelangeRegion F d₀ := huz u (hu.le.trans hρ_lt_R.le)
    exact hasSum_degGeOmegaMoment d₀ hu_inv (mem_degGeSelbergDelangeRegion.mp huz_reg).2.1
  exact congrFun hfun n

/-- Rescaled Hankel contour evaluation of the singular main term at $u = 1 / q$: under the
substitution $u = (1 - w / n) / q$ (`\delta = \eta q`), for any $A, \eta > 0$, uniformly for
$\|z\| \le A$ as $n \to \infty$,
$\|-(q^n / n) n^z \cdot \mathrm{clockwiseHankelPowIntegral}(\eta q, n, -z) -
q^n n^{z - 1} (\Gamma(z))^{-1}\| \le C q^n n^{\mathrm{Re}(z) - 2}$. -/
theorem exists_norm_rescaledHankelMainTerm_sub_le {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ A →
      ‖-((Nat.card F : ℂ) ^ n / (n : ℂ)) * (n : ℂ) ^ z *
            clockwiseHankelPowIntegral (η * (Nat.card F : ℝ)) n (-z) -
          (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹‖ ≤
        C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_clockwiseHankelPowIntegral_sub_neg_inv_Gamma_le hA (mul_pos hη hq_pos)
  refine ⟨C₀, hC₀_pos, ?_⟩
  filter_upwards [hC₀, eventually_ge_atTop 1] with n hn_bd hn1 z hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : -((Nat.card F : ℂ) ^ n / (n : ℂ)) * (n : ℂ) ^ z =
      -((Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)) := by
    have hz1 : (n : ℂ) ^ (z - 1) = (n : ℂ) ^ z * (n : ℂ)⁻¹ := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hn_ne, Complex.cpow_neg_one]
    rw [hz1, div_eq_mul_inv]
    ring
  have hdiff : -((Nat.card F : ℂ) ^ n / (n : ℂ)) * (n : ℂ) ^ z *
        clockwiseHankelPowIntegral (η * (Nat.card F : ℝ)) n (-z) -
      (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹ =
      -((Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)) *
        (clockwiseHankelPowIntegral (η * (Nat.card F : ℝ)) n (-z) -
          (-(Complex.Gamma (-(-z)))⁻¹)) := by
    rw [hcpow, neg_neg]
    ring
  rw [hdiff, norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_natCast,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    Complex.sub_re, Complex.one_re]
  have hbd := hn_bd (-z) (by simpa only [norm_neg] using hz)
  have hrpow : (n : ℝ) ^ (z.re - 1) * (C₀ / (n : ℝ)) = C₀ * (n : ℝ) ^ (z.re - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), mul_left_comm, ← Real.rpow_add hn_pos]
    congr 2
    ring
  calc (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 1) *
        ‖clockwiseHankelPowIntegral (η * (Nat.card F : ℝ)) n (-z) -
          (-(Complex.Gamma (-(-z)))⁻¹)‖
      ≤ (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 1) * (C₀ / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hbd (mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _))
    _ = C₀ * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
        rw [mul_assoc, hrpow]
        ring

private lemma exists_norm_degGeOmegaMoment_sub_le_of_nonneg {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < (Nat.card F : ℝ) ^ d₀) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖degGeOmegaMoment F d₀ z n -
          z * degGeEulerH F d₀ z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ ≤
        C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hq_ne : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨R, hRq, hR_half, hReg⟩ := exists_radius_in_degGeSelbergDelangeRegion (F := F) hd₀ hr0 hr
  have hR_pos : 0 < R := (inv_pos.mpr hq_pos).trans hRq
  set u₀ : ℂ := 1 / (Nat.card F : ℂ)
  -- Compact-set bound on `F_{d₀, z}(u)` for `(u, z) ∈ closedBall 0 R ×ˢ closedBall 0 r`
  let K : Set (ℂ × ℂ) := Metric.closedBall 0 R ×ˢ Metric.closedBall 0 r
  have hK_compact : IsCompact K := (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 r)
  have hKR : K ⊆ degGeSelbergDelangeRegion F d₀ := fun uz huz ↦
    hReg uz.1 uz.2 (by simpa using huz.1) (by simpa using huz.2)
  have hF_cont : ContinuousOn (fun uz : ℂ × ℂ ↦ degGeOmegaCofactor F d₀ uz.2 uz.1) K :=
    (differentiableOn_degGeOmegaCofactor F hd₀).continuousOn.mono hKR
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hF_cont
  set M_F : ℝ := max M₀ 0
  have hM_F_nonneg : 0 ≤ M_F := le_max_right M₀ 0
  have hF_bound : ∀ u z : ℂ, ‖u‖ ≤ R → ‖z‖ ≤ r → ‖degGeOmegaCofactor F d₀ z u‖ ≤ M_F :=
    fun u z hu hz ↦ (hM₀ (u, z) ⟨by simpa using hu, by simpa using hz⟩).trans (le_max_left M₀ 0)
  have hdist_pos : 0 < R - (Nat.card F : ℝ)⁻¹ := sub_pos.mpr hRq
  set M_g : ℝ := 2 * M_F / (R - (Nat.card F : ℝ)⁻¹)
  have hM_g_nonneg : 0 ≤ M_g := by dsimp [M_g]; positivity
  set θ : ℝ := ((Nat.card F : ℝ) * R)⁻¹
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_one : θ < 1 := by
    dsimp only [θ]
    rw [inv_lt_one_iff₀]
    have h1 : 1 < (Nat.card F : ℝ) * R :=
      (mul_inv_cancel₀ hq_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left hRq hq_pos)
    exact Or.inr h1
  obtain ⟨C_mc, hC_mc, hmc_bound⟩ := exists_norm_multichoose_sub_cpow_mul_inv_Gamma_le hr0
  obtain ⟨C_conv, hC_conv, hconv_bound⟩ :=
    exists_norm_sum_multichoose_sub_one_mul_le hr0 hθ_pos.le hθ_lt_one
  set C : ℝ := C_mc * M_F + (Nat.card F : ℝ)⁻¹ * C_conv * M_g + 1
  refine ⟨C, by dsimp [C]; positivity, fun n hn z hz ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmom_eq := degGeOmegaMoment_eq_cofactor_eval_sub_conv (F := F) hd₀ hRq
    (fun u hu ↦ hReg u z hu hz) n
  have hzH : z * degGeEulerH F d₀ z = (Complex.Gamma z)⁻¹ * degGeOmegaCofactor F d₀ z u₀ := by
    rw [degGeEulerH_def, ← mul_assoc, ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z]
  set g : ℂ → ℂ := dslope (degGeOmegaCofactor F d₀ z) u₀
  have hg_cont_sphere : ContinuousOn g (Metric.sphere 0 R) := by
    let U : Set ℂ := (fun u : ℂ ↦ (u, z)) ⁻¹' degGeSelbergDelangeRegion F d₀
    have hU_open : IsOpen U :=
      (isOpen_degGeSelbergDelangeRegion F d₀).preimage (continuous_id.prodMk continuous_const)
    have hf_diff : DifferentiableOn ℂ (degGeOmegaCofactor F d₀ z) U :=
      (differentiableOn_degGeOmegaCofactor F hd₀).comp
        (differentiableOn_id.prodMk (differentiableOn_const z)) fun _ hu ↦ hu
    have hu₀_norm_le : ‖u₀‖ ≤ R := by
      dsimp only [u₀]; rw [one_div, norm_inv, Complex.norm_natCast]; exact hRq.le
    have hu₀_U : u₀ ∈ U := hReg u₀ z hu₀_norm_le hz
    have hg_diff : DifferentiableOn ℂ g U :=
      (Complex.differentiableOn_dslope (hU_open.mem_nhds hu₀_U)).mpr hf_diff
    exact hg_diff.continuousOn.mono fun w hw ↦
      hReg w z (by simpa using Metric.sphere_subset_closedBall hw) hz
  have hg_sphere_le : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖g w‖ ≤ M_g := by
    intro w hw
    have hw_norm : ‖w‖ = R := by simpa using hw
    have hu₀_norm : ‖u₀‖ = (Nat.card F : ℝ)⁻¹ := by
      dsimp only [u₀]; rw [one_div, norm_inv, Complex.norm_natCast]
    have hw_ne : w ≠ u₀ := by
      intro heq; rw [heq, hu₀_norm] at hw_norm; linarith
    have hdslope_eq : g w = (w - u₀)⁻¹ * (degGeOmegaCofactor F d₀ z w -
        degGeOmegaCofactor F d₀ z u₀) := by
      simp [g, dslope_of_ne _ hw_ne, slope_def_field, div_eq_inv_mul]
    have hsub_norm : R - (Nat.card F : ℝ)⁻¹ ≤ ‖w - u₀‖ := by
      have h := norm_sub_norm_le w u₀
      rwa [hw_norm, hu₀_norm] at h
    have hnum_le : ‖degGeOmegaCofactor F d₀ z w - degGeOmegaCofactor F d₀ z u₀‖ ≤ 2 * M_F := by
      calc ‖degGeOmegaCofactor F d₀ z w - degGeOmegaCofactor F d₀ z u₀‖
          ≤ ‖degGeOmegaCofactor F d₀ z w‖ + ‖degGeOmegaCofactor F d₀ z u₀‖ := norm_sub_le _ _
        _ ≤ M_F + M_F := add_le_add (hF_bound w z hw_norm.le hz)
            (hF_bound u₀ z (hu₀_norm.trans_le hRq.le) hz)
        _ = 2 * M_F := by ring
    rw [hdslope_eq, norm_mul, norm_inv, ← div_eq_inv_mul]
    exact div_le_div₀ (by positivity) hnum_le hdist_pos hsub_norm
  let cSeq : ℕ → ℂ := fun k ↦
    (Nat.card F : ℂ) ^ (-(k : ℤ)) * (cauchyPowerSeries g 0 R).coeff k
  have hcSeq_le : ∀ k : ℕ, ‖cSeq k‖ ≤ M_g * θ ^ k := fun k ↦ by
    have hck := norm_cauchyPowerSeries_zero_coeff_le hR_pos hg_cont_sphere hg_sphere_le k
    dsimp only [cSeq, θ]
    rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow, Complex.norm_natCast, ← inv_pow,
      mul_inv, mul_pow]
    calc ((Nat.card F : ℝ)⁻¹) ^ k * ‖(cauchyPowerSeries g 0 R).coeff k‖
        ≤ ((Nat.card F : ℝ)⁻¹) ^ k * (M_g * R⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left hck (by positivity)
      _ = M_g * ((Nat.card F : ℝ)⁻¹ ^ k * R⁻¹ ^ k) := by ring
  have hconv_rewrite : (∑ m ∈ Finset.range (n + 1),
      Ring.multichoose (z - 1) m *
        ((Nat.card F : ℂ) ^ m * (cauchyPowerSeries g 0 R).coeff (n - m))) =
      (Nat.card F : ℂ) ^ n *
        ∑ m ∈ Finset.range (n + 1), Ring.multichoose (z - 1) m * cSeq (n - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    dsimp only [cSeq]
    have hpow : (Nat.card F : ℂ) ^ n * (Nat.card F : ℂ) ^ (-((n - m : ℕ) : ℤ)) =
        (Nat.card F : ℂ) ^ m := by
      rw [← zpow_natCast (Nat.card F : ℂ) n, ← zpow_add₀ hq_ne]
      have hexp : (n : ℤ) + -((n - m : ℕ) : ℤ) = (m : ℤ) := by omega
      rw [hexp, zpow_natCast]
    calc Ring.multichoose (z - 1) m *
          ((Nat.card F : ℂ) ^ m * (cauchyPowerSeries g 0 R).coeff (n - m))
        = Ring.multichoose (z - 1) m *
            (((Nat.card F : ℂ) ^ n * (Nat.card F : ℂ) ^ (-((n - m : ℕ) : ℤ))) *
              (cauchyPowerSeries g 0 R).coeff (n - m)) := by rw [hpow]
      _ = (Nat.card F : ℂ) ^ n *
            (Ring.multichoose (z - 1) m *
              ((Nat.card F : ℂ) ^ (-((n - m : ℕ) : ℤ)) *
                (cauchyPowerSeries g 0 R).coeff (n - m))) := by ring
  have hsplit_diff : degGeOmegaMoment F d₀ z n -
      z * degGeEulerH F d₀ z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) =
      (Nat.card F : ℂ) ^ n *
        ((Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹) *
            degGeOmegaCofactor F d₀ z u₀ -
          ((Nat.card F : ℂ))⁻¹ *
            ∑ m ∈ Finset.range (n + 1), Ring.multichoose (z - 1) m * cSeq (n - m)) := by
    rw [hmom_eq, hzH, hconv_rewrite]
    ring
  have hterm1 : ‖(Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹) *
      degGeOmegaCofactor F d₀ z u₀‖ ≤ C_mc * M_F * (n : ℝ) ^ (z.re - 2) := by
    rw [norm_mul]
    calc ‖Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹‖ *
          ‖degGeOmegaCofactor F d₀ z u₀‖
        ≤ (C_mc * (n : ℝ) ^ (z.re - 2)) * M_F :=
          mul_le_mul (hmc_bound n hn z hz)
            (hF_bound u₀ z
              (by dsimp [u₀]; rw [one_div, norm_inv, Complex.norm_natCast]; exact hRq.le) hz)
            (norm_nonneg _) (by positivity)
      _ = C_mc * M_F * (n : ℝ) ^ (z.re - 2) := by ring
  have hterm2 : ‖((Nat.card F : ℂ))⁻¹ *
      ∑ m ∈ Finset.range (n + 1), Ring.multichoose (z - 1) m * cSeq (n - m)‖ ≤
      (Nat.card F : ℝ)⁻¹ * C_conv * M_g * (n : ℝ) ^ (z.re - 2) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (Nat.card F : ℝ)⁻¹ *
          ‖∑ m ∈ Finset.range (n + 1), Ring.multichoose (z - 1) m * cSeq (n - m)‖
        ≤ (Nat.card F : ℝ)⁻¹ * (C_conv * M_g * (n : ℝ) ^ (z.re - 2)) :=
          mul_le_mul_of_nonneg_left (hconv_bound cSeq M_g hM_g_nonneg hcSeq_le n hn z hz)
            (by positivity)
      _ = (Nat.card F : ℝ)⁻¹ * C_conv * M_g * (n : ℝ) ^ (z.re - 2) := by ring
  rw [hsplit_diff, norm_mul, norm_pow, Complex.norm_natCast]
  calc (Nat.card F : ℝ) ^ n *
        ‖(Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹) *
            degGeOmegaCofactor F d₀ z u₀ -
          ((Nat.card F : ℂ))⁻¹ *
            ∑ m ∈ Finset.range (n + 1), Ring.multichoose (z - 1) m * cSeq (n - m)‖
      ≤ (Nat.card F : ℝ) ^ n *
          ((C_mc * M_F + (Nat.card F : ℝ)⁻¹ * C_conv * M_g) * (n : ℝ) ^ (z.re - 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    _ ≤ C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
        rw [← mul_assoc, mul_comm ((Nat.card F : ℝ) ^ n)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (Real.rpow_nonneg hn_pos.le _)
        dsimp [C]; linarith

/-- Uniform complex Selberg–Delange moment asymptotic on closed disks `‖z‖ ≤ r < q ^ d₀` for any
minimum irreducible-factor degree `d₀ ≥ 1`: there exists `C > 0` such that for all `n ≥ 1` and all
`z : ℂ` with `‖z‖ ≤ r`,
`‖degGeOmegaMoment F d₀ z n - z * degGeEulerH F d₀ z * q ^ n * n ^ (z - 1)‖ ≤`
`C * q ^ n * n ^ (z.re - 2)`. -/
theorem exists_norm_degGeOmegaMoment_sub_le {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {r : ℝ}
    (hr : r < (Nat.card F : ℝ) ^ d₀) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖degGeOmegaMoment F d₀ z n -
          z * degGeEulerH F d₀ z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ ≤
        C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
  rcases lt_or_ge r 0 with hr_neg | hr0
  · exact ⟨1, zero_lt_one, fun _ _ z hz ↦ False.elim ((norm_nonneg z).not_gt (hz.trans_lt hr_neg))⟩
  · exact exists_norm_degGeOmegaMoment_sub_le_of_nonneg hd₀ hr0 hr

/-- Uniform complex moment error bound for $M_z(n)$ on closed disks `‖z‖ ≤ r` with
`r < Nat.card F`: there exists `C > 0` such that for all `n ≥ 1` and all `z : ℂ` with `‖z‖ ≤ r`,
`‖monicOmegaMoment F z n - z * monicEulerH F z * q ^ n * n ^ (z - 1)‖ ≤ C * q ^ n * n ^ (z.re - 2)`.
-/
theorem exists_norm_monicOmegaMoment_sub_le {r : ℝ} (hr : r < (Nat.card F : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖monicOmegaMoment F z n -
          z * monicEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ ≤
        C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
  simpa only [degGeOmegaMoment_one, degGeEulerH_one] using
    exists_norm_degGeOmegaMoment_sub_le (F := F) (d₀ := 1) le_rfl (by simpa using hr)

/-- Uniform asymptotic for $M_z(n)$ on `‖z‖ ≤ q - ε` for any `ε ∈ (0, q)`:
there exists `C > 0` such that eventually as `n → ∞`, uniformly for `‖z‖ ≤ q - ε`,
`‖M_z(n) - q ^ n * n ^ (z - 1) * (z * H(z))‖ ≤ C * ‖q ^ n * n ^ (z - 1)‖ * (1 / n)`. -/
theorem monicOmegaMoment_uniform_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hεq : ε < (Nat.card F : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ (Nat.card F : ℝ) - ε →
      ‖monicOmegaMoment F z n - (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) * (z * monicEulerH F z)‖ ≤
        C * ‖(Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ * (1 / (n : ℝ)) := by
  have hr0 : 0 ≤ (Nat.card F : ℝ) - ε := (sub_pos.mpr hεq).le
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_degGeOmegaMoment_sub_le_of_nonneg (F := F) (d₀ := 1) le_rfl hr0
      (by simp only [pow_one]; linarith)
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn z hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnorm_lead : ‖(Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ =
      (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 1) := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.sub_re, Complex.one_re]
  have hrpow_step : (n : ℝ) ^ (z.re - 2) = (n : ℝ) ^ (z.re - 1) * (1 / (n : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
    congr 1; ring
  have hrew : (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) * (z * monicEulerH F z) =
      z * monicEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) := by ring
  have hC1 : ‖monicOmegaMoment F z n -
      z * monicEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ ≤
      C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
    simpa only [degGeOmegaMoment_one, degGeEulerH_one] using hC n hn z hz
  rw [hrew, hnorm_lead]
  calc ‖monicOmegaMoment F z n - z * monicEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖
      ≤ C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := hC1
    _ = C * ((Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 1)) * (1 / (n : ℝ)) := by
        rw [hrpow_step]; ring

/-- Fixed-`z` `IsBigO` asymptotic for $M_z(n)$ whenever `‖z‖ < Nat.card F`. -/
theorem monicOmegaMoment_asymptotic {z : ℂ} (hz : ‖z‖ < (Nat.card F : ℝ)) :
    (fun n : ℕ ↦
      monicOmegaMoment F z n -
        z * monicEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)) =O[atTop]
      (fun n : ℕ ↦ (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_monicOmegaMoment_sub_le (F := F) hz
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 ≤ (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [Real.norm_of_nonneg hpos, ← mul_assoc]
  exact hC n hn z le_rfl

/-- Uniform complex moment error bound for $\widetilde{M}_z(n)$ on closed disks `‖z‖ ≤ r` with
`r < (Nat.card F : ℝ) ^ 2`: there exists `C > 0` such that for all `n ≥ 1` and all `z : ℂ` with
`‖z‖ ≤ r`,
`‖rootFreeOmegaMoment F z n - z * rootFreeEulerH F z * q ^ n * n ^ (z - 1)‖ ≤`
`C * q ^ n * n ^ (z.re - 2)`. -/
theorem exists_norm_rootFreeOmegaMoment_sub_le {r : ℝ} (hr : r < (Nat.card F : ℝ) ^ 2) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖rootFreeOmegaMoment F z n -
          z * rootFreeEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ ≤
        C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
  simpa only [degGeOmegaMoment_two, degGeEulerH_two] using
    exists_norm_degGeOmegaMoment_sub_le (F := F) (d₀ := 2) (by decide) hr

/-- Uniform asymptotic for $\widetilde{M}_z(n)$ and analyticity of $h(z)$ on `‖z‖ ≤ q ^ 2 - δ`
for any `δ ∈ (0, 1)`: $h$ is analytic on `Metric.ball 0 (q ^ 2)` and there exists `C > 0` such
that eventually as `n → ∞`, uniformly for `‖z‖ ≤ q ^ 2 - δ`,
`‖\widetilde{M}_z(n) - q ^ n * n ^ (z - 1) * (z * h(z))‖ ≤ C * ‖q ^ n * n ^ (z - 1)‖ * (1 / n)`. -/
theorem rootFreeOmegaMoment_uniform_asymptotic {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    AnalyticOnNhd ℂ (rootFreeEulerH F) (Metric.ball 0 ((Nat.card F : ℝ) ^ 2)) ∧
      ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ (Nat.card F : ℝ) ^ 2 - δ →
        ‖rootFreeOmegaMoment F z n -
            (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) * (z * rootFreeEulerH F z)‖ ≤
          C * ‖(Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ * (1 / (n : ℝ)) := by
  refine ⟨analyticOnNhd_rootFreeEulerH F, ?_⟩
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hr0 : 0 ≤ (Nat.card F : ℝ) ^ 2 - δ := by nlinarith [hδ1]
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_degGeOmegaMoment_sub_le_of_nonneg (F := F) (d₀ := 2) (by decide) hr0
      (by linarith)
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn z hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnorm_lead : ‖(Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ =
      (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 1) := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.sub_re, Complex.one_re]
  have hrpow_step : (n : ℝ) ^ (z.re - 2) = (n : ℝ) ^ (z.re - 1) * (1 / (n : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
    congr 1; ring
  have hrew : (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) * (z * rootFreeEulerH F z) =
      z * rootFreeEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1) := by ring
  have hC2 : ‖rootFreeOmegaMoment F z n -
      z * rootFreeEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖ ≤
      C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := by
    simpa only [degGeOmegaMoment_two, degGeEulerH_two] using hC n hn z hz
  rw [hrew, hnorm_lead]
  calc ‖rootFreeOmegaMoment F z n -
          z * rootFreeEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)‖
      ≤ C * (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) := hC2
    _ = C * ((Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 1)) * (1 / (n : ℝ)) := by
        rw [hrpow_step]; ring

/-- Fixed-`z` `IsBigO` asymptotic for $\widetilde{M}_z(n)$ whenever `‖z‖ < (Nat.card F : ℝ) ^ 2`.
-/
theorem rootFreeOmegaMoment_asymptotic {z : ℂ} (hz : ‖z‖ < (Nat.card F : ℝ) ^ 2) :
    (fun n : ℕ ↦
      rootFreeOmegaMoment F z n -
        z * rootFreeEulerH F z * (Nat.card F : ℂ) ^ n * (n : ℂ) ^ (z - 1)) =O[atTop]
      (fun n : ℕ ↦ (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_rootFreeOmegaMoment_sub_le (F := F) hz
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 ≤ (Nat.card F : ℝ) ^ n * (n : ℝ) ^ (z.re - 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [Real.norm_of_nonneg hpos, ← mul_assoc]
  exact hC n hn z le_rfl

/-- Every Maclaurin derivative `iteratedDeriv m (rootFreeEulerH F) 0` is real (`im = 0`). -/
theorem im_iteratedDeriv_rootFreeEulerH_zero (m : ℕ) :
    (iteratedDeriv m (rootFreeEulerH F) 0).im = 0 := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hzero_real : ∀ r : ℝ, |r| < 1 →
      HasSum (fun k : ℕ ↦ ((iteratedDeriv k (rootFreeEulerH F) 0).im / (Nat.factorial k : ℝ)) *
        r ^ k) 0 := by
    intro r hr
    have hr_c : ‖(r : ℂ)‖ < (Nat.card F : ℝ) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hr.trans (by nlinarith)
    have hts := Complex.hasSum_im (hasSum_taylorSeries_rootFreeEulerH (F := F) hr_c)
    have hval : (rootFreeEulerH F (r : ℂ)).im = 0 := by
      rw [← ofReal_rootFreeEulerH (F := F) (hr.trans (by nlinarith)), Complex.ofReal_im]
    rw [hval] at hts
    refine hts.congr_fun fun k ↦ ?_
    simp only [smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, div_eq_mul_inv]
    ring
  let g : ℝ → ℝ := fun r ↦ ∑' k : ℕ, (iteratedDeriv k (rootFreeEulerH F) 0).im /
    (Nat.factorial k : ℝ) * r ^ k
  let p_im : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ
      (fun k ↦ (iteratedDeriv k (rootFreeEulerH F) 0).im / (Nat.factorial k : ℝ))
  have hp_im : HasFPowerSeriesAt g p_im 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with r hr
    have hr_abs : |r| < 1 := by simpa [Real.norm_eq_abs] using hr
    have hs := hzero_real r hr_abs
    dsimp only [g]
    rw [zero_add, hs.tsum_eq]
    simpa [p_im, mul_comm] using hs
  have hzero_g : g =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with r hr
    have hr_abs : |r| < 1 := by simpa [Real.norm_eq_abs] using hr
    exact (hzero_real r hr_abs).tsum_eq
  have hp_zero := hp_im.eq_zero_of_eventually hzero_g
  have hm := congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).mp hp_zero) m
  simp only [Pi.zero_apply, div_eq_zero_iff, Nat.cast_eq_zero,
    Nat.factorial_ne_zero, or_false] at hm
  exact hm

/-- Every Maclaurin derivative `iteratedDeriv m (rootFreeEulerH F) 0` equals the complex
coercion of its real part. -/
theorem ofReal_re_iteratedDeriv_rootFreeEulerH_zero (m : ℕ) :
    ((iteratedDeriv m (rootFreeEulerH F) 0).re : ℂ) = iteratedDeriv m (rootFreeEulerH F) 0 :=
  Complex.ext rfl (im_iteratedDeriv_rootFreeEulerH_zero m).symm

/-- Real Maclaurin power-series convergence for `realRootFreeEulerH F` on `|r| < q ^ 2`. -/
theorem hasSum_re_taylorSeries_rootFreeEulerH {r : ℝ} (hr : |r| < (Nat.card F : ℝ) ^ 2) :
    HasSum (fun m : ℕ ↦ (iteratedDeriv m (rootFreeEulerH F) 0).re / (m.factorial : ℝ) * r ^ m)
      (realRootFreeEulerH F r) := by
  have hr_c : ‖(r : ℂ)‖ < (Nat.card F : ℝ) ^ 2 := by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hts := Complex.hasSum_re (hasSum_taylorSeries_rootFreeEulerH (F := F) hr_c)
  have hval : (rootFreeEulerH F (r : ℂ)).re = realRootFreeEulerH F r := by
    rw [← ofReal_rootFreeEulerH (F := F) hr, Complex.ofReal_re]
  rw [hval] at hts
  refine hts.congr_fun fun m ↦ ?_
  have him : (iteratedDeriv m (rootFreeEulerH F) 0).im = 0 :=
    im_iteratedDeriv_rootFreeEulerH_zero m
  simp only [smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, him, mul_zero]
  rw [div_eq_mul_inv]
  ring

end MomentAsymptotics

end Papers.arxiv_2206_12743
