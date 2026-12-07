module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial Skew Motzkin
   Paths", arXiv:2203.14999 (v2), https://arxiv.org/abs/2203.14999. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import PaperLib.Combinatorics.Analytic.DeltaTransfer
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Logarithmic $\Delta$-Domain Transfer and Sectorial Lambert-Series Asymptotics

This module establishes the three complex-analytic transfer and Mellin-style Lambert-series
asymptotics needed for the average height analysis of skew Motzkin paths in Helmut Prodinger,
*Partial Skew Motzkin Paths* (`arXiv:2203.14999v2`), Section 5:

1. `isEquivalent_coeff_log_of_deltaDomain_real`: Flajolet–Odlyzko logarithmic singularity transfer
   for real coefficient sequences `a : ℕ → ℝ` whose generating function `f` is holomorphic on a
   rescaled $\Delta$-domain `rescaledDeltaDomain ρ φ R` and satisfies
   `f z + C * log (1 - z / ρ) → L` as `z → ρ` within the $\Delta$-domain.
2. `tendsto_sector_lambert_add_log`: sectorial limit of
   `t * ∑' h, exp (-(h + 1) * t) / (1 - exp (-(h + 1) * t)) + log t` as `t → 0` inside
   `complexSector θ₀` (`0 < θ₀ < π / 2`), proved via an elementary Riemann-sum comparison against
   an exponentially decaying holomorphic kernel and ray-invariance of the resulting improper
   integral.
3. `tendsto_sector_twisted_lambert_sub`: sectorial convergence of the twisted Lambert-series
   difference `t * ∑' h, (q ^ (h + 1) / (1 - b * q ^ (h + 1)) - q ^ (h + 1) / (1 - q ^ (h + 1)))`
   (with `q = exp (-t)`) via dominated convergence (`tendsto_tsum_of_dominated_convergence`).

All proofs use standard Lean axioms only.
-/

public section

open Asymptotics Filter MeasureTheory Topology
open scoped Asymptotics Topology

namespace Papers.arxiv_2203_14999

/-! ### Part 1: Logarithmic $\Delta$-Domain Transfer -/

private lemma hasFPowerSeriesOnBall_of_hasSum_ball
    {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ y : ℂ, ‖y‖ < R → HasSum (fun n : ℕ => c n * y ^ n) (f y)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_,
    ENNReal.ofReal_pos.mpr hR, fun {y} hy => ?_⟩
  · have hr'_lt : (r' : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'
      exact hr'
    have hs := hsum (r' : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg r'.2] using hr'_lt)
    have hbd : Tendsto (fun n : ℕ => ‖c n * (r' : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let M : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n => ‖c n * (r' : ℂ) ^ n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ M fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖c n * (r' : ℂ) ^ n‖ ≤ M := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k => ‖c k * (r' : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right (1 : ℝ) _)
      · have hdist := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        exact hdist.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.2] using hle
  · have hy_lt : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hy
      exact hy
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hsum y hy_lt

private lemma hasFPowerSeriesOnBall_iteratedDeriv_div_factorial {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = c n := by
  have hfac := hf.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

private lemma hasFPowerSeriesOnBall_neg_mul_log_one_sub_div {C ρ : ℂ} (hρ : ρ ≠ 0) :
    HasFPowerSeriesOnBall (fun z : ℂ => -C * Complex.log (1 - z / ρ))
      (.ofScalars ℂ fun n : ℕ => C * (ρ ^ n)⁻¹ / (n : ℂ)) 0 (ENNReal.ofReal ‖ρ‖) := by
  refine hasFPowerSeriesOnBall_of_hasSum_ball (norm_pos_iff.mpr hρ) fun y hy => ?_
  have hyρ : ‖y / ρ‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hρ)]; exact hy
  have hsum := (Complex.hasSum_taylorSeries_neg_log hyρ).mul_left C
  have hlhs : C * -Complex.log (1 - y / ρ) = -C * Complex.log (1 - y / ρ) := by ring
  rw [hlhs] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [div_pow, inv_eq_one_div]; ring

/-- **Logarithmic $\Delta$-domain transfer for real sequences.** If `0 < φ < π / 2`, `1 < R`,
`C ≠ 0`, `0 < ρ`, `(a : ℕ → ℝ)` has generating function `f` near `0` extending holomorphically to
`rescaledDeltaDomain ρ φ R`, and `f z + C * log (1 - z / ρ) → L` as `z → ρ` within
`rescaledDeltaDomain ρ φ R`, then `a n ~ C * (ρ ^ n)⁻¹ / n` as `n → ∞`. -/
theorem isEquivalent_coeff_log_of_deltaDomain_real
    {φ R : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R)
    {C ρ : ℝ} (hC : C ≠ 0) (hρ : 0 < ρ) {L : ℂ}
    {a : ℕ → ℝ} {f : ℂ → ℂ}
    (ha : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => (a n : ℂ) * z ^ n) (f z))
    (hf : DifferentiableOn ℂ f (Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R))
    (hf_lim : Filter.Tendsto (fun z : ℂ => f z + (C : ℂ) * Complex.log (1 - z / (ρ : ℂ)))
      (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 L)) :
    a ~[Filter.atTop] (fun n : ℕ => C * (ρ ^ n)⁻¹ / (n : ℝ)) := by
  have hφπ' : φ < Real.pi := hφπ.trans (half_lt_self Real.pi_pos)
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hres_open : IsOpen (Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R) :=
    Combinatorics.Analytic.isOpen_rescaledDeltaDomain hφ0.le hφπ'
  have hzero_res : (0 : ℂ) ∈ Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R := by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff, zero_div]
    exact Combinatorics.Analytic.zero_mem_deltaDomain hφπ' (zero_lt_one.trans hR)
  rw [Metric.eventually_nhds_iff] at ha
  obtain ⟨r₀, hr₀, hsum_ball⟩ := ha
  have hfps_f : HasFPowerSeriesOnBall f (.ofScalars ℂ fun n : ℕ => (a n : ℂ)) 0
      (ENNReal.ofReal (r₀ / 2)) :=
    hasFPowerSeriesOnBall_of_hasSum_ball (half_pos hr₀) fun y hy =>
      hsum_ball (by simpa [dist_zero_right] using hy.trans (half_lt_self hr₀))
  have ha_eq : ∀ n : ℕ, (a n : ℂ) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
    fun n => (hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hfps_f n).symm
  let g : ℂ → ℂ := fun z => -(C : ℂ) * Complex.log (1 - z / (ρ : ℂ))
  let E : ℂ → ℂ := fun z => f z + (C : ℂ) * Complex.log (1 - z / (ρ : ℂ)) - L
  have hg_diff : DifferentiableOn ℂ g (Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R) :=
    (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.div_const (ρ : ℂ))).clog
      fun z hz =>
        Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hφ0.le hz)
      |>.const_mul (-(C : ℂ))
  have hE_diff : DifferentiableOn ℂ E (Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R) := by
    have hE_eq : E = fun z => (f z - L) - g z := funext fun z => by simp only [E, g]; ring
    rw [hE_eq]; exact (hf.sub (differentiableOn_const L)).sub hg_diff
  have hE_o : E =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)]
      (fun z : ℂ => ‖1 - z / (ρ : ℂ)‖ ^ (-(0 : ℝ))) := by
    have hlim0 : Tendsto E
        (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) φ R] (ρ : ℂ)) (𝓝 0) := by
      simpa only [E, sub_self] using hf_lim.sub_const L
    simpa only [neg_zero, Real.rpow_zero] using
      (isLittleO_const_iff (c := (1 : ℝ)) one_ne_zero).mpr hlim0
  have hE_coeff_o :=
    Combinatorics.Analytic.isLittleO_iteratedDeriv_div_factorial_of_deltaDomain
      hφ0 hφπ hR hρ' hE_diff 0 hE_o
  have hg_fps := hasFPowerSeriesOnBall_neg_mul_log_one_sub_div (C := (C : ℂ)) hρ'
  have hg_coeff : ∀ n : ℕ,
      iteratedDeriv n g 0 / (n.factorial : ℂ) = (C : ℂ) * ((ρ : ℂ) ^ n)⁻¹ / (n : ℂ) :=
    fun n => hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hg_fps n
  have hL_an : AnalyticAt ℂ (fun _ : ℂ => L) 0 := analyticAt_const
  have hg_an : AnalyticAt ℂ g 0 := hg_fps.analyticAt
  have hE_an : AnalyticAt ℂ E 0 := (hE_diff.analyticOnNhd hres_open) 0 hzero_res
  have hsub_eq : ∀ n : ℕ, 1 ≤ n →
      ((a n - C * (ρ ^ n)⁻¹ / (n : ℝ) : ℝ) : ℂ) = iteratedDeriv n E 0 / (n.factorial : ℂ) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hf_decomp : f = ((fun _ : ℂ => L) + g) + E := funext fun z => by
      change f z = (L + -(C : ℂ) * Complex.log (1 - z / (ρ : ℂ))) +
        (f z + (C : ℂ) * Complex.log (1 - z / (ρ : ℂ)) - L); ring
    have hid : iteratedDeriv n f 0 = iteratedDeriv n g 0 + iteratedDeriv n E 0 := by
      rw [hf_decomp, iteratedDeriv_add ((hL_an.add hg_an).contDiffAt (n := n))
        (hE_an.contDiffAt (n := n)), iteratedDeriv_add (hL_an.contDiffAt (n := n))
        (hg_an.contDiffAt (n := n)), iteratedDeriv_const]
      simp [hn0]
    rw [Complex.ofReal_sub, ha_eq n, hid, add_div, hg_coeff n]
    push_cast; ring
  rw [Asymptotics.IsEquivalent]
  change (fun n : ℕ => a n - C * (ρ ^ n)⁻¹ / (n : ℝ)) =o[atTop]
    (fun n : ℕ => C * (ρ ^ n)⁻¹ / (n : ℝ))
  rw [Asymptotics.isLittleO_iff] at hE_coeff_o ⊢
  intro ε hε
  filter_upwards [hE_coeff_o (mul_pos hε (abs_pos.mpr hC)), eventually_ge_atTop 1] with n hn hge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge1
  have hrhs_eq : ‖(n : ℝ) ^ ((0 : ℝ) - 1) * (‖(ρ : ℂ)‖ ^ n)⁻¹‖ = (ρ ^ n)⁻¹ / (n : ℝ) := by
    rw [zero_sub, Real.rpow_neg_one, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  rw [show ‖a n - C * (ρ ^ n)⁻¹ / (n : ℝ)‖ = ‖iteratedDeriv n E 0 / (n.factorial : ℂ)‖ by
    rw [← hsub_eq n hge1, Complex.norm_real]]
  calc ‖iteratedDeriv n E 0 / (n.factorial : ℂ)‖
      ≤ ε * |C| * ‖(n : ℝ) ^ ((0 : ℝ) - 1) * (‖(ρ : ℂ)‖ ^ n)⁻¹‖ := hn
    _ = ε * (|C| * ((ρ ^ n)⁻¹ / (n : ℝ))) := by rw [hrhs_eq]; ring
    _ = ε * ‖C * (ρ ^ n)⁻¹ / (n : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hρ n)),
        abs_of_pos hn_pos, mul_div_assoc]

/-! ### Part 2: Sector Geometry and Elementary Exponential Bounds -/

/-- Closed sector of half-angle `θ₀` around the positive real axis, excluding `0`:
`{t : ℂ | t ≠ 0 ∧ |t.arg| ≤ θ₀}`. -/
def complexSector (θ₀ : ℝ) : Set ℂ :=
  {t : ℂ | t ≠ 0 ∧ |t.arg| ≤ θ₀}

/-- Unfolding formula for `complexSector`. -/
theorem complexSector_def (θ₀ : ℝ) :
    complexSector θ₀ = {t : ℂ | t ≠ 0 ∧ |t.arg| ≤ θ₀} := by
  rfl

/-- Membership characterization for `complexSector`. -/
@[simp, grind =]
theorem mem_complexSector_iff {θ₀ : ℝ} {t : ℂ} :
    t ∈ complexSector θ₀ ↔ t ≠ 0 ∧ |t.arg| ≤ θ₀ := by
  rfl

private lemma cos_pos_of_lt_pi_div_two {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ < Real.pi / 2) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ⟩

private lemma re_ge_norm_mul_cos_of_mem_complexSector {θ₀ : ℝ}
    (hθ0 : 0 ≤ θ₀) (hθπ : θ₀ < Real.pi / 2) {t : ℂ} (ht : t ∈ complexSector θ₀) :
    ‖t‖ * Real.cos θ₀ ≤ t.re := by
  have hcos_le : Real.cos θ₀ ≤ Real.cos t.arg := by
    rw [← Real.cos_abs t.arg]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, ht.2.trans (hθπ.le.trans (half_le_self Real.pi_pos.le))⟩
      ⟨hθ0, hθπ.le.trans (half_le_self Real.pi_pos.le)⟩ ht.2
  calc ‖t‖ * Real.cos θ₀
      ≤ ‖t‖ * Real.cos t.arg := mul_le_mul_of_nonneg_left hcos_le (norm_nonneg t)
    _ = t.re := Complex.norm_mul_cos_arg t

private lemma re_pos_of_mem_complexSector {θ₀ : ℝ}
    (hθ0 : 0 ≤ θ₀) (hθπ : θ₀ < Real.pi / 2) {t : ℂ} (ht : t ∈ complexSector θ₀) :
    0 < t.re :=
  lt_of_lt_of_le
    (mul_pos (norm_pos_iff.mpr ht.1) (cos_pos_of_lt_pi_div_two hθ0 hθπ))
    (re_ge_norm_mul_cos_of_mem_complexSector hθ0 hθπ ht)

private lemma pos_real_mul_mem_complexSector {θ₀ s : ℝ} {t : ℂ}
    (hs : 0 < s) (ht : t ∈ complexSector θ₀) :
    (s : ℂ) * t ∈ complexSector θ₀ := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') ht.1, ?_⟩
  rw [Complex.arg_real_mul t hs]; exact ht.2

private lemma min_one_div_exp_le_one_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    min 1 u / Real.exp 1 ≤ 1 - Real.exp (-u) := by
  rcases le_total u 1 with hu1 | hu1
  · rw [min_eq_right hu1]
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h2 : u / Real.exp u ≤ 1 - Real.exp (-u) := by
      rw [Real.exp_neg, div_le_iff₀ (Real.exp_pos u), sub_mul, one_mul,
        inv_mul_cancel₀ (Real.exp_pos u).ne']
      linarith
    exact (div_le_div_of_nonneg_left hu (Real.exp_pos u) (Real.exp_le_exp.mpr hu1)).trans h2
  · rw [min_eq_left hu1]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : 1 / Real.exp 1 ≤ 1 - Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      have hdiv : 2 * (Real.exp 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]; exact h2
      linarith
    have h4 : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith

private lemma sq_mul_exp_neg_le_four {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 * Real.exp (-u) ≤ 4 := by
  have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (u / 2) ^ 2 ≤ Real.exp u := by
    calc (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by nlinarith
      _ = Real.exp (u / 2 + u / 2) := by rw [sq, ← Real.exp_add]
      _ = Real.exp u := by ring_nf
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  linarith

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
  exact h1

/-! ### Part 3: Sectorial Lambert-Series Asymptotic -/

private noncomputable def gLam (x : ℂ) : ℂ :=
  if x = 0 then (1 / 2 : ℂ)
  else Complex.exp (-x) / (1 - Complex.exp (-x)) - Complex.exp (-x) / x

private noncomputable def gDomain : Set ℂ :=
  {x : ℂ | 0 < x.re} ∪ Metric.ball (0 : ℂ) 1

private lemma isOpen_gDomain : IsOpen gDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).union Metric.isOpen_ball

private lemma zero_mem_gDomain : (0 : ℂ) ∈ gDomain :=
  Or.inr (Metric.mem_ball_self zero_lt_one)

private lemma one_sub_mul_exp_neg_ne_zero {b w : ℂ} (hb : ‖b‖ ≤ 1) (hw : 0 < w.re) :
    1 - b * Complex.exp (-w) ≠ 0 := by
  intro h0
  have h1 : ‖b * Complex.exp (-w)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, Complex.norm_exp, Complex.neg_re] at h1
  have hlt : Real.exp (-w.re) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hle : ‖b‖ * Real.exp (-w.re) ≤ Real.exp (-w.re) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hb
  linarith

private lemma one_sub_exp_neg_ne_zero_of_re_pos {x : ℂ} (hx : 0 < x.re) :
    1 - Complex.exp (-x) ≠ 0 := by
  simpa using one_sub_mul_exp_neg_ne_zero (b := 1) (by simp) hx

private lemma one_sub_exp_neg_ne_zero_of_mem_gDomain {x : ℂ}
    (hx : x ∈ gDomain) (hx0 : x ≠ 0) : 1 - Complex.exp (-x) ≠ 0 := by
  rcases hx with hre | hball
  · exact one_sub_exp_neg_ne_zero_of_re_pos hre
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h).symm
    have hn0 : n ≠ 0 := by
      intro h0; subst h0
      simp only [Int.cast_zero, zero_mul, neg_eq_zero] at hn
      exact hx0 hn
    have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hball
    have hnx : ‖x‖ = |(n : ℝ)| * (2 * Real.pi) := by
      have h1 : ‖-x‖ = ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ := congrArg norm hn
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at h1
      linarith
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith

private lemma hasDerivAt_one_sub_exp_neg (x : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - Complex.exp (-z)) (Complex.exp (-x)) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-x)) x := by
    have h := (hasDerivAt_neg x).cexp
    convert h using 1; ring
  have h2 := (hasDerivAt_const x (1 : ℂ)).sub h1
  convert h2 using 1; ring

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun x : ℂ => (1 - Complex.exp (-x)) / x) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℂ => 1 - Complex.exp (-x)) 1 (0 : ℂ) := by
    simpa using hasDerivAt_one_sub_exp_neg (0 : ℂ)
  refine (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr'
    (eventually_nhdsWithin_of_forall fun x _ => ?_)
  simp [smul_eq_mul, inv_mul_eq_div]

private lemma tendsto_exp_neg_sub_one_add_div_sq :
    Tendsto (fun x : ℂ => (Complex.exp (-x) - (1 - x)) / x ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun x hx0 hdist => ?_⟩
  have hx0' : x ≠ 0 := hx0
  have hx : ‖x‖ < min 1 ε := by simpa [dist_zero_right] using hdist
  have hx1 : ‖-x‖ ≤ 1 := by rw [norm_neg]; exact (hx.trans_le (min_le_left _ _)).le
  have hbd := Complex.exp_bound hx1 (n := 3) (by decide)
  have hsum3 : ∑ m ∈ Finset.range 3, (-x) ^ m / (m.factorial : ℂ) = 1 - x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum3, norm_neg] at hbd
  have hbd' : ‖Complex.exp (-x) - (1 - x + x ^ 2 / 2)‖ ≤ ‖x‖ ^ 3 :=
    hbd.trans (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial]))
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0'
  have hrew : (Complex.exp (-x) - (1 - x)) / x ^ 2 - (1 / 2 : ℂ) =
      (Complex.exp (-x) - (1 - x + x ^ 2 / 2)) / x ^ 2 := by
    rw [eq_div_iff hx2, sub_mul, div_mul_cancel₀ _ hx2]; ring
  rw [dist_eq_norm, hrew, norm_div, norm_pow]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0'
  calc ‖Complex.exp (-x) - (1 - x + x ^ 2 / 2)‖ / ‖x‖ ^ 2
      ≤ ‖x‖ ^ 3 / ‖x‖ ^ 2 := div_le_div_of_nonneg_right hbd' (by positivity)
    _ = ‖x‖ := by field_simp [hxpos.ne']
    _ < ε := hx.trans_le (min_le_right _ _)

private lemma continuousAt_gLam_zero : ContinuousAt gLam (0 : ℂ) := by
  rw [continuousAt_iff_punctured_nhds]
  have h1 : Tendsto (fun x : ℂ => Complex.exp (-x)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℂ => Complex.exp (-x)) (0 : ℂ) :=
      (Complex.continuous_exp.comp continuous_neg).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun x : ℂ => Complex.exp (-x) * ((Complex.exp (-x) - (1 - x)) / x ^ 2) /
        ((1 - Complex.exp (-x)) / x)) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
    have hprod := (h1.mul tendsto_exp_neg_sub_one_add_div_sq).div
      tendsto_one_sub_exp_neg_div one_ne_zero
    rw [one_mul, div_one] at hprod
    exact hprod
  rw [show gLam 0 = (1 / 2 : ℂ) by simp [gLam]]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with x hx0 hxball
  have hx0' : x ≠ 0 := hx0
  have hden : 1 - Complex.exp (-x) ≠ 0 :=
    one_sub_exp_neg_ne_zero_of_mem_gDomain (Or.inr hxball) hx0'
  simp only [gLam, hx0', ↓reduceIte]
  field_simp [hx0', hden]
  ring

private lemma hasDerivAt_gLam_of_ne_zero {x : ℂ} (hx : x ∈ gDomain) (hx0 : x ≠ 0) :
    HasDerivAt gLam
      (-Complex.exp (-x) / (1 - Complex.exp (-x)) ^ 2 +
        Complex.exp (-x) / x + Complex.exp (-x) / x ^ 2) x := by
  have hden : 1 - Complex.exp (-x) ≠ 0 := one_sub_exp_neg_ne_zero_of_mem_gDomain hx hx0
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-x)) x := by
    convert (hasDerivAt_neg x).cexp using 1; ring
  have hsub := (hexp.div (hasDerivAt_one_sub_exp_neg x) hden).sub (hexp.div (hasDerivAt_id x) hx0)
  simp only [id_eq] at hsub
  have hval : (-Complex.exp (-x) * (1 - Complex.exp (-x)) - Complex.exp (-x) * Complex.exp (-x)) /
      (1 - Complex.exp (-x)) ^ 2 - (-Complex.exp (-x) * x - Complex.exp (-x) * 1) / x ^ 2 =
      -Complex.exp (-x) / (1 - Complex.exp (-x)) ^ 2 +
        Complex.exp (-x) / x + Complex.exp (-x) / x ^ 2 := by
    field_simp [hx0, hden]; ring
  rw [hval] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx0] with z hz
  simp [gLam, hz]

private lemma differentiableOn_gLam : DifferentiableOn ℂ gLam gDomain := by
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_gDomain.mem_nhds zero_mem_gDomain)]
  refine ⟨fun x hx => ?_, continuousAt_gLam_zero⟩
  exact (hasDerivAt_gLam_of_ne_zero hx.1 hx.2).differentiableAt.differentiableWithinAt

private lemma exists_gLam_deriv_exp_bound {θ₁ : ℝ} (hθ₁0 : 0 < θ₁) (hθ₁π : θ₁ < Real.pi / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x = 0 ∨ x ∈ complexSector θ₁ →
      ‖gLam x‖ ≤ C * Real.exp (-x.re) ∧ ‖deriv gLam x‖ ≤ C * Real.exp (-x.re) := by
  have han : AnalyticOnNhd ℂ gLam gDomain := differentiableOn_gLam.analyticOnNhd isOpen_gDomain
  have hsub_dom : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ gDomain := fun z hz => Or.inr (by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hne_cb : (Metric.closedBall (0 : ℂ) (1 / 2)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨z₁, _, hz₁⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn hne_cb
    (han.continuousOn.mono hsub_dom).norm
  obtain ⟨z₂, _, hz₂⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn hne_cb
    (han.deriv.continuousOn.mono hsub_dom).norm
  let M₀ : ℝ := max 1 (max ‖gLam z₁‖ ‖deriv gLam z₂‖)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcos : 0 < Real.cos θ₁ := cos_pos_of_lt_pi_div_two hθ₁0.le hθ₁π
  let δ : ℝ := 1 - Real.exp (-(1 / 2 * Real.cos θ₁))
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C : ℝ := max (M₀ * Real.exp (1 / 2)) (max (δ⁻¹ + 2) (δ⁻¹ ^ 2 + 6))
  refine ⟨C, lt_of_lt_of_le (mul_pos hM₀_pos (Real.exp_pos _)) (le_max_left _ _), fun x hx => ?_⟩
  by_cases hball : ‖x‖ ≤ 1 / 2
  · have hmem : x ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hre_le : x.re ≤ 1 / 2 := (Complex.re_le_norm x).trans hball
    have hexp_ge : 1 ≤ Real.exp (1 / 2) * Real.exp (-x.re) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hM_le : M₀ ≤ C * Real.exp (-x.re) := by
      calc M₀ = M₀ * 1 := (mul_one M₀).symm
        _ ≤ M₀ * (Real.exp (1 / 2) * Real.exp (-x.re)) :=
          mul_le_mul_of_nonneg_left hexp_ge hM₀_pos.le
        _ = (M₀ * Real.exp (1 / 2)) * Real.exp (-x.re) := by ring
        _ ≤ C * Real.exp (-x.re) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact ⟨((hz₁ hmem).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hM_le,
      ((hz₂ hmem).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM_le⟩
  · push Not at hball
    have hxsec : x ∈ complexSector θ₁ := by
      rcases hx with rfl | hsec
      · norm_num at hball
      · exact hsec
    have hxre : 1 / 2 * Real.cos θ₁ ≤ x.re := by
      have h1 := re_ge_norm_mul_cos_of_mem_complexSector hθ₁0.le hθ₁π hxsec
      nlinarith
    have hden_ge : δ ≤ ‖1 - Complex.exp (-x)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (Complex.exp (-x))
      rw [norm_one, Complex.norm_exp, Complex.neg_re] at hrev
      have hexp_le : Real.exp (-x.re) ≤ Real.exp (-(1 / 2 * Real.cos θ₁)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hinv_den : ‖1 - Complex.exp (-x)‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hden_ge
    have hinv_x : ‖x‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (norm_pos_iff.mpr hxsec.1) (by positivity)]; linarith
    have hinv_x2 : (‖x‖ ^ 2)⁻¹ ≤ 4 := by
      rw [← inv_pow]; nlinarith [inv_nonneg.mpr (norm_nonneg x)]
    have hinv_den2 : (‖1 - Complex.exp (-x)‖ ^ 2)⁻¹ ≤ δ⁻¹ ^ 2 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv_den 2
    have hnorm_exp : ‖Complex.exp (-x)‖ = Real.exp (-x.re) := by
      rw [Complex.norm_exp, Complex.neg_re]
    refine ⟨?_, ?_⟩
    · simp only [gLam, hxsec.1, ↓reduceIte]
      calc ‖Complex.exp (-x) / (1 - Complex.exp (-x)) - Complex.exp (-x) / x‖
          ≤ ‖Complex.exp (-x) / (1 - Complex.exp (-x))‖ + ‖Complex.exp (-x) / x‖ :=
            norm_sub_le _ _
        _ = Real.exp (-x.re) * ‖1 - Complex.exp (-x)‖⁻¹ + Real.exp (-x.re) * ‖x‖⁻¹ := by
            rw [norm_div, norm_div, hnorm_exp, div_eq_mul_inv, div_eq_mul_inv]
        _ ≤ Real.exp (-x.re) * δ⁻¹ + Real.exp (-x.re) * 2 := by gcongr
        _ = (δ⁻¹ + 2) * Real.exp (-x.re) := by ring
        _ ≤ C * Real.exp (-x.re) := by
            gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [(hasDerivAt_gLam_of_ne_zero (Or.inl (lt_of_lt_of_le (by positivity) hxre)) hxsec.1).deriv]
      calc ‖-Complex.exp (-x) / (1 - Complex.exp (-x)) ^ 2 +
              Complex.exp (-x) / x + Complex.exp (-x) / x ^ 2‖
          ≤ ‖-Complex.exp (-x) / (1 - Complex.exp (-x)) ^ 2‖ + ‖Complex.exp (-x) / x‖ +
              ‖Complex.exp (-x) / x ^ 2‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = Real.exp (-x.re) * (‖1 - Complex.exp (-x)‖ ^ 2)⁻¹ + Real.exp (-x.re) * ‖x‖⁻¹ +
              Real.exp (-x.re) * (‖x‖ ^ 2)⁻¹ := by
            rw [norm_div, norm_neg, norm_pow, norm_div, norm_div, norm_pow, hnorm_exp,
              div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        _ ≤ Real.exp (-x.re) * δ⁻¹ ^ 2 + Real.exp (-x.re) * 2 + Real.exp (-x.re) * 4 := by
            gcongr
        _ = (δ⁻¹ ^ 2 + 6) * Real.exp (-x.re) := by ring
        _ ≤ C * Real.exp (-x.re) := by
            gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

private noncomputable def gRayIntegral (θ : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ),
    Complex.exp (Complex.I * (θ : ℂ)) * gLam (Complex.exp (Complex.I * (θ : ℂ)) * (s : ℂ))

private lemma exp_I_mul_mem_complexSector {θ₁ θ : ℝ} (hθ : |θ| ≤ θ₁)
    (hθ₁π : θ₁ < Real.pi / 2) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ complexSector θ₁ := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  have harg : (Complex.exp (Complex.I * (θ : ℂ))).arg = θ := by
    rw [← Complex.log_im, Complex.log_exp
      (by simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, zero_add]; linarith [abs_le.mp hθ, Real.pi_pos])
      (by simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, zero_add]; linarith [abs_le.mp hθ, Real.pi_pos])]
    simp
  rw [harg]; exact hθ

private lemma mul_exp_neg_half_le {a r : ℝ} (ha : 0 < a) :
    r * Real.exp (-(a / 2) * r) ≤ 2 / a := by
  have h1 : (a / 2 * r) * Real.exp (-(a / 2 * r)) ≤ 1 := mul_exp_neg_le_one (a / 2 * r)
  have h2 : r * Real.exp (-(a / 2) * r) =
      (2 / a) * ((a / 2 * r) * Real.exp (-(a / 2 * r))) := by
    have heq : -(a / 2) * r = -(a / 2 * r) := by ring
    rw [heq]; field_simp [ha.ne']
  rw [h2]; exact mul_le_of_le_one_right (by positivity) h1

private lemma integrableOn_one_add_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => (1 + r) * Real.exp (-a * r)) (Set.Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun r : ℝ => (1 + 2 / a) * Real.exp (-(a / 2) * r))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) 0).const_mul (1 + 2 / a)
  refine hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : Real.exp (-a * r) ≤ Real.exp (-(a / 2) * r) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : r * Real.exp (-a * r) ≤ (2 / a) * Real.exp (-(a / 2) * r) := by
    have heq : Real.exp (-a * r) = Real.exp (-(a / 2) * r) * Real.exp (-(a / 2) * r) := by
      rw [← Real.exp_add]; ring_nf
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_exp_neg_half_le ha) (Real.exp_pos _).le
  linarith

private lemma gRayIntegral_eq_zero_of_abs_le {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθπ : θ₀ < Real.pi / 2)
    {θ : ℝ} (hθ : |θ| ≤ θ₀) :
    gRayIntegral θ = gRayIntegral 0 := by
  set θ₁ : ℝ := (θ₀ + Real.pi / 2) / 2
  have hθ₀_lt : θ₀ < θ₁ := by dsimp [θ₁]; linarith
  have hθ₁_pos : 0 < θ₁ := hθ0.trans hθ₀_lt
  have hθ₁_lt : θ₁ < Real.pi / 2 := by dsimp [θ₁]; linarith
  have hcos₁ : 0 < Real.cos θ₁ := cos_pos_of_lt_pi_div_two hθ₁_pos.le hθ₁_lt
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_gLam_deriv_exp_bound hθ₁_pos hθ₁_lt
  let F : ℝ → ℝ → ℂ := fun φ s =>
    Complex.exp (Complex.I * (φ : ℂ)) * gLam (Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ))
  let F' : ℝ → ℝ → ℂ := fun φ s =>
    Complex.I * Complex.exp (Complex.I * (φ : ℂ)) *
      (gLam (Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ)) +
        Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ) *
          deriv gLam (Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ)))
  have hnorm_u : ∀ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := fun φ => by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hmem_sec : ∀ φ ∈ Set.Ioo (-θ₁) θ₁, ∀ s : ℝ, 0 < s →
      Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ) ∈ complexSector θ₁ := fun φ hφ s hs => by
    have hu := exp_I_mul_mem_complexSector (abs_le.mpr ⟨hφ.1.le, hφ.2.le⟩) hθ₁_lt
    simpa [mul_comm] using pos_real_mul_mem_complexSector hs hu
  have hmem_dom : ∀ φ ∈ Set.Ioo (-θ₁) θ₁, ∀ s : ℝ, 0 ≤ s →
      Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ) ∈ gDomain := fun φ hφ s hs => by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [Complex.ofReal_zero, mul_zero]; exact zero_mem_gDomain
    · exact Or.inl (re_pos_of_mem_complexSector hθ₁_pos.le hθ₁_lt (hmem_sec φ hφ s hs_pos))
  have hre_ge : ∀ φ ∈ Set.Ioo (-θ₁) θ₁, ∀ s : ℝ, 0 < s →
      s * Real.cos θ₁ ≤ (Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ)).re := fun φ hφ s hs => by
    have h1 := re_ge_norm_mul_cos_of_mem_complexSector hθ₁_pos.le hθ₁_lt (hmem_sec φ hφ s hs)
    have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ)‖ = s := by
      rw [norm_mul, hnorm_u, one_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    rwa [hnorm] at h1
  have hderiv_zero : ∀ φ ∈ Set.Ioo (-θ₁) θ₁, HasDerivAt gRayIntegral 0 φ := by
    intro φ hφ
    have hF_meas : ∀ᶠ ψ in 𝓝 φ, AEStronglyMeasurable (F ψ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hφ] with ψ hψ
      exact (continuousOn_const.mul (differentiableOn_gLam.continuousOn.comp
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
        fun s hs => hmem_dom ψ hψ s (le_of_lt hs))).aestronglyMeasurable measurableSet_Ioi
    have hF_int : Integrable (F φ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ((integrableOn_exp_mul_Ioi (a := -Real.cos θ₁) (by linarith) 0).const_mul C).mono'
        hF_meas.self_of_nhds ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hbd := (hC_bd _ (Or.inr (hmem_sec φ hφ s hs))).1
      have hre := hre_ge φ hφ s hs
      simp only [F, norm_mul, hnorm_u, one_mul]
      exact hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_pos.le)
    have hF'_meas : AEStronglyMeasurable (F' φ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have han := differentiableOn_gLam.analyticOnNhd isOpen_gDomain
      have hmap : ContinuousOn (fun s : ℝ => Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ))
          (Set.Ioi (0 : ℝ)) := continuousOn_const.mul Complex.continuous_ofReal.continuousOn
      have hmaps : Set.MapsTo (fun s : ℝ => Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ))
          (Set.Ioi (0 : ℝ)) gDomain := fun s hs => hmem_dom φ hφ s (le_of_lt hs)
      exact (continuousOn_const.mul ((han.continuousOn.comp hmap hmaps).add
        ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
          (han.deriv.continuousOn.comp hmap hmaps)))).aestronglyMeasurable measurableSet_Ioi
    have hbound_int : Integrable (fun s : ℝ => C * ((1 + s) * Real.exp (-Real.cos θ₁ * s)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (integrableOn_one_add_mul_exp_neg_Ioi hcos₁).const_mul C
    have hbound : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ ψ ∈ Set.Ioo (-θ₁) θ₁,
        ‖F' ψ s‖ ≤ C * ((1 + s) * Real.exp (-Real.cos θ₁ * s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs ψ hψ
      have hs0 : 0 < s := hs
      have hbd := hC_bd _ (Or.inr (hmem_sec ψ hψ s hs0))
      have hre := hre_ge ψ hψ s hs0
      have hns : ‖Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ)‖ = s := by
        rw [norm_mul, hnorm_u, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      simp only [F', norm_mul, Complex.norm_I, hnorm_u, one_mul]
      calc ‖gLam (Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ)) +
              Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ) *
                deriv gLam (Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ))‖
          ≤ ‖gLam (Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ))‖ +
              s * ‖deriv gLam (Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ))‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, hns]
        _ ≤ C * Real.exp (-(Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ)).re) +
              s * (C * Real.exp (-(Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ)).re)) :=
            add_le_add hbd.1 (mul_le_mul_of_nonneg_left hbd.2 hs0.le)
        _ = C * ((1 + s) * Real.exp (-(Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ)).re)) := by
            ring
        _ ≤ C * ((1 + s) * Real.exp (-Real.cos θ₁ * s)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith))
              hC_pos.le
    have hdiff_F : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ ψ ∈ Set.Ioo (-θ₁) θ₁,
        HasDerivAt (fun x : ℝ => F x s) (F' ψ s) ψ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs ψ hψ
      have hlin : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I ψ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ψ)).const_mul Complex.I
      have hexp_d : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (ψ : ℂ))) ψ := by
        have hcomp := (Complex.hasDerivAt_exp (Complex.I * (ψ : ℂ))).scomp ψ hlin
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      have hg_d : HasDerivAt gLam
          (deriv gLam (Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ)))
          (Complex.exp (Complex.I * (ψ : ℂ)) * (s : ℂ)) :=
        (differentiableOn_gLam.differentiableAt
          (isOpen_gDomain.mem_nhds (hmem_dom ψ hψ s (le_of_lt hs)))).hasDerivAt
      have hcomp_g := hg_d.scomp ψ (hexp_d.mul_const (s : ℂ))
      convert hexp_d.mul hcomp_g using 1
      · funext x; rfl
      · simp only [F', Function.comp_def, smul_eq_mul]; ring
    have hpara := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds hφ) hF_meas hF_int hF'_meas hbound hbound_int hdiff_F).2
    have hint_zero : ∫ s in Set.Ioi (0 : ℝ), F' φ s = 0 := by
      let u : ℂ := Complex.exp (Complex.I * (φ : ℂ))
      let H : ℝ → ℂ := fun s => Complex.I * u * (s : ℂ) * gLam (u * (s : ℂ))
      have hH_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt H (F' φ s) s := fun s hs => by
        have harg_s : HasDerivAt (fun r : ℝ => u * (r : ℂ)) u s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul u
        have hg_s : HasDerivAt gLam (deriv gLam (u * (s : ℂ))) (u * (s : ℂ)) :=
          (differentiableOn_gLam.differentiableAt
            (isOpen_gDomain.mem_nhds (hmem_dom φ hφ s hs))).hasDerivAt
        have hprod := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * u)).mul
          (hg_s.scomp s harg_s)
        convert hprod using 1
        · funext r; rfl
        · simp only [F', u, Complex.ofRealCLM_apply, Function.comp_def, smul_eq_mul,
            Complex.ofReal_one, mul_one]; ring
      have hF'_int : IntegrableOn (F' φ) (Set.Ioi (0 : ℝ)) :=
        hbound_int.mono' hF'_meas (by filter_upwards [hbound] with s hs; exact hs φ hφ)
      have hH_tendsto : Tendsto H atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun s : ℝ => (C * 2 / Real.cos θ₁) *
            Real.exp (-(Real.cos θ₁ / 2) * s)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun s : ℝ => Real.exp (-(Real.cos θ₁ / 2) * s)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
          simpa using h1.const_mul (C * 2 / Real.cos θ₁)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hbd := (hC_bd _ (Or.inr (hmem_sec φ hφ s hs))).1
        have hre := hre_ge φ hφ s hs
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simp only [H, norm_mul, Complex.norm_I, hnorm_u, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.le, u]
        have hexp_split : Real.exp (-Real.cos θ₁ * s) =
            Real.exp (-(Real.cos θ₁ / 2) * s) * Real.exp (-(Real.cos θ₁ / 2) * s) := by
          rw [← Real.exp_add]; ring_nf
        calc s * ‖gLam (Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ))‖
            ≤ s * (C * Real.exp (-(Complex.exp (Complex.I * (φ : ℂ)) * (s : ℂ)).re)) :=
              mul_le_mul_of_nonneg_left hbd hs.le
          _ ≤ s * (C * Real.exp (-Real.cos θ₁ * s)) := by gcongr; linarith
          _ = C * ((s * Real.exp (-(Real.cos θ₁ / 2) * s)) *
                Real.exp (-(Real.cos θ₁ / 2) * s)) := by rw [hexp_split]; ring
          _ ≤ C * ((2 / Real.cos θ₁) * Real.exp (-(Real.cos θ₁ / 2) * s)) := by
              gcongr; exact mul_exp_neg_half_le hcos₁
          _ = (C * 2 / Real.cos θ₁) * Real.exp (-(Real.cos θ₁ / 2) * s) := by ring
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hF'_int hH_tendsto
      simpa only [H, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] using hftc
    rw [hint_zero] at hpara
    exact hpara
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun φ hφ => (hderiv_zero φ hφ).differentiableAt.differentiableWithinAt)
    (fun φ hφ => (hderiv_zero φ hφ).deriv)
    ⟨by linarith [abs_le.mp hθ], by linarith [abs_le.mp hθ]⟩
    ⟨neg_lt_zero.mpr hθ₁_pos, hθ₁_pos⟩

private lemma integral_gLam_scale_eq_gRayIntegral_zero {θ₀ : ℝ}
    (hθ0 : 0 < θ₀) (hθπ : θ₀ < Real.pi / 2) {t : ℂ} (ht : t ∈ complexSector θ₀) :
    ∫ s in Set.Ioi (0 : ℝ), t * gLam ((s : ℂ) * t) = gRayIntegral 0 := by
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht.1
  have ht_polar : t = (‖t‖ : ℂ) * Complex.exp (Complex.I * (t.arg : ℂ)) := by
    rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I t).symm
  have hrew : (fun s : ℝ => t * gLam ((s : ℂ) * t)) =
      fun s : ℝ => ‖t‖ • (Complex.exp (Complex.I * (t.arg : ℂ)) *
        gLam (Complex.exp (Complex.I * (t.arg : ℂ)) * ((‖t‖ * s : ℝ) : ℂ))) := by
    funext s; rw [Complex.real_smul, Complex.ofReal_mul]
    conv_lhs => rw [ht_polar]
    ring_nf
  rw [hrew, MeasureTheory.integral_smul, MeasureTheory.integral_comp_mul_left_Ioi'
    (fun r : ℝ => Complex.exp (Complex.I * (t.arg : ℂ)) *
      gLam (Complex.exp (Complex.I * (t.arg : ℂ)) * (r : ℂ))) 0 htn, mul_zero]
  exact gRayIntegral_eq_zero_of_abs_le hθ0 hθπ ht.2

private lemma Ioi_zero_eq_iUnion_Ioc :
    Set.Ioi (0 : ℝ) = ⋃ h : ℕ, Set.Ioc (h : ℝ) ((h + 1 : ℕ) : ℝ) := by
  ext x
  simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · intro hx
    have hceil : 0 < Nat.ceil x := Nat.ceil_pos.mpr hx
    refine ⟨Nat.ceil x - 1, Nat.lt_ceil.mp (Nat.sub_lt hceil zero_lt_one), ?_⟩
    rw [show Nat.ceil x - 1 + 1 = Nat.ceil x by omega]; exact Nat.le_ceil x
  · rintro ⟨h, h1, _⟩; exact lt_of_le_of_lt (Nat.cast_nonneg h) h1

private lemma pairwise_disjoint_Ioc_nat :
    Pairwise (Function.onFun Disjoint fun h : ℕ => Set.Ioc (h : ℝ) ((h + 1 : ℕ) : ℝ)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlt
    linarith [hi.2, hj.1]
  · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hgt
    linarith [hj.2, hi.1]

private lemma tendsto_log_one_sub_exp_neg_sub_log {θ₀ : ℝ}
    (hθ0 : 0 < θ₀) (hθπ : θ₀ < Real.pi / 2) :
    Tendsto (fun t : ℂ => Complex.log (1 - Complex.exp (-t)) - Complex.log t)
      (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 0) := by
  have hratio : Tendsto (fun t : ℂ => (1 - Complex.exp (-t)) / t)
      (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 1) :=
    tendsto_one_sub_exp_neg_div.mono_left (nhdsWithin_mono (0 : ℂ) fun _ ht => ht.1)
  have hlog_ratio : Tendsto (fun t : ℂ => Complex.log ((1 - Complex.exp (-t)) / t))
      (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 0) := by
    simpa [Complex.log_one] using hratio.clog Complex.one_mem_slitPlane
  have harg_ratio : Tendsto (fun t : ℂ => ((1 - Complex.exp (-t)) / t).arg)
      (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 0) := by
    have h := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hratio
    rw [Complex.arg_one] at h; exact h
  have hev_arg : ∀ᶠ t in 𝓝[complexSector θ₀] (0 : ℂ),
      |((1 - Complex.exp (-t)) / t).arg| < Real.pi / 2 - θ₀ := by
    filter_upwards [harg_ratio.eventually (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hθπ))]
      with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  refine hlog_ratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_arg] with t ht harg
  have hden := one_sub_exp_neg_ne_zero_of_re_pos (re_pos_of_mem_complexSector hθ0.le hθπ ht)
  have hsum_arg : t.arg + ((1 - Complex.exp (-t)) / t).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := abs_le.mp ht.2; have h2 := abs_lt.mp harg
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmul := (Complex.log_mul_eq_add_log_iff ht.1 (div_ne_zero hden ht.1)).mpr hsum_arg
  rw [mul_div_cancel₀ _ ht.1] at hmul
  rw [hmul]; ring

/-- **Sectorial Lambert-series asymptotic.** For any `0 < θ₀ < π / 2`, there exists `L₀ : ℂ` such
that `t * ∑' h, exp (-(h + 1) * t) / (1 - exp (-(h + 1) * t)) + log t → L₀` as `t → 0` inside
`complexSector θ₀`. -/
theorem tendsto_sector_lambert_add_log {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθπ : θ₀ < Real.pi / 2) :
    ∃ L₀ : ℂ, Filter.Tendsto
      (fun t : ℂ =>
        t * (∑' h : ℕ, Complex.exp (-((h + 1 : ℕ) : ℂ) * t) /
          (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t))) + Complex.log t)
      (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 L₀) := by
  refine ⟨gRayIntegral 0, ?_⟩
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_gLam_deriv_exp_bound hθ0 hθπ
  have hcos : 0 < Real.cos θ₀ := cos_pos_of_lt_pi_div_two hθ0.le hθπ
  -- Step 1: Riemann-sum difference tends to 0 as t → 0 in complexSector θ₀.
  have hriemann : Tendsto
      (fun t : ℂ => (∑' h : ℕ, t * gLam (((h + 1 : ℕ) : ℂ) * t)) - gRayIntegral 0)
      (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlin : Tendsto (fun t : ℂ => (C * Real.exp 1 / Real.cos θ₀) * ‖t‖)
        (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℂ => ‖t‖) (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 0) := by
        simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := complexSector θ₀))
      simpa using h0.const_mul (C * Real.exp 1 / Real.cos θ₀)
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t ht htball
    have htre : 0 < t.re := re_pos_of_mem_complexSector hθ0.le hθπ ht
    have hr_lt : Real.exp (-t.re) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr htre)
    have hmul_dom : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * t ∈ gDomain := fun r hr => by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · rw [Complex.ofReal_zero, zero_mul]; exact zero_mem_gDomain
      · exact Or.inl (re_pos_of_mem_complexSector hθ0.le hθπ
          (pos_real_mul_mem_complexSector hr_pos ht))
    have hsum_g : Summable (fun h : ℕ => t * gLam (((h + 1 : ℕ) : ℂ) * t)) := by
      refine Summable.of_norm_bounded
        (g := fun h : ℕ => C * ‖t‖ * (Real.exp (-t.re)) ^ h)
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left (C * ‖t‖)) fun h => ?_
      have hsec : ((h + 1 : ℕ) : ℂ) * t ∈ complexSector θ₀ := by
        simpa using pos_real_mul_mem_complexSector (Nat.cast_pos.mpr (Nat.succ_pos h)) ht
      have hbd := (hC_bd _ (Or.inr hsec)).1
      rw [norm_mul]
      calc ‖t‖ * ‖gLam (((h + 1 : ℕ) : ℂ) * t)‖
          ≤ ‖t‖ * (C * Real.exp (-(((h + 1 : ℕ) : ℂ) * t).re)) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg t)
        _ ≤ C * ‖t‖ * Real.exp (-(h : ℝ) * t.re) := by
            rw [show (((h + 1 : ℕ) : ℂ) * t).re = ((h + 1 : ℕ) : ℝ) * t.re by simp [Complex.mul_re]]
            have hle : Real.exp (-(((h + 1 : ℕ) : ℝ) * t.re)) ≤ Real.exp (-(h : ℝ) * t.re) :=
              Real.exp_le_exp.mpr (by push_cast; linarith)
            rw [show ‖t‖ * (C * Real.exp (-(((h + 1 : ℕ) : ℝ) * t.re))) =
              C * ‖t‖ * Real.exp (-(((h + 1 : ℕ) : ℝ) * t.re)) by ring]
            exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C * ‖t‖ * (Real.exp (-t.re)) ^ h := by
            rw [← Real.exp_nat_mul]; congr 2; ring
    have hint_all : IntegrableOn (fun s : ℝ => t * gLam ((s : ℂ) * t)) (Set.Ioi (0 : ℝ)) := by
      refine ((integrableOn_exp_mul_Ioi (a := -t.re) (by linarith) 0).const_mul (C * ‖t‖)).mono'
        ((continuousOn_const.mul (differentiableOn_gLam.continuousOn.comp
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          fun s hs => hmul_dom s (le_of_lt hs))).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hbd := (hC_bd _ (Or.inr (pos_real_mul_mem_complexSector hs ht))).1
      rw [norm_mul]
      calc ‖t‖ * ‖gLam ((s : ℂ) * t)‖
          ≤ ‖t‖ * (C * Real.exp (-((s : ℂ) * t).re)) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg t)
        _ = C * ‖t‖ * Real.exp (-t.re * s) := by
            rw [show -((s : ℂ) * t).re = -t.re * s by simp [Complex.mul_re]; ring]; ring
    have hhasSum_int : HasSum
        (fun h : ℕ => ∫ s in Set.Ioc (h : ℝ) ((h + 1 : ℕ) : ℝ), t * gLam ((s : ℂ) * t))
        (∫ s in Set.Ioi (0 : ℝ), t * gLam ((s : ℂ) * t)) := by
      rw [Ioi_zero_eq_iUnion_Ioc] at hint_all ⊢
      exact MeasureTheory.hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
        pairwise_disjoint_Ioc_nat hint_all
    have hdiff_hasSum := hsum_g.hasSum.sub hhasSum_int
    rw [integral_gLam_scale_eq_gRayIntegral_zero hθ0 hθπ ht] at hdiff_hasSum
    have hpiece_bd : ∀ h : ℕ,
        ‖t * gLam (((h + 1 : ℕ) : ℂ) * t) -
          ∫ s in Set.Ioc (h : ℝ) ((h + 1 : ℕ) : ℝ), t * gLam ((s : ℂ) * t)‖ ≤
          C * ‖t‖ ^ 2 * (Real.exp (-t.re)) ^ h := by
      intro h
      have hle : (h : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hint_eq : ∫ s in Set.Ioc (h : ℝ) ((h + 1 : ℕ) : ℝ), t * gLam ((s : ℂ) * t) =
          ∫ s in (h : ℝ)..((h + 1 : ℕ) : ℝ), t * gLam ((s : ℂ) * t) :=
        (intervalIntegral.integral_of_le hle).symm
      have hconst_eq : t * gLam (((h + 1 : ℕ) : ℂ) * t) =
          ∫ _s in (h : ℝ)..((h + 1 : ℕ) : ℝ), t * gLam (((h + 1 : ℕ) : ℂ) * t) := by
        rw [intervalIntegral.integral_const, Complex.real_smul]
        push_cast; ring
      have hint_piece : IntervalIntegrable (fun s : ℝ => t * gLam ((s : ℂ) * t)) volume
          (h : ℝ) ((h + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hle]
        exact continuousOn_const.mul (differentiableOn_gLam.continuousOn.comp
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          fun s hs => hmul_dom s (le_trans (Nat.cast_nonneg h) hs.1))
      rw [hint_eq, hconst_eq, ← intervalIntegral.integral_sub intervalIntegrable_const hint_piece]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C * ‖t‖ ^ 2 * (Real.exp (-t.re)) ^ h) fun s hs => ?_).trans_eq ?_
      · rw [Set.uIoc_of_le hle] at hs; rw [← mul_sub, norm_mul]
        have hstep_bd : ‖gLam (((h + 1 : ℕ) : ℂ) * t) - gLam ((s : ℂ) * t)‖ ≤
            (C * ‖t‖ * Real.exp (-(h : ℝ) * t.re)) * ‖((h + 1 : ℕ) : ℝ) - s‖ := by
          have hderiv_s : ∀ u ∈ Set.Icc (h : ℝ) ((h + 1 : ℕ) : ℝ),
              HasDerivWithinAt (fun r : ℝ => gLam ((r : ℂ) * t))
                (t * deriv gLam ((u : ℂ) * t)) (Set.Icc (h : ℝ) ((h + 1 : ℕ) : ℝ)) u := by
            intro u hu
            have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * t) t u := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const t
            have h2 : HasDerivAt gLam (deriv gLam ((u : ℂ) * t)) ((u : ℂ) * t) :=
              (differentiableOn_gLam.differentiableAt (isOpen_gDomain.mem_nhds
                (hmul_dom u (le_trans (Nat.cast_nonneg h) hu.1)))).hasDerivAt
            simpa [Function.comp_def, smul_eq_mul] using
              (h2.scomp u h1).hasDerivWithinAt (s := Set.Icc (h : ℝ) ((h + 1 : ℕ) : ℝ))
          have hnorm_d : ∀ u ∈ Set.Icc (h : ℝ) ((h + 1 : ℕ) : ℝ),
              ‖t * deriv gLam ((u : ℂ) * t)‖ ≤ C * ‖t‖ * Real.exp (-(h : ℝ) * t.re) := by
            intro u hu
            have hu_or : (u : ℂ) * t = 0 ∨ (u : ℂ) * t ∈ complexSector θ₀ := by
              rcases eq_or_lt_of_le (le_trans (Nat.cast_nonneg h) hu.1) with hu0 | hu_pos
              · left; rw [← hu0, Complex.ofReal_zero, zero_mul]
              · right; exact pos_real_mul_mem_complexSector hu_pos ht
            rw [norm_mul]
            calc ‖t‖ * ‖deriv gLam ((u : ℂ) * t)‖
                ≤ ‖t‖ * (C * Real.exp (-((u : ℂ) * t).re)) :=
                  mul_le_mul_of_nonneg_left (hC_bd _ hu_or).2 (norm_nonneg t)
              _ = C * ‖t‖ * Real.exp (-(u * t.re)) := by simp [Complex.mul_re]; ring
              _ ≤ C * ‖t‖ * Real.exp (-(h : ℝ) * t.re) := mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by nlinarith [hu.1])) (by positivity)
          have hconv : Convex ℝ (Set.Icc (h : ℝ) ((h + 1 : ℕ) : ℝ)) := convex_Icc _ _
          simpa using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
            hderiv_s hnorm_d ⟨le_of_lt hs.1, hs.2⟩ ⟨hle, le_rfl⟩
        have hdist_le : ‖((h + 1 : ℕ) : ℝ) - s‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]; push_cast; linarith [hs.1]
        calc ‖t‖ * ‖gLam (((h + 1 : ℕ) : ℂ) * t) - gLam ((s : ℂ) * t)‖
            ≤ ‖t‖ * ((C * ‖t‖ * Real.exp (-(h : ℝ) * t.re)) * 1) := by
              gcongr; exact hstep_bd.trans (mul_le_mul_of_nonneg_left hdist_le (by positivity))
          _ = C * ‖t‖ ^ 2 * (Real.exp (-t.re)) ^ h := by rw [← Real.exp_nat_mul]; ring_nf
      · have hlen : |((h + 1 : ℕ) : ℝ) - (h : ℝ)| = 1 := by push_cast; norm_num
        rw [hlen, mul_one]
    have hsum_bd : Summable (fun h : ℕ => C * ‖t‖ ^ 2 * (Real.exp (-t.re)) ^ h) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left (C * ‖t‖ ^ 2)
    have htsum_le : ‖(∑' h : ℕ, t * gLam (((h + 1 : ℕ) : ℂ) * t)) - gRayIntegral 0‖ ≤
        C * ‖t‖ ^ 2 * (1 - Real.exp (-t.re))⁻¹ := by
      rw [← hdiff_hasSum.tsum_eq]
      have hnsum : Summable fun h : ℕ =>
          ‖t * gLam (((h + 1 : ℕ) : ℂ) * t) -
            ∫ s in Set.Ioc (h : ℝ) ((h + 1 : ℕ) : ℝ), t * gLam ((s : ℂ) * t)‖ :=
        hsum_bd.of_norm_bounded fun h => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpiece_bd h
      calc ‖∑' h : ℕ, (t * gLam (((h + 1 : ℕ) : ℂ) * t) -
              ∫ s in Set.Ioc (h : ℝ) ((h + 1 : ℕ) : ℝ), t * gLam ((s : ℂ) * t))‖
          ≤ ∑' h : ℕ, ‖t * gLam (((h + 1 : ℕ) : ℂ) * t) -
              ∫ s in Set.Ioc (h : ℝ) ((h + 1 : ℕ) : ℝ), t * gLam ((s : ℂ) * t)‖ :=
            norm_tsum_le_tsum_norm hnsum
        _ ≤ ∑' h : ℕ, C * ‖t‖ ^ 2 * (Real.exp (-t.re)) ^ h :=
            Summable.tsum_le_tsum hpiece_bd hnsum hsum_bd
        _ = C * ‖t‖ ^ 2 * (1 - Real.exp (-t.re))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt]
    have htn_lt : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using htball
    have hden_ge : ‖t‖ * Real.cos θ₀ / Real.exp 1 ≤ 1 - Real.exp (-t.re) := by
      have h1 := min_one_div_exp_le_one_sub_exp_neg htre.le
      rw [min_eq_right ((Complex.re_le_norm t).trans htn_lt.le)] at h1
      exact (div_le_div_of_nonneg_right
        (re_ge_norm_mul_cos_of_mem_complexSector hθ0.le hθπ ht) (Real.exp_pos 1).le).trans h1
    have hinv_le : (1 - Real.exp (-t.re))⁻¹ ≤ Real.exp 1 / (‖t‖ * Real.cos θ₀) := by
      have hpos : 0 < ‖t‖ * Real.cos θ₀ / Real.exp 1 :=
        div_pos (mul_pos (norm_pos_iff.mpr ht.1) hcos) (Real.exp_pos 1)
      simpa [inv_div] using inv_anti₀ hpos hden_ge
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖(∑' h : ℕ, t * gLam (((h + 1 : ℕ) : ℂ) * t)) - gRayIntegral 0‖
        ≤ C * ‖t‖ ^ 2 * (1 - Real.exp (-t.re))⁻¹ := htsum_le
      _ ≤ C * ‖t‖ ^ 2 * (Real.exp 1 / (‖t‖ * Real.cos θ₀)) := by gcongr
      _ = (C * Real.exp 1 / Real.cos θ₀) * ‖t‖ := by
          field_simp [(norm_ne_zero_iff.mpr ht.1), hcos.ne']
  -- Step 2: Combine Riemann sum limit with the log comparison.
  have hcomb : Tendsto
      (fun t : ℂ => (∑' h : ℕ, t * gLam (((h + 1 : ℕ) : ℂ) * t)) -
        (Complex.log (1 - Complex.exp (-t)) - Complex.log t))
      (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 (gRayIntegral 0)) := by
    have h1 : Tendsto (fun t : ℂ => ∑' h : ℕ, t * gLam (((h + 1 : ℕ) : ℂ) * t))
        (𝓝[complexSector θ₀] (0 : ℂ)) (𝓝 (gRayIntegral 0)) := by
      simpa using hriemann.add_const (gRayIntegral 0)
    simpa using h1.sub (tendsto_log_one_sub_exp_neg_sub_log hθ0 hθπ)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htre : 0 < t.re := re_pos_of_mem_complexSector hθ0.le hθπ ht
  have hr_lt : Real.exp (-t.re) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr htre)
  have hq_norm : ‖Complex.exp (-t)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]; exact hr_lt
  have hlog_sum : HasSum
      (fun h : ℕ => Complex.exp (-((h + 1 : ℕ) : ℂ) * t) / ((h + 1 : ℕ) : ℂ))
      (-Complex.log (1 - Complex.exp (-t))) := by
    refine (Complex.hasSum_taylorSeries_neg_log' hq_norm).congr_fun fun h => ?_
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 2; ring
  have hlam_sum : Summable (fun h : ℕ =>
      Complex.exp (-((h + 1 : ℕ) : ℂ) * t) /
        (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t))) := by
    have hden_pos : 0 < 1 - Real.exp (-t.re) := sub_pos.mpr hr_lt
    refine Summable.of_norm_bounded
      (g := fun h : ℕ => (1 - Real.exp (-t.re))⁻¹ * (Real.exp (-t.re)) ^ h)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _) fun h => ?_
    have hnorm_q : ‖Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖ =
        Real.exp (-(((h + 1 : ℕ) : ℝ) * t.re)) := by
      rw [Complex.norm_exp, neg_mul, Complex.neg_re]; simp [Complex.mul_re]
    have hden_ge : 1 - Real.exp (-t.re) ≤ ‖1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (Complex.exp (-((h + 1 : ℕ) : ℂ) * t))
      rw [norm_one, hnorm_q] at hrev
      have hexp_le : Real.exp (-(((h + 1 : ℕ) : ℝ) * t.re)) ≤ Real.exp (-t.re) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      linarith
    rw [norm_div, hnorm_q, div_eq_mul_inv]
    calc Real.exp (-(((h + 1 : ℕ) : ℝ) * t.re)) *
            ‖1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖⁻¹
        ≤ Real.exp (-(h : ℝ) * t.re) * (1 - Real.exp (-t.re))⁻¹ :=
          mul_le_mul (Real.exp_le_exp.mpr (by push_cast; linarith))
            (inv_anti₀ hden_pos hden_ge) (by positivity) (Real.exp_pos _).le
      _ = (1 - Real.exp (-t.re))⁻¹ * (Real.exp (-t.re)) ^ h := by
          rw [mul_comm, ← Real.exp_nat_mul]; congr 2; ring
  have hsub_sum := (hlam_sum.mul_left t).hasSum.sub hlog_sum
  have hterm_eq : ∀ h : ℕ,
      t * gLam (((h + 1 : ℕ) : ℂ) * t) =
      t * (Complex.exp (-((h + 1 : ℕ) : ℂ) * t) /
        (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t))) -
      Complex.exp (-((h + 1 : ℕ) : ℂ) * t) / ((h + 1 : ℕ) : ℂ) := fun h => by
    have hh0 : ((h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h)
    have hw0 : ((h + 1 : ℕ) : ℂ) * t ≠ 0 := mul_ne_zero hh0 ht.1
    simp only [gLam, hw0, ↓reduceIte, neg_mul]
    field_simp [ht.1, hh0]
  have htsum_eq : ∑' h : ℕ, t * gLam (((h + 1 : ℕ) : ℂ) * t) =
      t * (∑' h : ℕ, Complex.exp (-((h + 1 : ℕ) : ℂ) * t) /
        (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t))) + Complex.log (1 - Complex.exp (-t)) := by
    rw [← tsum_mul_left, ← sub_neg_eq_add]
    exact (hsub_sum.congr_fun hterm_eq).tsum_eq
  rw [htsum_eq]; ring

/-! ### Part 4: Twisted Lambert-Series Difference -/

private lemma twisted_term_bound {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθπ : θ₀ < Real.pi / 2)
    {t b : ℂ} (ht : t ∈ complexSector θ₀) (hb : ‖b‖ ≤ 1) (h : ℕ) :
    ‖t ^ 2 * (Complex.exp (-((h + 1 : ℕ) : ℂ) * t)) ^ 2 /
      ((1 - b * Complex.exp (-((h + 1 : ℕ) : ℂ) * t)) *
        (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t)))‖ ≤
      4 * (Real.exp 1 / Real.cos θ₀) ^ 2 / ((h + 1 : ℕ) : ℝ) ^ 2 := by
  have hcos : 0 < Real.cos θ₀ := cos_pos_of_lt_pi_div_two hθ0.le hθπ
  have htre : ‖t‖ * Real.cos θ₀ ≤ t.re :=
    re_ge_norm_mul_cos_of_mem_complexSector hθ0.le hθπ ht
  have hh_pos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos h)
  set u : ℝ := ((h + 1 : ℕ) : ℝ) * t.re
  have hu_pos : 0 < u := mul_pos hh_pos (lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr ht.1) hcos) htre)
  have ht_le_u : ‖t‖ ≤ u / (((h + 1 : ℕ) : ℝ) * Real.cos θ₀) := by
    rw [le_div_iff₀ (mul_pos hh_pos hcos)]; dsimp [u]; nlinarith
  have hq_norm : ‖Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖ = Real.exp (-u) := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re]; simp [u, Complex.mul_re]
  have hden1 : min 1 u / Real.exp 1 ≤ ‖1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (Complex.exp (-((h + 1 : ℕ) : ℂ) * t))
    rw [norm_one, hq_norm] at hrev
    exact (min_one_div_exp_le_one_sub_exp_neg hu_pos.le).trans hrev
  have hden2 : min 1 u / Real.exp 1 ≤ ‖1 - b * Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (b * Complex.exp (-((h + 1 : ℕ) : ℂ) * t))
    rw [norm_one, norm_mul, hq_norm] at hrev
    have hmul_le : ‖b‖ * Real.exp (-u) ≤ Real.exp (-u) :=
      mul_le_of_le_one_left (Real.exp_pos _).le hb
    exact (min_one_div_exp_le_one_sub_exp_neg hu_pos.le).trans (by linarith)
  have hmin_pos : 0 < min 1 u / Real.exp 1 :=
    div_pos (lt_min zero_lt_one hu_pos) (Real.exp_pos 1)
  rw [norm_div, norm_mul, norm_pow, norm_pow, hq_norm, norm_mul]
  have hstep1 : ‖t‖ ^ 2 * (Real.exp (-u)) ^ 2 /
      (‖1 - b * Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖ *
        ‖1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖) ≤
      ‖t‖ ^ 2 * Real.exp (-u) / (min 1 u / Real.exp 1) ^ 2 := by
    have hexp_sq : (Real.exp (-u)) ^ 2 ≤ Real.exp (-u) := by
      rw [sq]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    have hden_prod : (min 1 u / Real.exp 1) ^ 2 ≤
        ‖1 - b * Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖ *
          ‖1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t)‖ := by
      rw [sq]; exact mul_le_mul hden2 hden1 hmin_pos.le (norm_nonneg _)
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg _)) (pow_pos hmin_pos 2) hden_prod
  refine hstep1.trans ?_
  have ht2_le : ‖t‖ ^ 2 ≤ u ^ 2 / (((h + 1 : ℕ) : ℝ) ^ 2 * (Real.cos θ₀) ^ 2) := by
    calc ‖t‖ ^ 2 ≤ (u / (((h + 1 : ℕ) : ℝ) * Real.cos θ₀)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg t) ht_le_u 2
      _ = u ^ 2 / (((h + 1 : ℕ) : ℝ) ^ 2 * (Real.cos θ₀) ^ 2) := by rw [div_pow]; congr 1; ring
  rcases le_total u 1 with hu1 | hu1
  · rw [min_eq_right hu1]
    have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc ‖t‖ ^ 2 * Real.exp (-u) / (u / Real.exp 1) ^ 2
        ≤ (u ^ 2 / (((h + 1 : ℕ) : ℝ) ^ 2 * (Real.cos θ₀) ^ 2)) * 1 /
            (u / Real.exp 1) ^ 2 := by gcongr
      _ = (Real.exp 1 / Real.cos θ₀) ^ 2 / ((h + 1 : ℕ) : ℝ) ^ 2 := by
          field_simp [hu_pos.ne', hh_pos.ne', hcos.ne', (Real.exp_pos 1).ne']
      _ ≤ 4 * (Real.exp 1 / Real.cos θ₀) ^ 2 / ((h + 1 : ℕ) : ℝ) ^ 2 := by
          rw [mul_div_assoc]
          have hnn : 0 ≤ (Real.exp 1 / Real.cos θ₀) ^ 2 / ((h + 1 : ℕ) : ℝ) ^ 2 := by positivity
          linarith
  · rw [min_eq_left hu1]
    calc ‖t‖ ^ 2 * Real.exp (-u) / (1 / Real.exp 1) ^ 2
        ≤ (u ^ 2 / (((h + 1 : ℕ) : ℝ) ^ 2 * (Real.cos θ₀) ^ 2)) * Real.exp (-u) /
            (1 / Real.exp 1) ^ 2 := by gcongr
      _ = (u ^ 2 * Real.exp (-u)) * (Real.exp 1 / Real.cos θ₀) ^ 2 / ((h + 1 : ℕ) : ℝ) ^ 2 := by
          field_simp [hh_pos.ne', hcos.ne', (Real.exp_pos 1).ne']
      _ ≤ 4 * (Real.exp 1 / Real.cos θ₀) ^ 2 / ((h + 1 : ℕ) : ℝ) ^ 2 := by
          gcongr; exact sq_mul_exp_neg_le_four hu_pos.le

/-- **Twisted Lambert-series difference asymptotic.** Let `0 < θ₀ < π / 2`, `β : ℂ` with
`0 < β.re`, and along a filter `l` suppose `t x ∈ complexSector θ₀` eventually, `t x → 0`,
`‖b x‖ ≤ 1` eventually, and `(1 - b x) / t x → β`. Then there exists `L₁ : ℂ` such that
`t x * ∑' h, (q^(h+1) / (1 - b x * q^(h+1)) - q^(h+1) / (1 - q^(h+1))) → L₁` along `l`,
where `q = exp (-t x)`. -/
theorem tendsto_sector_twisted_lambert_sub {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθπ : θ₀ < Real.pi / 2)
    {α : Type*} {l : Filter α} {t b : α → ℂ} {β : ℂ} (hβ : 0 < β.re)
    (ht_sec : ∀ᶠ x in l, t x ∈ complexSector θ₀)
    (ht_zero : Filter.Tendsto t l (𝓝 0))
    (hb_norm : ∀ᶠ x in l, ‖b x‖ ≤ 1)
    (hb_lim : Filter.Tendsto (fun x => (1 - b x) / t x) l (𝓝 β)) :
    ∃ L₁ : ℂ, Filter.Tendsto
      (fun x => t x * ∑' h : ℕ,
        (Complex.exp (-((h + 1 : ℕ) : ℂ) * t x) /
            (1 - b x * Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)) -
         Complex.exp (-((h + 1 : ℕ) : ℂ) * t x) /
            (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t x))))
      l (𝓝 L₁) := by
  let F : α → ℕ → ℂ := fun x h =>
    (t x) ^ 2 * (Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)) ^ 2 /
      ((1 - b x * Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)) *
        (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)))
  let g : ℕ → ℂ := fun h => 1 / ((β + ((h + 1 : ℕ) : ℂ)) * ((h + 1 : ℕ) : ℂ))
  let bound : ℕ → ℝ := fun h => 4 * (Real.exp 1 / Real.cos θ₀) ^ 2 / ((h + 1 : ℕ) : ℝ) ^ 2
  have hbound_sum : Summable bound := by
    have hshift : Summable (fun h : ℕ => (((h + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    simpa [bound, div_eq_mul_inv] using hshift.mul_left (4 * (Real.exp 1 / Real.cos θ₀) ^ 2)
  have hb_one : Tendsto b l (𝓝 1) := by
    have hsub : Tendsto (fun x => 1 - t x * ((1 - b x) / t x)) l (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (ht_zero.mul hb_lim)
    refine hsub.congr' ?_
    filter_upwards [ht_sec] with x hx
    rw [mul_div_cancel₀ _ hx.1]; ring
  have hpw : ∀ h : ℕ, Tendsto (fun x => F x h) l (𝓝 (g h)) := by
    intro h
    have hh0 : ((h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h)
    have hwt : Tendsto (fun x => ((h + 1 : ℕ) : ℂ) * t x) l (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht_zero.const_mul ((h + 1 : ℕ) : ℂ),
        by filter_upwards [ht_sec] with x hx; exact mul_ne_zero hh0 hx.1⟩
    have hq_lim : Tendsto (fun x => (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)) / t x)
        l (𝓝 ((h + 1 : ℕ) : ℂ)) := by
      have h1 := (tendsto_one_sub_exp_neg_div.comp hwt).const_mul ((h + 1 : ℕ) : ℂ)
      rw [mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [ht_sec] with x hx
      simp only [Function.comp_def, neg_mul]
      field_simp [hh0, hx.1]
    have hnum_lim : Tendsto (fun x => (Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)) ^ 2) l (𝓝 1) := by
      have h0 : Tendsto (fun x => -((h + 1 : ℕ) : ℂ) * t x) l (𝓝 0) := by
        simpa using ht_zero.const_mul (-((h + 1 : ℕ) : ℂ))
      simpa using (Complex.continuous_exp.continuousAt.tendsto.comp h0).pow 2
    have hden1_lim : Tendsto
        (fun x => (1 - b x) / t x +
          b x * ((1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)) / t x))
        l (𝓝 (β + ((h + 1 : ℕ) : ℂ))) := by
      simpa using hb_lim.add (hb_one.mul hq_lim)
    have hden_ne : (β + ((h + 1 : ℕ) : ℂ)) * ((h + 1 : ℕ) : ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ hh0
      intro h0
      have hre : (β + ((h + 1 : ℕ) : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      have : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos h)
      linarith
    have hlim := hnum_lim.div (hden1_lim.mul hq_lim) hden_ne
    refine hlim.congr' ?_
    filter_upwards [ht_sec, hb_norm] with x hx hbx
    simp only [Pi.div_apply, F]
    set q : ℂ := Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)
    have ht0 : t x ≠ 0 := hx.1
    have hre_h : 0 < (((h + 1 : ℕ) : ℂ) * t x).re := by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos h))
        (re_pos_of_mem_complexSector hθ0.le hθπ hx)
    have hden1 : 1 - q ≠ 0 := by
      simpa only [q, neg_mul] using one_sub_exp_neg_ne_zero_of_re_pos hre_h
    have hden2 : 1 - b x * q ≠ 0 := by
      simpa only [q, neg_mul] using one_sub_mul_exp_neg_ne_zero hbx hre_h
    have hrew1 : (1 - b x) / t x + b x * ((1 - q) / t x) = (1 - b x * q) / t x := by
      field_simp [ht0]; ring
    rw [hrew1]
    field_simp [ht0, hden1, hden2]
  have hdom : ∀ᶠ x in l, ∀ h : ℕ, ‖F x h‖ ≤ bound h := by
    filter_upwards [ht_sec, hb_norm] with x hx hbx h
    exact twisted_term_bound hθ0 hθπ hx hbx h
  have htsum_lim : Tendsto (fun x => ∑' h : ℕ, F x h) l (𝓝 (∑' h : ℕ, g h)) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hpw hdom
  refine ⟨-β * ∑' h : ℕ, g h, ?_⟩
  have hprod := (hb_lim.neg).mul htsum_lim
  refine hprod.congr' ?_
  filter_upwards [ht_sec, hb_norm] with x hx hbx
  have htre : 0 < (t x).re := re_pos_of_mem_complexSector hθ0.le hθπ hx
  have hterm : ∀ h : ℕ,
      -((1 - b x) / t x) * F x h =
      t x * (Complex.exp (-((h + 1 : ℕ) : ℂ) * t x) /
          (1 - b x * Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)) -
        Complex.exp (-((h + 1 : ℕ) : ℂ) * t x) /
          (1 - Complex.exp (-((h + 1 : ℕ) : ℂ) * t x))) := by
    intro h
    simp only [F]
    set q : ℂ := Complex.exp (-((h + 1 : ℕ) : ℂ) * t x)
    have hre_h : 0 < (((h + 1 : ℕ) : ℂ) * t x).re := by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos h)) htre
    have hden1 : 1 - q ≠ 0 := by
      simpa only [q, neg_mul] using one_sub_exp_neg_ne_zero_of_re_pos hre_h
    have hden2 : 1 - b x * q ≠ 0 := by
      simpa only [q, neg_mul] using one_sub_mul_exp_neg_ne_zero hbx hre_h
    have ht0 : t x ≠ 0 := hx.1
    field_simp [ht0, hden1, hden2]
    ring
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr hterm

end Papers.arxiv_2203_14999
