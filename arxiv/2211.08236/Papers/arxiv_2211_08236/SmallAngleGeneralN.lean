module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08236.GreenFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General-$N$ Small-Angle Singularity and Radial Harmonicity

Formalizes the leading small-angle singularity of $G_{\mathrm{radial}}(\theta, N)$ as
$\theta \to 0^+$ for all $N \ge 3$ and harmonicity of $\theta^{-(N - 2)}$ under the small-angle
radial Laplacian from Curtright and Alshal, *Newtonian Gravity on an N-Sphere*
(`arXiv:2211.08236v1`, lines 157–161).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tendsto_nsphereGreenRadial_mul_pow`: leading small-angle singular limit
  $\lim_{\theta \to 0^+} \theta^{N - 2} G_{\mathrm{radial}}(\theta, N) = -1 / ((N - 2) A_{N - 1})$
  for all $N \ge 3$, where $A_{N - 1} = \text{Metric.unitSphereArea } N$.
* `smallAngleRadialLaplacian_zpow_neg`: harmonicity of the fundamental singular power
  $\theta \mapsto \theta^{-(N - 2)}$ under `smallAngleRadialLaplacian R N` for all $N \ge 1$ and
  $\theta \ne 0$.

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Small-angle leading behavior and radial harmonicity (lines 157–161):
    `tendsto_nsphereGreenRadial_mul_pow`, `smallAngleRadialLaplacian_zpow_neg`.

## Formalization Notes

* In line 158 of `NewtonianGravityNSphere.tex`, the authors write
  the leading small-angle singular term for $N > 2$ as $-1/((N - 2) A_N \theta^{N - 2})$ with
  $A_N$ in place of $A_{N - 1}$. By Gauss's law (`tendsto_nsphereFlux_zero`), the flux through
  the $(N - 1)$-sphere of radius $\sin\theta \sim \theta$ approaches $1$, so
  $F(\theta, N) = G'(\theta, N) \sim 1 / (A_{N - 1} \theta^{N - 1})$ and
  $G(\theta, N) \sim -1 / ((N - 2) A_{N - 1} \theta^{N - 2})$, where
  $A_{N - 1} = \text{Metric.unitSphereArea } N$ (matching Eq. (9) $-1/(4\pi\theta)$ for $N = 3$
  since $A_2 = 4\pi$, as well as all closed forms for $3 \le N \le 10$). Theorem
  `tendsto_nsphereGreenRadial_mul_pow` formalizes the corrected limit with $A_{N - 1}$.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2211_08236

/-! ### General-$N$ Small-Angle Singularity and Radial Harmonicity -/

private lemma sin_pow_ne_zero_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) (k : ℕ) :
    (Real.sin φ) ^ k ≠ 0 :=
  pow_ne_zero k (Real.sin_pos_of_mem_Ioo hφ).ne'

private lemma sin_ge_half_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have h1 := Real.sin_gt_sub_cube hpos
    have h2 : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
    linarith

private lemma tendsto_pow_mul_log_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun θ : ℝ ↦ θ ^ k * (-Real.log θ)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsqrt : Tendsto (fun θ : ℝ ↦ 2 * Real.sqrt θ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun θ : ℝ ↦ 2 * Real.sqrt θ) := by fun_prop
    have ht : Tendsto (fun θ : ℝ ↦ 2 * Real.sqrt θ) (𝓝[>] 0) (𝓝 (2 * Real.sqrt 0)) :=
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  have hlog_neg : Real.log θ ≤ 0 := Real.log_nonpos hθ.1.le hθ.2.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hθ.1.le k) (by linarith))]
  have hpow_le : θ ^ k ≤ θ := pow_le_of_le_one hθ.1.le hθ.2.le (by omega)
  have hs_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ.1
  have hlog_bound : -Real.log θ ≤ 2 / Real.sqrt θ := by
    have hsq : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ.1.le
    have hlog_inv : -Real.log θ = 2 * Real.log (1 / Real.sqrt θ) := by
      rw [one_div, Real.log_inv]
      have h2 : Real.log θ = 2 * Real.log (Real.sqrt θ) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; ring
      linarith
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs_pos)
    linarith [show 2 * (1 / Real.sqrt θ - 1) = 2 / Real.sqrt θ - 2 by ring]
  calc
    θ ^ k * (-Real.log θ) ≤ θ * (2 / Real.sqrt θ) :=
      mul_le_mul hpow_le hlog_bound (by linarith) hθ.1.le
    _ = 2 * Real.sqrt θ := by
      have hsq : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.1.le
      field_simp [hs_pos.ne']; linarith

private lemma integral_inv_pow_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in a..b, (t ^ (m + 1))⁻¹) = ((a ^ m)⁻¹ - (b ^ m)⁻¹) / (m : ℝ) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -((t ^ m)⁻¹ / (m : ℝ))) ((x ^ (m + 1))⁻¹) x := by
    intro x hx
    have hx_pos : 0 < x := by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hp : HasDerivAt (fun t : ℝ ↦ (t ^ m)⁻¹)
        (-(((m : ℝ) * x ^ (m - 1)) / (x ^ m) ^ 2)) x :=
      (((hasDerivAt_id x).fun_pow m).inv (pow_ne_zero m hx_pos.ne')).congr_deriv
        (by simp only [id_eq]; ring)
    convert (hp.div_const (m : ℝ)).neg using 1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hxm : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
    field_simp [hm_ne, hx_pos.ne']
    calc
      (x ^ m) ^ 2 = x ^ m * x ^ m := sq (x ^ m)
      _ = (x ^ (m - 1) * x) * x ^ m := by rw [hxm]
      _ = x ^ (m + 1) * x ^ (m - 1) := by rw [pow_succ]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (m + 1))⁻¹) (Set.uIcc a b) := by
    refine (continuous_pow (m + 1)).continuousOn.inv₀ (fun x hx ↦ ?_)
    rw [Set.mem_uIcc] at hx
    have hx_pos : 0 < x := by rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact pow_ne_zero (m + 1) hx_pos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  ring

private lemma integral_inv_eq_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, t⁻¹) = Real.log b - Real.log a := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log x⁻¹ x := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    have hx_pos : 0 < x := by rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact Real.hasDerivAt_log hx_pos.ne'
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.uIcc a b) := by
    refine continuousOn_id.inv₀ (fun x hx ↦ ?_)
    rw [Set.mem_uIcc] at hx
    have hx_pos : 0 < x := by rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact hx_pos.ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

private lemma sinPowIntegral_zero_eq (N : ℕ) :
    sinPowIntegral 0 N = -sinPowIntegral Real.pi N := by
  have hsym : (∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ) ^ (N - 1)) =
      ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1) := by
    have hrefl := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ (Real.sin x) ^ (N - 1)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    have hadd := intervalIntegral.integral_comp_add_right
      (fun x : ℝ ↦ (Real.sin x) ^ (N - 1)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    have hsin_eq : (fun x : ℝ ↦ (Real.sin (Real.pi / 2 - x)) ^ (N - 1)) =
        fun x : ℝ ↦ (Real.sin (x + Real.pi / 2)) ^ (N - 1) := by
      ext x; rw [Real.sin_pi_div_two_sub, Real.sin_add_pi_div_two]
    simp only [sub_zero, sub_self, zero_add] at hrefl hadd
    rw [hsin_eq] at hrefl
    have hpi2 : (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1)) =
        ∫ φ in (Real.pi / 2)..(Real.pi / 2 + Real.pi / 2), (Real.sin φ) ^ (N - 1) := by
      congr 1; ring
    rw [hpi2, ← hadd, hrefl]
  rw [sinPowIntegral_def, sinPowIntegral_def, intervalIntegral.integral_symm, hsym]

private lemma tendsto_theta_pow_mul_integral_inv_sin_pow {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun θ : ℝ ↦ θ ^ (N - 2) * ∫ φ in θ..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹)
      (𝓝[>] 0) (𝓝 (1 / ((N : ℝ) - 2))) := by
  have h1_lt_pi2 : (1 : ℝ) < Real.pi / 2 := by
    have := Real.pi_gt_three
    linarith
  have hcont_sin : ContinuousOn (fun φ : ℝ ↦ ((Real.sin φ) ^ (N - 1))⁻¹) (Ioo 0 Real.pi) :=
    (Real.continuous_sin.pow (N - 1)).continuousOn.inv₀ fun _ hφ ↦
      sin_pow_ne_zero_of_mem_Ioo hφ (N - 1)
  have hsub_Ioo : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ Real.pi / 2 → Set.uIcc a b ⊆ Ioo 0 Real.pi := by
    intro a b ha hab hb x hx
    rw [Set.uIcc_of_le hab] at hx
    exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt (le_trans hx.2 hb) (by linarith [Real.pi_pos])⟩
  have hpow0 : Tendsto (fun θ : ℝ ↦ θ ^ (N - 2)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun θ : ℝ ↦ θ ^ (N - 2)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (N - 2))) :=
      ((continuous_pow (N - 2)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [zero_pow (by omega : N - 2 ≠ 0)] using ht
  have htail_tendsto :
      Tendsto (fun θ : ℝ ↦ θ ^ (N - 2) * ∫ φ in (1 : ℝ)..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹)
        (𝓝[>] 0) (𝓝 0) := by
    simpa using hpow0.mul_const (∫ φ in (1 : ℝ)..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹)
  have hmain_tendsto :
      Tendsto (fun θ : ℝ ↦ θ ^ (N - 2) * ∫ φ in θ..(1 : ℝ), (φ ^ (N - 1))⁻¹)
        (𝓝[>] 0) (𝓝 (1 / ((N : ℝ) - 2))) := by
    have hev : (fun θ : ℝ ↦ θ ^ (N - 2) * ∫ φ in θ..(1 : ℝ), (φ ^ (N - 1))⁻¹) =ᶠ[𝓝[>] 0]
        fun θ : ℝ ↦ (1 - θ ^ (N - 2)) / ((N : ℝ) - 2) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
      have hNm : N - 1 = (N - 2) + 1 := by omega
      rw [hNm, integral_inv_pow_eq hθ.1 zero_lt_one (by omega)]
      simp only [one_pow, inv_one]
      have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by simp [Nat.cast_sub (by omega : 2 ≤ N)]
      rw [hcast]
      have hne : θ ^ (N - 2) ≠ 0 := pow_ne_zero _ hθ.1.ne'
      field_simp [hne]
    refine (Filter.tendsto_congr' hev).mpr ?_
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    simpa [div_eq_mul_inv] using (h1.sub hpow0).div_const ((N : ℝ) - 2)
  have herr_tendsto :
      Tendsto (fun θ : ℝ ↦ θ ^ (N - 2) *
        ∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹))
        (𝓝[>] 0) (𝓝 0) := by
    have hpt_bound : ∀ {φ : ℝ}, 0 < φ → φ ≤ 1 →
        0 ≤ ((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹ ∧
        ((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹ ≤
          ((N : ℝ) - 1) * (2 : ℝ) ^ (N - 1) / 6 * (φ ^ (N - 3))⁻¹ := by
      intro φ hφ0 hφ1
      have hsin_ge : φ / 2 ≤ Real.sin φ := sin_ge_half_of_mem_Icc hφ0.le hφ1
      have hsin_le : Real.sin φ ≤ φ := Real.sin_le hφ0.le
      have hsin_pos : 0 < Real.sin φ := by linarith
      have hsub_eq : φ ^ (N - 1) - (Real.sin φ) ^ (N - 1) =
          (φ - Real.sin φ) * ∑ i ∈ Finset.range (N - 1), φ ^ i * (Real.sin φ) ^ (N - 2 - i) := by
        have hgeom := geom_sum₂_mul φ (Real.sin φ) (N - 1)
        have hidx : ∀ i ∈ Finset.range (N - 1),
            φ ^ i * (Real.sin φ) ^ (N - 1 - 1 - i) = φ ^ i * (Real.sin φ) ^ (N - 2 - i) := by
          intro i _
          rw [show N - 1 - 1 - i = N - 2 - i by omega]
        rw [Finset.sum_congr rfl hidx] at hgeom
        linarith
      have hsum_le : ∑ i ∈ Finset.range (N - 1), φ ^ i * (Real.sin φ) ^ (N - 2 - i) ≤
          ((N : ℝ) - 1) * φ ^ (N - 2) := by
        have hterm : ∀ i ∈ Finset.range (N - 1),
            φ ^ i * (Real.sin φ) ^ (N - 2 - i) ≤ φ ^ (N - 2) := by
          intro i hi
          rw [Finset.mem_range] at hi
          calc
            φ ^ i * (Real.sin φ) ^ (N - 2 - i) ≤ φ ^ i * φ ^ (N - 2 - i) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hsin_pos.le hsin_le _) (pow_nonneg hφ0.le i)
            _ = φ ^ (i + (N - 2 - i)) := (pow_add φ i (N - 2 - i)).symm
            _ = φ ^ (N - 2) := by congr 1; omega
        calc
          ∑ i ∈ Finset.range (N - 1), φ ^ i * (Real.sin φ) ^ (N - 2 - i)
              ≤ ∑ _i ∈ Finset.range (N - 1), φ ^ (N - 2) := Finset.sum_le_sum hterm
          _ = ((N - 1 : ℕ) : ℝ) * φ ^ (N - 2) := by simp
          _ = ((N : ℝ) - 1) * φ ^ (N - 2) := by simp [Nat.cast_sub (by omega : 1 ≤ N)]
      have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
        linarith
      have hsub_le : φ ^ (N - 1) - (Real.sin φ) ^ (N - 1) ≤
          (((N : ℝ) - 1) / 6) * φ ^ (N + 1) := by
        have hφ_sub : φ - Real.sin φ ≤ φ ^ 3 / 6 := by
          rcases eq_or_lt_of_le hφ0.le with rfl | hpos
          · simp
          · have h1 := Real.sin_gt_sub_cube hpos
            linarith
        rw [hsub_eq]
        calc
          (φ - Real.sin φ) * ∑ i ∈ Finset.range (N - 1), φ ^ i * (Real.sin φ) ^ (N - 2 - i)
              ≤ (φ ^ 3 / 6) * (((N : ℝ) - 1) * φ ^ (N - 2)) :=
                mul_le_mul hφ_sub hsum_le
                  (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hφ0.le i)
                    (pow_nonneg hsin_pos.le _)) (by positivity)
          _ = (((N : ℝ) - 1) / 6) * (φ ^ 3 * φ ^ (N - 2)) := by ring
          _ = (((N : ℝ) - 1) / 6) * φ ^ (N + 1) := by
                rw [← pow_add]; congr 2; omega
      have hden_ge : (φ / 2) ^ (N - 1) * φ ^ (N - 1) ≤ (Real.sin φ) ^ (N - 1) * φ ^ (N - 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsin_ge _)
          (pow_nonneg hφ0.le _)
      have hdiff_eq : ((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹ =
          (φ ^ (N - 1) - (Real.sin φ) ^ (N - 1)) / ((Real.sin φ) ^ (N - 1) * φ ^ (N - 1)) := by
        field_simp [pow_ne_zero (N - 1) hsin_pos.ne', pow_ne_zero (N - 1) hφ0.ne']
      refine ⟨?_, ?_⟩
      · rw [hdiff_eq]
        exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hsin_pos.le hsin_le _)) (by positivity)
      · rw [hdiff_eq]
        have hdiv_le : (φ ^ (N - 1) - (Real.sin φ) ^ (N - 1)) /
            ((Real.sin φ) ^ (N - 1) * φ ^ (N - 1)) ≤
            ((((N : ℝ) - 1) / 6) * φ ^ (N + 1)) / ((φ / 2) ^ (N - 1) * φ ^ (N - 1)) :=
          div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg hφ0.le _)) hsub_le
            (by positivity) hden_ge
        have hpow_rel : φ ^ (N + 1) * φ ^ (N - 3) = φ ^ (N - 1) * φ ^ (N - 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have heq_rhs : ((((N : ℝ) - 1) / 6) * φ ^ (N + 1)) / ((φ / 2) ^ (N - 1) * φ ^ (N - 1)) =
            ((N : ℝ) - 1) * (2 : ℝ) ^ (N - 1) / 6 * (φ ^ (N - 3))⁻¹ := by
          rw [div_pow]
          field_simp [pow_ne_zero _ hφ0.ne']
          calc
            ((N : ℝ) - 1) * φ ^ (N + 1) * φ ^ (N - 3)
                = ((N : ℝ) - 1) * (φ ^ (N + 1) * φ ^ (N - 3)) := by ring
            _ = ((N : ℝ) - 1) * (φ ^ (N - 1) * φ ^ (N - 1)) := by rw [hpow_rel]
            _ = ((N : ℝ) - 1) * (φ ^ (N - 1)) ^ 2 := by ring
        linarith [heq_rhs]
    let C : ℝ := ((N : ℝ) - 1) * (2 : ℝ) ^ (N - 1) / 6
    have hC_nn : 0 ≤ C := by
      have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
        linarith
      dsimp only [C]
      exact div_nonneg (mul_nonneg hN1 (by positivity)) (by positivity)
    rcases eq_or_lt_of_le hN with rfl | hN4
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hdom : Tendsto (fun θ : ℝ ↦ C * θ) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun θ : ℝ ↦ C * θ) := by fun_prop
        have ht : Tendsto (fun θ : ℝ ↦ C * θ) (𝓝[>] 0) (𝓝 (C * 0)) :=
          (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
      have hi1 : IntervalIntegrable (fun φ : ℝ ↦ ((Real.sin φ) ^ 2)⁻¹) volume θ 1 :=
        (hcont_sin.mono (hsub_Ioo hθ.1 hθ.2.le h1_lt_pi2.le)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun φ : ℝ ↦ (φ ^ 2)⁻¹) volume θ 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hθ.2.le]
        exact (continuous_pow 2).continuousOn.inv₀
          fun x hx ↦ pow_ne_zero 2 (by linarith [hθ.1, hx.1])
      have hint_nn : 0 ≤ ∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ 2)⁻¹ - (φ ^ 2)⁻¹) := by
        refine intervalIntegral.integral_nonneg hθ.2.le fun φ hφ ↦ ?_
        exact (hpt_bound (lt_of_lt_of_le hθ.1 hφ.1) hφ.2).1
      have hint_le : (∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ 2)⁻¹ - (φ ^ 2)⁻¹)) ≤ C := by
        calc
          (∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ 2)⁻¹ - (φ ^ 2)⁻¹))
              ≤ ∫ _φ in θ..(1 : ℝ), C := by
                refine intervalIntegral.integral_mono_on hθ.2.le (hi1.sub hi2)
                  intervalIntegrable_const fun φ hφ ↦ ?_
                simpa [C] using (hpt_bound (lt_of_lt_of_le hθ.1 hφ.1) hφ.2).2
          _ = C * (1 - θ) := by simp [smul_eq_mul, mul_comm]
          _ ≤ C := by nlinarith [hθ.1]
      simp only [show 3 - 2 = 1 by omega, show 3 - 1 = 2 by omega, pow_one]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.1.le hint_nn)]
      nlinarith [hθ.1]
    · rcases Nat.eq_or_lt_of_le hN4 with rfl | hN5
      · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hdom : Tendsto (fun θ : ℝ ↦ C * (θ ^ 2 * (-Real.log θ))) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_pow_mul_log_nhdsGT_zero (by omega : 1 ≤ 2)).const_mul C
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
        have hi1 : IntervalIntegrable (fun φ : ℝ ↦ ((Real.sin φ) ^ 3)⁻¹) volume θ 1 :=
          (hcont_sin.mono (hsub_Ioo hθ.1 hθ.2.le h1_lt_pi2.le)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun φ : ℝ ↦ (φ ^ 3)⁻¹) volume θ 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hθ.2.le]
          exact (continuous_pow 3).continuousOn.inv₀
            fun x hx ↦ pow_ne_zero 3 (by linarith [hθ.1, hx.1])
        have hint_nn : 0 ≤ ∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ 3)⁻¹ - (φ ^ 3)⁻¹) := by
          refine intervalIntegral.integral_nonneg hθ.2.le fun φ hφ ↦ ?_
          exact (hpt_bound (lt_of_lt_of_le hθ.1 hφ.1) hφ.2).1
        have hi_inv : IntervalIntegrable (fun φ : ℝ ↦ C * φ⁻¹) volume θ 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hθ.2.le]
          exact continuousOn_const.mul
            (continuousOn_id.inv₀ fun x hx ↦ by dsimp; linarith [hθ.1, hx.1])
        have hint_le : (∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ 3)⁻¹ - (φ ^ 3)⁻¹)) ≤
            C * (-Real.log θ) := by
          calc
            (∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ 3)⁻¹ - (φ ^ 3)⁻¹))
                ≤ ∫ φ in θ..(1 : ℝ), C * φ⁻¹ := by
                  refine intervalIntegral.integral_mono_on hθ.2.le (hi1.sub hi2) hi_inv
                    fun φ hφ ↦ ?_
                  simpa [C] using (hpt_bound (lt_of_lt_of_le hθ.1 hφ.1) hφ.2).2
            _ = C * ∫ φ in θ..(1 : ℝ), φ⁻¹ := intervalIntegral.integral_const_mul _ _
            _ = C * (-Real.log θ) := by
                  rw [integral_inv_eq_log hθ.1 zero_lt_one, Real.log_one, zero_sub]
        simp only [show 4 - 2 = 2 by omega, show 4 - 1 = 3 by omega]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hθ.1.le 2) hint_nn)]
        have hpow_nn : 0 ≤ θ ^ 2 := pow_nonneg hθ.1.le 2
        nlinarith
      · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hdom : Tendsto (fun θ : ℝ ↦ (C / ((N : ℝ) - 4)) * θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun θ : ℝ ↦ (C / ((N : ℝ) - 4)) * θ ^ 2) := by fun_prop
          have ht : Tendsto (fun θ : ℝ ↦ (C / ((N : ℝ) - 4)) * θ ^ 2)
              (𝓝[>] 0) (𝓝 ((C / ((N : ℝ) - 4)) * 0 ^ 2)) :=
            (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          simpa using ht
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
        have hi1 : IntervalIntegrable (fun φ : ℝ ↦ ((Real.sin φ) ^ (N - 1))⁻¹) volume θ 1 :=
          (hcont_sin.mono (hsub_Ioo hθ.1 hθ.2.le h1_lt_pi2.le)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun φ : ℝ ↦ (φ ^ (N - 1))⁻¹) volume θ 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hθ.2.le]
          exact (continuous_pow (N - 1)).continuousOn.inv₀
            fun x hx ↦ pow_ne_zero _ (by linarith [hθ.1, hx.1])
        have hint_nn : 0 ≤ ∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹) := by
          refine intervalIntegral.integral_nonneg hθ.2.le fun φ hφ ↦ ?_
          exact (hpt_bound (lt_of_lt_of_le hθ.1 hφ.1) hφ.2).1
        have hi_inv : IntervalIntegrable (fun φ : ℝ ↦ C * (φ ^ (N - 3))⁻¹) volume θ 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hθ.2.le]
          exact continuousOn_const.mul
            ((continuous_pow (N - 3)).continuousOn.inv₀
              fun x hx ↦ pow_ne_zero _ (by linarith [hθ.1, hx.1]))
        have hN3 : N - 3 = (N - 4) + 1 := by omega
        have hcast : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := by
          simp [Nat.cast_sub (by omega : 4 ≤ N)]
        have hint_le : (∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹)) ≤
            (C / ((N : ℝ) - 4)) * (θ ^ (N - 4))⁻¹ := by
          calc
            (∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹))
                ≤ ∫ φ in θ..(1 : ℝ), C * (φ ^ (N - 3))⁻¹ :=
                  intervalIntegral.integral_mono_on hθ.2.le (hi1.sub hi2) hi_inv fun φ hφ ↦
                    (hpt_bound (lt_of_lt_of_le hθ.1 hφ.1) hφ.2).2
            _ = C * ∫ φ in θ..(1 : ℝ), (φ ^ (N - 3))⁻¹ := intervalIntegral.integral_const_mul _ _
            _ = C * (((θ ^ (N - 4))⁻¹ - (1 ^ (N - 4))⁻¹) / ((N : ℝ) - 4)) := by
                  rw [hN3, integral_inv_pow_eq hθ.1 zero_lt_one (by omega), hcast]
            _ ≤ (C / ((N : ℝ) - 4)) * (θ ^ (N - 4))⁻¹ := by
                  simp only [one_pow, inv_one]
                  have hpos4 : (0 : ℝ) < (N : ℝ) - 4 := by
                    linarith [show (5 : ℝ) ≤ N from Nat.cast_le.mpr hN5]
                  have hsub1 : (θ ^ (N - 4))⁻¹ - 1 ≤ (θ ^ (N - 4))⁻¹ := by linarith
                  have hdiv_le : ((θ ^ (N - 4))⁻¹ - 1) / ((N : ℝ) - 4) ≤
                      (θ ^ (N - 4))⁻¹ / ((N : ℝ) - 4) :=
                    div_le_div_of_nonneg_right hsub1 hpos4.le
                  calc
                    C * (((θ ^ (N - 4))⁻¹ - 1) / ((N : ℝ) - 4))
                        ≤ C * ((θ ^ (N - 4))⁻¹ / ((N : ℝ) - 4)) :=
                          mul_le_mul_of_nonneg_left hdiv_le hC_nn
                    _ = (C / ((N : ℝ) - 4)) * (θ ^ (N - 4))⁻¹ := by ring
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hθ.1.le _) hint_nn)]
        have hpow_rel : θ ^ (N - 2) = θ ^ 2 * θ ^ (N - 4) := by
          rw [← pow_add]; congr 1; omega
        calc
          θ ^ (N - 2) * ∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹)
              ≤ θ ^ (N - 2) * ((C / ((N : ℝ) - 4)) * (θ ^ (N - 4))⁻¹) :=
                mul_le_mul_of_nonneg_left hint_le (pow_nonneg hθ.1.le _)
          _ = (C / ((N : ℝ) - 4)) * θ ^ 2 := by
                rw [hpow_rel]; field_simp [pow_ne_zero (N - 4) hθ.1.ne']
  have heq : (fun θ : ℝ ↦ θ ^ (N - 2) * ∫ φ in θ..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹)
      =ᶠ[𝓝[>] 0]
      fun θ : ℝ ↦
        (θ ^ (N - 2) * ∫ φ in θ..(1 : ℝ), (φ ^ (N - 1))⁻¹) +
        (θ ^ (N - 2) * ∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹)) +
        (θ ^ (N - 2) * ∫ φ in (1 : ℝ)..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
    have hi_sin1 : IntervalIntegrable (fun φ : ℝ ↦ ((Real.sin φ) ^ (N - 1))⁻¹) volume θ 1 :=
      (hcont_sin.mono (hsub_Ioo hθ.1 hθ.2.le h1_lt_pi2.le)).intervalIntegrable
    have hi_sin2 : IntervalIntegrable (fun φ : ℝ ↦ ((Real.sin φ) ^ (N - 1))⁻¹)
        volume 1 (Real.pi / 2) :=
      (hcont_sin.mono (hsub_Ioo zero_lt_one h1_lt_pi2.le le_rfl)).intervalIntegrable
    have hi_pow : IntervalIntegrable (fun φ : ℝ ↦ (φ ^ (N - 1))⁻¹) volume θ 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hθ.2.le]
      exact (continuous_pow (N - 1)).continuousOn.inv₀
        fun x hx ↦ pow_ne_zero _ (by linarith [hθ.1, hx.1])
    have hsplit : (∫ φ in θ..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹) =
        (∫ φ in θ..(1 : ℝ), ((Real.sin φ) ^ (N - 1))⁻¹) +
          ∫ φ in (1 : ℝ)..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals hi_sin1 hi_sin2).symm
    have hsub_int : (∫ φ in θ..(1 : ℝ), ((Real.sin φ) ^ (N - 1))⁻¹) =
        (∫ φ in θ..(1 : ℝ), (φ ^ (N - 1))⁻¹) +
          ∫ φ in θ..(1 : ℝ), (((Real.sin φ) ^ (N - 1))⁻¹ - (φ ^ (N - 1))⁻¹) := by
      rw [← intervalIntegral.integral_add hi_pow (hi_sin1.sub hi_pow)]
      congr 1 with φ
      ring
    rw [hsplit, hsub_int]
    ring
  refine (Filter.tendsto_congr' heq).mpr ?_
  simpa using (hmain_tendsto.add herr_tendsto).add htail_tendsto

private lemma tendsto_theta_pow_mul_greenInhomIntegral_rem {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun θ : ℝ ↦ θ ^ (N - 2) *
      ∫ ϑ in θ..(Real.pi / 2),
        ((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N))
      (𝓝[>] 0) (𝓝 0) := by
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hK_diff : ∀ {ϑ : ℝ}, 0 ≤ ϑ → ϑ ≤ Real.pi / 2 →
      |sinPowIntegral ϑ N - sinPowIntegral 0 N| ≤ ϑ := by
    intro ϑ hϑ0 hϑpi2
    have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
    have hsplit : sinPowIntegral ϑ N - sinPowIntegral 0 N =
        ∫ φ in (0 : ℝ)..ϑ, (Real.sin φ) ^ (N - 1) := by
      rw [sinPowIntegral_def, sinPowIntegral_def, intervalIntegral.integral_symm 0 (Real.pi / 2),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 (Real.pi / 2)) (hcont.intervalIntegrable (Real.pi / 2) ϑ)]
      ring
    rw [hsplit]
    have hnn : 0 ≤ ∫ φ in (0 : ℝ)..ϑ, (Real.sin φ) ^ (N - 1) := by
      refine intervalIntegral.integral_nonneg hϑ0 fun φ hφ ↦ ?_
      exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1
        (by linarith [hφ.2, hϑpi2, Real.pi_pos])) _
    rw [abs_of_nonneg hnn]
    calc
      (∫ φ in (0 : ℝ)..ϑ, (Real.sin φ) ^ (N - 1)) ≤ ∫ _φ in (0 : ℝ)..ϑ, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hϑ0 (hcont.intervalIntegrable 0 ϑ)
          intervalIntegrable_const fun φ hφ ↦ ?_
        have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1
          (by linarith [hφ.2, hϑpi2, Real.pi_pos])
        exact pow_le_one₀ hsin_nn (Real.sin_le_one φ)
      _ = ϑ := by simp
  have hsin_ge_pi2 : ∀ {ϑ : ℝ}, 0 ≤ ϑ → ϑ ≤ Real.pi / 2 → (2 / Real.pi) * ϑ ≤ Real.sin ϑ := by
    intro ϑ hϑ0 hϑpi2
    simpa [div_mul_eq_mul_div] using Real.mul_le_sin hϑ0 hϑpi2
  let C : ℝ := (Real.pi / 2) ^ (N - 1)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hpt : ∀ {ϑ : ℝ}, 0 < ϑ → ϑ ≤ Real.pi / 2 →
      |((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N)| ≤
        C * (ϑ ^ (N - 2))⁻¹ := by
    intro ϑ hϑ0 hϑpi2
    have hsin_ge := hsin_ge_pi2 hϑ0.le hϑpi2
    have hsin_pos : 0 < Real.sin ϑ := lt_of_lt_of_le (by positivity) hsin_ge
    rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hsin_pos _))]
    have hmul : ((Real.sin ϑ) ^ (N - 1))⁻¹ * |sinPowIntegral ϑ N - sinPowIntegral 0 N| ≤
        (((2 / Real.pi) * ϑ) ^ (N - 1))⁻¹ * ϑ :=
      mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hsin_ge _))
        (hK_diff hϑ0.le hϑpi2) (abs_nonneg _) (by positivity)
    have hpow_rel : ϑ ^ (N - 1) = ϑ ^ (N - 2) * ϑ := by
      conv_lhs => rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
    have hpi_inv : ((2 / Real.pi) ^ (N - 1))⁻¹ = C := by
      dsimp only [C]
      rw [← inv_pow, inv_div]
    have heq_rhs : (((2 / Real.pi) * ϑ) ^ (N - 1))⁻¹ * ϑ = C * (ϑ ^ (N - 2))⁻¹ := by
      rw [mul_pow, mul_inv, hpi_inv, hpow_rel]
      field_simp [hϑ0.ne', pow_ne_zero _ hϑ0.ne']
    linarith
  rcases eq_or_lt_of_le hN with rfl | hN4
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom : Tendsto (fun θ : ℝ ↦ C * (Real.log (Real.pi / 2) * θ + θ * (-Real.log θ)))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun θ : ℝ ↦ Real.log (Real.pi / 2) * θ) := by fun_prop
      have h1 : Tendsto (fun θ : ℝ ↦ Real.log (Real.pi / 2) * θ) (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun θ : ℝ ↦ Real.log (Real.pi / 2) * θ)
            (𝓝[>] 0) (𝓝 (Real.log (Real.pi / 2) * 0)) :=
          (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      simpa using (h1.add (tendsto_pow_mul_log_nhdsGT_zero (by omega : 1 ≤ 1))).const_mul C
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [Ioo_mem_nhdsGT hpi2_pos] with θ _
      exact norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT hpi2_pos] with θ hθ
      have hi_dom : IntervalIntegrable (fun ϑ : ℝ ↦ C * ϑ⁻¹) volume θ (Real.pi / 2) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hθ.2.le]
        exact continuousOn_const.mul
          (continuousOn_id.inv₀ fun x hx ↦ by dsimp; linarith [hθ.1, hx.1])
      simp only [show 3 - 2 = 1 by omega, show 3 - 1 = 2 by omega, pow_one]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ.1]
      have habs_int : |∫ ϑ in θ..(Real.pi / 2),
          ((Real.sin ϑ) ^ 2)⁻¹ * (sinPowIntegral ϑ 3 - sinPowIntegral 0 3)| ≤
          C * (Real.log (Real.pi / 2) - Real.log θ) := by
        calc
          |∫ ϑ in θ..(Real.pi / 2),
              ((Real.sin ϑ) ^ 2)⁻¹ * (sinPowIntegral ϑ 3 - sinPowIntegral 0 3)|
              ≤ ∫ ϑ in θ..(Real.pi / 2),
                  |((Real.sin ϑ) ^ 2)⁻¹ * (sinPowIntegral ϑ 3 - sinPowIntegral 0 3)| :=
                intervalIntegral.abs_integral_le_integral_abs hθ.2.le
          _ ≤ ∫ ϑ in θ..(Real.pi / 2), C * ϑ⁻¹ := by
                have hi_abs : IntervalIntegrable
                    (fun ϑ : ℝ ↦ |((Real.sin ϑ) ^ 2)⁻¹ * (sinPowIntegral ϑ 3 - sinPowIntegral 0 3)|)
                    volume θ (Real.pi / 2) := by
                  refine ContinuousOn.intervalIntegrable ?_
                  rw [Set.uIcc_of_le hθ.2.le]
                  have hK : Continuous (fun ϑ : ℝ ↦ sinPowIntegral ϑ 3) :=
                    continuous_iff_continuousAt.mpr fun t ↦
                      (hasDerivAt_sinPowIntegral t 3).continuousAt
                  refine ContinuousOn.abs
                    (ContinuousOn.mul ?_ (hK.sub continuous_const).continuousOn)
                  exact (Real.continuous_sin.pow 2).continuousOn.inv₀
                    fun x hx ↦ pow_ne_zero 2
                      (Real.sin_pos_of_mem_Ioo ⟨lt_of_lt_of_le hθ.1 hx.1,
                        lt_of_le_of_lt hx.2 (by linarith [Real.pi_pos])⟩).ne'
                refine intervalIntegral.integral_mono_on hθ.2.le hi_abs hi_dom fun ϑ hϑ ↦ ?_
                simpa using hpt (lt_of_lt_of_le hθ.1 hϑ.1) hϑ.2
          _ = C * ∫ ϑ in θ..(Real.pi / 2), ϑ⁻¹ := intervalIntegral.integral_const_mul _ _
          _ = C * (Real.log (Real.pi / 2) - Real.log θ) := by
                rw [integral_inv_eq_log hθ.1 hpi2_pos]
      calc
        θ * |∫ ϑ in θ..(Real.pi / 2),
            ((Real.sin ϑ) ^ 2)⁻¹ * (sinPowIntegral ϑ 3 - sinPowIntegral 0 3)|
            ≤ θ * (C * (Real.log (Real.pi / 2) - Real.log θ)) :=
              mul_le_mul_of_nonneg_left habs_int hθ.1.le
        _ = C * (Real.log (Real.pi / 2) * θ + θ * (-Real.log θ)) := by ring
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom : Tendsto (fun θ : ℝ ↦ (C / ((N : ℝ) - 3)) * θ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun θ : ℝ ↦ (C / ((N : ℝ) - 3)) * θ) := by fun_prop
      have ht : Tendsto (fun θ : ℝ ↦ (C / ((N : ℝ) - 3)) * θ)
          (𝓝[>] 0) (𝓝 ((C / ((N : ℝ) - 3)) * 0)) :=
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [Ioo_mem_nhdsGT hpi2_pos] with θ _
      exact norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT hpi2_pos] with θ hθ
      have hi_dom : IntervalIntegrable (fun ϑ : ℝ ↦ C * (ϑ ^ (N - 2))⁻¹)
          volume θ (Real.pi / 2) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hθ.2.le]
        exact continuousOn_const.mul
          ((continuous_pow (N - 2)).continuousOn.inv₀
            fun x hx ↦ pow_ne_zero _ (by dsimp; linarith [hθ.1, hx.1]))
      have hN2 : N - 2 = (N - 3) + 1 := by omega
      have hcast : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := by simp [Nat.cast_sub (by omega : 3 ≤ N)]
      have habs_int : |∫ ϑ in θ..(Real.pi / 2),
          ((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N)| ≤
          (C / ((N : ℝ) - 3)) * (θ ^ (N - 3))⁻¹ := by
        calc
          |∫ ϑ in θ..(Real.pi / 2),
              ((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N)|
              ≤ ∫ ϑ in θ..(Real.pi / 2),
                  |((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N)| :=
                intervalIntegral.abs_integral_le_integral_abs hθ.2.le
          _ ≤ ∫ ϑ in θ..(Real.pi / 2), C * (ϑ ^ (N - 2))⁻¹ := by
                have hi_abs : IntervalIntegrable
                    (fun ϑ : ℝ ↦
                      |((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N)|)
                    volume θ (Real.pi / 2) := by
                  refine ContinuousOn.intervalIntegrable ?_
                  rw [Set.uIcc_of_le hθ.2.le]
                  have hK : Continuous (fun ϑ : ℝ ↦ sinPowIntegral ϑ N) :=
                    continuous_iff_continuousAt.mpr fun t ↦
                      (hasDerivAt_sinPowIntegral t N).continuousAt
                  refine ContinuousOn.abs
                    (ContinuousOn.mul ?_ (hK.sub continuous_const).continuousOn)
                  exact (Real.continuous_sin.pow (N - 1)).continuousOn.inv₀
                    fun x hx ↦ pow_ne_zero _
                      (Real.sin_pos_of_mem_Ioo ⟨lt_of_lt_of_le hθ.1 hx.1,
                        lt_of_le_of_lt hx.2 (by linarith [Real.pi_pos])⟩).ne'
                exact intervalIntegral.integral_mono_on hθ.2.le hi_abs hi_dom fun ϑ hϑ ↦
                  hpt (lt_of_lt_of_le hθ.1 hϑ.1) hϑ.2
          _ = C * ∫ ϑ in θ..(Real.pi / 2), (ϑ ^ (N - 2))⁻¹ :=
                intervalIntegral.integral_const_mul _ _
          _ = C * (((θ ^ (N - 3))⁻¹ - ((Real.pi / 2) ^ (N - 3))⁻¹) / ((N : ℝ) - 3)) := by
                rw [hN2, integral_inv_pow_eq hθ.1 hpi2_pos (by omega), hcast]
          _ ≤ (C / ((N : ℝ) - 3)) * (θ ^ (N - 3))⁻¹ := by
                have hpos3 : (0 : ℝ) < (N : ℝ) - 3 := by
                  have : (4 : ℝ) ≤ N := Nat.cast_le.mpr hN4
                  linarith
                have hsub : (θ ^ (N - 3))⁻¹ - ((Real.pi / 2) ^ (N - 3))⁻¹ ≤ (θ ^ (N - 3))⁻¹ := by
                  linarith [show (0 : ℝ) ≤ ((Real.pi / 2) ^ (N - 3))⁻¹ by positivity]
                calc
                  C * (((θ ^ (N - 3))⁻¹ - ((Real.pi / 2) ^ (N - 3))⁻¹) / ((N : ℝ) - 3))
                      ≤ C * ((θ ^ (N - 3))⁻¹ / ((N : ℝ) - 3)) :=
                        mul_le_mul_of_nonneg_left
                          (div_le_div_of_nonneg_right hsub hpos3.le) hC_nn
                  _ = (C / ((N : ℝ) - 3)) * (θ ^ (N - 3))⁻¹ := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hθ.1.le _)]
      have hpow_rel : θ ^ (N - 2) = θ * θ ^ (N - 3) := by
        conv_lhs => rw [show N - 2 = (N - 3) + 1 by omega, pow_succ']
      calc
        θ ^ (N - 2) * |∫ ϑ in θ..(Real.pi / 2),
            ((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N)|
            ≤ θ ^ (N - 2) * ((C / ((N : ℝ) - 3)) * (θ ^ (N - 3))⁻¹) :=
              mul_le_mul_of_nonneg_left habs_int (pow_nonneg hθ.1.le _)
        _ = (C / ((N : ℝ) - 3)) * θ := by
              rw [hpow_rel]
              have hne3 : θ ^ (N - 3) ≠ 0 := pow_ne_zero _ hθ.1.ne'
              field_simp [hne3]

/-- Leading small-angle singularity of `G_radial(θ, N)` as `θ → 0⁺` for all `N ≥ 3`:
`lim_{θ → 0⁺} θ^{N - 2} G_radial(θ, N) = -1 / ((N - 2) A_{N - 1})`, where
`A_{N - 1} = Metric.unitSphereArea N`. -/
theorem tendsto_nsphereGreenRadial_mul_pow {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (fun θ ↦ θ ^ (N - 2) * nsphereGreenRadial θ N) (𝓝[>] 0)
      (𝓝 (-1 / (((N : ℝ) - 2) * Metric.unitSphereArea N))) := by
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hcont_K : Continuous (fun ϑ : ℝ ↦ sinPowIntegral ϑ N) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_sinPowIntegral t N).continuousAt
  have hcont_sin : ContinuousOn (fun φ : ℝ ↦ ((Real.sin φ) ^ (N - 1))⁻¹) (Ioo 0 Real.pi) :=
    (Real.continuous_sin.pow (N - 1)).continuousOn.inv₀ fun _ hφ ↦
      sin_pow_ne_zero_of_mem_Ioo hφ (N - 1)
  have hhom :
      Tendsto (fun θ : ℝ ↦ θ ^ (N - 2) * greenHomIntegral θ N)
        (𝓝[>] 0) (𝓝 (-(1 / ((N : ℝ) - 2)))) := by
    have hev : (fun θ : ℝ ↦ θ ^ (N - 2) * greenHomIntegral θ N) =ᶠ[𝓝[>] 0]
        fun θ : ℝ ↦ -(θ ^ (N - 2) * ∫ φ in θ..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹) := by
      filter_upwards [Ioo_mem_nhdsGT hpi2_pos] with θ _
      rw [greenHomIntegral_def, intervalIntegral.integral_symm (Real.pi / 2) θ]
      ring
    exact (Filter.tendsto_congr' hev).mpr (tendsto_theta_pow_mul_integral_inv_sin_pow hN).neg
  have hinhom :
      Tendsto (fun θ : ℝ ↦ θ ^ (N - 2) * greenInhomIntegral θ N)
        (𝓝[>] 0) (𝓝 (-sinPowIntegral 0 N * (1 / ((N : ℝ) - 2)))) := by
    have hev : (fun θ : ℝ ↦ θ ^ (N - 2) * greenInhomIntegral θ N) =ᶠ[𝓝[>] 0]
        fun θ : ℝ ↦
          (-sinPowIntegral 0 N) *
            (θ ^ (N - 2) * ∫ φ in θ..(Real.pi / 2), ((Real.sin φ) ^ (N - 1))⁻¹) -
          (θ ^ (N - 2) * ∫ ϑ in θ..(Real.pi / 2),
            ((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N)) := by
      filter_upwards [Ioo_mem_nhdsGT hpi2_pos] with θ hθ
      have hsub : Set.uIcc θ (Real.pi / 2) ⊆ Ioo 0 Real.pi := by
        rw [Set.uIcc_of_le hθ.2.le]
        exact fun x hx ↦ ⟨lt_of_lt_of_le hθ.1 hx.1,
          lt_of_le_of_lt hx.2 (by linarith [Real.pi_pos])⟩
      have hi1 : IntervalIntegrable (fun φ : ℝ ↦ ((Real.sin φ) ^ (N - 1))⁻¹)
          volume θ (Real.pi / 2) := (hcont_sin.mono hsub).intervalIntegrable
      have hi2 : IntervalIntegrable
          (fun ϑ : ℝ ↦ ((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N))
          volume θ (Real.pi / 2) :=
        ((hcont_sin.mono hsub).mul (hcont_K.sub continuous_const).continuousOn).intervalIntegrable
      have hi0 : IntervalIntegrable
          (fun ϑ : ℝ ↦ ((Real.sin ϑ) ^ (N - 1))⁻¹ * sinPowIntegral 0 N)
          volume θ (Real.pi / 2) :=
        hi1.mul_const _
      have hsplit : (∫ ϑ in θ..(Real.pi / 2), ((Real.sin ϑ) ^ (N - 1))⁻¹ * sinPowIntegral ϑ N) =
          (∫ ϑ in θ..(Real.pi / 2), ((Real.sin ϑ) ^ (N - 1))⁻¹ * sinPowIntegral 0 N) +
            ∫ ϑ in θ..(Real.pi / 2),
              ((Real.sin ϑ) ^ (N - 1))⁻¹ * (sinPowIntegral ϑ N - sinPowIntegral 0 N) := by
        rw [← intervalIntegral.integral_add hi0 hi2]
        congr 1 with ϑ
        ring
      rw [greenInhomIntegral_def, intervalIntegral.integral_symm θ (Real.pi / 2), hsplit,
        intervalIntegral.integral_mul_const]
      ring
    refine (Filter.tendsto_congr' hev).mpr ?_
    have h1 := (tendsto_theta_pow_mul_integral_inv_sin_pow hN).const_mul (-sinPowIntegral 0 N)
    simpa using h1.sub (tendsto_theta_pow_mul_greenInhomIntegral_rem hN)
  have hcomb :
      Tendsto (fun θ : ℝ ↦ θ ^ (N - 2) * nsphereGreenRadial θ N) (𝓝[>] 0)
        (𝓝 ((2 * Metric.unitSphereArea N)⁻¹ * (-(1 / ((N : ℝ) - 2))) -
          (Metric.unitSphereArea (N + 1))⁻¹ * (-sinPowIntegral 0 N * (1 / ((N : ℝ) - 2))))) := by
    have hev : (fun θ : ℝ ↦ θ ^ (N - 2) * nsphereGreenRadial θ N) =
        fun θ : ℝ ↦
          (2 * Metric.unitSphereArea N)⁻¹ * (θ ^ (N - 2) * greenHomIntegral θ N) -
          (Metric.unitSphereArea (N + 1))⁻¹ * (θ ^ (N - 2) * greenInhomIntegral θ N) := by
      ext θ
      rw [nsphereGreenRadial_def]
      ring
    rw [hev]
    exact (hhom.const_mul _).sub (hinhom.const_mul _)
  convert hcomb using 2
  rw [sinPowIntegral_zero_eq N, sinPowIntegral_pi_eq (by omega : 1 ≤ N)]
  have hAn : Metric.unitSphereArea N ≠ 0 := (Metric.unitSphereArea_pos (by omega : 1 ≤ N)).ne'
  have hAn1 : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (by omega)).ne'
  have hNm2 : ((N : ℝ) - 2) ≠ 0 := by linarith [show (3 : ℝ) ≤ N from Nat.cast_le.mpr hN]
  field_simp [hAn, hAn1, hNm2]; ring

/-- Harmonicity of the fundamental singular power `θ ↦ θ^{-(N - 2)}` under the small-angle
radial Laplacian operator `R⁻² θ⁻⁽ᴺ⁻¹⁾ ∂_θ (θ^{N - 1} ∂_θ f(θ))` for all `1 ≤ N` and `θ ≠ 0`. -/
theorem smallAngleRadialLaplacian_zpow_neg {R θ : ℝ} (hθ : θ ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    smallAngleRadialLaplacian R N (fun t ↦ t ^ (-((N : ℤ) - 2))) θ = 0 := by
  rw [smallAngleRadialLaplacian_def]
  have hev : (fun t : ℝ ↦ t ^ (N - 1) * deriv (fun s : ℝ ↦ s ^ (-((N : ℤ) - 2))) t) =ᶠ[𝓝 θ]
      fun _ : ℝ ↦ (2 - (N : ℤ) : ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hθ] with t ht
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (-((N : ℤ) - 2)))
        ((-((N : ℤ) - 2) : ℝ) * t ^ (-((N : ℤ) - 2) - 1)) t := by
      convert hasDerivAt_zpow (-((N : ℤ) - 2)) t (Or.inl ht) using 1
      push_cast; ring
    have hcast : (((N - 1 : ℕ) : ℤ)) = (N : ℤ) - 1 := by simp [Nat.cast_sub hN]
    rw [hd.deriv, ← zpow_natCast t (N - 1), hcast, mul_left_comm, ← zpow_add₀ ht,
      show ((N : ℤ) - 1) + (-((N : ℤ) - 2) - 1) = 0 by omega, zpow_zero, mul_one]
    push_cast; ring
  rw [hev.deriv_eq, deriv_const, mul_zero]

end Papers.arxiv_2211_08236
