module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuijiang Tang, "Several improved adaptive
   mapped weighted essentially non-oscillatory scheme for hyperbolic conservation law",
   arXiv:2209.13087, https://arxiv.org/abs/2209.13087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2209_13087.WenoJS

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WENO-JS Asymptotics and Fifth-Order Accuracy Away from Critical Points

Asymptotic expansion of power-weighted WENO-JS weights and the proof that the fifth-order
WENO-JS scheme achieves optimal fifth-order convergence away from critical points (`f'(x) ≠ 0`)
when `ε(h) = O(h^5)`, following Section 2.1 of Shuijiang Tang (`arXiv:2209.13087`).

## Main declarations

* `Papers.arxiv_2209_13087.powerWeight_sub_linear_of_expansion`: general power-weight
  asymptotic expansion `ω_k - d_k = O(h^q)` from `β_k = c * h^m + O(h^(m + q))`.
* `Papers.arxiv_2209_13087.wenoJSWeight_noncrit_isBigO`: `ω_k^{JS} - d_k = O(h^2)` when
  `f'(x) ≠ 0` and `ε(h) = O(h^4)`.
* `Papers.arxiv_2209_13087.wenoJSWeight_noncrit_diff_isBigO`: shifted cancellation
  `ω_k^{JS}(x) - ω_k^{JS}(x - h) = O(h^3)` when `f'(x) ≠ 0` and `ε(h) = O(h^5)`.
* `Papers.arxiv_2209_13087.wenoJSRecon_noncrit_fifth_order`: fifth-order flux difference
  convergence away from critical points.

## Source correspondence

`template.tex`, Section 2.1 (`138–167`):
* Power-weight asymptotics away from critical points: `powerWeight_sub_linear_of_expansion`,
  `wenoJSWeight_noncrit_isBigO`.
* Regularity cancellation and fifth-order convergence: `wenoJSWeight_noncrit_diff_isBigO`,
  `wenoJSRecon_noncrit_fifth_order`.
-/

public section

open Filter Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

section WeightAsymptotics

private theorem pow_isBigO_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun h : ℝ ↦ h ^ n) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hlt : |h| < 1 := by simpa [Real.dist_eq] using hh
  simp only [Real.norm_eq_abs, one_mul, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg h) hlt.le hmn

private theorem pow_isBigO_pow_punctured_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun h : ℝ ↦ h ^ n) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ m) :=
  (pow_isBigO_pow_of_le hmn).mono nhdsWithin_le_nhds

private theorem poly_pow_two_isBigO (c₂ c₃ c₄ c₅ : ℝ) :
    (fun h : ℝ ↦ c₂ * h ^ 2 + c₃ * h ^ 3 + c₄ * h ^ 4 + c₅ * h ^ 5) =O[𝓝 (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
  have h2 := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left c₂
  have h3 := (pow_isBigO_pow_of_le (m := 2) (n := 3) (by decide)).const_mul_left c₃
  have h4 := (pow_isBigO_pow_of_le (m := 2) (n := 4) (by decide)).const_mul_left c₄
  have h5 := (pow_isBigO_pow_of_le (m := 2) (n := 5) (by decide)).const_mul_left c₅
  exact (((h2.add h3).add h4).add h5).congr_left fun h ↦ by ring

/-- General asymptotic expansion of power-2 WENO weights from leading smoothness-indicator
asymptotics `β_k = c * h^m + O(h^(m + q))` with `c > 0` and `q ≥ 1`. -/
theorem powerWeight_sub_linear_of_expansion {β : Fin 3 → ℝ → ℝ} {ε : ℝ → ℝ}
    {m q : ℕ} {c : ℝ} (hc : 0 < c) (hq : 1 ≤ q)
    (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ (m + q)))
    (hβ : ∀ k : Fin 3, (fun h : ℝ ↦ β k h - c * h ^ m) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ (m + q))) :
    (∀ᶠ h in 𝓝[≠] (0 : ℝ), ∑ k : Fin 3,
      NumericalAnalysis.weno5PowerWeight (ε h) 2 (fun j ↦ β j h) k = 1) ∧
    ∀ k : Fin 3,
      (fun h : ℝ ↦ NumericalAnalysis.weno5PowerWeight (ε h) 2 (fun j ↦ β j h) k -
        NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ q) := by
  have hεβ : ∀ k : Fin 3,
      (fun h : ℝ ↦ ε h + β k h - c * h ^ m) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ (m + q)) :=
    fun k ↦ (hε.add (hβ k)).congr_left fun h ↦ by ring
  have hratio : ∀ k : Fin 3,
      (fun h : ℝ ↦ (ε h + β k h) / (c * h ^ m) - 1) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ q) := by
    intro k
    have hεβk := hεβ k
    rw [Asymptotics.isBigO_iff] at hεβk ⊢
    obtain ⟨M, hM⟩ := hεβk
    refine ⟨M / c, ?_⟩
    filter_upwards [hM, self_mem_nhdsWithin] with h hh hne
    have hne' : h ≠ 0 := hne
    have hcm_ne : c * h ^ m ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero m hne')
    rw [show (ε h + β k h) / (c * h ^ m) - 1 = (ε h + β k h - c * h ^ m) / (c * h ^ m) by
      field_simp [hcm_ne]]
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hc] at hh ⊢
    have hmq : |h| ^ (m + q) = |h| ^ m * |h| ^ q := pow_add |h| m q
    have hhm : 0 < c * |h| ^ m := mul_pos hc (pow_pos (abs_pos.mpr hne') m)
    calc |ε h + β k h - c * h ^ m| / (c * |h| ^ m)
        ≤ M * |h| ^ (m + q) / (c * |h| ^ m) := div_le_div_of_nonneg_right hh hhm.le
      _ = M / c * |h| ^ q := by
          rw [hmq]; field_simp [hc.ne', (abs_pos.mpr hne').ne']
  have hq_tend : Tendsto (fun h : ℝ ↦ h ^ q) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ h ^ q) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ q)) :=
      (continuous_pow q).tendsto 0
    rw [zero_pow (by omega)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hratio_tend : ∀ k : Fin 3,
      Tendsto (fun h : ℝ ↦ (ε h + β k h) / (c * h ^ m)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := fun k ↦ by
    have ht := (hratio k).trans_tendsto hq_tend
    simpa using ht.add_const 1
  have hinv_diff : ∀ k : Fin 3,
      (fun h : ℝ ↦ (c * h ^ m / (ε h + β k h)) ^ 2 - 1) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ q) := by
    intro k
    have hhalf : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) < (ε h + β k h) / (c * h ^ m) :=
      hratio_tend k (Ioi_mem_nhds (by norm_num))
    have htwo : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (ε h + β k h) / (c * h ^ m) < 2 :=
      hratio_tend k (Iio_mem_nhds (by norm_num))
    obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp (hratio k)
    rw [Asymptotics.isBigO_iff]
    refine ⟨12 * M, ?_⟩
    filter_upwards [hM, hhalf, htwo] with h hh hlo hhi
    set r : ℝ := (ε h + β k h) / (c * h ^ m)
    have hr_pos : 0 < r := by linarith
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hinv : c * h ^ m / (ε h + β k h) = r⁻¹ := by
      simp only [r, inv_div]
    rw [hinv, show r⁻¹ ^ 2 - 1 = -(r - 1) * (r + 1) / r ^ 2 by field_simp [hr_ne]; ring]
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_pow] at hh ⊢
    have hM_nn : 0 ≤ M * |h| ^ q := (abs_nonneg _).trans hh
    have hr1 : |r + 1| ≤ 3 := by
      rw [abs_of_pos (by linarith)]; linarith
    have hr2 : (1 / 4 : ℝ) ≤ |r| ^ 2 := by
      rw [abs_of_pos hr_pos]; nlinarith
    calc |r - 1| * |r + 1| / |r| ^ 2
        ≤ (M * |h| ^ q) * 3 / (1 / 4) := by
          gcongr
      _ = 12 * M * |h| ^ q := by ring
  have hsum_tend : Tendsto (fun h : ℝ ↦
      ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j *
        (c * h ^ m / (ε h + β j h)) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hj_tend : ∀ j : Fin 3, Tendsto
        (fun h : ℝ ↦ NumericalAnalysis.weno5LinearWeight j *
          (c * h ^ m / (ε h + β j h)) ^ 2) (𝓝[≠] (0 : ℝ))
        (𝓝 (NumericalAnalysis.weno5LinearWeight j)) := fun j ↦ by
      have h0 : Tendsto (fun h : ℝ ↦ (c * h ^ m / (ε h + β j h)) ^ 2 - 1)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := (hinv_diff j).trans_tendsto hq_tend
      have h1 : Tendsto (fun h : ℝ ↦ (c * h ^ m / (ε h + β j h)) ^ 2)
          (𝓝[≠] (0 : ℝ)) (𝓝 1) := by simpa using h0.add_const 1
      simpa using h1.const_mul (NumericalAnalysis.weno5LinearWeight j)
    have hsum3 : Tendsto (fun h : ℝ ↦
        NumericalAnalysis.weno5LinearWeight 0 * (c * h ^ m / (ε h + β 0 h)) ^ 2 +
        NumericalAnalysis.weno5LinearWeight 1 * (c * h ^ m / (ε h + β 1 h)) ^ 2 +
        NumericalAnalysis.weno5LinearWeight 2 * (c * h ^ m / (ε h + β 2 h)) ^ 2)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (NumericalAnalysis.weno5LinearWeight 0 + NumericalAnalysis.weno5LinearWeight 1 +
          NumericalAnalysis.weno5LinearWeight 2)) :=
      ((hj_tend 0).add (hj_tend 1)).add (hj_tend 2)
    have hd1 : NumericalAnalysis.weno5LinearWeight 0 + NumericalAnalysis.weno5LinearWeight 1 +
        NumericalAnalysis.weno5LinearWeight 2 = 1 := by
      rw [← Fin.sum_univ_three, NumericalAnalysis.sum_weno5LinearWeight_eq_one]
    rw [hd1] at hsum3
    simpa [Fin.sum_univ_three] using hsum3
  have hsum_half : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) <
      ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j * (c * h ^ m / (ε h + β j h)) ^ 2 :=
    hsum_tend (Ioi_mem_nhds (by norm_num))
  have hall_pos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ j : Fin 3, 0 < (ε h + β j h) / (c * h ^ m) := by
    have h0 := hratio_tend 0 (Ioi_mem_nhds zero_lt_one)
    have h1 := hratio_tend 1 (Ioi_mem_nhds zero_lt_one)
    have h2 := hratio_tend 2 (Ioi_mem_nhds zero_lt_one)
    filter_upwards [h0, h1, h2] with h hh0 hh1 hh2 j
    fin_cases j <;> assumption
  have hscale : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ k : Fin 3,
      NumericalAnalysis.weno5PowerWeight (ε h) 2 (fun j ↦ β j h) k =
        (NumericalAnalysis.weno5LinearWeight k * (c * h ^ m / (ε h + β k h)) ^ 2) /
          ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j *
            (c * h ^ m / (ε h + β j h)) ^ 2 := by
    filter_upwards [hall_pos, self_mem_nhdsWithin] with h hpos hne k
    have hne' : h ≠ 0 := hne
    have hcm_ne : c * h ^ m ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero m hne')
    have hden_ne : ∀ j : Fin 3, ε h + β j h ≠ 0 := fun j ↦ by
      intro hz
      have := hpos j
      rw [hz, zero_div] at this
      exact lt_irrefl 0 this
    have hα : ∀ j : Fin 3,
        NumericalAnalysis.weno5PowerAlpha (ε h) 2 (fun i ↦ β i h) j =
          (c * h ^ m) ^ (-2 : ℤ) *
            (NumericalAnalysis.weno5LinearWeight j * (c * h ^ m / (ε h + β j h)) ^ 2) :=
      fun j ↦ by
        rw [NumericalAnalysis.weno5PowerAlpha_def, zpow_neg, zpow_two]
        field_simp [hcm_ne, hden_ne j]
    rw [NumericalAnalysis.weno5PowerWeight_def]
    simp_rw [hα, ← Finset.mul_sum]
    have hcm2 : ((c * h ^ m) ^ (-2 : ℤ)) ≠ 0 := zpow_ne_zero (-2) hcm_ne
    field_simp [hcm2]
  refine ⟨?_, fun k ↦ ?_⟩
  · filter_upwards [hscale, hsum_half] with h hs hhalf
    simp_rw [hs, ← Finset.sum_div]
    exact div_self (by linarith)
  · have hnum : (fun h : ℝ ↦
        NumericalAnalysis.weno5LinearWeight k * ((c * h ^ m / (ε h + β k h)) ^ 2 - 1) -
        NumericalAnalysis.weno5LinearWeight k * ∑ j : Fin 3,
          NumericalAnalysis.weno5LinearWeight j * ((c * h ^ m / (ε h + β j h)) ^ 2 - 1))
        =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ q) := by
      have ht := fun j ↦ (hinv_diff j).const_mul_left (NumericalAnalysis.weno5LinearWeight j)
      have hsum := (((ht 0).add (ht 1)).add (ht 2)).congr_left fun h ↦
        (Fin.sum_univ_three (fun j ↦ NumericalAnalysis.weno5LinearWeight j *
          ((c * h ^ m / (ε h + β j h)) ^ 2 - 1))).symm
      exact ((hinv_diff k).const_mul_left (NumericalAnalysis.weno5LinearWeight k)).sub
        (hsum.const_mul_left (NumericalAnalysis.weno5LinearWeight k))
    rw [Asymptotics.isBigO_iff] at hnum ⊢
    obtain ⟨M, hM⟩ := hnum
    refine ⟨2 * M, ?_⟩
    filter_upwards [hM, hscale, hsum_half] with h hnh hs hhalf
    have hden_pos : 0 < ∑ j : Fin 3,
        NumericalAnalysis.weno5LinearWeight j * (c * h ^ m / (ε h + β j h)) ^ 2 := by linarith
    have heq : NumericalAnalysis.weno5PowerWeight (ε h) 2 (fun j ↦ β j h) k -
          NumericalAnalysis.weno5LinearWeight k =
        (NumericalAnalysis.weno5LinearWeight k * ((c * h ^ m / (ε h + β k h)) ^ 2 - 1) -
          NumericalAnalysis.weno5LinearWeight k * ∑ j : Fin 3,
            NumericalAnalysis.weno5LinearWeight j * ((c * h ^ m / (ε h + β j h)) ^ 2 - 1)) /
          ∑ j : Fin 3,
            NumericalAnalysis.weno5LinearWeight j * (c * h ^ m / (ε h + β j h)) ^ 2 := by
      rw [hs k]
      have hd1 : ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j = 1 :=
        NumericalAnalysis.sum_weno5LinearWeight_eq_one
      have hsub : ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j *
            ((c * h ^ m / (ε h + β j h)) ^ 2 - 1) =
          (∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j *
            (c * h ^ m / (ε h + β j h)) ^ 2) - 1 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hd1]
      rw [hsub]
      set S := ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j * (c * h ^ m / (ε h + β j h)) ^ 2
      have hSne : S ≠ 0 := hden_pos.ne'
      field_simp [hSne]
      ring
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hnh
    rw [Real.norm_eq_abs]
    calc |NumericalAnalysis.weno5LinearWeight k * ((c * h ^ m / (ε h + β k h)) ^ 2 - 1) -
            NumericalAnalysis.weno5LinearWeight k * ∑ j : Fin 3,
              NumericalAnalysis.weno5LinearWeight j * ((c * h ^ m / (ε h + β j h)) ^ 2 - 1)| /
          ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j * (c * h ^ m / (ε h + β j h)) ^ 2
        ≤ (M * |h ^ q|) / ∑ j : Fin 3,
              NumericalAnalysis.weno5LinearWeight j * (c * h ^ m / (ε h + β j h)) ^ 2 :=
          div_le_div_of_nonneg_right hnh hden_pos.le
      _ ≤ (M * |h ^ q|) / (1 / 2) :=
          div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hnh) (by norm_num) hhalf.le
      _ = 2 * M * |h ^ q| := by ring

/-- **WENO-JS Weight Convergence at Regular Points**: if `f` is `C^6` at `x`, `f'(x) ≠ 0`, and
`ε(h) = O(h^4)`, then the WENO-JS weights sum to `1` near `0` (`h ≠ 0`) and satisfy
`ω_k^{JS} - d_k = O(h^2)`. -/
theorem wenoJSWeight_noncrit_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hf' : deriv f x ≠ 0) {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 4)) :
    (∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∑ k : Fin 3, wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) k = 1) ∧
    ∀ k : Fin 3,
      (fun h : ℝ ↦ wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) k -
        NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have h := powerWeight_sub_linear_of_expansion (m := 2) (q := 2)
    (c := deriv f x ^ 2) (sq_pos_of_ne_zero hf') (by decide) hε
    (fun k ↦ (weno5JSBeta_noncrit_isBigO hf k).mono nhdsWithin_le_nhds)
  simpa only [wenoJSWeight_def] using h

private noncomputable def taylorPolyAt (f : ℝ → ℝ) (x : ℝ) (c : ℝ) (h : ℝ) : ℝ :=
  f x + c * deriv f x * h + c ^ 2 * (iteratedDeriv 2 f x / 2) * h ^ 2 +
    c ^ 3 * (iteratedDeriv 3 f x / 6) * h ^ 3 +
    c ^ 4 * (iteratedDeriv 4 f x / 24) * h ^ 4

private theorem shift_sub_taylorPolyAt_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 5 f x) (c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) - taylorPolyAt f x c h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  refine (NumericalAnalysis.taylor_shift_isBigO hf c).congr_left fun h ↦ ?_
  simp only [taylorPolyAt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_mul, Nat.cast_one]
  ring

private theorem isBigO_sq_of_approx5 {a p : ℝ → ℝ} {m : ℕ} (hm : m ≤ 5)
    (hp : p =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m))
    (hd : (fun h : ℝ ↦ a h - p h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5)) :
    (fun h : ℝ ↦ a h ^ 2 - p h ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (5 + m)) := by
  have ha : a =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) :=
    ((hd.trans (pow_isBigO_pow_of_le hm)).add hp).congr_left fun h ↦ by ring
  have hsum : (fun h : ℝ ↦ a h + p h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) := ha.add hp
  have hprod : (fun h : ℝ ↦ (a h - p h) * (a h + p h)) =O[𝓝 (0 : ℝ)]
      (fun h : ℝ ↦ h ^ (5 + m)) := by
    refine (hd.mul hsum).trans (Asymptotics.isBigO_of_le _ fun h ↦ ?_)
    simp only [Real.norm_eq_abs, pow_add]; exact le_rfl
  exact hprod.congr_left fun h ↦ by ring

private noncomputable def wenoJS_c4 (j : Fin 3) : ℝ :=
  match j with | 0 => -(2 / 3 : ℝ) | 1 => 1 / 3 | 2 => -(2 / 3 : ℝ)

private noncomputable def weno5JSNegLead (f : ℝ → ℝ) (x : ℝ) (k : Fin 3) (h : ℝ) : ℝ :=
  deriv f x ^ 2 * h ^ 2 - 2 * deriv f x * iteratedDeriv 2 f x * h ^ 3 +
    (iteratedDeriv 2 f x ^ 2 + deriv f x * iteratedDeriv 3 f x +
      (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
      wenoJS_c4 k * deriv f x * iteratedDeriv 3 f x) * h ^ 4

private theorem weno5JSBeta_shifted_taylor5 {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 5 f x) (k : Fin 3) :
    (fun h : ℝ ↦
        NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f (x - h) h) -
          weno5JSNegLead f x k h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  have h5 := shift_sub_taylorPolyAt_isBigO hf
  have hpow5 := pow_isBigO_pow_of_le (m := 5) (n := 5) le_rfl
  have hpow6 := pow_isBigO_pow_of_le (m := 5) (n := 6) (by decide)
  have hpow7 := pow_isBigO_pow_of_le (m := 5) (n := 7) (by decide)
  have hpow8 := pow_isBigO_pow_of_le (m := 5) (n := 8) (by decide)
  have poly_err5 : ∀ (g : ℝ → ℝ) (q5 q6 q7 q8 : ℝ),
      (∀ h, g h = q5 * h ^ 5 + q6 * h ^ 6 + q7 * h ^ 7 + q8 * h ^ 8) →
      g =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) := fun g q5 q6 q7 q8 hg ↦
    ((((hpow5.const_mul_left q5).add (hpow6.const_mul_left q6)).add
      (hpow7.const_mul_left q7)).add (hpow8.const_mul_left q8)).congr_left
      fun h ↦ by rw [hg h]
  have d2_err : ∀ (s₀ s₁ s₂ : ℝ),
      let d2 := fun h : ℝ ↦ f (x + s₀ * h) - 2 * f (x + s₁ * h) + f (x + s₂ * h)
      let p2 := fun h : ℝ ↦ taylorPolyAt f x s₀ h - 2 * taylorPolyAt f x s₁ h +
        taylorPolyAt f x s₂ h
      s₀ - 2 * s₁ + s₂ = 0 → s₀ ^ 2 - 2 * s₁ ^ 2 + s₂ ^ 2 = 2 →
      p2 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) ∧
      (fun h : ℝ ↦ d2 h ^ 2 - p2 h ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
    intro s₀ s₁ s₂ d2 p2 hlin hquad
    have herr : (fun h : ℝ ↦ d2 h - p2 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) :=
      (((h5 s₀).add ((h5 s₁).const_mul_left (-2 : ℝ))).add (h5 s₂)).congr_left fun h ↦ by
        simp only [d2, p2]; ring
    have hp : p2 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
      set c₂ := iteratedDeriv 2 f x
      set c₃ := (s₀ ^ 3 - 2 * s₁ ^ 3 + s₂ ^ 3) * (iteratedDeriv 3 f x / 6)
      set c₄ := (s₀ ^ 4 - 2 * s₁ ^ 4 + s₂ ^ 4) * (iteratedDeriv 4 f x / 24)
      refine (poly_pow_two_isBigO c₂ c₃ c₄ 0).congr_left fun h ↦ ?_
      simp only [p2, taylorPolyAt, c₂, c₃, c₄, zero_mul, add_zero]
      have e1 : (s₀ - 2 * s₁ + s₂) * deriv f x * h = 0 := by rw [hlin]; ring
      have e2 : (s₀ ^ 2 - 2 * s₁ ^ 2 + s₂ ^ 2) * (iteratedDeriv 2 f x / 2) * h ^ 2 =
          iteratedDeriv 2 f x * h ^ 2 := by rw [hquad]; ring
      linarith [e1, e2]
    exact ⟨hp, (isBigO_sq_of_approx5 (by decide) hp herr).trans
      (pow_isBigO_pow_of_le (by decide))⟩
  have d1_err : ∀ (a₀ a₁ a₂ s₀ s₁ s₂ : ℝ),
      let d1 := fun h : ℝ ↦ a₀ * f (x + s₀ * h) + a₁ * f (x + s₁ * h) + a₂ * f (x + s₂ * h)
      let p1 := fun h : ℝ ↦ a₀ * taylorPolyAt f x s₀ h + a₁ * taylorPolyAt f x s₁ h +
        a₂ * taylorPolyAt f x s₂ h
      a₀ + a₁ + a₂ = 0 → a₀ * s₀ + a₁ * s₁ + a₂ * s₂ = 2 →
      p1 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 1) ∧
      (fun h : ℝ ↦ d1 h ^ 2 - p1 h ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
    intro a₀ a₁ a₂ s₀ s₁ s₂ d1 p1 ha0 ha1
    have herr : (fun h : ℝ ↦ d1 h - p1 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) :=
      ((((h5 s₀).const_mul_left a₀).add ((h5 s₁).const_mul_left a₁)).add
        ((h5 s₂).const_mul_left a₂)).congr_left fun h ↦ by simp only [d1, p1]; ring
    have hp : p1 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 1) := by
      set c₁ := 2 * deriv f x
      set c₂ := (a₀ * s₀ ^ 2 + a₁ * s₁ ^ 2 + a₂ * s₂ ^ 2) * (iteratedDeriv 2 f x / 2)
      set c₃ := (a₀ * s₀ ^ 3 + a₁ * s₁ ^ 3 + a₂ * s₂ ^ 3) * (iteratedDeriv 3 f x / 6)
      set c₄ := (a₀ * s₀ ^ 4 + a₁ * s₁ ^ 4 + a₂ * s₂ ^ 4) * (iteratedDeriv 4 f x / 24)
      have h1 := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 1) (𝓝 0)).const_mul_left c₁
      have h2 := (pow_isBigO_pow_of_le (m := 1) (n := 2) (by decide)).const_mul_left c₂
      have h3 := (pow_isBigO_pow_of_le (m := 1) (n := 3) (by decide)).const_mul_left c₃
      have h4 := (pow_isBigO_pow_of_le (m := 1) (n := 4) (by decide)).const_mul_left c₄
      refine (((h1.add h2).add h3).add h4).congr_left fun h ↦ ?_
      simp only [p1, taylorPolyAt, c₁, c₂, c₃, c₄, pow_one]
      have e0 : (a₀ + a₁ + a₂) * f x = 0 := by rw [ha0]; ring
      have e1 : (a₀ * s₀ + a₁ * s₁ + a₂ * s₂) * deriv f x * h = 2 * deriv f x * h := by
        rw [ha1]
      linarith [e0, e1]
    exact ⟨hp, (isBigO_sq_of_approx5 (by decide) hp herr).trans
      (pow_isBigO_pow_of_le (by decide))⟩
  fin_cases k
  · obtain ⟨_, hsq2⟩ := d2_err (-3) (-2) (-1) (by norm_num) (by norm_num)
    obtain ⟨_, hsq1⟩ := d1_err 1 (-4) 3 (-3) (-2) (-1) (by norm_num) (by norm_num)
    have hcomb := (hsq2.const_mul_left (13 / 12 : ℝ)).add (hsq1.const_mul_left (1 / 4 : ℝ))
    set p2 := fun h : ℝ ↦ taylorPolyAt f x (-3) h - 2 * taylorPolyAt f x (-2) h +
      taylorPolyAt f x (-1) h
    set p1 := fun h : ℝ ↦ taylorPolyAt f x (-3) h - 4 * taylorPolyAt f x (-2) h +
      3 * taylorPolyAt f x (-1) h
    set q5 := ((5 : ℝ) * deriv f x * iteratedDeriv 4 f x -
      28 * iteratedDeriv 2 f x * iteratedDeriv 3 f x) / 6
    set q6 := (265 * iteratedDeriv 2 f x * iteratedDeriv 4 f x +
      314 * iteratedDeriv 3 f x ^ 2) / 72
    set q7 := -(80 / 9 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 4 f x
    set q8 := (8425 / 1728 : ℝ) * iteratedDeriv 4 f x ^ 2
    have hp_poly : (fun h : ℝ ↦ ((13 / 12 : ℝ) * p2 h ^ 2 + (1 / 4 : ℝ) * p1 h ^ 2) -
        weno5JSNegLead f x 0 h) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) :=
      poly_err5 _ q5 q6 q7 q8 fun h ↦ by
        simp only [p2, p1, taylorPolyAt, weno5JSNegLead, wenoJS_c4, q5, q6, q7, q8]; ring
    refine (hcomb.add hp_poly).congr_left fun h ↦ ?_
    simp only [Fin.zero_eta, NumericalAnalysis.weno5JSBeta_zero,
      NumericalAnalysis.weno5Stencil_zero, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two,
      show x + (-3 : ℝ) * h = x - h - 2 * h by ring,
      show x + (-2 : ℝ) * h = x - h - h by ring,
      show x + (-1 : ℝ) * h = x - h by ring]; ring
  · obtain ⟨_, hsq2⟩ := d2_err (-2) (-1) 0 (by norm_num) (by norm_num)
    obtain ⟨_, hsq1⟩ := d1_err (-1) 0 1 (-2) (-1) 0 (by norm_num) (by norm_num)
    have hcomb := (hsq2.const_mul_left (13 / 12 : ℝ)).add (hsq1.const_mul_left (1 / 4 : ℝ))
    set p2 := fun h : ℝ ↦ taylorPolyAt f x (-2) h - 2 * taylorPolyAt f x (-1) h +
      taylorPolyAt f x 0 h
    set p1 := fun h : ℝ ↦ -taylorPolyAt f x (-2) h + taylorPolyAt f x 0 h
    set q5 := -(4 * deriv f x * iteratedDeriv 4 f x +
      21 * iteratedDeriv 2 f x * iteratedDeriv 3 f x) / 6
    set q6 := (139 * iteratedDeriv 2 f x * iteratedDeriv 4 f x +
      110 * iteratedDeriv 3 f x ^ 2) / 72
    set q7 := -(41 / 24 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 4 f x
    set q8 := (829 / 1728 : ℝ) * iteratedDeriv 4 f x ^ 2
    have hp_poly : (fun h : ℝ ↦ ((13 / 12 : ℝ) * p2 h ^ 2 + (1 / 4 : ℝ) * p1 h ^ 2) -
        weno5JSNegLead f x 1 h) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) :=
      poly_err5 _ q5 q6 q7 q8 fun h ↦ by
        simp only [p2, p1, taylorPolyAt, weno5JSNegLead, wenoJS_c4, q5, q6, q7, q8]; ring
    refine (hcomb.add hp_poly).congr_left fun h ↦ ?_
    simp only [Fin.mk_one, NumericalAnalysis.weno5JSBeta_one, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three,
      show x + (-2 : ℝ) * h = x - h - h by ring,
      show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x - h + h by ring]; ring
  · obtain ⟨_, hsq2⟩ := d2_err (-1) 0 1 (by norm_num) (by norm_num)
    obtain ⟨_, hsq1⟩ := d1_err (-3) 4 (-1) (-1) 0 1 (by norm_num) (by norm_num)
    have hcomb := (hsq2.const_mul_left (13 / 12 : ℝ)).add (hsq1.const_mul_left (1 / 4 : ℝ))
    set p2 := fun h : ℝ ↦ taylorPolyAt f x (-1) h - 2 * taylorPolyAt f x 0 h +
      taylorPolyAt f x 1 h
    set p1 := fun h : ℝ ↦ (-3 : ℝ) * taylorPolyAt f x (-1) h + 4 * taylorPolyAt f x 0 h -
      taylorPolyAt f x 1 h
    set q5 := -(deriv f x * iteratedDeriv 4 f x +
      2 * iteratedDeriv 2 f x * iteratedDeriv 3 f x) / 6
    set q6 := (25 * iteratedDeriv 2 f x * iteratedDeriv 4 f x +
      2 * iteratedDeriv 3 f x ^ 2) / 72
    set q7 := -(iteratedDeriv 3 f x * iteratedDeriv 4 f x) / 36
    set q8 := (25 / 1728 : ℝ) * iteratedDeriv 4 f x ^ 2
    have hp_poly : (fun h : ℝ ↦ ((13 / 12 : ℝ) * p2 h ^ 2 + (1 / 4 : ℝ) * p1 h ^ 2) -
        weno5JSNegLead f x 2 h) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) :=
      poly_err5 _ q5 q6 q7 q8 fun h ↦ by
        simp only [p2, p1, taylorPolyAt, weno5JSNegLead, wenoJS_c4, q5, q6, q7, q8]; ring
    refine (hcomb.add hp_poly).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, NumericalAnalysis.weno5JSBeta_two,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three,
      NumericalAnalysis.weno5Stencil_four,
      show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x - h + h by ring,
      show x + (1 : ℝ) * h = x - h + 2 * h by ring]; ring

private theorem ratio_sq_inv_sub_taylor {u : ℝ → ℝ} {a₂ a₃ : ℝ}
    (hu : (fun h : ℝ ↦ u h - (1 + a₂ * h + a₃ * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3)) :
    (fun h : ℝ ↦ u h ^ (-2 : ℤ) - (1 - 2 * a₂ * h + (3 * a₂ ^ 2 - 2 * a₃) * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have hu1 : (fun h : ℝ ↦ u h - 1) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 1) := by
    have h1 := (pow_isBigO_pow_punctured_of_le (m := 1) (n := 1) le_rfl).const_mul_left a₂
    have h2 := (pow_isBigO_pow_punctured_of_le (m := 1) (n := 2) (by decide)).const_mul_left a₃
    have h3 := hu.trans (pow_isBigO_pow_punctured_of_le (m := 1) (n := 3) (by decide))
    exact ((h3.add h1).add h2).congr_left fun h ↦ by simp only [pow_one]; ring
  have h1t : Tendsto (fun h : ℝ ↦ h ^ 1) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 := (continuous_pow 1).tendsto (0 : ℝ)
    rw [zero_pow (by decide : 1 ≠ 0)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hut : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using (hu1.trans_tendsto h1t).add_const 1
  have hhalf : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) < u h := hut (Ioi_mem_nhds (by norm_num))
  have htwo : ∀ᶠ h in 𝓝[≠] (0 : ℝ), u h < 2 := hut (Iio_mem_nhds (by norm_num))
  have hu3 : (fun h : ℝ ↦ (u h - 1) ^ 3) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
    simpa [pow_mul] using hu1.pow 3
  have hu1_2 : (fun h : ℝ ↦ (u h - 1) ^ 2 - (a₂ * h) ^ 2) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
    have ha : (fun h : ℝ ↦ (u h - 1) - a₂ * h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 2) :=
      ((hu.trans (pow_isBigO_pow_punctured_of_le (m := 2) (n := 3) (by decide))).add
        ((pow_isBigO_pow_punctured_of_le (m := 2) (n := 2) le_rfl).const_mul_left
          a₃)).congr_left fun h ↦ by ring
    have hs : (fun h : ℝ ↦ (u h - 1) + a₂ * h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 1) :=
      (hu1.add ((pow_isBigO_pow_punctured_of_le (m := 1) (n := 1) le_rfl).const_mul_left
        a₂)).congr_left fun h ↦ by simp only [pow_one]
    refine ((ha.mul hs).trans (Asymptotics.isBigO_of_le _ fun h ↦ ?_)).congr_left fun h ↦ by ring
    simp only [Real.norm_eq_abs, ← pow_add]; exact le_rfl
  have hpoly : (fun h : ℝ ↦
      (1 - 2 * (u h - 1) + 3 * (u h - 1) ^ 2) -
        (1 - 2 * a₂ * h + (3 * a₂ ^ 2 - 2 * a₃) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
    refine ((hu.const_mul_left (-2 : ℝ)).add (hu1_2.const_mul_left 3)).congr_left fun h ↦ ?_
    ring
  have hinv_poly : (fun h : ℝ ↦ u h ^ (-2 : ℤ) - (1 - 2 * (u h - 1) + 3 * (u h - 1) ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
    obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hu3
    rw [Asymptotics.isBigO_iff]
    refine ⟨28 * M, ?_⟩
    filter_upwards [hM, hhalf, htwo] with h hh hlo hhi
    have hune : u h ≠ 0 := by linarith
    have hid : u h ^ (-2 : ℤ) - (1 - 2 * (u h - 1) + 3 * (u h - 1) ^ 2) =
        -(u h - 1) ^ 3 * (3 * u h + 1) / u h ^ 2 := by
      rw [zpow_neg, zpow_two]
      field_simp [hune]; ring
    rw [hid]
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_pow] at hh ⊢
    have hM_nn : 0 ≤ M * |h| ^ 3 := le_trans (pow_nonneg (abs_nonneg _) 3) hh
    have h31 : |3 * u h + 1| ≤ 7 := by rw [abs_of_pos (by linarith)]; linarith
    have hu2 : (1 / 4 : ℝ) ≤ |u h| ^ 2 := by rw [abs_of_pos (by linarith)]; nlinarith
    calc |u h - 1| ^ 3 * |3 * u h + 1| / |u h| ^ 2
        ≤ (M * |h| ^ 3) * 7 / (1 / 4) := by gcongr
      _ = 28 * M * |h| ^ 3 := by ring
  exact (hinv_poly.add hpoly).congr_left fun h ↦ by ring

private theorem quad_isBigO_one (c₀ c₁ c₂ : ℝ) :
    (fun h : ℝ ↦ c₀ + c₁ * h + c₂ * h ^ 2) =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h0 := (Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[≠] 0)).const_mul_left c₀
  have h1 := ((pow_isBigO_pow_punctured_of_le (m := 0) (n := 1) (by decide)).congr_right
    fun _ ↦ pow_zero _).const_mul_left c₁
  have h2 := ((pow_isBigO_pow_punctured_of_le (m := 0) (n := 2) (by decide)).congr_right
    fun _ ↦ pow_zero _).const_mul_left c₂
  exact ((h0.add h1).add h2).congr_left fun h ↦ by simp only [pow_one, mul_one]

private theorem mul_approx3 {A PA B PB : ℝ → ℝ}
    (hPA : PA =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hPB : PB =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hA : (fun h : ℝ ↦ A h - PA h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3))
    (hB : (fun h : ℝ ↦ B h - PB h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3)) :
    (fun h : ℝ ↦ A h * B h - PA h * PB h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have hB1 : B =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h30 : (fun h : ℝ ↦ h ^ 3) =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa only [pow_zero] using pow_isBigO_pow_punctured_of_le (m := 0) (n := 3) (by decide)
    exact ((hB.trans h30).add hPB).congr_left fun h ↦ by ring
  have t1 : (fun h : ℝ ↦ (A h - PA h) * B h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
    simpa only [mul_one] using hA.mul hB1
  have t2 : (fun h : ℝ ↦ PA h * (B h - PB h)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
    simpa only [one_mul] using hPA.mul hB
  exact (t1.add t2).congr_left fun h ↦ by ring

private theorem scale_powerWeight_by_factor {ε : ℝ} {β : Fin 3 → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hpos : ∀ i : Fin 3, 0 < (ε + β i) / c) (k : Fin 3) :
    NumericalAnalysis.weno5PowerWeight ε 2 β k =
      NumericalAnalysis.weno5LinearWeight k * ((ε + β k) / c) ^ (-2 : ℤ) /
        ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j * ((ε + β j) / c) ^ (-2 : ℤ) := by
  have hden_ne : ∀ i : Fin 3, ε + β i ≠ 0 := fun i hz ↦ by
    have := hpos i; rw [hz, zero_div] at this; exact lt_irrefl 0 this
  have hα : ∀ i : Fin 3,
      NumericalAnalysis.weno5PowerAlpha ε 2 β i =
        c ^ (-2 : ℤ) * (NumericalAnalysis.weno5LinearWeight i * ((ε + β i) / c) ^ (-2 : ℤ)) :=
    fun i ↦ by
      rw [NumericalAnalysis.weno5PowerAlpha_def, zpow_neg, zpow_neg, zpow_two, zpow_two]
      field_simp [hc, hden_ne i]
  rw [NumericalAnalysis.weno5PowerWeight_def]
  simp_rw [hα, ← Finset.mul_sum]
  have hc2 : c ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero (-2) hc
  field_simp [hc2]

private noncomputable def wenoJS_b3 (f : ℝ → ℝ) (x : ℝ) (j : Fin 3) : ℝ :=
  ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
    wenoJS_c4 j * deriv f x * iteratedDeriv 3 f x) / deriv f x ^ 2

private noncomputable def wenoJS_a3 (f : ℝ → ℝ) (x : ℝ) (j : Fin 3) : ℝ :=
  (iteratedDeriv 2 f x ^ 2 + deriv f x * iteratedDeriv 3 f x +
    (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
    wenoJS_c4 j * deriv f x * iteratedDeriv 3 f x) / deriv f x ^ 2

private theorem huPos_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) (hf' : deriv f x ≠ 0)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) (j : Fin 3) :
    (fun h : ℝ ↦ (ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f x h)) /
        (deriv f x ^ 2 * h ^ 2) - (1 + 0 * h + wenoJS_b3 f x j * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have hc : 0 < deriv f x ^ 2 := sq_pos_of_ne_zero hf'
  have h65 : (fun h : ℝ ↦ h ^ 6) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5) :=
    pow_isBigO_pow_punctured_of_le (by decide)
  have hnum : (fun h : ℝ ↦
      (ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f x h)) -
        (deriv f x ^ 2 * h ^ 2 +
          ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
            wenoJS_c4 j * deriv f x * iteratedDeriv 3 f x) * h ^ 4))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5) := by
    fin_cases j
    · have ht := (weno5JSBeta_taylor_zero_isBigO hf).mono
        (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
      set c5 := -(13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x +
        (1 / 2 : ℝ) * deriv f x * iteratedDeriv 4 f x
      refine ((hε.add (ht.trans h65)).add ((pow_isBigO_pow_punctured_of_le (m := 5) (n := 5)
        le_rfl).const_mul_left c5)).congr_left fun h ↦ ?_
      simp only [Fin.zero_eta, wenoJS_c4, c5]; ring
    · have ht := (weno5JSBeta_taylor_one_isBigO hf).mono
        (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
      refine (hε.add (ht.trans h65)).congr_left fun h ↦ ?_
      simp only [Fin.mk_one, wenoJS_c4]; ring
    · have ht := (weno5JSBeta_taylor_two_isBigO hf).mono
        (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
      set c5 := (13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x -
        (1 / 2 : ℝ) * deriv f x * iteratedDeriv 4 f x
      refine ((hε.add (ht.trans h65)).add ((pow_isBigO_pow_punctured_of_le (m := 5) (n := 5)
        le_rfl).const_mul_left c5)).congr_left fun h ↦ ?_
      simp only [Fin.reduceFinMk, wenoJS_c4, c5]; ring
  rw [Asymptotics.isBigO_iff] at hnum ⊢
  obtain ⟨M, hM⟩ := hnum
  refine ⟨M / deriv f x ^ 2, ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne
  have heq : (ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f x h)) /
        (deriv f x ^ 2 * h ^ 2) - (1 + 0 * h + wenoJS_b3 f x j * h ^ 2) =
      ((ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f x h)) -
        (deriv f x ^ 2 * h ^ 2 +
          ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
            wenoJS_c4 j * deriv f x * iteratedDeriv 3 f x) * h ^ 4)) /
        (deriv f x ^ 2 * h ^ 2) := by
    simp only [wenoJS_b3]; field_simp [hf', hne']; ring
  rw [heq]
  simp only [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (mul_pos hc (sq_pos_of_ne_zero hne'))] at hh ⊢
  have h53 : |h| ^ 5 = |h| ^ 2 * |h| ^ 3 := by ring
  calc |ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f x h) -
          (deriv f x ^ 2 * h ^ 2 +
            (13 / 12 * iteratedDeriv 2 f x ^ 2 +
              wenoJS_c4 j * deriv f x * iteratedDeriv 3 f x) * h ^ 4)| /
        (deriv f x ^ 2 * h ^ 2)
      ≤ M * |h| ^ 5 / (deriv f x ^ 2 * h ^ 2) :=
        div_le_div_of_nonneg_right hh (mul_pos hc (sq_pos_of_ne_zero hne')).le
    _ = M / deriv f x ^ 2 * |h| ^ 3 := by rw [h53, ← sq_abs h]; field_simp [hf', hne']

private theorem huNeg_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) (hf' : deriv f x ≠ 0)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) (j : Fin 3) :
    (fun h : ℝ ↦ (ε h +
          NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h)) /
        (deriv f x ^ 2 * h ^ 2) -
        (1 + (-2 * iteratedDeriv 2 f x / deriv f x) * h + wenoJS_a3 f x j * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have hc : 0 < deriv f x ^ 2 := sq_pos_of_ne_zero hf'
  have hnum := hε.add ((weno5JSBeta_shifted_taylor5 (hf.of_le (by norm_cast)) j).mono
    (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ))))
  rw [Asymptotics.isBigO_iff] at hnum ⊢
  obtain ⟨M, hM⟩ := hnum
  refine ⟨M / deriv f x ^ 2, ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne
  have heq : (ε h +
          NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h)) /
        (deriv f x ^ 2 * h ^ 2) -
        (1 + (-2 * iteratedDeriv 2 f x / deriv f x) * h + wenoJS_a3 f x j * h ^ 2) =
      (ε h + (NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h) -
        weno5JSNegLead f x j h)) / (deriv f x ^ 2 * h ^ 2) := by
    simp only [wenoJS_a3, weno5JSNegLead]; field_simp [hf', hne']; ring
  rw [heq]
  simp only [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (mul_pos hc (sq_pos_of_ne_zero hne'))] at hh ⊢
  have h53 : |h| ^ 5 = |h| ^ 2 * |h| ^ 3 := by ring
  calc |ε h + (NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h) -
          weno5JSNegLead f x j h)| / (deriv f x ^ 2 * h ^ 2)
      ≤ M * |h| ^ 5 / (deriv f x ^ 2 * h ^ 2) :=
        div_le_div_of_nonneg_right hh (mul_pos hc (sq_pos_of_ne_zero hne')).le
    _ = M / deriv f x ^ 2 * |h| ^ 3 := by rw [h53, ← sq_abs h]; field_simp [hf', hne']

/-- **Regularity Cancellation of WENO-JS Weights**: when `f` is `C^6` at `x`, `f'(x) ≠ 0`, and
`ε(h) = O(h^5)`, the shifted weight difference satisfies
`ω_k^{JS}(x) - ω_k^{JS}(x - h) = O(h^3)` along `𝓝[≠] 0`. -/
theorem wenoJSWeight_noncrit_diff_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hf' : deriv f x ≠ 0) {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) (k : Fin 3) :
    (fun h : ℝ ↦
        wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) k -
          wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h) k)
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have hc : 0 < deriv f x ^ 2 := sq_pos_of_ne_zero hf'
  set a₂ : ℝ := -2 * iteratedDeriv 2 f x / deriv f x
  set a₃ : Fin 3 → ℝ := wenoJS_a3 f x
  set b₃ : Fin 3 → ℝ := wenoJS_b3 f x
  have huPos := fun j ↦ huPos_isBigO hf hf' hε j
  have huNeg := fun j ↦ huNeg_isBigO hf hf' hε j
  have hinvPos := fun j ↦ ratio_sq_inv_sub_taylor (huPos j)
  have hinvNeg := fun j ↦ ratio_sq_inv_sub_taylor (huNeg j)
  set SPos : ℝ → ℝ := fun h ↦ ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j *
    ((ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f x h)) /
      (deriv f x ^ 2 * h ^ 2)) ^ (-2 : ℤ)
  set SNeg : ℝ → ℝ := fun h ↦ ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j *
    ((ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h)) /
      (deriv f x ^ 2 * h ^ 2)) ^ (-2 : ℤ)
  set c2_const : ℝ := 3 * a₂ ^ 2 - 2 * (iteratedDeriv 2 f x ^ 2 +
    deriv f x * iteratedDeriv 3 f x) / deriv f x ^ 2
  set Bsum : ℝ := ∑ j : Fin 3, NumericalAnalysis.weno5LinearWeight j * b₃ j
  have hS_pos : (fun h : ℝ ↦ SPos h - (1 + (-2 * Bsum) * h ^ 2)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
    by
      have ht := fun j ↦ (hinvPos j).const_mul_left (NumericalAnalysis.weno5LinearWeight j)
      refine (((ht 0).add (ht 1)).add (ht 2)).congr_left fun h ↦ ?_
      simp only [SPos, Bsum, Fin.sum_univ_three]
      have hd1 : NumericalAnalysis.weno5LinearWeight 0 + NumericalAnalysis.weno5LinearWeight 1 +
          NumericalAnalysis.weno5LinearWeight 2 = 1 := by
        rw [← Fin.sum_univ_three, NumericalAnalysis.sum_weno5LinearWeight_eq_one]
      linarith [hd1]
  have hS_neg : (fun h : ℝ ↦ SNeg h - (1 - 2 * a₂ * h + (c2_const - 2 * Bsum) * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
    have ht := fun j ↦ (hinvNeg j).const_mul_left (NumericalAnalysis.weno5LinearWeight j)
    refine (((ht 0).add (ht 1)).add (ht 2)).congr_left fun h ↦ ?_
    simp only [SNeg, Fin.sum_univ_three]
    have hd1 : NumericalAnalysis.weno5LinearWeight 0 + NumericalAnalysis.weno5LinearWeight 1 +
        NumericalAnalysis.weno5LinearWeight 2 = 1 := by
      rw [← Fin.sum_univ_three, NumericalAnalysis.sum_weno5LinearWeight_eq_one]
    have hid : 1 - 2 * a₂ * h + (c2_const - 2 * Bsum) * h ^ 2 =
        (NumericalAnalysis.weno5LinearWeight 0 + NumericalAnalysis.weno5LinearWeight 1 +
          NumericalAnalysis.weno5LinearWeight 2) *
          (1 - 2 * a₂ * h + (3 * a₂ ^ 2 - 2 * (iteratedDeriv 2 f x ^ 2 +
            deriv f x * iteratedDeriv 3 f x) / deriv f x ^ 2) * h ^ 2) -
          2 * (NumericalAnalysis.weno5LinearWeight 0 * b₃ 0 +
            NumericalAnalysis.weno5LinearWeight 1 * b₃ 1 +
            NumericalAnalysis.weno5LinearWeight 2 * b₃ 2) * h ^ 2 := by
      rw [hd1, one_mul]; simp only [Bsum, c2_const, Fin.sum_univ_three]; ring
    rw [hid]
    simp only [a₂, b₃, wenoJS_a3, wenoJS_b3]; ring
  have hpow3_0 : Tendsto (fun h : ℝ ↦ h ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using
      ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hwPos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ j : Fin 3,
      wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) j =
        NumericalAnalysis.weno5LinearWeight j *
          ((ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f x h)) /
            (deriv f x ^ 2 * h ^ 2)) ^ (-2 : ℤ) / SPos h := by
    have ht1 : ∀ j : Fin 3, Tendsto (fun h : ℝ ↦
        (ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f x h)) /
          (deriv f x ^ 2 * h ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := fun j ↦ by
      have h1 : Tendsto (fun h : ℝ ↦ (1 + 0 * h + b₃ j * h ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        have hcont : Continuous (fun h : ℝ ↦ (1 : ℝ) + 0 * h + b₃ j * h ^ 2) := by continuity
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hadd := ((huPos j).trans_tendsto hpow3_0).add h1
      rw [zero_add] at hadd
      exact hadd.congr fun h ↦ by simp only [b₃]; ring
    have h0 := ht1 0 (Ioi_mem_nhds zero_lt_one)
    have h1 := ht1 1 (Ioi_mem_nhds zero_lt_one)
    have h2 := ht1 2 (Ioi_mem_nhds zero_lt_one)
    filter_upwards [h0, h1, h2, self_mem_nhdsWithin] with h hh0 hh1 hh2 hne j
    have hne' : h ≠ 0 := hne
    have hcm_ne : deriv f x ^ 2 * h ^ 2 ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero 2 hne')
    have hall : ∀ i : Fin 3, 0 < (ε h + NumericalAnalysis.weno5JSBeta i
        (NumericalAnalysis.weno5Stencil f x h)) / (deriv f x ^ 2 * h ^ 2) := fun i ↦ by
      fin_cases i <;> assumption
    rw [wenoJSWeight_def]
    exact scale_powerWeight_by_factor hcm_ne hall j
  have hwNeg : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ j : Fin 3,
      wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h) j =
        NumericalAnalysis.weno5LinearWeight j *
          ((ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h)) /
            (deriv f x ^ 2 * h ^ 2)) ^ (-2 : ℤ) / SNeg h := by
    have ht1 : ∀ j : Fin 3, Tendsto (fun h : ℝ ↦
        (ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h)) /
          (deriv f x ^ 2 * h ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := fun j ↦ by
      have h1 : Tendsto (fun h : ℝ ↦ (1 + a₂ * h + a₃ j * h ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        have hcont : Continuous (fun h : ℝ ↦ (1 : ℝ) + a₂ * h + a₃ j * h ^ 2) := by continuity
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hadd := ((huNeg j).trans_tendsto hpow3_0).add h1
      rw [zero_add] at hadd
      exact hadd.congr fun h ↦ by simp only [a₂, a₃]; ring
    have h0 := ht1 0 (Ioi_mem_nhds zero_lt_one)
    have h1 := ht1 1 (Ioi_mem_nhds zero_lt_one)
    have h2 := ht1 2 (Ioi_mem_nhds zero_lt_one)
    filter_upwards [h0, h1, h2, self_mem_nhdsWithin] with h hh0 hh1 hh2 hne j
    have hne' : h ≠ 0 := hne
    have hcm_ne : deriv f x ^ 2 * h ^ 2 ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero 2 hne')
    have hall : ∀ i : Fin 3, 0 < (ε h + NumericalAnalysis.weno5JSBeta i
        (NumericalAnalysis.weno5Stencil f (x - h) h)) / (deriv f x ^ 2 * h ^ 2) := fun i ↦ by
      fin_cases i <;> assumption
    rw [wenoJSWeight_def]
    exact scale_powerWeight_by_factor hcm_ne hall j
  set up : ℝ → ℝ := fun h ↦ ((ε h + NumericalAnalysis.weno5JSBeta k
    (NumericalAnalysis.weno5Stencil f x h)) / (deriv f x ^ 2 * h ^ 2)) ^ (-2 : ℤ)
  set un : ℝ → ℝ := fun h ↦ ((ε h + NumericalAnalysis.weno5JSBeta k
    (NumericalAnalysis.weno5Stencil f (x - h) h)) / (deriv f x ^ 2 * h ^ 2)) ^ (-2 : ℤ)
  have hup_poly : (fun h : ℝ ↦ up h - (1 + 0 * h + (-2 * b₃ k) * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
    (hinvPos k).congr_left fun h ↦ by ring
  have hun_poly : (fun h : ℝ ↦ un h - (1 + (-2 * a₂) * h + (c2_const - 2 * b₃ k) * h ^ 2))
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
    (hinvNeg k).congr_left fun h ↦ by
      simp only [un, a₂, c2_const, b₃, wenoJS_a3, wenoJS_b3]; ring
  have hprod1 := mul_approx3 (quad_isBigO_one 1 0 (-2 * b₃ k))
    (quad_isBigO_one 1 (-2 * a₂) (c2_const - 2 * Bsum)) hup_poly
    (hS_neg.congr_left fun h ↦ by ring)
  have hprod2 := mul_approx3 (quad_isBigO_one 1 (-2 * a₂) (c2_const - 2 * b₃ k))
    (quad_isBigO_one 1 0 (-2 * Bsum)) hun_poly
    (hS_pos.congr_left fun h ↦ by ring)
  have hcross : (fun h : ℝ ↦ up h * SNeg h - un h * SPos h) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
    have h3 := pow_isBigO_pow_punctured_of_le (m := 3) (n := 3) le_rfl
    have h4 := pow_isBigO_pow_punctured_of_le (m := 3) (n := 4) (by decide)
    set d3 := (-2 * a₂) * (-2 * b₃ k) - (-2 * a₂) * (-2 * Bsum)
    set d4 := (-2 * b₃ k) * (c2_const - 2 * Bsum) - (c2_const - 2 * b₃ k) * (-2 * Bsum)
    refine (((hprod1.sub hprod2).add (h3.const_mul_left d3)).add
      (h4.const_mul_left d4)).congr_left fun h ↦ ?_
    simp only [d3, d4]; ring
  have hS_tend : Tendsto SPos (𝓝[≠] (0 : ℝ)) (𝓝 1) ∧ Tendsto SNeg (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    refine ⟨?_, ?_⟩
    · have hc0 : Continuous (fun h : ℝ ↦ 1 + (-2 * Bsum) * h ^ 2) := by continuity
      have h1 := ((hS_pos.trans_tendsto hpow3_0).add ((hc0.tendsto 0).mono_left nhdsWithin_le_nhds))
      simpa using h1
    · have hc0 : Continuous (fun h : ℝ ↦ 1 - 2 * a₂ * h + (c2_const - 2 * Bsum) * h ^ 2) := by
        continuity
      have h1 := ((hS_neg.trans_tendsto hpow3_0).add ((hc0.tendsto 0).mono_left nhdsWithin_le_nhds))
      simpa using h1
  have hSP_half : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) < SPos h :=
    hS_tend.1 (Ioi_mem_nhds (by norm_num))
  have hSN_half : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) < SNeg h :=
    hS_tend.2 (Ioi_mem_nhds (by norm_num))
  have hnum := hcross.const_mul_left (NumericalAnalysis.weno5LinearWeight k)
  rw [Asymptotics.isBigO_iff] at hnum ⊢
  obtain ⟨M, hM⟩ := hnum
  refine ⟨4 * M, ?_⟩
  filter_upwards [hM, hwPos, hwNeg, hSP_half, hSN_half] with h hnh hwp hwn hsp hsn
  have hsp_pos : 0 < SPos h := by linarith
  have hsn_pos : 0 < SNeg h := by linarith
  have hprod_pos : (1 / 4 : ℝ) < SPos h * SNeg h := by nlinarith
  have heq : wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) k -
        wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h) k =
      NumericalAnalysis.weno5LinearWeight k * (up h * SNeg h - un h * SPos h) /
        (SPos h * SNeg h) := by
    rw [hwp k, hwn k]
    dsimp only [up, un]
    field_simp [hsp_pos.ne', hsn_pos.ne']
  rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hsp_pos hsn_pos)]
  simp only [Real.norm_eq_abs] at hnh ⊢
  calc |NumericalAnalysis.weno5LinearWeight k * (up h * SNeg h - un h * SPos h)| /
        (SPos h * SNeg h)
      ≤ (M * |h ^ 3|) / (SPos h * SNeg h) :=
        div_le_div_of_nonneg_right hnh (mul_pos hsp_pos hsn_pos).le
    _ ≤ (M * |h ^ 3|) / (1 / 4) :=
        div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hnh) (by norm_num) hprod_pos.le
    _ = 4 * M * |h ^ 3| := by ring

/-- **Fifth-Order Accuracy of WENO-JS Away from Critical Points**: if `f` is `C^6` at `x`,
`f'(x) ≠ 0`, and `ε(h) = O(h^5)`, then the WENO-JS flux difference achieves fifth-order
accuracy `O(h^5)` at `x`. -/
theorem wenoJSRecon_noncrit_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hf' : deriv f x ≠ 0) {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
            (wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon
            (wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  have hc : 0 < deriv f x ^ 2 := sq_pos_of_ne_zero hf'
  have hε4 : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 4) :=
    hε.trans (pow_isBigO_pow_punctured_of_le (by decide))
  have hpos := wenoJSWeight_noncrit_isBigO hf hf' hε4
  have hdiff : ∀ k : Fin 3, (fun h : ℝ ↦
      wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) k -
        wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h) k)
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
    fun k ↦ wenoJSWeight_noncrit_diff_isBigO hf hf' hε k
  have hneg : ∀ k : Fin 3, (fun h : ℝ ↦
      wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h) k -
        NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 2) := fun k ↦ by
    have h32 : (fun h : ℝ ↦ h ^ 3) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 2) :=
      pow_isBigO_pow_punctured_of_le (by decide)
    exact ((hpos.2 k).sub ((hdiff k).trans h32)).congr_left fun h ↦ by ring
  have hsum_neg : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∑ k : Fin 3, wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h) k = 1 := by
    have hβ_pos : ∀ j : Fin 3, ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        0 < (ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h)) /
          (deriv f x ^ 2 * h ^ 2) := by
      intro j
      have hnum : (fun h : ℝ ↦ (ε h + NumericalAnalysis.weno5JSBeta j
          (NumericalAnalysis.weno5Stencil f (x - h) h)) / (deriv f x ^ 2 * h ^ 2) - 1)
          =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 1) := by
        have hβ5 := (weno5JSBeta_shifted_taylor5 (hf.of_le (by norm_cast)) j).mono
          (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
        have hneg3 : (fun h : ℝ ↦ ε h + (NumericalAnalysis.weno5JSBeta j
            (NumericalAnalysis.weno5Stencil f (x - h) h) - deriv f x ^ 2 * h ^ 2))
            =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
          have h53 : (fun h : ℝ ↦ h ^ 5) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
            pow_isBigO_pow_punctured_of_le (by decide)
          have h33 := pow_isBigO_pow_punctured_of_le (m := 3) (n := 3) le_rfl
          have h43 := pow_isBigO_pow_punctured_of_le (m := 3) (n := 4) (by decide)
          set c3 := -2 * deriv f x * iteratedDeriv 2 f x
          set c4 := iteratedDeriv 2 f x ^ 2 + deriv f x * iteratedDeriv 3 f x +
            (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
            wenoJS_c4 j * deriv f x * iteratedDeriv 3 f x
          refine (((hε.trans h53).add (hβ5.trans h53)).add
            ((h33.const_mul_left c3).add (h43.const_mul_left c4))).congr_left fun h ↦ ?_
          simp only [weno5JSNegLead, c3, c4]; ring
        rw [Asymptotics.isBigO_iff] at hneg3 ⊢
        obtain ⟨M, hM⟩ := hneg3
        refine ⟨M / deriv f x ^ 2, ?_⟩
        filter_upwards [hM, self_mem_nhdsWithin] with h hh hne
        have hne' : h ≠ 0 := hne
        have heq : (ε h + NumericalAnalysis.weno5JSBeta j
              (NumericalAnalysis.weno5Stencil f (x - h) h)) / (deriv f x ^ 2 * h ^ 2) - 1 =
            (ε h + (NumericalAnalysis.weno5JSBeta j
              (NumericalAnalysis.weno5Stencil f (x - h) h) - deriv f x ^ 2 * h ^ 2)) /
              (deriv f x ^ 2 * h ^ 2) := by field_simp [hf', hne']; ring
        rw [heq]
        simp only [Real.norm_eq_abs, abs_div, abs_pow, pow_one,
          abs_of_pos (mul_pos hc (sq_pos_of_ne_zero hne'))] at hh ⊢
        have h32 : |h| ^ 3 = |h| ^ 2 * |h| := by ring
        calc |ε h + (NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h) -
                deriv f x ^ 2 * h ^ 2)| / (deriv f x ^ 2 * h ^ 2)
            ≤ M * |h| ^ 3 / (deriv f x ^ 2 * h ^ 2) :=
              div_le_div_of_nonneg_right hh (mul_pos hc (sq_pos_of_ne_zero hne')).le
          _ = M / deriv f x ^ 2 * |h| := by rw [h32, ← sq_abs h]; field_simp [hf', hne']
      have h0 : Tendsto (fun h : ℝ ↦ h ^ 1) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_pow 1).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun h : ℝ ↦ (ε h + NumericalAnalysis.weno5JSBeta j
          (NumericalAnalysis.weno5Stencil f (x - h) h)) / (deriv f x ^ 2 * h ^ 2))
          (𝓝[≠] (0 : ℝ)) (𝓝 1) := by simpa using (hnum.trans_tendsto h0).add_const 1
      exact h1 (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hβ_pos 0, hβ_pos 1, hβ_pos 2, self_mem_nhdsWithin] with h h0 h1 h2 hne
    have hne' : h ≠ 0 := hne
    have hden_pos : ∀ j : Fin 3,
        0 < ε h + NumericalAnalysis.weno5JSBeta j (NumericalAnalysis.weno5Stencil f (x - h) h) :=
      fun j ↦ by
        have hdiv : 0 < (ε h + NumericalAnalysis.weno5JSBeta j
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / (deriv f x ^ 2 * h ^ 2) := by
          fin_cases j <;> assumption
        have hcm : 0 < deriv f x ^ 2 * h ^ 2 := mul_pos hc (sq_pos_of_ne_zero hne')
        exact (div_pos_iff_of_pos_right hcm).mp hdiv
    have hsum_pos : 0 < ∑ j : Fin 3, NumericalAnalysis.weno5PowerAlpha (ε h) 2
        (fun l ↦ NumericalAnalysis.weno5JSBeta l (NumericalAnalysis.weno5Stencil f (x - h) h)) j :=
      Finset.sum_pos (fun j _ ↦ by
        rw [NumericalAnalysis.weno5PowerAlpha_def]
        exact div_pos (NumericalAnalysis.weno5LinearWeight_pos j) (pow_pos (hden_pos j) 2))
        Finset.univ_nonempty
    simp_rw [wenoJSWeight_def, NumericalAnalysis.weno5PowerWeight_def, ← Finset.sum_div]
    exact div_self hsum_pos.ne'
  exact NumericalAnalysis.weno5_sufficient_cond_sq_diff hf hpos.1 hsum_neg hpos.2 hneg hdiff

end WeightAsymptotics

end Papers.arxiv_2209_13087
