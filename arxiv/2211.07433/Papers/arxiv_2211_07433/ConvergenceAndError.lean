module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Treanungkur Mal, "On Some Applications to
   the Newton--Raphson Method", arXiv:2211.07433 (v2), https://arxiv.org/abs/2211.07433.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07433.QuadratureRule

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Global Convergence and Limiting Error Analysis (`arXiv:2211.07433v2`)

Formalizes Sections 4–5 (`newton.tex`, lines 400–790) of Treanungkur Mal, *On Some Applications
to the Newton--Raphson Method* (`arXiv:2211.07433v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Convergence of the remainder and global quadrature convergence** (Theorem 4.1,
   `\label{thm: 4.1}`): showing `R_N → 0` (`tendsto_newtonRemainder`), and proving from
   `∑' n, h_n ^ 3 < ∞` via the local Peano bounds and exact decomposition that `∑ E_n`
   converges to `E_∞ > 0` and `Q_N → ∫_a^b f + E_∞` (`tendsto_newtonQuadrature_of_summable_cube`).
2. **Unconditional convergence and quadratic error rate** (Corollary 4.2): proving the remainder
   bound `|R_N| ≤ (L / 2) * e_N ^ 2` (`abs_newtonRemainder_le`) and eventual tail local-error
   bound `∑' k, E_{N + k} ≤ (2 * M / 21) * h_N ^ 3` (`tsum_tail_newtonLocalError_le`), and
   establishing unconditional convergence of `Q_N` with asymptotic rate
   `|Q_N - (∫_a^b f + E_∞)| ≤ C * e_N ^ 2` (`tendsto_newtonQuadrature_and_rate`).
3. **Initial panel error lower bound** (Proposition 4.3): showing
   `0 < (m / 12) * (f b / f'(b)) ^ 3 ≤ E_0` (`newtonLocalError_zero_ge`).
4. **Explicit limiting error bound and comparison with the one-panel trapezoidal rule**
   (Theorem 5.1, `\label{thm:5.1}`, and Corollary 5.2): under `M * h_0 / (2 * c) < 1`, proving
   the explicit upper bounds on `E_∞` in terms of `h_0` and `ρ = h_0 / (b - a)`
   (`newtonLimitingError_le_of_isLeast`, `newtonLimitingError_le`), and sufficient conditions
   for `E_∞ < E_unif` (`newtonLimitingError_lt_uniformTrapezoidalError_of_isLeast`,
   `newtonLimitingError_lt_uniformTrapezoidalError`).

## Main results

- `Papers.«arxiv-2211.07433».tendsto_newtonRemainder`
- `Papers.«arxiv-2211.07433».tendsto_newtonQuadrature_of_summable_cube`
- `Papers.«arxiv-2211.07433».abs_newtonRemainder_le`
- `Papers.«arxiv-2211.07433».tsum_tail_newtonLocalError_le`
- `Papers.«arxiv-2211.07433».tendsto_newtonQuadrature_and_rate`
- `Papers.«arxiv-2211.07433».newtonLocalError_zero_ge`
- `Papers.«arxiv-2211.07433».newtonLimitingError_le_of_isLeast`,
  `Papers.«arxiv-2211.07433».newtonLimitingError_le`
- `Papers.«arxiv-2211.07433».newtonLimitingError_lt_uniformTrapezoidalError_of_isLeast`,
  `Papers.«arxiv-2211.07433».newtonLimitingError_lt_uniformTrapezoidalError`

## References

- Treanungkur Mal, *On Some Applications to the Newton--Raphson Method*, `arXiv:2211.07433v2`,
  Sections 4–5 (`newton.tex`, lines 400–790).
-/

public section

namespace Papers.arxiv_2211_07433

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

/-! ### 1. Section 4: Global Convergence and Limiting Error -/

section GlobalConvergence

/-- The tail remainder `R_N = ∫ x in a..x_N, f x` vanishes as `N → ∞` (`newton.tex` lines
454–467). -/
theorem tendsto_newtonRemainder {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) :
    Tendsto (newtonRemainder f a b) atTop (𝓝 0) := by
  have hle : ∀ N : ℕ, |newtonRemainder f a b N| ≤ f b * newtonError f a b N := by
    intro N
    have hxN : newtonIter f a b N ∈ Ioc a b := newtonIter_mem_Ioc hf N
    have hbound : ∀ x ∈ Ι a (newtonIter f a b N), ‖f x‖ ≤ f b := by
      intro x hx
      rw [uIoc_of_le hxN.1.le] at hx
      have hx_Icc : x ∈ Icc a b := ⟨hx.1.le, hx.2.trans hxN.2⟩
      have hf_nonneg : 0 ≤ f x := by
        rw [← hf.root_left]
        exact hf.strictMono.monotoneOn (left_mem_Icc.mpr hf.hab.le) hx_Icc hx.1.le
      have hf_le : f x ≤ f b :=
        hf.strictMono.monotoneOn hx_Icc (right_mem_Icc.mpr hf.hab.le) hx_Icc.2
      rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
      exact hf_le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simp only [Real.norm_eq_abs] at hnorm
    rw [← newtonRemainder_def, abs_of_pos (sub_pos.mpr hxN.1), ← newtonError_def] at hnorm
    exact hnorm
  have hlim : Tendsto (fun N ↦ f b * newtonError f a b N) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_newtonError hf)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _) hle hlim

/-- **Theorem 4.1** (`\label{thm: 4.1}`, `newton.tex` lines 405–428): if `∑ h_n ^ 3 < ∞`, then
the local error series `∑ E_n` converges to `newtonLimitingError f a b > 0`, `Q_N` converges to
`∫_a^b f(x) dx + E_∞`, and `Q_N - ∫_a^b f(x) dx` converges to `E_∞`. -/
theorem tendsto_newtonQuadrature_of_summable_cube {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M)
    (hsum : Summable (fun n ↦ newtonDecrement f a b n ^ 3)) :
    Summable (newtonLocalError f a b) ∧
      Tendsto (newtonQuadrature f a b) atTop
        (𝓝 ((∫ x in a..b, f x) + newtonLimitingError f a b)) ∧
      Tendsto (fun N ↦ newtonQuadrature f a b N - ∫ x in a..b, f x) atTop
        (𝓝 (newtonLimitingError f a b)) ∧
      0 < newtonLimitingError f a b := by
  have hsumm_E : Summable (newtonLocalError f a b) :=
    Summable.of_nonneg_of_le (fun n ↦ (newtonLocalError_pos hf n).le)
      (fun n ↦ (newtonLocalError_bounds hf n).2) (hsum.mul_left (M / 12))
  have hpart :
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, newtonLocalError f a b n) atTop
        (𝓝 (newtonLimitingError f a b)) := by
    rw [newtonLimitingError_def]
    exact hsumm_E.hasSum.tendsto_sum_nat
  have hrem : Tendsto (newtonRemainder f a b) atTop (𝓝 0) := tendsto_newtonRemainder hf
  have htend_diff :
      Tendsto (fun N ↦ newtonQuadrature f a b N - ∫ x in a..b, f x) atTop
        (𝓝 (newtonLimitingError f a b)) := by
    have hfun :
        (fun N ↦ newtonQuadrature f a b N - ∫ x in a..b, f x) =
          fun N ↦ (∑ n ∈ Finset.range N, newtonLocalError f a b n) - newtonRemainder f a b N := by
      ext N
      exact newtonQuadrature_sub_integral_eq hf N
    rw [hfun]
    simpa only [sub_zero] using hpart.sub hrem
  have htend_Q :
      Tendsto (newtonQuadrature f a b) atTop
        (𝓝 ((∫ x in a..b, f x) + newtonLimitingError f a b)) := by
    have hfun :
        newtonQuadrature f a b =
          fun N ↦ (∫ x in a..b, f x) + (newtonQuadrature f a b N - ∫ x in a..b, f x) := by
      ext N
      ring
    rw [hfun]
    exact tendsto_const_nhds.add htend_diff
  have hpos_lim : 0 < newtonLimitingError f a b := by
    rw [newtonLimitingError_def]
    exact hsumm_E.tsum_pos (fun n ↦ (newtonLocalError_pos hf n).le) 0 (newtonLocalError_pos hf 0)
  exact ⟨hsumm_E, htend_Q, htend_diff, hpos_lim⟩

/-- Mean-value bound on `[a, b]`: `0 ≤ f x ≤ f'(b) * (x - a)` (`newton.tex` lines 524–535). -/
private lemma zero_le_and_le_derivWithin_right_mul_sub {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) {x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ f x ∧ f x ≤ derivWithin f (Icc a b) b * (x - a) := by
  have hf_nonneg : 0 ≤ f x := by
    rw [← hf.root_left]
    exact hf.strictMono.monotoneOn (left_mem_Icc.mpr hf.hab.le) hx hx.1
  have hdiff : DifferentiableOn ℝ f (Icc a b) := hf.contDiff.differentiableOn (by norm_num)
  have hbound : ∀ y ∈ Icc a b, ‖derivWithin f (Icc a b) y‖ ≤ derivWithin f (Icc a b) b := by
    intro y hy
    have hy_pos : 0 < derivWithin f (Icc a b) y := hf.derivWithin_pos hy
    have hy_le : derivWithin f (Icc a b) y ≤ derivWithin f (Icc a b) b :=
      hf.strictMonoOn_derivWithin.monotoneOn hy (right_mem_Icc.mpr hf.hab.le) hy.2
    rw [Real.norm_eq_abs, abs_of_pos hy_pos]
    exact hy_le
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ (hdiff y hy).hasDerivWithinAt) hbound (left_mem_Icc.mpr hf.hab.le) hx
  rw [hf.root_left, sub_zero, Real.norm_eq_abs, abs_of_nonneg hf_nonneg,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hmvt
  exact ⟨hf_nonneg, hmvt⟩

/-- Upper bound on the tail remainder `|R_N| ≤ (f'(b) / 2) * e_N ^ 2` (`newton.tex` lines
524–545). -/
theorem abs_newtonRemainder_le {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) (N : ℕ) :
    |newtonRemainder f a b N| ≤ (derivWithin f (Icc a b) b / 2) * newtonError f a b N ^ 2 := by
  set L : ℝ := derivWithin f (Icc a b) b
  have hxN : newtonIter f a b N ∈ Ioc a b := newtonIter_mem_Ioc hf N
  have hsub : Icc a (newtonIter f a b N) ⊆ Icc a b := Icc_subset_Icc_right hxN.2
  have hf_int : IntervalIntegrable f volume a (newtonIter f a b N) :=
    (hf.continuousOn.mono hsub).intervalIntegrable_of_Icc hxN.1.le
  have hlin_cont : Continuous (fun x : ℝ ↦ L * (x - a)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hlin_int : IntervalIntegrable (fun x : ℝ ↦ L * (x - a)) volume a (newtonIter f a b N) :=
    hlin_cont.intervalIntegrable a (newtonIter f a b N)
  have hle_abs :
      ∀ x ∈ Icc a (newtonIter f a b N), |f x| ≤ L * (x - a) := by
    intro x hx
    have hfx := zero_le_and_le_derivWithin_right_mul_sub hf (hsub hx)
    rw [abs_of_nonneg hfx.1]
    exact hfx.2
  have hint_mono :
      ∫ x in a..newtonIter f a b N, |f x| ≤ ∫ x in a..newtonIter f a b N, L * (x - a) :=
    intervalIntegral.integral_mono_on hxN.1.le hf_int.abs hlin_int hle_abs
  have hint_eval :
      ∫ x in a..newtonIter f a b N, L * (x - a) = (L / 2) * newtonError f a b N ^ 2 := by
    have hderiv : ∀ x ∈ [[a, newtonIter f a b N]],
        HasDerivAt (fun t : ℝ ↦ (L / 2) * (t - a) ^ 2) (L * (x - a)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id' x).sub_const a
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (1 * (x - a) + (x - a) * 1) x := by
        simpa only [sq] using h1.fun_mul h1
      convert hsq.const_mul (L / 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int, newtonError_def]
    ring
  rw [newtonRemainder_def]
  calc
    |∫ x in a..newtonIter f a b N, f x|
        ≤ ∫ x in a..newtonIter f a b N, |f x| :=
      intervalIntegral.abs_integral_le_integral_abs hxN.1.le
    _ ≤ ∫ x in a..newtonIter f a b N, L * (x - a) := hint_mono
    _ = (L / 2) * newtonError f a b N ^ 2 := hint_eval

/-- Shared deduction of `∑' k, E_{N + k} ≤ (2 * M / 21) * h_N ^ 3` from the corresponding
cubic tail decrement bound `∑' k, h_{N + k} ^ 3 ≤ (8 / 7) * h_N ^ 3`. -/
private lemma tsum_tail_localError_le_of_tail_cube_le {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) {N : ℕ}
    (hsum_tail : Summable (fun k : ℕ ↦ newtonDecrement f a b (N + k) ^ 3))
    (hcube_le :
      ∑' k : ℕ, newtonDecrement f a b (N + k) ^ 3 ≤ (8 / 7 : ℝ) * newtonDecrement f a b N ^ 3) :
    ∑' k : ℕ, newtonLocalError f a b (N + k) ≤ (2 * M / 21) * newtonDecrement f a b N ^ 3 := by
  have hsumm_E_tail : Summable (fun k : ℕ ↦ newtonLocalError f a b (N + k)) :=
    Summable.of_nonneg_of_le (fun k ↦ (newtonLocalError_pos hf (N + k)).le)
      (fun k ↦ (newtonLocalError_bounds hf (N + k)).2) (hsum_tail.mul_left (M / 12))
  have hM_nonneg : 0 ≤ M / 12 := div_nonneg hf.M_pos.le (by norm_num)
  calc
    ∑' k : ℕ, newtonLocalError f a b (N + k)
        ≤ ∑' k : ℕ, (M / 12) * newtonDecrement f a b (N + k) ^ 3 :=
      hsumm_E_tail.tsum_le_tsum (fun k ↦ (newtonLocalError_bounds hf (N + k)).2)
        (hsum_tail.mul_left (M / 12))
    _ = (M / 12) * ∑' k : ℕ, newtonDecrement f a b (N + k) ^ 3 :=
      hsum_tail.tsum_mul_left (M / 12)
    _ ≤ (M / 12) * ((8 / 7 : ℝ) * newtonDecrement f a b N ^ 3) :=
      mul_le_mul_of_nonneg_left hcube_le hM_nonneg
    _ = (2 * M / 21) * newtonDecrement f a b N ^ 3 := by ring

/-- Tail local error bound `∑' k, E_{N + k} ≤ (2 * M / 21) * h_N ^ 3` once
`(M / (2 * minDeriv f a b)) * h_N ≤ 1 / 2` (`newton.tex` lines 551–576). -/
theorem tsum_tail_newtonLocalError_le {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) {N : ℕ}
    (hsmall : (M / (2 * minDeriv f a b)) * newtonDecrement f a b N ≤ 1 / 2) :
    ∑' k : ℕ, newtonLocalError f a b (N + k) ≤ (2 * M / 21) * newtonDecrement f a b N ^ 3 := by
  set A : ℝ := M / (2 * minDeriv f a b)
  have hA : 0 ≤ A := div_nonneg hf.M_pos.le (by linarith [minDeriv_pos hf])
  have h0 : ∀ k : ℕ, 0 ≤ newtonDecrement f a b (N + k) :=
    fun k ↦ (newtonDecrement_pos hf (N + k)).le
  have hquad : ∀ k : ℕ,
      newtonDecrement f a b (N + (k + 1)) ≤ A * newtonDecrement f a b (N + k) ^ 2 := by
    intro k
    simpa only [Nat.add_assoc] using newtonDecrement_succ_le hf (N + k)
  have hAN_one : A * newtonDecrement f a b (N + 0) < 1 := by
    rw [Nat.add_zero]
    exact hsmall.trans_lt (by norm_num)
  have hshift := summable_cube_and_tsum_le_of_small_init h0 hA hquad hAN_one
  rw [Nat.add_zero] at hshift
  have hAN_nonneg : 0 ≤ A * newtonDecrement f a b N := mul_nonneg hA (h0 0)
  have hcube_le_half : (A * newtonDecrement f a b N) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hAN_nonneg hsmall 3
  have hden_pos : (0 : ℝ) < 7 / 8 := by norm_num
  have hden_le : (7 / 8 : ℝ) ≤ 1 - (A * newtonDecrement f a b N) ^ 3 := by linarith
  have hcube_tail :
      ∑' k : ℕ, newtonDecrement f a b (N + k) ^ 3 ≤ (8 / 7 : ℝ) * newtonDecrement f a b N ^ 3 := by
    calc
      ∑' k : ℕ, newtonDecrement f a b (N + k) ^ 3
          ≤ newtonDecrement f a b N ^ 3 / (1 - (A * newtonDecrement f a b N) ^ 3) := hshift.2
      _ ≤ newtonDecrement f a b N ^ 3 / (7 / 8) :=
        div_le_div_of_nonneg_left (pow_nonneg (newtonDecrement_pos hf N).le 3) hden_pos hden_le
      _ = (8 / 7 : ℝ) * newtonDecrement f a b N ^ 3 := by ring
  exact tsum_tail_localError_le_of_tail_cube_le hf hshift.1 hcube_tail

/-- **Corollary 4.2** (`newton.tex` lines 484–504): unconditionally on `C2NewtonClass`,
`∑ h_n ^ 3` and `∑ E_n` converge, `Q_N → ∫_a^b f(x) dx + E_∞`, and there exist `C > 0` and
`N₀ : ℕ` such that `|Q_N - (∫_a^b f(x) dx + E_∞)| ≤ C * e_N ^ 2` for all `N ≥ N₀`. -/
theorem tendsto_newtonQuadrature_and_rate {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) :
    Summable (fun n ↦ newtonDecrement f a b n ^ 3) ∧
      Summable (newtonLocalError f a b) ∧
      Tendsto (newtonQuadrature f a b) atTop
        (𝓝 ((∫ x in a..b, f x) + newtonLimitingError f a b)) ∧
      ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        |newtonQuadrature f a b N - ((∫ x in a..b, f x) + newtonLimitingError f a b)| ≤
          C * newtonError f a b N ^ 2 := by
  set A : ℝ := M / (2 * minDeriv f a b)
  have hA : 0 ≤ A := div_nonneg hf.M_pos.le (by linarith [minDeriv_pos hf])
  obtain ⟨hsum_cube, N₀, hN₀⟩ := exists_tail_cube_sum_le_of_tendsto_zero
    (fun n ↦ (newtonDecrement_pos hf n).le) hA (newtonDecrement_succ_le hf)
    (tendsto_newtonDecrement hf)
  obtain ⟨hsumm_E, htend_Q, -, -⟩ := tendsto_newtonQuadrature_of_summable_cube hf hsum_cube
  set L : ℝ := derivWithin f (Icc a b) b
  set C : ℝ := L / 2 + (2 * M / 21) * (b - a)
  have hL_pos : 0 < L := hf.derivWithin_pos (right_mem_Icc.mpr hf.hab.le)
  have hC_pos : 0 < C := by
    have hM_pos : 0 < M := hf.M_pos
    have hba_pos : 0 < b - a := sub_pos.mpr hf.hab
    positivity
  refine ⟨hsum_cube, hsumm_E, htend_Q, C, hC_pos, N₀, fun N hN ↦ ?_⟩
  have hsum_cube_tail : Summable (fun k : ℕ ↦ newtonDecrement f a b (N + k) ^ 3) := by
    simpa only [add_comm _ N] using (summable_nat_add_iff N).mpr hsum_cube
  have htail_E :
      ∑' k : ℕ, newtonLocalError f a b (N + k) ≤ (2 * M / 21) * newtonDecrement f a b N ^ 3 :=
    tsum_tail_localError_le_of_tail_cube_le hf hsum_cube_tail (hN₀ N hN)
  have hsplit_E :
      (∑ n ∈ Finset.range N, newtonLocalError f a b n) +
          ∑' k : ℕ, newtonLocalError f a b (N + k) =
        newtonLimitingError f a b := by
    rw [newtonLimitingError_def]
    simpa only [add_comm _ N] using hsumm_E.sum_add_tsum_nat_add N
  have hdiff_eq :
      newtonQuadrature f a b N - ((∫ x in a..b, f x) + newtonLimitingError f a b) =
        -(newtonRemainder f a b N + ∑' k : ℕ, newtonLocalError f a b (N + k)) := by
    have hdecomp := newtonQuadrature_sub_integral_eq hf N
    linarith
  have htail_nonneg : 0 ≤ ∑' k : ℕ, newtonLocalError f a b (N + k) :=
    tsum_nonneg fun k ↦ (newtonLocalError_pos hf (N + k)).le
  have hdec_le_err : newtonDecrement f a b N ≤ newtonError f a b N := by
    rw [newtonDecrement_def, newtonError_def]
    linarith [(newtonIter_mem_Ioc hf (N + 1)).1]
  have herr_le_ba : newtonError f a b N ≤ b - a := by
    rw [newtonError_def]
    linarith [(newtonIter_mem_Ioc hf N).2]
  have herr_pos : 0 < newtonError f a b N := newtonError_pos hf N
  have hdec_pos : 0 < newtonDecrement f a b N := newtonDecrement_pos hf N
  have hM21_nonneg : 0 ≤ 2 * M / 21 := by
    have hM_nonneg : 0 ≤ M := hf.M_pos.le
    positivity
  calc
    |newtonQuadrature f a b N - ((∫ x in a..b, f x) + newtonLimitingError f a b)|
        = |newtonRemainder f a b N + ∑' k : ℕ, newtonLocalError f a b (N + k)| := by
      rw [hdiff_eq, abs_neg]
    _ ≤ |newtonRemainder f a b N| + |∑' k : ℕ, newtonLocalError f a b (N + k)| :=
      abs_add_le _ _
    _ = |newtonRemainder f a b N| + ∑' k : ℕ, newtonLocalError f a b (N + k) := by
      rw [abs_of_nonneg htail_nonneg]
    _ ≤ (L / 2) * newtonError f a b N ^ 2 + (2 * M / 21) * newtonDecrement f a b N ^ 3 :=
      add_le_add (abs_newtonRemainder_le hf N) htail_E
    _ ≤ (L / 2) * newtonError f a b N ^ 2 + (2 * M / 21) * newtonError f a b N ^ 3 := by
      gcongr
    _ = (L / 2) * newtonError f a b N ^ 2 +
          ((2 * M / 21) * newtonError f a b N) * newtonError f a b N ^ 2 := by
      ring
    _ ≤ (L / 2) * newtonError f a b N ^ 2 + ((2 * M / 21) * (b - a)) * newtonError f a b N ^ 2 := by
      gcongr
    _ = C * newtonError f a b N ^ 2 := by
      dsimp only [C]
      ring

/-- **Proposition 4.3** (`newton.tex` lines 632–641): the initial Newton interval contributes
a strictly positive cubic error `0 < (m / 12) * (f b / f'(b)) ^ 3 ≤ E_0`. -/
theorem newtonLocalError_zero_ge {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M) :
    (m / 12) * (f b / derivWithin f (Icc a b) b) ^ 3 ≤ newtonLocalError f a b 0 ∧
      0 < (m / 12) * (f b / derivWithin f (Icc a b) b) ^ 3 := by
  have hdec0 : newtonDecrement f a b 0 = f b / derivWithin f (Icc a b) b := by
    rw [newtonDecrement_eq_div, newtonIter_zero]
  have hlow : (m / 12) * (f b / derivWithin f (Icc a b) b) ^ 3 ≤ newtonLocalError f a b 0 := by
    rw [← hdec0]
    exact (newtonLocalError_bounds hf 0).1
  have hm_pos : 0 < m := hf.hm_pos
  have hfb_pos : 0 < f b := hf.pos_of_mem_Ioc ⟨hf.hab, le_rfl⟩
  have hdb_pos : 0 < derivWithin f (Icc a b) b :=
    hf.derivWithin_pos (right_mem_Icc.mpr hf.hab.le)
  exact ⟨hlow, by positivity⟩

end GlobalConvergence

/-! ### 2. Section 5: Error Analysis Under Small Newton Decrement -/

section SmallDecrement

/-- **Theorem 5.1** (`\label{thm:5.1}`, `newton.tex` lines 681–704), parameterized by an
arbitrary attained minimum derivative `c` of `f'` on `[a, b]`: when `M * h_0 / (2 * c) < 1`,
the limiting error `E_∞` satisfies `0 < E_∞` and explicit upper bounds in terms of `h_0` and
`ρ = h_0 / (b - a)`. -/
theorem newtonLimitingError_le_of_isLeast {f : ℝ → ℝ} {a b m M c : ℝ}
    (hf : C2NewtonClass f a b m M)
    (hc : IsLeast (derivWithin f (Icc a b) '' Icc a b) c)
    (hq : M * newtonDecrement f a b 0 / (2 * c) < 1) :
    0 < newtonLimitingError f a b ∧
      newtonLimitingError f a b ≤
        M * newtonDecrement f a b 0 ^ 3 /
          (12 * (1 - (M * newtonDecrement f a b 0 / (2 * c)) ^ 3)) ∧
      newtonLimitingError f a b ≤
        M * (b - a) ^ 3 * initDecrementRatio f a b ^ 3 /
          (12 * (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3)) := by
  have hc_pos : 0 < c := by
    obtain ⟨y, hy, rfl⟩ := hc.1
    exact hf.derivWithin_pos hy
  set A : ℝ := M / (2 * c)
  have hA_nonneg : 0 ≤ A := div_nonneg hf.M_pos.le (by linarith)
  have hAq_eq : A * newtonDecrement f a b 0 = M * newtonDecrement f a b 0 / (2 * c) := by
    dsimp only [A]
    ring
  have hAq_lt : A * newtonDecrement f a b 0 < 1 := by
    rwa [hAq_eq]
  obtain ⟨hsum_cube, htsum_cube⟩ := summable_cube_and_tsum_le_of_small_init
    (fun n ↦ (newtonDecrement_pos hf n).le) hA_nonneg
    (newtonDecrement_succ_le_of_isLeast hf hc) hAq_lt
  obtain ⟨hsumm_E, -, -, hpos_lim⟩ := tendsto_newtonQuadrature_of_summable_cube hf hsum_cube
  have hM12_nonneg : 0 ≤ M / 12 := div_nonneg hf.M_pos.le (by norm_num)
  have hbound_h0 :
      newtonLimitingError f a b ≤
        M * newtonDecrement f a b 0 ^ 3 /
          (12 * (1 - (M * newtonDecrement f a b 0 / (2 * c)) ^ 3)) := by
    rw [newtonLimitingError_def]
    calc
      ∑' n : ℕ, newtonLocalError f a b n
          ≤ ∑' n : ℕ, (M / 12) * newtonDecrement f a b n ^ 3 :=
        hsumm_E.tsum_le_tsum (fun n ↦ (newtonLocalError_bounds hf n).2)
          (hsum_cube.mul_left (M / 12))
      _ = (M / 12) * ∑' n : ℕ, newtonDecrement f a b n ^ 3 :=
        hsum_cube.tsum_mul_left (M / 12)
      _ ≤ (M / 12) *
            (newtonDecrement f a b 0 ^ 3 / (1 - (A * newtonDecrement f a b 0) ^ 3)) :=
        mul_le_mul_of_nonneg_left htsum_cube hM12_nonneg
      _ = M * newtonDecrement f a b 0 ^ 3 /
            (12 * (1 - (M * newtonDecrement f a b 0 / (2 * c)) ^ 3)) := by
        rw [hAq_eq, div_mul_div_comm]
  have hh0_eq : newtonDecrement f a b 0 = (b - a) * initDecrementRatio f a b := by
    rw [initDecrementRatio_def, mul_div_cancel₀ _ (sub_pos.mpr hf.hab).ne']
  have hbound_rho :
      newtonLimitingError f a b ≤
        M * (b - a) ^ 3 * initDecrementRatio f a b ^ 3 /
          (12 * (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3)) := by
    refine hbound_h0.trans_eq ?_
    rw [hh0_eq]
    ring
  exact ⟨hpos_lim, hbound_h0, hbound_rho⟩

/-- **Theorem 5.1** (`\label{thm:5.1}`, `newton.tex` lines 681–704) specialized at
`c = minDeriv f a b`. -/
theorem newtonLimitingError_le {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M)
    (hq : M * newtonDecrement f a b 0 / (2 * minDeriv f a b) < 1) :
    0 < newtonLimitingError f a b ∧
      newtonLimitingError f a b ≤
        M * newtonDecrement f a b 0 ^ 3 /
          (12 * (1 - (M * newtonDecrement f a b 0 / (2 * minDeriv f a b)) ^ 3)) ∧
      newtonLimitingError f a b ≤
        M * (b - a) ^ 3 * initDecrementRatio f a b ^ 3 /
          (12 * (1 - (M * (b - a) * initDecrementRatio f a b / (2 * minDeriv f a b)) ^ 3)) :=
  newtonLimitingError_le_of_isLeast hf (isLeast_minDeriv hf) hq

/-- **Corollary 5.2** (`newton.tex` lines 756–772), parameterized by an attained minimum
derivative `c` of `f'` on `[a, b]`: when `M * h_0 / (2 * c) < 1` and
`(M / m) * (ρ ^ 3 / (1 - (M * (b - a) * ρ / (2 * c)) ^ 3)) < 1`, the limiting Newton
quadrature error is strictly smaller than the uniform one-panel trapezoidal error. -/
theorem newtonLimitingError_lt_uniformTrapezoidalError_of_isLeast
    {f : ℝ → ℝ} {a b m M c : ℝ}
    (hf : C2NewtonClass f a b m M)
    (hc : IsLeast (derivWithin f (Icc a b) '' Icc a b) c)
    (hq : M * newtonDecrement f a b 0 / (2 * c) < 1)
    (hratio : (M / m) * (initDecrementRatio f a b ^ 3 /
      (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3)) < 1) :
    newtonLimitingError f a b < uniformTrapezoidalError f a b := by
  have hlim := (newtonLimitingError_le_of_isLeast hf hc hq).2.2
  have hunif := uniformTrapezoidalError_ge hf
  have hba_pos : 0 < b - a := sub_pos.mpr hf.hab
  have hm_pos : 0 < m := hf.hm_pos
  have hmul :
      M * (initDecrementRatio f a b ^ 3 /
        (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3)) < m := by
    calc
      M * (initDecrementRatio f a b ^ 3 /
            (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3))
          = m * ((M / m) * (initDecrementRatio f a b ^ 3 /
              (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3))) := by
        field_simp [hm_pos.ne']
      _ < m * 1 := mul_lt_mul_of_pos_left hratio hm_pos
      _ = m := mul_one m
  have hstep_pos : 0 < (b - a) ^ 3 / 12 := by positivity
  have hlt :
      M * (b - a) ^ 3 * initDecrementRatio f a b ^ 3 /
          (12 * (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3)) <
        (m / 12) * (b - a) ^ 3 := by
    calc
      M * (b - a) ^ 3 * initDecrementRatio f a b ^ 3 /
            (12 * (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3))
          = ((b - a) ^ 3 / 12) * (M * (initDecrementRatio f a b ^ 3 /
              (1 - (M * (b - a) * initDecrementRatio f a b / (2 * c)) ^ 3))) := by
        rw [div_eq_mul_inv _ (12 * _), mul_inv, div_eq_mul_inv ((b - a) ^ 3) 12,
          div_eq_mul_inv (initDecrementRatio f a b ^ 3)]
        ring
      _ < ((b - a) ^ 3 / 12) * m := mul_lt_mul_of_pos_left hmul hstep_pos
      _ = (m / 12) * (b - a) ^ 3 := by ring
  exact hlim.trans_lt (hlt.trans_le hunif)

/-- **Corollary 5.2** (`newton.tex` lines 756–772) specialized at `c = minDeriv f a b`. -/
theorem newtonLimitingError_lt_uniformTrapezoidalError
    {f : ℝ → ℝ} {a b m M : ℝ}
    (hf : C2NewtonClass f a b m M)
    (hq : M * newtonDecrement f a b 0 / (2 * minDeriv f a b) < 1)
    (hratio : (M / m) * (initDecrementRatio f a b ^ 3 /
      (1 - (M * (b - a) * initDecrementRatio f a b / (2 * minDeriv f a b)) ^ 3)) < 1) :
    newtonLimitingError f a b < uniformTrapezoidalError f a b :=
  newtonLimitingError_lt_uniformTrapezoidalError_of_isLeast hf (isLeast_minDeriv hf) hq hratio

end SmallDecrement

end Papers.arxiv_2211_07433
