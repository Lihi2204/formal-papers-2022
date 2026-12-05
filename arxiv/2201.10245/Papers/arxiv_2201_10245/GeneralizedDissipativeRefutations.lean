/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Wang, Mikael Johansson, "On Uniform
   Boundedness Properties of SGD and its Momentum Variants", arXiv:2201.10245 (v1),
   https://arxiv.org/abs/2201.10245. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10245.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Counterexamples and Non-Vacuity for Section 4 of `arXiv:2201.10245v1`

Standard-Lean-axiom refutations (with all standing and local paper hypotheses intact) of the four
false uniform-boundedness theorems in Section 4 of Xiaoyu Wang and Mikael Johansson, *On Uniform
Boundedness Properties of SGD and its Momentum Variants* (`arXiv:2201.10245v1`), together with
standing-hypothesis non-vacuity witnesses.

## Main results

* `refute_thm_general_sgd_literal`: refutes the literal `\min` bound
  at $n = 1$ ($k = 2$) with $x_0 = x^{\ast} = 0$ and $\sigma = 1$.
* `refute_thm_general_sgd`: refutes both the `\max`-repaired bound
  and any uniform second-moment bound $\sup_n \mathbb{E}[\|x_n - x^{\ast}\|^2] < \infty$.
* `refute_mom_general_const`: refutes uniform boundedness of
  momentum SGD under constant step-sizes satisfying the stated upper bound.
* `refute_mom_general_decaying_poly` (, polynomial bullet): refutes
  uniform boundedness of momentum SGD under $\eta_n = \eta_1 / (n + 1)^q$ ($q = 1/8 \in (0, 1]$).
* `refute_mom_general_bandwidth_all_iter`: refutes the literal
  all-iteration (`∀ n : ℕ`) uniform boundedness claim for stage-wise bandwidth schedules.
* `refute_mom_general_bandwidth_uniform_horizon`: refutes any
  $N$-independent uniform bound over the finite horizon $n \le \sum_{i < N} S_i$ for stage-wise
  bandwidth schedules.
* `nonvacuity_generalized_dissipative_sgd`, `nonvacuity_generalized_dissipative_momentum`:
  standing-hypothesis non-vacuity witnesses on $\Omega = \mathbb{N}, E = \mathbb{R}$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2201_10245

/-! ### Smooth $1$-dissipative objective $f(x) = \sqrt{1 + x^2} - 1$ -/

private def counterObj (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2) - 1
private def counterGrad (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

private lemma abs_counterGrad_le_one (x : ℝ) : |counterGrad x| ≤ 1 := by
  dsimp [counterGrad]
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  have hsq : |x| ^ 2 ≤ (Real.sqrt (1 + x ^ 2)) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [abs_nonneg x]

private lemma isLSmooth_counterObj : IsLSmooth 1 counterObj counterGrad := by
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).congr_deriv (by norm_num : ((2 : ℕ) : ℝ) * x ^ (2 - 1) =
        2 * x)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x :=
      (HasDerivAt.add (hasDerivAt_const x (1 : ℝ)) hpow).congr_deriv (zero_add _)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
        (1 / (2 * Real.sqrt (1 + x ^ 2)) * (2 * x)) x :=
      (Real.hasDerivAt_sqrt (by positivity)).comp x h1
    have hd : HasDerivAt counterObj (counterGrad x) x :=
      (HasDerivAt.sub hsqrt (hasDerivAt_const x (1 : ℝ))).congr_deriv <| by
        dsimp [counterGrad]
        have : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        field_simp; ring
    convert hd.hasFDerivAt using 1
    ext
    simp [innerSL]
  · simp only [one_mul, Real.norm_eq_abs]
    set a := Real.sqrt (1 + x ^ 2); set b := Real.sqrt (1 + y ^ 2)
    have ha1 : 1 ≤ a := by
      have h : Real.sqrt 1 ≤ a := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      rwa [Real.sqrt_one] at h
    have hb1 : 1 ≤ b := by
      have h : Real.sqrt 1 ≤ b := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
      rwa [Real.sqrt_one] at h
    have ha_sq : a ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hident : counterGrad x - counterGrad y =
        (x - y) * ((a * b + 1 - x * y) / (a * b * (a + b))) := by
      change x / a - y / b = (x - y) * ((a * b + 1 - x * y) / (a * b * (a + b)))
      have hnum : (x * b - y * a) * (a + b) = (x - y) * (a * b + 1 - x * y) := by
        linear_combination x * hb_sq - y * ha_sq
      have : a ≠ 0 := by linarith
      have : b ≠ 0 := by linarith
      have : a + b ≠ 0 := by linarith
      field_simp
      linarith
    rw [hident, abs_mul]
    have hab_ge_xy : x * y ≤ a * b := by
      have : (x * y) ^ 2 ≤ (a * b) ^ 2 := by
        rw [mul_pow, mul_pow, ha_sq, hb_sq]; nlinarith [sq_nonneg x, sq_nonneg y]
      nlinarith [mul_pos (by linarith : 0 < a) (by linarith : 0 < b)]
    have ha_le : a - 1 ≤ x ^ 2 / 2 := by
      have : a ^ 2 ≤ (1 + x ^ 2 / 2) ^ 2 := by nlinarith [ha_sq, sq_nonneg (x ^ 2)]
      nlinarith [sq_nonneg x]
    have hnum_le : a * b + 1 - x * y ≤ a * b * (a + b) := by
      have h1 : (a - 1) * (b - 1) ≤ (x ^ 2 / 2) * (b - 1) :=
        mul_le_mul_of_nonneg_right ha_le (by linarith)
      have h2 : a * b * (a + b) - (a * b + 1 - x * y) =
          x ^ 2 * b + y ^ 2 * a + x * y - (a - 1) * (b - 1) := by nlinarith [ha_sq, hb_sq]
      nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    have hfrac_le : |(a * b + 1 - x * y) / (a * b * (a + b))| ≤ 1 := by
      rw [abs_of_pos (div_pos (by linarith) (by positivity)), div_le_one (by positivity)]
      exact hnum_le
    nlinarith [abs_nonneg (x - y)]

private lemma counterObj_standing :
    IsLSmooth 1 counterObj counterGrad ∧ counterGrad 0 = 0 ∧ (∀ y, counterObj 0 ≤ counterObj y) ∧
      IsGeneralizedRDissipative counterGrad 0 1 (1 / 2) 0 1 ∧
      HasTauGrowthGrad counterGrad 0 0 1 ∧ HasTauGrowthGradOutside counterGrad 0 0 1 1 := by
  have hmin : ∀ y, counterObj 0 ≤ counterObj y := fun y ↦ by
    have h1 : Real.sqrt 1 ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
    rw [Real.sqrt_one] at h1
    dsimp [counterObj]
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_one]
    linarith
  have htau : HasTauGrowthGrad counterGrad 0 0 1 := by
    refine ⟨le_rfl, zero_le_one, fun x ↦ ?_⟩
    simp only [sub_zero, mul_zero, Real.rpow_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [abs_counterGrad_le_one x, sq_abs (counterGrad x), abs_nonneg (counterGrad x)]
  refine ⟨isLSmooth_counterObj, by simp [counterGrad], hmin, ?_, htau, htau.toOutside zero_le_one⟩
  refine ⟨zero_le_one, one_lt_two, by norm_num, le_rfl, zero_le_one, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ |x| := by simpa using hx
  have hx_sq : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
  have h1 : (|x| / 2) ^ 2 ≤ (x ^ 2 / Real.sqrt (1 + x ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity),
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 2) (by positivity)]
    nlinarith
  have hnn : 0 ≤ x ^ 2 / Real.sqrt (1 + x ^ 2) := by positivity
  have h2 : |x| / 2 ≤ x ^ 2 / Real.sqrt (1 + x ^ 2) := by nlinarith [abs_nonneg x]
  simp only [counterGrad, sub_zero, Real.rpow_one, Real.norm_eq_abs, RCLike.inner_apply,
    conj_trivial]
  linarith [show x * (x / Real.sqrt (1 + x ^ 2)) = x ^ 2 / Real.sqrt (1 + x ^ 2) by ring]

/-! ### Heavy-tailed probability space on $\Omega = \mathbb{N}$ and stopping-time filtration -/

private def spikeMag (n : ℕ) : ℕ := 8 * (Nat.sqrt n + 1)
private lemma spikeMag_ge_eight (n : ℕ) : 8 ≤ spikeMag n := by dsimp [spikeMag]; omega

private lemma spikeMag_eq_on_block {r k : ℕ} (hk1 : r ^ 2 ≤ k) (hk2 : k < (r + 1) ^ 2) :
    spikeMag k = 8 * (r + 1) := by
  have hsqrt : Nat.sqrt k = r := le_antisymm
    (Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 (by simpa [sq] using hk2)))
    (Nat.le_sqrt.2 (by simpa [sq] using hk1))
  simp [spikeMag, hsqrt]

private def tailProb : ℕ → ℝ
  | 0 => 1
  | n + 1 => tailProb n * ((spikeMag n : ℝ) ^ 2 / ((spikeMag n : ℝ) ^ 2 + 1))

private def atomProb (n : ℕ) : ℝ := tailProb n / ((spikeMag n : ℝ) ^ 2 + 1)

private lemma tailProb_pos (n : ℕ) : 0 < tailProb n := by
  induction n with
  | zero => norm_num [tailProb]
  | succ k ih =>
    have : (0 : ℝ) < (spikeMag k : ℝ) := by exact_mod_cast (by have := spikeMag_ge_eight k; omega)
    dsimp [tailProb]; positivity

private lemma atomProb_pos (n : ℕ) : 0 < atomProb n := by
  have := tailProb_pos n; dsimp [atomProb]; positivity

private lemma atomProb_eq_sub (n : ℕ) : atomProb n = tailProb n - tailProb (n + 1) := by
  dsimp [atomProb, tailProb]
  have : (spikeMag n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma tailProb_antitone : Antitone tailProb :=
  antitone_nat_of_succ_le fun n ↦ by linarith [atomProb_pos n, atomProb_eq_sub n]

private lemma sum_atomProb_range (N : ℕ) : ∑ k ∈ Finset.range N, atomProb k = 1 - tailProb N := by
  induction N with
  | zero => simp [tailProb]
  | succ n ih => rw [Finset.sum_range_succ, ih, atomProb_eq_sub]; ring

private lemma tailProb_block (r : ℕ) :
    tailProb ((r + 1) ^ 2) =
      tailProb (r ^ 2) *
        (((8 * ((r : ℝ) + 1)) ^ 2) / ((8 * ((r : ℝ) + 1)) ^ 2 + 1)) ^ (2 * r + 1) := by
  suffices h : ∀ d ≤ 2 * r + 1, tailProb (r ^ 2 + d) =
      tailProb (r ^ 2) * (((8 * ((r : ℝ) + 1)) ^ 2) / ((8 * ((r : ℝ) + 1)) ^ 2 + 1)) ^ d by
    simpa [show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring] using h (2 * r + 1) le_rfl
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have hm := spikeMag_eq_on_block (r := r) (Nat.le_add_right _ _) (by nlinarith)
    have hcast : (spikeMag (r ^ 2 + d) : ℝ) = 8 * ((r : ℝ) + 1) := by rw [hm]; push_cast; ring
    rw [Nat.add_succ, tailProb, ih (Nat.le_of_succ_le hd), hcast, pow_succ _ d, mul_assoc]

private lemma tailProb_sq_pow_eight_ge (r : ℕ) : 1 / ((r : ℝ) + 1) ≤ (tailProb (r ^ 2)) ^ 8 := by
  induction r with
  | zero => simp [tailProb]
  | succ r ih =>
    rw [tailProb_block, mul_pow]
    set u : ℝ := (8 * ((r : ℝ) + 1)) ^ 2
    have hu_pos : 0 < u := by positivity
    have hbern1 : 1 - (2 * (r : ℝ) + 1) / (u + 1) ≤ (u / (u + 1)) ^ (2 * r + 1) := by
      have hne : u + 1 ≠ 0 := by linarith
      rw [show u / (u + 1) = 1 + (-(1 / (u + 1))) by field_simp; ring]
      have hge : (-2 : ℝ) ≤ -(1 / (u + 1)) := by
        linarith [(div_le_one (by linarith : 0 < u + 1)).2 (by linarith : (1 : ℝ) ≤ u + 1)]
      have hb := one_add_mul_le_pow hge (2 * r + 1); push_cast at hb
      linarith [show 1 + (2 * (r : ℝ) + 1) * -(1 / (u + 1)) =
        1 - (2 * (r : ℝ) + 1) / (u + 1) by ring]
    have hstep1 : 1 - 1 / (32 * ((r : ℝ) + 1)) ≤ (u / (u + 1)) ^ (2 * r + 1) := by
      have : (2 * (r : ℝ) + 1) / (u + 1) ≤ 1 / (32 * ((r : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; dsimp [u]; nlinarith
      linarith
    have h32 : (1 : ℝ) / (32 * ((r : ℝ) + 1)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    have hbern2 : 1 - 1 / (4 * ((r : ℝ) + 1)) ≤ (1 - 1 / (32 * ((r : ℝ) + 1))) ^ 8 := by
      rw [show 1 - 1 / (32 * ((r : ℝ) + 1)) = 1 + -(1 / (32 * ((r : ℝ) + 1))) by ring]
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (32 * ((r : ℝ) + 1)))) 8
      have : 1 + (8 : ℕ) * -(1 / (32 * ((r : ℝ) + 1))) = 1 - 1 / (4 * ((r : ℝ) + 1)) := by
        push_cast; field_simp; ring
      linarith
    have hratio : ((r : ℝ) + 1) / ((r : ℝ) + 2) ≤ 1 - 1 / (4 * ((r : ℝ) + 1)) := by
      rw [show (1 : ℝ) - 1 / (4 * ((r : ℝ) + 1)) = (4 * ((r : ℝ) + 1) - 1) / (4 * ((r : ℝ) + 1))
        by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hfactor := le_trans hratio (le_trans hbern2 (pow_le_pow_left₀ (by linarith) hstep1 8))
    have hcomb := mul_le_mul ih hfactor (by positivity) (pow_nonneg (tailProb_pos _).le 8)
    have hsimp : (1 / ((r : ℝ) + 1)) * (((r : ℝ) + 1) / ((r : ℝ) + 2)) =
        1 / (((r + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp; ring
    linarith

private lemma inv_tailProb_sq_ge (r : ℕ) :
    1 + (1 / 64 : ℝ) * ∑ j ∈ Finset.range r, (1 : ℝ) / ((j : ℝ) + 1) ≤ (tailProb (r ^ 2))⁻¹ := by
  induction r with
  | zero => simp [tailProb]
  | succ r ih =>
    rw [tailProb_block, mul_inv, ← inv_pow]
    set u : ℝ := (8 * ((r : ℝ) + 1)) ^ 2
    have hu_pos : 0 < u := by positivity
    have hbern : 1 + (2 * (r : ℝ) + 1) / u ≤ (1 + 1 / u) ^ (2 * r + 1) := by
      have hb := one_add_mul_le_pow (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / u))
        (2 * r + 1)
      push_cast at hb
      linarith [show 1 + (2 * (r : ℝ) + 1) * (1 / u) = 1 + (2 * (r : ℝ) + 1) / u by ring]
    have hq_ge : 1 ≤ (tailProb (r ^ 2))⁻¹ :=
      (one_le_inv₀ (tailProb_pos _)).2 (by simpa [tailProb] using tailProb_antitone (Nat.zero_le _))
    have hstep : (tailProb (r ^ 2))⁻¹ + (2 * (r : ℝ) + 1) / u ≤
        (tailProb (r ^ 2))⁻¹ * ((u / (u + 1))⁻¹) ^ (2 * r + 1) := by
      rw [show (u / (u + 1))⁻¹ = 1 + 1 / u by field_simp]
      have h1 := mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ (tailProb (r ^ 2))⁻¹)
      have h2 : 0 ≤ (2 * (r : ℝ) + 1) / u := by positivity
      nlinarith
    have hterm : (1 / 64 : ℝ) * (1 / ((r : ℝ) + 1)) ≤ (2 * (r : ℝ) + 1) / u := by
      dsimp [u]
      have h1 : (1 / 64 : ℝ) * (1 / ((r : ℝ) + 1)) = 1 / (64 * ((r : ℝ) + 1)) := by field_simp
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [Finset.sum_range_succ, mul_add]; linarith

private lemma tendsto_tailProb_zero : Tendsto tailProb atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.1
    (tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop (64 / ε + 1))
  refine ⟨r ^ 2, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (tailProb_pos n)]
  have h1 : tailProb n ≤ tailProb (r ^ 2) := tailProb_antitone hn
  have h2 := inv_tailProb_sq_ge r
  have h3 : ε⁻¹ < (tailProb (r ^ 2))⁻¹ := by
    have hsum : 64 / ε + 1 ≤ ∑ j ∈ Finset.range r, (1 : ℝ) / ((j : ℝ) + 1) := hr r le_rfl
    have : (1 / 64 : ℝ) * (64 / ε + 1) = ε⁻¹ + 1 / 64 := by field_simp
    linarith
  have h4 : tailProb (r ^ 2) < ε := (inv_lt_inv₀ hε (tailProb_pos _)).1 h3
  linarith

private lemma hasSum_atomProb : HasSum atomProb 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ (atomProb_pos n).le)]
  simpa [funext sum_atomProb_range] using tendsto_const_nhds.sub tendsto_tailProb_zero

private lemma tsum_atomProb_shift (n : ℕ) : ∑' k, atomProb (k + n) = tailProb n := by
  have h1 := hasSum_atomProb.summable.sum_add_tsum_nat_add n
  rw [sum_atomProb_range, hasSum_atomProb.tsum_eq] at h1; linarith

private def counterMeasure : Measure ℕ :=
  Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (atomProb n) • Measure.dirac n)

private instance instIsProbCounterMeasure : IsProbabilityMeasure counterMeasure := by
  refine ⟨?_⟩
  rw [counterMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (atomProb_pos n).le) hasSum_atomProb.summable,
    hasSum_atomProb.tsum_eq, ENNReal.ofReal_one]

private lemma summable_atomProb_mul_of_bounded {h : ℕ → ℝ} {M : ℝ} (hb : ∀ ω, |h ω| ≤ M) :
    Summable (fun n ↦ atomProb n * h n) :=
  Summable.of_norm_bounded (g := fun n ↦ atomProb n * max 0 M)
    (hasSum_atomProb.summable.mul_right (max 0 M)) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (atomProb_pos n)]
      exact mul_le_mul_of_nonneg_left (le_trans (hb n) (le_max_right 0 M)) (atomProb_pos n).le

private lemma memLp_two_of_bounded {h : ℕ → ℝ} {M : ℝ} (hb : ∀ ω, |h ω| ≤ M) :
    MemLp h 2 counterMeasure :=
  MemLp.of_bound (measurable_of_countable h).aestronglyMeasurable (max 0 M)
    (Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using le_trans (hb ω) (le_max_right 0 M))

private lemma integrable_of_bounded {h : ℕ → ℝ} {M : ℝ} (hb : ∀ ω, |h ω| ≤ M) :
    Integrable h counterMeasure := (memLp_two_of_bounded hb).integrable one_le_two

private lemma integral_counterMeasure_eq_tsum {h : ℕ → ℝ} {M : ℝ} (hb : ∀ ω, |h ω| ≤ M) :
    ∫ ω, h ω ∂counterMeasure = ∑' n, atomProb n * h n := by
  rw [counterMeasure, integral_sum_measure (integrable_of_bounded hb)]
  congr 1; ext n
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (atomProb_pos n).le, smul_eq_mul]

private lemma setIntegral_counterMeasure_eq_tsum {h : ℕ → ℝ} {M : ℝ} (hb : ∀ ω, |h ω| ≤ M)
    (s : Set ℕ) :
    ∫ ω in s, h ω ∂counterMeasure = ∑' n, s.indicator (fun k ↦ atomProb k * h k) n := by
  rw [← integral_indicator MeasurableSet.of_discrete]
  have hb' : ∀ ω, |s.indicator h ω| ≤ max 0 M := fun ω ↦ by
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω]; exact le_trans (hb ω) (le_max_right 0 M)
    · simp only [Set.indicator_of_notMem hω, abs_zero]; exact le_max_left 0 M
  rw [integral_counterMeasure_eq_tsum hb']
  congr 1; ext n; by_cases hn : n ∈ s <;> simp [hn]

private def counterFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq n :=
    { MeasurableSet' := fun s ↦ ∀ k ≥ n, (k ∈ s ↔ n ∈ s)
      measurableSet_empty := fun _ _ ↦ Iff.rfl
      measurableSet_compl := fun _ hs k hk ↦ not_congr (hs k hk)
      measurableSet_iUnion := fun _ hf k hk ↦ by
        simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ hf i k hk }
  mono' _ j hij _ hs := fun k hk ↦ (hs k (le_trans hij hk)).trans (hs j hij).symm
  le' _ _ _ := trivial

private lemma stronglyMeasurable_counterFiltration_of_const_tail {n : ℕ} {h : ℕ → ℝ}
    (hc : ∀ k ≥ n, h k = h n) : StronglyMeasurable[counterFiltration n] h := by
  rw [stronglyMeasurable_iff_measurable]
  intro t _ k hk; change h k ∈ t ↔ h n ∈ t; rw [hc k hk]

private def condExpFormula (n : ℕ) (h : ℕ → ℝ) (ω : ℕ) : ℝ :=
  if ω < n then h ω else (∑' k, if n ≤ k then atomProb k * h k else 0) / tailProb n

private lemma tsum_ite_ge_eq_shift {h : ℕ → ℝ} {M : ℝ} (hb : ∀ ω, |h ω| ≤ M) (n : ℕ) :
    (∑' k, if n ≤ k then atomProb k * h k else 0) = ∑' j, atomProb (j + n) * h (j + n) := by
  have hsum : Summable (fun k ↦ if n ≤ k then atomProb k * h k else 0) :=
    Summable.of_norm_bounded (g := fun k ↦ atomProb k * max 0 M)
      (hasSum_atomProb.summable.mul_right (max 0 M)) fun k ↦ by
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (atomProb_pos k)]
          exact mul_le_mul_of_nonneg_left (le_trans (hb k) (le_max_right 0 M)) (atomProb_pos k).le
        · simp only [norm_zero]; exact mul_nonneg (atomProb_pos k).le (le_max_left 0 M)
  have hsplit := hsum.sum_add_tsum_nat_add n
  rw [Finset.sum_eq_zero fun k hk ↦ by simp [not_le.2 (Finset.mem_range.1 hk)], zero_add] at hsplit
  rw [← hsplit]; congr 1; ext j; simp

private lemma condExp_counterMeasure_ae_eq {n : ℕ} {h : ℕ → ℝ} {M : ℝ} (hb : ∀ ω, |h ω| ≤ M) :
    counterMeasure[h | counterFiltration n] =ᵐ[counterMeasure] condExpFormula n h := by
  have hM : 0 ≤ max 0 M := le_max_left 0 M
  have hc_bound : ∀ ω, |condExpFormula n h ω| ≤ max 0 M := fun ω ↦ by
    dsimp [condExpFormula]; split_ifs
    · exact le_trans (hb ω) (le_max_right 0 M)
    · rw [tsum_ite_ge_eq_shift hb n, abs_div, abs_of_pos (tailProb_pos n),
        div_le_iff₀ (tailProb_pos n)]
      have hs1 : Summable (fun j ↦ atomProb (j + n) * h (j + n)) :=
        (summable_atomProb_mul_of_bounded hb).comp_injective (add_left_injective n)
      have hs2 : Summable (fun j ↦ atomProb (j + n) * max 0 M) :=
        (hasSum_atomProb.summable.comp_injective (add_left_injective n)).mul_right (max 0 M)
      calc |∑' j, atomProb (j + n) * h (j + n)|
          ≤ ∑' j, |atomProb (j + n) * h (j + n)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs1.norm
        _ ≤ ∑' j, atomProb (j + n) * max 0 M :=
            Summable.tsum_le_tsum (fun j ↦ by
              rw [abs_mul, abs_of_pos (atomProb_pos _)]
              exact mul_le_mul_of_nonneg_left (le_trans (hb _) (le_max_right 0 M))
                (atomProb_pos _).le) hs1.abs hs2
        _ = max 0 M * tailProb n := by rw [tsum_mul_right, tsum_atomProb_shift, mul_comm]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (counterFiltration.le n) (integrable_of_bounded hb)
    (fun s _ _ ↦ (integrable_of_bounded hc_bound).integrableOn) ?_
    (stronglyMeasurable_counterFiltration_of_const_tail fun k hk ↦ by
      simp [condExpFormula, not_lt.2 hk]).aestronglyMeasurable).symm
  intro s hs _
  rw [setIntegral_counterMeasure_eq_tsum hc_bound s, setIntegral_counterMeasure_eq_tsum hb s]
  have hs_of : ∀ (f : ℕ → ℝ), (∀ k, |f k| ≤ max 0 M) →
      Summable (fun k ↦ s.indicator (fun j ↦ atomProb j * f j) k) := fun f hf ↦
    Summable.of_norm_bounded (g := fun k ↦ atomProb k * max 0 M)
      (hasSum_atomProb.summable.mul_right (max 0 M)) fun k ↦ by
        by_cases hk : k ∈ s
        · simp only [Set.indicator_of_mem hk, Real.norm_eq_abs, abs_mul,
          abs_of_pos (atomProb_pos k)]
          exact mul_le_mul_of_nonneg_left (hf k) (atomProb_pos k).le
        · simp only [Set.indicator_of_notMem hk, norm_zero]; exact mul_nonneg (atomProb_pos k).le hM
  rw [← (hs_of _ hc_bound).sum_add_tsum_nat_add n,
    ← (hs_of h fun k ↦ le_trans (hb k) (le_max_right 0 M)).sum_add_tsum_nat_add n]
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by
      by_cases hks : k ∈ s <;> simp [hks, condExpFormula, Finset.mem_range.1 hk]
  · by_cases hns : n ∈ s
    · have hmem : ∀ j, j + n ∈ s := fun j ↦ (hs (j + n) (Nat.le_add_left n j)).2 hns
      simp only [Set.indicator_of_mem (hmem _)]
      simp_rw [show ∀ j, condExpFormula n h (j + n) =
        (∑' k, if n ≤ k then atomProb k * h k else 0) / tailProb n from
        fun j ↦ by simp [condExpFormula, not_lt.2 (Nat.le_add_left n j)]]
      rw [tsum_mul_right, tsum_atomProb_shift, mul_div_cancel₀ _ (tailProb_pos n).ne',
        tsum_ite_ge_eq_shift hb n]
    · have hmem : ∀ j, j + n ∉ s := fun j hj ↦ hns ((hs (j + n) (Nat.le_add_left n j)).1 hj)
      simp [Set.indicator_of_notMem (hmem _)]

/-! ### Signed spike martingale-difference oracle and unified momentum/SGD divergence -/

private def spikeNoise (s : ℕ → ℝ) (k ω : ℕ) : ℝ :=
  s k * (if ω = k then -(spikeMag k : ℝ) else if k < ω then 1 / (spikeMag k : ℝ) else 0)

private lemma abs_spikeNoise_le {s : ℕ → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1) (k ω : ℕ) :
    |spikeNoise s k ω| ≤ (spikeMag k : ℝ) := by
  have hs1 : |s k| = 1 := by rcases hs k with h | h <;> simp [h]
  have hm1 : (1 : ℝ) ≤ (spikeMag k : ℝ) := by exact_mod_cast (by have := spikeMag_ge_eight k; omega)
  dsimp [spikeNoise]; rw [abs_mul, hs1, one_mul]
  split_ifs
  · rw [abs_neg, abs_of_nonneg (by positivity)]
  · rw [abs_of_pos (by positivity)]; exact le_trans ((div_le_one (by positivity)).2 hm1) hm1
  · rw [abs_zero]; positivity

private lemma tsum_shift_split {f : ℕ → ℝ} {M a b : ℝ} (hb : ∀ ω, |f ω| ≤ M) (k : ℕ)
    (h0 : f k = a) (ht : ∀ j, f (j + 1 + k) = b) :
    (∑' j, atomProb (j + k) * f (j + k)) = atomProb k * a + tailProb (k + 1) * b := by
  have hsum : Summable (fun j ↦ atomProb (j + k) * f (j + k)) :=
    (summable_atomProb_mul_of_bounded hb).comp_injective (add_left_injective k)
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, zero_add, h0]
  congr 1
  have hrew : (fun j ↦ atomProb (j + 1 + k) * f (j + 1 + k)) =
      fun j ↦ atomProb (j + (k + 1)) * b := by
    ext j; rw [ht j, show j + 1 + k = j + (k + 1) by omega]
  rw [hrew, tsum_mul_right, tsum_atomProb_shift]

private lemma condExpFormula_spikeNoise_eq_zero {s : ℕ → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1)
    (k ω : ℕ) : condExpFormula k (spikeNoise s k) ω = 0 := by
  dsimp [condExpFormula]; split_ifs with hlt
  · simp [spikeNoise, ne_of_lt hlt, not_lt.2 hlt.le]
  · rw [tsum_ite_ge_eq_shift (abs_spikeNoise_le hs k) k,
      tsum_shift_split (abs_spikeNoise_le hs k) k
        (a := -(s k * (spikeMag k : ℝ))) (b := s k * (spikeMag k : ℝ)⁻¹)
        (by simp [spikeNoise])
        (fun j ↦ by simp [spikeNoise, show k < j + 1 + k by omega])]
    dsimp [atomProb, tailProb]
    have : (spikeMag k : ℝ) ≠ 0 := by exact_mod_cast (by have := spikeMag_ge_eight k; omega)
    have : (spikeMag k : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    have : tailProb k ≠ 0 := (tailProb_pos k).ne'
    field_simp; ring

private lemma condExpFormula_spikeNoise_sq_eq {s : ℕ → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1)
    (k ω : ℕ) : condExpFormula k (fun ω ↦ (spikeNoise s k ω) ^ 2) ω = if ω < k then 0 else 1 := by
  have hs2 : s k ^ 2 = 1 := by rcases hs k with h | h <;> simp [h]
  have hb2 : ∀ ω, |(spikeNoise s k ω) ^ 2| ≤ (spikeMag k : ℝ) ^ 2 := fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_spikeNoise_le hs k ω, sq_abs (spikeNoise s k ω), abs_nonneg (spikeNoise s k ω)]
  dsimp [condExpFormula]; split_ifs with hlt
  · simp [spikeNoise, ne_of_lt hlt, not_lt.2 hlt.le]
  · rw [tsum_ite_ge_eq_shift hb2 k,
      tsum_shift_split hb2 k
        (a := (spikeMag k : ℝ) ^ 2) (b := ((spikeMag k : ℝ) ^ 2)⁻¹)
        (by simp [spikeNoise, mul_pow, hs2])
        (fun j ↦ by simp [spikeNoise, show k < j + 1 + k by omega, mul_pow, hs2])]
    dsimp [atomProb, tailProb]
    have : (spikeMag k : ℝ) ≠ 0 := by exact_mod_cast (by have := spikeMag_ge_eight k; omega)
    have : (spikeMag k : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    have : tailProb k ≠ 0 := (tailProb_pos k).ne'
    field_simp

private def preState (η : ℕ → ℝ) (β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    let (xk, vk) := preState η β k
    let sk : ℝ := if 0 ≤ xk then 1 else -1
    let vk1 : ℝ := β * vk + (1 - β) * (counterGrad xk + sk / (spikeMag k : ℝ))
    (xk - η k * vk1, vk1)

private def spikeSign (η : ℕ → ℝ) (β : ℝ) (k : ℕ) : ℝ :=
  if 0 ≤ (preState η β k).1 then 1 else -1

private lemma spikeSign_eq_one_or_neg_one (η : ℕ → ℝ) (β : ℝ) (k : ℕ) :
    spikeSign η β k = 1 ∨ spikeSign η β k = -1 := by dsimp [spikeSign]; split_ifs <;> simp

private def jointState (η : ℕ → ℝ) (β : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0, _ => (0, 0)
  | k + 1, ω =>
    let (xk, vk) := jointState η β k ω
    let vk1 := β * vk + (1 - β) * (counterGrad xk + spikeNoise (spikeSign η β) k ω)
    (xk - η k * vk1, vk1)

private def momOracle (η : ℕ → ℝ) (β : ℝ) (k ω : ℕ) : ℝ :=
  counterGrad (jointState η β k ω).1 + spikeNoise (spikeSign η β) k ω

private lemma jointState_eq_mom (η : ℕ → ℝ) (β : ℝ) (n ω : ℕ) :
    momIterate (fun _ ↦ 0) (momOracle η β) η β n ω = (jointState η β n ω).1 ∧
      momVelocity (momOracle η β) β n ω = (jointState η β n ω).2 := by
  induction n with
  | zero => simp [jointState]
  | succ k ih =>
    rcases ih with ⟨ihx, ihv⟩
    exact ⟨by rw [momIterate_succ, momVelocity_succ, ihx, ihv]; simp [jointState, momOracle],
      by rw [momVelocity_succ, ihv]; simp [jointState, momOracle]⟩

private lemma sgdIterate_eq_momIterate_zero (η : ℕ → ℝ) (n ω : ℕ) :
    sgdIterate (fun _ ↦ 0) (momOracle η 0) η n ω =
      momIterate (fun _ ↦ 0) (momOracle η 0) η 0 n ω := by
  induction n with
  | zero => simp
  | succ k ih => rw [sgdIterate_succ, momIterate_succ, momVelocity_succ, ih]; simp

private lemma jointState_eq_preState_of_le (η : ℕ → ℝ) (β : ℝ) {j ω : ℕ} (h : j ≤ ω) :
    jointState η β j ω = preState η β j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    have hlt : k < ω := Nat.lt_of_succ_le h
    dsimp [jointState, preState]
    rw [ih (Nat.le_of_succ_le h), show spikeNoise (spikeSign η β) k ω =
      spikeSign η β k / (spikeMag k : ℝ) by simp [spikeNoise, ne_of_gt hlt, hlt, div_eq_mul_inv]]
    rfl

private lemma isStochasticOracle_momOracle (η : ℕ → ℝ) (β : ℝ) :
    IsStochasticOracle counterGrad (momIterate (fun _ ↦ 0) (momOracle η β) η β)
      (momOracle η β) counterFiltration counterMeasure 0 1 := by
  have hs := spikeSign_eq_one_or_neg_one η β
  have hmeas_grad : ∀ k, StronglyMeasurable[counterFiltration k]
      (fun ω ↦ counterGrad (momIterate (fun _ ↦ 0) (momOracle η β) η β k ω)) := fun k ↦
    stronglyMeasurable_counterFiltration_of_const_tail fun ω hω ↦ by
      rw [(jointState_eq_mom η β k ω).1, (jointState_eq_mom η β k k).1,
        jointState_eq_preState_of_le η β hω, jointState_eq_preState_of_le η β le_rfl]
  have hb_grad : ∀ k ω, |counterGrad (momIterate (fun _ ↦ 0) (momOracle η β) η β k ω)| ≤ 1 :=
    fun _ _ ↦ abs_counterGrad_le_one _
  have hb_g : ∀ k ω, |momOracle η β k ω| ≤ 1 + (spikeMag k : ℝ) := fun k ω ↦
    le_trans (abs_add_le _ _) (add_le_add (abs_counterGrad_le_one _) (abs_spikeNoise_le hs k ω))
  refine ⟨le_rfl, zero_le_one, fun k ↦ ?_, fun k ↦ memLp_two_of_bounded (hb_g k),
    hmeas_grad, fun k ↦ memLp_two_of_bounded (hb_grad k), fun k ↦ ?_, fun k ↦ ?_⟩
  · have h1 : momOracle η β k =
        (fun ω ↦ counterGrad (momIterate (fun _ ↦ 0) (momOracle η β) η β k ω) +
          spikeNoise (spikeSign η β) k ω) := by
      ext ω; rw [(jointState_eq_mom η β k ω).1]; rfl
    rw [h1]
    exact ((hmeas_grad k).mono (counterFiltration.mono (Nat.le_succ k))).add
      (stronglyMeasurable_counterFiltration_of_const_tail fun ω hω ↦ by
        simp [spikeNoise, show ω ≠ k by omega, show k < ω by omega, show k < k + 1 by omega])
  · have hrew : momOracle η β k =
        (fun ω ↦ counterGrad (momIterate (fun _ ↦ 0) (momOracle η β) η β k ω)) +
          spikeNoise (spikeSign η β) k := by
      ext ω; simp only [Pi.add_apply]; rw [(jointState_eq_mom η β k ω).1]; rfl
    rw [hrew]
    have hadd := condExp_add (integrable_of_bounded (hb_grad k))
      (integrable_of_bounded (abs_spikeNoise_le hs k)) (counterFiltration k)
    have hgrad_ce := condExp_of_stronglyMeasurable (counterFiltration.le k) (hmeas_grad k)
      (integrable_of_bounded (hb_grad k))
    filter_upwards [hadd, condExp_counterMeasure_ae_eq (n := k) (abs_spikeNoise_le hs k)]
      with ω hω1 hω2
    rw [hω1, Pi.add_apply, hgrad_ce, hω2, condExpFormula_spikeNoise_eq_zero hs k ω, add_zero]
  · have hsub : (fun ω ↦ ‖momOracle η β k ω -
        counterGrad (momIterate (fun _ ↦ 0) (momOracle η β) η β k ω)‖ ^ 2) =
        fun ω ↦ (spikeNoise (spikeSign η β) k ω) ^ 2 := by
      ext ω; rw [(jointState_eq_mom η β k ω).1]; simp [momOracle, Real.norm_eq_abs, sq_abs]
    rw [hsub]
    have hb2 : ∀ ω, |(spikeNoise (spikeSign η β) k ω) ^ 2| ≤ (spikeMag k : ℝ) ^ 2 := fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_spikeNoise_le hs k ω, sq_abs (spikeNoise (spikeSign η β) k ω),
        abs_nonneg (spikeNoise (spikeSign η β) k ω)]
    filter_upwards [condExp_counterMeasure_ae_eq (n := k) hb2] with ω hω
    rw [hω, condExpFormula_spikeNoise_sq_eq hs k ω]
    split_ifs <;> norm_num

private lemma preState_vel_bound {η : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (k : ℕ) :
    |(preState η β k).2| ≤ 9 / 8 := by
  induction k with
  | zero => simp [preState]; norm_num
  | succ k ih =>
    dsimp [preState]
    have hs : |(if 0 ≤ (preState η β k).1 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    have hm : (8 : ℝ) ≤ (spikeMag k : ℝ) := by exact_mod_cast spikeMag_ge_eight k
    have hinv : 1 / (spikeMag k : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hm
    have hg : |counterGrad (preState η β k).1 +
        (if 0 ≤ (preState η β k).1 then (1 : ℝ) else -1) / (spikeMag k : ℝ)| ≤ 9 / 8 := by
      have h1 := abs_add_le (counterGrad (preState η β k).1)
        ((if 0 ≤ (preState η β k).1 then (1 : ℝ) else -1) / (spikeMag k : ℝ))
      have hm_abs : |(spikeMag k : ℝ)| = (spikeMag k : ℝ) := abs_of_pos (by linarith)
      rw [abs_div, hs, hm_abs] at h1
      linarith [abs_counterGrad_le_one (preState η β k).1]
    have htri := abs_add_le (β * (preState η β k).2) ((1 - β) * (counterGrad (preState η β k).1 +
      (if 0 ≤ (preState η β k).1 then (1 : ℝ) else -1) / (spikeMag k : ℝ)))
    rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg (sub_nonneg.2 hβ1)] at htri
    nlinarith

private lemma momOracle_post_spike_lower {η : ℕ → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) (hη_pos : ∀ j, 0 < η j) (hη_anti : Antitone η)
    {k n : ℕ} (hkn : k + 1 ≤ n) :
    η k * ((1 - β) * (spikeMag k : ℝ) - 9 / 8 - ((n - (k + 1) : ℕ) : ℝ)) ≤
      spikeSign η β k * (jointState η β n k).1 := by
  set sk := spikeSign η β k
  have hsk_abs : |sk| = 1 := by rcases spikeSign_eq_one_or_neg_one η β k with h | h <;> simp [sk, h]
  have hsk_sq : sk ^ 2 = 1 := by
    rcases spikeSign_eq_one_or_neg_one η β k with h | h <;> simp [sk, h]
  have hx_k : 0 ≤ sk * (jointState η β k k).1 := by
    rw [jointState_eq_preState_of_le η β le_rfl]; dsimp [sk, spikeSign]; split_ifs <;> linarith
  have hv_k_bound : |(jointState η β k k).2| ≤ 9 / 8 := by
    rw [jointState_eq_preState_of_le η β le_rfl]; exact preState_vel_bound hβ0 (by linarith) k
  have hv_succ : (1 - β) * (spikeMag k : ℝ) - 9 / 8 ≤ sk * (-(jointState η β (k + 1) k).2) := by
    have hv1 : (jointState η β (k + 1) k).2 = β * (jointState η β k k).2 +
        (1 - β) * (counterGrad (jointState η β k k).1 - sk * (spikeMag k : ℝ)) := by
      dsimp [jointState]; simp only [spikeNoise, ↓reduceIte, sk]; ring
    rw [hv1]
    have hrem : |sk * (β * (jointState η β k k).2 +
        (1 - β) * counterGrad (jointState η β k k).1)| ≤ 9 / 8 := by
      rw [abs_mul, hsk_abs, one_mul]
      have h1 := abs_add_le (β * (jointState η β k k).2)
        ((1 - β) * counterGrad (jointState η β k k).1)
      have h1β : |1 - β| = 1 - β := abs_of_nonneg (by linarith)
      rw [abs_mul, abs_mul, abs_of_nonneg hβ0, h1β] at h1
      nlinarith [abs_counterGrad_le_one (jointState η β k k).1]
    have hrew : sk * -(β * (jointState η β k k).2 +
          (1 - β) * (counterGrad (jointState η β k k).1 - sk * (spikeMag k : ℝ))) =
        (1 - β) * (spikeMag k : ℝ) -
          sk * (β * (jointState η β k k).2 + (1 - β) * counterGrad (jointState η β k k).1) := by
      linear_combination (1 - β) * (spikeMag k : ℝ) * hsk_sq
    linarith [(abs_le.1 hrem).2]
  have hv_ge : ∀ d : ℕ, -1 ≤ sk * (-(jointState η β (k + 1 + d) k).2) := fun d ↦ by
    induction d with
    | zero =>
      have hm : (8 : ℝ) ≤ (spikeMag k : ℝ) := by exact_mod_cast spikeMag_ge_eight k
      nlinarith
    | succ d ih =>
      have hstep : (jointState η β (k + 1 + d + 1) k).2 =
          β * (jointState η β (k + 1 + d) k).2 +
            (1 - β) * counterGrad (jointState η β (k + 1 + d) k).1 := by
        dsimp [jointState]
        simp [spikeNoise, show k ≠ k + 1 + d by omega, show ¬ k + 1 + d < k by omega]
      rw [Nat.add_succ (k + 1) d, hstep]
      have hg : -1 ≤ sk * (-counterGrad (jointState η β (k + 1 + d) k).1) := by
        refine (abs_le.1 ?_).1
        rw [abs_mul, hsk_abs, one_mul, abs_neg]; exact abs_counterGrad_le_one _
      nlinarith [show sk * -(β * (jointState η β (k + 1 + d) k).2 +
          (1 - β) * counterGrad (jointState η β (k + 1 + d) k).1) =
        β * (sk * -(jointState η β (k + 1 + d) k).2) +
          (1 - β) * (sk * -counterGrad (jointState η β (k + 1 + d) k).1) by ring]
  have hx_drift : ∀ d : ℕ,
      η k * ((1 - β) * (spikeMag k : ℝ) - 9 / 8 - (d : ℝ)) ≤
        sk * (jointState η β (k + 1 + d) k).1 := fun d ↦ by
    induction d with
    | zero =>
      have hx1 : (jointState η β (k + 1) k).1 =
          (jointState η β k k).1 - η k * (jointState η β (k + 1) k).2 := rfl
      simp only [Nat.add_zero, Nat.cast_zero, sub_zero, hx1]
      nlinarith [hη_pos k, show sk * ((jointState η β k k).1 - η k * (jointState η β (k + 1) k).2) =
        sk * (jointState η β k k).1 + η k * (sk * -(jointState η β (k + 1) k).2) by ring]
    | succ d ih =>
      have hx1 : (jointState η β (k + 1 + d + 1) k).1 = (jointState η β (k + 1 + d) k).1 -
          η (k + 1 + d) * (jointState η β (k + 1 + d + 1) k).2 := rfl
      rw [Nat.add_succ (k + 1) d, hx1]
      have hη_le : η (k + 1 + d) ≤ η k := hη_anti (by omega)
      have hv_d := hv_ge (d + 1)
      rw [← Nat.add_assoc] at hv_d
      have hstep_pos := hη_pos (k + 1 + d)
      push_cast
      nlinarith [show sk * ((jointState η β (k + 1 + d) k).1 -
            η (k + 1 + d) * (jointState η β (k + 1 + d + 1) k).2) =
          sk * (jointState η β (k + 1 + d) k).1 +
            η (k + 1 + d) * (sk * -(jointState η β (k + 1 + d + 1) k).2) by ring]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  simpa [Nat.add_sub_cancel_left] using hx_drift d

private lemma momOracle_block_lower_bound {η : ℕ → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) (hη_pos : ∀ j, 0 < η j) (hη_anti : Antitone η) (r : ℕ) :
    (2 * (r : ℝ) + 1) * (4 / 65) * tailProb ((r + 1) ^ 2) * (η ((r + 1) ^ 2)) ^ 2 ≤
      ∫ ω, ‖momIterate (fun _ ↦ 0) (momOracle η β) η β ((r + 1) ^ 2) ω - 0‖ ^ 2
        ∂counterMeasure := by
  set n := (r + 1) ^ 2
  have hn_eq : n = r ^ 2 + (2 * r + 1) := by dsimp [n]; ring
  have hrew : (fun ω ↦ ‖momIterate (fun _ ↦ 0) (momOracle η β) η β n ω - 0‖ ^ 2) =
      fun ω ↦ (jointState η β n ω).1 ^ 2 := by
    ext ω; rw [(jointState_eq_mom η β n ω).1, sub_zero, Real.norm_eq_abs, sq_abs]
  rw [hrew]
  set M := (Finset.range (n + 1)).sup' ⟨0, by simp⟩ (fun ω ↦ (jointState η β n ω).1 ^ 2)
  have hM : ∀ ω, |(jointState η β n ω).1 ^ 2| ≤ M := fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    rcases le_or_gt n ω with hω | hω
    · rw [jointState_eq_preState_of_le η β hω, ← jointState_eq_preState_of_le η β (le_refl n)]
      exact Finset.le_sup' (fun ω ↦ (jointState η β n ω).1 ^ 2)
        (Finset.mem_range.2 (Nat.lt_succ_self n))
    · exact Finset.le_sup' (fun ω ↦ (jointState η β n ω).1 ^ 2)
        (Finset.mem_range.2 (Nat.lt_succ_of_lt hω))
  have hsum_le : ∑ k ∈ Finset.Ico (r ^ 2) n, atomProb k * (jointState η β n k).1 ^ 2 ≤
      ∫ ω, (jointState η β n ω).1 ^ 2 ∂counterMeasure := by
    rw [integral_counterMeasure_eq_tsum hM]
    exact (summable_atomProb_mul_of_bounded hM).sum_le_tsum _
      fun k _ ↦ mul_nonneg (atomProb_pos k).le (sq_nonneg _)
  have hterm : ∀ k ∈ Finset.Ico (r ^ 2) n,
      (4 / 65 : ℝ) * tailProb n * (η n) ^ 2 ≤ atomProb k * (jointState η β n k).1 ^ 2 := by
    intro k hk; rcases Finset.mem_Ico.1 hk with ⟨hk1, hk2⟩
    have hm_cast : (spikeMag k : ℝ) = 8 * ((r : ℝ) + 1) := by
      rw [spikeMag_eq_on_block hk1 hk2]; push_cast; ring
    have hdiff : ((n - (k + 1) : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      have h1 : n - (k + 1) ≤ 2 * r := by omega
      exact_mod_cast h1
    have hlow := momOracle_post_spike_lower hβ0 hβ1 hη_pos hη_anti hk2
    have hsk_abs : |spikeSign η β k| = 1 := by
      rcases spikeSign_eq_one_or_neg_one η β k with h | h <;> simp [h]
    have hge_lin : 2 * ((r : ℝ) + 1) * η n ≤ |(jointState η β n k).1| := by
      have h1 : 2 * ((r : ℝ) + 1) ≤
        (1 - β) * (spikeMag k : ℝ) - 9 / 8 - ((n - (k + 1) : ℕ) : ℝ) := by
        rw [hm_cast]; nlinarith
      have h2 := hη_anti hk2.le; have h3 := hη_pos n
      have h4 : spikeSign η β k * (jointState η β n k).1 ≤ |(jointState η β n k).1| := by
        calc spikeSign η β k * (jointState η β n k).1
            ≤ |spikeSign η β k * (jointState η β n k).1| := le_abs_self _
          _ = |(jointState η β n k).1| := by rw [abs_mul, hsk_abs, one_mul]
      nlinarith
    have hsq : 4 * ((r : ℝ) + 1) ^ 2 * (η n) ^ 2 ≤ (jointState η β n k).1 ^ 2 := by
      have : 0 ≤ 2 * ((r : ℝ) + 1) * η n := by positivity [hη_pos n]
      nlinarith [sq_abs (jointState η β n k).1]
    have hp_ge : tailProb n / (65 * ((r : ℝ) + 1) ^ 2) ≤ atomProb k := by
      dsimp [atomProb]; rw [hm_cast]
      have hden_le : (8 * ((r : ℝ) + 1)) ^ 2 + 1 ≤ 65 * ((r : ℝ) + 1) ^ 2 := by nlinarith
      exact le_trans (div_le_div_of_nonneg_left (tailProb_pos n).le (by positivity) hden_le)
        (div_le_div_of_nonneg_right (tailProb_antitone hk2.le) (by positivity))
    have hprod := mul_le_mul hp_ge hsq (by positivity) (atomProb_pos k).le
    have hsimp : tailProb n / (65 * ((r : ℝ) + 1) ^ 2) * (4 * ((r : ℝ) + 1) ^ 2 * (η n) ^ 2) =
        (4 / 65 : ℝ) * tailProb n * (η n) ^ 2 := by
      have : ((r : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp
    linarith
  have hblock := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show n - r ^ 2 = 2 * r + 1 by omega] at hblock
  push_cast at hblock; linarith

private lemma momOracle_unbounded {η : ℕ → ℝ} {β c : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) (hc : 0 < c)
    (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η)
    (hη16 : ∀ r : ℕ, 1 ≤ r → c / ((r : ℝ) + 2) ^ 4 ≤ (η ((r + 1) ^ 2)) ^ 16) (C : ℝ) :
    ∃ n : ℕ, C < ∫ ω, ‖momIterate (fun _ ↦ 0) (momOracle η β) η β n ω - 0‖ ^ 2 ∂counterMeasure := by
  set K : ℝ := max 0 C + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 (c⁻¹ * (65 / 4 : ℝ) ^ 8 * K ^ 8))
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
    exact_mod_cast this.le
  set n := (r + 1) ^ 2
  refine ⟨n, ?_⟩
  have hlow := momOracle_block_lower_bound hβ0 hβ1 hη_pos hη_anti r
  set L : ℝ := (2 * (r : ℝ) + 1) * (4 / 65) * tailProb n * (η n) ^ 2
  have hL_nn : 0 ≤ L := by positivity [tailProb_pos n, hη_pos n]
  have h8 : K ^ 8 < L ^ 8 := by
    have hq8' : 1 / ((r : ℝ) + 2) ≤ (tailProb n) ^ 8 := by
      simpa [n, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        tailProb_sq_pow_eight_ge (r + 1)
    have h2r : (r : ℝ) + 2 ≤ 2 * (r : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hprod1 : ((r : ℝ) + 2) ^ 7 ≤ (2 * (r : ℝ) + 1) ^ 8 * (tailProb n) ^ 8 := by
      have h1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h2r 8) hq8' (by positivity)
        (by positivity)
      have h2 : ((r : ℝ) + 2) ^ 8 * (1 / ((r : ℝ) + 2)) = ((r : ℝ) + 2) ^ 7 := by
        have : (r : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      linarith
    have hprod2 : c * ((r : ℝ) + 2) ^ 3 ≤
      (2 * (r : ℝ) + 1) ^ 8 * (tailProb n) ^ 8 * (η n) ^ 16 := by
      have h1 := mul_le_mul hprod1 (hη16 r hr1) (by positivity) (by positivity)
      have h2 : ((r : ℝ) + 2) ^ 7 * (c / ((r : ℝ) + 2) ^ 4) = c * ((r : ℝ) + 2) ^ 3 := by
        have : (r : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      linarith
    have hr3 : (r : ℝ) + 2 ≤ ((r : ℝ) + 2) ^ 3 := by
      calc (r : ℝ) + 2 = ((r : ℝ) + 2) ^ 1 := (pow_one _).symm
        _ ≤ ((r : ℝ) + 2) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
    have hK8 : K ^ 8 < (4 / 65 : ℝ) ^ 8 * (c * ((r : ℝ) + 2)) := by
      have h1 : c⁻¹ * (65 / 4 : ℝ) ^ 8 * K ^ 8 < (r : ℝ) + 2 :=
        lt_trans (lt_of_le_of_lt (le_max_right _ _) hr) (by linarith)
      have hmul := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (4 / 65 : ℝ) ^ 8 * c)
      have hcancel : (4 / 65 : ℝ) ^ 8 * c * (c⁻¹ * (65 / 4 : ℝ) ^ 8 * K ^ 8) = K ^ 8 := by
        have : c ≠ 0 := hc.ne'; field_simp
      linarith
    rw [show L ^ 8 = (4 / 65 : ℝ) ^ 8 * ((2 * (r : ℝ) + 1) ^ 8 * (tailProb n) ^ 8 * (η n) ^ 16)
      by dsimp [L]; ring]
    calc K ^ 8 < (4 / 65 : ℝ) ^ 8 * (c * ((r : ℝ) + 2)) := hK8
      _ ≤ (4 / 65 : ℝ) ^ 8 * (c * ((r : ℝ) + 2) ^ 3) := by gcongr
      _ ≤ (4 / 65 : ℝ) ^ 8 * ((2 * (r : ℝ) + 1) ^ 8 * (tailProb n) ^ 8 * (η n) ^ 16) := by gcongr
  have hK_lt_L : K < L := by
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hL_nn hle 8]
  linarith [le_max_right 0 C]

private lemma momOracle_const_unbounded {a β : ℝ} (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (C : ℝ) :
    ∃ n : ℕ, C < ∫ ω, ‖momIterate (fun _ ↦ 0) (momOracle (fun _ ↦ a) β) (fun _ ↦ a) β n ω - 0‖ ^ 2
      ∂counterMeasure :=
  momOracle_unbounded hβ0 hβ1 (pow_pos ha 16) (fun _ ↦ ha) antitone_const
    (fun r _ ↦ div_le_self (by positivity) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (r : ℝ) + 2))) C

/-! ### Public Case-2 refutation theorems (Section 4 of `arXiv:2201.10245v1`) -/

/-- Refutation of the literal `\min` bound in  at $n = 1$ ($k = 2$) with
$x_0 = x^{\ast} = 0$ and unit-variance zero-mean noise ($\rho = 0, \sigma = 1$). -/
public theorem refute_thm_general_sgd_literal :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (g : ℕ → ℕ → ℝ),
      let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2) - 1
      let gradf : ℝ → ℝ := fun x ↦ x / Real.sqrt (1 + x ^ 2)
      let x₀ : ℕ → ℝ := fun _ ↦ 0
      let η : ℕ → ℝ := fun _ ↦ 1
      let rSq := max ((1 : ℝ) ^ 2)
        (max ((8 * 1 * (0 + 1) * (1 / (1 / 2 : ℝ))) ^ (1 / ((1 : ℝ) - 2 * 0)))
          ((2 * 0 / (1 / 2 : ℝ) + (1 ^ 2 + (0 + 1) * 1) * 1 / (1 / 2 : ℝ)) ^ (2 / (1 : ℝ))))
      IsLSmooth 1 f gradf ∧ gradf 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
        IsGeneralizedRDissipative gradf 0 1 (1 / 2) 0 1 ∧
        HasTauGrowthGrad gradf 0 0 1 ∧ HasTauGrowthGradOutside gradf 0 0 1 1 ∧
        IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ 0 1 ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        min (∫ ω, ‖x₀ ω - 0‖ ^ 2 ∂μ)
          (2 * (1 + 1 ^ 2 * (0 + 1) * 1) * rSq + 2 * 1 ^ 2 * (1 ^ 2 + (0 + 1) * 1)) = 0 ∧
        ∫ ω, ‖sgdIterate x₀ g η 1 ω - 0‖ ^ 2 ∂μ = 1 := by
  let η : ℕ → ℝ := fun _ ↦ 1; let g := momOracle η 0
  have hxeq : sgdIterate (fun _ ↦ 0) g η = momIterate (fun _ ↦ 0) g η 0 :=
    funext fun n ↦ funext fun ω ↦ sgdIterate_eq_momIterate_zero η n ω
  rcases counterObj_standing with ⟨hsm, hst, hmin, hdiss, htau, htauO⟩
  refine ⟨counterFiltration, counterMeasure, instIsProbCounterMeasure, g,
    hsm, hst, hmin, hdiss, htau, htauO, by rw [hxeq]; exact isStochasticOracle_momOracle η 0,
    stronglyMeasurable_const, memLp_const 0, ?_, ?_⟩
  · simp only [sub_zero, norm_zero, zero_pow two_ne_zero, integral_zero]
    exact min_eq_left (by positivity)
  · have hstep : (fun ω ↦ ‖sgdIterate (fun _ ↦ 0) g η 1 ω - 0‖ ^ 2) =
        fun ω ↦ (spikeNoise (spikeSign η 0) 0 ω) ^ 2 := by
      ext ω
      simp only [sgdIterate_succ, sgdIterate_zero, sub_zero, zero_sub, smul_eq_mul, one_mul,
        norm_neg, Real.norm_eq_abs, sq_abs, g, momOracle, jointState, counterGrad, zero_div,
        zero_add, η]
    rw [hstep]
    have hs := spikeSign_eq_one_or_neg_one η 0
    have hb2 : ∀ ω, |(spikeNoise (spikeSign η 0) 0 ω) ^ 2| ≤ (spikeMag 0 : ℝ) ^ 2 := fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_spikeNoise_le hs 0 ω, sq_abs (spikeNoise (spikeSign η 0) 0 ω),
        abs_nonneg (spikeNoise (spikeSign η 0) 0 ω)]
    rw [integral_counterMeasure_eq_tsum hb2]
    have hce := condExpFormula_spikeNoise_sq_eq hs 0 0
    simpa [condExpFormula, tailProb] using hce

/-- Refutation of  (both the `\max`-repaired bound and any uniform
second-moment bound) under all standing and local hypotheses with $p = 1, R = 1, \tau = 0,
\rho = 0, \sigma = 1$, and $\eta = 1/2$. -/
public theorem refute_thm_general_sgd :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (g : ℕ → ℕ → ℝ),
      let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2) - 1
      let gradf : ℝ → ℝ := fun x ↦ x / Real.sqrt (1 + x ^ 2)
      let x₀ : ℕ → ℝ := fun _ ↦ 0
      let η : ℕ → ℝ := fun _ ↦ 1 / 2
      IsLSmooth 1 f gradf ∧ gradf 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
        IsGeneralizedRDissipative gradf 0 1 (1 / 2) 0 1 ∧
        HasTauGrowthGrad gradf 0 0 1 ∧ HasTauGrowthGradOutside gradf 0 0 1 1 ∧
        IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ 0 1 ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        (∀ k, 0 < η k ∧ η k ≤ (1 / 2 : ℝ)) ∧
        ¬ ∃ C : ℝ, ∀ n : ℕ, ∫ ω, ‖sgdIterate x₀ g η n ω - 0‖ ^ 2 ∂μ ≤ C := by
  let η : ℕ → ℝ := fun _ ↦ 1 / 2; let g := momOracle η 0
  have hxeq : sgdIterate (fun _ ↦ 0) g η = momIterate (fun _ ↦ 0) g η 0 :=
    funext fun n ↦ funext fun ω ↦ sgdIterate_eq_momIterate_zero η n ω
  rcases counterObj_standing with ⟨hsm, hst, hmin, hdiss, htau, htauO⟩
  refine ⟨counterFiltration, counterMeasure, instIsProbCounterMeasure, g,
    hsm, hst, hmin, hdiss, htau, htauO, by rw [hxeq]; exact isStochasticOracle_momOracle η 0,
    stronglyMeasurable_const, memLp_const 0, fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := momOracle_const_unbounded (a := 1 / 2) (β := 0) (by norm_num) le_rfl
    (by norm_num) C
  rw [← hxeq] at hn; linarith [hC n]

/-- Refutation of  under all standing and local hypotheses with
$\beta = 1/2$ and constant step-size $\eta = 1/2 \le 3/5$. -/
public theorem refute_mom_general_const :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (g : ℕ → ℕ → ℝ),
      let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2) - 1
      let gradf : ℝ → ℝ := fun x ↦ x / Real.sqrt (1 + x ^ 2)
      let x₀ : ℕ → ℝ := fun _ ↦ 0
      let β : ℝ := 1 / 2
      let η : ℝ := 1 / 2
      IsLSmooth 1 f gradf ∧ gradf 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
        IsGeneralizedRDissipative gradf 0 1 (1 / 2) 0 1 ∧
        HasTauGrowthGrad gradf 0 0 1 ∧ HasTauGrowthGradOutside gradf 0 0 1 1 ∧
        0 < β ∧ β < 1 ∧ 0 < η ∧ η ≤ (1 - β ^ 2) / (β * 1 * (1 - β + (1 - β)⁻¹)) ∧
        IsStochasticOracle gradf (momIterate x₀ g (fun _ ↦ η) β) g ℱ μ 0 1 ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        ¬ ∃ C₁ C₂ : ℝ, ∀ n : ℕ,
          (∫ ω, ‖momIterate x₀ g (fun _ ↦ η) β n ω - 0‖ ^ 2 ∂μ ≤ C₁) ∧
          (∫ ω, (f (momIterate x₀ g (fun _ ↦ η) β n ω) - f 0) ∂μ ≤ C₂) := by
  rcases counterObj_standing with ⟨hsm, hst, hmin, hdiss, htau, htauO⟩
  refine ⟨counterFiltration, counterMeasure, instIsProbCounterMeasure,
    momOracle (fun _ ↦ 1 / 2) (1 / 2), hsm, hst, hmin, hdiss, htau, htauO,
    by norm_num, by norm_num, by norm_num, by norm_num,
    isStochasticOracle_momOracle (fun _ ↦ 1 / 2) (1 / 2),
    stronglyMeasurable_const, memLp_const 0, ?_⟩
  rintro ⟨C₁, _, hC⟩
  obtain ⟨n, hn⟩ := momOracle_const_unbounded (a := 1 / 2) (β := 1 / 2) (by norm_num)
    (by norm_num) le_rfl C₁
  linarith [(hC n).1]

/-- Refutation of the polynomial-decay bullet of  under all standing
and local hypotheses with $\beta = 1/2$, $q = 1/8 \in (0, 1]$, and $\eta_1 = 1/4 \le 3/10$. -/
public theorem refute_mom_general_decaying_poly :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (g : ℕ → ℕ → ℝ),
      let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2) - 1
      let gradf : ℝ → ℝ := fun x ↦ x / Real.sqrt (1 + x ^ 2)
      let x₀ : ℕ → ℝ := fun _ ↦ 0
      let β : ℝ := 1 / 2
      let η₁ : ℝ := 1 / 4
      let q : ℝ := 1 / 8
      let η := polyStep η₁ q
      IsLSmooth 1 f gradf ∧ gradf 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
        IsGeneralizedRDissipative gradf 0 1 (1 / 2) 0 1 ∧
        HasTauGrowthGrad gradf 0 0 1 ∧ HasTauGrowthGradOutside gradf 0 0 1 1 ∧
        0 < β ∧ β < 1 ∧ 0 < q ∧ q ≤ 1 ∧ 0 < η₁ ∧
        (∀ k, η k ≤ (1 - β ^ 2) / (2 * β * 1 * (1 - β + (1 - β)⁻¹))) ∧
        IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ 0 1 ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        ¬ ∃ C₁ C₂ : ℝ, ∀ n : ℕ,
          (∫ ω, ‖momIterate x₀ g η β n ω - 0‖ ^ 2 ∂μ ≤ C₁) ∧
          (∫ ω, (f (momIterate x₀ g η β n ω) - f 0) ∂μ ≤ C₂) := by
  let η := polyStep (1 / 4) (1 / 8)
  rcases counterObj_standing with ⟨hsm, hst, hmin, hdiss, htau, htauO⟩
  refine ⟨counterFiltration, counterMeasure, instIsProbCounterMeasure, momOracle η (1 / 2),
    hsm, hst, hmin, hdiss, htau, htauO, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun k ↦ ?_, isStochasticOracle_momOracle η (1 / 2),
    stronglyMeasurable_const, memLp_const 0, ?_⟩
  · dsimp [η]
    have hle : (1 / 4 : ℝ) / ((k : ℝ) + 1) ^ (1 / 8 : ℝ) ≤ 1 / 4 :=
      div_le_self (by norm_num) (Real.one_le_rpow (by linarith) (by norm_num))
    norm_num at hle ⊢; linarith
  · rintro ⟨C₁, _, hC⟩
    have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
    have hη_anti : Antitone η := fun i j hij ↦ by
      dsimp [η]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
          (by norm_num))
    have hη16 : ∀ r : ℕ, 1 ≤ r → (1 / 4 : ℝ) ^ 16 / ((r : ℝ) + 2) ^ 4 ≤ (η ((r + 1) ^ 2)) ^ 16 := by
      intro r _
      have h8 : (η ((r + 1) ^ 2)) ^ 8 = (1 / 4 : ℝ) ^ 8 / (((r + 1) ^ 2 : ℕ) + 1 : ℝ) := by
        dsimp [η]
        rw [div_pow, ← Real.rpow_natCast (((((r + 1) ^ 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ)) 8,
          ← Real.rpow_mul (by positivity)]
        norm_num
      have hle : (1 / 4 : ℝ) ^ 8 / ((r : ℝ) + 2) ^ 2 ≤ (η ((r + 1) ^ 2)) ^ 8 := by
        rw [h8]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r])
      have hsq := pow_le_pow_left₀ (by positivity) hle 2
      have h1 : ((1 / 4 : ℝ) ^ 8 / ((r : ℝ) + 2) ^ 2) ^ 2 =
          (1 / 4 : ℝ) ^ 16 / ((r : ℝ) + 2) ^ 4 := by rw [div_pow, ← pow_mul, ← pow_mul]
      have h2 : ((η ((r + 1) ^ 2)) ^ 8) ^ 2 = (η ((r + 1) ^ 2)) ^ 16 := by ring
      linarith
    obtain ⟨n, hn⟩ :=
      momOracle_unbounded (by norm_num) le_rfl (by positivity) hη_pos hη_anti hη16 C₁
    linarith [(hC n).1]

/-- Refutation of the all-iteration (`∀ n : ℕ`) wording of : using
the constant bandwidth mode $\eta_k = 1/4$ (satisfying `IsStageBandwidthStep` for every $N \ge 1$
with $s = 1$ and $\eta_k \le 3/10$), $\mathbb{E}[\|x_n - x^{\ast}\|^2]$ is unbounded in $n$. -/
public theorem refute_mom_general_bandwidth_all_iter :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (g : ℕ → ℕ → ℝ),
      let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2) - 1
      let gradf : ℝ → ℝ := fun x ↦ x / Real.sqrt (1 + x ^ 2)
      let x₀ : ℕ → ℝ := fun _ ↦ 0
      let β : ℝ := 1 / 2
      let η : ℕ → ℝ := fun _ ↦ 1 / 4
      let S : ℕ → ℕ := fun _ ↦ 1
      let ηMin : ℕ → ℝ := fun _ ↦ 1 / 4
      let ηMax : ℕ → ℝ := fun _ ↦ 1 / 4
      IsLSmooth 1 f gradf ∧ gradf 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
        IsGeneralizedRDissipative gradf 0 1 (1 / 2) 0 1 ∧
        HasTauGrowthGrad gradf 0 0 1 ∧ HasTauGrowthGradOutside gradf 0 0 1 1 ∧
        0 < β ∧ β < 1 ∧
        (∀ N : ℕ, 0 < N → IsStageBandwidthStep η S ηMin ηMax N) ∧
        (∀ k, η k ≤ (1 - β ^ 2) / (2 * β * 1 * (1 - β + (1 - β)⁻¹))) ∧
        IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ 0 1 ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        ¬ ∃ C₁ C₂ : ℝ, ∀ n : ℕ,
          (∫ ω, ‖momIterate x₀ g η β n ω - 0‖ ^ 2 ∂μ ≤ C₁) ∧
          (∫ ω, (f (momIterate x₀ g η β n ω) - f 0) ∂μ ≤ C₂) := by
  rcases counterObj_standing with ⟨hsm, hst, hmin, hdiss, htau, htauO⟩
  refine ⟨counterFiltration, counterMeasure, instIsProbCounterMeasure,
    momOracle (fun _ ↦ 1 / 4) (1 / 2), hsm, hst, hmin, hdiss, htau, htauO,
    by norm_num, by norm_num, fun N hN ↦
      ⟨hN, fun _ _ ↦ zero_lt_one, fun _ _ ↦ by norm_num,
        fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ _ _ ↦ le_rfl,
        fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ⟨1, zero_lt_one, fun _ _ ↦ by norm_num⟩⟩,
    fun _ ↦ by norm_num, isStochasticOracle_momOracle (fun _ ↦ 1 / 4) (1 / 2),
    stronglyMeasurable_const, memLp_const 0, ?_⟩
  rintro ⟨C₁, _, hC⟩
  obtain ⟨n, hn⟩ := momOracle_const_unbounded (a := 1 / 4) (β := 1 / 2) (by norm_num)
    (by norm_num) le_rfl C₁
  linarith [(hC n).1]

/-- Refutation of any $N$-independent finite-horizon bound over $n \le \sum_{i < N} S_i$ for
, using the same constant-bandwidth counterexample ($\beta = 1/2$,
$\eta_k = 1/4$, $S_t = 1$, $\eta_{\min} = \eta_{\max} = 1/4$). -/
public theorem refute_mom_general_bandwidth_uniform_horizon :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (g : ℕ → ℕ → ℝ),
      let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2) - 1
      let gradf : ℝ → ℝ := fun x ↦ x / Real.sqrt (1 + x ^ 2)
      let x₀ : ℕ → ℝ := fun _ ↦ 0
      let β : ℝ := 1 / 2
      let η : ℕ → ℝ := fun _ ↦ 1 / 4
      let S : ℕ → ℕ := fun _ ↦ 1
      let ηMin : ℕ → ℝ := fun _ ↦ 1 / 4
      let ηMax : ℕ → ℝ := fun _ ↦ 1 / 4
      IsLSmooth 1 f gradf ∧ gradf 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
        IsGeneralizedRDissipative gradf 0 1 (1 / 2) 0 1 ∧
        HasTauGrowthGrad gradf 0 0 1 ∧ HasTauGrowthGradOutside gradf 0 0 1 1 ∧
        0 < β ∧ β < 1 ∧
        (∀ N : ℕ, 0 < N → IsStageBandwidthStep η S ηMin ηMax N) ∧
        (∀ k, η k ≤ (1 - β ^ 2) / (2 * β * 1 * (1 - β + (1 - β)⁻¹))) ∧
        IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ 0 1 ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        ¬ ∃ C₁ C₂ : ℝ, ∀ N : ℕ, 0 < N → ∀ n ≤ stageStart S N,
          (∫ ω, ‖momIterate x₀ g η β n ω - 0‖ ^ 2 ∂μ ≤ C₁) ∧
          (∫ ω, (f (momIterate x₀ g η β n ω) - f 0) ∂μ ≤ C₂) := by
  obtain ⟨ℱ, μ, hμ, g, hsm, hst, hmin, hdiss, htau, htauO, hβ0, hβ1, hband, hη, hor, hx₀m, hx₀L2,
    hnot⟩ := refute_mom_general_bandwidth_all_iter
  refine ⟨ℱ, μ, hμ, g, hsm, hst, hmin, hdiss, htau, htauO, hβ0, hβ1, hband, hη, hor, hx₀m, hx₀L2,
    ?_⟩
  rintro ⟨C₁, C₂, hC⟩
  have hS : ∀ N : ℕ, stageStart (fun _ ↦ 1) N = N := fun N ↦ by
    induction N with
    | zero => rfl
    | succ k ih => rw [stageStart_succ, ih]
  exact hnot ⟨C₁, C₂, fun n ↦ hC (n + 1) (Nat.succ_pos n) n (by rw [hS]; exact Nat.le_succ n)⟩

/-! ### Standing-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for the Section 4 SGD hypotheses on $\Omega = \mathbb{N}, E = \mathbb{R}$
with nontrivial stochastic noise (`g 0 0 ≠ gradf (x₀ 0)`). -/
public theorem nonvacuity_generalized_dissipative_sgd :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (_ : IsProbabilityMeasure μ)
      (f : ℝ → ℝ) (gradf : ℝ → ℝ) (x₀ : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (η : ℕ → ℝ),
      IsLSmooth 1 f gradf ∧ gradf 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
        IsGeneralizedRDissipative gradf 0 1 (1 / 2) 0 1 ∧
        HasTauGrowthGrad gradf 0 0 1 ∧ HasTauGrowthGradOutside gradf 0 0 1 1 ∧
        IsStochasticOracle gradf (sgdIterate x₀ g η) g ℱ μ 0 1 ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        (∀ k, 0 < η k ∧ η k ≤ (1 / 2 : ℝ)) ∧ g 0 0 ≠ gradf (x₀ 0) := by
  let η : ℕ → ℝ := fun _ ↦ 1 / 2; let g := momOracle η 0
  have hxeq : sgdIterate (fun _ ↦ 0) g η = momIterate (fun _ ↦ 0) g η 0 :=
    funext fun n ↦ funext fun ω ↦ sgdIterate_eq_momIterate_zero η n ω
  rcases counterObj_standing with ⟨hsm, hst, hmin, hdiss, htau, htauO⟩
  refine ⟨counterFiltration, counterMeasure, instIsProbCounterMeasure,
    counterObj, counterGrad, fun _ ↦ 0, g, η, hsm, hst, hmin, hdiss, htau, htauO,
    by rw [hxeq]; exact isStochasticOracle_momOracle η 0,
    stronglyMeasurable_const, memLp_const 0, fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_⟩
  simp [g, momOracle, jointState, spikeNoise, spikeSign, preState, spikeMag, counterGrad]

/-- Non-vacuity witness for the Section 4 momentum SGD hypotheses on
$\Omega = \mathbb{N}, E = \mathbb{R}$ with nontrivial stochastic noise (`g 0 0 ≠ gradf (x₀ 0)`). -/
public theorem nonvacuity_generalized_dissipative_momentum :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (μ : Measure ℕ) (_ : IsProbabilityMeasure μ)
      (f : ℝ → ℝ) (gradf : ℝ → ℝ) (x₀ : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (η : ℕ → ℝ) (β : ℝ),
      IsLSmooth 1 f gradf ∧ gradf 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
        IsGeneralizedRDissipative gradf 0 1 (1 / 2) 0 1 ∧
        HasTauGrowthGrad gradf 0 0 1 ∧ HasTauGrowthGradOutside gradf 0 0 1 1 ∧
        0 < β ∧ β < 1 ∧
        (∀ N : ℕ, 0 < N → IsStageBandwidthStep η (fun _ ↦ 1) η η N) ∧
        (∀ k, 0 < η k ∧ η k ≤ (1 - β ^ 2) / (2 * β * 1 * (1 - β + (1 - β)⁻¹))) ∧
        IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ 0 1 ∧
        StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧ g 0 0 ≠ gradf (x₀ 0) := by
  let η : ℕ → ℝ := fun _ ↦ 1 / 4; let g := momOracle η (1 / 2)
  rcases counterObj_standing with ⟨hsm, hst, hmin, hdiss, htau, htauO⟩
  refine ⟨counterFiltration, counterMeasure, instIsProbCounterMeasure,
    counterObj, counterGrad, fun _ ↦ 0, g, η, 1 / 2, hsm, hst, hmin, hdiss, htau, htauO,
    by norm_num, by norm_num, fun N hN ↦
      ⟨hN, fun _ _ ↦ zero_lt_one, fun _ _ ↦ by norm_num,
        fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ _ _ ↦ le_rfl,
        fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ⟨1, zero_lt_one, fun _ _ ↦ by norm_num⟩⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, isStochasticOracle_momOracle η (1 / 2),
    stronglyMeasurable_const, memLp_const 0, ?_⟩
  simp [g, momOracle, jointState, spikeNoise, spikeSign, preState, spikeMag, counterGrad]

end Papers.arxiv_2201_10245
