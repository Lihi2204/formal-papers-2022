module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Statistics
   on bargraphs of inversion sequences of permutations", arXiv:2203.07532,
   https://arxiv.org/abs/2203.07532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2203_07532.BargraphAreaPerimeter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Generating Function and Area Totals for Bargraphs (Section 2)

Formalization of Theorem 2.2 (`\label{fxye1}`, `\label{fxy11}`) and Corollary 2.3
(lines 163--203) of Mansour and Shattuck (`arXiv:2203.07532`):

1. **Growth bounds and specializations**: `lastEntry_le_bargraphSemiPerimeter`,
   `norm_areaSperPoly_le`, `areaSperPoly_one_one_one`, and `areaSperPoly_one_one`.
2. **Theorem 2.2 (`\label{fxye1}`, `\label{fxy11}`)**: `areaSperEgf` ($f(x, y; p, q)$), formal
   coefficient identity `areaSperPoly_div_factorial_succ`, functional ODE
   `hasDerivAt_areaSperEgf_eq`, and $p = q = 1$ specializations `areaSperEgf_one_one_one`,
   `areaSperEgf_one_one`, and `hasDerivAt_areaSperEgf_one_one`.
3. **Corollary 2.3 (lines 184--203)**: `areaTotalPoly` ($Pf_m(y)$), recurrence
   `areaTotalPoly_succ`, total area formulas `areaTotalPoly_one_eq` and `totalBargraphArea_eq`,
   closed forms `areaTotalEgf_one` and `areaTotalEgf_eq` for `areaTotalEgf` ($Pf(x, y)$), and
   differential equation `hasDerivAt_areaTotalEgf_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset Filter Topology

/-! ### Auxiliary series, calculus, and combinatorial helpers -/

section Helpers

private lemma tsum_eq_zero_add_of_summable_norm {f : ℕ → ℝ} (hf : Summable fun n ↦ ‖f n‖) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ range (N + 1), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    ((hasSum_iff_tendsto_nat_of_summable_norm hf).mp hf.of_norm.hasSum).comp
      (tendsto_add_atTop_nat 1)
  have hf' : Summable fun n ↦ ‖f (n + 1)‖ := hf.comp_injective (add_left_injective 1)
  have h2 : Tendsto (fun N : ℕ ↦ f 0 + ∑ n ∈ range N, f (n + 1)) atTop
      (𝓝 (f 0 + ∑' n : ℕ, f (n + 1))) :=
    tendsto_const_nhds.add ((hasSum_iff_tendsto_nat_of_summable_norm hf').mp hf'.of_norm.hasSum)
  have heq : (fun N : ℕ ↦ ∑ n ∈ range (N + 1), f n) =
      (fun N : ℕ ↦ f 0 + ∑ n ∈ range N, f (n + 1)) := by
    ext N; exact (sum_range_succ' f N).trans (add_comm _ _)
  rw [heq] at h1; exact tendsto_nhds_unique h1 h2

private lemma tsum_sub_mul_self {c : ℕ → ℝ} {x : ℝ}
    (hc : Summable fun n : ℕ ↦ ‖c n * x ^ n‖) :
    (1 - x) * (∑' n : ℕ, c n * x ^ n) =
      c 0 + ∑' n : ℕ, (c (n + 1) - c n) * x ^ (n + 1) := by
  have hc0 : Summable fun n : ℕ ↦ c n * x ^ n := hc.of_norm
  have hc1 : Summable fun n : ℕ ↦ c (n + 1) * x ^ (n + 1) :=
    hc0.comp_injective (add_left_injective 1)
  have hcx : Summable fun n : ℕ ↦ c n * x ^ (n + 1) := by
    have : (fun n : ℕ ↦ c n * x ^ (n + 1)) = (fun n : ℕ ↦ x * (c n * x ^ n)) := by
      ext n; rw [pow_succ]; ring
    rw [this]; exact hc0.mul_left x
  have hsplit : (∑' n : ℕ, c n * x ^ n) = c 0 + ∑' n : ℕ, c (n + 1) * x ^ (n + 1) := by
    simpa [pow_zero, mul_one] using tsum_eq_zero_add_of_summable_norm hc
  calc (1 - x) * (∑' n : ℕ, c n * x ^ n)
      = (∑' n : ℕ, c n * x ^ n) - x * (∑' n : ℕ, c n * x ^ n) := by ring
    _ = (c 0 + ∑' n : ℕ, c (n + 1) * x ^ (n + 1)) - ∑' n : ℕ, c n * x ^ (n + 1) := by
        rw [← tsum_mul_left]; conv_lhs => rw [hsplit]
        congr 2; ext n; rw [pow_succ]; ring
    _ = c 0 + ∑' n : ℕ, (c (n + 1) - c n) * x ^ (n + 1) := by
        rw [add_sub_assoc, ← hc1.tsum_sub hcx]; congr 1; congr 1; ext n; ring

private lemma exists_radius_of_abs_lt_one_mul {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    ∃ r : ℝ, 0 < r ∧ x ∈ Set.Ioo (-r) r ∧ ∀ z ∈ Set.Ioo (-r) r, |z| < 1 ∧ |z * y| < 1 := by
  by_cases hy0 : y = 0
  · refine ⟨1, zero_lt_one, abs_lt.mp hx, fun z hz ↦ ?_⟩; simp [hy0, abs_lt.mpr hz]
  · have hypos : 0 < |y| := abs_pos.mpr hy0
    refine ⟨min 1 |y|⁻¹, lt_min zero_lt_one (inv_pos.mpr hypos), ?_, ?_⟩
    · rw [Set.mem_Ioo, ← abs_lt, lt_min_iff]
      exact ⟨hx, by rw [inv_eq_one_div, lt_div_iff₀ hypos, ← abs_mul]; exact hxy⟩
    · intro z hz
      have hzr := lt_min_iff.mp ((abs_lt (a := z) (b := min 1 |y|⁻¹)).mpr hz)
      refine ⟨hzr.1, ?_⟩
      rw [abs_mul]; calc |z| * |y| < |y|⁻¹ * |y| := mul_lt_mul_of_pos_right hzr.2 hypos
        _ = 1 := inv_mul_cancel₀ hypos.ne'

private lemma hasDerivAt_log_one_sub_div_one_sub {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    HasDerivAt (fun z : ℝ ↦ Real.log ((1 - z * y) / (1 - z)))
      ((1 - y) / ((1 - x) * (1 - x * y))) x := by
  have hx1 : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hxy1 : 0 < 1 - x * y := sub_pos.mpr (abs_lt.mp hxy).2
  have hnum : HasDerivAt (fun z : ℝ ↦ 1 - z * y) (-y) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).mul_const y)
  have hden : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hlog := (hnum.fun_div hden hx1.ne').log (div_pos hxy1 hx1).ne'
  convert hlog using 1; field_simp [hx1.ne', hxy1.ne']; ring

private lemma univ_inversionSequence_one :
    (Finset.univ : Finset (InversionSequence 1)) = {⊥} := by
  ext ρ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  refine ext_entry fun i ↦ ?_; fin_cases i
  rw [entry_zero ρ Nat.one_pos, entry_zero (⊥ : InversionSequence 1) Nat.one_pos]

private lemma Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_fin_succ_eq_Icc (R : Type*) [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    (∑ v : Fin k, f ((v : ℕ) + 1)) = ∑ i ∈ Finset.Icc 1 k, f i := by
  refine Finset.sum_bij (fun v _ ↦ (v : ℕ) + 1)
    (fun v _ ↦ by simp only [Finset.mem_Icc]; omega)
    (fun v₁ _ v₂ _ h ↦ by ext; omega)
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_Icc] at hi
  exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private lemma choose_succ_two (n : ℕ) :
    Nat.choose (n + 2) 2 = Nat.choose (n + 1) 2 + (n + 1) := by
  rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]; ring

private lemma sum_Icc_one_id (k : ℕ) : (∑ i ∈ Finset.Icc 1 k, i) = Nat.choose (k + 1) 2 := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, choose_succ_two]; ring

private lemma sum_Icc_one_eq_div {K : Type*} [Field K] (r : K) (hr : r ≠ 1) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, r ^ i) = (r - r ^ (k + 1)) / (1 - r) := by
  refine eq_div_of_mul_eq (sub_ne_zero.mpr hr.symm) ?_
  induction k with
  | zero => simp
  | succ m ih => rw [Icc_one_succ, Finset.sum_insert (by simp), add_mul, ih]; ring

private lemma sum_Icc_weighted_eq_div {K : Type*} [Field K] (y : K) (hy : y ≠ 1) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 (m + 1), (i : K) * y ^ i) =
      (y - ((m + 2 : ℕ) : K) * y ^ (m + 2) + ((m + 1 : ℕ) : K) * y ^ (m + 3)) /
        (1 - y) ^ 2 := by
  refine eq_div_of_mul_eq (pow_ne_zero 2 (sub_ne_zero.mpr hy.symm)) ?_
  induction m with
  | zero => simp; ring
  | succ k ih => rw [Icc_one_succ, Finset.sum_insert (by simp), add_mul, ih]; push_cast; ring

private lemma choose_two_cast (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Nat.choose (n + 1) 2 : K) = ((n + 1 : ℕ) : K) * (n : K) / 2 := by
  have hnat : Nat.choose (n + 1) 2 * 2 = (n + 1) * n := by
    rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
  have hcast : (Nat.choose (n + 1) 2 : K) * 2 = ((n + 1 : ℕ) : K) * (n : K) := by
    exact_mod_cast hnat
  rw [← hcast, mul_div_cancel_right₀ _ two_ne_zero]

private lemma summable_pow_add_one_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * r ^ m := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (((summable_pow_mul_geometric_of_norm_lt_one k hnorm).add
      (summable_pow_mul_geometric_of_norm_lt_one 0 hnorm)).mul_left ((2 : ℝ) ^ k))
  have hle : ((m + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + (m : ℝ) ^ 0) := by
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_pow, pow_zero]
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h0k : (1 : ℝ) ≤ (0 : ℝ) ^ k + 1 := by linarith [pow_nonneg (le_rfl : (0 : ℝ) ≤ 0) k]
      simpa using mul_le_mul h2k h0k zero_le_one (by positivity)
    | succ n =>
      have h2 : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc ((n + 1 + 1 : ℕ) : ℝ) ^ k ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ k :=
            pow_le_pow_left₀ (by positivity) h2 k
        _ = (2 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k := mul_pow _ _ k
        _ ≤ (2 : ℝ) ^ k * (((n + 1 : ℕ) : ℝ) ^ k + ((n + 1 : ℕ) : ℝ) ^ 0) := by gcongr; simp
  calc ((m + 1 : ℕ) : ℝ) ^ k * r ^ m
      ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + (m : ℝ) ^ 0) * r ^ m := by gcongr
    _ = (2 : ℝ) ^ k * ((m : ℝ) ^ k * r ^ m + (m : ℝ) ^ 0 * r ^ m) := by ring

private lemma summable_succ_mul_pow_succ {r : ℝ} (hr : |r| < 1) :
    Summable fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_pow_add_one_mul_geom 1 (abs_nonneg r) hr).mul_left (2 : ℝ))).of_norm
  rw [norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs, pow_one]
  have hpow : |r| ^ (m + 1) ≤ |r| ^ m := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (le_of_lt hr)
  have hm2 : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc ((m + 2 : ℕ) : ℝ) * |r| ^ (m + 1) ≤ 2 * ((m + 1 : ℕ) : ℝ) * |r| ^ m := by gcongr
    _ = 2 * (((m + 1 : ℕ) : ℝ) * |r| ^ m) := by ring

private lemma tsum_geom_shift {r : ℝ} (hr : |r| < 1) :
    (∑' m : ℕ, r ^ (m + 1)) = (1 - r)⁻¹ - 1 := by
  have h := tsum_eq_zero_add_of_summable_norm (f := fun m : ℕ ↦ r ^ m) (by
    simp_rw [norm_pow, Real.norm_eq_abs]; exact summable_geometric_of_lt_one (abs_nonneg _) hr)
  rw [(hasSum_geometric_of_abs_lt_one hr).tsum_eq, pow_zero] at h; linarith

private lemma tsum_succ_mul_pow_eq {r : ℝ} (hr : |r| < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) = (1 - r)⁻¹ ^ 2 := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hr).2)
  have hs : Summable fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * r ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_pow_add_one_mul_geom 1 (abs_nonneg r) hr)
    rw [norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs, pow_one]
  have hdiff := tsum_sub_mul_self hs
  have hsumr : Summable fun n : ℕ ↦ ‖r ^ n‖ := by
    simp_rw [norm_pow, Real.norm_eq_abs]; exact summable_geometric_of_lt_one (abs_nonneg r) hr
  have hrest :
      ((1 : ℝ) + ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * r ^ (n + 1)) =
        ∑' n : ℕ, r ^ n := by
    rw [tsum_eq_zero_add_of_summable_norm hsumr, pow_zero]; congr 1; congr 1; ext n; push_cast; ring
  rw [Nat.cast_one, hrest, (hasSum_geometric_of_abs_lt_one hr).tsum_eq] at hdiff
  calc (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n)
      = ((1 - r) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n)) / (1 - r) :=
          (mul_div_cancel_left₀ _ h1r).symm
    _ = (1 - r)⁻¹ / (1 - r) := by rw [hdiff]
    _ = (1 - r)⁻¹ ^ 2 := by ring

private lemma tsum_succ_mul_pow_succ_eq {r : ℝ} (hr : |r| < 1) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) = (1 - r)⁻¹ ^ 2 - 1 := by
  have hs : Summable fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * r ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_pow_add_one_mul_geom 1 (abs_nonneg r) hr)
    rw [norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs, pow_one]
  have h0 := tsum_eq_zero_add_of_summable_norm hs
  rw [tsum_succ_mul_pow_eq hr] at h0
  simp only [zero_add, Nat.cast_one, pow_zero, mul_one] at h0; linarith

private lemma summable_norm_egf_of_bound {c : ℕ → ℝ} {C M x : ℝ}
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hMx : M * |x| < 1)
    (hc : ∀ m : ℕ, ‖c m‖ ≤
      C * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) * M ^ (m + 1)) :
    Summable fun m : ℕ ↦ ‖c m * x ^ (m + 1) / ((m + 1).factorial : ℝ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_pow_add_one_mul_geom 3 (by positivity) hMx).mul_left C)
  rw [norm_div, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs,
    div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))]
  calc ‖c m‖ * |x| ^ (m + 1)
      ≤ C * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) * M ^ (m + 1) * |x| ^ (m + 1) := by
        gcongr; exact hc m
    _ = C * ((m + 1 : ℕ) : ℝ) ^ 3 * (M * |x|) * (M * |x|) ^ m * ((m + 1).factorial : ℝ) := by
        rw [mul_pow, pow_succ' M m, pow_succ' |x| m]; ring
    _ ≤ C * ((m + 1 : ℕ) : ℝ) ^ 3 * 1 * (M * |x|) ^ m * ((m + 1).factorial : ℝ) := by gcongr
    _ = C * (((m + 1 : ℕ) : ℝ) ^ 3 * (M * |x|) ^ m) * ((m + 1).factorial : ℝ) := by ring

private lemma hasDerivAt_egf_of_bound {c : ℕ → ℝ} {C M r₀ x : ℝ}
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hr₀pos : 0 < r₀) (hMr₀ : M * r₀ < 1) (hxr₀ : |x| < r₀)
    (hc : ∀ m : ℕ, ‖c m‖ ≤
      C * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) * M ^ (m + 1)) :
    HasDerivAt (fun z : ℝ ↦ ∑' m : ℕ, c m * z ^ (m + 1) / ((m + 1).factorial : ℝ))
      (∑' m : ℕ, c m * x ^ m / (m.factorial : ℝ)) x := by
  have hu : Summable fun m : ℕ ↦ (C * M) * (((m + 1 : ℕ) : ℝ) ^ 4 * (M * r₀) ^ m) :=
    (summable_pow_add_one_mul_geom 4 (by positivity) hMr₀).mul_left (C * M)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m z ↦ c m * z ^ (m + 1) / ((m + 1).factorial : ℝ))
    (g' := fun m z ↦ c m * z ^ m / (m.factorial : ℝ))
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) r₀).isPreconnected
    (fun m z _ ↦ ?_) (fun m z hz ↦ ?_)
    (Metric.mem_ball_self hr₀pos) (by simp [summable_zero])
    (by simpa [Metric.mem_ball, dist_zero_right] using hxr₀)
  · refine (((hasDerivAt_pow (m + 1) z).const_mul (c m)).div_const _).congr_deriv ?_
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast; field_simp [hm1, hmf]
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
    rw [norm_div, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs,
      div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
    calc ‖c m‖ * |z| ^ m
        ≤ C * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) * M ^ (m + 1) * r₀ ^ m := by
          gcongr; exact hc m
      _ = C * M * (((m + 1 : ℕ) : ℝ) ^ 4 * (M * r₀) ^ m) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, pow_succ, mul_pow]; push_cast; ring

end Helpers

/-! ### Bounds on bargraph statistics and distribution polynomials -/

section BoundsAndSpecializations

/-- For `0 < n`, the terminal 1-based entry never exceeds `bargraphSemiPerimeter ρ`. -/
theorem lastEntry_le_bargraphSemiPerimeter {n : ℕ} (hn : 0 < n) (ρ : InversionSequence n) :
    lastEntry hn ρ ≤ bargraphSemiPerimeter ρ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hle := lastEntry_le (Nat.succ_pos m) ρ
  rw [bargraphSemiPerimeter_succ_def]; omega

/-- Norm bound `‖areaSperPoly ℝ n y p q‖ ≤ n! * (max 1 |y|) ^ n` for `0 < n`, `|p| ≤ 1`,
and `|q| ≤ 1`. -/
theorem norm_areaSperPoly_le {n : ℕ} (hn : 0 < n) (y : ℝ) {p q : ℝ}
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    ‖areaSperPoly ℝ n y p q‖ ≤ (n.factorial : ℝ) * (max 1 |y|) ^ n := by
  rw [areaSperPoly_eq_sum ℝ hn y p q]
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  calc ‖∑ ρ : InversionSequence n,
          p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ * y ^ lastEntry hn ρ‖
      ≤ ∑ ρ : InversionSequence n,
          ‖p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ * y ^ lastEntry hn ρ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ : InversionSequence n, (max 1 |y|) ^ n := by
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have hp' : |p| ^ bargraphArea ρ ≤ 1 := pow_le_one₀ (abs_nonneg p) hp
        have hq' : |q| ^ bargraphSemiPerimeter ρ ≤ 1 := pow_le_one₀ (abs_nonneg q) hq
        have hy' : |y| ^ lastEntry hn ρ ≤ (max 1 |y|) ^ n :=
          le_trans (pow_le_pow_left₀ (abs_nonneg y) (le_max_right 1 |y|) _)
            (pow_le_pow_right₀ hM (lastEntry_le hn ρ))
        calc |p| ^ bargraphArea ρ * |q| ^ bargraphSemiPerimeter ρ * |y| ^ lastEntry hn ρ
            ≤ 1 * 1 * (max 1 |y|) ^ n := by gcongr
          _ = (max 1 |y|) ^ n := by ring
    _ = (n.factorial : ℝ) * (max 1 |y|) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, InversionSequence.card n, nsmul_eq_mul]

/-- Evaluating `areaSperPoly` at `y = p = q = 1` for `1 ≤ n` yields `n!`. -/
theorem areaSperPoly_one_one_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    areaSperPoly R n 1 1 1 = (n.factorial : R) := by
  rw [areaSperPoly_eval_one R (by omega)]
  simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, InversionSequence.card n,
    nsmul_eq_mul]

/-- Evaluating `areaSperPoly` at `p = q = 1` and `y ≠ 1` over a field `K` gives
$a_n(y; 1, 1) = \frac{y - y^{n+1}}{1 - y} (n - 1)!$ for `1 ≤ n`. -/
theorem areaSperPoly_one_one (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) {y : K} (hy : y ≠ 1) :
    areaSperPoly K n y 1 1 = (y - y ^ (n + 1)) / (1 - y) * ((n - 1).factorial : K) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [areaSperPoly_one]; simp only [Nat.add_sub_cancel, Nat.factorial_zero, Nat.cast_one,
        mul_one]; field_simp [h1y]; ring
    | succ k =>
      rw [areaSperPoly_succ_eq K (by omega : 2 ≤ k + 2) one_ne_zero
        (by simpa using h1y) (by simpa using h1y)]
      simp only [mul_one, one_pow, inv_one]
      rw [show k + 2 - 1 = k + 1 from rfl, areaSperPoly_one_one_one K (by omega : 1 ≤ k + 1),
        show k + 1 + 1 = k + 2 from rfl]
      field_simp [h1y]; ring

end BoundsAndSpecializations

/-! ### Exponential generating function $f(x, y; p, q)$ — Theorem 2.2 -/

section ExponentialGF

/-- Exponential generating function $f(x, y; p, q) = \sum_{n \ge 1} a_n(y; p, q) \frac{x^n}{n!}$
(Section 2, line 164). -/
noncomputable def areaSperEgf (x y p q : ℝ) : ℝ :=
  ∑' n : ℕ, areaSperPoly ℝ (n + 1) y p q * x ^ (n + 1) / ((n + 1).factorial : ℝ)

/-- Definitional unfolding of `areaSperEgf`. -/
theorem areaSperEgf_def (x y p q : ℝ) :
    areaSperEgf x y p q =
      ∑' n : ℕ, areaSperPoly ℝ (n + 1) y p q * x ^ (n + 1) / ((n + 1).factorial : ℝ) := rfl

@[simp, grind =]
theorem areaSperEgf_zero_left (y p q : ℝ) : areaSperEgf 0 y p q = 0 := by simp [areaSperEgf_def]

/-- Norm summability of `areaSperEgf x y p q` when `|p| ≤ 1`, `|q| ≤ 1`, and
`|x| < (max 1 |y|)⁻¹`. -/
theorem summable_norm_areaSperEgf {x y p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hx : |x| < (max 1 |y|)⁻¹) :
    Summable fun n : ℕ ↦
      ‖areaSperPoly ℝ (n + 1) y p q * x ^ (n + 1) / ((n + 1).factorial : ℝ)‖ := by
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have hMpos : 0 < max 1 |y| := lt_of_lt_of_le zero_lt_one hM
  have hMx : max 1 |y| * |x| < 1 := by
    calc max 1 |y| * |x| < max 1 |y| * (max 1 |y|)⁻¹ := mul_lt_mul_of_pos_left hx hMpos
      _ = 1 := mul_inv_cancel₀ hMpos.ne'
  refine summable_norm_egf_of_bound zero_le_one hM hMx fun m ↦ ?_
  have h1 : (1 : ℝ) ≤ 1 * ((m + 1 : ℕ) : ℝ) ^ 3 := by
    simpa using one_le_pow₀ (by push_cast; linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
  calc ‖areaSperPoly ℝ (m + 1) y p q‖
      ≤ 1 * ((m + 1).factorial : ℝ) * (max 1 |y|) ^ (m + 1) := by
        rw [one_mul]; exact norm_areaSperPoly_le (Nat.succ_pos m) y hp hq
    _ ≤ 1 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) * (max 1 |y|) ^ (m + 1) := by gcongr

/-- Summability of `areaSperEgf x y p q` when `|p| ≤ 1`, `|q| ≤ 1`, and `|x| < (max 1 |y|)⁻¹`. -/
theorem summable_areaSperEgf {x y p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hx : |x| < (max 1 |y|)⁻¹) :
    Summable fun n : ℕ ↦ areaSperPoly ℝ (n + 1) y p q * x ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  (summable_norm_areaSperEgf hp hq hx).of_norm

/-- Norm summability of the term-by-term derivative series of `areaSperEgf`. -/
theorem summable_norm_areaSperEgf_deriv {x y p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hx : |x| < (max 1 |y|)⁻¹) :
    Summable fun n : ℕ ↦ ‖areaSperPoly ℝ (n + 1) y p q * x ^ n / (n.factorial : ℝ)‖ := by
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have hMpos : 0 < max 1 |y| := lt_of_lt_of_le zero_lt_one hM
  have hMx : max 1 |y| * |x| < 1 := by
    calc max 1 |y| * |x| < max 1 |y| * (max 1 |y|)⁻¹ := mul_lt_mul_of_pos_left hx hMpos
      _ = 1 := mul_inv_cancel₀ hMpos.ne'
  have hfact : ∀ n : ℕ, (0 : ℝ) < (n.factorial : ℝ) := fun n ↦ by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_add_one_mul_geom 1 (by positivity) hMx).mul_left (max 1 |y|))
  rw [norm_div, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs, pow_one,
    div_le_iff₀ (hfact n)]
  calc ‖areaSperPoly ℝ (n + 1) y p q‖ * |x| ^ n
      ≤ ((n + 1).factorial : ℝ) * (max 1 |y|) ^ (n + 1) * |x| ^ n := by
        gcongr; exact norm_areaSperPoly_le (Nat.succ_pos n) y hp hq
    _ = max 1 |y| * (((n + 1 : ℕ) : ℝ) * (max 1 |y| * |x|) ^ n) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, pow_succ, mul_pow]; push_cast; ring

/-- Term-by-term derivative of `areaSperEgf` with respect to `x` on `|x| < (max 1 |y|)⁻¹`. -/
theorem hasDerivAt_areaSperEgf {x y p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hx : |x| < (max 1 |y|)⁻¹) :
    HasDerivAt (fun z ↦ areaSperEgf z y p q)
      (∑' n : ℕ, areaSperPoly ℝ (n + 1) y p q * x ^ n / (n.factorial : ℝ)) x := by
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have hMpos : 0 < max 1 |y| := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨r, hxr, hrM⟩ := exists_between hx
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  have hMr : max 1 |y| * r < 1 := by
    calc max 1 |y| * r < max 1 |y| * (max 1 |y|)⁻¹ := mul_lt_mul_of_pos_left hrM hMpos
      _ = 1 := mul_inv_cancel₀ hMpos.ne'
  refine hasDerivAt_egf_of_bound zero_le_one hM hrpos hMr hxr fun m ↦ ?_
  have h1 : (1 : ℝ) ≤ 1 * ((m + 1 : ℕ) : ℝ) ^ 3 := by
    simpa using one_le_pow₀ (by push_cast; linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
  calc ‖areaSperPoly ℝ (m + 1) y p q‖
      ≤ 1 * ((m + 1).factorial : ℝ) * (max 1 |y|) ^ (m + 1) := by
        rw [one_mul]; exact norm_areaSperPoly_le (Nat.succ_pos m) y hp hq
    _ ≤ 1 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) * (max 1 |y|) ^ (m + 1) := by gcongr

/-- Formal coefficient identity for Theorem 2.2 (`\label{fxye1}`) over any field `K` of
characteristic zero. -/
theorem areaSperPoly_div_factorial_succ (K : Type*) [Field K] [CharZero K] (m : ℕ)
    {y p q : K} (hq : q ≠ 0) (hyp : 1 - y * p ≠ 0) (hypq : 1 - y * p * q ≠ 0) :
    areaSperPoly K (m + 2) y p q / ((m + 1).factorial : K) =
      y * p * q / (1 - y * p) *
          (areaSperPoly K (m + 1) 1 p q / ((m + 1).factorial : K) -
            areaSperPoly K (m + 1) (y * p) p q / ((m + 1).factorial : K)) +
        y * p * q ^ 2 / (1 - y * p * q) *
          (areaSperPoly K (m + 1) (y * p) p q / ((m + 1).factorial : K) -
            (y * p * q) ^ (m + 2) *
              areaSperPoly K (m + 1) q⁻¹ p q / ((m + 1).factorial : K)) := by
  have hrec := areaSperPoly_succ_eq K (by omega : 2 ≤ m + 2) hq hyp hypq
  rw [show m + 2 - 1 = m + 1 from rfl] at hrec; rw [hrec]; ring

/-- **Theorem 2.2** (`\label{fxye1}`, line 170): linear first-order functional differential
equation for $f(x, y; p, q)$. -/
theorem hasDerivAt_areaSperEgf_eq {x y p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hq0 : q ≠ 0)
    (hyp : 1 - y * p ≠ 0) (hypq : 1 - y * p * q ≠ 0) (hx : |x| < (max 1 |y|)⁻¹) :
    HasDerivAt (fun z ↦ areaSperEgf z y p q)
      (y * p * q ^ 2 +
        y * p * q / (1 - y * p) * (areaSperEgf x 1 p q - areaSperEgf x (y * p) p q) +
        y * p * q ^ 2 / (1 - y * p * q) *
          (areaSperEgf x (y * p) p q - y * p * q * areaSperEgf (x * y * p * q) q⁻¹ p q)) x := by
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have hx1 : |x| < (max 1 |(1 : ℝ)|)⁻¹ := by
    simp only [abs_one, max_self, inv_one]; exact lt_of_lt_of_le hx (inv_le_one_of_one_le₀ hM)
  have hxyp : |x| < (max 1 |y * p|)⁻¹ := by
    have h1 : |y * p| ≤ |y| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg y) hp
    have hle : max 1 |y * p| ≤ max 1 |y| :=
      max_le (le_max_left 1 |y|) (le_trans h1 (le_max_right 1 |y|))
    exact lt_of_lt_of_le hx (inv_anti₀ (by positivity) hle)
  have hxqinv : |x * y * p * q| < (max 1 |q⁻¹|)⁻¹ := by
    have hqinv1 : 1 ≤ |q⁻¹| := by rw [abs_inv]; exact (one_le_inv₀ (abs_pos.mpr hq0)).mpr hq
    rw [max_eq_right hqinv1, abs_inv, inv_inv]
    calc |x * y * p * q| = |x| * |y| * |p| * |q| := by simp only [abs_mul]
      _ ≤ |x| * max 1 |y| * 1 * |q| := by gcongr; exact le_max_right 1 |y|
      _ = (max 1 |y| * |x|) * |q| := by ring
      _ < 1 * |q| := by
          gcongr; have hMpos : 0 < max 1 |y| := lt_of_lt_of_le zero_lt_one hM
          calc max 1 |y| * |x| < max 1 |y| * (max 1 |y|)⁻¹ := mul_lt_mul_of_pos_left hx hMpos
            _ = 1 := mul_inv_cancel₀ hMpos.ne'
      _ = |q| := one_mul _
  have hs1 := summable_areaSperEgf hp hq hx1
  have hsyp := summable_areaSperEgf hp hq hxyp
  have hsqinv := summable_areaSperEgf hp hq hxqinv
  refine (hasDerivAt_areaSperEgf hp hq hx).congr_deriv ?_
  rw [tsum_eq_zero_add_of_summable_norm (summable_norm_areaSperEgf_deriv hp hq hx)]
  have h0 : areaSperPoly ℝ (0 + 1) y p q * x ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ) = y * p * q ^ 2 := by
    simp [areaSperPoly_one]
  have hA := (hs1.sub hsyp).mul_left (y * p * q / (1 - y * p))
  have hB := (hsyp.sub (hsqinv.mul_left (y * p * q))).mul_left (y * p * q ^ 2 / (1 - y * p * q))
  rw [h0, areaSperEgf_def, areaSperEgf_def, areaSperEgf_def,
    ← hs1.tsum_sub hsyp, ← tsum_mul_left, ← tsum_mul_left,
    ← hsyp.tsum_sub (hsqinv.mul_left (y * p * q)), ← tsum_mul_left,
    add_assoc (y * p * q ^ 2), ← hA.tsum_add hB]
  congr 1; congr 1; ext m
  have hcoeff := areaSperPoly_div_factorial_succ ℝ m hq0 hyp hypq
  have hpow : (x * y * p * q) ^ (m + 1) = x ^ (m + 1) * (y * p * q) ^ (m + 1) := by
    rw [show x * y * p * q = x * (y * p * q) from by ring, mul_pow]
  calc areaSperPoly ℝ (m + 1 + 1) y p q * x ^ (m + 1) / ((m + 1).factorial : ℝ)
      = (areaSperPoly ℝ (m + 2) y p q / ((m + 1).factorial : ℝ)) * x ^ (m + 1) := by ring
    _ = _ := by rw [hcoeff, hpow, pow_succ (y * p * q) (m + 1)]; ring

/-- Specialization $f(x, 1; 1, 1) = \frac{x}{1 - x}$ for $|x| < 1$ (Section 2, line 182). -/
theorem areaSperEgf_one_one_one {x : ℝ} (hx : |x| < 1) :
    areaSperEgf x 1 1 1 = x / (1 - x) := by
  rw [areaSperEgf_def]
  have hterm :
      (fun n : ℕ ↦ areaSperPoly ℝ (n + 1) 1 1 1 * x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        fun n : ℕ ↦ x * x ^ n := by
    ext n
    have hfact : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [areaSperPoly_one_one_one ℝ (Nat.succ_pos n), pow_succ']
    field_simp [hfact]
  rw [hterm, tsum_mul_left, (hasSum_geometric_of_abs_lt_one hx).tsum_eq, div_eq_mul_inv]

/-- **Equation (5)** (`\label{fxy11}`, line 180):
$f(x, y; 1, 1) = \frac{y}{1 - y}\ln\frac{1-xy}{1-x}$ for $y \ne 1$, $|x| < 1$, and $|x y| < 1$. -/
theorem areaSperEgf_one_one {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    areaSperEgf x y 1 1 = y / (1 - y) * Real.log ((1 - x * y) / (1 - x)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hx1 : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hxy1 : 0 < 1 - x * y := sub_pos.mpr (abs_lt.mp hxy).2
  rw [areaSperEgf_def]
  have hterm :
      (fun n : ℕ ↦ areaSperPoly ℝ (n + 1) y 1 1 * x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        fun n : ℕ ↦
          y / (1 - y) * (x ^ (n + 1) / ((n : ℝ) + 1) -
            (x * y) ^ (n + 1) / ((n : ℝ) + 1)) := by
    ext n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [areaSperPoly_one_one ℝ (Nat.succ_pos n) hy, show n + 1 - 1 = n from rfl,
      Nat.factorial_succ]; push_cast
    rw [mul_pow, pow_succ y (n + 1)]; field_simp [h1y, hn1, hnf]
  have hsx := (Real.hasSum_pow_div_log_of_abs_lt_one hx).summable
  have hsxy := (Real.hasSum_pow_div_log_of_abs_lt_one hxy).summable
  rw [hterm, tsum_mul_left, hsx.tsum_sub hsxy,
    (Real.hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq,
    (Real.hasSum_pow_div_log_of_abs_lt_one hxy).tsum_eq, Real.log_div hxy1.ne' hx1.ne']; ring

/-- Specialized functional ODE at $p = q = 1$ (Section 2, line 176). -/
theorem hasDerivAt_areaSperEgf_one_one {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    HasDerivAt (fun z ↦ areaSperEgf z y 1 1)
      (y + y / (1 - y) * areaSperEgf x 1 1 1 - y ^ 2 / (1 - y) * areaSperEgf (x * y) 1 1 1) x := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hx1 : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hxy1 : 0 < 1 - x * y := sub_pos.mpr (abs_lt.mp hxy).2
  have hyx1 : 1 - y * x ≠ 0 := by linarith
  obtain ⟨r, _, hxIoo, hmem⟩ := exists_radius_of_abs_lt_one_mul hx hxy
  have hxeq : ∀ᶠ z in 𝓝 x, areaSperEgf z y 1 1 =
      y / (1 - y) * Real.log ((1 - z * y) / (1 - z)) := by
    filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with z hz
    obtain ⟨hz1, hzy1⟩ := hmem z hz; exact areaSperEgf_one_one hy hz1 hzy1
  have hd := (hasDerivAt_log_one_sub_div_one_sub hx hxy).const_mul (y / (1 - y))
  refine (hd.congr_of_eventuallyEq hxeq).congr_deriv ?_
  rw [areaSperEgf_one_one_one hx, areaSperEgf_one_one_one hxy]
  field_simp [h1y, hx1.ne', hxy1.ne', hyx1]; ring

end ExponentialGF

/-! ### Refined area totals $Pf_m(y)$, total area on $I_n$, and $Pf(x, y)$ — Corollary 2.3 -/

section TotalAreaCorollary

/-- Refined area polynomial $Pf_m(y) = \sum_{\rho \in I_m} \mathrm{area}(\rho) y^{\rho_m}$
for $m \ge 1$, with $Pf_0(y) = 0$ (Section 2, Corollary 2.3). -/
def areaTotalPoly (R : Type*) [CommRing R] (m : ℕ) (y : R) : R :=
  match m with
  | 0 => 0
  | k + 1 => ∑ ρ : InversionSequence (k + 1),
      (bargraphArea ρ : R) * y ^ lastEntry (Nat.succ_pos k) ρ

/-- Exponential generating function $Pf(x, y) = \sum_{m \ge 1} Pf_m(y) \frac{x^m}{m!}$
(Section 2, Corollary 2.3). -/
noncomputable def areaTotalEgf (x y : ℝ) : ℝ :=
  ∑' m : ℕ, areaTotalPoly ℝ (m + 1) y * x ^ (m + 1) / ((m + 1).factorial : ℝ)

@[simp, grind =]
theorem areaTotalPoly_zero (R : Type*) [CommRing R] (y : R) : areaTotalPoly R 0 y = 0 := rfl

/-- Polynomial recurrence for $Pf_{m+1}(y)$ over any commutative ring `R` (`m ≥ 0`). -/
theorem areaTotalPoly_succ_sum (R : Type*) [CommRing R] (m : ℕ) (y : R) :
    areaTotalPoly R (m + 1) y =
      (∑ i ∈ Finset.Icc 1 (m + 1), y ^ i) * areaTotalPoly R m 1 +
        (m.factorial : R) * ∑ i ∈ Finset.Icc 1 (m + 1), (i : R) * y ^ i := by
  cases m with
  | zero =>
    simp [areaTotalPoly, univ_inversionSequence_one, bargraphArea_def, lastEntry_def]
  | succ k =>
    simp only [areaTotalPoly]
    calc (∑ σ : InversionSequence (k + 2),
            (bargraphArea σ : R) * y ^ lastEntry (Nat.succ_pos (k + 1)) σ)
        = ∑ p : InversionSequence (k + 1) × Fin (k + 2),
            (bargraphArea (snoc p.1 p.2) : R) *
              y ^ lastEntry (Nat.succ_pos (k + 1)) (snoc p.1 p.2) :=
          Fintype.sum_equiv (snocEquiv (k + 1)) _ _ fun σ ↦ by
            simp only [snocEquiv_apply, snoc_init_lastVal]
      _ = ∑ ρ : InversionSequence (k + 1),
            ((bargraphArea ρ : R) * (∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) +
              ∑ i ∈ Finset.Icc 1 (k + 2), (i : R) * y ^ i) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          have hrow : (∑ v : Fin (k + 2),
              ((bargraphArea ρ : R) + (((v : ℕ) + 1 : ℕ) : R)) * y ^ ((v : ℕ) + 1)) =
              (bargraphArea ρ : R) * (∑ v : Fin (k + 2), y ^ ((v : ℕ) + 1)) +
                ∑ v : Fin (k + 2), (((v : ℕ) + 1 : ℕ) : R) * y ^ ((v : ℕ) + 1) := by
            simp_rw [add_mul]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [sum_fin_succ_eq_Icc R (k + 2) (fun i ↦ y ^ i),
            sum_fin_succ_eq_Icc R (k + 2) (fun i ↦ (i : R) * y ^ i)] at hrow
          rw [← hrow]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [bargraphArea_snoc, lastEntry_snoc]; push_cast; ring
      _ = (∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) *
            (∑ ρ : InversionSequence (k + 1), (bargraphArea ρ : R) * (1 : R) ^ _) +
            ((k + 1).factorial : R) * ∑ i ∈ Finset.Icc 1 (k + 2), (i : R) * y ^ i := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            InversionSequence.card (k + 1), nsmul_eq_mul]
          simp only [one_pow, mul_one]; ring

/-- Recurrence for $Pf_{m+1}(y)$ over a field `K` (`y ≠ 1`, Section 2, line 189). -/
theorem areaTotalPoly_succ (K : Type*) [Field K] (m : ℕ) {y : K} (hy : y ≠ 1) :
    areaTotalPoly K (m + 1) y =
      (y - y ^ (m + 2)) / (1 - y) * areaTotalPoly K m 1 +
        (m.factorial : K) * ∑ i ∈ Finset.Icc 1 (m + 1), (i : K) * y ^ i := by
  rw [areaTotalPoly_succ_sum, sum_Icc_one_eq_div y hy (m + 1)]

/-- **Corollary 2.3** (line 190): $Pf_m(1) = \frac{m!}{2}\left(\binom{m+2}{2} - 1\right)$. -/
theorem areaTotalPoly_one_eq (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    areaTotalPoly K m 1 = (m.factorial : K) / 2 * ((Nat.choose (m + 2) 2 : K) - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [areaTotalPoly_succ_sum, ih]
    have hsumi : (∑ i ∈ Finset.Icc 1 (k + 1), (i : K) * (1 : K) ^ i) =
        (Nat.choose (k + 2) 2 : K) := by
      have hcast : ((∑ i ∈ Finset.Icc 1 (k + 1), i : ℕ) : K) = (Nat.choose (k + 2) 2 : K) := by
        exact_mod_cast sum_Icc_one_id (k + 1)
      simpa using hcast
    rw [hsumi]
    simp only [one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [Nat.factorial_succ, choose_two_cast K (k + 1),
      show k + 1 + 2 = (k + 2) + 1 from rfl, choose_two_cast K (k + 2)]
    push_cast; ring

/-- **Corollary 2.3** (line 202): total bargraph area on $I_n$ ($n \ge 1$). -/
theorem totalBargraphArea_eq (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (∑ ρ : InversionSequence n, (bargraphArea ρ : K)) =
      (n.factorial : K) / 2 * ((Nat.choose (n + 2) 2 : K) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := areaTotalPoly_one_eq K (m + 1)
  simp only [areaTotalPoly, one_pow, mul_one] at h; exact h

/-- Closed form $Pf(x, 1) = \frac{x(2 - x)}{2(1 - x)^3}$ for $|x| < 1$. -/
theorem areaTotalEgf_one {x : ℝ} (hx : |x| < 1) :
    areaTotalEgf x 1 = x * (2 - x) / (2 * (1 - x) ^ 3) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hx).2)
  have hsum_k : ∀ k : ℕ, Summable fun m : ℕ ↦ ‖(m : ℝ) ^ k * x ^ m‖ := fun k ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_pow_add_one_mul_geom k (abs_nonneg x) hx)
    rw [norm_mul, norm_pow, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
    have hm : (m : ℝ) ^ k ≤ ((m + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by push_cast; linarith) k
    gcongr
  have h0 : (∑' m : ℕ, (m : ℝ) ^ 0 * x ^ m) = (1 - x)⁻¹ := by
    simpa using (hasSum_geometric_of_abs_lt_one hx).tsum_eq
  have hd1 := tsum_sub_mul_self (hsum_k 1)
  have h1_tail : (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 1 - (m : ℝ) ^ 1) * x ^ (m + 1)) =
      x * (1 - x)⁻¹ := by
    rw [← h0, ← tsum_mul_left]; congr 1; ext m; push_cast; rw [pow_succ]; ring
  rw [Nat.cast_zero, zero_pow one_ne_zero, zero_add, h1_tail] at hd1
  have h1 : (∑' m : ℕ, (m : ℝ) ^ 1 * x ^ m) = x * (1 - x)⁻¹ ^ 2 := by
    calc (∑' m : ℕ, (m : ℝ) ^ 1 * x ^ m)
        = ((1 - x) * ∑' m : ℕ, (m : ℝ) ^ 1 * x ^ m) / (1 - x) :=
            (mul_div_cancel_left₀ _ h1x).symm
      _ = (x * (1 - x)⁻¹) / (1 - x) := by rw [hd1]
      _ = x * (1 - x)⁻¹ ^ 2 := by ring
  have hd2 := tsum_sub_mul_self (hsum_k 2)
  have h2_tail : (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) * x ^ (m + 1)) =
      2 * x * (∑' m : ℕ, (m : ℝ) ^ 1 * x ^ m) + x * (∑' m : ℕ, (m : ℝ) ^ 0 * x ^ m) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((hsum_k 1).of_norm.mul_left (2 * x)).tsum_add
      ((hsum_k 0).of_norm.mul_left x)]
    congr 1; ext m; push_cast; rw [pow_succ]; ring
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hd2
  rw [h2_tail, h1, h0] at hd2
  have h2 : (∑' m : ℕ, (m : ℝ) ^ 2 * x ^ m) = x * (1 + x) * (1 - x)⁻¹ ^ 3 := by
    calc (∑' m : ℕ, (m : ℝ) ^ 2 * x ^ m)
        = ((1 - x) * ∑' m : ℕ, (m : ℝ) ^ 2 * x ^ m) / (1 - x) :=
            (mul_div_cancel_left₀ _ h1x).symm
      _ = (2 * x * (x * (1 - x)⁻¹ ^ 2) + x * (1 - x)⁻¹) / (1 - x) := by rw [hd2]
      _ = x * (1 + x) * (1 - x)⁻¹ ^ 3 := by field_simp [h1x]; ring
  have hterm :
      (fun m : ℕ ↦ areaTotalPoly ℝ (m + 1) 1 * x ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        fun m : ℕ ↦ (x / 4) * ((m : ℝ) ^ 2 * x ^ m) +
          ((5 * x / 4) * ((m : ℝ) ^ 1 * x ^ m) + x * ((m : ℝ) ^ 0 * x ^ m)) := by
    ext m
    have hfact : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [areaTotalPoly_one_eq ℝ (m + 1), choose_two_cast ℝ (m + 2)]
    push_cast; rw [pow_succ]; field_simp [hfact]; ring
  have hs0 := (hsum_k 0).of_norm.mul_left x
  have hs1 := (hsum_k 1).of_norm.mul_left (5 * x / 4)
  have hs2 := (hsum_k 2).of_norm.mul_left (x / 4)
  rw [areaTotalEgf, hterm, hs2.tsum_add (hs1.add hs0), hs1.tsum_add hs0,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, h2, h1, h0]
  field_simp [h1x]; ring

/-- **Corollary 2.3** (lines 198--199): closed form of $Pf(x, y)$ for $y \ne 1$, $|x| < 1$,
and $|x y| < 1$. -/
theorem areaTotalEgf_eq {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    areaTotalEgf x y =
      y * (1 + y) / (2 * (1 - y) ^ 2) * Real.log ((1 - x * y) / (1 - x)) +
        (4 * x ^ 3 * y ^ 2 - 8 * x ^ 2 * y ^ 2 - 4 * x ^ 2 * y + 5 * x * y ^ 2 +
          8 * x * y - x - 6 * y + 2) * x * y /
        (4 * (1 - x * y) ^ 2 * (1 - x) ^ 2 * (1 - y)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hx1 : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hxy1 : 0 < 1 - x * y := sub_pos.mpr (abs_lt.mp hxy).2
  have hterm :
      (fun m : ℕ ↦ areaTotalPoly ℝ (m + 1) y * x ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        fun m : ℕ ↦
          (y * (1 + y) / (2 * (1 - y) ^ 2) *
              (x ^ (m + 1) / ((m : ℝ) + 1) - (x * y) ^ (m + 1) / ((m : ℝ) + 1)) +
            y / (4 * (1 - y)) * (((m + 2 : ℕ) : ℝ) * x ^ (m + 1))) +
          (-y / (1 - y) * (x * y) ^ (m + 1) -
            y / (4 * (1 - y)) * (((m + 2 : ℕ) : ℝ) * (x * y) ^ (m + 1))) := by
    ext m
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [areaTotalPoly_succ ℝ m hy, areaTotalPoly_one_eq ℝ m, choose_two_cast ℝ (m + 1),
      sum_Icc_weighted_eq_div y hy m, Nat.factorial_succ m, mul_pow,
      pow_succ y (m + 1), pow_succ y (m + 2)]
    push_cast; field_simp [h1y, hmf, hm1]; ring
  have hs_log_x := (Real.hasSum_pow_div_log_of_abs_lt_one hx).summable
  have hs_log_xy := (Real.hasSum_pow_div_log_of_abs_lt_one hxy).summable
  have hs_geom_xy : Summable fun m : ℕ ↦ (x * y) ^ (m + 1) :=
    (hasSum_geometric_of_abs_lt_one hxy).summable.comp_injective (add_left_injective 1)
  have h1 := (hs_log_x.sub hs_log_xy).mul_left (y * (1 + y) / (2 * (1 - y) ^ 2))
  have h2 := (summable_succ_mul_pow_succ hx).mul_left (y / (4 * (1 - y)))
  have h3 := hs_geom_xy.mul_left (-y / (1 - y))
  have h4 := (summable_succ_mul_pow_succ hxy).mul_left (y / (4 * (1 - y)))
  rw [areaTotalEgf, hterm, (h1.add h2).tsum_add (h3.sub h4), h1.tsum_add h2, h3.tsum_sub h4,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, hs_log_x.tsum_sub hs_log_xy,
    (Real.hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq,
    (Real.hasSum_pow_div_log_of_abs_lt_one hxy).tsum_eq,
    tsum_succ_mul_pow_succ_eq hx, tsum_succ_mul_pow_succ_eq hxy, tsum_geom_shift hxy,
    Real.log_div hxy1.ne' hx1.ne']
  have hyx1 : 1 - y * x ≠ 0 := by linarith
  field_simp [h1y, hx1.ne', hxy1.ne', hyx1]; ring

/-- Differential equation for $Pf(x, y)$ (Section 2, Corollary 2.3, line 187). -/
theorem hasDerivAt_areaTotalEgf_eq {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    HasDerivAt (fun z ↦ areaTotalEgf z y)
      (y / (1 - y) * areaTotalEgf x 1 - y ^ 2 / (1 - y) * areaTotalEgf (x * y) 1 +
        y / ((1 - x) * (1 - x * y) ^ 2)) x := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hx1 : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hxy1 : 0 < 1 - x * y := sub_pos.mpr (abs_lt.mp hxy).2
  obtain ⟨r, _, hxIoo, hmem⟩ := exists_radius_of_abs_lt_one_mul hx hxy
  have hxeq : ∀ᶠ z in 𝓝 x, areaTotalEgf z y =
      y * (1 + y) / (2 * (1 - y) ^ 2) * Real.log ((1 - z * y) / (1 - z)) +
        (4 * z ^ 3 * y ^ 2 - 8 * z ^ 2 * y ^ 2 - 4 * z ^ 2 * y + 5 * z * y ^ 2 +
          8 * z * y - z - 6 * y + 2) * z * y /
        (4 * (1 - z * y) ^ 2 * (1 - z) ^ 2 * (1 - y)) := by
    filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with z hz
    obtain ⟨hz1, hzy1⟩ := hmem z hz; exact areaTotalEgf_eq hy hz1 hzy1
  have hlog := (hasDerivAt_log_one_sub_div_one_sub hx hxy).const_mul
    (y * (1 + y) / (2 * (1 - y) ^ 2))
  have hnum : HasDerivAt
      (fun z : ℝ ↦ (4 * z ^ 3 * y ^ 2 - 8 * z ^ 2 * y ^ 2 - 4 * z ^ 2 * y + 5 * z * y ^ 2 +
        8 * z * y - z - 6 * y + 2) * z * y)
      (((4 * (3 * x ^ 2) * y ^ 2 - 8 * (2 * x) * y ^ 2 - 4 * (2 * x) * y + 5 * y ^ 2 +
          8 * y - 1) * x +
        (4 * x ^ 3 * y ^ 2 - 8 * x ^ 2 * y ^ 2 - 4 * x ^ 2 * y + 5 * x * y ^ 2 +
          8 * x * y - x - 6 * y + 2)) * y) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ 4 * z ^ 3 * y ^ 2 - 8 * z ^ 2 * y ^ 2 - 4 * z ^ 2 * y +
        5 * z * y ^ 2 + 8 * z * y - z - 6 * y + 2)
        (4 * (3 * x ^ 2) * y ^ 2 - 8 * (2 * x) * y ^ 2 - 4 * (2 * x) * y + 5 * y ^ 2 +
          8 * y - 1) x := by
      have hp3 := ((hasDerivAt_pow 3 x).const_mul (4 : ℝ)).mul_const (y ^ 2)
      have hp2a := ((hasDerivAt_pow 2 x).const_mul (8 : ℝ)).mul_const (y ^ 2)
      have hp2b := ((hasDerivAt_pow 2 x).const_mul (4 : ℝ)).mul_const y
      have hp1a := ((hasDerivAt_id x).const_mul (5 : ℝ)).mul_const (y ^ 2)
      have hp1b := ((hasDerivAt_id x).const_mul (8 : ℝ)).mul_const y
      refine ((((((hp3.fun_sub hp2a).fun_sub hp2b).fun_add hp1a).fun_add hp1b).fun_sub
        (hasDerivAt_id x)).fun_sub (hasDerivAt_const x (6 * y))).fun_add
        (hasDerivAt_const x (2 : ℝ)) |>.congr_deriv ?_
      push_cast; ring
    simpa [mul_assoc] using (h1.fun_mul (hasDerivAt_id x)).mul_const y
  have hden : HasDerivAt (fun z : ℝ ↦ 4 * (1 - z * y) ^ 2 * (1 - z) ^ 2 * (1 - y))
      (4 * (2 * (1 - x * y) * (-y) * (1 - x) ^ 2 +
        (1 - x * y) ^ 2 * (2 * (1 - x) * (-1))) * (1 - y)) x := by
    have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - z * y) (-y) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).mul_const y)
    have hd2 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    convert (((hd1.fun_pow 2).fun_mul (hd2.fun_pow 2)).const_mul (4 : ℝ)).mul_const (1 - y)
      using 1
    · ext z; ring
    · simp only [Nat.cast_ofNat]; ring
  have hden0 : 4 * (1 - x * y) ^ 2 * (1 - x) ^ 2 * (1 - y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 hxy1.ne'))
      (pow_ne_zero 2 hx1.ne')) h1y
  refine ((hlog.fun_add (hnum.fun_div hden hden0)).congr_of_eventuallyEq hxeq).congr_deriv ?_
  rw [areaTotalEgf_one hx, areaTotalEgf_one hxy]
  set D := 4 * (1 - x * y) ^ 4 * (1 - x) ^ 3 * (1 - y) ^ 2
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero
    (pow_ne_zero 4 hxy1.ne')) (pow_ne_zero 3 hx1.ne')) (pow_ne_zero 2 h1y)
  refine (mul_right_inj' hD).mp ?_
  have hD_eq : D = 4 * (1 - x * y) ^ 4 * (1 - x) ^ 3 * (1 - y) ^ 2 := rfl
  rw [hD_eq]; field_simp [h1y, hx1.ne', hxy1.ne']; ring

end TotalAreaCorollary

end Papers.arxiv_2203_07532
