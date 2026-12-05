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
public import Papers.arxiv_2203_07532.AreaPerimeterEgf

import Mathlib.Algebra.Order.Ring.Abs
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
# Semi-Perimeter Totals and Ordinary Generating Function for Bargraphs (Section 2)

Formalization of Corollary 2.4 (lines 205--219) and Theorem 2.7 (`\label{eqPP1}`, `\label{ogfa(n)}`,
`\label{ogfa(n)t}`, `\label{ogfa(n)te1}`, lines 261--284) of Mansour and Shattuck
(`arXiv:2203.07532`):

1. **Corollary 2.4 (lines 205--219)**: `sperTotalPoly` ($Qf_m(y)$), recurrence
   `sperTotalPoly_succ_one`, total semi-perimeter formulas `sperTotalPoly_one_eq` and
   `totalBargraphSemiPerimeter_eq`, and differential equation `hasDerivAt_sperTotalEgf_eq` for
   `sperTotalEgf` ($Qf(x, y)$).
2. **Theorem 2.7 (`\label{eqPP1}`, `\label{ogfa(n)}`, `\label{ogfa(n)t}`, `\label{ogfa(n)te1}`)**:
   `areaSperOgf` ($A(x, y; p, q)$), functional equations `areaSperOgf_func_eq`,
   `areaSperOgf_one_one_func_eq`, and `areaSperOgf_q_one_func_eq`, and $q$-series expansions
   `areaSperOgf_one_one_eq` and `areaSperOgf_q_one_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset Filter Topology

/-! ### Private series, calculus, and combinatorial helpers -/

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
      have hzr := lt_min_iff.mp (abs_lt.mpr hz)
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

private lemma choose_two_cast (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Nat.choose (n + 1) 2 : K) = ((n + 1 : ℕ) : K) * (n : K) / 2 := by
  have hnat : Nat.choose (n + 1) 2 * 2 = (n + 1) * n := by
    rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
  have hcast : (Nat.choose (n + 1) 2 : K) * 2 = ((n + 1 : ℕ) : K) * (n : K) := by
    exact_mod_cast hnat
  rw [← hcast, mul_div_cancel_right₀ _ two_ne_zero]

private lemma sum_Icc_choose_two_eq_div {K : Type*} [Field K] [CharZero K] (y : K) (hy : y ≠ 1)
    (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 (m + 2), (Nat.choose i 2 : K) * y ^ i) =
      (y ^ 2 - (Nat.choose (m + 3) 2 : K) * y ^ (m + 3) +
        (((m + 3) * (m + 1) : ℕ) : K) * y ^ (m + 4) -
        (Nat.choose (m + 2) 2 : K) * y ^ (m + 5)) / (1 - y) ^ 3 := by
  refine eq_div_of_mul_eq (pow_ne_zero 3 (sub_ne_zero.mpr hy.symm)) ?_
  induction m with
  | zero =>
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]; norm_num; ring
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), add_mul, ih,
      choose_two_cast K (k + 3), choose_two_cast K (k + 2), choose_two_cast K (k + 1)]
    push_cast; field_simp; ring

private lemma sum_Icc_choose_two (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 (m + 1), Nat.choose i 2) = Nat.choose (m + 2) 3 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]; linarith [Nat.choose_succ_succ (k + 2) 2]

private lemma summable_pow_add_one_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * r ^ m := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (((summable_pow_mul_geometric_of_norm_lt_one k hnorm).add
      (summable_pow_mul_geometric_of_norm_lt_one 0 hnorm)).mul_left ((2 : ℝ) ^ k))
  have hle : ((m + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + (m : ℝ) ^ 0) := by
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_pow, pow_zero, Nat.cast_zero]
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h0k : (0 : ℝ) ≤ (0 : ℝ) ^ k := pow_nonneg le_rfl k
      calc (1 : ℝ) = 1 * (0 + 1) := by ring
        _ ≤ (2 : ℝ) ^ k * ((0 : ℝ) ^ k + 1) :=
            mul_le_mul h2k (by linarith) (by positivity) (by positivity)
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

/-! ### Refined semi-perimeter totals $Qf_m(y)$ and Corollary 2.4 -/

section TotalSemiPerimeterCorollary

/-- Refined semi-perimeter polynomial $Qf_m(y) = \sum_{\rho \in I_m} \mathrm{sper}(\rho) y^{\rho_m}$
for $m \ge 1$, with $Qf_0(y) = 0$ (Section 2, Corollary 2.4). -/
def sperTotalPoly (R : Type*) [CommRing R] (m : ℕ) (y : R) : R :=
  match m with
  | 0 => 0
  | k + 1 => ∑ ρ : InversionSequence (k + 1),
      (bargraphSemiPerimeter ρ : R) * y ^ lastEntry (Nat.succ_pos k) ρ

/-- Exponential generating function $Qf(x, y) = \sum_{m \ge 1} Qf_m(y) \frac{x^m}{m!}$
(Section 2, Corollary 2.4). -/
noncomputable def sperTotalEgf (x y : ℝ) : ℝ :=
  ∑' m : ℕ, sperTotalPoly ℝ (m + 1) y * x ^ (m + 1) / ((m + 1).factorial : ℝ)

@[simp, grind =]
theorem sperTotalPoly_zero (R : Type*) [CommRing R] (y : R) : sperTotalPoly R 0 y = 0 := rfl

/-- Evaluation $Qf_1(y) = 2 y$ over any commutative ring `R`. -/
@[simp, grind =]
theorem sperTotalPoly_one (R : Type*) [CommRing R] (y : R) : sperTotalPoly R 1 y = 2 * y := by
  simp [sperTotalPoly, univ_inversionSequence_one, bargraphSemiPerimeter_succ_def, lastEntry_def]

private lemma sum_lastEntry_fn (R : Type*) [CommRing R] (k : ℕ) (f : ℕ → R) :
    (∑ ρ : InversionSequence (k + 1), f (lastEntry (Nat.succ_pos k) ρ)) =
      (k.factorial : R) * ∑ j ∈ Finset.Icc 1 (k + 1), f j := by
  cases k with
  | zero => simp [univ_inversionSequence_one, lastEntry_def]
  | succ m =>
    calc (∑ ρ : InversionSequence (m + 2), f (lastEntry (Nat.succ_pos (m + 1)) ρ))
        = ∑ p : InversionSequence (m + 1) × Fin (m + 2),
            f (lastEntry (Nat.succ_pos (m + 1)) (snoc p.1 p.2)) :=
          Fintype.sum_equiv (snocEquiv (m + 1)) _ _ fun ρ ↦ by
            simp only [snocEquiv_apply, snoc_init_lastVal]
      _ = ((m + 1).factorial : R) * ∑ j ∈ Finset.Icc 1 (m + 2), f j := by
          rw [Fintype.sum_prod_type]; simp_rw [lastEntry_snoc]
          rw [Finset.sum_const, Finset.card_univ, InversionSequence.card (m + 1), nsmul_eq_mul,
            sum_fin_succ_eq_Icc R (m + 2) f]

/-- Polynomial recurrence for $Qf_{k+2}(y)$ over any commutative ring `R` (`k ≥ 0`). -/
theorem sperTotalPoly_succ_sum (R : Type*) [CommRing R] (k : ℕ) (y : R) :
    sperTotalPoly R (k + 2) y =
      (∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) * sperTotalPoly R (k + 1) 1 +
        ((k + 1).factorial : R) * (∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) +
        (k.factorial : R) * ∑ i ∈ Finset.Icc 1 (k + 2), (Nat.choose i 2 : R) * y ^ i := by
  simp only [sperTotalPoly]
  calc (∑ σ : InversionSequence (k + 2),
          (bargraphSemiPerimeter σ : R) * y ^ lastEntry (Nat.succ_pos (k + 1)) σ)
      = ∑ p : InversionSequence (k + 1) × Fin (k + 2),
          (bargraphSemiPerimeter (snoc p.1 p.2) : R) *
            y ^ lastEntry (Nat.succ_pos (k + 1)) (snoc p.1 p.2) :=
        Fintype.sum_equiv (snocEquiv (k + 1)) _ _ fun σ ↦ by
          simp only [snocEquiv_apply, snoc_init_lastVal]
    _ = ∑ ρ : InversionSequence (k + 1),
          (((bargraphSemiPerimeter ρ : R) + 1) * (∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) +
            ∑ i ∈ Finset.Icc 1 (k + 2), ((i - lastEntry (Nat.succ_pos k) ρ : ℕ) : R) * y ^ i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        have hrow : (∑ v : Fin (k + 2),
            (((bargraphSemiPerimeter ρ : R) + 1) +
              (((v : ℕ) + 1 - lastEntry (Nat.succ_pos k) ρ : ℕ) : R)) * y ^ ((v : ℕ) + 1)) =
            ((bargraphSemiPerimeter ρ : R) + 1) * (∑ v : Fin (k + 2), y ^ ((v : ℕ) + 1)) +
              ∑ v : Fin (k + 2),
                (((v : ℕ) + 1 - lastEntry (Nat.succ_pos k) ρ : ℕ) : R) * y ^ ((v : ℕ) + 1) := by
          simp_rw [add_mul ((bargraphSemiPerimeter ρ : R) + 1)]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_fin_succ_eq_Icc R (k + 2) (fun i ↦ y ^ i),
          sum_fin_succ_eq_Icc R (k + 2)
            (fun i ↦ ((i - lastEntry (Nat.succ_pos k) ρ : ℕ) : R) * y ^ i)] at hrow
        rw [← hrow]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [bargraphSemiPerimeter_snoc (Nat.succ_pos k), lastEntry_snoc]; push_cast; ring
    _ = (∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) *
          (∑ ρ : InversionSequence (k + 1), (bargraphSemiPerimeter ρ : R) *
            (1 : R) ^ lastEntry (Nat.succ_pos k) ρ) +
          ((k + 1).factorial : R) * (∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) +
          (k.factorial : R) * ∑ i ∈ Finset.Icc 1 (k + 2), (Nat.choose i 2 : R) * y ^ i := by
        have hpart1 :
            (∑ ρ : InversionSequence (k + 1),
              ((bargraphSemiPerimeter ρ : R) + 1) * ∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) =
              (∑ i ∈ Finset.Icc 1 (k + 2), y ^ i) *
                (∑ ρ : InversionSequence (k + 1), (bargraphSemiPerimeter ρ : R) *
                  (1 : R) ^ lastEntry (Nat.succ_pos k) ρ) +
                ((k + 1).factorial : R) * ∑ i ∈ Finset.Icc 1 (k + 2), y ^ i := by
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, InversionSequence.card (k + 1), nsmul_eq_mul, one_pow, mul_one]; ring
        have hpart2 :
            (∑ ρ : InversionSequence (k + 1),
              ∑ i ∈ Finset.Icc 1 (k + 2), ((i - lastEntry (Nat.succ_pos k) ρ : ℕ) : R) * y ^ i) =
              (k.factorial : R) * ∑ i ∈ Finset.Icc 1 (k + 2), (Nat.choose i 2 : R) * y ^ i := by
          rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
          rw [sum_lastEntry_fn R k (fun j ↦ ((i - j : ℕ) : R)), ← mul_assoc]; congr 2
          have hch : (∑ j ∈ Finset.Icc 1 (k + 1), (i - j)) = Nat.choose i 2 := by
            have h1 : (∑ j ∈ Finset.Icc 1 (k + 1), (i - j)) =
                ∑ j ∈ Finset.Icc 1 (i - 1), (i - j) :=
              (Finset.sum_subset (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
                (fun j hj hnot ↦ by
                  simp only [Finset.mem_Icc, not_and_or, not_le] at hj hnot; omega)).symm
            rw [h1]
            have hbij : (∑ j ∈ Finset.Icc 1 (i - 1), (i - j)) = ∑ r ∈ Finset.Icc 1 (i - 1), r := by
              refine Finset.sum_bij (fun j _ ↦ i - j)
                (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
                (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
                (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
              simp only [Finset.mem_Icc] at hr
              exact ⟨i - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
            rw [hbij, sum_Icc_one_id (i - 1), show i - 1 + 1 = i from by omega]
          rw [← Nat.cast_sum]; congr 1
        rw [Finset.sum_add_distrib, hpart1, hpart2]

/-- **Corollary 2.4** (line 211): $Qf_{m+1}(1) = (m + 1) Qf_m(1) + \frac{1}{6}(m + 8)(m + 1)!$
for $m \ge 1$. -/
theorem sperTotalPoly_succ_one (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    sperTotalPoly K (m + 1) 1 =
      ((m + 1 : ℕ) : K) * sperTotalPoly K m 1 +
        ((m + 8 : ℕ) : K) / 6 * ((m + 1).factorial : K) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [sperTotalPoly_succ_sum]
  have hsumc : (∑ i ∈ Finset.Icc 1 (k + 2), (Nat.choose i 2 : K) * (1 : K) ^ i) =
      (Nat.choose (k + 3) 3 : K) := by
    have hcast : ((∑ i ∈ Finset.Icc 1 (k + 2), Nat.choose i 2 : ℕ) : K) =
        (Nat.choose (k + 3) 3 : K) := by exact_mod_cast sum_Icc_choose_two (k + 1)
    simpa using hcast
  have hch3 : (Nat.choose (k + 3) 3 : K) * 6 =
      ((k + 3 : ℕ) : K) * ((k + 2 : ℕ) : K) * ((k + 1 : ℕ) : K) := by
    have hnat : Nat.choose (k + 3) 3 * 6 = (k + 3) * (k + 2) * (k + 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ k + 3)
      rw [show k + 3 - 3 = k from by omega, show Nat.factorial 3 = 6 from rfl] at h1
      have h3 : (k + 3).factorial = (k + 3) * (k + 2) * (k + 1) * k.factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
      nlinarith [Nat.factorial_pos k]
    exact_mod_cast hnat
  have h6 : (6 : K) ≠ 0 := by norm_num
  rw [hsumc]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, eq_div_of_mul_eq h6 hch3]
  push_cast; field_simp [h6]; ring

/-- **Corollary 2.4** (line 213): $Qf_m(1) = \frac{1}{12}(m^2 + 15m + 8)m!$ for $m \ge 1$. -/
theorem sperTotalPoly_one_eq (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    sperTotalPoly K m 1 =
      (((m : K) ^ 2 + 15 * (m : K) + 8) / 12) * (m.factorial : K) := by
  induction m, hm using Nat.le_induction with
  | base => rw [sperTotalPoly_one]; norm_num
  | succ k hk ih =>
    rw [sperTotalPoly_succ_one K hk, ih, Nat.factorial_succ]; push_cast; field_simp; ring

/-- **Corollary 2.4** (line 218): total bargraph semi-perimeter on $I_n$ ($n \ge 1$). -/
theorem totalBargraphSemiPerimeter_eq (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (∑ ρ : InversionSequence n, (bargraphSemiPerimeter ρ : K)) =
      (((n : K) ^ 2 + 15 * (n : K) + 8) / 12) * (n.factorial : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := sperTotalPoly_one_eq K (Nat.succ_pos m)
  simp only [sperTotalPoly, one_pow, mul_one] at h; exact h

private lemma norm_sperTotalPoly_le (m : ℕ) (y : ℝ) :
    ‖sperTotalPoly ℝ (m + 1) y‖ ≤
      2 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) * (max 1 |y|) ^ (m + 1) := by
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have hsum : (∑ ρ : InversionSequence (m + 1), (bargraphSemiPerimeter ρ : ℝ)) ≤
      2 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) := by
    rw [totalBargraphSemiPerimeter_eq ℝ (Nat.succ_pos m), Nat.succ_eq_add_one]; push_cast
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hfact : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
    nlinarith [sq_nonneg (m : ℝ), pow_nonneg hm 3]
  calc ‖sperTotalPoly ℝ (m + 1) y‖
      ≤ ∑ ρ : InversionSequence (m + 1),
          ‖(bargraphSemiPerimeter ρ : ℝ) * y ^ lastEntry (Nat.succ_pos m) ρ‖ := norm_sum_le _ _
    _ ≤ (∑ ρ : InversionSequence (m + 1), (bargraphSemiPerimeter ρ : ℝ)) *
          (max 1 |y|) ^ (m + 1) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ρ _ ↦ ?_
        rw [norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs]; gcongr
        exact le_trans (pow_le_pow_left₀ (abs_nonneg y) (le_max_right 1 |y|) _)
          (pow_le_pow_right₀ hM (lastEntry_le (Nat.succ_pos m) ρ))
    _ ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) * (max 1 |y|) ^ (m + 1) := by gcongr

private lemma sperTotalEgf_term_decomp {x y : ℝ} (hy : y ≠ 1) (m : ℕ) :
    sperTotalPoly ℝ (m + 2) y * x ^ (m + 1) / ((m + 1).factorial : ℝ) =
      (y / (1 - y) * (sperTotalPoly ℝ (m + 1) 1 * x ^ (m + 1) / ((m + 1).factorial : ℝ)) -
        y ^ 2 / (1 - y) *
          (sperTotalPoly ℝ (m + 1) 1 * (x * y) ^ (m + 1) / ((m + 1).factorial : ℝ))) +
      ((y / (1 - y) * x ^ (m + 1) - y ^ 2 / (1 - y) * (x * y) ^ (m + 1)) +
        (y ^ 2 / (1 - y) ^ 3 *
            (x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) - (x * y) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) -
          (y ^ 2 / (1 - y) ^ 2 * (x * y) ^ (m + 1) +
            y ^ 2 / (2 * (1 - y)) * (((m + 2 : ℕ) : ℝ) * (x * y) ^ (m + 1))))) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sperTotalPoly_succ_sum ℝ m y, sum_Icc_one_eq_div y hy (m + 2),
    sum_Icc_choose_two_eq_div y hy m, choose_two_cast ℝ (m + 2), choose_two_cast ℝ (m + 1),
    Nat.factorial_succ m, mul_pow, show m + 2 + 1 = m + 3 from by omega,
    show m + 1 + 1 = m + 2 from by omega, pow_succ y (m + 3), pow_succ y (m + 4)]
  push_cast; field_simp [h1y, hmf, hm1]; ring

private lemma sperTotalEgf_deriv_algebra_rem {x y : ℝ} (hy : y ≠ 1) (hx : x ≠ 1)
    (hxy : x * y ≠ 1) :
    2 * y + (y / (1 - y) * (x / (1 - x)) - y ^ 2 / (1 - y) * (x * y / (1 - x * y)) -
      (y ^ 2 / (1 - y) ^ 2 * (x * y / (1 - x * y)) +
        y ^ 2 / (2 * (1 - y)) * (x * y * (2 - x * y) / (1 - x * y) ^ 2))) =
    -((2 * (x - 2) - 2 * (2 * x ^ 2 - x - 4) * y + 2 * (x + 2) * (x ^ 2 - x - 1) * y ^ 2 -
        x * (x ^ 2 + x - 4) * y ^ 3 + x ^ 2 * (x - 1) * y ^ 4) * y /
      (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1xy : 1 - x * y ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hD : 2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ hD ?_
  have hc1 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) *
      (y / (1 - y) * (x / (1 - x))) = 2 * (1 - y) * (1 - x * y) ^ 2 * x * y := by
    rw [div_mul_div_comm, ← mul_div_assoc]
    have h1 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) * (y * x) =
        (2 * (1 - y) * (1 - x * y) ^ 2 * x * y) * ((1 - y) * (1 - x)) := by ring
    rw [h1, mul_div_cancel_right₀ _ (mul_ne_zero h1y h1x)]
  have hc2 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) *
      (y ^ 2 / (1 - y) * (x * y / (1 - x * y))) =
      2 * (1 - y) * (1 - x) * (1 - x * y) * x * y ^ 3 := by
    rw [div_mul_div_comm, ← mul_div_assoc]
    have h1 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) * (y ^ 2 * (x * y)) =
        (2 * (1 - y) * (1 - x) * (1 - x * y) * x * y ^ 3) * ((1 - y) * (1 - x * y)) := by ring
    rw [h1, mul_div_cancel_right₀ _ (mul_ne_zero h1y h1xy)]
  have hc3 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) *
      (y ^ 2 / (1 - y) ^ 2 * (x * y / (1 - x * y))) =
      2 * (1 - x) * (1 - x * y) * x * y ^ 3 := by
    rw [div_mul_div_comm, ← mul_div_assoc]
    have h1 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) * (y ^ 2 * (x * y)) =
        (2 * (1 - x) * (1 - x * y) * x * y ^ 3) * ((1 - y) ^ 2 * (1 - x * y)) := by ring
    rw [h1, mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero 2 h1y) h1xy)]
  have hc4 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) *
      (y ^ 2 / (2 * (1 - y)) * (x * y * (2 - x * y) / (1 - x * y) ^ 2)) =
      (1 - y) * (1 - x) * x * y ^ 3 * (2 - x * y) := by
    rw [div_mul_div_comm, ← mul_div_assoc]
    have h1 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) * (y ^ 2 * (x * y * (2 - x * y))) =
        ((1 - y) * (1 - x) * x * y ^ 3 * (2 - x * y)) * (2 * (1 - y) * (1 - x * y) ^ 2) := by
      ring
    rw [h1, mul_div_cancel_right₀ _
      (mul_ne_zero (mul_ne_zero two_ne_zero h1y) (pow_ne_zero 2 h1xy))]
  have hc5 : (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) *
      (-((2 * (x - 2) - 2 * (2 * x ^ 2 - x - 4) * y + 2 * (x + 2) * (x ^ 2 - x - 1) * y ^ 2 -
          x * (x ^ 2 + x - 4) * y ^ 3 + x ^ 2 * (x - 1) * y ^ 4) * y /
        (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2))) =
      -((2 * (x - 2) - 2 * (2 * x ^ 2 - x - 4) * y + 2 * (x + 2) * (x ^ 2 - x - 1) * y ^ 2 -
          x * (x ^ 2 + x - 4) * y ^ 3 + x ^ 2 * (x - 1) * y ^ 4) * y) := by
    rw [mul_neg, mul_div_cancel₀ _ hD]
  have hdist :
      (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) *
        (2 * y + (y / (1 - y) * (x / (1 - x)) - y ^ 2 / (1 - y) * (x * y / (1 - x * y)) -
          (y ^ 2 / (1 - y) ^ 2 * (x * y / (1 - x * y)) +
            y ^ 2 / (2 * (1 - y)) * (x * y * (2 - x * y) / (1 - x * y) ^ 2)))) =
      (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) * (2 * y) +
        (2 * (1 - y) * (1 - x * y) ^ 2 * x * y -
          2 * (1 - y) * (1 - x) * (1 - x * y) * x * y ^ 3 -
          (2 * (1 - x) * (1 - x * y) * x * y ^ 3 +
            (1 - y) * (1 - x) * x * y ^ 3 * (2 - x * y))) := by
    linear_combination hc1 - hc2 - hc3 - hc4
  rw [hdist, hc5]
  ring

private lemma sperTotalEgf_deriv_algebra {x y S1 Sxy L : ℝ} (hy : y ≠ 1) (hx : x ≠ 1)
    (hxy : x * y ≠ 1) :
    2 * y + ((y / (1 - y) * S1 - y ^ 2 / (1 - y) * Sxy) +
      (y / (1 - y) * ((1 - x)⁻¹ - 1) - y ^ 2 / (1 - y) * ((1 - x * y)⁻¹ - 1) +
        (y ^ 2 / (1 - y) ^ 3 * L -
          (y ^ 2 / (1 - y) ^ 2 * ((1 - x * y)⁻¹ - 1) +
            y ^ 2 / (2 * (1 - y)) * ((1 - x * y)⁻¹ ^ 2 - 1))))) =
      y / (1 - y) * S1 - y ^ 2 / (1 - y) * Sxy + y ^ 2 / (1 - y) ^ 3 * L -
        (2 * (x - 2) - 2 * (2 * x ^ 2 - x - 4) * y + 2 * (x + 2) * (x ^ 2 - x - 1) * y ^ 2 -
          x * (x ^ 2 + x - 4) * y ^ 3 + x ^ 2 * (x - 1) * y ^ 4) * y /
        (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1xy : 1 - x * y ≠ 0 := sub_ne_zero.mpr hxy.symm
  have ha : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x]; ring
  have hb : (1 - x * y)⁻¹ - 1 = x * y / (1 - x * y) := by field_simp [h1xy]; ring
  have hb2 : (1 - x * y)⁻¹ ^ 2 - 1 = x * y * (2 - x * y) / (1 - x * y) ^ 2 := by
    field_simp [h1xy]; ring
  rw [ha, hb, hb2]
  calc 2 * y + ((y / (1 - y) * S1 - y ^ 2 / (1 - y) * Sxy) +
        (y / (1 - y) * (x / (1 - x)) - y ^ 2 / (1 - y) * (x * y / (1 - x * y)) +
          (y ^ 2 / (1 - y) ^ 3 * L -
            (y ^ 2 / (1 - y) ^ 2 * (x * y / (1 - x * y)) +
              y ^ 2 / (2 * (1 - y)) * (x * y * (2 - x * y) / (1 - x * y) ^ 2)))))
      = (y / (1 - y) * S1 - y ^ 2 / (1 - y) * Sxy + y ^ 2 / (1 - y) ^ 3 * L) +
          (2 * y + (y / (1 - y) * (x / (1 - x)) - y ^ 2 / (1 - y) * (x * y / (1 - x * y)) -
            (y ^ 2 / (1 - y) ^ 2 * (x * y / (1 - x * y)) +
              y ^ 2 / (2 * (1 - y)) * (x * y * (2 - x * y) / (1 - x * y) ^ 2)))) := by ring
    _ = _ := by rw [sperTotalEgf_deriv_algebra_rem hy hx hxy]; ring

private lemma tsum_sperTotalEgf_b {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    (∑' m : ℕ, ((y / (1 - y) * x ^ (m + 1) - y ^ 2 / (1 - y) * (x * y) ^ (m + 1)) +
      (y ^ 2 / (1 - y) ^ 3 *
          (x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) - (x * y) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) -
        (y ^ 2 / (1 - y) ^ 2 * (x * y) ^ (m + 1) +
          y ^ 2 / (2 * (1 - y)) * (((m + 2 : ℕ) : ℝ) * (x * y) ^ (m + 1)))))) =
      y / (1 - y) * ((1 - x)⁻¹ - 1) - y ^ 2 / (1 - y) * ((1 - x * y)⁻¹ - 1) +
        (y ^ 2 / (1 - y) ^ 3 * Real.log ((1 - x * y) / (1 - x)) -
          (y ^ 2 / (1 - y) ^ 2 * ((1 - x * y)⁻¹ - 1) +
            y ^ 2 / (2 * (1 - y)) * ((1 - x * y)⁻¹ ^ 2 - 1))) := by
  have hx1 : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hxy1 : 0 < 1 - x * y := sub_pos.mpr (abs_lt.mp hxy).2
  have hs_log_x := (Real.hasSum_pow_div_log_of_abs_lt_one hx).summable
  have hs_log_xy := (Real.hasSum_pow_div_log_of_abs_lt_one hxy).summable
  have hs_geom_x : Summable fun m : ℕ ↦ x ^ (m + 1) :=
    (hasSum_geometric_of_abs_lt_one hx).summable.comp_injective (add_left_injective 1)
  have hs_geom_xy : Summable fun m : ℕ ↦ (x * y) ^ (m + 1) :=
    (hasSum_geometric_of_abs_lt_one hxy).summable.comp_injective (add_left_injective 1)
  have h1 := (hs_geom_x.mul_left (y / (1 - y))).sub (hs_geom_xy.mul_left (y ^ 2 / (1 - y)))
  have h2 := (hs_log_x.sub hs_log_xy).mul_left (y ^ 2 / (1 - y) ^ 3)
  have h3a := hs_geom_xy.mul_left (y ^ 2 / (1 - y) ^ 2)
  have h3b := (summable_succ_mul_pow_succ hxy).mul_left (y ^ 2 / (2 * (1 - y)))
  have hsucc := tsum_succ_mul_pow_succ_eq hxy
  push_cast at h3b hsucc ⊢
  rw [h1.tsum_add (h2.sub (h3a.add h3b)),
    (hs_geom_x.mul_left _).tsum_sub (hs_geom_xy.mul_left _),
    h2.tsum_sub (h3a.add h3b), h3a.tsum_add h3b,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    hs_log_x.tsum_sub hs_log_xy,
    (Real.hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq,
    (Real.hasSum_pow_div_log_of_abs_lt_one hxy).tsum_eq,
    tsum_geom_shift hx, tsum_geom_shift hxy, hsucc,
    Real.log_div hxy1.ne' hx1.ne']; ring

private lemma tsum_shift_split (a₀ : ℝ) (u f g : ℕ → ℝ)
    (hsu : Summable fun m ↦ ‖u m‖) (hsf : Summable f) (hsg : Summable g)
    (hu0 : u 0 = a₀) (hstep : ∀ m : ℕ, u (m + 1) = f m + g m) :
    (∑' m : ℕ, u m) = a₀ + ((∑' m : ℕ, f m) + (∑' m : ℕ, g m)) := by
  rw [tsum_eq_zero_add_of_summable_norm hsu, hu0]
  congr 1
  calc (∑' m : ℕ, u (m + 1)) = ∑' m : ℕ, (f m + g m) := by congr 1; ext m; exact hstep m
    _ = (∑' m : ℕ, f m) + (∑' m : ℕ, g m) := hsf.tsum_add hsg

/-- Term-by-term derivative of `sperTotalEgf z y` for `|x| < 1`, `|x * y| < 1`. -/
theorem hasDerivAt_sperTotalEgf {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    HasDerivAt (fun z ↦ sperTotalEgf z y)
      (∑' m : ℕ, sperTotalPoly ℝ (m + 1) y * x ^ m / (m.factorial : ℝ)) x := by
  obtain ⟨r, _, hxIoo, hmem⟩ := exists_radius_of_abs_lt_one_mul hx hxy
  obtain ⟨r₀, hxr₀, hr₀r⟩ := exists_between (abs_lt.mpr hxIoo)
  have hr₀pos : 0 < r₀ := lt_of_le_of_lt (abs_nonneg x) hxr₀
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have hr₀M : r₀ < (max 1 |y|)⁻¹ := by
    by_cases hy1 : |y| ≤ 1
    · rw [max_eq_left hy1, inv_one]
      have h1 := (hmem r₀ ⟨by linarith, hr₀r⟩).1
      rwa [abs_of_pos hr₀pos] at h1
    · rw [not_le] at hy1
      rw [max_eq_right (le_of_lt hy1), inv_eq_one_div, lt_div_iff₀ (by positivity)]
      have h1 := (hmem r₀ ⟨by linarith, hr₀r⟩).2
      rw [abs_mul, abs_of_pos hr₀pos] at h1; exact h1
  have hMr₀ : max 1 |y| * r₀ < 1 := by
    have hMpos : 0 < max 1 |y| := lt_of_lt_of_le zero_lt_one hM
    calc max 1 |y| * r₀ < max 1 |y| * (max 1 |y|)⁻¹ := mul_lt_mul_of_pos_left hr₀M hMpos
      _ = 1 := mul_inv_cancel₀ hMpos.ne'
  refine hasDerivAt_egf_of_bound (by norm_num : (0 : ℝ) ≤ 2) hM hr₀pos hMr₀ hxr₀ fun m ↦ ?_
  simpa using norm_sperTotalPoly_le m y

private lemma summable_sperTotalEgf_deriv {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    Summable fun m : ℕ ↦ ‖sperTotalPoly ℝ (m + 1) y * x ^ m / (m.factorial : ℝ)‖ := by
  obtain ⟨r, _, hxIoo, hmem⟩ := exists_radius_of_abs_lt_one_mul hx hxy
  obtain ⟨r₀, hxr₀, hr₀r⟩ := exists_between (abs_lt.mpr hxIoo)
  have hr₀pos : 0 < r₀ := lt_of_le_of_lt (abs_nonneg x) hxr₀
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have hr₀M : r₀ < (max 1 |y|)⁻¹ := by
    by_cases hy1 : |y| ≤ 1
    · rw [max_eq_left hy1, inv_one]
      have h1 := (hmem r₀ ⟨by linarith, hr₀r⟩).1
      rwa [abs_of_pos hr₀pos] at h1
    · rw [not_le] at hy1
      rw [max_eq_right (le_of_lt hy1), inv_eq_one_div, lt_div_iff₀ (by positivity)]
      have h1 := (hmem r₀ ⟨by linarith, hr₀r⟩).2
      rw [abs_mul, abs_of_pos hr₀pos] at h1; exact h1
  have hMr₀ : max 1 |y| * r₀ < 1 := by
    have hMpos : 0 < max 1 |y| := lt_of_lt_of_le zero_lt_one hM
    calc max 1 |y| * r₀ < max 1 |y| * (max 1 |y|)⁻¹ := mul_lt_mul_of_pos_left hr₀M hMpos
      _ = 1 := mul_inv_cancel₀ hMpos.ne'
  have hMx : max 1 |y| * |x| < 1 := by
    calc max 1 |y| * |x| < max 1 |y| * r₀ := mul_lt_mul_of_pos_left hxr₀ (by positivity)
      _ < 1 := hMr₀
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_pow_add_one_mul_geom 4 (by positivity) hMx).mul_left (2 * max 1 |y|))
  rw [norm_div, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs,
    div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
  calc ‖sperTotalPoly ℝ (m + 1) y‖ * |x| ^ m
      ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1).factorial : ℝ) *
          (max 1 |y|) ^ (m + 1) * |x| ^ m := by gcongr; exact norm_sperTotalPoly_le m y
    _ = 2 * max 1 |y| * (((m + 1 : ℕ) : ℝ) ^ 4 * (max 1 |y| * |x|) ^ m) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, pow_succ, mul_pow]; push_cast; ring

private lemma summable_sperTotalEgf_b {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    Summable fun m : ℕ ↦
      (y / (1 - y) * x ^ (m + 1) - y ^ 2 / (1 - y) * (x * y) ^ (m + 1)) +
        (y ^ 2 / (1 - y) ^ 3 *
            (x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) - (x * y) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) -
          (y ^ 2 / (1 - y) ^ 2 * (x * y) ^ (m + 1) +
            y ^ 2 / (2 * (1 - y)) * (((m + 2 : ℕ) : ℝ) * (x * y) ^ (m + 1)))) := by
  have hs_log_x := (Real.hasSum_pow_div_log_of_abs_lt_one hx).summable
  have hs_log_xy := (Real.hasSum_pow_div_log_of_abs_lt_one hxy).summable
  have hs_geom_x : Summable fun m : ℕ ↦ x ^ (m + 1) :=
    (hasSum_geometric_of_abs_lt_one hx).summable.comp_injective (add_left_injective 1)
  have hs_geom_xy : Summable fun m : ℕ ↦ (x * y) ^ (m + 1) :=
    (hasSum_geometric_of_abs_lt_one hxy).summable.comp_injective (add_left_injective 1)
  refine Summable.add ?_ (Summable.sub ?_ (Summable.add ?_ ?_))
  · exact (hs_geom_x.mul_left _).sub (hs_geom_xy.mul_left _)
  · push_cast; exact (hs_log_x.sub hs_log_xy).mul_left _
  · exact hs_geom_xy.mul_left _
  · have hsucc := summable_succ_mul_pow_succ hxy
    push_cast at hsucc ⊢; exact hsucc.mul_left _

/-- Differential equation for $Qf(x, y)$ (Section 2, Corollary 2.4, lines 207--208). -/
theorem hasDerivAt_sperTotalEgf_eq {x y : ℝ} (hy : y ≠ 1) (hx : |x| < 1) (hxy : |x * y| < 1) :
    HasDerivAt (fun z ↦ sperTotalEgf z y)
      (y / (1 - y) * sperTotalEgf x 1 - y ^ 2 / (1 - y) * sperTotalEgf (x * y) 1 +
        y ^ 2 / (1 - y) ^ 3 * Real.log ((1 - x * y) / (1 - x)) -
        (2 * (x - 2) - 2 * (2 * x ^ 2 - x - 4) * y + 2 * (x + 2) * (x ^ 2 - x - 1) * y ^ 2 -
          x * (x ^ 2 + x - 4) * y ^ 3 + x ^ 2 * (x - 1) * y ^ 4) * y /
        (2 * (1 - y) ^ 2 * (1 - x) * (1 - x * y) ^ 2)) x := by
  have hs1 := (summable_norm_egf_of_bound (C := 2) (M := 1) (x := x) (by norm_num) le_rfl
    (by simpa only [one_mul] using hx) (fun m ↦ by simpa using norm_sperTotalPoly_le m 1)).of_norm
  have hsxy := (summable_norm_egf_of_bound (C := 2) (M := 1) (x := x * y) (by norm_num) le_rfl
    (by simpa only [one_mul] using hxy) (fun m ↦ by simpa using norm_sperTotalPoly_le m 1)).of_norm
  have ha_sum := (hs1.mul_left (y / (1 - y))).sub (hsxy.mul_left (y ^ 2 / (1 - y)))
  have h0 : sperTotalPoly ℝ 1 y * x ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ) = 2 * y := by simp
  have ha_val :
      (∑' m : ℕ,
        (y / (1 - y) * (sperTotalPoly ℝ (m + 1) 1 * x ^ (m + 1) / ((m + 1).factorial : ℝ)) -
          y ^ 2 / (1 - y) *
            (sperTotalPoly ℝ (m + 1) 1 * (x * y) ^ (m + 1) / ((m + 1).factorial : ℝ)))) =
      y / (1 - y) * sperTotalEgf x 1 - y ^ 2 / (1 - y) * sperTotalEgf (x * y) 1 := by
    rw [(hs1.mul_left _).tsum_sub (hsxy.mul_left _), tsum_mul_left, tsum_mul_left,
      sperTotalEgf, sperTotalEgf]
  have htsum := tsum_shift_split (2 * y) _ _ _ (summable_sperTotalEgf_deriv hx hxy)
    ha_sum (summable_sperTotalEgf_b hx hxy) h0 (sperTotalEgf_term_decomp hy)
  rw [ha_val, tsum_sperTotalEgf_b hx hxy] at htsum
  exact (hasDerivAt_sperTotalEgf hx hxy).congr_deriv
    (htsum.trans (sperTotalEgf_deriv_algebra hy (abs_lt.mp hx).2.ne (abs_lt.mp hxy).2.ne))

end TotalSemiPerimeterCorollary

/-! ### Ordinary generating function $A(x, y; p, q)$ — Theorem 2.7 -/

section OrdinaryGF

/-- Ordinary generating function $A(x, y; p, q) = \sum_{n \ge 1} a_n(y; p, q) x^n$
(Section 2, line 261). -/
noncomputable def areaSperOgf (x y p q : ℝ) : ℝ :=
  ∑' n : ℕ, areaSperPoly ℝ (n + 1) y p q * x ^ (n + 1)

/-- Definitional unfolding of `areaSperOgf`. -/
theorem areaSperOgf_def (x y p q : ℝ) :
    areaSperOgf x y p q = ∑' n : ℕ, areaSperPoly ℝ (n + 1) y p q * x ^ (n + 1) := rfl

@[simp, grind =]
theorem areaSperOgf_zero_left (y p q : ℝ) : areaSperOgf 0 y p q = 0 := by simp [areaSperOgf_def]

/-- Recurrence $a_n(1; p, 1) = \frac{p(1 - p^n)}{1 - p} a_{n-1}(1; p, 1)$ for $n \ge 2$ and
`p ≠ 1`. -/
theorem areaSperPoly_succ_q_one_one (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) {p : K}
    (hp : p ≠ 1) :
    areaSperPoly K n 1 p 1 = p * (1 - p ^ n) / (1 - p) * areaSperPoly K (n - 1) 1 p 1 := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [areaSperPoly_succ_eq K hn one_ne_zero (by simpa using h1p) (by simpa using h1p)]
  simp only [one_mul, mul_one, inv_one]; ring

/-- Geometric bound `‖areaSperPoly ℝ n y p q‖ ≤ (|p| * max 1 |y| / (1 - |p|)) ^ n` for `1 ≤ n`,
`|p| < 1`, and `|q| ≤ 1`. -/
theorem norm_areaSperPoly_le_geom {n : ℕ} (hn : 1 ≤ n) (y : ℝ) {p q : ℝ}
    (hp : |p| < 1) (hq : |q| ≤ 1) :
    ‖areaSperPoly ℝ n y p q‖ ≤ (|p| * max 1 |y| / (1 - |p|)) ^ n := by
  have h1p : 0 < 1 - |p| := sub_pos.mpr hp
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have h1_bound : ∀ k : ℕ, 1 ≤ k →
      areaSperPoly ℝ k 1 |p| 1 ≤ (|p| / (1 - |p|)) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [areaSperPoly_one]; simp only [one_mul, mul_one, one_pow, pow_one]
      exact le_div_self (abs_nonneg p) h1p (by linarith [abs_nonneg p])
    | succ m hm ih =>
      rw [areaSperPoly_succ_q_one_one ℝ (by omega : 2 ≤ m + 1) hp.ne, Nat.add_sub_cancel]
      conv_rhs => rw [pow_succ']
      have hnum : |p| * (1 - |p| ^ (m + 1)) ≤ |p| * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (abs_nonneg p) (m + 1)]) (abs_nonneg p)
      have hfactor : |p| * (1 - |p| ^ (m + 1)) / (1 - |p|) ≤ |p| / (1 - |p|) := by
        simpa only [mul_one] using div_le_div_of_nonneg_right hnum h1p.le
      have hnn : 0 ≤ areaSperPoly ℝ m 1 |p| 1 := by
        rw [areaSperPoly_eval_one ℝ (by omega)]; positivity
      exact mul_le_mul hfactor ih hnn (div_nonneg (abs_nonneg p) h1p.le)
  rw [areaSperPoly_eq_sum ℝ hn y p q]
  calc ‖∑ ρ : InversionSequence n,
          p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ * y ^ lastEntry hn ρ‖
      ≤ ∑ ρ : InversionSequence n,
          ‖p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ * y ^ lastEntry hn ρ‖ :=
        norm_sum_le _ _
    _ ≤ (∑ ρ : InversionSequence n, |p| ^ bargraphArea ρ) * (max 1 |y|) ^ n := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ρ _ ↦ ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have hq' : |q| ^ bargraphSemiPerimeter ρ ≤ 1 := pow_le_one₀ (abs_nonneg q) hq
        have hy' : |y| ^ lastEntry hn ρ ≤ (max 1 |y|) ^ n :=
          le_trans (pow_le_pow_left₀ (abs_nonneg y) (le_max_right 1 |y|) _)
            (pow_le_pow_right₀ hM (lastEntry_le hn ρ))
        calc |p| ^ bargraphArea ρ * |q| ^ bargraphSemiPerimeter ρ * |y| ^ lastEntry hn ρ
            ≤ |p| ^ bargraphArea ρ * 1 * (max 1 |y|) ^ n := by gcongr
          _ = |p| ^ bargraphArea ρ * (max 1 |y|) ^ n := by ring
    _ = areaSperPoly ℝ n 1 |p| 1 * (max 1 |y|) ^ n := by
        rw [areaSperPoly_eval_one ℝ hn]; simp only [one_pow, mul_one]
    _ ≤ (|p| / (1 - |p|)) ^ n * (max 1 |y|) ^ n := by gcongr; exact h1_bound n hn
    _ = (|p| * max 1 |y| / (1 - |p|)) ^ n := by
        rw [div_pow, div_pow, div_mul_eq_mul_div, mul_pow]

/-- Norm summability of `areaSperOgf x y p q` when `|p| < 1`, `|q| ≤ 1`, and
`|x| * |p| * max 1 |y| < 1 - |p|`. -/
theorem summable_norm_areaSperOgf {x y p q : ℝ} (hp : |p| < 1) (hq : |q| ≤ 1)
    (hx : |x| * |p| * max 1 |y| < 1 - |p|) :
    Summable fun n : ℕ ↦ ‖areaSperPoly ℝ (n + 1) y p q * x ^ (n + 1)‖ := by
  have h1p : 0 < 1 - |p| := sub_pos.mpr hp
  set r := |x| * |p| * max 1 |y| / (1 - |p|)
  have hr : r < 1 := (div_lt_one h1p).mpr hx
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left r)
  rw [norm_mul, norm_pow, Real.norm_eq_abs]
  calc ‖areaSperPoly ℝ (n + 1) y p q‖ * |x| ^ (n + 1)
      ≤ (|p| * max 1 |y| / (1 - |p|)) ^ (n + 1) * |x| ^ (n + 1) := by
        gcongr; exact norm_areaSperPoly_le_geom (Nat.succ_pos n) y hp hq
    _ = r ^ (n + 1) := by dsimp only [r]; rw [← mul_pow]; congr 1; ring
    _ = r * r ^ n := pow_succ' r n

/-- **Equation (10)** (`\label{eqPP1}`, lines 263--265): functional equation for $A(x, y; p, q)$. -/
theorem areaSperOgf_func_eq {x y p q : ℝ} (hp : |p| < 1) (hq : |q| ≤ 1) (hq0 : q ≠ 0)
    (hyp : 1 - y * p ≠ 0) (hypq : 1 - y * p * q ≠ 0)
    (hx : |x| * |p| * max 1 |y| < 1 - |p|) :
    areaSperOgf x y p q =
      x * y * p * q ^ 2 +
        x * y * p * q / (1 - y * p) * (areaSperOgf x 1 p q - areaSperOgf x (y * p) p q) +
        x * y * p * q ^ 2 / (1 - y * p * q) *
          (areaSperOgf x (y * p) p q - y * p * q * areaSperOgf (x * y * p * q) q⁻¹ p q) := by
  have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
  have hx1 : |x| * |p| * max 1 |(1 : ℝ)| < 1 - |p| := by
    simp only [abs_one, max_self, mul_one]
    calc |x| * |p| = |x| * |p| * 1 := (mul_one _).symm
      _ ≤ |x| * |p| * max 1 |y| := by gcongr
      _ < 1 - |p| := hx
  have hxyp : |x| * |p| * max 1 |y * p| < 1 - |p| := by
    have h1 : |y * p| ≤ |y| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg y) (le_of_lt hp)
    have hle : max 1 |y * p| ≤ max 1 |y| :=
      max_le (le_max_left 1 |y|) (le_trans h1 (le_max_right 1 |y|))
    calc |x| * |p| * max 1 |y * p| ≤ |x| * |p| * max 1 |y| := by gcongr
      _ < 1 - |p| := hx
  have hxqinv : |x * y * p * q| * |p| * max 1 |q⁻¹| < 1 - |p| := by
    have hqinv1 : 1 ≤ |q⁻¹| := by rw [abs_inv]; exact (one_le_inv₀ (abs_pos.mpr hq0)).mpr hq
    rw [max_eq_right hqinv1, abs_inv]
    calc |x * y * p * q| * |p| * |q|⁻¹
        = |x| * |y| * |p| ^ 2 * (|q| * |q|⁻¹) := by simp only [abs_mul]; ring
      _ = |x| * |y| * |p| ^ 2 := by rw [mul_inv_cancel₀ (abs_pos.mpr hq0).ne', mul_one]
      _ ≤ |x| * max 1 |y| * (|p| * 1) := by rw [sq]; gcongr; exact le_max_right 1 |y|
      _ = |x| * |p| * max 1 |y| := by ring
      _ < 1 - |p| := hx
  have hs0 := summable_norm_areaSperOgf hp hq hx
  have hs1 := (summable_norm_areaSperOgf hp hq hx1).of_norm
  have hsyp := (summable_norm_areaSperOgf hp hq hxyp).of_norm
  have hsqinv := (summable_norm_areaSperOgf hp hq hxqinv).of_norm
  rw [areaSperOgf_def, tsum_eq_zero_add_of_summable_norm hs0]
  have h0 : areaSperPoly ℝ 1 y p q * x ^ 1 = x * y * p * q ^ 2 := by rw [areaSperPoly_one]; ring
  have hA := (hs1.sub hsyp).mul_left (x * y * p * q / (1 - y * p))
  have hB := (hsyp.sub (hsqinv.mul_left (y * p * q))).mul_left (x * y * p * q ^ 2 / (1 - y * p * q))
  rw [h0, areaSperOgf_def, areaSperOgf_def, areaSperOgf_def,
    ← hs1.tsum_sub hsyp, ← tsum_mul_left, ← tsum_mul_left,
    ← hsyp.tsum_sub (hsqinv.mul_left (y * p * q)), ← tsum_mul_left,
    add_assoc (x * y * p * q ^ 2), ← hA.tsum_add hB]
  congr 1; congr 1; ext n
  have hrec := areaSperPoly_succ_eq ℝ (by omega : 2 ≤ n + 2) hq0 hyp hypq
  rw [show n + 2 - 1 = n + 1 from rfl] at hrec
  have hpow : (x * y * p * q) ^ (n + 1) = x ^ (n + 1) * (y * p * q) ^ (n + 1) := by
    calc (x * y * p * q) ^ (n + 1) = (x * (y * p * q)) ^ (n + 1) := by ring
      _ = x ^ (n + 1) * (y * p * q) ^ (n + 1) := mul_pow _ _ _
  rw [hrec, hpow, pow_succ x (n + 1), pow_succ (y * p * q) (n + 1)]; ring

/-- Specialized functional equation for $A(x, 1; p, 1)$ (Section 2, line 268). -/
theorem areaSperOgf_one_one_func_eq {x p : ℝ} (hp : |p| < 1) (hx : |x| * |p| < 1 - |p|) :
    areaSperOgf x 1 p 1 =
      x * p * (1 - p) / (1 - p - x * p) -
        x * p ^ 2 / (1 - p - x * p) * areaSperOgf (x * p) 1 p 1 := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hp).2)
  have hden : 1 - p - x * p ≠ 0 := by
    have hlt : |x * p| < 1 - |p| := by rwa [abs_mul]
    have hle : 1 - |p| ≤ |1 - p| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) p; rwa [abs_one] at this
    intro h0; linarith [congrArg abs (sub_eq_zero.mp h0)]
  have hfe := areaSperOgf_func_eq (x := x) (y := 1) (p := p) (q := 1) hp (by norm_num) one_ne_zero
    (by simpa only [one_mul] using h1p) (by simpa only [one_mul, mul_one] using h1p)
    (by simpa only [abs_one, max_self, mul_one] using hx)
  simp only [one_mul, mul_one, one_pow, inv_one] at hfe
  have hlin : (1 - p - x * p) * areaSperOgf x 1 p 1 =
      x * p * (1 - p) - x * p ^ 2 * areaSperOgf (x * p) 1 p 1 := by
    calc (1 - p - x * p) * areaSperOgf x 1 p 1
        = (1 - p) * areaSperOgf x 1 p 1 - x * p * areaSperOgf x 1 p 1 := by ring
      _ = (1 - p) * (x * p + x * p / (1 - p) * (areaSperOgf x 1 p 1 - areaSperOgf x p p 1) +
            x * p / (1 - p) * (areaSperOgf x p p 1 - p * areaSperOgf (x * p) 1 p 1)) -
            x * p * areaSperOgf x 1 p 1 := by rw [← hfe]
      _ = x * p * (1 - p) - x * p ^ 2 * areaSperOgf (x * p) 1 p 1 := by
            field_simp [h1p]; ring
  calc areaSperOgf x 1 p 1
      = ((1 - p - x * p) * areaSperOgf x 1 p 1) / (1 - p - x * p) :=
          (mul_div_cancel_left₀ _ hden).symm
    _ = x * p * (1 - p) / (1 - p - x * p) -
          x * p ^ 2 / (1 - p - x * p) * areaSperOgf (x * p) 1 p 1 := by rw [hlin]; ring

/-- Specialized functional equation for $A(x, y; p, 1)$ (Section 2, line 275). -/
theorem areaSperOgf_q_one_func_eq {x y p : ℝ} (hp : |p| < 1) (hyp : 1 - y * p ≠ 0)
    (hx : |x| * |p| * max 1 |y| < 1 - |p|) :
    areaSperOgf x y p 1 =
      x * y * p + x * y * p / (1 - y * p) *
        (areaSperOgf x 1 p 1 - y * p * areaSperOgf (x * y * p) 1 p 1) := by
  have hfe := areaSperOgf_func_eq hp (by norm_num) one_ne_zero hyp (by simpa using hyp) hx
  simp only [mul_one, one_pow, inv_one] at hfe; rw [hfe]; ring

private lemma ogf_denom_lower_bound {x p : ℝ} (hp : |p| < 1) (i : ℕ) :
    1 - |p| - |x| * |p| ≤ |1 - p - x * p ^ (i + 1)| := by
  have hp1 : |p| ^ (i + 1) ≤ |p| := by
    rw [pow_succ']
    exact mul_le_of_le_one_right (abs_nonneg p) (pow_le_one₀ (abs_nonneg p) (le_of_lt hp))
  have h1p : 1 - |p| ≤ |1 - p| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) p; rwa [abs_one] at this
  have htri : |1 - p| - |x * p ^ (i + 1)| ≤ |1 - p - x * p ^ (i + 1)| :=
    abs_sub_abs_le_abs_sub _ _
  have hxp : |x * p ^ (i + 1)| ≤ |x| * |p| := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left hp1 (abs_nonneg x)
  linarith

private lemma ogf_prod_ne_zero {x p : ℝ} (hp : |p| < 1) (hx : |x| * |p| < 1 - |p|) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - p - x * p ^ (i + 1))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
    have := ogf_denom_lower_bound hp (x := x) i; rw [h0, abs_zero] at this; linarith

private lemma abs_mul_pow_lt_sub_one {x p : ℝ} (hp : |p| < 1) (hx : |x| * |p| < 1 - |p|) (k : ℕ) :
    |x * p ^ k| * |p| < 1 - |p| := by
  rw [abs_mul, abs_pow]
  have hpk : |p| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg p) (le_of_lt hp)
  calc |x| * |p| ^ k * |p| = (|x| * |p|) * |p| ^ k := by ring
    _ ≤ (|x| * |p|) * 1 := by gcongr
    _ < 1 - |p| := by linarith

/-- The $j$-th summand in `\eqref{ogfa(n)}` (Section 2, line 271). -/
noncomputable def ogfQSeriesTerm (x p : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * x ^ j * p ^ (j + Nat.choose (j + 2) 2) /
    ∏ i ∈ Finset.range (j + 1), (1 - p - x * p ^ (i + 1))

/-- Norm summability of `ogfQSeriesTerm x p` when `|p| < 1` and `|x| * |p| < 1 - |p|`. -/
theorem summable_norm_ogfQSeriesTerm {x p : ℝ} (hp : |p| < 1) (hx : |x| * |p| < 1 - |p|) :
    Summable fun j : ℕ ↦ ‖ogfQSeriesTerm x p j‖ := by
  set δ := 1 - |p| - |x| * |p|
  have hδ : 0 < δ := sub_pos.mpr hx
  have htend : Tendsto (fun j : ℕ ↦ |x| * |p| ^ (j + 3)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |x|)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg p) hp).comp (tendsto_add_atTop_nat 3))
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ)
  have hstep : ∀ k : ℕ, ‖ogfQSeriesTerm x p (J + k)‖ ≤
      ‖ogfQSeriesTerm x p J‖ * ((1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hJm := hJ (J + m) (Nat.le_add_right J m)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hJm
      have hden0 := ogf_prod_ne_zero hp hx (J + m + 1)
      have hlast0 : 1 - p - x * p ^ (J + m + 2) ≠ 0 := fun h0 ↦ by
        have := ogf_denom_lower_bound hp (x := x) (J + m + 1); rw [h0, abs_zero] at this; linarith
      have hratio : ‖ogfQSeriesTerm x p (J + (m + 1))‖ ≤
          (1 / 2 : ℝ) * ‖ogfQSeriesTerm x p (J + m)‖ := by
        have hrel : ogfQSeriesTerm x p (J + (m + 1)) =
            (-x * p ^ (J + m + 3) / (1 - p - x * p ^ (J + m + 2))) *
              ogfQSeriesTerm x p (J + m) := by
          dsimp only [ogfQSeriesTerm]
          rw [show J + (m + 1) = J + m + 1 from by omega, Finset.prod_range_succ,
            choose_succ_two (J + m + 1), pow_succ (-1 : ℝ) (J + m), pow_succ x (J + m),
            show J + m + 1 + (Nat.choose (J + m + 2) 2 + (J + m + 2)) =
              (J + m + Nat.choose (J + m + 2) 2) + (J + m + 3) from by ring, pow_add]
          field_simp [hden0, hlast0]; ring
        rw [hrel, norm_mul, norm_div, norm_mul, norm_neg, norm_pow, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 := ogf_denom_lower_bound hp (x := x) (J + m + 1)
        have h1 : |x| * |p| ^ (J + m + 3) / |1 - p - x * p ^ (J + m + 2)| ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      calc ‖ogfQSeriesTerm x p (J + (m + 1))‖
          ≤ (1 / 2 : ℝ) * ‖ogfQSeriesTerm x p (J + m)‖ := hratio
        _ ≤ (1 / 2 : ℝ) * (‖ogfQSeriesTerm x p J‖ * (1 / 2 : ℝ) ^ m) := by gcongr
        _ = ‖ogfQSeriesTerm x p J‖ * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
  rw [← summable_nat_add_iff J]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa only [add_comm k J] using hstep k)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _)

private lemma norm_areaSperOgf_one_one_le {z p : ℝ} (hp : |p| < 1) (hz : |z| * |p| < 1 - |p|) :
    ‖areaSperOgf z 1 p 1‖ ≤ |z| * |p| / (1 - |p| - |z| * |p|) := by
  have h1p : 0 < 1 - |p| := sub_pos.mpr hp
  have hδ : 0 < 1 - |p| - |z| * |p| := sub_pos.mpr hz
  have hzk : |z| * |p| * max 1 |(1 : ℝ)| < 1 - |p| := by simpa using hz
  have hr : |z| * |p| / (1 - |p|) < 1 := (div_lt_one h1p).mpr hz
  have hsum_r : Summable fun m : ℕ ↦ (|z| * |p| / (1 - |p|)) * (|z| * |p| / (1 - |p|)) ^ m :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  rw [areaSperOgf_def]
  calc ‖∑' m : ℕ, areaSperPoly ℝ (m + 1) 1 p 1 * z ^ (m + 1)‖
      ≤ ∑' m : ℕ, ‖areaSperPoly ℝ (m + 1) 1 p 1 * z ^ (m + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_areaSperOgf hp (by norm_num) hzk)
    _ ≤ ∑' m : ℕ, (|z| * |p| / (1 - |p|)) * (|z| * |p| / (1 - |p|)) ^ m := by
        refine (summable_norm_areaSperOgf hp (by norm_num) hzk).tsum_le_tsum (fun m ↦ ?_) hsum_r
        rw [norm_mul, norm_pow, Real.norm_eq_abs]
        calc ‖areaSperPoly ℝ (m + 1) 1 p 1‖ * |z| ^ (m + 1)
            ≤ (|p| * max 1 |(1 : ℝ)| / (1 - |p|)) ^ (m + 1) * |z| ^ (m + 1) := by
              gcongr; exact norm_areaSperPoly_le_geom (Nat.succ_pos m) 1 hp (by norm_num)
          _ = (|z| * |p| / (1 - |p|)) * (|z| * |p| / (1 - |p|)) ^ m := by
              simp only [abs_one, max_self, mul_one]; rw [← mul_pow, pow_succ']; ring
    _ = (|z| * |p| / (1 - |p|)) * (1 - |z| * |p| / (1 - |p|))⁻¹ := by
        rw [tsum_mul_left, (hasSum_geometric_of_lt_one (by positivity) hr).tsum_eq]
    _ = |z| * |p| / (1 - |p| - |z| * |p|) := by field_simp [h1p.ne', hδ.ne']

/-- **Equation (11)** (`\label{ogfa(n)}`, lines 271--272): $q$-series expansion of $A(x, 1; p, 1)$
for $|p| < 1$ and $|x| |p| < 1 - |p|$. -/
theorem areaSperOgf_one_one_eq {x p : ℝ} (hp : |p| < 1) (hx : |x| * |p| < 1 - |p|) :
    areaSperOgf x 1 p 1 =
      x * (1 - p) * ∑' j : ℕ,
        (-1 : ℝ) ^ j * x ^ j * p ^ (j + Nat.choose (j + 2) 2) /
          ∏ i ∈ Finset.range (j + 1), (1 - p - x * p ^ (i + 1)) := by
  set δ := 1 - |p| - |x| * |p|
  have hδ : 0 < δ := sub_pos.mpr hx
  have hiter : ∀ N : ℕ, 1 ≤ N →
      areaSperOgf x 1 p 1 =
        x * (1 - p) * (∑ j ∈ Finset.range N, ogfQSeriesTerm x p j) +
          (-1 : ℝ) ^ N * x ^ N * p ^ (N + Nat.choose (N + 1) 2) /
            (∏ i ∈ Finset.range N, (1 - p - x * p ^ (i + 1))) *
            areaSperOgf (x * p ^ N) 1 p 1 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      dsimp only [ogfQSeriesTerm]
      simp only [Finset.range_one, Finset.sum_singleton, Finset.prod_singleton,
        zero_add, pow_zero, pow_one, one_mul, mul_one, Nat.choose_self]
      rw [areaSperOgf_one_one_func_eq hp hx]; ring
    | succ k hk ih =>
      have hden0 := ogf_prod_ne_zero hp hx k
      have hlast0 : 1 - p - x * p ^ (k + 1) ≠ 0 := fun h0 ↦ by
        have := ogf_denom_lower_bound hp (x := x) k; rw [h0, abs_zero] at this; linarith
      rw [ih, areaSperOgf_one_one_func_eq hp (abs_mul_pow_lt_sub_one hp hx k),
        Finset.sum_range_succ, Finset.prod_range_succ]
      dsimp only [ogfQSeriesTerm]
      rw [Finset.prod_range_succ, choose_succ_two k, pow_succ (-1 : ℝ) k, pow_succ x k,
        show k + (Nat.choose (k + 1) 2 + (k + 1)) =
          (k + Nat.choose (k + 1) 2) + (k + 1) from by ring,
        show k + 1 + (Nat.choose (k + 1) 2 + (k + 1)) =
          (k + Nat.choose (k + 1) 2) + (k + 2) from by ring,
        pow_add p _ (k + 1), pow_add p _ (k + 2),
        show x * p ^ k * p = x * p ^ (k + 1) from by rw [pow_succ]; ring]
      field_simp [hden0, hlast0]; ring
  have hsum_term := (summable_norm_ogfQSeriesTerm hp hx).of_norm
  have hlim1 : Tendsto
      (fun N : ℕ ↦ x * (1 - p) * ∑ j ∈ Finset.range (N + 1), ogfQSeriesTerm x p j) atTop
      (𝓝 (x * (1 - p) * ∑' j : ℕ, ogfQSeriesTerm x p j)) :=
    tendsto_const_nhds.mul ((hsum_term.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
  have hlim2 : Tendsto
      (fun N : ℕ ↦ (-1 : ℝ) ^ (N + 1) * x ^ (N + 1) * p ^ ((N + 1) + Nat.choose (N + 2) 2) /
        (∏ i ∈ Finset.range (N + 1), (1 - p - x * p ^ (i + 1))) *
        areaSperOgf (x * p ^ (N + 1)) 1 p 1) atTop (𝓝 0) := by
    set C := |x| * |p| / δ
    have hC0 : 0 ≤ C := by positivity
    have htendC : Tendsto (fun k : ℕ ↦ C * |p| ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg p) hp).const_mul C
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htendC 1 zero_lt_one
    have hK1 : C * |p| ^ K ≤ 1 := by
      have := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact le_of_lt this
    have hupper : Tendsto (fun N : ℕ ↦ C * |p| ^ (N + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg p) hp).comp
        (tendsto_add_atTop_nat 1)).const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    rw [eventually_atTop]; refine ⟨2 * K, fun N hN ↦ ?_⟩
    have hprod : δ ^ (N + 1) ≤ |∏ i ∈ Finset.range (N + 1), (1 - p - x * p ^ (i + 1))| := by
      rw [Finset.abs_prod]
      clear hN
      induction N with
      | zero =>
        rw [pow_one, Finset.prod_range_one]
        exact ogf_denom_lower_bound hp 0
      | succ k ih =>
        rw [pow_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (ogf_denom_lower_bound hp (k + 1)) hδ.le
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have hch_ge : K * (N + 1) ≤ Nat.choose (N + 2) 2 := by
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ N + 2)
      rw [show N + 2 - 2 = N from by omega, show Nat.factorial 2 = 2 from rfl,
        Nat.factorial_succ (N + 1), Nat.factorial_succ N] at h2
      have hcancel := Nat.mul_right_cancel (Nat.factorial_pos N)
        (by linarith : Nat.choose (N + 2) 2 * 2 * N.factorial = (N + 2) * (N + 1) * N.factorial)
      nlinarith
    have hp_exp : |p| ^ ((N + 1) + Nat.choose (N + 2) 2) ≤ |p| ^ ((N + 1) + K * (N + 1)) :=
      pow_le_pow_of_le_one (abs_nonneg p) (le_of_lt hp) (by omega)
    have hxk := abs_mul_pow_lt_sub_one hp hx (N + 1)
    have hogf_b : ‖areaSperOgf (x * p ^ (N + 1)) 1 p 1‖ ≤ C * |p| ^ (N + 1) := by
      refine le_trans (norm_areaSperOgf_one_one_le hp hxk) ?_
      have hpk : |p| ^ (N + 1) ≤ 1 := pow_le_one₀ (abs_nonneg p) (le_of_lt hp)
      rw [div_le_iff₀ (sub_pos.mpr hxk), abs_mul, abs_pow]
      have : |x| * |p| * |p| ^ (N + 1) ≤ |x| * |p| := mul_le_of_le_one_right (by positivity) hpk
      calc |x| * |p| ^ (N + 1) * |p| = C * |p| ^ (N + 1) * δ := by
            have hC_eq : C = |x| * |p| / δ := rfl
            rw [hC_eq]; field_simp [hδ.ne']
        _ ≤ C * |p| ^ (N + 1) * (1 - |p| - |x| * |p| ^ (N + 1) * |p|) := by
            gcongr; dsimp only [δ]; linarith
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hnum : |x| ^ (N + 1) * |p| ^ ((N + 1) + Nat.choose (N + 2) 2) /
        |∏ i ∈ Finset.range (N + 1), (1 - p - x * p ^ (i + 1))| ≤
        (C * |p| ^ K) ^ (N + 1) := by
      calc |x| ^ (N + 1) * |p| ^ ((N + 1) + Nat.choose (N + 2) 2) /
              |∏ i ∈ Finset.range (N + 1), (1 - p - x * p ^ (i + 1))|
          ≤ |x| ^ (N + 1) * |p| ^ ((N + 1) + K * (N + 1)) / δ ^ (N + 1) :=
            div_le_div₀ (by positivity) (by gcongr) (pow_pos hδ _) hprod
        _ = (C * |p| ^ K) ^ (N + 1) := by
            have hC_eq : C = |x| * |p| / δ := rfl
            rw [hC_eq, mul_pow, div_pow, mul_pow, pow_add, ← pow_mul]; ring
    have hCKN : (C * |p| ^ K) ^ (N + 1) ≤ 1 := pow_le_one₀ (by positivity) hK1
    calc |x| ^ (N + 1) * |p| ^ ((N + 1) + Nat.choose (N + 2) 2) /
            |∏ i ∈ Finset.range (N + 1), (1 - p - x * p ^ (i + 1))| *
            ‖areaSperOgf (x * p ^ (N + 1)) 1 p 1‖
        ≤ (C * |p| ^ K) ^ (N + 1) * (C * |p| ^ (N + 1)) :=
          mul_le_mul hnum hogf_b (norm_nonneg _) (by positivity)
      _ ≤ 1 * (C * |p| ^ (N + 1)) := by gcongr
      _ = C * |p| ^ (N + 1) := one_mul _
  have hlim := hlim1.add hlim2
  rw [add_zero] at hlim
  have heq : (fun _ : ℕ ↦ areaSperOgf x 1 p 1) =
      fun N : ℕ ↦ x * (1 - p) * (∑ j ∈ Finset.range (N + 1), ogfQSeriesTerm x p j) +
        (-1 : ℝ) ^ (N + 1) * x ^ (N + 1) * p ^ ((N + 1) + Nat.choose (N + 2) 2) /
          (∏ i ∈ Finset.range (N + 1), (1 - p - x * p ^ (i + 1))) *
          areaSperOgf (x * p ^ (N + 1)) 1 p 1 := by
    ext N; exact hiter (N + 1) (Nat.succ_pos N)
  rw [← heq] at hlim; exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **Theorem 2.7** (`\label{ogfa(n)t}`, `\label{ogfa(n)te1}`, lines 277--283): bivariate $q$-series
expansion of $A(x, y; p, 1)$ when $|p| < 1$, $|x| |p| \max(1, |y|) < 1 - |p|$, and $y p \ne 1$. -/
theorem areaSperOgf_q_one_eq {x y p : ℝ} (hp : |p| < 1) (hyp : 1 - y * p ≠ 0)
    (hx : |x| * |p| * max 1 |y| < 1 - |p|) :
    areaSperOgf x y p 1 =
      x * y * p +
        x ^ 2 * y * p * (1 - p) / (1 - y * p) *
          ((∑' j : ℕ, (-1 : ℝ) ^ j * x ^ j * p ^ (j + Nat.choose (j + 2) 2) /
              ∏ i ∈ Finset.range (j + 1), (1 - p - x * p ^ (i + 1))) -
            y ^ 2 * p ^ 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * x ^ j * y ^ j *
              p ^ (2 * j + Nat.choose (j + 2) 2) /
              ∏ i ∈ Finset.range (j + 1), (1 - p - x * y * p ^ (i + 2))) := by
  have hx1 : |x| * |p| < 1 - |p| := by
    have hM : 1 ≤ max 1 |y| := le_max_left 1 |y|
    calc |x| * |p| = |x| * |p| * 1 := (mul_one _).symm
      _ ≤ |x| * |p| * max 1 |y| := by gcongr
      _ < 1 - |p| := hx
  have hxyp : |x * y * p| * |p| < 1 - |p| := by
    calc |x * y * p| * |p| = |x| * |y| * |p| ^ 2 := by simp only [abs_mul]; ring
      _ ≤ |x| * max 1 |y| * (|p| * 1) := by rw [sq]; gcongr; exact le_max_right 1 |y|
      _ = |x| * |p| * max 1 |y| := by ring
      _ < 1 - |p| := hx
  rw [areaSperOgf_q_one_func_eq hp hyp hx,
    areaSperOgf_one_one_eq hp hx1, areaSperOgf_one_one_eq hp hxyp]
  have hshift :
      (∑' j : ℕ, (-1 : ℝ) ^ j * (x * y * p) ^ j * p ^ (j + Nat.choose (j + 2) 2) /
        ∏ i ∈ Finset.range (j + 1), (1 - p - (x * y * p) * p ^ (i + 1))) =
      ∑' j : ℕ, (-1 : ℝ) ^ j * x ^ j * y ^ j * p ^ (2 * j + Nat.choose (j + 2) 2) /
        ∏ i ∈ Finset.range (j + 1), (1 - p - x * y * p ^ (i + 2)) := by
    congr 1; ext j
    have hprod : (∏ i ∈ Finset.range (j + 1), (1 - p - (x * y * p) * p ^ (i + 1))) =
        ∏ i ∈ Finset.range (j + 1), (1 - p - x * y * p ^ (i + 2)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ' p (i + 1)]; ring
    rw [hprod]
    simp only [mul_pow, mul_assoc, ← pow_add,
      show j + (j + Nat.choose (j + 2) 2) = 2 * j + Nat.choose (j + 2) 2 from by ring]
  rw [hshift]; field_simp [hyp]

end OrdinaryGF

end Papers.arxiv_2203_07532
