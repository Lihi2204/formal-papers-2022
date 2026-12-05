module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08647.Coupling
public import Papers.arxiv_2203_08647.EigenAsymptotics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Martingale Control and $o(\sqrt{n})$ Distance Estimates (`arXiv:2203.08647`)

Formalizes the Section 4 stopping-time estimates of
`mixing_penultimate.tex` (`arXiv:2203.08647`):

* `blChainMartingale`, `blChain_prob_sup_window_gt_le` (`Proposition 4.2`, ):
  normalized first-eigenfunction martingale $M_t = f_1(X_{t \wedge T}) / f_1(k)^{t \wedge T}$ and
  Doob $L^2$ maximal inequality over a window of length $\lfloor s_n \rfloor$.
* `blTau1`, `blCoupled_prob_hit_center_gt_le`, `blCoupled_prob_tau1_gt_le` (`Lemma 4.1`,
  ): reaching $(\frac{n}{2} - \kappa_1 \sqrt{n}, \frac{n}{2} +
  \kappa_1 \sqrt{n})^2$ by time $\lfloor t_n \rfloor$.
* `blTau3`, `blCoupled_prob_tau3_gt_le` (`Lemma 4.3`, ): contracting
  $|X_t - Y_t| \le \sqrt{n} / \log \log n$ within $r_n$-windows in $\lfloor s_n \rfloor$ steps.
* `blTau4`, `blCoupled_prob_tau4_gt_le` (`Proposition 4.4`, ):
  returning to $(\frac{n}{2} - \kappa_4 \sqrt{n}, \frac{n}{2} + \kappa_4 \sqrt{n})^2$ in
  $2 \lfloor s_n \rfloor$ steps while preserving $|X_t - Y_t| \le \sqrt{n} / \log \log n$.

## Source correspondence

`mixing_penultimate.tex` (`arXiv:2203.08647`):
* Section 4 (, `Lemma 4.1`/,
  `Proposition 4.2`/, `Lemma 4.3`/,
  `Proposition 4.4`/).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2203_08647

/-! ### 1. Normalized Eigenfunction Martingale and Doob Inequality -/

/-- Normalized first-eigenfunction martingale `M_t = f_1(X_{t ∧ T}) / f_1(k)^{t ∧ T}`. -/
noncomputable def blChainMartingale (n k T t : ℕ) (ω : Fin (T + 1) → Fin (n + 1)) : ℝ :=
  let s := min t T; blEigen1 n (ω ⟨s, Nat.lt_succ_of_le (Nat.min_le_right t T)⟩) / blEigen1 n k ^ s

private lemma blEigen1_pos_of_two_mul_lt {n k : ℕ} (hk : 2 * k < n) : 0 < blEigen1 n k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hkR : 2 * (k : ℝ) < n := by exact_mod_cast hk
  rw [blEigen1_def, sub_pos, div_lt_one hn_pos]; linarith

private lemma submartingale_blChainMartingale_sq {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * k < n)
    (x₀ : Fin (n + 1)) (T : ℕ) :
    Submartingale (fun t ω ↦ blChainMartingale n k T t ω ^ 2)
      (blPathFiltration (Fin (n + 1)) T)
      (blPathMeasure (isStochasticMatrix_blMatrix n k) x₀ T) := by
  classical
  have hkn : k ≤ n := by omega
  have hfk0 : blEigen1 n k ≠ 0 := (blEigen1_pos_of_two_mul_lt hk).ne'
  have : IsProbabilityMeasure (blPathMeasure (isStochasticMatrix_blMatrix n k) x₀ T) :=
    instIsProbMeasure_blPathMeasure _ _ _
  have : IsFiniteMeasure (blPathMeasure (isStochasticMatrix_blMatrix n k) x₀ T) := inferInstance
  refine submartingale_of_setIntegral_le_succ (fun t ↦ ?_) (fun _ ↦ Integrable.of_finite)
    fun t s hs ↦ ?_
  · have hm : Measurable (fun f : Fin (T + 1) → Fin (n + 1) ↦ blChainMartingale n k T t f ^ 2) :=
      Measurable.of_discrete
    have hcomp : (fun ω ↦ blChainMartingale n k T t ω ^ 2) =
        (fun f ↦ blChainMartingale n k T t f ^ 2) ∘ blTruncPath T t := by
      ext ω; simp [blChainMartingale, blTruncPath_def, Nat.min_le_left t T]
    change StronglyMeasurable[MeasurableSpace.comap (blTruncPath T t) inferInstance] _
    rw [hcomp]; exact (hm.comp (comap_measurable _)).stronglyMeasurable
  · have hs_meas : MeasurableSet s := (blPathFiltration (Fin (n + 1)) T).le t s hs
    have hint (φ : (Fin (T + 1) → Fin (n + 1)) → ℝ) :
        Integrable φ (blPathMeasure (isStochasticMatrix_blMatrix n k) x₀ T) := Integrable.of_finite
    rw [← integral_indicator hs_meas, ← integral_indicator hs_meas,
      integral_fintype (hf := hint _), integral_fintype (hf := hint _)]
    have hreal (ω : Fin (T + 1) → Fin (n + 1)) :
        (blPathMeasure (isStochasticMatrix_blMatrix n k) x₀ T).real {ω} =
          blPathWeight (blMatrix n k) x₀ T ω := by
      rw [Measure.real, blPathMeasure_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
        blPathPMF_def, IsProbDist.toReal_toPMF_apply]
    simp_rw [hreal]; simp only [smul_eq_mul, Set.indicator_apply]
    by_cases ht : t < T
    · have hs_indep (ω ω' : Fin (T + 1) → Fin (n + 1))
          (hω : ∀ i : Fin (T + 1), (i : ℕ) ≤ t → ω i = ω' i) :
          (if ω ∈ s then (1 : ℝ) else 0) = (if ω' ∈ s then 1 else 0) := by
        obtain ⟨B, _, rfl⟩ := hs
        have heq : blTruncPath T t ω = blTruncPath T t ω' := funext fun i ↦ by
          rw [blTruncPath_def, blTruncPath_def]
          split_ifs with hi; exacts [hω i hi, hω 0 (Nat.zero_le t)]
        simp only [Set.mem_preimage, heq]
      have hrew1 (ω : Fin (T + 1) → Fin (n + 1)) :
          (if ω ∈ s then blChainMartingale n k T (t + 1) ω ^ 2 else 0) =
          ((if ω ∈ s then (1 : ℝ) else 0) / blEigen1 n k ^ (2 * (t + 1))) *
            blEigen1 n (ω ⟨t + 1, by omega⟩) ^ 2 := by
        dsimp only [blChainMartingale]; simp only [Nat.min_eq_left ht, Nat.succ_eq_add_one]
        split_ifs <;> ring
      have hrew0 (ω : Fin (T + 1) → Fin (n + 1)) :
          (if ω ∈ s then blChainMartingale n k T t ω ^ 2 else 0) =
          ((if ω ∈ s then (1 : ℝ) else 0) / blEigen1 n k ^ (2 * (t + 1))) *
            (blEigen1 n k ^ 2 * blEigen1 n (ω ⟨t, by omega⟩) ^ 2) := by
        dsimp only [blChainMartingale]; simp only [Nat.min_eq_left ht.le]
        split_ifs
        · field_simp [pow_ne_zero _ hfk0]; ring
        · simp
      simp_rw [hrew1, hrew0]
      rw [blPathWeight_step_expectation (isStochasticMatrix_blMatrix n k) x₀ ht
        (fun ω ω' hω ↦ by rw [hs_indep ω ω' hω]) (fun y ↦ blEigen1 n y ^ 2)]
      refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_
          (div_nonneg (by split_ifs <;> norm_num) (pow_pos (blEigen1_pos_of_two_mul_lt hk) _).le))
        ((isProbDist_blPathWeight (isStochasticMatrix_blMatrix n k) x₀ T).nonneg ω)
      set x := ω ⟨t, by omega⟩
      have hjensen : 0 ≤ ∑ y : Fin (n + 1), blStepProb n k x y *
          (blEigen1 n y - blEigen1 n k * blEigen1 n x) ^ 2 :=
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (blStepProb_nonneg n k x y) (sq_nonneg _)
      simp_rw [show ∀ y : Fin (n + 1), blStepProb n k x y *
          (blEigen1 n y - blEigen1 n k * blEigen1 n x) ^ 2 = blStepProb n k x y * blEigen1 n y ^ 2 -
          2 * blEigen1 n k * blEigen1 n x * (blStepProb n k x y * blEigen1 n y) +
          blEigen1 n k ^ 2 * blEigen1 n x ^ 2 * blStepProb n k x y from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_blStepProb_mul_blEigen1 hn hkn x, sum_blStepProb n k x] at hjensen
      simp only [blMatrix_apply]; linarith
    · refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hmeq : min (t + 1) T = min t T := by simp only [Nat.min_def]; split_ifs <;> omega
      have hmin : (⟨min (t + 1) T, Nat.lt_succ_of_le (Nat.min_le_right (t + 1) T)⟩ : Fin (T + 1)) =
          ⟨min t T, Nat.lt_succ_of_le (Nat.min_le_right t T)⟩ := Fin.ext hmeq
      dsimp only [blChainMartingale]; rw [hmin, hmeq]

/-! ### 2. Reaching $o(\sqrt{n})$ Distance -/

/-- Hitting time `τ₁(κ₁)` on finite-horizon coupled paths. -/
noncomputable def blTau1 (n : ℕ) (κ₁ : ℝ) (T : ℕ)
    (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) : ℕ :=
  blFirstHit T (fun t ω ↦ |((ω t).1 : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n ∧
    |((ω t).2 : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n) ω

/-- `blTau1` exceeds `T` iff no time `t ≤ T` enters the `κ₁ √n` center box. -/
theorem lt_blTau1_iff (n : ℕ) (κ₁ : ℝ) (T : ℕ)
    (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) :
    T < blTau1 n κ₁ T ω ↔ ∀ t : Fin (T + 1),
      ¬ (|((ω t).1 : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n ∧
        |((ω t).2 : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n) :=
  lt_blFirstHit_iff T _ ω

/-- Hitting time `τ₃(κ₃)` on finite-horizon coupled paths. -/
noncomputable def blTau3 (n : ℕ) (lam κ₃ : ℝ) (T : ℕ)
    (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) : ℕ :=
  let P_lam := Real.log (1 - 2 * lam) * (2 / lam)
  let r_n := Real.sqrt n * (Real.log n) ^ (|P_lam| / 2)
  blFirstHit T (fun t ω ↦ |((ω t).1 : ℤ) - ((ω t).2 : ℤ)| ≤ Real.sqrt n / Real.log (Real.log n) ∧
    |((ω t).1 : ℝ) - (n : ℝ) / 2| < κ₃ * r_n ∧ |((ω t).2 : ℝ) - (n : ℝ) / 2| < κ₃ * r_n) ω

/-- `blTau3` exceeds `T` iff no time `t ≤ T` satisfies the `τ₃` target predicate. -/
theorem lt_blTau3_iff (n : ℕ) (lam κ₃ : ℝ) (T : ℕ)
    (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) :
    let P_lam := Real.log (1 - 2 * lam) * (2 / lam)
    let r_n := Real.sqrt n * (Real.log n) ^ (|P_lam| / 2)
    T < blTau3 n lam κ₃ T ω ↔ ∀ t : Fin (T + 1),
      ¬ (|((ω t).1 : ℤ) - ((ω t).2 : ℤ)| ≤ Real.sqrt n / Real.log (Real.log n) ∧
        |((ω t).1 : ℝ) - (n : ℝ) / 2| < κ₃ * r_n ∧ |((ω t).2 : ℝ) - (n : ℝ) / 2| < κ₃ * r_n) := by
  dsimp only [blTau3]; exact lt_blFirstHit_iff T _ ω

/-- Hitting time `τ₄(κ₄)` on finite-horizon coupled paths. -/
noncomputable def blTau4 (n : ℕ) (κ₄ : ℝ) (T : ℕ)
    (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) : ℕ :=
  blFirstHit T (fun t ω ↦ |((ω t).1 : ℤ) - ((ω t).2 : ℤ)| ≤ Real.sqrt n / Real.log (Real.log n) ∧
    |((ω t).1 : ℝ) - (n : ℝ) / 2| < κ₄ * Real.sqrt n ∧
    |((ω t).2 : ℝ) - (n : ℝ) / 2| < κ₄ * Real.sqrt n) ω

/-- `blTau4` exceeds `T` iff no time `t ≤ T` satisfies the `τ₄` target predicate. -/
theorem lt_blTau4_iff (n : ℕ) (κ₄ : ℝ) (T : ℕ)
    (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) :
    T < blTau4 n κ₄ T ω ↔ ∀ t : Fin (T + 1),
      ¬ (|((ω t).1 : ℤ) - ((ω t).2 : ℤ)| ≤ Real.sqrt n / Real.log (Real.log n) ∧
        |((ω t).1 : ℝ) - (n : ℝ) / 2| < κ₄ * Real.sqrt n ∧
        |((ω t).2 : ℝ) - (n : ℝ) / 2| < κ₄ * Real.sqrt n) :=
  lt_blFirstHit_iff T _ ω

private lemma hexp1_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, abs_le] at hb; norm_num at hb; linarith

private lemma one_le_log_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 1 ≤ Real.log n := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp1_lt_three.le.trans hnR)

private lemma abs_blEigen2_le_one {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1)) : |blEigen2 n x| ≤ 1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hz := blEigen2_mem_Icc hn (Nat.cast_nonneg (x : ℕ))
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp x.2))
  have hdiv : (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2) ≤ 2 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [abs_le]; exact ⟨by linarith [hz.1], hz.2⟩

private lemma eventually_two_floor_window_le {lam : ℝ} (hlam0 : 0 < lam) :
    ∀ᶠ n : ℕ in atTop, ((2 * Nat.floor (blWindowScale lam n) : ℕ) : ℝ) ≤
        blCutoffTime lam n + 3 * blWindowScale lam n := by
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hfl := Nat.floor_le (mul_nonneg (inv_nonneg.mpr hlam0.le)
    (Real.log_nonneg (one_le_log_of_three_le hn3)) : 0 ≤ blWindowScale lam n)
  have hct : 0 ≤ blCutoffTime lam n := by
    rw [blCutoffTime_def]
    exact div_nonneg (by linarith [one_le_log_of_three_le hn3]) (by positivity)
  rw [← blWindowScale_def] at hfl; rw [blCutoffTime_def] at hct ⊢; push_cast; linarith

private lemma abs_blEigen2_pow_le_of_div {n k m : ℕ} {lam : ℝ} (hlam1 : lam < 1 / 2)
    (hlo : 1 / 2 < blEigen2 n k ^ m / (1 - 2 * lam) ^ (2 * m))
    (hhi : blEigen2 n k ^ m / (1 - 2 * lam) ^ (2 * m) < 2) :
    |blEigen2 n k ^ m| ≤ 2 * (1 - 2 * lam) ^ (2 * m) := by
  have hpos : 0 < (1 - 2 * lam) ^ (2 * m) := pow_pos (by linarith) _
  have hle1 : blEigen2 n k ^ m ≤ 2 * (1 - 2 * lam) ^ (2 * m) := (div_le_iff₀ hpos).mp hhi.le
  rw [abs_of_nonneg (by have hge1 := (le_div_iff₀ hpos).mp hlo.le; nlinarith)]; exact hle1

private lemma window_rpow_mul_pow_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {n : ℕ} (hn3 : 3 ≤ n) :
    1 ≤ (Real.log n) ^ |Real.log (1 - 2 * lam) * (2 / lam)| *
          (1 - 2 * lam) ^ (2 * Nat.floor (blWindowScale lam n)) ∧
    (Real.log n) ^ |Real.log (1 - 2 * lam) * (2 / lam)| *
        (1 - 2 * lam) ^ (2 * Nat.floor (blWindowScale lam n)) ≤
      Real.exp (2 * |Real.log (1 - 2 * lam)|) := by
  set S_n := Nat.floor (blWindowScale lam n); set P_lam := Real.log (1 - 2 * lam) * (2 / lam)
  have hlog_neg : Real.log (1 - 2 * lam) < 0 := Real.log_neg (by linarith) (by linarith)
  have hP_neg : P_lam < 0 := mul_neg_of_neg_of_pos hlog_neg (by positivity)
  have hlog1 : 1 ≤ Real.log n := one_le_log_of_three_le hn3
  have hlog_pos : 0 < Real.log n := (by linarith); have hc : 0 < 1 - 2 * lam := (by linarith)
  have hrpow_pos : 0 < (Real.log n) ^ |P_lam| := Real.rpow_pos_of_pos hlog_pos _
  have hid_p : |P_lam| * Real.log (Real.log n) =
      -2 * blWindowScale lam n * Real.log (1 - 2 * lam) := by
    rw [abs_of_neg hP_neg]; dsimp [P_lam]; rw [blWindowScale_def]; field_simp [hlam0.ne']
  have hfl_hi : (S_n : ℝ) ≤ blWindowScale lam n :=
    Nat.floor_le (mul_nonneg (inv_nonneg.mpr hlam0.le) (Real.log_nonneg hlog1))
  have hfl_lo : blWindowScale lam n - 1 < (S_n : ℝ) := Nat.sub_one_lt_floor _
  constructor
  · refine (Real.log_le_log_iff zero_lt_one (mul_pos hrpow_pos (pow_pos hc _))).mp ?_
    rw [Real.log_one, Real.log_mul hrpow_pos.ne' (pow_ne_zero _ hc.ne'),
      Real.log_rpow hlog_pos, Real.log_pow, hid_p]; push_cast; nlinarith
  · refine (Real.log_le_log_iff (mul_pos hrpow_pos (pow_pos hc _)) (Real.exp_pos _)).mp ?_
    rw [Real.log_mul hrpow_pos.ne' (pow_ne_zero _ hc.ne'), Real.log_rpow hlog_pos,
      Real.log_pow, Real.log_exp, abs_of_neg hlog_neg, hid_p]; push_cast; nlinarith

private lemma one_sub_two_lam_pow_two_floor_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {n : ℕ} (hn3 : 3 ≤ n) :
    (1 - 2 * lam) ^ (2 * Nat.floor (blWindowScale lam n)) ≤
      Real.exp (2 * |Real.log (1 - 2 * lam)|) *
        ((Real.log n) ^ |Real.log (1 - 2 * lam) * (2 / lam)|)⁻¹ := by
  have hrpow_pos := Real.rpow_pos_of_pos (by linarith [one_le_log_of_three_le hn3] : 0 < Real.log n)
    |Real.log (1 - 2 * lam) * (2 / lam)|
  rw [← div_eq_mul_inv, le_div_iff₀' hrpow_pos]
  exact (window_rpow_mul_pow_bounds hlam0 hlam1 hn3).2

private lemma blSwapAssump_eventually_two_mul_lt {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∀ᶠ n : ℕ in atTop, 2 * k n < n := by
  have ⟨_, hlam1, hlim, _, _⟩ := hk
  filter_upwards [(tendsto_order.mp hlim).2 ((lam + 1 / 2) / 2) (by linarith),
    eventually_ge_atTop 1] with n hkn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ hn_pos] at hkn; have hkR : 2 * (k n : ℝ) < n := by nlinarith
  exact_mod_cast hkR

private lemma single_chain_chebyshev_center_gt_le {n k t : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (x₀ : Fin (n + 1)) {r : ℝ} (hr : 0 < r) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ r ≤ |(x : ℝ) - (n : ℝ) / 2|),
      (blMatrix n k ^ t) x₀ x ≤ ((n : ℝ) ^ 2 / (4 * r ^ 2)) * (1 / (2 * (n : ℝ) - 1) +
        (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) * (blEigen2 n k ^ t * blEigen2 n x₀)) := by
  have hnR : (2 : ℝ) ≤ n := (by exact_mod_cast hn); have hn0 : (n : ℝ) ≠ 0 := (by linarith)
  have hst := (isStochasticMatrix_blMatrix n k).pow t; have hcheb : (4 * r ^ 2 / (n : ℝ) ^ 2) *
      ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ r ≤ |(x : ℝ) - (n : ℝ) / 2|),
        (blMatrix n k ^ t) x₀ x ≤
      ∑ x : Fin (n + 1), (blMatrix n k ^ t) x₀ x * blEigen1 n x ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hst.nonneg _ _) (sq_nonneg _))
    have hxr := (Finset.mem_filter.mp hx).2
    have hf1 : 4 * r ^ 2 / (n : ℝ) ^ 2 ≤ blEigen1 n x ^ 2 := by
      rw [show blEigen1 n x ^ 2 = 4 * |(x : ℝ) - (n : ℝ) / 2| ^ 2 / (n : ℝ) ^ 2 by
        rw [sq_abs, blEigen1_def]; field_simp [hn0]; ring]
      gcongr
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hf1 (hst.nonneg _ _)
  rw [sum_blMatrix_pow_mul_blEigen1_sq hn hk t x₀] at hcheb
  exact ((le_div_iff₀' (by positivity : (0 : ℝ) < 4 * r ^ 2 / (n : ℝ) ^ 2)).mpr hcheb).trans_eq
    (by rw [div_eq_inv_mul, inv_div])

private lemma coupled_union_center_gt_le {n k t : ℕ} (x₀ y₀ : Fin (n + 1)) (b : ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) × Fin (n + 1) ↦
      b ≤ |(z.1 : ℝ) - (n : ℝ) / 2| ∨ b ≤ |(z.2 : ℝ) - (n : ℝ) / 2|),
      (blCoupledMatrix n k ^ t) (x₀, y₀) z ≤
    (∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ b ≤ |(x : ℝ) - (n : ℝ) / 2|),
      (blMatrix n k ^ t) x₀ x) +
    (∑ y ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ b ≤ |(y : ℝ) - (n : ℝ) / 2|),
      (blMatrix n k ^ t) y₀ y) := by
  have hst := (isStochasticMatrix_blCoupledMatrix n k).pow t
  simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
  calc ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        (if b ≤ |(x : ℝ) - (n : ℝ) / 2| ∨ b ≤ |(y : ℝ) - (n : ℝ) / 2| then
          (blCoupledMatrix n k ^ t) (x₀, y₀) (x, y) else 0)
      ≤ ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          ((if b ≤ |(x : ℝ) - (n : ℝ) / 2| then (blCoupledMatrix n k ^ t) (x₀, y₀) (x, y) else 0) +
          (if b ≤ |(y : ℝ) - (n : ℝ) / 2| then (blCoupledMatrix n k ^ t) (x₀, y₀) (x, y) else 0)) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          have hnn := hst.nonneg (x₀, y₀) (x, y); split_ifs <;> simp_all
    _ = (∑ x : Fin (n + 1), if b ≤ |(x : ℝ) - (n : ℝ) / 2| then
          ∑ y : Fin (n + 1), (blCoupledMatrix n k ^ t) (x₀, y₀) (x, y) else 0) +
        (∑ y : Fin (n + 1), if b ≤ |(y : ℝ) - (n : ℝ) / 2| then
          ∑ x : Fin (n + 1), (blCoupledMatrix n k ^ t) (x₀, y₀) (x, y) else 0) := by
        simp_rw [Finset.sum_add_distrib]; congr 1
        · refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> simp
    _ = _ := by simp_rw [blCoupledMatrix_pow_marginal_fst, blCoupledMatrix_pow_marginal_snd]

private lemma one_div_two_n_sub_one_add_le {n : ℕ} (hn3 : 3 ≤ n) {u M : ℝ} (hM : 0 ≤ M)
    (hu : u ≤ M / (n : ℝ)) :
    1 / (2 * (n : ℝ) - 1) + (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) * u ≤ (1 + M) / (n : ℝ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hden1 : 1 / (2 * (n : ℝ) - 1) ≤ 1 / n := one_div_le_one_div_of_le hn_pos (by linarith)
  have hfrac : (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hle_mul : (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) * u ≤ 1 * (M / (n : ℝ)) := by
    rcases le_or_gt 0 u with hp | hn_p
    · exact mul_le_mul hfrac hu hp zero_le_one
    · linarith [mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (by linarith) (by linarith) : 0 ≤ (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1))
        hn_p.le, show 0 ≤ 1 * (M / (n : ℝ)) by positivity]
  linarith [show 1 / (n : ℝ) + 1 * (M / (n : ℝ)) = (1 + M) / (n : ℝ) by ring]

private lemma abs_blEigen2_le_of_window {n : ℕ} (hn3 : 3 ≤ n) (z₀ : Fin (n + 1)) {κ q : ℝ}
    (hκ : 0 < κ) (hq : 0 ≤ q)
    (hz₀ : |(z₀ : ℝ) - (n : ℝ) / 2| ≤ κ * Real.sqrt n * (Real.log n) ^ (q / 2)) :
    |blEigen2 n z₀| ≤ (8 * κ ^ 2 + 1) * (Real.log n) ^ q / (n : ℝ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hb := abs_blEigen2_le_of_abs_sub_half_le (n := n) (x := (z₀ : ℝ)) (q := q)
    (by omega) hκ.le (zero_le_one.trans (one_le_log_of_three_le hn3)) hz₀
  have hrpow_ge : 1 ≤ (Real.log n) ^ q := Real.one_le_rpow (one_le_log_of_three_le hn3) hq
  have hnum : 2 * (2 * (n : ℝ) - 1) * κ ^ 2 * (n : ℝ) * (Real.log n) ^ q + (n : ℝ) ^ 2 / 2 ≤
      ((8 * κ ^ 2 + 1) * (Real.log n) ^ q / (n : ℝ)) * ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    rw [show ((8 * κ ^ 2 + 1) * (Real.log n) ^ q / (n : ℝ)) * ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) =
        (8 * κ ^ 2 + 1) * (Real.log n) ^ q * ((n : ℝ) * ((n : ℝ) - 1)) by field_simp [hn0]]
    have hnn_n : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have h1 : (n : ℝ) ^ 2 / 2 ≤ 1 * (Real.log n) ^ q * ((n : ℝ) * ((n : ℝ) - 1)) := by
      calc (n : ℝ) ^ 2 / 2 ≤ 1 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
        _ ≤ 1 * (Real.log n) ^ q * ((n : ℝ) * ((n : ℝ) - 1)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hrpow_ge hnn_n
    have h2 : 2 * (2 * (n : ℝ) - 1) * κ ^ 2 * (n : ℝ) * (Real.log n) ^ q ≤
        8 * κ ^ 2 * (Real.log n) ^ q * ((n : ℝ) * ((n : ℝ) - 1)) := by
      have : 0 ≤ κ ^ 2 * (Real.log n) ^ q := by positivity
      have : 2 * (2 * (n : ℝ) - 1) * (n : ℝ) ≤ 8 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
      nlinarith
    linarith
  exact (hb.trans
      (div_le_div_of_nonneg_right hnum (mul_nonneg (sq_nonneg _) (by linarith)))).trans_eq
    (mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero 2 hn0) (by linarith)))

private lemma single_chain_center_gt_le_of_abs {n k t : ℕ} (hn3 : 3 ≤ n) (hk : k ≤ n)
    (z₀ : Fin (n + 1)) {κ B M : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hfk : |blEigen2 n k ^ t| ≤ B / (n : ℝ)) (hfz : |blEigen2 n z₀| ≤ M) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ κ * Real.sqrt n ≤ |(x : ℝ) - (n : ℝ) / 2|),
      (blMatrix n k ^ t) z₀ x ≤ (1 + B * M) / (4 * κ ^ 2) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hprod : blEigen2 n k ^ t * blEigen2 n z₀ ≤ (B * M) / (n : ℝ) :=
    ((le_abs_self _).trans_eq (abs_mul _ _)).trans ((mul_le_mul hfk hfz (abs_nonneg _)
      (by positivity)).trans_eq (by ring))
  refine ((single_chain_chebyshev_center_gt_le (by omega) hk (t := t) z₀
      (mul_pos hκ (Real.sqrt_pos.mpr hn_pos))).trans
    (mul_le_mul_of_nonneg_left (one_div_two_n_sub_one_add_le hn3 (by positivity) hprod)
      (by positivity))).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne', hκ.ne']

/-- At `T₁ = ⌊blCutoffTime lam n⌋`, the coupled chain lies outside
`(n/2 - κ₁√n, n/2 + κ₁√n)²` with probability at most `C / κ₁²`. -/
theorem blCoupled_prob_hit_center_gt_le {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∃ C > 0, ∀ κ₁ > 0, ∀ᶠ n : ℕ in atTop, ∀ x₀ y₀ : Fin (n + 1),
      let T₁ := Nat.floor (blCutoffTime lam n)
      ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) × Fin (n + 1) ↦
        κ₁ * Real.sqrt n ≤ |(z.1 : ℝ) - (n : ℝ) / 2| ∨
          κ₁ * Real.sqrt n ≤ |(z.2 : ℝ) - (n : ℝ) / 2|),
        (blCoupledMatrix n (k n) ^ T₁) (x₀, y₀) z ≤ C / κ₁ ^ 2 := by
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  have hlog_neg : Real.log (1 - 2 * lam) < 0 := Real.log_neg (by linarith) (by linarith)
  set K : ℝ := Real.exp (2 * |Real.log (1 - 2 * lam)|)
  refine ⟨1 / 2 + K, by positivity, fun κ₁ hκ₁ ↦ ?_⟩
  have ht_le : ∀ᶠ n : ℕ in atTop, ((Nat.floor (blCutoffTime lam n) : ℕ) : ℝ) ≤
      blCutoffTime lam n + 3 * blWindowScale lam n := by
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hct_nn : 0 ≤ blCutoffTime lam n := by rw [blCutoffTime_def]; positivity
    have hfl : ((Nat.floor (blCutoffTime lam n) : ℕ) : ℝ) ≤ blCutoffTime lam n :=
      Nat.floor_le hct_nn
    have hs : 0 ≤ blWindowScale lam n :=
      mul_nonneg (inv_nonneg.mpr hlam0.le) (Real.log_nonneg (one_le_log_of_three_le hn3))
    linarith
  have hlim2 := tendsto_blEigen2_pow_div hk ht_le
  filter_upwards [(tendsto_order.mp hlim2).1 (1 / 2) (by norm_num),
    (tendsto_order.mp hlim2).2 2 (by norm_num), blSwapAssump_eventually_two_mul_lt hk,
    eventually_ge_atTop 3] with n hlim2_lo hlim2_hi h2k hn3
  intro x₀ y₀ T₁; have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hf2_pow : |blEigen2 n (k n) ^ T₁| ≤ 2 * K / n := by
    have hle := abs_blEigen2_pow_le_of_div hlam1 hlim2_lo hlim2_hi
    have hfl : blCutoffTime lam n - 1 < (T₁ : ℝ) := Nat.sub_one_lt_floor _
    rw [blCutoffTime_def] at hfl
    have hexp : (1 - 2 * lam) ^ (2 * T₁) ≤ K / n := by
      refine (Real.log_le_log_iff (pow_pos (by linarith) _) (div_pos (Real.exp_pos _) hn_pos)).mp ?_
      rw [Real.log_pow, Real.log_div (Real.exp_pos _).ne' hn_pos.ne', Real.log_exp,
        abs_of_neg hlog_neg]
      have hct : (Real.log n / (2 * -Real.log (1 - 2 * lam))) * (-Real.log (1 - 2 * lam)) =
          Real.log n / 2 := by field_simp [(by linarith : Real.log (1 - 2 * lam) ≠ 0)]
      rw [abs_of_neg hlog_neg] at hfl; push_cast; nlinarith
    linarith [show 2 * (K / n) = 2 * K / n by ring]
  have hsingle (z₀ : Fin (n + 1)) := single_chain_center_gt_le_of_abs hn3 (by omega) z₀ hκ₁
    (by positivity) zero_le_one hf2_pow (abs_blEigen2_le_one (by omega) z₀)
  exact (coupled_union_center_gt_le x₀ y₀ (κ₁ * Real.sqrt n)).trans
    ((add_le_add (hsingle x₀) (hsingle y₀)).trans_eq (by ring))

/-- Stopping-time corollary of center-hitting bound: `ℙ(τ₁(κ₁) > ⌊t_n⌋) ≤ C / κ₁²`. -/
theorem blCoupled_prob_tau1_gt_le {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∃ C > 0, ∀ κ₁ > 0, ∀ᶠ n : ℕ in atTop, ∀ x₀ y₀ : Fin (n + 1),
      let T₁ := Nat.floor (blCutoffTime lam n)
      blPathMeasure (isStochasticMatrix_blCoupledMatrix n (k n)) (x₀, y₀) T₁
        {ω | T₁ < blTau1 n κ₁ T₁ ω} ≤ ENNReal.ofReal (C / κ₁ ^ 2) := by
  obtain ⟨C, hC, hmain⟩ := blCoupled_prob_hit_center_gt_le hk; refine ⟨C, hC, fun κ₁ hκ₁ ↦ ?_⟩
  filter_upwards [hmain κ₁ hκ₁] with n hn x₀ y₀ T₁
  have hsub : {ω : Fin (T₁ + 1) → Fin (n + 1) × Fin (n + 1) | T₁ < blTau1 n κ₁ T₁ ω} ⊆
      {ω | κ₁ * Real.sqrt n ≤ |((ω (Fin.last T₁)).1 : ℝ) - (n : ℝ) / 2| ∨
        κ₁ * Real.sqrt n ≤ |((ω (Fin.last T₁)).2 : ℝ) - (n : ℝ) / 2|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at *; by_contra! hlt
    exact (lt_blFirstHit_iff T₁ _ ω).mp hω (Fin.last T₁) hlt
  exact (measure_mono hsub).trans ((blPathMeasure_last_filter_eq
    (isStochasticMatrix_blCoupledMatrix n (k n)) (x₀, y₀) T₁ _).le.trans
    (ENNReal.ofReal_le_ofReal (hn x₀ y₀)))

private lemma tendsto_const_mul_rpow_neg_abs_log_zero {C p : ℝ} (hp : p < 0) :
    Tendsto (fun n : ℕ ↦ C * (Real.log n) ^ (-|p|)) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := C)).mul ((tendsto_rpow_neg_atTop (abs_pos.mpr hp.ne)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma blChain_martingale_end_sq_div_le {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam)
    {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r > 0, ∀ x₀ : Fin (n + 1),
      |(x₀ : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n →
      let T := s + Nat.floor (blWindowScale lam n)
      let P_lam := Real.log (1 - 2 * lam) * (2 / lam)
      let ε : ℝ := (2 * r / ((n : ℝ) * blEigen1 n (k n) ^ s)) ^ 2
      (∫ ω, blChainMartingale n (k n) T T ω ^ 2
        ∂blPathMeasure (isStochasticMatrix_blMatrix n (k n)) x₀ T) / ε ≤
        3 * (n : ℝ) / r ^ 2 * (Real.log n) ^ |P_lam| := by
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  have hlog_neg : Real.log (1 - 2 * lam) < 0 := Real.log_neg (by linarith) (by linarith)
  set P_lam0 := Real.log (1 - 2 * lam) * (2 / lam)
  have hP0_neg : P_lam0 < 0 := mul_neg_of_neg_of_pos hlog_neg (by positivity)
  set K2 : ℝ := Real.exp (2 * |Real.log (1 - 2 * lam)|)
  have ht_le := eventually_two_floor_window_le hlam0
  have hlim1 := tendsto_blEigen1_pow_div hk ht_le
  have hlim2 := tendsto_blEigen2_pow_div hk (ht_le.mono fun n hn ↦ by push_cast at hn; linarith)
  filter_upwards [(tendsto_order.mp hlim1).1 (1 / 2) (by norm_num),
    (tendsto_order.mp hlim2).1 (1 / 2) (by norm_num), (tendsto_order.mp hlim2).2 2 (by norm_num),
    (tendsto_order.mp (tendsto_const_mul_rpow_neg_abs_log_zero
      (C := 4 * K2 * (8 * κ₁ ^ 2 + 1)) hP0_neg)).2 1 zero_lt_one,
    blSwapAssump_eventually_two_mul_lt hk, eventually_ge_atTop 3]
    with n hlim1_n hlim2_lo hlim2_hi hrpow_lt h2k hn3
  intro r hr x₀ hx₀ T P_lam ε; have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := (by linarith); have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlog_pos : 0 < Real.log n := (by linarith [one_le_log_of_three_le hn3])
  have hfk_pos : 0 < blEigen1 n (k n) := blEigen1_pos_of_two_mul_lt h2k
  have hint_eq : ∫ ω, blChainMartingale n (k n) T T ω ^ 2
        ∂blPathMeasure (isStochasticMatrix_blMatrix n (k n)) x₀ T =
      (1 / (2 * (n : ℝ) - 1) + (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) *
        (blEigen2 n (k n) ^ T * blEigen2 n x₀)) / blEigen1 n (k n) ^ (2 * T) := by
    have : IsProbabilityMeasure (blPathMeasure (isStochasticMatrix_blMatrix n (k n)) x₀ T) :=
      instIsProbMeasure_blPathMeasure _ _ _
    have : IsFiniteMeasure (blPathMeasure (isStochasticMatrix_blMatrix n (k n)) x₀ T) :=
      inferInstance
    rw [integral_fintype (hf := @Integrable.of_finite _ _ _ _ _ inferInstance inferInstance ‹_› _)]
    have hterm (ω : Fin (T + 1) → Fin (n + 1)) :
        (blPathMeasure (isStochasticMatrix_blMatrix n (k n)) x₀ T).real {ω} •
          blChainMartingale n (k n) T T ω ^ 2 =
          (blPathWeight (blMatrix n (k n)) x₀ T ω * blEigen1 n (ω (Fin.last T)) ^ 2) /
            blEigen1 n (k n) ^ (2 * T) := by
      rw [smul_eq_mul, Measure.real, blPathMeasure_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
        blPathPMF_def, IsProbDist.toReal_toPMF_apply]
      simp only [blChainMartingale, Nat.min_self, div_pow, ← pow_mul]
      rw [mul_comm T 2, ← mul_div_assoc]; rfl
    simp_rw [hterm, ← Finset.sum_div]
    rw [blPathWeight_marginal (isStochasticMatrix_blMatrix n (k n)) x₀ T (Fin.last T)
      (fun y ↦ blEigen1 n y ^ 2), Fin.val_last,
      sum_blMatrix_pow_mul_blEigen1_sq (by omega) (by omega) T x₀]
  have hf2_x₀ : |blEigen2 n x₀| ≤ (8 * κ₁ ^ 2 + 1) / (n : ℝ) := by
    simpa using abs_blEigen2_le_of_window hn3 x₀ hκ₁ le_rfl (by simpa using hx₀.le)
  have hf2_k : |blEigen2 n (k n) ^ T| ≤ 2 * K2 * ((Real.log n) ^ |P_lam|)⁻¹ := by
    set S_n := Nat.floor (blWindowScale lam n)
    calc |blEigen2 n (k n) ^ T| ≤ |blEigen2 n (k n) ^ S_n| := by
          dsimp [T]; rw [pow_add, abs_mul, abs_pow]; exact mul_le_of_le_one_left (abs_nonneg _)
            (pow_le_one₀ (abs_nonneg _) (abs_blEigen2_le_one (by omega) ⟨k n, by omega⟩))
      _ ≤ 2 * (1 - 2 * lam) ^ (2 * S_n) := abs_blEigen2_pow_le_of_div hlam1 hlim2_lo hlim2_hi
      _ ≤ 2 * K2 * ((Real.log n) ^ |P_lam|)⁻¹ := by
          have := one_sub_two_lam_pow_two_floor_le hlam0 hlam1 hn3; nlinarith
  set inv1 : ℝ := 1 / blEigen1 n (k n) ^ (2 * Nat.floor (blWindowScale lam n))
  have hinv_le : inv1 ≤ 2 * (Real.log n) ^ |P_lam| := by
    have hle1 := (le_div_iff₀ (pow_pos (by linarith : 0 < 1 - 2 * lam) _)).mp hlim1_n.le
    have hrpow_pos := Real.rpow_pos_of_pos hlog_pos |P_lam|
    have hpow_ge : ((Real.log n) ^ |P_lam|)⁻¹ ≤
        (1 - 2 * lam) ^ (2 * Nat.floor (blWindowScale lam n)) := by
      rw [inv_le_comm₀ hrpow_pos (pow_pos (by linarith) _), inv_eq_one_div,
        div_le_iff₀' (pow_pos (by linarith) _), mul_comm]
      exact (window_rpow_mul_pow_bounds hlam0 hlam1 hn3).1
    dsimp [inv1]; rw [div_le_iff₀ (pow_pos hfk_pos _)]
    calc (1 : ℝ) = (2 * (Real.log n) ^ |P_lam|) * ((1 / 2 : ℝ) * ((Real.log n) ^ |P_lam|)⁻¹) := by
          field_simp [hrpow_pos.ne']
      _ ≤ (2 * (Real.log n) ^ |P_lam|) *
            blEigen1 n (k n) ^ (2 * Nat.floor (blWindowScale lam n)) := by gcongr; nlinarith
  set B : ℝ := 2 * K2 * (8 * κ₁ ^ 2 + 1) * ((Real.log n) ^ |P_lam|)⁻¹
  have hprod_le : blEigen2 n (k n) ^ T * blEigen2 n x₀ ≤ B / (n : ℝ) :=
    ((le_abs_self _).trans_eq (abs_mul _ _)).trans ((mul_le_mul hf2_k hf2_x₀ (abs_nonneg _)
      (by positivity)).trans_eq (by dsimp [B]; ring))
  have hexp_bound : (1 / (2 * (n : ℝ) - 1) + (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) *
        (blEigen2 n (k n) ^ T * blEigen2 n x₀)) * inv1 ≤ 3 * (Real.log n) ^ |P_lam| / (n : ℝ) := by
    have hpos_rpow : (0 : ℝ) < (Real.log n) ^ |P_lam| / (n : ℝ) := by positivity
    calc _ ≤ ((1 + B) / (n : ℝ)) * (2 * (Real.log n) ^ |P_lam|) :=
          mul_le_mul (one_div_two_n_sub_one_add_le hn3 (by positivity) hprod_le)
            hinv_le (by positivity) (by positivity)
      _ = (2 + 4 * K2 * (8 * κ₁ ^ 2 + 1) * (Real.log n) ^ (-|P_lam|)) *
            ((Real.log n) ^ |P_lam| / (n : ℝ)) := by dsimp [B]; rw [Real.rpow_neg hlog_pos.le]; ring
      _ ≤ 3 * (Real.log n) ^ |P_lam| / (n : ℝ) := by
          calc (2 + 4 * K2 * (8 * κ₁ ^ 2 + 1) * (Real.log n) ^ (-|P_lam|)) *
                ((Real.log n) ^ |P_lam| / (n : ℝ))
              ≤ (2 + 1) * ((Real.log n) ^ |P_lam| / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) hpos_rpow.le
            _ = 3 * (Real.log n) ^ |P_lam| / (n : ℝ) := by ring
  have hrew : ((1 / (2 * (n : ℝ) - 1) + (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) *
        (blEigen2 n (k n) ^ T * blEigen2 n x₀)) / blEigen1 n (k n) ^ (2 * T)) / ε =
      ((n : ℝ) ^ 2 / (4 * r ^ 2)) * ((1 / (2 * (n : ℝ) - 1) + (2 * (n : ℝ) - 2) /
        (2 * (n : ℝ) - 1) * (blEigen2 n (k n) ^ T * blEigen2 n x₀)) * inv1) := by
    dsimp [T, ε, inv1]; conv_lhs => rw [show 2 * (s + Nat.floor (blWindowScale lam n)) =
        2 * s + 2 * Nat.floor (blWindowScale lam n) by omega, pow_add]
    rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm s 2]
    norm_num; field_simp [hn0, hr.ne', pow_ne_zero _ hfk_pos.ne']; simp only [pow_add]; ring
  rw [hint_eq, hrew]
  have hmul := mul_le_mul_of_nonneg_left hexp_bound (by positivity : 0 ≤ (n : ℝ) ^ 2 / (4 * r ^ 2))
  have hsimp : ((n : ℝ) ^ 2 / (4 * r ^ 2)) * (3 * (Real.log n) ^ |P_lam| / (n : ℝ)) =
      (1 / 4) * (3 * (n : ℝ) / r ^ 2 * (Real.log n) ^ |P_lam|) := by field_simp [hn0, hr.ne']
  have hpos_t : 0 ≤ 3 * (n : ℝ) / r ^ 2 * (Real.log n) ^ |P_lam| := by positivity
  linarith

private theorem blChain_prob_sup_window_gt_le_aux {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∃ C > 0, ∀ κ₁ > 0, ∀ s : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r > 0, ∀ x₀ : Fin (n + 1),
      |(x₀ : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n →
      let T := s + Nat.floor (blWindowScale lam n)
      let P_lam := Real.log (1 - 2 * lam) * (2 / lam)
      blPathMeasure (isStochasticMatrix_blMatrix n (k n)) x₀ T
        {ω | ∃ t : Fin (T + 1), s ≤ (t : ℕ) ∧ r < |(ω t : ℝ) - (n : ℝ) / 2|} ≤
        ENNReal.ofReal (C * (n : ℝ) / r ^ 2 * (Real.log n) ^ |P_lam|) := by
  refine ⟨3, by norm_num, fun κ₁ hκ₁ s ↦ ?_⟩
  filter_upwards [blChain_martingale_end_sq_div_le hk hκ₁ s, blSwapAssump_eventually_two_mul_lt hk,
    eventually_ge_atTop 3] with n hend h2k hn3
  intro r hr x₀ hx₀ T P_lam; have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := (by linarith); have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hfk_pos : 0 < blEigen1 n (k n) := blEigen1_pos_of_two_mul_lt h2k
  have hfk_le_one : blEigen1 n (k n) ≤ 1 :=
    (abs_le.mp (abs_blEigen1_le_one (by omega) (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)))).2
  let ε : ℝ≥0 := ⟨(2 * r / ((n : ℝ) * blEigen1 n (k n) ^ s)) ^ 2, sq_nonneg _⟩
  have hε_pos : (0 : ℝ≥0) < ε := by
    change 0 < (2 * r / ((n : ℝ) * blEigen1 n (k n) ^ s)) ^ 2; positivity
  have hsub : {ω : Fin (T + 1) → Fin (n + 1) |
        ∃ t : Fin (T + 1), s ≤ (t : ℕ) ∧ r < |(ω t : ℝ) - (n : ℝ) / 2|} ⊆
      {ω : Fin (T + 1) → Fin (n + 1) |
        ∃ t ∈ Finset.Icc s T, (ε : ℝ) ≤ blChainMartingale n (k n) T t ω ^ 2} := by
    rintro ω ⟨t, hst, hrt⟩; refine ⟨(t : ℕ), Finset.mem_Icc.mpr ⟨hst, Nat.lt_succ_iff.mp t.2⟩, ?_⟩
    have hf1_gt : 2 * r / (n : ℝ) ≤ |blEigen1 n (ω t)| := by
      rw [show blEigen1 n (ω t) = -(2 * (((ω t : ℕ) : ℝ) - (n : ℝ) / 2)) / (n : ℝ) by
          rw [blEigen1_def]; field_simp [hn0]; ring,
        abs_div, abs_of_pos hn_pos, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
    have hpow_le : blEigen1 n (k n) ^ (t : ℕ) ≤ blEigen1 n (k n) ^ s :=
      pow_le_pow_of_le_one hfk_pos.le hfk_le_one hst
    have hm_ge : 2 * r / ((n : ℝ) * blEigen1 n (k n) ^ s) ≤
        |blChainMartingale n (k n) T (t : ℕ) ω| := by
      simp only [blChainMartingale, Nat.min_eq_left (Nat.lt_succ_iff.mp t.2), Fin.eta, abs_div]
      rw [abs_of_pos (pow_pos hfk_pos (t : ℕ)),
        div_le_div_iff₀ (mul_pos hn_pos (pow_pos hfk_pos s)) (pow_pos hfk_pos (t : ℕ))]
      calc 2 * r * blEigen1 n (k n) ^ (t : ℕ) ≤ 2 * r * blEigen1 n (k n) ^ s := by gcongr
        _ = (2 * r / (n : ℝ)) * ((n : ℝ) * blEigen1 n (k n) ^ s) := by field_simp [hn0]
        _ ≤ |blEigen1 n (ω t)| * ((n : ℝ) * blEigen1 n (k n) ^ s) := by gcongr
    exact (pow_le_pow_left₀ (by positivity) hm_ge 2).trans_eq (sq_abs _)
  have hdoob :=
    (submartingale_blChainMartingale_sq (by omega) h2k x₀ T).mul_measure_exists_mem_le_le
      (fun _ _ ↦ sq_nonneg _) ε (F := Finset.Icc s T) (T := T)
      (fun t ht ↦ (Finset.mem_Icc.mp ht).2)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hε_pos.ne'))
    (Or.inl ENNReal.coe_ne_top)] at hdoob
  refine (measure_mono hsub).trans (hdoob.trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos (NNReal.coe_pos.mpr hε_pos)]
  exact ENNReal.ofReal_le_ofReal (hend r hr x₀ hx₀)

private lemma sum_blPathWeight_coupled_fst {n k T : ℕ} (x₀ y₀ : Fin (n + 1))
    (f : (Fin (T + 1) → Fin (n + 1)) → ℝ) :
    ∑ ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1),
      blPathWeight (blCoupledMatrix n k) (x₀, y₀) T ω * f (fun t ↦ (ω t).1) =
    ∑ ω₁ : Fin (T + 1) → Fin (n + 1), blPathWeight (blMatrix n k) x₀ T ω₁ * f ω₁ := by
  induction T with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1) × Fin (n + 1))) _
        (fun p ↦ (if p.1 = x₀ ∧ p.2 = y₀ then (1 : ℝ) else 0) * f (fun _ ↦ p.1))
        (fun ω ↦ by simp [blPathWeight_def, Equiv.funUnique, Prod.ext_iff,
          show (fun t : Fin 1 ↦ (ω t).1) = fun _ ↦ (ω 0).1 from funext fun t ↦ by
            rw [Subsingleton.elim t 0]]),
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1))) _
        (fun x ↦ (if x = x₀ then (1 : ℝ) else 0) * f (fun _ ↦ x))
        (fun ω₁ ↦ by
          conv_lhs => rw [show ω₁ = fun _ : Fin 1 ↦ ω₁ 0 from funext fun t ↦ by
            rw [Subsingleton.elim t 0]]
          simp [blPathWeight_def, Equiv.funUnique]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : x = x₀ <;> simp [hx]
  | succ T ih =>
    let e₁ := Fin.snocEquiv (fun _ : Fin (T + 2) ↦ Fin (n + 1) × Fin (n + 1))
    let e₂ := Fin.snocEquiv (fun _ : Fin (T + 2) ↦ Fin (n + 1))
    rw [← Equiv.sum_comp e₁, ← Equiv.sum_comp e₂, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsnoc (ω' : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) (z : Fin (n + 1) × Fin (n + 1)) :
        (fun t : Fin (T + 2) ↦ ((Fin.snoc ω' z : Fin (T + 2) → Fin (n + 1) × Fin (n + 1)) t).1) =
        Fin.snoc (fun i ↦ (ω' i).1) z.1 := by
      ext t; refine Fin.lastCases ?_ (fun i ↦ ?_) t <;> simp
    simp only [e₁, e₂, Fin.snocEquiv_apply, blPathWeight_snoc, hsnoc, Fintype.sum_prod_type,
      mul_assoc]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun ω' _ ↦ ?_).trans
        (ih (fun ω₁ ↦ blMatrix n k (ω₁ (Fin.last T)) x * f (Fin.snoc ω₁ x))))
    rw [← Finset.mul_sum, ← Finset.sum_mul,
      blCoupledMatrix_marginal_fst n k ((ω' (Fin.last T)).1) ((ω' (Fin.last T)).2) x]

private lemma sum_blPathWeight_coupled_snd {n k T : ℕ} (x₀ y₀ : Fin (n + 1))
    (f : (Fin (T + 1) → Fin (n + 1)) → ℝ) :
    ∑ ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1),
      blPathWeight (blCoupledMatrix n k) (x₀, y₀) T ω * f (fun t ↦ (ω t).2) =
    ∑ ω₂ : Fin (T + 1) → Fin (n + 1), blPathWeight (blMatrix n k) y₀ T ω₂ * f ω₂ := by
  have hswap (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) :
      blPathWeight (blCoupledMatrix n k) (x₀, y₀) T ω =
      blPathWeight (blCoupledMatrix n k) (y₀, x₀) T (fun t ↦ ((ω t).2, (ω t).1)) := by
    simp only [blPathWeight_def]; refine congrArg₂ (· * ·) (by simp only [Prod.ext_iff, and_comm])
      (Finset.prod_congr rfl fun i _ ↦ blCoupledMatrix_swap n k _ _ _ _)
  rw [Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin (T + 1) ↦ Equiv.prodComm _ _) _
    (fun ω ↦ blPathWeight (blCoupledMatrix n k) (y₀, x₀) T ω * f (fun t ↦ (ω t).1))
    (fun ω ↦ by rw [hswap ω]; rfl)]
  exact sum_blPathWeight_coupled_fst y₀ x₀ f

private lemma blPathMeasure_coupled_fst_eq {n k T : ℕ} (x₀ y₀ : Fin (n + 1))
    (E : Set (Fin (T + 1) → Fin (n + 1))) :
    blPathMeasure (isStochasticMatrix_blCoupledMatrix n k) (x₀, y₀) T
      {ω | (fun t ↦ (ω t).1) ∈ E} = blPathMeasure (isStochasticMatrix_blMatrix n k) x₀ T E := by
  have := Classical.decPred (· ∈ E); rw [blPathMeasure_apply_eq, blPathMeasure_apply_eq]; exact
    congrArg ENNReal.ofReal (sum_blPathWeight_coupled_fst x₀ y₀ (fun ω₁ ↦ if ω₁ ∈ E then 1 else 0))

private lemma blPathMeasure_coupled_snd_eq {n k T : ℕ} (x₀ y₀ : Fin (n + 1))
    (E : Set (Fin (T + 1) → Fin (n + 1))) :
    blPathMeasure (isStochasticMatrix_blCoupledMatrix n k) (x₀, y₀) T
      {ω | (fun t ↦ (ω t).2) ∈ E} = blPathMeasure (isStochasticMatrix_blMatrix n k) y₀ T E := by
  have := Classical.decPred (· ∈ E); rw [blPathMeasure_apply_eq, blPathMeasure_apply_eq]; exact
    congrArg ENNReal.ofReal (sum_blPathWeight_coupled_snd x₀ y₀ (fun ω₂ ↦ if ω₂ ∈ E then 1 else 0))

private lemma tendsto_rpow_log_mul_loglog_zero {p : ℝ} (hp : p < 0) :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ p * Real.log (Real.log n)) atTop (𝓝 0) := by
  have hp2 : p / 2 < 0 := by linarith
  refine squeeze_zero' (eventually_ge_atTop 3 |>.mono fun n hn3 ↦ mul_nonneg
    (Real.rpow_nonneg (by linarith [one_le_log_of_three_le hn3]) _)
    (Real.log_nonneg (one_le_log_of_three_le hn3))) ?_
    (tendsto_const_mul_rpow_neg_abs_log_zero (C := 2 / (-p)) (p := p / 2) hp2)
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have h1 := one_le_log_of_three_le hn3; have hlog_pos : 0 < Real.log n := by linarith
  have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlog_pos (-p / 2))
  rw [Real.log_rpow hlog_pos] at h2
  have hpos_p : 0 < -p := by linarith
  have hlog_le : Real.log (Real.log n) ≤ (2 / (-p)) * (Real.log n) ^ (-p / 2) :=
    (show Real.log (Real.log n) = (2 / (-p)) * ((-p / 2) * Real.log (Real.log n)) by
      field_simp [hpos_p.ne', hp.ne]).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hlog_pos.le _)).trans_eq ?_
  rw [← mul_assoc, mul_comm ((Real.log n) ^ p), mul_assoc, ← Real.rpow_add hlog_pos,
    abs_of_neg hp2]; congr 2; ring

/-- Starting within `κ₁ √n` of `n/2`, the single Bernoulli–Laplace chain stays within `r` of
`n/2` throughout `[s, s + ⌊s_n⌋]` up to probability `C * n / r² * (log n)^{|P_λ|}`. -/
theorem blChain_prob_sup_window_gt_le {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∃ C > 0, ∀ κ₁ > 0, ∀ r > 0, ∀ s : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x₀ : Fin (n + 1),
      |(x₀ : ℝ) - (n : ℝ) / 2| < κ₁ * Real.sqrt n →
      let T := s + Nat.floor (blWindowScale lam n)
      let P_lam := Real.log (1 - 2 * lam) * (2 / lam)
      blPathMeasure (isStochasticMatrix_blMatrix n (k n)) x₀ T
        {ω | ∃ t : Fin (T + 1), s ≤ (t : ℕ) ∧ r < |(ω t : ℝ) - (n : ℝ) / 2|} ≤
        ENNReal.ofReal (C * (n : ℝ) / r ^ 2 * (Real.log n) ^ |P_lam|) := by
  obtain ⟨C, hC, haux⟩ := blChain_prob_sup_window_gt_le_aux hk
  exact ⟨C, hC, fun κ₁ hκ₁ r hr s ↦ (haux κ₁ hκ₁ s).mono fun _ hn x₀ hx₀ ↦ hn r hr x₀ hx₀⟩

/-- Starting within `κ₂ √n` of `n/2`, the coupled chains reach distance `≤ √n / log log n`
inside `(n/2 - κ₃ r_n, n/2 + κ₃ r_n)²` by time `⌊s_n⌋` up to probability `C / κ₃²`. -/
theorem blCoupled_prob_tau3_gt_le {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∃ C > 0, ∀ κ₂ > 0, ∀ κ₃ > 0, ∀ᶠ n : ℕ in atTop, ∀ x₀ y₀ : Fin (n + 1),
      |(x₀ : ℝ) - (n : ℝ) / 2| < κ₂ * Real.sqrt n →
      |(y₀ : ℝ) - (n : ℝ) / 2| < κ₂ * Real.sqrt n →
      let S_n := Nat.floor (blWindowScale lam n)
      blPathMeasure (isStochasticMatrix_blCoupledMatrix n (k n)) (x₀, y₀) S_n
        {ω | S_n < blTau3 n lam κ₃ S_n ω} ≤ ENNReal.ofReal (C / κ₃ ^ 2) := by
  obtain ⟨C₂, hC₂, hprop42⟩ := blChain_prob_sup_window_gt_le_aux hk
  have ⟨hlam0, hlam1, hlim_k, _, _⟩ := hk
  refine ⟨8 * C₂ + 1, by positivity, fun κ₂ hκ₂ κ₃ hκ₃ ↦ ?_⟩; set α : ℝ := 2 * lam * (1 - lam)
  have hα_pos : 0 < α := mul_pos (mul_pos (by norm_num) hlam0) (by linarith)
  have hα_lt : α < 1 / 2 := by
    dsimp [α]; nlinarith [sq_pos_of_ne_zero (by linarith : 1 - 2 * lam ≠ 0)]
  set β : ℝ := α / 2; have h1β_pos : 0 < 1 - β := by dsimp [β]; linarith
  have h1β_lt : 1 - β < 1 := by dsimp [β]; linarith [half_pos hα_pos]
  have hlim_pair : Tendsto (fun n : ℕ ↦ 2 * ((k n : ℝ) / n) * (1 - (k n : ℝ) / n)) atTop (𝓝 α) := by
    simpa [α] using ((tendsto_const_nhds (x := (2 : ℝ))).mul hlim_k).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_k)
  have hp_neg : lam⁻¹ * Real.log (1 - β) < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr hlam0) (Real.log_neg h1β_pos h1β_lt)
  have hlim_tail : Tendsto (fun n : ℕ ↦ (1 - β)⁻¹ * (2 * κ₂) *
      ((Real.log n) ^ (lam⁻¹ * Real.log (1 - β)) * Real.log (Real.log n))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 - β)⁻¹ * (2 * κ₂))).mul
      (tendsto_rpow_log_mul_loglog_zero hp_neg)
  filter_upwards [hprop42 κ₂ hκ₂ 0, (tendsto_order.mp hlim_pair).1 β (by dsimp [β]; linarith),
    (tendsto_order.mp hlim_tail).2 (1 / κ₃ ^ 2) (by positivity),
    blSwapAssump_eventually_two_mul_lt hk, eventually_ge_atTop 3]
    with n hp42 hpair_gt htail_lt h2k hn3
  intro x₀ y₀ hx₀ hy₀ S_n; have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := (by linarith); have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlog_pos : 0 < Real.log n := (by linarith [one_le_log_of_three_le hn3])
  have hloglog_pos : 0 < Real.log (Real.log n) :=
    Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp1_lt_three.trans_le hnR))
  set P_lam := Real.log (1 - 2 * lam) * (2 / lam)
  set r_n := Real.sqrt n * (Real.log n) ^ (|P_lam| / 2)
  have hr_n_pos : 0 < r_n := mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos hlog_pos _)
  let μ := blPathMeasure (isStochasticMatrix_blCoupledMatrix n (k n)) (x₀, y₀) S_n
  let E_dist : Set (Fin (S_n + 1) → Fin (n + 1) × Fin (n + 1)) := {ω | Real.sqrt n /
    Real.log (Real.log n) < ((|((ω (Fin.last S_n)).1 : ℤ) - ((ω (Fin.last S_n)).2 : ℤ)| : ℤ) : ℝ)}
  let E_win (ω₁ : Fin (S_n + 1) → Fin (n + 1)) : Prop :=
    ∃ t : Fin (S_n + 1), (κ₃ / 2) * r_n < |(ω₁ t : ℝ) - (n : ℝ) / 2|
  have hunion_sub : {ω | S_n < blTau3 n lam κ₃ S_n ω} ⊆
      E_dist ∪ ({ω | E_win (fun t ↦ (ω t).1)} ∪ {ω | E_win (fun t ↦ (ω t).2)}) := by
    intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq] at *
    by_contra! hnot; obtain ⟨hd, h1, h2⟩ := hnot
    dsimp only [E_dist, E_win, Set.mem_ofPred_eq] at hd h1 h2
    have hd' := not_lt.mp hd; push Not at h1 h2
    have hkr_pos : 0 < κ₃ * r_n := mul_pos hκ₃ hr_n_pos; dsimp only [blTau3] at hω
    exact (lt_blFirstHit_iff S_n _ ω).mp hω (Fin.last S_n)
      ⟨by simpa using hd', by linarith [h1 (Fin.last S_n)], by linarith [h2 (Fin.last S_n)]⟩
  have hdist_bound : μ E_dist ≤ ENNReal.ofReal (1 / κ₃ ^ 2) := by
    refine (blPathMeasure_last_filter_eq (isStochasticMatrix_blCoupledMatrix n (k n)) (x₀, y₀) S_n
      (fun z : Fin (n + 1) × Fin (n + 1) ↦ Real.sqrt n / Real.log (Real.log n) <
        ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ))).le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpc := blCoupledMatrix_pow_prob_dist_gt_le (by omega : k n ≤ n) S_n x₀ y₀
      (div_pos (Real.sqrt_pos.mpr hn_pos) hloglog_pos)
    have hinit_dist : ((|(x₀ : ℤ) - (y₀ : ℤ)| : ℤ) : ℝ) ≤ 2 * κ₂ * Real.sqrt n := by
      rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show (x₀ : ℝ) - (y₀ : ℝ) = ((x₀ : ℝ) - (n : ℝ) / 2) - ((y₀ : ℝ) - (n : ℝ) / 2) by ring]
      linarith [abs_sub ((x₀ : ℝ) - (n : ℝ) / 2) ((y₀ : ℝ) - (n : ℝ) / 2)]
    set q : ℝ := 1 - 2 * (k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2
    have hbase : q ≤ 1 - β := by
      dsimp [q]; rw [show 2 * (k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2 =
        2 * ((k n : ℝ) / n) * (1 - (k n : ℝ) / n) by field_simp [hn0]]; linarith
    have hpow_le : q ^ S_n ≤ (1 - β)⁻¹ * (Real.log n) ^ (lam⁻¹ * Real.log (1 - β)) := by
      refine (pow_le_pow_left₀
        (one_sub_two_mul_div_sq_nonneg (by omega : k n ≤ n)) hbase S_n).trans ?_
      have hfl : lam⁻¹ * Real.log (Real.log n) - 1 < (S_n : ℝ) := by
        rw [← blWindowScale_def]; exact Nat.sub_one_lt_floor _
      refine (Real.log_le_log_iff (pow_pos h1β_pos _)
        (mul_pos (inv_pos.mpr h1β_pos) (Real.rpow_pos_of_pos hlog_pos _))).mp ?_
      rw [Real.log_pow, Real.log_mul (inv_ne_zero h1β_pos.ne')
        (Real.rpow_pos_of_pos hlog_pos _).ne', Real.log_inv, Real.log_rpow hlog_pos]
      have hlog1β_neg : Real.log (1 - β) < 0 := Real.log_neg h1β_pos h1β_lt; nlinarith
    have hpc2 : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) × Fin (n + 1) ↦
          Real.sqrt n / Real.log (Real.log n) < ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ)),
          (blCoupledMatrix n (k n) ^ S_n) (x₀, y₀) z ≤
        q ^ S_n * (2 * κ₂ * Real.log (Real.log n)) := by
      refine hpc.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinit_dist
        (pow_nonneg (one_sub_two_mul_div_sq_nonneg (by omega : k n ≤ n)) S_n))
        (by positivity)).trans_eq ?_)
      dsimp [q]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hloglog_pos.ne']
    refine hpc2.trans ((mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans ?_)
    have hring : ((1 - β)⁻¹ * (Real.log n) ^ (lam⁻¹ * Real.log (1 - β))) *
        (2 * κ₂ * Real.log (Real.log n)) = (1 - β)⁻¹ * (2 * κ₂) *
        ((Real.log n) ^ (lam⁻¹ * Real.log (1 - β)) * Real.log (Real.log n)) := by ring
    linarith [htail_lt.le]
  have hsingle_win (z₀ : Fin (n + 1)) (hz₀ : |(z₀ : ℝ) - (n : ℝ) / 2| < κ₂ * Real.sqrt n) :
      blPathMeasure (isStochasticMatrix_blMatrix n (k n)) z₀ S_n {ω₁ | E_win ω₁} ≤
        ENNReal.ofReal (4 * C₂ / κ₃ ^ 2) := by
    have h42 := hp42 ((κ₃ / 2) * r_n) (by positivity) z₀ hz₀; dsimp only at h42
    rw [Nat.zero_add] at h42; rw [show {ω₁ | E_win ω₁} = {ω₁ : Fin (S_n + 1) → Fin (n + 1) |
        ∃ t : Fin (S_n + 1), 0 ≤ (t : ℕ) ∧ (κ₃ / 2) * r_n < |(ω₁ t : ℝ) - (n : ℝ) / 2|} by
      ext ω₁; simp [E_win]]
    refine h42.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog_sq : ((Real.log n) ^ (|P_lam| / 2)) ^ (2 : ℕ) = (Real.log n) ^ |P_lam| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    have hr_sq : ((κ₃ / 2) * r_n) ^ 2 = (κ₃ ^ 2 / 4) * (n : ℝ) * (Real.log n) ^ |P_lam| := by
      dsimp [r_n]; rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, hlog_sq]; ring
    have hne1 : (κ₃ ^ 2 / 4) * (n : ℝ) * (Real.log n) ^ |P_lam| ≠ 0 := by
      have : (Real.log n) ^ |P_lam| ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'; positivity
    rw [hr_sq]; exact (by field_simp [hn0, hne1, pow_ne_zero 2 hκ₃.ne'] :
      C₂ * (n : ℝ) / ((κ₃ ^ 2 / 4) * (n : ℝ) * (Real.log n) ^ |P_lam|) *
        (Real.log n) ^ |P_lam| = 4 * C₂ / κ₃ ^ 2).le
  have hfst := (blPathMeasure_coupled_fst_eq x₀ y₀ {ω₁ | E_win ω₁}).le.trans (hsingle_win x₀ hx₀)
  have hsnd := (blPathMeasure_coupled_snd_eq x₀ y₀ {ω₁ | E_win ω₁}).le.trans (hsingle_win y₀ hy₀)
  refine (measure_mono hunion_sub).trans ((measure_union_le _ _).trans
    ((add_le_add_right (measure_union_le _ _) _).trans
      ((add_le_add hdist_bound (add_le_add hfst hsnd)).trans_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma blCoupledPath_dist_last_le {n k T : ℕ} {x₀ y₀ : Fin (n + 1)}
    {ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)}
    (hw : blPathWeight (blCoupledMatrix n k) (x₀, y₀) T ω ≠ 0) :
    |((ω (Fin.last T)).1 : ℤ) - ((ω (Fin.last T)).2 : ℤ)| ≤ |(x₀ : ℤ) - (y₀ : ℤ)| := by
  have hstep : ∀ m : ℕ, (hm : m ≤ T) →
      |((ω ⟨m, Nat.lt_succ_of_le hm⟩).1 : ℤ) - ((ω ⟨m, Nat.lt_succ_of_le hm⟩).2 : ℤ)| ≤
        |(x₀ : ℤ) - (y₀ : ℤ)| := by
    intro m hm; induction m with
    | zero =>
      have h0 : ω 0 = (x₀, y₀) := by by_contra hne; exact hw (by simp [blPathWeight_def, hne])
      simp [h0]
    | succ m ih =>
      let idx : Fin T := ⟨m, by omega⟩
      have hpm : blCoupledMatrix n k (ω idx.castSucc) (ω idx.succ) ≠ 0 := fun h0m ↦
        hw (mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ idx) h0m)))
      have hle_step : |((ω idx.succ).1 : ℤ) - ((ω idx.succ).2 : ℤ)| ≤
          |((ω idx.castSucc).1 : ℤ) - ((ω idx.castSucc).2 : ℤ)| := by
        by_contra! hgt; exact hpm (by simpa using blCoupledMatrix_pow_dist_eq_zero_of_gt n k 1 hgt)
      exact hle_step.trans (ih (by omega))
  exact hstep T le_rfl

/-- Using monotone nonincreasing distance `|X_t - Y_t|` and Chebyshev at `2 ⌊s_n⌋`,
`ℙ(τ₄(κ₄) > 2 ⌊s_n⌋) ≤ C / κ₄²`. -/
theorem blCoupled_prob_tau4_gt_le {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∃ C > 0, ∀ κ₃ > 0, ∀ κ₄ > 0, ∀ᶠ n : ℕ in atTop, ∀ x₀ y₀ : Fin (n + 1),
      let S_n := Nat.floor (blWindowScale lam n); let P_lam := Real.log (1 - 2 * lam) * (2 / lam)
      let r_n := Real.sqrt n * (Real.log n) ^ (|P_lam| / 2)
      |(x₀ : ℝ) - (n : ℝ) / 2| < κ₃ * r_n → |(y₀ : ℝ) - (n : ℝ) / 2| < κ₃ * r_n →
      |(x₀ : ℝ) - (y₀ : ℝ)| ≤ Real.sqrt n / Real.log (Real.log n) →
      blPathMeasure (isStochasticMatrix_blCoupledMatrix n (k n)) (x₀, y₀) (2 * S_n)
        {ω | 2 * S_n < blTau4 n κ₄ (2 * S_n) ω} ≤ ENNReal.ofReal (C / κ₄ ^ 2) := by
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  have hlog_neg : Real.log (1 - 2 * lam) < 0 := Real.log_neg (by linarith) (by linarith)
  set K : ℝ := Real.exp (4 * |Real.log (1 - 2 * lam)|)
  refine ⟨1, zero_lt_one, fun κ₃ hκ₃ κ₄ hκ₄ ↦ ?_⟩
  have hlim2 := tendsto_blEigen2_pow_div hk (eventually_two_floor_window_le hlam0)
  set P_lam := Real.log (1 - 2 * lam) * (2 / lam)
  have hP_neg : P_lam < 0 := mul_neg_of_neg_of_pos hlog_neg (by positivity)
  filter_upwards [(tendsto_order.mp hlim2).2 2 (by norm_num),
    (tendsto_order.mp (tendsto_const_mul_rpow_neg_abs_log_zero
      (C := 2 * K * (8 * κ₃ ^ 2 + 1)) hP_neg)).2 1 zero_lt_one,
    blSwapAssump_eventually_two_mul_lt hk, eventually_ge_atTop 3] with n hlim2_n hrpow_lt h2k hn3
  intro x₀ y₀ S_n P_lam' r_n hx₀ hy₀ hxy₀; have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := (by linarith); have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlog_pos : 0 < Real.log n := (by linarith [one_le_log_of_three_le hn3])
  let μ := blPathMeasure (isStochasticMatrix_blCoupledMatrix n (k n)) (x₀, y₀) (2 * S_n)
  let E_end : Set (Fin (2 * S_n + 1) → Fin (n + 1) × Fin (n + 1)) :=
    {ω | κ₄ * Real.sqrt n ≤ |((ω (Fin.last (2 * S_n))).1 : ℝ) - (n : ℝ) / 2| ∨
      κ₄ * Real.sqrt n ≤ |((ω (Fin.last (2 * S_n))).2 : ℝ) - (n : ℝ) / 2|}
  have hsupp_bound : μ {ω | 2 * S_n < blTau4 n κ₄ (2 * S_n) ω} ≤ μ E_end := by
    rw [blPathMeasure_apply_eq, blPathMeasure_apply_eq]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun ω _ ↦ ?_)
    by_cases hw : blPathWeight (blCoupledMatrix n (k n)) (x₀, y₀) (2 * S_n) ω = 0
    · simp [hw]
    · refine mul_le_mul_of_nonneg_left ?_ ((isProbDist_blPathWeight
          (isStochasticMatrix_blCoupledMatrix n (k n)) (x₀, y₀) (2 * S_n)).nonneg ω)
      split_ifs with htau hend hend
      · exact le_rfl
      · exfalso; simp only [E_end, Set.mem_ofPred_eq, not_or, not_le] at hend
        have hcast := (Int.cast_le (R := ℝ)).mpr (blCoupledPath_dist_last_le hw)
        rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hcast
        exact (lt_blFirstHit_iff (2 * S_n) _ ω).mp htau (Fin.last (2 * S_n))
          ⟨by simpa using hcast.trans hxy₀, hend.1, hend.2⟩
      · norm_num
      · exact le_rfl
  set E2 : ℝ := ((Real.log n) ^ |P_lam|)⁻¹ ^ 2
  have hf2_pow : |blEigen2 n (k n) ^ (2 * S_n)| ≤ (2 * K * E2 * n) / (n : ℝ) := by
    have hle1 : blEigen2 n (k n) ^ (2 * S_n) ≤ 2 * (1 - 2 * lam) ^ (2 * (2 * S_n)) :=
      (div_le_iff₀ (pow_pos (by linarith : 0 < 1 - 2 * lam) _)).mp hlim2_n.le
    have hexp_le : (1 - 2 * lam) ^ (2 * (2 * S_n)) ≤ K * E2 := by
      conv_lhs => rw [show 2 * (2 * S_n) = 2 * S_n * 2 by ring, pow_mul]
      refine (pow_le_pow_left₀ (pow_nonneg (by linarith) _)
        (one_sub_two_lam_pow_two_floor_le hlam0 hlam1 hn3) 2).trans_eq ?_
      dsimp [K, E2]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _),
      mul_div_cancel_right₀ _ hn0]; linarith
  have hsingle (z₀ : Fin (n + 1)) (hz₀ : |(z₀ : ℝ) - (n : ℝ) / 2| < κ₃ * r_n) :
      ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ κ₄ * Real.sqrt n ≤ |(x : ℝ) - (n : ℝ) / 2|),
        (blMatrix n (k n) ^ (2 * S_n)) z₀ x ≤ 1 / (2 * κ₄ ^ 2) := by
    have hf2z : |blEigen2 n z₀| ≤ (8 * κ₃ ^ 2 + 1) * (Real.log n) ^ |P_lam| / (n : ℝ) :=
      abs_blEigen2_le_of_window hn3 z₀ hκ₃ (abs_nonneg _)
        (by dsimp [r_n, P_lam'] at hz₀; exact hz₀.le.trans_eq (mul_assoc _ _ _).symm)
    have hrpow_inv : E2 * (Real.log n) ^ |P_lam| = (Real.log n) ^ (-|P_lam|) := by
      dsimp [E2]; rw [Real.rpow_neg hlog_pos.le, sq, mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hlog_pos _).ne', mul_one]
    have hbm : (2 * K * E2 * n) * ((8 * κ₃ ^ 2 + 1) * (Real.log n) ^ |P_lam| / (n : ℝ)) ≤ 1 := by
      have : (2 * K * E2 * n) * ((8 * κ₃ ^ 2 + 1) * (Real.log n) ^ |P_lam| / (n : ℝ)) =
          2 * K * (8 * κ₃ ^ 2 + 1) * (Real.log n) ^ (-|P_lam|) := by
        rw [← hrpow_inv]; field_simp [hn0]
      linarith [hrpow_lt.le]
    have hbm' := mul_le_mul_of_nonneg_right hbm (by positivity : 0 ≤ 2 * κ₄ ^ 2)
    refine (single_chain_center_gt_le_of_abs hn3 (by omega) z₀ hκ₄ (by positivity) (by positivity)
      hf2_pow hf2z).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [sq_nonneg κ₄]
  refine hsupp_bound.trans ((blPathMeasure_last_filter_eq (isStochasticMatrix_blCoupledMatrix n
    (k n)) (x₀, y₀) (2 * S_n) (fun z ↦ κ₄ * Real.sqrt n ≤ |(z.1 : ℝ) - (n : ℝ) / 2| ∨
      κ₄ * Real.sqrt n ≤ |(z.2 : ℝ) - (n : ℝ) / 2|)).le.trans (ENNReal.ofReal_le_ofReal
    ((coupled_union_center_gt_le x₀ y₀ (κ₄ * Real.sqrt n)).trans
      ((add_le_add (hsingle x₀ hx₀) (hsingle y₀ hy₀)).trans_eq (by ring)))))

end Papers.arxiv_2203_08647
