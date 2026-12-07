module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bisewski and Grigori Jasnovidov,
   "On the speed of convergence of Piterbarg constants", arXiv:2209.13972v2,
   https://arxiv.org/abs/2209.13972. Original paper copyright (c) 2022 Krzysztof Bisewski and
   Grigori Jasnovidov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode for the
   disclaimer of warranties in Section 5). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See Papers/arxiv_2209_13972/README.md for full attribution details. -/

public import Papers.arxiv_2209_13972.Defs

import Papers.arxiv_2209_13972.FbmModulus
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Infinite-Horizon Tails, `L^q` Moments, and Standardized Process (`arXiv:2209.13972v2`)

This module formalizes under standard Lean axioms the infinite-horizon crossing-tail bounds,
uniform `L^q` (`q > 1`) supremum integrability, and the self-similarity reduction and unique
variance maximization of Lemma 3.1 of Krzysztof Bisewski
and Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*
(`arXiv:2209.13972v2`, Section 3):

1. **Infinite-horizon crossing tail (`exists_crossing_tail_bound`)**: decomposes `[0, ∞)` and
   `(-∞, 0]` into unit blocks `[n, n + 1]` and `[-n - 1, -n]`, combining Gaussian marginal tails
   with Dudley unit-interval oscillation tails to prove stretched-exponential decay
   `P.real {ω | ∃ t : ℝ, T ≤ |t| ∧ 0 < Z_α(t)(ω)} ≤ C * Real.exp (-c * T ^ α)`.
2. **Supremum tail and uniform `L^q` (`q > 1`) integrability**: proves exponential tail decay of
   `sSup (Z_α(·)(ω) '' Set.univ)`, `P`-almost sure boundedness above of `Z_α(·)(ω)` on `ℝ`, and
   uniform `L^q` (`q > 1`) integrability of `piterbargSup B α d Set.univ`.
3. **Self-similarity reduction and unique variance maximizer (Lemma 3.1)**: proves for `x > 1` that
   `P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω}` equals
   `P.real {ω | √(Real.log x) < sup_{t ≥ 0} V(t)}`
   where `V(t) = √2 B_α(t) / ((d + 1) t^α + 1)`, proves that `Var[V(t); P]` attains its unique
   global maximum `1 / (2 * (d + 1))` on `[0, ∞)` at `t₀ = (1 / √(d + 1)) ^ (2 / α)`, and proves
   the exact Brownian (`α = 1`) tail asymptotic with `C₁ = 1, C₂ = 0`.

## Main declarations

* `Papers.arxiv_2209_13972.exists_crossing_tail_bound_Ici`,
  `Papers.arxiv_2209_13972.exists_crossing_tail_bound`.
* `Papers.arxiv_2209_13972.ae_bddAbove_piterbargDriftProcess_univ`,
  `Papers.arxiv_2209_13972.ae_bddAbove_piterbargDriftProcess_Ici`,
  `Papers.arxiv_2209_13972.exists_sSup_piterbargDriftProcess_univ_tail`,
  `Papers.arxiv_2209_13972.exists_gt_one_integrable_rpow_piterbargSup_univ`,
  `Papers.arxiv_2209_13972.integrable_piterbargSup_of_nonempty`.
* `Papers.arxiv_2209_13972.standardizedPiterbargProcess`,
  `Papers.arxiv_2209_13972.standardizedPiterbargProcess_def`,
  `Papers.arxiv_2209_13972.standardizedPiterbargProcess_apply`,
  `Papers.arxiv_2209_13972.measureReal_piterbargSup_Ici_gt_eq_standardized`,
  `Papers.arxiv_2209_13972.variance_standardizedPiterbargProcess`,
  `Papers.arxiv_2209_13972.variance_standardizedPiterbargProcess_le`,
  `Papers.arxiv_2209_13972.variance_standardizedPiterbargProcess_max_unique`,
  `Papers.arxiv_2209_13972.lemma_tail_behaviour_pick_const_one`.

## Source correspondence

* `speed_of_convergence_piterbarg_01_11_2022.tex`
  (`arXiv:2209.13972v2`):
  * Lemma 3.1 (lines 294–319):
    `standardizedPiterbargProcess`, `measureReal_piterbargSup_Ici_gt_eq_standardized`,
    `variance_standardizedPiterbargProcess`, `variance_standardizedPiterbargProcess_le`,
    `variance_standardizedPiterbargProcess_max_unique`, `lemma_tail_behaviour_pick_const_one`.
  * Section 3, Proof of Theorem 2.2 (lines 430–446): `exists_crossing_tail_bound`,
    `exists_gt_one_integrable_rpow_piterbargSup_univ`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2209_13972

/-! ### 1. Unit-Block Decomposition and Infinite-Horizon Crossing Tail -/

section InfiniteHorizonTail

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t := by
  have h' : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t := h
  have hnull : P (s \ t) = 0 := by
    rw [ae_iff] at h'
    exact measure_mono_null
      (fun ω (hω : ω ∈ s \ t) ↦ show ¬ (ω ∈ s → ω ∈ t) from fun himp ↦ hω.2 (himp hω.1)) h'
  calc P.real s ≤ P.real (t ∪ (s \ t)) :=
        measureReal_mono (fun ω hω ↦ by by_cases ht : ω ∈ t <;> simp [hω, ht]) (measure_ne_top P _)
    _ ≤ P.real t + P.real (s \ t) := measureReal_union_le _ _
    _ = P.real t := by simp [Measure.real, hnull]

private lemma summable_one_div_nat_sq : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  let g : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have htel : Summable (fun k : ℕ ↦ g k - g (k + 1)) := by
    refine summable_of_sum_range_le (c := 1) (fun k ↦ ?_) (fun N ↦ ?_)
    · dsimp [g]
      have h1 : 0 < (k : ℝ) + 1 := by positivity
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by push_cast; linarith))
    · rw [Finset.sum_range_sub']
      dsimp [g]; push_cast
      have h1 : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
      linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (htel.mul_left 2)
  dsimp [g]; push_cast
  have h1 : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have h2 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) =
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp [h1.ne']; ring
  rw [hdiff, mul_one_div]
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]

private lemma summable_exp_neg_mul_nat_rpow {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    Summable (fun n : ℕ ↦ Real.exp (-κ * (n : ℝ) ^ α)) := by
  rw [← summable_nat_add_iff 1]
  let m : ℕ := Nat.ceil (2 / α)
  have hm_ge : 2 ≤ α * (m : ℝ) := (div_le_iff₀' hα).mp (Nat.le_ceil (2 / α))
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_nat_add_iff 1).mpr summable_one_div_nat_sq |>.mul_left ((m.factorial : ℝ) / κ ^ m))
  let n : ℕ := k + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by dsimp [n]; push_cast; linarith
  let y : ℝ := κ * (n : ℝ) ^ α
  have hy_pos : 0 < y := mul_pos hκ (Real.rpow_pos_of_pos hn_pos α)
  have hpow_le_exp : y ^ m / (m.factorial : ℝ) ≤ Real.exp y :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg hy_pos.le (m + 1))
  have hexp_le : Real.exp (-y) ≤ (m.factorial : ℝ) / y ^ m := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity), inv_div]
    exact hpow_le_exp
  have hyn_ge : κ ^ m * (n : ℝ) ^ 2 ≤ y ^ m := by
    dsimp [y]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) m, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (n : ℝ) 2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hm_ge) (by positivity)
  calc Real.exp (-κ * ((k + 1 : ℕ) : ℝ) ^ α) = Real.exp (-y) := by dsimp [y, n]; ring_nf
    _ ≤ (m.factorial : ℝ) / y ^ m := hexp_le
    _ ≤ (m.factorial : ℝ) / (κ ^ m * (n : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hyn_ge
    _ = ((m.factorial : ℝ) / κ ^ m) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by dsimp [n]; ring

/-- Dudley unit-block oscillation tail bound for two-sided fractional Brownian motion. -/
private lemma unit_block_osc_tail {α K_sup c_dud T_thr : ℝ} (hα0 : 0 < α)
    (hK_pos : 0 < K_sup) (hc_dud : c_dud = 1 / (16 * K_sup ^ 2))
    (hT_ge : 4 * √2 * K_sup ≤ T_thr)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ}
    (hdudley : ∀ {B' : ℝ → Ω → ℝ},
      IsTwoSidedFBM (α / 2) B' P →
      ∀ u : ℝ, 0 ≤ u →
        P.real {ω | K_sup * (1 + u) ≤ ⨆ t : Set.Icc (0 : ℝ) 1, |B' (t : ℝ) ω|} ≤
          4 * Real.exp (-u ^ 2 / 2))
    (hB : IsTwoSidedFBM (α / 2) B P) (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    P.real {ω | z ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1,
      |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|} ≤
    4 * Real.exp (-c_dud * z ^ 2 + c_dud * T_thr ^ 2) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hc_pos : 0 < c_dud := by rw [hc_dud]; positivity
  by_cases hzt : z < T_thr
  · have hsq_z : z ^ 2 ≤ T_thr ^ 2 := pow_le_pow_left₀ hz hzt.le 2
    have h1 : (1 : ℝ) ≤ Real.exp (-c_dud * z ^ 2 + c_dud * T_thr ^ 2) :=
      Real.one_le_exp (by nlinarith)
    have hprob1 : P.real {ω | z ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1,
        |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
        (by simp [Measure.real_def])
    exact hprob1.trans (by linarith)
  · push Not at hzt
    let B_n : ℝ → Ω → ℝ := fun w ω ↦ B (w + (n : ℝ)) ω - B (n : ℝ) ω
    have hBn : IsTwoSidedFBM (α / 2) B_n P := hB.shift_sub (half_pos hα0) (n : ℝ)
    let u : ℝ := z / (√2 * K_sup) - 1
    have hu_ge : z / (2 * √2 * K_sup) ≤ u := by
      have h1 : 1 ≤ z / (2 * √2 * K_sup) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : z / (√2 * K_sup) = 2 * (z / (2 * √2 * K_sup)) := by
        field_simp [Real.sqrt_ne_zero'.mpr two_pos, hK_pos.ne']
      dsimp [u]; linarith
    have hu_nn : 0 ≤ u := (div_nonneg hz (by positivity)).trans hu_ge
    have heq_z : K_sup * (1 + u) = z / √2 := by
      dsimp [u]; field_simp [Real.sqrt_ne_zero'.mpr two_pos, hK_pos.ne']; ring
    have hsub : {ω | z ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1, |B_n (w : ℝ) ω|} ⊆
        {ω | K_sup * (1 + u) ≤ ⨆ w : Set.Icc (0 : ℝ) 1, |B_n (w : ℝ) ω|} := fun ω hω ↦ by
      change K_sup * (1 + u) ≤ _
      rw [heq_z]; exact (div_le_iff₀' (Real.sqrt_pos.mpr two_pos)).mpr hω
    have htail :=
      (measureReal_mono hsub (measure_ne_top P _)).trans (hdudley (B' := B_n) hBn u hu_nn)
    have hsq : z ^ 2 / (8 * K_sup ^ 2) ≤ u ^ 2 := by
      have h1 : (z / (2 * √2 * K_sup)) ^ 2 ≤ u ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hz (by positivity)) hu_ge 2
      have h2 : (z / (2 * √2 * K_sup)) ^ 2 = z ^ 2 / (8 * K_sup ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
      linarith
    have hsup_eq : ∀ ω, (⨆ w : Set.Icc (0 : ℝ) 1, |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|) =
        ⨆ w : Set.Icc (0 : ℝ) 1, |B_n (w : ℝ) ω| := fun ω ↦ by
      congr 1; ext w; dsimp [B_n]; rw [add_comm]
    have hset_eq : {ω | z ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1,
          |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|} =
        {ω | z ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1, |B_n (w : ℝ) ω|} := by
      ext ω; simp only [Set.mem_ofPred_eq, hsup_eq ω]
    rw [hset_eq]
    refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have h1 : -u ^ 2 / 2 ≤ -(z ^ 2 / (8 * K_sup ^ 2)) / 2 := by linarith
    have h2 : -(z ^ 2 / (8 * K_sup ^ 2)) / 2 = -c_dud * z ^ 2 := by rw [hc_dud]; ring
    linarith [mul_nonneg hc_pos.le (sq_nonneg T_thr)]

/-- Gaussian endpoint tail bound on block `[n, n + 1]` (`n ≥ 1`). -/
private lemma block_drift_gauss_tail {α d c_y c_n : ℝ} (hα0 : 0 < α) (hd : 0 < d)
    (hc_y : c_y = 1 + d ^ 2 / (8 * (1 + d))) (hc_n : c_n ≤ d ^ 2 / 32)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    P.real {ω | ((1 + d / 2) / (1 + d)) * (y + (1 + d) * (n : ℝ) ^ α) < √2 * B (n : ℝ) ω} ≤
      Real.exp (-c_y * y - c_n * (n : ℝ) ^ α) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := (1 + d / 2) / (1 + d)
  let A : ℝ := y + (1 + d) * (n : ℝ) ^ α
  let z₁ : ℝ := θ * A
  have hθ_pos : 0 < θ := by positivity
  have hA_pos : 0 < A := by positivity
  have hz₁_pos : 0 < z₁ := mul_pos hθ_pos hA_pos
  have hgauss_law : HasLaw (fun ω ↦ √2 * B (n : ℝ) ω)
      (gaussianReal 0 (2 * (n : ℝ) ^ α).toNNReal) P := by
    have hB_law := hB.hasLaw_eval_div_two hα0.ne' (n : ℝ)
    have hmeas_mul : Measurable (fun x : ℝ ↦ √2 * x) := by fun_prop
    have hcomp : HasLaw (fun ω ↦ √2 * B (n : ℝ) ω)
        ((gaussianReal 0 (|(n : ℝ)| ^ α).toNNReal).map (fun x : ℝ ↦ √2 * x)) P :=
      ⟨hmeas_mul.comp_aemeasurable hB_law.aemeasurable, by
        change Measure.map ((fun x : ℝ ↦ √2 * x) ∘ B (n : ℝ)) P = _
        rw [← AEMeasurable.map_map_of_aemeasurable
          hmeas_mul.aemeasurable hB_law.aemeasurable, hB_law.map_eq]⟩
    rw [gaussianReal_map_const_mul] at hcomp
    convert hcomp using 2
    · simp
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity), abs_of_pos hn_pos]
      simp [NNReal.coe_mk, Real.sq_sqrt zero_le_two]
  have hv_pos : (0 : ℝ) < (2 * (n : ℝ) ^ α).toNNReal := by
    rw [Real.coe_toNNReal _ (by positivity)]; positivity
  have hmap_tail : P.real {ω | z₁ < √2 * B (n : ℝ) ω} =
      (gaussianReal 0 (2 * (n : ℝ) ^ α).toNNReal).real (Set.Ioi z₁) := by
    rw [← hgauss_law.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hgauss_law.aemeasurable measurableSet_Ioi]
    rfl
  have hstd_eq : (gaussianReal 0 (2 * (n : ℝ) ^ α).toNNReal).real (Set.Ioi z₁) =
      gaussianQ (z₁ / √((2 * (n : ℝ) ^ α).toNNReal)) := by
    rw [gaussianQ_eq_measureReal_Ioi]
    have h01 : gaussianReal 0 (2 * (n : ℝ) ^ α).toNNReal =
        (gaussianReal 0 1).map (fun x : ℝ ↦ √((2 * (n : ℝ) ^ α).toNNReal) * x) := by
      rw [gaussianReal_map_const_mul]; congr 1; · simp
      apply NNReal.coe_injective; simp
    rw [h01, Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 2; ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀' (Real.sqrt_pos.mpr hv_pos)]
  change P.real {ω | z₁ < √2 * B (n : ℝ) ω} ≤ _
  rw [hmap_tail, hstd_eq]
  refine (gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity)).trans ?_
  have hhalf : (1 / 2 : ℝ) * Real.exp (-(z₁ / √((2 * (n : ℝ) ^ α).toNNReal)) ^ 2 / 2) ≤
      Real.exp (-(z₁ / √((2 * (n : ℝ) ^ α).toNNReal)) ^ 2 / 2) := by
    linarith [Real.exp_pos (-(z₁ / √((2 * (n : ℝ) ^ α).toNNReal)) ^ 2 / 2)]
  refine hhalf.trans (Real.exp_le_exp.mpr ?_)
  have hsq_eq : -(z₁ / √((2 * (n : ℝ) ^ α).toNNReal)) ^ 2 / 2 =
      -(θ ^ 2 * A ^ 2) / (4 * (n : ℝ) ^ α) := by
    rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg _), Real.coe_toNNReal _ (by positivity)]
    dsimp [z₁]; ring
  rw [hsq_eq]
  let ε : ℝ := d ^ 2 / (8 * (1 + d / 2) ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    dsimp [ε]; rw [div_lt_one (by positivity)]; nlinarith
  have h1ε_id : (1 - ε) * θ ^ 2 * (1 + d) = c_y := by
    rw [hc_y]; dsimp [ε, θ]
    field_simp [(by linarith : 1 + d / 2 ≠ 0), (by linarith : 1 + d ≠ 0)]; ring
  have hε_id : ε * θ ^ 2 * (1 + d) ^ 2 / 4 = d ^ 2 / 32 := by
    dsimp [ε, θ]; field_simp [(by linarith : 1 + d / 2 ≠ 0), (by linarith : 1 + d ≠ 0)]; ring
  have hA_amgm : 4 * y * ((1 + d) * (n : ℝ) ^ α) ≤ A ^ 2 := by
    dsimp [A]; nlinarith [sq_nonneg (y - (1 + d) * (n : ℝ) ^ α)]
  have hA_tail : ((1 + d) * (n : ℝ) ^ α) ^ 2 ≤ A ^ 2 := by
    dsimp [A]
    nlinarith [sq_nonneg y, mul_nonneg hy (show 0 ≤ (1 + d) * (n : ℝ) ^ α by positivity)]
  have hdiv_ge : c_y * y + (d ^ 2 / 32) * (n : ℝ) ^ α ≤
      θ ^ 2 * A ^ 2 / (4 * (n : ℝ) ^ α) := by
    rw [le_div_iff₀ (by positivity)]
    have hp1 : (1 - ε) * θ ^ 2 * (4 * y * ((1 + d) * (n : ℝ) ^ α)) ≤
        (1 - ε) * θ ^ 2 * A ^ 2 :=
      mul_le_mul_of_nonneg_left hA_amgm (mul_nonneg (sub_nonneg.mpr hε_lt1.le) (sq_nonneg θ))
    have hp2 : ε * θ ^ 2 * ((1 + d) * (n : ℝ) ^ α) ^ 2 ≤ ε * θ ^ 2 * A ^ 2 :=
      mul_le_mul_of_nonneg_left hA_tail (mul_nonneg hε_pos.le (sq_nonneg θ))
    calc (c_y * y + (d ^ 2 / 32) * (n : ℝ) ^ α) * (4 * (n : ℝ) ^ α)
        = ((1 - ε) * θ ^ 2 * (1 + d)) * y * (4 * (n : ℝ) ^ α) +
            (ε * θ ^ 2 * (1 + d) ^ 2 / 4) * (n : ℝ) ^ α * (4 * (n : ℝ) ^ α) := by
          rw [h1ε_id, hε_id]; ring
      _ = (1 - ε) * θ ^ 2 * (4 * y * ((1 + d) * (n : ℝ) ^ α)) +
            ε * θ ^ 2 * ((1 + d) * (n : ℝ) ^ α) ^ 2 := by ring
      _ ≤ θ ^ 2 * A ^ 2 := by linarith
  have hcn_mul : c_n * (n : ℝ) ^ α ≤ (d ^ 2 / 32) * (n : ℝ) ^ α :=
    mul_le_mul_of_nonneg_right hc_n (by positivity)
  rw [neg_div]
  linarith only [hdiv_ge, hcn_mul]

/-- Oscillation tail bound on block `[n, n + 1]` (`n ≥ 1`). -/
private lemma block_drift_osc_tail {α d c_dud c_y c_n T_thr T_y : ℝ} (hα0 : 0 < α) (hd : 0 < d)
    (hcdud_pos : 0 < c_dud) (hcy_pos : 0 < c_y)
    (hT_y : T_y = c_y / (c_dud * (d / (2 * (1 + d))) ^ 2))
    (hc_n : c_n ≤ c_dud * (d / (2 * (1 + d))) ^ 2 * (1 + d) ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ}
    (hunit_osc : ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
      P.real {ω | z ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1,
        |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|} ≤
      4 * Real.exp (-c_dud * z ^ 2 + c_dud * T_thr ^ 2))
    {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    P.real {ω | (d / (2 * (1 + d))) * (y + (1 + d) * (n : ℝ) ^ α) ≤
      √2 * ⨆ w : Set.Icc (0 : ℝ) 1, |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|} ≤
      4 * Real.exp (c_dud * T_thr ^ 2 + c_y * T_y) * Real.exp (-c_y * y - c_n * (n : ℝ) ^ α) := by
  let η : ℝ := d / (2 * (1 + d))
  let A : ℝ := y + (1 + d) * (n : ℝ) ^ α
  let z₂ : ℝ := η * A
  have hη_pos : 0 < η := by positivity
  have hA_pos : 0 < A := by positivity
  have hz₂_pos : 0 < z₂ := mul_pos hη_pos hA_pos
  change P.real {ω | z₂ ≤ _} ≤ _
  refine (hunit_osc n z₂ hz₂_pos.le).trans ?_
  have hexp_eq : 4 * Real.exp (-c_dud * z₂ ^ 2 + c_dud * T_thr ^ 2) =
      4 * Real.exp (c_dud * T_thr ^ 2 + c_y * T_y) *
        Real.exp (-c_dud * z₂ ^ 2 - c_y * T_y) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hexp_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (by norm_num) (Real.exp_nonneg _))
  have hz₂_lb : η ^ 2 * y ^ 2 + η ^ 2 * (1 + d) ^ 2 * (n : ℝ) ^ α ≤ z₂ ^ 2 := by
    set B_val : ℝ := (1 + d) * (n : ℝ) ^ α
    have hB_nn : 0 ≤ B_val := by positivity
    have hA2 : y ^ 2 + B_val ^ 2 ≤ (y + B_val) ^ 2 := by
      calc y ^ 2 + B_val ^ 2
          ≤ y ^ 2 + 2 * (y * B_val) + B_val ^ 2 := by linarith only [mul_nonneg hy hB_nn]
        _ = (y + B_val) ^ 2 := by ring
    have hna1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hn) hα0.le
    have hna2 : (n : ℝ) ^ α ≤ ((n : ℝ) ^ α) ^ 2 := by
      calc (n : ℝ) ^ α = 1 * (n : ℝ) ^ α := (one_mul _).symm
        _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ α := mul_le_mul_of_nonneg_right hna1 (by positivity)
        _ = ((n : ℝ) ^ α) ^ 2 := (sq _).symm
    calc η ^ 2 * y ^ 2 + η ^ 2 * (1 + d) ^ 2 * (n : ℝ) ^ α
        ≤ η ^ 2 * y ^ 2 + η ^ 2 * (1 + d) ^ 2 * ((n : ℝ) ^ α) ^ 2 := by gcongr
      _ = η ^ 2 * (y ^ 2 + B_val ^ 2) := by dsimp [B_val]; ring
      _ ≤ η ^ 2 * (y + B_val) ^ 2 := mul_le_mul_of_nonneg_left hA2 (sq_nonneg η)
      _ = z₂ ^ 2 := by dsimp [z₂, A, B_val]; ring
  have hy_lin : c_y * y ≤ c_dud * η ^ 2 * y ^ 2 + c_y * T_y := by
    by_cases hyT : y ≤ T_y
    · have : c_y * y ≤ c_y * T_y := mul_le_mul_of_nonneg_left hyT hcy_pos.le
      linarith only [this, mul_nonneg (mul_nonneg hcdud_pos.le (sq_nonneg η)) (sq_nonneg y)]
    · push Not at hyT
      have hT_eq : c_dud * η ^ 2 * T_y = c_y := by
        rw [hT_y]; dsimp [η]; field_simp [hcdud_pos.ne', hη_pos.ne']
      have h1 : c_y * y ≤ c_dud * η ^ 2 * y ^ 2 := by
        calc c_y * y = (c_dud * η ^ 2 * T_y) * y := by rw [hT_eq]
          _ ≤ (c_dud * η ^ 2 * y) * y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hyT.le (mul_nonneg hcdud_pos.le (sq_nonneg η))) hy
          _ = c_dud * η ^ 2 * y ^ 2 := by ring
      have hT_y_pos : 0 < T_y := by rw [hT_y]; positivity
      linarith only [h1, mul_pos hcy_pos hT_y_pos]
  have hcn_mul : c_n * (n : ℝ) ^ α ≤ (c_dud * η ^ 2 * (1 + d) ^ 2) * (n : ℝ) ^ α :=
    mul_le_mul_of_nonneg_right hc_n (by positivity)
  have hmul_lb : c_dud * (η ^ 2 * y ^ 2 + η ^ 2 * (1 + d) ^ 2 * (n : ℝ) ^ α) ≤
      c_dud * z₂ ^ 2 :=
    mul_le_mul_of_nonneg_left hz₂_lb hcdud_pos.le
  have hdist : c_dud * (η ^ 2 * y ^ 2 + η ^ 2 * (1 + d) ^ 2 * (n : ℝ) ^ α) =
      c_dud * η ^ 2 * y ^ 2 + (c_dud * η ^ 2 * (1 + d) ^ 2) * (n : ℝ) ^ α := by ring
  linarith only [hmul_lb, hdist, hy_lin, hcn_mul]

/-- Combine Dudley oscillation bounds with Gaussian tail estimates across unit blocks. -/
private lemma block_drift_tail_bound {α d : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hd : 0 < d) :
    ∃ C_blk > 0, ∃ c_y > 1, ∃ c_n > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        (∀ y : ℝ, 0 ≤ y →
          P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) 1, y < piterbargDriftProcess B α d t ω} ≤
            C_blk * Real.exp (-c_y * y)) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ y →
          P.real {ω | ∃ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), y < piterbargDriftProcess B α d t ω} ≤
            C_blk * Real.exp (-c_y * y - c_n * (n : ℝ) ^ α)) := by
  obtain ⟨K_sup, hK_pos, _, _, hdudley⟩ := exists_fbm_unit_sup_bounds hα0 hα2
  let c_dud : ℝ := 1 / (16 * K_sup ^ 2)
  have hcdud_pos : 0 < c_dud := by positivity
  let θ : ℝ := (1 + d / 2) / (1 + d)
  let η : ℝ := d / (2 * (1 + d))
  have hθ_pos : 0 < θ := by positivity
  have hη_pos : 0 < η := by positivity
  have hθη : θ + η = 1 := by dsimp [θ, η]; field_simp [(by linarith : 1 + d ≠ 0)]; ring
  let c_y : ℝ := 1 + d ^ 2 / (8 * (1 + d))
  have hcy_gt1 : 1 < c_y := by
    dsimp [c_y]; linarith [show 0 < d ^ 2 / (8 * (1 + d)) by positivity]
  have hcy_pos : 0 < c_y := zero_lt_one.trans hcy_gt1
  let c_n : ℝ := min (d ^ 2 / 32) (c_dud * η ^ 2 * (1 + d) ^ 2)
  let T_thr : ℝ := max (4 * √2 * K_sup) (c_y / c_dud)
  have hT_thr_pos : 0 < T_thr := by positivity
  let T_y : ℝ := c_y / (c_dud * η ^ 2)
  have hT_y_pos : 0 < T_y := by positivity
  let C_blk : ℝ := 5 * Real.exp (c_y * T_thr + c_dud * T_thr ^ 2 + c_y * T_y)
  refine ⟨C_blk, by positivity, c_y, hcy_gt1, c_n, by positivity, ?_⟩
  intro Ω _ P B hB
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hunit_osc : ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
      P.real {ω | z ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1,
        |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|} ≤
      4 * Real.exp (-c_dud * z ^ 2 + c_dud * T_thr ^ 2) :=
    unit_block_osc_tail hα0 hK_pos rfl (le_max_left _ _) (fun hY ↦ (hdudley hY).1) hB
  refine ⟨fun y hy ↦ ?_, fun n hn y hy ↦ ?_⟩
  · have hae_sub : {ω | ∃ t ∈ Set.Icc (0 : ℝ) 1, y < piterbargDriftProcess B α d t ω} ≤ᵐ[P]
        {ω | y ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1, |B ((0 : ℕ) + (w : ℝ)) ω - B (0 : ℕ) ω|} := by
      filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero (half_pos hα0)] with
        ω hcont h0 ⟨t, ht, hlt⟩
      have hbdd : BddAbove (Set.range fun w : Set.Icc (0 : ℝ) 1 ↦
          |B ((0 : ℕ) + (w : ℝ)) ω - B (0 : ℕ) ω|) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.abs.continuousOn
        exact ⟨M, by
          rintro _ ⟨w, rfl⟩
          simp only [Nat.cast_zero, zero_add, h0, sub_zero]
          exact hM ⟨w.1, w.2, rfl⟩⟩
      have hle_sup : |B t ω| ≤ ⨆ w : Set.Icc (0 : ℝ) 1,
          |B ((0 : ℕ) + (w : ℝ)) ω - B (0 : ℕ) ω| := by
        have h1 := le_ciSup hbdd (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)
        simpa only [Nat.cast_zero, zero_add, h0, sub_zero] using h1
      have hdrift : piterbargDriftProcess B α d t ω ≤ √2 * |B t ω| := by
        rw [piterbargDriftProcess_apply]
        have h1 : B t ω ≤ |B t ω| := le_abs_self _
        have h2 : 0 ≤ (1 + d) * |t| ^ α :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
        nlinarith [Real.sqrt_nonneg 2]
      change y ≤ _; nlinarith [Real.sqrt_nonneg 2]
    have h0_bound := (measureReal_mono_ae hae_sub).trans (hunit_osc 0 y hy)
    refine h0_bound.trans ?_
    have hexp_le : Real.exp (-c_dud * y ^ 2 + c_dud * T_thr ^ 2) ≤
        Real.exp (c_y * T_thr + c_dud * T_thr ^ 2 + c_y * T_y) * Real.exp (-c_y * y) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      by_cases hyt : y ≤ T_thr
      · have : c_y * y ≤ c_y * T_thr := mul_le_mul_of_nonneg_left hyt (by positivity)
        nlinarith [show 0 < c_dud by positivity, sq_nonneg y,
          show 0 < T_y by positivity, show 0 < c_y by positivity]
      · push Not at hyt
        have hcdud_T : c_y ≤ c_dud * T_thr :=
          (div_le_iff₀' (by positivity)).mp (le_max_right (4 * √2 * K_sup) (c_y / c_dud))
        have hcy_y : c_y * y ≤ c_dud * y ^ 2 := by
          calc c_y * y ≤ (c_dud * T_thr) * y := mul_le_mul_of_nonneg_right hcdud_T hy
            _ ≤ (c_dud * y) * y :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyt.le (by positivity)) hy
            _ = c_dud * y ^ 2 := by ring
        nlinarith [show 0 < T_thr by positivity, show 0 < c_y by positivity,
          show 0 < T_y by positivity]
    dsimp [C_blk]; linarith [Real.exp_pos (-c_dud * y ^ 2 + c_dud * T_thr ^ 2)]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge1 hα0.le
    let A : ℝ := y + (1 + d) * (n : ℝ) ^ α
    have hA_pos : 0 < A := by positivity
    let z₁ : ℝ := θ * A
    let z₂ : ℝ := η * A
    have hz₁_pos : 0 < z₁ := mul_pos hθ_pos hA_pos
    have hz₂_pos : 0 < z₂ := mul_pos hη_pos hA_pos
    have hz_sum : z₁ + z₂ = A := by
      dsimp [z₁, z₂]; rw [← add_mul, hθη, one_mul]
    have hae_sub :
        {ω | ∃ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), y < piterbargDriftProcess B α d t ω} ≤ᵐ[P]
        {ω | z₁ < √2 * B (n : ℝ) ω} ∪
        {ω | z₂ ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1, |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|} := by
      filter_upwards [hB.ae_continuous] with ω hcont ⟨t, ht, hlt⟩
      set S_osc : ℝ := ⨆ w : Set.Icc (0 : ℝ) 1, |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|
      have hbdd : BddAbove (Set.range fun w : Set.Icc (0 : ℝ) 1 ↦
          |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
          ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const).abs.continuousOn
        exact ⟨M, by rintro _ ⟨w, rfl⟩; exact hM ⟨w.1, w.2, rfl⟩⟩
      let w : Set.Icc (0 : ℝ) 1 := ⟨t - (n : ℝ), sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      have hw_eq : (n : ℝ) + (w : ℝ) = t := by dsimp [w]; ring
      have hinc_le : B t ω - B (n : ℝ) ω ≤ S_osc := by
        calc B t ω - B (n : ℝ) ω ≤ |B t ω - B (n : ℝ) ω| := le_abs_self _
          _ = |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω| := by rw [hw_eq]
          _ ≤ S_osc := le_ciSup hbdd w
      have hta_ge : (n : ℝ) ^ α ≤ |t| ^ α := by
        rw [abs_of_nonneg (hn_pos.le.trans ht.1)]
        exact Real.rpow_le_rpow hn_pos.le ht.1 hα0.le
      rw [piterbargDriftProcess_apply] at hlt
      have hsum_gt : z₁ + z₂ < √2 * B (n : ℝ) ω + √2 * S_osc := by
        rw [hz_sum]; dsimp [A]; nlinarith [Real.sqrt_nonneg 2]
      by_cases h1 : z₁ < √2 * B (n : ℝ) ω
      · exact Or.inl h1
      · push Not at h1
        exact Or.inr (show z₂ ≤ √2 * S_osc by linarith)
    have hgauss_tail : P.real {ω | z₁ < √2 * B (n : ℝ) ω} ≤
        Real.exp (-c_y * y - c_n * (n : ℝ) ^ α) :=
      block_drift_gauss_tail hα0 hd rfl (min_le_left _ _) hB hn hy
    have hosc_tail : P.real {ω | z₂ ≤ √2 * ⨆ w : Set.Icc (0 : ℝ) 1,
        |B ((n : ℝ) + (w : ℝ)) ω - B (n : ℝ) ω|} ≤
        4 * Real.exp (c_dud * T_thr ^ 2 + c_y * T_y) * Real.exp (-c_y * y - c_n * (n : ℝ) ^ α) :=
      block_drift_osc_tail hα0 hd hcdud_pos hcy_pos rfl (min_le_right _ _)
        hunit_osc hn hy
    have hunion := (measureReal_mono_ae hae_sub).trans (measureReal_union_le _ _)
    have hexp_pos : 0 < Real.exp (-c_y * y - c_n * (n : ℝ) ^ α) := Real.exp_pos _
    have hexp_c_ge1 : 1 ≤ Real.exp (c_dud * T_thr ^ 2 + c_y * T_y) :=
      Real.one_le_exp (add_nonneg (mul_nonneg hcdud_pos.le (sq_nonneg T_thr))
        (mul_nonneg hcy_pos.le hT_y_pos.le))
    have hC_ge : 1 + 4 * Real.exp (c_dud * T_thr ^ 2 + c_y * T_y) ≤ C_blk := by
      dsimp [C_blk]
      have hle : Real.exp (c_dud * T_thr ^ 2 + c_y * T_y) ≤
          Real.exp (c_y * T_thr + c_dud * T_thr ^ 2 + c_y * T_y) :=
        Real.exp_le_exp.mpr (by linarith only [mul_pos hcy_pos hT_thr_pos])
      linarith only [hle, hexp_c_ge1]
    have hsum_le : P.real {ω | ∃ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        y < piterbargDriftProcess B α d t ω} ≤
        (1 + 4 * Real.exp (c_dud * T_thr ^ 2 + c_y * T_y)) *
          Real.exp (-c_y * y - c_n * (n : ℝ) ^ α) := by
      linarith only [hunion, hgauss_tail, hosc_tail]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hC_ge hexp_pos.le)

/-- **One-sided crossing tail bound**: for `0 < α < 2` and `0 < d`, there exist constants
`C > 0` and `c > 0` (independent of `B, P, T`) such that for any two-sided fractional Brownian
motion `B` of index `α` under `P` and every `T ≥ 0`,
`P.real {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B α d t ω} ≤ C * Real.exp (-c * T ^ α)`. -/
theorem exists_crossing_tail_bound_Ici {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    ∃ C > 0, ∃ c > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ T : ℝ, 0 ≤ T →
          P.real {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B α d t ω} ≤
            C * Real.exp (-c * T ^ α) := by
  obtain ⟨C_blk, hC_pos, _, _, c_n, hcn_pos, hblk⟩ := block_drift_tail_bound hα0 hα2.le hd
  let c_T : ℝ := (c_n / 2) * (2 : ℝ) ^ (-α)
  have hcT_pos : 0 < c_T := by positivity
  let S_half : ℝ := ∑' n : ℕ, Real.exp (-(c_n / 2) * (n : ℝ) ^ α)
  have hS_sum : Summable (fun n : ℕ ↦ Real.exp (-(c_n / 2) * (n : ℝ) ^ α)) :=
    summable_exp_neg_mul_nat_rpow (half_pos hcn_pos) hα0
  have hS_pos : 0 < S_half :=
    lt_of_lt_of_le (Real.exp_pos _) (hS_sum.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  refine ⟨max (C_blk * S_half) (Real.exp c_T), by positivity, c_T, hcT_pos, ?_⟩
  intro Ω _ P B hB T hT
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  by_cases hT1 : T < 1
  · have hTa_le1 : T ^ α ≤ 1 := Real.rpow_le_one hT hT1.le hα0.le
    have hexp_ge1 : 1 ≤ Real.exp c_T * Real.exp (-c_T * T ^ α) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hprob1 : P.real {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B α d t ω} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
        (by simp [Measure.real_def])
    exact hprob1.trans (hexp_ge1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  · push Not at hT1
    let m : ℕ := Nat.floor T
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hT1)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hT_lt_2m : T ≤ 2 * (m : ℝ) := by
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith [Nat.lt_floor_add_one T]
    have hcT_Ta_le : ∀ n : ℕ, m ≤ n → c_T * T ^ α ≤ (c_n / 2) * (n : ℝ) ^ α := fun n hmn ↦ by
      have hn_ge_m : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hTa_le : T ^ α ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α := by
        calc T ^ α ≤ (2 * (m : ℝ)) ^ α := Real.rpow_le_rpow hT hT_lt_2m hα0.le
          _ = (2 : ℝ) ^ α * (m : ℝ) ^ α := Real.mul_rpow zero_le_two hm_pos.le
          _ ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hn_ge_m hα0.le) (by positivity)
      calc c_T * T ^ α = (c_n / 2) * ((2 : ℝ) ^ (-α) * T ^ α) := by dsimp [c_T]; ring
        _ ≤ (c_n / 2) * ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α * (n : ℝ) ^ α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTa_le (by positivity))
              (by positivity)
        _ = (c_n / 2) * (n : ℝ) ^ α := by
            rw [← mul_assoc ((2 : ℝ) ^ (-α)), ← Real.rpow_add two_pos, neg_add_cancel,
              Real.rpow_zero, one_mul]
    let E : ℕ → Set Ω := fun n ↦
      if m ≤ n then {ω | ∃ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        0 < piterbargDriftProcess B α d t ω} else ∅
    have hsub : {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B α d t ω} ⊆ ⋃ n : ℕ, E n := by
      intro ω ⟨t, htT, hlt⟩
      have ht0 : 0 ≤ t := hT.trans htT
      let n : ℕ := Nat.floor t
      have hmn : m ≤ n := Nat.floor_mono htT
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simp only [E, ite_eq_left hmn, mem_ofPred_eq]
      exact ⟨t, ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩, hlt⟩
    have hterm : ∀ n : ℕ, P.real (E n) ≤
        C_blk * Real.exp (-c_T * T ^ α) * Real.exp (-(c_n / 2) * (n : ℝ) ^ α) := fun n ↦ by
      by_cases hmn : m ≤ n
      · simp only [E, ite_eq_left hmn]
        have hn1 : 1 ≤ n := hm1.trans hmn
        have h1 := (hblk hB).2 n hn1 0 le_rfl
        simp only [mul_zero, zero_sub] at h1
        rw [mul_assoc]
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        linarith [hcT_Ta_le n hmn]
      · simp only [E, ite_eq_right hmn, measureReal_empty]
        positivity
    have hsum_E : Summable (fun n : ℕ ↦ P.real (E n)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm (hS_sum.mul_left _)
    have hE_real_le : P.real (⋃ n : ℕ, E n) ≤ ∑' n : ℕ, P.real (E n) := by
      have hsum_enn : ∑' n : ℕ, P (E n) = ENNReal.ofReal (∑' n : ℕ, P.real (E n)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_E]
        congr 1; ext n
        exact (ENNReal.ofReal_toReal (measure_ne_top P (E n))).symm
      rw [Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)
        ((measure_iUnion_le E).trans_eq hsum_enn)
    calc P.real {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B α d t ω}
        ≤ P.real (⋃ n : ℕ, E n) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑' n : ℕ, P.real (E n) := hE_real_le
      _ ≤ ∑' n : ℕ, C_blk * Real.exp (-c_T * T ^ α) * Real.exp (-(c_n / 2) * (n : ℝ) ^ α) :=
          hsum_E.tsum_le_tsum hterm (hS_sum.mul_left _)
      _ = (C_blk * S_half) * Real.exp (-c_T * T ^ α) := by
          rw [tsum_mul_left]; dsimp [S_half]; ring
      _ ≤ max (C_blk * S_half) (Real.exp c_T) * Real.exp (-c_T * T ^ α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- **Two-sided crossing tail bound**: for `0 < α < 2` and `0 < d`, there exist constants
`C > 0` and `c > 0` (independent of `B, P, T`) such that for any two-sided fractional Brownian
motion `B` of index `α` under `P` and every `T ≥ 0`,
`P.real {ω | ∃ t : ℝ, T ≤ |t| ∧ 0 < piterbargDriftProcess B α d t ω} ≤ C * Real.exp (-c * T ^ α)`.
-/
theorem exists_crossing_tail_bound {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    ∃ C > 0, ∃ c > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ T : ℝ, 0 ≤ T →
          P.real {ω | ∃ t : ℝ, T ≤ |t| ∧ 0 < piterbargDriftProcess B α d t ω} ≤
            C * Real.exp (-c * T ^ α) := by
  obtain ⟨C₁, hC₁, c, hc, hIci⟩ := exists_crossing_tail_bound_Ici hα0 hα2 hd
  refine ⟨2 * C₁, by positivity, c, hc, ?_⟩
  intro Ω _ P B hB T hT
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let B_neg : ℝ → Ω → ℝ := fun u ω ↦ B (-u) ω
  have hB_neg : IsTwoSidedFBM (α / 2) B_neg P := hB.isTwoSidedFBM_neg
  have hsub : {ω | ∃ t : ℝ, T ≤ |t| ∧ 0 < piterbargDriftProcess B α d t ω} ⊆
      {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B α d t ω} ∪
      {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B_neg α d t ω} := by
    intro ω ⟨t, htT, hlt⟩
    rcases le_total 0 t with ht0 | ht0
    · exact Or.inl ⟨t, (abs_of_nonneg ht0) ▸ htT, hlt⟩
    · refine Or.inr ⟨-t, (abs_of_nonpos ht0) ▸ htT, ?_⟩
      dsimp [B_neg]
      rw [piterbargDriftProcess_apply, neg_neg, abs_neg]
      rwa [piterbargDriftProcess_apply] at hlt
  calc P.real {ω | ∃ t : ℝ, T ≤ |t| ∧ 0 < piterbargDriftProcess B α d t ω}
      ≤ P.real ({ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B α d t ω} ∪
          {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B_neg α d t ω}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B α d t ω} +
          P.real {ω | ∃ t : ℝ, T ≤ t ∧ 0 < piterbargDriftProcess B_neg α d t ω} :=
        measureReal_union_le _ _
    _ ≤ C₁ * Real.exp (-c * T ^ α) + C₁ * Real.exp (-c * T ^ α) :=
        add_le_add (hIci hB T hT) (hIci hB_neg T hT)
    _ = 2 * C₁ * Real.exp (-c * T ^ α) := by ring

end InfiniteHorizonTail

/-! ### 2. Global Supremum Tail, Almost-Sure Boundedness, and `L^q` Integrability -/

section GlobalSupMoments

private lemma exists_witness_piterbargDriftProcess_univ_tail {α d : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hd : 0 < d) :
    ∃ C > 0, ∃ c > 1,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ y : ℝ, 0 ≤ y →
          P.real {ω | ∃ t : ℝ, y < piterbargDriftProcess B α d t ω} ≤ C * Real.exp (-c * y) := by
  obtain ⟨C_blk, hC_pos, c_y, hcy_gt1, c_n, hcn_pos, hblk⟩ := block_drift_tail_bound hα0 hα2.le hd
  let S_n : ℝ := ∑' n : ℕ, Real.exp (-c_n * (n : ℝ) ^ α)
  have hS_sum : Summable (fun n : ℕ ↦ Real.exp (-c_n * (n : ℝ) ^ α)) :=
    summable_exp_neg_mul_nat_rpow hcn_pos hα0
  have hS_pos : 0 < S_n :=
    lt_of_lt_of_le (Real.exp_pos _) (hS_sum.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  refine ⟨2 * C_blk * (1 + S_n), by positivity, c_y, hcy_gt1, ?_⟩
  intro Ω _ P B hB y hy
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hhalf : ∀ {B' : ℝ → Ω → ℝ}, IsTwoSidedFBM (α / 2) B' P →
      P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B' α d t ω} ≤
        C_blk * (1 + S_n) * Real.exp (-c_y * y) := by
    intro B' hB'
    let F : ℕ → Set Ω := fun n ↦
      {ω | ∃ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), y < piterbargDriftProcess B' α d t ω}
    have hsub : {ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B' α d t ω} ⊆ ⋃ n : ℕ, F n := by
      intro ω ⟨t, ht0, hlt⟩
      refine Set.mem_iUnion.mpr ⟨Nat.floor t, t,
        ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩, hlt⟩
    have hterm : ∀ n : ℕ, P.real (F n) ≤
        C_blk * Real.exp (-c_y * y) * Real.exp (-c_n * (n : ℝ) ^ α) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simpa [F] using (hblk hB').1 y hy |>.trans_eq (by
          rw [Real.zero_rpow hα0.ne', mul_zero, neg_zero, Real.exp_zero, mul_one]; ring_nf)
      · have h1 := (hblk hB').2 n (Nat.pos_of_ne_zero hn) y hy
        have heq : C_blk * Real.exp (-c_y * y - c_n * (n : ℝ) ^ α) =
            C_blk * Real.exp (-c_y * y) * Real.exp (-c_n * (n : ℝ) ^ α) := by
          rw [show -c_y * y - c_n * (n : ℝ) ^ α = -c_y * y + -c_n * (n : ℝ) ^ α by ring,
            Real.exp_add]
          ring
        rwa [heq] at h1
    have hsum_term : Summable (fun n : ℕ ↦ P.real (F n)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm (hS_sum.mul_left _)
    have hF_real_le : P.real (⋃ n : ℕ, F n) ≤ ∑' n : ℕ, P.real (F n) := by
      have hsum_enn : ∑' n : ℕ, P (F n) = ENNReal.ofReal (∑' n : ℕ, P.real (F n)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_term]
        congr 1; ext n
        exact (ENNReal.ofReal_toReal (measure_ne_top P (F n))).symm
      rw [Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)
        ((measure_iUnion_le F).trans_eq hsum_enn)
    calc P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B' α d t ω}
        ≤ P.real (⋃ n : ℕ, F n) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑' n : ℕ, P.real (F n) := hF_real_le
      _ ≤ ∑' n : ℕ, C_blk * Real.exp (-c_y * y) * Real.exp (-c_n * (n : ℝ) ^ α) :=
          hsum_term.tsum_le_tsum hterm (hS_sum.mul_left _)
      _ = C_blk * S_n * Real.exp (-c_y * y) := by
          rw [tsum_mul_left]; dsimp [S_n]; ring
      _ ≤ C_blk * (1 + S_n) * Real.exp (-c_y * y) := by
          nlinarith [Real.exp_pos (-c_y * y)]
  let B_neg : ℝ → Ω → ℝ := fun u ω ↦ B (-u) ω
  have huniv_sub : {ω | ∃ t : ℝ, y < piterbargDriftProcess B α d t ω} ⊆
      {ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B α d t ω} ∪
      {ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B_neg α d t ω} := by
    intro ω ⟨t, hlt⟩
    rcases le_total 0 t with ht0 | ht0
    · exact Or.inl ⟨t, ht0, hlt⟩
    · refine Or.inr ⟨-t, neg_nonneg.mpr ht0, ?_⟩
      dsimp [B_neg]
      rw [piterbargDriftProcess_apply, neg_neg, abs_neg]
      rwa [piterbargDriftProcess_apply] at hlt
  calc P.real {ω | ∃ t : ℝ, y < piterbargDriftProcess B α d t ω}
      ≤ P.real ({ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B α d t ω} ∪
          {ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B_neg α d t ω}) :=
        measureReal_mono huniv_sub (measure_ne_top P _)
    _ ≤ P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B α d t ω} +
          P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ y < piterbargDriftProcess B_neg α d t ω} :=
        measureReal_union_le _ _
    _ ≤ C_blk * (1 + S_n) * Real.exp (-c_y * y) + C_blk * (1 + S_n) * Real.exp (-c_y * y) :=
        add_le_add (hhalf hB) (hhalf hB.isTwoSidedFBM_neg)
    _ = 2 * C_blk * (1 + S_n) * Real.exp (-c_y * y) := by ring

/-- **Almost-sure boundedness above of `Z_α(·)(ω)` on `ℝ`**: for `0 < α < 2` and `0 < d`,
`P`-almost surely `Z_α(·)(ω)` is bounded above on `Set.univ`. -/
theorem ae_bddAbove_piterbargDriftProcess_univ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d : ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    ∀ᵐ ω ∂P, BddAbove ((fun t : ℝ ↦ piterbargDriftProcess B α d t ω) '' Set.univ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨C, hC, c, hc_gt1, hwit⟩ := exists_witness_piterbargDriftProcess_univ_tail hα0 hα2 hd
  have hc : 0 < c := zero_lt_one.trans hc_gt1
  let E : ℕ → Set Ω := fun k ↦ {ω | ∃ t : ℝ, (k : ℝ) < piterbargDriftProcess B α d t ω}
  have hnull : P (⋂ k : ℕ, E k) = 0 := by
    have hreal_zero : P.real (⋂ k : ℕ, E k) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have htend : Tendsto (fun k : ℕ ↦ C * Real.exp (-c * (k : ℝ))) atTop (𝓝 0) := by
        have hlim : Tendsto (fun k : ℕ ↦ -c * (k : ℝ)) atTop atBot :=
          tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
        simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul C
      exact ge_of_tendsto' htend fun k ↦
        (measureReal_mono (Set.iInter_subset E k) (measure_ne_top P _)).trans
          (hwit hB (k : ℝ) (Nat.cast_nonneg k))
    rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left (measure_ne_top P _)] at hreal_zero
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
  rw [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hω
  obtain ⟨k, hk⟩ := hω
  refine ⟨(k : ℝ), ?_⟩
  rintro _ ⟨t, _, rfl⟩
  by_contra hgt
  exact hk ⟨t, not_le.mp hgt⟩

/-- **Almost-sure boundedness above of `Z_α(·)(ω)` on `[0, ∞)`**: for `0 < α < 2` and `0 < d`,
`P`-almost surely `Z_α(·)(ω)` is bounded above on `Set.Ici 0`. -/
theorem ae_bddAbove_piterbargDriftProcess_Ici
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d : ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    ∀ᵐ ω ∂P, BddAbove ((fun t : ℝ ↦ piterbargDriftProcess B α d t ω) '' Set.Ici 0) :=
  (ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd).mono fun _ hbdd ↦
    hbdd.mono (image_mono (subset_univ _))

/-- **Infinite-horizon tail bound for `sSup (Z_α '' Set.univ)`**: for `0 < α < 2` and `d > 0`,
there exist constants `C > 0` and `c > 1` (independent of `B, P`) such that for any two-sided
fractional Brownian motion `B` with index `α` under `P` and all `y ≥ 0`,
`P.real {ω | y < sSup ((fun t : ℝ ↦ piterbargDriftProcess B α d t ω) '' Set.univ)} ≤
C * Real.exp (-c * y)`. -/
theorem exists_sSup_piterbargDriftProcess_univ_tail {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) :
    ∃ C > 0, ∃ c > 1,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ y : ℝ, 0 ≤ y →
          P.real {ω | y < sSup ((fun t : ℝ ↦ piterbargDriftProcess B α d t ω) '' Set.univ)} ≤
            C * Real.exp (-c * y) := by
  obtain ⟨C, hC, c, hc_gt1, hwit⟩ := exists_witness_piterbargDriftProcess_univ_tail hα0 hα2 hd
  refine ⟨C, hC, c, hc_gt1, ?_⟩
  intro Ω _ P B hB y hy
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hsub : {ω | y < sSup ((fun t : ℝ ↦ piterbargDriftProcess B α d t ω) '' Set.univ)} ⊆
      {ω | ∃ t : ℝ, y < piterbargDriftProcess B α d t ω} := by
    intro ω hω
    change y < _ at hω
    obtain ⟨_, ⟨t, _, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (Set.Nonempty.image _ ⟨0, mem_univ 0⟩) hω
    exact ⟨t, hlt⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hwit hB y hy)

/-- **Uniform `L^q` (`q > 1`) integrability of `piterbargSup B α d Set.univ`**: for `0 < α < 2`
and `0 < d`, there exist `q > 1` and `M_q > 0` (independent of `B, P`) such that for any two-sided
fractional Brownian motion `B` with index `α` under `P`,
`Integrable (fun ω ↦ (piterbargSup B α d Set.univ ω) ^ q) P` and
`(∫ ω, (piterbargSup B α d Set.univ ω) ^ q ∂P) ^ (1 / q) ≤ M_q`. -/
theorem exists_gt_one_integrable_rpow_piterbargSup_univ {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) :
    ∃ q : ℝ, 1 < q ∧ ∃ M_q : ℝ, 0 < M_q ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        Integrable (fun ω ↦ (piterbargSup B α d Set.univ ω) ^ q) P ∧
        (∫ ω, (piterbargSup B α d Set.univ ω) ^ q ∂P) ^ (1 / q) ≤ M_q := by
  obtain ⟨C_sup, hC_pos, c_sup, hc_gt1, htail⟩ :=
    exists_sSup_piterbargDriftProcess_univ_tail hα0 hα2 hd
  have hcs_sub1 : 0 < c_sup - 1 := sub_pos.mpr hc_gt1
  let q : ℝ := 1 + (c_sup - 1) / 2
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  let M_q : ℝ := (1 + 2 * C_sup * q / (c_sup - 1)) ^ (1 / q)
  have hMq_pos : 0 < M_q := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨q, hq1, M_q, hMq_pos, ?_⟩
  intro Ω _ P B hB
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X : Ω → ℝ := piterbargSup B α d Set.univ
  have hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω := ae_of_all _ fun ω ↦ piterbargSup_nonneg B α d Set.univ ω
  have hX_meas : AEMeasurable X P :=
    aemeasurable_piterbargSup_univ α d hB.aemeasurable hB.ae_continuous
  have hX_rpow_meas : AEMeasurable (fun ω ↦ (X ω) ^ q) P :=
    (Real.continuous_rpow_const hq_pos.le).measurable.comp_aemeasurable hX_meas
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ q) ∂P =
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1)) := by
    refine (lintegral_congr_ae ?_).trans (lintegral_comp_eq_lintegral_meas_lt_mul P hX_nn hX_meas
      (fun t _ ↦ (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < q - 1)).const_mul q)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun (t : ℝ) (ht : 0 < t) ↦
        mul_nonneg hq_pos.le (Real.rpow_nonneg ht.le _)))
    filter_upwards [hX_nn] with ω _
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < q - 1)),
      Real.zero_rpow (by linarith : q - 1 + 1 ≠ 0), sub_zero,
      show q - 1 + 1 = q by ring, mul_div_cancel₀ _ hq_pos.ne']
  have hsplit : (∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1))) =
      (∫⁻ t in Set.Ioc 0 1, P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1))) +
        ∫⁻ t in Set.Ioi 1, P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1)) := by
    rw [← lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hpart1 : (∫⁻ t in Set.Ioc 0 1, P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1))) ≤
      ENNReal.ofReal 1 := by
    calc (∫⁻ t in Set.Ioc 0 1, P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1)))
        ≤ ∫⁻ t in Set.Ioc 0 1, 1 * ENNReal.ofReal (q * t ^ (q - 1)) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
            mul_le_mul_of_nonneg_right prob_le_one zero_le
      _ = ENNReal.ofReal (∫ t in Set.Ioc 0 1, q * t ^ (q - 1)) := by
          simp_rw [one_mul]
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegral.intervalIntegrable_rpow'
              (by linarith : (-1 : ℝ) < q - 1)).1.const_mul q)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
              mul_nonneg hq_pos.le (Real.rpow_nonneg ht.1.le _))]
      _ = ENNReal.ofReal 1 := by
          rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < q - 1)),
            Real.zero_rpow (by linarith : q - 1 + 1 ≠ 0), Real.one_rpow, sub_zero,
            show q - 1 + 1 = q by ring, mul_div_cancel₀ _ hq_pos.ne']
  have hdom2 : ∀ t ∈ Set.Ioi (1 : ℝ),
      P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1)) ≤
        ENNReal.ofReal ((C_sup * q) * t ^ (-1 - (c_sup - 1) / 2)) := fun t (ht : 1 < t) ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have hlog_pos : 0 < Real.log t := Real.log_pos ht
    have hae_sub : {ω | t < X ω} ≤ᵐ[P]
        {ω | Real.log t < sSup ((fun s : ℝ ↦ piterbargDriftProcess B α d s ω) '' Set.univ)} := by
      filter_upwards [ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd] with ω hbdd hlt
      have hX_eq : X ω =
          Real.exp (sSup ((fun s : ℝ ↦ piterbargDriftProcess B α d s ω) '' Set.univ)) :=
        piterbargSup_eq_exp_sSup B α d ⟨0, mem_univ 0⟩ hbdd
      rw [hX_eq] at hlt
      exact (Real.log_lt_iff_lt_exp ht_pos).mpr hlt
    have hmeas_le : P.real {ω | t < X ω} ≤ C_sup * t ^ (-c_sup) := by
      refine ((measureReal_mono_ae hae_sub).trans
        (htail hB (Real.log t) hlog_pos.le)).trans_eq ?_
      rw [show -c_sup * Real.log t = Real.log t * (-c_sup) by ring,
        Real.rpow_def_of_pos ht_pos]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def,
      ← ENNReal.ofReal_mul measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc P.real {ω | t < X ω} * (q * t ^ (q - 1))
        ≤ (C_sup * t ^ (-c_sup)) * (q * t ^ (q - 1)) :=
          mul_le_mul_of_nonneg_right hmeas_le (by positivity)
      _ = (C_sup * q) * (t ^ (-c_sup) * t ^ (q - 1)) := by ring
      _ = (C_sup * q) * t ^ (-1 - (c_sup - 1) / 2) := by
          rw [← Real.rpow_add ht_pos,
            show -c_sup + (q - 1) = -1 - (c_sup - 1) / 2 by dsimp [q]; ring]
  have hint_rpow :
      IntegrableOn (fun t : ℝ ↦ (C_sup * q) * t ^ (-1 - (c_sup - 1) / 2)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - (c_sup - 1) / 2 < -1)
      zero_lt_one).const_mul _
  have hpart2 : (∫⁻ t in Set.Ioi 1, P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1))) ≤
      ENNReal.ofReal (2 * C_sup * q / (c_sup - 1)) := by
    calc (∫⁻ t in Set.Ioi 1, P {ω | t < X ω} * ENNReal.ofReal (q * t ^ (q - 1)))
        ≤ ∫⁻ t in Set.Ioi 1, ENNReal.ofReal ((C_sup * q) * t ^ (-1 - (c_sup - 1) / 2)) :=
          setLIntegral_mono' measurableSet_Ioi hdom2
      _ = ENNReal.ofReal (∫ t in Set.Ioi (1 : ℝ), (C_sup * q) * t ^ (-1 - (c_sup - 1) / 2)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_rpow
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦
              mul_nonneg (by positivity) (Real.rpow_nonneg (zero_lt_one.trans ht).le _))).symm
      _ = ENNReal.ofReal (2 * C_sup * q / (c_sup - 1)) := by
          rw [integral_const_mul,
            integral_Ioi_rpow_of_lt (by linarith : -1 - (c_sup - 1) / 2 < -1)
              zero_lt_one, Real.one_rpow]
          have hsub_eq : -1 - (c_sup - 1) / 2 + 1 = -(c_sup - 1) / 2 := by ring
          have hdiv2 : -1 / (-(c_sup - 1) / 2) = 2 / (c_sup - 1) := by
            rw [div_div_eq_mul_div, neg_one_mul, neg_div_neg_eq]
          rw [hsub_eq, hdiv2]
          congr 1; ring
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ q) ∂P ≤
      ENNReal.ofReal (1 + 2 * C_sup * q / (c_sup - 1)) := by
    rw [hlint_eq, hsplit]
    exact (add_le_add hpart1 hpart2).trans_eq (ENNReal.ofReal_add zero_le_one (by positivity)).symm
  have hint_Xq : Integrable (fun ω ↦ (X ω) ^ q) P := by
    refine ⟨hX_rpow_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun ω ↦ ‖(X ω) ^ q‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal ((X ω) ^ q) :=
      hX_nn.mono fun ω hω ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg hω q)
    rw [HasFiniteIntegral, lintegral_congr_ae henorm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_Xq, ?_⟩
  have hint_eq_lint : ∫ ω, (X ω) ^ q ∂P = (∫⁻ ω, ENNReal.ofReal ((X ω) ^ q) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (hX_nn.mono fun _ hω ↦ Real.rpow_nonneg hω q)
      hint_Xq.aestronglyMeasurable
  have hint_ub : ∫ ω, (X ω) ^ q ∂P ≤ 1 + 2 * C_sup * q / (c_sup - 1) := by
    rw [hint_eq_lint]
    exact ((ENNReal.toReal_le_toReal (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hlint_le).trans_eq (ENNReal.toReal_ofReal (by positivity))
  exact Real.rpow_le_rpow
    (integral_nonneg_of_ae (hX_nn.mono fun _ hω ↦ Real.rpow_nonneg hω q))
    hint_ub (one_div_nonneg.mpr hq_pos.le)

/-- **Integrability of `piterbargSup B α d S` on any nonempty domain `S`**: for `0 < α < 2`,
`0 < d`, and `S.Nonempty`, any `P`-a.e. measurable `piterbargSup B α d S` is `P`-integrable. -/
theorem integrable_piterbargSup_of_nonempty
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d : ℝ} {S : Set ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d)
    (hS : S.Nonempty) (hmeas : AEMeasurable (piterbargSup B α d S) P) :
    Integrable (fun ω ↦ piterbargSup B α d S ω) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨q, hq1, _, _, hsup⟩ := exists_gt_one_integrable_rpow_piterbargSup_univ hα0 hα2 hd
  obtain ⟨hint_Xq, _⟩ := hsup hB
  refine ((integrable_const (1 : ℝ)).add hint_Xq).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd] with ω hbdd
  have h0 : 0 ≤ piterbargSup B α d S ω := piterbargSup_nonneg B α d S ω
  have hle_univ : piterbargSup B α d S ω ≤ piterbargSup B α d Set.univ ω :=
    piterbargSup_mono B α d (subset_univ S) hS
      ((bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd)
  rw [Real.norm_of_nonneg h0]
  dsimp only [Pi.add_apply]
  have hu0 : 0 ≤ piterbargSup B α d Set.univ ω := piterbargSup_nonneg B α d Set.univ ω
  rcases le_total (piterbargSup B α d Set.univ ω) 1 with h1 | h1
  · linarith [Real.rpow_nonneg hu0 q]
  · linarith [Real.self_le_rpow_of_one_le h1 hq1.le]

/-- **Lower bound `1 ≤ P_α^δ(d, K)`**: for `0 < α < 2`, `0 < d`, `0 ≤ δ`, and
`K ∈ {Set.Ici 0, Set.univ}`, `1 ≤ discretePiterbargConst B P α δ d K`. -/
theorem one_le_discretePiterbargConst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α δ d : ℝ} {K : Set ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hK : K = Set.Ici 0 ∨ K = Set.univ) :
    1 ≤ discretePiterbargConst B P α δ d K := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h0K : (0 : ℝ) ∈ K := hK.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ mem_univ 0)
  have h0_grid : (0 : ℝ) ∈ piterbargGrid δ ∩ K := ⟨zero_mem_piterbargGrid δ, h0K⟩
  have hm : AEMeasurable (fun ω ↦ piterbargSup B α d (piterbargGrid δ ∩ K) ω) P := by
    by_cases hδ0 : δ = 0
    · subst hδ0; rw [piterbargGrid_zero, univ_inter]
      exact hK.elim (fun h ↦ h ▸ aemeasurable_piterbargSup_Ici α d 0 hB.aemeasurable
        hB.ae_continuous) (fun h ↦ h ▸ aemeasurable_piterbargSup_univ α d hB.aemeasurable
        hB.ae_continuous)
    · exact aemeasurable_piterbargSup_piterbargGrid_inter α hδ0 d K hB.aemeasurable
  have hint := integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, h0_grid⟩ hm
  have h1 : (∫ _ : Ω, (1 : ℝ) ∂P) = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [discretePiterbargConst_def, ← h1]
  refine integral_mono_ae (integrable_const 1) hint ?_
  filter_upwards [ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd,
    hB.eval_zero_ae_eq_zero (half_pos hα0)] with ω hbdd hB0
  exact one_le_piterbargSup B hα0.ne' d h0_grid hB0
    (((bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd).mono
      (image_mono (subset_univ _)))

/-- **Lower bound `1 ≤ P_α(d, K)` (Section 1, line 150)**: for `0 < α < 2`, `0 < d`, and
`K ∈ {Set.Ici 0, Set.univ}`, `1 ≤ piterbargConst B P α d K`. -/
theorem one_le_piterbargConst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d : ℝ} {K : Set ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d)
    (hK : K = Set.Ici 0 ∨ K = Set.univ) :
    1 ≤ piterbargConst B P α d K := by
  rw [← discretePiterbargConst_zero]
  exact one_le_discretePiterbargConst hB hα0 hα2 hd le_rfl hK

/-- **Strict positivity `0 < P_α(d, K)` (Section 1, line 150)**: for `0 < α < 2`, `0 < d`, and
`K ∈ {Set.Ici 0, Set.univ}`, `0 < piterbargConst B P α d K`. -/
theorem piterbargConst_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d : ℝ} {K : Set ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d)
    (hK : K = Set.Ici 0 ∨ K = Set.univ) :
    0 < piterbargConst B P α d K :=
  zero_lt_one.trans_le (one_le_piterbargConst hB hα0 hα2 hd hK)

/-- **Monotonicity `P_α^δ(d, K) ≤ P_α(d, K)`**: for `0 < α < 2`, `0 < d`, `0 ≤ δ`, and
`K ∈ {Set.Ici 0, Set.univ}`, `discretePiterbargConst B P α δ d K ≤ piterbargConst B P α d K`. -/
theorem discretePiterbargConst_le_piterbargConst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α δ d : ℝ} {K : Set ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hK : K = Set.Ici 0 ∨ K = Set.univ) :
    discretePiterbargConst B P α δ d K ≤ piterbargConst B P α d K := by
  by_cases hδ0 : δ = 0
  · subst hδ0; rw [discretePiterbargConst_zero]
  · have : IsProbabilityMeasure P := hB.isProbabilityMeasure
    have h0K : (0 : ℝ) ∈ K := hK.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ mem_univ 0)
    have h0_grid : (0 : ℝ) ∈ piterbargGrid δ ∩ K := ⟨zero_mem_piterbargGrid δ, h0K⟩
    have hm_d := aemeasurable_piterbargSup_piterbargGrid_inter α hδ0 d K hB.aemeasurable
    have hm_c : AEMeasurable (fun ω ↦ piterbargSup B α d (Set.univ ∩ K) ω) P := by
      rw [univ_inter]
      exact hK.elim (fun h ↦ h ▸ aemeasurable_piterbargSup_Ici α d 0 hB.aemeasurable
        hB.ae_continuous) (fun h ↦ h ▸ aemeasurable_piterbargSup_univ α d hB.aemeasurable
        hB.ae_continuous)
    have hint_d := integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, h0_grid⟩ hm_d
    have hint_c := integrable_piterbargSup_of_nonempty (S := Set.univ ∩ K) hB hα0 hα2 hd
      ⟨0, mem_univ 0, h0K⟩ hm_c
    rw [discretePiterbargConst_def, piterbargConst_def]
    refine integral_mono_ae hint_d hint_c ?_
    filter_upwards [ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd] with ω hbdd
    exact piterbargSup_mono B α d (inter_subset_inter_left K (subset_univ _)) ⟨0, h0_grid⟩
      (((bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd).mono
        (image_mono (subset_univ _)))

end GlobalSupMoments

/-! ### 3. Self-Similarity Reduction and Unique Variance Maximizer (Lemma 3.1) -/

section StandardizedProcess

/-- **Standardized Gaussian process `V(t)` of Lemma 3.1 (line 307)**:
`V(t)(ω) = √2 * B t ω / ((d + 1) * t ^ α + 1)`. -/
@[expose] noncomputable def standardizedPiterbargProcess {Ω : Type*} (B : ℝ → Ω → ℝ)
    (α d t : ℝ) (ω : Ω) : ℝ :=
  √2 * B t ω / ((d + 1) * t ^ α + 1)

theorem standardizedPiterbargProcess_def {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ) :
    standardizedPiterbargProcess B α d =
      fun t ω ↦ √2 * B t ω / ((d + 1) * t ^ α + 1) := rfl

@[grind =]
theorem standardizedPiterbargProcess_apply {Ω : Type*} (B : ℝ → Ω → ℝ) (α d t : ℝ) (ω : Ω) :
    standardizedPiterbargProcess B α d t ω = √2 * B t ω / ((d + 1) * t ^ α + 1) := rfl

private lemma sSup_eq_sSup_of_subset_of_closure {g : ℝ → ℝ} {D S : Set ℝ}
    (hDS : D ⊆ S) (hclos : ∀ x ∈ S, g x ∈ closure (g '' D)) :
    sSup (g '' S) = sSup (g '' D) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [subset_empty_iff.mp hDS]
  · have ⟨x₀, hx₀⟩ := hS_ne
    have hD_ne : (g '' D).Nonempty := closure_nonempty_iff.mp ⟨g x₀, hclos x₀ hx₀⟩
    have hbdd_iff : BddAbove (g '' S) ↔ BddAbove (g '' D) := by
      refine ⟨fun h ↦ h.mono (image_mono hDS), fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (isClosed_Iic.closure_subset_iff.mpr fun y hy ↦ hM hy) (hclos x hx)
    by_cases hbdd : BddAbove (g '' S)
    · have hbddD : BddAbove (g '' D) := hbdd_iff.mp hbdd
      refine le_antisymm ?_ (csSup_le_csSup hbdd hD_ne (image_mono hDS))
      refine csSup_le (Set.Nonempty.image g hS_ne) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (isClosed_Iic.closure_subset_iff.mpr fun y hy ↦ le_csSup hbddD hy) (hclos x hx)
    · rw [Real.sSup_of_not_bddAbove hbdd,
        Real.sSup_of_not_bddAbove (fun h ↦ hbdd (hbdd_iff.mpr h))]

private lemma dense_rat_Ici_zero :
    Set.Ici (0 : ℝ) ⊆ closure ((Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Ici 0) := fun x hx ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨q, hxq, hqlt⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    refine ⟨(q : ℝ), ⟨⟨q, mem_univ _, rfl⟩, le_trans hx hxq.le⟩, ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxq)]; linarith

private lemma identDistrib_sSup_standardizedPiterbargProcess_Ici
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B₁ B₂ : ℝ → Ω → ℝ} {α d : ℝ}
    (hB₁ : IsTwoSidedFBM (α / 2) B₁ P)
    (hB₂ : IsTwoSidedFBM (α / 2) B₂ P) (hα0 : 0 < α) (hd : 0 < d) :
    IdentDistrib
      (fun ω ↦ sSup ((fun s : ℝ ↦ standardizedPiterbargProcess B₁ α d s ω) '' Set.Ici 0))
      (fun ω ↦ sSup ((fun s : ℝ ↦ standardizedPiterbargProcess B₂ α d s ω) '' Set.Ici 0))
      P P := by
  have : IsProbabilityMeasure P := hB₁.isProbabilityMeasure
  let Qpos := {q : ℚ // 0 ≤ q}
  let g_rat : (Qpos → ℝ) → ℝ := fun f ↦
    sSup ((fun q : Qpos ↦ √2 * f q / ((d + 1) * (q.1 : ℝ) ^ α + 1)) '' Set.univ)
  have hg_meas : Measurable g_rat := Measurable.sSup countable_univ fun q _ ↦ by fun_prop
  have hrat_eq : ∀ {Y : ℝ → Ω → ℝ} {ω : Ω}, Continuous (Y · ω) →
      g_rat (fun q : Qpos ↦ Y (q.1 : ℝ) ω) =
        sSup ((fun s : ℝ ↦ standardizedPiterbargProcess Y α d s ω) '' Set.Ici 0) := by
    intro Y ω hcont
    let D : Set ℝ := (Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Ici 0
    have himg : ((fun q : Qpos ↦ √2 * Y (q.1 : ℝ) ω / ((d + 1) * (q.1 : ℝ) ^ α + 1)) ''
        Set.univ) = ((fun s : ℝ ↦ standardizedPiterbargProcess Y α d s ω) '' D) := by
      ext z; constructor
      · rintro ⟨q, _, rfl⟩
        exact ⟨(q.1 : ℝ), ⟨⟨q.1, mem_univ _, rfl⟩, Rat.cast_nonneg.mpr q.2⟩, rfl⟩
      · rintro ⟨_, ⟨⟨q, _, rfl⟩, hq0⟩, rfl⟩
        exact ⟨⟨q, Rat.cast_nonneg.mp hq0⟩, mem_univ _, rfl⟩
    have hclos : ∀ s ∈ Set.Ici (0 : ℝ), standardizedPiterbargProcess Y α d s ω ∈
        closure ((fun t : ℝ ↦ standardizedPiterbargProcess Y α d t ω) '' D) := fun s hs ↦ by
      have hcont_V : ContinuousAt (fun t : ℝ ↦ standardizedPiterbargProcess Y α d t ω) s := by
        have hden_ne : (d + 1) * s ^ α + 1 ≠ 0 := by
          have : 0 ≤ s ^ α := Real.rpow_nonneg hs α; positivity
        exact ((continuous_const.mul hcont).continuousAt).div
          ((continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr hα0.le))).add
            continuous_const).continuousAt hden_ne
      exact mem_closure_image hcont_V (dense_rat_Ici_zero hs)
    dsimp only [g_rat]; rw [himg]
    exact (sSup_eq_sSup_of_subset_of_closure inter_subset_right hclos).symm
  have h1_ae : AEMeasurable (fun ω (q : Qpos) ↦ B₁ (q.1 : ℝ) ω) P :=
    aemeasurable_pi_iff.mpr fun q ↦ hB₁.aemeasurable (q.1 : ℝ)
  have h2_ae : AEMeasurable (fun ω (q : Qpos) ↦ B₂ (q.1 : ℝ) ω) P :=
    aemeasurable_pi_iff.mpr fun q ↦ hB₂.aemeasurable (q.1 : ℝ)
  have hid_q : IdentDistrib (fun ω (q : Qpos) ↦ B₁ (q.1 : ℝ) ω)
      (fun ω (q : Qpos) ↦ B₂ (q.1 : ℝ) ω) P P := by
    refine (identDistrib_iff_forall_finset_identDistrib h1_ae h2_ae).mpr fun I ↦ ?_
    classical
    let J : Finset ℝ := I.image (fun q : Qpos ↦ (q.1 : ℝ))
    let φ : (J → ℝ) → (I → ℝ) := fun f i ↦
      f ⟨(i.1.1 : ℝ), Finset.mem_image_of_mem _ i.2⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have h1J : HasGaussianLaw (fun ω (j : J) ↦ B₁ j.1 ω) P :=
      hB₁.isGaussianProcess.hasGaussianLaw J
    have h2J : HasGaussianLaw (fun ω (j : J) ↦ B₂ j.1 ω) P :=
      hB₂.isGaussianProcess.hasGaussianLaw J
    have hmapJ : P.map (fun ω (j : J) ↦ B₁ j.1 ω) = P.map (fun ω (j : J) ↦ B₂ j.1 ω) := by
      apply (MeasurableEquiv.toLp 2 (J → ℝ)).map_measurableEquiv_injective
      rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ ℝ)).symm
      have hmap_comp1 : (P.map (fun ω (j : J) ↦ B₁ j.1 ω)).map ⇑eLp =
          P.map (⇑eLp ∘ fun ω (j : J) ↦ B₁ j.1 ω) :=
        AEMeasurable.map_map_of_aemeasurable
          eLp.continuous.measurable.aemeasurable h1J.aemeasurable
      have hmap_comp2 : (P.map (fun ω (j : J) ↦ B₂ j.1 ω)).map ⇑eLp =
          P.map (⇑eLp ∘ fun ω (j : J) ↦ B₂ j.1 ω) :=
        AEMeasurable.map_map_of_aemeasurable
          eLp.continuous.measurable.aemeasurable h2J.aemeasurable
      rw [hmap_comp1, hmap_comp2]
      have hm1 : AEMeasurable (⇑eLp ∘ fun ω (j : J) ↦ B₁ j.1 ω) P :=
        eLp.continuous.measurable.comp_aemeasurable h1J.aemeasurable
      have hm2 : AEMeasurable (⇑eLp ∘ fun ω (j : J) ↦ B₂ j.1 ω) P :=
        eLp.continuous.measurable.comp_aemeasurable h2J.aemeasurable
      have : IsGaussian (P.map (⇑eLp ∘ fun ω (j : J) ↦ B₁ j.1 ω)) :=
        (h1J.map_equiv eLp).isGaussian_map
      have : IsGaussian (P.map (⇑eLp ∘ fun ω (j : J) ↦ B₂ j.1 ω)) :=
        (h2J.map_equiv eLp).isGaussian_map
      have hmem1 : MemLp id 2 (P.map (⇑eLp ∘ fun ω (j : J) ↦ B₁ j.1 ω)) :=
        (memLp_map_measure_iff aestronglyMeasurable_id hm1).mpr
          ((h1J.map_equiv eLp).memLp (by simp))
      have hmem2 : MemLp id 2 (P.map (⇑eLp ∘ fun ω (j : J) ↦ B₂ j.1 ω)) :=
        (memLp_map_measure_iff aestronglyMeasurable_id hm2).mpr
          ((h2J.map_equiv eLp).memLp (by simp))
      apply IsGaussian.ext
      · simp only [id_eq]
        rw [integral_map hm1 (f := fun x : EuclideanSpace ℝ J ↦ x) (by fun_prop),
          integral_map hm2 (f := fun x : EuclideanSpace ℝ J ↦ x) (by fun_prop)]
        simp only [Function.comp_apply]
        rw [eLp.integral_comp_comm, eLp.integral_comp_comm]
        congr 1; ext j
        rw [eval_integral (fun i : J ↦ (hB₁.isGaussianProcess.hasGaussianLaw_eval i.1).integrable),
          eval_integral (fun i : J ↦ (hB₂.isGaussianProcess.hasGaussianLaw_eval i.1).integrable),
          hB₁.integral_eval j.1, hB₂.integral_eval j.1]
      · rw [← ContinuousLinearMap.toBilinForm_inj]
        refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j ↦ ?_
        rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
          covarianceBilin_apply_eq_cov hmem1,
          covarianceBilin_apply_eq_cov hmem2,
          covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
            (Measurable.aestronglyMeasurable (by fun_prop)) hm1,
          covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
            (Measurable.aestronglyMeasurable (by fun_prop)) hm2]
        have hp1 : ∀ k : J,
            (fun u : EuclideanSpace ℝ J ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis k, u⟫) ∘
              (⇑eLp ∘ fun ω (m : J) ↦ B₁ m.1 ω) = B₁ k.1 := fun k ↦ by
          ext ω; simp [eLp, PiLp.inner_apply]
        have hp2 : ∀ k : J,
            (fun u : EuclideanSpace ℝ J ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis k, u⟫) ∘
              (⇑eLp ∘ fun ω (m : J) ↦ B₂ m.1 ω) = B₂ k.1 := fun k ↦ by
          ext ω; simp [eLp, PiLp.inner_apply]
        rw [hp1 i, hp1 j, hp2 i, hp2 j, hB₁.covariance_eval i.1 j.1, hB₂.covariance_eval i.1 j.1]
    have hlawJ : HasLaw (fun ω (j : J) ↦ B₁ j.1 ω)
        (P.map (fun ω (j : J) ↦ B₂ j.1 ω)) P := ⟨h1J.aemeasurable, hmapJ⟩
    exact (hlawJ.identDistrib ⟨h2J.aemeasurable, rfl⟩).comp hφ
  have hid_comp := hid_q.comp hg_meas
  have hae₁ : (fun ω ↦ g_rat (fun q : Qpos ↦ B₁ (q.1 : ℝ) ω)) =ᵐ[P]
      (fun ω ↦ sSup ((fun s : ℝ ↦ standardizedPiterbargProcess B₁ α d s ω) '' Set.Ici 0)) :=
    hB₁.ae_continuous.mono fun _ hω ↦ hrat_eq hω
  have hae₂ : (fun ω ↦ g_rat (fun q : Qpos ↦ B₂ (q.1 : ℝ) ω)) =ᵐ[P]
      (fun ω ↦ sSup ((fun s : ℝ ↦ standardizedPiterbargProcess B₂ α d s ω) '' Set.Ici 0)) :=
    hB₂.ae_continuous.mono fun _ hω ↦ hrat_eq hω
  exact (IdentDistrib.of_ae_eq hid_comp.aemeasurable_fst hae₁).symm.trans
    (hid_comp.trans (IdentDistrib.of_ae_eq hid_comp.aemeasurable_snd hae₂))

/-- **Self-similarity tail equivalence (Lemma 3.1, lines 302–310)**: for `0 < α < 2`, `0 < d`, and
`1 < x`, `P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω} = P.real {ω | √(Real.log x) <
sSup ((fun t : ℝ ↦ standardizedPiterbargProcess B α d t ω) '' Set.Ici 0)}`. -/
theorem measureReal_piterbargSup_Ici_gt_eq_standardized
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d x : ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) (hx : 1 < x) :
    P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω} =
      P.real {ω | √(Real.log x) <
        sSup ((fun t : ℝ ↦ standardizedPiterbargProcess B α d t ω) '' Set.Ici 0)} := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let L : ℝ := Real.log x
  have hL : 0 < L := Real.log_pos hx
  let c : ℝ := L ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos hL (1 / α)
  have hc_pow_a : c ^ α = L := by
    dsimp [c]; rw [← Real.rpow_mul hL.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hc_pow_half : c ^ (α / 2) = √L := by
    dsimp [c]; rw [← Real.rpow_mul hL.le, show (1 / α) * (α / 2) = 1 / 2 by field_simp [hα0.ne'],
      ← Real.sqrt_eq_rpow]
  let B_L : ℝ → Ω → ℝ := fun s ω ↦ |c| ^ (-α / 2) * B (c * s) ω
  have hBL : IsTwoSidedFBM (α / 2) B_L P := by
    simpa only [B_L, neg_div] using hB.scale_ne_zero hc.ne'
  have hBL_eval : ∀ s ω, B (c * s) ω = √L * B_L s ω := fun s ω ↦ by
    rw [← hc_pow_half]
    dsimp [B_L]
    rw [abs_of_pos hc, ← mul_assoc, ← Real.rpow_add hc,
      show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hstep1 : P.real {ω | x < piterbargSup B α d (Set.Ici 0) ω} =
      P.real {ω | √L <
        sSup ((fun s : ℝ ↦ standardizedPiterbargProcess B_L α d s ω) '' Set.Ici 0)} := by
    refine measureReal_congr ?_
    filter_upwards [ae_bddAbove_piterbargDriftProcess_Ici hB hα0 hα2 hd] with ω hbdd
    have hV_bdd :
        BddAbove ((fun s : ℝ ↦ standardizedPiterbargProcess B_L α d s ω) '' Set.Ici 0) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨√L + |M| / √L, ?_⟩
      rintro _ ⟨s, hs : 0 ≤ s, rfl⟩
      have hs_pow_nn : 0 ≤ s ^ α := Real.rpow_nonneg hs α
      have hden : 0 < (d + 1) * s ^ α + 1 := by positivity
      have hZ_le := hM ⟨c * s, mul_nonneg hc.le hs, rfl⟩
      dsimp only at hZ_le
      rw [piterbargDriftProcess_apply, hBL_eval, abs_of_nonneg (mul_nonneg hc.le hs),
        Real.mul_rpow hc.le hs, hc_pow_a] at hZ_le
      have hL_sq : √L * √L = L := Real.mul_self_sqrt hL.le
      have hnum : √L * (√2 * B_L s ω) ≤
          (√L * ((d + 1) * s ^ α + 1)) * (√L + |M| / √L) := by
        have h1 : √L * (√2 * B_L s ω) ≤ (1 + d) * (L * s ^ α) + M := by linarith
        have h2 : M ≤ |M| := le_abs_self M
        have h3 : 0 ≤ |M| * ((d + 1) * s ^ α) := mul_nonneg (abs_nonneg M) (by positivity)
        have hrhs : (√L * ((d + 1) * s ^ α + 1)) * (√L + |M| / √L) =
            (1 + d) * (L * s ^ α) + L + |M| * ((d + 1) * s ^ α) + |M| := by
          calc (√L * ((d + 1) * s ^ α + 1)) * (√L + |M| / √L)
              = (√L * √L) * ((d + 1) * s ^ α + 1) +
                  (√L * (|M| / √L)) * ((d + 1) * s ^ α + 1) := by ring
            _ = L * ((d + 1) * s ^ α + 1) + |M| * ((d + 1) * s ^ α + 1) := by
                rw [hL_sq, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hL).ne']
            _ = (1 + d) * (L * s ^ α) + L + |M| * ((d + 1) * s ^ α) + |M| := by ring
        linarith
      dsimp only
      rw [standardizedPiterbargProcess_apply, div_le_iff₀ hden]
      have hprod_eq : (√L * ((d + 1) * s ^ α + 1)) * (√L + |M| / √L) =
          √L * ((√L + |M| / √L) * ((d + 1) * s ^ α + 1)) := by ring
      exact le_of_mul_le_mul_left (by linarith) (Real.sqrt_pos.mpr hL)
    rw [piterbargSup_eq_exp_sSup B α d ⟨0, le_rfl⟩ hbdd,
      ← Real.log_lt_iff_lt_exp (zero_lt_one.trans hx)]
    constructor
    · intro hlt
      obtain ⟨_, ⟨t, ht : 0 ≤ t, rfl⟩, hZt⟩ := exists_lt_of_lt_csSup
        (Set.Nonempty.image _ ⟨0, le_rfl⟩) hlt
      let s : ℝ := t / c
      have hs : 0 ≤ s := div_nonneg ht hc.le
      have hcs : c * s = t := mul_div_cancel₀ t hc.ne'
      have hs_pow_nn : 0 ≤ s ^ α := Real.rpow_nonneg hs α
      have hden : 0 < (d + 1) * s ^ α + 1 := by positivity
      dsimp only at hZt
      rw [← hcs, piterbargDriftProcess_apply, hBL_eval, abs_of_nonneg (mul_nonneg hc.le hs),
        Real.mul_rpow hc.le hs, hc_pow_a] at hZt
      have hL_sq : √L * √L = L := Real.mul_self_sqrt hL.le
      have hineq : √L * (√L * ((d + 1) * s ^ α + 1)) < √L * (√2 * B_L s ω) := by
        have h1 : √L * (√L * ((d + 1) * s ^ α + 1)) = L + (1 + d) * (L * s ^ α) := by
          calc √L * (√L * ((d + 1) * s ^ α + 1))
              = (√L * √L) * ((d + 1) * s ^ α + 1) := by ring
            _ = L * ((d + 1) * s ^ α + 1) := by rw [hL_sq]
            _ = L + (1 + d) * (L * s ^ α) := by ring
        linarith
      have hV_gt : √L < standardizedPiterbargProcess B_L α d s ω := by
        rw [standardizedPiterbargProcess_apply, lt_div_iff₀ hden]
        exact lt_of_mul_lt_mul_left hineq (Real.sqrt_nonneg L)
      exact lt_of_lt_of_le hV_gt (le_csSup hV_bdd ⟨s, hs, rfl⟩)
    · intro hlt
      obtain ⟨_, ⟨s, hs : 0 ≤ s, rfl⟩, hVs⟩ := exists_lt_of_lt_csSup
        (Set.Nonempty.image _ ⟨0, le_rfl⟩) hlt
      have hs_pow_nn : 0 ≤ s ^ α := Real.rpow_nonneg hs α
      have hden : 0 < (d + 1) * s ^ α + 1 := by positivity
      dsimp only at hVs
      rw [standardizedPiterbargProcess_apply, lt_div_iff₀ hden] at hVs
      have hL_sq : √L * √L = L := Real.mul_self_sqrt hL.le
      have hZ_gt : L < piterbargDriftProcess B α d (c * s) ω := by
        rw [piterbargDriftProcess_apply, hBL_eval, abs_of_nonneg (mul_nonneg hc.le hs),
          Real.mul_rpow hc.le hs, hc_pow_a]
        have h1 : √L * (√L * ((d + 1) * s ^ α + 1)) < √L * (√2 * B_L s ω) :=
          mul_lt_mul_of_pos_left hVs (Real.sqrt_pos.mpr hL)
        have h2 : √L * (√L * ((d + 1) * s ^ α + 1)) = L + (1 + d) * (L * s ^ α) := by
          calc √L * (√L * ((d + 1) * s ^ α + 1))
              = (√L * √L) * ((d + 1) * s ^ α + 1) := by ring
            _ = L * ((d + 1) * s ^ α + 1) := by rw [hL_sq]
            _ = L + (1 + d) * (L * s ^ α) := by ring
        linarith
      exact lt_of_lt_of_le hZ_gt (le_csSup hbdd ⟨c * s, mul_nonneg hc.le hs, rfl⟩)
  have hid := identDistrib_sSup_standardizedPiterbargProcess_Ici hBL hB hα0 hd
  have hstep2 :
      P.real {ω | √L <
        sSup ((fun s : ℝ ↦ standardizedPiterbargProcess B_L α d s ω) '' Set.Ici 0)} =
      P.real {ω | √L <
        sSup ((fun s : ℝ ↦ standardizedPiterbargProcess B α d s ω) '' Set.Ici 0)} := by
    simp only [Measure.real_def]
    congr 1
    have h1 :=
      Measure.map_apply_of_aemeasurable hid.aemeasurable_fst (measurableSet_Ioi (a := √L))
    have h2 :=
      Measure.map_apply_of_aemeasurable hid.aemeasurable_snd (measurableSet_Ioi (a := √L))
    exact h1.symm.trans ((congrFun (congrArg DFunLike.coe hid.map_eq) (Set.Ioi √L)).trans h2)
  exact hstep1.trans hstep2

/-- **Variance of `V(t)` (Lemma 3.1, line 314)**: for `α ≠ 0` and `0 ≤ t`,
`Var[standardizedPiterbargProcess B α d t; P] = 2 * t ^ α / ((d + 1) * t ^ α + 1) ^ 2`. -/
theorem variance_standardizedPiterbargProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d t : ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα : α ≠ 0) (ht : 0 ≤ t) :
    Var[standardizedPiterbargProcess B α d t; P] = 2 * t ^ α / ((d + 1) * t ^ α + 1) ^ 2 := by
  have hfn : standardizedPiterbargProcess B α d t =
      (√2 / ((d + 1) * t ^ α + 1)) • B t := by
    ext ω; simp [standardizedPiterbargProcess_apply, smul_eq_mul]; ring
  rw [hfn, variance_smul, hB.variance_eval_div_two hα t, abs_of_nonneg ht, div_pow,
    Real.sq_sqrt zero_le_two]
  ring

/-- **Global variance upper bound for `V(t)` (Lemma 3.1, line 314)**: for `α ≠ 0`, `0 < d`, and
`0 ≤ t`, `Var[standardizedPiterbargProcess B α d t; P] ≤ 1 / (2 * (d + 1))`. -/
theorem variance_standardizedPiterbargProcess_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d t : ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα : α ≠ 0) (hd : 0 < d) (ht : 0 ≤ t) :
    Var[standardizedPiterbargProcess B α d t; P] ≤ 1 / (2 * (d + 1)) := by
  rw [variance_standardizedPiterbargProcess hB hα ht]
  have ht_pow_nn : 0 ≤ t ^ α := Real.rpow_nonneg ht α
  have hden : 0 < ((d + 1) * t ^ α + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith [sq_nonneg ((d + 1) * t ^ α - 1)]

/-- **Unique global variance maximizer of `V(t)` on `[0, ∞)` (Lemma 3.1, lines 312–314)**:
for `0 < α`, `0 < d`, and `0 ≤ t`, `Var[V(t); P] = 1 / (2 * (d + 1))` if and only if
`t = (1 / √(d + 1)) ^ (2 / α)`. -/
theorem variance_standardizedPiterbargProcess_max_unique
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d t : ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hd : 0 < d) (ht : 0 ≤ t) :
    Var[standardizedPiterbargProcess B α d t; P] = 1 / (2 * (d + 1)) ↔
      t = (1 / √(d + 1)) ^ (2 / α) := by
  rw [variance_standardizedPiterbargProcess hB hα0.ne' ht]
  have ht_pow_nn : 0 ≤ t ^ α := Real.rpow_nonneg ht α
  have hden : 0 < ((d + 1) * t ^ α + 1) ^ 2 := by positivity
  have hd1_pos : 0 < d + 1 := by linarith
  have hsq_d1 : √(d + 1) ^ 2 = d + 1 := Real.sq_sqrt hd1_pos.le
  have ht0_pow : ((1 / √(d + 1)) ^ (2 / α)) ^ α = (d + 1)⁻¹ := by
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hα0.ne', Real.rpow_two,
      one_div, inv_pow, hsq_d1]
  rw [div_eq_div_iff hden.ne' (by positivity)]
  constructor
  · intro heq
    have hsq0 : ((d + 1) * t ^ α - 1) ^ 2 = 0 := by linarith
    have hlin : (d + 1) * t ^ α = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hta : t ^ α = (d + 1)⁻¹ := eq_inv_of_mul_eq_one_right hlin
    have ht_ne : t ≠ 0 := by
      rintro rfl
      rw [Real.zero_rpow hα0.ne'] at hta
      exact (inv_pos.mpr hd1_pos).ne' hta.symm
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_ne)
    calc t = (t ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul ht, mul_one_div_cancel hα0.ne', Real.rpow_one]
      _ = ((d + 1)⁻¹) ^ (1 / α) := by rw [hta]
      _ = ((1 / √(d + 1)) ^ (2 : ℝ)) ^ (1 / α) := by
          rw [Real.rpow_two, div_pow, one_pow, hsq_d1,
            show (1 : ℝ) / (d + 1) = (d + 1)⁻¹ by rw [one_div]]
      _ = (1 / √(d + 1)) ^ (2 / α) := by
          rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / α) = 2 / α by ring]
  · rintro rfl
    rw [ht0_pow, mul_inv_cancel₀ hd1_pos.ne']
    field_simp [hd1_pos.ne']
    norm_num

/-- **Exact Brownian (`α = 1`) tail asymptotic of Lemma 3.1 (lines 294–299)**:
for `α = 1` and `0 < d`,
`P.real {ω | x < piterbargSup B 1 d (Set.Ici 0) ω} ~ C₁ * (ln x)^{C₂} * x^{-1 - d}` as `x → ∞`
with `C₁ = 1` and `C₂ = 0`. -/
theorem lemma_tail_behaviour_pick_const_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {d : ℝ}
    (hB : IsTwoSidedFBM (1 / 2) B P) (hd : 0 < d) :
    ∃ C₁ > 0, ∃ C₂ : ℝ,
      (fun x : ℝ ↦ P.real {ω | x < piterbargSup B 1 d (Set.Ici 0) ω}) ~[atTop]
        (fun x : ℝ ↦ C₁ * (Real.log x) ^ C₂ * x ^ (-1 - d)) := by
  refine ⟨1, zero_lt_one, 0, ?_⟩
  rw [IsEquivalent, isLittleO_iff_tendsto']
  · have hev : (fun x : ℝ ↦
        (P.real {ω | x < piterbargSup B 1 d (Set.Ici 0) ω} -
          1 * (Real.log x) ^ (0 : ℝ) * x ^ (-1 - d)) /
        (1 * (Real.log x) ^ (0 : ℝ) * x ^ (-1 - d))) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [measureReal_piterbargSup_one_Ici_gt hB hd hx.le, Real.rpow_zero, one_mul, one_mul,
        show -(1 + d) = -1 - d by ring, sub_self, zero_div]
    exact tendsto_const_nhds.congr' hev.symm
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx h0
    exfalso
    rw [Real.rpow_zero, one_mul, one_mul] at h0
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).ne' h0

end StandardizedProcess

end Papers.arxiv_2209_13972
