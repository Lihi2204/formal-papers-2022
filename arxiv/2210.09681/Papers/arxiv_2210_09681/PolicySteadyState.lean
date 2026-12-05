module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2210_09681.PolicyMarkovBridge

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2210_09681.BellmanOptimality
import Papers.arxiv_2210_09681.CompanionSpectrum

/-!
# Finite-Time Geometric Decay and Steady-State Convergence

Proves finite-horizon `ℓ¹` and expected-cost geometric decay bounds via the lumped companion-matrix
spectrum (`CompanionSpectrum.lean`) and deduces Cesàro convergence for `thresholdCausalPolicy`,
`neverTransmitPolicy`, and `evenThresholdCausalPolicy` in Kriouile and Assaad, *"Minimizing the Age
of Incorrect Information for Unknown Markovian Source"* (`arXiv:2210.09681v1`).

## Main declarations

- **Infinite-sum & stationary-cost helpers**:
  `tsum_eq_sum_add_tail`, `summable_mul_bounded`, `stationaryDistCase1_cost_tsum_eq`.
- **Finite-time geometric decay & steady-state convergence**:
  `exists_sum_dtmc_threshold_l1_sub_le`, `exists_sum_dtmc_threshold_cost_sub_le`,
  `thresholdCausalPolicy_avgMaoii_tendsto`, `thresholdCausalPolicy_avgActive_tendsto`,
  `thresholdCausalPolicy_avgCost_tendsto`, `exists_sum_maoiiSeq_sub_limit_le`,
  `neverTransmitPolicy_avgCost_tendsto`, `evenThresholdCausalPolicy_avgCost_tendsto`.

## Source correspondence

- `age_belief.tex`:
  - Section 3.3, Eqs. (14)–(16): `thresholdCausalPolicy_avgMaoii_tendsto`,
    `thresholdCausalPolicy_avgActive_tendsto`, `thresholdCausalPolicy_avgCost_tendsto`,
    `evenThresholdCausalPolicy_avgCost_tendsto`, `neverTransmitPolicy_avgCost_tendsto`.
  - Section 5, Eqs. (31)–(32):
    `exists_sum_dtmc_threshold_l1_sub_le`, `exists_sum_dtmc_threshold_cost_sub_le`,
    `exists_sum_maoiiSeq_sub_limit_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix ProbabilityTheory

namespace Papers.arxiv_2210_09681

/-! ### Section 4: Finite-Time Geometric Decay and Steady-State Convergence -/

section SteadyStateConvergence

private lemma geom_sum_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ s ∈ Finset.range M, q ^ s ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (sub_pos.mpr hq1), mul_comm, mul_neg_geom_sum q M]; linarith [pow_nonneg hq0 M]

private lemma tsum_le_of_le {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hle : ∀ i, f i ≤ g i) : ∑' i, f i ≤ ∑' i, g i := by
  have hnn : 0 ≤ ∑' i, (g i - f i) := tsum_nonneg fun i ↦ sub_nonneg.mpr (hle i)
  rw [hg.tsum_sub hf] at hnn; linarith

private lemma abs_tsum_le_tsum_abs {d : ℕ → ℝ} (hd : Summable d) (ha : Summable (fun i ↦ |d i|)) :
    |∑' i, d i| ≤ ∑' i, |d i| :=
  abs_le.mpr ⟨by linarith [tsum_le_of_le hd.neg ha fun i ↦ neg_le_abs (d i), hd.hasSum.neg.tsum_eq],
    tsum_le_of_le hd ha fun i ↦ le_abs_self (d i)⟩

/-- Splits a summable infinite series over `ℕ` into its length-`k` prefix sum and shifted tail. -/
theorem tsum_eq_sum_add_tail {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
    ∑' i, f i = (∑ i ∈ Finset.range k, f i) + ∑' m, f (m + k) := by
  have h := ((hasSum_nat_add_iff' k).mpr hf.hasSum).tsum_eq; linarith [hf.hasSum.tsum_eq]

/-- Product of a summable nonnegative sequence and a uniformly bounded sequence is summable. -/
theorem summable_mul_bounded {p : ℕ → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : Summable p)
    {w : ℕ → ℝ} {B : ℝ} (hw : ∀ i, |w i| ≤ B) : Summable (fun i ↦ p i * w i) :=
  (hp_sum.mul_right B).of_norm_bounded fun i ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn i)]
    exact mul_le_mul_of_nonneg_left (hw i) (hp_nn i)

private lemma summable_abs_sub_prob {f g : ℕ → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : HasSum f 1)
    (hg_nn : ∀ i, 0 ≤ g i) (hg_sum : HasSum g 1) :
    Summable (fun i ↦ |f i - g i|) ∧ ∑' i, |f i - g i| ≤ 2 := by
  have hle : ∀ i, |f i - g i| ≤ f i + g i := fun i ↦
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hf_nn i), abs_of_nonneg (hg_nn i)])
  have hfg : HasSum (fun i ↦ f i + g i) 2 := by
    simpa only [one_add_one_eq_two] using hf_sum.add hg_sum
  have hs : Summable (fun i ↦ |f i - g i|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hfg.summable
  exact ⟨hs, (tsum_le_of_le hs hfg.summable hle).trans_eq hfg.tsum_eq⟩

private lemma abs_tsum_mul_sub_le {f g : ℕ → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : HasSum f 1)
    (hg_nn : ∀ i, 0 ≤ g i) (hg_sum : HasSum g 1) {w : ℕ → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hw : ∀ i, |w i| ≤ B) :
    |(∑' i, f i * w i) - (∑' i, g i * w i)| ≤ B * ∑' i, |f i - g i| := by
  have hfw := summable_mul_bounded hf_nn hf_sum.summable hw
  have hgw := summable_mul_bounded hg_nn hg_sum.summable hw
  have hfg := (summable_abs_sub_prob hf_nn hf_sum hg_nn hg_sum).1
  have hd_abs : Summable (fun i ↦ |(f i - g i) * w i|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun i ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _))
      (hfg.mul_right B)
  have hd : Summable (fun i ↦ (f i - g i) * w i) := hd_abs.of_abs
  calc |(∑' i, f i * w i) - (∑' i, g i * w i)|
      = |∑' i, (f i - g i) * w i| := by
          rw [← hfw.tsum_sub hgw]; exact congrArg abs (tsum_congr fun i ↦ by ring)
    _ ≤ ∑' i, |(f i - g i) * w i| := abs_tsum_le_tsum_abs hd hd_abs
    _ ≤ ∑' i, (|f i - g i| * B) := tsum_le_of_le hd_abs (hfg.mul_right B) fun i ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
    _ = B * ∑' i, |f i - g i| := by rw [tsum_mul_right, mul_comm]

private def lumpVec (n : ℕ) (v : ℕ → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ if i.1 < n then v i.1 else ∑' m, v (m + n)

private lemma sum_lumpVec (n : ℕ) {v : ℕ → ℝ} (hv : Summable v) :
    ∑ i : Fin (n + 1), lumpVec n v i = ∑' i, v i := by
  rw [Fin.sum_univ_castSucc]
  have h1 : (∑ i : Fin n, lumpVec n v i.castSucc) = ∑ i ∈ Finset.range n, v i :=
    (Finset.sum_congr rfl fun i _ ↦ by simp [lumpVec, i.2]).trans (Fin.sum_univ_eq_sum_range v n)
  rw [h1, show lumpVec n v (Fin.last n) = ∑' m, v (m + n) by simp [lumpVec],
    ← tsum_eq_sum_add_tail hv n]

private lemma lumpVec_dtmcNextDist {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {v : ℕ → ℝ} (hv_nn : ∀ k, 0 ≤ v k) (hv_sum : HasSum v 1) :
    lumpVec n (dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ v) =
      lumpedFullMatrix n ρ *ᵥ lumpVec n v := by
  let act : ℕ → Bool := fun k ↦ decide (n ≤ k)
  ext i
  by_cases hi_last : i = Fin.last n
  · subst hi_last
    have hd_sum : Summable (fun m ↦ dtmcNextDist act ρ v (m + n)) :=
      (hasSum_dtmcNextDist hρ₀ hρ₁ hv_nn hv_sum).summable.comp_injective (add_left_injective n)
    have h0 : dtmcNextDist act ρ v n = v (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [dtmcNextDist_succ]; simp [act, show ¬(n ≤ n - 1) by omega]
    have htail : (∑' k, dtmcNextDist act ρ v (k + 1 + n)) = (∑' k, v (k + n)) * (1 - ρ) := by
      rw [← tsum_mul_right]; refine tsum_congr fun k ↦ ?_
      rw [show k + 1 + n = (k + n) + 1 by omega, dtmcNextDist_succ]
      simp [act, show n ≤ k + n by omega]
    have hlhs : lumpVec n (dtmcNextDist act ρ v) (Fin.last n) =
        v (n - 1) + (∑' k, v (k + n)) * (1 - ρ) := by
      simp only [lumpVec, Fin.val_last, lt_self_iff_false, ↓reduceIte]
      rw [tsum_eq_sum_add_tail hd_sum 1, Finset.sum_range_one, zero_add, h0, htail]
    rw [hlhs, Matrix.mulVec_apply_eq_sum]
    simp_rw [lumpedFullMatrix_row_last hn ρ, add_mul]; rw [Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin (n + 1), (if j.1 + 1 = n then 1 else 0) * lumpVec n v j) = v (n - 1) := by
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp [lumpVec, show n - 1 < n by omega, Nat.sub_add_cancel hn]
      · intro j _ hj; rw [ite_eq_right (fun h ↦ hj (Fin.ext (by dsimp; omega))), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hs2 : (∑ j : Fin (n + 1), (if j = Fin.last n then 1 - ρ else 0) * lumpVec n v j) =
        (1 - ρ) * ∑' k, v (k + n) := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [lumpVec]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hs1, hs2]; ring
  · have hi_lt : i.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (Fin.val_ne_of_ne hi_last)
    by_cases hi0 : i = 0
    · subst hi0; have hi_lt' : (0 : ℕ) < n := hi_lt
      have hg : Summable (fun k ↦ v k * (if act k then ρ else 0)) :=
        Summable.of_nonneg_of_le (fun k ↦ by cases act k <;> simp [mul_nonneg (hv_nn k) hρ₀])
          (fun k ↦ by cases act k <;> [simp [mul_nonneg (hv_nn k) hρ₀]; exact le_rfl])
          (hv_sum.summable.mul_right ρ)
      have hlhs : lumpVec n (dtmcNextDist act ρ v) 0 = (∑' m, v (m + n)) * ρ := by
        simp only [lumpVec, Fin.val_zero, hi_lt', ↓reduceIte, dtmcNextDist_zero]
        rw [tsum_eq_sum_add_tail hg n, Finset.sum_eq_zero fun k hk ↦ by
            simp [act, Nat.not_le_of_gt (Finset.mem_range.mp hk)], zero_add, ← tsum_mul_right]
        exact tsum_congr fun m ↦ by simp [act, show n ≤ m + n by omega]
      rw [hlhs, Matrix.mulVec_apply_eq_sum]; simp_rw [lumpedFullMatrix_row_zero hn ρ]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [lumpVec]; ring
      · intro j _ hj
        have hjn : j.1 ≠ n := by simpa only [Fin.val_last] using Fin.val_ne_of_ne hj
        simp [hjn]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · let r : Fin n := ⟨i.1 - 1, by omega⟩
      have hr_succ : r.succ = i :=
        Fin.ext (by simp [r]; have := Fin.pos_iff_ne_zero.mpr hi0; omega)
      have hr_lt : r.1 + 1 < n := by simp [r]; have := Fin.pos_iff_ne_zero.mpr hi0; omega
      rw [← hr_succ]
      have hlhs : lumpVec n (dtmcNextDist act ρ v) r.succ = v r.1 := by
        simp only [lumpVec, Fin.val_succ, hr_lt, ↓reduceIte, dtmcNextDist_succ]
        simp [act, Nat.not_le_of_gt r.2]
      rw [hlhs, Matrix.mulVec_apply_eq_sum]; simp_rw [lumpedFullMatrix_row_succ r hr_lt ρ]
      rw [Finset.sum_eq_single r.castSucc]
      · simp [lumpVec, r.2]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Uniform cumulative `ℓ¹` convergence bound for the threshold DTMC from any initial probability
distribution `u₀`. -/
theorem exists_sum_dtmc_threshold_l1_sub_le {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    ∃ L ≥ 0, ∀ (u₀ : ℕ → ℝ), (∀ i, 0 ≤ u₀ i) → HasSum u₀ 1 → ∀ M : ℕ,
      ∑ s ∈ Finset.range M,
        (∑' i, |((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[s] u₀) i -
          stationaryDistCase1 ρ n i|) ≤ L := by
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁.le
  have h1ρ_lt : 1 - ρ < 1 := sub_lt_self 1 hρ₀
  cases n with
  | zero =>
    refine ⟨2 / ρ, by positivity, fun u₀ hu₀_nn hu₀_sum M ↦ ?_⟩
    let act : ℕ → Bool := fun k ↦ decide (0 ≤ k)
    let u : ℕ → ℕ → ℝ := fun s ↦ (dtmcNextDist act ρ)^[s] u₀
    let π : ℕ → ℝ := stationaryDistCase1 ρ 0
    have hπ_eq : ∀ i, π i = (1 - ρ) ^ i * ρ := fun i ↦ by
      dsimp only [π]; rw [stationaryDistCase1_apply]
      cases i with | zero => simp | succ i => simp
    have hu_form : ∀ s, (∀ i < s, u s i = π i) ∧ ∀ m, u s (m + s) = (1 - ρ) ^ s * u₀ m := by
      intro s; induction s with
      | zero => exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun m ↦ by simp [u]⟩
      | succ s ih =>
        have hus_sum := hasSum_dtmcNextDist_iterate (active := act) hρ₀.le hρ₁.le hu₀_nn hu₀_sum s
        have hu_s1 : ∀ j, u (s + 1) j = dtmcNextDist act ρ (u s) j := fun j ↦
          congrFun (Function.iterate_succ_apply' (dtmcNextDist act ρ) s u₀) j
        refine ⟨fun i hi ↦ ?_, fun m ↦ ?_⟩
        · cases i with
          | zero =>
            rw [hu_s1 0, dtmcNextDist_zero, hπ_eq 0, pow_zero, one_mul]
            exact (tsum_congr fun i ↦ show u s i * (if act i then ρ else 0) = u s i * ρ from
              rfl).trans (hus_sum.mul_right ρ).tsum_eq |>.trans (one_mul ρ)
          | succ j =>
            rw [hu_s1 (j + 1), dtmcNextDist_succ, ih.1 j (by omega), hπ_eq j, hπ_eq (j + 1),
              pow_succ]; simp [act]; ring
        · rw [hu_s1 (m + (s + 1)), show m + (s + 1) = (m + s) + 1 by omega, dtmcNextDist_succ,
            ih.2 m, pow_succ]; simp [act]; ring
    have hstep_l1 : ∀ s, (∑' i, |u s i - π i|) ≤ 2 * (1 - ρ) ^ s := fun s ↦ by
      have hus_nn := dtmcNextDist_iterate_nonneg (active := act) hρ₀.le hρ₁.le hu₀_nn s
      have hus_sum := hasSum_dtmcNextDist_iterate (active := act) hρ₀.le hρ₁.le hu₀_nn hu₀_sum s
      have hπ_nn := stationaryDistCase1_nonneg hρ₀.le hρ₁.le 0
      have hπ_sum := hasSum_stationaryDistCase1 hρ₀ hρ₁.le 0
      obtain ⟨hdiff_s, _⟩ := summable_abs_sub_prob hus_nn hus_sum hπ_nn hπ_sum
      obtain ⟨_, hd0_le⟩ := summable_abs_sub_prob hu₀_nn hu₀_sum hπ_nn hπ_sum
      have hzero_pref : (∑ i ∈ Finset.range s, |u s i - π i|) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [(hu_form s).1 i (Finset.mem_range.mp hi), sub_self, abs_zero]
      have htail_eq : (fun m ↦ |u s (m + s) - π (m + s)|) =
          fun m ↦ (1 - ρ) ^ s * |u₀ m - π m| := funext fun m ↦ by
        rw [(hu_form s).2 m, hπ_eq (m + s), hπ_eq m, pow_add,
          show (1 - ρ) ^ m * (1 - ρ) ^ s * ρ = (1 - ρ) ^ s * ((1 - ρ) ^ m * ρ) by ring,
          ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg h1ρ_nn s)]
      rw [tsum_eq_sum_add_tail hdiff_s s, hzero_pref, zero_add, htail_eq, tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hd0_le (pow_nonneg h1ρ_nn s)).trans_eq (by ring)
    calc (∑ s ∈ Finset.range M, ∑' i, |u s i - π i|)
        ≤ ∑ s ∈ Finset.range M, 2 * (1 - ρ) ^ s := Finset.sum_le_sum fun s _ ↦ hstep_l1 s
      _ = 2 * ∑ s ∈ Finset.range M, (1 - ρ) ^ s := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (1 / (1 - (1 - ρ))) := mul_le_mul_of_nonneg_left (geom_sum_range_le h1ρ_nn h1ρ_lt M)
          (by positivity)
      _ = 2 / ρ := by ring
  | succ m_pred =>
    let n := m_pred + 1
    have hn : 1 ≤ n := Nat.succ_pos m_pred
    obtain ⟨C, hC, γ, hγ0, hγ1, hpow⟩ := exists_lumpedFullMatrix_pow_sub_stationary_le hn hρ₀ hρ₁
    have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    refine ⟨2 * (n : ℝ) * C / (1 - γ) + (2 + 2 * C / (1 - γ)) / ρ, by positivity,
      fun u₀ hu₀_nn hu₀_sum M ↦ ?_⟩
    let act : ℕ → Bool := fun k ↦ decide (n ≤ k)
    let u : ℕ → ℕ → ℝ := fun s ↦ (dtmcNextDist act ρ)^[s] u₀
    let π : ℕ → ℝ := stationaryDistCase1 ρ n
    have hπ_nn := stationaryDistCase1_nonneg hρ₀.le hρ₁.le n
    have hπ_sum := hasSum_stationaryDistCase1 hρ₀ hρ₁.le n
    have hlump_iter : ∀ s, lumpVec n (u s) = (lumpedFullMatrix n ρ ^ s) *ᵥ lumpVec n u₀ := by
      intro s; induction s with
      | zero => simp [u]
      | succ s ih =>
        dsimp only [u]; rw [Function.iterate_succ_apply']
        rw [lumpVec_dtmcNextDist hn hρ₀.le hρ₁.le
          (dtmcNextDist_iterate_nonneg hρ₀.le hρ₁.le hu₀_nn s)
          (hasSum_dtmcNextDist_iterate hρ₀.le hρ₁.le hu₀_nn hu₀_sum s),
          ih, Matrix.mulVec_mulVec, ← pow_succ']
    have hu₀_lump_sum : ∑ i : Fin (n + 1), lumpVec n u₀ i = 1 :=
      (sum_lumpVec n hu₀_sum.summable).trans hu₀_sum.tsum_eq
    have hinit_pref :
        (∑ j : Fin n, |(lumpVec n u₀) j.castSucc - stationaryPrefixVec n ρ j|) ≤ 2 := by
      obtain ⟨hd0_s, hd0_le⟩ := summable_abs_sub_prob hu₀_nn hu₀_sum hπ_nn hπ_sum
      have heq : (∑ j : Fin n, |(lumpVec n u₀) j.castSucc - stationaryPrefixVec n ρ j|) =
          ∑ i ∈ Finset.range n, |u₀ i - π i| :=
        (Finset.sum_congr rfl fun j _ ↦ by simp [lumpVec, j.2, stationaryPrefixVec_apply, π,
          stationaryDistCase1_apply, j.2.le]).trans
          (Fin.sum_univ_eq_sum_range (fun i ↦ |u₀ i - π i|) n)
      rw [heq]; rw [tsum_eq_sum_add_tail hd0_s n] at hd0_le
      have htail_nn : 0 ≤ ∑' m, |u₀ (m + n) - π (m + n)| := tsum_nonneg fun _ ↦ abs_nonneg _
      linarith
    have hpref_pt : ∀ s, ∀ i < n, |u s i - π i| ≤ 2 * C * γ ^ s := fun s i hi ↦ by
      have hpt := hpow (lumpVec n u₀) hu₀_lump_sum s ⟨i, hi⟩
      rw [← hlump_iter s] at hpt
      have hpt' : |u s i - ρ / ((n : ℝ) * ρ + 1)| ≤
          C * (∑ j : Fin n, |(lumpVec n u₀) j.castSucc - stationaryPrefixVec n ρ j|) * γ ^ s := by
        simpa only [lumpVec, Fin.val_castSucc, hi, ↓reduceIte, stationaryPrefixVec_apply] using hpt
      rw [show π i = ρ / ((n : ℝ) * ρ + 1) by simp [π, stationaryDistCase1_apply, hi.le]]
      exact hpt'.trans (by nlinarith [mul_le_mul_of_nonneg_left hinit_pref hC.le, pow_nonneg hγ0 s])
    let E_pref : ℕ → ℝ := fun s ↦ ∑ i ∈ Finset.range n, |u s i - π i|
    let E_tail : ℕ → ℝ := fun s ↦ ∑' m, |u s (m + n) - π (m + n)|
    have hE_split : ∀ s, (∑' i, |u s i - π i|) = E_pref s + E_tail s := fun s ↦ by
      obtain ⟨hs, _⟩ := summable_abs_sub_prob (dtmcNextDist_iterate_nonneg hρ₀.le hρ₁.le hu₀_nn s)
        (hasSum_dtmcNextDist_iterate hρ₀.le hρ₁.le hu₀_nn hu₀_sum s) hπ_nn hπ_sum
      exact tsum_eq_sum_add_tail hs n
    have hE_pref_sum : (∑ s ∈ Finset.range M, E_pref s) ≤ 2 * (n : ℝ) * C / (1 - γ) := by
      have hstep : ∀ s, E_pref s ≤ 2 * (n : ℝ) * C * γ ^ s := fun s ↦
        (Finset.sum_le_sum fun i hi ↦ hpref_pt s i (Finset.mem_range.mp hi)).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
      calc (∑ s ∈ Finset.range M, E_pref s)
          ≤ ∑ s ∈ Finset.range M, 2 * (n : ℝ) * C * γ ^ s := Finset.sum_le_sum fun s _ ↦ hstep s
        _ = (2 * (n : ℝ) * C) * ∑ s ∈ Finset.range M, γ ^ s := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * (n : ℝ) * C) * (1 / (1 - γ)) :=
            mul_le_mul_of_nonneg_left (geom_sum_range_le hγ0 hγ1 M) (by positivity)
        _ = 2 * (n : ℝ) * C / (1 - γ) := by ring
    have hE_tail_rec : ∀ s, E_tail (s + 1) ≤ 2 * C * γ ^ s + (1 - ρ) * E_tail s := fun s ↦ by
      obtain ⟨hs1, _⟩ := summable_abs_sub_prob
        (dtmcNextDist_iterate_nonneg hρ₀.le hρ₁.le hu₀_nn (s + 1))
        (hasSum_dtmcNextDist_iterate hρ₀.le hρ₁.le hu₀_nn hu₀_sum (s + 1)) hπ_nn hπ_sum
      have hst : Summable (fun m ↦ |u (s + 1) (m + n) - π (m + n)|) :=
        hs1.comp_injective (add_left_injective n)
      have hu_s1 : ∀ j, u (s + 1) j = dtmcNextDist act ρ (u s) j := fun j ↦
        congrFun (Function.iterate_succ_apply' (dtmcNextDist act ρ) s u₀) j
      have h0 : |u (s + 1) n - π n| = |u s m_pred - π m_pred| := by
        have hu_n : u (s + 1) n = u s m_pred := by
          rw [hu_s1 n]; change dtmcNextDist act ρ (u s) (m_pred + 1) = _
          rw [dtmcNextDist_succ]; simp [act, n]
        rw [hu_n, show π n = π m_pred by simp [π, stationaryDistCase1_apply, n]]
      have hshift_eq : (fun k ↦ |u (s + 1) (k + 1 + n) - π (k + 1 + n)|) =
          fun k ↦ (1 - ρ) * |u s (k + n) - π (k + n)| := funext fun k ↦ by
        have hu_k : u (s + 1) (k + 1 + n) = (1 - ρ) * u s (k + n) := by
          rw [hu_s1 (k + 1 + n), show k + 1 + n = (k + n) + 1 by omega, dtmcNextDist_succ]
          simp [act, show n ≤ k + n by omega]; ring
        have hπ_k : π (k + 1 + n) = (1 - ρ) * π (k + n) := by
          dsimp only [π]; rw [stationaryDistCase1_apply, stationaryDistCase1_apply]
          rcases eq_or_ne k 0 with rfl | hk0
          · simp [show ¬(1 + n ≤ n) by omega]; ring
          · rw [ite_eq_right (by omega : ¬(k + 1 + n ≤ n)),
              ite_eq_right (by omega : ¬(k + n ≤ n)), show k + 1 + n - n = k + 1 by omega,
              show k + n - n = k by omega, pow_succ']; ring
        rw [hu_k, hπ_k, ← mul_sub, abs_mul, abs_of_nonneg h1ρ_nn]
      dsimp only [E_tail]
      rw [tsum_eq_sum_add_tail hst 1, Finset.sum_range_one, zero_add, h0, hshift_eq, tsum_mul_left]
      exact add_le_add (hpref_pt s m_pred (Nat.lt_succ_self m_pred)) le_rfl
    have hE_tail_0 : E_tail 0 ≤ 2 := by
      have h0 := (summable_abs_sub_prob hu₀_nn hu₀_sum hπ_nn hπ_sum).2
      change ∑' i, |u 0 i - π i| ≤ 2 at h0; rw [hE_split 0] at h0
      linarith [show 0 ≤ E_pref 0 from Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
    have hE_tail_M : 0 ≤ E_tail M := tsum_nonneg fun _ ↦ abs_nonneg _
    have hE_tail_sum : (∑ s ∈ Finset.range M, E_tail s) ≤ (2 + 2 * C / (1 - γ)) / ρ := by
      have hsum_rec : (∑ s ∈ Finset.range M, E_tail (s + 1)) ≤
          2 * C * (∑ s ∈ Finset.range M, γ ^ s) + (1 - ρ) * ∑ s ∈ Finset.range M, E_tail s :=
        (Finset.sum_le_sum fun s _ ↦ hE_tail_rec s).trans_eq
          (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
      have htel := Finset.sum_range_sub E_tail M; rw [Finset.sum_sub_distrib] at htel
      have hgeom :=
        mul_le_mul_of_nonneg_left (geom_sum_range_le hγ0 hγ1 M) (by positivity : 0 ≤ 2 * C)
      rw [le_div_iff₀ hρ₀]; linarith [show 2 * C * (1 / (1 - γ)) = 2 * C / (1 - γ) by ring]
    change (∑ s ∈ Finset.range M, ∑' i, |u s i - π i|) ≤ _
    simp_rw [hE_split]; rw [Finset.sum_add_distrib]; exact add_le_add hE_pref_sum hE_tail_sum

private lemma exists_sum_dtmc_threshold_weighted_sub_le {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (n : ℕ) {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i, |w i| ≤ B) :
    ∃ K₁ ≥ 0, ∀ (u₀ : ℕ → ℝ), (∀ i, 0 ≤ u₀ i) → HasSum u₀ 1 → ∀ M : ℕ,
      ∑ s ∈ Finset.range M, |(∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[s] u₀) i * w i) -
        ∑' i, stationaryDistCase1 ρ n i * w i| ≤ K₁ := by
  obtain ⟨L, hL, hL_bound⟩ := exists_sum_dtmc_threshold_l1_sub_le hρ₀ hρ₁ n
  refine ⟨B * L, mul_nonneg hB hL, fun u₀ hu₀_nn hu₀_sum M ↦ ?_⟩
  have hπ_nn := stationaryDistCase1_nonneg hρ₀.le hρ₁.le n
  have hπ_sum := hasSum_stationaryDistCase1 hρ₀ hρ₁.le n
  calc ∑ s ∈ Finset.range M, |(∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[s] u₀) i * w i) -
        ∑' i, stationaryDistCase1 ρ n i * w i|
      ≤ ∑ s ∈ Finset.range M, B * ∑' i, |((dtmcNextDist
          (fun k ↦ decide (n ≤ k)) ρ)^[s] u₀) i - stationaryDistCase1 ρ n i| :=
        Finset.sum_le_sum fun s _ ↦ abs_tsum_mul_sub_le
          (dtmcNextDist_iterate_nonneg hρ₀.le hρ₁.le hu₀_nn s)
          (hasSum_dtmcNextDist_iterate hρ₀.le hρ₁.le hu₀_nn hu₀_sum s) hπ_nn hπ_sum hB hw
    _ = B * ∑ s ∈ Finset.range M, ∑' i, |((dtmcNextDist
          (fun k ↦ decide (n ≤ k)) ρ)^[s] u₀) i - stationaryDistCase1 ρ n i| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ B * L := mul_le_mul_of_nonneg_left (hL_bound u₀ hu₀_nn hu₀_sum M) hB

/-- Stationary expected stage cost identity for `stationaryDistCase1 ρ n`. -/
theorem stationaryDistCase1_cost_tsum_eq {N : ℕ} (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (lam : ℝ) (n : ℕ) :
    (∑' i, stationaryDistCase1 ρ n i * (maoiiSeq N p r i + if n ≤ i then lam else 0)) =
      avgMaoiiCase1 N p r ρ n + lam * avgActiveCase1 ρ n := by
  have : NeZero N := ⟨by omega⟩
  have hπ_nn := stationaryDistCase1_nonneg hρ₀.le hρ₁ n
  have hπ_sum := summable_stationaryDistCase1 hρ₀ hρ₁ n
  have h1 := summable_mul_bounded hπ_nn hπ_sum (B := 1 / r) fun i ↦ by
    rw [abs_of_nonneg (maoiiSeq_nonneg N hp hr.le hpr i)]
    exact (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr i).le
  have h2 := summable_mul_bounded hπ_nn hπ_sum (w := fun i ↦ if n ≤ i then lam else 0)
    (B := |lam|) fun i ↦ by split_ifs <;> simp
  have hfun : (fun i ↦ stationaryDistCase1 ρ n i * (maoiiSeq N p r i + if n ≤ i then lam else 0)) =
      fun i ↦ stationaryDistCase1 ρ n i * maoiiSeq N p r i +
        stationaryDistCase1 ρ n i * (if n ≤ i then lam else 0) := funext fun i ↦ by ring
  have hact_eq : (∑' i, stationaryDistCase1 ρ n i * (if n ≤ i then lam else 0)) =
      lam * avgActiveCase1 ρ n := by
    rw [avgActiveCase1_def, ← tsum_mul_left]; exact tsum_congr fun i ↦ by split_ifs <;> ring
  rw [hfun, h1.tsum_add h2, avgMaoiiCase1_def, hact_eq]

/-- Uniform finite-horizon cumulative cost convergence bound toward steady-state cost for the
threshold DTMC from any initial distribution `u₀`. -/
theorem exists_sum_dtmc_threshold_cost_sub_le (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (lam : ℝ) (n : ℕ) :
    ∃ K₁ ≥ 0, ∀ (u₀ : ℕ → ℝ), (∀ i, 0 ≤ u₀ i) → HasSum u₀ 1 → ∀ M : ℕ,
      ∑ s ∈ Finset.range M,
        |(∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[s] u₀) i *
            (maoiiSeq N p r i + if n ≤ i then lam else 0)) -
          (avgMaoiiCase1 N p r ρ n + lam * avgActiveCase1 ρ n)| ≤ K₁ := by
  have : NeZero N := ⟨by omega⟩
  have hw : ∀ i, |maoiiSeq N p r i + if n ≤ i then lam else 0| ≤ 1 / r + |lam| := fun i ↦
    (abs_add_le _ _).trans (add_le_add (by
      rw [abs_of_nonneg (maoiiSeq_nonneg N hp hr.le hpr i)]
      exact (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr i).le) (by split_ifs <;> simp))
  obtain ⟨K₁, hK₁, hbound⟩ := exists_sum_dtmc_threshold_weighted_sub_le hρ₀ hρ₁ n
    (by positivity : 0 ≤ 1 / r + |lam|) hw
  refine ⟨K₁, hK₁, fun u₀ hu₀_nn hu₀_sum M ↦ ?_⟩
  simpa only [stationaryDistCase1_cost_tsum_eq hN hp hr hr1 hpr hρ₀ hρ₁.le lam n] using
    hbound u₀ hu₀_nn hu₀_sum M

/-- Equation (15): asymptotic average expected MAoII of `thresholdCausalPolicy N n` converges to
`avgMaoiiCase1 N p r ρ n`. -/
theorem thresholdCausalPolicy_avgMaoii_tendsto (N : ℕ) (hN : 2 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
    let φ := thresholdCausalPolicy N n
    let avg : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) ∂μ
    (∃ K ≥ 0, ∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, (aoiiRV φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) t : ℝ) ∂μ) - (T : ℝ) * avgMaoiiCase1 N p r ρ n| ≤ K) ∧
    Tendsto avg atTop (𝓝 (avgMaoiiCase1 N p r ρ n)) ∧
    Filter.limsup avg atTop = avgMaoiiCase1 N p r ρ n ∧
    Filter.liminf avg atTop = avgMaoiiCase1 N p r ρ n := by
  have : NeZero N := ⟨by omega⟩; intro _ μ φ avg
  obtain ⟨K, hK, hbound⟩ := exists_sum_dtmc_threshold_weighted_sub_le hρ₀ hρ₁ n
    (by positivity : 0 ≤ 1 / r) (w := maoiiSeq N p r) fun i ↦ by
      rw [abs_of_nonneg (maoiiSeq_nonneg N hp hr.le hpr i)]
      exact (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr i).le
  let u₀ : ℕ → ℝ := fun i ↦ μ.real {ω | ageIndex φ 0 ω = i}
  have hfin : ∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, (aoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t : ℝ) ∂μ) - (T : ℝ) * avgMaoiiCase1 N p r ρ n| ≤ K := fun T ↦ by
    have hterm : ∀ t : ℕ, ∫ ω, (aoiiRV φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) t : ℝ) ∂μ =
        ∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[t] u₀) i * maoiiSeq N p r i := fun t ↦ by
      rw [integral_aoiiRV_eq_maoiiSeq N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le φ t]
      have h := (integral_maoiiSeq_and_act_add_of_act_eq μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
        (fun k ↦ decide (n ≤ k)) 0 φ 0 t fun s _ _ ω ↦ by
          change (thresholdCausalPolicy N n).act (s + 1) _ = _
          rw [thresholdCausalPolicy_def]
          exact policyOfActive_act_obsHistory (fun k ↦ decide (n ≤ k)) s ω).1
      dsimp only [μ, u₀]; simpa only [zero_add, ageIndex_apply] using h
    simp_rw [hterm]
    calc |(∑ t ∈ Finset.range T, ∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[t] u₀) i *
            maoiiSeq N p r i) - (T : ℝ) * avgMaoiiCase1 N p r ρ n|
        = |∑ t ∈ Finset.range T, ((∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[t] u₀) i *
            maoiiSeq N p r i) - avgMaoiiCase1 N p r ρ n)| := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, |(∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[t] u₀) i *
            maoiiSeq N p r i) - avgMaoiiCase1 N p r ρ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ K := by
          simpa only [avgMaoiiCase1_def] using hbound u₀ (fun _ ↦ measureReal_nonneg)
            (hasSum_ageIndex_prob μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le φ 0) T
  exact ⟨⟨K, hK, hfin⟩, cesaro_tendsto_of_sum_sub_le hfin⟩

/-- Equation (16): asymptotic average active transmission rate of `thresholdCausalPolicy N n`
converges to `avgActiveCase1 ρ n`. -/
theorem thresholdCausalPolicy_avgActive_tendsto (N : ℕ) (hN : 2 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le
    let φ := thresholdCausalPolicy N n
    let avg : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, (if φ.act t
      (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t) then (1 : ℝ)
      else 0) ∂μ
    (∃ K ≥ 0, ∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, (if φ.act t (obsHistory φ
        (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t) then (1 : ℝ) else 0) ∂μ) -
        (T : ℝ) * avgActiveCase1 ρ n| ≤ K) ∧
    Tendsto avg atTop (𝓝 (avgActiveCase1 ρ n)) ∧
    Filter.limsup avg atTop = avgActiveCase1 ρ n ∧
    Filter.liminf avg atTop = avgActiveCase1 ρ n := by
  have : NeZero N := ⟨by omega⟩; intro _ μ φ avg
  obtain ⟨K, hK, hbound⟩ := exists_sum_dtmc_threshold_weighted_sub_le hρ₀ hρ₁ n
    zero_le_one (w := fun i ↦ if n ≤ i then (1 : ℝ) else 0) fun i ↦ by split_ifs <;> simp
  let u₀ : ℕ → ℝ := fun i ↦ μ.real {ω | ageIndex φ 0 ω = i}
  have hfin : ∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, (if φ.act t (obsHistory φ
      (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t) then (1 : ℝ) else 0) ∂μ) -
      (T : ℝ) * avgActiveCase1 ρ n| ≤ K + 1 := fun T ↦ by
    have hshift := act_boundary_diff_abs_le μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le φ 1 T
    rw [abs_one] at hshift
    have hterm : ∀ t : ℕ, ∫ ω, (if φ.act (t + 1) (obsHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) (t + 1)) then (1 : ℝ) else 0) ∂μ =
        ∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[t] u₀) i *
          (if n ≤ i then (1 : ℝ) else 0) := fun t ↦ by
      have h := (integral_maoiiSeq_and_act_add_of_act_eq μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le
        (fun k ↦ decide (n ≤ k)) 1 φ 0 t fun s _ _ ω ↦ by
          change (thresholdCausalPolicy N n).act (s + 1) _ = _
          rw [thresholdCausalPolicy_def]
          exact policyOfActive_act_obsHistory (fun k ↦ decide (n ≤ k)) s ω).2
      dsimp only [μ, u₀] at h ⊢
      rw [Nat.zero_add] at h
      refine h.trans (tsum_congr fun i ↦ by simp only [decide_eq_true_eq])
    have hnext : |(∑ t ∈ Finset.range T, ∫ ω, (if φ.act (t + 1) (obsHistory φ
        (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
        then (1 : ℝ) else 0) ∂μ) - (T : ℝ) * avgActiveCase1 ρ n| ≤ K := by
      simp_rw [hterm]
      calc |(∑ t ∈ Finset.range T, ∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[t] u₀) i *
              (if n ≤ i then (1 : ℝ) else 0)) - (T : ℝ) * avgActiveCase1 ρ n|
          = |∑ t ∈ Finset.range T, ((∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[t] u₀) i *
              (if n ≤ i then (1 : ℝ) else 0)) - avgActiveCase1 ρ n)| := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, |(∑' i, ((dtmcNextDist (fun k ↦ decide (n ≤ k)) ρ)^[t] u₀) i *
              (if n ≤ i then (1 : ℝ) else 0)) - avgActiveCase1 ρ n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ K := by
            simpa only [avgActiveCase1_def] using hbound u₀ (fun _ ↦ measureReal_nonneg)
              (hasSum_ageIndex_prob μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le φ 0) T
    have hdiff_eq : (∑ t ∈ Finset.range T, ∫ ω, (if φ.act t (obsHistory φ
            (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t) then (1 : ℝ) else 0) ∂μ) -
          (T : ℝ) * avgActiveCase1 ρ n =
        ((∑ t ∈ Finset.range T, ∫ ω, (if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
            (fun s ↦ channelGood N s ω) t) then (1 : ℝ) else 0) ∂μ) -
          (∑ t ∈ Finset.range T, ∫ ω, (if φ.act (t + 1) (obsHistory φ
            (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
            then (1 : ℝ) else 0) ∂μ)) +
          ((∑ t ∈ Finset.range T, ∫ ω, (if φ.act (t + 1) (obsHistory φ
            (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
            then (1 : ℝ) else 0) ∂μ) - (T : ℝ) * avgActiveCase1 ρ n) := by ring
    rw [hdiff_eq]; exact (abs_add_le _ _).trans ((add_le_add hshift hnext).trans_eq (add_comm 1 K))
  exact ⟨⟨K + 1, by linarith, hfin⟩, cesaro_tendsto_of_sum_sub_le hfin⟩

/-- Equation (14): finite-horizon cumulative cost bound and Cesàro convergence of
`thresholdCausalPolicy N n` to `avgMaoiiCase1 N p r ρ n + lam * avgActiveCase1 ρ n`. -/
theorem thresholdCausalPolicy_avgCost_tendsto (N : ℕ) (hN : 2 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (lam : ℝ) (n : ℕ) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
    let φ := thresholdCausalPolicy N n
    let θ := avgMaoiiCase1 N p r ρ n + lam * avgActiveCase1 ρ n
    let avg : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ
    (∃ K ≥ 0, ∀ T : ℕ,
      |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) - (T : ℝ) * θ| ≤ K) ∧
    Tendsto avg atTop (𝓝 θ) ∧ Filter.limsup avg atTop = θ ∧ Filter.liminf avg atTop = θ := by
  have : NeZero N := ⟨by omega⟩; intro _ μ φ θ avg
  obtain ⟨⟨K₁, hK₁, hbound₁⟩, _⟩ :=
    thresholdCausalPolicy_avgMaoii_tendsto N hN μ₀ p r hp hr hr1 hpr ρ hρ₀ hρ₁ n
  obtain ⟨⟨K₂, hK₂, hbound₂⟩, _⟩ :=
    thresholdCausalPolicy_avgActive_tendsto N hN μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁ n
  have hfin : ∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) -
      (T : ℝ) * θ| ≤ K₁ + |lam| * K₂ := fun T ↦ by
    have hstage : ∀ t : ℕ, ∫ ω, policyStageCost φ lam t ω ∂μ =
        ∫ ω, (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) ∂μ +
          lam * ∫ ω, (if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
            (fun s ↦ channelGood N s ω) t) then (1 : ℝ) else 0) ∂μ := fun t ↦ by
      rw [integral_policyStageCost_eq μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le φ lam t,
        integral_aoiiRV_eq_maoiiSeq N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le φ t,
        ← integral_const_mul]
      congr 1; congr 1; ext ω; split_ifs <;> simp
    simp_rw [hstage, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ t ∈ Finset.range T, ∫ ω, (aoiiRV φ (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) t : ℝ) ∂μ) + lam * (∑ t ∈ Finset.range T, ∫ ω, (if φ.act t
          (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
          then (1 : ℝ) else 0) ∂μ) - (T : ℝ) * θ = ((∑ t ∈ Finset.range T, ∫ ω, (aoiiRV φ
          (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) ∂μ) -
          (T : ℝ) * avgMaoiiCase1 N p r ρ n) + lam * ((∑ t ∈ Finset.range T, ∫ ω, (if φ.act t
          (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
          then (1 : ℝ) else 0) ∂μ) - (T : ℝ) * avgActiveCase1 ρ n) by dsimp [θ]; ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add (hbound₁ T) (mul_le_mul_of_nonneg_left (hbound₂ T) (abs_nonneg lam)))
  exact ⟨⟨K₁ + |lam| * K₂, by positivity, hfin⟩, cesaro_tendsto_of_sum_sub_le hfin⟩

/-- Geometric convergence bound for `maoiiSeq` toward `(N - 1) / (N * r)`, uniform in starting
index `s₀` and horizon `M`. -/
theorem exists_sum_maoiiSeq_sub_limit_le (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) :
    ∃ K₂ ≥ 0, ∀ s₀ M : ℕ,
      ∑ s ∈ Finset.range M, |maoiiSeq N p r (s₀ + s) - (N - 1 : ℝ) / ((N : ℝ) * r)| ≤ K₂ := by
  have habs1 := abs_p_sub_r_lt_one N hN hp hr hr1 hpr
  have habs2 : |1 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hN_pos : (0 : ℝ) < N := by positivity
  refine ⟨1 / ((N : ℝ) * r * (1 - |p - r|)) + 1 / (r * (1 - |1 - r|)),
    add_nonneg (div_nonneg zero_le_one (mul_nonneg (mul_nonneg hN_pos.le hr.le)
      (sub_nonneg.mpr habs1.le)))
      (div_nonneg zero_le_one (mul_nonneg hr.le (sub_nonneg.mpr habs2.le))), fun s₀ M ↦ ?_⟩
  have hterm : ∀ s : ℕ, |maoiiSeq N p r (s₀ + s) - (N - 1 : ℝ) / ((N : ℝ) * r)| ≤
      |p - r| ^ s / ((N : ℝ) * r) + |1 - r| ^ s / r := fun s ↦ by
    rw [maoiiSeq_eq N hN hr hpr (s₀ + s),
      show ((N - 1 : ℝ) / ((N : ℝ) * r) + (p - r) ^ (s₀ + s + 1) / ((N : ℝ) * r) -
        (1 - r) ^ (s₀ + s + 1) / r) - (N - 1 : ℝ) / ((N : ℝ) * r) =
        (p - r) ^ (s₀ + s + 1) / ((N : ℝ) * r) - (1 - r) ^ (s₀ + s + 1) / r by ring]
    have hp1 := pow_le_pow_of_le_one (abs_nonneg (p - r)) habs1.le (by omega : s ≤ s₀ + s + 1)
    have hp2 := pow_le_pow_of_le_one (abs_nonneg (1 - r)) habs2.le (by omega : s ≤ s₀ + s + 1)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_pow, abs_of_pos (mul_pos hN_pos hr)]
      exact div_le_div_of_nonneg_right hp1 (by positivity)
    · rw [abs_div, abs_pow, abs_of_pos hr]; exact div_le_div_of_nonneg_right hp2 hr.le
  calc ∑ s ∈ Finset.range M, |maoiiSeq N p r (s₀ + s) - (N - 1 : ℝ) / ((N : ℝ) * r)|
      ≤ ∑ s ∈ Finset.range M, (|p - r| ^ s / ((N : ℝ) * r) + |1 - r| ^ s / r) :=
        Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (∑ s ∈ Finset.range M, |p - r| ^ s) / ((N : ℝ) * r) +
          (∑ s ∈ Finset.range M, |1 - r| ^ s) / r := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ (1 / (1 - |p - r|)) / ((N : ℝ) * r) + (1 / (1 - |1 - r|)) / r :=
        add_le_add (div_le_div_of_nonneg_right (geom_sum_range_le (abs_nonneg _) habs1 M)
          (by positivity))
          (div_le_div_of_nonneg_right (geom_sum_range_le (abs_nonneg _) habs2 M) hr.le)
    _ = 1 / ((N : ℝ) * r * (1 - |p - r|)) + 1 / (r * (1 - |1 - r|)) := by
        rw [div_div, div_div, mul_comm (1 - |p - r|), mul_comm (1 - |1 - r|)]

/-- Cesàro convergence and bounded cumulative deviation of `neverTransmitPolicy N` toward
`(N - 1) / (N * r)`. -/
theorem neverTransmitPolicy_avgCost_tendsto (N : ℕ) (hN : 2 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (lam : ℝ) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁
    let φ := neverTransmitPolicy N
    let θ := (N - 1 : ℝ) / ((N : ℝ) * r)
    let avg : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ
    (∃ K₂ ≥ 0, ∀ T : ℕ,
      |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) - (T : ℝ) * θ| ≤ K₂) ∧
    Tendsto avg atTop (𝓝 θ) ∧ Filter.limsup avg atTop = θ ∧ Filter.liminf avg atTop = θ := by
  have : NeZero N := ⟨by omega⟩; intro _ μ φ θ avg
  obtain ⟨K₂, hK₂, hbound⟩ := exists_sum_maoiiSeq_sub_limit_le N hN hp hr hr1 hpr
  have hfin : ∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) -
      (T : ℝ) * θ| ≤ K₂ := fun T ↦ by
    have hstage : ∀ t : ℕ, ∫ ω, policyStageCost φ lam t ω ∂μ = maoiiSeq N p r t := fun t ↦ by
      rw [integral_policyStageCost_eq μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁ φ lam t]
      simp only [φ, ageIndex_neverTransmitPolicy, neverTransmitPolicy_act, Bool.false_eq_true,
        ↓reduceIte, integral_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [hstage]
    rw [show (∑ t ∈ Finset.range T, maoiiSeq N p r t) - (T : ℝ) * θ =
      ∑ t ∈ Finset.range T, (maoiiSeq N p r (0 + t) - θ) by
        simp only [zero_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hbound 0 T)
  exact ⟨⟨K₂, hK₂, hfin⟩, cesaro_tendsto_of_sum_sub_le hfin⟩

private noncomputable def poissonTail (c : ℕ → ℝ) (bar ρ : ℝ) (j : ℕ) : ℝ :=
  ∑' m : ℕ, (1 - ρ) ^ m * (c (j + m) - bar)

private noncomputable def poissonBack (act : ℕ → Bool) (c : ℕ → ℝ) (bar ρ : ℝ)
    (base : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => base j
  | d + 1, j => (c j - bar) + (if act j then 1 - ρ else 1) * poissonBack act c bar ρ base d (j + 1)

private noncomputable def evenPoissonH (act : ℕ → Bool) (c : ℕ → ℝ) (bar ρ : ℝ) (K j : ℕ) : ℝ :=
  if j < K then poissonBack act c bar ρ (poissonTail c bar ρ) (K - j) j else poissonTail c bar ρ j

private lemma summable_poissonTail {c : ℕ → ℝ} {bar ρ B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hc : ∀ i, |c i - bar| ≤ B) (j : ℕ) :
    Summable (fun m : ℕ ↦ (1 - ρ) ^ m * (c (j + m) - bar)) := by
  have h1ρ : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ((summable_geometric_of_abs_lt_one h1ρ).mul_left B).of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hρ₁.le), mul_comm B]
  exact mul_le_mul_of_nonneg_left (hc (j + m)) (pow_nonneg (sub_nonneg.mpr hρ₁.le) m)

private lemma poissonTail_step {c : ℕ → ℝ} {bar ρ B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hc : ∀ i, |c i - bar| ≤ B) (j : ℕ) :
    poissonTail c bar ρ j = (c j - bar) + (1 - ρ) * poissonTail c bar ρ (j + 1) := by
  have hs := summable_poissonTail hρ₀ hρ₁ hc j
  rw [poissonTail, tsum_eq_sum_add_tail hs 1, Finset.sum_range_one]
  simp only [Nat.add_zero, pow_zero, one_mul]; congr 1
  rw [poissonTail, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [show j + (m + 1) = j + 1 + m by omega, pow_succ']; ring

private lemma evenPoissonH_step {act : ℕ → Bool} {c : ℕ → ℝ} {bar ρ B : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (hc : ∀ i, |c i - bar| ≤ B) (K : ℕ) (hact_tail : ∀ j, K ≤ j → act j = true)
    (j : ℕ) : evenPoissonH act c bar ρ K j =
      (c j - bar) + (if act j then 1 - ρ else 1) * evenPoissonH act c bar ρ K (j + 1) := by
  by_cases hj : j < K
  · rw [evenPoissonH, ite_eq_left hj]
    obtain ⟨d, hd⟩ : ∃ d, K - j = d + 1 := ⟨K - j - 1, by omega⟩
    rw [hd, poissonBack, evenPoissonH]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj1 | hj1
    · rw [ite_eq_left hj1, show K - (j + 1) = d by omega]
    · rw [ite_eq_right (by omega : ¬(j + 1 < K)), show d = 0 by omega, poissonBack]
  · have hjK : K ≤ j := Nat.le_of_not_gt hj
    rw [evenPoissonH, ite_eq_right hj, evenPoissonH, ite_eq_right (by omega : ¬(j + 1 < K)),
      hact_tail j hjK]; simp only [↓reduceIte]; exact poissonTail_step hρ₀ hρ₁ hc j

/-- Cesàro convergence and bounded cumulative deviation of `evenThresholdCausalPolicy 2 k` in the
two-state oscillating regime toward `avgMaoiiCase2Even p r ρ k + lam * avgActiveCase2Even ρ k`. -/
theorem evenThresholdCausalPolicy_avgCost_tendsto (μ₀ : Measure (Fin 2))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (lam : ℝ) (k : ℕ) :
    let μ := jointMeasure 2 μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
    let φ := evenThresholdCausalPolicy 2 k
    let θ := avgMaoiiCase2Even p r ρ k + lam * avgActiveCase2Even ρ k
    let avg : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ
    (∃ K ≥ 0, ∀ T : ℕ,
      |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) - (T : ℝ) * θ| ≤ K) ∧
    Tendsto avg atTop (𝓝 θ) ∧ Filter.limsup avg atTop = θ ∧ Filter.liminf avg atTop = θ := by
  intro μ φ θ avg
  let act : ℕ → Bool := fun m ↦ decide (2 * k ≤ m ∨ m % 2 = 1)
  let c : ℕ → ℝ := fun j ↦ maoiiSeq 2 p r j + if act j then lam else 0
  let π : ℕ → ℝ := stationaryDistCase2Even ρ k
  have hπ_nn := stationaryDistCase2Even_nonneg hρ₀.le hρ₁.le k
  have hπ_sum := summable_stationaryDistCase2Even hρ₀ hρ₁ k
  let B := 1 / r + |lam| + |θ|
  have hB : 0 ≤ B := by positivity
  have hc_bound : ∀ i, |c i - θ| ≤ B := fun i ↦ (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (by
      rw [abs_of_nonneg (maoiiSeq_nonneg 2 hp hr.le hpr i)]
      exact (maoiiSeq_lt_inv_r 2 le_rfl hp hr hr1 hpr i).le) (by split_ifs <;> simp))) le_rfl)
  let H : ℕ → ℝ := evenPoissonH act c θ ρ (2 * k)
  have hH_step : ∀ j, H j = (c j - θ) + (if act j then 1 - ρ else 1) * H (j + 1) :=
    evenPoissonH_step hρ₀ hρ₁ hc_bound (2 * k) fun j hj ↦ by simp [act, hj]
  let Hmax := (∑ i ∈ Finset.range (2 * k), |H i|) + B / ρ
  have hH_bound : ∀ j, |H j| ≤ Hmax := fun j ↦ by
    by_cases hj : j < 2 * k
    · exact (Finset.single_le_sum (fun i _ ↦ abs_nonneg (H i)) (Finset.mem_range.mpr hj)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hs := summable_poissonTail hρ₀ hρ₁ hc_bound j
      have h1ρ : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hbd_m : ∀ m : ℕ, |(1 - ρ) ^ m * (c (j + m) - θ)| ≤ (1 - ρ) ^ m * B := fun m ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hρ₁.le) m)]
        exact mul_le_mul_of_nonneg_left (hc_bound _) (pow_nonneg (sub_nonneg.mpr hρ₁.le) m)
      have hs_abs : Summable (fun m : ℕ ↦ |(1 - ρ) ^ m * (c (j + m) - θ)|) :=
        ((summable_geometric_of_abs_lt_one h1ρ).mul_right B).of_norm_bounded fun m ↦ by
          simpa [Real.norm_eq_abs] using hbd_m m
      have hgeom : (∑' m : ℕ, (1 - ρ) ^ m * B) = B / ρ := by
        rw [tsum_mul_right, (hasSum_geometric_of_lt_one (sub_nonneg.mpr hρ₁.le)
          (sub_lt_self 1 hρ₀)).tsum_eq, show (1 : ℝ) - (1 - ρ) = ρ by ring, div_eq_mul_inv,
          mul_comm]
      have htail_abs : |poissonTail c θ ρ j| ≤ B / ρ :=
        ((abs_tsum_le_tsum_abs hs hs_abs).trans
          (tsum_le_of_le hs_abs
            ((summable_geometric_of_abs_lt_one h1ρ).mul_right B) hbd_m)).trans_eq hgeom
      rw [show H j = poissonTail c θ ρ j by simp [H, evenPoissonH, hj]]
      exact htail_abs.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hπ_succ : ∀ m, π (m + 1) = π m * (if act m then 1 - ρ else 1) := fun m ↦ by
    dsimp only [π]; rw [← stationaryDistCase2Even_balance hρ₀ hρ₁ k (m + 1),
      tsum_mul_dtmcStepProb_succ]
  have hhas_zero : HasSum (fun m ↦ π m * (c m - θ)) 0 := by
    have hs_a := summable_mul_bounded hπ_nn hπ_sum (B := 1 / r) fun i ↦ by
      rw [abs_of_nonneg (maoiiSeq_nonneg 2 hp hr.le hpr i)]
      exact (maoiiSeq_lt_inv_r 2 le_rfl hp hr hr1 hpr i).le
    have hs_l := summable_mul_bounded hπ_nn hπ_sum (w := fun i ↦ if act i then lam else 0)
      (B := |lam|) fun i ↦ by split_ifs <;> simp
    have hs_θ := hπ_sum.mul_right θ
    have hfun : (fun m ↦ π m * (c m - θ)) = fun m ↦ (π m * maoiiSeq 2 p r m +
        π m * (if act m then lam else 0)) - π m * θ := funext fun m ↦ by dsimp [c]; ring
    have hlam_eq : (∑' m, π m * (if act m then lam else 0)) = lam * avgActiveCase2Even ρ k := by
      rw [avgActiveCase2Even_def, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      dsimp only [act]; simp only [decide_eq_true_eq]; split_ifs <;> ring
    have hθ_eq : (∑' m, π m * θ) = θ := by
      rw [tsum_mul_right, tsum_stationaryDistCase2Even hρ₀ hρ₁ k, one_mul]
    have hsum_val : (∑' m, π m * (c m - θ)) = 0 := by
      rw [hfun, (hs_a.add hs_l).tsum_sub hs_θ, hs_a.tsum_add hs_l,
        show (∑' m, π m * maoiiSeq 2 p r m) = avgMaoiiCase2Even p r ρ k from
          (avgMaoiiCase2Even_def p r ρ k).symm,
        hlam_eq, hθ_eq]
      dsimp only [θ]; ring
    have hsum_fun : Summable (fun m ↦ π m * (c m - θ)) := by
      rw [hfun]; exact (hs_a.add hs_l).sub hs_θ
    exact hsum_val ▸ hsum_fun.hasSum
  have hπ_tend : Tendsto π atTop (𝓝 0) := by
    have h1ρ : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have ht0 : Tendsto (fun M : ℕ ↦ (1 - ρ) ^ M * ρ / (2 - (1 - ρ) ^ k)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1ρ).mul_const ρ).div_const
        (2 - (1 - ρ) ^ k)
    refine (ht0.comp (tendsto_sub_atTop_nat k)).congr' ?_
    filter_upwards [eventually_ge_atTop (2 * k)] with M hM
    dsimp only [π]; rw [stationaryDistCase2Even_apply, ite_eq_right (by omega), Function.comp_apply]
  have hprod_tend : Tendsto (fun M : ℕ ↦ π M * H M) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M ↦ ?_) (by simpa using hπ_tend.mul_const Hmax)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ_nn M)]
    exact mul_le_mul_of_nonneg_left (hH_bound M) (hπ_nn M)
  have htel_eq : ∀ M : ℕ, (∑ m ∈ Finset.range M, π m * (c m - θ)) = π 0 * H 0 - π M * H M :=
    fun M ↦ by
      have hst : ∀ m, π m * (c m - θ) = π m * H m - π (m + 1) * H (m + 1) := fun m ↦ by
        rw [hH_step m, hπ_succ m]; ring
      simp_rw [hst]
      have h := Finset.sum_range_sub (fun m ↦ π m * H m) M
      rw [Finset.sum_sub_distrib] at h ⊢; linarith
  have hlim_rhs : Tendsto (fun M : ℕ ↦ π 0 * H 0 - π M * H M) atTop (𝓝 (π 0 * H 0)) := by
    simpa using tendsto_const_nhds.sub hprod_tend
  have hlim_lhs : Tendsto (fun M : ℕ ↦ π 0 * H 0 - π M * H M) atTop (𝓝 0) :=
    hhas_zero.tendsto_sum_nat.congr fun M ↦ htel_eq M
  have hπ0_pos : 0 < π 0 := by
    have hden := two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k
    dsimp only [π]; rw [stationaryDistCase2Even_apply]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, lt_self_iff_false, ↓reduceIte, pow_zero, Nat.sub_zero]; positivity
    | succ k => simp only [Nat.mul_pos, Nat.ofNat_pos, Nat.succ_pos, ↓reduceIte, Nat.zero_div,
        pow_zero, one_mul]; positivity
  have hH0 : H 0 = 0 :=
    (mul_eq_zero.mp (tendsto_nhds_unique hlim_rhs hlim_lhs)).resolve_left hπ0_pos.ne'
  have hinterval : ∀ T : ℕ, |(∑ t ∈ Finset.range T, (∫ ω, maoiiSeq 2 p r (ageIndex φ t ω) ∂μ +
      ∫ ω, (if φ.act (t + 1) (obsHistory φ (fun s ↦ sourceState 2 s ω)
        (fun s ↦ channelGood 2 s ω) (t + 1)) then lam else 0) ∂μ)) -
      (T : ℝ) * θ| ≤ Hmax - (-Hmax) := fun T ↦ by
    have hb := interval_markov_potential_bound μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
      (maoiiSeq 2 p r) H (-Hmax) Hmax lam θ (fun j ↦ abs_le.mp (hH_bound j)) φ 0 T
      fun t _ _ ω ↦ by
        have hact_eq : φ.act (t + 1) (obsHistory φ (fun s ↦ sourceState 2 s ω)
            (fun s ↦ channelGood 2 s ω) (t + 1)) = act (ageIndex φ t ω) := by
          dsimp only [φ]; rw [evenThresholdCausalPolicy_def]
          exact policyOfActive_act_obsHistory act t ω
        have heq := hH_step (ageIndex φ t ω)
        rw [hact_eq]
        cases hact : act (ageIndex φ t ω)
        · simp only [hact, Bool.false_eq_true, ↓reduceIte, one_mul] at heq
          dsimp only [c] at heq; simp only [hact, Bool.false_eq_true, ↓reduceIte, add_zero] at heq ⊢
          linarith
        · simp only [hact, ↓reduceIte] at heq ⊢
          dsimp only [c] at heq; simp only [hact, ↓reduceIte] at heq; rw [hH0]; linarith [heq]
    simpa only [Nat.Ico_zero_eq_range, Nat.sub_zero] using hb
  have hres := stageCost_cesaro_of_shifted_bound μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le φ lam θ
    (Hmax - (-Hmax)) hinterval
  exact ⟨⟨(Hmax - (-Hmax)) + |lam|, by linarith [show 0 ≤ Hmax by positivity, abs_nonneg lam],
    hres.1⟩, hres.2⟩

end SteadyStateConvergence

end Papers.arxiv_2210_09681

end
