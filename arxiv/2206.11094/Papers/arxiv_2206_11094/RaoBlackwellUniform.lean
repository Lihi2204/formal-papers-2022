module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rao-Blackwellization of the Uniform Moment Estimator via Dyadic Mixtures

Formalization of the one-sided uniform dyadic mixture representation (`\label{rem:unif}`), the
product-topology continuity on coin sequences (`\label{rem:cont}`(b)), and Rao-Blackwellization of
the moment estimator for $\mathrm{unif}(0, \theta)$ (`\label{prop:RBunif}`, `\label{eq:MSEtilde}`,
`\label{eq:sprung}`, Section 5.3 and Appendix) from Ludwig Baringhaus and Rudolf Grübel,
*Discrete mixture representations of parametric distribution families: geometry and statistics*,
`arXiv:2206.11094v1` (`BaringhausGruebelEJSfinal.tex`, lines 404–414,
576–585, 1055–1126, and 1726–1820).

## Main declarations

* **Binary expansion on `[0, 1)`**: `binDigit`, `binPartialSum`, `binPartialSum_zero`,
  `binPartialSum_succ`, `hasSum_binDigit`, `tendsto_binPartialSum`, `binDigit_eventually_zero_iff`.
* **Dyadic rationals and one-sided uniform mixtures**: `unitDyadicRationals`, `dyadicStep`,
  `dyadicStep_five_eighths`, `oneSidedUnifWeight`, `uniformMeasure_zero_eq_sum_binary`,
  `uniformMeasure_zero_eq_sum_dyadic`, `uniformMeasure_zero_three_fourths`.
* **Enlarged space and Rao-Blackwellized estimator**: `enlargedUnifMeasure`,
  `enlargedUnifMeasure_singleton_prod`, `isProbabilityMeasure_enlargedUnifMeasure`,
  `enlargedUnifMeasure_map_snd`, `rbUnifEstimator`, `cond_momentEstimator_eq`,
  `rbUnifEstimator_unbiased`.
* **Variance, scaling, and regularity**: `rbUnifVariance`, `mse_rbUnifEstimator_eq`,
  `variance_rbUnifEstimator_eq`, `variance_unconditioned_unif`, `rbUnifVariance_half`,
  `rbUnifVariance_two_pow_neg`, `variance_rbUnifEstimator_two_pow_neg`,
  `continuousAt_rbUnifVariance_of_not_dyadic`, `continuousWithinAt_rbUnifVariance_Ici`,
  `tendsto_rbUnifVariance_nhdsLT_dyadic`.
* **Coin-sequence weight continuity**: `binarySeqVal`, `binaryWeightMap`,
  `continuousOn_binaryWeightMap_pi`, `continuous_binaryWeightMap_pi`.

## Source correspondence

From `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
* `\label{rem:unif}` / `\label{eq:unif_onesided}` (lines 404–414, repaired):
  `binDigit`, `binPartialSum`, `hasSum_binDigit`, `binDigit_eventually_zero_iff`,
  `uniformMeasure_zero_eq_sum_binary`.
* Section 5.3 construction and $\theta = 3/4$ example (lines 1055–1089):
  `unitDyadicRationals`, `dyadicStep`, `oneSidedUnifWeight`, `uniformMeasure_zero_eq_sum_dyadic`,
  `uniformMeasure_zero_three_fourths`, `enlargedUnifMeasure`, `rbUnifEstimator`,
  `cond_momentEstimator_eq`, `rbUnifEstimator_unbiased`.
* `\label{prop:RBunif}`(a) / `\label{eq:MSEtilde}` (lines 1091–1098, 1726–1753) and scaling
  remarks (lines 1118–1125): `rbUnifVariance`, `mse_rbUnifEstimator_eq`,
  `variance_rbUnifEstimator_eq`, `variance_unconditioned_unif`, `rbUnifVariance_half`,
  `rbUnifVariance_two_pow_neg`, `variance_rbUnifEstimator_two_pow_neg`.
* `\label{prop:RBunif}`(b) / `\label{eq:sprung}` (lines 1099–1105, 1755–1820):
  `continuousAt_rbUnifVariance_of_not_dyadic`, `continuousWithinAt_rbUnifVariance_Ici`,
  `tendsto_rbUnifVariance_nhdsLT_dyadic`.
* `\label{rem:cont}`(b) (lines 576–585): `binarySeqVal`, `binaryWeightMap`,
  `continuousOn_binaryWeightMap_pi`, `continuous_binaryWeightMap_pi`.

## Formalization notes

Two typographical discrepancies in `arXiv:2206.11094v1` are repaired here:
1. In `\label{rem:unif}`, equation `\label{eq:unif_onesided}` (line 411) writes the mixing
   weights as `2^{j_k}` instead of `2^{-j_k} / \theta` (the latter is the probability weight
   used in Section 5.3, line 1064). Formalized with the normalized weights in
   `uniformMeasure_zero_eq_sum_binary`.
2. In Section 5.3 (line 1062), `d(t)` is written as `2^{-K(t)}` instead of `2^{-j_{K(t)}(t)}`
   (i.e. `2^{-L}` for `t = q * 2^{-L}` with `q` odd), which is the step length used in the proof
   of `\label{prop:RBunif}`(b) (line 1787). The witness `dyadicStep_five_eighths`
   verifies that `t = 5 / 8 = 2^{-1} + 2^{-3}` has `2` nonzero binary digits (`{0, 2}`) while
   `dyadicStep (5 / 8) = 1 / 8 ≠ 2^{-2}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_11094

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Binary expansion on `[0, 1)` and dyadic rationals -/

/-- The `n`-th binary digit (0-indexed, corresponding to weight `2 ^ (-(n + 1 : ℤ))`) of `θ ∈ ℝ`
under the terminating expansion convention (infinitely many zeros). -/
def binDigit (θ : ℝ) (n : ℕ) : ℕ :=
  ⌊θ * (2 : ℝ) ^ (n + 1)⌋₊ % 2

/-- Unfolding lemma for `binDigit`. -/
theorem binDigit_def (θ : ℝ) (n : ℕ) :
    binDigit θ n = ⌊θ * (2 : ℝ) ^ (n + 1)⌋₊ % 2 :=
  rfl

/-- The `N`-th binary partial sum `⌊θ * 2 ^ N⌋₊ / 2 ^ N` of `θ ∈ ℝ`. -/
def binPartialSum (θ : ℝ) (N : ℕ) : ℝ :=
  (⌊θ * (2 : ℝ) ^ N⌋₊ : ℝ) / (2 : ℝ) ^ N

/-- Unfolding lemma for `binPartialSum`. -/
theorem binPartialSum_def (θ : ℝ) (N : ℕ) :
    binPartialSum θ N = (⌊θ * (2 : ℝ) ^ N⌋₊ : ℝ) / (2 : ℝ) ^ N :=
  rfl

/-- Every binary digit is strictly less than `2`. -/
lemma binDigit_lt_two (θ : ℝ) (n : ℕ) : binDigit θ n < 2 :=
  Nat.mod_lt _ (by decide)

/-- Every binary digit is either `0` or `1`. -/
lemma binDigit_eq_zero_or_one (θ : ℝ) (n : ℕ) : binDigit θ n = 0 ∨ binDigit θ n = 1 :=
  Nat.mod_two_eq_zero_or_one _

/-- For `θ < 1`, the `0`-th binary partial sum vanishes. -/
theorem binPartialSum_zero (θ : ℝ) (h1 : θ < 1) : binPartialSum θ 0 = 0 := by
  rw [binPartialSum_def, pow_zero, mul_one, div_one, Nat.floor_eq_zero.mpr h1, Nat.cast_zero]

/-- One-step recurrence for binary partial sums when `0 ≤ θ`. -/
theorem binPartialSum_succ (θ : ℝ) (h0 : 0 ≤ θ) (n : ℕ) :
    binPartialSum θ (n + 1) =
      binPartialSum θ n + (binDigit θ n : ℝ) / (2 : ℝ) ^ (n + 1) := by
  have hnonneg : 0 ≤ θ * (2 : ℝ) ^ n := by positivity
  set k := ⌊θ * (2 : ℝ) ^ n⌋₊
  set m := ⌊θ * (2 : ℝ) ^ (n + 1)⌋₊
  have hk_le : (k : ℝ) ≤ θ * (2 : ℝ) ^ n := Nat.floor_le hnonneg
  have hlt_k : θ * (2 : ℝ) ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_ge : 2 * k ≤ m := by
    refine Nat.le_floor ?_; push_cast; rw [pow_succ']; linarith
  have hm_lt : m < 2 * k + 2 := by
    refine Nat.floor_lt (by positivity) |>.mpr ?_; push_cast; rw [pow_succ']; linarith
  have hm_eq : m = 2 * k + binDigit θ n := by rw [binDigit_def]; omega
  rw [binPartialSum_def, binPartialSum_def]
  change (m : ℝ) / (2 : ℝ) ^ (n + 1) =
    (k : ℝ) / (2 : ℝ) ^ n + (binDigit θ n : ℝ) / (2 : ℝ) ^ (n + 1)
  have hm_real : (m : ℝ) = 2 * (k : ℝ) + (binDigit θ n : ℝ) := by exact_mod_cast hm_eq
  rw [hm_real, pow_succ']
  field_simp

/-- Binary partial sums are nondecreasing for `0 ≤ θ`. -/
lemma binPartialSum_mono {θ : ℝ} (h0 : 0 ≤ θ) : Monotone (binPartialSum θ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [binPartialSum_succ θ h0 n]
  exact le_add_of_nonneg_right (by positivity)

/-- Every binary partial sum is nonnegative. -/
lemma binPartialSum_nonneg (θ : ℝ) (N : ℕ) : 0 ≤ binPartialSum θ N := by
  rw [binPartialSum_def]; positivity

/-- For `0 ≤ θ`, every binary partial sum is at most `θ`. -/
lemma binPartialSum_le {θ : ℝ} (h0 : 0 ≤ θ) (N : ℕ) : binPartialSum θ N ≤ θ := by
  rw [binPartialSum_def, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

/-- Upper bound `θ < binPartialSum θ N + (1 / 2) ^ N`. -/
private lemma lt_binPartialSum_add_inv_pow (θ : ℝ) (N : ℕ) :
    θ < binPartialSum θ N + (1 / 2 : ℝ) ^ N := by
  rw [binPartialSum_def, one_div, inv_pow, ← one_div, ← add_div, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

/-- The `N`-th binary partial sum equals the finite sum of the first `N` binary digit terms
when `0 ≤ θ < 1`. -/
lemma binPartialSum_eq_sum_binDigit {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (N : ℕ) :
    binPartialSum θ N = ∑ n ∈ Finset.range N, (binDigit θ n : ℝ) / (2 : ℝ) ^ (n + 1) := by
  induction N with
  | zero => simp [binPartialSum_zero θ h1]
  | succ n ih => rw [binPartialSum_succ θ h0 n, Finset.sum_range_succ, ih]

/-- For `0 ≤ θ`, the binary partial sums converge to `θ`. -/
theorem tendsto_binPartialSum (θ : ℝ) (h0 : 0 ≤ θ) :
    Tendsto (binPartialSum θ) atTop (𝓝 θ) := by
  have hlower : Tendsto (fun N : ℕ ↦ θ - (1 / 2 : ℝ) ^ N) atTop (𝓝 (θ - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds (fun N ↦ ?_)
    (binPartialSum_le h0)
  linarith [lt_binPartialSum_add_inv_pow θ N]

/-- For `0 ≤ θ < 1`, the binary digit series sums to `θ`. -/
theorem hasSum_binDigit (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    HasSum (fun n : ℕ ↦ (binDigit θ n : ℝ) / (2 : ℝ) ^ (n + 1)) θ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
  simp_rw [← binPartialSum_eq_sum_binDigit h0 h1]
  exact tendsto_binPartialSum θ h0

/-- Every positive natural number factors as an odd number times a power of `2`. -/
private lemma exists_odd_mul_pow_two {k : ℕ} (hk : 0 < k) :
    ∃ q r : ℕ, Odd q ∧ k = q * 2 ^ r := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
      · obtain ⟨q, r, hq, hr⟩ := ih (k / 2) (by omega) (by omega)
        refine ⟨q, r + 1, hq, ?_⟩
        rw [pow_succ, ← mul_assoc]; omega
      · exact ⟨k, 0, Nat.odd_iff.mpr hmod, by simp⟩

/-- Uniqueness of the reduced dyadic representation `q * 2 ^ (-L)` with `q` odd. -/
private lemma dyadic_rep_unique {q₁ L₁ q₂ L₂ : ℕ} (hq₁ : Odd q₁) (hq₂ : Odd q₂)
    (heq : (q₁ : ℝ) * (2 : ℝ) ^ (-(L₁ : ℤ)) = (q₂ : ℝ) * (2 : ℝ) ^ (-(L₂ : ℤ))) :
    q₁ = q₂ ∧ L₁ = L₂ := by
  have hle : ∀ {a b c d : ℕ}, Odd a → Odd b → c ≤ d →
      (a : ℝ) * (2 : ℝ) ^ (-(c : ℤ)) = (b : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) → a = b ∧ c = d := by
    intro a b c d _ hb hcd h
    have hmul : (a : ℝ) * (2 : ℝ) ^ (d - c : ℕ) = (b : ℝ) := by
      have h1 := congrArg (· * (2 : ℝ) ^ (d : ℤ)) h
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one,
        show -(c : ℤ) + (d : ℤ) = ((d - c : ℕ) : ℤ) by omega, zpow_natCast] at h1
      exact h1
    have hnat : a * 2 ^ (d - c) = b := by exact_mod_cast hmul
    have hdc : d - c = 0 := by
      by_contra hne
      have hdvd : 2 ∣ b := by rw [← hnat]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 hne) a
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd)) hb
    have hcd_eq : c = d := by omega
    subst hcd_eq; simp only [Nat.sub_self, pow_zero, mul_one] at hnat; exact ⟨hnat, rfl⟩
  rcases le_total L₁ L₂ with h | h
  · exact hle hq₁ hq₂ h heq
  · exact (hle hq₂ hq₁ h heq.symm).imp Eq.symm Eq.symm

/-- Expressing `k / 2 ^ N` (`0 < k < 2 ^ N`) in reduced dyadic form `q * 2 ^ (-L)`. -/
private lemma div_pow_two_exists_odd_zpow {k N : ℕ} (hk0 : 0 < k) (hkN : k < 2 ^ N) :
    ∃ q L : ℕ, Odd q ∧ 1 ≤ L ∧ (k : ℝ) / (2 : ℝ) ^ N = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) := by
  obtain ⟨q, r, hq, hkr⟩ := exists_odd_mul_pow_two hk0
  have hpow : 2 ^ r < 2 ^ N := calc
    2 ^ r ≤ q * 2 ^ r := Nat.le_mul_of_pos_left _ hq.pos
    _ = k := hkr.symm
    _ < 2 ^ N := hkN
  have hr_lt : r < N := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  refine ⟨q, N - r, hq, by omega, ?_⟩
  rw [hkr]; push_cast
  rw [div_eq_mul_inv, ← zpow_natCast (2 : ℝ) r, ← zpow_natCast (2 : ℝ) N, ← zpow_neg,
    show (N : ℤ) = (r : ℤ) + ((N - r : ℕ) : ℤ) by omega, neg_add,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]
  congr 1
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul]

/-- For `θ ∈ (0, 1)`, the terminating binary expansion has eventually zero digits if and only if
`θ = q * 2 ^ (-L)` for some odd `q : ℕ` and `L ≥ 1`. -/
theorem binDigit_eventually_zero_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ᶠ n in atTop, binDigit θ n = 0) ↔
      ∃ (q L : ℕ), Odd q ∧ 1 ≤ L ∧ θ = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    have hconst : ∀ m : ℕ, binPartialSum θ (m + N) = binPartialSum θ N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.succ_add, binPartialSum_succ θ hθ.1.le (m + N),
            hN (m + N) (Nat.le_add_left N m), Nat.cast_zero, zero_div, add_zero, ih]
    have htend : Tendsto (fun m : ℕ ↦ binPartialSum θ (m + N)) atTop (𝓝 θ) :=
      (tendsto_binPartialSum θ hθ.1.le).comp (tendsto_add_atTop_nat N)
    simp_rw [hconst] at htend
    have hθ_eq : binPartialSum θ N = θ := tendsto_const_nhds_iff.mp htend
    set k := ⌊θ * (2 : ℝ) ^ N⌋₊
    have hk_eq : (k : ℝ) / (2 : ℝ) ^ N = θ := by rw [← hθ_eq, binPartialSum_def]
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      rw [hk_zero, Nat.cast_zero, zero_div] at hk_eq
      linarith [hθ.1]
    have hk_lt : k < 2 ^ N := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_ofNat]
      have hmul_eq : (k : ℝ) = θ * (2 : ℝ) ^ N := by rw [← hk_eq]; field_simp
      rw [hmul_eq]
      nlinarith [hθ.2, pow_pos (by norm_num : (0 : ℝ) < 2) N]
    obtain ⟨q, L, hq, hL, hdiv⟩ := div_pow_two_exists_odd_zpow hk_pos hk_lt
    exact ⟨q, L, hq, hL, hk_eq.symm.trans hdiv⟩
  · rintro ⟨q, L, _, hL, hθ_eq⟩
    rw [eventually_atTop]
    refine ⟨L, fun n hn ↦ ?_⟩
    have hmul : θ * (2 : ℝ) ^ (n + 1) = ((q * 2 ^ (n + 1 - L) : ℕ) : ℝ) := by
      rw [hθ_eq, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -(L : ℤ) + ((n + 1 : ℕ) : ℤ) = ((n + 1 - L : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]; push_cast; ring
    have hpow_even : 2 ∣ q * 2 ^ (n + 1 - L) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) q
    rw [binDigit_def, hmul, Nat.floor_natCast]
    exact Nat.mod_eq_zero_of_dvd hpow_even

/-- The countable set `E = (0, 1) ∩ ℚ_bin` of binary rationals in `(0, 1)`. -/
def unitDyadicRationals : Set ℝ :=
  {t ∈ Set.Ioo (0 : ℝ) 1 | ∃ (q L : ℕ), Odd q ∧ 1 ≤ L ∧ t = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))}

/-- Unfolding lemma for membership in `unitDyadicRationals`. -/
theorem mem_unitDyadicRationals_iff {t : ℝ} :
    t ∈ unitDyadicRationals ↔
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ (q L : ℕ), Odd q ∧ 1 ≤ L ∧ t = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) :=
  Iff.rfl

/-- `unitDyadicRationals` is countable. -/
instance instCountableUnitDyadicRationals : Countable unitDyadicRationals := by
  have hsub : unitDyadicRationals ⊆
      Set.range (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (2 : ℝ) ^ (-(p.2 : ℤ))) := by
    rintro t ⟨_, q, L, _, _, rfl⟩
    exact ⟨(q, L), rfl⟩
  exact (Set.countable_range _).mono hsub |>.to_subtype

/-- The step size `d(t) = 2 ^ (-L)` of a dyadic rational `t = q * 2 ^ (-L) ∈ unitDyadicRationals`
with `q` odd (`0` outside `unitDyadicRationals`). -/
def dyadicStep (t : ℝ) : ℝ := by
  classical
  exact if h : t ∈ unitDyadicRationals then (2 : ℝ) ^ (-(h.2.choose_spec.choose : ℤ)) else 0

/-- Evaluation of `dyadicStep` on an explicit reduced representation `t = q * 2 ^ (-L)`. -/
theorem dyadicStep_eq_zpow {t : ℝ} {q L : ℕ} (ht : t ∈ unitDyadicRationals)
    (hq : Odd q) (heq : t = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) :
    dyadicStep t = (2 : ℝ) ^ (-(L : ℤ)) := by
  classical
  rw [dyadicStep]
  split_ifs
  have hspec := ht.2.choose_spec.choose_spec
  obtain ⟨_, hL_eq⟩ := dyadic_rep_unique hspec.1 hq (hspec.2.2.symm.trans heq)
  rw [hL_eq]

/-- `dyadicStep t` is strictly positive for `t ∈ unitDyadicRationals`. -/
lemma dyadicStep_pos {t : ℝ} (ht : t ∈ unitDyadicRationals) : 0 < dyadicStep t := by
  classical
  rw [dyadicStep]; split_ifs; positivity

/-- For `t ∈ unitDyadicRationals`, `dyadicStep t ≤ t`. -/
lemma dyadicStep_le_self {t : ℝ} (ht : t ∈ unitDyadicRationals) : dyadicStep t ≤ t := by
  obtain ⟨q, L, hq, _, hteq⟩ := ht.2
  rw [dyadicStep_eq_zpow ht hq hteq, hteq]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq.pos)

/-- For `0 ≤ θ < 1` and `binDigit θ n = 1`, `binPartialSum θ (n + 1) ∈ unitDyadicRationals`. -/
lemma binPartialSum_mem_unitDyadicRationals {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {n : ℕ}
    (hd : binDigit θ n = 1) :
    binPartialSum θ (n + 1) ∈ unitDyadicRationals := by
  let k := ⌊θ * (2 : ℝ) ^ (n + 1)⌋₊
  have hk_odd : Odd k := Nat.odd_iff.mpr hd
  have hk_pos : 0 < k := hk_odd.pos
  have hps_pos : 0 < binPartialSum θ (n + 1) := by rw [binPartialSum_def]; positivity
  refine ⟨⟨hps_pos, (binPartialSum_le h0 (n + 1)).trans_lt h1⟩,
    k, n + 1, hk_odd, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
  rw [binPartialSum_def, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]; rfl

/-- For `0 ≤ θ < 1` and `binDigit θ n = 1`, `dyadicStep (binPartialSum θ (n + 1))` equals
`2 ^ (-(n + 1 : ℤ))`. -/
lemma dyadicStep_binPartialSum {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {n : ℕ}
    (hd : binDigit θ n = 1) :
    dyadicStep (binPartialSum θ (n + 1)) = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  refine dyadicStep_eq_zpow (binPartialSum_mem_unitDyadicRationals h0 h1 hd)
    (Nat.odd_iff.mpr hd) ?_
  rw [binPartialSum_def, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]

/-- Witness for the step-size discrepancy: `5 / 8 = 2⁻¹ + 2⁻³` lies in `unitDyadicRationals`
and has `2` nonzero binary digits (`{0, 2}`), yet `dyadicStep (5 / 8) = 1 / 8 ≠ 2 ^ (-2 : ℤ)`. -/
theorem dyadicStep_five_eighths :
    (5 / 8 : ℝ) ∈ unitDyadicRationals ∧
      dyadicStep (5 / 8) = 1 / 8 ∧
      dyadicStep (5 / 8) ≠ (2 : ℝ) ^ (-(2 : ℤ)) ∧
      {n : ℕ | binDigit (5 / 8) n = 1} = {0, 2} := by
  have hmem : (5 / 8 : ℝ) ∈ unitDyadicRationals :=
    ⟨⟨by norm_num, by norm_num⟩, 5, 3, by decide, by decide, by norm_num⟩
  have hstep : dyadicStep (5 / 8) = 1 / 8 := by
    rw [dyadicStep_eq_zpow (q := 5) (L := 3) hmem (by decide) (by norm_num)]
    norm_num
  have hne : dyadicStep (5 / 8) ≠ (2 : ℝ) ^ (-(2 : ℤ)) := by rw [hstep]; norm_num
  have hdig : {n : ℕ | binDigit (5 / 8) n = 1} = {0, 2} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases n with _ | _ | _ | n
    · have hf : ⌊(5 / 8 : ℝ) * 2⌋₊ = 1 :=
        Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
      rw [binDigit_def, pow_one, hf]; simp
    · have hf : ⌊(5 / 8 : ℝ) * (2 : ℝ) ^ 2⌋₊ = 2 :=
        Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
      rw [binDigit_def, hf]; norm_num
    · have hf : ⌊(5 / 8 : ℝ) * (2 : ℝ) ^ 3⌋₊ = 5 :=
        Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
      rw [binDigit_def, hf]; simp
    · have hmul : (5 / 8 : ℝ) * (2 : ℝ) ^ (n + 3 + 1) = ((5 * 2 ^ (n + 1) : ℕ) : ℝ) := by
        push_cast; ring
      have hdiv : 2 ∣ 5 * 2 ^ (n + 1) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 5
      rw [binDigit_def, hmul, Nat.floor_natCast, Nat.mod_eq_zero_of_dvd hdiv]; simp
  exact ⟨hmem, hstep, hne, hdig⟩

/-! ### 2. One-sided uniform mixture representations and enlarged space -/

/-- Mixing weight `w_θ(t)` in the dyadic mixture representation of `uniformMeasure 0 θ`:
equals `dyadicStep t / θ` when `t ∈ unitDyadicRationals` satisfies `t ≤ θ < t + dyadicStep t`,
and `0` otherwise. -/
def oneSidedUnifWeight (θ t : ℝ) : ℝ := by
  classical
  exact if t ∈ unitDyadicRationals ∧ t ≤ θ ∧ θ < t + dyadicStep t then
    dyadicStep t / θ
  else 0

/-- Unfolding lemma for `oneSidedUnifWeight`. -/
theorem oneSidedUnifWeight_def (θ t : ℝ) :
    oneSidedUnifWeight θ t =
      (by classical
        exact if t ∈ unitDyadicRationals ∧ t ≤ θ ∧ θ < t + dyadicStep t then
          dyadicStep t / θ
        else 0) :=
  rfl

/-- `oneSidedUnifWeight θ t` is everywhere nonnegative. -/
lemma oneSidedUnifWeight_nonneg (θ t : ℝ) : 0 ≤ oneSidedUnifWeight θ t := by
  classical
  rw [oneSidedUnifWeight_def]
  split_ifs with h
  · have ht_pos : 0 < θ := lt_of_lt_of_le h.1.1.1 h.2.1
    have hd_pos : 0 < dyadicStep t := dyadicStep_pos h.1
    positivity
  · exact le_rfl

/-- Equivalence between `t ≤ θ < t + 2 ^ (-L)` and `⌊θ * 2 ^ L⌋₊ = q` for `t = q * 2 ^ (-L)`
when `0 ≤ θ`. -/
private lemma floor_mul_pow_eq_iff {θ t : ℝ} {q L : ℕ} (h0 : 0 ≤ θ)
    (heq : t = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) :
    (t ≤ θ ∧ θ < t + (2 : ℝ) ^ (-(L : ℤ))) ↔ ⌊θ * (2 : ℝ) ^ L⌋₊ = q := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hinv : (2 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ) ^ L)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [heq, hinv, show (q : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ =
    ((q : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ by ring, mul_inv_le_iff₀ h2pos,
    lt_mul_inv_iff₀ h2pos, Nat.floor_eq_iff (by positivity)]

/-- Characterization of active dyadic rationals in the binary expansion of `θ ∈ (0, 1)`. -/
private lemma mem_dyadic_support_iff_exists_binDigit {θ t : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (t ∈ unitDyadicRationals ∧ t ≤ θ ∧ θ < t + dyadicStep t) ↔
      ∃ n : ℕ, binDigit θ n = 1 ∧ binPartialSum θ (n + 1) = t := by
  constructor
  · rintro ⟨ht, hle, hlt⟩
    obtain ⟨q, L, hq, hL, hteq⟩ := ht.2
    rw [dyadicStep_eq_zpow ht hq hteq] at hlt
    have hfl : ⌊θ * (2 : ℝ) ^ L⌋₊ = q := (floor_mul_pow_eq_iff hθ.1.le hteq).mp ⟨hle, hlt⟩
    refine ⟨L - 1, ?_, ?_⟩
    · have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
      rw [binDigit_def, hL1, hfl, Nat.odd_iff.mp hq]
    · have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
      rw [binPartialSum_def, hL1, hfl, hteq, zpow_neg, zpow_natCast, div_eq_mul_inv]
  · rintro ⟨n, hd, rfl⟩
    refine ⟨binPartialSum_mem_unitDyadicRationals hθ.1.le hθ.2 hd,
      binPartialSum_le hθ.1.le (n + 1), ?_⟩
    rw [dyadicStep_binPartialSum hθ.1.le hθ.2 hd, zpow_neg, zpow_natCast]
    simpa [one_div, inv_pow] using lt_binPartialSum_add_inv_pow θ (n + 1)

/-- Injectivity of `n ↦ binPartialSum θ (n + 1)` on indices where `binDigit θ n = 1`. -/
private lemma binPartialSum_succ_injOn {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {n₁ n₂ : ℕ}
    (hd₁ : binDigit θ n₁ = 1) (hd₂ : binDigit θ n₂ = 1)
    (heq : binPartialSum θ (n₁ + 1) = binPartialSum θ (n₂ + 1)) :
    n₁ = n₂ := by
  have hstep : dyadicStep (binPartialSum θ (n₁ + 1)) =
      dyadicStep (binPartialSum θ (n₂ + 1)) := congrArg dyadicStep heq
  rw [dyadicStep_binPartialSum h0 h1 hd₁, dyadicStep_binPartialSum h0 h1 hd₂] at hstep
  have hinv : ((2 : ℝ) ^ (n₁ + 1))⁻¹ = ((2 : ℝ) ^ (n₂ + 1))⁻¹ := by
    simpa [zpow_neg, zpow_natCast] using hstep
  have hpow : (2 : ℝ) ^ (n₁ + 1) = (2 : ℝ) ^ (n₂ + 1) := inv_injective hinv
  have hinj : n₁ + 1 = n₂ + 1 :=
    (StrictMono.injective (fun a b hab ↦ pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hab)) hpow
  omega

/-- When `binDigit θ n = 1` for `θ ∈ (0, 1)`, subtracting `dyadicStep` recovers the previous
partial sum. -/
private lemma binPartialSum_sub_dyadicStep {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {n : ℕ}
    (hd : binDigit θ n = 1) :
    binPartialSum θ (n + 1) - dyadicStep (binPartialSum θ (n + 1)) = binPartialSum θ n := by
  rw [dyadicStep_binPartialSum h0 h1 hd, binPartialSum_succ θ h0 n, hd, Nat.cast_one,
    zpow_neg, zpow_natCast, one_div]
  ring

/-- Evaluation of `oneSidedUnifWeight` at `binPartialSum θ (n + 1)` when `binDigit θ n = 1`. -/
private lemma oneSidedUnifWeight_binPartialSum {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hd : binDigit θ n = 1) :
    oneSidedUnifWeight θ (binPartialSum θ (n + 1)) = 1 / (2 : ℝ) ^ (n + 1) / θ := by
  classical
  have hmem : binPartialSum θ (n + 1) ∈ unitDyadicRationals ∧
      binPartialSum θ (n + 1) ≤ θ ∧
      θ < binPartialSum θ (n + 1) + dyadicStep (binPartialSum θ (n + 1)) :=
    (mem_dyadic_support_iff_exists_binDigit hθ).mpr ⟨n, hd, rfl⟩
  rw [oneSidedUnifWeight_def]
  split_ifs
  rw [dyadicStep_binPartialSum hθ.1.le hθ.2 hd, zpow_neg, zpow_natCast, one_div]

/-- Repaired binary-expansion mixture representation of `uniformMeasure 0 θ` for `θ ∈ (0, 1)`. -/
theorem uniformMeasure_zero_eq_sum_binary (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    uniformMeasure 0 θ =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal ((binDigit θ n : ℝ) / (2 : ℝ) ^ (n + 1) / θ) •
          uniformMeasure (binPartialSum θ n) (binPartialSum θ (n + 1)) := by
  let S : ℕ → Set ℝ := fun n ↦ Set.Ioc (binPartialSum θ n) (binPartialSum θ (n + 1))
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal ((binDigit θ n : ℝ) / (2 : ℝ) ^ (n + 1) / θ) •
          uniformMeasure (binPartialSum θ n) (binPartialSum θ (n + 1)) =
        (ENNReal.ofReal θ)⁻¹ • volume.restrict (S n) := by
    intro n
    rcases binDigit_eq_zero_or_one θ n with hd | hd
    · have hlen : binPartialSum θ (n + 1) = binPartialSum θ n := by
        rw [binPartialSum_succ θ hθ.1.le n, hd, Nat.cast_zero, zero_div, add_zero]
      have hSn : S n = ∅ := by simp only [S, hlen, Set.Ioc_self]
      rw [hd, Nat.cast_zero, zero_div, zero_div, ENNReal.ofReal_zero, zero_smul, hSn,
        Measure.restrict_empty, smul_zero]
    · have hlen : binPartialSum θ (n + 1) - binPartialSum θ n = 1 / (2 : ℝ) ^ (n + 1) := by
        rw [binPartialSum_succ θ hθ.1.le n, hd, Nat.cast_one]; ring
      have hdiv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) := by positivity
      rw [hd, Nat.cast_one, uniformMeasure_eq_smul, hlen]
      change ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1) / θ) •
          ((ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)))⁻¹ • volume.restrict (S n)) =
        (ENNReal.ofReal θ)⁻¹ • volume.restrict (S n)
      rw [smul_smul, div_eq_mul_inv, ENNReal.ofReal_mul hdiv_pos.le,
        ENNReal.ofReal_inv_of_pos hθ.1, mul_assoc, mul_comm (ENNReal.ofReal θ)⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hdiv_pos).ne' ENNReal.ofReal_ne_top,
        one_mul]
  simp_rw [hterm]
  have hmeas : ∀ n : ℕ, MeasurableSet (S n) := fun _ ↦ measurableSet_Ioc
  have hdisj : Pairwise fun m n ↦ Disjoint (S m) (S n) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · rw [Set.disjoint_left]
      intro x hxm hxn
      linarith [hxm.2, hxn.1, binPartialSum_mono hθ.1.le hlt]
    · rw [Set.disjoint_left]
      intro x hxm hxn
      linarith [hxm.1, hxn.2, binPartialSum_mono hθ.1.le hgt]
  have hsub1 : (⋃ n : ℕ, S n) ⊆ Set.Ioc 0 θ := by
    intro x hx
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    exact ⟨lt_of_le_of_lt (binPartialSum_nonneg θ n) hxn.1,
      hxn.2.trans (binPartialSum_le hθ.1.le (n + 1))⟩
  have hsub2 : Set.Ioo 0 θ ⊆ ⋃ n : ℕ, S n := by
    classical
    intro x hx
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_binPartialSum θ hθ.1.le).eventually (lt_mem_nhds hx.2))
    have hex : ∃ k : ℕ, x ≤ binPartialSum θ k := ⟨K, (hK K le_rfl).le⟩
    let m := Nat.find hex
    have hm_le : x ≤ binPartialSum θ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro hm0; rw [hm0, binPartialSum_zero θ hθ.2] at hm_le; linarith [hx.1]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    rw [hn] at hm_le
    have hlt_n : binPartialSum θ n < x := by
      by_contra hle; exact Nat.find_min hex (by omega : n < m) (not_lt.mp hle)
    exact Set.mem_iUnion.mpr ⟨n, hlt_n, hm_le⟩
  have hres : volume.restrict (⋃ n : ℕ, S n) = volume.restrict (Set.Ioc 0 θ) := by
    refine le_antisymm (Measure.restrict_mono hsub1 le_rfl) ?_
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := θ))]
    exact Measure.restrict_mono hsub2 le_rfl
  ext A hA
  rw [Measure.sum_apply _ hA, uniformMeasure_apply, sub_zero]
  simp_rw [_root_.smul_apply, smul_eq_mul, ENNReal.tsum_mul_left, Measure.restrict_apply hA,
    Set.inter_comm A (S _)]
  rw [← measure_iUnion (fun m n hmn ↦ (hdisj hmn).inter_left A |>.inter_right A)
    (fun n ↦ (hmeas n).inter hA), ← Set.iUnion_inter, Set.inter_comm _ A]
  have hresA := congrArg (fun μ : Measure ℝ ↦ μ A) hres
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA] at hresA
  rw [hresA]

/-- Helper: general reindexing of a sum over `unitDyadicRationals` supported on active dyadic
weights to a sum over `n : ℕ`. -/
private lemma tsum_dyadic_eq_tsum_nat {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {f : unitDyadicRationals → M} {g : ℕ → M}
    (hf_supp : ∀ t : unitDyadicRationals, f t ≠ 0 →
      t.1 ∈ unitDyadicRationals ∧ t.1 ≤ θ ∧ θ < t.1 + dyadicStep t.1)
    (hg_supp : ∀ n : ℕ, g n ≠ 0 → binDigit θ n = 1)
    (hfg : ∀ (n : ℕ) (hd : binDigit θ n = 1),
      f ⟨binPartialSum θ (n + 1), binPartialSum_mem_unitDyadicRationals hθ.1.le hθ.2 hd⟩ = g n) :
    ∑' t : unitDyadicRationals, f t = ∑' n : ℕ, g n := by
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun n ↦ ⟨binPartialSum θ (n.1 + 1),
      binPartialSum_mem_unitDyadicRationals hθ.1.le hθ.2 (hg_supp n.1 n.2)⟩) ?_ ?_ ?_
  · intro n₁ n₂ heq
    exact Subtype.ext (binPartialSum_succ_injOn hθ.1.le hθ.2
      (hg_supp n₁.1 n₁.2) (hg_supp n₂.1 n₂.2) (congrArg Subtype.val heq))
  · intro t ht
    obtain ⟨n, hd, htn⟩ := (mem_dyadic_support_iff_exists_binDigit hθ).mp (hf_supp t ht)
    have ht_eq : (⟨binPartialSum θ (n + 1),
        binPartialSum_mem_unitDyadicRationals hθ.1.le hθ.2 hd⟩ : unitDyadicRationals) = t :=
      Subtype.ext htn
    have hgn : g n ≠ 0 := by rw [← hfg n hd, ht_eq]; exact ht
    exact ⟨⟨n, hgn⟩, ht_eq⟩
  · intro n
    exact hfg n.1 (hg_supp n.1 n.2)

private lemma oneSidedUnifWeight_ne_zero_imp {θ t : ℝ} (hw : oneSidedUnifWeight θ t ≠ 0) :
    t ∈ unitDyadicRationals ∧ t ≤ θ ∧ θ < t + dyadicStep t := by
  classical
  by_contra hnot
  apply hw
  rw [oneSidedUnifWeight_def]
  split_ifs
  rfl

/-- Mixture representation of `uniformMeasure 0 θ` indexed by `unitDyadicRationals` for
`θ ∈ (0, 1)`. -/
theorem uniformMeasure_zero_eq_sum_dyadic (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    uniformMeasure 0 θ =
      Measure.sum fun t : unitDyadicRationals ↦
        ENNReal.ofReal (oneSidedUnifWeight θ t.1) •
          uniformMeasure (t.1 - dyadicStep t.1) t.1 := by
  rw [uniformMeasure_zero_eq_sum_binary θ hθ]
  ext A hA
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  simp_rw [_root_.smul_apply, smul_eq_mul]
  symm
  refine tsum_dyadic_eq_tsum_nat hθ
    (fun t ht ↦ oneSidedUnifWeight_ne_zero_imp (fun h0 ↦ ht (by simp [h0])))
    (fun n hn ↦ (binDigit_eq_zero_or_one θ n).resolve_left fun hd ↦ hn (by simp [hd])) ?_
  intro n hd
  dsimp only
  rw [oneSidedUnifWeight_binPartialSum hθ hd,
    binPartialSum_sub_dyadicStep hθ.1.le hθ.2 hd, hd, Nat.cast_one]

/-- Explicit mixture example for `θ = 3 / 4`:
`unif(0, 3/4) = (2/3) unif(0, 1/2) + (1/3) unif(1/2, 3/4)`. -/
theorem uniformMeasure_zero_three_fourths :
    uniformMeasure 0 (3 / 4) =
      ENNReal.ofReal (2 / 3) • uniformMeasure 0 (1 / 2) +
        ENNReal.ofReal (1 / 3) • uniformMeasure (1 / 2) (3 / 4) := by
  rw [uniformMeasure_zero_eq_sum_binary (3 / 4) ⟨by norm_num, by norm_num⟩]
  have hd0 : binDigit (3 / 4) 0 = 1 := by
    have hf : ⌊(3 / 4 : ℝ) * 2⌋₊ = 1 :=
      Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
    rw [binDigit_def, pow_one, hf]
  have hd1 : binDigit (3 / 4) 1 = 1 := by
    have hf : ⌊(3 / 4 : ℝ) * (2 : ℝ) ^ 2⌋₊ = 3 :=
      Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
    rw [binDigit_def, hf]
  have hdn : ∀ n ≥ 2, binDigit (3 / 4) n = 0 := by
    intro n hn
    have hmul : (3 / 4 : ℝ) * (2 : ℝ) ^ (n + 1) = ((3 * 2 ^ (n - 1) : ℕ) : ℝ) := by
      have hexp : n + 1 = 2 + (n - 1) := by omega
      rw [hexp, pow_add]; push_cast; ring
    have hdiv : 2 ∣ 3 * 2 ^ (n - 1) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 3
    rw [binDigit_def, hmul, Nat.floor_natCast, Nat.mod_eq_zero_of_dvd hdiv]
  have hps0 : binPartialSum (3 / 4) 0 = 0 := binPartialSum_zero (3 / 4) (by norm_num)
  have hps1 : binPartialSum (3 / 4) 1 = 1 / 2 := by
    rw [binPartialSum_succ (3 / 4) (by norm_num) 0, hps0, hd0]; norm_num
  have hps2 : binPartialSum (3 / 4) 2 = 3 / 4 := by
    rw [binPartialSum_succ (3 / 4) (by norm_num) 1, hps1, hd1]; norm_num
  ext A hA
  rw [Measure.sum_apply _ hA, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hzero : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      (ENNReal.ofReal ((binDigit (3 / 4) n : ℝ) / (2 : ℝ) ^ (n + 1) / (3 / 4)) •
        uniformMeasure (binPartialSum (3 / 4) n) (binPartialSum (3 / 4) (n + 1))) A = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hdn n (by omega), Nat.cast_zero, zero_div, zero_div, ENNReal.ofReal_zero, zero_smul]
    simp
  rw [tsum_eq_sum hzero, Finset.sum_pair (by decide)]
  simp only [_root_.smul_apply, smul_eq_mul, hps0, hps1, hps2, hd0, hd1, Nat.cast_one]
  norm_num

/-- The enlarged joint probability measure `R_θ` on `unitDyadicRationals × ℝ` satisfying
`R_θ({t} × A) = oneSidedUnifWeight θ t * uniformMeasure (t - dyadicStep t) t A`. -/
def enlargedUnifMeasure (θ : ℝ) : Measure (unitDyadicRationals × ℝ) :=
  Measure.sum fun t : unitDyadicRationals ↦
    ENNReal.ofReal (oneSidedUnifWeight θ t.1) •
      (Measure.dirac t).prod (uniformMeasure (t.1 - dyadicStep t.1) t.1)

/-- Unfolding lemma for `enlargedUnifMeasure`. -/
theorem enlargedUnifMeasure_def (θ : ℝ) :
    enlargedUnifMeasure θ =
      Measure.sum fun t : unitDyadicRationals ↦
        ENNReal.ofReal (oneSidedUnifWeight θ t.1) •
          (Measure.dirac t).prod (uniformMeasure (t.1 - dyadicStep t.1) t.1) :=
  rfl

/-- Evaluation of `enlargedUnifMeasure θ` on a cylinder `{t} ×ˢ A`. -/
theorem enlargedUnifMeasure_singleton_prod (θ : ℝ) (t : unitDyadicRationals) {A : Set ℝ}
    (hA : MeasurableSet A) :
    enlargedUnifMeasure θ ({t} ×ˢ A) =
      ENNReal.ofReal (oneSidedUnifWeight θ t.1) * uniformMeasure (t.1 - dyadicStep t.1) t.1 A := by
  have hprod_meas : MeasurableSet (({t} : Set unitDyadicRationals) ×ˢ A) :=
    (measurableSet_singleton t).prod hA
  rw [enlargedUnifMeasure_def, Measure.sum_apply _ hprod_meas]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.prod_prod,
    Measure.dirac_apply' _ (measurableSet_singleton t)]
  rw [tsum_eq_single t]
  · simp
  · intro t' ht'
    simp [ht'.symm]

/-- For `θ ∈ (0, 1)`, `enlargedUnifMeasure θ` is a probability measure. -/
theorem isProbabilityMeasure_enlargedUnifMeasure {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (enlargedUnifMeasure θ) := by
  constructor
  rw [enlargedUnifMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have huniv : ∀ t : unitDyadicRationals,
      ((Measure.dirac t).prod (uniformMeasure (t.1 - dyadicStep t.1) t.1)) Set.univ = 1 := by
    intro t
    have hprob := isProbabilityMeasure_uniformMeasure (sub_lt_self t.1 (dyadicStep_pos t.2))
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]
  simp only [_root_.smul_apply, smul_eq_mul, huniv, mul_one]
  have hsum : (uniformMeasure 0 θ) Set.univ = 1 :=
    (isProbabilityMeasure_uniformMeasure hθ.1).measure_univ
  rw [uniformMeasure_zero_eq_sum_dyadic θ hθ, Measure.sum_apply _ MeasurableSet.univ] at hsum
  simp only [_root_.smul_apply, smul_eq_mul] at hsum
  have hprob_t : ∀ t : unitDyadicRationals,
      uniformMeasure (t.1 - dyadicStep t.1) t.1 Set.univ = 1 := fun t ↦
    (isProbabilityMeasure_uniformMeasure (sub_lt_self t.1 (dyadicStep_pos t.2))).measure_univ
  simpa [hprob_t] using hsum

/-- The second marginal of `enlargedUnifMeasure θ` is `uniformMeasure 0 θ`. -/
theorem enlargedUnifMeasure_map_snd {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (enlargedUnifMeasure θ).map Prod.snd = uniformMeasure 0 θ := by
  ext A hA
  rw [Measure.map_apply measurable_snd hA, enlargedUnifMeasure_def,
    Measure.sum_apply _ (measurable_snd hA)]
  have hpre : Prod.snd ⁻¹' A = (Set.univ : Set unitDyadicRationals) ×ˢ A := by ext p; simp
  rw [hpre, uniformMeasure_zero_eq_sum_dyadic θ hθ, Measure.sum_apply _ hA]
  congr 1
  ext t
  simp only [_root_.smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, one_mul]

/-- The Rao-Blackwellized moment estimator `θ̃ = 2 * T - d(T)` on `unitDyadicRationals × ℝ`. -/
def rbUnifEstimator (p : unitDyadicRationals × ℝ) : ℝ :=
  2 * p.1.1 - dyadicStep p.1.1

/-- Unfolding lemma for `rbUnifEstimator`. -/
theorem rbUnifEstimator_def (p : unitDyadicRationals × ℝ) :
    rbUnifEstimator p = 2 * p.1.1 - dyadicStep p.1.1 :=
  rfl

/-- Conditioning the moment estimator `2 * X` on `T = t` yields `2 * t - dyadicStep t`. -/
theorem cond_momentEstimator_eq {t : ℝ} (ht : t ∈ unitDyadicRationals) :
    ∫ x, 2 * x ∂(uniformMeasure (t - dyadicStep t) t) = 2 * t - dyadicStep t := by
  rw [integral_const_mul, integral_id_uniformMeasure (sub_lt_self t (dyadicStep_pos ht))]
  ring

/-- Helper: integrability and integral formula for bounded functions of the first coordinate under
`enlargedUnifMeasure θ`. -/
private lemma integral_enlargedUnifMeasure_fst {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (g : unitDyadicRationals → ℝ) {C : ℝ} (hg : ∀ t, |g t| ≤ C) :
    Integrable (fun p : unitDyadicRationals × ℝ ↦ g p.1) (enlargedUnifMeasure θ) ∧
      ∫ p, g p.1 ∂(enlargedUnifMeasure θ) =
        ∑' t : unitDyadicRationals, oneSidedUnifWeight θ t.1 * g t := by
  have hmeas_g : Measurable (fun p : unitDyadicRationals × ℝ ↦ g p.1) :=
    (Measurable.of_discrete (α := unitDyadicRationals)).comp measurable_fst
  have hprob := isProbabilityMeasure_enlargedUnifMeasure hθ
  have hint : Integrable (fun p : unitDyadicRationals × ℝ ↦ g p.1) (enlargedUnifMeasure θ) :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hg p.1)
  refine ⟨hint, ?_⟩
  rw [enlargedUnifMeasure_def, integral_sum_measure (by rwa [← enlargedUnifMeasure_def])]
  congr 1
  ext t
  have hw_nn : 0 ≤ oneSidedUnifWeight θ t.1 := oneSidedUnifWeight_nonneg θ t.1
  have hprob_t := isProbabilityMeasure_uniformMeasure (sub_lt_self t.1 (dyadicStep_pos t.2))
  have hmeas_proj : Integrable (fun p : unitDyadicRationals × ℝ ↦ g p.1)
      ((Measure.dirac t).prod (uniformMeasure (t.1 - dyadicStep t.1) t.1)) :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hg p.1)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw_nn, integral_prod _ hmeas_proj]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, integral_dirac,
    smul_eq_mul, one_mul]

/-- Helper: reindexing `∑' t : unitDyadicRationals, oneSidedUnifWeight θ t.1 * g t.1` to a sum
over `n : ℕ`. -/
private lemma tsum_oneSidedUnifWeight_mul {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (g : ℝ → ℝ) :
    (∑' t : unitDyadicRationals, oneSidedUnifWeight θ t.1 * g t.1) =
      (1 / θ) * ∑' n : ℕ, (binPartialSum θ (n + 1) - binPartialSum θ n) *
        g (binPartialSum θ (n + 1)) := by
  have hstep : ∀ n : ℕ,
      (binPartialSum θ (n + 1) - binPartialSum θ n) * g (binPartialSum θ (n + 1)) =
        ((binDigit θ n : ℝ) / (2 : ℝ) ^ (n + 1)) * g (binPartialSum θ (n + 1)) := by
    intro n; rw [binPartialSum_succ θ hθ.1.le n, add_sub_cancel_left]
  simp_rw [hstep, ← tsum_mul_left]
  refine tsum_dyadic_eq_tsum_nat hθ
    (fun t ht ↦ oneSidedUnifWeight_ne_zero_imp (fun h0 ↦ ht (by simp [h0])))
    (fun n hn ↦ (binDigit_eq_zero_or_one θ n).resolve_left fun hd ↦ hn (by simp [hd])) ?_
  intro n hd
  dsimp only
  rw [oneSidedUnifWeight_binPartialSum hθ hd, hd, Nat.cast_one]
  ring

/-- The estimator `rbUnifEstimator` is bounded by `2` on `unitDyadicRationals × ℝ`. -/
lemma abs_rbUnifEstimator_le (p : unitDyadicRationals × ℝ) : |rbUnifEstimator p| ≤ 2 := by
  rw [rbUnifEstimator_def]
  have hp1 : p.1.1 ∈ Set.Ioo (0 : ℝ) 1 := p.1.2.1
  have hstep_pos : 0 < dyadicStep p.1.1 := dyadicStep_pos p.1.2
  have hstep_le : dyadicStep p.1.1 ≤ p.1.1 := dyadicStep_le_self p.1.2
  rw [abs_le]
  constructor <;> linarith [hp1.1, hp1.2]

/-- The Rao-Blackwellized estimator `rbUnifEstimator` is unbiased for `θ ∈ (0, 1)`. -/
theorem rbUnifEstimator_unbiased {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, rbUnifEstimator p ∂(enlargedUnifMeasure θ) = θ := by
  have hint_eq := integral_enlargedUnifMeasure_fst hθ
    (fun t : unitDyadicRationals ↦ 2 * t.1 - dyadicStep t.1) (C := 2)
    (fun t ↦ abs_rbUnifEstimator_le (t, 0))
  have hint_eq' : ∫ p, rbUnifEstimator p ∂(enlargedUnifMeasure θ) =
      ∑' t : unitDyadicRationals, oneSidedUnifWeight θ t.1 * (2 * t.1 - dyadicStep t.1) :=
    hint_eq.2
  rw [hint_eq', tsum_oneSidedUnifWeight_mul hθ (fun t ↦ 2 * t - dyadicStep t)]
  have hterm : ∀ n : ℕ,
      (binPartialSum θ (n + 1) - binPartialSum θ n) *
          (2 * binPartialSum θ (n + 1) - dyadicStep (binPartialSum θ (n + 1))) =
        binPartialSum θ (n + 1) ^ 2 - binPartialSum θ n ^ 2 := by
    intro n
    rcases binDigit_eq_zero_or_one θ n with hd | hd
    · have hlen : binPartialSum θ (n + 1) = binPartialSum θ n := by
        rw [binPartialSum_succ θ hθ.1.le n, hd, Nat.cast_zero, zero_div, add_zero]
      simp [hlen]
    · have hsub := binPartialSum_sub_dyadicStep hθ.1.le hθ.2 hd
      have hmid : 2 * binPartialSum θ (n + 1) - dyadicStep (binPartialSum θ (n + 1)) =
          binPartialSum θ (n + 1) + binPartialSum θ n := by linarith
      rw [hmid]; ring
  simp_rw [hterm]
  have hnonneg : ∀ n : ℕ, 0 ≤ binPartialSum θ (n + 1) ^ 2 - binPartialSum θ n ^ 2 := by
    intro n
    have hle := binPartialSum_mono hθ.1.le (Nat.le_succ n)
    have hnn := binPartialSum_nonneg θ n
    nlinarith
  have hsum : HasSum (fun n : ℕ ↦ binPartialSum θ (n + 1) ^ 2 - binPartialSum θ n ^ 2) (θ ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    have htel : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (binPartialSum θ (n + 1) ^ 2 - binPartialSum θ n ^ 2) =
          binPartialSum θ N ^ 2 := by
      intro N
      induction N with
      | zero => simp [binPartialSum_zero θ hθ.2]
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [htel]
    exact (tendsto_binPartialSum θ hθ.1.le).pow 2
  rw [hsum.tsum_eq]
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  field_simp

/-! ### 3. Variance, MSE, scaling, and powers of `2` -/

/-- The `n`-th summand `a_{n+1} * a_n * (a_{n+1} - a_n)` of the Rao-Blackwellized variance
series, where `a_n = binPartialSum θ n`. -/
private def rbVarTerm (θ : ℝ) (n : ℕ) : ℝ :=
  binPartialSum θ (n + 1) * binPartialSum θ n *
    (binPartialSum θ (n + 1) - binPartialSum θ n)

/-- The asymptotic variance / MSE function `φ(θ)` of `rbUnifEstimator`:
`φ(θ) = (1 / θ) * ∑' n, a_{n+1} * a_n * (a_{n+1} - a_n)` with `a_n = binPartialSum θ n`. -/
def rbUnifVariance (θ : ℝ) : ℝ :=
  (1 / θ) * ∑' n : ℕ, binPartialSum θ (n + 1) * binPartialSum θ n *
    (binPartialSum θ (n + 1) - binPartialSum θ n)

/-- Unfolding lemma for `rbUnifVariance`. -/
theorem rbUnifVariance_def (θ : ℝ) :
    rbUnifVariance θ =
      (1 / θ) * ∑' n : ℕ, binPartialSum θ (n + 1) * binPartialSum θ n *
        (binPartialSum θ (n + 1) - binPartialSum θ n) :=
  rfl

private lemma rbVarTerm_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (n : ℕ) : 0 ≤ rbVarTerm θ n := by
  exact mul_nonneg (mul_nonneg (binPartialSum_nonneg θ _) (binPartialSum_nonneg θ _))
    (sub_nonneg.mpr (binPartialSum_mono h0 (Nat.le_succ n)))

private lemma norm_rbVarTerm_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (n : ℕ) :
    ‖rbVarTerm θ n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hnn : 0 ≤ rbVarTerm θ n := rbVarTerm_nonneg h0 n
  rw [Real.norm_of_nonneg hnn]
  have ha1 : binPartialSum θ (n + 1) ≤ 1 := (binPartialSum_le h0 (n + 1)).trans h1.le
  have ha0 : binPartialSum θ n ≤ 1 := (binPartialSum_le h0 n).trans h1.le
  have hdiff : binPartialSum θ (n + 1) - binPartialSum θ n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [binPartialSum_succ θ h0 n, add_sub_cancel_left]
    have hd_le : (binDigit θ n : ℝ) ≤ 1 := by
      have hd_lt := binDigit_lt_two θ n
      exact_mod_cast (by omega : binDigit θ n ≤ 1)
    calc (binDigit θ n : ℝ) / (2 : ℝ) ^ (n + 1)
        ≤ 1 / (2 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hd_le (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [one_div, one_div, inv_pow]
  have hm1 : binPartialSum θ (n + 1) * binPartialSum θ n ≤ 1 := by
    simpa only [mul_one] using mul_le_mul ha1 ha0 (binPartialSum_nonneg θ n) zero_le_one
  calc rbVarTerm θ n
      = (binPartialSum θ (n + 1) * binPartialSum θ n) *
          (binPartialSum θ (n + 1) - binPartialSum θ n) := rfl
    _ ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) :=
        mul_le_mul hm1 hdiff (sub_nonneg.mpr (binPartialSum_mono h0 (Nat.le_succ n))) zero_le_one
    _ = (1 / 2 : ℝ) ^ (n + 1) := one_mul _

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).summable.mul_left (1 / 2 : ℝ)
  simpa only [pow_succ'] using h

private lemma summable_rbVarTerm {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Summable (rbVarTerm θ) :=
  summable_half_pow_succ.of_nonneg_of_le (rbVarTerm_nonneg h0) fun n ↦ by
    simpa only [Real.norm_of_nonneg (rbVarTerm_nonneg h0 n)] using norm_rbVarTerm_le h0 h1 n

private lemma measurable_rbUnifEstimator : Measurable rbUnifEstimator := by
  change Measurable (fun p : unitDyadicRationals × ℝ ↦ 2 * p.1.1 - dyadicStep p.1.1)
  exact (Measurable.of_discrete
    (f := fun t : unitDyadicRationals ↦ 2 * t.1 - dyadicStep t.1)).comp measurable_fst

/-- Exact variance formula for the Rao-Blackwellized uniform moment estimator on `(0, 1)`. -/
theorem variance_rbUnifEstimator_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    variance rbUnifEstimator (enlargedUnifMeasure θ) = rbUnifVariance θ := by
  have hprob := isProbabilityMeasure_enlargedUnifMeasure hθ
  have hmemLp : MemLp rbUnifEstimator 2 (enlargedUnifMeasure θ) :=
    MemLp.of_bound measurable_rbUnifEstimator.aestronglyMeasurable 2
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using abs_rbUnifEstimator_le p)
  have hsq_eq := integral_enlargedUnifMeasure_fst hθ
    (fun t : unitDyadicRationals ↦ (2 * t.1 - dyadicStep t.1) ^ 2) (C := 4)
    (fun t ↦ by
      have hab : |2 * t.1 - dyadicStep t.1| ≤ 2 := abs_rbUnifEstimator_le (t, 0)
      rw [abs_pow]
      nlinarith [abs_nonneg (2 * t.1 - dyadicStep t.1)])
  have hsq_eq' : ∫ p, rbUnifEstimator p ^ 2 ∂(enlargedUnifMeasure θ) =
      ∑' t : unitDyadicRationals, oneSidedUnifWeight θ t.1 * (2 * t.1 - dyadicStep t.1) ^ 2 :=
    hsq_eq.2
  have hterm : ∀ n : ℕ,
      (binPartialSum θ (n + 1) - binPartialSum θ n) *
          (2 * binPartialSum θ (n + 1) - dyadicStep (binPartialSum θ (n + 1))) ^ 2 =
        (binPartialSum θ (n + 1) ^ 3 - binPartialSum θ n ^ 3) + rbVarTerm θ n := by
    intro n
    rcases binDigit_eq_zero_or_one θ n with hd | hd
    · have hlen : binPartialSum θ (n + 1) = binPartialSum θ n := by
        rw [binPartialSum_succ θ hθ.1.le n, hd, Nat.cast_zero, zero_div, add_zero]
      simp [rbVarTerm, hlen]
    · have hsub := binPartialSum_sub_dyadicStep hθ.1.le hθ.2 hd
      have hmid : 2 * binPartialSum θ (n + 1) - dyadicStep (binPartialSum θ (n + 1)) =
          binPartialSum θ (n + 1) + binPartialSum θ n := by linarith
      rw [hmid, rbVarTerm]; ring
  have hnonneg3 : ∀ n : ℕ, 0 ≤ binPartialSum θ (n + 1) ^ 3 - binPartialSum θ n ^ 3 := by
    intro n
    have hdiff : 0 ≤ binPartialSum θ (n + 1) - binPartialSum θ n :=
      sub_nonneg.mpr (binPartialSum_mono hθ.1.le (Nat.le_succ n))
    have hnn0 := binPartialSum_nonneg θ n
    have hnn1 := binPartialSum_nonneg θ (n + 1)
    rw [show binPartialSum θ (n + 1) ^ 3 - binPartialSum θ n ^ 3 =
      (binPartialSum θ (n + 1) - binPartialSum θ n) *
        (binPartialSum θ (n + 1) ^ 2 + binPartialSum θ (n + 1) * binPartialSum θ n +
          binPartialSum θ n ^ 2) by ring]
    positivity
  have hsum3 : HasSum (fun n : ℕ ↦ binPartialSum θ (n + 1) ^ 3 - binPartialSum θ n ^ 3)
      (θ ^ 3) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg3]
    have htel : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (binPartialSum θ (n + 1) ^ 3 - binPartialSum θ n ^ 3) =
          binPartialSum θ N ^ 3 := by
      intro N
      induction N with
      | zero => simp [binPartialSum_zero θ hθ.2]
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [htel]
    exact (tendsto_binPartialSum θ hθ.1.le).pow 3
  have hsum_var := summable_rbVarTerm hθ.1.le hθ.2
  rw [variance_eq_sub hmemLp]
  simp_rw [Pi.pow_apply]
  rw [hsq_eq', tsum_oneSidedUnifWeight_mul hθ (fun t ↦ (2 * t - dyadicStep t) ^ 2)]
  simp_rw [hterm]
  rw [hsum3.summable.tsum_add hsum_var, hsum3.tsum_eq, rbUnifEstimator_unbiased hθ,
    rbUnifVariance_def]
  change (1 / θ) * (θ ^ 3 + ∑' n : ℕ, rbVarTerm θ n) - θ ^ 2 =
    (1 / θ) * ∑' n : ℕ, rbVarTerm θ n
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  field_simp; ring

/-- Mean squared error formula for the Rao-Blackwellized uniform moment estimator on `(0, 1)`. -/
theorem mse_rbUnifEstimator_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, (rbUnifEstimator p - θ) ^ 2 ∂(enlargedUnifMeasure θ) = rbUnifVariance θ := by
  have hunb := rbUnifEstimator_unbiased hθ
  rw [← variance_rbUnifEstimator_eq hθ,
    variance_eq_integral measurable_rbUnifEstimator.aemeasurable, hunb]

/-- Variance of the unconditioned moment estimator `2 * X` under `uniformMeasure 0 θ`. -/
theorem variance_unconditioned_unif {θ : ℝ} (hθ : 0 < θ) :
    variance (fun x ↦ 2 * x) (uniformMeasure 0 θ) = θ ^ 2 / 3 := by
  rw [variance_const_mul]
  change 2 ^ 2 * variance id (uniformMeasure 0 θ) = θ ^ 2 / 3
  rw [variance_id_uniformMeasure hθ]
  ring

/-- Self-similarity scaling `rbUnifVariance (θ / 2) = rbUnifVariance θ / 4` on `(0, 1)`. -/
theorem rbUnifVariance_half {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    rbUnifVariance (θ / 2) = rbUnifVariance θ / 4 := by
  have h0_half : 0 ≤ θ / 2 := by linarith [hθ.1]
  have h1_half : θ / 2 < 1 := by linarith [hθ.2]
  have hps_zero : binPartialSum (θ / 2) 0 = 0 := binPartialSum_zero (θ / 2) h1_half
  have hps_succ : ∀ n : ℕ, binPartialSum (θ / 2) (n + 1) = binPartialSum θ n / 2 := by
    intro n
    rw [binPartialSum_def, binPartialSum_def]
    have hmul : θ / 2 * (2 : ℝ) ^ (n + 1) = θ * (2 : ℝ) ^ n := by rw [pow_succ']; ring
    rw [hmul, pow_succ']; ring
  have hterm0 : rbVarTerm (θ / 2) 0 = 0 := by simp [rbVarTerm, hps_zero]
  have hterm_succ : ∀ n : ℕ, rbVarTerm (θ / 2) (n + 1) = rbVarTerm θ n / 8 := by
    intro n; simp only [rbVarTerm, hps_succ]; ring
  have hsum := summable_rbVarTerm h0_half h1_half
  rw [rbUnifVariance_def, rbUnifVariance_def]
  change (1 / (θ / 2)) * ∑' n : ℕ, rbVarTerm (θ / 2) n =
    ((1 / θ) * ∑' n : ℕ, rbVarTerm θ n) / 4
  rw [hsum.tsum_eq_zero_add, hterm0, zero_add]
  simp_rw [hterm_succ, tsum_div_const]
  ring

/-- For `θ = 2 ^ (-m)`, the Rao-Blackwellized variance function `rbUnifVariance` vanishes. -/
theorem rbUnifVariance_two_pow_neg (m : ℕ) :
    rbUnifVariance ((2 : ℝ) ^ (-(m : ℤ))) = 0 := by
  set θ : ℝ := (2 : ℝ) ^ (-(m : ℤ))
  have hterm : ∀ n : ℕ, rbVarTerm θ n = 0 := by
    intro n
    rcases lt_trichotomy (n + 1) m with hlt | heq | _
    · have hmul : θ * (2 : ℝ) ^ (n + 1) < 1 := by
        rw [show θ = (2 : ℝ) ^ (-(m : ℤ)) from rfl, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      have hps : binPartialSum θ (n + 1) = 0 := by
        rw [binPartialSum_def, Nat.floor_eq_zero.mpr hmul, Nat.cast_zero, zero_div]
      rw [rbVarTerm, hps, zero_mul, zero_mul]
    · have hmul : θ * (2 : ℝ) ^ n < 1 := by
        rw [show θ = (2 : ℝ) ^ (-(m : ℤ)) from rfl, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      have hps : binPartialSum θ n = 0 := by
        rw [binPartialSum_def, Nat.floor_eq_zero.mpr hmul, Nat.cast_zero, zero_div]
      rw [rbVarTerm, hps, mul_zero, zero_mul]
    · have hmul : ∀ k : ℕ, m ≤ k → θ * (2 : ℝ) ^ k = ((2 ^ (k - m) : ℕ) : ℝ) := fun k _ ↦ by
        rw [show θ = (2 : ℝ) ^ (-(m : ℤ)) from rfl, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show -(m : ℤ) + (k : ℤ) = ((k - m : ℕ) : ℤ) by omega,
          zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      have hps : ∀ k : ℕ, m ≤ k → binPartialSum θ k = θ := fun k hk ↦ by
        rw [binPartialSum_def, hmul k hk, Nat.floor_natCast, ← hmul k hk]
        field_simp
      rw [rbVarTerm, hps n (by omega), hps (n + 1) (by omega), sub_self, mul_zero]
  rw [rbUnifVariance_def]
  change (1 / θ) * ∑' n : ℕ, rbVarTerm θ n = 0
  simp [hterm]

/-- For `θ = 2 ^ (-m) ∈ (0, 1)` (`m ≥ 1`), the variance of `rbUnifEstimator` under
`enlargedUnifMeasure θ` vanishes. -/
theorem variance_rbUnifEstimator_two_pow_neg {m : ℕ} (hm : 1 ≤ m) :
    variance rbUnifEstimator (enlargedUnifMeasure ((2 : ℝ) ^ (-(m : ℤ)))) = 0 := by
  have hmem : (2 : ℝ) ^ (-(m : ℤ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, zpow_lt_one_of_neg₀ (by norm_num) (by omega)⟩
  rw [variance_rbUnifEstimator_eq hmem, rbUnifVariance_two_pow_neg]

/-! ### 4. Continuity, càdlàg behavior, left-limit jumps, and coin-space continuity -/

/-- When `θ * 2 ^ N` is not an integer (`0 < θ`), `t ↦ binPartialSum t N` is locally constant near
`θ`. -/
private lemma eventually_binPartialSum_eq_of_ne_int {θ : ℝ} (h0 : 0 < θ) (N : ℕ)
    (hne : (⌊θ * (2 : ℝ) ^ N⌋₊ : ℝ) ≠ θ * (2 : ℝ) ^ N) :
    ∀ᶠ t in 𝓝 θ, binPartialSum t N = binPartialSum θ N := by
  set k := ⌊θ * (2 : ℝ) ^ N⌋₊
  have hk_le : (k : ℝ) ≤ θ * (2 : ℝ) ^ N := Nat.floor_le (mul_nonneg h0.le (by positivity))
  have hk_lt1 : θ * (2 : ℝ) ^ N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hIoo : Set.Ioo ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N) ∈ 𝓝 θ := by
    refine Ioo_mem_nhds ?_ ?_
    · rw [div_lt_iff₀ (by positivity)]; exact lt_of_le_of_ne hk_le hne
    · rw [lt_div_iff₀ (by positivity)]; exact hk_lt1
  filter_upwards [hIoo] with t ht
  have ht0 : 0 ≤ t := (show (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ N by positivity).trans ht.1.le
  have ht_fl : ⌊t * (2 : ℝ) ^ N⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨(div_lt_iff₀ (by positivity)).mp ht.1 |>.le, (lt_div_iff₀ (by positivity)).mp ht.2⟩
  rw [binPartialSum_def, binPartialSum_def, ht_fl]

private lemma eventually_binPartialSum_eq_of_not_dyadic {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hE : θ ∉ unitDyadicRationals) (N : ℕ) :
    ∀ᶠ t in 𝓝 θ, binPartialSum t N = binPartialSum θ N := by
  refine eventually_binPartialSum_eq_of_ne_int hθ.1 N fun heq ↦ hE ?_
  set k := ⌊θ * (2 : ℝ) ^ N⌋₊
  have hθ_eq : θ = (k : ℝ) / (2 : ℝ) ^ N := by rw [heq]; field_simp
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, Nat.cast_zero, zero_div] at hθ_eq
    linarith [hθ.1]
  have hk_lt_pow : k < 2 ^ N := by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_ofNat]
    calc (k : ℝ) = θ * (2 : ℝ) ^ N := heq
      _ < 1 * (2 : ℝ) ^ N := mul_lt_mul_of_pos_right hθ.2 (by positivity)
      _ = (2 : ℝ) ^ N := one_mul _
  obtain ⟨q, L, hq, hL, hdiv⟩ := div_pow_two_exists_odd_zpow hk_pos hk_lt_pow
  exact ⟨hθ, q, L, hq, hL, hθ_eq.trans hdiv⟩

private lemma eventually_binPartialSum_eq_nhdsGE {θ : ℝ} (h0 : 0 ≤ θ) (N : ℕ) :
    ∀ᶠ t in 𝓝[≥] θ, binPartialSum t N = binPartialSum θ N := by
  set k := ⌊θ * (2 : ℝ) ^ N⌋₊
  have hk_le : (k : ℝ) ≤ θ * (2 : ℝ) ^ N := Nat.floor_le (by positivity)
  have hθ_lt : θ < ((k : ℝ) + 1) / (2 : ℝ) ^ N := by
    rw [lt_div_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one _
  filter_upwards [Ico_mem_nhdsGE hθ_lt] with t ht
  have ht0 : 0 ≤ t := h0.trans ht.1
  have ht_fl : ⌊t * (2 : ℝ) ^ N⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨hk_le.trans (mul_le_mul_of_nonneg_right ht.1 (by positivity)),
      (lt_div_iff₀ (by positivity)).mp ht.2⟩
  rw [binPartialSum_def, binPartialSum_def, ht_fl]

/-- On `(0, 1) \ E`, the variance function `rbUnifVariance` is continuous. -/
theorem continuousAt_rbUnifVariance_of_not_dyadic {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hE : θ ∉ unitDyadicRationals) : ContinuousAt rbUnifVariance θ := by
  have hbound : ∀ᶠ t in 𝓝 θ, ∀ n : ℕ, ‖rbVarTerm t n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht n
    exact norm_rbVarTerm_le ht.1.le ht.2 n
  have hlim_term : ∀ n : ℕ, Tendsto (fun t ↦ rbVarTerm t n) (𝓝 θ) (𝓝 (rbVarTerm θ n)) := by
    intro n
    have hev : ∀ᶠ t in 𝓝 θ, rbVarTerm t n = rbVarTerm θ n := by
      filter_upwards [eventually_binPartialSum_eq_of_not_dyadic hθ hE (n + 1),
        eventually_binPartialSum_eq_of_not_dyadic hθ hE n] with t h1 h2
      simp only [rbVarTerm, h1, h2]
    exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm)
  have htsum : Tendsto (fun t ↦ ∑' n : ℕ, rbVarTerm t n) (𝓝 θ)
      (𝓝 (∑' n : ℕ, rbVarTerm θ n)) :=
    tendsto_tsum_of_dominated_convergence summable_half_pow_succ hlim_term hbound
  have hinv : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝 θ) (𝓝 (1 / θ)) :=
    tendsto_const_nhds.div tendsto_id hθ.1.ne'
  have hfun : rbUnifVariance = fun t ↦ (1 / t) * ∑' n : ℕ, rbVarTerm t n := rfl
  rw [ContinuousAt, hfun]
  exact hinv.mul htsum

/-- On `(0, 1)`, the variance function `rbUnifVariance` is right-continuous at every `θ`. -/
theorem continuousWithinAt_rbUnifVariance_Ici {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousWithinAt rbUnifVariance (Set.Ici θ) θ := by
  have hbound : ∀ᶠ t in 𝓝[≥] θ, ∀ n : ℕ, ‖rbVarTerm t n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    filter_upwards [Ico_mem_nhdsGE hθ.2] with t ht n
    exact norm_rbVarTerm_le (hθ.1.le.trans ht.1) ht.2 n
  have hlim_term : ∀ n : ℕ, Tendsto (fun t ↦ rbVarTerm t n) (𝓝[≥] θ) (𝓝 (rbVarTerm θ n)) := by
    intro n
    have hev : ∀ᶠ t in 𝓝[≥] θ, rbVarTerm t n = rbVarTerm θ n := by
      filter_upwards [eventually_binPartialSum_eq_nhdsGE hθ.1.le (n + 1),
        eventually_binPartialSum_eq_nhdsGE hθ.1.le n] with t h1 h2
      simp only [rbVarTerm, h1, h2]
    exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm)
  have htsum : Tendsto (fun t ↦ ∑' n : ℕ, rbVarTerm t n) (𝓝[≥] θ)
      (𝓝 (∑' n : ℕ, rbVarTerm θ n)) :=
    tendsto_tsum_of_dominated_convergence summable_half_pow_succ hlim_term hbound
  have hinv : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[≥] θ) (𝓝 (1 / θ)) :=
    (tendsto_const_nhds.div tendsto_id hθ.1.ne').mono_left nhdsWithin_le_nhds
  have hfun : rbUnifVariance = fun t ↦ (1 / t) * ∑' n : ℕ, rbVarTerm t n := rfl
  rw [ContinuousWithinAt, hfun]
  exact hinv.mul htsum

private lemma eventually_binPartialSum_eq_nhdsLT_of_lt {q L n : ℕ} (hq : Odd q) (hn : n < L) :
    ∀ᶠ t in 𝓝[<] ((q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))),
      binPartialSum t n = binPartialSum ((q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) n := by
  set θ : ℝ := (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))
  have hθ_pos : 0 < θ := mul_pos (Nat.cast_pos.mpr hq.pos) (by positivity)
  refine nhdsWithin_le_nhds (eventually_binPartialSum_eq_of_ne_int hθ_pos n fun heq ↦ ?_)
  set k := ⌊θ * (2 : ℝ) ^ n⌋₊
  have hmul : (q : ℝ) = (k : ℝ) * (2 : ℝ) ^ (L - n) := by
    have h1 := congrArg (· * (2 : ℝ) ^ (L - n)) heq.symm
    rw [mul_assoc, ← pow_add, show n + (L - n) = L by omega,
      show θ = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) from rfl, mul_assoc, ← zpow_natCast,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one] at h1
    exact h1
  have hnat : q = k * 2 ^ (L - n) := by exact_mod_cast hmul
  have hdvd : 2 ∣ q := by rw [hnat]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd)) hq

private lemma eventually_binPartialSum_eq_nhdsLT_of_le {q L n : ℕ} (hq : Odd q) (hn : L ≤ n) :
    ∀ᶠ t in 𝓝[<] ((q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))),
      binPartialSum t n = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) - (2 : ℝ) ^ (-(n : ℤ)) := by
  set θ : ℝ := (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))
  let M : ℕ := q * 2 ^ (n - L)
  have hM_pos : 1 ≤ M := Nat.succ_le_of_lt (mul_pos hq.pos (by positivity))
  have hM_eq : θ * (2 : ℝ) ^ n = (M : ℝ) := by
    rw [show θ = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) from rfl, mul_assoc, ← zpow_natCast,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show -(L : ℤ) + (n : ℤ) = ((n - L : ℕ) : ℤ) by omega, zpow_natCast]
    push_cast [M]; rfl
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self θ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))))]
    with t ht
  have h2pow_inv : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  have ht_ge : ((M - 1 : ℕ) : ℝ) ≤ t * (2 : ℝ) ^ n := by
    rw [Nat.cast_sub hM_pos, Nat.cast_one, ← hM_eq]
    calc θ * (2 : ℝ) ^ n - 1 = (θ - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ n := by
          rw [sub_mul, h2pow_inv]
      _ ≤ t * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right ht.1.le (by positivity)
  have ht_lt : t * (2 : ℝ) ^ n < ((M - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hM_pos, Nat.cast_one, sub_add_cancel, ← hM_eq]
    exact mul_lt_mul_of_pos_right ht.2 (by positivity)
  have ht_fl : ⌊t * (2 : ℝ) ^ n⌋₊ = M - 1 :=
    (Nat.floor_eq_iff (le_trans (by positivity) ht_ge)).mpr ⟨ht_ge, ht_lt⟩
  rw [binPartialSum_def, ht_fl, Nat.cast_sub hM_pos, Nat.cast_one, ← hM_eq,
    sub_div, mul_div_cancel_right₀ _ (by positivity), one_div, ← zpow_natCast, ← zpow_neg]

/-- Geometric-series evaluation for the left-hand limit tail of `rbUnifVariance` at
`q * 2 ^ (-L)`. -/
private lemma rbVar_leftTail_tsum (a u : ℝ) :
    (∑' m : ℕ, (a + u - u * (1 / 2 : ℝ) ^ (m + 1)) * (a + u - u * (1 / 2 : ℝ) ^ m) *
        (u * (1 / 2 : ℝ) ^ (m + 1))) =
      a ^ 2 * u + a * u ^ 2 + (2 / 7 : ℝ) * u ^ 3 := by
  have hterm : ∀ m : ℕ,
      (a + u - u * (1 / 2 : ℝ) ^ (m + 1)) * (a + u - u * (1 / 2 : ℝ) ^ m) *
          (u * (1 / 2 : ℝ) ^ (m + 1)) =
        (a ^ 2 * u / 2) * (1 / 2 : ℝ) ^ m +
          (a * u ^ 2) * ((1 / 2 : ℝ) ^ m - (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ m) +
          u ^ 3 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m - (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ m +
            (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ m) := fun m ↦ by
    have h4 : (1 / 4 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h8 : (1 / 8 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, h8]; ring
  have hg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
      Summable (fun m : ℕ ↦ r ^ m) ∧ ∑' m : ℕ, r ^ m = (1 - r)⁻¹ :=
    ⟨(hasSum_geometric_of_lt_one hr0 hr1).summable, tsum_geometric_of_lt_one hr0 hr1⟩
  have ⟨hs2, hsum2⟩ := hg (1 / 2) (by norm_num) (by norm_num)
  have ⟨hs4, hsum4⟩ := hg (1 / 4) (by norm_num) (by norm_num)
  have ⟨hs8, hsum8⟩ := hg (1 / 8) (by norm_num) (by norm_num)
  have hA := hs2.mul_left (a ^ 2 * u / 2)
  have hB := (hs2.sub (hs4.mul_left (3 / 4 : ℝ))).mul_left (a * u ^ 2)
  have hC := (((hs2.mul_left (1 / 2 : ℝ)).sub (hs4.mul_left (3 / 4 : ℝ))).add
    (hs8.mul_left (1 / 4 : ℝ))).mul_left (u ^ 3)
  simp_rw [hterm]
  rw [Summable.tsum_add (hA.add hB) hC, Summable.tsum_add hA hB]
  simp_rw [tsum_mul_left]
  rw [Summable.tsum_sub hs2 (hs4.mul_left _),
    Summable.tsum_add ((hs2.mul_left _).sub (hs4.mul_left _)) (hs8.mul_left _),
    Summable.tsum_sub (hs2.mul_left _) (hs4.mul_left _)]
  simp_rw [tsum_mul_left, hsum2, hsum4, hsum8]; norm_num; ring

/-- Left-hand jump formula for `rbUnifVariance` at every dyadic rational
`θ = q * 2 ^ (-L) ∈ (0, 1)`. -/
theorem tendsto_rbUnifVariance_nhdsLT_dyadic {q L : ℕ} (hq : Odd q) (hL : 1 ≤ L)
    (hθ : (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) < 1) :
    Tendsto rbUnifVariance (𝓝[<] ((q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))))
      (𝓝 (rbUnifVariance ((q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) +
        (1 / (7 * (q : ℝ))) * (2 : ℝ) ^ (-(2 * (L : ℤ)) + 1))) := by
  set θ : ℝ := (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ))
  have hθ_pos : 0 < θ := mul_pos (Nat.cast_pos.mpr hq.pos) (by positivity)
  set u : ℝ := (2 : ℝ) ^ (-(L : ℤ))
  set a : ℝ := θ - u
  have hu_pos : 0 < u := by positivity
  have hps_pred : binPartialSum θ (L - 1) = a := by
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
    have hfl : ⌊θ * (2 : ℝ) ^ L⌋₊ = q := by
      have hmul : θ * (2 : ℝ) ^ L = (q : ℝ) := by
        rw [show θ = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) from rfl, mul_assoc, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
      rw [hmul, Nat.floor_natCast]
    have hd : binDigit θ (L - 1) = 1 := by rw [binDigit_def, hL1, hfl, Nat.odd_iff.mp hq]
    have hps_L : binPartialSum θ L = θ := by
      rw [binPartialSum_def, hfl, show θ = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) from rfl,
        div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
    have hsucc := binPartialSum_succ θ hθ_pos.le (L - 1)
    rw [hL1, hd, Nat.cast_one, hps_L] at hsucc
    have hinv : 1 / (2 : ℝ) ^ L = u := by
      rw [show u = (2 : ℝ) ^ (-(L : ℤ)) from rfl, zpow_neg, zpow_natCast, one_div]
    linarith
  have hps_ge : ∀ n : ℕ, L ≤ n → binPartialSum θ n = θ := fun n hn ↦ by
    have hmul : θ * (2 : ℝ) ^ n = ((q * 2 ^ (n - L) : ℕ) : ℝ) := by
      rw [show θ = (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) from rfl, mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show -(L : ℤ) + (n : ℤ) = ((n - L : ℕ) : ℤ) by omega, zpow_natCast]
      push_cast; rfl
    rw [binPartialSum_def, hmul, Nat.floor_natCast, ← hmul, mul_div_cancel_right₀ _ (by positivity)]
  let g : ℕ → ℝ := fun n ↦
    if n < L - 1 then rbVarTerm θ n else if n = L - 1 then 0
    else (θ - u * (1 / 2 : ℝ) ^ (n - L + 1)) * (θ - u * (1 / 2 : ℝ) ^ (n - L)) *
      (u * (1 / 2 : ℝ) ^ (n - L + 1))
  have hg_lt : ∀ {n : ℕ}, n < L - 1 → g n = rbVarTerm θ n := fun hn ↦ by
    dsimp only [g]; split_ifs; rfl
  have hg_pred : g (L - 1) = 0 := by dsimp only [g]; split_ifs <;> first | rfl | omega
  have hg_ge : ∀ {n : ℕ}, L ≤ n →
      g n = (θ - u * (1 / 2 : ℝ) ^ (n - L + 1)) * (θ - u * (1 / 2 : ℝ) ^ (n - L)) *
        (u * (1 / 2 : ℝ) ^ (n - L + 1)) := fun hn ↦ by
    dsimp only [g]; split_ifs <;> first | rfl | omega
  have hbound : ∀ᶠ t in 𝓝[<] θ, ∀ n : ℕ, ‖rbVarTerm t n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    filter_upwards [Ioo_mem_nhdsLT hθ_pos] with t ht n
    exact norm_rbVarTerm_le ht.1.le (ht.2.trans hθ) n
  have hlim_term : ∀ n : ℕ, Tendsto (fun t ↦ rbVarTerm t n) (𝓝[<] θ) (𝓝 (g n)) := by
    intro n
    rcases lt_trichotomy (n + 1) L with hlt | heq | hgt
    · have hev : ∀ᶠ t in 𝓝[<] θ, rbVarTerm t n = rbVarTerm θ n := by
        filter_upwards [eventually_binPartialSum_eq_nhdsLT_of_lt hq hlt,
          eventually_binPartialSum_eq_nhdsLT_of_lt hq (by omega : n < L)] with t h1 h2
        rw [rbVarTerm, h1, h2]; rfl
      rw [hg_lt (by omega)]
      exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm)
    · have hn_eq : n = L - 1 := by omega
      subst hn_eq
      have hev : ∀ᶠ t in 𝓝[<] θ, rbVarTerm t (L - 1) = 0 := by
        filter_upwards [eventually_binPartialSum_eq_nhdsLT_of_lt hq (by omega : L - 1 < L),
          eventually_binPartialSum_eq_nhdsLT_of_le hq (by omega : L ≤ L - 1 + 1)] with t h1 h2
        rw [rbVarTerm, h1, h2, show (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) = θ from rfl, hps_pred,
          show (2 : ℝ) ^ (-((L - 1 + 1 : ℕ) : ℤ)) = u by rw [Nat.sub_add_cancel hL],
          show θ - u = a from rfl, sub_self, mul_zero]
      rw [hg_pred]
      exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm)
    · have hle : L ≤ n := by omega
      have hu_pow : ∀ k : ℕ, (2 : ℝ) ^ (-((L + k : ℕ) : ℤ)) = u * (1 / 2 : ℝ) ^ k := fun k ↦ by
        rw [show u = (2 : ℝ) ^ (-(L : ℤ)) from rfl, Nat.cast_add, neg_add,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        simp_rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      have hev : ∀ᶠ t in 𝓝[<] θ, rbVarTerm t n = g n := by
        filter_upwards [eventually_binPartialSum_eq_nhdsLT_of_le hq hle,
          eventually_binPartialSum_eq_nhdsLT_of_le hq (by omega : L ≤ n + 1)] with t h1 h2
        rw [rbVarTerm, h1, h2, hg_ge hle, show (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) = θ from rfl]
        have hpow1 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = u * (1 / 2 : ℝ) ^ (n - L + 1) := by
          rw [show n + 1 = L + (n - L + 1) by omega, hu_pow]
        have hpow0 : (2 : ℝ) ^ (-(n : ℤ)) = u * (1 / 2 : ℝ) ^ (n - L) := by
          conv_lhs => rw [show n = L + (n - L) by omega]
          exact hu_pow (n - L)
        rw [hpow1, hpow0]; ring
      exact (tendsto_const_nhds (x := g n)).congr' (hev.mono fun t ht ↦ ht.symm)
  have htsum := tendsto_tsum_of_dominated_convergence summable_half_pow_succ hlim_term hbound
  have hg_sum : Summable g := summable_half_pow_succ.of_norm_bounded fun n ↦
    le_of_tendsto (tendsto_norm.comp (hlim_term n)) (hbound.mono fun _ ht ↦ ht n)
  have htail_sum : ∑' m : ℕ, g (m + L) = a ^ 2 * u + a * u ^ 2 + (2 / 7 : ℝ) * u ^ 3 := by
    have heq : ∀ m : ℕ, g (m + L) = (a + u - u * (1 / 2 : ℝ) ^ (m + 1)) *
        (a + u - u * (1 / 2 : ℝ) ^ m) * (u * (1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
      rw [hg_ge (by omega : L ≤ m + L), show m + L - L = m by omega,
        show θ = a + u by dsimp only [a]; ring]
    simp_rw [heq]; exact rbVar_leftTail_tsum a u
  have hprefix_g : ∑ n ∈ Finset.range L, g n = ∑ n ∈ Finset.range (L - 1), rbVarTerm θ n := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ, hg_pred, add_zero]
    exact Finset.sum_congr rfl fun n hn ↦ hg_lt (Finset.mem_range.mp hn)
  have hvar_θ_split : ∑' n : ℕ, rbVarTerm θ n =
      (∑ n ∈ Finset.range (L - 1), rbVarTerm θ n) + (a ^ 2 * u + a * u ^ 2) := by
    rw [← (summable_rbVarTerm hθ_pos.le hθ).sum_add_tsum_nat_add L]
    have hzero_tail : ∀ m : ℕ, rbVarTerm θ (m + L) = 0 := fun m ↦ by
      rw [rbVarTerm, hps_ge (m + L) (by omega), hps_ge (m + L + 1) (by omega), sub_self, mul_zero]
    simp_rw [hzero_tail, tsum_zero, add_zero]
    conv_lhs => rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ]
    congr 1
    rw [rbVarTerm, hps_pred, show L - 1 + 1 = L by omega, hps_ge L le_rfl,
      show θ = a + u by dsimp only [a]; ring]; ring
  have hsum_eq : ∑' n : ℕ, g n = ∑' n : ℕ, rbVarTerm θ n + (2 / 7 : ℝ) * u ^ 3 := by
    rw [← hg_sum.sum_add_tsum_nat_add L, hprefix_g, htail_sum, hvar_θ_split]; ring
  have hinv : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[<] θ) (𝓝 (1 / θ)) :=
    (tendsto_const_nhds.div tendsto_id hθ_pos.ne').mono_left nhdsWithin_le_nhds
  have hprod := hinv.mul htsum
  rw [hsum_eq] at hprod
  have hlim_eq : (1 / θ) * (∑' n : ℕ, rbVarTerm θ n + (2 / 7 : ℝ) * u ^ 3) =
      rbUnifVariance θ + (1 / (7 * (q : ℝ))) * (2 : ℝ) ^ (-(2 * (L : ℤ)) + 1) := by
    rw [rbUnifVariance_def]
    change (1 / θ) * (∑' n : ℕ, rbVarTerm θ n + (2 / 7 : ℝ) * u ^ 3) =
      (1 / θ) * ∑' n : ℕ, rbVarTerm θ n + (1 / (7 * (q : ℝ))) * (2 : ℝ) ^ (-(2 * (L : ℤ)) + 1)
    rw [mul_add]; congr 1
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hpow_id : (2 : ℝ) ^ (-(2 * (L : ℤ)) + 1) = 2 * u ^ 2 := by
      rw [zpow_add₀ h2ne, zpow_one, mul_comm _ (2 : ℝ),
        show -(2 * (L : ℤ)) = -(L : ℤ) + -(L : ℤ) by ring, zpow_add₀ h2ne, ← sq]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
    have hu_ne : u ≠ 0 := hu_pos.ne'
    rw [hpow_id, show θ = (q : ℝ) * u from rfl]; field_simp
  rw [hlim_eq] at hprod
  have hfun : rbUnifVariance = fun t ↦ (1 / t) * ∑' n : ℕ, rbVarTerm t n := rfl
  rw [hfun]; exact hprod

private lemma two_zpow_neg_succ (k : ℕ) : (2 : ℝ) ^ (-(k + 1 : ℤ)) = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast, one_div, inv_pow]

/-- The real value `∑' k, if b k then 2 ^ (-(k + 1 : ℤ)) else 0` of a binary sequence
`b : ℕ → Bool`. -/
def binarySeqVal (b : ℕ → Bool) : ℝ := ∑' k : ℕ, if b k then (2 : ℝ) ^ (-(k + 1 : ℤ)) else 0

/-- Unfolding lemma for `binarySeqVal`. -/
theorem binarySeqVal_def (b : ℕ → Bool) :
    binarySeqVal b = ∑' k : ℕ, if b k then (2 : ℝ) ^ (-(k + 1 : ℤ)) else 0 := rfl

/-- Normalized binary mixture weight sequence in `ℓ¹(ℕ, ℝ)` attached to a coin-flip sequence
`b : ℕ → Bool`. -/
def binaryWeightMap (b : ℕ → Bool) : lp (fun _ : ℕ ↦ ℝ) 1 := by
  let f : ℕ → ℝ := fun n ↦ (if b n then (2 : ℝ) ^ (-(n + 1 : ℤ)) else 0) / binarySeqVal b
  refine ⟨f, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mpr ?_⟩
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have hs : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).summable.mul_left (1 / 2 : ℝ)
  refine (hs.mul_right |binarySeqVal b|⁻¹).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  dsimp only [f]; rw [div_eq_mul_inv, abs_mul, abs_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (abs_nonneg _))
  split_ifs
  · rw [abs_of_nonneg (by positivity), zpow_neg, ← Nat.cast_add_one, zpow_natCast, one_div, inv_pow]
  · simp only [abs_zero]; positivity

/-- Evaluation lemma for `binaryWeightMap`. -/
@[simp]
theorem binaryWeightMap_apply (b : ℕ → Bool) (n : ℕ) :
    binaryWeightMap b n = (if b n then (2 : ℝ) ^ (-(n + 1 : ℤ)) else 0) / binarySeqVal b := rfl

/-- Continuity of `binarySeqVal` with respect to the product topology on `ℕ → Bool`. -/
lemma continuous_binarySeqVal : Continuous binarySeqVal := by
  refine continuous_tsum (fun k ↦ ?_) summable_half_pow_succ fun k b ↦ ?_
  · exact (continuous_of_discreteTopology (f := fun x : Bool ↦
      if x then (2 : ℝ) ^ (-(k + 1 : ℤ)) else 0)).comp (continuous_apply k)
  · split_ifs
    · rw [Real.norm_of_nonneg (by positivity), two_zpow_neg_succ]
    · simp only [norm_zero]; positivity

/-- Positivity of `binarySeqVal b` whenever at least one coordinate of `b` is `true`. -/
lemma binarySeqVal_pos_of_exists {b : ℕ → Bool} (hb : ∃ n : ℕ, b n = true) :
    0 < binarySeqVal b := by
  obtain ⟨n, hn⟩ := hb
  have hsum : Summable (fun k : ℕ ↦ if b k then (2 : ℝ) ^ (-(k + 1 : ℤ)) else 0) :=
    summable_half_pow_succ.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
      split_ifs; exacts [(two_zpow_neg_succ k).le, by positivity]
  have hle := hsum.le_tsum n (fun _ _ ↦ by split_ifs <;> positivity)
  rw [show (if b n = true then (2 : ℝ) ^ (-(n + 1 : ℤ)) else 0) = (2 : ℝ) ^ (-(n + 1 : ℤ)) by
    simp [hn]] at hle
  exact lt_of_lt_of_le (by positivity) hle

/-- The set of nonzero binary sequences `{b : ℕ → Bool | ∃ n, b n = true}` is open in the product
topology. -/
theorem isOpen_nonzero_binarySeq : IsOpen {b : ℕ → Bool | ∃ n : ℕ, b n = true} := by
  rw [show {b : ℕ → Bool | ∃ n : ℕ, b n = true} =
      ⋃ n : ℕ, (fun b : ℕ → Bool ↦ b n) ⁻¹' {true} by ext b; simp]
  exact isOpen_iUnion fun n ↦ (isOpen_discrete {true}).preimage (continuous_apply n)

/-- Continuity of `binaryWeightMap` on the open set `{b : ℕ → Bool | ∃ n, b n = true}` into
`lp (fun _ : ℕ ↦ ℝ) 1`. -/
theorem continuousOn_binaryWeightMap_pi :
    ContinuousOn binaryWeightMap {b : ℕ → Bool | ∃ n : ℕ, b n = true} := by
  intro b₀ hb₀
  have hpos : 0 < binarySeqVal b₀ := binarySeqVal_pos_of_exists hb₀
  have hball : ∀ᶠ b in 𝓝 b₀, binarySeqVal b₀ / 2 < binarySeqVal b :=
    continuous_binarySeqVal.continuousAt.eventually (lt_mem_nhds (by linarith))
  let B : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) ^ (n + 1) / (binarySeqVal b₀ / 2) + (1 / 2 : ℝ) ^ (n + 1) / binarySeqVal b₀
  have hB_sum : Summable B :=
    (summable_half_pow_succ.div_const _).add (summable_half_pow_succ.div_const _)
  have hbound : ∀ᶠ b in 𝓝 b₀, ∀ n : ℕ,
      ‖‖binaryWeightMap b n - binaryWeightMap b₀ n‖‖ ≤ B n := by
    filter_upwards [hball] with b hb n; rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [binaryWeightMap_apply, Real.norm_eq_abs, abs_div,
        abs_of_pos (lt_trans (by positivity) hb)]
      refine div_le_div₀ (by positivity) ?_ (by positivity) hb.le
      split_ifs
      · rw [abs_of_nonneg (by positivity), two_zpow_neg_succ]
      · simp only [abs_zero]; positivity
    · rw [binaryWeightMap_apply, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      split_ifs
      · rw [abs_of_nonneg (by positivity), two_zpow_neg_succ]
      · simp only [abs_zero]; positivity
  have hlim_n : ∀ n : ℕ,
      Tendsto (fun b : ℕ → Bool ↦ ‖binaryWeightMap b n - binaryWeightMap b₀ n‖)
        (𝓝 b₀) (𝓝 (0 : ℝ)) := fun n ↦ by
    have hnum : Continuous fun b : ℕ → Bool ↦ if b n then (2 : ℝ) ^ (-(n + 1 : ℤ)) else 0 :=
      (continuous_of_discreteTopology (f := fun x : Bool ↦
        if x then (2 : ℝ) ^ (-(n + 1 : ℤ)) else 0)).comp (continuous_apply n)
    have hcoord : ContinuousAt (fun b : ℕ → Bool ↦ binaryWeightMap b n) b₀ := by
      simp only [binaryWeightMap_apply]
      exact hnum.continuousAt.div continuous_binarySeqVal.continuousAt hpos.ne'
    simpa only [sub_self, norm_zero] using (hcoord.sub_const (binaryWeightMap b₀ n)).norm
  have htsum := tendsto_tsum_of_dominated_convergence hB_sum hlim_n hbound
  rw [tsum_zero] at htsum
  have hnorm_eq : ∀ b : ℕ → Bool,
      ‖binaryWeightMap b - binaryWeightMap b₀‖ =
        ∑' n : ℕ, ‖binaryWeightMap b n - binaryWeightMap b₀ n‖ := fun b ↦ by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, lp.coeFn_sub, Pi.sub_apply]
  simp_rw [← hnorm_eq] at htsum
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr htsum).mono_left nhdsWithin_le_nhds

/-- Continuity of `binaryWeightMap` restricted to the subtype of nonzero coin sequences
`{b : ℕ → Bool // ∃ n, b n = true}` into `lp (fun _ : ℕ ↦ ℝ) 1`. -/
theorem continuous_binaryWeightMap_pi :
    Continuous (fun b : {b : ℕ → Bool // ∃ n, b n = true} ↦ binaryWeightMap b.1) :=
  continuousOn_iff_continuous_domRestrict.mp continuousOn_binaryWeightMap_pi

end Papers.arxiv_2206_11094
