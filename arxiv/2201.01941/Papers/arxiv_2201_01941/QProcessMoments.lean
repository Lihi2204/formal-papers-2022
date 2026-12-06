module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2201_01941.QProcessKolmogorov

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moment Structure, Variance Repair, and Mean Asymptotics of the Markov Q-Process

This module formalizes the moment analysis and classification properties in Section 4.2
(`main.tex` lines 1230–1268, Eq. (4.15), mean asymptotics as $t \to \infty$, and the variance
structure) of Azam A. Imomov's paper *"On conditioned limit structure of the Markov Branching
Process without finite second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.01941».HasFiniteMQPMean`,
  `Papers.«arxiv-2201.01941».mqpInfinitesimalMean`,
  `Papers.«arxiv-2201.01941».mqpInfinitesimalMean_pos`,
  `Papers.«arxiv-2201.01941».hasDerivWithinAt_mqpInfinitesimalPGF_one`: finite infinitesimal
  first-moment condition $\sum_{j = 0}^\infty j \lambda_j < \infty$, infinitesimal mean
  $\alpha = g'(1^-) = \sum_{j = 0}^\infty j \lambda_j > 0$, and left-derivative identification at
  $s = 1$.
- `Papers.«arxiv-2201.01941».hasSum_mul_mqpTransitionProb`,
  `Papers.«arxiv-2201.01941».tsum_mul_mqpTransitionProb_eq`: exact first-moment formula
  $\mathbb{E}_i W(t) = (i - 1)\beta^t + \mathbb{E}_1 W(t)$ (Eq. (4.15)) in both the restrictive
  ($\beta < 1$) and explosive ($\beta = 1$) regimes.
- `Papers.«arxiv-2201.01941».isEquivalent_tsum_mul_mqpTransitionProb_atTop`,
  `Papers.«arxiv-2201.01941».tendsto_tsum_mul_mqpTransitionProb_atTop`: long-time linear growth
  $\mathbb{E}_i W(t) \sim \alpha t$ in the explosive regime and convergence
  $\mathbb{E}_i W(t) \to 1 + \alpha / |\ln \beta|$ in the restrictive regime.
- `Papers.«arxiv-2201.01941».mqpVariance_formula_counterexample`,
  `Papers.«arxiv-2201.01941».tsum_sq_sub_mean_mqpTransitionProb_eq`: counterexample on
  `binaryMBPRates 1 1` at $i = 1, t = 1$ ($\mathrm{Var}_1 W(1) = 4 \ne 2 = \alpha \cdot 1 \cdot 1$)
  showing that the printed variance display omits $I''(t; 1^-)$, together with the exact repaired
  variance formula under $\sum_{j = 0}^\infty j^2 \lambda_j < \infty$.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 4.2
  (`lines 1230–1268`):
  - Infinitesimal mean $\alpha = g'(1)$: `HasFiniteMQPMean`, `hasFiniteMQPMean_def`,
    `hasFiniteMQPMean_iff`, `mqpInfinitesimalMean`, `mqpInfinitesimalMean_def`,
    `mqpInfinitesimalMean_pos`, `hasDerivWithinAt_mqpInfinitesimalPGF_one`.
  - First moment Eq. (4.15): `hasSum_mul_mqpTransitionProb`, `tsum_mul_mqpTransitionProb_eq`.
  - Long-time mean asymptotics (`lines 1257–1266`):
    `isEquivalent_tsum_mul_mqpTransitionProb_atTop`, `tendsto_tsum_mul_mqpTransitionProb_atTop`.
  - Variance structure (`lines 1245–1255`): `mqpVariance_formula_counterexample`,
    `tsum_sq_sub_mean_mqpTransitionProb_eq`.

## Formalization notes

- In the unnumbered variance display following Eq. (4.15) (`main.tex` lines 1245–1255),
  differentiating $G_i(t; s) = s \widehat{F}(t; s)^{i - 1} \exp(I(t; s))$ twice at $s = 1^-$
  requires $\sum_{j = 0}^\infty j^2 \lambda_j < \infty$ and contributes the strictly positive
  term $I''(t; 1^-) = \frac{1}{2} I'(t; 1^-)^2 + \sigma_2 \int_0^t \beta^{2 \tau}\,d\tau$ where
  $\sigma_2 = \sum_{j = 0}^\infty (j - 1)(j - 2)\lambda_j$. Even for critical binary branching
  (`binaryMBPRates 1 1`, where $\sigma_2 = 0$, $\beta = 1$, $\alpha = 2$) at $i = 1, t = 1$,
  $\mathrm{Var}_1 W(1) = 4 \ne 2 = \alpha i t$ (`mqpVariance_formula_counterexample`); the exact
  repaired identity is proved in `tsum_sq_sub_mean_mqpTransitionProb_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Infinitesimal mean $\alpha = g'(1^-)$ and Carathéodory series slopes -/

/-- Finite first-moment condition $\sum_{j = 0}^\infty j |\lambda_j| < \infty$ (equivalently
`Summable (fun j : ℕ ↦ (j : ℝ) * mqpIntensity a j)`) for the MQP evolution intensities. -/
def HasFiniteMQPMean (a : ℕ → ℝ) : Prop :=
  Summable (fun j : ℕ ↦ (j : ℝ) * mqpIntensity a j)

/-- Definitional unfolding of `HasFiniteMQPMean`. -/
theorem hasFiniteMQPMean_def (a : ℕ → ℝ) :
    HasFiniteMQPMean a = Summable (fun j : ℕ ↦ (j : ℝ) * mqpIntensity a j) := by rfl

@[simp, grind =]
theorem hasFiniteMQPMean_iff (a : ℕ → ℝ) :
    HasFiniteMQPMean a ↔ Summable (fun j : ℕ ↦ (j : ℝ) * mqpIntensity a j) := by rfl

/-- Infinitesimal drift parameter $\alpha = \sum_{j = 0}^\infty j \lambda_j = g'(1^-)$ of the
Markov Q-process. -/
noncomputable def mqpInfinitesimalMean (a : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * mqpIntensity a j

/-- Definitional unfolding of `mqpInfinitesimalMean`. -/
theorem mqpInfinitesimalMean_def (a : ℕ → ℝ) :
    mqpInfinitesimalMean a = ∑' j : ℕ, (j : ℝ) * mqpIntensity a j := by rfl

private lemma pow_sub_one_eq_mul_sum (s : ℝ) (k : ℕ) :
    s ^ k - 1 = (s - 1) * ∑ r ∈ Finset.range k, s ^ r := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring

private lemma hasSum_sub_one_mul_mqpIntensity {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) - 1) * mqpIntensity a j) (mqpInfinitesimalMean a) := by
  have hms : HasSum (fun j : ℕ ↦ (j : ℝ) * mqpIntensity a j) (mqpInfinitesimalMean a) := by
    rw [mqpInfinitesimalMean_def]; exact ((hasFiniteMQPMean_iff a).mp hm).hasSum
  have h0 : HasSum (mqpIntensity a) 0 :=
    tsum_mqpIntensity ha ▸ (summable_mqpIntensity ha).hasSum
  have hsub := hms.sub h0
  rw [sub_zero] at hsub
  exact hsub.congr_fun fun j ↦ by ring

/-- Strict positivity $\alpha = \sum_{j = 0}^\infty j \lambda_j > 0$ of the MQP infinitesimal mean
under `HasFiniteBranchingMean a` and `HasFiniteMQPMean a`. -/
theorem mqpInfinitesimalMean_pos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) : 0 < mqpInfinitesimalMean a := by
  have hs := hasSum_sub_one_mul_mqpIntensity ha hm
  obtain ⟨m, hm2, ham⟩ := ha.isMarkovBranchingRates.exists_ge_two_pos
  have hnn : ∀ j : ℕ, 0 ≤ ((j : ℝ) - 1) * mqpIntensity a j := fun j ↦ by
    rcases j with _ | _ | k
    · simp
    · simp
    · exact mul_nonneg (by push_cast; linarith) (mqpIntensity_nonneg_of_ne_one ha (by omega))
  have hm_pos : 0 < ((m : ℝ) - 1) * mqpIntensity a m := by
    have hq := mbpExtinctionProb_pos ha.isMarkovBranchingRates
    have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    rw [mqpIntensity_of_ge_two a hm2]
    exact mul_pos (by linarith) (mul_pos (mul_pos (by linarith) (pow_pos hq _)) ham)
  rw [← hs.tsum_eq]
  exact hm_pos.trans_le (hs.summable.le_tsum m fun j _ ↦ hnn j)

private lemma caratheodory_power_series {d : ℕ → ℝ}
    (hd : Summable (fun k : ℕ ↦ (k : ℝ) * |d k|)) :
    ∃ Φ : ℝ → ℝ, ContinuousOn Φ (Icc (-1 : ℝ) 1) ∧
      Φ 1 = (∑' k : ℕ, (k : ℝ) * d k) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, |Φ s| ≤ ∑' k : ℕ, (k : ℝ) * |d k|) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1,
        (∑' k : ℕ, d k * s ^ k) - (∑' k : ℕ, d k) = (s - 1) * Φ s) ∧
      HasDerivWithinAt (fun s : ℝ ↦ ∑' k : ℕ, d k * s ^ k)
        (∑' k : ℕ, (k : ℝ) * d k) (Icc (0 : ℝ) 1) 1 := by
  have hd_abs : Summable (fun k : ℕ ↦ |d k|) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Nat.le_add_left 1 k))
      ((summable_nat_add_iff 1).mpr hd)
  let term : ℕ → ℝ → ℝ := fun k s ↦ d k * ∑ r ∈ Finset.range k, s ^ r
  have hterm_le : ∀ k : ℕ, ∀ s ∈ Icc (-1 : ℝ) 1, ‖term k s‖ ≤ (k : ℝ) * |d k| := fun k s hs ↦ by
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ r ∈ Finset.range k, s ^ r|
        ≤ ∑ r ∈ Finset.range k, |s ^ r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) (abs_le.mpr hs)
      _ = (k : ℝ) := by simp
  let Φ : ℝ → ℝ := fun s ↦ ∑' k : ℕ, term k s
  have hΦ_cont : ContinuousOn Φ (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun k ↦ continuousOn_const.mul
      (by fun_prop : ContinuousOn (fun s : ℝ ↦ ∑ r ∈ Finset.range k, s ^ r) (Icc (-1) 1)))
      hd hterm_le
  have hΦ_one : Φ 1 = ∑' k : ℕ, (k : ℝ) * d k := by
    dsimp only [Φ, term]; refine tsum_congr fun k ↦ ?_; simp [mul_comm]
  have hΦ_bdd : ∀ s ∈ Icc (-1 : ℝ) 1, |Φ s| ≤ ∑' k : ℕ, (k : ℝ) * |d k| := fun s hs ↦ by
    have hsm : Summable (fun k : ℕ ↦ term k s) :=
      Summable.of_norm_bounded hd fun k ↦ hterm_le k s hs
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsm.norm).trans
      (hsm.norm.tsum_le_tsum (fun k ↦ hterm_le k s hs) hd)
  have hΦ_eq : ∀ s ∈ Icc (-1 : ℝ) 1,
      (∑' k : ℕ, d k * s ^ k) - (∑' k : ℕ, d k) = (s - 1) * Φ s := fun s hs ↦ by
    have hs1 : HasSum (fun k : ℕ ↦ d k * s ^ k) (∑' k : ℕ, d k * s ^ k) :=
      (Summable.of_norm_bounded hd_abs fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ (abs_nonneg s) (abs_le.mpr hs))).hasSum
    have hs0 : HasSum d (∑' k : ℕ, d k) := hd_abs.of_abs.hasSum
    have hsΦ : HasSum (fun k : ℕ ↦ (s - 1) * term k s) ((s - 1) * Φ s) :=
      ((Summable.of_norm_bounded hd fun k ↦ hterm_le k s hs).hasSum).mul_left (s - 1)
    refine (hs1.sub hs0).unique (hsΦ.congr_fun fun k ↦ ?_)
    dsimp only [term]
    calc d k * s ^ k - d k = d k * (s ^ k - 1) := by ring
      _ = d k * ((s - 1) * ∑ r ∈ Finset.range k, s ^ r) := by rw [pow_sub_one_eq_mul_sum]
      _ = (s - 1) * (d k * ∑ r ∈ Finset.range k, s ^ r) := by ring
  have hd_one : HasDerivWithinAt (fun s : ℝ ↦ ∑' k : ℕ, d k * s ^ k)
      (∑' k : ℕ, (k : ℝ) * d k) (Icc (0 : ℝ) 1) 1 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hc1 : ContinuousWithinAt Φ (Icc 0 1 \ {1}) 1 :=
      ((hΦ_cont 1 ⟨by norm_num, le_rfl⟩).mono fun x hx ↦ ⟨by linarith [hx.1.1], hx.1.2⟩)
    rw [ContinuousWithinAt, hΦ_one] at hc1
    refine hc1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    have hsub := hΦ_eq s ⟨by linarith [hs.1.1], hs.1.2⟩
    simp only [one_pow, mul_one] at hsub ⊢
    rw [hsub, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs.2)]
  exact ⟨Φ, hΦ_cont, hΦ_one, hΦ_bdd, hΦ_eq, hd_one⟩

private lemma mqpReduced_caratheodory {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) :
    ∃ Φ : ℝ → ℝ, ContinuousOn Φ (Icc (-1 : ℝ) 1) ∧
      Φ 1 = mqpInfinitesimalMean a ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, |Φ u| ≤ mqpInfinitesimalMean a) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, mqpReducedInfinitesimalPGF a u = (u - 1) * Φ u) ∧
      HasDerivWithinAt (mqpReducedInfinitesimalPGF a) (mqpInfinitesimalMean a)
        (Icc (0 : ℝ) 1) 1 := by
  have hsub := hasSum_sub_one_mul_mqpIntensity ha hm
  have hd_summ : Summable (fun k : ℕ ↦ (k : ℝ) * |mqpIntensity a (k + 1)|) := by
    refine ((summable_nat_add_iff 1).mpr hsub.summable).congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      abs_of_nonneg (mqpIntensity_nonneg_of_ne_one ha (by omega))]
  obtain ⟨Φ, hΦ_cont, hΦ_one, hΦ_bdd, hΦ_eq, hd_one⟩ := caratheodory_power_series hd_summ
  have hval : (∑' k : ℕ, (k : ℝ) * mqpIntensity a (k + 1)) = mqpInfinitesimalMean a := by
    have hs1 := (hasSum_nat_add_iff' 1).mpr hsub
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_sub, mqpIntensity_zero, mul_zero,
      sub_zero] at hs1
    exact (hs1.congr_fun fun k ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]).tsum_eq
  have hval_abs : (∑' k : ℕ, (k : ℝ) * |mqpIntensity a (k + 1)|) = mqpInfinitesimalMean a := by
    rw [← hval]; refine tsum_congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    rw [abs_of_nonneg (mqpIntensity_nonneg_of_ne_one ha (by omega))]
  have htsum_eq : ∀ u ∈ Icc (0 : ℝ) 1,
      mqpReducedInfinitesimalPGF a u = ∑' k : ℕ, mqpIntensity a (k + 1) * u ^ k := fun u hu ↦ by
    have hs_u := (hasSum_nat_add_iff' 1).mpr
      (hasSum_mqpReducedInfinitesimalPGF ha ⟨by linarith [hu.1], hu.2⟩)
    simp only [Finset.sum_range_one, mqpIntensity_zero, zero_mul, sub_zero,
      Nat.add_sub_cancel] at hs_u
    exact hs_u.tsum_eq.symm
  refine ⟨Φ, hΦ_cont, hΦ_one.trans hval, fun u hu ↦ hval_abs ▸ hΦ_bdd u hu,
    fun u hu ↦ ?_, ?_⟩
  · have h := hΦ_eq u ⟨by linarith [hu.1], hu.2⟩
    have h1 := htsum_eq 1 ⟨zero_le_one, le_rfl⟩
    simp only [mqpReducedInfinitesimalPGF_one, one_pow, mul_one] at h1
    rwa [← htsum_eq u hu, ← h1, sub_zero] at h
  · rw [hval] at hd_one
    exact hd_one.congr htsum_eq (htsum_eq 1 ⟨zero_le_one, le_rfl⟩)

/-- Left-hand derivative $g'(1^-) = h'(1^-) = \alpha$ of `mqpInfinitesimalPGF` and
`mqpReducedInfinitesimalPGF` on $[0, 1]$. -/
theorem hasDerivWithinAt_mqpInfinitesimalPGF_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) :
    HasDerivWithinAt (mqpReducedInfinitesimalPGF a) (mqpInfinitesimalMean a) (Icc (0 : ℝ) 1) 1 ∧
    HasDerivWithinAt (mqpInfinitesimalPGF a) (mqpInfinitesimalMean a) (Icc (0 : ℝ) 1) 1 := by
  obtain ⟨_, _, _, _, _, hd_h⟩ := mqpReduced_caratheodory ha hm
  have hd_g : HasDerivWithinAt (mqpInfinitesimalPGF a) (mqpInfinitesimalMean a)
      (Icc (0 : ℝ) 1) 1 := by
    have hmul : HasDerivWithinAt (id * mqpReducedInfinitesimalPGF a)
        (mqpInfinitesimalMean a) (Icc (0 : ℝ) 1) 1 :=
      ((hasDerivWithinAt_id (1 : ℝ) (Icc 0 1)).mul hd_h).congr_deriv
        (by simp [mqpReducedInfinitesimalPGF_one])
    exact hmul.congr (fun s hs ↦ (mqpInfinitesimalPGF_eq ha ⟨by linarith [hs.1], hs.2⟩).2)
      (mqpInfinitesimalPGF_eq ha ⟨by norm_num, le_rfl⟩).2
  exact ⟨hd_h, hd_g⟩

/-! ### 2. Monotone PGF left-derivative lemma and first moment Eq. (4.15) -/

private lemma hasSum_mul_of_hasDerivWithinAt_tsum {c : ℕ → ℝ} {S L : ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hcS : HasSum c S)
    (hd : HasDerivWithinAt (fun s : ℝ ↦ ∑' k : ℕ, c k * s ^ k) L (Icc 0 1) 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * c k) L := by
  let u : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hu_lt : ∀ n, u n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hu_mono : Monotone u := fun _ _ hnm ↦ sub_le_sub_left
    (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)) 1
  have hu_lim : Tendsto u atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  let g : ℕ → ℕ → ℝ := fun n k ↦ c k * ∑ r ∈ Finset.range k, (u n) ^ r
  have hg_nn : ∀ n k, 0 ≤ g n k := fun n k ↦
    mul_nonneg (hc0 k) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hu_nn n) _)
  have hg_mono : ∀ k, Monotone (fun n ↦ g n k) := fun k _ _ hnm ↦
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (hu_nn _) (hu_mono hnm) _) (hc0 k)
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * c k
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hc0 k)
  have hg_iSup : ∀ k, (⨆ n : ℕ, ENNReal.ofReal (g n k)) = ENNReal.ofReal (f k) := fun k ↦ by
    have hsum_lim : ∀ m : ℕ, Tendsto (fun n ↦ ∑ r ∈ Finset.range m, (u n) ^ r)
        atTop (𝓝 (m : ℝ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ r ih =>
        simp_rw [Finset.sum_range_succ]; rw [Nat.cast_add, Nat.cast_one]
        exact ih.add (by simpa using hu_lim.pow r)
    exact tendsto_nhds_unique
      (tendsto_atTop_iSup fun _ _ hnm ↦ ENNReal.ofReal_le_ofReal (hg_mono k hnm))
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (by simpa [g, f, mul_comm (c k)] using (tendsto_const_nhds (x := c k)).mul (hsum_lim k)))
  have hg_sum : ∀ n, HasSum (g n) ((S - ∑' k : ℕ, c k * (u n) ^ k) / (1 - u n)) := fun n ↦ by
    have hu_abs : |u n| ≤ 1 := abs_le.mpr ⟨by linarith [hu_nn n], (hu_lt n).le⟩
    have hsu : HasSum (fun k : ℕ ↦ c k * (u n) ^ k) (∑' k : ℕ, c k * (u n) ^ k) :=
      (Summable.of_norm_bounded hcS.summable fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 k), abs_pow]
        exact mul_le_of_le_one_right (hc0 k) (pow_le_one₀ (abs_nonneg _) hu_abs)).hasSum
    refine ((hcS.sub hsu).div_const (1 - u n)).congr_fun fun k ↦ ?_
    dsimp only [g]
    have h1 : c k - c k * (u n) ^ k = c k * (1 - u n) * ∑ r ∈ Finset.range k, (u n) ^ r := by
      have hp := pow_sub_one_eq_mul_sum (u n) k
      calc c k - c k * (u n) ^ k = -c k * ((u n) ^ k - 1) := by ring
        _ = -c k * ((u n - 1) * ∑ r ∈ Finset.range k, (u n) ^ r) := by rw [hp]
        _ = c k * (1 - u n) * ∑ r ∈ Finset.range k, (u n) ^ r := by ring
    rw [h1, mul_assoc, mul_comm (1 - u n), ← mul_assoc,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hu_lt n).ne')]
  have hsl : Tendsto (fun n ↦ (S - ∑' k : ℕ, c k * (u n) ^ k) / (1 - u n)) atTop (𝓝 L) := by
    have hcomp := (hasDerivWithinAt_iff_tendsto_slope.mp hd).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Filter.Eventually.of_forall fun n ↦ ⟨⟨hu_nn n, (hu_lt n).le⟩, (hu_lt n).ne⟩))
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [slope_def_field]; simp only [one_pow, mul_one, hcS.tsum_eq]
    rw [show u n - 1 = -(1 - u n) by ring,
      show (∑' k : ℕ, c k * (u n) ^ k) - S = -(S - ∑' k : ℕ, c k * (u n) ^ k) by ring,
      neg_div_neg_eq]
  have hL_nn : 0 ≤ L := ge_of_tendsto hsl (Filter.Eventually.of_forall fun n ↦ by
    rw [← (hg_sum n).tsum_eq]; exact tsum_nonneg (hg_nn n))
  have hd_lim : Tendsto (fun n ↦ ∑' k : ℕ, ENNReal.ofReal (g n k)) atTop
      (𝓝 (ENNReal.ofReal L)) := by
    refine ((ENNReal.continuous_ofReal.tendsto L).comp hsl).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hg_nn n) (hg_sum n).summable, (hg_sum n).tsum_eq]
  have htsum_enn : (∑' k : ℕ, ENNReal.ofReal (f k)) = ENNReal.ofReal L := by
    simp_rw [← hg_iSup, ← MeasureTheory.lintegral_count]
    rw [MeasureTheory.lintegral_iSup (fun _ ↦ measurable_of_countable _)
      (fun _ _ hnm k ↦ ENNReal.ofReal_le_ofReal (hg_mono k hnm))]
    simp_rw [MeasureTheory.lintegral_count]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hnm ↦
      tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hg_mono k hnm)) hd_lim
  have hsumm_f : Summable f := (NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp (htsum_enn ▸ ENNReal.ofReal_ne_top))).congr
    fun k ↦ Real.coe_toNNReal (f k) (hf_nn k)
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hsumm_f] at htsum_enn
  have htr := congrArg ENNReal.toReal htsum_enn
  rw [ENNReal.toReal_ofReal (tsum_nonneg hf_nn), ENNReal.toReal_ofReal hL_nn] at htr
  exact htr ▸ hsumm_f.hasSum

private lemma integral_rpow_of_mem_Ioc {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, b ^ τ = if b < 1 then (1 - b ^ t) / |Real.log b| else t := by
  split_ifs with hlt
  · have hlog_neg : Real.log b < 0 := Real.log_neg hb0 hlt
    have hlog_ne : Real.log b ≠ 0 := hlog_neg.ne
    let F : ℝ → ℝ := fun τ ↦ b ^ τ / Real.log b
    have hFd : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt F (b ^ τ) τ := fun τ _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.log b) / Real.log b) (b ^ τ) τ := by
        have h1 := (((hasDerivAt_id τ).mul_const (Real.log b)).exp).div_const (Real.log b)
        exact h1.congr_deriv (by
          simp only [id_eq, one_mul, Real.rpow_def_of_pos hb0,
            mul_comm (Real.log b) τ, mul_div_cancel_right₀ _ hlog_ne])
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [F]; rw [Real.rpow_def_of_pos hb0, mul_comm])
    have hcont : Continuous (fun τ : ℝ ↦ b ^ τ) :=
      continuous_const.rpow continuous_id fun _ ↦ Or.inl hb0.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hcont.intervalIntegrable 0 t)]
    dsimp only [F]; rw [Real.rpow_zero, abs_of_neg hlog_neg]; field_simp [hlog_ne]; ring
  · have hb_eq : b = 1 := le_antisymm hb1 (not_lt.mp hlt)
    subst hb_eq; simp

private lemma continuousOn_mbpScaledPGF_right {a : ℕ → ℝ} (har : IsMarkovBranchingRates a)
    (τ : ℝ) : ContinuousOn (mbpScaledPGF a τ) (Icc (-1 : ℝ) 1) := by
  have hc : ContinuousOn (mbpPGF a τ) (Icc (-1 : ℝ) 1) := by
    have hs1 : Summable (fun j : ℕ ↦ mbpTransitionProb a 1 j τ) :=
      (summable_mbpSingleProb har τ).congr fun j ↦ (mbpTransitionProb_one_ancestor har j τ).symm
    have hcs : ContinuousOn (fun s : ℝ ↦ ∑' j : ℕ, mbpTransitionProb a 1 j τ * s ^ j)
        (Icc (-1 : ℝ) 1) :=
      continuousOn_tsum (fun j ↦ continuousOn_const.mul (continuousOn_pow j)) hs1
        (fun j s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mbpTransitionProb_nonneg a 1 j τ), abs_pow]
          exact mul_le_of_le_one_right (mbpTransitionProb_nonneg a 1 j τ)
            (pow_le_one₀ (abs_nonneg s) (abs_le.mpr hs)))
    exact hcs.congr fun s hs ↦ mbpPGF_eq_tsum har τ (abs_le.mpr hs)
  rw [funext (mbpScaledPGF_apply a τ)]
  exact (hc.comp (continuous_const.mul continuous_id).continuousOn fun s hs ↦ by
    have hq0 := (mbpExtinctionProb_pos har).le
    refine abs_le.mp ((abs_mul _ _).trans_le ?_)
    rw [abs_of_nonneg hq0]
    exact (mul_le_of_le_one_right hq0 (abs_le.mpr hs)).trans
      (mbpExtinctionProb_le_one har)).div_const _

private lemma continuousOn_mqpReducedInfinitesimalPGF_Icc {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) :
    ContinuousOn (mqpReducedInfinitesimalPGF a) (Icc (-1 : ℝ) 1) := by
  have har := ha.isMarkovBranchingRates
  have hq0 := (mbpExtinctionProb_pos har).le
  rw [funext (mqpReducedInfinitesimalPGF_def a)]
  exact ((continuousOn_mbpInfinitesimalPGFDeriv ha).comp
    (continuous_const.mul continuous_id).continuousOn fun s hs ↦ by
      refine abs_le.mp ((abs_mul _ _).trans_le ?_)
      rw [abs_of_nonneg hq0]
      exact (mul_le_of_le_one_right hq0 (abs_le.mpr hs)).trans
        (mbpExtinctionProb_le_one har)).sub continuousOn_const

private lemma continuousOn_mbpScaledPGF_Icc_time {a : ℕ → ℝ} (har : IsMarkovBranchingRates a)
    (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun τ : ℝ ↦ mbpScaledPGF a τ s) (Icc 0 t) := fun τ hτ ↦
  (hasDerivWithinAt_mbpScaledPGF_Ici har hτ.1
    ⟨by linarith [hs.1], hs.2⟩).continuousWithinAt.mono fun _ hw ↦ hw.1

private lemma continuousOn_exp_integral_mqpReduced {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun τ : ℝ ↦
      Real.exp (∫ v in (0 : ℝ)..τ, mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s)))
      (Icc 0 t) := by
  have har := ha.isMarkovBranchingRates
  have hψ_c : Continuous (fun v : ℝ ↦
      mqpReducedInfinitesimalPGF a (mbpScaledPGF a (max v 0) s)) :=
    (continuousOn_mqpReducedInfinitesimalPGF_Icc ha).comp_continuous
      ((ContinuousOn.comp_continuous (fun v hv ↦
        (hasDerivWithinAt_mbpScaledPGF_Ici har hv ⟨by linarith [hs.1], hs.2⟩).continuousWithinAt)
        (continuous_id.max continuous_const) fun x ↦ le_max_right x 0))
      fun x ↦ abs_le.mp (abs_mbpScaledPGF_le_one ha (le_max_right x 0)
        (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩))
  have hprim : Continuous (fun τ : ℝ ↦ Real.exp (∫ v in (0 : ℝ)..τ,
      mqpReducedInfinitesimalPGF a (mbpScaledPGF a (max v 0) s))) :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun τ ↦
      (intervalIntegral.integral_hasDerivAt_right (hψ_c.intervalIntegrable 0 τ)
        (hψ_c.stronglyMeasurableAtFilter _ _) hψ_c.continuousAt).continuousAt)
  refine hprim.continuousOn.congr fun τ hτ ↦ ?_
  dsimp only [Function.comp_apply]; congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv ↦ ?_)
  rw [uIoc_of_le hτ.1] at hv; rw [max_eq_left hv.1.le]

private lemma integral_mqpReduced_one_eq_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ 1) = 0 := by
  refine (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)).trans
    intervalIntegral.integral_zero
  rw [uIoc_of_le ht] at hτ; rw [mbpScaledPGF_one ha hτ.1.le, mqpReducedInfinitesimalPGF_one]

private lemma tendsto_mbpScaledPGF_nhdsWithin_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (mbpScaledPGF a τ) (𝓝[Icc 0 1 \ {1}] 1) (𝓝[Icc (-1 : ℝ) 1] 1) := by
  have har := ha.isMarkovBranchingRates
  have hc1 := ((continuousOn_mbpScaledPGF_right har τ) 1 ⟨by norm_num, le_rfl⟩).mono
    fun s (hs : s ∈ Icc (0 : ℝ) 1 \ {1}) ↦ ⟨by linarith [hs.1.1], hs.1.2⟩
  rw [ContinuousWithinAt, mbpScaledPGF_one ha hτ] at hc1
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc1
    (Filter.mem_of_superset self_mem_nhdsWithin fun s hs ↦
      ⟨by linarith [mbpScaledPGF_nonneg har τ hs.1], mbpScaledPGF_le_one ha hτ hs.1⟩)

private lemma hasDerivAt_mbpScaledPGF_right_eq_exp {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (mbpScaledPGF a τ)
      (mbpDecayBase a ^ τ *
        Real.exp (∫ v in (0 : ℝ)..τ, mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s))) s := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  have hq1 := mbpExtinctionProb_le_one har
  have hqs_lt : mbpExtinctionProb a * s < mbpExtinctionProb a := mul_lt_of_lt_one_right hq0 hs.2
  have hd_inner : HasDerivAt (fun x : ℝ ↦ mbpExtinctionProb a * x) (mbpExtinctionProb a) s :=
    ((hasDerivAt_id s).const_mul (mbpExtinctionProb a)).congr_deriv (mul_one _)
  have hd_F := hasDerivAt_mbpPGF_right_eq_exp ha hτ (mul_nonneg hq0.le hs.1.le)
    (hqs_lt.trans_le hq1) hqs_lt.ne
  have hd_comp := ((hd_F.comp s hd_inner).div_const (mbpExtinctionProb a)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ mbpScaledPGF_apply a τ x)
  refine hd_comp.congr_deriv ?_
  rw [mul_div_cancel_right₀ _ hq0.ne', mbpDecayBase_def, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, ← Real.exp_add]
  congr 1
  have hconst : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) * τ =
      ∫ _v in (0 : ℝ)..τ, mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hsub_c : ContinuousOn (fun v : ℝ ↦
      mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s)) (Icc 0 τ) :=
    (continuousOn_mqpReducedInfinitesimalPGF_Icc ha).comp
      (continuousOn_mbpScaledPGF_Icc_time har τ ⟨hs.1.le, hs.2.le⟩)
      fun v hv ↦ ⟨by linarith [mbpScaledPGF_nonneg har v ⟨hs.1.le, hs.2.le⟩],
        mbpScaledPGF_le_one ha hv.1 ⟨hs.1.le, hs.2.le⟩⟩
  rw [hconst, ← intervalIntegral.integral_add intervalIntegrable_const
    (hsub_c.intervalIntegrable_of_Icc (μ := volume) hτ)]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v _ ↦ ?_)
  rw [mqpReducedInfinitesimalPGF_def, mbpScaledPGF_apply, mul_div_cancel₀ _ hq0.ne']; ring

private lemma mqpReducedInfinitesimalPGF_nonpos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : mqpReducedInfinitesimalPGF a x ≤ 0 := by
  have har := ha.isMarkovBranchingRates
  have hq0 := (mbpExtinctionProb_pos har).le
  have hq1 := mbpExtinctionProb_le_one har
  rw [mqpReducedInfinitesimalPGF_def, sub_nonpos]
  exact (strictMonoOn_mbpInfinitesimalPGFDeriv_Icc ha).monotoneOn
    ⟨mul_nonneg hq0 hx.1, (mul_le_of_le_one_right hq0 hx.2).trans hq1⟩
    ⟨hq0, hq1⟩ (mul_le_of_le_one_right hq0 hx.2)

private lemma integral_mqpReduced_nonpos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {τ : ℝ} (hτ : 0 ≤ τ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ v in (0 : ℝ)..τ, mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s) ≤ 0 := by
  have har := ha.isMarkovBranchingRates
  have hint := ((continuousOn_mqpReducedInfinitesimalPGF_Icc ha).comp
    (continuousOn_mbpScaledPGF_Icc_time har τ hs) fun v hv ↦
      ⟨by linarith [mbpScaledPGF_nonneg har v hs],
        mbpScaledPGF_le_one ha hv.1 hs⟩).intervalIntegrable_of_Icc (μ := volume) hτ
  have hle := intervalIntegral.integral_mono_on hτ hint intervalIntegrable_const
    (fun v hv ↦ mqpReducedInfinitesimalPGF_nonpos ha
      ⟨mbpScaledPGF_nonneg har v hs, mbpScaledPGF_le_one ha hv.1 hs⟩)
  rwa [intervalIntegral.integral_zero] at hle

private lemma abs_sub_le_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {C : ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hb : ∀ z ∈ Ioo (0 : ℝ) 1, |f' z| ≤ C) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : |f x - f y| ≤ C * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]; exact this hy hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (hc.mono (Icc_subset_Icc hx.1 hy.2))
    fun z hz ↦ hd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
  have hc_bd := hb c ⟨lt_of_le_of_lt hx.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hy.2⟩
  rw [abs_sub_comm x y, abs_sub_comm (f x) (f y), abs_of_pos (sub_pos.mpr hlt),
    ← div_le_iff₀ (sub_pos.mpr hlt), ← abs_of_pos (sub_pos.mpr hlt), ← abs_div, ← hc_eq]
  exact hc_bd

private lemma abs_mbpScaledPGF_sub_le {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {τ : ℝ} (hτ : 0 ≤ τ) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |mbpScaledPGF a τ x - mbpScaledPGF a τ y| ≤ |x - y| := by
  have har := ha.isMarkovBranchingRates
  have hle := abs_sub_le_of_hasDerivAt_Ioo
    ((continuousOn_mbpScaledPGF_right har τ).mono (Icc_subset_Icc (by norm_num) le_rfl))
    (fun z hz ↦ hasDerivAt_mbpScaledPGF_right_eq_exp ha hτ hz)
    (fun z hz ↦ by
      rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (mbpDecayBase_pos a) τ) (Real.exp_pos _))]
      exact (mul_le_of_le_one_right (Real.rpow_pos_of_pos (mbpDecayBase_pos a) τ).le
        (Real.exp_le_one_iff.mpr (integral_mqpReduced_nonpos ha hτ ⟨hz.1.le, hz.2.le⟩))).trans
        (Real.rpow_le_one (mbpDecayBase_pos a).le (mbpDecayBase_le_one ha) hτ)) hx hy
  rwa [one_mul] at hle

private lemma hasDerivWithinAt_mbpScaledPGF_right_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (mbpScaledPGF a τ) (mbpDecayBase a ^ τ) (Icc (0 : ℝ) 1) 1 := by
  have hq0 := mbpExtinctionProb_pos ha.isMarkovBranchingRates
  have hd_in : HasDerivWithinAt (fun s : ℝ ↦ mbpExtinctionProb a * s) (mbpExtinctionProb a)
      (Icc (0 : ℝ) 1) 1 :=
    (((hasDerivWithinAt_id (1 : ℝ) (Icc 0 1)).const_mul (mbpExtinctionProb a)).congr_deriv
      (mul_one _))
  have hd_F : HasDerivWithinAt (mbpPGF a τ) (mbpDecayBase a ^ τ)
      (Icc 0 (mbpExtinctionProb a)) (mbpExtinctionProb a * 1) := by
    simpa using hasDerivWithinAt_mbpPGF_right_extinctionProb ha hτ
  have hmaps : MapsTo (fun s : ℝ ↦ mbpExtinctionProb a * s) (Icc 0 1)
      (Icc 0 (mbpExtinctionProb a)) := fun s hs ↦
    ⟨mul_nonneg hq0.le hs.1, mul_le_of_le_one_right hq0.le hs.2⟩
  have hd_comp := ((hd_F.comp (1 : ℝ) hd_in hmaps).div_const (mbpExtinctionProb a)).congr
    (fun s _ ↦ mbpScaledPGF_apply a τ s) (mbpScaledPGF_apply a τ 1)
  exact hd_comp.congr_deriv (by field_simp [hq0.ne'])

private lemma hasDerivWithinAt_integral_mqpReduced_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s))
      (∫ τ in (0 : ℝ)..t, mqpInfinitesimalMean a * mbpDecayBase a ^ τ) (Icc (0 : ℝ) 1) 1 := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨Φ, hΦ_cont, hΦ_one, hΦ_bdd, hh_fac, _⟩ := mqpReduced_caratheodory ha hm
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim_int : Tendsto
      (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..t,
        ((mbpScaledPGF a τ s - 1) / (s - 1)) * Φ (mbpScaledPGF a τ s))
      (𝓝[Icc 0 1 \ {1}] 1)
      (𝓝 (∫ τ in (0 : ℝ)..t, mqpInfinitesimalMean a * mbpDecayBase a ^ τ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ mqpInfinitesimalMean a) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsc_c := continuousOn_mbpScaledPGF_Icc_time har t hs.1
      have hprod_c : ContinuousOn
          (fun τ : ℝ ↦ ((mbpScaledPGF a τ s - 1) / (s - 1)) * Φ (mbpScaledPGF a τ s)) (Icc 0 t) :=
        ((hsc_c.sub continuousOn_const).div_const (s - 1)).mul
          (hΦ_cont.comp hsc_c fun τ hτ ↦ ⟨by linarith [mbpScaledPGF_nonneg har τ hs.1],
            mbpScaledPGF_le_one ha hτ.1 hs.1⟩)
      exact (hprod_c.mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hU_mem : mbpScaledPGF a τ s ∈ Icc (0 : ℝ) 1 :=
        ⟨mbpScaledPGF_nonneg har τ hs.1, mbpScaledPGF_le_one ha hτ.1.le hs.1⟩
      have hquot : |(mbpScaledPGF a τ s - 1) / (s - 1)| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr hs.2))]
        simpa [mbpScaledPGF_one ha hτ.1.le] using
          abs_mbpScaledPGF_sub_le ha hτ.1.le hs.1 ⟨zero_le_one, le_rfl⟩
      have hΦ_le : |Φ (mbpScaledPGF a τ s)| ≤ mqpInfinitesimalMean a :=
        hΦ_bdd _ ⟨by linarith [hU_mem.1], hU_mem.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hquot).trans hΦ_le
    · refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hsl_U' : Tendsto (fun s : ℝ ↦ (mbpScaledPGF a τ s - 1) / (s - 1))
          (𝓝[Icc 0 1 \ {1}] 1) (𝓝 (mbpDecayBase a ^ τ)) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp
          (hasDerivWithinAt_mbpScaledPGF_right_one ha hτ.1.le)).congr'
          (Filter.Eventually.of_forall fun s ↦ by
            rw [slope_def_field, mbpScaledPGF_one ha hτ.1.le])
      have hΦ_lim : Tendsto (fun s : ℝ ↦ Φ (mbpScaledPGF a τ s)) (𝓝[Icc 0 1 \ {1}] 1)
          (𝓝 (mqpInfinitesimalMean a)) := by
        have hc := (hΦ_cont 1 ⟨by norm_num, le_rfl⟩).tendsto.comp
          (tendsto_mbpScaledPGF_nhdsWithin_one ha hτ.1.le)
        rwa [hΦ_one] at hc
      simpa [mul_comm] using hsl_U'.mul hΦ_lim
  refine hlim_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, integral_mqpReduced_one_eq_zero ha ht, sub_zero,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le ht] at hτ
  have hU_mem : mbpScaledPGF a τ s ∈ Icc (0 : ℝ) 1 :=
    ⟨mbpScaledPGF_nonneg har τ hs.1, mbpScaledPGF_le_one ha hτ.1.le hs.1⟩
  rw [hh_fac _ hU_mem]; ring

private lemma mqpPGF_eq_exp_integral_Icc {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Icc (0 : ℝ) 1) :
    mqpPGF a i t s =
      s * (mbpScaledPGF a t s) ^ (i - 1) *
        Real.exp (∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s)) := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [mqpPGF_def, mbpScaledPGF_one ha ht, integral_mqpReduced_one_eq_zero ha ht]
    simp [tsum_mqpTransitionProb ha hi ht]
  · exact mqpPGF_eq_exp_integral ha hi ht ⟨hs.1, hlt⟩

/-- Summability and closed-form first moment $\mathbb{E}_i W(t) = \sum_{j = 0}^\infty j
\mathcal{Q}_{ij}(t)$ of the Markov Q-process in both the restrictive ($\beta < 1$) and explosive
($\beta = 1$) regimes. -/
theorem hasSum_mul_mqpTransitionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * mqpTransitionProb a i j t)
      (((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t +
        if mbpDecayBase a < 1 then
          1 + mqpInfinitesimalMean a / |Real.log (mbpDecayBase a)| * (1 - mbpDecayBase a ^ t)
        else mqpInfinitesimalMean a * t + 1) := by
  have hd_U : HasDerivWithinAt (fun s : ℝ ↦ (mbpScaledPGF a t s) ^ (i - 1))
      (((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t) (Icc (0 : ℝ) 1) 1 := by
    have hp := (hasDerivWithinAt_mbpScaledPGF_right_one ha ht).pow (i - 1)
    rw [mbpScaledPGF_one ha ht, one_pow, mul_one] at hp
    exact hp
  have hd_sU : HasDerivWithinAt (fun s : ℝ ↦ s * (mbpScaledPGF a t s) ^ (i - 1))
      (1 + ((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t) (Icc (0 : ℝ) 1) 1 := by
    have hm1 := (hasDerivWithinAt_id (1 : ℝ) (Icc 0 1)).mul hd_U
    simp only [id_eq, mbpScaledPGF_one ha ht, one_pow, mul_one, one_mul] at hm1
    exact hm1
  have hz := integral_mqpReduced_one_eq_zero ha ht
  have hd_exp : HasDerivWithinAt
      (fun s : ℝ ↦ Real.exp (∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s)))
      (∫ τ in (0 : ℝ)..t, mqpInfinitesimalMean a * mbpDecayBase a ^ τ) (Icc (0 : ℝ) 1) 1 := by
    have he := (hasDerivWithinAt_integral_mqpReduced_one ha hm ht).exp
    rwa [hz, Real.exp_zero, one_mul] at he
  have hd_G : HasDerivWithinAt (mqpPGF a i t)
      ((1 + ((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t) +
        ∫ τ in (0 : ℝ)..t, mqpInfinitesimalMean a * mbpDecayBase a ^ τ) (Icc (0 : ℝ) 1) 1 := by
    have hp := (hd_sU.mul hd_exp).congr (fun s hs ↦ mqpPGF_eq_exp_integral_Icc ha hi ht hs)
      (mqpPGF_eq_exp_integral_Icc ha hi ht ⟨zero_le_one, le_rfl⟩)
    rwa [hz, Real.exp_zero, mbpScaledPGF_one ha ht, one_pow, mul_one, mul_one, one_mul] at hp
  have hs := hasSum_mul_of_hasDerivWithinAt_tsum (fun j ↦ mqpTransitionProb_nonneg ha i j t)
    (hasSum_mqpTransitionProb ha hi ht) (by rw [funext (mqpPGF_def a i t)] at hd_G; exact hd_G)
  have hint : ∫ τ in (0 : ℝ)..t, mqpInfinitesimalMean a * mbpDecayBase a ^ τ =
      mqpInfinitesimalMean a *
        if mbpDecayBase a < 1 then (1 - mbpDecayBase a ^ t) / |Real.log (mbpDecayBase a)|
        else t := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow_of_mem_Ioc (mbpDecayBase_pos a) (mbpDecayBase_le_one ha)]
  rw [hint] at hs
  have hrhs : (1 + ((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t) +
      mqpInfinitesimalMean a *
        (if mbpDecayBase a < 1 then (1 - mbpDecayBase a ^ t) / |Real.log (mbpDecayBase a)|
        else t) =
      ((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t +
        if mbpDecayBase a < 1 then
          1 + mqpInfinitesimalMean a / |Real.log (mbpDecayBase a)| * (1 - mbpDecayBase a ^ t)
        else mqpInfinitesimalMean a * t + 1 := by
    by_cases hlt : mbpDecayBase a < 1 <;> simp only [hlt, ↓reduceIte, div_eq_mul_inv] <;> ring
  rwa [hrhs] at hs

/-- Exact first-moment decomposition $\mathbb{E}_i W(t) = (i - 1)\beta^t + \mathbb{E}_1 W(t)$ and
closed-form evaluation of $\mathbb{E}_i W(t)$ for $i \ge 1$ and $t \ge 0$. -/
theorem tsum_mul_mqpTransitionProb_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    (∑' j : ℕ, (j : ℝ) * mqpTransitionProb a i j t) =
      ((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t +
        (∑' j : ℕ, (j : ℝ) * mqpTransitionProb a 1 j t) ∧
    (∑' j : ℕ, (j : ℝ) * mqpTransitionProb a i j t) =
      ((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t +
        if mbpDecayBase a < 1 then
          1 + mqpInfinitesimalMean a / |Real.log (mbpDecayBase a)| * (1 - mbpDecayBase a ^ t)
        else mqpInfinitesimalMean a * t + 1 := by
  have hi_eq := (hasSum_mul_mqpTransitionProb ha hm hi ht).tsum_eq
  have h1_eq := (hasSum_mul_mqpTransitionProb ha hm le_rfl ht).tsum_eq
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add] at h1_eq
  exact ⟨by rw [hi_eq, h1_eq], hi_eq⟩

/-! ### 3. Long-time mean asymptotics in the explosive and restrictive regimes -/

/-- Linear asymptotic growth $\mathbb{E}_i W(t) \sim \alpha t$ as $t \to +\infty$ in the explosive
regime $\beta = 1$. -/
theorem isEquivalent_tsum_mul_mqpTransitionProb_atTop {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hexp : IsExplosiveMQP a) (hm : HasFiniteMQPMean a) {i : ℕ} (hi : 1 ≤ i) :
    (fun t : ℝ ↦ ∑' j : ℕ, (j : ℝ) * mqpTransitionProb a i j t) ~[atTop]
      (fun t : ℝ ↦ mqpInfinitesimalMean a * t) := by
  have hα := mqpInfinitesimalMean_pos ha hm
  rw [isExplosiveMQP_iff] at hexp
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun t : ℝ ↦ 1 + (i : ℝ) / (mqpInfinitesimalMean a * t))
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ (i : ℝ) / (mqpInfinitesimalMean a * t)) atTop (𝓝 0) := by
        simpa [div_mul_eq_div_div] using (tendsto_const_nhds (x := (i : ℝ) /
          mqpInfinitesimalMean a)).div_atTop tendsto_id
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]
    rw [(tsum_mul_mqpTransitionProb_eq ha hm hi ht.le).2, hexp]
    simp only [lt_irrefl, ↓reduceIte, Real.one_rpow, mul_one, Nat.cast_sub hi, Nat.cast_one]
    have hne : mqpInfinitesimalMean a * t ≠ 0 := mul_ne_zero hα.ne' ht.ne'
    field_simp [hne]; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_ne_zero hα.ne' ht.ne'

/-- Stationary mean limit $\lim_{t \to +\infty} \mathbb{E}_i W(t) = 1 + \frac{\alpha}{|\ln \beta|}$
in the restrictive regime $\beta < 1$. -/
theorem tendsto_tsum_mul_mqpTransitionProb_atTop {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hrest : IsRestrictiveMQP a) (hm : HasFiniteMQPMean a) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun t : ℝ ↦ ∑' j : ℕ, (j : ℝ) * mqpTransitionProb a i j t) atTop
      (𝓝 (1 + mqpInfinitesimalMean a / |Real.log (mbpDecayBase a)|)) := by
  rw [isRestrictiveMQP_iff] at hrest
  have hb0 := mbpDecayBase_pos a
  have hβ_lim : Tendsto (fun t : ℝ ↦ mbpDecayBase a ^ t) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (Real.log_neg hb0 hrest))
    refine hexp.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.rpow_def_of_pos hb0, mul_comm]
  let γ : ℝ := mqpInfinitesimalMean a / |Real.log (mbpDecayBase a)|
  have hlim : Tendsto (fun t : ℝ ↦ ((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t +
      (1 + γ * (1 - mbpDecayBase a ^ t))) atTop (𝓝 (1 + γ)) := by
    simpa using ((tendsto_const_nhds (x := ((i - 1 : ℕ) : ℝ))).mul hβ_lim).add
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := γ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hβ_lim)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [(tsum_mul_mqpTransitionProb_eq ha hm hi ht).2]
  simp only [hrest, ↓reduceIte, γ]

/-! ### 4. Repaired second-moment / variance structure and counterexample -/

private lemma summable_moments_of_sq_mqpIntensity {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpIntensity a j)) :
    HasFiniteMQPMean a ∧
    Summable (fun j : ℕ ↦ ((j : ℝ) - 1) * ((j : ℝ) - 2) * mqpIntensity a j) ∧
    (∑' j : ℕ, ((j : ℝ) - 1) * ((j : ℝ) - 2) * mqpIntensity a j) =
      (∑' j : ℕ, (j : ℝ) ^ 2 * mqpIntensity a j) - 3 * mqpInfinitesimalMean a := by
  have hm : HasFiniteMQPMean a := by
    rw [hasFiniteMQPMean_iff, ← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (mqpIntensity_nonneg_of_ne_one ha (by omega)))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (by push_cast; nlinarith : ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2)
        (mqpIntensity_nonneg_of_ne_one ha (by omega)))
      ((summable_nat_add_iff 2).mpr h2)
  have hms : HasSum (fun j : ℕ ↦ (j : ℝ) * mqpIntensity a j) (mqpInfinitesimalMean a) :=
    mqpInfinitesimalMean_def a ▸ ((hasFiniteMQPMean_iff a).mp hm).hasSum
  have h0 : HasSum (mqpIntensity a) 0 :=
    tsum_mqpIntensity ha ▸ (summable_mqpIntensity ha).hasSum
  have hcomb := (h2.hasSum.sub (hms.mul_left 3)).add (h0.mul_left 2)
  rw [mul_zero, add_zero] at hcomb
  have hfac : HasSum (fun j : ℕ ↦ ((j : ℝ) - 1) * ((j : ℝ) - 2) * mqpIntensity a j)
      ((∑' j : ℕ, (j : ℝ) ^ 2 * mqpIntensity a j) - 3 * mqpInfinitesimalMean a) :=
    hcomb.congr_fun fun j ↦ by ring
  exact ⟨hm, hfac.summable, hfac.tsum_eq⟩

private noncomputable def mqpReducedInfinitesimalPGFDeriv (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2) * u ^ k

private lemma mqpReducedInfinitesimalPGFDeriv_props {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2)) (mqpInfinitesimalMean a) ∧
    ContinuousOn (mqpReducedInfinitesimalPGFDeriv a) (Icc (-1 : ℝ) 1) ∧
    (∀ u ∈ Icc (-1 : ℝ) 1, |mqpReducedInfinitesimalPGFDeriv a u| ≤ mqpInfinitesimalMean a) ∧
    (∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (mqpReducedInfinitesimalPGF a) (mqpReducedInfinitesimalPGFDeriv a u) u) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |mqpReducedInfinitesimalPGF a u - mqpReducedInfinitesimalPGF a v| ≤
        mqpInfinitesimalMean a * |u - v|) := by
  have hsub := hasSum_sub_one_mul_mqpIntensity ha hm
  have hs2 := (hasSum_nat_add_iff' 2).mpr hsub
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_sub,
    mqpIntensity_zero, mul_zero, Nat.cast_one, sub_self, zero_mul] at hs2
  have hs_k : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2))
      (mqpInfinitesimalMean a) := by
    simpa [sub_zero] using hs2.congr_fun fun k ↦ by push_cast; ring
  have hterm_nn : ∀ k : ℕ, 0 ≤ ((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2) := fun k ↦
    mul_nonneg (by positivity) (mqpIntensity_nonneg_of_ne_one ha (by omega))
  have hterm_le : ∀ k : ℕ, ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2) * u ^ k‖ ≤
        ((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2) := fun k u hu ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hterm_nn k), abs_pow]
    exact mul_le_of_le_one_right (hterm_nn k) (pow_le_one₀ (abs_nonneg u) (abs_le.mpr hu))
  have hcont : ContinuousOn (mqpReducedInfinitesimalPGFDeriv a) (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun k ↦ continuousOn_const.mul (continuousOn_pow k)) hs_k.summable hterm_le
  have hbdd : ∀ u ∈ Icc (-1 : ℝ) 1,
      |mqpReducedInfinitesimalPGFDeriv a u| ≤ mqpInfinitesimalMean a := fun u hu ↦ by
    have hsm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2) * u ^ k) :=
      Summable.of_norm_bounded hs_k.summable fun k ↦ hterm_le k u hu
    rw [mqpReducedInfinitesimalPGFDeriv, ← Real.norm_eq_abs, ← hs_k.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsm.norm).trans
      (hsm.norm.tsum_le_tsum (fun k ↦ hterm_le k u hu) hs_k.summable)
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (mqpReducedInfinitesimalPGF a) (mqpReducedInfinitesimalPGFDeriv a u) u :=
    fun u hu ↦ by
      have hd_tail := hasDerivAt_tsum_of_isPreconnected hs_k.summable isOpen_Ioo isPreconnected_Ioo
        (g := fun k x ↦ mqpIntensity a (k + 2) * x ^ (k + 1))
        (g' := fun k x ↦ ((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2) * x ^ k)
        (fun k x _ ↦ ((hasDerivAt_pow (k + 1) x).const_mul (mqpIntensity a (k + 2))).congr_deriv
          (by simp only [Nat.add_sub_cancel]; ring))
        (fun k x hx ↦ hterm_le k x ⟨hx.1.le, hx.2.le⟩)
        (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1) (by simp) hu
      refine (((hasDerivAt_const u (mqpIntensity a 1)).add hd_tail).congr_deriv
        (zero_add _)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
      have hs_x := (hasSum_nat_add_iff' 2).mpr
        (hasSum_mqpReducedInfinitesimalPGF ha ⟨hx.1.le, hx.2.le⟩)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mqpIntensity_zero,
        zero_mul, Nat.sub_self, pow_zero, mul_one, show ∀ k : ℕ, k + 2 - 1 = k + 1 by omega]
        at hs_x
      exact eq_add_of_sub_eq' hs_x.tsum_eq.symm
  have hlip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |mqpReducedInfinitesimalPGF a u - mqpReducedInfinitesimalPGF a v| ≤
        mqpInfinitesimalMean a * |u - v| := fun u hu v hv ↦
    abs_sub_le_of_hasDerivAt_Ioo
      ((continuousOn_mqpReducedInfinitesimalPGF_Icc ha).mono (Icc_subset_Icc (by norm_num) le_rfl))
      (fun z hz ↦ hderiv z ⟨by linarith [hz.1], hz.2⟩)
      (fun z hz ↦ hbdd z ⟨by linarith [hz.1], hz.2.le⟩) hu hv
  exact ⟨hs_k, hcont, hbdd, hderiv, hlip⟩

private lemma mbpScaledPGF_mem_Ioo {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {τ s : ℝ}
    (hτ : 0 ≤ τ) (hs : s ∈ Ioo (0 : ℝ) 1) : mbpScaledPGF a τ s ∈ Ioo (0 : ℝ) 1 := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  refine ⟨?_, ?_⟩
  · rw [mbpScaledPGF_apply]
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · rw [mbpPGF_zero_time]; exact div_pos (mul_pos hq0 hs.1) hq0
    · refine div_pos (lt_of_lt_of_le ?_ (monotoneOn_mbpPGF har τ ⟨le_rfl, zero_le_one⟩
        ⟨mul_nonneg hq0.le hs.1.le, (mul_lt_of_lt_one_right hq0 hs.2).le.trans
          (mbpExtinctionProb_le_one har)⟩ (mul_nonneg hq0.le hs.1.le))) hq0
      have h0 := mbpTransitionProb_pos ha le_rfl 0 hτ_pos
      rwa [← mbpPGF_zero_right] at h0
  · rw [mbpScaledPGF_apply, div_lt_one hq0]
    exact mbpPGF_lt_extinctionProb ha hτ (mul_nonneg hq0.le hs.1.le)
      (mul_lt_of_lt_one_right hq0 hs.2)

private lemma hasDerivAt_integral_mqpReduced_Ioo {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hm : HasFiniteMQPMean a) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ x))
      (∫ τ in (0 : ℝ)..t,
        mqpReducedInfinitesimalPGFDeriv a (mbpScaledPGF a τ s) *
          (mbpDecayBase a ^ τ * Real.exp (∫ v in (0 : ℝ)..τ,
            mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s)))) s := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨_, _, _, hh_deriv, hh_lip⟩ := mqpReducedInfinitesimalPGFDeriv_props ha hm
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto
      (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..t,
        (mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ x) -
          mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s)) / (x - s))
      (𝓝[≠] s)
      (𝓝 (∫ τ in (0 : ℝ)..t,
        mqpReducedInfinitesimalPGFDeriv a (mbpScaledPGF a τ s) *
          (mbpDecayBase a ^ τ * Real.exp (∫ v in (0 : ℝ)..τ,
            mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s))))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ mqpInfinitesimalMean a) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2), self_mem_nhdsWithin]
        with x hx_oo _
      have hsc_x := continuousOn_mbpScaledPGF_Icc_time har t ⟨hx_oo.1.le, hx_oo.2.le⟩
      have hsc_s := continuousOn_mbpScaledPGF_Icc_time har t ⟨hs.1.le, hs.2.le⟩
      have hc_diff : ContinuousOn (fun τ : ℝ ↦
          (mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ x) -
            mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s)) / (x - s)) (Icc 0 t) :=
        (((continuousOn_mqpReducedInfinitesimalPGF_Icc ha).comp hsc_x fun τ hτ ↦
            ⟨by linarith [mbpScaledPGF_nonneg har τ ⟨hx_oo.1.le, hx_oo.2.le⟩],
              mbpScaledPGF_le_one ha hτ.1 ⟨hx_oo.1.le, hx_oo.2.le⟩⟩).sub
          ((continuousOn_mqpReducedInfinitesimalPGF_Icc ha).comp hsc_s fun τ hτ ↦
            ⟨by linarith [mbpScaledPGF_nonneg har τ ⟨hs.1.le, hs.2.le⟩],
              mbpScaledPGF_le_one ha hτ.1 ⟨hs.1.le, hs.2.le⟩⟩)).div_const (x - s)
      exact (hc_diff.mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2), self_mem_nhdsWithin]
        with x hx_oo hx_ne
      refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hUx : mbpScaledPGF a τ x ∈ Icc (0 : ℝ) 1 :=
        ⟨mbpScaledPGF_nonneg har τ ⟨hx_oo.1.le, hx_oo.2.le⟩,
          mbpScaledPGF_le_one ha hτ.1.le ⟨hx_oo.1.le, hx_oo.2.le⟩⟩
      have hUs : mbpScaledPGF a τ s ∈ Icc (0 : ℝ) 1 :=
        ⟨mbpScaledPGF_nonneg har τ ⟨hs.1.le, hs.2.le⟩,
          mbpScaledPGF_le_one ha hτ.1.le ⟨hs.1.le, hs.2.le⟩⟩
      rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hx_ne))]
      exact (hh_lip _ hUx _ hUs).trans (mul_le_mul_of_nonneg_left
        (abs_mbpScaledPGF_sub_le ha hτ.1.le ⟨hx_oo.1.le, hx_oo.2.le⟩ ⟨hs.1.le, hs.2.le⟩)
        (mqpInfinitesimalMean_pos ha hm).le)
    · refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hU_oo := mbpScaledPGF_mem_Ioo ha hτ.1.le hs
      have hd_comp := (hh_deriv _ ⟨by linarith [hU_oo.1], hU_oo.2⟩).comp s
        (hasDerivAt_mbpScaledPGF_right_eq_exp ha hτ.1.le hs)
      exact (hasDerivAt_iff_tendsto_slope.mp hd_comp).congr fun x ↦ by simp [slope_def_field]
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2), self_mem_nhdsWithin]
    with x hx_oo _
  have hint_c : ∀ y ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun τ : ℝ ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ y))
        volume 0 t := fun y hy ↦
    ((continuousOn_mqpReducedInfinitesimalPGF_Icc ha).comp
      (continuousOn_mbpScaledPGF_Icc_time har t ⟨hy.1.le, hy.2.le⟩) fun τ hτ ↦
        ⟨by linarith [mbpScaledPGF_nonneg har τ ⟨hy.1.le, hy.2.le⟩],
          mbpScaledPGF_le_one ha hτ.1 ⟨hy.1.le, hy.2.le⟩⟩).intervalIntegrable_of_Icc ht
  rw [slope_def_field, ← intervalIntegral.integral_sub (hint_c x hx_oo) (hint_c s hs),
    ← intervalIntegral.integral_div]

private lemma hasDerivWithinAt_integral_mqpReducedDeriv_one {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpIntensity a j)) {t : ℝ} (ht : 0 ≤ t) :
    let σ₂ := (∑' j : ℕ, (j : ℝ) ^ 2 * mqpIntensity a j) - 3 * mqpInfinitesimalMean a
    HasDerivWithinAt
      (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..t,
        mqpReducedInfinitesimalPGFDeriv a (mbpScaledPGF a τ s) *
          (mbpDecayBase a ^ τ * Real.exp (∫ v in (0 : ℝ)..τ,
            mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s))))
      (∫ τ in (0 : ℝ)..t,
        (σ₂ * (mbpDecayBase a ^ τ) ^ 2 +
          mqpInfinitesimalMean a * mbpDecayBase a ^ τ *
            ∫ v in (0 : ℝ)..τ, mqpInfinitesimalMean a * mbpDecayBase a ^ v))
      (Icc (0 : ℝ) 1) 1 := by
  dsimp only
  have har := ha.isMarkovBranchingRates
  obtain ⟨hm, hfac_summ, hfac_eq⟩ := summable_moments_of_sq_mqpIntensity ha h2
  obtain ⟨hs_h₁, hcont_h₁, _, _, hh_lip⟩ := mqpReducedInfinitesimalPGFDeriv_props ha hm
  let α : ℝ := mqpInfinitesimalMean a
  let σ₂ : ℝ := (∑' j : ℕ, (j : ℝ) ^ 2 * mqpIntensity a j) - 3 * α
  have hα_pos : 0 < α := mqpInfinitesimalMean_pos ha hm
  have hd2_summ : Summable (fun k : ℕ ↦
      (k : ℝ) * |((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2)|) := by
    refine ((summable_nat_add_iff 2).mpr hfac_summ).congr fun k ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) (mqpIntensity_nonneg_of_ne_one ha (by omega)))]
    push_cast; ring
  obtain ⟨Φ₂, hΦ₂_cont, hΦ₂_one, hΦ₂_bdd, hΦ₂_eq, _⟩ := caratheodory_power_series hd2_summ
  have hσ₂_val : (∑' k : ℕ, (k : ℝ) * (((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2))) = σ₂ := by
    have hs := (hasSum_nat_add_iff' 2).mpr (hfac_eq ▸ hfac_summ.hasSum)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_sub,
      mqpIntensity_zero, mul_zero, Nat.cast_one, sub_self, zero_mul, sub_zero] at hs
    have hs' : HasSum (fun k : ℕ ↦ (k : ℝ) * (((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2))) σ₂ :=
      hs.congr_fun fun k ↦ by push_cast; ring
    exact hs'.tsum_eq
  have hσ₂_abs : (∑' k : ℕ, (k : ℝ) * |((k + 1 : ℕ) : ℝ) * mqpIntensity a (k + 2)|) = σ₂ := by
    rw [← hσ₂_val]; refine tsum_congr fun k ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) (mqpIntensity_nonneg_of_ne_one ha (by omega)))]
  have hh₁_fac : ∀ u ∈ Icc (0 : ℝ) 1,
      mqpReducedInfinitesimalPGFDeriv a u - α = (u - 1) * Φ₂ u := fun u hu ↦ by
    have h := hΦ₂_eq u ⟨by linarith [hu.1], hu.2⟩
    rwa [← mqpReducedInfinitesimalPGFDeriv, hs_h₁.tsum_eq] at h
  let E : ℝ → ℝ → ℝ := fun τ s ↦
    Real.exp (∫ v in (0 : ℝ)..τ, mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s))
  have hE_le1 : ∀ τ ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, E τ s ≤ 1 := fun τ hτ s hs ↦
    Real.exp_le_one_iff.mpr (integral_mqpReduced_nonpos ha hτ hs)
  have hE_one : ∀ τ ≥ 0, E τ 1 = 1 := fun τ hτ ↦ by
    dsimp only [E]; rw [integral_mqpReduced_one_eq_zero ha hτ, Real.exp_zero]
  have hE_quot_le : ∀ τ ∈ Icc (0 : ℝ) t, ∀ s ∈ Icc (0 : ℝ) 1 \ {1},
      |(E τ s - 1) / (s - 1)| ≤ α * t := fun τ hτ s hs ↦ by
    have hs_lt1 : s < 1 := lt_of_le_of_ne hs.1.2 hs.2
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
    have hsc_s := continuousOn_mbpScaledPGF_Icc_time har τ hs.1
    have hint_neg : -(∫ v in (0 : ℝ)..τ, mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s)) ≤
        α * t * (1 - s) := by
      rw [← intervalIntegral.integral_neg]
      have hle := intervalIntegral.integral_mono_on hτ.1
        ((((continuousOn_mqpReducedInfinitesimalPGF_Icc ha).comp hsc_s fun v hv ↦
          ⟨by linarith [mbpScaledPGF_nonneg har v hs.1],
            mbpScaledPGF_le_one ha hv.1 hs.1⟩).neg).intervalIntegrable_of_Icc (μ := volume) hτ.1)
        (intervalIntegrable_const (c := α * (1 - s))) (fun v hv ↦ by
          have hUv : mbpScaledPGF a v s ∈ Icc (0 : ℝ) 1 :=
            ⟨mbpScaledPGF_nonneg har v hs.1, mbpScaledPGF_le_one ha hv.1 hs.1⟩
          have hl := (neg_le_abs _).trans (hh_lip _ hUv 1 ⟨zero_le_one, le_rfl⟩)
          rw [mqpReducedInfinitesimalPGF_one, sub_zero] at hl
          have h2' := abs_mbpScaledPGF_sub_le ha hv.1 hs.1 ⟨zero_le_one, le_rfl⟩
          rw [mbpScaledPGF_one ha hv.1] at h2'
          exact hl.trans (mul_le_mul_of_nonneg_left
            (h2'.trans_eq ((abs_of_neg (sub_neg.mpr hs_lt1)).trans (neg_sub _ _))) hα_pos.le))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      exact hle.trans (by
        have hmul := mul_le_mul_of_nonneg_right hτ.2 (mul_nonneg hα_pos.le h1s_pos.le)
        linarith)
    have h1_sub_E : 1 - E τ s ≤ α * t * (1 - s) := by
      have hexp := Real.add_one_le_exp
        (∫ v in (0 : ℝ)..τ, mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s))
      dsimp only [E]; linarith
    rw [abs_div, abs_of_nonpos (sub_nonpos.mpr (hE_le1 τ hτ.1 s hs.1)),
      abs_of_nonpos (sub_nonpos.mpr hs_lt1.le), neg_sub, neg_sub, div_le_iff₀ h1s_pos]
    exact h1_sub_E
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim_int : Tendsto
      (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..t,
        (mbpDecayBase a ^ τ * E τ s * ((mbpScaledPGF a τ s - 1) / (s - 1)) *
            Φ₂ (mbpScaledPGF a τ s) +
          α * mbpDecayBase a ^ τ * ((E τ s - 1) / (s - 1))))
      (𝓝[Icc 0 1 \ {1}] 1)
      (𝓝 (∫ τ in (0 : ℝ)..t,
        (σ₂ * (mbpDecayBase a ^ τ) ^ 2 +
          α * mbpDecayBase a ^ τ * ∫ v in (0 : ℝ)..τ, α * mbpDecayBase a ^ v))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ σ₂ + α * (α * t)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hsc_s := continuousOn_mbpScaledPGF_Icc_time har t hs.1
      have hE_c : ContinuousOn (fun τ : ℝ ↦ E τ s) (Icc 0 t) :=
        continuousOn_exp_integral_mqpReduced ha t hs.1
      have hβ_c : ContinuousOn (fun τ : ℝ ↦ mbpDecayBase a ^ τ) (Icc 0 t) :=
        (continuous_const.rpow continuous_id fun _ ↦ Or.inl (mbpDecayBase_pos a).ne').continuousOn
      have htot_c : ContinuousOn (fun τ : ℝ ↦
          mbpDecayBase a ^ τ * E τ s * ((mbpScaledPGF a τ s - 1) / (s - 1)) *
              Φ₂ (mbpScaledPGF a τ s) +
            α * mbpDecayBase a ^ τ * ((E τ s - 1) / (s - 1))) (Icc 0 t) :=
        (((hβ_c.mul hE_c).mul ((hsc_s.sub continuousOn_const).div_const (s - 1))).mul
          (hΦ₂_cont.comp hsc_s fun τ hτ ↦ ⟨by linarith [mbpScaledPGF_nonneg har τ hs.1],
            mbpScaledPGF_le_one ha hτ.1 hs.1⟩)).add
          ((continuousOn_const.mul hβ_c).mul ((hE_c.sub continuousOn_const).div_const (s - 1)))
      exact (htot_c.mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hU_mem : mbpScaledPGF a τ s ∈ Icc (0 : ℝ) 1 :=
        ⟨mbpScaledPGF_nonneg har τ hs.1, mbpScaledPGF_le_one ha hτ.1.le hs.1⟩
      have hquot : |(mbpScaledPGF a τ s - 1) / (s - 1)| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr hs.2))]
        simpa [mbpScaledPGF_one ha hτ.1.le] using
          abs_mbpScaledPGF_sub_le ha hτ.1.le hs.1 ⟨zero_le_one, le_rfl⟩
      have hβ_le : |mbpDecayBase a ^ τ| ≤ 1 := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (mbpDecayBase_pos a) τ)]
        exact Real.rpow_le_one (mbpDecayBase_pos a).le (mbpDecayBase_le_one ha) hτ.1.le
      have hE_abs : |E τ s| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]; exact hE_le1 τ hτ.1.le s hs.1
      have hΦ₂_le : |Φ₂ (mbpScaledPGF a τ s)| ≤ σ₂ :=
        hσ₂_abs ▸ hΦ₂_bdd _ ⟨by linarith [hU_mem.1], hU_mem.2⟩
      have hterm1 : |mbpDecayBase a ^ τ * E τ s * ((mbpScaledPGF a τ s - 1) / (s - 1)) *
          Φ₂ (mbpScaledPGF a τ s)| ≤ σ₂ := by
        rw [abs_mul, abs_mul, abs_mul]
        have hp1 : |mbpDecayBase a ^ τ| * |E τ s| * |(mbpScaledPGF a τ s - 1) / (s - 1)| ≤ 1 := by
          have h1 := (mul_le_of_le_one_right (abs_nonneg _) hE_abs).trans hβ_le
          exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hquot).trans h1
        exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans hΦ₂_le
      have hterm2 : |α * mbpDecayBase a ^ τ * ((E τ s - 1) / (s - 1))| ≤ α * (α * t) := by
        rw [abs_mul, abs_mul, abs_of_pos hα_pos]
        exact mul_le_mul (mul_le_of_le_one_right hα_pos.le hβ_le)
          (hE_quot_le τ ⟨hτ.1.le, hτ.2⟩ s hs) (abs_nonneg _) hα_pos.le
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    · refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hsl_U : Tendsto (fun s : ℝ ↦ (mbpScaledPGF a τ s - 1) / (s - 1))
          (𝓝[Icc 0 1 \ {1}] 1) (𝓝 (mbpDecayBase a ^ τ)) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp
          (hasDerivWithinAt_mbpScaledPGF_right_one ha hτ.1.le)).congr'
          (Filter.Eventually.of_forall fun s ↦ by
            rw [slope_def_field, mbpScaledPGF_one ha hτ.1.le])
      have hd_E : HasDerivWithinAt (fun s : ℝ ↦ E τ s)
          (∫ v in (0 : ℝ)..τ, α * mbpDecayBase a ^ v) (Icc (0 : ℝ) 1) 1 :=
        ((hasDerivWithinAt_integral_mqpReduced_one ha hm hτ.1.le).exp).congr_deriv
          (by simp [integral_mqpReduced_one_eq_zero ha hτ.1.le, α])
      have hsl_E : Tendsto (fun s : ℝ ↦ (E τ s - 1) / (s - 1))
          (𝓝[Icc 0 1 \ {1}] 1) (𝓝 (∫ v in (0 : ℝ)..τ, α * mbpDecayBase a ^ v)) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hd_E).congr'
          (Filter.Eventually.of_forall fun s ↦ by rw [slope_def_field, hE_one τ hτ.1.le])
      have hE_lim : Tendsto (fun s : ℝ ↦ E τ s) (𝓝[Icc 0 1 \ {1}] 1) (𝓝 1) := by
        have hc := hd_E.continuousWithinAt.mono (sdiff_subset : Icc (0 : ℝ) 1 \ {1} ⊆ Icc 0 1)
        rwa [ContinuousWithinAt, hE_one τ hτ.1.le] at hc
      have hΦ₂_lim : Tendsto (fun s : ℝ ↦ Φ₂ (mbpScaledPGF a τ s)) (𝓝[Icc 0 1 \ {1}] 1)
          (𝓝 σ₂) := by
        have hc := (hΦ₂_cont 1 ⟨by norm_num, le_rfl⟩).tendsto.comp
          (tendsto_mbpScaledPGF_nhdsWithin_one ha hτ.1.le)
        rwa [hΦ₂_one, hσ₂_val] at hc
      have h1_lim := (((tendsto_const_nhds (x := mbpDecayBase a ^ τ)).mul hE_lim).mul hsl_U).mul
        hΦ₂_lim
      have h2_lim := (tendsto_const_nhds (x := α * mbpDecayBase a ^ τ)).mul hsl_E
      convert h1_lim.add h2_lim using 2; ring
  refine hlim_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  have hint1 : ∫ τ in (0 : ℝ)..t,
      mqpReducedInfinitesimalPGFDeriv a (mbpScaledPGF a τ 1) * (mbpDecayBase a ^ τ * E τ 1) =
      ∫ τ in (0 : ℝ)..t, α * mbpDecayBase a ^ τ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le ht] at hτ
    have hh1_1 : mqpReducedInfinitesimalPGFDeriv a 1 = α := by
      simpa [mqpReducedInfinitesimalPGFDeriv] using hs_h₁.tsum_eq
    rw [mbpScaledPGF_one ha hτ.1.le, hh1_1, hE_one τ hτ.1.le, mul_one]
  have hint_s_int : IntervalIntegrable
      (fun τ : ℝ ↦ mqpReducedInfinitesimalPGFDeriv a (mbpScaledPGF a τ s) *
        (mbpDecayBase a ^ τ * E τ s)) volume 0 t :=
    ((hcont_h₁.comp (continuousOn_mbpScaledPGF_Icc_time har t hs.1) fun τ hτ ↦
      ⟨by linarith [mbpScaledPGF_nonneg har τ hs.1], mbpScaledPGF_le_one ha hτ.1 hs.1⟩).mul
      (((continuous_const.rpow continuous_id
        fun _ ↦ Or.inl (mbpDecayBase_pos a).ne').continuousOn).mul
        (continuousOn_exp_integral_mqpReduced ha t hs.1))).intervalIntegrable_of_Icc ht
  have hint_1_int : IntervalIntegrable (fun τ : ℝ ↦ α * mbpDecayBase a ^ τ) volume 0 t :=
    (continuous_const.mul (continuous_const.rpow continuous_id
      fun _ ↦ Or.inl (mbpDecayBase_pos a).ne')).intervalIntegrable 0 t
  dsimp only [E] at hint1 hint_s_int
  rw [hint1, ← intervalIntegral.integral_sub hint_s_int hint_1_int,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le ht] at hτ
  have hfac_τ := hh₁_fac _ ⟨mbpScaledPGF_nonneg har τ hs.1, mbpScaledPGF_le_one ha hτ.1.le hs.1⟩
  have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
  rw [show mqpReducedInfinitesimalPGFDeriv a (mbpScaledPGF a τ s) =
    α + (mbpScaledPGF a τ s - 1) * Φ₂ (mbpScaledPGF a τ s) by linarith]
  field_simp [hs_ne]; ring

/-- Exact repaired second-moment and variance identities for the Markov Q-process under finite
second infinitesimal moment `Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpIntensity a j)`. -/
theorem tsum_sq_sub_mean_mqpTransitionProb_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpIntensity a j))
    {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    let μ := ∑' j : ℕ, (j : ℝ) * mqpTransitionProb a i j t
    let α := mqpInfinitesimalMean a
    let σ₂ := (∑' j : ℕ, (j : ℝ) ^ 2 * mqpIntensity a j) - 3 * α
    let varVal :=
      if mbpDecayBase a < 1 then
        let γ := α / |Real.log (mbpDecayBase a)|
        (γ + ((i - 1 : ℕ) : ℝ) * (1 + γ) * mbpDecayBase a ^ t) * (1 - mbpDecayBase a ^ t) +
          1 / 2 * γ ^ 2 * (1 - mbpDecayBase a ^ t) ^ 2 +
          σ₂ / (2 * |Real.log (mbpDecayBase a)|) * (1 - mbpDecayBase a ^ (2 * t))
      else
        α * (i : ℝ) * t + 1 / 2 * α ^ 2 * t ^ 2 + σ₂ * t
    Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpTransitionProb a i j t) ∧
    Summable (fun j : ℕ ↦ ((j : ℝ) - μ) ^ 2 * mqpTransitionProb a i j t) ∧
    (∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * mqpTransitionProb a i j t) =
      (∑' j : ℕ, (j : ℝ) ^ 2 * mqpTransitionProb a i j t) - μ ^ 2 ∧
    (∑' j : ℕ, (j : ℝ) ^ 2 * mqpTransitionProb a i j t) - μ ^ 2 = varVal := by
  dsimp only
  obtain ⟨hm, _, _⟩ := summable_moments_of_sq_mqpIntensity ha h2
  obtain ⟨hs_h₁, _, _, _, _⟩ := mqpReducedInfinitesimalPGFDeriv_props ha hm
  let m : ℕ := i - 1
  let U₁ : ℝ := mbpDecayBase a ^ t
  let α : ℝ := mqpInfinitesimalMean a
  let σ₂ : ℝ := (∑' j : ℕ, (j : ℝ) ^ 2 * mqpIntensity a j) - 3 * α
  let J : ℝ := ∫ τ in (0 : ℝ)..t, α * mbpDecayBase a ^ τ
  let K : ℝ := ∫ τ in (0 : ℝ)..t,
    (σ₂ * (mbpDecayBase a ^ τ) ^ 2 +
      α * mbpDecayBase a ^ τ * ∫ v in (0 : ℝ)..τ, α * mbpDecayBase a ^ v)
  let I : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s)
  let I₁ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..t,
    mqpReducedInfinitesimalPGFDeriv a (mbpScaledPGF a τ s) *
      (mbpDecayBase a ^ τ * Real.exp (∫ v in (0 : ℝ)..τ,
        mqpReducedInfinitesimalPGF a (mbpScaledPGF a v s)))
  let c : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * mqpTransitionProb a i (k + 1) t
  have hc0 : ∀ k : ℕ, 0 ≤ c k := fun k ↦
    mul_nonneg (by positivity) (mqpTransitionProb_nonneg ha i (k + 1) t)
  have hJ_eval : J = α * if mbpDecayBase a < 1 then
      (1 - mbpDecayBase a ^ t) / |Real.log (mbpDecayBase a)| else t := by
    dsimp only [J]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow_of_mem_Ioc (mbpDecayBase_pos a) (mbpDecayBase_le_one ha)]
  have hM₁_hasSum : HasSum (fun j : ℕ ↦ (j : ℝ) * mqpTransitionProb a i j t)
      (1 + (m : ℝ) * U₁ + J) := by
    have hs := hasSum_mul_mqpTransitionProb ha hm hi ht
    have heq : ((i - 1 : ℕ) : ℝ) * mbpDecayBase a ^ t +
        (if mbpDecayBase a < 1 then
          1 + mqpInfinitesimalMean a / |Real.log (mbpDecayBase a)| * (1 - mbpDecayBase a ^ t)
        else mqpInfinitesimalMean a * t + 1) = 1 + (m : ℝ) * U₁ + J := by
      rw [hJ_eval]; dsimp only [m, U₁, α]
      by_cases hlt : mbpDecayBase a < 1 <;> simp only [hlt, ↓reduceIte, div_eq_mul_inv] <;> ring
    rwa [heq] at hs
  have hc_hasSum : HasSum c (1 + (m : ℝ) * U₁ + J) := by
    have hs1 := (hasSum_nat_add_iff' 1).mpr hM₁_hasSum
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hs1; exact hs1
  have hI_one : I 1 = 0 := integral_mqpReduced_one_eq_zero ha ht
  have hI₁_one : I₁ 1 = J := by
    dsimp only [I₁, J]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le ht] at hτ
    have hh1_1 : mqpReducedInfinitesimalPGFDeriv a 1 = α := by
      simpa [mqpReducedInfinitesimalPGFDeriv] using hs_h₁.tsum_eq
    rw [mbpScaledPGF_one ha hτ.1.le, hh1_1, integral_mqpReduced_one_eq_zero ha hτ.1.le,
      Real.exp_zero, mul_one]
  let G₁_closed : ℝ → ℝ := fun s ↦
    (mbpScaledPGF a t s) ^ m * (1 + s * I₁ s) * Real.exp (I s) +
      (m : ℝ) * U₁ * s * (mbpScaledPGF a t s) ^ (m - 1) * Real.exp (2 * I s)
  have hG₁_eq_Ioc : ∀ s ∈ Ioc (0 : ℝ) 1, (∑' k : ℕ, c k * s ^ k) = G₁_closed s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp only [one_pow, mul_one, hc_hasSum.tsum_eq, G₁_closed, mbpScaledPGF_one ha ht,
        hI_one, hI₁_one, Real.exp_zero, mul_zero]; ring
    · have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hlt⟩
      have hd_pow : HasDerivAt (mqpPGF a i t) (∑' k : ℕ, c k * s ^ k) s := by
        have hd_tail := hasDerivAt_tsum_of_isPreconnected hc_hasSum.summable
          isOpen_Ioo isPreconnected_Ioo
          (g := fun k x ↦ mqpTransitionProb a i (k + 1) t * x ^ (k + 1))
          (g' := fun k x ↦ c k * x ^ k)
          (fun k x _ ↦ ((hasDerivAt_pow (k + 1) x).const_mul
            (mqpTransitionProb a i (k + 1) t)).congr_deriv
            (by dsimp only [c]; simp only [Nat.add_sub_cancel]; ring))
          (fun k x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 k), abs_pow]
            exact mul_le_of_le_one_right (hc0 k) (pow_le_one₀ (abs_nonneg x) (abs_lt.mpr hx).le))
          (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
          (by simp) ⟨by linarith [hs_oo.1], hs_oo.2⟩
        refine hd_tail.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with x hx
        have hs_x := (hasSum_nat_add_iff' 1).mpr
          ((summable_mqpPGF ha hi ht (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩)).hasSum)
        simp only [Finset.sum_range_one, mqpTransitionProb_zero_right, zero_mul, sub_zero] at hs_x
        rw [mqpPGF_def, ← hs_x.tsum_eq]
      have hd_sUm : HasDerivAt (fun x : ℝ ↦ x * (mbpScaledPGF a t x) ^ m)
          (1 * (mbpScaledPGF a t s) ^ m +
            s * ((m : ℝ) * (mbpScaledPGF a t s) ^ (m - 1) * (U₁ * Real.exp (I s)))) s :=
        (hasDerivAt_id s).mul ((hasDerivAt_mbpScaledPGF_right_eq_exp ha ht hs_oo).pow m)
      have hd_exp_s : HasDerivAt (fun x : ℝ ↦ Real.exp (I x)) (Real.exp (I s) * I₁ s) s :=
        (hasDerivAt_integral_mqpReduced_Ioo ha hm ht hs_oo).exp
      have hd_closed : HasDerivAt (mqpPGF a i t) (G₁_closed s) s := by
        have hp := (hd_sUm.mul hd_exp_s).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with x hx
          exact mqpPGF_eq_exp_integral ha hi ht ⟨hx.1.le, hx.2⟩)
        refine hp.congr_deriv ?_
        dsimp only [G₁_closed]; rw [two_mul, Real.exp_add]; ring
      exact hd_pow.unique hd_closed
  have hd_U1 := hasDerivWithinAt_mbpScaledPGF_right_one ha ht
  have hd_I1 : HasDerivWithinAt I J (Icc (0 : ℝ) 1) 1 :=
    hasDerivWithinAt_integral_mqpReduced_one ha hm ht
  have hd_I₁1 : HasDerivWithinAt I₁ K (Icc (0 : ℝ) 1) 1 :=
    hasDerivWithinAt_integral_mqpReducedDeriv_one ha h2 ht
  have hd_Um1 : HasDerivWithinAt (fun s : ℝ ↦ (mbpScaledPGF a t s) ^ m)
      ((m : ℝ) * U₁) (Icc (0 : ℝ) 1) 1 := by
    have hp := hd_U1.pow m; rwa [mbpScaledPGF_one ha ht, one_pow, mul_one] at hp
  have hd_Um2 : HasDerivWithinAt (fun s : ℝ ↦ (mbpScaledPGF a t s) ^ (m - 1))
      (((m - 1 : ℕ) : ℝ) * U₁) (Icc (0 : ℝ) 1) 1 := by
    have hp := hd_U1.pow (m - 1); rwa [mbpScaledPGF_one ha ht, one_pow, mul_one] at hp
  have hd_1sI₁ : HasDerivWithinAt (fun s : ℝ ↦ 1 + s * I₁ s) (J + K) (Icc (0 : ℝ) 1) 1 :=
    (((hasDerivWithinAt_id (1 : ℝ) (Icc 0 1)).mul hd_I₁1).const_add 1).congr_deriv
      (by simp [hI₁_one])
  have hd_exp1 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (I s)) J (Icc (0 : ℝ) 1) 1 :=
    hd_I1.exp.congr_deriv (by simp [hI_one])
  have hd_exp2 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (2 * I s)) (2 * J) (Icc (0 : ℝ) 1) 1 :=
    ((hd_I1.const_mul 2).exp).congr_deriv (by simp [hI_one])
  let M₂ : ℝ := (m : ℝ) * ((m : ℝ) - 1) * U₁ ^ 2 + (m : ℝ) * U₁ * (2 + 3 * J) + 2 * J + J ^ 2 + K
  have hm_cast : (m : ℝ) * ((m - 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    rcases m with _ | r <;> simp [Nat.cast_add, Nat.cast_one]
  have hd_G₁_closed : HasDerivWithinAt G₁_closed M₂ (Icc (0 : ℝ) 1) 1 := by
    have hd_A := (hd_Um1.mul hd_1sI₁).mul hd_exp1
    have hd_B := (((hasDerivWithinAt_id (1 : ℝ) (Icc 0 1)).const_mul ((m : ℝ) * U₁)).mul
      hd_Um2).mul hd_exp2
    refine (hd_A.add hd_B).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, mbpScaledPGF_one ha ht, one_pow, hI₁_one, hI_one, mul_zero,
      Real.exp_zero]
    dsimp only [M₂]
    rw [show (m : ℝ) * U₁ * 1 * (((m - 1 : ℕ) : ℝ) * U₁) =
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * U₁ ^ 2 by ring, hm_cast]; ring
  have hd_G₁_Ioc : HasDerivWithinAt (fun s : ℝ ↦ ∑' k : ℕ, c k * s ^ k) M₂ (Ioc (0 : ℝ) 1) 1 :=
    (hd_G₁_closed.mono Ioc_subset_Icc_self).congr hG₁_eq_Ioc (hG₁_eq_Ioc 1 ⟨zero_lt_one, le_rfl⟩)
  have hd_G₁_Icc : HasDerivWithinAt (fun s : ℝ ↦ ∑' k : ℕ, c k * s ^ k) M₂ (Icc (0 : ℝ) 1) 1 :=
    hd_G₁_Ioc.mono_of_mem_nhdsWithin (by
      have hmem : Ioi (0 : ℝ) ∈ 𝓝[Icc (0 : ℝ) 1] 1 :=
        nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
      filter_upwards [hmem, self_mem_nhdsWithin] with x hx0 hx1
      exact ⟨hx0, hx1.2⟩)
  have hs_kc := hasSum_mul_of_hasDerivWithinAt_tsum hc0 hc_hasSum hd_G₁_Icc
  have hs_fact : HasSum (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * mqpTransitionProb a i j t) M₂ := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_sub, zero_mul, sub_zero]
    exact hs_kc.congr_fun fun k ↦ by dsimp only [c]; push_cast; ring
  let M₁ : ℝ := 1 + (m : ℝ) * U₁ + J
  have hs_sq : HasSum (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpTransitionProb a i j t) (M₂ + M₁) :=
    (hs_fact.add hM₁_hasSum).congr_fun fun j ↦ by ring
  have hμ_eq : (∑' j : ℕ, (j : ℝ) * mqpTransitionProb a i j t) = M₁ := hM₁_hasSum.tsum_eq
  have hs_var : HasSum (fun j : ℕ ↦ ((j : ℝ) - M₁) ^ 2 * mqpTransitionProb a i j t)
      ((M₂ + M₁) - M₁ ^ 2) := by
    have hcomb := (hs_sq.sub (hM₁_hasSum.mul_left (2 * M₁))).add
      ((hasSum_mqpTransitionProb ha hi ht).mul_left (M₁ ^ 2))
    rw [show M₂ + M₁ - 2 * M₁ * M₁ + M₁ ^ 2 * 1 = M₂ + M₁ - M₁ ^ 2 by ring] at hcomb
    exact hcomb.congr_fun fun j ↦ by ring
  have hK_eval : K = 1 / 2 * J ^ 2 +
      σ₂ * if mbpDecayBase a < 1 then
        (1 - mbpDecayBase a ^ (2 * t)) / (2 * |Real.log (mbpDecayBase a)|) else t := by
    have hb0 := mbpDecayBase_pos a
    have hb1 := mbpDecayBase_le_one ha
    have hf1_c : Continuous (fun τ : ℝ ↦ α * mbpDecayBase a ^ τ) :=
      continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl hb0.ne')
    have hf2_c : Continuous (fun τ : ℝ ↦ σ₂ * (mbpDecayBase a ^ τ) ^ 2) :=
      continuous_const.mul ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hb0.ne').pow 2)
    let Jf : ℝ → ℝ := fun τ ↦ ∫ v in (0 : ℝ)..τ, α * mbpDecayBase a ^ v
    have hJf_d : ∀ τ : ℝ, HasDerivAt Jf (α * mbpDecayBase a ^ τ) τ := fun τ ↦
      intervalIntegral.integral_hasDerivAt_right (hf1_c.intervalIntegrable 0 τ)
        (hf1_c.stronglyMeasurableAtFilter _ _) hf1_c.continuousAt
    have hJf_c : Continuous Jf := continuous_iff_continuousAt.mpr fun τ ↦ (hJf_d τ).continuousAt
    have hint_J : ∫ τ in (0 : ℝ)..t, α * mbpDecayBase a ^ τ * Jf τ = 1 / 2 * J ^ 2 := by
      have hd_sq : ∀ τ ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun x ↦ 1 / 2 * (Jf x) ^ 2) (α * mbpDecayBase a ^ τ * Jf τ) τ :=
        fun τ _ ↦ (((hJf_d τ).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sq
        ((hf1_c.mul hJf_c).intervalIntegrable 0 t), show Jf 0 = 0 by simp [Jf]]
      dsimp only [Jf, J]; ring
    have hint_σ : ∫ τ in (0 : ℝ)..t, σ₂ * (mbpDecayBase a ^ τ) ^ 2 =
        σ₂ * if mbpDecayBase a < 1 then
          (1 - mbpDecayBase a ^ (2 * t)) / (2 * |Real.log (mbpDecayBase a)|) else t := by
      have hpow2 : ∀ τ : ℝ, (mbpDecayBase a ^ τ) ^ 2 = (mbpDecayBase a ^ 2) ^ τ := fun τ ↦ by
        rw [← Real.rpow_natCast (mbpDecayBase a ^ τ) 2, ← Real.rpow_mul hb0.le,
          ← Real.rpow_natCast (mbpDecayBase a) 2, ← Real.rpow_mul hb0.le, Nat.cast_ofNat, mul_comm]
      simp_rw [hpow2]
      rw [intervalIntegral.integral_const_mul, integral_rpow_of_mem_Ioc (sq_pos_of_pos hb0)
        ((mul_le_of_le_one_right hb0.le hb1).trans hb1 |> fun h ↦ by rwa [sq])]
      congr 1
      have hlt_iff : mbpDecayBase a ^ 2 < 1 ↔ mbpDecayBase a < 1 :=
        ⟨fun hlt2 ↦ by
          by_contra hge; rw [le_antisymm hb1 (not_lt.mp hge)] at hlt2; norm_num at hlt2,
         fun hlt1 ↦ by nlinarith⟩
      by_cases hlt : mbpDecayBase a < 1
      · simp only [hlt, hlt_iff.mpr hlt, ↓reduceIte]
        rw [show (mbpDecayBase a ^ 2) ^ t = mbpDecayBase a ^ (2 * t) by
            rw [← Real.rpow_natCast (mbpDecayBase a) 2, ← Real.rpow_mul hb0.le, Nat.cast_ofNat],
          Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · simp only [hlt, mt hlt_iff.mp hlt, ↓reduceIte]
    dsimp only [K]
    have hadd_eq : ∫ τ in (0 : ℝ)..t,
        (σ₂ * (mbpDecayBase a ^ τ) ^ 2 +
          α * mbpDecayBase a ^ τ * ∫ v in (0 : ℝ)..τ, α * mbpDecayBase a ^ v) =
        (∫ τ in (0 : ℝ)..t, σ₂ * (mbpDecayBase a ^ τ) ^ 2) +
          ∫ τ in (0 : ℝ)..t, α * mbpDecayBase a ^ τ * Jf τ :=
      intervalIntegral.integral_add (hf2_c.intervalIntegrable 0 t)
        ((hf1_c.mul hJf_c).intervalIntegrable 0 t)
    rw [hadd_eq, hint_σ, hint_J]; ring
  have hvar_alg : M₂ + M₁ - M₁ ^ 2 =
      if mbpDecayBase a < 1 then
        let γ := α / |Real.log (mbpDecayBase a)|
        (γ + ((i - 1 : ℕ) : ℝ) * (1 + γ) * mbpDecayBase a ^ t) * (1 - mbpDecayBase a ^ t) +
          1 / 2 * γ ^ 2 * (1 - mbpDecayBase a ^ t) ^ 2 +
          σ₂ / (2 * |Real.log (mbpDecayBase a)|) * (1 - mbpDecayBase a ^ (2 * t))
      else
        α * (i : ℝ) * t + 1 / 2 * α ^ 2 * t ^ 2 + σ₂ * t := by
    rw [show M₂ + M₁ - M₁ ^ 2 = (m : ℝ) * U₁ * (1 - U₁ + J) + J + K by dsimp only [M₂, M₁]; ring,
      hK_eval, hJ_eval]
    by_cases hlt : mbpDecayBase a < 1
    · simp only [hlt, ↓reduceIte, m, U₁, div_eq_mul_inv, mul_inv]; ring
    · have hb_eq : mbpDecayBase a = 1 := le_antisymm (mbpDecayBase_le_one ha) (not_lt.mp hlt)
      simp only [hb_eq, lt_irrefl, ↓reduceIte, m, U₁, Real.one_rpow, Nat.cast_sub hi, Nat.cast_one]
      ring
  exact ⟨hs_sq.summable, hμ_eq.symm ▸ hs_var.summable,
    by rw [hμ_eq, hs_var.tsum_eq, hs_sq.tsum_eq], by rw [hμ_eq, hs_sq.tsum_eq, hvar_alg]⟩

/-- Counterexample on `binaryMBPRates 1 1` at $i = 1$ and $t = 1$: for the critical binary MBP
($\beta = 1$, $\alpha = 2$), the exact variance is $\mathrm{Var}_1 W(1) = 4$, whereas the
printed explosive variance formula $\alpha i t$ evaluates to $2 \ne 4$. -/
theorem mqpVariance_formula_counterexample :
    let a := binaryMBPRates 1 1
    let μ := ∑' j : ℕ, (j : ℝ) * mqpTransitionProb a 1 j 1
    HasFiniteBranchingMean a ∧
    IsExplosiveMQP a ∧
    Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpIntensity a j) ∧
    mqpInfinitesimalMean a = 2 ∧
    μ = 3 ∧
    (∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * mqpTransitionProb a 1 j 1) = 4 ∧
    (∑' j : ℕ, ((j : ℝ) - μ) ^ 2 * mqpTransitionProb a 1 j 1) ≠
      mqpInfinitesimalMean a * (1 : ℝ) * 1 := by
  dsimp only
  let a := binaryMBPRates 1 1
  have ha : HasFiniteBranchingMean a :=
    hasFiniteBranchingMean_binaryMBPRates zero_lt_one zero_lt_one
  have hexp : IsExplosiveMQP a :=
    (isExplosiveMQP_iff_isCriticalMBP ha).mpr (isCriticalMBP_binaryMBPRates zero_lt_one)
  have hq : mbpExtinctionProb a = 1 := by
    dsimp only [a]; rw [mbpExtinctionProb_binaryMBPRates zero_lt_one zero_lt_one]; norm_num
  have hβ : mbpDecayBase a = 1 := (isExplosiveMQP_iff a).mp hexp
  have hlam0 : mqpIntensity a 0 = 0 := mqpIntensity_zero a
  have hlam1 : mqpIntensity a 1 = -2 := by
    rw [mqpIntensity_one, hβ, Real.log_one, sub_zero]; dsimp only [a]
    rw [binaryMBPRates_one]; norm_num
  have hlam2 : mqpIntensity a 2 = 2 := by
    rw [mqpIntensity_of_ge_two a le_rfl, hq]; dsimp only [a]
    rw [binaryMBPRates_two]; norm_num
  have hlam_ge3 : ∀ j ≥ 3, mqpIntensity a j = 0 := fun j hj ↦ by
    rw [mqpIntensity_of_ge_two a (by omega)]; dsimp only [a]
    rw [binaryMBPRates_of_ge_three 1 1 hj, mul_zero]
  have h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * mqpIntensity a j) :=
    summable_of_ne_finset_zero (s := Finset.range 3) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; rw [hlam_ge3 j hj, mul_zero]
  have hα : mqpInfinitesimalMean a = 2 := by
    rw [mqpInfinitesimalMean_def, tsum_eq_sum (s := Finset.range 3) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; rw [hlam_ge3 j hj, mul_zero]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlam0, hlam1, hlam2]; norm_num
  have hsq_sum : (∑' j : ℕ, (j : ℝ) ^ 2 * mqpIntensity a j) = 6 := by
    rw [tsum_eq_sum (s := Finset.range 3) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; rw [hlam_ge3 j hj, mul_zero]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlam0, hlam1, hlam2]; norm_num
  obtain ⟨hm, _, _⟩ := summable_moments_of_sq_mqpIntensity ha h2
  have hμ : (∑' j : ℕ, (j : ℝ) * mqpTransitionProb a 1 j 1) = 3 := by
    rw [(tsum_mul_mqpTransitionProb_eq ha hm le_rfl zero_le_one).2, hβ, hα]; norm_num
  obtain ⟨_, _, hvar1, hvar2⟩ := tsum_sq_sub_mean_mqpTransitionProb_eq ha h2 le_rfl zero_le_one
  have hvar : (∑' j : ℕ, ((j : ℝ) - ∑' k : ℕ, (k : ℝ) * mqpTransitionProb a 1 k 1) ^ 2 *
      mqpTransitionProb a 1 j 1) = 4 := by
    rw [hvar1, hvar2, hβ, hα, hsq_sum]; norm_num
  exact ⟨ha, hexp, h2, hα, hμ, hvar, by rw [hvar, hα]; norm_num⟩

end Papers.arxiv_2201_01941
