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

public import «Papers».arxiv_2201_01941.MonotoneRatio

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv

/-!
# Functional Equation, $\lambda$-Invariant Measures, and Uniqueness up to Scale

This module establishes the generating-function functional equation, $\lambda_{\mathcal{S}}$-measure
invariance, critical stationarity, and uniqueness up to a multiplicative constant for the monotone
ratio limits $\{\mu_j\}$ and arbitrary $\lambda_{\mathcal{S}}$-invariant measures of a
continuous-time monotype Markov branching process under finite branching mean alone
(`ProbabilityTheory.HasFiniteBranchingMean`), formalizing Theorem 5 (Eqs. (3.2)–(3.3)) and the
critical stationary-measure display (`main.tex` line 715) of Azam A. Imomov's paper
*"On conditioned limit structure of the Markov Branching Process without finite second moment"*
(`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_01941.theorem5_functional_eq`: functional equation
  $\mathbf{M}(F(t; s)) = \beta^t \mathbf{M}(s) + \mathbf{M}(F(t; 0))$ for $t \ge 0$ and
  $s \in [0, 1)$.
- `Papers.arxiv_2201_01941.theorem5_invariant_eq`,
  `Papers.arxiv_2201_01941.isLambdaInvariantMeasure_mbpRatioLimit`,
  `Papers.arxiv_2201_01941.isStationaryMeasure_mbpRatioLimit_of_isCriticalMBP`:
  $\beta^t$-invariance $\beta^t \mu_j = \sum_{k=1}^\infty \mu_k P_{kj}(t)$,
  $\lambda_{\mathcal{S}}$-invariance of $\{\mu_j\}$, and critical stationarity ($\beta = 1$).
- `Papers.arxiv_2201_01941.theorem5_uniqueness_upto_const`,
  `Papers.arxiv_2201_01941.eq_const_mul_mbpRatioLimit_of_isLambdaInvariantMeasure`:
  uniqueness up to a multiplicative constant for non-negative power-series solutions on $[0, q)$
  and for $\lambda_{\mathcal{S}}$-invariant measures on $\mathcal{S} = \{1, 2, \dots\}$.
- `Papers.arxiv_2201_01941.theorem5_strict_uniqueness_counterexample`: concrete binary branching
  counterexample to unnormalized uniqueness without fixing the scale $c_1 = 1$.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`):
  - Section 3, Theorem 5 (lines 609–625, Eqs. (3.2)–(3.3)): `theorem5_functional_eq`,
    `theorem5_invariant_eq`, `isLambdaInvariantMeasure_mbpRatioLimit`,
    `theorem5_uniqueness_upto_const`, `eq_const_mul_mbpRatioLimit_of_isLambdaInvariantMeasure`,
    `theorem5_strict_uniqueness_counterexample`.
  - Section 3, critical invariant-measure identity (lines 711–717):
    `isStationaryMeasure_mbpRatioLimit_of_isCriticalMBP`.

## Formalization notes

- In Theorem 5 (`main.tex` lines 623–624), the homogeneous linear functional equation (3.3)
  $\mathbf{M}(F(t; s)) = \beta^t \mathbf{M}(s) + \mathbf{M}(F(t; 0))$ is scale-invariant: any
  non-negative scalar multiple $c \mathbf{M}(s)$ ($c \ge 0$) is again a power series with
  non-negative coefficients on $[0, q)$ solving (3.3). Uniqueness therefore holds up to a
  multiplicative constant $c_1$ (`theorem5_uniqueness_upto_const`), whereas literal uniqueness
  without fixing $c_1 = 1$ fails (`theorem5_strict_uniqueness_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2201_01941

section LambdaInvarianceAndUniqueness

private lemma mbpTransitionProb_zero_right_eq_pow {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mbpTransitionProb a i 0 t = (mbpPGF a t 0) ^ i := by
  have h := tsum_mbpTransitionProb_mul_pow ha i ht (by norm_num : |(0 : ℝ)| ≤ 1)
  rw [tsum_eq_single 0] at h
  · simpa using h
  · intro j hj; simp [zero_pow hj]

private lemma exp_neg_mbpStateDecayParam_mul {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (t : ℝ) :
    Real.exp (-mbpStateDecayParam a * t) = mbpDecayBase a ^ t := by
  have hlog_nonpos : Real.log (mbpDecayBase a) ≤ 0 :=
    Real.log_nonpos (mbpDecayBase_pos a).le (mbpDecayBase_le_one ha)
  rw [mbpStateDecayParam_def, abs_of_nonpos hlog_nonpos, neg_neg,
    Real.rpow_def_of_pos (mbpDecayBase_pos a)]

/-- Functional equation for $\mathbf{M}(s)$: for every $t \ge 0$ and $s \in [0, 1)$,
$\mathbf{M}(F(t; s)) = \beta^t \mathbf{M}(s) + \mathbf{M}(F(t; 0))$. -/
theorem theorem5_functional_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpRatioPGF a (mbpPGF a t s) =
      mbpDecayBase a ^ t * mbpRatioPGF a s + mbpRatioPGF a (mbpPGF a t 0) := by
  have har := ha.isMarkovBranchingRates
  have hFs_nn : 0 ≤ mbpPGF a t s := mbpPGF_nonneg har t ⟨hs0, hs1.le⟩
  have hFs_lt1 : mbpPGF a t s < 1 := mbpPGF_lt_one_of_lt_one ha ht hs0 hs1
  have hF0_nn : 0 ≤ mbpPGF a t 0 := mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩
  have hF0_lt1 : mbpPGF a t 0 < 1 := mbpPGF_lt_one_of_lt_one ha ht le_rfl zero_lt_one
  have hlhs : Tendsto (fun τ : ℝ ↦
      mbpRatioPGFTime a 1 τ (mbpPGF a t s) - mbpRatioPGFTime a 1 τ (mbpPGF a t 0))
      atTop (𝓝 (mbpRatioPGF a (mbpPGF a t s) - mbpRatioPGF a (mbpPGF a t 0))) :=
    (tendsto_mbpRatioPGFTime_one ha hFs_nn hFs_lt1).sub
      (tendsto_mbpRatioPGFTime_one ha hF0_nn hF0_lt1)
  have hrhs : Tendsto (fun τ : ℝ ↦
      (mbpTransitionProb a 1 1 (t + τ) / mbpTransitionProb a 1 1 τ) *
        mbpRatioPGFTime a 1 (t + τ) s)
      atTop (𝓝 (mbpDecayBase a ^ t * mbpRatioPGF a s)) :=
    (tendsto_mbpTransitionProb_one_one_add ha ht).mul
      ((tendsto_mbpRatioPGFTime_one ha hs0 hs1).comp
        (tendsto_atTop_add_const_left atTop t tendsto_id))
  have heq : (fun τ : ℝ ↦
      mbpRatioPGFTime a 1 τ (mbpPGF a t s) - mbpRatioPGFTime a 1 τ (mbpPGF a t 0)) =ᶠ[atTop]
      fun τ : ℝ ↦ (mbpTransitionProb a 1 1 (t + τ) / mbpTransitionProb a 1 1 τ) *
        mbpRatioPGFTime a 1 (t + τ) s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have htτ : 0 < t + τ := by linarith
    rw [(mbpRatioPGFTime_one_eq ha hτ hFs_nn hFs_lt1).1,
      (mbpRatioPGFTime_one_eq ha hτ hF0_nn hF0_lt1).1,
      (mbpRatioPGFTime_one_eq ha htτ hs0 hs1).1,
      ← mbpPGF_add ha hτ.le ht ⟨by linarith, hs1.le⟩,
      ← mbpPGF_add ha hτ.le ht (by norm_num), add_comm τ t]
    have hp_ne : mbpTransitionProb a 1 1 (t + τ) ≠ 0 :=
      (mbpTransitionProb_pos ha le_rfl 1 htτ).ne'
    field_simp [hp_ne]
    ring
  linarith [tendsto_nhds_unique (hlhs.congr' heq) hrhs]

private lemma eq_zero_of_tsum_mul_pow_eq_zero {e : ℕ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsum : Summable (fun j : ℕ ↦ |e j| * r₀ ^ j))
    (hzero : ∀ s ∈ Ico (0 : ℝ) r₀, ∑' j : ℕ, e j * s ^ j = 0) :
    ∀ j : ℕ, e j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_contra hne
    have habs_pos : 0 < |e j| := abs_pos.mpr hne
    have hsum_tail : Summable (fun k : ℕ ↦ |e (k + (j + 1))| * r₀ ^ k) := by
      have hshift := (summable_nat_add_iff (j + 1)).mpr hsum
      refine (hshift.div_const (r₀ ^ (j + 1))).congr fun k ↦ ?_
      rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero (j + 1) hr₀.ne')]
    let C : ℝ := ∑' k : ℕ, |e (k + (j + 1))| * r₀ ^ k
    have hC_nn : 0 ≤ C := tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr₀.le k)
    let s : ℝ := min (r₀ / 2) (|e j| / (2 * (C + 1)))
    have hs_pos : 0 < s := lt_min (half_pos hr₀) (div_pos habs_pos (by linarith))
    have hs_lt : s < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hsum_s : Summable (fun m : ℕ ↦ e m * s ^ m) :=
      Summable.of_norm_bounded hsum fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hs_pos.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs_lt.le m) (abs_nonneg _)
    have hsplit := hsum_s.sum_add_tsum_nat_add j
    rw [hzero s ⟨hs_pos.le, hs_lt⟩, Finset.sum_eq_zero fun m hm ↦ by
      rw [ih m (Finset.mem_range.mp hm), zero_mul], zero_add] at hsplit
    have hsum_sh : Summable (fun k : ℕ ↦ e (k + j) * s ^ k) := by
      refine (((summable_nat_add_iff j).mpr hsum_s).div_const (s ^ j)).congr fun k ↦ ?_
      rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero j hs_pos.ne')]
    have hsh_zero : ∑' k : ℕ, e (k + j) * s ^ k = 0 := by
      have h1 : (∑' k : ℕ, e (k + j) * s ^ k) * s ^ j = 0 := by
        rw [← tsum_mul_right]
        simpa [pow_add, mul_assoc] using hsplit
      exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero j hs_pos.ne')
    rw [hsum_sh.tsum_eq_zero_add, zero_add, pow_zero, mul_one] at hsh_zero
    have htail_s : Summable (fun k : ℕ ↦ e (k + 1 + j) * s ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_sh
    have hbd : |e j| ≤ C * s := by
      have heq : e j = -(∑' k : ℕ, e (k + 1 + j) * s ^ (k + 1)) :=
        eq_neg_of_add_eq_zero_left hsh_zero
      rw [heq, abs_neg, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm htail_s.norm).trans ?_
      have hbd_sum := htail_s.norm.tsum_le_tsum (fun k ↦ ?_) (hsum_tail.mul_right s)
      · exact hbd_sum.trans_eq tsum_mul_right
      · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hs_pos.le, pow_succ,
          show k + 1 + j = k + (j + 1) by omega, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs_lt.le k) (abs_nonneg _))
          hs_pos.le
    have hs_le : s ≤ |e j| / (2 * (C + 1)) := min_le_right _ _
    have hlt : C * s < |e j| := by
      calc C * s ≤ C * (|e j| / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hs_le hC_nn
        _ = (C / (2 * (C + 1))) * |e j| := by ring
        _ < 1 * |e j| := mul_lt_mul_of_pos_right
            ((div_lt_one (by linarith)).mpr (by linarith)) habs_pos
        _ = |e j| := one_mul _
    linarith

/-- $\beta^t$-invariance of the monotone ratio limits $\{\mu_j\}$: for every $t \ge 0$ and
$j \ge 1$, $\sum_{k = 1}^\infty \mu_k P_{kj}(t)$ converges and equals $\beta^t \mu_j$. -/
theorem theorem5_invariant_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t : ℝ} (ht : 0 ≤ t)
    {j : ℕ} (hj : 1 ≤ j) :
    Summable (fun k : ℕ ↦ mbpRatioLimit a k * mbpTransitionProb a k j t) ∧
      mbpDecayBase a ^ t * mbpRatioLimit a j =
        ∑' k : ℕ, mbpRatioLimit a k * mbpTransitionProb a k j t := by
  have har := ha.isMarkovBranchingRates
  let F : ℕ → ℕ → ℝ := fun k m ↦ mbpRatioLimit a k * mbpTransitionProb a k m t
  have hF_nn : ∀ k m, 0 ≤ F k m := fun k m ↦
    mul_nonneg (mbpRatioLimit_nonneg ha k) (mbpTransitionProb_nonneg a k m t)
  have hprod_sum : ∀ s ∈ Ico (0 : ℝ) 1, Summable (Function.uncurry fun k m ↦ F k m * s ^ m) := by
    intro s hs
    have hFs_nn : 0 ≤ mbpPGF a t s := mbpPGF_nonneg har t ⟨hs.1, hs.2.le⟩
    have hFs_lt1 : mbpPGF a t s < 1 := mbpPGF_lt_one_of_lt_one ha ht hs.1 hs.2
    refine summable_of_sum_le (c := mbpRatioPGF a (mbpPGF a t s))
      (fun p ↦ mul_nonneg (hF_nn p.1 p.2) (pow_nonneg hs.1 p.2)) fun S ↦ ?_
    let N : ℕ := (S.image Prod.fst).sup id + 1
    let M : ℕ := (S.image Prod.snd).sup id + 1
    have hS_sub : S ⊆ Finset.range N ×ˢ Finset.range M := fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)),
        Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp))⟩
    calc ∑ p ∈ S, F p.1 p.2 * s ^ p.2
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range M, F p.1 p.2 * s ^ p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p _ _ ↦
            mul_nonneg (hF_nn p.1 p.2) (pow_nonneg hs.1 p.2)
      _ = ∑ k ∈ Finset.range N, mbpRatioLimit a k *
            ∑ m ∈ Finset.range M, mbpTransitionProb a k m t * s ^ m := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [F]; ring
      _ ≤ ∑ k ∈ Finset.range N, mbpRatioLimit a k * (mbpPGF a t s) ^ k := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left ?_ (mbpRatioLimit_nonneg ha k)
          rw [← tsum_mbpTransitionProb_mul_pow ha k ht (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)]
          have : IsFiniteMeasure (mbpTransitionMeasure a k t) :=
            isFiniteMeasure_mbpTransitionMeasure har k t
          have hs_k : Summable (fun m : ℕ ↦ mbpTransitionProb a k m t * s ^ m) := by
            simpa [mbpTransitionProb_def] using
              (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a k t)
                (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)).summable
          exact hs_k.sum_le_tsum (Finset.range M) fun m _ ↦
            mul_nonneg (mbpTransitionProb_nonneg a k m t) (pow_nonneg hs.1 m)
      _ ≤ mbpRatioPGF a (mbpPGF a t s) := by
          rw [mbpRatioPGF_def]
          exact (summable_mbpRatioLimit_mul_pow ha hFs_nn hFs_lt1).sum_le_tsum (Finset.range N)
            fun k _ ↦ mul_nonneg (mbpRatioLimit_nonneg ha k) (pow_nonneg hFs_nn k)
  have hrow_sum : ∀ m : ℕ, Summable (fun k : ℕ ↦ F k m) := fun m ↦ by
    have hps := hprod_sum (1 / 2) (by norm_num)
    have hcomp : Summable (fun k : ℕ ↦ F k m * (1 / 2 : ℝ) ^ m) :=
      hps.comp_injective (i := fun k : ℕ ↦ (k, m)) fun _ _ h ↦ (Prod.mk.inj h).1
    refine (hcomp.div_const ((1 / 2 : ℝ) ^ m)).congr fun k ↦ ?_
    exact mul_div_cancel_right₀ _ (by positivity)
  let c : ℕ → ℝ := fun m ↦ if m = 0 then 0 else ∑' k : ℕ, F k m
  have hsum_c : ∀ s ∈ Ico (0 : ℝ) 1,
      Summable (fun m : ℕ ↦ c m * s ^ m) ∧
        (∑' m : ℕ, c m * s ^ m) = mbpDecayBase a ^ t * mbpRatioPGF a s := by
    intro s hs
    have hps := hprod_sum s hs
    have hcomm := Summable.tsum_comm hps
    have hrhs_k : (∑' k : ℕ, ∑' m : ℕ, F k m * s ^ m) = mbpRatioPGF a (mbpPGF a t s) := by
      rw [mbpRatioPGF_def]
      refine tsum_congr fun k ↦ ?_
      dsimp only [F]; simp_rw [mul_assoc, tsum_mul_left]
      rw [tsum_mbpTransitionProb_mul_pow ha k ht (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)]
    have hsum_m : Summable (fun m : ℕ ↦ (∑' k : ℕ, F k m) * s ^ m) := by
      refine summable_of_sum_le (c := mbpRatioPGF a (mbpPGF a t s))
        (fun m ↦ mul_nonneg (tsum_nonneg fun k ↦ hF_nn k m) (pow_nonneg hs.1 m)) fun S ↦ ?_
      have hswap : ∑ m ∈ S, (∑' k : ℕ, F k m) * s ^ m =
          ∑' k : ℕ, ∑ m ∈ S, F k m * s ^ m := by
        simp_rw [← tsum_mul_right]
        exact (Summable.tsum_finsetSum fun m _ ↦ (hrow_sum m).mul_right (s ^ m)).symm
      have hdom_k : Summable (fun k : ℕ ↦ ∑' m : ℕ, F k m * s ^ m) := by
        have hsm := summable_mbpRatioLimit_mul_pow ha (mbpPGF_nonneg har t ⟨hs.1, hs.2.le⟩)
          (mbpPGF_lt_one_of_lt_one ha ht hs.1 hs.2)
        refine hsm.congr fun k ↦ ?_
        dsimp only [F]; simp_rw [mul_assoc, tsum_mul_left]
        rw [tsum_mbpTransitionProb_mul_pow ha k ht (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)]
      have hle_k : ∀ k : ℕ, (∑ m ∈ S, F k m * s ^ m) ≤ ∑' m : ℕ, F k m * s ^ m := fun k ↦
        (hps.comp_injective (i := fun m : ℕ ↦ (k, m)) fun _ _ h ↦
          (Prod.mk.inj h).2).sum_le_tsum S fun m _ ↦ mul_nonneg (hF_nn k m) (pow_nonneg hs.1 m)
      rw [hswap, ← hrhs_k]
      exact (Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hF_nn k m) (pow_nonneg hs.1 m)) hle_k hdom_k).tsum_le_tsum hle_k hdom_k
    have h0_eq : (∑' k : ℕ, F k 0) = mbpRatioPGF a (mbpPGF a t 0) := by
      rw [mbpRatioPGF_def]
      exact tsum_congr fun k ↦ by dsimp [F]; rw [mbpTransitionProb_zero_right_eq_pow ha k ht]
    have hcsum_eq : (∑' m : ℕ, c m * s ^ m) =
        (∑' m : ℕ, (∑' k : ℕ, F k m) * s ^ m) - mbpRatioPGF a (mbpPGF a t 0) := by
      have hsub : (fun m : ℕ ↦ c m * s ^ m) = fun m : ℕ ↦
          (∑' k : ℕ, F k m) * s ^ m - (if m = 0 then mbpRatioPGF a (mbpPGF a t 0) else 0) := by
        ext m; rcases eq_or_ne m 0 with rfl | hm
        · simp [c, h0_eq]
        · simp [c, hm]
      have hfin : Summable (fun m : ℕ ↦ if m = 0 then mbpRatioPGF a (mbpPGF a t 0) else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp at hm; simp [hm]
      rw [hsub, hsum_m.tsum_sub hfin, tsum_ite_eq]
    have hsc : Summable (fun m : ℕ ↦ c m * s ^ m) := by
      refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hsum_m
      · rcases eq_or_ne m 0 with rfl | hm
        · simp [c]
        · simp only [c, hm, ↓reduceIte]
          exact mul_nonneg (tsum_nonneg fun k ↦ hF_nn k m) (pow_nonneg hs.1 m)
      · rcases eq_or_ne m 0 with rfl | hm
        · simp only [c, ↓reduceIte, pow_zero, mul_one]; exact tsum_nonneg fun k ↦ hF_nn k 0
        · simp [c, hm]
    refine ⟨hsc, ?_⟩
    rw [hcsum_eq]
    have htot : (∑' m : ℕ, (∑' k : ℕ, F k m) * s ^ m) = mbpRatioPGF a (mbpPGF a t s) := by
      simp_rw [← tsum_mul_right]; rw [hcomm, hrhs_k]
    rw [htot, theorem5_functional_eq ha ht hs.1 hs.2]; ring
  have he_zero := eq_zero_of_tsum_mul_pow_eq_zero (r₀ := 1 / 2) (by norm_num)
    (e := fun m ↦ mbpDecayBase a ^ t * mbpRatioLimit a m - c m)
    (by
      have h1 := (summable_mbpRatioLimit_mul_pow ha (s := 1 / 2) (by norm_num)
        (by norm_num)).mul_left (mbpDecayBase a ^ t)
      have h2 := (hsum_c (1 / 2) (by norm_num)).1
      refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (by positivity))
        (fun m ↦ ?_) (h1.add h2)
      have hc_nn : 0 ≤ c m := by
        rcases eq_or_ne m 0 with rfl | hm
        · simp [c]
        · simp only [c, hm, ↓reduceIte]; exact tsum_nonneg fun k ↦ hF_nn k m
      have hμ_nn : 0 ≤ mbpDecayBase a ^ t * mbpRatioLimit a m :=
        mul_nonneg (Real.rpow_nonneg (mbpDecayBase_pos a).le t) (mbpRatioLimit_nonneg ha m)
      have habs : |mbpDecayBase a ^ t * mbpRatioLimit a m - c m| ≤
          mbpDecayBase a ^ t * mbpRatioLimit a m + c m := by
        rw [abs_le]; constructor <;> linarith
      calc |mbpDecayBase a ^ t * mbpRatioLimit a m - c m| * (1 / 2 : ℝ) ^ m
          ≤ (mbpDecayBase a ^ t * mbpRatioLimit a m + c m) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right habs (by positivity)
        _ = mbpDecayBase a ^ t * (mbpRatioLimit a m * (1 / 2 : ℝ) ^ m) +
              c m * (1 / 2 : ℝ) ^ m := by ring)
    (fun s hs ↦ by
      have hs1 : s < 1 := hs.2.trans (by norm_num)
      have h1 := (summable_mbpRatioLimit_mul_pow ha hs.1 hs1).mul_left (mbpDecayBase a ^ t)
      have h2 := (hsum_c s ⟨hs.1, hs1⟩).1
      have heq : (fun m : ℕ ↦ (mbpDecayBase a ^ t * mbpRatioLimit a m - c m) * s ^ m) =
          fun m : ℕ ↦ mbpDecayBase a ^ t * (mbpRatioLimit a m * s ^ m) - c m * s ^ m := by
        ext m; ring
      rw [heq, h1.tsum_sub h2, tsum_mul_left, ← mbpRatioPGF_def, (hsum_c s ⟨hs.1, hs1⟩).2,
        sub_self])
  have hj0 : j ≠ 0 := by omega
  refine ⟨hrow_sum j, ?_⟩
  have h := sub_eq_zero.mp (he_zero j)
  simpa [c, F, hj0] using h

/-- The monotone ratio limit sequence $\{\mu_j\}$ is a $\lambda_{\mathcal{S}}$-invariant measure
for the Markov branching transition semigroup $\{P_{ij}(t)\}$ with
$\lambda_{\mathcal{S}} = |\ln \beta|$. -/
theorem isLambdaInvariantMeasure_mbpRatioLimit {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    IsLambdaInvariantMeasure a (mbpStateDecayParam a) (mbpRatioLimit a) := by
  rw [isLambdaInvariantMeasure_iff]
  refine ⟨mbpRatioLimit_zero a, fun j _ ↦ mbpRatioLimit_nonneg ha j,
    ⟨1, le_rfl, mbpRatioLimit_pos ha le_rfl⟩, fun t ht j hj ↦ ?_⟩
  rw [exp_neg_mbpStateDecayParam_mul ha t]
  exact theorem5_invariant_eq ha ht hj

/-- In the critical regime ($a = 0$, so $\beta = 1$), the monotone ratio limits $\{\mu_j\}$ form a
stationary measure for $\{P_{ij}(t)\}$ on $\mathcal{S} = \{1, 2, \dots\}$: for every $t \ge 0$ and
$j \ge 1$, $\sum_{k = 1}^\infty \mu_k P_{kj}(t)$ converges and equals $\mu_j$. -/
theorem isStationaryMeasure_mbpRatioLimit_of_isCriticalMBP {a : ℕ → ℝ} (ha : IsCriticalMBP a)
    {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : 1 ≤ j) :
    Summable (fun k : ℕ ↦ mbpRatioLimit a k * mbpTransitionProb a k j t) ∧
      mbpRatioLimit a j = ∑' k : ℕ, mbpRatioLimit a k * mbpTransitionProb a k j t := by
  obtain ⟨hsum, heq⟩ := theorem5_invariant_eq ha.hasFiniteBranchingMean ht hj
  have hβ : mbpDecayBase a = 1 :=
    (mbpDecayBase_eq_one_iff ha.hasFiniteBranchingMean).mpr ha.branchingMean_eq_zero
  rw [hβ, Real.one_rpow, one_mul] at heq
  exact ⟨hsum, heq⟩

private lemma hasDerivAt_tsum_pow_of_nonneg {b : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hb : ∀ j, 0 ≤ b j) (hsum : ∀ r ∈ Ico (0 : ℝ) R, Summable (fun j : ℕ ↦ b j * r ^ j))
    {s : ℝ} (hs : |s| < R) :
    Summable (fun j : ℕ ↦ (j : ℝ) * b j * s ^ (j - 1)) ∧
      HasDerivAt (fun z : ℝ ↦ ∑' j : ℕ, b j * z ^ j)
        (∑' j : ℕ, (j : ℝ) * b j * s ^ (j - 1)) s := by
  set r₁ : ℝ := (|s| + R) / 2
  set r₂ : ℝ := (r₁ + R) / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₂, r₁]; linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
  have hr₂_lt_R : r₂ < R := by dsimp [r₂, r₁]; linarith
  have hs_mem : s ∈ Ioo (-r₁) r₁ := abs_lt.mp (by dsimp [r₁]; linarith)
  have hsum_r₂ := hsum r₂ ⟨hr₂_pos.le, hr₂_lt_R⟩
  let C : ℝ := ∑' k : ℕ, b k * r₂ ^ k
  have hC_nn : 0 ≤ C := tsum_nonneg fun k ↦ mul_nonneg (hb k) (pow_nonneg hr₂_pos.le k)
  have hnorm_ratio : ‖r₁ / r₂‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hr₁_pos.le hr₂_pos.le)]
    exact (div_lt_one hr₂_pos).mpr hr₁_lt_r₂
  have hu := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_ratio).mul_left (C * r₁⁻¹)
  have hbd : ∀ (j : ℕ) (y : ℝ), |y| ≤ r₁ →
      ‖(j : ℝ) * b j * y ^ (j - 1)‖ ≤ (C * r₁⁻¹) * ((j : ℝ) ^ 1 * (r₁ / r₂) ^ j) := by
    intro j y hy
    rcases j with _ | m
    · simp
    · have hbj' : b (m + 1) ≤ C / r₂ ^ (m + 1) :=
        (le_div_iff₀ (pow_pos hr₂_pos (m + 1))).mpr
          (hsum_r₂.le_tsum (m + 1) fun k _ ↦ mul_nonneg (hb k) (pow_nonneg hr₂_pos.le k))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (hb (m + 1)), abs_pow, Nat.add_sub_cancel, pow_one]
      have hpow : |y| ^ m ≤ r₁⁻¹ * r₁ ^ (m + 1) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr₁_pos.ne', one_mul]
        exact pow_le_pow_left₀ (abs_nonneg y) hy m
      calc ((m + 1 : ℕ) : ℝ) * b (m + 1) * |y| ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * (C / r₂ ^ (m + 1)) * (r₁⁻¹ * r₁ ^ (m + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbj' (Nat.cast_nonneg _)) hpow
              (pow_nonneg (abs_nonneg y) m)
              (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hC_nn (pow_pos hr₂_pos _).le))
        _ = (C * r₁⁻¹) * (((m + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ (m + 1)) := by
            clear_value r₁ r₂
            rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hsum_s : Summable (fun j : ℕ ↦ b j * s ^ j) := by
    refine Summable.of_norm_bounded (hsum r₁ ⟨hr₁_pos.le, hr₁_lt_r₂.trans hr₂_lt_R⟩) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb j), abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) (abs_lt.mpr hs_mem).le j) (hb j)
  exact ⟨Summable.of_norm_bounded hu fun j ↦ hbd j s (abs_lt.mpr hs_mem).le,
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun j y _ ↦ ((hasDerivAt_pow j y).const_mul (b j)).congr_deriv (by ring))
      (fun j y hy ↦ hbd j y (abs_lt.mpr hy).le) hs_mem hsum_s hs_mem⟩

/-- Uniqueness up to a multiplicative constant for non-negative power-series solutions to the
functional equation on $[0, q)$: if $c_0 = 0$, $c_j \ge 0$, and
$\widetilde{\mathbf{M}}(s) = \sum_{j = 0}^\infty c_j s^j$ converges on $[0, q)$ and satisfies
$\widetilde{\mathbf{M}}(F(t; s)) = \beta^t \widetilde{\mathbf{M}}(s) +
\widetilde{\mathbf{M}}(F(t; 0))$ for all $t \ge 0$ and $s \in [0, q)$, then
$\widetilde{\mathbf{M}}(s) = c_1 \mathbf{M}(s)$ on $[0, q)$ and $c_j = c_1 \mu_j$ for all
$j \in \mathbb{N}$. -/
theorem theorem5_uniqueness_upto_const {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {c : ℕ → ℝ}
    (hc0 : c 0 = 0) (hc_nn : ∀ j ≥ 1, 0 ≤ c j)
    (hc_sum : ∀ s ∈ Ico (0 : ℝ) (mbpExtinctionProb a), Summable (fun j : ℕ ↦ c j * s ^ j))
    (hfeq : ∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) (mbpExtinctionProb a),
      (∑' j : ℕ, c j * (mbpPGF a t s) ^ j) =
        mbpDecayBase a ^ t * (∑' j : ℕ, c j * s ^ j) +
          (∑' j : ℕ, c j * (mbpPGF a t 0) ^ j)) :
    (∀ s ∈ Ico (0 : ℝ) (mbpExtinctionProb a),
      (∑' j : ℕ, c j * s ^ j) = c 1 * mbpRatioPGF a s) ∧
      ∀ j : ℕ, c j = c 1 * mbpRatioLimit a j := by
  have har := ha.isMarkovBranchingRates
  let q := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hc_nn_all : ∀ j : ℕ, 0 ≤ c j := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · linarith
    · exact hc_nn j (Nat.one_le_iff_ne_zero.mpr hj)
  let Mtilde : ℝ → ℝ := fun s ↦ ∑' j : ℕ, c j * s ^ j
  have hM0 : Mtilde 0 = 0 := by
    dsimp [Mtilde]; rw [tsum_eq_single 0]
    · simp [hc0]
    · intro j hj; simp [zero_pow hj]
  have hd_Mtilde_0 : HasDerivAt Mtilde (c 1) 0 := by
    have hd := (hasDerivAt_tsum_pow_of_nonneg hq0 hc_nn_all hc_sum
      (by simpa using hq0 : |(0 : ℝ)| < q)).2
    have hval : (∑' j : ℕ, (j : ℝ) * c j * (0 : ℝ) ^ (j - 1)) = c 1 := by
      rw [tsum_eq_single 1]
      · simp
      · intro j hj1
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · simp [zero_pow (by omega : j - 1 ≠ 0)]
    rwa [hval] at hd
  have hd_Mtilde : ∀ u ∈ Ico (0 : ℝ) q,
      HasDerivAt Mtilde (c 1 * (a 0 / mbpInfinitesimalPGF a u *
        mbpDecayBase a ^ mbpIntegralTransform a u)) u := by
    intro u hu
    obtain ⟨hτ_nn, _, hF_τ⟩ := hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hu.1 hu.2
    let τ := mbpIntegralTransform a u
    have hd_u : HasDerivAt Mtilde (∑' j : ℕ, (j : ℝ) * c j * u ^ (j - 1)) u :=
      (hasDerivAt_tsum_pow_of_nonneg hq0 hc_nn_all hc_sum
        (abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩)).2
    have hd_F0 : HasDerivAt (mbpPGF a τ) (mbpInfinitesimalPGF a u / a 0) 0 := by
      have h := hasDerivAt_mbpPGF_right ha hτ_nn le_rfl zero_lt_one hq0.ne
      rwa [mbpInfinitesimalPGF_zero, hF_τ] at h
    have hd_lhs : HasDerivWithinAt (fun s : ℝ ↦ Mtilde (mbpPGF a τ s))
        ((∑' j : ℕ, (j : ℝ) * c j * u ^ (j - 1)) * (mbpInfinitesimalPGF a u / a 0))
        (Ici 0) 0 := by
      have hd_at : HasDerivAt Mtilde (∑' j : ℕ, (j : ℝ) * c j * u ^ (j - 1)) (mbpPGF a τ 0) := by
        simpa only [τ, hF_τ] using hd_u
      exact (HasDerivAt.comp (h₂ := Mtilde) 0 hd_at hd_F0).hasDerivWithinAt
    have hd_rhs : HasDerivWithinAt
        (fun s : ℝ ↦ mbpDecayBase a ^ τ * Mtilde s + Mtilde (mbpPGF a τ 0))
        (mbpDecayBase a ^ τ * c 1) (Ici 0) 0 :=
      ((hd_Mtilde_0.const_mul (mbpDecayBase a ^ τ)).add_const _).hasDerivWithinAt
    have hd_lhs' : HasDerivWithinAt
        (fun s : ℝ ↦ mbpDecayBase a ^ τ * Mtilde s + Mtilde (mbpPGF a τ 0))
        ((∑' j : ℕ, (j : ℝ) * c j * u ^ (j - 1)) * (mbpInfinitesimalPGF a u / a 0))
        (Ici 0) 0 :=
      hd_lhs.congr_of_eventuallyEq
        (by filter_upwards [Ico_mem_nhdsGE hq0] with s hs using (hfeq τ hτ_nn s hs).symm)
        (hfeq τ hτ_nn 0 ⟨le_rfl, hq0⟩).symm
    have hderiv_eq : (∑' j : ℕ, (j : ℝ) * c j * u ^ (j - 1)) * (mbpInfinitesimalPGF a u / a 0) =
        mbpDecayBase a ^ τ * c 1 :=
      (hd_lhs'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hd_rhs.derivWithin (uniqueDiffWithinAt_Ici 0))
    have hfu_pos : 0 < mbpInfinitesimalPGF a u :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1 hu.2
    have hsolve : (∑' j : ℕ, (j : ℝ) * c j * u ^ (j - 1)) =
        c 1 * (a 0 / mbpInfinitesimalPGF a u * mbpDecayBase a ^ τ) := by
      have ha0_ne : a 0 ≠ 0 := har.a_zero_pos.ne'
      have hfu_ne : mbpInfinitesimalPGF a u ≠ 0 := hfu_pos.ne'
      calc (∑' j : ℕ, (j : ℝ) * c j * u ^ (j - 1))
          = ((∑' j : ℕ, (j : ℝ) * c j * u ^ (j - 1)) * (mbpInfinitesimalPGF a u / a 0)) *
              (a 0 / mbpInfinitesimalPGF a u) := by field_simp [ha0_ne, hfu_ne]
        _ = (mbpDecayBase a ^ τ * c 1) * (a 0 / mbpInfinitesimalPGF a u) := by rw [hderiv_eq]
        _ = c 1 * (a 0 / mbpInfinitesimalPGF a u * mbpDecayBase a ^ τ) := by ring
    rwa [hsolve] at hd_u
  have hfun_eq : ∀ s ∈ Ico (0 : ℝ) q, (∑' j : ℕ, c j * s ^ j) = c 1 * mbpRatioPGF a s := by
    intro s hs
    let D : ℝ → ℝ := fun u ↦ Mtilde u - c 1 * mbpRatioPGF a u
    have hdD : ∀ u ∈ Icc (0 : ℝ) s, HasDerivAt D 0 u := fun u hu ↦
      ((hd_Mtilde u ⟨hu.1, hu.2.trans_lt hs.2⟩).sub
        ((hasDerivAt_mbpRatioPGF ha hu.1 (hu.2.trans_lt hs.2)).const_mul (c 1))).congr_deriv
        (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun u hu ↦ (hdD u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hdD u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [(hdD u (interior_subset hu)).deriv])
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
      (fun u hu ↦ (hdD u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hdD u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [(hdD u (interior_subset hu)).deriv])
    have hD0 : D 0 = 0 := by simp [D, hM0]
    have h1 := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have h2 := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hDs : D s = 0 := le_antisymm (h2.trans_eq hD0) (hD0.symm.trans_le h1)
    exact sub_eq_zero.mp hDs
  refine ⟨hfun_eq, fun j ↦ ?_⟩
  let r₀ : ℝ := q / 2
  have hr₀_pos : 0 < r₀ := half_pos hq0
  have hr₀_ltq : r₀ < q := half_lt_self hq0
  have hr₀_lt1 : r₀ < 1 := hr₀_ltq.trans_le (mbpExtinctionProb_le_one har)
  have he0 := eq_zero_of_tsum_mul_pow_eq_zero hr₀_pos
    (e := fun m ↦ c m - c 1 * mbpRatioLimit a m)
    (by
      have h1 := hc_sum r₀ ⟨hr₀_pos.le, hr₀_ltq⟩
      have h2 := (summable_mbpRatioLimit_mul_pow ha hr₀_pos.le hr₀_lt1).mul_left (c 1)
      refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr₀_pos.le m))
        (fun m ↦ ?_) (h1.add h2)
      have habs : |c m - c 1 * mbpRatioLimit a m| ≤ c m + c 1 * mbpRatioLimit a m := by
        have hcm := hc_nn_all m
        have hμm := mul_nonneg (hc_nn_all 1) (mbpRatioLimit_nonneg ha m)
        rw [abs_le]; constructor <;> linarith
      calc |c m - c 1 * mbpRatioLimit a m| * r₀ ^ m
          ≤ (c m + c 1 * mbpRatioLimit a m) * r₀ ^ m :=
            mul_le_mul_of_nonneg_right habs (pow_nonneg hr₀_pos.le m)
        _ = c m * r₀ ^ m + c 1 * (mbpRatioLimit a m * r₀ ^ m) := by ring)
    (fun s hs ↦ by
      have hsq : s < q := hs.2.trans hr₀_ltq
      have h1 := hc_sum s ⟨hs.1, hsq⟩
      have h2 := (summable_mbpRatioLimit_mul_pow ha hs.1
        (hsq.trans_le (mbpExtinctionProb_le_one har))).mul_left (c 1)
      have heq : (fun m : ℕ ↦ (c m - c 1 * mbpRatioLimit a m) * s ^ m) =
          fun m : ℕ ↦ c m * s ^ m - c 1 * (mbpRatioLimit a m * s ^ m) := by ext m; ring
      rw [heq, h1.tsum_sub h2, tsum_mul_left, ← mbpRatioPGF_def, hfun_eq s ⟨hs.1, hsq⟩, sub_self])
  exact sub_eq_zero.mp (he0 j)

private lemma mbpTransitionProb_one_mul_pow_le {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    mbpTransitionProb a 1 1 t * (mbpPGF a t 0) ^ (k - 1) ≤ mbpTransitionProb a k 1 t := by
  let r₀ : Fin k := ⟨0, hk⟩
  let x₀ : Fin k → ℕ := fun r ↦ if r = r₀ then 1 else 0
  have hx₀ : x₀ ∈ Finset.Nat.antidiagonalTuple k 1 := by
    rw [Finset.Nat.mem_antidiagonalTuple]; simp [x₀]
  have hprod : ∏ r : Fin k, mbpTransitionProb a 1 (x₀ r) t =
      mbpTransitionProb a 1 1 t * (mbpPGF a t 0) ^ (k - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have herase : ∏ r ∈ Finset.univ.erase r₀, mbpTransitionProb a 1 (x₀ r) t =
        ∏ _r ∈ Finset.univ.erase r₀, mbpPGF a t 0 :=
      Finset.prod_congr rfl fun r hr ↦ by
        simp only [Finset.mem_erase] at hr
        simp [x₀, hr.1, mbpPGF_zero_right]
    rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
      Finset.card_univ, Fintype.card_fin]
    simp [x₀]
  rw [mbpTransitionProb_eq_sum_antidiagonalTuple ha k 1 t, ← hprod]
  exact Finset.single_le_sum
    (f := fun x : Fin k → ℕ ↦ ∏ r : Fin k, mbpTransitionProb a 1 (x r) t)
    (fun x _ ↦ Finset.prod_nonneg fun _ _ ↦ mbpTransitionProb_nonneg a 1 _ t) hx₀

/-- Uniqueness up to a positive constant of $\lambda_{\mathcal{S}}$-invariant measures on
$\mathcal{S} = \{1, 2, \dots\}$: every $\lambda_{\mathcal{S}}$-invariant measure $\{m_j\}$ for
the Markov branching transition semigroup with $\lambda_{\mathcal{S}} = |\ln \beta|$ satisfies
$m_1 > 0$ and $m_j = m_1 \mu_j$ for all $j \in \mathbb{N}$. -/
theorem eq_const_mul_mbpRatioLimit_of_isLambdaInvariantMeasure {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {m : ℕ → ℝ}
    (hm : IsLambdaInvariantMeasure a (mbpStateDecayParam a) m) :
    0 < m 1 ∧ ∀ j : ℕ, m j = m 1 * mbpRatioLimit a j := by
  have har := ha.isMarkovBranchingRates
  let q := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  rw [isLambdaInvariantMeasure_iff] at hm
  rcases hm with ⟨hm0, hm_nn, ⟨j₀, hj₀_ge1, hj₀_pos⟩, hm_inv⟩
  have hm_nn_all : ∀ j : ℕ, 0 ≤ m j := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · linarith
    · exact hm_nn j (Nat.one_le_iff_ne_zero.mpr hj)
  have hm_sum : ∀ s ∈ Ico (0 : ℝ) q, Summable (fun k : ℕ ↦ m k * s ^ k) := by
    intro s hs
    obtain ⟨t₀, hlt_t₀, ht₀_pos⟩ :=
      (((tendsto_mbpPGF_atTop ha le_rfl zero_lt_one).eventually (lt_mem_nhds hs.2)).and
        (eventually_gt_atTop (0 : ℝ))).exists
    let u₀ : ℝ := mbpPGF a t₀ 0
    have hu₀_pos : 0 < u₀ := hs.1.trans_lt hlt_t₀
    have hp11_pos : 0 < mbpTransitionProb a 1 1 t₀ :=
      mbpTransitionProb_pos ha le_rfl 1 ht₀_pos
    have hsum_1 : Summable (fun k : ℕ ↦ m k * mbpTransitionProb a k 1 t₀) :=
      (hm_inv t₀ ht₀_pos.le 1 le_rfl).1
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hm_nn_all k) (pow_nonneg hs.1 k)) (fun k ↦ ?_)
      (hsum_1.mul_left (u₀ / mbpTransitionProb a 1 1 t₀))
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hm0]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hs_pow : s ^ k ≤ u₀ * u₀ ^ (k - 1) :=
        (pow_le_pow_left₀ hs.1 hlt_t₀.le k).trans_eq
          (by conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ'])
      have hp_ge := mbpTransitionProb_one_mul_pow_le har hk t₀
      have hcancel : (u₀ / mbpTransitionProb a 1 1 t₀) * mbpTransitionProb a 1 1 t₀ = u₀ :=
        div_mul_cancel₀ u₀ hp11_pos.ne'
      calc m k * s ^ k
          ≤ m k * (u₀ * u₀ ^ (k - 1)) := mul_le_mul_of_nonneg_left hs_pow (hm_nn k hk)
        _ = ((u₀ / mbpTransitionProb a 1 1 t₀) * mbpTransitionProb a 1 1 t₀) *
              (m k * u₀ ^ (k - 1)) := by
            rw [hcancel, mul_left_comm]
        _ = (u₀ / mbpTransitionProb a 1 1 t₀) *
              (m k * (mbpTransitionProb a 1 1 t₀ * u₀ ^ (k - 1))) := by
            set c₀ := u₀ / mbpTransitionProb a 1 1 t₀
            clear_value c₀
            ring
        _ ≤ (u₀ / mbpTransitionProb a 1 1 t₀) * (m k * mbpTransitionProb a k 1 t₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_ge (hm_nn k hk))
              (div_nonneg hu₀_pos.le hp11_pos.le)
  have hm_feq : ∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) q,
      (∑' j : ℕ, m j * (mbpPGF a t s) ^ j) =
        mbpDecayBase a ^ t * (∑' j : ℕ, m j * s ^ j) +
          (∑' j : ℕ, m j * (mbpPGF a t 0) ^ j) := by
    intro t ht s hs
    have hs1 : s < 1 := hs.2.trans_le (mbpExtinctionProb_le_one har)
    have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs1.le⟩
    have hFs_mem : mbpPGF a t s ∈ Ico (0 : ℝ) q :=
      ⟨mbpPGF_nonneg har t ⟨hs.1, hs1.le⟩, mbpPGF_lt_extinctionProb ha ht hs.1 hs.2⟩
    let G : ℕ → ℕ → ℝ := fun k j ↦ m k * mbpTransitionProb a k j t * s ^ j
    have hG_nn : ∀ k j, 0 ≤ G k j := fun k j ↦
      mul_nonneg (mul_nonneg (hm_nn_all k) (mbpTransitionProb_nonneg a k j t))
        (pow_nonneg hs.1 j)
    have hG_prod : Summable (Function.uncurry G) := by
      refine summable_of_sum_le (c := ∑' k : ℕ, m k * (mbpPGF a t s) ^ k)
        (fun p ↦ hG_nn p.1 p.2) fun S ↦ ?_
      let N : ℕ := (S.image Prod.fst).sup id + 1
      let M : ℕ := (S.image Prod.snd).sup id + 1
      have hS_sub : S ⊆ Finset.range N ×ˢ Finset.range M := fun p hp ↦ by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)),
          Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp))⟩
      calc ∑ p ∈ S, G p.1 p.2
          ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range M, G p.1 p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p _ _ ↦ hG_nn p.1 p.2
        _ = ∑ k ∈ Finset.range N, m k *
              ∑ j ∈ Finset.range M, mbpTransitionProb a k j t * s ^ j := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [G]; ring
        _ ≤ ∑ k ∈ Finset.range N, m k * (mbpPGF a t s) ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hm_nn_all k)
            rw [← tsum_mbpTransitionProb_mul_pow ha k ht habs]
            have : IsFiniteMeasure (mbpTransitionMeasure a k t) :=
              isFiniteMeasure_mbpTransitionMeasure har k t
            have hs_k : Summable (fun j : ℕ ↦ mbpTransitionProb a k j t * s ^ j) := by
              simpa [mbpTransitionProb_def] using
                (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a k t) habs).summable
            exact hs_k.sum_le_tsum (Finset.range M) fun j _ ↦
              mul_nonneg (mbpTransitionProb_nonneg a k j t) (pow_nonneg hs.1 j)
        _ ≤ ∑' k : ℕ, m k * (mbpPGF a t s) ^ k :=
            (hm_sum _ hFs_mem).sum_le_tsum (Finset.range N) fun k _ ↦
              mul_nonneg (hm_nn_all k) (pow_nonneg hFs_mem.1 k)
    have hrhs_k : (∑' k : ℕ, ∑' j : ℕ, G k j) = ∑' k : ℕ, m k * (mbpPGF a t s) ^ k := by
      refine tsum_congr fun k ↦ ?_
      dsimp only [G]; simp_rw [mul_assoc, tsum_mul_left]
      rw [tsum_mbpTransitionProb_mul_pow ha k ht habs]
    have hlhs_j : ∀ j : ℕ, (∑' k : ℕ, G k j) =
        mbpDecayBase a ^ t * (m j * s ^ j) +
          (if j = 0 then ∑' k : ℕ, m k * (mbpPGF a t 0) ^ k else 0) := by
      intro j
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [G, pow_zero, mul_one, hm0, mul_zero, zero_add, ↓reduceIte]
        exact tsum_congr fun k ↦ by rw [mbpTransitionProb_zero_right_eq_pow ha k ht]
      · have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hinv := (hm_inv t ht j hj).2
        rw [exp_neg_mbpStateDecayParam_mul ha t] at hinv
        simp only [G, hj0, ↓reduceIte, add_zero]
        rw [tsum_mul_right, ← hinv, mul_assoc]
    have hsum_1 : Summable (fun j : ℕ ↦ mbpDecayBase a ^ t * (m j * s ^ j)) :=
      (hm_sum s hs).mul_left (mbpDecayBase a ^ t)
    have hsum_0 : Summable
        (fun j : ℕ ↦ if j = 0 then ∑' k : ℕ, m k * (mbpPGF a t 0) ^ k else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by simp at hj; simp [hj]
    rw [← hrhs_k, ← Summable.tsum_comm hG_prod, tsum_congr hlhs_j, hsum_1.tsum_add hsum_0,
      tsum_mul_left, tsum_ite_eq]
  have hm_eq := (theorem5_uniqueness_upto_const ha hm0 hm_nn hm_sum hm_feq).2
  have hpos_prod : 0 < m 1 * mbpRatioLimit a j₀ := hm_eq j₀ ▸ hj₀_pos
  exact ⟨(mul_pos_iff_of_pos_right (mbpRatioLimit_pos ha hj₀_ge1)).mp hpos_prod, hm_eq⟩

/-- Counterexample to unnormalized literal uniqueness in the functional equation on $[0, q)$:
for `a := binaryMBPRates 2 1`, both `mbpRatioLimit a` and `fun j ↦ 2 * mbpRatioLimit a j` are
distinct non-negative sequences with zero constant term whose power series converge on $[0, q)$,
differ at $s = 1 / 2 \in [0, q)$, and satisfy the functional equation for all $t \ge 0$ and
$s \in [0, q)$. -/
theorem theorem5_strict_uniqueness_counterexample :
    let a := binaryMBPRates 2 1
    HasFiniteBranchingMean a ∧
      ∃ c₁ c₂ : ℕ → ℝ,
        c₁ ≠ c₂ ∧
        (∃ s ∈ Ico (0 : ℝ) (mbpExtinctionProb a),
          (∑' j : ℕ, c₁ j * s ^ j) ≠ ∑' j : ℕ, c₂ j * s ^ j) ∧
        (c₁ 0 = 0 ∧ (∀ j ≥ 1, 0 ≤ c₁ j) ∧
          (∀ s ∈ Ico (0 : ℝ) (mbpExtinctionProb a), Summable (fun j : ℕ ↦ c₁ j * s ^ j)) ∧
          ∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) (mbpExtinctionProb a),
            (∑' j : ℕ, c₁ j * (mbpPGF a t s) ^ j) =
              mbpDecayBase a ^ t * (∑' j : ℕ, c₁ j * s ^ j) +
                (∑' j : ℕ, c₁ j * (mbpPGF a t 0) ^ j)) ∧
        (c₂ 0 = 0 ∧ (∀ j ≥ 1, 0 ≤ c₂ j) ∧
          (∀ s ∈ Ico (0 : ℝ) (mbpExtinctionProb a), Summable (fun j : ℕ ↦ c₂ j * s ^ j)) ∧
          ∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) (mbpExtinctionProb a),
            (∑' j : ℕ, c₂ j * (mbpPGF a t s) ^ j) =
              mbpDecayBase a ^ t * (∑' j : ℕ, c₂ j * s ^ j) +
                (∑' j : ℕ, c₂ j * (mbpPGF a t 0) ^ j)) := by
  let a := binaryMBPRates 2 1
  have ha : HasFiniteBranchingMean a := hasFiniteBranchingMean_binaryMBPRates (by norm_num)
    (by norm_num)
  have hq : mbpExtinctionProb a = 1 := by
    rw [mbpExtinctionProb_binaryMBPRates (by norm_num) (by norm_num)]; norm_num
  have hq1 : mbpExtinctionProb a ≤ 1 := hq.le
  refine ⟨ha, mbpRatioLimit a, fun j ↦ 2 * mbpRatioLimit a j, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h1 := congr_fun heq 1
    rw [mbpRatioLimit_one ha] at h1; norm_num at h1
  · refine ⟨1 / 2, by rw [hq]; norm_num, ?_⟩
    have hpos : 0 < mbpRatioPGF a (1 / 2) := by
      rw [mbpRatioPGF_def]
      have h1 : (0 : ℝ) < mbpRatioLimit a 1 * (1 / 2 : ℝ) ^ 1 := by
        rw [mbpRatioLimit_one ha]; norm_num
      exact h1.trans_le ((summable_mbpRatioLimit_mul_pow ha (by norm_num)
        (by norm_num)).le_tsum 1 fun j _ ↦ mul_nonneg (mbpRatioLimit_nonneg ha j) (by positivity))
    have h2 : (∑' j : ℕ, (2 * mbpRatioLimit a j) * (1 / 2 : ℝ) ^ j) =
        2 * mbpRatioPGF a (1 / 2) := by
      simp_rw [mul_assoc, tsum_mul_left, ← mbpRatioPGF_def]
    rw [← mbpRatioPGF_def, h2]; linarith
  · refine ⟨mbpRatioLimit_zero a, fun j _ ↦ mbpRatioLimit_nonneg ha j,
      fun s hs ↦ summable_mbpRatioLimit_mul_pow ha hs.1 (hs.2.trans_le hq1),
      fun t ht s hs ↦ ?_⟩
    simpa [mbpRatioPGF_def] using theorem5_functional_eq ha ht hs.1 (hs.2.trans_le hq1)
  · refine ⟨by simp, fun j _ ↦ mul_nonneg (by norm_num) (mbpRatioLimit_nonneg ha j),
      fun s hs ↦ by
        simpa [mul_assoc] using (summable_mbpRatioLimit_mul_pow ha hs.1
          (hs.2.trans_le hq1)).mul_left 2,
      fun t ht s hs ↦ ?_⟩
    have hfeq := theorem5_functional_eq ha ht hs.1 (hs.2.trans_le hq1)
    simp_rw [mul_assoc, tsum_mul_left, ← mbpRatioPGF_def]
    linarith

end LambdaInvarianceAndUniqueness

end Papers.arxiv_2201_01941
