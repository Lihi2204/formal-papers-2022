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


public import «Papers».arxiv_2201_01941.InvariantMeasures

/-!
# Conditioned Finite-Extinction Semigroup Identities and Counterexamples

This module formalizes the opening of Section 3 (`main.tex` lines 719–760, Eqs. (3.9)–(3.10))
of Azam A. Imomov's paper *"On conditioned limit structure of the Markov Branching Process without
finite second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_01941.tsum_mbpTransitionProb_mul_extinctionProb_pow`,
  `Papers.arxiv_2201_01941.hasSum_mbpCondExtinctProb_and_mbpCondExtinctPGF_eq`,
  `Papers.arxiv_2201_01941.hasSum_mbpCondExtinctProb`,
  `Papers.arxiv_2201_01941.mbpCondExtinctPGF_eq`: finite-extinction normalization identities
  (Eqs. (3.9)–(3.10) and `lines 805–810`).
- `Papers.arxiv_2201_01941.mbpCondExtinctProb_branching_counterexample`,
  `Papers.arxiv_2201_01941.mbpCondExtinctProb_chapman_kolmogorov_counterexample`,
  `Papers.arxiv_2201_01941.mbpDualTransitionProb_chapman_kolmogorov`,
  `Papers.arxiv_2201_01941.mbpDualTransitionProb_branching`: explicit counterexamples on
  `binaryMBPRates 2 1` refuting the branching property (1.2) and Chapman–Kolmogorov equation (1.1)
  for $\widetilde{P}_{ij}(t)$, together with the positive dual-MBP laws for
  $\widehat{P}_{ij}(t) = q^{j - i} P_{ij}(t)$.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 3:
  - Eqs. (3.9)–(3.10) & lines 805–810: `tsum_mbpTransitionProb_mul_extinctionProb_pow`,
    `hasSum_mbpCondExtinctProb_and_mbpCondExtinctPGF_eq`, `hasSum_mbpCondExtinctProb`,
    `mbpCondExtinctPGF_eq`.
  - Lines 753–757: `mbpCondExtinctProb_branching_counterexample`,
    `mbpCondExtinctProb_chapman_kolmogorov_counterexample`,
    `mbpDualTransitionProb_chapman_kolmogorov`, `mbpDualTransitionProb_branching`.

## Formalization notes

- In `main.tex` lines 754–757, the prose asserts that $\widetilde{P}_{ij}(t)$ satisfies the
  Chapman–Kolmogorov equation (1.1) and branching property (1.2). Both claims fail in general:
  $\widetilde{P}_{i0}(t) = 0$ while $\widetilde{P}_{21}(t) > 0$, contradicting (1.2)
  (`mbpCondExtinctProb_branching_counterexample`), and $1 - P_{k0}(1) = 1 - P_{10}(1)^k <
  k(1 - P_{10}(1))$ for $k \ge 2$ yields a strict inequality $\widetilde{P}_{11}(2) <
  \sum_{k=1}^\infty \widetilde{P}_{1k}(1)\widetilde{P}_{k1}(1)$ for `binaryMBPRates 2 1`
  (`mbpCondExtinctProb_chapman_kolmogorov_counterexample`). The genuine homogeneous Markov
  branching transition matrix on $\mathbb{N}$ is instead the $q$-scaled dual semigroup
  $\widehat{P}_{ij}(t) = q^{j - i} P_{ij}(t)$ (`mbpDualTransitionProb_chapman_kolmogorov`,
  `mbpDualTransitionProb_branching`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Conditioned finite-extinction identities (Eqs. (3.9)–(3.10) & lines 805–810) -/

section ConditionedFiniteExtinctionIdentities

private lemma pow_sub_pow_eq_mul_sum_ce (x y : ℝ) : ∀ i : ℕ,
    x ^ i - y ^ i = (x - y) * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)
  | 0 => by simp
  | i + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ r ∈ Finset.range i, x ^ r * y ^ (i - r) =
        y * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [show i - r = (i - 1 - r) + 1 by omega, pow_succ]; ring
    rw [hcongr]
    have ih := pow_sub_pow_eq_mul_sum_ce x y i
    calc x ^ (i + 1) - y ^ (i + 1)
        = y * (x ^ i - y ^ i) + (x - y) * x ^ i := by ring
      _ = y * ((x - y) * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)) + (x - y) * x ^ i := by
          rw [ih]
      _ = (x - y) * (y * (∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)) + x ^ i) := by ring

private lemma mbpTransitionProb_zero_right_eq_pow_ce {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mbpTransitionProb a i 0 t = (mbpPGF a t 0) ^ i := by
  have h := tsum_mbpTransitionProb_mul_pow ha i ht (by norm_num : |(0 : ℝ)| ≤ 1)
  rw [tsum_eq_single 0] at h
  · simpa using h
  · intro j hj; simp [zero_pow hj]

private lemma mbpExtinctionProb_pow_sub_gt_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    0 < mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t := by
  have har := ha.isMarkovBranchingRates
  have hF0_nn : 0 ≤ mbpPGF a t 0 := mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩
  have hF0_ltq : mbpPGF a t 0 < mbpExtinctionProb a :=
    mbpPGF_lt_extinctionProb ha ht le_rfl (mbpExtinctionProb_pos har)
  rw [mbpTransitionProb_zero_right_eq_pow_ce ha i ht]
  exact sub_pos.mpr (pow_lt_pow_left₀ hF0_ltq hF0_nn (by omega))

private lemma summable_mbpTransitionProb_mul_pow_ce {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : |s| ≤ 1) :
    Summable (fun j : ℕ ↦ mbpTransitionProb a i j t * s ^ j) := by
  have := isProbabilityMeasure_mbpTransitionMeasure ha i ht
  simpa [mbpTransitionProb_def] using
    (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) hs).summable

/-- Conditioned extinction normalization (Eqs. (3.9)–(3.10)): for $i \ge 1$ and $t \ge 0$,
$\sum_{j = 1}^\infty P_{ij}(t) q^j = q^i - P_{i0}(t) > 0$. -/
theorem tsum_mbpTransitionProb_mul_extinctionProb_pow {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    (∑' j : ℕ, (if j = 0 then 0 else mbpTransitionProb a i j t * mbpExtinctionProb a ^ j)) =
        mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t ∧
      0 < mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hq_abs : |mbpExtinctionProb a| ≤ 1 :=
    abs_le.mpr ⟨by linarith, mbpExtinctionProb_le_one har⟩
  have hsum_full := summable_mbpTransitionProb_mul_pow_ce ha i ht hq_abs
  have htsum_full : ∑' j : ℕ, mbpTransitionProb a i j t * mbpExtinctionProb a ^ j =
      mbpExtinctionProb a ^ i := by
    rw [tsum_mbpTransitionProb_mul_pow ha i ht hq_abs, mbpPGF_mbpExtinctionProb ha ht]
  have hsingle : HasSum (fun j : ℕ ↦ if j = 0 then mbpTransitionProb a i 0 t else 0)
      (mbpTransitionProb a i 0 t) :=
    hasSum_ite_eq 0 (mbpTransitionProb a i 0 t)
  have hdiff : (fun j : ℕ ↦ if j = 0 then 0 else
        mbpTransitionProb a i j t * mbpExtinctionProb a ^ j) =
      fun j : ℕ ↦ mbpTransitionProb a i j t * mbpExtinctionProb a ^ j -
        (if j = 0 then mbpTransitionProb a i 0 t else 0) := by
    ext j; rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj]
  refine ⟨?_, mbpExtinctionProb_pow_sub_gt_zero ha hi ht⟩
  rw [hdiff, hsum_full.tsum_sub hsingle.summable, htsum_full, hsingle.tsum_eq]

/-- Honesty and generating-function identities for the conditioned transition probabilities
$\widetilde{P}_{ij}(t)$ and $\mathcal{V}_i(t; s)$ (Eqs. (3.9)–(3.10) and `lines 805–810`). -/
theorem hasSum_mbpCondExtinctProb_and_mbpCondExtinctPGF_eq {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (mbpCondExtinctProb a i · t) 1 ∧
      (∀ s : ℝ, |s| ≤ 1 →
        mbpCondExtinctPGF a i t s =
          ((mbpPGF a t (mbpExtinctionProb a * s)) ^ i - (mbpPGF a t 0) ^ i) /
            (mbpExtinctionProb a ^ i - (mbpPGF a t 0) ^ i) ∧
        mbpCondExtinctPGF a i t s =
          ((mbpScaledPGF a t s) ^ i - (mbpScaledPGF a t 0) ^ i) /
            (1 - (mbpScaledPGF a t 0) ^ i)) ∧
      (∀ j : ℕ, 1 ≤ j →
        mbpCondExtinctProb a i j t =
          mbpTransitionProb a i j t /
            ∑' k : ℕ, if k = 0 then 0 else
              mbpTransitionProb a i k t * mbpExtinctionProb a ^ ((k : ℤ) - (j : ℤ))) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hq_abs : |mbpExtinctionProb a| ≤ 1 :=
    abs_le.mpr ⟨by linarith, mbpExtinctionProb_le_one har⟩
  obtain ⟨htsum_q, hden_pos⟩ := tsum_mbpTransitionProb_mul_extinctionProb_pow ha hi ht
  have hi0 : i ≠ 0 := by omega
  have hsum_full := summable_mbpTransitionProb_mul_pow_ce ha i ht hq_abs
  have hsingle : HasSum (fun j : ℕ ↦ if j = 0 then mbpTransitionProb a i 0 t else 0)
      (mbpTransitionProb a i 0 t) :=
    hasSum_ite_eq 0 (mbpTransitionProb a i 0 t)
  have hsum_nz : HasSum
      (fun j : ℕ ↦ if j = 0 then 0 else mbpTransitionProb a i j t * mbpExtinctionProb a ^ j)
      (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t) := by
    have hsub := hsum_full.hasSum.sub hsingle
    rw [tsum_mbpTransitionProb_mul_pow ha i ht hq_abs, mbpPGF_mbpExtinctionProb ha ht] at hsub
    refine hsub.congr_fun fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj]
  have hhon : HasSum (mbpCondExtinctProb a i · t) 1 := by
    have hdiv := hsum_nz.div_const (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t)
    rw [div_self hden_pos.ne'] at hdiv
    refine hdiv.congr_fun fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp [mbpCondExtinctProb_zero_right]
    · simp [mbpCondExtinctProb_def, hi0, hj]
  refine ⟨hhon, fun s hs ↦ ?_, fun j hj ↦ ?_⟩
  · have hqs_abs : |mbpExtinctionProb a * s| ≤ 1 := by
      rw [abs_mul, abs_of_pos hq0]
      exact (mul_le_of_le_one_right hq0.le hs).trans (mbpExtinctionProb_le_one har)
    have hsum_qs := summable_mbpTransitionProb_mul_pow_ce ha i ht hqs_abs
    have hsub_s := (hsum_qs.hasSum.sub hsingle).div_const
      (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t)
    have hpgf_qs : (∑' j : ℕ, mbpTransitionProb a i j t * (mbpExtinctionProb a * s) ^ j) =
        (mbpPGF a t (mbpExtinctionProb a * s)) ^ i :=
      tsum_mbpTransitionProb_mul_pow ha i ht hqs_abs
    rw [hpgf_qs] at hsub_s
    have hsub_s' : HasSum (fun j : ℕ ↦ mbpCondExtinctProb a i j t * s ^ j)
        (((mbpPGF a t (mbpExtinctionProb a * s)) ^ i - (mbpPGF a t 0) ^ i) /
          (mbpExtinctionProb a ^ i - (mbpPGF a t 0) ^ i)) := by
      rw [← mbpTransitionProb_zero_right_eq_pow_ce ha i ht]
      refine hsub_s.congr_fun fun j ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj
      · simp [mbpCondExtinctProb_zero_right]
      · simp only [hj, ↓reduceIte, sub_zero, mbpCondExtinctProb_def, hi0, or_self]
        rw [mul_pow]; ring
    have hpgf_eq1 : mbpCondExtinctPGF a i t s =
        ((mbpPGF a t (mbpExtinctionProb a * s)) ^ i - (mbpPGF a t 0) ^ i) /
          (mbpExtinctionProb a ^ i - (mbpPGF a t 0) ^ i) := by
      rw [mbpCondExtinctPGF_def]; exact hsub_s'.tsum_eq
    refine ⟨hpgf_eq1, ?_⟩
    rw [hpgf_eq1, mbpScaledPGF_apply, mbpScaledPGF_apply, mul_zero,
      div_pow, div_pow, one_sub_div (pow_ne_zero i hq0.ne'),
      div_sub_div_same, div_div_div_cancel_right₀ (pow_ne_zero i hq0.ne')]
  · have hj0 : j ≠ 0 := by omega
    have hq_pow_ne : mbpExtinctionProb a ^ j ≠ 0 := pow_ne_zero j hq0.ne'
    have htsum_div : (∑' k : ℕ, if k = 0 then 0 else
          mbpTransitionProb a i k t * mbpExtinctionProb a ^ ((k : ℤ) - (j : ℤ))) =
        (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t) / mbpExtinctionProb a ^ j := by
      rw [← htsum_q, ← tsum_div_const]
      refine tsum_congr fun k ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp only [hk, ↓reduceIte, mul_div_assoc]
        congr 1
        rw [zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast]
    rw [htsum_div, div_div_eq_mul_div, mbpCondExtinctProb_def]
    simp [hi0, hj0]

/-- Alias for the honesty half of
`hasSum_mbpCondExtinctProb_and_mbpCondExtinctPGF_eq`. -/
theorem hasSum_mbpCondExtinctProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (mbpCondExtinctProb a i · t) 1 :=
  (hasSum_mbpCondExtinctProb_and_mbpCondExtinctPGF_eq ha hi ht).1

/-- Alias for the generating-function half of
`hasSum_mbpCondExtinctProb_and_mbpCondExtinctPGF_eq`. -/
theorem mbpCondExtinctPGF_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) {t s : ℝ} (ht : 0 ≤ t) (hs : |s| ≤ 1) :
    mbpCondExtinctPGF a i t s =
        ((mbpPGF a t (mbpExtinctionProb a * s)) ^ i - (mbpPGF a t 0) ^ i) /
          (mbpExtinctionProb a ^ i - (mbpPGF a t 0) ^ i) ∧
      mbpCondExtinctPGF a i t s =
        ((mbpScaledPGF a t s) ^ i - (mbpScaledPGF a t 0) ^ i) /
          (1 - (mbpScaledPGF a t 0) ^ i) :=
  (hasSum_mbpCondExtinctProb_and_mbpCondExtinctPGF_eq ha hi ht).2.1 s hs

end ConditionedFiniteExtinctionIdentities

/-! ### 2. Source discrepancy counterexamples & dual-MBP positive laws (`main.tex` lines 753–757) -/

section CounterexamplesAndDualMBP

private lemma mbpPGF_zero_binary_2_1 {t : ℝ} (ht : 0 ≤ t) :
    mbpPGF (binaryMBPRates 2 1) t 0 = 2 * (Real.exp t - 1) / (2 * Real.exp t - 1) := by
  let a := binaryMBPRates 2 1
  have ha := hasFiniteBranchingMean_binaryMBPRates two_pos zero_lt_one
  let y : ℝ → ℝ := fun τ ↦ 2 * (Real.exp τ - 1) / (2 * Real.exp τ - 1)
  have hy_den : ∀ τ ≥ 0, 0 < 2 * Real.exp τ - 1 := fun τ hτ ↦ by
    have := Real.one_le_exp hτ; linarith
  have hy_mem : ∀ τ ≥ 0, y τ ∈ Icc (-1 : ℝ) 1 := fun τ hτ ↦ by
    have hd := hy_den τ hτ
    have h1 := Real.one_le_exp hτ
    exact ⟨by linarith [div_nonneg (by linarith : 0 ≤ 2 * (Real.exp τ - 1)) hd.le],
      (div_le_one hd).mpr (by linarith)⟩
  have hy_deriv : ∀ τ ≥ 0,
      HasDerivWithinAt y (mbpInfinitesimalPGF a (y τ)) (Ici (0 : ℝ)) τ := fun τ hτ ↦ by
    have hd := hy_den τ hτ
    have hnum : HasDerivAt (fun x : ℝ ↦ 2 * (Real.exp x - 1)) (2 * Real.exp τ) τ := by
      simpa using ((Real.hasDerivAt_exp τ).sub_const 1).const_mul 2
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp x - 1) (2 * Real.exp τ) τ := by
      simpa using ((Real.hasDerivAt_exp τ).const_mul 2).sub_const 1
    refine ((hnum.div hden hd.ne').hasDerivWithinAt (s := Ici 0)).congr_deriv ?_
    rw [mbpInfinitesimalPGF_binaryMBPRates]
    dsimp only [y]; field_simp [hd.ne']; ring
  exact (eq_mbpPGF_of_hasDerivWithinAt ha (by norm_num) hy_mem hy_deriv (by simp [y]) t ht).symm

private lemma mbpTransitionProb_right_one_eq_ce {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (k : ℕ) (t : ℝ) :
    mbpTransitionProb a k 1 t =
      (k : ℝ) * (mbpPGF a t 0) ^ (k - 1) * mbpTransitionProb a 1 1 t := by
  rw [mbpTransitionProb_eq_sum_antidiagonalTuple ha.isMarkovBranchingRates k 1 t]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Finset.Nat.antidiagonalTuple_zero_succ]
  · have hbij : Finset.Nat.antidiagonalTuple k 1 =
        Finset.univ.image (fun r₀ : Fin k ↦ fun r : Fin k ↦ if r = r₀ then 1 else 0) := by
      ext x
      simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hne : ∃ r₀ : Fin k, x r₀ ≠ 0 := by
          by_contra! hall
          have h0 : ∑ r : Fin k, x r = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
          omega
        obtain ⟨r₀, hr₀⟩ := hne
        have hsplit := (Finset.add_sum_erase Finset.univ x (Finset.mem_univ r₀)).trans hx
        have hxr₀ : x r₀ = 1 := by omega
        have hrest : ∑ r ∈ Finset.univ.erase r₀, x r = 0 := by omega
        refine ⟨r₀, funext fun r ↦ ?_⟩
        by_cases hr : r = r₀
        · subst hr; simp [hxr₀]
        · have h0 := (Finset.sum_eq_zero_iff.mp hrest) r
            (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
          simp [hr, h0]
      · rintro ⟨r₀, rfl⟩; simp
    rw [hbij, Finset.sum_image]
    · have hterm : ∀ r₀ : Fin k,
          (∏ r : Fin k, mbpTransitionProb a 1 (if r = r₀ then 1 else 0) t) =
            (mbpPGF a t 0) ^ (k - 1) * mbpTransitionProb a 1 1 t := fun r₀ ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have her : ∏ r ∈ Finset.univ.erase r₀,
            mbpTransitionProb a 1 (if r = r₀ then 1 else 0) t =
            ∏ _r ∈ Finset.univ.erase r₀, mbpPGF a t 0 :=
          Finset.prod_congr rfl fun r hr ↦ by
            simp only [Finset.mem_erase] at hr; simp [hr.1, mbpPGF_zero_right]
        rw [her, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
          Finset.card_univ, Fintype.card_fin]
        simp [mul_comm]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    · intro r₁ _ r₂ _ heq
      have h := congr_fun heq r₁
      simp only [↓reduceIte] at h
      by_contra hne
      simp only [hne, ↓reduceIte] at h
      omega

/-- Counterexample refuting the branching property (1.2) for $\widetilde{P}_{ij}(t)$ (`main.tex`
lines 756–757): for the subcritical binary MBP `a := binaryMBPRates 2 1` at `t = 1`, `i = 2`,
`j = 1`, $\widetilde{P}_{21}(1) > 0$ whereas
$\sum_{j_1 + j_2 = 1} \widetilde{P}_{1 j_1}(1)\widetilde{P}_{1 j_2}(1) = 0$. -/
theorem mbpCondExtinctProb_branching_counterexample :
    let a : ℕ → ℝ := binaryMBPRates 2 1
    IsSubcriticalMBP a ∧ HasFiniteBranchingMean a ∧ ¬ IsCriticalMBP a ∧
      HasXLogXCondition a ∧
      0 < mbpCondExtinctProb a 2 1 1 ∧
      (∑ x ∈ Finset.Nat.antidiagonalTuple 2 1,
        ∏ r : Fin 2, mbpCondExtinctProb a 1 (x r) 1) = 0 ∧
      mbpCondExtinctProb a 2 1 1 ≠
        ∑ x ∈ Finset.Nat.antidiagonalTuple 2 1, ∏ r : Fin 2, mbpCondExtinctProb a 1 (x r) 1 := by
  intro a
  have hsub := isSubcriticalMBP_binaryMBPRates two_pos zero_lt_one one_lt_two
  have ha := hsub.hasFiniteBranchingMean
  have hnc : ¬ IsCriticalMBP a := fun hc ↦ hsub.branchingMean_lt_zero.ne hc.branchingMean_eq_zero
  have hxlogx : HasXLogXCondition a := by
    rw [hasXLogXCondition_iff]
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [a, binaryMBPRates_of_ge_three 2 1 (by omega : 3 ≤ j)]
  have hq : mbpExtinctionProb a = 1 := by
    dsimp only [a]; rw [mbpExtinctionProb_binaryMBPRates two_pos zero_lt_one]; norm_num
  have hden_pos : 0 < 1 - mbpTransitionProb a 2 0 1 := by
    have h := mbpExtinctionProb_pow_sub_gt_zero ha (i := 2) (by norm_num) zero_le_one
    rwa [hq, one_pow] at h
  have hpos : 0 < mbpCondExtinctProb a 2 1 1 := by
    rw [mbpCondExtinctProb_def]
    simp only [OfNat.ofNat_ne_zero, one_ne_zero, or_self, ↓reduceIte, hq, one_pow, pow_one, mul_one]
    exact div_pos (mbpTransitionProb_pos ha (by norm_num) 1 zero_lt_one) hden_pos
  have hsum0 : (∑ x ∈ Finset.Nat.antidiagonalTuple 2 1,
      ∏ r : Fin 2, mbpCondExtinctProb a 1 (x r) 1) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two] at hx
    rcases (by omega : x 0 = 0 ∨ x 1 = 0) with h0 | h0
    · rw [Fin.prod_univ_two, h0, mbpCondExtinctProb_zero_right, zero_mul]
    · rw [Fin.prod_univ_two, h0, mbpCondExtinctProb_zero_right, mul_zero]
  exact ⟨hsub, ha, hnc, hxlogx, hpos, hsum0, hsum0.symm ▸ hpos.ne'⟩

/-- Counterexample refuting the Chapman–Kolmogorov equation (1.1) for $\widetilde{P}_{ij}(t)$
(`main.tex` line 756): for `a := binaryMBPRates 2 1` at `u = 1, t = 2` (`0 < u < t`),
$\widetilde{P}_{11}(2) < \sum_{k=0}^\infty \widetilde{P}_{1k}(1)\widetilde{P}_{k1}(1)$. -/
theorem mbpCondExtinctProb_chapman_kolmogorov_counterexample :
    let a : ℕ → ℝ := binaryMBPRates 2 1
    IsSubcriticalMBP a ∧ HasFiniteBranchingMean a ∧ ¬ IsCriticalMBP a ∧
      HasXLogXCondition a ∧
      Summable (fun k : ℕ ↦ mbpCondExtinctProb a 1 k 1 * mbpCondExtinctProb a k 1 1) ∧
      mbpCondExtinctProb a 1 1 2 <
        (∑' k : ℕ, mbpCondExtinctProb a 1 k 1 * mbpCondExtinctProb a k 1 1) ∧
      mbpCondExtinctProb a 1 1 2 ≠
        ∑' k : ℕ, mbpCondExtinctProb a 1 k 1 * mbpCondExtinctProb a k 1 1 := by
  intro a
  have hsub := isSubcriticalMBP_binaryMBPRates two_pos zero_lt_one one_lt_two
  have ha := hsub.hasFiniteBranchingMean; have har := ha.isMarkovBranchingRates
  have hnc : ¬ IsCriticalMBP a := fun hc ↦ hsub.branchingMean_lt_zero.ne hc.branchingMean_eq_zero
  have hxlogx : HasXLogXCondition a := by
    rw [hasXLogXCondition_iff]
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [a, binaryMBPRates_of_ge_three 2 1 (by omega : 3 ≤ j)]
  have hq : mbpExtinctionProb a = 1 := by
    dsimp only [a]; rw [mbpExtinctionProb_binaryMBPRates two_pos zero_lt_one]; norm_num
  let c : ℝ := mbpPGF a 1 0
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [mbpPGF_zero_right]; exact mbpTransitionProb_pos ha le_rfl 0 zero_lt_one
  have hc_lt1 : c < 1 := by
    dsimp only [c]
    have hlt := mbpPGF_lt_extinctionProb ha zero_le_one le_rfl (mbpExtinctionProb_pos har)
    rwa [hq] at hlt
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hc_val : c = 2 * (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) :=
    mbpPGF_zero_binary_2_1 zero_le_one
  have h1c_val : 1 - c = (2 * Real.exp 1 - 1)⁻¹ := by
    rw [hc_val]
    have hden : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.one_le_exp zero_le_one]
    field_simp [hden.ne']; ring
  have hF2_val : mbpPGF a 2 0 = 2 * (Real.exp 2 - 1) / (2 * Real.exp 2 - 1) :=
    mbpPGF_zero_binary_2_1 (by norm_num)
  have hP1k_sum : Summable (fun k : ℕ ↦ mbpTransitionProb a 1 k 1) := by
    have := isProbabilityMeasure_mbpTransitionMeasure ha 1 zero_le_one
    simpa [mbpTransitionProb_def] using
      (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a 1 1) (t := 1) (by norm_num)).summable
  have hck : Summable (fun k : ℕ ↦ mbpTransitionProb a 1 k 1 * mbpTransitionProb a k 1 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mbpTransitionProb_nonneg _ _ _ _)
      (mbpTransitionProb_nonneg _ _ _ _)) (fun k ↦ mul_le_of_le_one_right
      (mbpTransitionProb_nonneg _ _ _ _) ?_) hP1k_sum
    have := isProbabilityMeasure_mbpTransitionMeasure ha k zero_le_one
    rw [mbpTransitionProb_def]; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hcond_nn : ∀ i k : ℕ, 0 ≤ mbpCondExtinctProb a i k 1 := fun i k ↦ by
    rw [mbpCondExtinctProb_def]; split_ifs with h0
    · exact le_rfl
    · have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).1
      exact div_nonneg (mul_nonneg (mbpTransitionProb_nonneg _ _ _ _)
        (pow_nonneg (mbpExtinctionProb_pos har).le _))
        (mbpExtinctionProb_pow_sub_gt_zero ha hi zero_le_one).le
  have hterm_le : ∀ k : ℕ, mbpCondExtinctProb a 1 k 1 * mbpCondExtinctProb a k 1 1 ≤
      mbpTransitionProb a 1 k 1 * mbpTransitionProb a k 1 1 / (1 - c) ^ 2 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [mbpCondExtinctProb_zero_right, zero_mul]
      exact div_nonneg (mul_nonneg (mbpTransitionProb_nonneg _ _ _ _)
        (mbpTransitionProb_nonneg _ _ _ _)) (sq_nonneg _)
    · have hck_ge : 1 - c ≤ 1 - c ^ k :=
        sub_le_sub_left (pow_le_of_le_one hc_pos.le hc_lt1.le hk0) 1
      have h1ck_pos : 0 < 1 - c ^ k := sub_pos.mpr (pow_lt_one₀ hc_pos.le hc_lt1 hk0)
      rw [mbpCondExtinctProb_def, mbpCondExtinctProb_def,
        mbpTransitionProb_zero_right_eq_pow_ce ha 1 zero_le_one,
        mbpTransitionProb_zero_right_eq_pow_ce ha k zero_le_one]
      simp only [one_ne_zero, hk0, or_self, ↓reduceIte, hq, one_pow, pow_one, mul_one]
      change (mbpTransitionProb a 1 k 1 / (1 - c)) *
          (mbpTransitionProb a k 1 1 / (1 - c ^ k)) ≤
        mbpTransitionProb a 1 k 1 * mbpTransitionProb a k 1 1 / (1 - c) ^ 2
      rw [div_mul_div_comm]
      exact div_le_div_of_nonneg_left
        (mul_nonneg (mbpTransitionProb_nonneg _ _ _ _) (mbpTransitionProb_nonneg _ _ _ _))
        (sq_pos_of_pos h1c_pos) (by nlinarith [h1c_pos])
  have hsum_cond : Summable (fun k : ℕ ↦
      mbpCondExtinctProb a 1 k 1 * mbpCondExtinctProb a k 1 1) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hcond_nn 1 k) (hcond_nn k 1)) hterm_le
      (hck.div_const ((1 - c) ^ 2))
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else mbpTransitionProb a 1 1 1 / (1 - c) ^ 2 *
      (mbpTransitionProb a 1 k 1 * c ^ (k - 1))
  have hg_summ : Summable g := by
    refine Summable.of_nonneg_of_le (fun k ↦ by
      dsimp only [g]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (mbpTransitionProb_nonneg _ _ _ _) (sq_nonneg _))
          (mul_nonneg (mbpTransitionProb_nonneg _ _ _ _) (pow_nonneg hc_pos.le _)))
      (fun k ↦ ?_) (hP1k_sum.mul_left (mbpTransitionProb a 1 1 1 / (1 - c) ^ 2))
    dsimp only [g]; split_ifs
    · exact mul_nonneg (div_nonneg (mbpTransitionProb_nonneg _ _ _ _) (sq_nonneg _))
        (mbpTransitionProb_nonneg _ _ _ _)
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mbpTransitionProb_nonneg _ _ _ _)
        (pow_le_one₀ hc_pos.le hc_lt1.le))
        (div_nonneg (mbpTransitionProb_nonneg _ _ _ _) (sq_nonneg _))
  have hg_le : ∀ k : ℕ, g k ≤ mbpCondExtinctProb a 1 k 1 * mbpCondExtinctProb a k 1 1 := fun k ↦ by
    dsimp only [g]; rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), mbpCondExtinctProb_def,
        mbpCondExtinctProb_def, mbpTransitionProb_zero_right_eq_pow_ce ha 1 zero_le_one,
        mbpTransitionProb_zero_right_eq_pow_ce ha k zero_le_one,
        mbpTransitionProb_right_one_eq_ce ha k 1]
      simp only [one_ne_zero, hk0, or_self, ↓reduceIte, hq, one_pow, pow_one, mul_one]
      have h1ck_pos : 0 < 1 - c ^ k := sub_pos.mpr (pow_lt_one₀ hc_pos.le hc_lt1 hk0)
      have h1ck_le : 1 - c ^ k ≤ (k : ℝ) * (1 - c) := by
        rw [show (1 : ℝ) - c ^ k = (1 : ℝ) ^ k - c ^ k by rw [one_pow],
          pow_sub_pow_eq_mul_sum_ce 1 c k]
        have hsum_le : ∑ r ∈ Finset.range k, (1 : ℝ) ^ r * c ^ (k - 1 - r) ≤ (k : ℝ) := by
          calc ∑ r ∈ Finset.range k, (1 : ℝ) ^ r * c ^ (k - 1 - r)
              ≤ ∑ _r ∈ Finset.range k, (1 : ℝ) :=
                Finset.sum_le_sum fun r _ ↦ by
                  rw [one_pow, one_mul]; exact pow_le_one₀ hc_pos.le hc_lt1.le
            _ = (k : ℝ) := by simp
        nlinarith [h1c_pos]
      have hlhs : mbpTransitionProb a 1 1 1 / (1 - c) ^ 2 *
            (mbpTransitionProb a 1 k 1 * c ^ (k - 1)) =
          (mbpTransitionProb a 1 k 1 * c ^ (k - 1) * mbpTransitionProb a 1 1 1) / (1 - c) ^ 2 := by
        ring
      have hrhs : mbpTransitionProb a 1 k 1 / (1 - mbpPGF a 1 0) *
            ((k : ℝ) * mbpPGF a 1 0 ^ (k - 1) * mbpTransitionProb a 1 1 1 /
              (1 - mbpPGF a 1 0 ^ k)) =
          ((k : ℝ) * (mbpTransitionProb a 1 k 1 * c ^ (k - 1) * mbpTransitionProb a 1 1 1)) /
            ((1 - c) * (1 - c ^ k)) := by
        change mbpTransitionProb a 1 k 1 / (1 - c) *
            ((k : ℝ) * c ^ (k - 1) * mbpTransitionProb a 1 1 1 / (1 - c ^ k)) = _
        field_simp [h1c_pos.ne', h1ck_pos.ne']
      rw [hlhs, hrhs, div_le_div_iff₀ (sq_pos_of_pos h1c_pos) (mul_pos h1c_pos h1ck_pos)]
      have hnum_nn : 0 ≤ mbpTransitionProb a 1 k 1 * c ^ (k - 1) * mbpTransitionProb a 1 1 1 :=
        mul_nonneg (mul_nonneg (mbpTransitionProb_nonneg _ _ _ _) (pow_nonneg hc_pos.le _))
          (mbpTransitionProb_nonneg _ _ _ _)
      nlinarith [mul_le_mul_of_nonneg_left h1ck_le h1c_pos.le]
  have hg2_lt : g 2 < mbpCondExtinctProb a 1 2 1 * mbpCondExtinctProb a 2 1 1 := by
    dsimp only [g]
    rw [ite_eq_right_iff.mpr (by norm_num), mbpCondExtinctProb_def, mbpCondExtinctProb_def,
      mbpTransitionProb_zero_right_eq_pow_ce ha 1 zero_le_one,
      mbpTransitionProb_zero_right_eq_pow_ce ha 2 zero_le_one,
      mbpTransitionProb_right_one_eq_ce ha 2 1]
    simp only [one_ne_zero, OfNat.ofNat_ne_zero, or_self, ↓reduceIte, hq, one_pow, pow_one,
      mul_one, Nat.cast_ofNat]
    have h1c2_pos : 0 < 1 - c ^ 2 := sub_pos.mpr (pow_lt_one₀ hc_pos.le hc_lt1 (by norm_num))
    have hp12_pos : 0 < mbpTransitionProb a 1 2 1 := mbpTransitionProb_pos ha le_rfl 2 zero_lt_one
    have hp11_pos : 0 < mbpTransitionProb a 1 1 1 := mbpTransitionProb_pos ha le_rfl 1 zero_lt_one
    have hlhs : mbpTransitionProb a 1 1 1 / (1 - c) ^ 2 *
          (mbpTransitionProb a 1 2 1 * c ^ (2 - 1)) =
        (mbpTransitionProb a 1 2 1 * c * mbpTransitionProb a 1 1 1) / (1 - c) ^ 2 := by
      norm_num; ring
    have hrhs : mbpTransitionProb a 1 2 1 / (1 - mbpPGF a 1 0) *
          (2 * mbpPGF a 1 0 ^ (2 - 1) * mbpTransitionProb a 1 1 1 / (1 - mbpPGF a 1 0 ^ 2)) =
        (2 * (mbpTransitionProb a 1 2 1 * c * mbpTransitionProb a 1 1 1)) /
          ((1 - c) * (1 - c ^ 2)) := by
      change mbpTransitionProb a 1 2 1 / (1 - c) *
          (2 * c ^ (2 - 1) * mbpTransitionProb a 1 1 1 / (1 - c ^ 2)) = _
      norm_num; field_simp [h1c_pos.ne', h1c2_pos.ne']
    rw [hlhs, hrhs, div_lt_div_iff₀ (sq_pos_of_pos h1c_pos) (mul_pos h1c_pos h1c2_pos)]
    have hstrict_1c2 : 1 - c ^ 2 < 2 * (1 - c) := by nlinarith
    have hnum_pos : 0 < mbpTransitionProb a 1 2 1 * c * mbpTransitionProb a 1 1 1 :=
      mul_pos (mul_pos hp12_pos hc_pos) hp11_pos
    nlinarith [mul_lt_mul_of_pos_left hstrict_1c2 (mul_pos h1c_pos hnum_pos)]
  have htsum_strict :
      (∑' k : ℕ, g k) < ∑' k : ℕ, mbpCondExtinctProb a 1 k 1 * mbpCondExtinctProb a k 1 1 :=
    hg_summ.tsum_lt_tsum hg_le hg2_lt hsum_cond
  have htsum_g : (∑' k : ℕ, g k) =
      mbpTransitionProb a 1 1 1 / (1 - c) ^ 2 * ((mbpPGF a 2 0 - c) / c) := by
    have hsum_full_c : HasSum (fun k : ℕ ↦ mbpTransitionProb a 1 k 1 * c ^ k) (mbpPGF a 2 0) := by
      have hFc : mbpPGF a 1 c = mbpPGF a 2 0 := by
        dsimp only [c]
        rw [← mbpPGF_add ha zero_le_one zero_le_one (by norm_num), one_add_one_eq_two]
      rw [← hFc, mbpPGF_eq_tsum har 1 (abs_le.mpr ⟨by linarith, hc_lt1.le⟩)]
      exact (summable_mbpTransitionProb_mul_pow_ce ha 1 zero_le_one
        (abs_le.mpr ⟨by linarith, hc_lt1.le⟩)).hasSum
    have h0 : HasSum (fun k : ℕ ↦ if k = 0 then c else 0) c := hasSum_ite_eq 0 c
    have hsub_c := (hsum_full_c.sub h0).div_const c
    have hcongr_c : (fun k : ℕ ↦ (mbpTransitionProb a 1 k 1 * c ^ k - if k = 0 then c else 0) / c) =
        fun k : ℕ ↦ if k = 0 then 0 else mbpTransitionProb a 1 k 1 * c ^ (k - 1) := by
      ext k; rcases eq_or_ne k 0 with rfl | hk0
      · simp [c, mbpPGF_zero_right]
      · simp only [hk0, ↓reduceIte, sub_zero]
        have hk_eq : c ^ k = c ^ (k - 1) * c := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [hk_eq, ← mul_assoc, mul_div_cancel_right₀ _ hc_pos.ne']
    have hmul_c := (hcongr_c ▸ hsub_c).mul_left (mbpTransitionProb a 1 1 1 / (1 - c) ^ 2)
    have hcongr_g : (fun k : ℕ ↦ mbpTransitionProb a 1 1 1 / (1 - c) ^ 2 *
          (if k = 0 then 0 else mbpTransitionProb a 1 k 1 * c ^ (k - 1))) = g := by
      ext k; dsimp only [g]; split_ifs <;> simp
    rw [hcongr_g] at hmul_c
    exact hmul_c.tsum_eq
  have hg_eq_lhs : (∑' k : ℕ, g k) = mbpCondExtinctProb a 1 1 2 := by
    rw [htsum_g, mbpCondExtinctProb_def,
      mbpTransitionProb_zero_right_eq_pow_ce ha 1 (by norm_num),
      mbpTransitionProb_one_one_eq ha zero_le_one,
      mbpTransitionProb_one_one_eq ha (by norm_num)]
    simp only [one_ne_zero, or_self, ↓reduceIte, hq, pow_one, mul_one]
    change (mbpInfinitesimalPGF a c / a 0) / (1 - c) ^ 2 * ((mbpPGF a 2 0 - c) / c) =
      (mbpInfinitesimalPGF a (mbpPGF a 2 0) / a 0) / (1 - mbpPGF a 2 0)
    have ha0_eq : a 0 = 2 := by simp [a]
    have hfa_c : mbpInfinitesimalPGF a c = 2 - 3 * c + c ^ 2 := by
      dsimp only [a]; rw [mbpInfinitesimalPGF_binaryMBPRates]; ring
    have hfa_2 : mbpInfinitesimalPGF a (mbpPGF a 2 0) =
        2 - 3 * mbpPGF a 2 0 + mbpPGF a 2 0 ^ 2 := by
      dsimp only [a]; rw [mbpInfinitesimalPGF_binaryMBPRates]; ring
    have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hden1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.one_le_exp zero_le_one]
    have hden2 : 0 < 2 * Real.exp 2 - 1 := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
    have he1_ne : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)).ne'
    rw [hfa_c, hfa_2, ha0_eq, h1c_val, hc_val, hF2_val, hexp2]
    field_simp [hden1.ne', hden2.ne', he1_ne]
    ring
  rw [hg_eq_lhs] at htsum_strict
  exact ⟨hsub, ha, hnc, hxlogx, hsum_cond, htsum_strict, htsum_strict.ne⟩

/-- Positive dual-MBP Chapman–Kolmogorov identity: for $0 \le u \le t$, $i \in \mathbb{N}$, and
$j \ge 1$, the $q$-scaled transition kernel $\widehat{P}_{ij}(t) = q^{j - i} P_{ij}(t)$ satisfies
$\widehat{P}_{ij}(t) = \sum_{k = 1}^\infty \widehat{P}_{ik}(u) \widehat{P}_{kj}(t - u)$ with
summable series. -/
theorem mbpDualTransitionProb_chapman_kolmogorov {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i j : ℕ} (hj : 1 ≤ j) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    Summable (fun k : ℕ ↦
        (if k = 0 then 0 else mbpExtinctionProb a ^ ((k : ℤ) - (i : ℤ)) *
            mbpTransitionProb a i k u) *
          (if k = 0 then 0 else mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) *
            mbpTransitionProb a k j (t - u))) ∧
      mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) * mbpTransitionProb a i j t =
        ∑' k : ℕ,
          (if k = 0 then 0 else mbpExtinctionProb a ^ ((k : ℤ) - (i : ℤ)) *
              mbpTransitionProb a i k u) *
            (if k = 0 then 0 else mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) *
              mbpTransitionProb a k j (t - u)) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have htu : 0 ≤ t - u := sub_nonneg.mpr hut
  have hrow_u : Summable (fun k : ℕ ↦ mbpTransitionProb a i k u) := by
    have := isProbabilityMeasure_mbpTransitionMeasure ha i hu
    simpa [mbpTransitionProb_def] using
      (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i u) (t := 1)
        (by norm_num)).summable
  have hck_P :
      Summable (fun k : ℕ ↦ mbpTransitionProb a i k u * mbpTransitionProb a k j (t - u)) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mbpTransitionProb_nonneg _ _ _ _)
      (mbpTransitionProb_nonneg _ _ _ _)) (fun k ↦ mul_le_of_le_one_right
      (mbpTransitionProb_nonneg _ _ _ _) (by
        have := isProbabilityMeasure_mbpTransitionMeasure ha k htu
        rw [mbpTransitionProb_def]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ))
      hrow_u
  have hcongr : (fun k : ℕ ↦
      (if k = 0 then 0 else mbpExtinctionProb a ^ ((k : ℤ) - (i : ℤ)) *
          mbpTransitionProb a i k u) *
        (if k = 0 then 0 else mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) *
          mbpTransitionProb a k j (t - u))) =
      fun k : ℕ ↦ mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) *
        (mbpTransitionProb a i k u * mbpTransitionProb a k j (t - u)) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · have hj0 : j ≠ 0 := by omega
      simp [hj0]
    · simp only [hk, ↓reduceIte]
      have hz : mbpExtinctionProb a ^ ((k : ℤ) - (i : ℤ)) *
          mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) =
          mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) := by
        rw [← zpow_add₀ hq0.ne']; congr 1; ring
      calc (mbpExtinctionProb a ^ ((k : ℤ) - (i : ℤ)) * mbpTransitionProb a i k u) *
            (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j (t - u))
          = (mbpExtinctionProb a ^ ((k : ℤ) - (i : ℤ)) *
              mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ))) *
              (mbpTransitionProb a i k u * mbpTransitionProb a k j (t - u)) := by ring
        _ = mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) *
              (mbpTransitionProb a i k u * mbpTransitionProb a k j (t - u)) := by rw [hz]
  rw [hcongr]
  refine ⟨hck_P.mul_left _, ?_⟩
  rw [tsum_mul_left, mbpTransitionProb_eq_tsum_mul ha i j hu hut]

/-- Positive dual-MBP branching property: for all $i, j \in \mathbb{N}$ and $t \ge 0$, the
$q$-scaled transition probabilities $\widehat{P}_{ij}(t) = q^{(j : \mathbb{Z}) - (i : \mathbb{Z})}
P_{ij}(t)$ satisfy the branching convolution law (1.2). -/
theorem mbpDualTransitionProb_branching {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i j : ℕ) (t : ℝ) :
    mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) * mbpTransitionProb a i j t =
      ∑ x ∈ Finset.Nat.antidiagonalTuple i j,
        ∏ r : Fin i,
          (mbpExtinctionProb a ^ ((x r : ℤ) - (1 : ℤ)) * mbpTransitionProb a 1 (x r) t) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  rw [mbpTransitionProb_eq_sum_antidiagonalTuple har i j t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.Nat.mem_antidiagonalTuple] at hx
  have hprod : ∏ r : Fin i, (mbpExtinctionProb a ^ ((x r : ℤ) - (1 : ℤ)) *
        mbpTransitionProb a 1 (x r) t) =
      (∏ r : Fin i, mbpExtinctionProb a ^ ((x r : ℤ) - (1 : ℤ))) *
        ∏ r : Fin i, mbpTransitionProb a 1 (x r) t := Finset.prod_mul_distrib
  rw [hprod]; congr 1
  have hpow : ∀ n (y : Fin n → ℕ),
      (∏ r : Fin n, mbpExtinctionProb a ^ ((y r : ℤ) - (1 : ℤ))) =
        mbpExtinctionProb a ^ (∑ r : Fin n, ((y r : ℤ) - (1 : ℤ))) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro y
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, zpow_add₀ hq0.ne']
      congr 1
      exact ih (y ∘ Fin.succ)
  rw [hpow i x]; congr 1
  have hsum_cast : ∑ r : Fin i, ((x r : ℤ) - 1) = (∑ r : Fin i, (x r : ℤ)) - (i : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum_cast,
    show (∑ r : Fin i, (x r : ℤ)) = ((∑ r : Fin i, x r : ℕ) : ℤ) by push_cast; rfl, hx]

end CounterexamplesAndDualMBP

end Papers.arxiv_2201_01941
