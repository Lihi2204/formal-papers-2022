module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.AlgorithmLargeBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2207_14152.Basic

/-!
# General `n ≥ 5` Algorithm Optimality and `n = 9` Global Non-Optimality Counterexample

This module completes the formalization of Section 4 (Remark 4.8 and Subsection 4.9) and
Main Theorem 1.3 (`08.02.2025.Overlap_mixed_distribution.tex:264-279`) of `arXiv:2207.14152v2` for
all $n \ge 5$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Combining
`AlgorithmSmallBounds` ($5 \le n < 400$) and `AlgorithmLargeBounds` ($n \ge 400$) establishes
`algoRun n = kStar n`, finiteness, and global minimization of `algoCost n` for every $n \ge 5$,
exact distortion `distortionError (overlapUniformMeasure (1 / 2)) α = algoCost n (algoRun n)` for
every optimal symmetric $n$-means `α`, and unconditional left/right site count uniqueness
`k = algoRun n`, `m = n / 2 - algoRun n` for all $n \ge 5$ (via irrationality of adjacent `V1`
discriminants `v1DiscNat` and reduced discriminant gaps for $n \ge 400$). Finally,
`asymNineCodebook` gives an explicit asymmetric $9$-point counterexample proving that global
non-symmetric $n$-means can also strictly beat the optimal symmetric $9$-means
`optimalSymmetricNineCodebook`, refuting global symmetry in Remark 3.1 and Main Theorem 1.3(i)
while `main_theorem_symmetric` establishes clauses (i)–(v) for `IsOptimalSymmetricQuantizer`.

## Main declarations

- `algoRun_eq_kStar`, `algoCost_algoRun_lt_top`, `algoCost_algoRun_le`,
  `algoCost_algoRun_lt_of_ne_succ`: general $n \ge 5$ descent convergence and `algoCost`
  optimality.
- `v1DiscNat`, `v1Cost_adj_ne_of_not_both_sq`, `not_both_sq_of_not_dvd_three`,
  `not_both_sq_of_large`: irrationality, modulo-$3$ separation, and large-$n$ (`400 ≤ n`)
  non-simultaneous-square proof for adjacent `v1DiscNat` values.
- `optimalSymmetric_distortion_eq_algoCost`, `optimalSymmetric_left_card_eq_algoRun_or_succ`,
  `optimalSymmetric_left_card_eq_algoRun`, `section4_algorithm_exactness`: unconditional Section 4
  Algorithm exactness theorems for all $n \ge 5$.
- `asymNineCodebook`, `asymNineCodebook_counterexample`,
  `example_nine_means_not_globally_optimal`, `nine_means_not_symmetric_optimal`: explicit
  asymmetric $9$-means beating the unique optimal symmetric $9$-means
  (`48694829 / 21600000000 < 409 / 178608`).
- `main_theorem_symmetric`, `main_theorem_global_symmetry_false`: Main Theorem 1.3 in its exact
  `IsOptimalSymmetricQuantizer` scope and refutation of global unconstrained symmetry.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 1, Main Theorem 1.3 (lines 264–279): `main_theorem_symmetric`,
    `main_theorem_global_symmetry_false`.
  - Section 4, Subsection 4.9 (`Algorithm`, `(i)–(iv)`, lines 894–908): general $n \ge 5$ optimality
    (`algoRun_eq_kStar`, `optimalSymmetric_left_card_eq_algoRun`, `section4_algorithm_exactness`).
  - Section 3 & Subsection 4.9 ($n = 9$): `asymNineCodebook_counterexample`,
    `example_nine_means_not_globally_optimal`, `nine_means_not_symmetric_optimal`.

## Formalization Notes

- For $n = 9$, global symmetry (Remark 3.1) fails just as at $n = 6$: `asymNineCodebook` has
  cardinality $9$, $k = 2 \ne 3 = \mathrm{algoRun}\,9$ sites in $[0, 1/2]$, and distortion
  `48694829 / 21600000000 < 409 / 178608`.
- The Subsection 4.9 text does not establish global convexity of $F(k, m)$, handle $V_2$-optimal
  boundary cases ($n = 9, 12$), or exclude ties between consecutive integer counts; under
  `IsOptimalSymmetricQuantizer`, all conclusions of Section 4 (`algoRun n = kStar n`, exact
  distortion, and unique `(k, m) = (algoRun n, n / 2 - algoRun n)`) hold unconditionally for
  every $n \ge 5$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2207_14152

private lemma v1RatXY_eq (X Y : ℝ) :
    v1RatXY X Y =
      (X ^ 4 * Y ^ 2 + 2 * X ^ 4 + 4 * X ^ 2 * Y ^ 4 - 20 * X ^ 2 * Y ^ 2 + 54 * X ^ 2 -
          4 * Y ^ 4 + 27 * Y ^ 2) /
        (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2) := rfl

private lemma v1IrrXY_eq (X Y : ℝ) :
    v1IrrXY X Y =
      X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) /
        (48 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2) := rfl

private lemma v1Cost_eq (n k : ℕ) :
    v1Cost n k =
      let X : ℝ := 2 * (k : ℝ) + 1
      let Y : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
      v1RatXY X Y - v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := rfl


/-! ### General `n ≥ 5` Convergence `algoRun n = kStar n` and Global `algoCost` Optimality -/

/-- For every `n ≥ 5`, `aSeq n ≤ kStar n` and either `aSeq n` or `aSeq n + 1` lies in
`inV1Locus n`. -/
theorem aSeq_le_kStar_and_adj_inV1 {n : ℕ} (hn : 5 ≤ n) :
    aSeq n ≤ kStar n ∧ (inV1Locus n (aSeq n) ∨ inV1Locus n (aSeq n + 1)) := by
  by_cases hn400 : n < 400
  · exact ⟨(small_n_algo_spec hn hn400).1, (small_n_algo_spec hn hn400).2.1⟩
  · have h := aSeq_le_kStar_large (n := n) (by omega)
    exact ⟨h.2, Or.inl h.1⟩

private lemma algoStep_kStar_eq_self {n : ℕ} (hn : 5 ≤ n) : algoStep n (kStar n) = kStar n := by
  rw [algoStep_eq_self_iff]
  have hmin := (algoCost_kStar_le_and_lt hn).1
  exact ⟨not_lt.mpr (hmin _), not_lt.mpr (hmin _)⟩

private lemma algoStep_lt_kStar {n j : ℕ} (hn : 5 ≤ n) (hjL : L1 n ≤ j) (hjK : j < kStar n) :
    algoStep n j = j + 1 := by
  have hkS := kStar_spec hn
  have hL := L1_spec hn
  have hL_lt : L1 n < n / 3 := by omega
  have hnot : ¬ algoCost n (j - 1) < algoCost n j := by
    by_cases hpred : inV1Locus n (j - 1)
    · have hpred_range := (hL.2.2.2 (j - 1)).mp hpred
      rw [algoCost_eq_v1Cost_of_le_kStar hn hL_lt hpred_range.1 (by omega),
        algoCost_eq_v1Cost_of_le_kStar hn hL_lt hjL hjK.le, WithTop.coe_lt_coe]
      have hdec := v1Cost_strict_dec_below_kStar hn (j - 1) hpred_range.1 (by omega)
      have heq : j - 1 + 1 = j := by omega
      rw [heq] at hdec
      exact not_lt.mpr hdec.le
    · rw [(algoCost_eq_top_iff hn).mpr hpred]
      exact not_lt.mpr le_top
  have hlt : algoCost n (j + 1) < algoCost n j := by
    rw [algoCost_eq_v1Cost_of_le_kStar hn hL_lt (by omega) (by omega),
      algoCost_eq_v1Cost_of_le_kStar hn hL_lt hjL hjK.le, WithTop.coe_lt_coe]
    exact v1Cost_strict_dec_below_kStar hn j hjL hjK
  rw [algoStep_def]
  simp only [hnot, hlt, ↓reduceIte]

private lemma algoStep_iterate_to_kStar {n j : ℕ} (hn : 5 ≤ n) (hjL : L1 n ≤ j)
    (hjK : j ≤ kStar n) : (algoStep n)^[kStar n - j] j = kStar n := by
  have hsub : ∀ d, d ≤ kStar n - L1 n →
      (algoStep n)^[d] (kStar n - d) = kStar n := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply]
      have hstep : algoStep n (kStar n - (d + 1)) = kStar n - d := by
        have h := algoStep_lt_kStar hn (j := kStar n - (d + 1)) (by omega) (by omega)
        have heq : kStar n - (d + 1) + 1 = kStar n - d := by omega
        rwa [heq] at h
      rw [hstep]
      exact ih (by omega)
  have h := hsub (kStar n - j) (by omega)
  rwa [show kStar n - (kStar n - j) = j by omega] at h

/-- For every `n ≥ 5`, Subsection 4.9 Algorithm `(i)–(iv)` terminates at `algoRun n = kStar n`. -/
theorem algoRun_eq_kStar {n : ℕ} (hn : 5 ≤ n) : algoRun n = kStar n := by
  obtain ⟨ha_le, ha_adj⟩ := aSeq_le_kStar_and_adj_inV1 hn
  have hL := L1_spec hn
  have hkS := kStar_spec hn
  have ha_pos := (aSeq_bounds (by omega : 4 ≤ n)).1
  have ht_le : kStar n - aSeq n ≤ n / 2 := by omega
  rcases ha_adj with ha_in | ha1_in
  · have haL : L1 n ≤ aSeq n := ((hL.2.2.2 _).mp ha_in).1
    exact algoRun_eq_of_iterate ht_le (algoStep_iterate_to_kStar hn haL ha_le)
      (algoStep_kStar_eq_self hn)
  · by_cases haL : L1 n ≤ aSeq n
    · exact algoRun_eq_of_iterate ht_le (algoStep_iterate_to_kStar hn haL ha_le)
        (algoStep_kStar_eq_self hn)
    · have ha1_L : L1 n ≤ aSeq n + 1 := ((hL.2.2.2 _).mp ha1_in).1
      have hL_eq : L1 n = aSeq n + 1 := by omega
      have hstep0 : algoStep n (aSeq n) = aSeq n + 1 := by
        have hnot_pred : ¬ inV1Locus n (aSeq n - 1) := fun h ↦ by
          have := ((hL.2.2.2 _).mp h).1; omega
        have hnot_cur : ¬ inV1Locus n (aSeq n) := fun h ↦ by
          have := ((hL.2.2.2 _).mp h).1; omega
        have hlt : algoCost n (aSeq n + 1) < algoCost n (aSeq n) := by
          rw [(algoCost_eq_top_iff hn).mpr hnot_cur]
          exact (algoCost_lt_top_iff hn).mpr ha1_in
        have hnot : ¬ algoCost n (aSeq n - 1) < algoCost n (aSeq n) := by
          rw [(algoCost_eq_top_iff hn).mpr hnot_pred, (algoCost_eq_top_iff hn).mpr hnot_cur]
          exact lt_irrefl ⊤
        rw [algoStep_def]
        simp only [hnot, hlt, ↓reduceIte]
      have htrace : (algoStep n)^[kStar n - aSeq n] (aSeq n) = kStar n := by
        have hdiff : kStar n - aSeq n = (kStar n - (aSeq n + 1)) + 1 := by omega
        rw [hdiff, Function.iterate_succ_apply, hstep0]
        exact algoStep_iterate_to_kStar hn ha1_L (by omega)
      exact algoRun_eq_of_iterate ht_le htrace (algoStep_kStar_eq_self hn)

/-- For every `n ≥ 5`, `algoCost n (algoRun n) < ⊤`. -/
theorem algoCost_algoRun_lt_top {n : ℕ} (hn : 5 ≤ n) : algoCost n (algoRun n) < ⊤ := by
  rw [algoRun_eq_kStar hn]
  exact algoCost_kStar_lt_top hn

/-- For every `n ≥ 5`, `algoRun n` globally minimizes `algoCost n` across all `k : ℕ`. -/
theorem algoCost_algoRun_le {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    algoCost n (algoRun n) ≤ algoCost n k := by
  rw [algoRun_eq_kStar hn]
  exact (algoCost_kStar_le_and_lt hn).1 k

/-- For every `n ≥ 5`, `algoCost n (algoRun n) < algoCost n k` for every `k ∉ {algoRun n,
algoRun n + 1}`. -/
theorem algoCost_algoRun_lt_of_ne_succ {n : ℕ} (hn : 5 ≤ n) {k : ℕ} (hk1 : k ≠ algoRun n)
    (hk2 : k ≠ algoRun n + 1) : algoCost n (algoRun n) < algoCost n k := by
  rw [algoRun_eq_kStar hn] at hk1 hk2 ⊢
  exact (algoCost_kStar_le_and_lt hn).2.1 k hk1 hk2

private lemma algoCost_algoRun_lt_of_cond {n : ℕ} (hn : 5 ≤ n)
    (hcond : ¬ inV1Locus n (algoRun n + 1) ∨
      v1Cost n (algoRun n) ≠ v1Cost n (algoRun n + 1)) :
    ∀ k, k ≠ algoRun n → algoCost n (algoRun n) < algoCost n k := by
  rw [algoRun_eq_kStar hn] at hcond ⊢
  intro k hk
  by_cases hk2 : k = kStar n + 1
  · subst hk2
    rcases hcond with hnot | hne
    · rw [(algoCost_eq_top_iff hn).mpr hnot]
      exact algoCost_kStar_lt_top hn
    · exact (algoCost_kStar_le_and_lt hn).2.2 (Or.inr hne) _ (by omega)
  · exact (algoCost_kStar_le_and_lt hn).2.1 k hk hk2

/-! ### Irrationality & Modulo-`3` Separation of Consecutive `v1Cost` Values -/

/-- Exact positive integer radical argument `2 * ((2*k + 1)^2 + 9 - 2*(n - 2*k - 1)^2)` appearing
in `v1Cost n k`. -/
@[expose] def v1DiscNat (n k : ℕ) : ℕ :=
  2 * ((2 * k + 1) ^ 2 + 9 - 2 * (n - 2 * k - 1) ^ 2)

private lemma adj_inV1Locus_Y_ge_four {n k : ℕ} (h1 : inV1Locus n k) (h2 : inV1Locus n (k + 1)) :
    4 ≤ n - 2 * k - 3 := by
  have hk1 := h1.1
  have hk3 := h2.2.2.1
  have hsq1 := h1.2.2.2
  by_cases hk4 : 4 ≤ k
  · omega
  · exfalso
    have hle : k + 2 ≤ n - 2 * k - 1 := by omega
    have hpow : (k + 2) ^ 2 ≤ (n - 2 * k - 1) ^ 2 := Nat.pow_le_pow_left hle 2
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> omega

private lemma v1Irr_sqrt_strict_inc_adj {n k : ℕ} (h1 : inV1Locus n k) (h2 : inV1Locus n (k + 1)) :
    let X₀ : ℝ := 2 * (k : ℝ) + 1
    let Y₀ : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
    let X₁ : ℝ := 2 * ((k + 1 : ℕ) : ℝ) + 1
    let Y₁ : ℝ := (n : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 1
    v1IrrXY X₀ Y₀ * Real.sqrt (2 * (X₀ ^ 2 - 2 * Y₀ ^ 2 + 9)) <
      v1IrrXY X₁ Y₁ * Real.sqrt (2 * (X₁ ^ 2 - 2 * Y₁ ^ 2 + 9)) := by
  have hY4 : 4 ≤ n - 2 * k - 3 := adj_inV1Locus_Y_ge_four h1 h2
  have hk1 : 1 ≤ k := h1.1
  have h2k3 : 2 * k + 3 ≤ n := by omega
  have hXY0_sq : 2 * ((n : ℝ) - 2 * (k : ℝ) - 1) ^ 2 < (2 * (k : ℝ) + 1) ^ 2 := by
    have h_nat : ((2 * (n - 2 * k - 1) ^ 2 : ℕ) : ℝ) < ((2 * k + 1) ^ 2 : ℕ) :=
      Nat.cast_lt.mpr h1.2.2.2
    have hY_nat : ((n - 2 * k - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at h_nat
    rwa [hY_nat] at h_nat
  have hY1_ge4 : (4 : ℝ) ≤ (n : ℝ) - 2 * ((k : ℝ) + 1) - 1 := by
    have h1' : (4 : ℝ) ≤ ((n - 2 * k - 3 : ℕ) : ℝ) := by exact_mod_cast hY4
    have hY_nat : ((n - 2 * k - 3 : ℕ) : ℝ) = (n : ℝ) - 2 * ((k : ℝ) + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  let g : ℝ → ℝ := fun t ↦
    let X : ℝ := 2 * t + 1
    let Y : ℝ := (n : ℝ) - 2 * t - 1
    v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))
  have hg_deriv : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∃ g' > (0 : ℝ), HasDerivAt g g' t := by
    intro t ht
    let X : ℝ := 2 * t + 1
    let Y : ℝ := (n : ℝ) - 2 * t - 1
    have hX3 : 3 ≤ X := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      dsimp only [X]; linarith [ht.1]
    have hY4_t : 4 ≤ Y := by dsimp only [Y]; linarith [ht.2, hY1_ge4]
    have hY0_ge_t : Y ≤ (n : ℝ) - 2 * (k : ℝ) - 1 := by dsimp only [Y]; linarith [ht.1]
    have hXY_t : 2 * Y ^ 2 < X ^ 2 := by
      have hX_le : 2 * (k : ℝ) + 1 ≤ X := by dsimp only [X]; linarith [ht.1]
      nlinarith
    have hden_pos : 0 < X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 := by
      have hY2m : 0 < Y ^ 2 - 2 := by nlinarith
      have hX2p : 0 < X ^ 2 := by positivity
      have h1' : 0 < X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by positivity
      linarith
    have hS_pos : 0 < 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by linarith
    have hdi := hasDerivAt_v1Irr_sqrt n t hden_pos.ne' hS_pos
    have hqni := qNi_pos (by linarith) hY4_t hXY_t
    have hpos : 0 < (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y /
        (12 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3 *
          Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) := by
      have hQ_pos : 0 < X ^ 2 - 2 * Y ^ 2 + 9 := by linarith
      have hsqrt_pos : 0 < Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := Real.sqrt_pos.mpr hS_pos
      positivity
    exact ⟨_, hpos, hdi⟩
  have hcont : ContinuousOn g (Icc (k : ℝ) ((k : ℝ) + 1)) := fun t ht ↦
    (hg_deriv t ht).choose_spec.2.continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt g (deriv g t) t ∧ 0 < deriv g t := by
    intro t ht
    obtain ⟨g', hg'0, hdg⟩ := hg_deriv t (Ioo_subset_Icc_self ht)
    rw [hdg.deriv]
    exact ⟨hdg, hg'0⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith) hcont
    (fun t ht ↦ (hdiff t ht).1)
  have hc_neg : 0 < deriv g c := (hdiff c hc_mem).2
  have hlt : g (k : ℝ) < g ((k : ℝ) + 1) := by
    rw [hc_eq, div_pos_iff] at hc_neg
    rcases hc_neg with ⟨hsub, _⟩ | ⟨_, hbad⟩
    · linarith
    · linarith
  simpa [g] using hlt

private lemma two_irrational_linear_ne {r₀ r₁ b₀ b₁ : ℚ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    {S₀ S₁ : ℕ} (hS₀ : 0 < S₀) (hS₁ : 0 < S₁) (hnsq : ¬ (IsSquare S₀ ∧ IsSquare S₁))
    (hlt : (b₀ : ℝ) * Real.sqrt S₀ < (b₁ : ℝ) * Real.sqrt S₁) :
    (r₀ : ℝ) - (b₀ : ℝ) * Real.sqrt S₀ ≠ (r₁ : ℝ) - (b₁ : ℝ) * Real.sqrt S₁ := by
  intro heq
  let R : ℚ := r₀ - r₁
  have hR : (R : ℝ) = (b₀ : ℝ) * Real.sqrt S₀ - (b₁ : ℝ) * Real.sqrt S₁ := by
    dsimp only [R]; push_cast; linarith
  by_cases hs₀ : IsSquare S₀
  · have hns₁ : ¬ IsSquare S₁ := fun h ↦ hnsq ⟨hs₀, h⟩
    obtain ⟨t, rfl⟩ := hs₀
    have hsqrt₀ : Real.sqrt ((t * t : ℕ) : ℝ) = (t : ℝ) := by
      push_cast; rw [← sq, Real.sqrt_sq (Nat.cast_nonneg t)]
    rw [hsqrt₀] at hR
    have hb₁_ne : (b₁ : ℝ) ≠ 0 := by exact_mod_cast hb₁.ne'
    have hrat : Real.sqrt S₁ = ((((b₀ * (t : ℚ) - R) / b₁ : ℚ)) : ℝ) := by
      push_cast; field_simp [hb₁_ne]; linarith
    exact irrational_sqrt_natCast_iff.mpr hns₁ ⟨(b₀ * (t : ℚ) - R) / b₁, hrat.symm⟩
  · by_cases hs₁ : IsSquare S₁
    · obtain ⟨t, rfl⟩ := hs₁
      have hsqrt₁ : Real.sqrt ((t * t : ℕ) : ℝ) = (t : ℝ) := by
        push_cast; rw [← sq, Real.sqrt_sq (Nat.cast_nonneg t)]
      rw [hsqrt₁] at hR
      have hb₀_ne : (b₀ : ℝ) ≠ 0 := by exact_mod_cast hb₀.ne'
      have hrat : Real.sqrt S₀ = ((((R + b₁ * (t : ℚ)) / b₀ : ℚ)) : ℝ) := by
        push_cast; field_simp [hb₀_ne]; linarith
      exact irrational_sqrt_natCast_iff.mpr hs₀ ⟨(R + b₁ * (t : ℚ)) / b₀, hrat.symm⟩
    · have hS₀_nn : (0 : ℝ) ≤ S₀ := Nat.cast_nonneg S₀
      have hS₁_nn : (0 : ℝ) ≤ S₁ := Nat.cast_nonneg S₁
      have hsq : (R : ℝ) ^ 2 = (b₀ : ℝ) ^ 2 * S₀ + (b₁ : ℝ) ^ 2 * S₁ -
          2 * (b₀ : ℝ) * (b₁ : ℝ) * Real.sqrt ((S₀ * S₁ : ℕ) : ℝ) := by
        have hmul : Real.sqrt S₀ * Real.sqrt S₁ = Real.sqrt ((S₀ * S₁ : ℕ) : ℝ) := by
          rw [← Real.sqrt_mul hS₀_nn, Nat.cast_mul]
        calc (R : ℝ) ^ 2
            = ((b₀ : ℝ) * Real.sqrt S₀ - (b₁ : ℝ) * Real.sqrt S₁) ^ 2 := by rw [hR]
          _ = (b₀ : ℝ) ^ 2 * Real.sqrt S₀ ^ 2 + (b₁ : ℝ) ^ 2 * Real.sqrt S₁ ^ 2 -
                2 * (b₀ : ℝ) * (b₁ : ℝ) * (Real.sqrt S₀ * Real.sqrt S₁) := by ring
          _ = (b₀ : ℝ) ^ 2 * S₀ + (b₁ : ℝ) ^ 2 * S₁ -
                2 * (b₀ : ℝ) * (b₁ : ℝ) * Real.sqrt ((S₀ * S₁ : ℕ) : ℝ) := by
              rw [Real.sq_sqrt hS₀_nn, Real.sq_sqrt hS₁_nn, hmul]
      have hden_ne : (2 * b₀ * b₁ : ℝ) ≠ 0 := by exact_mod_cast (by positivity : 2 * b₀ * b₁ ≠ 0)
      have hprod_rat : Real.sqrt ((S₀ * S₁ : ℕ) : ℝ) =
          ((((b₀ ^ 2 * (S₀ : ℚ) + b₁ ^ 2 * (S₁ : ℚ) - R ^ 2) / (2 * b₀ * b₁) : ℚ)) : ℝ) := by
        rw [Nat.cast_mul] at hsq ⊢
        push_cast
        field_simp [hden_ne]
        linarith
      have hprod_sq : IsSquare (S₀ * S₁) := by
        by_contra hnot
        exact irrational_sqrt_natCast_iff.mpr hnot ⟨_, hprod_rat.symm⟩
      obtain ⟨m, hm⟩ := hprod_sq
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm
        have : 0 < S₀ * S₁ := Nat.mul_pos hS₀ hS₁
        omega
      have hsqrt_prod : Real.sqrt S₀ * Real.sqrt S₁ = (m : ℝ) := by
        rw [← Real.sqrt_mul hS₀_nn, ← Nat.cast_mul, hm]
        push_cast
        rw [← sq, Real.sqrt_sq (Nat.cast_nonneg m)]
      have hR_mul : (R : ℝ) * Real.sqrt S₀ = (b₀ : ℝ) * (S₀ : ℝ) - (b₁ : ℝ) * (m : ℝ) := by
        calc (R : ℝ) * Real.sqrt S₀
            = ((b₀ : ℝ) * Real.sqrt S₀ - (b₁ : ℝ) * Real.sqrt S₁) * Real.sqrt S₀ := by rw [hR]
          _ = (b₀ : ℝ) * (Real.sqrt S₀ * Real.sqrt S₀) -
                (b₁ : ℝ) * (Real.sqrt S₀ * Real.sqrt S₁) := by ring
          _ = (b₀ : ℝ) * (S₀ : ℝ) - (b₁ : ℝ) * (m : ℝ) := by
                rw [Real.mul_self_sqrt hS₀_nn, hsqrt_prod]
      by_cases hR0 : R = 0
      · rw [hR0, Rat.cast_zero] at hR
        linarith
      · have hR_ne : (R : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hR0
        have hrat₀ : Real.sqrt S₀ = ((((b₀ * (S₀ : ℚ) - b₁ * (m : ℚ)) / R : ℚ)) : ℝ) := by
          push_cast; field_simp [hR_ne]; linarith
        exact irrational_sqrt_natCast_iff.mpr hs₀ ⟨(b₀ * (S₀ : ℚ) - b₁ * (m : ℚ)) / R, hrat₀.symm⟩

private lemma v1Rat_irr_parts_of_inV1 {n k : ℕ} (hin : inV1Locus n k) :
    ∃ r b : ℚ, 0 < b ∧ 0 < v1DiscNat n k ∧
      v1RatXY (2 * (k : ℝ) + 1) ((n : ℝ) - 2 * (k : ℝ) - 1) = (r : ℝ) ∧
      v1IrrXY (2 * (k : ℝ) + 1) ((n : ℝ) - 2 * (k : ℝ) - 1) = (b : ℝ) ∧
      2 * ((2 * (k : ℝ) + 1) ^ 2 - 2 * ((n : ℝ) - 2 * (k : ℝ) - 1) ^ 2 + 9) =
        ((v1DiscNat n k : ℕ) : ℝ) := by
  obtain ⟨hk1, hkN, _, hsq⟩ := hin
  have h2k : 2 * k + 1 ≤ n := by omega
  let X : ℤ := 2 * (k : ℤ) + 1
  let Y : ℤ := (n : ℤ) - 2 * (k : ℤ) - 1
  have hX3 : 3 ≤ X := by dsimp only [X]; omega
  have hY1 : 1 ≤ Y := by dsimp only [Y]; omega
  have hXY_sq : 2 * Y ^ 2 < X ^ 2 := by
    have h1' : (2 * ((n - 2 * k - 1 : ℕ) : ℤ) ^ 2) < ((2 * k + 1 : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast hsq
    have hY_nat : ((n - 2 * k - 1 : ℕ) : ℤ) = Y := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hX_nat : ((2 * k + 1 : ℕ) : ℤ) = X := by push_cast; ring
    rw [hY_nat, hX_nat] at h1'; exact h1'
  let d : ℚ := (X : ℚ) ^ 2 * (Y : ℚ) ^ 2 - 2 * (X : ℚ) ^ 2 + (Y : ℚ) ^ 2
  have hd_ne : d ≠ 0 := by
    dsimp only [d]
    have hXr : (3 : ℚ) ≤ X := by exact_mod_cast hX3
    have hYr : (1 : ℚ) ≤ Y := by exact_mod_cast hY1
    rcases (by omega : Y = 1 ∨ 2 ≤ Y) with hYeq1 | hY2
    · rw [hYeq1]; norm_num; nlinarith
    · have hY2q : (2 : ℚ) ≤ Y := by exact_mod_cast hY2
      have h1' : 0 < (Y : ℚ) ^ 2 - 2 := by nlinarith
      have h2' : 0 < (X : ℚ) ^ 2 := by positivity
      have h3' : 0 < (X : ℚ) ^ 2 * ((Y : ℚ) ^ 2 - 2) + (Y : ℚ) ^ 2 := by positivity
      linarith
  let r : ℚ := ((X : ℚ) ^ 4 * (Y : ℚ) ^ 2 + 2 * (X : ℚ) ^ 4 + 4 * (X : ℚ) ^ 2 * (Y : ℚ) ^ 4 -
      20 * (X : ℚ) ^ 2 * (Y : ℚ) ^ 2 + 54 * (X : ℚ) ^ 2 - 4 * (Y : ℚ) ^ 4 +
      27 * (Y : ℚ) ^ 2) / (96 * d ^ 2)
  let b : ℚ := (X : ℚ) * (Y : ℚ) * ((X : ℚ) ^ 2 - 2 * (Y : ℚ) ^ 2 + 9) / (48 * d ^ 2)
  have hb_pos : 0 < b := by
    dsimp only [b]
    have hQ : 0 < (X : ℚ) ^ 2 - 2 * (Y : ℚ) ^ 2 + 9 := by exact_mod_cast (by nlinarith)
    have hXp : (0 : ℚ) < X := by exact_mod_cast (by omega : 0 < X)
    have hYp : (0 : ℚ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd_ne
    positivity
  have hS_pos : 0 < v1DiscNat n k := by
    rw [v1DiscNat]; omega
  have hS_eq : 2 * ((2 * (k : ℝ) + 1) ^ 2 - 2 * ((n : ℝ) - 2 * (k : ℝ) - 1) ^ 2 + 9) =
      ((v1DiscNat n k : ℕ) : ℝ) := by
    rw [v1DiscNat]
    have hsub : 2 * (n - 2 * k - 1) ^ 2 ≤ (2 * k + 1) ^ 2 + 9 := by omega
    rw [Nat.cast_mul, Nat.cast_sub hsub]
    have hY_nat : ((n - 2 * k - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    push_cast
    rw [hY_nat]
    ring
  have hX_r : 2 * (k : ℝ) + 1 = (X : ℝ) := by dsimp only [X]; push_cast; ring
  have hY_r : (n : ℝ) - 2 * (k : ℝ) - 1 = (Y : ℝ) := by dsimp only [Y]; push_cast; ring
  refine ⟨r, b, hb_pos, hS_pos, ?_, ?_, hS_eq⟩
  · rw [v1RatXY_eq, hX_r, hY_r]; dsimp only [r, d]; push_cast; rfl
  · rw [v1IrrXY_eq, hX_r, hY_r]; dsimp only [b, d]; push_cast; rfl

/-- If `k` and `k + 1` both lie in `inV1Locus n` and the two adjacent discriminants
`v1DiscNat n k`, `v1DiscNat n (k + 1)` are not both squares, then
`v1Cost n k ≠ v1Cost n (k + 1)`. -/
theorem v1Cost_adj_ne_of_not_both_sq {n k : ℕ} (h1 : inV1Locus n k) (h2 : inV1Locus n (k + 1))
    (hnsq : ¬ (IsSquare (v1DiscNat n k) ∧ IsSquare (v1DiscNat n (k + 1)))) :
    v1Cost n k ≠ v1Cost n (k + 1) := by
  obtain ⟨r₀, b₀, hb₀, hS₀, hr₀, hbq₀, hSeq₀⟩ := v1Rat_irr_parts_of_inV1 h1
  obtain ⟨r₁, b₁, hb₁, hS₁, hr₁, hbq₁, hSeq₁⟩ := v1Rat_irr_parts_of_inV1 h2
  have hlt := v1Irr_sqrt_strict_inc_adj h1 h2
  have hlt' : (b₀ : ℝ) * Real.sqrt (v1DiscNat n k) <
      (b₁ : ℝ) * Real.sqrt (v1DiscNat n (k + 1)) := by
    rw [← hbq₀, ← hbq₁, ← hSeq₀, ← hSeq₁]
    exact hlt
  have hne := two_irrational_linear_ne (r₀ := r₀) (r₁ := r₁) hb₀ hb₁ hS₀ hS₁ hnsq hlt'
  have hc0 : v1Cost n k = (r₀ : ℝ) - (b₀ : ℝ) * Real.sqrt (v1DiscNat n k) := by
    rw [v1Cost_eq]; dsimp only; rw [hr₀, hbq₀, hSeq₀]
  have hc1 : v1Cost n (k + 1) = (r₁ : ℝ) - (b₁ : ℝ) * Real.sqrt (v1DiscNat n (k + 1)) := by
    rw [v1Cost_eq]; dsimp only; rw [hr₁, hbq₁, hSeq₁]
  rw [hc0, hc1]
  exact hne

private lemma int_sq_emod3 (x : ℤ) : (x ^ 2) % 3 = ((x % 3) ^ 2) % 3 := by
  rw [sq, sq, Int.mul_emod]

private lemma mod_three_both_sq_check :
    ∀ x y u v : Fin 3,
      (2 * (x.1 ^ 2 + y.1 ^ 2)) % 3 = (u.1 * u.1) % 3 →
      (2 * ((x.1 + 2) ^ 2 + (y.1 + 1) ^ 2)) % 3 = (v.1 * v.1) % 3 →
      (x.1 + y.1) % 3 = 0 := by
  decide

/-- If `¬ 3 ∣ n` and `k, k + 1 ∈ inV1Locus n`, then `v1DiscNat n k` and `v1DiscNat n (k + 1)`
cannot both be perfect squares. -/
theorem not_both_sq_of_not_dvd_three {n k : ℕ} (h1 : inV1Locus n k) (h2 : inV1Locus n (k + 1))
    (hndvd : ¬ 3 ∣ n) :
    ¬ (IsSquare (v1DiscNat n k) ∧ IsSquare (v1DiscNat n (k + 1))) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hk1 : 1 ≤ k := h1.1
  have h2k3 : 2 * k + 3 ≤ n := by have := h2.2.1; omega
  have hsub0 : 2 * (n - 2 * k - 1) ^ 2 ≤ (2 * k + 1) ^ 2 + 9 := by
    have := h1.2.2.2; omega
  have hsub1 : 2 * (n - 2 * (k + 1) - 1) ^ 2 ≤ (2 * (k + 1) + 1) ^ 2 + 9 := by
    have := h2.2.2.2; omega
  have ha_z : (a : ℤ) * (a : ℤ) =
      2 * ((2 * (k : ℤ) + 1) ^ 2 - 2 * ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2 + 9) := by
    have ha_nat : v1DiscNat n k = a * a := ha
    rw [v1DiscNat] at ha_nat
    have ha_eq : ((2 * ((2 * k + 1) ^ 2 + 9 - 2 * (n - 2 * k - 1) ^ 2) : ℕ) : ℤ) =
        (a : ℤ) * (a : ℤ) := by exact_mod_cast ha_nat
    rw [Nat.cast_mul, Nat.cast_sub hsub0] at ha_eq
    have hY_nat : ((n - 2 * k - 1 : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at ha_eq
    rw [hY_nat] at ha_eq
    linarith
  have hb_z : (b : ℤ) * (b : ℤ) =
      2 * ((2 * (k : ℤ) + 1 + 2) ^ 2 - 2 * ((n : ℤ) - 2 * (k : ℤ) - 1 - 2) ^ 2 + 9) := by
    have hb_nat : v1DiscNat n (k + 1) = b * b := hb
    rw [v1DiscNat] at hb_nat
    have hb_eq : ((2 * ((2 * (k + 1) + 1) ^ 2 + 9 - 2 * (n - 2 * (k + 1) - 1) ^ 2) : ℕ) : ℤ) =
        (b : ℤ) * (b : ℤ) := by exact_mod_cast hb_nat
    rw [Nat.cast_mul, Nat.cast_sub hsub1] at hb_eq
    have hY_nat : ((n - 2 * (k + 1) - 1 : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ) - 1 - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at hb_eq
    rw [hY_nat] at hb_eq
    linarith
  let X := (2 * k + 1) % 3
  let Y := (n - 2 * k - 1) % 3
  let U := a % 3
  let V := b % 3
  have ha_mod : (2 * (X ^ 2 + Y ^ 2)) % 3 = (U * U) % 3 := by
    have hm := congrArg (· % 3) ha_z
    have hmod_nat : (2 * (X ^ 2 + Y ^ 2) : ℤ) % 3 = ((U * U : ℕ) : ℤ) % 3 := by
      dsimp only [X, Y, U]
      push_cast
      have hY_cast : (((n - 2 * k - 1 : ℕ) : ℤ)) = (n : ℤ) - 2 * (k : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hY_cast]
      have hsub_mod : ((2 * (k : ℤ) + 1) ^ 2 - 2 * ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2 + 9) % 3 =
          ((2 * (k : ℤ) + 1) ^ 2 + ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2) % 3 := by
        have hid : (2 * (k : ℤ) + 1) ^ 2 - 2 * ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2 + 9 =
            ((2 * (k : ℤ) + 1) ^ 2 + ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2) +
              3 * (3 - ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2) := by ring
        rw [hid, Int.add_mul_emod_self_left]
      have h2m : (2 * ((2 * (k : ℤ) + 1) ^ 2 - 2 * ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2 + 9)) % 3 =
          (2 * ((2 * (k : ℤ) + 1) ^ 2 + ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2)) % 3 := by
        rw [Int.mul_emod, hsub_mod, ← Int.mul_emod]
      have hl : (2 * ((2 * (k : ℤ) + 1) ^ 2 + ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2)) % 3 =
          (2 * (((2 * (k : ℤ) + 1) % 3) ^ 2 + (((n : ℤ) - 2 * (k : ℤ) - 1) % 3) ^ 2)) % 3 := by
        rw [Int.mul_emod, Int.add_emod ((2 * (k : ℤ) + 1) ^ 2), int_sq_emod3,
          int_sq_emod3 ((n : ℤ) - 2 * (k : ℤ) - 1), ← Int.add_emod, ← Int.mul_emod]
      rw [← hl, ← h2m, ← hm, Int.mul_emod]
    exact_mod_cast hmod_nat
  have hb_mod : (2 * ((X + 2) ^ 2 + (Y + 1) ^ 2)) % 3 = (V * V) % 3 := by
    have hm := congrArg (· % 3) hb_z
    have hmod_nat : (2 * ((X + 2) ^ 2 + (Y + 1) ^ 2) : ℤ) % 3 = ((V * V : ℕ) : ℤ) % 3 := by
      dsimp only [X, Y, V]
      push_cast
      have hY_cast : (((n - 2 * k - 1 : ℕ) : ℤ)) = (n : ℤ) - 2 * (k : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hY_cast]
      have hsub_mod : ((2 * (k : ℤ) + 1 + 2) ^ 2 -
            2 * ((n : ℤ) - 2 * (k : ℤ) - 1 - 2) ^ 2 + 9) % 3 =
          ((2 * (k : ℤ) + 1 + 2) ^ 2 + ((n : ℤ) - 2 * (k : ℤ) - 1 + 1) ^ 2) % 3 := by
        have hid : (2 * (k : ℤ) + 1 + 2) ^ 2 - 2 * ((n : ℤ) - 2 * (k : ℤ) - 1 - 2) ^ 2 + 9 =
            ((2 * (k : ℤ) + 1 + 2) ^ 2 + ((n : ℤ) - 2 * (k : ℤ) - 1 + 1) ^ 2) +
              3 * (3 - ((n : ℤ) - 2 * (k : ℤ) - 1 - 2) ^ 2 -
                2 * ((n : ℤ) - 2 * (k : ℤ) - 1) + 1) := by ring
        rw [hid, Int.add_mul_emod_self_left]
      have h2m : (2 * ((2 * (k : ℤ) + 1 + 2) ^ 2 -
            2 * ((n : ℤ) - 2 * (k : ℤ) - 1 - 2) ^ 2 + 9)) % 3 =
          (2 * ((2 * (k : ℤ) + 1 + 2) ^ 2 + ((n : ℤ) - 2 * (k : ℤ) - 1 + 1) ^ 2)) % 3 := by
        rw [Int.mul_emod, hsub_mod, ← Int.mul_emod]
      have hl : (2 * ((2 * (k : ℤ) + 1 + 2) ^ 2 + ((n : ℤ) - 2 * (k : ℤ) - 1 + 1) ^ 2)) % 3 =
          (2 * (((2 * (k : ℤ) + 1) % 3 + 2) ^ 2 +
            (((n : ℤ) - 2 * (k : ℤ) - 1) % 3 + 1) ^ 2)) % 3 := by
        rw [Int.mul_emod, Int.add_emod ((2 * (k : ℤ) + 1 + 2) ^ 2),
          int_sq_emod3 (2 * (k : ℤ) + 1 + 2),
          int_sq_emod3 ((n : ℤ) - 2 * (k : ℤ) - 1 + 1),
          Int.add_emod (2 * (k : ℤ) + 1) 2, Int.add_emod ((n : ℤ) - 2 * (k : ℤ) - 1) 1,
          ← int_sq_emod3, ← int_sq_emod3, ← Int.add_emod, ← Int.mul_emod,
          show (2 : ℤ) % 3 = 2 by decide, show (1 : ℤ) % 3 = 1 by decide]
      rw [← hl, ← h2m, ← hm, Int.mul_emod]
    exact_mod_cast hmod_nat
  have hsum := mod_three_both_sq_check ⟨X, Nat.mod_lt _ (by norm_num)⟩
    ⟨Y, Nat.mod_lt _ (by norm_num)⟩ ⟨U, Nat.mod_lt _ (by norm_num)⟩
    ⟨V, Nat.mod_lt _ (by norm_num)⟩ ha_mod hb_mod
  dsimp only [X, Y] at hsum
  exact hndvd (by omega)

private def mDisc (n k : ℕ) : ℕ :=
  2 * k ^ 2 + 2 * k + 5 - (n - 2 * k - 1) ^ 2

private lemma v1DiscNat_eq_four_mul_mDisc {n k : ℕ} (hin : inV1Locus n k) :
    v1DiscNat n k = 4 * mDisc n k ∧ 5 ≤ mDisc n k ∧
      (n - 2 * k - 1) ^ 2 ≤ 2 * k ^ 2 + 2 * k ∧
      (mDisc n k : ℤ) =
        2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) + 5 - ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2 := by
  obtain ⟨_, hkN, _, hsq⟩ := hin
  have h2k : 2 * k + 1 ≤ n := by omega
  have hle1 : 2 * (n - 2 * k - 1) ^ 2 ≤ 4 * k ^ 2 + 4 * k := by
    have : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
    omega
  have hle : (n - 2 * k - 1) ^ 2 ≤ 2 * k ^ 2 + 2 * k := by omega
  have h4 : v1DiscNat n k = 4 * mDisc n k := by
    rw [v1DiscNat, mDisc]
    have h1 : (2 * k + 1) ^ 2 + 9 = 2 * (2 * k ^ 2 + 2 * k + 5) := by ring
    omega
  have h5 : 5 ≤ mDisc n k := by rw [mDisc]; omega
  have hz : (mDisc n k : ℤ) =
      2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) + 5 - ((n : ℤ) - 2 * (k : ℤ) - 1) ^ 2 := by
    rw [mDisc, Nat.cast_sub (by omega)]
    have hY : ((n - 2 * k - 1 : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    push_cast
    rw [hY]
  exact ⟨h4, h5, hle, hz⟩

private lemma isSquare_of_four_mul {m : ℕ} (h : IsSquare (4 * m)) : IsSquare m := by
  obtain ⟨r, hr⟩ := h
  set q := r / 2
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
  · have hr_eq : r = 2 * q := by omega
    have hmul : r * r = 4 * (q * q) := by rw [hr_eq]; ring
    exact ⟨q, by omega⟩
  · exfalso
    have hr_eq : r = 2 * q + 1 := by omega
    have hmul : r * r = 4 * (q * q + q) + 1 := by rw [hr_eq]; ring
    omega

private lemma mDisc_diff_int {n k : ℕ} (h0 : inV1Locus n k) (h1 : inV1Locus n (k + 1)) :
    (mDisc n (k + 1) : ℤ) - (mDisc n k : ℤ) = 4 * ((n : ℤ) - (k : ℤ) - 1) := by
  rw [(v1DiscNat_eq_four_mul_mDisc h0).2.2.2, (v1DiscNat_eq_four_mul_mDisc h1).2.2.2]
  push_cast
  ring

private lemma harmonic_tail_le_aux (d : ℕ) :
    ∑ k ∈ Finset.Icc 201 (200 + d), (1 : ℚ) / (k : ℚ) ^ 2 ≤
      1 / 200 - 1 / ((200 + d : ℕ) : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 200 + (d + 1) = (200 + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    have h1 : (0 : ℚ) < 200 + (d : ℚ) := by positivity
    have h2 : (0 : ℚ) < 200 + (d : ℚ) + 1 := by positivity
    have hstep : 1 / ((200 + d + 1 : ℕ) : ℚ) ^ 2 ≤
        1 / ((200 + d : ℕ) : ℚ) - 1 / ((200 + d + 1 : ℕ) : ℚ) := by
      push_cast
      rw [show 1 / (200 + (d : ℚ)) - 1 / (200 + (d : ℚ) + 1) =
          1 / ((200 + (d : ℚ)) * (200 + (d : ℚ) + 1)) by field_simp [h1.ne', h2.ne']; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    push_cast at ih hstep ⊢
    linarith

private lemma harmonicSqSumQ_large_ub_inv {N : ℕ} (hN : 200 ≤ N) :
    0 < harmonicSqSumQ N ∧
      harmonicSqSumQ N ≤ (164495 : ℚ) / 100000 - 1 / (N : ℚ) := by
  have hu : Finset.Icc 1 200 ∪ Finset.Icc 201 N = Finset.Icc 1 N := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.Icc 1 200) (Finset.Icc 201 N) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsplit : harmonicSqSumQ N =
      harmonicSqSumQ 200 + ∑ k ∈ Finset.Icc 201 N, (1 : ℚ) / (k : ℚ) ^ 2 := by
    rw [harmonicSqSumQ_def, harmonicSqSumQ_def, ← hu, Finset.sum_union hd]
  have htail_nn : 0 ≤ ∑ k ∈ Finset.Icc 201 N, (1 : ℚ) / (k : ℚ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have htail_ub : ∑ k ∈ Finset.Icc 201 N, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / 200 - 1 / (N : ℚ) := by
    have hN_eq : 200 + (N - 200) = N := by omega
    simpa [hN_eq] using harmonic_tail_le_aux (N - 200)
  have h200 := harmonicSqSumQ_200_bounds
  rw [hsplit]
  exact ⟨by linarith [h200.1, htail_nn], by linarith [h200.2, htail_ub]⟩

private lemma mDisc_lower_Q1 {n k : ℕ} (hn : 400 ≤ n) (hak : aSeq n ≤ k) (h3k : 3 * k ≤ n)
    (hin : inV1Locus n k) :
    ((n : ℤ) - (k : ℤ) - 17) ^ 2 < 16 * (mDisc n k : ℤ) := by
  let N := n / 2
  have hN : 200 ≤ N := by omega
  have hn_le : n ≤ 2 * N + 1 := by omega
  have h2N_le : 2 * N ≤ n := by omega
  obtain ⟨hH_pos, hH_ub⟩ := harmonicSqSumQ_large_ub_inv hN
  have ha_eq : aSeq n = Nat.floor ((N : ℚ) / harmonicSqSumQ N) := by
    rw [aSeq_def, ite_eq_right_iff.mpr (by omega)]
  have hlt_fl : (N : ℚ) / harmonicSqSumQ N < (aSeq n : ℚ) + 1 := by
    rw [ha_eq]; exact Nat.lt_floor_add_one _
  have hak_q : (aSeq n : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hak
  have hlt_mul : (N : ℚ) < ((k : ℚ) + 1) * harmonicSqSumQ N :=
    (div_lt_iff₀ hH_pos).mp (lt_of_lt_of_le hlt_fl (by linarith only [hak_q]))
  have hN_q : (200 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  let D : ℚ := 164495 * (N : ℚ) - 100000
  have hD_pos : 0 < D := by dsimp only [D]; linarith only [hN_q]
  have hH_le_D : harmonicSqSumQ N ≤ D / (100000 * (N : ℚ)) := by
    have hN_ne : (N : ℚ) ≠ 0 := by linarith only [hN_q]
    have hid : D / (100000 * (N : ℚ)) = (164495 : ℚ) / 100000 - 1 / (N : ℚ) := by
      dsimp only [D]; field_simp [hN_ne]
    linarith only [hH_ub, hid]
  have hk_nn : (0 : ℚ) ≤ (k : ℚ) + 1 := by positivity
  have h1 : (N : ℚ) < ((k : ℚ) + 1) * (D / (100000 * (N : ℚ))) :=
    lt_of_lt_of_le hlt_mul (mul_le_mul_of_nonneg_left hH_le_D hk_nn)
  rw [mul_div_assoc', lt_div_iff₀ (by positivity : (0 : ℚ) < 100000 * (N : ℚ))] at h1
  have hND : 100000 * (N : ℚ) ^ 2 < ((k : ℚ) + 1) * D := by
    have hsq : (N : ℚ) * (100000 * (N : ℚ)) = 100000 * (N : ℚ) ^ 2 := by ring
    linarith only [h1, hsq]
  let y0 : ℚ := (100000 * (N : ℚ) ^ 2 - D) / D
  have hy0_lt : y0 < (k : ℚ) := by
    dsimp only [y0]
    rw [div_lt_iff₀ hD_pos]
    linarith only [hND]
  let q1 : ℚ → ℚ → ℚ := fun x y ↦
    -33 * y ^ 2 + 66 * x * y - 66 * y - 17 * x ^ 2 + 66 * x - 225
  have hq1_y0 : 0 < q1 (2 * (N : ℚ) + 1) y0 := by
    let u : ℚ := (N : ℚ) - 200
    have hu : 0 ≤ u := by dsimp only [u]; linarith only [hN_q]
    have hid : D ^ 2 * q1 (2 * (N : ℚ) + 1) y0 =
        1348858300 * u ^ 4 + 1241900498300 * u ^ 3 + 416656190529775 * u ^ 2 +
          60804077906910000 * u + 3271596576591000000 := by
      have hNu : (N : ℚ) = 200 + u := by dsimp only [u]; ring
      dsimp only [q1, y0, D]
      rw [hNu]
      have hD_ne : 164495 * (200 + u) - 100000 ≠ 0 := by linarith only [hu]
      field_simp [hD_ne]
      ring
    have hrhs : 0 < 1348858300 * u ^ 4 + 1241900498300 * u ^ 3 +
        416656190529775 * u ^ 2 + 60804077906910000 * u + 3271596576591000000 := by
      positivity
    have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD_pos
    exact (mul_pos_iff_of_pos_left hD2).mp (hid ▸ hrhs)
  have h3k_q : 3 * (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast h3k
  have hn_le_q : (n : ℚ) ≤ 2 * (N : ℚ) + 1 := by exact_mod_cast hn_le
  have hq1_k_top : 0 < q1 (2 * (N : ℚ) + 1) (k : ℚ) := by
    have hdiff : q1 (2 * (N : ℚ) + 1) (k : ℚ) - q1 (2 * (N : ℚ) + 1) y0 =
        ((k : ℚ) - y0) * (66 * (2 * (N : ℚ) + 1) - 33 * (k : ℚ) - 33 * y0 - 66) := by
      dsimp only [q1]; ring
    have hfac1 : 0 < (k : ℚ) - y0 := by linarith only [hy0_lt]
    have hfac2 : 0 < 66 * (2 * (N : ℚ) + 1) - 33 * (k : ℚ) - 33 * y0 - 66 := by
      linarith only [hy0_lt, h3k_q, hn_le_q, hN_q]
    have hmul : 0 < ((k : ℚ) - y0) *
        (66 * (2 * (N : ℚ) + 1) - 33 * (k : ℚ) - 33 * y0 - 66) := mul_pos hfac1 hfac2
    linarith only [hdiff, hq1_y0, hmul]
  have hq1_n : 0 < q1 (n : ℚ) (k : ℚ) := by
    rcases (by omega : n = 2 * N ∨ n = 2 * N + 1) with hn_even | hn_odd
    · have hn_q : (n : ℚ) = 2 * (N : ℚ) := by exact_mod_cast hn_even
      have hdiff : q1 (n : ℚ) (k : ℚ) - q1 (2 * (N : ℚ) + 1) (k : ℚ) =
          68 * (N : ℚ) - 66 * (k : ℚ) - 49 := by
        rw [hn_q]; dsimp only [q1]; ring
      linarith only [hdiff, hq1_k_top, h3k_q, hn_q, hN_q]
    · have hn_q : (n : ℚ) = 2 * (N : ℚ) + 1 := by exact_mod_cast hn_odd
      rwa [hn_q]
  have hm_z := (v1DiscNat_eq_four_mul_mDisc hin).2.2.2
  have hm_q : (mDisc n k : ℚ) =
      2 * (k : ℚ) ^ 2 + 2 * (k : ℚ) + 5 - ((n : ℚ) - 2 * (k : ℚ) - 1) ^ 2 := by
    exact_mod_cast hm_z
  have hq1_eq : q1 (n : ℚ) (k : ℚ) =
      (((16 * (mDisc n k : ℤ) - ((n : ℤ) - (k : ℤ) - 17) ^ 2 : ℤ)) : ℚ) := by
    push_cast
    rw [hm_q]
    dsimp only [q1]
    ring
  rw [hq1_eq] at hq1_n
  have hz_pos : 0 < 16 * (mDisc n k : ℤ) - ((n : ℤ) - (k : ℤ) - 17) ^ 2 := by
    exact_mod_cast hq1_n
  linarith only [hz_pos]

private lemma mDisc_upper_Q2 {n k : ℕ} (hn : 400 ≤ n) (hk : 26 * k < 8 * n + 13)
    (hin1 : inV1Locus n (k + 1)) :
    9 * (mDisc n (k + 1) : ℤ) < ((n : ℤ) - (k : ℤ) + 8) ^ 2 := by
  have hk_le : 26 * (k : ℤ) ≤ 8 * (n : ℤ) + 12 := by omega
  have hn_ge : (400 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  let s26 : ℤ := 8 * (n : ℤ) + 12 - 26 * (k : ℤ)
  let t : ℤ := (n : ℤ) - 400
  have hs : 0 ≤ s26 := by dsimp only [s26]; linarith only [hk_le]
  have ht : 0 ≤ t := by dsimp only [t]; linarith only [hn_ge]
  have hm1 := (v1DiscNat_eq_four_mul_mDisc hin1).2.2.2
  push_cast at hm1
  have hid : 676 * (((n : ℤ) - (k : ℤ) + 8) ^ 2 - 9 * (mDisc n (k + 1) : ℤ)) =
      19 * s26 ^ 2 + 684 * s26 * t + 272156 * s26 + 72 * t ^ 2 + 31608 * t + 1181056 := by
    rw [hm1]
    dsimp only [s26, t]
    ring
  have hrhs : 0 < 19 * s26 ^ 2 + 684 * s26 * t + 272156 * s26 +
      72 * t ^ 2 + 31608 * t + 1181056 := by
    positivity
  linarith only [hid, hrhs]

/-- For every `400 ≤ n` with `kStar n + 1 ∈ inV1Locus n`, the adjacent discriminants
`v1DiscNat n (kStar n)` and `v1DiscNat n (kStar n + 1)` cannot both be perfect squares. -/
theorem not_both_sq_of_large {n : ℕ} (hn : 400 ≤ n) (hin1 : inV1Locus n (kStar n + 1)) :
    ¬ (IsSquare (v1DiscNat n (kStar n)) ∧ IsSquare (v1DiscNat n (kStar n + 1))) := by
  rintro ⟨hsq0, hsq1⟩
  set k := kStar n
  have hkS := kStar_spec (by omega : 5 ≤ n)
  have hin0 : inV1Locus n k := hkS.2.2.1
  have h3k : 3 * k ≤ n := by have := hkS.2.1; omega
  have hak : aSeq n ≤ k := (aSeq_le_kStar_large hn).2
  have hkub : 26 * k < 8 * n + 13 := kStar_upper_large hn
  have hQ1 : ((n : ℤ) - (k : ℤ) - 17) ^ 2 < 16 * (mDisc n k : ℤ) :=
    mDisc_lower_Q1 hn hak h3k hin0
  have hQ2 : 9 * (mDisc n (k + 1) : ℤ) < ((n : ℤ) - (k : ℤ) + 8) ^ 2 :=
    mDisc_upper_Q2 hn hkub hin1
  rw [(v1DiscNat_eq_four_mul_mDisc hin0).1] at hsq0
  rw [(v1DiscNat_eq_four_mul_mDisc hin1).1] at hsq1
  obtain ⟨a, ha⟩ := isSquare_of_four_mul hsq0
  obtain ⟨b, hb⟩ := isSquare_of_four_mul hsq1
  have ha_z : (mDisc n k : ℤ) = (a : ℤ) ^ 2 := by
    exact_mod_cast (show mDisc n k = a ^ 2 by rw [sq, ha])
  have hb_z : (mDisc n (k + 1) : ℤ) = (b : ℤ) ^ 2 := by
    exact_mod_cast (show mDisc n (k + 1) = b ^ 2 by rw [sq, hb])
  have hdiff : (b : ℤ) ^ 2 - (a : ℤ) ^ 2 = 4 * ((n : ℤ) - (k : ℤ) - 1) := by
    have hm := mDisc_diff_int hin0 hin1
    linarith only [hm, ha_z, hb_z]
  have hnk : 0 < (n : ℤ) - (k : ℤ) - 1 := by omega
  have hab_lt : a < b := by
    by_contra hle
    have hba : b ≤ a := not_lt.mp hle
    have hsq_le : (b : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hba 2
    linarith only [hdiff, hnk, hsq_le]
  set d := b - a
  have hb_eq : (b : ℤ) = (a : ℤ) + (d : ℤ) := by omega
  have hprod : (d : ℤ) * (2 * (a : ℤ) + (d : ℤ)) = 4 * ((n : ℤ) - (k : ℤ) - 1) := by
    have hfac : (b : ℤ) ^ 2 - (a : ℤ) ^ 2 = (d : ℤ) * (2 * (a : ℤ) + (d : ℤ)) := by
      rw [hb_eq]; ring
    linarith only [hdiff, hfac]
  have hd_even : d % 2 = 0 := by
    by_contra hne
    have hodd : d % 2 = 1 := by omega
    set qd := d / 2
    have hdeq : (d : ℤ) = 2 * (qd : ℤ) + 1 := by omega
    have heq : (d : ℤ) * (2 * (a : ℤ) + (d : ℤ)) =
        2 * (2 * (qd : ℤ) ^ 2 + 2 * (qd : ℤ) * ((a : ℤ) + 1) + (a : ℤ)) + 1 := by
      rw [hdeq]; ring
    have hcongr : 2 * (2 * (qd : ℤ) ^ 2 + 2 * (qd : ℤ) * ((a : ℤ) + 1) + (a : ℤ)) + 1 =
        4 * ((n : ℤ) - (k : ℤ) - 1) := by
      linarith only [heq, hprod]
    omega
  have hnk8 : 0 ≤ (n : ℤ) - (k : ℤ) + 8 := by omega
  have hnk7 : 7 ≤ (n : ℤ) - (k : ℤ) := by omega
  rcases (by omega : 8 ≤ d ∨ d = 2 ∨ d = 4 ∨ d = 6) with hd8 | hd2 | hd4 | hd6
  · have hd_z : (8 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd8
    have hda : 2 * (a : ℤ) + 8 ≤ 2 * (a : ℤ) + (d : ℤ) := by omega
    have ha0 : (0 : ℤ) ≤ 2 * (a : ℤ) + 8 := by omega
    have h8_le : 8 * (2 * (a : ℤ) + 8) ≤ (d : ℤ) * (2 * (a : ℤ) + (d : ℤ)) := by gcongr
    have ha_bd : 4 * (a : ℤ) ≤ (n : ℤ) - (k : ℤ) - 17 := by linarith only [h8_le, hprod]
    have ha4 : (0 : ℤ) ≤ 4 * (a : ℤ) := by omega
    have hsq_le : 16 * (a : ℤ) ^ 2 ≤ ((n : ℤ) - (k : ℤ) - 17) ^ 2 := by
      nlinarith only [ha4, ha_bd]
    rw [← ha_z] at hsq_le
    linarith only [hsq_le, hQ1]
  · have hdz : (d : ℤ) = 2 := by exact_mod_cast hd2
    rw [hdz] at hprod hb_eq
    have h3b : (n : ℤ) - (k : ℤ) + 8 ≤ 3 * (b : ℤ) := by
      linarith only [hprod, hb_eq, hnk7]
    have hsq_le : ((n : ℤ) - (k : ℤ) + 8) ^ 2 ≤ 9 * (b : ℤ) ^ 2 := by
      nlinarith only [hnk8, h3b]
    rw [← hb_z] at hsq_le
    linarith only [hsq_le, hQ2]
  · have hdz : (d : ℤ) = 4 := by exact_mod_cast hd4
    rw [hdz] at hprod hb_eq
    have h3b : (n : ℤ) - (k : ℤ) + 8 ≤ 3 * (b : ℤ) := by
      linarith only [hprod, hb_eq, hnk7]
    have hsq_le : ((n : ℤ) - (k : ℤ) + 8) ^ 2 ≤ 9 * (b : ℤ) ^ 2 := by
      nlinarith only [hnk8, h3b]
    rw [← hb_z] at hsq_le
    linarith only [hsq_le, hQ2]
  · have hdz : (d : ℤ) = 6 := by exact_mod_cast hd6
    rw [hdz] at hprod hb_eq
    have h3b : (n : ℤ) - (k : ℤ) + 8 ≤ 3 * (b : ℤ) := by linarith only [hprod, hb_eq]
    have hsq_le : ((n : ℤ) - (k : ℤ) + 8) ^ 2 ≤ 9 * (b : ℤ) ^ 2 := by
      nlinarith only [hnk8, h3b]
    rw [← hb_z] at hsq_le
    linarith only [hsq_le, hQ2]

/-! ### General Section 4 (`n ≥ 5`) Exactness Theorems -/

/-- For every `n ≥ 5` and every optimal symmetric `n`-means `α`, the distortion error of `α`
equals `algoCost n (algoRun n)`. -/
theorem optimalSymmetric_distortion_eq_algoCost {n : ℕ} (hn : 5 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α) :
    (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) =
      algoCost n (algoRun n) := by
  have hk_bounds := algoRun_local_min (by omega : 4 ≤ n)
  have hk1 : 1 ≤ algoRun n := hk_bounds.1
  have hkN : algoRun n < n / 2 := hk_bounds.2.1
  rcases Nat.even_or_odd n with ⟨N, rfl⟩ | ⟨N, rfl⟩
  · have hN2 : 2 ≤ N := by omega
    have h2N : N + N = 2 * N := by omega
    rw [h2N] at hn hopt hk1 hkN ⊢
    obtain ⟨hsk, hsm, hkm, -, hFEven⟩ := isSymmSplitEven_and_centroidal_of_optimal hN2 hopt
    have hcost := distortionError_optimalSymmetric_even_eq hN2 hopt
    have hle0 := two_mul_minPartitionCost_le_FEven (N := N) hk1
      (by omega : 1 ≤ N - algoRun (2 * N)) (by omega)
    set k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    set m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    have hm_eq : m = 2 * N / 2 - k := by omega
    have hrun_m : 2 * N / 2 - algoRun (2 * N) = N - algoRun (2 * N) := by omega
    have h1 : algoCost (2 * N) (algoRun (2 * N)) ≤
        (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
      have hle := algoCost_algoRun_le hn k
      rwa [algoCost_even ⟨N, h2N.symm⟩ hsk (by omega), ← hm_eq, hFEven] at hle
    have h2 : (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) ≤
        algoCost (2 * N) (algoRun (2 * N)) := by
      rw [algoCost_even ⟨N, h2N.symm⟩ hk1 hkN, hrun_m, hcost]
      exact hle0
    exact le_antisymm h2 h1
  · have hN2 : 2 ≤ N := by omega
    obtain ⟨hsk, hsm, hkm, -, hFOdd⟩ := isSymmSplitOdd_and_centroidal_of_optimal hN2 hopt
    have hcost := distortionError_optimalSymmetric_odd_eq hN2 hopt
    have hle0 := two_mul_minRightFixedPartitionCost_le_FOdd (N := N) hk1
      (by omega : 1 ≤ N - algoRun (2 * N + 1)) (by omega)
    set k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    set m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    have hm_eq : m = (2 * N + 1) / 2 - k := by omega
    have hrun_m : (2 * N + 1) / 2 - algoRun (2 * N + 1) = N - algoRun (2 * N + 1) := by omega
    have hodd : ¬ Even (2 * N + 1) := by rintro ⟨r, hr⟩; omega
    have h1 : algoCost (2 * N + 1) (algoRun (2 * N + 1)) ≤
        (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
      have hle := algoCost_algoRun_le hn k
      rwa [algoCost_odd hodd hsk (by omega), ← hm_eq, hFOdd] at hle
    have h2 : (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) ≤
        algoCost (2 * N + 1) (algoRun (2 * N + 1)) := by
      rw [algoCost_odd hodd hk1 hkN, hrun_m, hcost]
      exact hle0
    exact le_antisymm h2 h1

/-- For every `n ≥ 5` and every optimal symmetric `n`-means `α`, the left-interval count `k`
satisfies `k = algoRun n ∨ k = algoRun n + 1`. -/
theorem optimalSymmetric_left_card_eq_algoRun_or_succ {n : ℕ} (hn : 5 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α) :
    let k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    k = algoRun n ∨ k = algoRun n + 1 := by
  intro k
  by_contra hbad
  have hne1 : k ≠ algoRun n := fun h ↦ hbad (Or.inl h)
  have hne2 : k ≠ algoRun n + 1 := fun h ↦ hbad (Or.inr h)
  have hlt := algoCost_algoRun_lt_of_ne_succ hn hne1 hne2
  have hdist := optimalSymmetric_distortion_eq_algoCost hn hopt
  rcases Nat.even_or_odd n with ⟨N, rfl⟩ | ⟨N, rfl⟩
  · have hN2 : 2 ≤ N := by omega
    have h2N : N + N = 2 * N := by omega
    rw [h2N] at hn hopt hdist hlt hne1 hne2
    obtain ⟨hsk, hm1, hkm, -, hFEven⟩ := isSymmSplitEven_and_centroidal_of_optimal hN2 hopt
    have hm_eq : (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = 2 * N / 2 - k := by omega
    have hcost_k : algoCost (2 * N) k =
        (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
      rw [algoCost_even ⟨N, h2N.symm⟩ hsk (by omega), ← hm_eq, hFEven]
    rw [← hdist, hcost_k] at hlt
    exact (lt_irrefl _) hlt
  · have hN2 : 2 ≤ N := by omega
    obtain ⟨hsk, hm1, hkm, -, hFOdd⟩ := isSymmSplitOdd_and_centroidal_of_optimal hN2 hopt
    have hm_eq : (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = (2 * N + 1) / 2 - k := by
      omega
    have hodd : ¬ Even (2 * N + 1) := by rintro ⟨r, hr⟩; omega
    have hcost_k : algoCost (2 * N + 1) k =
        (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
      rw [algoCost_odd hodd hsk (by omega), ← hm_eq, hFOdd]
    rw [← hdist, hcost_k] at hlt
    exact (lt_irrefl _) hlt

private theorem optimalSymmetric_left_card_eq_algoRun_of_cond {n : ℕ} (hn : 5 ≤ n)
    (hcond : ¬ inV1Locus n (algoRun n + 1) ∨
      v1Cost n (algoRun n) ≠ v1Cost n (algoRun n + 1))
    {α : Finset ℝ} (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = algoRun n ∧
      (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = n / 2 - algoRun n := by
  have hk_bounds := algoRun_local_min (by omega : 4 ≤ n)
  have hk1 : 1 ≤ algoRun n := hk_bounds.1
  have hkN : algoRun n < n / 2 := hk_bounds.2.1
  have hlt := algoCost_algoRun_lt_of_cond hn hcond
  rcases Nat.even_or_odd n with ⟨N, rfl⟩ | ⟨N, rfl⟩
  · have hN2 : 2 ≤ N := by omega
    have h2N : N + N = 2 * N := by omega
    rw [h2N] at hopt hk1 hkN hlt ⊢
    have hkN' : algoRun (2 * N) < N := by omega
    rw [show 2 * N / 2 - algoRun (2 * N) = N - algoRun (2 * N) by omega]
    refine isOptimalSymmetricQuantizer_even_left_card_eq hN2 hk1 hkN'
      (fun k hk1' hkN_lt hne ↦ ?_) hopt
    have hlt_k := hlt k hne
    rwa [algoCost_even ⟨N, h2N.symm⟩ hk1 hkN, algoCost_even ⟨N, h2N.symm⟩ hk1' (by omega),
      show 2 * N / 2 - algoRun (2 * N) = N - algoRun (2 * N) by omega,
      show 2 * N / 2 - k = N - k by omega] at hlt_k
  · have hN2 : 2 ≤ N := by omega
    have hodd : ¬ Even (2 * N + 1) := by rintro ⟨r, hr⟩; omega
    have hkN' : algoRun (2 * N + 1) < N := by omega
    rw [show (2 * N + 1) / 2 - algoRun (2 * N + 1) = N - algoRun (2 * N + 1) by omega]
    refine isOptimalSymmetricQuantizer_odd_left_card_eq hN2 hk1 hkN'
      (fun k hk1' hkN_lt hne ↦ ?_) hopt
    have hlt_k := hlt k hne
    rwa [algoCost_odd hodd hk1 hkN, algoCost_odd hodd hk1' (by omega),
      show (2 * N + 1) / 2 - algoRun (2 * N + 1) = N - algoRun (2 * N + 1) by omega,
      show (2 * N + 1) / 2 - k = N - k by omega] at hlt_k

/-- Unconditional strict left-interval count determination `k = algoRun n`, `m = n / 2 - algoRun n`
for every `n ≥ 5`. -/
theorem optimalSymmetric_left_card_eq_algoRun {n : ℕ} (hn : 5 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = algoRun n ∧
      (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = n / 2 - algoRun n := by
  refine optimalSymmetric_left_card_eq_algoRun_of_cond hn ?_ hopt
  rw [algoRun_eq_kStar hn]
  by_cases hn400 : n < 400
  · rcases (small_n_algo_spec hn hn400).2.2 with hnot | hlt
    · exact Or.inl hnot
    · exact Or.inr hlt.ne
  · by_cases hin1 : inV1Locus n (kStar n + 1)
    · have hcur : inV1Locus n (kStar n) := (kStar_spec hn).2.2.1
      exact Or.inr
        (v1Cost_adj_ne_of_not_both_sq hcur hin1 (not_both_sq_of_large (by omega) hin1))
    · exact Or.inl hin1

/-- General Section 4 Algorithm Exactness theorem for all `n ≥ 5`: `algoRun n = kStar n`,
`algoCost n (algoRun n) < ⊤`, global `algoCost` minimality, exact optimal symmetric distortion
equality `(distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) = algoCost n (algoRun n)`,
and unconditional left/right site count determination `k = algoRun n`,
`m = n / 2 - algoRun n`. -/
theorem section4_algorithm_exactness {n : ℕ} (hn : 5 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α) :
    algoRun n = kStar n ∧
      algoCost n (algoRun n) < ⊤ ∧
      (∀ k, algoCost n (algoRun n) ≤ algoCost n k) ∧
      (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) = algoCost n (algoRun n) ∧
      (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = algoRun n ∧
      (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = n / 2 - algoRun n := by
  have hcard := optimalSymmetric_left_card_eq_algoRun hn hopt
  exact ⟨algoRun_eq_kStar hn, algoCost_algoRun_lt_top hn, algoCost_algoRun_le hn,
    optimalSymmetric_distortion_eq_algoCost hn hopt, hcard.1, hcard.2⟩

/-! ### Explicit `n = 9` Asymmetric Counterexample (`48694829 / 21600000000 < 409 / 178608`) -/

private lemma intervalIntegral_minSqDist_of_midpoints' {α : Finset ℝ} {a u v : ℝ}
    (ha : a ∈ α) (huv : u ≤ v)
    (hmid : ∀ b ∈ α, (b < a → (a + b) / 2 ≤ u) ∧ (a < b → v ≤ (a + b) / 2)) :
    ∫ x in u..v, minSqDist α x = (v - u) ^ 3 / 12 + (v - u) * (a - (u + v) / 2) ^ 2 := by
  rw [intervalIntegral.integral_of_le huv, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hcongr : EqOn (minSqDist α) (fun x : ℝ ↦ (x - a) ^ 2) (Ioo u v) := by
    intro x hx
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le ha x
    · rw [minSqDist_of_nonempty ⟨a, ha⟩, Finset.le_min'_iff]
      intro w hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      rw [Real.norm_eq_abs, sq_abs]
      rcases lt_trichotomy b a with hlt | rfl | hgt
      · have h1 := (hmid b hb).1 hlt; nlinarith [hx.1]
      · exact le_rfl
      · have h2 := (hmid b hb).2 hgt; nlinarith [hx.2]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← intervalIntegral.integral_of_le huv,
    intervalIntegral_sub_sq_eq]

private lemma intervalIntegral_split_minSqDist' (α : Finset ℝ) (a b c : ℝ) :
    ∫ x in a..c, minSqDist α x =
      (∫ x in a..b, minSqDist α x) + ∫ x in b..c, minSqDist α x :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_minSqDist α).intervalIntegrable _ _)
    ((continuous_minSqDist α).intervalIntegrable _ _)).symm

/-- Explicit $9$-point asymmetric codebook
`{1/10, 3/10, 76/150, 65/100, 794/1000, 938/1000, 1098/1000, 1259/1000, 1420/1000}`
achieving strictly smaller $9$-means distortion than `optimalSymmetricNineCodebook`. -/
@[expose] noncomputable def asymNineCodebook : Finset ℝ :=
  {1 / 10, 3 / 10, 76 / 150, 65 / 100, 794 / 1000, 938 / 1000, 1098 / 1000, 1259 / 1000,
    1420 / 1000}

/-- Definitional equation for `asymNineCodebook`. -/
theorem asymNineCodebook_def :
    asymNineCodebook =
      {1 / 10, 3 / 10, 76 / 150, 65 / 100, 794 / 1000, 938 / 1000, 1098 / 1000, 1259 / 1000,
        1420 / 1000} :=
  rfl

/-- `asymNineCodebook` has cardinality $9$, is not symmetric about $3 / 4$, contains $2 \ne 3$
sites in $[0, 1 / 2]$, and achieves distortion `48694829 / 21600000000 < 409 / 178608`. -/
theorem asymNineCodebook_counterexample :
    asymNineCodebook.card = 9 ∧
      ¬ IsSymmetricCodebook asymNineCodebook ∧
      (asymNineCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 2 ∧
      distortionError (overlapUniformMeasure (1 / 2)) asymNineCodebook = 48694829 / 21600000000 ∧
      (48694829 : ℝ) / 21600000000 < 409 / 178608 := by
  have hcard : asymNineCodebook.card = 9 := by
    rw [asymNineCodebook_def,
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; norm_num),
      Finset.card_singleton]
  have hnsym : ¬ IsSymmetricCodebook asymNineCodebook := by
    intro hsym
    have hmem : 3 / 2 - (1 / 10 : ℝ) ∈ asymNineCodebook := by
      rw [← (isSymmetricCodebook_iff _).mp hsym]
      exact Finset.mem_image_of_mem _ (by simp [asymNineCodebook_def])
    rw [asymNineCodebook_def] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h <;> norm_num at h
  have hleft : (asymNineCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 2 := by
    have hfilt : asymNineCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2) = {1 / 10, 3 / 10} := by
      ext x; rw [Finset.mem_filter, asymNineCodebook_def]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, h0, h12⟩ <;>
          first | exact Or.inl rfl | exact Or.inr rfl | norm_num at h12
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by norm_num⟩
        · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
    rw [hfilt, Finset.card_pair (by norm_num)]
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) asymNineCodebook =
      48694829 / 21600000000 := by
    rw [distortionError_eq_integral_minSqDist,
      integral_overlapUniformMeasure (by norm_num) (by norm_num)
        (continuous_minSqDist asymNineCodebook)]
    have hI1 : ∫ x in (0 : ℝ)..(1 / 2), minSqDist asymNineCodebook x = 23429 / 13500000 := by
      rw [intervalIntegral_split_minSqDist' asymNineCodebook 0 (1 / 5) (1 / 2),
        intervalIntegral_split_minSqDist' asymNineCodebook (1 / 5) (121 / 300) (1 / 2),
        intervalIntegral_minSqDist_of_midpoints' (a := 1 / 10)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num),
        intervalIntegral_minSqDist_of_midpoints' (a := 3 / 10)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num),
        intervalIntegral_minSqDist_of_midpoints' (a := 76 / 150)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num)]
      norm_num
    have hI2 : ∫ x in (1 / 2 : ℝ)..1, minSqDist asymNineCodebook x = 2221013 / 2700000000 := by
      rw [intervalIntegral_split_minSqDist' asymNineCodebook (1 / 2) (347 / 600) 1,
        intervalIntegral_split_minSqDist' asymNineCodebook (347 / 600) (361 / 500) 1,
        intervalIntegral_split_minSqDist' asymNineCodebook (361 / 500) (433 / 500) 1,
        intervalIntegral_minSqDist_of_midpoints' (a := 76 / 150)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num),
        intervalIntegral_minSqDist_of_midpoints' (a := 65 / 100)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num),
        intervalIntegral_minSqDist_of_midpoints' (a := 794 / 1000)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num),
        intervalIntegral_minSqDist_of_midpoints' (a := 938 / 1000)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num)]
      norm_num
    have hI3 : ∫ x in (1 : ℝ)..(3 / 2), minSqDist asymNineCodebook x = 54149 / 48000000 := by
      rw [intervalIntegral_split_minSqDist' asymNineCodebook 1 (509 / 500) (3 / 2),
        intervalIntegral_split_minSqDist' asymNineCodebook (509 / 500) (2357 / 2000) (3 / 2),
        intervalIntegral_split_minSqDist' asymNineCodebook (2357 / 2000) (2679 / 2000) (3 / 2),
        intervalIntegral_minSqDist_of_midpoints' (a := 938 / 1000)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num),
        intervalIntegral_minSqDist_of_midpoints' (a := 1098 / 1000)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num),
        intervalIntegral_minSqDist_of_midpoints' (a := 1259 / 1000)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num),
        intervalIntegral_minSqDist_of_midpoints' (a := 1420 / 1000)
          (by simp [asymNineCodebook_def]) (by norm_num) (by simp [asymNineCodebook_def]; norm_num)]
      norm_num
    rw [hI1, hI2, hI3]
    norm_num
  exact ⟨hcard, hnsym, hleft, hdist, by norm_num⟩

/-- For `n = 9`, global symmetry (Remark 3.1) also fails: the global $9$-th quantization error
satisfies `V_9 ≤ 48694829 / 21600000000 < 409 / 178608`, so `optimalSymmetricNineCodebook` is not
a globally optimal $9$-means. -/
theorem example_nine_means_not_globally_optimal :
    quantizationError 9 (overlapUniformMeasure (1 / 2)) ≤ 48694829 / 21600000000 ∧
      quantizationError 9 (overlapUniformMeasure (1 / 2)) < 409 / 178608 ∧
      ¬ IsOptimalNMeans 9 (overlapUniformMeasure (1 / 2)) optimalSymmetricNineCodebook := by
  have hle : quantizationError 9 (overlapUniformMeasure (1 / 2)) ≤ 48694829 / 21600000000 :=
    (quantizationError_le_distortionError
      (Finset.card_pos.mp (by rw [asymNineCodebook_counterexample.1]; norm_num))
      (by rw [asymNineCodebook_counterexample.1])).trans_eq
      asymNineCodebook_counterexample.2.2.2.1
  have hlt : quantizationError 9 (overlapUniformMeasure (1 / 2)) < 409 / 178608 :=
    hle.trans_lt asymNineCodebook_counterexample.2.2.2.2
  refine ⟨hle, hlt, fun hopt ↦ ?_⟩
  have heq := hopt.distortionError_eq_quantizationError
  rw [example_nine_means_symmetric.2.1] at heq
  linarith

/-- **Remark 3.1 refutation for $n = 9$**: no reflection-symmetric codebook can be an
unconstrained optimal set of $9$-means for `overlapUniformMeasure (1 / 2)`. -/
theorem nine_means_not_symmetric_optimal :
    ¬ ∃ α : Finset ℝ,
      IsOptimalNMeans 9 (overlapUniformMeasure (1 / 2)) α ∧ IsSymmetricCodebook α := by
  rintro ⟨α, hopt, hsymm⟩
  have hsymm_opt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 9 α :=
    ⟨hsymm, Finset.one_le_card.mpr hopt.nonempty, hopt.card_le,
      fun β _ h1 hn ↦ hopt.distortionError_le (Finset.card_pos.mp h1) hn⟩
  have hα_eq : α = optimalSymmetricNineCodebook := example_nine_means_symmetric.2.2 α hsymm_opt
  exact example_nine_means_not_globally_optimal.2.2 (hα_eq ▸ hopt)

/-- **Main Theorem 1.3 (`08.02.2025.Overlap_mixed_distribution.tex:264-279`, global symmetry
refutation)**: the unconstrained symmetry claim of Main Theorem 1.3(i) fails for $n = 6$ and
$n = 9$, so no optimal set of $n$-means can be symmetric for all $n \ge 5$. -/
theorem main_theorem_global_symmetry_false :
    ¬ (∀ n : ℕ, 5 ≤ n →
      ∃ α : Finset ℝ,
        IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α ∧ IsSymmetricCodebook α) := by
  intro h
  exact six_means_not_symmetric_optimal (h 6 (by norm_num))

/-- **Main Theorem 1.3 (`08.02.2025.Overlap_mixed_distribution.tex:264-279`, symmetric scope)**:
for every $n \ge 5$, an optimal symmetric $n$-means for `overlapUniformMeasure (1 / 2)` exists,
and every optimal symmetric $n$-means satisfies clauses (i)–(v): symmetry about $3/4$, membership
in $(0, 1/2)$ and $(1/2, 3/4)$, parity decomposition $n = 2(k + m)$ or $n = 2(k + m) + 1$ (with
$3/4 \in \alpha$ iff $n$ is odd), exact distortion `algoCost n (algoRun n)`, and unique site counts
$k = \mathrm{algoRun}\,n = k^*(n)$, $m = \lfloor n / 2 \rfloor - \mathrm{algoRun}\,n$. -/
theorem main_theorem_symmetric {n : ℕ} (hn : 5 ≤ n) :
    (∃ α : Finset ℝ, IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α) ∧
      ∀ α : Finset ℝ, IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α →
        let k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
        let m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
        IsSymmetricCodebook α ∧
          (∃ a ∈ α, a ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
          (∃ b ∈ α, b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) ∧
          1 ≤ k ∧ 1 ≤ m ∧
          (Even n → n = 2 * (k + m) ∧ (3 / 4 : ℝ) ∉ α) ∧
          (¬ Even n → n = 2 * (k + m) + 1 ∧ (3 / 4 : ℝ) ∈ α) ∧
          k = algoRun n ∧ m = n / 2 - algoRun n ∧
          algoRun n = kStar n ∧ algoCost n (algoRun n) < ⊤ ∧
          (∀ j, algoCost n (algoRun n) ≤ algoCost n j) ∧
          (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) =
            algoCost n (algoRun n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨α, hopt, -⟩ := exists_isOptimalSymmetricQuantizer_overlapUniform (by omega : 1 ≤ n)
    exact ⟨α, hopt⟩
  · intro α hopt
    have hmem := lemma3_symmetric_interval_membership (by omega : 4 ≤ n) hopt
    have hexact := section4_algorithm_exactness hn hopt
    have hloc := algoRun_local_min (by omega : 4 ≤ n)
    have hk_ge : 1 ≤ (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card := by omega
    have hm_ge : 1 ≤ (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card := by omega
    refine ⟨hopt.1, hmem.1, hmem.2, hk_ge, hm_ge, ?_, ?_,
      hexact.2.2.2.2.1, hexact.2.2.2.2.2, hexact.1, hexact.2.1, hexact.2.2.1, hexact.2.2.2.1⟩
    · intro heven
      have hn_eq : n = 2 * (n / 2) := by
        rcases heven with ⟨r, rfl⟩
        omega
      have hN : 2 ≤ n / 2 := by omega
      have hopt' : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * (n / 2)) α :=
        hn_eq ▸ hopt
      have hpart := optimalSymmetric_even_partition hN hopt'
      exact ⟨by omega, hpart.1⟩
    · intro hodd
      have hmod : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd)
      have hn_eq : n = 2 * (n / 2) + 1 := by omega
      have hN : 2 ≤ n / 2 := by omega
      have hopt' :
          IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * (n / 2) + 1) α :=
        hn_eq ▸ hopt
      have hpart := optimalSymmetric_odd_partition hN hopt'
      exact ⟨by omega, hpart.1⟩

end Papers.arxiv_2207_14152
