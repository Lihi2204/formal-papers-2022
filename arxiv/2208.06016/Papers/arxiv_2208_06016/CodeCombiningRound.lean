module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Prodromos Vasileios
   Mekikis, Sotiris A Tegos, Panagiotis D Diamantoulakis, Christos K Liaskos, George K
   Karagiannidis, "Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection",
   arXiv:2208.06016 (v1), https://arxiv.org/abs/2208.06016. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_06016.ChannelModel
public import Papers.arxiv_2208_06016.CombinatorialIdentities
public import Papers.arxiv_2208_06016.CoverageProbability

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Code-Combining Round Success Probability and 2D Gamma Integration

This module formalizes the per-round Code Combining (CC) coverage probability (Theorem 1),
its single-round boundary specialization (Remark 1), and the conditioned/deconditioned 2D
Gamma-integral derivation from Section III-C of Tyrovolas et al., *"Energy-Aware Design of
UAV-mounted RIS Networks for IoT Data Collection"* (`arXiv:2208.06016v1`).

## Main declarations

Under `namespace Papers.arxiv_2208_06016`:

* **Closed-form round-success formulas**: `ccRoundSuccessFormula`,
  `ccRoundSuccessFormulaRepaired`, `ccRoundSuccessFormula_eq_ccRoundTripleSum`,
  `ccRoundSuccessFormula_eq_sub`, `ccRoundSuccessFormulaRepaired_eq_of_two_le`,
  `ccRoundSuccessFormulaRepaired_one`, `ccRoundSuccessFormulaRepaired_eq_sub`,
  `ccRoundSuccessFormula_one_eq`, and `ccRoundSuccessFormula_one_lt_coverageProbFormula`.
* **Conditioned 2D Gamma integral and deconditioning**: `conditionedRoundSuccessFormula`,
  `paperConditionedRoundSuccessFormula`, `conditionedRoundSuccess_paperTypo_ne`,
  `paperConditionedRoundSuccessFormula_ne_integral`,
  `conditionedRoundSuccessFormula_eq_sub`, `conditionedRoundSuccess_eq_integral`,
  `conditionedRoundSuccess_integral_eq_sub`, and `deconditionedRoundSuccess_eq`.
* **Probability-space theorems and range bounds**: `ccRoundSuccessProb_eq`,
  `ccRoundSuccessProb_repaired_eq`, `ccRoundSuccessProb_one`,
  `ccRoundSuccessProb_one_repaired`, `ccRoundSuccessFormula_nonneg`,
  `ccRoundSuccessFormula_le_one`, `ccRoundSuccessFormulaRepaired_nonneg`, and
  `ccRoundSuccessFormulaRepaired_le_one`.

## Source correspondence

* Section III-C, Eq. (26) (`\label{psucL}`): `ccRoundSuccessFormula` and
  `ccRoundSuccessFormulaRepaired`.
* Section III-C, Eqs. (27)–(31) (`\label{psuc}`): `conditionedRoundSuccessFormula`,
  `conditionedRoundSuccessFormula_eq_sub`, `conditionedRoundSuccess_eq_integral`,
  `conditionedRoundSuccess_integral_eq_sub`, `conditionedRoundSuccess_paperTypo_ne`, and
  `paperConditionedRoundSuccessFormula_ne_integral`.
* Section III-C, Eq. (32) (`\label{psuc2}`): `deconditionedRoundSuccess_eq`.
* Section III-C, Theorem 1: `ccRoundSuccessProb_eq`, `ccRoundSuccessFormula_eq_sub`, and
  `ccRoundSuccessProb_repaired_eq`.
* Section III-C, Remark 1: `ccRoundSuccessProb_one`, `ccRoundSuccessProb_one_repaired`, and
  `ccRoundSuccessFormulaRepaired_one`.

## Formalization notes

* In Section III-C, Eq. (26) (`\label{psucL}`, `arXiv:2208.06016v1`), the first two sums start
  at `j = 1` and `i = 1` rather than `j = 0` and `i = 0` (and the exponent of `θ / w` prints
  `k_b` without a hat). For `l ≥ 2` and `1 ≤ kHat`, the missing `0`-th terms cancel identically
  (`ccRoundSuccessFormulaRepaired_eq_of_two_le`), so Eq. (26) is exact for `l ≥ 2`
  (`ccRoundSuccessProb_eq`). At `l = 1`, however, the second sum is empty while the first sum
  still omits `j = 0`, making `ccRoundSuccessFormula` strictly smaller than
  `coverageProbFormula` (`ccRoundSuccessFormula_one_lt_coverageProbFormula`); starting both
  sums at `0` (`ccRoundSuccessFormulaRepaired`) restores Remark 1 at `l = 1`
  (`ccRoundSuccessFormulaRepaired_one`, `ccRoundSuccessProb_one_repaired`). Remark 1 also
  prints `\mathcal{P}_{s,L}` in place of `\mathcal{P}_{s,l}` at `l = 1`.
* In Section III-C, Eq. (31) (`\label{psuc}`, `arXiv:2208.06016v1`), the numerator of the third
  term prints `w^{\hat{k}_b + \mu}` instead of `(w d_1^2)^{\hat{k}_b + \mu}` (omitting
  `d_1^{2(\hat{k}_b + \mu)}`). `paperConditionedRoundSuccessFormula` records the literal printed
  expression, and `conditionedRoundSuccess_paperTypo_ne` together with
  `paperConditionedRoundSuccessFormula_ne_integral` verify that it differs from the
  conditioned 2D Gamma integral at `(θ, w, d₁, k_a, k_b) = (1, 1, 2, 1, 1)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset

namespace Papers.arxiv_2208_06016

/-! ### 1. Closed-Form l-th CC Round Coverage Formula -/

/-- Closed-form `l`-th Code Combining round coverage formula from Eq. (26) (`\label{psucL}`). -/
def ccRoundSuccessFormula (R h θ w : ℝ) (l kHat : ℕ) : ℝ :=
  let kb := kHat; let ka := (l - 1) * kb
  (θ / (R ^ 2 * w)) *
    (∑ j ∈ Finset.Ico 1 kb, (TauCeti.lowerIncompleteGamma (j + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
        TauCeti.lowerIncompleteGamma (j + 1 : ℕ) (h ^ 2 / θ * w)) / (j.factorial : ℝ) -
     ∑ i ∈ Finset.Ico 1 ka, (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
        TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ)) +
    (1 / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
      ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
        ∑ nu ∈ Finset.range (mu + 1), (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
          ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
          (TauCeti.lowerIncompleteGamma (mu + kb + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma (mu + kb + 1 : ℕ) (h ^ 2 / θ * w))

/-- Definitional unfolding of `ccRoundSuccessFormula`. -/
theorem ccRoundSuccessFormula_def (R h θ w : ℝ) (l kHat : ℕ) :
    ccRoundSuccessFormula R h θ w l kHat =
      let kb := kHat; let ka := (l - 1) * kb
      (θ / (R ^ 2 * w)) *
        (∑ j ∈ Finset.Ico 1 kb,
          (TauCeti.lowerIncompleteGamma (j + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma (j + 1 : ℕ) (h ^ 2 / θ * w)) / (j.factorial : ℝ) -
         ∑ i ∈ Finset.Ico 1 ka,
          (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ)) +
        (1 / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
          ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
            ∑ nu ∈ Finset.range (mu + 1),
              (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
                ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
                (TauCeti.lowerIncompleteGamma (mu + kb + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
                  TauCeti.lowerIncompleteGamma (mu + kb + 1 : ℕ) (h ^ 2 / θ * w)) := rfl

/-- Repaired closed-form `l`-th Code Combining round coverage formula starting both initial sums
at index `0` so that the identity extends to `l = 1`. -/
def ccRoundSuccessFormulaRepaired (R h θ w : ℝ) (l kHat : ℕ) : ℝ :=
  let kb := kHat; let ka := (l - 1) * kb
  (θ / (R ^ 2 * w)) *
    (∑ j ∈ Finset.range kb, (TauCeti.lowerIncompleteGamma (j + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
        TauCeti.lowerIncompleteGamma (j + 1 : ℕ) (h ^ 2 / θ * w)) / (j.factorial : ℝ) -
     ∑ i ∈ Finset.range ka, (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
        TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ)) +
    (1 / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
      ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
        ∑ nu ∈ Finset.range (mu + 1), (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
          ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
          (TauCeti.lowerIncompleteGamma (mu + kb + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma (mu + kb + 1 : ℕ) (h ^ 2 / θ * w))

/-- Definitional unfolding of `ccRoundSuccessFormulaRepaired`. -/
theorem ccRoundSuccessFormulaRepaired_def (R h θ w : ℝ) (l kHat : ℕ) :
    ccRoundSuccessFormulaRepaired R h θ w l kHat =
      let kb := kHat; let ka := (l - 1) * kb
      (θ / (R ^ 2 * w)) *
        (∑ j ∈ Finset.range kb,
          (TauCeti.lowerIncompleteGamma (j + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma (j + 1 : ℕ) (h ^ 2 / θ * w)) / (j.factorial : ℝ) -
         ∑ i ∈ Finset.range ka,
          (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ)) +
        (1 / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
          ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
            ∑ nu ∈ Finset.range (mu + 1),
              (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
                ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
                (TauCeti.lowerIncompleteGamma (mu + kb + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
                  TauCeti.lowerIncompleteGamma (mu + kb + 1 : ℕ) (h ^ 2 / θ * w)) := rfl

/-- Representation of `ccRoundSuccessFormula` via the abstract triple sum `ccRoundTripleSum`. -/
theorem ccRoundSuccessFormula_eq_ccRoundTripleSum (R h θ w : ℝ) (l kHat : ℕ) :
    ccRoundSuccessFormula R h θ w l kHat =
      ccRoundTripleSum θ w R l kHat fun n ↦
        (TauCeti.lowerIncompleteGamma (n + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
          TauCeti.lowerIncompleteGamma (n + 1 : ℕ) (h ^ 2 / θ * w)) / (n.factorial : ℝ) := by
  rw [ccRoundSuccessFormula_def, ccRoundTripleSum_def]
  refine congrArg (_ + ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun mu _ ↦
    congrArg (_ * ·) (Finset.sum_congr rfl fun nu _ ↦ ?_)))
  have hfac : ((mu + kHat).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (mu + kHat))
  field_simp

/-- Algebraic collapse of `ccRoundSuccessFormula` for `2 ≤ l` and `1 ≤ kHat`: it equals the
difference `P_{c,l} - P_{c,l-1}` of consecutive cumulative Code Combining coverage formulas. -/
theorem ccRoundSuccessFormula_eq_sub {R h θ w : ℝ} {l kHat : ℕ}
    (hl : 2 ≤ l) (hk : 1 ≤ kHat) (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) :
    ccRoundSuccessFormula R h θ w l kHat =
      ccCoverageProbFormula R h θ w l kHat - ccCoverageProbFormula R h θ w (l - 1) kHat := by
  rw [ccRoundSuccessFormula_eq_ccRoundTripleSum,
    ccRoundTripleSum_eq_sub hl hk hθ.ne' hw.ne' hR.ne', mul_sub,
    ccCoverageProbFormula_def, ccCoverageProbFormula_def,
    coverageProbFormula_def, coverageProbFormula_def]

/-- For `2 ≤ l` and `1 ≤ kHat`, `ccRoundSuccessFormulaRepaired` agrees identically with
`ccRoundSuccessFormula` because the `0`-th terms of the two initial sums cancel. -/
theorem ccRoundSuccessFormulaRepaired_eq_of_two_le (R h θ w : ℝ) {l kHat : ℕ}
    (hl : 2 ≤ l) (hk : 1 ≤ kHat) :
    ccRoundSuccessFormulaRepaired R h θ w l kHat = ccRoundSuccessFormula R h θ w l kHat := by
  rw [ccRoundSuccessFormulaRepaired_def, ccRoundSuccessFormula_def]
  dsimp only
  let a : ℕ → ℝ := fun n ↦
    (TauCeti.lowerIncompleteGamma (n + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
      TauCeti.lowerIncompleteGamma (n + 1 : ℕ) (h ^ 2 / θ * w)) / (n.factorial : ℝ)
  have hka : 1 ≤ (l - 1) * kHat := Nat.mul_pos (Nat.sub_pos_of_lt hl) hk
  change (θ / (R ^ 2 * w)) * (∑ j ∈ Finset.range kHat, a j -
      ∑ i ∈ Finset.range ((l - 1) * kHat), a i) + _ =
    (θ / (R ^ 2 * w)) * (∑ j ∈ Finset.Ico 1 kHat, a j -
      ∑ i ∈ Finset.Ico 1 ((l - 1) * kHat), a i) + _
  rw [Finset.sum_range_eq_add_Ico a hk, Finset.sum_range_eq_add_Ico a hka]
  ring

/-- At `l = 1`, `ccRoundSuccessFormulaRepaired` reduces to the single-round coverage formula
`coverageProbFormula`. -/
@[simp, grind =]
theorem ccRoundSuccessFormulaRepaired_one (R h θ w : ℝ) (kHat : ℕ) :
    ccRoundSuccessFormulaRepaired R h θ w 1 kHat = coverageProbFormula R h θ w kHat := by
  rw [ccRoundSuccessFormulaRepaired_def, coverageProbFormula_def]
  simp only [Nat.sub_self, zero_mul, Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero,
    add_zero]

/-- For every `1 ≤ l` and `1 ≤ kHat`, `ccRoundSuccessFormulaRepaired` equals
`ccCoverageProbFormula R h θ w l kHat - ccCoverageProbFormula R h θ w (l - 1) kHat`. -/
theorem ccRoundSuccessFormulaRepaired_eq_sub {R h θ w : ℝ} {l kHat : ℕ}
    (hl : 1 ≤ l) (hk : 1 ≤ kHat) (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) :
    ccRoundSuccessFormulaRepaired R h θ w l kHat =
      ccCoverageProbFormula R h θ w l kHat - ccCoverageProbFormula R h θ w (l - 1) kHat := by
  rcases eq_or_lt_of_le hl with rfl | hl2
  · rw [ccRoundSuccessFormulaRepaired_one, ccCoverageProbFormula_one,
      Nat.sub_self, ccCoverageProbFormula_zero, sub_zero]
  · rw [ccRoundSuccessFormulaRepaired_eq_of_two_le R h θ w hl2 hk,
      ccRoundSuccessFormula_eq_sub hl2 hk hR hθ hw]

/-- Explicit evaluation of `ccRoundSuccessFormula` at `l = 1`, showing the omitted `j = 0`
summand relative to `coverageProbFormula`. -/
theorem ccRoundSuccessFormula_one_eq (R h θ w : ℝ) {kHat : ℕ} (hk : 1 ≤ kHat) :
    ccRoundSuccessFormula R h θ w 1 kHat =
      coverageProbFormula R h θ w kHat -
        (θ / (R ^ 2 * w)) *
          (TauCeti.lowerIncompleteGamma 1 ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma 1 (h ^ 2 / θ * w)) := by
  rw [ccRoundSuccessFormula_eq_ccRoundTripleSum, ccRoundTripleSum_one_eq θ w R hk,
    mul_sub, coverageProbFormula_def]
  simp

/-- Evaluating the un-repaired Eq. (26) formula directly at `l = 1` yields a value strictly
smaller than `coverageProbFormula` for all positive parameters and `1 ≤ kHat`. -/
theorem ccRoundSuccessFormula_one_lt_coverageProbFormula {R h θ w : ℝ} {kHat : ℕ}
    (hk : 1 ≤ kHat) (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) :
    ccRoundSuccessFormula R h θ w 1 kHat < coverageProbFormula R h θ w kHat := by
  rw [ccRoundSuccessFormula_one_eq R h θ w hk, sub_lt_self_iff]
  have harg : h ^ 2 / θ * w < (h ^ 2 + R ^ 2) / θ * w := by
    linarith [show 0 < R ^ 2 / θ * w by positivity,
      show (h ^ 2 + R ^ 2) / θ * w - h ^ 2 / θ * w = R ^ 2 / θ * w by ring]
  exact mul_pos (by positivity) (sub_pos.mpr (TauCeti.strictMonoOn_lowerIncompleteGamma zero_lt_one
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) harg))

/-! ### 2. Conditioned 2D Gamma Integral and Deconditioning -/

/-- Repaired conditioned round-success formula `P_{s,l | d₁}` from Eq. (31) (`\label{psuc}`),
restoring the missing `d₁²` factor inside `(w * d₁²) ^ (kb + μ)`. -/
def conditionedRoundSuccessFormula (θ w d1 : ℝ) (ka kb : ℕ) : ℝ :=
  TauCeti.lowerIncompleteGamma ka (w * d1 ^ 2 / θ) / Real.Gamma ka -
    TauCeti.lowerIncompleteGamma kb (w * d1 ^ 2 / θ) / Real.Gamma kb +
    (Real.exp (-(w * d1 ^ 2 / θ)) / (Real.Gamma kb * θ ^ kb)) *
      ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
        ∑ nu ∈ Finset.range (mu + 1), (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) *
          (w * d1 ^ 2) ^ (kb + mu) / (kb + mu - nu : ℝ)

/-- Definitional unfolding of `conditionedRoundSuccessFormula`. -/
theorem conditionedRoundSuccessFormula_def (θ w d1 : ℝ) (ka kb : ℕ) :
    conditionedRoundSuccessFormula θ w d1 ka kb =
      TauCeti.lowerIncompleteGamma ka (w * d1 ^ 2 / θ) / Real.Gamma ka -
        TauCeti.lowerIncompleteGamma kb (w * d1 ^ 2 / θ) / Real.Gamma kb +
        (Real.exp (-(w * d1 ^ 2 / θ)) / (Real.Gamma kb * θ ^ kb)) *
          ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
            ∑ nu ∈ Finset.range (mu + 1), (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) *
              (w * d1 ^ 2) ^ (kb + mu) / (kb + mu - nu : ℝ) := rfl

/-- Verbatim conditioned round-success expression printed in Eq. (31) (`\label{psuc}`), which
writes `w ^ (kb + μ)` instead of `(w * d₁²) ^ (kb + μ)`. -/
def paperConditionedRoundSuccessFormula (θ w d1 : ℝ) (ka kb : ℕ) : ℝ :=
  TauCeti.lowerIncompleteGamma ka (w * d1 ^ 2 / θ) / Real.Gamma ka -
    TauCeti.lowerIncompleteGamma kb (w * d1 ^ 2 / θ) / Real.Gamma kb +
    (Real.exp (-(w * d1 ^ 2 / θ)) / (Real.Gamma kb * θ ^ kb)) *
      ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
        ∑ nu ∈ Finset.range (mu + 1),
          (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) / (kb + mu - nu : ℝ)

/-- Definitional unfolding of `paperConditionedRoundSuccessFormula`. -/
theorem paperConditionedRoundSuccessFormula_def (θ w d1 : ℝ) (ka kb : ℕ) :
    paperConditionedRoundSuccessFormula θ w d1 ka kb =
      TauCeti.lowerIncompleteGamma ka (w * d1 ^ 2 / θ) / Real.Gamma ka -
        TauCeti.lowerIncompleteGamma kb (w * d1 ^ 2 / θ) / Real.Gamma kb +
        (Real.exp (-(w * d1 ^ 2 / θ)) / (Real.Gamma kb * θ ^ kb)) *
          ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
            ∑ nu ∈ Finset.range (mu + 1),
              (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) / (kb + mu - nu : ℝ) := rfl

private lemma gamma_nat_eq_sub_one_factorial {k : ℕ} (hk : 1 ≤ k) :
    Real.Gamma (k : ℝ) = ((k - 1).factorial : ℝ) := by
  rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hk).symm,
    Real.Gamma_nat_eq_factorial]

/-- Closed-form regularized-Gamma difference identity for `conditionedRoundSuccessFormula`:
for `1 ≤ k_b`, `0 < θ`, and `0 ≤ w`,
`P_{s,l | d₁} = P(k_a, w d₁² / θ) - P(k_a + k_b, w d₁² / θ)`. -/
theorem conditionedRoundSuccessFormula_eq_sub {θ w d1 : ℝ} {ka kb : ℕ}
    (hkb : 1 ≤ kb) (hθ : 0 < θ) (hw : 0 ≤ w) :
    conditionedRoundSuccessFormula θ w d1 ka kb =
      TauCeti.regularizedGamma ka (w * d1 ^ 2 / θ) -
        TauCeti.regularizedGamma (ka + kb) (w * d1 ^ 2 / θ) := by
  set u : ℝ := w * d1 ^ 2 / θ
  have hu : 0 ≤ u := by positivity
  rw [conditionedRoundSuccessFormula_def, ← TauCeti.regularizedGamma_eq_div,
    ← TauCeti.regularizedGamma_eq_div, Finset.mul_sum]
  have hgam := gamma_nat_eq_sub_one_factorial hkb
  have hsum :
      (∑ mu ∈ Finset.range ka, (Real.exp (-u) / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
        ((1 / ((mu.factorial : ℝ) * θ ^ mu)) * ∑ nu ∈ Finset.range (mu + 1),
          (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * (w * d1 ^ 2) ^ (kb + mu) /
            (kb + mu - nu : ℝ))) =
        Real.exp (-u) * ∑ mu ∈ Finset.range ka, u ^ (kb + mu) / ((kb + mu).factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    have hinner :
        (∑ nu ∈ Finset.range (mu + 1), (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) *
          (w * d1 ^ 2) ^ (kb + mu) / (kb + mu - nu : ℝ)) =
          betaBinomialAltSum kb mu * (w * d1 ^ 2) ^ (kb + mu) := by
      rw [betaBinomialAltSum_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun nu _ ↦ by ring
    rw [hinner, betaBinomialAltSum_eq hkb mu, hgam]
    have hkbf : ((kb - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (kb - 1))
    have hmuf : (mu.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero mu)
    have hkmf : ((kb + mu).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (kb + mu))
    have hθ0 : θ ≠ 0 := hθ.ne'
    have hpow : (w * d1 ^ 2) ^ (kb + mu) / (θ ^ kb * θ ^ mu) = u ^ (kb + mu) := by
      rw [← pow_add θ kb mu, ← div_pow]
    rw [← hpow]
    field_simp
  have hshift :
      (∑ mu ∈ Finset.range ka, u ^ (kb + mu) / ((kb + mu).factorial : ℝ)) =
        ∑ j ∈ Finset.Ico kb (kb + ka), u ^ j / (j.factorial : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hico :
      Real.exp (-u) * ∑ j ∈ Finset.Ico kb (kb + ka), u ^ j / (j.factorial : ℝ) =
        TauCeti.regularizedGamma (kb : ℝ) u -
          TauCeti.regularizedGamma ((kb + ka : ℕ) : ℝ) u := by
    have heq := eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico
      (fun j ↦ u ^ j / (j.factorial : ℝ)) (Nat.le_add_right kb ka))
    have h1 := TauCeti.regularizedGamma_natCast
      (Nat.pos_iff_ne_zero.mp (Nat.add_pos_left hkb ka)) hu
    have h2 := TauCeti.regularizedGamma_natCast (Nat.pos_iff_ne_zero.mp hkb) hu
    rw [heq, mul_sub]
    linarith
  rw [hsum, hshift, hico, add_comm kb ka, Nat.cast_add]
  ring

private lemma setIntegral_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, ProbabilityTheory.gammaPDFReal a r x =
      (ProbabilityTheory.gammaMeasure a r).real s := by
  have h1 : (ProbabilityTheory.gammaMeasure a r).real s =
      ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂ProbabilityTheory.gammaMeasure a r := by
    rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]
  rw [h1, TauCeti.Probability.integral_gammaMeasure_eq ha hr]
  have h2 :
      (fun x ↦ ProbabilityTheory.gammaPDFReal a r x • s.indicator (fun _ ↦ (1 : ℝ)) x) =
        s.indicator (ProbabilityTheory.gammaPDFReal a r) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [h2, integral_indicator hs]

private lemma intervalIntegral_gammaPDFReal {a r u v : ℝ} (ha : 0 < a) (hr : 0 < r)
    (huv : u ≤ v) :
    ∫ x in u..v, ProbabilityTheory.gammaPDFReal a r x =
      TauCeti.regularizedGamma a (r * v) - TauCeti.regularizedGamma a (r * u) := by
  rw [intervalIntegral.integral_of_le huv,
    setIntegral_gammaPDFReal ha hr measurableSet_Ioc,
    TauCeti.Probability.measureReal_Ioc_gammaMeasure ha hr huv]

/-- Conditioned 2D Gamma-integral identity (Eqs. (29)–(31)): for integer shapes `1 ≤ k_a`,
`1 ≤ k_b` and positive `θ`, `w`, `d₁`, the conditioned round-success formula equals the 2D
Gamma probability integral over `x ≤ w d₁² ≤ x + y`. -/
theorem conditionedRoundSuccess_eq_integral {θ w d1 : ℝ} {ka kb : ℕ}
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (hθ : 0 < θ) (hw : 0 < w) (hd1 : 0 < d1) :
    conditionedRoundSuccessFormula θ w d1 ka kb =
      (∫ y in (0 : ℝ)..(w * d1 ^ 2),
        ProbabilityTheory.gammaPDFReal kb θ⁻¹ y *
          (∫ x in (w * d1 ^ 2 - y)..(w * d1 ^ 2),
            ProbabilityTheory.gammaPDFReal ka θ⁻¹ x)) +
      (∫ y in Set.Ioi (w * d1 ^ 2), ProbabilityTheory.gammaPDFReal kb θ⁻¹ y) *
        (∫ x in (0 : ℝ)..(w * d1 ^ 2), ProbabilityTheory.gammaPDFReal ka θ⁻¹ x) := by
  set c : ℝ := w * d1 ^ 2
  have hc : 0 < c := by positivity
  have ha : (0 : ℝ) < (ka : ℝ) := Nat.cast_pos.mpr hka
  have hb : (0 : ℝ) < (kb : ℝ) := Nat.cast_pos.mpr hkb
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hIoi : (∫ y in Set.Ioi c, ProbabilityTheory.gammaPDFReal kb θ⁻¹ y) =
      1 - TauCeti.regularizedGamma kb (c / θ) := by
    rw [setIntegral_gammaPDFReal hb hr measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gammaMeasure hb hr c, inv_mul_eq_div]
  have h0c : (∫ x in (0 : ℝ)..c, ProbabilityTheory.gammaPDFReal ka θ⁻¹ x) =
      TauCeti.regularizedGamma ka (c / θ) := by
    rw [intervalIntegral_gammaPDFReal ha hr hc.le, mul_zero,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero, inv_mul_eq_div]
  let coeff : ℕ → ℕ → ℝ := fun mu nu ↦
    (Real.exp (-(c / θ)) / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
      (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
      ((mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * c ^ nu)
  let poly : ℝ → ℝ := fun y ↦
    ∑ mu ∈ Finset.range ka, ∑ nu ∈ Finset.range (mu + 1), coeff mu nu * y ^ (kb - 1 + (mu - nu))
  have hgam := gamma_nat_eq_sub_one_factorial hkb
  have hcongr :
      ∀ y ∈ Set.uIcc (0 : ℝ) c,
        ProbabilityTheory.gammaPDFReal kb θ⁻¹ y *
            (∫ x in (c - y)..c, ProbabilityTheory.gammaPDFReal ka θ⁻¹ x) =
          ProbabilityTheory.gammaPDFReal kb θ⁻¹ y *
            (TauCeti.regularizedGamma ka (c / θ) - 1) + poly y := by
    rw [Set.uIcc_of_le hc.le]
    intro y hy
    have hreg := TauCeti.regularizedGamma_natCast
      (Nat.pos_iff_ne_zero.mp hka) (x := (c - y) / θ) (by positivity [hy.2])
    rw [intervalIntegral_gammaPDFReal ha hr (by linarith [hy.1]), inv_mul_eq_div, inv_mul_eq_div,
      hreg]
    have hsplit :
        ProbabilityTheory.gammaPDFReal kb θ⁻¹ y *
            (TauCeti.regularizedGamma ka (c / θ) -
              (1 - Real.exp (-((c - y) / θ)) *
                ∑ mu ∈ Finset.range ka, ((c - y) / θ) ^ mu / (mu.factorial : ℝ))) =
          ProbabilityTheory.gammaPDFReal kb θ⁻¹ y * (TauCeti.regularizedGamma ka (c / θ) - 1) +
            ProbabilityTheory.gammaPDFReal kb θ⁻¹ y * Real.exp (-((c - y) / θ)) *
              ∑ mu ∈ Finset.range ka, ((c - y) / θ) ^ mu / (mu.factorial : ℝ) := by ring
    rw [hsplit]
    congr 1
    rw [TauCeti.Probability.gammaPDFReal_nat_eq hkb hy.1, ← hgam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    have hbin : (c - y) ^ mu = ∑ nu ∈ Finset.range (mu + 1),
        (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * c ^ nu * y ^ (mu - nu) := by
      have h0 : (c - y) ^ mu = ∑ nu ∈ Finset.range (mu + 1),
          c ^ nu * (-y) ^ (mu - nu) * (mu.choose nu : ℝ) := by
        simpa [sub_eq_add_neg] using add_pow c (-y) mu
      rw [h0]
      exact Finset.sum_congr rfl fun nu _ ↦ by
        rw [show (-y) = (-1 : ℝ) * y by ring, mul_pow]; ring
    rw [div_pow, hbin, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    have hexp : Real.exp (-(θ⁻¹ * y)) * Real.exp (-((c - y) / θ)) = Real.exp (-(c / θ)) := by
      rw [← Real.exp_add]; congr 1; have hθ0 : θ ≠ 0 := hθ.ne'; field_simp; ring
    dsimp only [coeff]
    rw [← hexp, ← (pow_add y (kb - 1) (mu - nu)).symm, inv_pow]
    ring
  have hint1 : IntervalIntegrable (fun y ↦ ProbabilityTheory.gammaPDFReal kb θ⁻¹ y *
      (TauCeti.regularizedGamma ka (c / θ) - 1)) volume 0 c :=
    (TauCeti.Probability.integrable_gammaPDFReal hb hr).intervalIntegrable.mul_const _
  have hint2 : IntervalIntegrable poly volume 0 c :=
    (by dsimp only [poly]; fun_prop : Continuous poly).intervalIntegrable 0 c
  have hpoly_int :
      (∫ y in (0 : ℝ)..c, poly y) =
        (Real.exp (-(c / θ)) / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
          ∑ mu ∈ Finset.range ka, (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
            ∑ nu ∈ Finset.range (mu + 1), (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) *
              c ^ (kb + mu) / (kb + mu - nu : ℝ) := by
    dsimp only [poly]
    rw [intervalIntegral.integral_finsetSum fun mu _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun nu _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 c, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nu hnu ↦ ?_
    have hnu_le : nu ≤ mu := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnu)
    rw [intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hden : ((kb - 1 + (mu - nu) : ℕ) : ℝ) + 1 = (kb + mu - nu : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hnu_le, Nat.cast_sub hkb, Nat.cast_one]; ring
    have hcpow : c ^ nu * c ^ (kb - 1 + (mu - nu) + 1) = c ^ (kb + mu) := by
      rw [← pow_add, show nu + (kb - 1 + (mu - nu) + 1) = kb + mu by omega]
    dsimp only [coeff]
    rw [hden, ← hcpow]
    ring
  have h0c_b : (∫ y in (0 : ℝ)..c, ProbabilityTheory.gammaPDFReal kb θ⁻¹ y) =
      TauCeti.regularizedGamma kb (c / θ) := by
    rw [intervalIntegral_gammaPDFReal hb hr hc.le, mul_zero,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero, inv_mul_eq_div]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_mul_const, h0c_b, hpoly_int, hIoi, h0c,
    conditionedRoundSuccessFormula_def, TauCeti.regularizedGamma_eq_div,
    TauCeti.regularizedGamma_eq_div]
  ring

/-- Regularized-Gamma difference evaluation of the conditioned 2D Gamma integral. -/
theorem conditionedRoundSuccess_integral_eq_sub {θ w d1 : ℝ} {ka kb : ℕ}
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (hθ : 0 < θ) (hw : 0 < w) (hd1 : 0 < d1) :
    (∫ y in (0 : ℝ)..(w * d1 ^ 2),
      ProbabilityTheory.gammaPDFReal kb θ⁻¹ y *
        (∫ x in (w * d1 ^ 2 - y)..(w * d1 ^ 2), ProbabilityTheory.gammaPDFReal ka θ⁻¹ x)) +
    (∫ y in Set.Ioi (w * d1 ^ 2), ProbabilityTheory.gammaPDFReal kb θ⁻¹ y) *
      (∫ x in (0 : ℝ)..(w * d1 ^ 2), ProbabilityTheory.gammaPDFReal ka θ⁻¹ x) =
      TauCeti.regularizedGamma ka (w * d1 ^ 2 / θ) -
        TauCeti.regularizedGamma (ka + kb) (w * d1 ^ 2 / θ) := by
  rw [← conditionedRoundSuccess_eq_integral hka hkb hθ hw hd1,
    conditionedRoundSuccessFormula_eq_sub hkb hθ hw.le]

/-- Counterexample to the literal Eq. (31) (`\label{psuc}`) expression omitting `d₁²`: at
`(θ, w, d₁, k_a, k_b) = (1, 1, 2, 1, 1)`, the printed formula evaluates to `e⁻⁴` whereas the
conditioned Gamma integral evaluates to `4 e⁻⁴`. -/
theorem conditionedRoundSuccess_paperTypo_ne :
    paperConditionedRoundSuccessFormula 1 1 2 1 1 ≠
      conditionedRoundSuccessFormula 1 1 2 1 1 := by
  rw [paperConditionedRoundSuccessFormula_def, conditionedRoundSuccessFormula_def]
  simp only [Nat.cast_one, one_mul, div_one, pow_one, mul_one, zero_add, Finset.range_one,
    Finset.sum_singleton, sub_self, pow_zero, Nat.choose_self, Nat.factorial_zero, Real.Gamma_one]
  intro h
  norm_num at h

/-- Direct counterexample showing that the literal printed expression
`paperConditionedRoundSuccessFormula` differs from the conditioned 2D Gamma probability integral
at `(θ, w, d₁, k_a, k_b) = (1, 1, 2, 1, 1)`. -/
theorem paperConditionedRoundSuccessFormula_ne_integral :
    paperConditionedRoundSuccessFormula 1 1 2 1 1 ≠
      (∫ y in (0 : ℝ)..(1 * 2 ^ 2),
        ProbabilityTheory.gammaPDFReal (1 : ℕ) (1 : ℝ)⁻¹ y *
          (∫ x in (1 * 2 ^ 2 - y)..(1 * 2 ^ 2),
            ProbabilityTheory.gammaPDFReal (1 : ℕ) (1 : ℝ)⁻¹ x)) +
      (∫ y in Set.Ioi (1 * 2 ^ 2), ProbabilityTheory.gammaPDFReal (1 : ℕ) (1 : ℝ)⁻¹ y) *
        (∫ x in (0 : ℝ)..(1 * 2 ^ 2),
          ProbabilityTheory.gammaPDFReal (1 : ℕ) (1 : ℝ)⁻¹ x) := by
  rw [← conditionedRoundSuccess_eq_integral (ka := 1) (kb := 1)
    le_rfl le_rfl zero_lt_one zero_lt_one zero_lt_two]
  exact conditionedRoundSuccess_paperTypo_ne

private lemma continuousOn_inv_Icc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn Inv.inv (Set.Icc a b) :=
  continuousOn_inv₀.mono fun _ hy ↦ (ha.trans_le hy.1).ne'

private lemma integral_erlang_mul_invSq {R h θ w : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) (K : ℕ) :
    (∫ y in (h ^ 2 + R ^ 2)⁻¹..(h ^ 2)⁻¹,
      (Real.exp (-(w * y⁻¹ / θ)) *
        ∑ i ∈ Finset.range K, (w * y⁻¹ / θ) ^ i / (i.factorial : ℝ)) *
        (1 / (y * R) ^ 2)) =
      coverageProbFormula R h θ w K := by
  let a : ℝ := (h ^ 2 + R ^ 2)⁻¹
  let b : ℝ := (h ^ 2)⁻¹
  let c : ℝ := w / θ
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := inv_anti₀ (by positivity) (by linarith [sq_nonneg R])
  have hc : 0 < c := div_pos hw hθ
  have hinv := continuousOn_inv_Icc (b := b) ha0
  let term : ℕ → ℝ → ℝ := fun i y ↦
    (1 / R ^ 2 * (c ^ i / (i.factorial : ℝ))) * (y⁻¹ ^ (i + 2) * Real.exp (-(c * y⁻¹)))
  have hsum_eq : ∀ y ∈ Set.uIcc a b,
      (Real.exp (-(w * y⁻¹ / θ)) *
        ∑ i ∈ Finset.range K, (w * y⁻¹ / θ) ^ i / (i.factorial : ℝ)) *
        (1 / (y * R) ^ 2) = ∑ i ∈ Finset.range K, term i y := by
    rw [Set.uIcc_of_le hab]
    intro y _
    rw [show w * y⁻¹ / θ = c * y⁻¹ by simp only [c]; ring, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [term]
    rw [mul_pow, pow_add]
    simp only [one_div, mul_inv, mul_pow]
    ring
  have hker_cont (i : ℕ) :
      ContinuousOn (fun y : ℝ ↦ y⁻¹ ^ (i + 2) * Real.exp (-(c * y⁻¹))) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (hinv.pow (i + 2)).mul (ContinuousOn.rexp (continuousOn_const.mul hinv).neg)
  have hterm_int : ∀ i ∈ Finset.range K, IntervalIntegrable (term i) volume a b := fun i _ ↦
    (continuousOn_const.mul (hker_cont i)).intervalIntegrable
  rw [intervalIntegral.integral_congr hsum_eq, intervalIntegral.integral_finsetSum hterm_int,
    coverageProbFormula_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun y ↦
    -(c ^ (i + 1))⁻¹ * TauCeti.lowerIncompleteGamma ((i + 1 : ℕ) : ℝ) (c * y⁻¹)
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt F (y⁻¹ ^ (i + 2) * Real.exp (-(c * y⁻¹))) y := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    have hy0 : 0 < y := ha0.trans_le hy.1
    have hG := TauCeti.hasDerivAt_lowerIncompleteGamma
      (Nat.cast_pos.mpr (Nat.succ_pos i)) (mul_pos hc (inv_pos.mpr hy0))
    have harg : HasDerivAt (fun u : ℝ ↦ c * u⁻¹) (-(c * y⁻¹ ^ 2)) y := by
      simpa [neg_mul, inv_pow] using (hasDerivAt_inv hy0.ne').const_mul c
    refine ((hG.comp y harg).const_mul (-(c ^ (i + 1))⁻¹)).congr_deriv ?_
    have hexp : ((i + 1 : ℕ) : ℝ) - 1 = (i : ℝ) := by push_cast; ring
    have hy0' : y ≠ 0 := hy0.ne'
    have hc0 : c ≠ 0 := hc.ne'
    rw [hexp, Real.rpow_natCast, mul_pow, pow_succ]
    simp only [inv_pow]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hker_cont i).intervalIntegrable]
  dsimp only [F]
  rw [show c * a⁻¹ = (h ^ 2 + R ^ 2) / θ * w by simp only [c, a, inv_inv]; ring,
    show c * b⁻¹ = h ^ 2 / θ * w by simp only [c, b, inv_inv]; ring]
  have hR0 : R ≠ 0 := hR.ne'
  have hw0 : w ≠ 0 := hw.ne'
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hfac0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  dsimp only [c]
  rw [pow_succ (w / θ) i]
  field_simp
  ring

/-- Deconditioning integral (Eq. (32), `\label{psuc2}`): integrating
`conditionedRoundSuccessFormula` at `d₁ = √(y⁻¹)` against the inverse-squared distance density
`invSqDistPDF R h` over `[(h² + R²)⁻¹, (h²)⁻¹]` recovers `ccRoundSuccessFormula R h θ w l kHat`
for `2 ≤ l`. -/
theorem deconditionedRoundSuccess_eq {R h θ w : ℝ} {l kHat : ℕ}
    (hl : 2 ≤ l) (hk : 1 ≤ kHat) (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) :
    (∫ y in (h ^ 2 + R ^ 2)⁻¹..(h ^ 2)⁻¹,
      conditionedRoundSuccessFormula θ w (√(y⁻¹)) ((l - 1) * kHat) kHat *
        invSqDistPDF R h y) =
      ccRoundSuccessFormula R h θ w l kHat := by
  let a : ℝ := (h ^ 2 + R ^ 2)⁻¹
  let b : ℝ := (h ^ 2)⁻¹
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := inv_anti₀ (by positivity) (by linarith [sq_nonneg R])
  have hka : 1 ≤ (l - 1) * kHat := Nat.mul_pos (Nat.sub_pos_of_lt hl) hk
  have hlkb : 1 ≤ l * kHat := Nat.mul_pos (by omega) hk
  let E : ℕ → ℝ → ℝ := fun K y ↦
    (Real.exp (-(w * y⁻¹ / θ)) *
      ∑ i ∈ Finset.range K, (w * y⁻¹ / θ) ^ i / (i.factorial : ℝ)) *
      (1 / (y * R) ^ 2)
  have hcongr :
      ∀ y ∈ Set.uIcc a b,
        conditionedRoundSuccessFormula θ w (√(y⁻¹)) ((l - 1) * kHat) kHat *
            invSqDistPDF R h y =
          E (l * kHat) y - E ((l - 1) * kHat) y := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    have hy0 : 0 < y := ha0.trans_le hy.1
    have harg_nn : 0 ≤ w * y⁻¹ / θ := by positivity
    rw [conditionedRoundSuccessFormula_eq_sub hk hθ hw.le,
      Real.sq_sqrt (inv_nonneg.mpr hy0.le), invSqDistPDF_of_mem hy.1 hy.2,
      ← Nat.cast_add, show (l - 1) * kHat + kHat = l * kHat by
        rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left kHat (by omega))],
      TauCeti.regularizedGamma_natCast (Nat.pos_iff_ne_zero.mp hka) harg_nn,
      TauCeti.regularizedGamma_natCast (Nat.pos_iff_ne_zero.mp hlkb) harg_nn]
    dsimp only [E]
    ring
  have hint_E (K : ℕ) : IntervalIntegrable (E K) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hinv := continuousOn_inv_Icc (b := b) ha0
    have harg : ContinuousOn (fun y : ℝ ↦ w * y⁻¹ / θ) (Set.Icc a b) :=
      (continuousOn_const.mul hinv).div_const θ
    have hsum : ContinuousOn
        (fun y : ℝ ↦ ∑ i ∈ Finset.range K, (w * y⁻¹ / θ) ^ i / (i.factorial : ℝ))
        (Set.Icc a b) := by
      induction K with
      | zero => simp [continuousOn_const]
      | succ k ih => simp_rw [Finset.sum_range_succ]; exact ih.add ((harg.pow k).div_const _)
    have hden : ContinuousOn (fun y : ℝ ↦ 1 / (y * R) ^ 2) (Set.Icc a b) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun y hy ↦
        pow_ne_zero 2 (mul_ne_zero (ha0.trans_le hy.1).ne' hR.ne')
    exact ((ContinuousOn.rexp harg.neg).mul hsum).mul hden
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (hint_E (l * kHat)) (hint_E ((l - 1) * kHat)),
    integral_erlang_mul_invSq hR hh hθ hw (l * kHat),
    integral_erlang_mul_invSq hR hh hθ hw ((l - 1) * kHat),
    ← ccCoverageProbFormula_def, ← ccCoverageProbFormula_def,
    ← ccRoundSuccessFormula_eq_sub hl hk hR hθ hw]

/-! ### 3. Theorem 1 and Remark 1 on the RIS Channel Space -/

private lemma ae_ccInstSNR_mono {R h θ γt C0 G d0 d2 : ℝ} {L l kHat N : ℕ}
    (hR : 0 < R) (hθ : 0 < θ) (hγt : 0 < γt) (hC0 : 0 < C0) (hG : 0 < G)
    (hl : 2 ≤ l) (hlL : l ≤ L) (hk : 1 ≤ kHat) :
    ∀ᵐ ω ∂risChannelMeasure R L kHat θ,
      ccInstSNR γt C0 G N d0 d2 h (l - 1) ω ≤ ccInstSNR γt C0 G N d0 d2 h l ω := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  let Qpi : Measure (Fin L → ℝ) :=
    Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹
  let _ : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
  let j₀ : Fin L := ⟨l - 1, by omega⟩
  have hmp :
      MeasurePreserving (fun ω : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ) ↦ ω.2 j₀)
        (P.prod Qpi) (ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) :=
    (measurePreserving_eval (fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹)
      j₀).comp measurePreserving_snd
  have hae_pos : ∀ᵐ ω ∂risChannelMeasure R L kHat θ, 0 < ω.2 j₀ := by
    rw [risChannelMeasure_def]
    refine ae_of_ae_map (by fun_prop : Measurable
      fun ω : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ) ↦ ω.2 j₀).aemeasurable ?_
    rw [hmp.map_eq]
    exact TauCeti.Probability.ae_pos_gammaMeasure (kHat : ℝ) θ⁻¹
  filter_upwards [hae_pos] with ω hω
  rw [ccInstSNR_def, ccInstSNR_def, instSNR_def, instSNR_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hl_eq : l = (l - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ l)).symm
  have hsum_eq :
      (∑ i ∈ Finset.Iio l, if hi : i < L then ω.2 ⟨i, hi⟩ else 0) =
        (∑ i ∈ Finset.Iio (l - 1), if hi : i < L then ω.2 ⟨i, hi⟩ else 0) + ω.2 j₀ := by
    conv_lhs => rw [hl_eq]
    rw [Nat.Iio_eq_range, Finset.sum_range_succ, Nat.Iio_eq_range,
      dite_eq_left (by omega : l - 1 < L)]
  linarith

private lemma ccInstSNR_measure_eq_zero {R h θ γthr γt C0 G d0 d2 : ℝ} {L m kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγt : 0 < γt) (hC0 : 0 < C0) (hG : 0 < G)
    (hd0 : 0 < d0) (hd2 : 0 < d2) (hm : 1 ≤ m) (hmL : m ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ)
      {ω | ccInstSNR γt C0 G N d0 d2 h m ω = γthr} = 0 := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  let Qpi : Measure (Fin L → ℝ) :=
    Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹
  let _ : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
  let E₀ : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :=
    {ω | ccInstSNR γt C0 G N d0 d2 h m ω = γthr}
  have hE₀_meas : MeasurableSet E₀ :=
    (measurableSet_singleton γthr).preimage (measurable_ccInstSNR γt C0 G N d0 d2 h m L)
  let S : (Fin L → ℝ) → ℝ := fun v ↦ ∑ i ∈ Finset.Iio m, if hi : i < L then v ⟨i, hi⟩ else 0
  have hS_law := hasLaw_ccChannelSum hm hmL hk hθ
  rw [risChannelMeasure_def, Measure.prod_apply hE₀_meas]
  have hzero : ∀ p : EuclideanSpace ℝ (Fin 2), Qpi (Prod.mk p ⁻¹' E₀) = 0 := by
    intro p
    let cp : ℝ := γt * C0 * G * (N : ℝ) ^ 2 * (d0 / (sensorUavDist h p * d2)) ^ 2
    have hd1 : 0 < sensorUavDist h p := hh.trans_le (le_sensorUavDist hh.le p)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hcp : cp ≠ 0 := by positivity
    have hpre : Prod.mk p ⁻¹' E₀ = S ⁻¹' {γthr / cp} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, E₀, ccInstSNR_def,
        instSNR_def]
      change cp * S v = γthr ↔ S v = γthr / cp
      rw [mul_comm, eq_div_iff hcp]
    rw [hpre, ← Measure.map_apply (by fun_prop : Measurable S) (measurableSet_singleton _),
      hS_law.map_eq, measure_singleton]
  rw [lintegral_congr hzero, lintegral_zero]

/-- **Theorem 1** (Section III-C, Eq. (26) `\label{psucL}`): for `2 ≤ l ≤ L` and `1 ≤ kHat`,
the probability that decoding succeeds on the `l`-th Code Combining round equals
`ccRoundSuccessFormula R h θ w l kHat`. -/
theorem ccRoundSuccessProb_eq {R h θ γthr γt C0 G d0 d2 : ℝ} {L l kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hl : 2 ≤ l) (hlL : l ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ).real
        {ω | ccInstSNR γt C0 G N d0 d2 h (l - 1) ω ≤ γthr ∧
          γthr ≤ ccInstSNR γt C0 G N d0 d2 h l ω} =
      ccRoundSuccessFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) l kHat := by
  let μ := risChannelMeasure R L kHat θ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_risChannelMeasure hR hk hθ
  let A := ccInstSNR γt C0 G N d0 d2 h (l - 1) (L := L)
  let B := ccInstSNR γt C0 G N d0 d2 h l (L := L)
  let E_round : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) := {ω | A ω ≤ γthr ∧ γthr ≤ B ω}
  let E_B : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) := {ω | γthr ≤ B ω}
  let E_A : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) := {ω | γthr ≤ A ω}
  have hE_round_meas : MeasurableSet E_round :=
    (measurableSet_le (measurable_ccInstSNR γt C0 G N d0 d2 h (l - 1) L) measurable_const).inter
      (measurableSet_le measurable_const (measurable_ccInstSNR γt C0 G N d0 d2 h l L))
  have hE_B_meas : MeasurableSet E_B :=
    measurableSet_le measurable_const (measurable_ccInstSNR γt C0 G N d0 d2 h l L)
  have hE_A_meas : MeasurableSet E_A :=
    measurableSet_le measurable_const (measurable_ccInstSNR γt C0 G N d0 d2 h (l - 1) L)
  have hAB : ∀ᵐ ω ∂μ, A ω ≤ B ω := ae_ccInstSNR_mono hR hθ hγt hC0 hG hl hlL hk
  have hAne : ∀ᵐ ω ∂μ, A ω ≠ γthr := by
    rw [ae_iff]
    have h0 := ccInstSNR_measure_eq_zero (γthr := γthr) hR hh hθ hγt hC0 hG hd0 hd2
      (by omega : 1 ≤ l - 1) (by omega : l - 1 ≤ L) hk hN
    convert h0 using 2; ext ω; simp [A]
  have hae_ind :
      E_round.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ]
        fun ω ↦ E_B.indicator (fun _ ↦ (1 : ℝ)) ω - E_A.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hAB, hAne] with ω hle hne
    by_cases hA : γthr ≤ A ω <;> by_cases hB : γthr ≤ B ω
    · simp [E_round, E_B, E_A, hA, hB, not_le.mpr (lt_of_le_of_ne hA hne.symm)]
    · exact absurd (hA.trans hle) hB
    · simp [E_round, E_B, E_A, hA, hB, (not_le.mp hA).le]
    · simp [E_round, E_B, E_A, hA, hB]
  have hdiff : μ.real E_round = μ.real E_B - μ.real E_A := by
    rw [← mul_one (μ.real E_round), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) hE_round_meas,
      integral_congr_ae hae_ind,
      integral_sub ((integrable_const (1 : ℝ)).indicator hE_B_meas)
        ((integrable_const (1 : ℝ)).indicator hE_A_meas),
      integral_indicator_const (1 : ℝ) hE_B_meas, integral_indicator_const (1 : ℝ) hE_A_meas,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  change μ.real E_round = _
  rw [hdiff,
    ccCoverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 (by omega : 1 ≤ l) hlL hk hN,
    ccCoverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2
      (by omega : 1 ≤ l - 1) (by omega : l - 1 ≤ L) hk hN,
    ← ccRoundSuccessFormula_eq_sub hl hk hR hθ (by rw [snrThresholdParam_def]; positivity)]

/-- Unified Code Combining round-success theorem for all `1 ≤ l ≤ L` using
`ccRoundSuccessFormulaRepaired`. -/
theorem ccRoundSuccessProb_repaired_eq {R h θ γthr γt C0 G d0 d2 : ℝ} {L l kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hl : 1 ≤ l) (hlL : l ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ).real
        {ω | ccInstSNR γt C0 G N d0 d2 h (l - 1) ω ≤ γthr ∧
          γthr ≤ ccInstSNR γt C0 G N d0 d2 h l ω} =
      ccRoundSuccessFormulaRepaired R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) l kHat := by
  rcases eq_or_lt_of_le hl with rfl | hl2
  · have hset :
        {ω : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ) |
            ccInstSNR γt C0 G N d0 d2 h (1 - 1) ω ≤ γthr ∧
              γthr ≤ ccInstSNR γt C0 G N d0 d2 h 1 ω} =
          {ω : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ) |
            γthr ≤ ccInstSNR γt C0 G N d0 d2 h 1 ω} := by ext ω; simp [hγthr.le]
    rw [hset, coverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hlL hk hN,
      ccRoundSuccessFormulaRepaired_one]
  · rw [ccRoundSuccessProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hl2 hlL hk hN,
      ccRoundSuccessFormulaRepaired_eq_of_two_le _ _ _ _ hl2 hk]

/-- **Remark 1** (`l = 1`): for a single transmission round, the round-success probability equals
the single-round coverage probability `coverageProbFormula`. -/
theorem ccRoundSuccessProb_one {R h θ γthr γt C0 G d0 d2 : ℝ} {L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ).real {ω | γthr ≤ ccInstSNR γt C0 G N d0 d2 h 1 ω} =
      coverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) kHat :=
  coverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hL hk hN

/-- **Remark 1** (`l = 1`, repaired formula form): for a single transmission round, the
round-success probability equals `ccRoundSuccessFormulaRepaired R h θ w 1 kHat`. -/
theorem ccRoundSuccessProb_one_repaired {R h θ γthr γt C0 G d0 d2 : ℝ} {L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ).real {ω | γthr ≤ ccInstSNR γt C0 G N d0 d2 h 1 ω} =
      ccRoundSuccessFormulaRepaired R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) 1 kHat := by
  rw [ccRoundSuccessProb_one hR hh hθ hγthr hγt hC0 hG hd0 hd2 hL hk hN,
    ccRoundSuccessFormulaRepaired_one]

/-- Nonnegativity of `ccRoundSuccessFormula` for `2 ≤ l`, `1 ≤ kHat`, and positive parameters. -/
theorem ccRoundSuccessFormula_nonneg {R h θ w : ℝ} {l kHat : ℕ}
    (hl : 2 ≤ l) (hk : 1 ≤ kHat) (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) :
    0 ≤ ccRoundSuccessFormula R h θ w l kHat := by
  rw [ccRoundSuccessFormula_eq_sub hl hk hR hθ hw, sub_nonneg]
  exact ccCoverageProbFormula_mono_round hR hθ hw (by omega : l - 1 ≤ l)

/-- Upper bound `ccRoundSuccessFormula ≤ 1` for `2 ≤ l`, `1 ≤ kHat`, and positive parameters. -/
theorem ccRoundSuccessFormula_le_one {R h θ w : ℝ} {l kHat : ℕ}
    (hl : 2 ≤ l) (hk : 1 ≤ kHat) (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) :
    ccRoundSuccessFormula R h θ w l kHat ≤ 1 := by
  rw [ccRoundSuccessFormula_eq_sub hl hk hR hθ hw]
  have h1 := ccCoverageProbFormula_le_one hR hh hθ hw (l := l) (kHat := kHat)
  have h2 := ccCoverageProbFormula_nonneg (h := h) hR hθ hw (l := l - 1) (kHat := kHat)
  linarith

/-- Nonnegativity of `ccRoundSuccessFormulaRepaired` for `1 ≤ l`, `1 ≤ kHat`, and positive
parameters. -/
theorem ccRoundSuccessFormulaRepaired_nonneg {R h θ w : ℝ} {l kHat : ℕ}
    (hl : 1 ≤ l) (hk : 1 ≤ kHat) (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) :
    0 ≤ ccRoundSuccessFormulaRepaired R h θ w l kHat := by
  rw [ccRoundSuccessFormulaRepaired_eq_sub hl hk hR hθ hw, sub_nonneg]
  exact ccCoverageProbFormula_mono_round hR hθ hw (by omega : l - 1 ≤ l)

/-- Upper bound `ccRoundSuccessFormulaRepaired ≤ 1` for `1 ≤ l`, `1 ≤ kHat`, and positive
parameters. -/
theorem ccRoundSuccessFormulaRepaired_le_one {R h θ w : ℝ} {l kHat : ℕ}
    (hl : 1 ≤ l) (hk : 1 ≤ kHat) (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) :
    ccRoundSuccessFormulaRepaired R h θ w l kHat ≤ 1 := by
  rw [ccRoundSuccessFormulaRepaired_eq_sub hl hk hR hθ hw]
  have h1 := ccCoverageProbFormula_le_one hR hh hθ hw (l := l) (kHat := kHat)
  have h2 := ccCoverageProbFormula_nonneg (h := h) hR hθ hw (l := l - 1) (kHat := kHat)
  linarith

end Papers.arxiv_2208_06016
