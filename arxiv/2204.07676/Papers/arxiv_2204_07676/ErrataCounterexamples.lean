module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.FrequentCLT
public import Papers.arxiv_2204_07676.FrequentMeans
public import Papers.arxiv_2204_07676.MomentLimits
public import Papers.arxiv_2204_07676.PatternOccurrences
public import Papers.arxiv_2204_07676.TridentCherry

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Papers.arxiv_2204_07676.FrequentRecurrence
import Papers.arxiv_2204_07676.LimitTheorems
import Papers.arxiv_2204_07676.PatternOccurrences2
import Papers.arxiv_2204_07676.PatternOccurrences3
import Papers.arxiv_2204_07676.PatternOccurrences4
import Papers.arxiv_2204_07676.PatternOccurrences5
import Papers.arxiv_2204_07676.PatternOccurrences6
import Papers.arxiv_2204_07676.PatternOccurrences6b
import Papers.arxiv_2204_07676.PatternOccurrences7
import Papers.arxiv_2204_07676.PatternOccurrences8
import Papers.arxiv_2204_07676.PatternOccurrences9
import Papers.arxiv_2204_07676.PatternOccurrences9b

/-!
# Domain Non-Vacuity Witnesses and Formal Source-Errata Counterexamples

Constructs explicit non-degenerate ranked tree-child network witnesses on `RankedTreeChildNetwork n`
(satisfying `PhylogeneticNetwork.IsTreeChild`, `PhylogeneticNetwork.IsRankable`, positive uniform
`rtcMeasure` mass, and positive graph-theoretic `fringeOccurrenceCount` for every concrete pattern
of heights `1`, `2`, and overlapping `3`) and formalizes compiling counterexamples disproving the
two statement discrepancies in `pattern-RTCN-sub.tex`
(`arXiv:2204.07676v1`) under all standing paper assumptions:

1. **Lemma 8,  (line 605)**: the printed closed form `printedTau n` divides by
   `(n - 7)` at `n = 7` (where the true expectation on `RankedTreeChildNetwork 7` is `19 / 1350`)
   and differs strictly from `E[Y_n]` on `RankedTreeChildNetwork n` for every `n ≥ 8` (`278 / 11025`
   at `n = 8`) due to the omitted `-66905671 n^2` term and reversed sign on `66128140 n`.
2. **Proposition 3,  (line 753)**: under the printed `1 / n` scaling, the
   centered vector `(1 / n) • (Y_n - τ_n, X_n - ρ_n, T_n - μ_n)` on `RankedTreeChildNetwork n`
   converges in distribution to `Measure.dirac 0`, which is strictly distinct from
   `multivariateGaussian 0 sigmaC1`, so weak convergence to `N(0, sigmaC1)` under `1 / n` scaling
   is false (fixed by `1 / √n` in `proposition3_c1_trivariate_clt`).

## Main declarations

* `Papers.arxiv_2204_07676.witnessCherryTrident_valid`,
  `Papers.arxiv_2204_07676.witnessOverlapB1_valid`,
  `Papers.arxiv_2204_07676.witnessSporadicB2toB5_valid`,
  `Papers.arxiv_2204_07676.witnessOverlapC1_valid`,
  `Papers.arxiv_2204_07676.witnessOverlapC2_valid`.
* `Papers.arxiv_2204_07676.printedTau`,
  `Papers.arxiv_2204_07676.printedTau_seven_ne_rtcExpectation`,
  `Papers.arxiv_2204_07676.printedTau_eight_ne_rtcExpectation`,
  `Papers.arxiv_2204_07676.printedTau_ge_eight_ne_rtcExpectation`.
* `Papers.arxiv_2204_07676.proposition3_invN_scaling_tendsto_dirac_zero`,
  `Papers.arxiv_2204_07676.multivariateGaussian_sigmaC1_ne_dirac_zero`,
  `Papers.arxiv_2204_07676.proposition3_invN_scaling_not_tendsto_gaussian`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`):
Section 3 (`Lemma 8`, , line 605; `Proposition 3`, , line 753).

## Formalization Notes

Documents and disproves the printed closed form  (line 605) and printed `1 / n`
scaling in `Proposition 3` (, line 753).
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory WithLp
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Intended-Domain Non-Vacuity Witnesses on `RankedTreeChildNetwork` -/

private lemma rtcMeasure_singleton_pos {n : NatGe2} (R : RankedTreeChildNetwork n.1) :
    0 < (rtcMeasure n).real {R} := by
  have _ := RankedTreeChildNetwork.nonempty_of_two_le n.2
  rw [Measure.real, rtcMeasure_def,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.card_univ, inv_pos]
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- Forward history with `3` leaves exhibiting `(a-i)` (`cherryCount = 1`, `countA1 = 1`). -/
def witnessA1History : ForwardHistory 3 := .step .init (0, 0)

/-- Forward history with `3` leaves exhibiting `(a-ii)` (`tridentCount = 1`, `countA2 = 1`). -/
def witnessA2History : ForwardHistory 3 := .step .init (0, 1)

/-- Forward history with `4` leaves exhibiting `(b-ii)`. -/
def witnessB2History : ForwardHistory 4 := .step (.step .init (0, 1)) (0, 0)

/-- Forward history with `4` leaves exhibiting `(b-iii)`. -/
def witnessB3History : ForwardHistory 4 := .step (.step .init (0, 1)) (2, 2)

/-- Forward history with `4` leaves exhibiting `(b-iv)`. -/
def witnessB4History : ForwardHistory 4 := .step (.step .init (0, 1)) (0, 2)

/-- Forward history with `4` leaves exhibiting `(b-v)`. -/
def witnessB5History : ForwardHistory 4 := .step (.step .init (0, 1)) (0, 1)

/-- Forward history with `5` leaves realizing a cherry and a trident simultaneously. -/
def witnessCherryTridentHistory : ForwardHistory 5 :=
  .step (.step (.step .init (0, 0)) (1, 1)) (0, 2)

/-- Forward history with `5` leaves realizing overlapping `(b-i)` (`overlapB1Pattern`, `patternB1`,
and `tridentPattern`). -/
def witnessOverlapB1History : ForwardHistory 5 :=
  .step (.step (.step .init (0, 0)) (1, 1)) (0, 1)

private def witnessPreC : ForwardHistory 6 :=
  .step (.step (.step (.step .init (0, 0)) (1, 1)) (0, 1)) (2, 3)

/-- Forward history with `7` leaves (minimum size) realizing overlapping `(c-i)`. -/
def witnessOverlapC1History : ForwardHistory 7 := .step witnessPreC (0, 2)

/-- Forward history with `7` leaves (minimum size) realizing overlapping `(c-ii)`. -/
def witnessOverlapC2History : ForwardHistory 7 := .step witnessPreC (4, 5)

/-- Ranked tree-child network realizing a cherry and a trident simultaneously (`n = 5`). -/
noncomputable def witnessCherryTridentNetwork : RankedTreeChildNetwork 5 :=
  Quotient.mk (rankedNetworkSetoid 5) (witnessCherryTridentHistory, 1)

/-- Ranked tree-child network realizing overlapping `(b-i)` (`n = 5`). -/
noncomputable def witnessOverlapB1Network : RankedTreeChildNetwork 5 :=
  Quotient.mk (rankedNetworkSetoid 5) (witnessOverlapB1History, 1)

/-- Ranked tree-child network realizing overlapping `(c-i)` (`n = 7`). -/
noncomputable def witnessOverlapC1Network : RankedTreeChildNetwork 7 :=
  Quotient.mk (rankedNetworkSetoid 7) (witnessOverlapC1History, 1)

/-- Ranked tree-child network realizing overlapping `(c-ii)` (`n = 7`). -/
noncomputable def witnessOverlapC2Network : RankedTreeChildNetwork 7 :=
  Quotient.mk (rankedNetworkSetoid 7) (witnessOverlapC2History, 1)

/-- Joint non-vacuity check on `RankedTreeChildNetwork 3` and `RankedTreeChildNetwork 5`: genuine
tree-child rankable networks inhabit `(a-i)`, `(a-ii)`, and simultaneous `cherry`/`trident` counts
with positive `rtcMeasure` probability. -/
theorem witnessCherryTrident_valid :
    witnessCherryTridentHistory.toPhylogeneticNetwork.IsTreeChild ∧
    witnessCherryTridentHistory.toPhylogeneticNetwork.IsRankable ∧
    0 < (rtcMeasure ⟨5, by decide⟩).real {witnessCherryTridentNetwork} ∧
    witnessCherryTridentNetwork.fringeOccurrenceCount cherryPattern = 1 ∧
    witnessCherryTridentNetwork.fringeOccurrenceCount tridentPattern = 1 ∧
    RankedTreeChildNetwork.fringeOccurrenceCount patternA1
      (Quotient.mk (rankedNetworkSetoid 3) (witnessA1History, 1)) = 1 ∧
    RankedTreeChildNetwork.fringeOccurrenceCount patternA2
      (Quotient.mk (rankedNetworkSetoid 3) (witnessA2History, 1)) = 1 := by
  refine ⟨witnessCherryTridentHistory.toPhylogeneticNetwork_isTreeChild,
    witnessCherryTridentHistory.toPhylogeneticNetwork_isRankable,
    rtcMeasure_singleton_pos _, ?_, ?_, ?_, ?_⟩
  · rw [witnessCherryTridentNetwork, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_cherryPattern]; decide
  · rw [witnessCherryTridentNetwork, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_tridentPattern]; decide
  · rw [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternA1]; decide
  · rw [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternA2]; decide

/-- Joint non-vacuity check for `(b-i)` and overlapping height-`3` pattern `overlapB1Pattern` on
`RankedTreeChildNetwork 5`. -/
theorem witnessOverlapB1_valid :
    witnessOverlapB1History.toPhylogeneticNetwork.IsTreeChild ∧
    witnessOverlapB1History.toPhylogeneticNetwork.IsRankable ∧
    0 < (rtcMeasure ⟨5, by decide⟩).real {witnessOverlapB1Network} ∧
    witnessOverlapB1Network.fringeOccurrenceCount overlapB1Pattern = 1 ∧
    witnessOverlapB1Network.fringeOccurrenceCount patternB1 = 2 ∧
    witnessOverlapB1Network.fringeOccurrenceCount tridentPattern = 1 := by
  refine ⟨witnessOverlapB1History.toPhylogeneticNetwork_isTreeChild,
    witnessOverlapB1History.toPhylogeneticNetwork_isRankable,
    rtcMeasure_singleton_pos _, ?_, ?_, ?_⟩
  · rw [witnessOverlapB1Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_overlapB1Pattern]; decide
  · rw [witnessOverlapB1Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternB1]; decide
  · rw [witnessOverlapB1Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_tridentPattern]; decide

/-- Non-vacuity check on `RankedTreeChildNetwork 4` for the non-overlapping sporadic height-`2`
patterns `(b-ii)`, `(b-iii)`, `(b-iv)`, and `(b-v)`. -/
theorem witnessSporadicB2toB5_valid :
    RankedTreeChildNetwork.fringeOccurrenceCount patternB2
      (Quotient.mk (rankedNetworkSetoid 4) (witnessB2History, 1)) = 1 ∧
    RankedTreeChildNetwork.fringeOccurrenceCount patternB3
      (Quotient.mk (rankedNetworkSetoid 4) (witnessB3History, 1)) = 1 ∧
    RankedTreeChildNetwork.fringeOccurrenceCount patternB4
      (Quotient.mk (rankedNetworkSetoid 4) (witnessB4History, 1)) = 1 ∧
    RankedTreeChildNetwork.fringeOccurrenceCount patternB5
      (Quotient.mk (rankedNetworkSetoid 4) (witnessB5History, 1)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternB2]; decide
  · rw [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternB3]; decide
  · rw [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternB4]; decide
  · rw [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternB5]; decide

/-- Non-vacuity check on `RankedTreeChildNetwork 7` for `(c-i)` and `overlapC1Pattern`. -/
theorem witnessOverlapC1_valid :
    witnessOverlapC1History.toPhylogeneticNetwork.IsTreeChild ∧
    witnessOverlapC1History.toPhylogeneticNetwork.IsRankable ∧
    0 < (rtcMeasure ⟨7, by decide⟩).real {witnessOverlapC1Network} ∧
    witnessOverlapC1Network.fringeOccurrenceCount overlapC1Pattern = 1 ∧
    witnessOverlapC1Network.fringeOccurrenceCount patternC1 = 2 ∧
    witnessOverlapC1Network.fringeOccurrenceCount tridentPattern = 1 := by
  refine ⟨witnessOverlapC1History.toPhylogeneticNetwork_isTreeChild,
    witnessOverlapC1History.toPhylogeneticNetwork_isRankable,
    rtcMeasure_singleton_pos _, ?_, ?_, ?_⟩
  · rw [witnessOverlapC1Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_overlapC1Pattern]; decide
  · rw [witnessOverlapC1Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternC1]; decide
  · rw [witnessOverlapC1Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_tridentPattern]; decide

/-- Non-vacuity check on `RankedTreeChildNetwork 7` for `(c-ii)` and `overlapC2Pattern`. -/
theorem witnessOverlapC2_valid :
    witnessOverlapC2History.toPhylogeneticNetwork.IsTreeChild ∧
    witnessOverlapC2History.toPhylogeneticNetwork.IsRankable ∧
    0 < (rtcMeasure ⟨7, by decide⟩).real {witnessOverlapC2Network} ∧
    witnessOverlapC2Network.fringeOccurrenceCount overlapC2Pattern = 1 ∧
    witnessOverlapC2Network.fringeOccurrenceCount patternC2 = 2 ∧
    witnessOverlapC2Network.fringeOccurrenceCount tridentPattern = 1 := by
  refine ⟨witnessOverlapC2History.toPhylogeneticNetwork_isTreeChild,
    witnessOverlapC2History.toPhylogeneticNetwork_isRankable,
    rtcMeasure_singleton_pos _, ?_, ?_, ?_⟩
  · rw [witnessOverlapC2Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_overlapC2Pattern]; decide
  · rw [witnessOverlapC2Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_patternC2]; decide
  · rw [witnessOverlapC2Network, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
      fringeOccurrenceCount_tridentPattern]; decide

/-! ### 2. Counterexample 1: Printed Closed Form  in Lemma 8 (Line 605) -/

/-- Exact rational formula printed for `\tau_n = E[Y_n]` in Lemma 8 (, line 605
of `pattern-RTCN-sub.tex`), which omits `-66905671 n^2`, reverses the sign of `66128140 n`, and
divides by `(n - 7)` at the stated lower bound `n = 7`. -/
noncomputable def printedTau (n : ℕ) : ℝ :=
  (2 * (4290 * (n : ℝ) ^ 7 - 125730 * (n : ℝ) ^ 6 + 1509970 * (n : ℝ) ^ 5 -
      9550275 * (n : ℝ) ^ 4 + 33968326 * (n : ℝ) ^ 3 - 66128140 * (n : ℝ) - 24510098) *
    (n : ℝ)) /
    (1576575 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
      ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7))

private lemma integral_rtcMeasure_overlapC1 {n : ℕ} (hn : 2 ≤ n) :
    ∫ R, (R.fringeOccurrenceCount overlapC1Pattern : ℝ) ∂(rtcMeasure ⟨n, hn⟩) =
      meanOverlapC1 n := by
  rw [integral_rtcMeasure_fringeOccurrenceCount ⟨n, hn⟩ overlapC1Pattern Nat.cast]
  simp_rw [fringeOccurrenceCount_overlapC1Pattern]
  exact (meanOverlapC1_of_two_le hn).symm

/-- **Counterexample 1a (`n = 7`, Lemma 8, , line 605)**: Lemma 8 claims the
formula for `n ≥ 7`, but the printed denominator vanishes at `n = 7` (`printedTau 7 = 0`), whereas
the true expectation on `RankedTreeChildNetwork 7` is `19 / 1350`. -/
theorem printedTau_seven_ne_rtcExpectation :
    printedTau 7 ≠
      ∫ R, (R.fringeOccurrenceCount overlapC1Pattern : ℝ) ∂(rtcMeasure ⟨7, by decide⟩) := by
  rw [integral_rtcMeasure_overlapC1 (by decide), meanOverlapC1_seven]
  norm_num [printedTau]

/-- **Counterexample 1b (`n = 8`, Lemma 8, , line 605)**: even in the nonsingular
range `n ≥ 8`, `printedTau 8` differs strictly from the true expectation `278 / 11025` on
`RankedTreeChildNetwork 8`. -/
theorem printedTau_eight_ne_rtcExpectation :
    printedTau 8 ≠
      ∫ R, (R.fringeOccurrenceCount overlapC1Pattern : ℝ) ∂(rtcMeasure ⟨8, by decide⟩) := by
  rw [integral_rtcMeasure_overlapC1 (by decide), meanOverlapC1_eq_closedForm (by decide)]
  norm_num [printedTau]

/-- **Counterexample 1c (`∀ n ≥ 8`, Lemma 8, , line 605)**: the printed closed
form differs strictly from the true expectation on `RankedTreeChildNetwork n` for **every**
`n ≥ 8`. -/
theorem printedTau_ge_eight_ne_rtcExpectation {n : ℕ} (hn : 8 ≤ n) :
    printedTau n ≠
      ∫ R, (R.fringeOccurrenceCount overlapC1Pattern : ℝ) ∂(rtcMeasure ⟨n, by omega⟩) := by
  rw [integral_rtcMeasure_overlapC1 (by omega), meanOverlapC1_eq_closedForm hn, printedTau]
  intro hEq
  let D : ℝ := 1576575 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
    ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7)
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have h4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  have h5 : (0 : ℝ) < (n : ℝ) - 5 := by linarith
  have h6 : (0 : ℝ) < (n : ℝ) - 6 := by linarith
  have h7 : (0 : ℝ) < (n : ℝ) - 7 := by linarith
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hnum : (2 * (4290 * (n : ℝ) ^ 7 - 125730 * (n : ℝ) ^ 6 + 1509970 * (n : ℝ) ^ 5 -
        9550275 * (n : ℝ) ^ 4 + 33968326 * (n : ℝ) ^ 3 - 66128140 * (n : ℝ) - 24510098) *
      (n : ℝ)) * D = (2 * (4290 * (n : ℝ) ^ 7 - 125730 * (n : ℝ) ^ 6 + 1509970 * (n : ℝ) ^ 5 -
        9550275 * (n : ℝ) ^ 4 + 33968326 * (n : ℝ) ^ 3 - 66905671 * (n : ℝ) ^ 2 +
        66128140 * (n : ℝ) - 24510098) * (n : ℝ)) * D :=
    (div_eq_div_iff hD_pos.ne' hD_pos.ne').mp hEq
  have hcancel := mul_right_cancel₀ hD_pos.ne' hnum
  have hdiff : (n : ℝ) ^ 2 * (66905671 * (n : ℝ) - 132256280) = 0 := by linarith
  nlinarith

/-! ### 3. Counterexample 2: Printed `1 / n` Scaling in Proposition 3 (Line 753) -/

private lemma tendsto_centralC1Moment_div_sq {r s t : ℕ} (hdeg : r + s + t = 2) :
    Tendsto (fun n : NatGe2 ↦ centralC1Moment n.1 r s t / (n.1 : ℝ) ^ 2) atTop (𝓝 0) := by
  have hsim := (asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp (asymptoticSim_centralC1Moment r s t)
  rw [show (((r + s + t : ℕ) : ℝ) / 2) = 1 by rw [hdeg]; norm_num] at hsim
  simp_rw [Real.rpow_one] at hsim
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmul := hsim.mul hinv
  rw [mul_zero] at hmul
  refine (tendsto_natGe2_atTop_iff
    (f := fun n : ℕ ↦ centralC1Moment n r s t / (n : ℝ) ^ 2)).mpr
    (hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; field_simp [hn0]

private lemma tendsto_zero_vec_rtc :
    TendstoInDistribution (fun (n : NatGe2) (_ : RankedTreeChildNetwork n.1) ↦
        (0 : EuclideanSpace ℝ (Fin 3)))
      atTop id rtcMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) where
  forall_aemeasurable _ := measurable_const.aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have hconst (n : NatGe2) :
        (⟨(rtcMeasure n).map (fun _ : RankedTreeChildNetwork n.1 ↦
            (0 : EuclideanSpace ℝ (Fin 3))),
          (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).mpr
            inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 3))) =
        ⟨(Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))).map id,
          (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr
            inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      change (rtcMeasure n).map (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) =
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))).map id
      rw [Measure.map_const, measure_univ, one_smul, Measure.map_id]
    simp_rw [hconst]; exact tendsto_const_nhds

/-- **Counterexample 2a (`Proposition 3`, , line 753)**: under the printed
`1 / n` prefactor (in place of `1 / √n`), the centered vector on `RankedTreeChildNetwork n`
converges in distribution to the point mass `Measure.dirac 0`. -/
theorem proposition3_invN_scaling_tendsto_dirac_zero :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (1 / (n.1 : ℝ)) •
          toLp 2 ![((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - meanOverlapC1 n.1),
            ((R.fringeOccurrenceCount patternC1 : ℝ) - meanC1 n.1),
            ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)])
      atTop id rtcMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) := by
  let X : (n : NatGe2) → RankedTreeChildNetwork n.1 → EuclideanSpace ℝ (Fin 3) := fun n R ↦
    (1 / (n.1 : ℝ)) •
      toLp 2 ![((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - meanOverlapC1 n.1),
        ((R.fringeOccurrenceCount patternC1 : ℝ) - meanC1 n.1),
        ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)]
  let f : (n : NatGe2) → ForwardHistory n.1 → EuclideanSpace ℝ (Fin 3) := fun n h ↦
    (1 / (n.1 : ℝ)) •
      toLp 2 ![((countOverlapC1 h : ℝ) - meanOverlapC1 n.1),
        ((countC1 h : ℝ) - meanC1 n.1),
        ((tridentCount h : ℝ) - tridentMean n.1)]
  have hsq : Tendsto (fun n : NatGe2 ↦ ∫ R, ‖X n R‖ ^ 2 ∂(rtcMeasure n)) atTop (𝓝 0) := by
    have heq (n : NatGe2) : ∫ R, ‖X n R‖ ^ 2 ∂(rtcMeasure n) =
        centralC1Moment n.1 2 0 0 / (n.1 : ℝ) ^ 2 +
          centralC1Moment n.1 0 2 0 / (n.1 : ℝ) ^ 2 +
          centralC1Moment n.1 0 0 2 / (n.1 : ℝ) ^ 2 := by
      rw [integral_rtcMeasure_of_eq_forward n (X n) (f n) (fun x ↦ ‖x‖ ^ 2) fun h _ ↦ by
        simp [X, f, RankedTreeChildNetwork.fringeOccurrenceCount_mk,
          fringeOccurrenceCount_overlapC1Pattern, fringeOccurrenceCount_patternC1,
          fringeOccurrenceCount_tridentPattern]]
      have hpt (h : ForwardHistory n.1) : ‖f n h‖ ^ 2 =
          ((countOverlapC1 h : ℝ) - meanOverlapC1 n.1) ^ 2 / (n.1 : ℝ) ^ 2 +
            ((countC1 h : ℝ) - meanC1 n.1) ^ 2 / (n.1 : ℝ) ^ 2 +
            ((tridentCount h : ℝ) - tridentMean n.1) ^ 2 / (n.1 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [f, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, mul_pow, one_div]
        ring
      simp_rw [hpt]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_div, integral_div, integral_div]
      simp [centralC1Moment_def, n.2]
    simp_rw [heq]
    have hlim := ((tendsto_centralC1Moment_div_sq (r := 2) (s := 0) (t := 0) rfl).add
      (tendsto_centralC1Moment_div_sq (r := 0) (s := 2) (t := 0) rfl)).add
      (tendsto_centralC1Moment_div_sq (r := 0) (s := 0) (t := 2) rfl)
    simpa only [add_zero] using hlim
  have hl1 : Tendsto (fun n : NatGe2 ↦ ∫ R, ‖X n R - 0‖ ∂(rtcMeasure n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    filter_upwards [(Metric.tendsto_nhds.mp hsq) (δ ^ 2) (sq_pos_of_pos hδ)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn
    have hpt (R : RankedTreeChildNetwork n.1) : ‖X n R‖ ≤ δ + ‖X n R‖ ^ 2 / δ := by
      by_cases hle : ‖X n R‖ ≤ δ
      · exact le_add_of_le_of_nonneg hle (by positivity)
      · have hgt : δ ≤ ‖X n R‖ := le_of_not_ge hle
        have h1 : ‖X n R‖ ≤ ‖X n R‖ ^ 2 / δ := by
          rw [le_div_iff₀ hδ, sq]; exact mul_le_mul_of_nonneg_left hgt (norm_nonneg _)
        linarith
    have hint_le : ∫ R, ‖X n R‖ ∂(rtcMeasure n) ≤
        δ + (∫ R, ‖X n R‖ ^ 2 ∂(rtcMeasure n)) / δ := by
      calc ∫ R, ‖X n R‖ ∂(rtcMeasure n)
          ≤ ∫ R, (δ + ‖X n R‖ ^ 2 / δ) ∂(rtcMeasure n) :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = δ + (∫ R, ‖X n R‖ ^ 2 ∂(rtcMeasure n)) / δ := by
            rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
              integral_div]
            simp [Measure.real]
    have hdiv_lt : (∫ R, ‖X n R‖ ^ 2 ∂(rtcMeasure n)) / δ < δ := by
      rw [div_lt_iff₀ hδ]; simpa only [sq] using hn
    have hlt_eps : ∫ R, ‖X n R‖ ∂(rtcMeasure n) < ε := by
      have h2d : 2 * δ < ε := by dsimp only [δ]; linarith
      linarith
    have hnn : 0 ≤ ∫ R, ‖X n R - 0‖ ∂(rtcMeasure n) := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    simpa only [sub_zero] using hlt_eps
  exact tendstoInDistribution_of_tendsto_integral_norm_sub_zero tendsto_zero_vec_rtc
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (Eventually.of_forall fun _ ↦ Integrable.of_finite) hl1

/-- The trivariate centered Gaussian `N(0, sigmaC1)` is strictly distinct from `Measure.dirac 0`.
-/
theorem multivariateGaussian_sigmaC1_ne_dirac_zero :
    ProbabilityTheory.multivariateGaussian 0 sigmaC1 ≠
      Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)) := by
  intro hEq
  have hmom := trivariateGaussianMoment_zero_zero sigmaC1_posSemidef 2
  have hlhs : trivariateGaussianMoment sigmaC1 0 0 2 = 0 := by
    rw [trivariateGaussianMoment_def, hEq, integral_dirac]; simp
  have hstd2 : stdNormalMoment 2 = 1 := by
    rw [show (2 : ℕ) = 2 * 1 by omega, stdNormalMoment_even]; norm_num
  rw [hlhs, hstd2, sigmaC1_22] at hmom
  norm_num at hmom

/-- **Counterexample 2b (`Proposition 3`, , line 753)**: the `1 / n`-scaled
centered vector on `RankedTreeChildNetwork n` does NOT converge in distribution to
`multivariateGaussian 0 sigmaC1` (whereas the corrected `1 / √n` scaling in
`proposition3_c1_trivariate_clt` does). -/
theorem proposition3_invN_scaling_not_tendsto_gaussian :
    ¬ TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (1 / (n.1 : ℝ)) •
          toLp 2 ![((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - meanOverlapC1 n.1),
            ((R.fringeOccurrenceCount patternC1 : ℝ) - meanC1 n.1),
            ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)])
      atTop id rtcMeasure (ProbabilityTheory.multivariateGaussian 0 sigmaC1) := by
  intro hGauss
  let homeo := LevyProkhorov.probabilityMeasureHomeomorph (Ω := EuclideanSpace ℝ (Fin 3))
  have h1 := (homeo.continuous.tendsto _).comp hGauss.tendsto
  have h2 := (homeo.continuous.tendsto _).comp proposition3_invN_scaling_tendsto_dirac_zero.tendsto
  have huniq := homeo.injective (tendsto_nhds_unique h1 h2)
  have hm := congrArg ProbabilityMeasure.toMeasure huniq
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hm
  exact multivariateGaussian_sigmaC1_ne_dirac_zero hm

end Papers.arxiv_2204_07676
