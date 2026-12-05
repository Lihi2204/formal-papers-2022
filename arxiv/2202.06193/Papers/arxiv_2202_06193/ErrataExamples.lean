module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhang Zhu, Jie Gong, "Online Scheduling
   of Transmission and Processing for AoI Minimization with Edge Computing", arXiv:2202.06193
   (v1), https://arxiv.org/abs/2202.06193. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06193.PostponedPlan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexamples for Source Discrepancies (`arXiv:2202.06193v1`)

This module provides concrete, compiling counterexamples on genuine probability measures
witnessing the two mathematical discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2202_06193.errata_eq_optimalbeta_counterexample`: deterministic counterexample
  (`T ≡ 1`, `C ≡ 2` under `Measure.dirac ()`) showing that the optimal long-wait threshold is
  `β* = 3 / 2` solving `E[T + h(T, C)] = E[(T + h(T, C))^2] / (2β*)`, whereas the formula
  `E[T + C + h(T, C)] = E[(T + C + h(T, C))^2] / (2β)` in  fails at
  `β = 3 / 2` (`5 ≠ 25 / 3`).
* `Papers.arxiv_2202_06193.errata_lemma2_exp_tail_pos`: exponential counterexample
  (`expMeasure 1`) showing `P(T > s) > 0` for every `s ≥ 0`, refuting the finite-`λ` claim
  `P[W_k > T_{k-1} + C_{k-1}] = 1` "for any distribution" in the proof of .

## Source correspondence

- `conference.tex`:  (`conference.tex:160`),
   (`conference.tex:221`).
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2202_06193

/-- Counterexample to  (`conference.tex:160`): for deterministic
`T ≡ 1` and `C ≡ 2` under `Measure.dirac ()`, the optimal long-wait threshold is `β* = 3 / 2`,
satisfying `E[T + h(T, C)] = E[(T + h(T, C))^2] / (2β*)` (`3 = 9 / 3`), whereas the printed
equation with `T + C + h(T, C)` fails at `β = 3 / 2` (`5 ≠ 25 / 3`). -/
theorem errata_eq_optimalbeta_counterexample :
    let μ : Measure Unit := Measure.dirac ()
    let T : Unit → ℝ := fun _ ↦ 1
    let C : Unit → ℝ := fun _ ↦ 2
    let β := renewalAoIThreshold μ (fun ω ↦ T ω + C ω)
    β = 3 / 2 ∧
    ∫ ω, (T ω + C ω + optimalLongWaitWait μ T C (T ω) (C ω)) ∂μ ≠
      (∫ ω, (T ω + C ω + optimalLongWaitWait μ T C (T ω) (C ω)) ^ 2 ∂μ) / (2 * β) := by
  dsimp only
  have hβ : renewalAoIThreshold (Measure.dirac ()) (fun _ : Unit ↦ (1 : ℝ) + 2) = 3 / 2 := by
    have hnorm : (fun _ : Unit ↦ (1 : ℝ) + 2) = fun _ : Unit ↦ (3 : ℝ) := by
      ext _
      norm_num
    rw [hnorm, renewalAoIThreshold_const (Measure.dirac ()) (by norm_num : (0 : ℝ) < 3)]
  refine ⟨hβ, ?_⟩
  rw [hβ]
  have hw : optimalLongWaitWait (Measure.dirac ()) (fun _ ↦ 1) (fun _ ↦ 2) 1 2 = 2 := by
    rw [optimalLongWaitWait_def, hβ]
    exact max_eq_left (by norm_num)
  simp only [integral_dirac, hw]
  norm_num

/-- Counterexample to the finite-`λ` claim `P[W_k > T_{k-1} + C_{k-1}] = 1` "for any distribution"
in the proof of  (`conference.tex:221`): for an exponential service duration
distributed as `expMeasure 1`, every threshold `s ≥ 0` has strictly positive exceedance
probability `P(X > s) > 0`. -/
theorem errata_lemma2_exp_tail_pos :
    ∀ s : ℝ, 0 ≤ s → 0 < (expMeasure 1).real (Set.Ioi s) := by
  intro s hs
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one s, ite_eq_left hs]
  exact Real.exp_pos _

end Papers.arxiv_2202_06193
