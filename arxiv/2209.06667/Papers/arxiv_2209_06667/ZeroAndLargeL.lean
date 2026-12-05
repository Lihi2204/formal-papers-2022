module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06667.QssaApproximation

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Zero-Order QSSA Dynamics and First-Order Large-`L` Asymptotic Expansion

This module formalizes under standard Lean axioms the reduced zero-order quasi-steady-state
approximation (QSSA) ODE system and the first-order asymptotic expansion in `ε = 1 / L` for large
`L` from Section 5 and Section 5.1 of Elias, Fellner, Hofer, Oberer, Schreiber, and Zechner
(`arXiv:2209.06667v1`, lines 1230–1394).

## Main declarations

- `Papers.arxiv_2209_06667.IsZeroOrderQSSASubstrateSolution`,
  `Papers.arxiv_2209_06667.IsZeroOrderQSSASolution`,
  `Papers.arxiv_2209_06667.zeroOrderQssa_s_vel_bounds`,
  `Papers.arxiv_2209_06667.IsZeroOrderQSSASubstrateSolution.s_pos_and_le_one`,
  `Papers.arxiv_2209_06667.zeroOrderQssa_glycerol_conservation`,
  `Papers.arxiv_2209_06667.zeroOrderQssa_fattyAcid_conservation`: reduced zero-order QSSA ODE
  system on `[0, ∞)`, substrate velocity bounds, forward invariance of `(0, 1]`, and exact mass
  conservation laws.
- `Papers.arxiv_2209_06667.abs_qssaRoot_sub_le`,
  `Papers.arxiv_2209_06667.existsUnique_zeroOrderQSSASolution`,
  `Papers.arxiv_2209_06667.zeroOrderQssaSolS`, `Papers.arxiv_2209_06667.zeroOrderQssaSolP`,
  `Papers.arxiv_2209_06667.zeroOrderQssaSolF`,
  `Papers.arxiv_2209_06667.zeroOrderQssaSolS_le_exp_neg`,
  `Papers.arxiv_2209_06667.tendsto_zeroOrderQssaSol_equilibrium`,
  `Papers.arxiv_2209_06667.lipolysisSolS_lt_zeroOrderQssaSolS_on_initial_layer`: Lipschitz
  regularity of `qssaRoot`, global well-posedness, canonical trajectories, exponential decay,
  equilibrium convergence, and comparison with the full lipolysis ODE.
- `Papers.arxiv_2209_06667.largeLQ1`, `Papers.arxiv_2209_06667.largeLQApprox`,
  `Papers.arxiv_2209_06667.largeL_q1_chain_rule`,
  `Papers.arxiv_2209_06667.largeL_dgLoss_taylor_rem`,
  `Papers.arxiv_2209_06667.errata_largeL_s_first_order_missing_V_kappa`,
  `Papers.arxiv_2209_06667.IsFirstOrderLargeLQSSASubstrateSolution`,
  `Papers.arxiv_2209_06667.IsFirstOrderLargeLQSSASolution`,
  `Papers.arxiv_2209_06667.exists_firstOrderLargeLQSSASolution`,
  `Papers.arxiv_2209_06667.exists_firstOrderLargeLQSSASolution_of_large_L`,
  `Papers.arxiv_2209_06667.largeL_s_vel_taylor_rem`,
  `Papers.arxiv_2209_06667.largeL_p_vel_taylor_rem`,
  `Papers.arxiv_2209_06667.largeL_f_vel_taylor_rem`: first-order large-`L` expansion, source
  errata counterexample, repaired first-order system, global `[0, ∞)` solution existence for small
  `ε = 1 / L`, `O(ε²)` Taylor remainders, and quadrature decoupling
  (`IsFirstOrderLargeLQSSASubstrateSolution.toFirstOrderLargeLQSSASolution`).

## Source correspondence

- `ArXiv.tex`, Section 5 (`\eqref{eq:full}`, `\eqref{eq:reducedL}`,
  lines 1230–1286): `IsZeroOrderQSSASubstrateSolution`, `IsZeroOrderQSSASolution`,
  `zeroOrderQssa_s_vel_bounds`, `existsUnique_zeroOrderQSSASolution`, `zeroOrderQssaSolS`,
  `zeroOrderQssaSolP`, `zeroOrderQssaSolF`, `zeroOrderQssa_glycerol_conservation`,
  `zeroOrderQssa_fattyAcid_conservation`, `zeroOrderQssa_initial_root_and_mismatch`,
  `eqOn_zeroOrderQssaSolS_of_kappa_zero`, `lipolysisSolS_lt_zeroOrderQssaSolS_on_initial_layer`.
- `ArXiv.tex`, Section 5.1
  (`\eqref{eq:fullq}`–`\eqref{eq:firstorderL}`, Remark lines 1388–1394): `largeLQ1`,
  `largeLQApprox`, `largeL_q1_chain_rule`,
  `largeL_dgLoss_taylor_rem`, `errata_largeL_s_first_order_missing_V_kappa`,
  `firstOrderLargeLSVel`, `firstOrderLargeLPVel`, `firstOrderLargeLFVel`,
  `IsFirstOrderLargeLQSSASubstrateSolution`, `IsFirstOrderLargeLQSSASolution`,
  `exists_firstOrderLargeLQSSASolution`, `exists_firstOrderLargeLQSSASolution_of_large_L`,
  `largeL_s_vel_taylor_rem`, `largeL_p_vel_taylor_rem`, `largeL_f_vel_taylor_rem`,
  `IsFirstOrderLargeLQSSASubstrateSolution.toFirstOrderLargeLQSSASolution`.

## Formalization Notes

In `arXiv:2209.06667v1`, Section 5.1, when inserting `q = q̃ + ε q₁ + O(ε²)` into
`s' = -m₁(s) + V κ q²`, the unnumbered display on line 1334, `\eqref{eq:sfirst}` on line 1338, and
the `s` equation of `\eqref{eq:firstorderL}` on line 1356 omit the factor `V κ` in the `O(ε)`
correction, writing `(1 - 2 ε q̃ m₁'(s) / (V d'(q̃))²) (-m₁(s) + V κ q̃²)` rather than
`(1 - 2 ε V κ q̃ m₁'(s) / (V d'(q̃))²) (-m₁(s) + V κ q̃²)`. At admissible `κ = 0` parameters (e.g.
`K = 1, V = 2, κ = 0, s = 1`), the exact substrate velocity `-m₁(s)` is independent of `q` and `ε`
whereas the printed expression varies linearly in `ε`; for `κ > 0` with `V κ ≠ 1` (e.g.
`K = 1, V = 2, κ = 1, s = 1`), the `ε`-derivative at `0` differs strictly from that of
`-m₁(s) + V κ (q̃ + ε q₁)²` (`errata_largeL_s_first_order_missing_V_kappa`). The repaired equation
is formalized in `firstOrderLargeLSVel`, `IsFirstOrderLargeLQSSASolution`, and
`largeL_s_vel_taylor_rem`.
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

/-! ## 1. Zero-Order QSSA ODE System, Invariance, and Mass Conservation -/

/-- Autonomous scalar ODE solution predicate on `[0, ∞)` for the zero-order QSSA substrate
concentration `sTilde`. -/
def IsZeroOrderQSSASubstrateSolution (K V κ : ℝ) (sTilde : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt sTilde (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2) (Ici 0) t

/-- Defining equality for `IsZeroOrderQSSASubstrateSolution`. -/
theorem isZeroOrderQSSASubstrateSolution_def (K V κ : ℝ) (sTilde : ℝ → ℝ) :
    IsZeroOrderQSSASubstrateSolution K V κ sTilde =
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt sTilde
        (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2) (Ici 0) t := rfl

@[simp, grind =]
theorem isZeroOrderQSSASubstrateSolution_iff {K V κ : ℝ} {sTilde : ℝ → ℝ} :
    IsZeroOrderQSSASubstrateSolution K V κ sTilde ↔
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt sTilde
        (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2) (Ici 0) t := Iff.rfl

/-- Continuity of `sTilde` on `[0, ∞)` for a zero-order QSSA substrate solution. -/
theorem IsZeroOrderQSSASubstrateSolution.continuousOn {K V κ : ℝ} {sTilde : ℝ → ℝ}
    (hs : IsZeroOrderQSSASubstrateSolution K V κ sTilde) : ContinuousOn sTilde (Ici 0) :=
  fun t ht ↦ (hs t ht).continuousWithinAt

/-- Right-hand derivative of `sTilde` within `[0, ∞)` at `t ∈ [0, ∞)`. -/
theorem IsZeroOrderQSSASubstrateSolution.hasDerivWithinAt {K V κ : ℝ} {sTilde : ℝ → ℝ}
    (hs : IsZeroOrderQSSASubstrateSolution K V κ sTilde) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt sTilde (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2)
      (Ici 0) t := hs t ht

/-- Two-sided derivative of `sTilde` at any interior time `0 < t`. -/
theorem IsZeroOrderQSSASubstrateSolution.hasDerivAt {K V κ : ℝ} {sTilde : ℝ → ℝ}
    (hs : IsZeroOrderQSSASubstrateSolution K V κ sTilde) {t : ℝ} (ht : 0 < t) :
    HasDerivAt sTilde (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2) t :=
  (hs t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Three-species ODE solution predicate on `[0, ∞)` for the reduced zero-order QSSA lipolysis
model governing triacylglycerol (`sTilde`), monoacylglycerol (`pTilde`), and fatty acids (`fTilde`)
with diacylglycerol eliminated via `qssaRoot K V κ (sTilde t)`. -/
def IsZeroOrderQSSASolution (K V κ : ℝ) (sTilde pTilde fTilde : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt sTilde (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2) (Ici 0) t ∧
    HasDerivWithinAt pTilde
      (V * (m2 (qssaRoot K V κ (sTilde t)) + κ * (qssaRoot K V κ (sTilde t)) ^ 2)) (Ici 0) t ∧
    HasDerivWithinAt fTilde (m1 K (sTilde t) + V * m2 (qssaRoot K V κ (sTilde t))) (Ici 0) t

/-- Defining equality for `IsZeroOrderQSSASolution`. -/
theorem isZeroOrderQSSASolution_def (K V κ : ℝ) (sTilde pTilde fTilde : ℝ → ℝ) :
    IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde = ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt sTilde (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2)
        (Ici 0) t ∧
      HasDerivWithinAt pTilde
        (V * (m2 (qssaRoot K V κ (sTilde t)) + κ * (qssaRoot K V κ (sTilde t)) ^ 2)) (Ici 0) t ∧
      HasDerivWithinAt fTilde (m1 K (sTilde t) + V * m2 (qssaRoot K V κ (sTilde t))) (Ici 0) t :=
  rfl

@[simp, grind =]
theorem isZeroOrderQSSASolution_iff {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ} :
    IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde ↔ ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt sTilde (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2)
        (Ici 0) t ∧
      HasDerivWithinAt pTilde
        (V * (m2 (qssaRoot K V κ (sTilde t)) + κ * (qssaRoot K V κ (sTilde t)) ^ 2)) (Ici 0) t ∧
      HasDerivWithinAt fTilde (m1 K (sTilde t) + V * m2 (qssaRoot K V κ (sTilde t))) (Ici 0) t :=
  Iff.rfl

/-- Projection of `IsZeroOrderQSSASolution` to its autonomous substrate equation. -/
theorem IsZeroOrderQSSASolution.toSubstrateSolution {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (h : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde) :
    IsZeroOrderQSSASubstrateSolution K V κ sTilde := fun t ht ↦ (h t ht).1

/-- Continuity of `sTilde` on `[0, ∞)` for a zero-order QSSA solution. -/
theorem IsZeroOrderQSSASolution.continuousOn_s {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (h : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde) : ContinuousOn sTilde (Ici 0) :=
  fun t ht ↦ (h t ht).1.continuousWithinAt

/-- Continuity of `pTilde` on `[0, ∞)` for a zero-order QSSA solution. -/
theorem IsZeroOrderQSSASolution.continuousOn_p {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (h : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde) : ContinuousOn pTilde (Ici 0) :=
  fun t ht ↦ (h t ht).2.1.continuousWithinAt

/-- Continuity of `fTilde` on `[0, ∞)` for a zero-order QSSA solution. -/
theorem IsZeroOrderQSSASolution.continuousOn_f {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (h : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde) : ContinuousOn fTilde (Ici 0) :=
  fun t ht ↦ (h t ht).2.2.continuousWithinAt

/-- Two-sided derivative of `sTilde` at `0 < t` for a zero-order QSSA solution. -/
theorem IsZeroOrderQSSASolution.hasDerivAt_s {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (h : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde) {t : ℝ} (ht : 0 < t) :
    HasDerivAt sTilde (-m1 K (sTilde t) + V * κ * (qssaRoot K V κ (sTilde t)) ^ 2) t :=
  (h t ht.le).1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `pTilde` at `0 < t` for a zero-order QSSA solution. -/
theorem IsZeroOrderQSSASolution.hasDerivAt_p {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (h : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde) {t : ℝ} (ht : 0 < t) :
    HasDerivAt pTilde
      (V * (m2 (qssaRoot K V κ (sTilde t)) + κ * (qssaRoot K V κ (sTilde t)) ^ 2)) t :=
  (h t ht.le).2.1.hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `fTilde` at `0 < t` for a zero-order QSSA solution. -/
theorem IsZeroOrderQSSASolution.hasDerivAt_f {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (h : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde) {t : ℝ} (ht : 0 < t) :
    HasDerivAt fTilde (m1 K (sTilde t) + V * m2 (qssaRoot K V κ (sTilde t))) t :=
  (h t ht.le).2.2.hasDerivAt (Ici_mem_nhds ht)

private lemma continuousOn_m1_Ici {K : ℝ} (hK : 0 < K) : ContinuousOn (m1 K) (Ici 0) :=
  fun s (hs : 0 ≤ s) ↦ (hasDerivAt_m1 (by linarith)).continuousAt.continuousWithinAt

private lemma continuousOn_m2_Ici : ContinuousOn m2 (Ici 0) :=
  fun q (hq : 0 ≤ q) ↦ (hasDerivAt_m2 (by linarith)).continuousAt.continuousWithinAt

private lemma hasDerivWithinAt_integral_Ici_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g t) (Ici 0) t := by
  let T : ℝ := t + 1
  have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc 0 T) := ⟨ht_mem⟩
  have hprim : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g t) (Icc 0 T) t :=
    integral_hasDerivWithinAt_right
      ((hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hg.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg.mono Icc_subset_Ici_self) t ht_mem)
  exact hprim.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (show t < T by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

/-- Quadrature reconstruction of `(pTilde, fTilde)` from any admissible scalar zero-order QSSA
substrate solution `sTilde`. -/
theorem IsZeroOrderQSSASubstrateSolution.toZeroOrderQSSASolution {K V κ : ℝ} {sTilde : ℝ → ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hs : IsZeroOrderQSSASubstrateSolution K V κ sTilde)
    (hdom : ∀ t ∈ Ici (0 : ℝ), 0 ≤ sTilde t ∧ (0 < κ ∨ m1 K (sTilde t) < V)) :
    IsZeroOrderQSSASolution K V κ sTilde
      (fun t ↦ ∫ τ in (0 : ℝ)..t,
        V * (m2 (qssaRoot K V κ (sTilde τ)) + κ * (qssaRoot K V κ (sTilde τ)) ^ 2))
      (fun t ↦ ∫ τ in (0 : ℝ)..t,
        (m1 K (sTilde τ) + V * m2 (qssaRoot K V κ (sTilde τ)))) := by
  have hq_c : ContinuousOn (fun τ ↦ qssaRoot K V κ (sTilde τ)) (Ici 0) :=
    (continuousOn_qssaRoot hK hV hκ).comp hs.continuousOn hdom
  have hm1_c : ContinuousOn (fun τ ↦ m1 K (sTilde τ)) (Ici 0) :=
    (continuousOn_m1_Ici hK).comp hs.continuousOn fun τ hτ ↦ (hdom τ hτ).1
  have hm2_c : ContinuousOn (fun τ ↦ m2 (qssaRoot K V κ (sTilde τ))) (Ici 0) :=
    continuousOn_m2_Ici.comp hq_c fun τ _ ↦ qssaRoot_nonneg K V κ (sTilde τ)
  have hp_c : ContinuousOn
      (fun τ ↦ V * (m2 (qssaRoot K V κ (sTilde τ)) + κ * (qssaRoot K V κ (sTilde τ)) ^ 2))
      (Ici 0) := continuousOn_const.mul (hm2_c.add (continuousOn_const.mul (hq_c.pow 2)))
  have hf_c : ContinuousOn (fun τ ↦ m1 K (sTilde τ) + V * m2 (qssaRoot K V κ (sTilde τ)))
      (Ici 0) := hm1_c.add (continuousOn_const.mul hm2_c)
  exact fun t ht ↦ ⟨hs t ht, hasDerivWithinAt_integral_Ici_zero hp_c ht,
    hasDerivWithinAt_integral_Ici_zero hf_c ht⟩

/-- Pointwise identity and two-sided bounds on the zero-order QSSA substrate velocity:
`-m1 K s + V * κ * q̃ ^ 2 = -(m1 K s + V * m2 q̃) / 2 ∈ [-m1 K s, -m1 K s / 2]`, with strict
inequality `< -m1 K s / 2 < 0` whenever `0 < s`. -/
theorem zeroOrderQssa_s_vel_bounds {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hadm : 0 < κ ∨ m1 K s < V) :
    let qTilde := qssaRoot K V κ s;
    -m1 K s + V * κ * qTilde ^ 2 = -(m1 K s + V * m2 qTilde) / 2 ∧
    -m1 K s ≤ -m1 K s + V * κ * qTilde ^ 2 ∧
    -m1 K s + V * κ * qTilde ^ 2 ≤ -m1 K s / 2 ∧
    (0 < s → -m1 K s + V * κ * qTilde ^ 2 < -m1 K s / 2 ∧ -m1 K s / 2 < 0) := by
  intro qTilde
  have hspec : V * dgLoss κ qTilde = m1 K s := qssaRoot_spec hK hV hκ hs hadm
  rw [dgLoss_def] at hspec
  have hm2_nn : 0 ≤ V * m2 qTilde := mul_nonneg hV.le (m2_nonneg (qssaRoot_nonneg K V κ s))
  have hVK_nn : 0 ≤ V * κ * qTilde ^ 2 := by positivity
  refine ⟨by linarith, by linarith, by linarith, fun hs_pos ↦ ?_⟩
  have hm2_pos : 0 < V * m2 qTilde := mul_pos hV (m2_pos (qssaRoot_pos hK hV hκ hs_pos hadm))
  have hm1_pos : 0 < m1 K s := m1_pos hK hs_pos
  exact ⟨by linarith, by linarith⟩

/-- Forward invariance of `(0, 1]`, lower exponential bound `exp (-t / K) ≤ sTilde t`, and global
QSSA admissibility along any zero-order QSSA substrate trajectory starting at `sTilde 0 = 1`. -/
theorem IsZeroOrderQSSASubstrateSolution.s_pos_and_le_one {K V κ : ℝ} {sTilde : ℝ → ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V)
    (hs : IsZeroOrderQSSASubstrateSolution K V κ sTilde) (hs0 : sTilde 0 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / K) ≤ sTilde t ∧ 0 < sTilde t ∧ sTilde t ≤ 1 ∧
      (0 < κ ∨ m1 K (sTilde t) < V) := by
  have hlb_pt : ∀ u ≥ 0, 0 ≤ (-m1 K u + V * κ * (qssaRoot K V κ u) ^ 2) + (1 / K) * u :=
    fun u hu ↦ by
      have hm1_le : m1 K u ≤ u / K := by
        rw [m1_def]; exact div_le_div_of_nonneg_left hu hK (by linarith)
      have hVK : 0 ≤ V * κ * (qssaRoot K V κ u) ^ 2 := by positivity
      linarith [show -(u / K) + (1 / K) * u = 0 by ring]
  have hs_pos_all : ∀ τ ≥ 0, 0 < sTilde τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle
    let S : Set ℝ := {u ∈ Icc 0 τ | sTilde u ≤ 0}
    have hS_cl : IsClosed S :=
      (hs.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have ht₁_mem : sInf S ∈ S := hS_cl.csInf_mem ⟨τ, ⟨hτ, le_rfl⟩, hle⟩ ⟨0, fun _ hx ↦ hx.1.1⟩
    have ht₁_pos : 0 < sInf S := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
      have h0 : sTilde 0 ≤ 0 := heq ▸ ht₁_mem.2; linarith [hs0]
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht₁_pos.le
      (f := sTilde) (f' := fun u ↦ -m1 K (sTilde u) + V * κ * (qssaRoot K V κ (sTilde u)) ^ 2)
      (q := fun _ ↦ 1 / K) (hs.continuousOn.mono Icc_subset_Ici_self) continuousOn_const
      intervalIntegrable_const (fun u hu ↦ hs.hasDerivAt hu.1) (fun u hu ↦ hlb_pt (sTilde u) (by
        by_contra hneg; push Not at hneg
        exact (not_le_of_gt hu.2) (csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩
          ⟨⟨hu.1.le, hu.2.le.trans ht₁_mem.1.2⟩, hneg.le⟩)))
    have hexp_pos : 0 < sTilde 0 * Real.exp (-(∫ _ in (0 : ℝ)..sInf S, (1 / K))) := by
      rw [hs0, one_mul]; exact Real.exp_pos _
    linarith [ht₁_mem.2]
  have hexp_le : Real.exp (-t / K) ≤ sTilde t := by
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
      (f := sTilde) (f' := fun u ↦ -m1 K (sTilde u) + V * κ * (qssaRoot K V κ (sTilde u)) ^ 2)
      (q := fun _ ↦ 1 / K) (hs.continuousOn.mono Icc_subset_Ici_self) continuousOn_const
      intervalIntegrable_const (fun u hu ↦ hs.hasDerivAt hu.1)
      (fun u hu ↦ hlb_pt (sTilde u) (hs_pos_all u hu.1.le).le)
    simpa [hs0, intervalIntegral.integral_const, smul_eq_mul, neg_div, mul_comm, div_eq_mul_inv]
      using hcomp
  have hs_anti : AntitoneOn sTilde (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hs.continuousOn
      (fun τ hτ ↦ (hs τ (interior_subset hτ)).mono interior_subset) fun τ hτ ↦ by
        have hs_nn : 0 ≤ sTilde τ := (hs_pos_all τ (interior_subset hτ)).le
        have hm1_nn : 0 ≤ m1 K (sTilde τ) := m1_nonneg hK hs_nn
        rcases eq_or_lt_of_le hκ with rfl | hκ_pos
        · linarith [show V * 0 * (qssaRoot K V 0 (sTilde τ)) ^ 2 = 0 by ring]
        · linarith [(zeroOrderQssa_s_vel_bounds hK hV hκ hs_nn (Or.inl hκ_pos)).2.2.1]
  have hs_le_one : sTilde t ≤ 1 := hs0 ▸ hs_anti (le_refl 0) ht ht
  exact ⟨hexp_le, hs_pos_all t ht, hs_le_one, hadm.imp id fun hm1_lt ↦
    ((strictMonoOn_m1_Ici hK).monotoneOn (hs_pos_all t ht).le zero_le_one hs_le_one).trans_lt
      hm1_lt⟩

/-- Exact glycerol conservation `sTilde t + pTilde t = 1` for the zero-order QSSA system on
`[0, ∞)`. -/
theorem zeroOrderQssa_glycerol_conservation {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V)
    (hsol : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde)
    (hs0 : sTilde 0 = 1) (hp0 : pTilde 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    sTilde t + pTilde t = 1 := by
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero (g := fun τ ↦ sTilde τ + pTilde τ)
    (fun τ hτ ↦ by
      obtain ⟨_, hs_pos, _, hadm_τ⟩ :=
        hsol.toSubstrateSolution.s_pos_and_le_one hK hV hκ hadm hs0 hτ
      have hspec := qssaRoot_spec hK hV hκ hs_pos.le hadm_τ
      rw [dgLoss_def] at hspec
      exact ((hsol τ hτ).1.add (hsol τ hτ).2.1).congr_deriv (by linarith)) ht
  simpa [hs0, hp0] using hconst

/-- Exact reduced fatty-acid conservation `2 * sTilde t + fTilde t = 2` for the zero-order QSSA
system on `[0, ∞)`. -/
theorem zeroOrderQssa_reduced_fattyAcid_conservation {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V)
    (hsol : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde)
    (hs0 : sTilde 0 = 1) (hf0 : fTilde 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    2 * sTilde t + fTilde t = 2 := by
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero (g := fun τ ↦ 2 * sTilde τ + fTilde τ)
    (fun τ hτ ↦ by
      obtain ⟨_, hs_pos, _, hadm_τ⟩ :=
        hsol.toSubstrateSolution.s_pos_and_le_one hK hV hκ hadm hs0 hτ
      have hspec := qssaRoot_spec hK hV hκ hs_pos.le hadm_τ
      rw [dgLoss_def] at hspec
      exact (((hsol τ hτ).1.const_mul 2).add (hsol τ hτ).2.2).congr_deriv (by linarith)) ht
  simpa [hs0, hf0] using hconst

/-- Exact total fatty-acid moiety conservation `3 * sTilde t + pTilde t + fTilde t = 3` for the
zero-order QSSA system on `[0, ∞)`. -/
theorem zeroOrderQssa_fattyAcid_conservation {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V)
    (hsol : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde)
    (hs0 : sTilde 0 = 1) (hp0 : pTilde 0 = 0) (hf0 : fTilde 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    3 * sTilde t + pTilde t + fTilde t = 3 := by
  linarith [zeroOrderQssa_glycerol_conservation hK hV hκ hadm hsol hs0 hp0 ht,
    zeroOrderQssa_reduced_fattyAcid_conservation hK hV hκ hadm hsol hs0 hf0 ht]

/-! ## 2. Global Well-Posedness, Canonical Zero-Order Trajectories, and Comparison with Full ODE -/

private lemma abs_m1_sub_le {K s₁ s₂ : ℝ} (hK : 0 < K) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |m1 K s₁ - m1 K s₂| ≤ (1 / K) * |s₁ - s₂| := by
  have h1 : 0 < K + s₁ := by linarith
  have h2 : 0 < K + s₂ := by linarith
  have hrew : m1 K s₁ - m1 K s₂ = K * (s₁ - s₂) / ((K + s₁) * (K + s₂)) := by
    rw [m1_def, m1_def]; field_simp [h1.ne', h2.ne']; ring
  calc |m1 K s₁ - m1 K s₂|
    _ = K * |s₁ - s₂| / ((K + s₁) * (K + s₂)) := by
        rw [hrew, abs_div, abs_mul, abs_of_pos hK, abs_of_pos (mul_pos h1 h2)]
    _ ≤ K * |s₁ - s₂| / K ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hK) (by nlinarith)
    _ = (1 / K) * |s₁ - s₂| := by field_simp [hK.ne']

/-- Explicit Lipschitz bound for `qssaRoot K V κ` on `[0, sMax]` in the admissible regime. -/
theorem abs_qssaRoot_sub_le {K V κ sMax s₁ s₂ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hs₁ : s₁ ∈ Icc 0 sMax) (hs₂ : s₂ ∈ Icc 0 sMax) (hadm : 0 < κ ∨ m1 K sMax < V) :
    |qssaRoot K V κ s₁ - qssaRoot K V κ s₂| ≤
      ((1 + qssaRoot K V κ sMax) ^ 2 / (K * V)) * |s₁ - s₂| := by
  have hsMax : 0 ≤ sMax := hs₁.1.trans hs₁.2
  have hadm₁ : 0 < κ ∨ m1 K s₁ < V :=
    hadm.imp id fun h ↦ ((strictMonoOn_m1_Ici hK).monotoneOn hs₁.1 hsMax hs₁.2).trans_lt h
  have hadm₂ : 0 < κ ∨ m1 K s₂ < V :=
    hadm.imp id fun h ↦ ((strictMonoOn_m1_Ici hK).monotoneOn hs₂.1 hsMax hs₂.2).trans_lt h
  let q₁ := qssaRoot K V κ s₁
  let q₂ := qssaRoot K V κ s₂
  let qMax := qssaRoot K V κ sMax
  have hq₁_nn : 0 ≤ q₁ := qssaRoot_nonneg K V κ s₁
  have hq₂_nn : 0 ≤ q₂ := qssaRoot_nonneg K V κ s₂
  have hqM_nn : 0 ≤ qMax := qssaRoot_nonneg K V κ sMax
  have hq₁_le : q₁ ≤ qMax :=
    (strictMonoOn_qssaRoot hK hV hκ).monotoneOn ⟨hs₁.1, hadm₁⟩ ⟨hsMax, hadm⟩ hs₁.2
  have hq₂_le : q₂ ≤ qMax :=
    (strictMonoOn_qssaRoot hK hV hκ).monotoneOn ⟨hs₂.1, hadm₂⟩ ⟨hsMax, hadm⟩ hs₂.2
  have hdg_eq : V * (dgLoss κ q₁ - dgLoss κ q₂) = m1 K s₁ - m1 K s₂ := by
    linarith [qssaRoot_spec hK hV hκ hs₁.1 hadm₁, qssaRoot_spec hK hV hκ hs₂.1 hadm₂]
  have hdg_fac : dgLoss κ q₁ - dgLoss κ q₂ =
      (q₁ - q₂) * (1 / ((1 + q₁) * (1 + q₂)) + 2 * κ * (q₁ + q₂)) := by
    rw [dgLoss_def, dgLoss_def, m2_def, m2_def]
    field_simp [(by linarith : (1 : ℝ) + q₁ ≠ 0), (by linarith : (1 : ℝ) + q₂ ≠ 0)]; ring
  have h1qM_pos : 0 < (1 + qMax) ^ 2 := sq_pos_of_pos (by linarith)
  have hbr_lb : 1 / (1 + qMax) ^ 2 ≤ 1 / ((1 + q₁) * (1 + q₂)) + 2 * κ * (q₁ + q₂) := by
    have hinv : 1 / (1 + qMax) ^ 2 ≤ 1 / ((1 + q₁) * (1 + q₂)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) (by linarith)) (by nlinarith)
    linarith [show 0 ≤ 2 * κ * (q₁ + q₂) by positivity]
  have hbr_pos : 0 < 1 / ((1 + q₁) * (1 + q₂)) + 2 * κ * (q₁ + q₂) :=
    lt_of_lt_of_le (div_pos zero_lt_one h1qM_pos) hbr_lb
  have hV_lb : (V / (1 + qMax) ^ 2) * |q₁ - q₂| ≤ (1 / K) * |s₁ - s₂| := by
    refine (?_ : (V / (1 + qMax) ^ 2) * |q₁ - q₂| ≤ |m1 K s₁ - m1 K s₂|).trans
      (abs_m1_sub_le hK hs₁.1 hs₂.1)
    calc (V / (1 + qMax) ^ 2) * |q₁ - q₂|
      _ = V * (1 / (1 + qMax) ^ 2) * |q₁ - q₂| := by ring
      _ ≤ V * (1 / ((1 + q₁) * (1 + q₂)) + 2 * κ * (q₁ + q₂)) * |q₁ - q₂| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr_lb hV.le) (abs_nonneg _)
      _ = |V * (dgLoss κ q₁ - dgLoss κ q₂)| := by
          rw [hdg_fac, ← mul_assoc, mul_right_comm V (q₁ - q₂) _, abs_mul, abs_mul,
            abs_of_pos hV, abs_of_pos hbr_pos]
      _ = |m1 K s₁ - m1 K s₂| := by rw [hdg_eq]
  have hm : |q₁ - q₂| ≤ ((1 / K) * |s₁ - s₂|) / (V / (1 + qMax) ^ 2) :=
    (le_div_iff₀ (div_pos hV h1qM_pos)).mpr (by rw [mul_comm]; exact hV_lb)
  exact hm.trans_eq (by dsimp only [qMax]; field_simp [hK.ne', hV.ne', h1qM_pos.ne'])

private def clampedZeroOrderField (K V κ : ℝ) (_ : ℝ) (u : ℝ) : ℝ :=
  let s : ℝ := Set.projIcc 0 1 zero_le_one u;
  -m1 K s + V * κ * (qssaRoot K V κ s) ^ 2

private lemma clampedZeroOrderField_lipschitz {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    ∃ Lip : ℝ, 0 ≤ Lip ∧ ∀ t u v,
      |clampedZeroOrderField K V κ t u - clampedZeroOrderField K V κ t v| ≤ Lip * |u - v| := by
  let qMax := qssaRoot K V κ 1; let Lq := (1 + qMax) ^ 2 / (K * V)
  have hqMax_nn : 0 ≤ qMax := qssaRoot_nonneg K V κ 1
  have hLq_nn : 0 ≤ Lq := by positivity
  refine ⟨1 / K + 2 * V * κ * qMax * Lq, by positivity, fun _ u v ↦ ?_⟩
  let su : ℝ := Set.projIcc 0 1 zero_le_one u; let sv : ℝ := Set.projIcc 0 1 zero_le_one v
  have hsu : su ∈ Icc 0 1 := (Set.projIcc 0 1 zero_le_one u).2
  have hsv : sv ∈ Icc 0 1 := (Set.projIcc 0 1 zero_le_one v).2
  have hproj : |su - sv| ≤ |u - v| := by
    simpa [Subtype.dist_eq, Real.dist_eq] using (LipschitzWith.projIcc zero_le_one).dist_le_mul u v
  have hm1_lip : |m1 K su - m1 K sv| ≤ (1 / K) * |u - v| :=
    (abs_m1_sub_le hK hsu.1 hsv.1).trans (mul_le_mul_of_nonneg_left hproj (by positivity))
  let qu := qssaRoot K V κ su; let qv := qssaRoot K V κ sv
  have hqu_le : qu ≤ qMax := (strictMonoOn_qssaRoot hK hV hκ).monotoneOn ⟨hsu.1,
    hadm.imp id fun h ↦ ((strictMonoOn_m1_Ici hK).monotoneOn hsu.1 zero_le_one hsu.2).trans_lt h⟩
    ⟨zero_le_one, hadm⟩ hsu.2
  have hqv_le : qv ≤ qMax := (strictMonoOn_qssaRoot hK hV hκ).monotoneOn ⟨hsv.1,
    hadm.imp id fun h ↦ ((strictMonoOn_m1_Ici hK).monotoneOn hsv.1 zero_le_one hsv.2).trans_lt h⟩
    ⟨zero_le_one, hadm⟩ hsv.2
  have hq_lip : |qu - qv| ≤ Lq * |u - v| :=
    (abs_qssaRoot_sub_le hK hV hκ hsu hsv hadm).trans (mul_le_mul_of_nonneg_left hproj hLq_nn)
  have hq2_lip : |qu ^ 2 - qv ^ 2| ≤ 2 * qMax * Lq * |u - v| := by
    rw [show qu ^ 2 - qv ^ 2 = (qu + qv) * (qu - qv) by ring, abs_mul, abs_of_nonneg
      (add_nonneg (qssaRoot_nonneg K V κ su) (qssaRoot_nonneg K V κ sv))]
    exact (mul_le_mul (show qu + qv ≤ 2 * qMax by linarith) hq_lip (abs_nonneg _)
      (mul_nonneg zero_le_two hqMax_nn)).trans_eq (by ring)
  dsimp only [clampedZeroOrderField]
  change |(-m1 K su + V * κ * qu ^ 2) - (-m1 K sv + V * κ * qv ^ 2)| ≤ _
  rw [show (-m1 K su + V * κ * qu ^ 2) - (-m1 K sv + V * κ * qv ^ 2) =
    -(m1 K su - m1 K sv) + V * κ * (qu ^ 2 - qv ^ 2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hV.le hκ)]
  exact (add_le_add hm1_lip (mul_le_mul_of_nonneg_left hq2_lip (mul_nonneg hV.le hκ))).trans_eq
    (by ring)

/-- Global existence and uniqueness on `[0, ∞)` for the autonomous zero-order QSSA substrate ODE
with `sTilde 0 = 1`. -/
theorem existsUnique_zeroOrderQSSASubstrateSolution {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    ∃ sTilde : ℝ → ℝ, IsZeroOrderQSSASubstrateSolution K V κ sTilde ∧ sTilde 0 = 1 ∧
      ∀ sTilde' : ℝ → ℝ, IsZeroOrderQSSASubstrateSolution K V κ sTilde' → sTilde' 0 = 1 →
        EqOn sTilde' sTilde (Ici 0) := by
  obtain ⟨Lip, hLip_nn, hLip⟩ := clampedZeroOrderField_lipschitz hK hV hκ hadm
  let f := clampedZeroOrderField K V κ
  have hLip_norm : ∀ t ∈ Ici (0 : ℝ), ∀ u v : ℝ, ‖f t u - f t v‖ ≤ Lip * ‖u - v‖ :=
    fun t _ u v ↦ by simpa [Real.norm_eq_abs] using hLip t u v
  obtain ⟨sTilde, hs_ode⟩ := ODE.exists_isGlobalODESolutionIci (f := f) (L := fun _ ↦ Lip)
    continuousOn_const (fun _ ↦ continuousOn_const) hLip_norm 1
  have hs0 : sTilde 0 = 1 := hs_ode.apply_zero
  have hs_le_one : ∀ t ∈ Ici (0 : ℝ), sTilde t ≤ 1 := fun t ht ↦
    hs0 ▸ antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hs_ode.continuousOn
      (fun τ hτ ↦ (hs_ode.hasDerivWithinAt (interior_subset hτ)).mono interior_subset)
      (fun τ _ ↦ by
        let sc : ℝ := Set.projIcc 0 1 zero_le_one (sTilde τ)
        have hsc : sc ∈ Icc 0 1 := (Set.projIcc 0 1 zero_le_one (sTilde τ)).2
        have hadm_sc : 0 < κ ∨ m1 K sc < V := hadm.imp id fun h ↦
          ((strictMonoOn_m1_Ici hK).monotoneOn hsc.1 zero_le_one hsc.2).trans_lt h
        dsimp only [f, clampedZeroOrderField]
        linarith [(zeroOrderQssa_s_vel_bounds hK hV hκ hsc.1 hadm_sc).2.2.1, m1_nonneg hK hsc.1])
      (le_refl 0) ht ht
  have hs_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ sTilde t := fun t ht ↦
    ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := Lip) (F := f)
      (φ₁ := fun _ ↦ 0) (φ₂ := sTilde) (φ₁' := fun _ ↦ 0) (φ₂' := fun τ ↦ f τ (sTilde τ))
      hLip_nn continuousOn_const (hs_ode.continuousOn_Icc t)
      (fun τ _ ↦ hasDerivAt_const τ 0) (fun τ hτ ↦ hs_ode.hasDerivAt hτ.1)
      (fun τ _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        simpa [abs_of_nonneg (sub_nonneg.mpr hy)] using hLip τ y₁ y₂)
      (fun _ _ ↦ by
        have hsc0 : (Set.projIcc 0 1 zero_le_one (0 : ℝ) : ℝ) = 0 :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
        dsimp only [f, clampedZeroOrderField]; rw [hsc0, m1_zero, qssaRoot_zero]; ring_nf; rfl)
      (fun _ _ ↦ le_rfl) (by linarith [hs0]) t ⟨ht, le_rfl⟩
  have hs_sol : IsZeroOrderQSSASubstrateSolution K V κ sTilde := fun t ht ↦ by
    have hsc : (Set.projIcc 0 1 zero_le_one (sTilde t) : ℝ) = sTilde t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hs_nn t ht, hs_le_one t ht⟩)
    exact (hs_ode.hasDerivWithinAt ht).congr_deriv
      (by dsimp only [f, clampedZeroOrderField]; rw [hsc])
  refine ⟨sTilde, hs_sol, hs0, fun sTilde' hs' hs'0 ↦ ?_⟩
  have hs'_ode : ODE.IsGlobalODESolutionIci f 1 sTilde' := ⟨hs'.continuousOn, hs'0, fun t ht ↦ by
    obtain ⟨_, hs'_pos, hs'_le, _⟩ := hs'.s_pos_and_le_one hK hV hκ hadm hs'0 ht
    have hsc : (Set.projIcc 0 1 zero_le_one (sTilde' t) : ℝ) = sTilde' t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hs'_pos.le, hs'_le⟩)
    exact (hs' t ht).congr_deriv (by dsimp only [f, clampedZeroOrderField]; rw [hsc])⟩
  exact ODE.eqOn_of_isGlobalODESolutionIci continuousOn_const hLip_norm hs'_ode hs_ode

/-- Canonical global zero-order QSSA substrate trajectory `s̃(t)` on `[0, ∞)` with `s̃(0) = 1`. -/
def zeroOrderQssaSolS (K V κ : ℝ) : ℝ → ℝ :=
  if h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ (0 < κ ∨ m1 K 1 < V) then
    (existsUnique_zeroOrderQSSASubstrateSolution h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- Defining equality for `zeroOrderQssaSolS`. -/
theorem zeroOrderQssaSolS_def (K V κ : ℝ) :
    zeroOrderQssaSolS K V κ =
      if h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ (0 < κ ∨ m1 K 1 < V) then
        (existsUnique_zeroOrderQSSASubstrateSolution h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else 0 := rfl

private lemma zeroOrderQssaSolS_spec {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    IsZeroOrderQSSASubstrateSolution K V κ (zeroOrderQssaSolS K V κ) ∧
    zeroOrderQssaSolS K V κ 0 = 1 ∧
    ∀ s' : ℝ → ℝ, IsZeroOrderQSSASubstrateSolution K V κ s' → s' 0 = 1 →
      EqOn s' (zeroOrderQssaSolS K V κ) (Ici 0) := by
  have h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ (0 < κ ∨ m1 K 1 < V) := ⟨hK, hV, hκ, hadm⟩
  simpa only [zeroOrderQssaSolS_def, dite_eq_left_of_eq_true (eq_true h)] using
    (existsUnique_zeroOrderQSSASubstrateSolution hK hV hκ hadm).choose_spec

/-- Canonical global zero-order QSSA monoacylglycerol trajectory `p̃(t)` on `[0, ∞)`. -/
def zeroOrderQssaSolP (K V κ : ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t,
    V * (m2 (qssaRoot K V κ (zeroOrderQssaSolS K V κ τ)) +
      κ * (qssaRoot K V κ (zeroOrderQssaSolS K V κ τ)) ^ 2)

/-- Defining equality for `zeroOrderQssaSolP`. -/
theorem zeroOrderQssaSolP_def (K V κ t : ℝ) :
    zeroOrderQssaSolP K V κ t = ∫ τ in (0 : ℝ)..t,
      V * (m2 (qssaRoot K V κ (zeroOrderQssaSolS K V κ τ)) +
        κ * (qssaRoot K V κ (zeroOrderQssaSolS K V κ τ)) ^ 2) := rfl

@[simp, grind =]
theorem zeroOrderQssaSolP_zero (K V κ : ℝ) : zeroOrderQssaSolP K V κ 0 = 0 :=
  intervalIntegral.integral_same

/-- Canonical global zero-order QSSA fatty-acid trajectory `f̃(t)` on `[0, ∞)`. -/
def zeroOrderQssaSolF (K V κ : ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t,
    (m1 K (zeroOrderQssaSolS K V κ τ) + V * m2 (qssaRoot K V κ (zeroOrderQssaSolS K V κ τ)))

/-- Defining equality for `zeroOrderQssaSolF`. -/
theorem zeroOrderQssaSolF_def (K V κ t : ℝ) :
    zeroOrderQssaSolF K V κ t = ∫ τ in (0 : ℝ)..t,
      (m1 K (zeroOrderQssaSolS K V κ τ) + V * m2 (qssaRoot K V κ (zeroOrderQssaSolS K V κ τ))) :=
  rfl

@[simp, grind =]
theorem zeroOrderQssaSolF_zero (K V κ : ℝ) : zeroOrderQssaSolF K V κ 0 = 0 :=
  intervalIntegral.integral_same

/-- Defining properties of `(zeroOrderQssaSolS, zeroOrderQssaSolP, zeroOrderQssaSolF)`. -/
theorem isZeroOrderQSSASolution_zeroOrderQssaSol {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    IsZeroOrderQSSASolution K V κ
      (zeroOrderQssaSolS K V κ) (zeroOrderQssaSolP K V κ) (zeroOrderQssaSolF K V κ) ∧
    zeroOrderQssaSolS K V κ 0 = 1 ∧ zeroOrderQssaSolP K V κ 0 = 0 ∧
    zeroOrderQssaSolF K V κ 0 = 0 := by
  obtain ⟨hs_sol, hs0, _⟩ := zeroOrderQssaSolS_spec hK hV hκ hadm
  refine ⟨hs_sol.toZeroOrderQSSASolution hK hV hκ fun t ht ↦ ?_, hs0,
    zeroOrderQssaSolP_zero K V κ, zeroOrderQssaSolF_zero K V κ⟩
  obtain ⟨_, hpos, _, hadm_t⟩ := hs_sol.s_pos_and_le_one hK hV hκ hadm hs0 ht
  exact ⟨hpos.le, hadm_t⟩

/-- Initial condition `zeroOrderQssaSolS K V κ 0 = 1` in the admissible parameter regime. -/
theorem zeroOrderQssaSolS_zero {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    zeroOrderQssaSolS K V κ 0 = 1 :=
  (isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm).2.1

/-- Uniqueness of any `IsZeroOrderQSSASolution` with `(1, 0, 0)` initial data on `[0, ∞)`. -/
theorem eqOn_zeroOrderQssaSol {K V κ : ℝ} {sTilde pTilde fTilde : ℝ → ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V)
    (hsol : IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde)
    (hs0 : sTilde 0 = 1) (hp0 : pTilde 0 = 0) (hf0 : fTilde 0 = 0) :
    EqOn sTilde (zeroOrderQssaSolS K V κ) (Ici 0) ∧
    EqOn pTilde (zeroOrderQssaSolP K V κ) (Ici 0) ∧
    EqOn fTilde (zeroOrderQssaSolF K V κ) (Ici 0) := by
  have heqS := (zeroOrderQssaSolS_spec hK hV hκ hadm).2.2 sTilde hsol.toSubstrateSolution hs0
  obtain ⟨hcan, hsC0, hpC0, hfC0⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm
  refine ⟨heqS, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · linarith [zeroOrderQssa_glycerol_conservation hK hV hκ hadm hsol hs0 hp0 ht,
      zeroOrderQssa_glycerol_conservation hK hV hκ hadm hcan hsC0 hpC0 ht, heqS ht]
  · linarith [zeroOrderQssa_reduced_fattyAcid_conservation hK hV hκ hadm hsol hs0 hf0 ht,
      zeroOrderQssa_reduced_fattyAcid_conservation hK hV hκ hadm hcan hsC0 hfC0 ht, heqS ht]

/-- Global existence and uniqueness for the three-species zero-order QSSA ODE system on `[0, ∞)`. -/
theorem existsUnique_zeroOrderQSSASolution {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    ∃ sTilde pTilde fTilde : ℝ → ℝ,
      IsZeroOrderQSSASolution K V κ sTilde pTilde fTilde ∧
      sTilde 0 = 1 ∧ pTilde 0 = 0 ∧ fTilde 0 = 0 ∧
      ∀ sTilde' pTilde' fTilde' : ℝ → ℝ,
        IsZeroOrderQSSASolution K V κ sTilde' pTilde' fTilde' →
        sTilde' 0 = 1 → pTilde' 0 = 0 → fTilde' 0 = 0 →
        EqOn sTilde' sTilde (Ici 0) ∧ EqOn pTilde' pTilde (Ici 0) ∧
          EqOn fTilde' fTilde (Ici 0) := by
  obtain ⟨hcan, hs0, hp0, hf0⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm
  exact ⟨zeroOrderQssaSolS K V κ, zeroOrderQssaSolP K V κ, zeroOrderQssaSolF K V κ,
    hcan, hs0, hp0, hf0, fun _ _ _ hsol hs' hp' hf' ↦
      eqOn_zeroOrderQssaSol hK hV hκ hadm hsol hs' hp' hf'⟩

/-- Pointwise positivity, unit upper bound, and QSSA admissibility of `zeroOrderQssaSolS` on
`[0, ∞)`. -/
theorem zeroOrderQssaSolS_pos_and_le_one {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / K) ≤ zeroOrderQssaSolS K V κ t ∧ 0 < zeroOrderQssaSolS K V κ t ∧
      zeroOrderQssaSolS K V κ t ≤ 1 ∧ (0 < κ ∨ m1 K (zeroOrderQssaSolS K V κ t) < V) :=
  (isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm).1.toSubstrateSolution.s_pos_and_le_one
    hK hV hκ hadm (zeroOrderQssaSolS_zero hK hV hκ hadm) ht

/-- Conservation identity `zeroOrderQssaSolP K V κ t = 1 - zeroOrderQssaSolS K V κ t` on
`[0, ∞)`. -/
theorem zeroOrderQssaSolP_eq_one_sub_s {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) {t : ℝ} (ht : 0 ≤ t) :
    zeroOrderQssaSolP K V κ t = 1 - zeroOrderQssaSolS K V κ t := by
  obtain ⟨hcan, hs0, hp0, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm
  linarith [zeroOrderQssa_glycerol_conservation hK hV hκ hadm hcan hs0 hp0 ht]

/-- Conservation identity `zeroOrderQssaSolF K V κ t = 2 - 2 * zeroOrderQssaSolS K V κ t` on
`[0, ∞)`. -/
theorem zeroOrderQssaSolF_eq_two_sub_two_s {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) {t : ℝ} (ht : 0 ≤ t) :
    zeroOrderQssaSolF K V κ t = 2 - 2 * zeroOrderQssaSolS K V κ t := by
  obtain ⟨hcan, hs0, _, hf0⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm
  linarith [zeroOrderQssa_reduced_fattyAcid_conservation hK hV hκ hadm hcan hs0 hf0 ht]

/-- Strict decay of `zeroOrderQssaSolS` and strict growth of `zeroOrderQssaSolP` and
`zeroOrderQssaSolF` on `[0, ∞)`. -/
theorem strictMono_and_anti_zeroOrderQssaSol {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    StrictAntiOn (zeroOrderQssaSolS K V κ) (Ici 0) ∧
    StrictMonoOn (zeroOrderQssaSolP K V κ) (Ici 0) ∧
    StrictMonoOn (zeroOrderQssaSolF K V κ) (Ici 0) := by
  obtain ⟨hcan, _, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ici 0) hcan.continuousOn_s fun t ht ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcan.continuousOn_p fun t ht ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcan.continuousOn_f fun t ht ↦ ?_⟩
  · rw [interior_Ici] at ht; rw [(hcan.hasDerivAt_s ht).deriv]
    obtain ⟨_, hs_pos, _, hadm_t⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht.le
    have hb := (zeroOrderQssa_s_vel_bounds hK hV hκ hs_pos.le hadm_t).2.2.2 hs_pos
    exact hb.1.trans hb.2
  · rw [interior_Ici] at ht; rw [(hcan.hasDerivAt_p ht).deriv]
    obtain ⟨_, hs_pos, _, hadm_t⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht.le
    exact mul_pos hV (add_pos_of_pos_of_nonneg (m2_pos (qssaRoot_pos hK hV hκ hs_pos hadm_t))
      (by positivity))
  · rw [interior_Ici] at ht; rw [(hcan.hasDerivAt_f ht).deriv]
    obtain ⟨_, hs_pos, _, hadm_t⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht.le
    exact add_pos (m1_pos hK hs_pos) (mul_pos hV (m2_pos (qssaRoot_pos hK hV hκ hs_pos hadm_t)))

/-- Explicit exponential decay bound `zeroOrderQssaSolS K V κ t ≤ exp (-(1 / (2 * (K + 1))) * t)`
for all `t ≥ 0`. -/
theorem zeroOrderQssaSolS_le_exp_neg {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) {t : ℝ} (ht : 0 ≤ t) :
    zeroOrderQssaSolS K V κ t ≤ Real.exp (-(1 / (2 * (K + 1))) * t) := by
  obtain ⟨hcan, hs0, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm
  let sT := zeroOrderQssaSolS K V κ
  simpa [sT, hs0] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := sT) (V' := fun τ ↦ -m1 K (sT τ) + V * κ * (qssaRoot K V κ (sT τ)) ^ 2)
    (a := 0) (lam := 1 / (2 * (K + 1))) hcan.continuousOn_s
    (fun τ hτ ↦ (hcan τ hτ).1.mono (Ici_subset_Ici.mpr hτ))
    (fun τ hτ ↦ by
      obtain ⟨_, hs_pos, hs_le, hadm_τ⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm hτ
      have hm1_lb : sT τ / (K + 1) ≤ m1 K (sT τ) := by
        rw [m1_def]; exact div_le_div_of_nonneg_left hs_pos.le (by linarith) (by linarith)
      calc -m1 K (sT τ) + V * κ * (qssaRoot K V κ (sT τ)) ^ 2
        _ ≤ -m1 K (sT τ) / 2 := (zeroOrderQssa_s_vel_bounds hK hV hκ hs_pos.le hadm_τ).2.2.1
        _ ≤ -(sT τ / (K + 1)) / 2 := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right hm1_lb zero_le_two
        _ = -(1 / (2 * (K + 1))) * sT τ := by field_simp [(by linarith : K + 1 ≠ 0)]) ht

/-- Asymptotic convergence `(s̃(t), q̃(s̃(t)), p̃(t), f̃(t)) → (0, 0, 1, 2)` as `t → ∞` for the
canonical zero-order QSSA trajectory. -/
theorem tendsto_zeroOrderQssaSol_equilibrium {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    Tendsto (zeroOrderQssaSolS K V κ) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ qssaRoot K V κ (zeroOrderQssaSolS K V κ t)) atTop (𝓝 0) ∧
    Tendsto (zeroOrderQssaSolP K V κ) atTop (𝓝 1) ∧
    Tendsto (zeroOrderQssaSolF K V κ) atTop (𝓝 2) := by
  let sT := zeroOrderQssaSolS K V κ
  have hrate_pos : 0 < (1 / (2 * (K + 1)) : ℝ) := by positivity
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / (2 * (K + 1))) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hrate_pos) tendsto_id)
  have hs_tend : Tendsto sT atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (eventually_atTop.mpr ⟨0, fun _ ht ↦
        (zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht).2.1.le⟩)
      (eventually_atTop.mpr ⟨0, fun _ ht ↦ zeroOrderQssaSolS_le_exp_neg hK hV hκ hadm ht⟩)
  have hq_tend : Tendsto (fun t ↦ qssaRoot K V κ (sT t)) atTop (𝓝 0) := by
    have hc0 := ((continuousOn_qssaRoot hK hV hκ) 0
      ⟨le_rfl, hadm.imp id fun _ ↦ by simpa using hV⟩).tendsto
    have hcomp := hc0.comp <| tendsto_nhdsWithin_iff.mpr ⟨hs_tend, eventually_atTop.mpr ⟨0,
      fun t ht ↦ ⟨(zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht).2.1.le,
        (zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht).2.2.2⟩⟩⟩
    rwa [qssaRoot_zero] at hcomp
  exact ⟨hs_tend, hq_tend,
    (by simpa using tendsto_const_nhds.sub hs_tend :
      Tendsto (fun t ↦ 1 - sT t) atTop (𝓝 1)).congr'
      (eventually_atTop.mpr ⟨0, fun _ ht ↦ (zeroOrderQssaSolP_eq_one_sub_s hK hV hκ hadm ht).symm⟩),
    (by simpa using tendsto_const_nhds.sub (hs_tend.const_mul 2) :
      Tendsto (fun t ↦ 2 - 2 * sT t) atTop (𝓝 2)).congr'
      (eventually_atTop.mpr ⟨0, fun _ ht ↦
        (zeroOrderQssaSolF_eq_two_sub_two_s hK hV hκ hadm ht).symm⟩)⟩

/-- Initial QSSA root agreement `q̃(s̃(0)) = q̃(s(0)) = q̃(1) > 0` versus initial-layer mismatch
`q(0) = 0 ≠ q̃(1)` for pure-TG initial data. -/
theorem zeroOrderQssa_initial_root_and_mismatch {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    qssaRoot K V κ (zeroOrderQssaSolS K V κ 0) =
      qssaRoot K V κ (lipolysisSolS K L V κ 0 0) ∧
    0 < qssaRoot K V κ 1 ∧
    lipolysisSolQ K L V κ 0 0 = 0 ∧
    lipolysisSolQ K L V κ 0 0 ≠ qssaRoot K V κ (zeroOrderQssaSolS K V κ 0) := by
  obtain ⟨_, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsT0 := zeroOrderQssaSolS_zero hK hV hκ hadm
  have hq1_pos : 0 < qssaRoot K V κ 1 := qssaRoot_pos hK hV hκ zero_lt_one hadm
  exact ⟨by rw [hsT0, hs0], hq1_pos, hq0, by rw [hq0, hsT0]; exact hq1_pos.ne⟩

/-- Without transacylation (`κ = 0`, `m1 K 1 < V`), `zeroOrderQssaSolS K V 0` agrees identically
on `[0, ∞)` with `lipolysisSolS K L V 0 0`. -/
theorem eqOn_zeroOrderQssaSolS_of_kappa_zero {K L V : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hm1 : m1 K 1 < V) :
    EqOn (lipolysisSolS K L V 0 0) (zeroOrderQssaSolS K V 0) (Ici 0) := by
  obtain ⟨hsol, hs0, _, _, _⟩ :=
    isLipolysisSolution_lipolysisSol hK hL hV (le_refl (0 : ℝ)) le_rfl
  exact (zeroOrderQssaSolS_spec hK hV le_rfl (Or.inr hm1)).2.2 _
    (fun t ht ↦ ((hsol t ht).1).congr_deriv (by ring)) hs0

/-- With active transacylation (`κ > 0`), the initial right-hand derivative of `zeroOrderQssaSolS`
strictly exceeds that of `lipolysisSolS K L V κ 0` at `t = 0`, and throughout
`t ∈ (0, dgPeakTime K L V κ]`, both `lipolysisSolS K L V κ 0 t < zeroOrderQssaSolS K V κ t` and
`qssaRoot K V κ (lipolysisSolS K L V κ 0 t) < qssaRoot K V κ (zeroOrderQssaSolS K V κ t)` hold. -/
theorem lipolysisSolS_lt_zeroOrderQssaSolS_on_initial_layer {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 < κ) :
    let s := lipolysisSolS K L V κ 0;
    let sTilde := zeroOrderQssaSolS K V κ;
    let t_m := dgPeakTime K L V κ;
    HasDerivWithinAt s (-m1 K 1) (Ici 0) 0 ∧
    HasDerivWithinAt sTilde (-m1 K 1 + V * κ * (qssaRoot K V κ 1) ^ 2) (Ici 0) 0 ∧
    -m1 K 1 < -m1 K 1 + V * κ * (qssaRoot K V κ 1) ^ 2 ∧
    ∀ t ∈ Ioc 0 t_m,
      s t < sTilde t ∧ qssaRoot K V κ (s t) < qssaRoot K V κ (sTilde t) := by
  intro s sTilde t_m
  have hadm : 0 < κ ∨ m1 K 1 < V := Or.inl hκ
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ.le le_rfl
  obtain ⟨hcan, hsT0, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ.le hadm
  have hsq := hsol.toSQSubsystem
  have hd_s0 : HasDerivWithinAt s (-m1 K 1) (Ici 0) 0 :=
    ((hsol 0 (le_refl 0)).1).congr_deriv (by rw [hs0, hq0]; ring)
  have hd_sT0 : HasDerivWithinAt sTilde (-m1 K 1 + V * κ * (qssaRoot K V κ 1) ^ 2) (Ici 0) 0 :=
    ((hcan 0 (le_refl 0)).1).congr_deriv (by rw [hsT0])
  have hq1_pos : 0 < qssaRoot K V κ 1 := qssaRoot_pos hK hV hκ.le zero_lt_one hadm
  have hvel_lt : -m1 K 1 < -m1 K 1 + V * κ * (qssaRoot K V κ 1) ^ 2 := by
    linarith [show 0 < V * κ * (qssaRoot K V κ 1) ^ 2 by positivity]
  obtain ⟨Lip, hLip_nn, hLip⟩ := clampedZeroOrderField_lipschitz hK hV hκ.le hadm
  let F := clampedZeroOrderField K V κ
  have hpos_q := (strictMonoOn_q_Icc_dgPeakTime hK hL hV hκ.le).1
  have hlt_s : ∀ t ∈ Ioc 0 t_m, s t < sTilde t := by
    refine ODE.ode_comparison_lt_of_le_of_strict (a := 0) (b := t_m) (K := Lip) (F := F)
      (φ₁ := s) (φ₂ := sTilde)
      (φ₁' := fun τ ↦ -m1 K (s τ) + V * κ * (lipolysisSolQ K L V κ 0 τ) ^ 2)
      (φ₂' := fun τ ↦ -m1 K (sTilde τ) + V * κ * (qssaRoot K V κ (sTilde τ)) ^ 2)
      hLip_nn (hsq.continuousOn_s.mono Icc_subset_Ici_self)
      (hcan.continuousOn_s.mono Icc_subset_Ici_self)
      (fun τ hτ ↦ hsq.hasDerivAt_s hτ.1) (fun τ hτ ↦ hcan.hasDerivAt_s hτ.1)
      (fun τ _ y₁ y₂ ↦ hLip τ y₁ y₂) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
      (by linarith [hs0, hsT0])
    · have hs_pos : 0 < s τ := hsq.s_pos hK hL hV hκ.le hs0 hq0.symm.le hτ.1.le
      have hq_nn : 0 ≤ lipolysisSolQ K L V κ 0 τ :=
        hsq.q_nonneg hK hL hV hκ.le (by linarith) hq0.symm.le hτ.1.le
      have hq0_le : lipolysisSolQ K L V κ 0 0 ≤ qssaRoot K V κ 1 := by
        rw [hq0]; exact qssaRoot_nonneg K V κ 1
      have hs_le : s τ ≤ 1 := (s_le_one_and_q_le_qssaRoot_one hK hL hV hκ.le hadm hsq hs0
        hq0.symm.le hq0_le τ hτ.1.le).1
      have hsc : (Set.projIcc 0 1 zero_le_one (s τ) : ℝ) = s τ :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hs_pos.le, hs_le⟩)
      dsimp only [F, clampedZeroOrderField]; rw [hsc]
      have hw_neg : qssaPerturb K V κ s (lipolysisSolQ K L V κ 0) τ < 0 :=
        ((q_deriv_sign_iff_qssaPerturb hK hL hV hκ.le hs_pos.le hq_nn (Or.inl hκ)).1).mp
          (hpos_q τ ⟨hτ.1.le, hτ.2⟩)
      rw [qssaPerturb_def] at hw_neg
      have hsq_lt : (lipolysisSolQ K L V κ 0 τ) ^ 2 < (qssaRoot K V κ (s τ)) ^ 2 := sq_lt_sq.mpr
        (by rw [abs_of_nonneg hq_nn, abs_of_nonneg (qssaRoot_nonneg _ _ _ _)]; linarith)
      nlinarith [mul_pos hV hκ]
    · obtain ⟨_, hsT_pos, hsT_le, _⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ.le hadm hτ.1.le
      have hsc : (Set.projIcc 0 1 zero_le_one (sTilde τ) : ℝ) = sTilde τ :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hsT_pos.le, hsT_le⟩)
      dsimp only [F, clampedZeroOrderField]; rw [hsc]
  refine ⟨hd_s0, hd_sT0, hvel_lt, fun t ht ↦ ⟨hlt_s t ht, ?_⟩⟩
  have hs_pos : 0 < s t := hsq.s_pos hK hL hV hκ.le hs0 hq0.symm.le ht.1.le
  obtain ⟨_, hsT_pos, _, _⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ.le hadm ht.1.le
  exact strictMonoOn_qssaRoot hK hV hκ.le ⟨hs_pos.le, Or.inl hκ⟩ ⟨hsT_pos.le, Or.inl hκ⟩
    (hlt_s t ht)

/-! ## 3. First-Order Large-`L` Asymptotic Expansion and Repaired Reduced System -/

/-- Rescaled `ε = 1 / L` fast diacylglycerol equation along any `(s, q)` subsystem solution. -/
theorem hasDerivWithinAt_rescaled_largeL_q {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hL : 0 < L) (hsq : IsSQSubsystemSolution K L V κ s q) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ (1 / L) * q τ) (m1 K (s t) - V * dgLoss κ (q t)) (Ici 0) t :=
  ((hsq t ht).2.const_mul (1 / L)).congr_deriv (by field_simp [hL.ne'])

/-- First-order large-`L` diacylglycerol correction coefficient
`q₁(s) = -(K / (K + s) ^ 2) * (-m1 K s + V * κ * q̃(s) ^ 2) / (V * d'(q̃(s))) ^ 2`. -/
def largeLQ1 (K V κ s : ℝ) : ℝ :=
  -(K / (K + s) ^ 2) * (-m1 K s + V * κ * (qssaRoot K V κ s) ^ 2) /
    (V * (1 / (1 + qssaRoot K V κ s) ^ 2 + 4 * κ * qssaRoot K V κ s)) ^ 2

/-- Defining equality for `largeLQ1`. -/
theorem largeLQ1_def (K V κ s : ℝ) :
    largeLQ1 K V κ s =
      -(K / (K + s) ^ 2) * (-m1 K s + V * κ * (qssaRoot K V κ s) ^ 2) /
        (V * (1 / (1 + qssaRoot K V κ s) ^ 2 + 4 * κ * qssaRoot K V κ s)) ^ 2 := rfl

@[simp, grind =]
theorem largeLQ1_zero (K V κ : ℝ) : largeLQ1 K V κ 0 = 0 := by
  rw [largeLQ1_def, m1_zero, qssaRoot_zero]; ring

/-- Nonnegativity of `largeLQ1 K V κ s` for `0 ≤ s` and strict positivity for `0 < s`. -/
theorem largeLQ1_nonneg_and_pos {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hadm : 0 < κ ∨ m1 K s < V) :
    0 ≤ largeLQ1 K V κ s ∧ (0 < s → 0 < largeLQ1 K V κ s) := by
  rw [largeLQ1_def]
  let qT := qssaRoot K V κ s
  have hq_nn : 0 ≤ qT := qssaRoot_nonneg K V κ s
  have hd_pos : 0 < V * (1 / (1 + qT) ^ 2 + 4 * κ * qT) :=
    mul_pos hV (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
  have hm1_d_pos : 0 < K / (K + s) ^ 2 := div_pos hK (by positivity)
  have hb := zeroOrderQssa_s_vel_bounds hK hV hκ hs hadm
  have hvel_np : -m1 K s + V * κ * qT ^ 2 ≤ 0 := by
    linarith [hb.2.2.1, m1_nonneg hK hs]
  refine ⟨div_nonneg (by nlinarith) (sq_pos_of_pos hd_pos).le, fun hs_pos ↦ ?_⟩
  have hvel_neg : -m1 K s + V * κ * qT ^ 2 < 0 := (hb.2.2.2 hs_pos).1.trans (hb.2.2.2 hs_pos).2
  exact div_pos (by nlinarith) (sq_pos_of_pos hd_pos)

/-- Strict positivity `0 < largeLQ1 K V κ s` for `0 < s` in the admissible regime. -/
theorem largeLQ1_pos {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 < s) (hadm : 0 < κ ∨ m1 K s < V) :
    0 < largeLQ1 K V κ s :=
  (largeLQ1_nonneg_and_pos hK hV hκ hs.le hadm).2 hs

/-- First-order large-`L` diacylglycerol approximation `q̃(s) + (1 / L) * largeLQ1 K V κ s`. -/
def largeLQApprox (K L V κ s : ℝ) : ℝ :=
  qssaRoot K V κ s + (1 / L) * largeLQ1 K V κ s

/-- Defining equality for `largeLQApprox`. -/
theorem largeLQApprox_def (K L V κ s : ℝ) :
    largeLQApprox K L V κ s = qssaRoot K V κ s + (1 / L) * largeLQ1 K V κ s := rfl

/-- Implicit chain-rule identity for the `O(ε)` diacylglycerol coefficient along any differentiable
substrate curve `s` that stays nonnegative near `t`. -/
theorem largeL_q1_chain_rule {K V κ : ℝ} {s : ℝ → ℝ} {t : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hs_diff : DifferentiableAt ℝ s t) (hs_nn : ∀ᶠ τ in 𝓝 t, 0 ≤ s τ)
    (hadm : 0 < κ ∨ m1 K (s t) < V) :
    let qT := qssaRoot K V κ (s t);
    let dDeriv := 1 / (1 + qT) ^ 2 + 4 * κ * qT;
    HasDerivAt (fun τ ↦ qssaRoot K V κ (s τ))
      (((K / (K + s t) ^ 2) * deriv s t) / (V * dDeriv)) t ∧
    -(deriv (fun τ ↦ qssaRoot K V κ (s τ)) t) / (V * dDeriv) =
      -((K / (K + s t) ^ 2) * deriv s t) / (V * dDeriv) ^ 2 := by
  intro qT dDeriv
  have hq_nn : 0 ≤ qT := qssaRoot_nonneg K V κ (s t)
  have hVd_ne : V * dDeriv ≠ 0 :=
    (mul_pos hV (add_pos_of_pos_of_nonneg (by positivity) (by positivity))).ne'
  have hcomp : HasDerivAt (fun τ ↦ qssaRoot K V κ (s τ))
      (((K / (K + s t) ^ 2) * deriv s t) / (V * dDeriv)) t := by
    have hw := (hasDerivWithinAt_qssaRoot hK hV hκ hs_nn.self_of_nhds hadm).comp t
      (hs_diff.hasDerivAt.hasDerivWithinAt (s := {τ : ℝ | 0 ≤ s τ})) fun _ h ↦ h
    exact (hw.hasDerivAt hs_nn).congr_deriv (by ring)
  exact ⟨hcomp, by rw [hcomp.deriv]; field_simp [hVd_ne]⟩

/-- Exact `O(ε)` decomposition of the unexpanded `q₁` formula when inserting `s' = -m1(s) + V κ q²`
with `q = q̃ + ε * w`. -/
theorem largeL_q1_from_full_s_vel {K V κ s ε w : ℝ} :
    let qT := qssaRoot K V κ s;
    let dDeriv := 1 / (1 + qT) ^ 2 + 4 * κ * qT;
    -((K / (K + s) ^ 2) * (-m1 K s + V * κ * (qT + ε * w) ^ 2)) / (V * dDeriv) ^ 2 =
      largeLQ1 K V κ s -
        ε * ((K / (K + s) ^ 2) * V * κ * (2 * qT * w + ε * w ^ 2) / (V * dDeriv) ^ 2) := by
  intro qT dDeriv; rw [largeLQ1_def]; ring

private lemma m2_taylor_two {qT δ : ℝ} (h1 : 1 + qT ≠ 0) (h2 : 1 + qT + δ ≠ 0) :
    m2 (qT + δ) = m2 qT + (1 / (1 + qT) ^ 2) * δ - δ ^ 2 / ((1 + qT) ^ 2 * (1 + qT + δ)) := by
  have h2' : 1 + (qT + δ) ≠ 0 := by rwa [← add_assoc]
  rw [m2_def, m2_def]; field_simp [h1, h2, h2']; ring

private lemma one_le_taylor_denom {q δ : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ q + δ) :
    1 ≤ (1 + q) ^ 2 * (1 + q + δ) := by
  nlinarith [show 1 ≤ (1 + q) ^ 2 by nlinarith]

/-- Exact second-order algebraic identity and `O(ε²)` Taylor remainder bound for substituting
`q = q̃(s) + ε * q₁` into `m1 K s - V * dgLoss κ q`. -/
theorem largeL_dgLoss_taylor_rem {K V κ s q₁ ε : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hadm : 0 < κ ∨ m1 K s < V)
    (hq_pert : 0 ≤ qssaRoot K V κ s + ε * q₁) :
    let qT := qssaRoot K V κ s;
    let dDeriv := 1 / (1 + qT) ^ 2 + 4 * κ * qT;
    m1 K s - V * dgLoss κ (qT + ε * q₁) - ε * (-V * dDeriv * q₁) =
      -V * (2 * κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) * q₁ ^ 2 * ε ^ 2 ∧
    |m1 K s - V * dgLoss κ (qT + ε * q₁) - ε * (-V * dDeriv * q₁)| ≤
      V * (2 * κ + 1) * q₁ ^ 2 * ε ^ 2 := by
  intro qT dDeriv
  have hq_nn : 0 ≤ qT := qssaRoot_nonneg K V κ s
  have hspec : V * dgLoss κ qT = m1 K s := qssaRoot_spec hK hV hκ hs hadm
  have hid : m1 K s - V * dgLoss κ (qT + ε * q₁) - ε * (-V * dDeriv * q₁) =
      -V * (2 * κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) * q₁ ^ 2 * ε ^ 2 := by
    rw [← hspec, dgLoss_def, dgLoss_def,
      m2_taylor_two (qT := qT) (δ := ε * q₁) (by linarith) (by linarith)]
    dsimp only [dDeriv]; ring
  refine ⟨hid, ?_⟩
  have hden : 1 ≤ (1 + qT) ^ 2 * (1 + qT + ε * q₁) := one_le_taylor_denom hq_nn hq_pert
  have habs : |2 * κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))| ≤ 2 * κ + 1 :=
    abs_le.mpr ⟨by linarith [div_le_self zero_le_one hden],
      by linarith [div_nonneg zero_le_one (zero_le_one.trans hden)]⟩
  have hrew : -V * (2 * κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) * q₁ ^ 2 * ε ^ 2 =
      -(V * (2 * κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) * (q₁ ^ 2 * ε ^ 2)) := by ring
  rw [hid, hrew, abs_neg, abs_mul, abs_mul, abs_of_pos hV,
    abs_of_nonneg (mul_nonneg (sq_nonneg q₁) (sq_nonneg ε))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hV.le)
    (mul_nonneg (sq_nonneg q₁) (sq_nonneg ε))).trans_eq (by ring)

/-- Counterexample to the missing `V * κ` factor in the uncorrected first-order large-`L`
substrate velocity:
1. At `K = 1, V = 2, κ = 0, s = 1` (`m1 1 1 = 1 / 2 < 2`, `q̃ = 1 / 3`), for every `L > 0` the
   exact `lipolysisSolS 1 L 2 0 0` initial velocity equals `-1 / 2` independently of `ε = 1 / L`,
   whereas the uncorrected formula equals `-1 / 2 + (16 / 243) * ε ≠ -1 / 2` for every `ε > 0`.
2. At `K = 1, V = 2, κ = 1, s = 1` (`κ > 0`, `V * κ = 2 ≠ 1`), the `ε`-derivative at `0` of
   `-m1 1 1 + 2 * 1 * (q̃ + ε * largeLQ1 1 2 1 1) ^ 2` differs strictly from the uncorrected
   `ε`-linear coefficient, and no `O(ε²)` remainder bound holds on `(0, ∞)`. -/
theorem errata_largeL_s_first_order_missing_V_kappa :
    let printedSVel := fun (K V κ ε s : ℝ) ↦
      let qT := qssaRoot K V κ s;
      let dDeriv := 1 / (1 + qT) ^ 2 + 4 * κ * qT;
      (1 - 2 * ε * qT * (K / (K + s) ^ 2) / (V * dDeriv) ^ 2) * (-m1 K s + V * κ * qT ^ 2);
    (m1 1 1 = 1 / 2 ∧ qssaRoot 1 2 0 1 = 1 / 3 ∧
      (∀ L > 0, HasDerivWithinAt (lipolysisSolS 1 L 2 0 0) (-1 / 2) (Ici 0) 0) ∧
      (∀ ε : ℝ, printedSVel 1 2 0 ε 1 = -1 / 2 + (16 / 243) * ε) ∧
      HasDerivAt (fun ε : ℝ ↦ printedSVel 1 2 0 ε 1) (16 / 243) 0 ∧
      (∀ ε > 0, printedSVel 1 2 0 ε 1 ≠ -1 / 2)) ∧
    (let qT := qssaRoot 1 2 1 1;
     let q₁ := largeLQ1 1 2 1 1;
     HasDerivAt (fun ε : ℝ ↦ -m1 1 1 + 2 * 1 * (qT + ε * q₁) ^ 2) (4 * qT * q₁) 0 ∧
     HasDerivAt (fun ε : ℝ ↦ printedSVel 1 2 1 ε 1) (2 * qT * q₁) 0 ∧
     4 * qT * q₁ ≠ 2 * qT * q₁ ∧
     ¬ ∃ C : ℝ, ∀ ε > 0,
       |(-m1 1 1 + 2 * 1 * (qT + ε * q₁) ^ 2) - printedSVel 1 2 1 ε 1| ≤ C * ε ^ 2) := by
  intro printedSVel
  have hm1_1 : m1 1 1 = 1 / 2 := by rw [m1_def]; norm_num
  have hq0_val : qssaRoot 1 2 0 1 = 1 / 3 := (eq_qssaRoot_of_dgLoss_eq zero_lt_one (by norm_num)
    le_rfl zero_le_one (by norm_num) (by rw [dgLoss_def, m2_def, m1_def]; norm_num)).symm
  have hsol_deriv : ∀ L > 0, HasDerivWithinAt (lipolysisSolS 1 L 2 0 0) (-1 / 2) (Ici 0) 0 :=
    fun L hL ↦ by
      obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol zero_lt_one hL
        (by norm_num : (0 : ℝ) < 2) (le_refl 0) le_rfl
      exact ((hsol 0 (le_refl 0)).1).congr_deriv (by rw [hs0, hq0, hm1_1]; norm_num)
  have hprinted0 : ∀ ε : ℝ, printedSVel 1 2 0 ε 1 = -1 / 2 + (16 / 243) * ε := fun _ ↦ by
    dsimp only [printedSVel]; rw [hq0_val, hm1_1]; norm_num; ring
  have hprinted0_d : HasDerivAt (fun ε : ℝ ↦ printedSVel 1 2 0 ε 1) (16 / 243) 0 := by
    rw [funext hprinted0]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (16 / 243 : ℝ)).const_add (-1 / 2 : ℝ)).congr_deriv
      (by ring)
  refine ⟨⟨hm1_1, hq0_val, hsol_deriv, hprinted0, hprinted0_d,
    fun ε hε ↦ by rw [hprinted0]; linarith⟩, ?_⟩
  let qT := qssaRoot 1 2 1 1; let q₁ := largeLQ1 1 2 1 1
  have hprod_pos : 0 < qT * q₁ := mul_pos
    (qssaRoot_pos zero_lt_one (by norm_num) zero_le_one zero_lt_one (Or.inl zero_lt_one))
    (largeLQ1_pos zero_lt_one (by norm_num) zero_le_one zero_lt_one (Or.inl zero_lt_one))
  have htrue_poly : ∀ ε : ℝ, -m1 1 1 + 2 * 1 * (qT + ε * q₁) ^ 2 =
      (-m1 1 1 + 2 * 1 * qT ^ 2) + (4 * qT * q₁) * ε + (2 * q₁ ^ 2) * ε ^ 2 := fun _ ↦ by ring
  have hprint_lin : ∀ ε : ℝ, printedSVel 1 2 1 ε 1 =
      (-m1 1 1 + 2 * 1 * qT ^ 2) + (2 * qT * q₁) * ε := fun _ ↦ by
    dsimp only [printedSVel, qT, q₁]; rw [largeLQ1_def]; ring
  have hd_true : HasDerivAt (fun ε : ℝ ↦ -m1 1 1 + 2 * 1 * (qT + ε * q₁) ^ 2) (4 * qT * q₁) 0 := by
    rw [funext htrue_poly]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul (4 * qT * q₁)).const_add _).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * q₁ ^ 2))).congr_deriv (by ring)
  have hd_print : HasDerivAt (fun ε : ℝ ↦ printedSVel 1 2 1 ε 1) (2 * qT * q₁) 0 := by
    rw [funext hprint_lin]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (2 * qT * q₁)).const_add _).congr_deriv (by ring)
  refine ⟨hd_true, hd_print, by linarith, fun ⟨C, hC⟩ ↦ ?_⟩
  let D : ℝ := max C 0 + 2 * q₁ ^ 2 + 1; have hD_pos : 0 < D := by positivity
  let ε₀ : ℝ := (qT * q₁) / D; have hε₀_pos : 0 < ε₀ := div_pos hprod_pos hD_pos
  have hbd := hC ε₀ hε₀_pos
  rw [show (-m1 1 1 + 2 * 1 * (qT + ε₀ * q₁) ^ 2) - printedSVel 1 2 1 ε₀ 1 =
    2 * (qT * q₁) * ε₀ + 2 * q₁ ^ 2 * ε₀ ^ 2 by rw [htrue_poly, hprint_lin]; ring,
    abs_of_pos (by positivity)] at hbd
  have hCle : C * ε₀ ^ 2 ≤ max C 0 * ε₀ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg ε₀)
  have hmul : (max C 0 + 2 * q₁ ^ 2) * ε₀ * D = (max C 0 + 2 * q₁ ^ 2) * (qT * q₁) := by
    dsimp only [ε₀]; field_simp [hD_pos.ne']
  have hlt : (max C 0 + 2 * q₁ ^ 2) * ε₀ < qT * q₁ := by nlinarith [le_max_right C 0]
  nlinarith

/-- Repaired first-order large-`L` substrate velocity
`(1 - 2 * ε * V * κ * q̃ * (K / (K + s) ^ 2) / (V * d'(q̃)) ^ 2) * (-m1 K s + V * κ * q̃ ^ 2)`. -/
def firstOrderLargeLSVel (K V κ ε s : ℝ) : ℝ :=
  let qT := qssaRoot K V κ s; let dDeriv := 1 / (1 + qT) ^ 2 + 4 * κ * qT
  (1 - 2 * ε * V * κ * qT * (K / (K + s) ^ 2) / (V * dDeriv) ^ 2) * (-m1 K s + V * κ * qT ^ 2)

/-- Defining equality for `firstOrderLargeLSVel`. -/
theorem firstOrderLargeLSVel_def (K V κ ε s : ℝ) :
    firstOrderLargeLSVel K V κ ε s =
      (1 - 2 * ε * V * κ * qssaRoot K V κ s * (K / (K + s) ^ 2) /
          (V * (1 / (1 + qssaRoot K V κ s) ^ 2 + 4 * κ * qssaRoot K V κ s)) ^ 2) *
        (-m1 K s + V * κ * (qssaRoot K V κ s) ^ 2) := rfl

@[simp, grind =]
theorem firstOrderLargeLSVel_zero_right (K V κ ε : ℝ) : firstOrderLargeLSVel K V κ ε 0 = 0 := by
  rw [firstOrderLargeLSVel_def, m1_zero, qssaRoot_zero]; ring

/-- First-order large-`L` monoacylglycerol velocity
`V * κ * q̃ ^ 2 + V * m2 q̃ + ε * V * (2 * κ * q̃ + 1 / (1 + q̃) ^ 2) * largeLQ1 K V κ s`. -/
def firstOrderLargeLPVel (K V κ ε s : ℝ) : ℝ :=
  let qT := qssaRoot K V κ s
  V * κ * qT ^ 2 + V * m2 qT + ε * V * (2 * κ * qT + 1 / (1 + qT) ^ 2) * largeLQ1 K V κ s

/-- Defining equality for `firstOrderLargeLPVel`. -/
theorem firstOrderLargeLPVel_def (K V κ ε s : ℝ) :
    firstOrderLargeLPVel K V κ ε s =
      V * κ * (qssaRoot K V κ s) ^ 2 + V * m2 (qssaRoot K V κ s) +
        ε * V * (2 * κ * qssaRoot K V κ s + 1 / (1 + qssaRoot K V κ s) ^ 2) *
          largeLQ1 K V κ s := rfl

@[simp, grind =]
theorem firstOrderLargeLPVel_zero_right (K V κ ε : ℝ) : firstOrderLargeLPVel K V κ ε 0 = 0 := by
  rw [firstOrderLargeLPVel_def, qssaRoot_zero, m2_zero, largeLQ1_zero]; ring

/-- First-order large-`L` fatty-acid velocity
`m1 K s + V * m2 q̃ + ε * V * (1 / (1 + q̃) ^ 2) * largeLQ1 K V κ s`. -/
def firstOrderLargeLFVel (K V κ ε s : ℝ) : ℝ :=
  let qT := qssaRoot K V κ s
  m1 K s + V * m2 qT + ε * V * (1 / (1 + qT) ^ 2) * largeLQ1 K V κ s

/-- Defining equality for `firstOrderLargeLFVel`. -/
theorem firstOrderLargeLFVel_def (K V κ ε s : ℝ) :
    firstOrderLargeLFVel K V κ ε s =
      m1 K s + V * m2 (qssaRoot K V κ s) +
        ε * V * (1 / (1 + qssaRoot K V κ s) ^ 2) * largeLQ1 K V κ s := rfl

@[simp, grind =]
theorem firstOrderLargeLFVel_zero_right (K V κ ε : ℝ) : firstOrderLargeLFVel K V κ ε 0 = 0 := by
  rw [firstOrderLargeLFVel_def, m1_zero, qssaRoot_zero, m2_zero, largeLQ1_zero]; ring

/-- Exact `O(ε²)` Taylor remainder identity and bound for `firstOrderLargeLSVel`. -/
theorem largeL_s_vel_taylor_rem (K V κ ε s : ℝ) (hV : 0 ≤ V) (hκ : 0 ≤ κ) :
    let qT := qssaRoot K V κ s; let q₁ := largeLQ1 K V κ s
    (-m1 K s + V * κ * (qT + ε * q₁) ^ 2) - firstOrderLargeLSVel K V κ ε s =
      V * κ * q₁ ^ 2 * ε ^ 2 ∧
    |(-m1 K s + V * κ * (qT + ε * q₁) ^ 2) - firstOrderLargeLSVel K V κ ε s| ≤
      V * κ * q₁ ^ 2 * ε ^ 2 := by
  intro qT q₁
  have hid : (-m1 K s + V * κ * (qT + ε * q₁) ^ 2) - firstOrderLargeLSVel K V κ ε s =
      V * κ * q₁ ^ 2 * ε ^ 2 := by
    dsimp only [qT, q₁]; rw [firstOrderLargeLSVel_def, largeLQ1_def]; ring
  exact ⟨hid, by rw [hid, abs_of_nonneg (by positivity)]⟩

/-- Exact `O(ε²)` Taylor remainder identity and bound for `firstOrderLargeLPVel`. -/
theorem largeL_p_vel_taylor_rem {K V κ ε s : ℝ}
    (hV : 0 ≤ V) (hκ : 0 ≤ κ) (hq_pert : 0 ≤ qssaRoot K V κ s + ε * largeLQ1 K V κ s) :
    let qT := qssaRoot K V κ s; let q₁ := largeLQ1 K V κ s
    V * (m2 (qT + ε * q₁) + κ * (qT + ε * q₁) ^ 2) - firstOrderLargeLPVel K V κ ε s =
      V * (κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) * q₁ ^ 2 * ε ^ 2 ∧
    |V * (m2 (qT + ε * q₁) + κ * (qT + ε * q₁) ^ 2) - firstOrderLargeLPVel K V κ ε s| ≤
      V * (κ + 1) * q₁ ^ 2 * ε ^ 2 := by
  intro qT q₁; have hq_nn : 0 ≤ qT := qssaRoot_nonneg K V κ s
  have hid : V * (m2 (qT + ε * q₁) + κ * (qT + ε * q₁) ^ 2) - firstOrderLargeLPVel K V κ ε s =
      V * (κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) * q₁ ^ 2 * ε ^ 2 := by
    dsimp only [qT, q₁]; rw [firstOrderLargeLPVel_def, m2_taylor_two (qT := qssaRoot K V κ s)
      (δ := ε * largeLQ1 K V κ s) (by linarith) (by linarith)]; ring
  have hden : 1 ≤ (1 + qT) ^ 2 * (1 + qT + ε * q₁) := one_le_taylor_denom hq_nn hq_pert
  have habs : |κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))| ≤ κ + 1 := abs_le.mpr
    ⟨by linarith [div_le_self zero_le_one hden],
      by linarith [div_nonneg zero_le_one (zero_le_one.trans hden)]⟩
  refine ⟨hid, ?_⟩
  rw [hid, show V * (κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) * q₁ ^ 2 * ε ^ 2 =
    V * (κ - 1 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) * (q₁ ^ 2 * ε ^ 2) by ring, abs_mul, abs_mul,
    abs_of_nonneg hV, abs_of_nonneg (mul_nonneg (sq_nonneg q₁) (sq_nonneg ε))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hV)
    (mul_nonneg (sq_nonneg q₁) (sq_nonneg ε))).trans_eq (by ring)

/-- Exact `O(ε²)` Taylor remainder identity and bound for `firstOrderLargeLFVel`. -/
theorem largeL_f_vel_taylor_rem {K V κ ε s : ℝ}
    (hV : 0 ≤ V) (hq_pert : 0 ≤ qssaRoot K V κ s + ε * largeLQ1 K V κ s) :
    let qT := qssaRoot K V κ s; let q₁ := largeLQ1 K V κ s
    (m1 K s + V * m2 (qT + ε * q₁)) - firstOrderLargeLFVel K V κ ε s =
      -V * q₁ ^ 2 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁)) * ε ^ 2 ∧
    |(m1 K s + V * m2 (qT + ε * q₁)) - firstOrderLargeLFVel K V κ ε s| ≤
      V * q₁ ^ 2 * ε ^ 2 := by
  intro qT q₁; have hq_nn : 0 ≤ qT := qssaRoot_nonneg K V κ s
  have hid : (m1 K s + V * m2 (qT + ε * q₁)) - firstOrderLargeLFVel K V κ ε s =
      -V * q₁ ^ 2 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁)) * ε ^ 2 := by
    dsimp only [qT, q₁]; rw [firstOrderLargeLFVel_def, m2_taylor_two (qT := qssaRoot K V κ s)
      (δ := ε * largeLQ1 K V κ s) (by linarith) (by linarith)]; ring
  have hden : 1 ≤ (1 + qT) ^ 2 * (1 + qT + ε * q₁) := one_le_taylor_denom hq_nn hq_pert
  refine ⟨hid, ?_⟩
  rw [hid, show -V * q₁ ^ 2 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁)) * ε ^ 2 =
    -(V * q₁ ^ 2 * ε ^ 2 / ((1 + qT) ^ 2 * (1 + qT + ε * q₁))) by ring, abs_neg,
    abs_of_nonneg (div_nonneg (by positivity) (zero_le_one.trans hden))]
  exact div_le_self (by positivity) hden

/-- Autonomous scalar ODE solution predicate on `[0, ∞)` for the repaired first-order large-`L`
substrate equation (`ε = 1 / L`). -/
def IsFirstOrderLargeLQSSASubstrateSolution (K V κ ε : ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt s (firstOrderLargeLSVel K V κ ε (s t)) (Ici 0) t

/-- Defining equality for `IsFirstOrderLargeLQSSASubstrateSolution`. -/
theorem isFirstOrderLargeLQSSASubstrateSolution_def (K V κ ε : ℝ) (s : ℝ → ℝ) :
    IsFirstOrderLargeLQSSASubstrateSolution K V κ ε s =
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt s (firstOrderLargeLSVel K V κ ε (s t)) (Ici 0) t := rfl

@[simp, grind =]
theorem isFirstOrderLargeLQSSASubstrateSolution_iff {K V κ ε : ℝ} {s : ℝ → ℝ} :
    IsFirstOrderLargeLQSSASubstrateSolution K V κ ε s ↔
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt s (firstOrderLargeLSVel K V κ ε (s t)) (Ici 0) t :=
  Iff.rfl

/-- Continuity of `s` on `[0, ∞)` for a first-order large-`L` substrate solution. -/
theorem IsFirstOrderLargeLQSSASubstrateSolution.continuousOn {K V κ ε : ℝ} {s : ℝ → ℝ}
    (hs : IsFirstOrderLargeLQSSASubstrateSolution K V κ ε s) : ContinuousOn s (Ici 0) :=
  fun t ht ↦ (hs t ht).continuousWithinAt

/-- Three-species ODE solution predicate on `[0, ∞)` for the repaired first-order large-`L` QSSA
system (`ε = 1 / L`). -/
def IsFirstOrderLargeLQSSASolution (K V κ ε : ℝ) (s p f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt s (firstOrderLargeLSVel K V κ ε (s t)) (Ici 0) t ∧
    HasDerivWithinAt p (firstOrderLargeLPVel K V κ ε (s t)) (Ici 0) t ∧
    HasDerivWithinAt f (firstOrderLargeLFVel K V κ ε (s t)) (Ici 0) t

/-- Defining equality for `IsFirstOrderLargeLQSSASolution`. -/
theorem isFirstOrderLargeLQSSASolution_def (K V κ ε : ℝ) (s p f : ℝ → ℝ) :
    IsFirstOrderLargeLQSSASolution K V κ ε s p f = ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt s (firstOrderLargeLSVel K V κ ε (s t)) (Ici 0) t ∧
      HasDerivWithinAt p (firstOrderLargeLPVel K V κ ε (s t)) (Ici 0) t ∧
      HasDerivWithinAt f (firstOrderLargeLFVel K V κ ε (s t)) (Ici 0) t := rfl

@[simp, grind =]
theorem isFirstOrderLargeLQSSASolution_iff {K V κ ε : ℝ} {s p f : ℝ → ℝ} :
    IsFirstOrderLargeLQSSASolution K V κ ε s p f ↔ ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt s (firstOrderLargeLSVel K V κ ε (s t)) (Ici 0) t ∧
      HasDerivWithinAt p (firstOrderLargeLPVel K V κ ε (s t)) (Ici 0) t ∧
      HasDerivWithinAt f (firstOrderLargeLFVel K V κ ε (s t)) (Ici 0) t := Iff.rfl

/-- At `ε = 0`, `IsFirstOrderLargeLQSSASolution` reduces identically to
`IsZeroOrderQSSASolution`. -/
theorem isFirstOrderLargeLQSSASolution_zero_iff {K V κ : ℝ} {s p f : ℝ → ℝ} :
    IsFirstOrderLargeLQSSASolution K V κ 0 s p f ↔ IsZeroOrderQSSASolution K V κ s p f := by
  simp only [isFirstOrderLargeLQSSASolution_iff, isZeroOrderQSSASolution_iff,
    firstOrderLargeLSVel_def, firstOrderLargeLPVel_def, firstOrderLargeLFVel_def]
  refine forall₂_congr fun t _ ↦ ?_
  rw [show (1 - 2 * (0 : ℝ) * V * κ * qssaRoot K V κ (s t) * (K / (K + s t) ^ 2) /
        (V * (1 / (1 + qssaRoot K V κ (s t)) ^ 2 + 4 * κ * qssaRoot K V κ (s t))) ^ 2) *
      (-m1 K (s t) + V * κ * (qssaRoot K V κ (s t)) ^ 2) =
      -m1 K (s t) + V * κ * (qssaRoot K V κ (s t)) ^ 2 by ring,
    show V * κ * (qssaRoot K V κ (s t)) ^ 2 + V * m2 (qssaRoot K V κ (s t)) +
      (0 : ℝ) * V * (2 * κ * qssaRoot K V κ (s t) + 1 / (1 + qssaRoot K V κ (s t)) ^ 2) *
        largeLQ1 K V κ (s t) =
      V * (m2 (qssaRoot K V κ (s t)) + κ * (qssaRoot K V κ (s t)) ^ 2) by ring,
    show m1 K (s t) + V * m2 (qssaRoot K V κ (s t)) +
      (0 : ℝ) * V * (1 / (1 + qssaRoot K V κ (s t)) ^ 2) * largeLQ1 K V κ (s t) =
      m1 K (s t) + V * m2 (qssaRoot K V κ (s t)) by ring]

/-- Quadrature decoupling of the first-order large-`L` system: any admissible solution `s` of
`IsFirstOrderLargeLQSSASubstrateSolution` determines `(p, f)` directly by quadrature on `[0, ∞)`. -/
theorem IsFirstOrderLargeLQSSASubstrateSolution.toFirstOrderLargeLQSSASolution
    {K V κ ε : ℝ} {s : ℝ → ℝ} (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hs : IsFirstOrderLargeLQSSASubstrateSolution K V κ ε s)
    (hdom : ∀ t ∈ Ici (0 : ℝ), 0 ≤ s t ∧ (0 < κ ∨ m1 K (s t) < V)) :
    IsFirstOrderLargeLQSSASolution K V κ ε s
      (fun t ↦ ∫ τ in (0 : ℝ)..t, firstOrderLargeLPVel K V κ ε (s τ))
      (fun t ↦ ∫ τ in (0 : ℝ)..t, firstOrderLargeLFVel K V κ ε (s τ)) ∧
    ∀ (p f : ℝ → ℝ), IsFirstOrderLargeLQSSASolution K V κ ε s p f → p 0 = 0 → f 0 = 0 →
      EqOn p (fun t ↦ ∫ τ in (0 : ℝ)..t, firstOrderLargeLPVel K V κ ε (s τ)) (Ici 0) ∧
      EqOn f (fun t ↦ ∫ τ in (0 : ℝ)..t, firstOrderLargeLFVel K V κ ε (s τ)) (Ici 0) := by
  have hq_c : ContinuousOn (fun τ ↦ qssaRoot K V κ (s τ)) (Ici 0) :=
    (continuousOn_qssaRoot hK hV hκ).comp hs.continuousOn hdom
  have hm1_c : ContinuousOn (fun τ ↦ m1 K (s τ)) (Ici 0) :=
    (continuousOn_m1_Ici hK).comp hs.continuousOn fun τ hτ ↦ (hdom τ hτ).1
  have hm2_c : ContinuousOn (fun τ ↦ m2 (qssaRoot K V κ (s τ))) (Ici 0) :=
    continuousOn_m2_Ici.comp hq_c fun τ _ ↦ qssaRoot_nonneg K V κ (s τ)
  have h1q2_c : ContinuousOn (fun τ ↦ 1 / (1 + qssaRoot K V κ (s τ)) ^ 2) (Ici 0) :=
    continuousOn_const.div (((continuous_const.add continuous_id).comp_continuousOn hq_c).pow 2)
      fun τ _ ↦ pow_ne_zero 2 (by dsimp; linarith [qssaRoot_nonneg K V κ (s τ)])
  have hq1_c : ContinuousOn (fun τ ↦ largeLQ1 K V κ (s τ)) (Ici 0) := by
    rw [funext fun τ ↦ largeLQ1_def K V κ (s τ)]
    refine (((continuousOn_const.div
      (((continuous_const.add continuous_id).comp_continuousOn hs.continuousOn).pow 2)
      fun τ hτ ↦ pow_ne_zero 2 (by dsimp; linarith [(hdom τ hτ).1])).neg.mul
      (hm1_c.neg.add (continuousOn_const.mul (hq_c.pow 2)))).div
      ((continuousOn_const.mul (h1q2_c.add (continuousOn_const.mul hq_c))).pow 2)) fun τ _ ↦ ?_
    have hq_nn : 0 ≤ qssaRoot K V κ (s τ) := qssaRoot_nonneg K V κ (s τ)
    exact pow_ne_zero 2 (mul_pos hV (add_pos_of_pos_of_nonneg
      (div_pos zero_lt_one (sq_pos_of_pos (by linarith)))
      (mul_nonneg (mul_nonneg (by norm_num) hκ) hq_nn))).ne'
  have hp_c : ContinuousOn (fun τ ↦ firstOrderLargeLPVel K V κ ε (s τ)) (Ici 0) := by
    rw [funext fun τ ↦ firstOrderLargeLPVel_def K V κ ε (s τ)]
    exact ((continuousOn_const.mul (hq_c.pow 2)).add (continuousOn_const.mul hm2_c)).add
      ((continuousOn_const.mul ((continuousOn_const.mul hq_c).add h1q2_c)).mul hq1_c)
  have hf_c : ContinuousOn (fun τ ↦ firstOrderLargeLFVel K V κ ε (s τ)) (Ici 0) := by
    rw [funext fun τ ↦ firstOrderLargeLFVel_def K V κ ε (s τ)]
    exact (hm1_c.add (continuousOn_const.mul hm2_c)).add ((continuousOn_const.mul h1q2_c).mul hq1_c)
  have hfull : IsFirstOrderLargeLQSSASolution K V κ ε s
      (fun t ↦ ∫ τ in (0 : ℝ)..t, firstOrderLargeLPVel K V κ ε (s τ))
      (fun t ↦ ∫ τ in (0 : ℝ)..t, firstOrderLargeLFVel K V κ ε (s τ)) := fun t ht ↦
    ⟨hs t ht, hasDerivWithinAt_integral_Ici_zero hp_c ht,
      hasDerivWithinAt_integral_Ici_zero hf_c ht⟩
  refine ⟨hfull, fun p f hpf hp0 hf0 ↦
    ⟨fun t ht ↦ sub_eq_zero.mp ?_, fun t ht ↦ sub_eq_zero.mp ?_⟩⟩
  · simpa [hp0] using eq_zero_on_Ici_of_hasDerivWithinAt_zero
      (g := fun τ ↦ p τ - ∫ u in (0 : ℝ)..τ, firstOrderLargeLPVel K V κ ε (s u))
      (fun τ hτ ↦ ((hpf τ hτ).2.1.sub (hfull τ hτ).2.1).congr_deriv (sub_self _)) ht
  · simpa [hf0] using eq_zero_on_Ici_of_hasDerivWithinAt_zero
      (g := fun τ ↦ f τ - ∫ u in (0 : ℝ)..τ, firstOrderLargeLFVel K V κ ε (s u))
      (fun τ hτ ↦ ((hpf τ hτ).2.2.sub (hfull τ hτ).2.2).congr_deriv (sub_self _)) ht

/-- Explicit `ε > 0` global witness for `IsFirstOrderLargeLQSSASolution` at `κ = 0`, `m1 K 1 < V`,
and any `L > 0` (`ε = 1 / L > 0`). -/
theorem exists_firstOrderLargeLQSSASolution_of_kappa_zero {K L V : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hm1 : m1 K 1 < V) :
    let s := zeroOrderQssaSolS K V 0
    IsFirstOrderLargeLQSSASolution K V 0 (1 / L) s
      (fun t ↦ ∫ τ in (0 : ℝ)..t, firstOrderLargeLPVel K V 0 (1 / L) (s τ))
      (fun t ↦ ∫ τ in (0 : ℝ)..t, firstOrderLargeLFVel K V 0 (1 / L) (s τ)) ∧
    s 0 = 1 ∧ 0 < firstOrderLargeLPVel K V 0 (1 / L) (s 0) - V * m2 (qssaRoot K V 0 1) := by
  intro s
  obtain ⟨hcan, hs0, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV le_rfl (Or.inr hm1)
  have hs_sub : IsFirstOrderLargeLQSSASubstrateSolution K V 0 (1 / L) s := fun t ht ↦
    ((hcan t ht).1).congr_deriv (by rw [firstOrderLargeLSVel_def]; ring)
  have hdom : ∀ t ∈ Ici (0 : ℝ), 0 ≤ s t ∧ (0 < (0 : ℝ) ∨ m1 K (s t) < V) := fun t ht ↦
    ⟨(zeroOrderQssaSolS_pos_and_le_one hK hV le_rfl (Or.inr hm1) ht).2.1.le,
      (zeroOrderQssaSolS_pos_and_le_one hK hV le_rfl (Or.inr hm1) ht).2.2.2⟩
  refine ⟨(hs_sub.toFirstOrderLargeLQSSASolution hK hV le_rfl hdom).1, hs0, ?_⟩
  change 0 < firstOrderLargeLPVel K V 0 (1 / L) (zeroOrderQssaSolS K V 0 0) - _
  rw [hs0, firstOrderLargeLPVel_def]
  have hq1_pos : 0 < largeLQ1 K V 0 1 := largeLQ1_pos hK hV le_rfl zero_lt_one (Or.inr hm1)
  have h1q : 0 < 1 / (1 + qssaRoot K V 0 1) ^ 2 := by have := qssaRoot_nonneg K V 0 1; positivity
  have hcorr_pos : 0 < (1 / L) * V * (2 * 0 * qssaRoot K V 0 1 + 1 / (1 + qssaRoot K V 0 1) ^ 2) *
      largeLQ1 K V 0 1 := by rw [mul_zero, zero_mul, zero_add]; positivity
  linarith [show V * 0 * (qssaRoot K V 0 1) ^ 2 = 0 by ring]

private def HasRightC1On (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧
    ∃ f' : ℝ → ℝ, ContinuousOn f' (Icc a b) ∧ ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x
private lemma HasRightC1On.const {a b : ℝ} (c : ℝ) : HasRightC1On a b (fun _ ↦ c) :=
  ⟨continuousOn_const, fun _ ↦ 0, continuousOn_const, fun x _ ↦ hasDerivWithinAt_const x _ c⟩
private lemma HasRightC1On.id_fn {a b : ℝ} : HasRightC1On a b (fun x ↦ x) :=
  ⟨continuousOn_id, fun _ ↦ 1, continuousOn_const, fun x _ ↦ hasDerivWithinAt_id x _⟩
private lemma HasRightC1On.neg {a b : ℝ} {f : ℝ → ℝ} (hf : HasRightC1On a b f) :
    HasRightC1On a b (fun x ↦ -f x) :=
  ⟨hf.1.neg, _, hf.2.choose_spec.1.neg, fun x hx ↦ (hf.2.choose_spec.2 x hx).neg⟩
private lemma HasRightC1On.add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : HasRightC1On a b f) (hg : HasRightC1On a b g) : HasRightC1On a b (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, _, hf.2.choose_spec.1.add hg.2.choose_spec.1,
    fun x hx ↦ (hf.2.choose_spec.2 x hx).add (hg.2.choose_spec.2 x hx)⟩
private lemma HasRightC1On.sub {a b : ℝ} {f g : ℝ → ℝ}
    (hf : HasRightC1On a b f) (hg : HasRightC1On a b g) : HasRightC1On a b (fun x ↦ f x - g x) :=
  ⟨hf.1.sub hg.1, _, hf.2.choose_spec.1.sub hg.2.choose_spec.1,
    fun x hx ↦ (hf.2.choose_spec.2 x hx).sub (hg.2.choose_spec.2 x hx)⟩
private lemma HasRightC1On.mul {a b : ℝ} {f g : ℝ → ℝ}
    (hf : HasRightC1On a b f) (hg : HasRightC1On a b g) : HasRightC1On a b (fun x ↦ f x * g x) :=
  ⟨hf.1.mul hg.1, _, (hf.2.choose_spec.1.mul hg.1).add (hf.1.mul hg.2.choose_spec.1),
    fun x hx ↦ (hf.2.choose_spec.2 x hx).mul (hg.2.choose_spec.2 x hx)⟩
private lemma HasRightC1On.sq_fn {a b : ℝ} {f : ℝ → ℝ} (hf : HasRightC1On a b f) :
    HasRightC1On a b (fun x ↦ (f x) ^ 2) := by simpa only [pow_two] using hf.mul hf
private lemma HasRightC1On.div {a b : ℝ} {f g : ℝ → ℝ}
    (hf : HasRightC1On a b f) (hg : HasRightC1On a b g) (hne : ∀ x ∈ Icc a b, g x ≠ 0) :
    HasRightC1On a b (fun x ↦ f x / g x) :=
  ⟨hf.1.div hg.1 hne, _, ((hf.2.choose_spec.1.mul hg.1).sub (hf.1.mul hg.2.choose_spec.1)).div
    (hg.1.pow 2) (fun x hx ↦ pow_ne_zero 2 (hne x hx)),
    fun x hx ↦ (hf.2.choose_spec.2 x hx).div (hg.2.choose_spec.2 x hx)
      (hne x (Ico_subset_Icc_self hx))⟩

private lemma HasRightC1On.exists_projIcc_lipschitz {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : HasRightC1On a b f) :
    ∃ Lip : ℝ, 0 ≤ Lip ∧
      ∀ u v : ℝ, |f (Set.projIcc a b hab u) - f (Set.projIcc a b hab v)| ≤ Lip * |u - v| := by
  rcases hf with ⟨hfc, f', hf'c, hf'd⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ (continuous_abs.comp_continuousOn hf'c)
  let Lip : ℝ := |f' x₀|; have hLip_nn : 0 ≤ Lip := abs_nonneg _
  have hseg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f y - f x| ≤ Lip * (y - x) :=
    fun x hx y hy hxy ↦ by
      have hbd : ∀ z ∈ Ico x y, ‖f' z‖ ≤ Lip := fun z hz ↦ by
        simpa [Real.norm_eq_abs] using hx₀ ⟨hx.1.trans hz.1, hz.2.le.trans hy.2⟩
      simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_right_le_segment
        (hfc.mono (Icc_subset_Icc hx.1 hy.2))
        (fun z hz ↦ hf'd z ⟨hx.1.trans hz.1, hz.2.trans_le hy.2⟩) hbd y ⟨hxy, le_rfl⟩
  refine ⟨Lip, hLip_nn, fun u v ↦ ?_⟩
  let su : ℝ := Set.projIcc a b hab u; let sv : ℝ := Set.projIcc a b hab v
  have hsu : su ∈ Icc a b := (Set.projIcc a b hab u).2
  have hsv : sv ∈ Icc a b := (Set.projIcc a b hab v).2
  have hproj : |su - sv| ≤ |u - v| := by
    simpa [Subtype.dist_eq, Real.dist_eq] using (LipschitzWith.projIcc hab).dist_le_mul u v
  have hpair : |f su - f sv| ≤ Lip * |su - sv| := by
    rcases le_total su sv with hle | hle
    · rw [abs_sub_comm (f su) (f sv), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hseg su hsu sv hsv hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hseg sv hsv su hsu hle
  exact hpair.trans (mul_le_mul_of_nonneg_left hproj hLip_nn)

private lemma hasRightC1On_firstOrderLargeLSVel {K V κ ε : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    HasRightC1On 0 1 (firstOrderLargeLSVel K V κ ε) := by
  have hadm_x : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x ∧ (0 < κ ∨ m1 K x < V) := fun x hx ↦ ⟨hx.1,
    hadm.imp id fun h ↦ ((strictMonoOn_m1_Ici hK).monotoneOn hx.1 zero_le_one hx.2).trans_lt h⟩
  have hq_c : ContinuousOn (qssaRoot K V κ) (Icc 0 1) :=
    (continuousOn_qssaRoot hK hV hκ).mono hadm_x
  have hd_pos : ∀ x : ℝ, 0 < V * (1 / (1 + qssaRoot K V κ x) ^ 2 + 4 * κ * qssaRoot K V κ x) :=
    fun x ↦ mul_pos hV (add_pos_of_pos_of_nonneg
      (div_pos zero_lt_one (sq_pos_of_pos (by linarith [qssaRoot_nonneg K V κ x])))
      (by have := qssaRoot_nonneg K V κ x; positivity))
  have hq : HasRightC1On 0 1 (qssaRoot K V κ) := ⟨hq_c, _,
    (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun x hx ↦ pow_ne_zero 2 (by dsimp; linarith [hx.1])).div
      (continuousOn_const.mul ((continuousOn_const.div ((continuousOn_const.add hq_c).pow 2)
        fun x _ ↦ pow_ne_zero 2 (by dsimp; linarith [qssaRoot_nonneg K V κ x])).add
        (continuousOn_const.mul hq_c))) (fun x _ ↦ (hd_pos x).ne'),
    fun x hx ↦ (hasDerivWithinAt_qssaRoot hK hV hκ hx.1
      (hadm_x x (Ico_subset_Icc_self hx)).2).mono (Ici_subset_Ici.mpr hx.1)⟩
  have hm1 : HasRightC1On 0 1 (m1 K) := by
    rw [funext (m1_def K)]
    exact HasRightC1On.id_fn.div ((HasRightC1On.const K).add HasRightC1On.id_fn) fun x hx ↦ by
      linarith [hx.1]
  have hm1d : HasRightC1On 0 1 (fun x ↦ K / (K + x) ^ 2) :=
    (HasRightC1On.const K).div (((HasRightC1On.const K).add HasRightC1On.id_fn).sq_fn)
      fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])
  have hdD : HasRightC1On 0 1 (fun x ↦ 1 / (1 + qssaRoot K V κ x) ^ 2 + 4 * κ * qssaRoot K V κ x) :=
    ((HasRightC1On.const 1).div (((HasRightC1On.const 1).add hq).sq_fn)
      fun x _ ↦ pow_ne_zero 2 (by linarith [qssaRoot_nonneg K V κ x])).add
      ((HasRightC1On.const (4 * κ)).mul hq)
  rw [funext (firstOrderLargeLSVel_def K V κ ε)]
  exact ((HasRightC1On.const 1).sub ((((HasRightC1On.const (2 * ε * V * κ)).mul hq).mul hm1d).div
    (((HasRightC1On.const V).mul hdD).sq_fn) (fun x _ ↦ pow_ne_zero 2 (hd_pos x).ne'))).mul
    (hm1.neg.add ((HasRightC1On.const (V * κ)).mul hq.sq_fn))

private lemma firstOrderLargeLSVel_bounds_on_Icc {K V κ ε x : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V)
    (hε : 0 ≤ ε) (hsmall : 2 * ε * κ * qssaRoot K V κ 1 * (1 + qssaRoot K V κ 1) ^ 4 ≤ K * V)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    -(x / K) ≤ firstOrderLargeLSVel K V κ ε x ∧ firstOrderLargeLSVel K V κ ε x ≤ 0 := by
  have hadm_x : 0 < κ ∨ m1 K x < V := hadm.imp id fun h ↦
    ((strictMonoOn_m1_Ici hK).monotoneOn hx.1 zero_le_one hx.2).trans_lt h
  let qT := qssaRoot K V κ x; let qM := qssaRoot K V κ 1
  have hqT_nn : 0 ≤ qT := qssaRoot_nonneg K V κ x
  have hqM_nn : 0 ≤ qM := qssaRoot_nonneg K V κ 1
  have hq_le : qT ≤ qM :=
    (strictMonoOn_qssaRoot hK hV hκ).monotoneOn ⟨hx.1, hadm_x⟩ ⟨zero_le_one, hadm⟩ hx.2
  have hm1d_le : K / (K + x) ^ 2 ≤ 1 / K :=
    (div_le_div_of_nonneg_left hK.le (sq_pos_of_pos hK) (by nlinarith [hx.1])).trans_eq
      (by field_simp [hK.ne'])
  have h1qM_pos : 0 < (1 + qM) ^ 2 := by positivity
  have hd_ge : V / (1 + qM) ^ 2 ≤ V * (1 / (1 + qT) ^ 2 + 4 * κ * qT) := by
    have h1 : 1 / (1 + qM) ^ 2 ≤ 1 / (1 + qT) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (by linarith)) (by nlinarith)
    linarith [show V / (1 + qM) ^ 2 = V * (1 / (1 + qM) ^ 2) by ring,
      mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ 4 * κ * qT by positivity] :
        1 / (1 + qM) ^ 2 ≤ 1 / (1 + qT) ^ 2 + 4 * κ * qT) hV.le]
  have hden_pos : 0 < (V / (1 + qM) ^ 2) ^ 2 := sq_pos_of_pos (div_pos hV h1qM_pos)
  let R := 2 * ε * V * κ * qT * (K / (K + x) ^ 2) / (V * (1 / (1 + qT) ^ 2 + 4 * κ * qT)) ^ 2
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg (by positivity)
    (div_nonneg hK.le (sq_nonneg _))) (sq_nonneg _)
  have hR_le : R ≤ 1 := by
    have hnum : 2 * ε * V * κ * qT * (K / (K + x) ^ 2) ≤ 2 * ε * V * κ * qM * (1 / K) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by positivity)) hm1d_le
        (div_nonneg hK.le (sq_nonneg _)) (by positivity)
    calc R ≤ (2 * ε * V * κ * qM * (1 / K)) / (V / (1 + qM) ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum hden_pos (by nlinarith [div_pos hV h1qM_pos])
      _ = (2 * ε * κ * qM * (1 + qM) ^ 4) / (K * V) := by
          field_simp [hK.ne', hV.ne', (by linarith : 1 + qM ≠ 0)]
      _ ≤ 1 := (div_le_one (mul_pos hK hV)).mpr hsmall
  have hW_np : -m1 K x + V * κ * qT ^ 2 ≤ 0 := by
    linarith [(zeroOrderQssa_s_vel_bounds hK hV hκ hx.1 hadm_x).2.2.1, m1_nonneg hK hx.1]
  have hm1_ub : m1 K x ≤ x / K := by
    rw [m1_def]; exact div_le_div_of_nonneg_left hx.1 hK (by linarith [hx.1])
  have hW_lb : -(x / K) ≤ -m1 K x + V * κ * qT ^ 2 := by
    linarith [show 0 ≤ V * κ * qT ^ 2 by positivity]
  rw [firstOrderLargeLSVel_def]
  change -(x / K) ≤ (1 - R) * (-m1 K x + V * κ * qT ^ 2) ∧ (1 - R) * (-m1 K x + V * κ * qT ^ 2) ≤ 0
  exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos (by linarith) hW_np⟩

/-- Global existence on `[0, ∞)` of a positive pure-TG solution `(s, p, f)` to
`IsFirstOrderLargeLQSSASolution K V κ ε` (`s 0 = 1, p 0 = 0, f 0 = 0`) whenever `0 < K`, `0 < V`,
`0 ≤ κ`, `0 < κ ∨ m1 K 1 < V`, `0 ≤ ε`, and
`2 * ε * κ * qssaRoot K V κ 1 * (1 + qssaRoot K V κ 1) ^ 4 ≤ K * V`. -/
theorem exists_firstOrderLargeLQSSASolution {K V κ ε : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V)
    (hε : 0 ≤ ε) (hsmall : 2 * ε * κ * qssaRoot K V κ 1 * (1 + qssaRoot K V κ 1) ^ 4 ≤ K * V) :
    ∃ s p f : ℝ → ℝ,
      IsFirstOrderLargeLQSSASolution K V κ ε s p f ∧ s 0 = 1 ∧ p 0 = 0 ∧ f 0 = 0 ∧
      ∀ t ∈ Ici (0 : ℝ), Real.exp (-t / K) ≤ s t ∧ 0 < s t ∧ s t ≤ 1 := by
  obtain ⟨Lip, hLip_nn, hLip⟩ :=
    (hasRightC1On_firstOrderLargeLSVel (ε := ε) hK hV hκ hadm).exists_projIcc_lipschitz zero_le_one
  let F : ℝ → ℝ → ℝ := fun _ u ↦ firstOrderLargeLSVel K V κ ε (Set.projIcc 0 1 zero_le_one u)
  have hLip_norm : ∀ t ∈ Ici (0 : ℝ), ∀ u v : ℝ, ‖F t u - F t v‖ ≤ Lip * ‖u - v‖ :=
    fun _ _ u v ↦ by simpa [F, Real.norm_eq_abs] using hLip u v
  obtain ⟨s, hs_ode⟩ := ODE.exists_isGlobalODESolutionIci (f := F) (L := fun _ ↦ Lip)
    continuousOn_const (fun _ ↦ continuousOn_const) hLip_norm 1
  have hs0 : s 0 = 1 := hs_ode.apply_zero
  have hs_le_one : ∀ t ∈ Ici (0 : ℝ), s t ≤ 1 := fun t ht ↦
    hs0 ▸ antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hs_ode.continuousOn
      (fun τ hτ ↦ (hs_ode.hasDerivWithinAt (interior_subset hτ)).mono interior_subset)
      (fun τ _ ↦ (firstOrderLargeLSVel_bounds_on_Icc hK hV hκ hadm hε hsmall
        (Set.projIcc 0 1 zero_le_one (s τ)).2).2) (le_refl 0) ht ht
  have hs_exp : ∀ t ∈ Ici (0 : ℝ), Real.exp (-t / K) ≤ s t := fun t ht ↦
    ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := Lip) (F := F)
      (φ₁ := fun τ ↦ Real.exp (-τ / K)) (φ₂ := s)
      (φ₁' := fun τ ↦ -(Real.exp (-τ / K) / K)) (φ₂' := fun τ ↦ F τ (s τ))
      hLip_nn (by fun_prop) (hs_ode.continuousOn_Icc t)
      (fun τ _ ↦ (((hasDerivAt_id' τ).neg.div_const K).exp).congr_deriv
        (by simp only [Pi.neg_apply]; ring))
      (fun τ hτ ↦ hs_ode.hasDerivAt hτ.1)
      (fun _ _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        simpa [F, abs_of_nonneg (sub_nonneg.mpr hy)] using hLip y₁ y₂)
      (fun τ hτ ↦ by
        let x := Real.exp (-τ / K)
        have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.1]) hK.le)⟩
        have hsc : (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx_mem)
        dsimp only [F]; rw [hsc]
        exact (firstOrderLargeLSVel_bounds_on_Icc hK hV hκ hadm hε hsmall hx_mem).1)
      (fun _ _ ↦ le_rfl) (by simp [hs0]) t ⟨ht, le_rfl⟩
  have hs_sub : IsFirstOrderLargeLQSSASubstrateSolution K V κ ε s := fun t ht ↦ by
    have hsc : (Set.projIcc 0 1 zero_le_one (s t) : ℝ) = s t := congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨(Real.exp_pos _).le.trans (hs_exp t ht), hs_le_one t ht⟩)
    exact (hs_ode.hasDerivWithinAt ht).congr_deriv (by dsimp only [F]; rw [hsc])
  have hdom : ∀ t ∈ Ici (0 : ℝ), 0 ≤ s t ∧ (0 < κ ∨ m1 K (s t) < V) := fun t ht ↦
    ⟨(Real.exp_pos _).le.trans (hs_exp t ht), hadm.imp id fun h ↦
      ((strictMonoOn_m1_Ici hK).monotoneOn ((Real.exp_pos _).le.trans (hs_exp t ht))
        zero_le_one (hs_le_one t ht)).trans_lt h⟩
  exact ⟨s, _, _, (hs_sub.toFirstOrderLargeLQSSASolution hK hV hκ hdom).1, hs0,
    intervalIntegral.integral_same, intervalIntegral.integral_same,
    fun t ht ↦ ⟨hs_exp t ht, (Real.exp_pos _).trans_le (hs_exp t ht), hs_le_one t ht⟩⟩

/-- Global existence on `[0, ∞)` of a positive pure-TG solution `(s, p, f)` to
`IsFirstOrderLargeLQSSASolution K V κ (1 / L)` for active transacylation `0 < κ` and all
sufficiently large `L > 0` (`2 * κ * qssaRoot K V κ 1 * (1 + qssaRoot K V κ 1) ^ 4 ≤ K * V * L`). -/
theorem exists_firstOrderLargeLQSSASolution_of_large_L {K L V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 < κ)
    (hL : 2 * κ * qssaRoot K V κ 1 * (1 + qssaRoot K V κ 1) ^ 4 ≤ K * V * L) :
    0 < L ∧ ∃ s p f : ℝ → ℝ,
      IsFirstOrderLargeLQSSASolution K V κ (1 / L) s p f ∧
      s 0 = 1 ∧ p 0 = 0 ∧ f 0 = 0 ∧
      ∀ t ∈ Ici (0 : ℝ), Real.exp (-t / K) ≤ s t ∧ 0 < s t ∧ s t ≤ 1 := by
  have hq1_pos : 0 < qssaRoot K V κ 1 := qssaRoot_pos hK hV hκ.le zero_lt_one (Or.inl hκ)
  have hL_pos : 0 < L := pos_of_mul_pos_right
    ((by positivity : 0 < 2 * κ * qssaRoot K V κ 1 * (1 + qssaRoot K V κ 1) ^ 4).trans_le hL)
    (mul_pos hK hV).le
  refine ⟨hL_pos, exists_firstOrderLargeLQSSASolution hK hV hκ.le (Or.inl hκ) (one_div_nonneg.mpr
    hL_pos.le) ?_⟩
  rw [show 2 * (1 / L) * κ * qssaRoot K V κ 1 * (1 + qssaRoot K V κ 1) ^ 4 =
    (2 * κ * qssaRoot K V κ 1 * (1 + qssaRoot K V κ 1) ^ 4) / L by ring]
  exact (div_le_iff₀ hL_pos).mpr hL

end Papers.arxiv_2209_06667
end
