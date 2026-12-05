module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ryan, "When action is not least for
   systems with action-dependent Lagrangians", arXiv:2205.10318,
   https://arxiv.org/abs/2205.10318, DOI: https://doi.org/10.1063/5.0099612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10318.Defs
public import Papers.arxiv_2205_10318.Variations
public import Papers.arxiv_2205_10318.EigenvalueAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Section III: Bidirectional Action Expansions, Jet Repairs & Kinetic Foci

Formalization of Section III of Joseph Ryan, *"When action is not least for
systems with action-dependent Lagrangians"* (`arXiv:2205.10318`), proved under standard Lean
axioms:

* **Bidirectional `C⁴` Taylor action expansions** (`\label{eq:S0=S1}`–`\label{eq:S1-S0=}`):
  forward and backward cubic Taylor remainders, stationary subtraction, cubic asymptotics,
  line-453 discrepancy, and coalescing-stationary vanishing.
* **Repaired full jet-derivative difference formulas**: `paperOmegaDeriv`, `paperBDeriv`,
  `paperFullSecondVarDiffLead`,
  `paperPosOnlyOmegaDeriv`, `paperPosOnlyBDeriv`, `paperPosOnlySecondVarDiffLead`,
  chain-rule decompositions (`paperBDeriv_eq_chain`, `paperBDeriv_eq_extremal_chain`,
  `paperOmegaDeriv_eq_chain`, `paperOmegaDeriv_eq_extremal_chain`), `paperSecondVar_diff_eq_full`,
  and `paperActionDiff_eq_full`.

See `Papers.arxiv_2205_10318.ActionDiffCounterexamples` for the Section III position-only
counterexample (`counterexampleSec3_positionOnly_ne`) and potential-damping specialization,
`TrajFamilyBridge` for the 1D action
family and Jacobi bridge, and `Papers.arxiv_2205_10318.KineticFocusDichotomy` for maximum
exclusion and the general 1D Herglotz kinetic-focus dichotomy.

## Source correspondence

Read against `aiptemplate.tex` (`arXiv:2205.10318`), lines
339–453 (`\label{sec:3}`, `\label{eq:S0=S1}`–`\label{eq:S1-S0=full}`).

## Formalization notes

* Line 453 asserts `δ³ S₀ = -(ε³/12) (d³ S₀/dε³)` whereas by line 355 `δ³ S₀ = (ε³/6) S'''(0)`
  (`bidirectionalActionVar_three_zero_ne_neg_twelfth`).
* Equations `\label{eq:delta^2S_diff}` (lines 416–420) and `\label{eq:S1-S0=full}` (lines 439–445)
  expand `2 Ω` and `B` using only position partials `∂/∂x_k`, omitting velocity and action
  derivatives (repaired here and refuted in `ActionDiffCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10318

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
  Variational
open scoped ContDiff Gradient Interval InnerProductSpace Topology

/-! ### 1. Bidirectional `C⁴` Taylor Action Expansions -/

section BidirectionalTaylor

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma taylorWithinEval_one_univ_eq (f : ℝ → ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 1 univ x₀ x = f x₀ + deriv f x₀ * (x - x₀) := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, iteratedDeriv_one]
  simp [mul_comm]

private lemma taylorWithinEval_three_univ_eq (f : ℝ → ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 3 univ x₀ x = f x₀ + deriv f x₀ * (x - x₀) +
      (1 / 2 : ℝ) * iteratedDeriv 2 f x₀ * (x - x₀) ^ 2 +
      (1 / 6 : ℝ) * iteratedDeriv 3 f x₀ * (x - x₀) ^ 3 := by
  rw [taylorWithinEval_succ, TauCeti.taylorWithinEval_univ_two, iteratedDerivWithin_univ,
    iteratedDeriv_succ (n := 1), iteratedDeriv_one]; norm_num; ring

private lemma uIcc_zero_subset_Ioo {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ∈ Icc (-δ / 2) (δ / 2)) :
    uIcc 0 ε ⊆ Ioo (-δ) δ := fun _ ht ↦
  have h := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hε ht
  ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma uIcc_symm_subset_Icc {δ ε : ℝ} (hε : ε ∈ Icc (-δ / 2) (δ / 2)) :
    uIcc 0 ε ⊆ Icc (-δ / 2) (δ / 2) :=
  uIcc_subset_Icc ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩ hε

private lemma contDiffAt_Ioo {f : ℝ → ℝ} {n : ℕ∞} {δ t : ℝ}
    (hf : ContDiffOn ℝ n f (Ioo (-δ) δ)) (ht : t ∈ Ioo (-δ) δ) : ContDiffAt ℝ n f t :=
  hf.contDiffAt (isOpen_Ioo.mem_nhds ht)

private lemma exists_bound_iteratedDeriv_half {f : ℝ → ℝ} {k n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hkn : k ≤ n) (hf : ContDiffOn ℝ n f (Ioo (-δ) δ)) :
    ∃ M ≥ 0, ∀ t ∈ Icc (-δ / 2) (δ / 2), |iteratedDeriv k f t| ≤ M := by
  have hsub : Icc (-δ / 2) (δ / 2) ⊆ Ioo (-δ) δ :=
    fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
  have hc : ContinuousOn (iteratedDeriv k f) (Ioo (-δ) δ) :=
    (hf.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast hkn)
      isOpen_Ioo.uniqueDiffOn).congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv
        isOpen_Ioo.uniqueDiffOn ((contDiffAt_Ioo hf ht).of_le (by exact_mod_cast hkn)) ht).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hc.mono hsub).norm
  exact ⟨max M 0, le_max_right M 0, fun t ht ↦
    (hM (mem_image_of_mem (fun u ↦ ‖iteratedDeriv k f u‖) ht)).trans (le_max_left M 0)⟩

private lemma taylor_rem_half {f : ℝ → ℝ} {n : ℕ} {δ M : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Ioo (-δ) δ))
    (hM : ∀ t ∈ Icc (-δ / 2) (δ / 2), |iteratedDeriv (n + 1) f t| ≤ M)
    {ε : ℝ} (hε : ε ∈ Icc (-δ / 2) (δ / 2)) :
    |f ε - taylorWithinEval f n univ 0 ε| ≤ M * |ε| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  simpa only [sub_zero] using TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := n) (M := M)
    (x₀ := 0) (x := ε) (fun t ht ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using contDiffAt_Ioo hf (uIcc_zero_subset_Ioo hδ hε ht))
    (fun t ht ↦ hM t (uIcc_symm_subset_Icc hε (uIoo_subset_uIcc_self ht)))

private lemma bidirectionalActionVar_taylor_both {S_param : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hS : ContDiffOn ℝ 4 S_param (Ioo (-δ) δ)) :
    ∃ C ≥ 0, ∀ ε ∈ Icc (-δ / 2) (δ / 2),
      |S_param ε - (bidirectionalActionVar S_param ε 0 0 + bidirectionalActionVar S_param ε 1 0 +
        bidirectionalActionVar S_param ε 2 0 + bidirectionalActionVar S_param ε 3 0)| ≤
        C * |ε| ^ 4 ∧
      |S_param 0 - (bidirectionalActionVar S_param ε 0 1 + bidirectionalActionVar S_param ε 1 1 +
        bidirectionalActionVar S_param ε 2 1 + bidirectionalActionVar S_param ε 3 1)| ≤
        C * |ε| ^ 4 := by
  obtain ⟨M, _, hM⟩ := exists_bound_iteratedDeriv_half (k := 4) (n := 4) hδ le_rfl hS
  refine ⟨M / 24, by positivity, fun ε hε ↦ ?_⟩
  have hfwd := taylor_rem_half (n := 3) hδ hS hM hε
  have hbwd := TauCeti.abs_sub_taylorWithinEval_le (x₀ := ε) (x := 0)
    (fun t ht ↦ contDiffAt_Ioo hS (uIcc_zero_subset_Ioo hδ hε (uIcc_comm ε 0 ▸ ht)))
    (fun t ht ↦ hM t (uIcc_symm_subset_Icc hε (uIoo_subset_uIcc_self (uIoo_comm ε 0 ▸ ht))))
  have hm0 : bidirectionalActionVar S_param ε 0 0 + bidirectionalActionVar S_param ε 1 0 +
      bidirectionalActionVar S_param ε 2 0 + bidirectionalActionVar S_param ε 3 0 =
      taylorWithinEval S_param 3 univ 0 ε := by
    simp only [bidirectionalActionVar_m0, taylorWithinEval_three_univ_eq, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]; norm_num; ring
  have hm1 : bidirectionalActionVar S_param ε 0 1 + bidirectionalActionVar S_param ε 1 1 +
      bidirectionalActionVar S_param ε 2 1 + bidirectionalActionVar S_param ε 3 1 =
      taylorWithinEval S_param 3 univ ε 0 := by
    simp only [bidirectionalActionVar_m1, taylorWithinEval_three_univ_eq, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]; norm_num; ring
  rw [hm0, hm1]
  rw [show (Nat.factorial (3 + 1) : ℝ) = 24 by norm_num] at hfwd
  rw [show (Nat.factorial (3 + 1) : ℝ) = 24 by norm_num, zero_sub, abs_neg] at hbwd
  exact ⟨hfwd.trans_eq (by ring), hbwd.trans_eq (by ring)⟩

/-- Forward `C⁴` cubic Taylor expansion of `S_param` around `0` in terms of
`bidirectionalActionVar ... m = 0` (`\label{eq:S1=S0}`, lines 349–357). -/
theorem bidirectionalActionVar_taylor_forward {S_param : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hS : ContDiffOn ℝ 4 S_param (Ioo (-δ) δ)) :
    ∃ C ≥ 0, ∀ ε ∈ Icc (-δ / 2) (δ / 2),
      |S_param ε - (bidirectionalActionVar S_param ε 0 0 + bidirectionalActionVar S_param ε 1 0 +
        bidirectionalActionVar S_param ε 2 0 + bidirectionalActionVar S_param ε 3 0)| ≤
        C * |ε| ^ 4 :=
  let ⟨C, hC, h⟩ := bidirectionalActionVar_taylor_both hδ hS; ⟨C, hC, fun ε hε ↦ (h ε hε).1⟩

/-- Backward `C⁴` cubic Taylor expansion of `S_param 0` around `ε` in terms of
`bidirectionalActionVar ... m = 1` (`\label{eq:S0=S1}`, lines 344–357). -/
theorem bidirectionalActionVar_taylor_backward {S_param : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hS : ContDiffOn ℝ 4 S_param (Ioo (-δ) δ)) :
    ∃ C ≥ 0, ∀ ε ∈ Icc (-δ / 2) (δ / 2),
      |S_param 0 - (bidirectionalActionVar S_param ε 0 1 + bidirectionalActionVar S_param ε 1 1 +
        bidirectionalActionVar S_param ε 2 1 + bidirectionalActionVar S_param ε 3 1)| ≤
        C * |ε| ^ 4 :=
  let ⟨C, hC, h⟩ := bidirectionalActionVar_taylor_both hδ hS; ⟨C, hC, fun ε hε ↦ (h ε hε).2⟩

/-- Subtracting backward and forward Taylor expansions along two stationary endpoints
(`deriv S_param 0 = 0`, `deriv S_param ε = 0`) cancels the first-order terms and yields
`\label{eq:S1-S0=}` up to `O(ε⁴)` (lines 359–369). -/
theorem bidirectionalActionVar_sub_expansion {S_param : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hS : ContDiffOn ℝ 4 S_param (Ioo (-δ) δ)) :
    ∃ C ≥ 0, ∀ ε ∈ Icc (-δ / 2) (δ / 2),
      deriv S_param 0 = 0 → deriv S_param ε = 0 →
      |S_param ε - S_param 0 -
        ((1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 2 0 -
          bidirectionalActionVar S_param ε 2 1) +
        (1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 3 0 -
          bidirectionalActionVar S_param ε 3 1))| ≤ C * |ε| ^ 4 := by
  obtain ⟨C, hC, hboth⟩ := bidirectionalActionVar_taylor_both hδ hS
  refine ⟨C, hC, fun ε hε hd0 hdε ↦ ?_⟩
  obtain ⟨hfwd, hbwd⟩ := hboth ε hε
  have h10 : bidirectionalActionVar S_param ε 1 0 = 0 := by
    simp [bidirectionalActionVar_m0, iteratedDeriv_one, hd0]
  have h11 : bidirectionalActionVar S_param ε 1 1 = 0 := by
    simp [bidirectionalActionVar_m1, iteratedDeriv_one, hdε]
  rw [show S_param ε - S_param 0 - ((1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 2 0 -
      bidirectionalActionVar S_param ε 2 1) + (1 / 2 : ℝ) *
      (bidirectionalActionVar S_param ε 3 0 - bidirectionalActionVar S_param ε 3 1)) =
      (1 / 2 : ℝ) * ((S_param ε - (bidirectionalActionVar S_param ε 0 0 +
      bidirectionalActionVar S_param ε 1 0 + bidirectionalActionVar S_param ε 2 0 +
      bidirectionalActionVar S_param ε 3 0)) - (S_param 0 -
      (bidirectionalActionVar S_param ε 0 1 + bidirectionalActionVar S_param ε 1 1 +
      bidirectionalActionVar S_param ε 2 1 + bidirectionalActionVar S_param ε 3 1))) by
    simp only [bidirectionalActionVar_zero_order, h10, h11]; norm_num; ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [(abs_sub _ _).trans (add_le_add hfwd hbwd)]

/-- Exact stationary cubic asymptotics for `C⁴` action families (`deriv S_param 0 = 0`,
`deriv S_param ε = 0`): `S ε - S 0 = -(ε³/12) S'''(0) + O(ε⁴)`, `δ²S₀ = O(ε³)`,
`(1/2)(δ²S₀ - δ²S₁) = -(ε³/4) S'''(0) + O(ε⁴)`, and
`(1/2)(δ³S₀ - δ³S₁) = (ε³/6) S'''(0) + O(ε⁴)`. -/
theorem bidirectionalActionVar_stationary_cubic {S_param : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hS : ContDiffOn ℝ 4 S_param (Ioo (-δ) δ)) :
    ∃ C ≥ 0, ∀ ε ∈ Icc (-δ / 2) (δ / 2),
      deriv S_param 0 = 0 → deriv S_param ε = 0 →
      |S_param ε - S_param 0 - (-(ε ^ 3 / 12) * iteratedDeriv 3 S_param 0)| ≤ C * |ε| ^ 4 ∧
      |bidirectionalActionVar S_param ε 2 0| ≤ C * |ε| ^ 3 ∧
      |(1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 2 0 -
          bidirectionalActionVar S_param ε 2 1) -
        (-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0)| ≤ C * |ε| ^ 4 ∧
      |(1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 3 0 -
          bidirectionalActionVar S_param ε 3 1) -
        ((ε ^ 3 / 6) * iteratedDeriv 3 S_param 0)| ≤ C * |ε| ^ 4 := by
  obtain ⟨C₀, _, hsub⟩ := bidirectionalActionVar_sub_expansion hδ hS
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedDeriv_half (k := 4) (n := 4) hδ le_rfl hS
  let C₂ := M / 8; let C₃ := M / 12
  let C₄ := |iteratedDeriv 3 S_param 0| / 4 + (M / 4) * (δ / 2)
  refine ⟨max (C₀ + C₂ + C₃) (max C₂ (max C₃ C₄)), le_trans (by positivity) (le_max_left _ _),
    fun ε hε hd0 hdε ↦ ?_⟩
  have hS1_on : ContDiffOn ℝ 3 (deriv S_param) (Ioo (-δ) δ) :=
    hS.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hS2_eq : iteratedDeriv 2 S_param = deriv (deriv S_param) :=
    funext fun u ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hS2_on : ContDiffOn ℝ 2 (iteratedDeriv 2 S_param) (Ioo (-δ) δ) :=
    hS2_eq ▸ hS1_on.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hS3_eq : iteratedDeriv 3 S_param = deriv (iteratedDeriv 2 S_param) :=
    funext fun u ↦ by rw [iteratedDeriv_succ]
  have hS3_on : ContDiffOn ℝ 1 (iteratedDeriv 3 S_param) (Ioo (-δ) δ) :=
    hS3_eq ▸ hS2_on.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h_drem := taylor_rem_half (n := 2) hδ hS1_on
    (fun t ht ↦ by rw [← iteratedDeriv_succ']; exact hM t ht) hε
  rw [TauCeti.taylorWithinEval_univ_two, hd0, zero_add, sub_zero,
    show deriv (deriv S_param) 0 = iteratedDeriv 2 S_param 0 by rw [← hS2_eq],
    show deriv (deriv (deriv S_param)) 0 = iteratedDeriv 3 S_param 0 by rw [← hS2_eq, ← hS3_eq],
    hdε, zero_sub, abs_neg, show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num] at h_drem
  have h_d2S0 : |bidirectionalActionVar S_param ε 2 0 -
      (-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0)| ≤ (M / 4) * (δ / 2) * |ε| ^ 3 := by
    rw [show bidirectionalActionVar S_param ε 2 0 - (-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0) =
        (ε / 2) * (iteratedDeriv 2 S_param 0 * ε + (1 / 2 : ℝ) *
          iteratedDeriv 3 S_param 0 * ε ^ 2) by
        simp only [bidirectionalActionVar_m0, Nat.factorial_two]; norm_num; ring,
      abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hle : (M / 12) * |ε| ≤ (M / 4) * (δ / 2) := mul_le_mul (by linarith [hM_nn])
      (abs_le.2 ⟨by linarith [hε.1], hε.2⟩) (abs_nonneg _) (by linarith [hM_nn])
    exact (mul_le_mul_of_nonneg_left h_drem (by positivity)).trans
      ((by ring : (|ε| / 2) * (M * |ε| ^ 3 / 6) = (M / 12) * |ε| * |ε| ^ 3) ▸
        mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg ε) 3))
  have h_d2S0_only : |bidirectionalActionVar S_param ε 2 0| ≤ C₄ * |ε| ^ 3 := by
    have h1 : |-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0| =
        (|iteratedDeriv 3 S_param 0| / 4) * |ε| ^ 3 := by
      rw [neg_mul, abs_neg, abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    have htri := abs_sub_le (bidirectionalActionVar S_param ε 2 0)
      (-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0) 0
    rw [sub_zero, sub_zero] at htri
    exact (htri.trans (add_le_add h_d2S0 h1.le)).trans_eq (by dsimp [C₄]; ring)
  have h2_rem := taylor_rem_half (n := 1) hδ hS2_on (fun t ht ↦ by
    rw [show (1 + 1 : ℕ) = 2 from rfl, iteratedDeriv_succ, iteratedDeriv_one, ← hS3_eq,
      ← iteratedDeriv_succ (n := 3)]; exact hM t ht) hε
  rw [taylorWithinEval_one_univ_eq, ← hS3_eq, sub_zero,
    show (Nat.factorial (1 + 1) : ℝ) = 2 by norm_num] at h2_rem
  have h_diff2 : |(1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 2 0 -
      bidirectionalActionVar S_param ε 2 1) -
      (-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0)| ≤ C₂ * |ε| ^ 4 := by
    rw [show (1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 2 0 -
        bidirectionalActionVar S_param ε 2 1) - (-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0) =
        -(ε ^ 2 / 4) * (iteratedDeriv 2 S_param ε - (iteratedDeriv 2 S_param 0 +
          iteratedDeriv 3 S_param 0 * ε)) by
        simp only [bidirectionalActionVar_m0, bidirectionalActionVar_m1, Nat.factorial_two]
        norm_num; ring,
      abs_mul, abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left h2_rem (by positivity)).trans_eq (by dsimp [C₂]; ring)
  have h3_rem := taylor_rem_half (n := 0) hδ hS3_on (fun t ht ↦ by
    rw [zero_add, iteratedDeriv_one, ← iteratedDeriv_succ (n := 3)]; exact hM t ht) hε
  rw [taylor_within_zero_eval, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h3_rem
  have h_diff3 : |(1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 3 0 -
      bidirectionalActionVar S_param ε 3 1) -
      ((ε ^ 3 / 6) * iteratedDeriv 3 S_param 0)| ≤ C₃ * |ε| ^ 4 := by
    rw [show (1 / 2 : ℝ) * (bidirectionalActionVar S_param ε 3 0 -
        bidirectionalActionVar S_param ε 3 1) - ((ε ^ 3 / 6) * iteratedDeriv 3 S_param 0) =
        (ε ^ 3 / 12) * (iteratedDeriv 3 S_param ε - iteratedDeriv 3 S_param 0) by
        simp only [bidirectionalActionVar_m0, bidirectionalActionVar_m1, Nat.factorial_succ]
        norm_num; ring, abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    exact (mul_le_mul_of_nonneg_left h3_rem (by positivity)).trans_eq (by dsimp [C₃]; ring)
  have h_tot : |S_param ε - S_param 0 - (-(ε ^ 3 / 12) * iteratedDeriv 3 S_param 0)| ≤
      (C₀ + C₂ + C₃) * |ε| ^ 4 := by
    let D2 := bidirectionalActionVar S_param ε 2 0 - bidirectionalActionVar S_param ε 2 1
    let D3 := bidirectionalActionVar S_param ε 3 0 - bidirectionalActionVar S_param ε 3 1
    have htri := abs_add3_le (S_param ε - S_param 0 - ((1 / 2 : ℝ) * D2 + (1 / 2 : ℝ) * D3))
      ((1 / 2 : ℝ) * D2 - (-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0))
      ((1 / 2 : ℝ) * D3 - ((ε ^ 3 / 6) * iteratedDeriv 3 S_param 0))
    rw [show (S_param ε - S_param 0 - ((1 / 2 : ℝ) * D2 + (1 / 2 : ℝ) * D3)) +
        ((1 / 2 : ℝ) * D2 - (-(ε ^ 3 / 4) * iteratedDeriv 3 S_param 0)) +
        ((1 / 2 : ℝ) * D3 - ((ε ^ 3 / 6) * iteratedDeriv 3 S_param 0)) =
        S_param ε - S_param 0 - (-(ε ^ 3 / 12) * iteratedDeriv 3 S_param 0) by ring] at htri
    linarith [hsub ε hε hd0 hdε, h_diff2, h_diff3]
  have hp3 := pow_nonneg (abs_nonneg ε) 3; have hp4 := pow_nonneg (abs_nonneg ε) 4
  exact ⟨h_tot.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp4),
    h_d2S0_only.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp3),
    h_diff2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hp4),
    h_diff3.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp4)⟩

/-- Exact record of the line-453 discrepancy: `δ³S₀ = (ε³/6) S'''(0)`, so when `ε ≠ 0` and
`S'''(0) ≠ 0`, `δ³S₀ ≠ -(ε³/12) S'''(0)`. -/
theorem bidirectionalActionVar_three_zero_ne_neg_twelfth (S_param : ℝ → ℝ) (ε : ℝ) :
    bidirectionalActionVar S_param ε 3 0 = (ε ^ 3 / 6) * iteratedDeriv 3 S_param 0 ∧
      (ε ≠ 0 → iteratedDeriv 3 S_param 0 ≠ 0 →
        bidirectionalActionVar S_param ε 3 0 ≠ -(ε ^ 3 / 12) * iteratedDeriv 3 S_param 0) := by
  have hval : bidirectionalActionVar S_param ε 3 0 = (ε ^ 3 / 6) * iteratedDeriv 3 S_param 0 := by
    simp only [bidirectionalActionVar_m0, Nat.factorial_succ]; norm_num
  refine ⟨hval, fun hε h3 heq ↦ ?_⟩; rw [hval] at heq
  rcases mul_eq_zero.1 (by linarith : (ε ^ 3 / 4) * iteratedDeriv 3 S_param 0 = 0) with hε3 | h3z
  · exact pow_ne_zero 3 hε (by linarith : ε ^ 3 = 0)
  · exact h3 h3z

/-- Vanishing of the limiting second derivative (`σ = 0`) for any uniform-`C³` sequence of action
profiles admitting stationary points at `0` and `ε_n → 0` with `ε_n ≠ 0` (lines 449–453). -/
theorem secondVar_eq_zero_of_coalescing_stationary {S_n : ℕ → ℝ → ℝ} {ε_n : ℕ → ℝ}
    {σ δ M : ℝ} (hδ : 0 < δ) (hS : ∀ n, ContDiffOn ℝ 3 (S_n n) (Ioo (-δ) δ))
    (hM : ∀ n, ∀ r ∈ Ioo (-δ) δ, |iteratedDeriv 3 (S_n n) r| ≤ M)
    (hd0 : ∀ n, deriv (S_n n) 0 = 0) (hdε : ∀ n, deriv (S_n n) (ε_n n) = 0)
    (hne : ∀ n, ε_n n ≠ 0) (htend_ε : Tendsto ε_n atTop (𝓝 0))
    (htend_2 : Tendsto (fun n ↦ iteratedDeriv 2 (S_n n) 0) atTop (𝓝 σ)) : σ = 0 := by
  have hbd : ∀ᶠ n in atTop, |iteratedDeriv 2 (S_n n) 0| ≤ (M / 2) * |ε_n n| := by
    filter_upwards [((continuous_abs.tendsto 0).comp htend_ε)
      (Iio_mem_nhds (by simpa using hδ))] with n hn
    have hε_oo : ε_n n ∈ Ioo (-δ) δ := abs_lt.1 hn
    have hsub : uIcc 0 (ε_n n) ⊆ Ioo (-δ) δ := fun t ht ↦ by
      rw [mem_uIcc] at ht
      rcases ht with _ | _ <;> exact ⟨by linarith [hε_oo.1], by linarith [hε_oo.2]⟩
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := deriv (S_n n)) (n := 1) (M := M)
      (x₀ := 0) (x := ε_n n)
      (fun t ht ↦ ((contDiffAt_Ioo (hS n) (hsub ht)).derivWithin (m := 2)
        (by norm_num)).of_le (by norm_num))
      (fun t ht ↦ by rw [← iteratedDeriv_succ']; exact hM n t (hsub (uIoo_subset_uIcc_self ht)))
    rw [taylorWithinEval_one_univ_eq, hd0 n, zero_add, sub_zero, show deriv (deriv (S_n n)) 0 =
        iteratedDeriv 2 (S_n n) 0 by rw [iteratedDeriv_succ, iteratedDeriv_one],
      hdε n, zero_sub, abs_neg, show (Nat.factorial (1 + 1) : ℝ) = 2 by norm_num,
      abs_mul, sq, ← mul_assoc] at hrem
    exact (mul_le_mul_iff_left₀ (abs_pos.2 (hne n))).1 (hrem.trans_eq (by ring))
  exact abs_nonpos_iff.1 (le_of_tendsto_of_tendsto ((continuous_abs.tendsto σ).comp htend_2)
    (by simpa [abs_zero, mul_zero] using
      (tendsto_const_nhds (x := M / 2)).mul ((continuous_abs.tendsto 0).comp htend_ε)) hbd)

private abbrev IsPaperEL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (tf : ℝ) (S₀ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 tf,
    derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
      (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
      herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
        herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)

private lemma contDiffOn_gradV_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L) {x : ℝ → E} {S₀ : ℝ → ℝ}
    {tf s₀ : ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hS₀ : IsPaperHerglotzAction L x tf s₀ S₀) :
    ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
      (Icc 0 tf) :=
  (contDiff_herglotzGradV (m := 1) hL).comp_contDiffOn (contDiffOn_id.prodMk
    ((hx.of_le one_le_two).prodMk ((hx.derivWithin (uniqueDiffOn_Icc htf) (by norm_num)).prodMk
      ((isPaperHerglotzAction_iff.1 hS₀).contDiffOn hL.continuous htf (hx.of_le one_le_two)))))

private lemma shift_cont {F : ℝ → ℝ → ℝ} {δ ε tf : ℝ} (hmem : ∀ r ∈ Ioo (-min (ε + δ) (δ - ε))
    (min (ε + δ) (δ - ε)), ε + r ∈ Ioo (-δ) δ)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ F (ε + p.1) p.2)
      (Ioo (-min (ε + δ) (δ - ε)) (min (ε + δ) (δ - ε)) ×ˢ Icc 0 tf) :=
  hF.comp ((continuousOn_const.add continuousOn_fst).prodMk continuousOn_snd :
    ContinuousOn (fun p : ℝ × ℝ ↦ (ε + p.1, p.2)) _) fun p hp ↦ ⟨hmem p.1 hp.1, hp.2⟩

private lemma shift_deriv_eq {S : ℝ → ℝ → ℝ} {δ ε tf : ℝ} (hε : ε ∈ Ioo (-δ) δ)
    (hS_diff : ∀ r ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf, DifferentiableAt ℝ (fun u ↦ S u τ) r) :
    let δ₁ := min (ε + δ) (δ - ε)
    0 < δ₁ ∧ (∀ r ∈ Ioo (-δ₁) δ₁, ε + r ∈ Ioo (-δ) δ) ∧
    (∀ r ∈ Ioo (-δ₁) δ₁, ∀ τ ∈ Icc 0 tf,
      deriv (fun u ↦ S (ε + u) τ) r = deriv (fun u ↦ S u τ) (ε + r)) :=
  ⟨lt_min (by linarith [hε.1]) (by linarith [hε.2]),
    fun r hr ↦ ⟨by linarith [hr.1, min_le_left (ε + δ) (δ - ε)],
      by linarith [hr.2, min_le_right (ε + δ) (δ - ε)]⟩, fun r hr τ hτ ↦ by
    have hm : ε + r ∈ Ioo (-δ) δ := ⟨by linarith [hr.1, min_le_left (ε + δ) (δ - ε)],
      by linarith [hr.2, min_le_right (ε + δ) (δ - ε)]⟩
    exact ((hS_diff (ε + r) hm τ hτ).hasDerivAt.comp r
      ((hasDerivAt_const r ε).add (hasDerivAt_id' r))).deriv.trans (by simp)⟩

private lemma deriv_S_at_eq_zero_of_EL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L) {x y : ℝ → E}
    {tf s₀ δ ε : ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hε : ε ∈ Ioo (-δ) δ)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hy0 : y 0 = 0) (hytf : y tf = 0)
    (hS_sol : ∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + r • y t) tf s₀ (S r))
    (hS_diff : ∀ r ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun u ↦ S u t) r)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ S u p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf)) (hEL : IsPaperEL L (fun τ ↦ x τ + ε • y τ) tf (S ε)) :
    deriv (fun u ↦ S u tf) ε = 0 := by
  obtain ⟨hδ₁, hmem, hd_sh⟩ := shift_deriv_eq hε hS_diff
  let δ₁ := min (ε + δ) (δ - ε); let xε : ℝ → E := fun τ ↦ x τ + ε • y τ
  have hxε2 : ContDiffOn ℝ 2 xε (Icc 0 tf) := hx.add (hy.const_smul ε)
  have hd0 := hasDerivAt_paperHerglotzAction (S₀ := S ε) (S := fun r τ ↦ S (ε + r) τ)
    (hL.of_le one_le_two) htf hδ₁ (hxε2.of_le one_le_two) (hy.of_le one_le_two)
    (by ext τ; simp) (fun r hr ↦ (show (fun τ ↦ xε τ + r • y τ) = fun τ ↦ x τ + (ε + r) • y τ from
      funext fun τ ↦ by rw [add_assoc, add_smul]) ▸ hS_sol (ε + r) (hmem r hr))
    (fun r hr τ hτ ↦ ((hS_diff (ε + r) (hmem r hr) τ hτ).hasDerivAt.comp r
      ((hasDerivAt_const r ε).add (hasDerivAt_id' r))).differentiableAt)
    ((shift_cont (F := fun r τ ↦ deriv (fun u ↦ S u τ) r) hmem hS'_cont).congr fun p hp ↦
      hd_sh p.1 hp.1 p.2 hp.2)
    (right_mem_Icc.2 htf.le)
  have hdε : HasDerivAt (fun u ↦ S u tf) (paperFirstVar L xε (S ε) y tf) ε := by
    simpa only [Function.comp_def, add_sub_cancel, mul_one] using
      hd0.comp_of_eq ε ((hasDerivAt_id' ε).sub_const ε) (sub_self ε).symm
  exact hdε.deriv.trans ((paperFirstVar_eq_zero_iff_eulerLagrange (hL.of_le one_le_two) htf
    (hxε2.of_le one_le_two)
    (isHerglotzActionSolOn_iff.1 (isPaperHerglotzAction_iff.1 (hS_sol ε hε))).2.1).2
    ⟨contDiffOn_gradV_Icc hL htf hxε2 (hS_sol ε hε), hEL⟩ y (hy.of_le one_le_two) hy0 hytf)

private lemma paperSecondVar_eq_deriv_deriv_at {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {x y : ℝ → E} {tf s₀ δ ε : ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hε : ε ∈ Ioo (-δ) δ)
    (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0)
    (hS_sol : ∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + r • y t) tf s₀ (S r))
    (hS_diff : ∀ r ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun u ↦ S u t) r)
    (hS'_diff : ∀ r ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf,
      DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ S v t) u) r)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ S u p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hS''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun u ↦ S u p.2) r) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hgv : ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L
      (t, x t + ε • y t, derivWithin (fun τ ↦ x τ + ε • y τ) (Icc 0 tf) t, S ε t)) (Icc 0 tf))
    (hEL : IsPaperEL L (fun τ ↦ x τ + ε • y τ) tf (S ε)) :
    deriv (fun r ↦ deriv (fun u ↦ S u tf) r) ε =
      paperSecondVar L (fun t ↦ x t + ε • y t) (S ε) y tf := by
  obtain ⟨hδ₁, hmem, hd_sh⟩ := shift_deriv_eq hε hS_diff
  let δ₁ := min (ε + δ) (δ - ε)
  have hd_u {r τ} (hr : r ∈ Ioo (-δ₁) δ₁) (hτ : τ ∈ Icc 0 tf) :
      HasDerivAt (fun u ↦ deriv (fun v ↦ S (ε + v) τ) u)
        (deriv (fun u ↦ deriv (fun v ↦ S v τ) u) (ε + r)) r :=
    (((hS'_diff (ε + r) (hmem r hr) τ hτ).hasDerivAt.comp r
      ((hasDerivAt_const r ε).add (hasDerivAt_id' r))).congr_deriv (by ring))
      |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ hd_sh u hu τ hτ)
  have h2 := paperSecondVar_eq_deriv_deriv (S₀ := S ε) (S := fun r τ ↦ S (ε + r) τ) hL htf hδ₁
    (hx.add (hy.const_smul ε)) hy hy0 (by ext τ; simp) (fun r hr ↦
      (show (fun τ ↦ (x τ + ε • y τ) + r • y τ) = fun τ ↦ x τ + (ε + r) • y τ from
        funext fun τ ↦ by rw [add_assoc, add_smul]) ▸ hS_sol (ε + r) (hmem r hr))
    (fun r hr τ hτ ↦ ((hS_diff (ε + r) (hmem r hr) τ hτ).hasDerivAt.comp r
      ((hasDerivAt_const r ε).add (hasDerivAt_id' r))).differentiableAt)
    (fun r hr τ hτ ↦ (hd_u hr hτ).differentiableAt)
    ((shift_cont (F := fun r τ ↦ deriv (fun u ↦ S u τ) r) hmem hS'_cont).congr fun p hp ↦
      hd_sh p.1 hp.1 p.2 hp.2)
    ((shift_cont (F := fun r τ ↦ deriv (fun u ↦ deriv (fun v ↦ S v τ) u) r) hmem
      hS''_cont).congr fun p hp ↦ (hd_u hp.1 hp.2).deriv) hgv hEL
  have h_eq := (hd_u ⟨neg_lt_zero.2 hδ₁, hδ₁⟩ (right_mem_Icc.2 htf.le)).deriv
  rw [add_zero] at h_eq; exact h_eq.symm.trans h2

/-- For a `C²` Herglotz action family along `x + ε • y` (`y 0 = 0`, `y tf = 0`), if `x` is a
Herglotz extremal and `x + ε_n n • y` are stationary for a sequence `ε_n → 0` with `ε_n n ≠ 0`,
then `paperSecondVar L x S₀ y tf = 0` (lines 449–453). -/
theorem paperSecondVar_eq_zero_of_coalescing_stationary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {x y : ℝ → E} {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} {ε_n : ℕ → ℝ}
    (htf : 0 < tf) (hδ : 0 < δ) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 2 y (Icc 0 tf)) (hy0 : y 0 = 0) (hytf : y tf = 0) (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf,
      DifferentiableAt ℝ (fun r ↦ deriv (fun u ↦ S u t) r) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hS''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun u ↦ S u p.2) r) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hEL0 : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
    (hEL_n : ∀ n, ε_n n ∈ Ioo (-δ) δ → ∀ t ∈ Icc 0 tf,
      let x_n := fun τ ↦ x τ + ε_n n • y τ
      derivWithin (fun τ ↦ herglotzGradV L (τ, x_n τ, derivWithin x_n (Icc 0 tf) τ, S (ε_n n) τ))
        (Icc 0 tf) t =
      herglotzGradQ L (t, x_n t, derivWithin x_n (Icc 0 tf) t, S (ε_n n) t) +
        herglotzDerivS L (t, x_n t, derivWithin x_n (Icc 0 tf) t, S (ε_n n) t) •
          herglotzGradV L (t, x_n t, derivWithin x_n (Icc 0 tf) t, S (ε_n n) t))
    (hne : ∀ n, ε_n n ≠ 0) (htend : Tendsto ε_n atTop (𝓝 0)) :
    paperSecondVar L x S₀ y tf = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hS₀_sol : IsPaperHerglotzAction L x tf s₀ S₀ := by
    simpa only [hS0, zero_smul, add_zero] using hS_sol 0 h0
  have hd_g0 : HasDerivAt (fun r ↦ deriv (fun u ↦ S u tf) r) (paperSecondVar L x S₀ y tf) 0 :=
    (paperSecondVar_eq_deriv_deriv hL htf hδ (hx.of_le one_le_two) (hy.of_le one_le_two) hy0 hS0
      hS_sol hS_diff hS'_diff hS'_cont hS''_cont (contDiffOn_gradV_Icc hL htf hx hS₀_sol) hEL0) ▸
      (hS'_diff 0 h0 tf (right_mem_Icc.2 htf.le)).hasDerivAt
  have hg0 : deriv (fun u ↦ S u tf) 0 = 0 := deriv_S_at_eq_zero_of_EL hL htf h0 hx hy hy0 hytf
    hS_sol hS_diff hS'_cont (fun t ht ↦ by simpa only [zero_smul, add_zero, hS0] using hEL0 t ht)
  have hev_g : ∀ᶠ n in atTop, deriv (fun u ↦ S u tf) (ε_n n) = 0 := by
    filter_upwards [htend (isOpen_Ioo.mem_nhds h0)] with n hn
    exact deriv_S_at_eq_zero_of_EL hL htf hn hx hy hy0 hytf hS_sol hS_diff hS'_cont (hEL_n n hn)
  exact tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.1 hd_g0).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Filter.Eventually.of_forall hne)))
    (tendsto_const_nhds.congr' (hev_g.mono fun n hn ↦ by simp [slope_def_field, hn, hg0]))

end BidirectionalTaylor

/-! ### 2. Repaired Full Jet-Derivative Formulas and Section III Counterexample -/

section RepairedJetDiff

/-- Total parameter derivative `(d/dr)|_{r = 0} (2 Ω)(t, x + r y, x' + r y', S(r, t))` of the
secondary Lagrangian along a variation family `(x + r • y, S r)`. -/
def paperOmegaDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun r ↦ herglotzSecondaryLagrangian L
    (t, x t + r • y t, derivWithin x (Icc 0 tf) t + r • derivWithin y (Icc 0 tf) t, S r t)
    (y t) (derivWithin y (Icc 0 tf) t)) 0

/-- Definitional unfolding of `paperOmegaDeriv`. -/
theorem paperOmegaDeriv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S : ℝ → ℝ → ℝ) :
    paperOmegaDeriv L x y tf S = fun t ↦ deriv (fun r ↦ herglotzSecondaryLagrangian L
      (t, x t + r • y t, derivWithin x (Icc 0 tf) t + r • derivWithin y (Icc 0 tf) t, S r t)
      (y t) (derivWithin y (Icc 0 tf) t)) 0 := by rfl

@[simp, grind =] theorem paperOmegaDeriv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ)
    (S : ℝ → ℝ → ℝ) (t : ℝ) :
    paperOmegaDeriv L x y tf S t = deriv (fun r ↦ herglotzSecondaryLagrangian L
      (t, x t + r • y t, derivWithin x (Icc 0 tf) t + r • derivWithin y (Icc 0 tf) t, S r t)
      (y t) (derivWithin y (Icc 0 tf) t)) 0 := by rfl

/-- Total parameter derivative `(d/dr)|_{r = 0} B(t, x + r y, x' + r y', S(r, t))` of the
action-dissipation coefficient `B = ∂L/∂S` along `(x + r • y, S r)`. -/
def paperBDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F × F × ℝ → ℝ) (x y : ℝ → F) (tf : ℝ) (S : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun r ↦ paperParamB L x y tf S r t) 0

/-- Definitional unfolding of `paperBDeriv`. -/
theorem paperBDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F × F × ℝ → ℝ) (x y : ℝ → F) (tf : ℝ) (S : ℝ → ℝ → ℝ) :
    paperBDeriv L x y tf S = fun t ↦ deriv (fun r ↦ paperParamB L x y tf S r t) 0 := by rfl

@[simp, grind =] theorem paperBDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F × F × ℝ → ℝ) (x y : ℝ → F) (tf : ℝ) (S : ℝ → ℝ → ℝ) (t : ℝ) :
    paperBDeriv L x y tf S t = deriv (fun r ↦ paperParamB L x y tf S r t) 0 := by rfl

/-- Repaired leading coefficient `(d/dr)|_{r = 0} paperSecondVar L (x + r y) (S r) y tf`
replacing position-only partials `\partial_{x_k} (2\Omega) y_k` and `\partial_{x_k} B y_k`
in `\label{eq:delta^2S_diff}` (lines 416–420) by `paperOmegaDeriv` and `paperBDeriv`. -/
def paperFullSecondVarDiffLead {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S₀ : ℝ → ℝ)
    (S : ℝ → ℝ → ℝ) : ℝ :=
  let z₀ := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
  let B₀ := fun τ ↦ herglotzDerivS L (z₀ τ)
  let twoOmega₀ := fun τ ↦ herglotzSecondaryLagrangian L (z₀ τ) (y τ) (derivWithin y (Icc 0 tf) τ)
  Real.exp (∫ s in (0 : ℝ)..tf, B₀ s) * ((∫ τ in (0 : ℝ)..tf, (paperOmegaDeriv L x y tf S τ -
    twoOmega₀ τ * ∫ s in (0 : ℝ)..τ, paperBDeriv L x y tf S s) *
    Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) + (∫ s in (0 : ℝ)..tf, paperBDeriv L x y tf S s) *
    ∫ τ in (0 : ℝ)..tf, twoOmega₀ τ * Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s)))

/-- Definitional unfolding of `paperFullSecondVarDiffLead`. -/
theorem paperFullSecondVarDiffLead_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S₀ : ℝ → ℝ)
    (S : ℝ → ℝ → ℝ) : paperFullSecondVarDiffLead L x y tf S₀ S =
      let z₀ := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
      let B₀ := fun τ ↦ herglotzDerivS L (z₀ τ)
      let twoOmega₀ := fun τ ↦
        herglotzSecondaryLagrangian L (z₀ τ) (y τ) (derivWithin y (Icc 0 tf) τ)
      Real.exp (∫ s in (0 : ℝ)..tf, B₀ s) * ((∫ τ in (0 : ℝ)..tf, (paperOmegaDeriv L x y tf S τ -
        twoOmega₀ τ * ∫ s in (0 : ℝ)..τ, paperBDeriv L x y tf S s) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) + (∫ s in (0 : ℝ)..tf, paperBDeriv L x y tf S s) *
        ∫ τ in (0 : ℝ)..tf, twoOmega₀ τ * Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) := by rfl

@[simp, grind =] theorem paperFullSecondVarDiffLead_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ)
    (S₀ : ℝ → ℝ) (S : ℝ → ℝ → ℝ) : paperFullSecondVarDiffLead L x y tf S₀ S =
      let z₀ := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
      let B₀ := fun τ ↦ herglotzDerivS L (z₀ τ)
      let twoOmega₀ := fun τ ↦
        herglotzSecondaryLagrangian L (z₀ τ) (y τ) (derivWithin y (Icc 0 tf) τ)
      Real.exp (∫ s in (0 : ℝ)..tf, B₀ s) * ((∫ τ in (0 : ℝ)..tf, (paperOmegaDeriv L x y tf S τ -
        twoOmega₀ τ * ∫ s in (0 : ℝ)..τ, paperBDeriv L x y tf S s) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) + (∫ s in (0 : ℝ)..tf, paperBDeriv L x y tf S s) *
        ∫ τ in (0 : ℝ)..tf, twoOmega₀ τ * Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) := by rfl

/-- Position-only partial derivative `(D_q (2 Ω))(y t)` matching Ryan's un-repaired eqs. (37) and
(40). -/
def paperPosOnlyOmegaDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S₀ : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  fderiv ℝ (fun q ↦ herglotzSecondaryLagrangian L
    (t, q, derivWithin x (Icc 0 tf) t, S₀ t) (y t) (derivWithin y (Icc 0 tf) t)) (x t) (y t)

/-- Definitional unfolding of `paperPosOnlyOmegaDeriv`. -/
theorem paperPosOnlyOmegaDeriv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S₀ : ℝ → ℝ) :
    paperPosOnlyOmegaDeriv L x y tf S₀ = fun t ↦ fderiv ℝ (fun q ↦
      herglotzSecondaryLagrangian L (t, q, derivWithin x (Icc 0 tf) t, S₀ t)
        (y t) (derivWithin y (Icc 0 tf) t)) (x t) (y t) := by rfl

@[simp, grind =] theorem paperPosOnlyOmegaDeriv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ)
    (S₀ : ℝ → ℝ) (t : ℝ) :
    paperPosOnlyOmegaDeriv L x y tf S₀ t = fderiv ℝ (fun q ↦ herglotzSecondaryLagrangian L
      (t, q, derivWithin x (Icc 0 tf) t, S₀ t) (y t) (derivWithin y (Icc 0 tf) t))
      (x t) (y t) := by rfl

/-- Position-only partial derivative `(D_q B)(y t)` matching Ryan's un-repaired eqs. (37) and
(40). -/
def paperPosOnlyBDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F × F × ℝ → ℝ) (x y : ℝ → F) (tf : ℝ) (S₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  fderiv ℝ (fun q ↦ herglotzDerivS L (t, q, derivWithin x (Icc 0 tf) t, S₀ t)) (x t) (y t)

/-- Definitional unfolding of `paperPosOnlyBDeriv`. -/
theorem paperPosOnlyBDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F × F × ℝ → ℝ) (x y : ℝ → F) (tf : ℝ) (S₀ : ℝ → ℝ) :
    paperPosOnlyBDeriv L x y tf S₀ = fun t ↦ fderiv ℝ (fun q ↦
      herglotzDerivS L (t, q, derivWithin x (Icc 0 tf) t, S₀ t)) (x t) (y t) := by rfl

@[simp, grind =] theorem paperPosOnlyBDeriv_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : ℝ × F × F × ℝ → ℝ) (x y : ℝ → F) (tf : ℝ) (S₀ : ℝ → ℝ) (t : ℝ) :
    paperPosOnlyBDeriv L x y tf S₀ t = fderiv ℝ (fun q ↦
      herglotzDerivS L (t, q, derivWithin x (Icc 0 tf) t, S₀ t)) (x t) (y t) := by rfl

/-- Un-repaired position-only coefficient from `\label{eq:delta^2S_diff}` (lines 416–420) and
`\label{eq:S1-S0=full}` (lines 439–445). -/
def paperPosOnlySecondVarDiffLead {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S₀ : ℝ → ℝ) : ℝ :=
  let z₀ := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
  let B₀ := fun τ ↦ herglotzDerivS L (z₀ τ)
  let twoOmega₀ := fun τ ↦ herglotzSecondaryLagrangian L (z₀ τ) (y τ) (derivWithin y (Icc 0 tf) τ)
  Real.exp (∫ s in (0 : ℝ)..tf, B₀ s) * ((∫ τ in (0 : ℝ)..tf,
    (paperPosOnlyOmegaDeriv L x y tf S₀ τ - twoOmega₀ τ *
      ∫ s in (0 : ℝ)..τ, paperPosOnlyBDeriv L x y tf S₀ s) *
      Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) +
    (∫ s in (0 : ℝ)..tf, paperPosOnlyBDeriv L x y tf S₀ s) *
      ∫ τ in (0 : ℝ)..tf, twoOmega₀ τ * Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s)))

/-- Definitional unfolding of `paperPosOnlySecondVarDiffLead`. -/
theorem paperPosOnlySecondVarDiffLead_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ)
    (S₀ : ℝ → ℝ) : paperPosOnlySecondVarDiffLead L x y tf S₀ =
      let z₀ := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
      let B₀ := fun τ ↦ herglotzDerivS L (z₀ τ)
      let twoOmega₀ := fun τ ↦
        herglotzSecondaryLagrangian L (z₀ τ) (y τ) (derivWithin y (Icc 0 tf) τ)
      Real.exp (∫ s in (0 : ℝ)..tf, B₀ s) * ((∫ τ in (0 : ℝ)..tf,
        (paperPosOnlyOmegaDeriv L x y tf S₀ τ - twoOmega₀ τ *
          ∫ s in (0 : ℝ)..τ, paperPosOnlyBDeriv L x y tf S₀ s) *
          Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) +
        (∫ s in (0 : ℝ)..tf, paperPosOnlyBDeriv L x y tf S₀ s) *
          ∫ τ in (0 : ℝ)..tf, twoOmega₀ τ * Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) := by rfl

@[simp, grind =] theorem paperPosOnlySecondVarDiffLead_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ)
    (S₀ : ℝ → ℝ) : paperPosOnlySecondVarDiffLead L x y tf S₀ =
      let z₀ := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
      let B₀ := fun τ ↦ herglotzDerivS L (z₀ τ)
      let twoOmega₀ := fun τ ↦
        herglotzSecondaryLagrangian L (z₀ τ) (y τ) (derivWithin y (Icc 0 tf) τ)
      Real.exp (∫ s in (0 : ℝ)..tf, B₀ s) * ((∫ τ in (0 : ℝ)..tf,
        (paperPosOnlyOmegaDeriv L x y tf S₀ τ - twoOmega₀ τ *
          ∫ s in (0 : ℝ)..τ, paperPosOnlyBDeriv L x y tf S₀ s) *
          Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) +
        (∫ s in (0 : ℝ)..tf, paperPosOnlyBDeriv L x y tf S₀ s) *
          ∫ τ in (0 : ℝ)..tf, twoOmega₀ τ * Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ s))) := by rfl

private lemma deriv_triple_param_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F × F × ℝ → ℝ} {q₀ u v₀ w : F} {s : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (q₀, v₀, s 0)) (hs : DifferentiableAt ℝ s 0) :
    deriv (fun r ↦ f (q₀ + r • u, v₀ + r • w, s r)) 0 =
      fderiv ℝ (fun q ↦ f (q, v₀, s 0)) q₀ u + fderiv ℝ (fun v ↦ f (q₀, v, s 0)) v₀ w +
        deriv (fun σ ↦ f (q₀, v₀, σ)) (s 0) * deriv s 0 := by
  have hγ : HasDerivAt (fun r ↦ (q₀ + r • u, v₀ + r • w, s r)) (u, w, deriv s 0) 0 :=
    ((hasDerivAt_id' 0 |>.smul_const u).const_add q₀ |>.congr_deriv (by simp)).prodMk
      (((hasDerivAt_id' 0 |>.smul_const w).const_add v₀ |>.congr_deriv (by simp)).prodMk
        hs.hasDerivAt)
  have hf' : HasFDerivAt f (fderiv ℝ f (q₀, v₀, s 0)) (q₀ + (0 : ℝ) • u, v₀ + (0 : ℝ) • w, s 0) :=
    by simpa using hf.hasFDerivAt
  have hf2 : DifferentiableAt ℝ (fun vw : F × ℝ ↦ f (q₀, vw.1, vw.2)) (v₀, s 0) :=
    hf.comp (v₀, s 0) (hasFDerivAt_prodMk_right q₀ (v₀, s 0)).differentiableAt
  have h0 : deriv (fun r ↦ f (q₀ + r • u, v₀ + r • w, s r)) 0 =
      fderiv ℝ f (q₀, v₀, s 0) (u, w, deriv s 0) := by
    change deriv (f ∘ fun r ↦ (q₀ + r • u, v₀ + r • w, s r)) 0 = _
    simpa using (hf'.comp_hasDerivAt 0 hγ).deriv
  rw [h0, TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hf,
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hf2]
  simp only [fderiv_eq_smul_deriv, smul_eq_mul]; ring

private lemma contDiff_herglotzSecondaryLagrangian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ∞} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ (m + 2) L) :
    ContDiff ℝ m (fun p : (ℝ × E × E × ℝ) × E × E ↦
      herglotzSecondaryLagrangian L p.1 p.2.1 p.2.2) := by
  rw [show (fun p : (ℝ × E × E × ℝ) × E × E ↦ herglotzSecondaryLagrangian L p.1 p.2.1 p.2.2) =
      fun p ↦ herglotzP L p.1 p.2.2 p.2.2 + 2 * herglotzQ L p.1 p.2.1 p.2.2 +
        herglotzR0 L p.1 p.2.1 p.2.1 from funext fun p ↦ herglotzSecondaryLagrangian_def _ _ _ _]
  exact (((((contDiff_herglotzP (m := m) hL).comp contDiff_fst).clm_apply
      (contDiff_snd.comp contDiff_snd)).clm_apply (contDiff_snd.comp contDiff_snd)).add
    (contDiff_const.mul ((((contDiff_herglotzQ (m := m) hL).comp contDiff_fst).clm_apply
      (contDiff_fst.comp contDiff_snd)).clm_apply (contDiff_snd.comp contDiff_snd)))).add
    ((((contDiff_herglotzR0 (m := m) hL).comp contDiff_fst).clm_apply
      (contDiff_fst.comp contDiff_snd)).clm_apply (contDiff_fst.comp contDiff_snd))

private lemma deriv_param_S_zero_eq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {x y : ℝ → E} {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0)
    (hS0 : S 0 = S₀)
    (hS_sol : ∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun τ ↦ x τ + r • y τ) tf s₀ (S r))
    (hS_diff : ∀ r ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf, DifferentiableAt ℝ (fun u ↦ S u τ) r)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ S u p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hEL : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
    {t : ℝ} (ht : t ∈ Icc 0 tf) :
    deriv (fun r ↦ S r t) 0 =
      ⟪herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t), y t⟫_ℝ := by
  have hS₀_sol : IsPaperHerglotzAction L x tf s₀ S₀ := by
    simpa only [hS0, zero_smul, add_zero] using hS_sol 0 ⟨neg_lt_zero.2 hδ, hδ⟩
  have hL1 := hL.of_le one_le_two
  exact (hasDerivAt_paperHerglotzAction hL1 htf hδ (hx.of_le one_le_two) hy hS0 hS_sol hS_diff
    hS'_cont ht).deriv.trans (paperFirstVar_eq_inner_momentum hL1 (hx.of_le one_le_two)
    (isHerglotzActionSolOn_iff.1 (isPaperHerglotzAction_iff.1 hS₀_sol)).2.1
    (contDiffOn_gradV_Icc hL htf hx hS₀_sol)
    hEL hy hy0 ht)

/-- Chain-rule decomposition of `paperBDeriv` into position (`D_q`), velocity (`D_v`), and
action (`∂_S`) partial derivatives. -/
theorem paperBDeriv_eq_chain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ × F × F × ℝ → ℝ} (hL : ContDiff ℝ 2 L) (x y : ℝ → F) (tf : ℝ) (S : ℝ → ℝ → ℝ)
    {t : ℝ} (hS : DifferentiableAt ℝ (fun r ↦ S r t) 0) :
    let x' := derivWithin x (Icc 0 tf)
    let y' := derivWithin y (Icc 0 tf)
    paperBDeriv L x y tf S t =
      fderiv ℝ (fun q ↦ herglotzDerivS L (t, q, x' t, S 0 t)) (x t) (y t) +
        fderiv ℝ (fun v ↦ herglotzDerivS L (t, x t, v, S 0 t)) (x' t) (y' t) +
        deriv (fun σ ↦ herglotzDerivS L (t, x t, x' t, σ)) (S 0 t) *
          deriv (fun r ↦ S r t) 0 := by
  have hφ : DifferentiableAt ℝ (fun p : F × F × ℝ ↦ herglotzDerivS L (t, p.1, p.2.1, p.2.2))
      (x t, derivWithin x (Icc 0 tf) t, S 0 t) :=
    ((contDiff_herglotzDerivS (m := 1) hL).differentiable one_ne_zero _).comp _
      ((differentiableAt_const t).prodMk differentiableAt_id)
  simpa [paperBDeriv_apply, paperParamB_apply] using deriv_triple_param_eq hφ hS

/-- Chain-rule decomposition of `paperBDeriv` along a `C¹` Herglotz action family over a
stationary path `x` with `y 0 = 0`, substituting `∂_r S|_{r = 0} = ⟪herglotzGradV L ..., y⟫`. -/
theorem paperBDeriv_eq_extremal_chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L) {x y : ℝ → E}
    {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0)
    (hS0 : S 0 = S₀)
    (hS_sol : ∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun τ ↦ x τ + r • y τ) tf s₀ (S r))
    (hS_diff : ∀ r ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf, DifferentiableAt ℝ (fun u ↦ S u τ) r)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ S u p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hEL : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
    {t : ℝ} (ht : t ∈ Icc 0 tf) :
    let x' := derivWithin x (Icc 0 tf)
    let y' := derivWithin y (Icc 0 tf)
    paperBDeriv L x y tf S t =
      paperPosOnlyBDeriv L x y tf S₀ t +
        fderiv ℝ (fun v ↦ herglotzDerivS L (t, x t, v, S₀ t)) (x' t) (y' t) +
        deriv (fun σ ↦ herglotzDerivS L (t, x t, x' t, σ)) (S₀ t) *
          ⟪herglotzGradV L (t, x t, x' t, S₀ t), y t⟫_ℝ := by
  have hd_S := deriv_param_S_zero_eq_inner hL htf hδ hx hy hy0 hS0 hS_sol hS_diff hS'_cont hEL ht
  simpa only [hS0, hd_S, paperPosOnlyBDeriv_apply] using
    paperBDeriv_eq_chain hL x y tf S (hS_diff 0 ⟨neg_lt_zero.2 hδ, hδ⟩ t ht)

/-- Chain-rule decomposition of `paperOmegaDeriv` into position (`D_q`), velocity (`D_v`), and
action (`∂_S`) partial derivatives. -/
theorem paperOmegaDeriv_eq_chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L) (x y : ℝ → E) (tf : ℝ)
    (S : ℝ → ℝ → ℝ) {t : ℝ} (hS : DifferentiableAt ℝ (fun r ↦ S r t) 0) :
    let x' := derivWithin x (Icc 0 tf)
    let y' := derivWithin y (Icc 0 tf)
    paperOmegaDeriv L x y tf S t =
      fderiv ℝ (fun q ↦ herglotzSecondaryLagrangian L (t, q, x' t, S 0 t) (y t) (y' t))
          (x t) (y t) +
        fderiv ℝ (fun v ↦ herglotzSecondaryLagrangian L (t, x t, v, S 0 t) (y t) (y' t))
          (x' t) (y' t) +
        deriv (fun σ ↦ herglotzSecondaryLagrangian L (t, x t, x' t, σ) (y t) (y' t)) (S 0 t) *
          deriv (fun r ↦ S r t) 0 := by
  let x' := derivWithin x (Icc 0 tf); let y' := derivWithin y (Icc 0 tf)
  let φ : E × E × ℝ → (ℝ × E × E × ℝ) × E × E := fun p ↦ ((t, p.1, p.2.1, p.2.2), (y t, y' t))
  have hφ_da : DifferentiableAt ℝ φ (x t, x' t, S 0 t) :=
    ((differentiableAt_const t).prodMk differentiableAt_id).prodMk (differentiableAt_const _)
  have hφ : DifferentiableAt ℝ (fun p : E × E × ℝ ↦
      herglotzSecondaryLagrangian L (t, p.1, p.2.1, p.2.2) (y t) (y' t)) (x t, x' t, S 0 t) :=
    ((contDiff_herglotzSecondaryLagrangian (m := 1) hL).differentiable one_ne_zero _).comp
      (x t, x' t, S 0 t) hφ_da
  simpa [paperOmegaDeriv_apply] using deriv_triple_param_eq hφ hS

/-- Chain-rule decomposition of `paperOmegaDeriv` along a `C¹` Herglotz action family over a
stationary path `x` with `y 0 = 0`, substituting `∂_r S|_{r = 0} = ⟪herglotzGradV L ..., y⟫`. -/
theorem paperOmegaDeriv_eq_extremal_chain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x y : ℝ → E} {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0)
    (hS0 : S 0 = S₀)
    (hS_sol : ∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun τ ↦ x τ + r • y τ) tf s₀ (S r))
    (hS_diff : ∀ r ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf, DifferentiableAt ℝ (fun u ↦ S u τ) r)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ S u p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hEL : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
    {t : ℝ} (ht : t ∈ Icc 0 tf) :
    let x' := derivWithin x (Icc 0 tf)
    let y' := derivWithin y (Icc 0 tf)
    paperOmegaDeriv L x y tf S t =
      paperPosOnlyOmegaDeriv L x y tf S₀ t +
        fderiv ℝ (fun v ↦ herglotzSecondaryLagrangian L (t, x t, v, S₀ t) (y t) (y' t))
          (x' t) (y' t) +
        deriv (fun σ ↦ herglotzSecondaryLagrangian L (t, x t, x' t, σ) (y t) (y' t)) (S₀ t) *
          ⟪herglotzGradV L (t, x t, x' t, S₀ t), y t⟫_ℝ := by
  have hd_S := deriv_param_S_zero_eq_inner (hL.of_le (by norm_num)) htf hδ hx hy hy0 hS0
    hS_sol hS_diff hS'_cont hEL ht
  simpa only [hS0, hd_S, paperPosOnlyOmegaDeriv_apply] using
    paperOmegaDeriv_eq_chain hL x y tf S (hS_diff 0 ⟨neg_lt_zero.2 hδ, hδ⟩ t ht)

private abbrev HasJet2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (tf δ : ℝ)
    (g g₁ g₂ : ℝ → ℝ → V) : Prop :=
  (∀ r ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf,
    HasDerivAt (fun u ↦ g u τ) (g₁ r τ) r ∧ HasDerivAt (fun u ↦ g₁ u τ) (g₂ r τ) r) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ g₁ p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ g₂ p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf)

private lemma HasJet2.prodMk {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {tf δ : ℝ} {f f₁ f₂ : ℝ → ℝ → V}
    {g g₁ g₂ : ℝ → ℝ → W} (hf : HasJet2 tf δ f f₁ f₂) (hg : HasJet2 tf δ g g₁ g₂) :
    HasJet2 tf δ (fun r τ ↦ (f r τ, g r τ)) (fun r τ ↦ (f₁ r τ, g₁ r τ))
      (fun r τ ↦ (f₂ r τ, g₂ r τ)) :=
  ⟨fun r hr τ hτ ↦ ⟨(hf.1 r hr τ hτ).1.prodMk (hg.1 r hr τ hτ).1,
      (hf.1 r hr τ hτ).2.prodMk (hg.1 r hr τ hτ).2⟩,
    hf.2.1.prodMk hg.2.1, hf.2.2.1.prodMk hg.2.2.1, hf.2.2.2.prodMk hg.2.2.2⟩

private lemma HasJet2.mul {tf δ : ℝ} {f f₁ f₂ g g₁ g₂ : ℝ → ℝ → ℝ}
    (hf : HasJet2 tf δ f f₁ f₂) (hg : HasJet2 tf δ g g₁ g₂) :
    HasJet2 tf δ (fun r τ ↦ f r τ * g r τ) (fun r τ ↦ f₁ r τ * g r τ + f r τ * g₁ r τ)
      (fun r τ ↦ f₂ r τ * g r τ + 2 * (f₁ r τ * g₁ r τ) + f r τ * g₂ r τ) :=
  ⟨fun r hr τ hτ ↦ ⟨(hf.1 r hr τ hτ).1.mul (hg.1 r hr τ hτ).1,
      (((hf.1 r hr τ hτ).2.mul (hg.1 r hr τ hτ).1).add
        ((hf.1 r hr τ hτ).1.mul (hg.1 r hr τ hτ).2)).congr_deriv (by ring)⟩,
    hf.2.1.mul hg.2.1, (hf.2.2.1.mul hg.2.1).add (hf.2.1.mul hg.2.2.1),
    ((hf.2.2.2.mul hg.2.1).add (continuousOn_const.mul (hf.2.2.1.mul hg.2.2.1))).add
      (hf.2.1.mul hg.2.2.2)⟩

private lemma HasJet2.cexp {tf δ : ℝ} (c : ℝ) {f f₁ f₂ : ℝ → ℝ → ℝ}
    (hf : HasJet2 tf δ f f₁ f₂) :
    HasJet2 tf δ (fun r τ ↦ Real.exp (c * f r τ))
      (fun r τ ↦ c * f₁ r τ * Real.exp (c * f r τ))
      (fun r τ ↦ (c * f₂ r τ + (c * f₁ r τ) ^ 2) * Real.exp (c * f r τ)) :=
  have hexp : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (c * f p.1 p.2)) (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_continuousOn hf.2.1
  ⟨fun r hr τ hτ ↦ ⟨(((hf.1 r hr τ hτ).1.const_mul c).exp).congr_deriv (by ring),
      (((hf.1 r hr τ hτ).2.const_mul c).mul (((hf.1 r hr τ hτ).1.const_mul c).exp)).congr_deriv
        (by ring)⟩,
    hexp, (continuousOn_const.mul hf.2.2.1).mul hexp,
    ((continuousOn_const.mul hf.2.2.2).add ((continuousOn_const.mul hf.2.2.1).pow 2)).mul hexp⟩

private lemma HasJet2.comp_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : W → ℝ} (hG : ContDiff ℝ 2 G) {tf δ : ℝ} {z z₁ z₂ : ℝ → ℝ → W}
    (hz : HasJet2 tf δ z z₁ z₂) :
    HasJet2 tf δ (fun ε τ ↦ G (z ε τ)) (fun ε τ ↦ deriv (fun r ↦ G (z r τ)) ε)
      (fun ε τ ↦ iteratedDeriv 2 (fun r ↦ G (z r τ)) ε) := by
  have hDG : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) (by norm_num)
  have hD2G : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (m := 0) (by simp)
  have hd₁ : ∀ ε ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf,
      HasDerivAt (fun r ↦ G (z r τ)) (fderiv ℝ G (z ε τ) (z₁ ε τ)) ε := fun ε hε τ hτ ↦
    (hG.differentiable two_ne_zero (z ε τ)).hasFDerivAt.comp_hasDerivAt ε (hz.1 ε hε τ hτ).1
  have heq1 : ∀ ε ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf,
      deriv (fun r ↦ G (z r τ)) ε = fderiv ℝ G (z ε τ) (z₁ ε τ) := fun ε hε τ hτ ↦
    (hd₁ ε hε τ hτ).deriv
  have hd₂ : ∀ ε ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf,
      HasDerivAt (fun r ↦ deriv (fun u ↦ G (z u τ)) r)
        (fderiv ℝ (fderiv ℝ G) (z ε τ) (z₁ ε τ) (z₁ ε τ) + fderiv ℝ G (z ε τ) (z₂ ε τ)) ε :=
    fun ε hε τ hτ ↦ by
      have hcomp := (hDG.differentiable one_ne_zero (z ε τ)).hasFDerivAt.comp_hasDerivAt ε
        (hz.1 ε hε τ hτ).1
      exact (hcomp.clm_apply (hz.1 ε hε τ hτ).2).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hε.1 hε.2) fun r hr ↦ heq1 r hr τ hτ)
  have heq2 : ∀ ε ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf,
      iteratedDeriv 2 (fun r ↦ G (z r τ)) ε =
        fderiv ℝ (fderiv ℝ G) (z ε τ) (z₁ ε τ) (z₁ ε τ) + fderiv ℝ G (z ε τ) (z₂ ε τ) :=
    fun ε hε τ hτ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd₂ ε hε τ hτ).deriv
  have hDG_c : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ G (z p.1 p.2)) (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    hDG.continuous.comp_continuousOn hz.2.1
  have hD2G_c : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ G) (z p.1 p.2))
      (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    hD2G.continuous.comp_continuousOn hz.2.1
  have hd1_c : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ G (z p.1 p.2) (z₁ p.1 p.2))
      (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    hDG_c.clm_apply hz.2.2.1
  have hd2_a : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ G) (z p.1 p.2) (z₁ p.1 p.2))
      (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    hD2G_c.clm_apply hz.2.2.1
  have hd2_c : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fderiv ℝ G) (z p.1 p.2) (z₁ p.1 p.2) (z₁ p.1 p.2) +
        fderiv ℝ G (z p.1 p.2) (z₂ p.1 p.2)) (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    (hd2_a.clm_apply hz.2.2.1).add (hDG_c.clm_apply hz.2.2.2)
  exact ⟨fun ε hε τ hτ ↦ ⟨(hd₁ ε hε τ hτ).congr_deriv (heq1 ε hε τ hτ).symm,
      (hd₂ ε hε τ hτ).congr_deriv (heq2 ε hε τ hτ).symm⟩, hG.continuous.comp_continuousOn hz.2.1,
    hd1_c.congr (fun p hp ↦ heq1 p.1 hp.1 p.2 hp.2),
    hd2_c.congr (fun p hp ↦ heq2 p.1 hp.1 p.2 hp.2)⟩

private lemma hasDerivAt_integral_Ioo {tf δ : ℝ} {F F' : ℝ → ℝ → ℝ}
    (hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hF'_c : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hpt : ∀ r ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun u ↦ F u τ) (F' r τ) r)
    {ε : ℝ} (hε : ε ∈ Ioo (-δ) δ) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..t, F r τ) (∫ τ in (0 : ℝ)..t, F' ε τ) ε := by
  let c₀ := (-δ + ε) / 2; let c₁ := (ε + δ) / 2
  have hc_sub : Icc c₀ c₁ ⊆ Ioo (-δ) δ :=
    fun _ hr ↦ ⟨by dsimp [c₀] at hr; linarith [hr.1, hε.1],
      by dsimp [c₁] at hr; linarith [hr.2, hε.2]⟩
  have hc_nhds : Icc c₀ c₁ ∈ 𝓝 ε :=
    Icc_mem_nhds (by dsimp [c₀]; linarith [hε.1]) (by dsimp [c₁]; linarith [hε.2])
  have hF_cc := hF_c.mono (prod_mono_left hc_sub)
  have hF'_cc := hF'_c.mono (prod_mono_left hc_sub)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cc.norm
  have hint {H : ℝ → ℝ → ℝ} (hH : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2)
      (Icc c₀ c₁ ×ˢ Icc 0 tf)) r (hr : r ∈ Icc c₀ c₁) : IntervalIntegrable (H r) volume 0 t :=
    (hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hτ ↦ ⟨hr, Icc_subset_Icc_right ht.2 hτ⟩).intervalIntegrable_of_Icc ht.1
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := ε) (s := Icc c₀ c₁) (bound := fun _ ↦ M) hc_nhds
    (Filter.eventually_of_mem hc_nhds fun r hr ↦ by
      simpa only [uIoc_of_le ht.1] using (hint hF_cc r hr).1.aestronglyMeasurable)
    (hint hF_cc ε (mem_of_mem_nhds hc_nhds)) (by simpa only [uIoc_of_le ht.1] using
      (hint hF'_cc ε (mem_of_mem_nhds hc_nhds)).1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ hτ r hr ↦ hM (mem_image_of_mem
      (fun w : ℝ × ℝ ↦ ‖F' w.1 w.2‖) (mk_mem_prod hr (Icc_subset_Icc_right ht.2
        (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hτ))))))
    intervalIntegrable_const (Filter.Eventually.of_forall fun τ hτ r hr ↦ hpt r (hc_sub hr) τ
      ⟨(uIoc_of_le ht.1 ▸ hτ).1.le, (uIoc_of_le ht.1 ▸ hτ).2.trans ht.2⟩)).2

private lemma continuousOn_integral_Ioo {tf δ : ℝ} (htf : 0 < tf) {F : ℝ → ℝ → ℝ}
    (hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, F p.1 τ) (Ioo (-δ) δ ×ˢ Icc 0 tf) := by
  intro p₀ hp₀; let c₀ := (-δ + p₀.1) / 2; let c₁ := (p₀.1 + δ) / 2
  have hc_sub : Icc c₀ c₁ ⊆ Ioo (-δ) δ :=
    fun _ hr ↦ ⟨by dsimp [c₀] at hr; linarith [hr.1, hp₀.1.1],
      by dsimp [c₁] at hr; linarith [hr.2, hp₀.1.2]⟩
  let g : ↥(Icc c₀ c₁ ×ˢ Icc 0 tf) → ℝ → ℝ := fun q τ ↦ F q.1.1 (projIcc 0 tf htf.le τ)
  have hg_c : Continuous g.uncurry := hF_c.comp_continuous
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp ((continuous_projIcc (h := htf.le)).comp continuous_snd)))
    fun w ↦ ⟨hc_sub w.1.2.1, (projIcc 0 tf htf.le w.2).2⟩
  have hcon_on : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, F p.1 τ)
      (Icc c₀ c₁ ×ˢ Icc 0 tf) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := (0 : ℝ)) hg_c (continuous_snd.comp continuous_subtype_val)).congr fun q ↦
      intervalIntegral.integral_congr fun τ hτ ↦ by
        dsimp only [g]
        rw [projIcc_of_mem htf.le (uIcc_subset_Icc (left_mem_Icc.2 htf.le) q.2.2 hτ)]
  exact (hcon_on p₀ ⟨⟨by dsimp [c₀]; linarith [hp₀.1.1],
      by dsimp [c₁]; linarith [hp₀.1.2]⟩, hp₀.2⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Ioo c₀ c₁ ×ˢ univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨by dsimp [c₀]; linarith [hp₀.1.1], by dsimp [c₁]; linarith [hp₀.1.2]⟩, trivial⟩,
      fun _ hq ↦ ⟨Ioo_subset_Icc_self hq.1.1, hq.2.2⟩⟩)

private lemma HasJet2.integral {tf δ : ℝ} (htf : 0 < tf) {F F₁ F₂ : ℝ → ℝ → ℝ}
    (hF : HasJet2 tf δ F F₁ F₂) :
    HasJet2 tf δ (fun r t ↦ ∫ τ in (0 : ℝ)..t, F r τ)
      (fun r t ↦ ∫ τ in (0 : ℝ)..t, F₁ r τ) (fun r t ↦ ∫ τ in (0 : ℝ)..t, F₂ r τ) :=
  ⟨fun _ hr _ ht ↦ ⟨hasDerivAt_integral_Ioo hF.2.1 hF.2.2.1 (fun u hu τ hτ ↦ (hF.1 u hu τ hτ).1)
      hr ht,
      hasDerivAt_integral_Ioo hF.2.2.1 hF.2.2.2 (fun u hu τ hτ ↦ (hF.1 u hu τ hτ).2) hr ht⟩,
    continuousOn_integral_Ioo htf hF.2.1, continuousOn_integral_Ioo htf hF.2.2.1,
    continuousOn_integral_Ioo htf hF.2.2.2⟩

private lemma HasJet2.contDiffOn_eval {tf δ t : ℝ} (ht : t ∈ Icc 0 tf) {f f₁ f₂ : ℝ → ℝ → ℝ}
    (hf : HasJet2 tf δ f f₁ f₂) : ContDiffOn ℝ 2 (fun r ↦ f r t) (Ioo (-δ) δ) :=
  (contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) isOpen_Ioo).2
    ⟨fun r hr ↦ (hf.1 r hr t ht).1.differentiableAt.differentiableWithinAt, by simp,
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) isOpen_Ioo).2
        ⟨fun r hr ↦ (hf.1 r hr t ht).2.differentiableAt.differentiableWithinAt, by simp,
          contDiffOn_zero.2 ((hf.2.2.2.comp (continuousOn_id.prodMk (continuousOn_const (c := t)))
            fun r hr ↦ ⟨hr, ht⟩).congr fun r hr ↦ (hf.1 r hr t ht).2.deriv)⟩).congr
        fun r hr ↦ (hf.1 r hr t ht).1.deriv⟩

private lemma deriv_paperSecondVar_family_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 4 L)
    {x y : ℝ → E} {tf δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf)) (hS0 : S 0 = S₀)
    (hS_jet : HasJet2 tf δ S (fun r τ ↦ deriv (fun u ↦ S u τ) r)
      (fun r τ ↦ iteratedDeriv 2 (fun u ↦ S u τ) r)) :
    let Ψ : ℝ → ℝ := fun r ↦ paperSecondVar L (fun t ↦ x t + r • y t) (S r) y tf
    ContDiffOn ℝ 2 Ψ (Ioo (-δ) δ) ∧ deriv Ψ 0 = paperFullSecondVarDiffLead L x y tf S₀ S := by
  have hx1 := hx.of_le one_le_two; have hy1 := hy.of_le one_le_two
  have htf_mem : tf ∈ Icc 0 tf := right_mem_Icc.2 htf.le
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  let x' := derivWithin x (Icc 0 tf); let y' := derivWithin y (Icc 0 tf)
  have hu := uniqueDiffOn_Icc htf
  have hsnd : MapsTo Prod.snd (Ioo (-δ) δ ×ˢ Icc 0 tf) (Icc 0 tf) := fun _ hp ↦ hp.2
  have hy_c := hy.continuousOn.comp continuousOn_snd hsnd
  have hy'_c := (hy.continuousOn_derivWithin hu one_le_two).comp continuousOn_snd hsnd
  have hz_jet : HasJet2 tf δ (fun r τ ↦ (τ, x τ + r • y τ, x' τ + r • y' τ, S r τ))
      (fun r τ ↦ (0, y τ, y' τ, deriv (fun u ↦ S u τ) r))
      (fun r τ ↦ (0, 0, 0, iteratedDeriv 2 (fun u ↦ S u τ) r)) :=
    ⟨fun r hr τ hτ ↦ ⟨(hasDerivAt_const r τ).prodMk
        ((((hasDerivAt_id' r).smul_const (y τ)).const_add (x τ)).congr_deriv (by simp) |>.prodMk
          ((((hasDerivAt_id' r).smul_const (y' τ)).const_add (x' τ)).congr_deriv (by simp)
            |>.prodMk (hS_jet.1 r hr τ hτ).1)),
      (hasDerivAt_const r (0 : ℝ)).prodMk ((hasDerivAt_const r (y τ)).prodMk
        ((hasDerivAt_const r (y' τ)).prodMk (hS_jet.1 r hr τ hτ).2))⟩,
      continuousOn_snd.prodMk (((hx.continuousOn.comp continuousOn_snd hsnd).add
        (continuousOn_fst.smul hy_c)).prodMk ((((hx.continuousOn_derivWithin hu one_le_two).comp
          continuousOn_snd hsnd).add (continuousOn_fst.smul hy'_c)).prodMk hS_jet.2.1)),
      continuousOn_const.prodMk (hy_c.prodMk (hy'_c.prodMk hS_jet.2.2.1)),
      continuousOn_const.prodMk (continuousOn_const.prodMk
        (continuousOn_const.prodMk hS_jet.2.2.2))⟩
  have hy_jet : HasJet2 tf δ (fun _ τ ↦ (y τ, y' τ)) (fun _ _ ↦ ((0 : E), (0 : E)))
      (fun _ _ ↦ ((0 : E), (0 : E))) :=
    ⟨fun r _ τ _ ↦ ⟨hasDerivAt_const r (y τ, y' τ), hasDerivAt_const r ((0 : E), (0 : E))⟩,
      hy_c.prodMk hy'_c, continuousOn_const, continuousOn_const⟩
  have hB_jet := HasJet2.comp_contDiff
    ((contDiff_herglotzDerivS (m := 2) (hL.of_le (by norm_num))).of_le (by norm_num)) hz_jet
  have hΩ_jet := HasJet2.comp_contDiff (contDiff_herglotzSecondaryLagrangian (m := 2) hL)
    (hz_jet.prodMk hy_jet)
  have hIB_jet := hB_jet.integral htf
  have hΨ_jet := (hIB_jet.cexp 1).mul ((hΩ_jet.mul (hIB_jet.cexp (-1))).integral htf)
  have hΨ_eq : ∀ r, (Real.exp (1 * ∫ s in (0 : ℝ)..tf,
      herglotzDerivS L (s, x s + r • y s, x' s + r • y' s, S r s)) *
      ∫ τ in (0 : ℝ)..tf, herglotzSecondaryLagrangian L
        (τ, x τ + r • y τ, x' τ + r • y' τ, S r τ) (y τ) (y' τ) *
        Real.exp ((-1 : ℝ) * ∫ s in (0 : ℝ)..τ,
          herglotzDerivS L (s, x s + r • y s, x' s + r • y' s, S r s))) =
      paperSecondVar L (fun t ↦ x t + r • y t) (S r) y tf := fun r ↦ by
    have hdx τ (hτ : τ ∈ Icc 0 tf) : derivWithin (fun t ↦ x t + r • y t) (Icc 0 tf) τ =
        x' τ + r • y' τ := ((hx1.differentiableOn one_ne_zero τ hτ).hasDerivWithinAt.add
      ((hy1.differentiableOn one_ne_zero τ hτ).hasDerivWithinAt.const_smul r)).derivWithin
      (hu τ hτ)
    have h_int {u : ℝ} (hu₀ : 0 ≤ u) (hu_le : u ≤ tf) :
        (∫ s in (0 : ℝ)..u, herglotzDerivS L (s, x s + r • y s, x' s + r • y' s, S r s)) =
        ∫ s in (0 : ℝ)..u, herglotzDerivS L (s, x s + r • y s,
          derivWithin (fun t ↦ x t + r • y t) (Icc 0 tf) s, S r s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [hdx s (Icc_subset_Icc_right hu_le (uIcc_of_le hu₀ ▸ hs))]
    rw [paperSecondVar_apply, herglotzSecondVar_def, one_mul, h_int htf.le le_rfl]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc 0 tf := uIcc_of_le htf.le ▸ hτ
    rw [neg_mul, h_int hτ'.1 hτ'.2, hdx τ hτ']; simp only [one_mul]; rfl
  refine ⟨(hΨ_jet.contDiffOn_eval htf_mem).congr fun r _ ↦ (hΨ_eq r).symm, ?_⟩
  simp_rw [← hΨ_eq]
  rw [(hΨ_jet.1 0 h0_mem tf htf_mem).1.deriv, paperFullSecondVarDiffLead_apply]
  have hdB : ∀ τ, (∫ s in (0 : ℝ)..τ, deriv (fun r ↦
      herglotzDerivS L (s, x s + r • y s, x' s + r • y' s, S r s)) 0) =
      ∫ s in (0 : ℝ)..τ, paperBDeriv L x y tf S s := fun τ ↦
    intervalIntegral.integral_congr fun s _ ↦ by
      simp [paperBDeriv_apply, paperParamB_apply, x', y']
  have hdΩ : ∀ τ, deriv (fun r ↦ herglotzSecondaryLagrangian L
      ((τ, x τ + r • y τ, x' τ + r • y' τ, S r τ), y τ, y' τ).1
      ((τ, x τ + r • y τ, x' τ + r • y' τ, S r τ), y τ, y' τ).2.1
      ((τ, x τ + r • y τ, x' τ + r • y' τ, S r τ), y τ, y' τ).2.2) 0 =
      paperOmegaDeriv L x y tf S τ := fun τ ↦ by simp [paperOmegaDeriv_apply, x', y']
  simp only [hdB, one_mul, neg_mul, zero_smul, add_zero, hS0, hdΩ]; dsimp only [x', y']
  rw [show ∀ A B C D : ℝ → ℝ, (∫ τ in (0 : ℝ)..tf, A τ * B τ + C τ * -(D τ * B τ)) =
      ∫ τ in (0 : ℝ)..tf, (A τ - C τ * D τ) * B τ from
    fun A B C D ↦ intervalIntegral.integral_congr fun τ _ ↦ by ring]; ring

/-- Repaired `O(ε⁴)` asymptotic action difference formulas (`\label{eq:delta^2S_diff}`, lines
416–445) combining `paperFullSecondVarDiffLead` and
`paperThirdVar` with the exact cubic remainder `-(ε³ / 12) paperThirdVar`. -/
theorem paperActionDiff_eq_full {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 4 L) {x y : ℝ → E}
    {tf s₀ : ℝ} {S₀ : ℝ → ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 2 y (Icc 0 tf)) (hy0 : y 0 = 0) (hytf : y tf = 0)
    (hS₀ : IsPaperHerglotzAction L x tf s₀ S₀)
    (hEL₀ : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, ∃ C ≥ 0,
      S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε)) ∧
      (∀ t ∈ Icc 0 tf, ContDiff ℝ 4 (fun ε ↦ S ε t)) ∧
      ∀ ε ∈ Icc (-δ / 4) (δ / 4),
        (∀ t ∈ Icc 0 tf,
          let xε := fun τ ↦ x τ + ε • y τ
          derivWithin (fun τ ↦ herglotzGradV L (τ, xε τ, derivWithin xε (Icc 0 tf) τ, S ε τ))
            (Icc 0 tf) t =
          herglotzGradQ L (t, xε t, derivWithin xε (Icc 0 tf) t, S ε t) +
            herglotzDerivS L (t, xε t, derivWithin xε (Icc 0 tf) t, S ε t) •
              herglotzGradV L (t, xε t, derivWithin xε (Icc 0 tf) t, S ε t)) →
        |(1 / 2 : ℝ) * (bidirectionalActionVar (fun r ↦ S r tf) ε 2 0 -
            bidirectionalActionVar (fun r ↦ S r tf) ε 2 1) -
          (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S)| ≤ C * |ε| ^ 4 ∧
        |S ε tf - S 0 tf - (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S +
          (ε ^ 3 / 6) * paperThirdVar L x y tf S₀ S tf)| ≤ C * |ε| ^ 4 ∧
        |S ε tf - S 0 tf - (-(ε ^ 3 / 12) * paperThirdVar L x y tf S₀ S tf)| ≤ C * |ε| ^ 4 := by
  have hL3 : ContDiff ℝ 3 L := hL.of_le (by norm_num)
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  have hx1 := hx.of_le one_le_two; have hy1 := hy.of_le one_le_two
  obtain ⟨δ, hδ, S, hS0, hS_sol, hS_cd, hS_cont, _, _, _⟩ :=
    exists_contDiffAt_herglotzAction_family (n := (3 : ℕ∞)) hL htf hx1 hy1
      (isPaperHerglotzAction_iff.1 hS₀)
  have hS_cd4 : ∀ t ∈ Icc 0 tf, ContDiff ℝ 4 (fun ε ↦ S ε t) :=
    fun t ht ↦ (hS_cd t ht).of_le (by norm_num)
  have htf_mem : tf ∈ Icc 0 tf := right_mem_Icc.2 htf.le
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hS_sol' : ∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + r • y t) tf s₀ (S r) :=
    fun r hr ↦ isPaperHerglotzAction_iff.2 (hS_sol r hr)
  have hS_diff r (_ : r ∈ Ioo (-δ) δ) t (ht : t ∈ Icc 0 tf) :=
    (hS_cd4 t ht).differentiable (by norm_num) r
  have hS'_diff r (_ : r ∈ Ioo (-δ) δ) t (ht : t ∈ Icc 0 tf) :
      DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ S v t) u) r := by
    simpa only [iteratedDeriv_one] using
      (hS_cd4 t ht).differentiable_iteratedDeriv 1 (by norm_num) r
  have hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ S u p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf) := by simpa only [iteratedDeriv_one] using hS_cont 1 (by norm_num)
  have hS''_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun u ↦ S u p.2) r) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf) := (hS_cont 2 (by norm_num)).congr fun p _ ↦ by
    dsimp only; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hS_jet : HasJet2 tf δ S (fun r τ ↦ deriv (fun u ↦ S u τ) r)
      (fun r τ ↦ iteratedDeriv 2 (fun u ↦ S u τ) r) :=
    ⟨fun r _ τ hτ ↦ ⟨(hS_cd4 τ hτ).differentiable (by norm_num) r |>.hasDerivAt, by
        have hd := ((hS_cd4 τ hτ).differentiable_iteratedDeriv 1 (by norm_num) r).hasDerivAt
        rw [← iteratedDeriv_succ (n := 1)] at hd; simpa only [iteratedDeriv_one] using hd⟩,
      by simpa only [iteratedDeriv_zero] using hS_cont 0 (by norm_num), hS'_cont,
      hS_cont 2 (by norm_num)⟩
  let Ψ : ℝ → ℝ := fun r ↦ paperSecondVar L (fun t ↦ x t + r • y t) (S r) y tf
  obtain ⟨hΨ_cd, hdΨ0⟩ := deriv_paperSecondVar_family_zero hL htf hδ hx hy hS0 hS_jet
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_iteratedDeriv_half (k := 2) (n := 2) hδ le_rfl hΨ_cd
  have hS_param_cd : ContDiffOn ℝ 4 (fun r ↦ S r tf) (Ioo (-δ) δ) :=
    (hS_cd4 tf htf_mem).contDiffOn
  obtain ⟨C₀, _, hsub_exp⟩ := bidirectionalActionVar_sub_expansion hδ hS_param_cd
  obtain ⟨C₁, _, hcubic⟩ := bidirectionalActionVar_stationary_cubic hδ hS_param_cd
  have hgv0 := contDiffOn_gradV_Icc hL2 htf hx hS₀
  have h3_eq : iteratedDeriv 3 (fun r ↦ S r tf) 0 = paperThirdVar L x y tf S₀ S tf :=
    iteratedDeriv_three_paperHerglotzAction_eq_paperThirdVar hL3 htf hδ hx1 hy1 hy0 hS0
      hS_sol' (fun k hk r _ t ht ↦ (hS_cd4 t ht).differentiable_iteratedDeriv k
        (by norm_cast; omega) r) (fun k hk ↦ hS_cont k (by norm_cast; omega)) hgv0 hEL₀ htf_mem
  have hd_S0 : deriv (fun r ↦ S r tf) 0 = 0 :=
    deriv_S_at_eq_zero_of_EL hL2 htf h0_mem hx hy hy0 hytf hS_sol' hS_diff hS'_cont
      (fun t ht ↦ by simpa only [zero_smul, add_zero, hS0] using hEL₀ t ht)
  have h2_0 : iteratedDeriv 2 (fun r ↦ S r tf) 0 = Ψ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, paperSecondVar_eq_deriv_deriv hL2 htf hδ hx1 hy1
      hy0 hS0 hS_sol' hS_diff hS'_diff hS'_cont hS''_cont hgv0 hEL₀]
    simp only [Ψ, zero_smul, add_zero, hS0]
  let C₂ : ℝ := M₂ / 8
  refine ⟨δ, hδ, S, max C₂ (max (C₀ + C₁ + C₂) C₁), le_trans (by positivity) (le_max_left _ _),
    hS0, hS_sol', hS_cd4, fun ε hε hEL1 ↦ ?_⟩
  have hε_half : ε ∈ Icc (-δ / 2) (δ / 2) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hε_oo : ε ∈ Ioo (-δ) δ := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hgvε := contDiffOn_gradV_Icc hL2 htf (hx.add (hy.const_smul ε)) (hS_sol' ε hε_oo)
  have hd_Sε :=
    deriv_S_at_eq_zero_of_EL hL2 htf hε_oo hx hy hy0 hytf hS_sol' hS_diff hS'_cont hEL1
  have h2_ε : iteratedDeriv 2 (fun r ↦ S r tf) ε = Ψ ε := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, paperSecondVar_eq_deriv_deriv_at hL2 htf hε_oo hx1
      hy1 hy0 hS_sol' hS_diff hS'_diff hS'_cont hS''_cont hgvε hEL1]
  have hΨ_rem := taylor_rem_half (n := 1) hδ hΨ_cd hM₂ hε_half
  rw [taylorWithinEval_one_univ_eq, show (Nat.factorial (1 + 1) : ℝ) = 2 by norm_num, sub_zero]
    at hΨ_rem
  have hbnd1 : |(1 / 2 : ℝ) * (bidirectionalActionVar (fun r ↦ S r tf) ε 2 0 -
      bidirectionalActionVar (fun r ↦ S r tf) ε 2 1) -
      (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S)| ≤ C₂ * |ε| ^ 4 := by
    rw [show (1 / 2 : ℝ) * (bidirectionalActionVar (fun r ↦ S r tf) ε 2 0 -
        bidirectionalActionVar (fun r ↦ S r tf) ε 2 1) -
        (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S) =
        -(ε ^ 2 / 4) * (Ψ ε - (Ψ 0 + deriv Ψ 0 * ε)) by
      simp only [bidirectionalActionVar_m0, bidirectionalActionVar_m1, Nat.factorial_two]
      rw [h2_0, h2_ε, hdΨ0]; norm_num; ring,
      abs_mul, abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left hΨ_rem (by positivity)).trans_eq (by dsimp [C₂]; ring)
  have hsub_ε := hsub_exp ε hε_half hd_S0 hd_Sε
  obtain ⟨hcub_tot, _, _, hcub_3⟩ := hcubic ε hε_half hd_S0 hd_Sε
  rw [h3_eq] at hcub_tot hcub_3
  have hbnd2 : |S ε tf - S 0 tf - (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S +
      (ε ^ 3 / 6) * paperThirdVar L x y tf S₀ S tf)| ≤ (C₀ + C₁ + C₂) * |ε| ^ 4 := by
    let D2 := bidirectionalActionVar (fun r ↦ S r tf) ε 2 0 -
      bidirectionalActionVar (fun r ↦ S r tf) ε 2 1
    let D3 := bidirectionalActionVar (fun r ↦ S r tf) ε 3 0 -
      bidirectionalActionVar (fun r ↦ S r tf) ε 3 1
    have htri := abs_add3_le (S ε tf - S 0 tf - ((1 / 2 : ℝ) * D2 + (1 / 2 : ℝ) * D3))
      ((1 / 2 : ℝ) * D2 - (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S))
      ((1 / 2 : ℝ) * D3 - ((ε ^ 3 / 6) * paperThirdVar L x y tf S₀ S tf))
    rw [show (S ε tf - S 0 tf - ((1 / 2 : ℝ) * D2 + (1 / 2 : ℝ) * D3)) +
        ((1 / 2 : ℝ) * D2 - (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S)) +
        ((1 / 2 : ℝ) * D3 - ((ε ^ 3 / 6) * paperThirdVar L x y tf S₀ S tf)) =
        S ε tf - S 0 tf - (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S +
          (ε ^ 3 / 6) * paperThirdVar L x y tf S₀ S tf) by ring] at htri
    linarith [hsub_ε, hbnd1, hcub_3]
  have hp4 := pow_nonneg (abs_nonneg ε) 4
  exact ⟨hbnd1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp4),
    hbnd2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hp4),
    hcub_tot.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hp4)⟩

/-- Repaired `O(ε⁴)` asymptotic for `(1/2)(δ²S₀ - δ²S₁)` using the total parameter derivatives
`paperOmegaDeriv` and `paperBDeriv` (`\label{eq:delta^2S_diff}`, lines 416–420). -/
theorem paperSecondVar_diff_eq_full {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 4 L) {x y : ℝ → E}
    {tf s₀ : ℝ} {S₀ : ℝ → ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 2 y (Icc 0 tf)) (hy0 : y 0 = 0) (hytf : y tf = 0)
    (hS₀ : IsPaperHerglotzAction L x tf s₀ S₀)
    (hEL₀ : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, ∃ C ≥ 0,
      S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε)) ∧
      (∀ t ∈ Icc 0 tf, ContDiff ℝ 4 (fun ε ↦ S ε t)) ∧
      ∀ ε ∈ Icc (-δ / 4) (δ / 4),
        (∀ t ∈ Icc 0 tf,
          let xε := fun τ ↦ x τ + ε • y τ
          derivWithin (fun τ ↦ herglotzGradV L (τ, xε τ, derivWithin xε (Icc 0 tf) τ, S ε τ))
            (Icc 0 tf) t =
          herglotzGradQ L (t, xε t, derivWithin xε (Icc 0 tf) t, S ε t) +
            herglotzDerivS L (t, xε t, derivWithin xε (Icc 0 tf) t, S ε t) •
              herglotzGradV L (t, xε t, derivWithin xε (Icc 0 tf) t, S ε t)) →
        |(1 / 2 : ℝ) * (bidirectionalActionVar (fun r ↦ S r tf) ε 2 0 -
            bidirectionalActionVar (fun r ↦ S r tf) ε 2 1) -
          (-(ε ^ 3 / 4) * paperFullSecondVarDiffLead L x y tf S₀ S)| ≤ C * |ε| ^ 4 :=
  let ⟨δ, hδ, S, C, hC, hS0, hS_sol, hS_cd, hmain⟩ :=
    paperActionDiff_eq_full hL htf hx hy hy0 hytf hS₀ hEL₀
  ⟨δ, hδ, S, C, hC, hS0, hS_sol, hS_cd, fun ε hε hEL1 ↦ (hmain ε hε hEL1).1⟩

end RepairedJetDiff

end Papers.arxiv_2205_10318

end
