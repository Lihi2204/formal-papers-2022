module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v1), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07085.BenchmarkThresholds
public import Papers.arxiv_2211_07085.CouplingBenchmarks
public import Papers.arxiv_2211_07085.StabilityThreshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_07085.BenchmarkCerts

/-!
# Shokrollahi–Storn Benchmark Threshold Separation (`arXiv:2211.07085v1`)

Rigorous decoding-threshold upper bound on the independent Shokrollahi–Storn (2000) LDPC ensemble,
lower bound on the marginal-matched correlated benchmark ensemble via `ssCorStep_chain` and linear
tail contraction, and strict threshold separation theorem for `arXiv:2211.07085v1`, proved under
standard Lean axioms.

## Main declarations

- `threshold_shokrollahiStornIndependent_le`:
  `threshold shokrollahiStornIndependent ≤ 49556 / 100000`.
- `le_threshold_shokrollahiStornCorrelated`:
  `49558 / 100000 ≤ threshold shokrollahiStornCorrelated`.
- `threshold_shokrollahiStornIndependent_lt_correlated`:
  `threshold shokrollahiStornIndependent < threshold shokrollahiStornCorrelated`.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v1`):
- Section I (`lines 523–524`), Section IV-B (`\label{sec:generalnum}`, lines 1392–1460), and
  Appendix D.1 (`\label{eq:ss0000app}`–`\label{eq:impr1111a}`, lines 1877–1957).
  The formalization uses the exact §IV-B 4-decimal marginals summing to `1` rather than the
  rounded 5-decimal values in Appendix D Eq. `ss0011` whose sum is `0.99997`.
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators
open Filter Finset

private lemma sum_ss_varDegs (f : ℕ → ℝ) :
    ∑ x ∈ ({2, 3, 7, 30} : Finset ℕ), f x = f 2 + f 3 + f 7 + f 30 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

/-- Upper bound `threshold shokrollahiStornIndependent ≤ 49556 / 100000`
(Section IV-B / Appendix D.1). -/
theorem threshold_shokrollahiStornIndependent_le :
    threshold shokrollahiStornIndependent ≤ 49556 / 100000 := by
  have hvm : ∀ x ∈ shokrollahiStornIndependent.varDegs,
      0 < shokrollahiStornIndependent.varEdgeMarginal x := fun x hx ↦ by
    rw [shokrollahiStornIndependent_varDegs] at hx
    rw [shokrollahiStornIndependent_varEdgeMarginal]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  have hcm : ∀ y ∈ shokrollahiStornIndependent.checkDegs,
      0 < shokrollahiStornIndependent.checkEdgeMarginal y := fun y hy ↦ by
    rw [shokrollahiStornIndependent_checkDegs] at hy
    rw [shokrollahiStornIndependent_checkEdgeMarginal]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  refine threshold_le_of_indep_inv shokrollahiStornIndependent (δ := 49556 / 100000)
    (v₀ := 733 / 2000) (u₀ := 136 / 141) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    shokrollahiStornIndependent_jointProb_eq_mul hvm hcm ?_ ?_
  · rw [shokrollahiStornIndependent_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9)]
    simp only [shokrollahiStornIndependent_checkEdgeMarginal]; norm_num
  · rw [shokrollahiStornIndependent_varDegs, sum_ss_varDegs]
    simp only [shokrollahiStornIndependent_varEdgeMarginal]; norm_num

private lemma ssCor_varDegs : shokrollahiStornCorrelated.varDegs = {2, 3, 7, 30} := by
  simp [shokrollahiStornCorrelated_def]

private lemma ssCor_checkDegs : shokrollahiStornCorrelated.checkDegs = {8, 9} := by
  simp [shokrollahiStornCorrelated_def]

private lemma ssCor_condCheck (x y : ℕ) :
    (x = 2 → y = 8 → shokrollahiStornCorrelated.condCheckGivenVar x y = 1534 / 2633) ∧
    (x = 2 → y = 9 → shokrollahiStornCorrelated.condCheckGivenVar x y = 1099 / 2633) ∧
    (x = 3 → y = 8 → shokrollahiStornCorrelated.condCheckGivenVar x y = 1789 / 1802) ∧
    (x = 3 → y = 9 → shokrollahiStornCorrelated.condCheckGivenVar x y = 13 / 1802) ∧
    (x = 7 → y = 8 → shokrollahiStornCorrelated.condCheckGivenVar x y = 1035 / 2700) ∧
    (x = 7 → y = 9 → shokrollahiStornCorrelated.condCheckGivenVar x y = 1665 / 2700) ∧
    (x = 30 → y = 8 → shokrollahiStornCorrelated.condCheckGivenVar x y = 1983 / 2865) ∧
    (x = 30 → y = 9 → shokrollahiStornCorrelated.condCheckGivenVar x y = 882 / 2865) := by
  have hinv := shokrollahiStorn_preserves_invariants
  have hv2 : shokrollahiStornCorrelated.varEdgeMarginal 2 = 2633 / 10000 := by
    rw [hinv.1, shokrollahiStornIndependent_varEdgeMarginal]; norm_num
  have hv3 : shokrollahiStornCorrelated.varEdgeMarginal 3 = 1802 / 10000 := by
    rw [hinv.1, shokrollahiStornIndependent_varEdgeMarginal]; norm_num
  have hv7 : shokrollahiStornCorrelated.varEdgeMarginal 7 = 2700 / 10000 := by
    rw [hinv.1, shokrollahiStornIndependent_varEdgeMarginal]; norm_num
  have hv30 : shokrollahiStornCorrelated.varEdgeMarginal 30 = 2865 / 10000 := by
    rw [hinv.1, shokrollahiStornIndependent_varEdgeMarginal]; norm_num
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_,
    fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩ <;>
    subst hx <;> subst hy <;>
    rw [BivariateEdgeEnsemble.condCheckGivenVar_apply, shokrollahiStornCorrelated_jointProb,
      fourByTwoJointProb_apply]
  · rw [ite_eq_left ⟨rfl, rfl⟩, hv2]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv2]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv3]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, hv3]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv7]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv7]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, hv30]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv30]; norm_num

private lemma ssCor_condVar (x y : ℕ) :
    (x = 2 → y = 8 → shokrollahiStornCorrelated.condVarGivenCheck x y = 1534 / 6341) ∧
    (x = 2 → y = 9 → shokrollahiStornCorrelated.condVarGivenCheck x y = 1099 / 3659) ∧
    (x = 3 → y = 8 → shokrollahiStornCorrelated.condVarGivenCheck x y = 1789 / 6341) ∧
    (x = 3 → y = 9 → shokrollahiStornCorrelated.condVarGivenCheck x y = 13 / 3659) ∧
    (x = 7 → y = 8 → shokrollahiStornCorrelated.condVarGivenCheck x y = 1035 / 6341) ∧
    (x = 7 → y = 9 → shokrollahiStornCorrelated.condVarGivenCheck x y = 1665 / 3659) ∧
    (x = 30 → y = 8 → shokrollahiStornCorrelated.condVarGivenCheck x y = 1983 / 6341) ∧
    (x = 30 → y = 9 → shokrollahiStornCorrelated.condVarGivenCheck x y = 882 / 3659) := by
  have hinv := shokrollahiStorn_preserves_invariants
  have hc8 : shokrollahiStornCorrelated.checkEdgeMarginal 8 = 6341 / 10000 := by
    rw [hinv.2.1, shokrollahiStornIndependent_checkEdgeMarginal]; norm_num
  have hc9 : shokrollahiStornCorrelated.checkEdgeMarginal 9 = 3659 / 10000 := by
    rw [hinv.2.1, shokrollahiStornIndependent_checkEdgeMarginal]; norm_num
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_,
    fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩ <;>
    subst hx <;> subst hy <;>
    rw [BivariateEdgeEnsemble.condVarGivenCheck_apply, shokrollahiStornCorrelated_jointProb,
      fourByTwoJointProb_apply]
  · rw [ite_eq_left ⟨rfl, rfl⟩, hc8]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc9]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc8]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, hc9]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc8]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc9]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, hc8]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc9]; norm_num

private lemma ssCor_step_sound (u v da db : ℕ)
    (h1 : (ssCorStep u v).1 ≤ u - da) (h2 : (ssCorStep u v).2 ≤ v - db)
    (_ : da ≤ u) (_ : db ≤ v)
    (hP : ∃ i : ℕ, vBar shokrollahiStornCorrelated (49558 / 100000) i 8 ≤ (u : ℝ) / 100000 ∧
      vBar shokrollahiStornCorrelated (49558 / 100000) i 9 ≤ (v : ℝ) / 100000 ∧
      u ≤ 100000 ∧ v ≤ 100000) :
    ∃ i : ℕ,
      vBar shokrollahiStornCorrelated (49558 / 100000) i 8 ≤ ((u - da : ℕ) : ℝ) / 100000 ∧
      vBar shokrollahiStornCorrelated (49558 / 100000) i 9 ≤ ((v - db : ℕ) : ℝ) / 100000 ∧
      u - da ≤ 100000 ∧ v - db ≤ 100000 := by
  obtain ⟨i, hi8, hi9, hu10, hv10⟩ := hP
  have hδ0 : (0 : ℝ) ≤ 49558 / 100000 := by norm_num
  have hδ1 : (49558 / 100000 : ℝ) ≤ 1 := by norm_num
  have hβ8_le : beta shokrollahiStornCorrelated (49558 / 100000) (i + 1) 8 ≤
      ((100000000 - powLowerInt ((100000 - u) * 1000) 7 100000000 : ℕ) : ℝ) / 100000000 := by
    rw [beta_succ_eq_vBar]; exact one_sub_powLower_bound 7 hi8 hu10
  have hβ9_le : beta shokrollahiStornCorrelated (49558 / 100000) (i + 1) 9 ≤
      ((100000000 - powLowerInt ((100000 - v) * 1000) 8 100000000 : ℕ) : ℝ) / 100000000 := by
    rw [beta_succ_eq_vBar]; exact one_sub_powLower_bound 8 hi9 hv10
  set B8 := 100000000 - powLowerInt ((100000 - u) * 1000) 7 100000000
  set B9 := 100000000 - powLowerInt ((100000 - v) * 1000) 8 100000000
  set u0 := ceilDiv (1534 * B8 + 1099 * B9) 2633
  set u1 := ceilDiv (1789 * B8 + 13 * B9) 1802
  set u2 := ceilDiv (1035 * B8 + 1665 * B9) 2700
  set u3 := ceilDiv (1983 * B8 + 882 * B9) 2865
  set q1 := powUpperInt u1 2 100000000
  set q2 := powUpperInt u2 6 100000000
  set q3 := powUpperInt u3 29 100000000
  have hu_nn : ∀ x : ℕ, 0 ≤ ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
      beta shokrollahiStornCorrelated (49558 / 100000) (i + 1) y *
        shokrollahiStornCorrelated.condCheckGivenVar x y := fun x ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (beta_nonneg _ hδ0 hδ1 (i + 1) y)
      (shokrollahiStornCorrelated.condCheckGivenVar_nonneg x y)
  have hu2_le : ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
      beta shokrollahiStornCorrelated (49558 / 100000) (i + 1) y *
        shokrollahiStornCorrelated.condCheckGivenVar 2 y ≤ (u0 : ℝ) / 100000000 := by
    rw [ssCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      (ssCor_condCheck 2 8).1 rfl rfl, (ssCor_condCheck 2 9).2.1 rfl rfl]
    exact linear_conv_ceilDiv (by decide) (by push_cast; nlinarith)
  have hu3_le : ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
      beta shokrollahiStornCorrelated (49558 / 100000) (i + 1) y *
        shokrollahiStornCorrelated.condCheckGivenVar 3 y ≤ (u1 : ℝ) / 100000000 := by
    rw [ssCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      (ssCor_condCheck 3 8).2.2.1 rfl rfl, (ssCor_condCheck 3 9).2.2.2.1 rfl rfl]
    exact linear_conv_ceilDiv (by decide) (by push_cast; nlinarith)
  have hu7_le : ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
      beta shokrollahiStornCorrelated (49558 / 100000) (i + 1) y *
        shokrollahiStornCorrelated.condCheckGivenVar 7 y ≤ (u2 : ℝ) / 100000000 := by
    rw [ssCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      (ssCor_condCheck 7 8).2.2.2.2.1 rfl rfl, (ssCor_condCheck 7 9).2.2.2.2.2.1 rfl rfl]
    exact linear_conv_ceilDiv (by decide) (by push_cast; nlinarith)
  have hu30_le : ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
      beta shokrollahiStornCorrelated (49558 / 100000) (i + 1) y *
        shokrollahiStornCorrelated.condCheckGivenVar 30 y ≤ (u3 : ℝ) / 100000000 := by
    rw [ssCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      (ssCor_condCheck 30 8).2.2.2.2.2.2.1 rfl rfl,
      (ssCor_condCheck 30 9).2.2.2.2.2.2.2 rfl rfl]
    exact linear_conv_ceilDiv (by decide) (by push_cast; nlinarith)
  have ha2_le : alpha shokrollahiStornCorrelated (49558 / 100000) (i + 1) 2 ≤
      (49558 / 100000 : ℝ) * ((u0 : ℝ) / 100000000) := by
    rw [alpha_succ, show (2 - 1 : ℕ) = 1 by decide, pow_one]
    exact mul_le_mul_of_nonneg_left hu2_le hδ0
  have ha3_le : alpha shokrollahiStornCorrelated (49558 / 100000) (i + 1) 3 ≤
      (49558 / 100000 : ℝ) * ((q1 : ℝ) / 100000000) := by
    rw [alpha_succ, show (3 - 1 : ℕ) = 2 by decide]
    exact mul_le_mul_of_nonneg_left (real_pow_le_powUpperInt (by decide) _ (hu_nn 3) hu3_le 2) hδ0
  have ha7_le : alpha shokrollahiStornCorrelated (49558 / 100000) (i + 1) 7 ≤
      (49558 / 100000 : ℝ) * ((q2 : ℝ) / 100000000) := by
    rw [alpha_succ, show (7 - 1 : ℕ) = 6 by decide]
    exact mul_le_mul_of_nonneg_left (real_pow_le_powUpperInt (by decide) _ (hu_nn 7) hu7_le 6) hδ0
  have ha30_le : alpha shokrollahiStornCorrelated (49558 / 100000) (i + 1) 30 ≤
      (49558 / 100000 : ℝ) * ((q3 : ℝ) / 100000000) := by
    rw [alpha_succ, show (30 - 1 : ℕ) = 29 by decide]
    exact mul_le_mul_of_nonneg_left
      (real_pow_le_powUpperInt (by decide) _ (hu_nn 30) hu30_le 29) hδ0
  rw [ssCorStep_def] at h1 h2
  dsimp only at h1 h2
  refine ⟨i + 1, ?_, ?_, by omega, by omega⟩
  · have hv8 : vBar shokrollahiStornCorrelated (49558 / 100000) (i + 1) 8 ≤
        (49558 : ℝ) / 100000 * (((1534 * u0 + 1789 * q1 + 1035 * q2 + 1983 * q3 : ℕ) : ℝ) /
          ((6341 : ℝ) * 100000000)) := by
      rw [vBar_apply, ssCor_varDegs, sum_ss_varDegs, (ssCor_condVar 2 8).1 rfl rfl,
        (ssCor_condVar 3 8).2.2.1 rfl rfl, (ssCor_condVar 7 8).2.2.2.2.1 rfl rfl,
        (ssCor_condVar 30 8).2.2.2.2.2.2.1 rfl rfl]
      push_cast; nlinarith
    exact vBar_ceil_step_le (by decide) (by decide) (by decide) h1 rfl hv8
  · have hv9 : vBar shokrollahiStornCorrelated (49558 / 100000) (i + 1) 9 ≤
        (49558 : ℝ) / 100000 * (((1099 * u0 + 13 * q1 + 1665 * q2 + 882 * q3 : ℕ) : ℝ) /
          ((3659 : ℝ) * 100000000)) := by
      rw [vBar_apply, ssCor_varDegs, sum_ss_varDegs, (ssCor_condVar 2 9).2.1 rfl rfl,
        (ssCor_condVar 3 9).2.2.2.1 rfl rfl, (ssCor_condVar 7 9).2.2.2.2.2.1 rfl rfl,
        (ssCor_condVar 30 9).2.2.2.2.2.2.2 rfl rfl]
      push_cast; nlinarith
    exact vBar_ceil_step_le (by decide) (by decide) (by decide) h2 rfl hv9

/-- Lower bound `49558 / 100000 ≤ threshold shokrollahiStornCorrelated`
(Section IV-B / Appendix D.1). -/
theorem le_threshold_shokrollahiStornCorrelated :
    49558 / 100000 ≤ threshold shokrollahiStornCorrelated := by
  have hδ0 : (0 : ℝ) ≤ 49558 / 100000 := by norm_num
  have hδ1 : (49558 / 100000 : ℝ) ≤ 1 := by norm_num
  have h0 : ∃ i : ℕ, vBar shokrollahiStornCorrelated (49558 / 100000) i 8 ≤ (49558 : ℝ) / 100000 ∧
      vBar shokrollahiStornCorrelated (49558 / 100000) i 9 ≤ (49558 : ℝ) / 100000 ∧
      49558 ≤ 100000 ∧ 49558 ≤ 100000 := by
    refine ⟨0, ?_, ?_, by decide, by decide⟩
    · rw [vBar_zero shokrollahiStornCorrelated _ (by
        rw [shokrollahiStorn_preserves_invariants.2.1,
          shokrollahiStornIndependent_checkEdgeMarginal]
        norm_num)]
    · rw [vBar_zero shokrollahiStornCorrelated _ (by
        rw [shokrollahiStorn_preserves_invariants.2.1,
          shokrollahiStornIndependent_checkEdgeMarginal]
        norm_num)]
  obtain ⟨i₀, hi8, hi9, -, -⟩ := ssCorStep_chain
    (fun u v ↦ ∃ i : ℕ, vBar shokrollahiStornCorrelated (49558 / 100000) i 8 ≤ (u : ℝ) / 100000 ∧
      vBar shokrollahiStornCorrelated (49558 / 100000) i 9 ≤ (v : ℝ) / 100000 ∧
      u ≤ 100000 ∧ v ≤ 100000)
    ssCor_step_sound h0
  let f : ℕ → ℝ := fun k ↦ vBar shokrollahiStornCorrelated (49558 / 100000) (i₀ + k) 8
  let g : ℕ → ℝ := fun k ↦ vBar shokrollahiStornCorrelated (49558 / 100000) (i₀ + k) 9
  have htail := linear_tail_bound (w₀ := 11) (w₁ := 9) (by norm_num) (by norm_num)
    (c := 999 / 1000) (by norm_num) (by norm_num) (W₀ := 1 / 60) (by norm_num)
    (fun k ↦ vBar_nonneg shokrollahiStornCorrelated hδ0 hδ1 (i₀ + k) 8)
    (fun k ↦ vBar_nonneg shokrollahiStornCorrelated hδ0 hδ1 (i₀ + k) 9)
    (by dsimp [f, g]; linarith) (fun j hj ↦ by
      have hj' : 11 * f j + 9 * g j ≤ 1 / 60 := by dsimp [f, g] at hj ⊢; linarith
      have hj8_nn : 0 ≤ f j := vBar_nonneg shokrollahiStornCorrelated hδ0 hδ1 (i₀ + j) 8
      have hj9_nn : 0 ≤ g j := vBar_nonneg shokrollahiStornCorrelated hδ0 hδ1 (i₀ + j) 9
      have hW_nn : 0 ≤ 11 * f j + 9 * g j := by linarith
      have hβ8 : beta shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 8 ≤ 7 * f j := by
        simpa [f] using beta_succ_le_deg_mul_vBar shokrollahiStornCorrelated hδ0 hδ1
          (i₀ + j) (y := 8)
      have hβ9 : beta shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 9 ≤ 8 * g j := by
        simpa [g] using beta_succ_le_deg_mul_vBar shokrollahiStornCorrelated hδ0 hδ1
          (i₀ + j) (y := 9)
      have hu_nn : ∀ x : ℕ, 0 ≤ ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
          beta shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) y *
            shokrollahiStornCorrelated.condCheckGivenVar x y := fun x ↦
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (beta_nonneg _ hδ0 hδ1 _ y)
          (shokrollahiStornCorrelated.condCheckGivenVar_nonneg x y)
      have hu2_le : ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
          beta shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) y *
            shokrollahiStornCorrelated.condCheckGivenVar 2 y ≤
          (977 / 2633 : ℝ) * (11 * f j + 9 * g j) := by
        rw [ssCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
          (ssCor_condCheck 2 8).1 rfl rfl, (ssCor_condCheck 2 9).2.1 rfl rfl]
        linarith
      have hu3_le : ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
          beta shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) y *
            shokrollahiStornCorrelated.condCheckGivenVar 3 y ≤
          (7 / 11 : ℝ) * (11 * f j + 9 * g j) := by
        rw [ssCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
          (ssCor_condCheck 3 8).2.2.1 rfl rfl, (ssCor_condCheck 3 9).2.2.2.1 rfl rfl]
        linarith
      have hu7_le : ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
          beta shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) y *
            shokrollahiStornCorrelated.condCheckGivenVar 7 y ≤
          (8 / 9 : ℝ) * (11 * f j + 9 * g j) := by
        rw [ssCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
          (ssCor_condCheck 7 8).2.2.2.2.1 rfl rfl, (ssCor_condCheck 7 9).2.2.2.2.2.1 rfl rfl]
        linarith
      have hu30_le : ∑ y ∈ shokrollahiStornCorrelated.checkDegs,
          beta shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) y *
            shokrollahiStornCorrelated.condCheckGivenVar 30 y ≤
          (8 / 9 : ℝ) * (11 * f j + 9 * g j) := by
        rw [ssCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
          (ssCor_condCheck 30 8).2.2.2.2.2.2.1 rfl rfl,
          (ssCor_condCheck 30 9).2.2.2.2.2.2.2 rfl rfl]
        linarith
      have ha2 : alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 2 ≤
          (48418166 / 263300000 : ℝ) * (11 * f j + 9 * g j) := by
        rw [alpha_succ, show (2 - 1 : ℕ) = 1 by decide, pow_one]
        nlinarith [mul_le_mul_of_nonneg_left hu2_le hδ0]
      have ha3 : alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 3 ≤
          (2428342 / 726000000 : ℝ) * (11 * f j + 9 * g j) := by
        rw [alpha_succ, show (3 - 1 : ℕ) = 2 by decide]
        have hp := pow_le_pow_left₀ (hu_nn 3) hu3_le 2
        nlinarith [pow_two ((7 / 11 : ℝ) * (11 * f j + 9 * g j))]
      have ha7 : alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 7 ≤
          (1585856 / 16402500000 : ℝ) * (11 * f j + 9 * g j) := by
        rw [alpha_succ, show (7 - 1 : ℕ) = 6 by decide]
        have h6 : ((8 / 9 : ℝ) * (11 * f j + 9 * g j)) ^ 6 ≤
            ((8 / 9 : ℝ) * (11 * f j + 9 * g j)) ^ 3 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) (by decide)
        have hp := (pow_le_pow_left₀ (hu_nn 7) hu7_le 6).trans h6
        nlinarith [pow_two ((8 / 9 : ℝ) * (11 * f j + 9 * g j)),
          pow_three ((8 / 9 : ℝ) * (11 * f j + 9 * g j))]
      have ha30 : alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 30 ≤
          (1585856 / 16402500000 : ℝ) * (11 * f j + 9 * g j) := by
        rw [alpha_succ, show (30 - 1 : ℕ) = 29 by decide]
        have h29 : ((8 / 9 : ℝ) * (11 * f j + 9 * g j)) ^ 29 ≤
            ((8 / 9 : ℝ) * (11 * f j + 9 * g j)) ^ 3 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) (by decide)
        have hp := (pow_le_pow_left₀ (hu_nn 30) hu30_le 29).trans h29
        nlinarith [pow_two ((8 / 9 : ℝ) * (11 * f j + 9 * g j)),
          pow_three ((8 / 9 : ℝ) * (11 * f j + 9 * g j))]
      have hv8' : f (j + 1) = ∑ x ∈ ({2, 3, 7, 30} : Finset ℕ),
          alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) x *
            shokrollahiStornCorrelated.condVarGivenCheck x 8 := by
        dsimp only [f]; rw [← Nat.add_assoc, vBar_apply, ssCor_varDegs]
      have hv9' : g (j + 1) = ∑ x ∈ ({2, 3, 7, 30} : Finset ℕ),
          alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) x *
            shokrollahiStornCorrelated.condVarGivenCheck x 9 := by
        dsimp only [g]; rw [← Nat.add_assoc, vBar_apply, ssCor_varDegs]
      rw [sum_ss_varDegs, (ssCor_condVar 2 8).1 rfl rfl, (ssCor_condVar 3 8).2.2.1 rfl rfl,
        (ssCor_condVar 7 8).2.2.2.2.1 rfl rfl,
        (ssCor_condVar 30 8).2.2.2.2.2.2.1 rfl rfl] at hv8'
      rw [sum_ss_varDegs, (ssCor_condVar 2 9).2.1 rfl rfl, (ssCor_condVar 3 9).2.2.2.1 rfl rfl,
        (ssCor_condVar 7 9).2.2.2.2.2.1 rfl rfl,
        (ssCor_condVar 30 9).2.2.2.2.2.2.2 rfl rfl] at hv9'
      have hv_sum : 11 * f (j + 1) + 9 * g (j + 1) =
          alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 2 *
            (11 * (1534 / 6341) + 9 * (1099 / 3659)) +
          alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 3 *
            (11 * (1789 / 6341) + 9 * (13 / 3659)) +
          alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 7 *
            (11 * (1035 / 6341) + 9 * (1665 / 3659)) +
          alpha shokrollahiStornCorrelated (49558 / 100000) (i₀ + j + 1) 30 *
            (11 * (1983 / 6341) + 9 * (882 / 3659)) := by
        rw [hv8', hv9']; ring
      have h1 := mul_le_mul_of_nonneg_right ha2
        (by norm_num : (0 : ℝ) ≤ 11 * (1534 / 6341) + 9 * (1099 / 3659))
      have h2 := mul_le_mul_of_nonneg_right ha3
        (by norm_num : (0 : ℝ) ≤ 11 * (1789 / 6341) + 9 * (13 / 3659))
      have h3 := mul_le_mul_of_nonneg_right ha7
        (by norm_num : (0 : ℝ) ≤ 11 * (1035 / 6341) + 9 * (1665 / 3659))
      have h4 := mul_le_mul_of_nonneg_right ha30
        (by norm_num : (0 : ℝ) ≤ 11 * (1983 / 6341) + 9 * (882 / 3659))
      have hW : 11 * f (j + 1) + 9 * g (j + 1) ≤ 999 / 1000 * (11 * f j + 9 * g j) := by
        calc 11 * f (j + 1) + 9 * g (j + 1)
            ≤ (48418166 / 263300000 : ℝ) * (11 * f j + 9 * g j) *
                (11 * (1534 / 6341) + 9 * (1099 / 3659)) +
              (2428342 / 726000000 : ℝ) * (11 * f j + 9 * g j) *
                (11 * (1789 / 6341) + 9 * (13 / 3659)) +
              (1585856 / 16402500000 : ℝ) * (11 * f j + 9 * g j) *
                (11 * (1035 / 6341) + 9 * (1665 / 3659)) +
              (1585856 / 16402500000 : ℝ) * (11 * f j + 9 * g j) *
                (11 * (1983 / 6341) + 9 * (882 / 3659)) := by
                linarith only [hv_sum, h1, h2, h3, h4]
          _ ≤ 999 / 1000 * (11 * f j + 9 * g j) := by ring_nf; linarith only [hW_nn]
      dsimp only [f, g] at hW ⊢
      exact hW)
  refine le_threshold_of_tendsto_alpha_zero shokrollahiStornCorrelated hδ0 hδ1 ?_
  refine tendsto_alpha_zero_of_vBar_tendsto shokrollahiStornCorrelated ?_ hδ0 hδ1 fun y hy ↦ ?_
  · rw [BivariateEdgeEnsemble.le_minVarDeg_iff, ssCor_varDegs]; decide
  · rw [ssCor_checkDegs] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat i₀).mp
        (by simpa [Nat.add_comm] using htail.1)
    · simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat i₀).mp
        (by simpa [Nat.add_comm] using htail.2)

/-- Strict decoding-threshold improvement on the Shokrollahi–Storn (2000) benchmark:
`threshold shokrollahiStornIndependent < threshold shokrollahiStornCorrelated`. -/
theorem threshold_shokrollahiStornIndependent_lt_correlated :
    threshold shokrollahiStornIndependent < threshold shokrollahiStornCorrelated :=
  (threshold_shokrollahiStornIndependent_le.trans_lt
    (by norm_num : (49556 / 100000 : ℝ) < 49558 / 100000)).trans_le
    le_threshold_shokrollahiStornCorrelated

end Papers.arxiv_2211_07085

end
