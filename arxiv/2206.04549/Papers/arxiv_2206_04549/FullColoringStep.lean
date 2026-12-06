module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.PartialColoring
public import Papers.arxiv_2206_04549.SparseColoring

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Full-Coloring Phase Step, Countable Support, and Shrinkage (`thm:full-coloring`)

This module develops the iterative phase machinery for Theorem 2.1 (`thm:full-coloring`) of
`arXiv:2206.04549v1` under standard Lean axioms:

1. **Parameters and cutoff (`fcCpc`, `fcThreshold`, `fcMaxPhases`, `fcBoostTrials`)**: extracts
   the partial-coloring constant $C_{\mathrm{pc}} \ge 200$ from `partialColoring_spec`, sets the
   dimension threshold $N_{\mathrm{fc}} = \max(N_{\mathrm{pc}}, 80^8)$, and proves the phase-count
   and trial-count tail bounds.
2. **Countable-support monad & trial boosting (`HasCountableSupport`, `boostTrial`,
   `boostTrialAlg`)**: proves that countable support is preserved under `partialColoring`,
   `boostTrial`, and `Measure.bind` so every kernel in the phase loop is `AEMeasurable`, and
   attaches verified worst-case operation budgets via `MeasRandAlg`.
3. **Phase shrinkage & discrepancy series (`updatePartialColoring`, `fcPhaseBound`,
   `sum_fcPhaseBound_le`, `fullColoringStep`, `fullColoringLoop`, `fullColoringRound`,
   `fullColoringStepAlg`, `fullColoringLoopAlg`, `fullColoringRoundAlg`)**: picks
   $\sigma_\ell \in \{\pm 1\}$ maximizing newly fixed coordinates, shrinks unfixed coordinates by
   $1 - (2 C_{\mathrm{pc}})^{-1}$, sums the geometric discrepancy error, and links the executed
   operation counts.

## Main declarations

- `Papers.arxiv_2206_04549.fcCpc`, `Papers.arxiv_2206_04549.fcShrink`,
  `Papers.arxiv_2206_04549.fcThreshold`: extracted parameters and threshold.
- `Papers.arxiv_2206_04549.HasCountableSupport`, `Papers.arxiv_2206_04549.boostTrial`,
  `Papers.arxiv_2206_04549.boostTrialAlg`: countable-support kernel framework and probability
  booster.
- `Papers.arxiv_2206_04549.unfixedCoords`, `Papers.arxiv_2206_04549.updatePartialColoring`,
  `Papers.arxiv_2206_04549.fcPhaseBound`: phase shrinkage and discrepancy bounds.
- `Papers.arxiv_2206_04549.fullColoringStep`, `Papers.arxiv_2206_04549.fullColoringLoop`,
  `Papers.arxiv_2206_04549.fullColoringRound`,
  `Papers.arxiv_2206_04549.fullColoringStepAlg`,
  `Papers.arxiv_2206_04549.fullColoringLoopAlg`,
  `Papers.arxiv_2206_04549.fullColoringRoundAlg`: iterative loop, rounding kernels, and
  verified `MeasRandAlg` operation budgets.

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`), Appendix A:
Proof of Theorem 2.1 (`thm:full-coloring`, lines 745--772).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Extracted Partial Coloring Parameters and Cutoff -/

section FullParameters

private lemma exists_fcCpc :
    ∃ C_pc : ℝ, 200 ≤ C_pc ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ),
        Λ.IsDiag → maxEntryNorm Λ ≤ 1 → maxEntryNorm A ≤ 1 →
        (1 / 2 : ℝ) ≤ (partialColoring A Λ).real
          {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
            (n : ℝ) / C_pc ≤
              ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
            vecLinfNorm (matVec (A * Λ) v) ≤
              C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨C₀, hC₀_pos, hspec⟩ := partialColoring_spec
  refine ⟨max 200 C₀, le_max_left _ _, fun A Λ hΛd hΛn hAn ↦ ?_⟩
  have hC₀_le : C₀ ≤ max 200 C₀ := le_max_right _ _
  refine (hspec A Λ hΛd hΛn hAn).trans (MeasureTheory.measureReal_mono ?_ (measure_ne_top _ _))
  rintro v ⟨hv_box, hv_card, hv_disc⟩
  refine ⟨hv_box, ?_, hv_disc.trans ?_⟩
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hC₀_pos hC₀_le).trans hv_card
  · exact mul_le_mul_of_nonneg_right hC₀_le (Real.sqrt_nonneg _)

/-- Extracted partial-coloring constant $C_{\mathrm{pc}} \ge 200$ from `partialColoring_spec`. -/
noncomputable def fcCpc : ℝ := exists_fcCpc.choose

lemma fcCpc_ge : 200 ≤ fcCpc := exists_fcCpc.choose_spec.1

lemma fcCpc_pos : 0 < fcCpc := by linarith only [fcCpc_ge]

lemma fcPartial_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (hΛd : Λ.IsDiag) (hΛn : maxEntryNorm Λ ≤ 1)
    (hAn : maxEntryNorm A ≤ 1) :
    (1 / 2 : ℝ) ≤ (partialColoring A Λ).real
      {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
        (n : ℝ) / fcCpc ≤
          ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
        vecLinfNorm (matVec (A * Λ) v) ≤
          fcCpc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} :=
  exists_fcCpc.choose_spec.2 A Λ hΛd hΛn hAn

/-- Per-phase shrinkage factor $r = 1 - (2 C_{\mathrm{pc}})^{-1} \in [399/400, 1)$. -/
noncomputable def fcShrink : ℝ := 1 - 1 / (2 * fcCpc)

lemma fcShrink_def : fcShrink = 1 - 1 / (2 * fcCpc) := by rfl

lemma fcShrink_bounds : (1 / 2 : ℝ) ≤ fcShrink ∧ fcShrink < 1 := by
  have h1 : (400 : ℝ) ≤ 2 * fcCpc := by linarith only [fcCpc_ge]
  have hinv_pos : 0 < 1 / (2 * fcCpc) := div_pos zero_lt_one (by linarith only [h1])
  have hinv_le : 1 / (2 * fcCpc) ≤ 1 / 400 :=
    one_div_le_one_div_of_le (by norm_num) h1
  rw [fcShrink_def]
  exact ⟨by linarith only [hinv_le], by linarith only [hinv_pos]⟩

/-- Cutoff dimension $N_{\mathrm{fc}} = \max(N_{\mathrm{pc}}, 80^8)$ above which
$100 (\log n)^2 \le \sqrt{n}$ and all finite-sample tails are at most $1/100$. -/
noncomputable def fcThreshold : ℕ := max partialColoringThreshold (80 ^ 8)

lemma fcThreshold_def : fcThreshold = max partialColoringThreshold (80 ^ 8) := by rfl

lemma fcThreshold_properties {n : ℕ} (hn : fcThreshold ≤ n) :
    partialColoringThreshold ≤ n ∧
      100 ≤ n ∧
      (100 : ℝ) ≤ Real.log (n : ℝ) ∧
      100 * (Real.log (n : ℝ)) ^ 2 ≤ √(n : ℝ) ∧
      2 * (n : ℝ) ^ 2 * Real.exp (-(16 : ℝ) * Real.log (n : ℝ)) ≤ 1 / 100 := by
  have hpc : partialColoringThreshold ≤ n := (le_max_left _ _).trans hn
  have h80 : (80 ^ 8 : ℕ) ≤ n := (le_max_right _ _).trans hn
  have hn100 : 100 ≤ n := partialColoringThreshold_spec.1.trans hpc
  obtain ⟨_, htail8, _, hlog100, _, _, _⟩ := partialColoringThreshold_spec.2.2.2 n hpc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
  have hlogsq : 100 * (Real.log (n : ℝ)) ^ 2 ≤ √(n : ℝ) := by
    let s1 : ℝ := √(n : ℝ)
    let s2 : ℝ := √s1
    let u : ℝ := √s2
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hs2_nn : 0 ≤ s2 := Real.sqrt_nonneg _
    have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
    have hs2_eq : u ^ 2 = s2 := Real.sq_sqrt hs2_nn
    have hs1_eq : s2 ^ 2 = s1 := Real.sq_sqrt hs1_nn
    have hn_eq : s1 ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hu8_eq : u ^ 8 = (n : ℝ) := by
      calc u ^ 8 = ((u ^ 2) ^ 2) ^ 2 := by ring
        _ = (s2 ^ 2) ^ 2 := by rw [hs2_eq]
        _ = s1 ^ 2 := by rw [hs1_eq]
        _ = (n : ℝ) := hn_eq
    have h80_r : (80 : ℝ) ^ 8 ≤ u ^ 8 := by rw [hu8_eq]; exact_mod_cast h80
    have hu80 : (80 : ℝ) ≤ u := by
      by_contra! hlt
      have hpow : u ^ 8 < (80 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ hlt hu_nn (by norm_num : 8 ≠ 0)
      linarith only [h80_r, hpow]
    have hu_pos : 0 < u := by linarith only [hu80]
    have hlog_u : Real.log (n : ℝ) = 8 * Real.log u := by
      conv_lhs => rw [← hu8_eq, Real.log_pow]
      norm_num
    have hlog_le : Real.log u ≤ u := by linarith only [Real.log_le_sub_one_of_pos hu_pos]
    have hlog_n_le : Real.log (n : ℝ) ≤ 8 * u := by linarith only [hlog_u, hlog_le]
    have hsq_u : (Real.log (n : ℝ)) ^ 2 ≤ 64 * u ^ 2 := by
      calc (Real.log (n : ℝ)) ^ 2 ≤ (8 * u) ^ 2 := pow_le_pow_left₀ hlog_pos.le hlog_n_le 2
        _ = 64 * u ^ 2 := by ring
    have hu4_eq : s1 = u ^ 4 := by
      calc s1 = s2 ^ 2 := hs1_eq.symm
        _ = (u ^ 2) ^ 2 := by rw [hs2_eq]
        _ = u ^ 4 := by ring
    have h6400 : (6400 : ℝ) ≤ u ^ 2 := by nlinarith only [hu80]
    have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
    calc 100 * (Real.log (n : ℝ)) ^ 2 ≤ 100 * (64 * u ^ 2) := by linarith only [hsq_u]
      _ = 6400 * u ^ 2 := by ring
      _ ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right h6400 hu2_nn
      _ = s1 := by rw [hu4_eq]; ring
  have htail16 : 2 * (n : ℝ) ^ 2 * Real.exp (-(16 : ℝ) * Real.log (n : ℝ)) ≤ 1 / 100 := by
    have hle : -(16 : ℝ) * Real.log (n : ℝ) ≤ -(16 : ℝ) * Real.log (n : ℝ) / 2 := by
      linarith only [hlog_pos]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)).trans htail8
  exact ⟨hpc, hn100, hlog100, hlogsq, htail16⟩

/-- Phase cap $L(n) = \lceil 4 C_{\mathrm{pc}} \log \log n \rceil + 1 = O(\log \log n)$. -/
noncomputable def fcMaxPhases (n : ℕ) : ℕ :=
  Nat.ceil (4 * fcCpc * Real.log (Real.log (n : ℝ))) + 1

lemma fcMaxPhases_def (n : ℕ) :
    fcMaxPhases n = Nat.ceil (4 * fcCpc * Real.log (Real.log (n : ℝ))) + 1 := by rfl

/-- Independent partial-coloring trial count per phase $R(n) = O(\log n)$. -/
noncomputable def fcBoostTrials (n : ℕ) : ℕ :=
  2 * Nat.log2 (n + 2) + Nat.ceil (4 * fcCpc) + 20

lemma fcBoostTrials_def (n : ℕ) :
    fcBoostTrials n = 2 * Nat.log2 (n + 2) + Nat.ceil (4 * fcCpc) + 20 := by rfl

lemma fcShrink_pow_lt {n : ℕ} (hn : fcThreshold ≤ n) :
    fcShrink ^ fcMaxPhases n * (n : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨_, hn100, hlog100, _, _⟩ := fcThreshold_properties hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
  have hL_gt : 4 * fcCpc * Real.log (Real.log (n : ℝ)) < (fcMaxPhases n : ℝ) := by
    have hceil := Nat.le_ceil (4 * fcCpc * Real.log (Real.log (n : ℝ)))
    rw [fcMaxPhases, Nat.cast_add, Nat.cast_one]
    linarith only [hceil]
  have hshrink_exp : fcShrink ≤ Real.exp (-(1 / (2 * fcCpc))) := by
    rw [fcShrink_def]
    linarith only [Real.add_one_le_exp (-(1 / (2 * fcCpc)))]
  have hpow_exp : fcShrink ^ fcMaxPhases n ≤
      Real.exp (-(fcMaxPhases n : ℝ) / (2 * fcCpc)) := by
    calc fcShrink ^ fcMaxPhases n
        ≤ (Real.exp (-(1 / (2 * fcCpc)))) ^ fcMaxPhases n :=
          pow_le_pow_left₀ (by linarith only [fcShrink_bounds.1]) hshrink_exp _
      _ = Real.exp ((fcMaxPhases n : ℝ) * -(1 / (2 * fcCpc))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(fcMaxPhases n : ℝ) / (2 * fcCpc)) := by congr 1; ring
  have hexp_lt : -(fcMaxPhases n : ℝ) / (2 * fcCpc) < -(2 * Real.log (Real.log (n : ℝ))) := by
    have hcpc := fcCpc_pos
    rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
    linarith only [hL_gt]
  have hpow_lt : fcShrink ^ fcMaxPhases n < 1 / (Real.log (n : ℝ)) ^ 2 := by
    calc fcShrink ^ fcMaxPhases n
        ≤ Real.exp (-(fcMaxPhases n : ℝ) / (2 * fcCpc)) := hpow_exp
      _ < Real.exp (-(2 * Real.log (Real.log (n : ℝ)))) := Real.exp_lt_exp.mpr hexp_lt
      _ = ((Real.log (n : ℝ)) ^ 2)⁻¹ := by
          rw [show -(2 * Real.log (Real.log (n : ℝ))) =
              Real.log (Real.log (n : ℝ)) * -(2 : ℕ) by norm_num; ring,
            ← Real.rpow_def_of_pos hlog_pos, Real.rpow_neg hlog_pos.le, Real.rpow_natCast]
      _ = 1 / (Real.log (n : ℝ)) ^ 2 := (one_div _).symm
  calc fcShrink ^ fcMaxPhases n * (n : ℝ)
      < (1 / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) := mul_lt_mul_of_pos_right hpow_lt hn_pos
    _ = (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring

private lemma nat_log_le_log2_add_two (n : ℕ) :
    Real.log (n : ℝ) ≤ (Nat.log2 (n + 2) + 2 : ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log2 n + 1) := by
      exact_mod_cast Nat.lt_log2_self (n := n)
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log2 n + 1)) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hlt.le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith only [Real.exp_one_gt_d9])
    have h2 : ((Nat.log2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ (Nat.log2 n + 1 : ℕ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
    have h3 : Nat.log2 n ≤ Nat.log2 (n + 2) :=
      (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hn0).trans (by omega))
    push_cast at h1 h2 ⊢
    have h3r : (Nat.log2 n : ℝ) ≤ (Nat.log2 (n + 2) : ℝ) := by exact_mod_cast h3
    linarith only [h1, h2, h3r]

lemma fcMaxPhases_le {n : ℕ} (hn : fcThreshold ≤ n) :
    fcMaxPhases n ≤ 2 * (Nat.ceil (4 * fcCpc) + 1) * (Nat.log2 (n + 2) + 2) := by
  obtain ⟨_, _, hlog100, _, _⟩ := fcThreshold_properties hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hlog_pos]
  have hprod : 4 * fcCpc * Real.log (Real.log (n : ℝ)) ≤
      ((Nat.ceil (4 * fcCpc) + 1 : ℕ) * (Nat.log2 (n + 2) + 2 : ℕ) : ℝ) := by
    have h1 : 4 * fcCpc ≤ ((Nat.ceil (4 * fcCpc) + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [Nat.le_ceil (4 * fcCpc)]
    have h2 : Real.log (Real.log (n : ℝ)) ≤ ((Nat.log2 (n + 2) + 2 : ℕ) : ℝ) :=
      hll_le.trans (nat_log_le_log2_add_two n)
    have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
      (Real.log_pos (by linarith only [hlog100])).le
    exact mul_le_mul h1 h2 hll_nn (by positivity)
  have hceil : Nat.ceil (4 * fcCpc * Real.log (Real.log (n : ℝ))) ≤
      (Nat.ceil (4 * fcCpc) + 1) * (Nat.log2 (n + 2) + 2) :=
    Nat.ceil_le.mpr (by exact_mod_cast hprod)
  have hge1 : 1 ≤ (Nat.ceil (4 * fcCpc) + 1) * (Nat.log2 (n + 2) + 2) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [fcMaxPhases]
  calc Nat.ceil (4 * fcCpc * Real.log (Real.log (n : ℝ))) + 1
      ≤ (Nat.ceil (4 * fcCpc) + 1) * (Nat.log2 (n + 2) + 2) +
          (Nat.ceil (4 * fcCpc) + 1) * (Nat.log2 (n + 2) + 2) := Nat.add_le_add hceil hge1
    _ = 2 * (Nat.ceil (4 * fcCpc) + 1) * (Nat.log2 (n + 2) + 2) := by ring

lemma fc_boost_union_le {n : ℕ} (hn : fcThreshold ≤ n) :
    (fcMaxPhases n : ℝ) * (1 / 2 : ℝ) ^ fcBoostTrials n ≤ 1 / 100 := by
  obtain ⟨_, hn100, _, _, _⟩ := fcThreshold_properties hn
  have hlog2_ge1 : 1 ≤ Nat.log2 (n + 2) := (Nat.le_log2 (by omega)).mpr (by omega)
  have hH_le : Nat.log2 (n + 2) + 2 ≤ 2 ^ (2 * Nat.log2 (n + 2)) :=
    (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := Nat.log2 (n + 2) + 1))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  let M : ℕ := Nat.ceil (4 * fcCpc) + 1
  have hM_le : 200 * M ≤ 2 ^ (Nat.ceil (4 * fcCpc) + 20) := by
    have hpow : M < 2 ^ M := Nat.lt_two_pow_self
    have h219 : 2 ^ (Nat.ceil (4 * fcCpc) + 20) = 2 ^ M * 2 ^ 19 := by
      rw [← pow_add]
    rw [h219]
    nlinarith only [hpow, show (524288 : ℕ) = 2 ^ 19 by norm_num]
  have hnat : 100 * fcMaxPhases n ≤ 2 ^ fcBoostTrials n := by
    calc 100 * fcMaxPhases n
        ≤ 100 * (2 * M * (Nat.log2 (n + 2) + 2)) :=
          Nat.mul_le_mul_left 100 (fcMaxPhases_le hn)
      _ = (200 * M) * (Nat.log2 (n + 2) + 2) := by ring
      _ ≤ 2 ^ (Nat.ceil (4 * fcCpc) + 20) * 2 ^ (2 * Nat.log2 (n + 2)) :=
          Nat.mul_le_mul hM_le hH_le
      _ = 2 ^ fcBoostTrials n := by
          rw [← pow_add, fcBoostTrials]; congr 1; omega
  have hreal : (100 : ℝ) * (fcMaxPhases n : ℝ) ≤ (2 : ℝ) ^ fcBoostTrials n := by
    exact_mod_cast hnat
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ fcBoostTrials n := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h2pow_pos (by norm_num)]
  linarith only [hreal]

end FullParameters

/-! ### Section 2: Countable Support Monad and Probability Boosting -/

section CountableSupport

lemma measurableSingletonClass_finReal (k : ℕ) :
    MeasurableSingletonClass (Fin k → ℝ) := ⟨fun x ↦ by
  rw [show ({x} : Set (Fin k → ℝ)) = ⋂ j : Fin k, (fun y : Fin k → ℝ ↦ y j) ⁻¹' {x j} by
    ext y; simp [funext_iff]]
  exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_singleton (x j))⟩

/-- Countably supported measure predicate on a measurable space. -/
def HasCountableSupport {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∃ S : Set α, S.Countable ∧ μ Sᶜ = 0

lemma HasCountableSupport.dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : α) : HasCountableSupport (Measure.dirac x) := by
  refine ⟨{x}, Set.countable_singleton x, ?_⟩
  rw [Measure.dirac_apply' _ (measurableSet_singleton x).compl]
  simp

lemma HasCountableSupport.of_pmf {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) : HasCountableSupport p.toMeasure := by
  refine ⟨p.support, p.support_countable, ?_⟩
  exact (p.toMeasure_apply_eq_zero_iff p.support_countable.measurableSet.compl).mpr
    disjoint_compl_right

lemma HasCountableSupport.aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Nonempty β]
    {μ : Measure α} (hμ : HasCountableSupport μ) (f : α → β) : AEMeasurable f μ := by
  classical
  rcases hμ with ⟨S, hS_count, hS_null⟩
  let y₀ : β := Classical.arbitrary β
  let g : α → β := fun a ↦ if a ∈ S then f a else y₀
  have hg_meas : Measurable g := by
    intro u _
    by_cases hy : y₀ ∈ u
    · rw [show g ⁻¹' u = Sᶜ ∪ (S ∩ f ⁻¹' u) by ext a; by_cases ha : a ∈ S <;> simp [g, ha, hy]]
      exact hS_count.measurableSet.compl.union ((hS_count.mono Set.inter_subset_left).measurableSet)
    · rw [show g ⁻¹' u = S ∩ f ⁻¹' u by ext a; by_cases ha : a ∈ S <;> simp [g, ha, hy]]
      exact (hS_count.mono Set.inter_subset_left).measurableSet
  have h_ae : f =ᵐ[μ] g := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {a | ¬f a = g a} ⊆ Sᶜ := fun a ha hmem ↦ ha (by simp [g, hmem])
    exact measure_mono_null hsub hS_null
  exact ⟨g, hg_meas, h_ae⟩

lemma HasCountableSupport.bind {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure α} (hμ : HasCountableSupport μ)
    {K : α → Measure β} (hK : ∀ a, HasCountableSupport (K a)) :
    HasCountableSupport (μ.bind K) := by
  have hμ_ae : AEMeasurable K μ := HasCountableSupport.aemeasurable hμ K
  rcases hμ with ⟨Sα, hSα_count, hSα_null⟩
  let S : Set β := ⋃ a ∈ Sα, (hK a).choose
  have hS_count : S.Countable := hSα_count.biUnion fun a _ ↦ (hK a).choose_spec.1
  refine ⟨S, hS_count, ?_⟩
  rw [Measure.bind_apply hS_count.measurableSet.compl hμ_ae]
  have h_ae : (fun a ↦ K a Sᶜ) =ᵐ[μ] fun _ ↦ 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {a | ¬K a Sᶜ = 0} ⊆ Sαᶜ := fun a ha hmem ↦ by
      apply ha
      have hsub' : Sᶜ ⊆ ((hK a).choose)ᶜ := fun _ hx hxa ↦ hx (Set.mem_biUnion hmem hxa)
      exact le_antisymm ((measure_mono hsub').trans_eq (hK a).choose_spec.2) bot_le
    exact measure_mono_null hsub hSα_null
  rw [lintegral_congr_ae h_ae, lintegral_zero]

lemma HasCountableSupport.partialColoring {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) :
    HasCountableSupport (partialColoring A Λ) := by
  have := measurableSingletonClass_finReal n
  rw [partialColoring_def]
  split_ifs with hn _hm
  · let A' := A * Matrix.diagonal Λ.diag
    let S : Set (Fin n → ℝ) := ⋃ q : (Fin n → ℤ) × ℤ,
      (quantizedStepAlg (partialColoringThreshold_spec.1.trans hn) A' q.1 q.2).dist.support
    have hS_count : S.Countable := Set.countable_iUnion fun q ↦ PMF.support_countable _
    refine ⟨S, hS_count, ?_⟩
    rw [Measure.bind_apply hS_count.measurableSet.compl
      (measurable_partialColoringKernel (partialColoringThreshold_spec.1.trans hn) A').aemeasurable]
    have hzero : ∀ p : (Fin n → ℝ) × ℝ,
        (quantizedStepAlg (partialColoringThreshold_spec.1.trans hn) A'
          (quantizeVec p.1) (quantizeScale n p.2)).dist.toMeasure Sᶜ = 0 := fun p ↦ by
      rw [PMF.toMeasure_apply_eq_zero_iff _ hS_count.measurableSet.compl]
      exact disjoint_compl_right.mono_left
        (Set.subset_iUnion (fun q : (Fin n → ℤ) × ℤ ↦
          (quantizedStepAlg (partialColoringThreshold_spec.1.trans hn) A' q.1 q.2).dist.support)
          (quantizeVec p.1, quantizeScale n p.2))
    simp_rw [hzero, lintegral_zero]
  · exact .of_pmf _
  · exact .dirac _

/-- Independent trial amplifier for countably supported probability measures: draws up to $R$
independent samples from `μ`, returning the first sample satisfying `P`. -/
noncomputable def boostTrial {k : ℕ} (μ : Measure (Fin k → ℝ))
    (P : (Fin k → ℝ) → Prop) : ℕ → Measure (Fin k → ℝ)
  | 0 => Measure.dirac 0
  | R + 1 => μ.bind fun x ↦
      @ite (Measure (Fin k → ℝ)) (P x) (Classical.propDecidable _)
        (Measure.dirac x) (boostTrial μ P R)

/-- `MeasRandAlg` version of `boostTrial`, amplifying success probability in `R` trials while
charging predicate check cost `checkOps` per trial. -/
noncomputable def boostTrialAlg {k : ℕ} (alg : MeasRandAlg (Fin k → ℝ))
    (hμ_cs : HasCountableSupport alg.dist) (P : (Fin k → ℝ) → Prop)
    (checkOps : ℕ) : ℕ → MeasRandAlg (Fin k → ℝ)
  | 0 => MeasRandAlg.dirac 0 0
  | R + 1 =>
    let K : (Fin k → ℝ) → MeasRandAlg (Fin k → ℝ) := fun x ↦
      @ite (MeasRandAlg (Fin k → ℝ)) (P x) (Classical.propDecidable _)
        (MeasRandAlg.dirac x checkOps)
        (let tail := boostTrialAlg alg hμ_cs P checkOps R
         ⟨tail.dist, tail.isProb, checkOps + tail.maxOps⟩)
    alg.bind K (by
      have := measurableSingletonClass_finReal k
      exact hμ_cs.aemeasurable _)

@[simp] lemma boostTrialAlg_dist {k : ℕ} (alg : MeasRandAlg (Fin k → ℝ))
    (hμ_cs : HasCountableSupport alg.dist) (P : (Fin k → ℝ) → Prop)
    (checkOps R : ℕ) :
    (boostTrialAlg alg hμ_cs P checkOps R).dist = boostTrial alg.dist P R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [boostTrialAlg, boostTrial, MeasRandAlg.bind_dist]
    congr 1; funext x
    by_cases hP : P x
    · simp [hP]
    · simp [hP, ih]

/-- Worst-case operation count of `boostTrialAlg` over at most `R` trials. -/
theorem boostTrialAlg_maxOps_le {k : ℕ} (alg : MeasRandAlg (Fin k → ℝ))
    (hμ_cs : HasCountableSupport alg.dist) (P : (Fin k → ℝ) → Prop)
    (checkOps R : ℕ) :
    (boostTrialAlg alg hμ_cs P checkOps R).maxOps ≤ R * (alg.maxOps + checkOps) := by
  induction R with
  | zero => simp [boostTrialAlg]
  | succ R ih =>
    rw [boostTrialAlg]
    refine (MeasRandAlg.bind_maxOps_le _ _ _ (checkOps + R * (alg.maxOps + checkOps))
      fun x ↦ ?_).trans ?_
    · by_cases hP : P x
      · simp [hP]
      · simp only [hP, ↓reduceIte]
        exact Nat.add_le_add_left ih checkOps
    · rw [show (R + 1) * (alg.maxOps + checkOps) =
          alg.maxOps + (checkOps + R * (alg.maxOps + checkOps)) by ring]

lemma hasCountableSupport_boostTrial {k : ℕ} (μ : Measure (Fin k → ℝ))
    (hμ_cs : HasCountableSupport μ) (P : (Fin k → ℝ) → Prop) (R : ℕ) :
    HasCountableSupport (boostTrial μ P R) := by
  classical
  have := measurableSingletonClass_finReal k
  induction R with
  | zero => exact .dirac 0
  | succ R ih =>
    rw [boostTrial]
    refine hμ_cs.bind fun x ↦ ?_
    split_ifs
    · exact .dirac x
    · exact ih

lemma isProbabilityMeasure_boostTrial {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ_cs : HasCountableSupport μ)
    (P : (Fin k → ℝ) → Prop) (R : ℕ) :
    IsProbabilityMeasure (boostTrial μ P R) := by
  classical
  have := measurableSingletonClass_finReal k
  induction R with
  | zero => rw [boostTrial]; infer_instance
  | succ R ih =>
    rw [boostTrial]
    refine MeasureTheory.isProbabilityMeasure_bind (hμ_cs.aemeasurable _) (.of_forall fun x ↦ ?_)
    split_ifs <;> infer_instance

lemma prob_boostTrial_ge {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ_cs : HasCountableSupport μ)
    (P : (Fin k → ℝ) → Prop)
    (hP_meas : MeasurableSet {x | P x}) {p : ℝ} (hp0 : 0 ≤ p)
    (hμ_prob : 1 - p ≤ μ.real {x | P x}) (R : ℕ) :
    1 - p ^ R ≤ (boostTrial μ P R).real {x | P x} := by
  classical
  have := measurableSingletonClass_finReal k
  let S : Set (Fin k → ℝ) := {x | P x}
  induction R with
  | zero =>
    rw [pow_zero, sub_self]
    exact MeasureTheory.measureReal_nonneg
  | succ R ih =>
    have := isProbabilityMeasure_boostTrial μ hμ_cs P R
    let K : (Fin k → ℝ) → Measure (Fin k → ℝ) :=
      fun x ↦ if P x then Measure.dirac x else boostTrial μ P R
    have : ∀ x, IsProbabilityMeasure (K x) := fun x ↦ by dsimp [K]; split_ifs <;> infer_instance
    rw [boostTrial]
    change 1 - p ^ (R + 1) ≤ (μ.bind K).real S
    rw [MeasureTheory.Measure.bind_apply_real (hμ_cs.aemeasurable K) hP_meas
      (.of_forall fun _ ↦ measure_ne_top _ _)]
    let r : ℝ := (boostTrial μ P R).real S
    have hind : (fun x ↦ (K x).real S) =
        fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x + Sᶜ.indicator (fun _ ↦ r) x := by
      ext x
      by_cases hx : x ∈ S
      · have hPx : P x := hx
        have hdir : (Measure.dirac x).real S = 1 := by
          rw [measureReal_def, Measure.dirac_apply' _ hP_meas, Set.indicator_of_mem hx,
            Pi.one_apply, ENNReal.toReal_one]
        simp only [K, hPx, ↓reduceIte, Set.indicator_of_mem hx,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero, hdir]
      · have hPx : ¬ P x := hx
        simp only [K, hPx, ↓reduceIte, Set.indicator_of_notMem hx,
          Set.indicator_of_mem (Set.mem_compl hx), zero_add, r]
    have hint1 : Integrable (S.indicator fun _ : Fin k → ℝ ↦ (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hP_meas
    have hint2 : Integrable (Sᶜ.indicator fun _ : Fin k → ℝ ↦ r) μ :=
      (integrable_const r).indicator hP_meas.compl
    have hcompl : μ.real Sᶜ = 1 - μ.real S := by
      rw [measureReal_def, MeasureTheory.prob_compl_eq_one_sub hP_meas,
        ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def]
    rw [hind, integral_add hint1 hint2, integral_indicator hP_meas,
      integral_indicator hP_meas.compl, setIntegral_const, setIntegral_const, smul_eq_mul,
      smul_eq_mul, mul_one, hcompl]
    set q : ℝ := μ.real S
    have hq_le1 : q ≤ 1 := MeasureTheory.measureReal_le_one
    have hstep : q + (1 - q) * (1 - p ^ R) ≤ q + (1 - q) * r :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq_le1))
    have hid : q + (1 - q) * (1 - p ^ R) = 1 - (1 - q) * p ^ R := by ring
    have hpow : (1 - q) * p ^ R ≤ p ^ (R + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith only [hμ_prob]) (pow_nonneg hp0 R)
    linarith only [hstep, hid, hpow]

lemma measureReal_bind_ge_one_sub {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ_cs : HasCountableSupport μ)
    (K : (Fin k → ℝ) → Measure (Fin k → ℝ)) (hK : ∀ x, IsProbabilityMeasure (K x))
    (P Q : (Fin k → ℝ) → Prop)
    (hP_meas : MeasurableSet {x | P x}) (hQ_meas : MeasurableSet {y | Q y})
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hμ : 1 - ε₁ ≤ μ.real {x | P x})
    (hKQ : ∀ x, P x → 1 - ε₂ ≤ (K x).real {y | Q y}) :
    1 - (ε₁ + ε₂) ≤ (μ.bind K).real {y | Q y} := by
  have := measurableSingletonClass_finReal k
  rcases le_total 1 ε₁ with h1 | h1
  · exact (by linarith only [h1, hε₂] : 1 - (ε₁ + ε₂) ≤ 0).trans MeasureTheory.measureReal_nonneg
  · rcases le_total 1 ε₂ with h2 | h2
    · exact (by linarith only [h2, hε₁] : 1 - (ε₁ + ε₂) ≤ 0).trans MeasureTheory.measureReal_nonneg
    · rw [MeasureTheory.Measure.bind_apply_real (hμ_cs.aemeasurable K) hQ_meas
        (.of_forall fun _ ↦ measure_ne_top _ _)]
      let S : Set (Fin k → ℝ) := {x | P x}
      let T : Set (Fin k → ℝ) := {y | Q y}
      have hK_int : Integrable (fun x ↦ (K x).real T) μ := by
        refine Integrable.of_bound (hμ_cs.aemeasurable _).aestronglyMeasurable 1
          (.of_forall fun x ↦ ?_)
        have := hK x
        rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
        exact MeasureTheory.measureReal_le_one
      have hind_int : Integrable (S.indicator fun _ : Fin k → ℝ ↦ 1 - ε₂) μ :=
        (integrable_const (1 - ε₂)).indicator hP_meas
      have hle : S.indicator (fun _ ↦ 1 - ε₂) ≤ fun x ↦ (K x).real T := fun x ↦ by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]; exact hKQ x hx
        · rw [Set.indicator_of_notMem hx]; exact MeasureTheory.measureReal_nonneg
      have hmono := integral_mono hind_int hK_int hle
      rw [integral_indicator hP_meas, setIntegral_const, smul_eq_mul, mul_comm] at hmono
      have hmul : (1 - ε₁) * (1 - ε₂) ≤ (1 - ε₂) * μ.real S := by
        rw [mul_comm (1 - ε₁)]; exact mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr h2)
      have hprod : 1 - (ε₁ + ε₂) ≤ (1 - ε₁) * (1 - ε₂) := by
        nlinarith only [mul_nonneg hε₁ hε₂]
      linarith only [hmono, hmul, hprod]

end CountableSupport

/-! ### Section 3: Phase Step, Shrinkage, and Geometric Discrepancy Sum -/

section PhaseReduction

/-- Unfixed coordinates $\{j \in \mathrm{Fin}\,n \mid v_j \notin \{\pm 1\}\}$ of a partial coloring.
-/
noncomputable def unfixedCoords {n : ℕ} (v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ v j ≠ 1 ∧ v j ≠ -1

lemma unfixedCoords_def {n : ℕ} (v : Fin n → ℝ) :
    unfixedCoords v = Finset.univ.filter fun j : Fin n ↦ v j ≠ 1 ∧ v j ≠ -1 := by rfl

lemma mem_unfixedCoords_iff {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    j ∈ unfixedCoords v ↔ v j ≠ 1 ∧ v j ≠ -1 := by
  rw [unfixedCoords, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ j)

lemma notMem_unfixedCoords_iff {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    j ∉ unfixedCoords v ↔ v j = 1 ∨ v j = -1 := by
  rw [mem_unfixedCoords_iff]; tauto

private noncomputable def combinePartialVec {n : ℕ} (v : Fin n → ℝ) (σ : ℝ)
    (v' : Fin (unfixedCoords v).card → ℝ) : Fin n → ℝ :=
  fun j ↦
    if hj : j ∈ unfixedCoords v then
      v j + σ * (1 - |v j|) * v' (((unfixedCoords v).orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else
      v j

private lemma combinePartialVec_pos {n : ℕ} (v : Fin n → ℝ) (σ : ℝ)
    (v' : Fin (unfixedCoords v).card → ℝ) {j : Fin n} (hj : j ∈ unfixedCoords v) :
    combinePartialVec v σ v' j =
      v j + σ * (1 - |v j|) * v' (((unfixedCoords v).orderIsoOfFin rfl).symm ⟨j, hj⟩) := by
  dsimp [combinePartialVec]; split_ifs; rfl

private lemma combinePartialVec_neg {n : ℕ} (v : Fin n → ℝ) (σ : ℝ)
    (v' : Fin (unfixedCoords v).card → ℝ) {j : Fin n} (hj : j ∉ unfixedCoords v) :
    combinePartialVec v σ v' j = v j := by
  dsimp [combinePartialVec]; split_ifs; rfl

private noncomputable def bestPartialSign {n : ℕ} (v : Fin n → ℝ)
    (v' : Fin (unfixedCoords v).card → ℝ) : ℝ :=
  if (unfixedCoords (combinePartialVec v (-1) v')).card ≤
      (unfixedCoords (combinePartialVec v 1 v')).card
  then -1 else 1

/-- Partial coloring update choosing $\sigma \in \{\pm 1\}$ maximizing newly fixed
$\{\pm 1\}$-coordinates. -/
noncomputable def updatePartialColoring {n : ℕ} (v : Fin n → ℝ)
    (v' : Fin (unfixedCoords v).card → ℝ) : Fin n → ℝ :=
  combinePartialVec v (bestPartialSign v v') v'

private lemma unfixedCoords_combinePartialVec_subset {n : ℕ} (v : Fin n → ℝ) (σ : ℝ)
    (v' : Fin (unfixedCoords v).card → ℝ) :
    unfixedCoords (combinePartialVec v σ v') ⊆ unfixedCoords v := by
  intro j hj
  rw [mem_unfixedCoords_iff] at hj
  by_contra hjG
  rw [combinePartialVec_neg v σ v' hjG] at hj
  exact hjG ((mem_unfixedCoords_iff v j).mpr hj)

lemma updatePartialColoring_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : ∀ j, |v j| ≤ 1)
    {v' : Fin (unfixedCoords v).card → ℝ} (hv'_box : ∀ k, |v' k| ≤ 1)
    {B : ℝ}
    (hv'_card : ((unfixedCoords v).card : ℝ) / fcCpc ≤
      ((Finset.univ.filter fun k : Fin (unfixedCoords v).card ↦
        v' k = 1 ∨ v' k = -1).card : ℝ))
    (hv'_disc : vecLinfNorm (matVec (colRestrict A (unfixedCoords v) *
      Matrix.diagonal fun k ↦ 1 - |v ((unfixedCoords v).orderEmbOfFin rfl k)|) v') ≤ B) :
    (∀ j, |updatePartialColoring v v' j| ≤ 1) ∧
      ((unfixedCoords (updatePartialColoring v v')).card : ℝ) ≤
        fcShrink * ((unfixedCoords v).card : ℝ) ∧
      vecLinfNorm (matVec A (updatePartialColoring v v') - matVec A v) ≤ B := by
  classical
  let G := unfixedCoords v
  let σ : ℝ := bestPartialSign v v'
  have hσ_abs : |σ| = 1 := by dsimp [σ, bestPartialSign]; split_ifs <;> norm_num
  let w := updatePartialColoring v v'
  have hw_box : ∀ j, |w j| ≤ 1 := fun j ↦ by
    dsimp [w, updatePartialColoring]
    by_cases hj : j ∈ G
    · rw [combinePartialVec_pos v σ v' hj]
      set k := (G.orderIsoOfFin rfl).symm ⟨j, hj⟩
      have h1 : 0 ≤ 1 - |v j| := sub_nonneg.mpr (hv j)
      have hprod : |σ * (1 - |v j|) * v' k| ≤ 1 - |v j| := by
        rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg h1]
        exact mul_le_of_le_one_right h1 (hv'_box k)
      exact (abs_add_le _ _).trans (by linarith only [hprod])
    · rw [combinePartialVec_neg v σ v' hj]; exact hv j
  have hw_card : ((unfixedCoords w).card : ℝ) ≤ fcShrink * (G.card : ℝ) := by
    let wPos := combinePartialVec v 1 v'
    let wNeg := combinePartialVec v (-1) v'
    let FPos := G \ unfixedCoords wPos
    let FNeg := G \ unfixedCoords wNeg
    have hsubPos : unfixedCoords wPos ⊆ G := unfixedCoords_combinePartialVec_subset v 1 v'
    have hsubNeg : unfixedCoords wNeg ⊆ G := unfixedCoords_combinePartialVec_subset v (-1) v'
    let T' : Finset (Fin G.card) :=
      Finset.univ.filter fun k : Fin G.card ↦ v' k = 1 ∨ v' k = -1
    let T : Finset (Fin n) := T'.image (G.orderEmbOfFin rfl)
    have hT_card : T.card = T'.card :=
      Finset.card_image_of_injective T' (G.orderEmbOfFin rfl).injective
    have hT_sub : T ⊆ FPos ∪ FNeg := by
      intro j hjT
      rcases Finset.mem_image.mp hjT with ⟨k, hkT', rfl⟩
      have hk_mem : G.orderEmbOfFin rfl k ∈ G := G.orderEmbOfFin_mem rfl k
      have hk_iso : (G.orderIsoOfFin rfl).symm ⟨G.orderEmbOfFin rfl k, hk_mem⟩ = k := by
        have hsub : (⟨G.orderEmbOfFin rfl k, hk_mem⟩ : G) = G.orderIsoOfFin rfl k :=
          Subtype.ext (G.coe_orderIsoOfFin_apply rfl k).symm
        rw [hsub]; exact (G.orderIsoOfFin rfl).symm_apply_apply k
      have hk_sign : v' k = 1 ∨ v' k = -1 := (Finset.mem_filter.mp hkT').2
      have hvalPos : wPos (G.orderEmbOfFin rfl k) =
          v (G.orderEmbOfFin rfl k) + (1 - |v (G.orderEmbOfFin rfl k)|) * v' k := by
        dsimp [wPos]
        rw [combinePartialVec_pos v 1 v' hk_mem, hk_iso, one_mul]
      have hvalNeg : wNeg (G.orderEmbOfFin rfl k) =
          v (G.orderEmbOfFin rfl k) - (1 - |v (G.orderEmbOfFin rfl k)|) * v' k := by
        dsimp [wNeg]
        rw [combinePartialVec_pos v (-1) v' hk_mem, hk_iso]
        ring
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
        notMem_unfixedCoords_iff, notMem_unfixedCoords_iff]
      rcases le_total 0 (v (G.orderEmbOfFin rfl k)) with hv_nn | hv_np
      · have habs : |v (G.orderEmbOfFin rfl k)| = v (G.orderEmbOfFin rfl k) :=
          abs_of_nonneg hv_nn
        rcases hk_sign with h1 | hm1
        · left; refine ⟨hk_mem, Or.inl ?_⟩
          rw [hvalPos, habs, h1]; ring
        · right; refine ⟨hk_mem, Or.inl ?_⟩
          rw [hvalNeg, habs, hm1]; ring
      · have habs : |v (G.orderEmbOfFin rfl k)| = -v (G.orderEmbOfFin rfl k) :=
          abs_of_nonpos hv_np
        rcases hk_sign with h1 | hm1
        · right; refine ⟨hk_mem, Or.inr ?_⟩
          rw [hvalNeg, habs, h1]; ring
        · left; refine ⟨hk_mem, Or.inr ?_⟩
          rw [hvalPos, habs, hm1]; ring
    have hcard_le : T.card ≤ FPos.card + FNeg.card :=
      (Finset.card_le_card hT_sub).trans (Finset.card_union_le FPos FNeg)
    have hFPos : FPos.card = G.card - (unfixedCoords wPos).card :=
      Finset.card_sdiff_of_subset hsubPos
    have hFNeg : FNeg.card = G.card - (unfixedCoords wNeg).card :=
      Finset.card_sdiff_of_subset hsubNeg
    have hle_Pos : (unfixedCoords wPos).card ≤ G.card := Finset.card_le_card hsubPos
    have hle_Neg : (unfixedCoords wNeg).card ≤ G.card := Finset.card_le_card hsubNeg
    have hw_min :
        (unfixedCoords w).card = min (unfixedCoords wPos).card (unfixedCoords wNeg).card := by
      dsimp [w, updatePartialColoring, bestPartialSign]
      split_ifs with h
      · simpa [wPos, wNeg] using (min_eq_right h).symm
      · simpa [wPos, wNeg] using (min_eq_left (le_of_not_ge h)).symm
    have h2w : 2 * (unfixedCoords w).card + T.card ≤ 2 * G.card := by omega
    have h2w_r : 2 * ((unfixedCoords w).card : ℝ) + (T.card : ℝ) ≤ 2 * (G.card : ℝ) := by
      exact_mod_cast h2w
    have hT_lb : (G.card : ℝ) / fcCpc ≤ (T.card : ℝ) := by rw [hT_card]; exact hv'_card
    have hcalc : ((unfixedCoords w).card : ℝ) ≤ (G.card : ℝ) - (G.card : ℝ) / (2 * fcCpc) := by
      linarith only [h2w_r, hT_lb,
        show (G.card : ℝ) / (2 * fcCpc) = ((G.card : ℝ) / fcCpc) / 2 by ring]
    refine hcalc.trans_eq ?_
    rw [fcShrink_def]; ring
  have hw_disc : vecLinfNorm (matVec A w - matVec A v) ≤ B := by
    let Λ_G : Matrix (Fin G.card) (Fin G.card) ℝ :=
      Matrix.diagonal fun k ↦ 1 - |v (G.orderEmbOfFin rfl k)|
    have hmv : ∀ i : Fin m, (matVec A w - matVec A v) i =
        σ * matVec (colRestrict A G * Λ_G) v' i := fun i ↦ by
      rw [Pi.sub_apply, matVec_apply, matVec_apply, ← Finset.sum_sub_distrib]
      have hterm : (∑ j : Fin n, (A i j * w j - A i j * v j)) =
          ∑ j ∈ G.attach, A i j.1 * (σ * (1 - |v j.1|) *
            v' ((G.orderIsoOfFin rfl).symm j)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ∈ G)]
        have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ G),
            (A i j * w j - A i j * v j)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjG : j ∉ G := (Finset.mem_filter.mp hj).2
            dsimp [w, updatePartialColoring]
            rw [combinePartialVec_neg v σ v' hjG, sub_self]
        rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.sum_attach G fun j : Fin n ↦ A i j * w j - A i j * v j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hwj : w j.1 = v j.1 + σ * (1 - |v j.1|) *
            v' ((G.orderIsoOfFin rfl).symm j) := by
          dsimp [w, updatePartialColoring]
          exact combinePartialVec_pos v σ v' j.2
        rw [hwj]; ring
      rw [hterm]
      have hsumG : (∑ j ∈ G.attach, A i j.1 * (σ * (1 - |v j.1|) *
            v' ((G.orderIsoOfFin rfl).symm j))) =
          ∑ k : Fin G.card, A i (G.orderEmbOfFin rfl k) *
            (σ * (1 - |v (G.orderEmbOfFin rfl k)|) * v' k) := by
        change (∑ x : G, A i x.1 * (σ * (1 - |v x.1|) * v' ((G.orderIsoOfFin rfl).symm x))) = _
        rw [← Equiv.sum_comp (G.orderIsoOfFin rfl).toEquiv (fun x : G ↦
          A i x.1 * (σ * (1 - |v x.1|) * v' ((G.orderIsoOfFin rfl).symm x)))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [RelIso.coe_fn_toEquiv, Finset.coe_orderIsoOfFin_apply,
          OrderIso.symm_apply_apply]
      rw [hsumG, matVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [Λ_G]
      rw [Matrix.mul_diagonal, colRestrict_apply]
      ring
    have hB_nn : 0 ≤ B := (vecLinfNorm_nonneg _).trans hv'_disc
    rw [vecLinfNorm_le_iff _ hB_nn]
    intro i
    rw [hmv i, abs_mul, hσ_abs, one_mul]
    exact (abs_apply_le_vecLinfNorm _ i).trans hv'_disc
  exact ⟨hw_box, hw_card, hw_disc⟩

/-- Geometric per-phase discrepancy bound at iteration `ℓ`. -/
noncomputable def fcPhaseBound (m n ℓ : ℕ) : ℝ :=
  3 * fcCpc * (√(√fcShrink)) ^ ℓ * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))

lemma fcPhaseBound_def (m n ℓ : ℕ) :
    fcPhaseBound m n ℓ =
      3 * fcCpc * (√(√fcShrink)) ^ ℓ * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
  rfl

lemma fcPhaseBound_nonneg (m n ℓ : ℕ) : 0 ≤ fcPhaseBound m n ℓ := by
  have hcpc := fcCpc_pos
  have hlog : 0 ≤ Real.log ((m : ℝ) / (n : ℝ) + 2) := by
    refine Real.log_nonneg ?_; linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]
  rw [fcPhaseBound]
  have h1 : 0 ≤ 3 * fcCpc * (√(√fcShrink)) ^ ℓ :=
    mul_nonneg (mul_nonneg (by norm_num) hcpc.le) (pow_nonneg (Real.sqrt_nonneg _) _)
  exact mul_nonneg h1 (Real.sqrt_nonneg _)

private lemma log_le_two_sqrt_pos {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * √u := by
  have hsq : 0 < √u := Real.sqrt_pos.mpr hu
  have h1 : Real.log (√u) ≤ √u - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log u = 2 * Real.log (√u) := by
    have hpow : √u ^ 2 = u := Real.sq_sqrt hu.le
    conv_lhs => rw [← hpow, Real.log_pow]
    norm_num
  linarith only [h1, h2]

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ ℓ : ℕ, √(x ^ ℓ) = (√x) ^ ℓ
  | 0 => by simp
  | ℓ + 1 => by
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx ℓ), sqrt_pow_of_nonneg hx ℓ]

lemma fcCpc_sqrt_phase_le {m n k ℓ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hk_shrink : (k : ℝ) ≤ fcShrink ^ ℓ * (n : ℝ)) :
    fcCpc * √((k : ℝ) * Real.log ((m : ℝ) / (k : ℝ) + 2)) ≤ fcPhaseBound m n ℓ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  let α : ℝ := (k : ℝ) / (n : ℝ)
  have hα_pos : 0 < α := div_pos hk_pos hn_pos
  have hα_le1 : α ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
  have hα_shrink : α ≤ fcShrink ^ ℓ := (div_le_iff₀ hn_pos).mpr hk_shrink
  have h1_le_inv : 1 ≤ 1 / α := one_le_one_div hα_pos hα_le1
  have hm_arg : (m : ℝ) / (k : ℝ) + 2 ≤ (1 / α) * ((m : ℝ) / (n : ℝ) + 2) := by
    have hdiv : (m : ℝ) / (k : ℝ) = (1 / α) * ((m : ℝ) / (n : ℝ)) := by
      dsimp [α]; field_simp [hk_pos.ne', hn_pos.ne']
    linarith only [hdiv, h1_le_inv]
  have hlog_mn_ge : (1 / 2 : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ) + 2) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith only [Real.exp_pos (1 / 2 : ℝ), hsq]
      exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp |>.le
    exact h12.trans (Real.log_le_log zero_lt_two
      (by linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]))
  have hlog_split : Real.log ((m : ℝ) / (k : ℝ) + 2) ≤
      2 * √(1 / α) + Real.log ((m : ℝ) / (n : ℝ) + 2) := by
    calc Real.log ((m : ℝ) / (k : ℝ) + 2)
        ≤ Real.log ((1 / α) * ((m : ℝ) / (n : ℝ) + 2)) :=
          Real.log_le_log (by positivity) hm_arg
      _ = Real.log (1 / α) + Real.log ((m : ℝ) / (n : ℝ) + 2) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * √(1 / α) + Real.log ((m : ℝ) / (n : ℝ) + 2) :=
          add_le_add (log_le_two_sqrt_pos (by positivity)) le_rfl
  have hα_sqrt_inv : α * √(1 / α) = √α := by
    calc α * √(1 / α) = √(α ^ 2) * √(1 / α) := by rw [Real.sqrt_sq hα_pos.le]
      _ = √(α ^ 2 * (1 / α)) := (Real.sqrt_mul (sq_nonneg α) _).symm
      _ = √α := by congr 1; field_simp [hα_pos.ne']
  have hα_le_sqrt : α ≤ √α := by
    conv_lhs => rw [← Real.sqrt_sq hα_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith only [hα_pos, hα_le1])
  have hα_log : α * Real.log ((m : ℝ) / (k : ℝ) + 2) ≤
      5 * √α * Real.log ((m : ℝ) / (n : ℝ) + 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_split hα_pos.le
    have h1 : 2 * √α ≤ 4 * √α * Real.log ((m : ℝ) / (n : ℝ) + 2) := by
      have hsq_nn : 0 ≤ √α := Real.sqrt_nonneg _
      nlinarith only [hsq_nn, hlog_mn_ge]
    have h2 : α * Real.log ((m : ℝ) / (n : ℝ) + 2) ≤ √α * Real.log ((m : ℝ) / (n : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hα_le_sqrt (by linarith only [hlog_mn_ge])
    calc α * Real.log ((m : ℝ) / (k : ℝ) + 2)
        ≤ α * (2 * √(1 / α)) + α * Real.log ((m : ℝ) / (n : ℝ) + 2) := by
          linarith only [hmul]
      _ = 2 * √α + α * Real.log ((m : ℝ) / (n : ℝ) + 2) := by
          rw [← mul_assoc, mul_comm α 2, mul_assoc, hα_sqrt_inv]
      _ ≤ 4 * √α * Real.log ((m : ℝ) / (n : ℝ) + 2) + √α * Real.log ((m : ℝ) / (n : ℝ) + 2) :=
          add_le_add h1 h2
      _ = 5 * √α * Real.log ((m : ℝ) / (n : ℝ) + 2) := by ring
  have hsqrt_alpha : √α ≤ (√fcShrink) ^ ℓ := by
    have hs0 : 0 ≤ fcShrink := by linarith only [fcShrink_bounds.1]
    calc √α ≤ √(fcShrink ^ ℓ) := Real.sqrt_le_sqrt hα_shrink
      _ = (√fcShrink) ^ ℓ := sqrt_pow_of_nonneg hs0 ℓ
  have hinner : (k : ℝ) * Real.log ((m : ℝ) / (k : ℝ) + 2) ≤
      (9 * (√fcShrink) ^ ℓ) * ((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
    have hk_eq : (k : ℝ) = (n : ℝ) * α := by dsimp [α]; field_simp [hn_pos.ne']
    have hmn_nn : 0 ≤ (n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2) :=
      mul_nonneg hn_pos.le (by linarith only [hlog_mn_ge])
    calc (k : ℝ) * Real.log ((m : ℝ) / (k : ℝ) + 2)
        = (n : ℝ) * (α * Real.log ((m : ℝ) / (k : ℝ) + 2)) := by rw [hk_eq, mul_assoc]
      _ ≤ (n : ℝ) * (5 * √α * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hα_log hn_pos.le
      _ = 5 * √α * ((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by ring
      _ ≤ 9 * (√fcShrink) ^ ℓ * ((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsqrt_alpha, Real.sqrt_nonneg α]) hmn_nn
  have hsqrt_tot : √((k : ℝ) * Real.log ((m : ℝ) / (k : ℝ) + 2)) ≤
      3 * (√(√fcShrink)) ^ ℓ * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
    have h9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc √((k : ℝ) * Real.log ((m : ℝ) / (k : ℝ) + 2))
        ≤ √((9 * (√fcShrink) ^ ℓ) * ((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) :=
          Real.sqrt_le_sqrt hinner
      _ = √(9 * (√fcShrink) ^ ℓ) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
          Real.sqrt_mul (by positivity) _
      _ = (√9 * √((√fcShrink) ^ ℓ)) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
          rw [Real.sqrt_mul (by norm_num)]
      _ = 3 * (√(√fcShrink)) ^ ℓ * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
          rw [h9, sqrt_pow_of_nonneg (Real.sqrt_nonneg _)]
  calc fcCpc * √((k : ℝ) * Real.log ((m : ℝ) / (k : ℝ) + 2))
      ≤ fcCpc * (3 * (√(√fcShrink)) ^ ℓ * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hsqrt_tot fcCpc_pos.le
    _ = fcPhaseBound m n ℓ := by rw [fcPhaseBound]; ring

lemma sum_fcPhaseBound_le (m n L : ℕ) :
    ∑ ℓ ∈ Finset.range L, fcPhaseBound m n ℓ ≤
      24 * fcCpc ^ 2 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
  let q : ℝ := √(√fcShrink)
  have hsh0 : 0 ≤ fcShrink := by linarith only [fcShrink_bounds.1]
  have hsh1 : fcShrink < 1 := fcShrink_bounds.2
  have hsq_lt1 : √fcShrink < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hsh0 hsh1
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) hsq_lt1
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hprod_id : (1 - q) * (1 + q) * (1 + √fcShrink) = 1 - fcShrink := by
    have hq2 : q ^ 2 = √fcShrink := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hs2 : (√fcShrink) ^ 2 = fcShrink := Real.sq_sqrt hsh0
    nlinarith only [hq2, hs2]
  have hprod_le : (1 + q) * (1 + √fcShrink) ≤ 4 := by
    have h1 : 1 + q ≤ 2 := by linarith only [hq_lt1]
    have h2 : 1 + √fcShrink ≤ 2 := by linarith only [hsq_lt1]
    have h1_nn : 0 ≤ 1 + q := by linarith only [hq_nn]
    have h2_nn : 0 ≤ 1 + √fcShrink := by linarith only [Real.sqrt_nonneg fcShrink]
    exact (mul_le_mul h1 h2 h2_nn (by norm_num)).trans_eq (by norm_num)
  have h1mq_lb : 1 / (8 * fcCpc) ≤ 1 - q := by
    have h1msh : 1 - fcShrink = 1 / (2 * fcCpc) := by rw [fcShrink_def]; ring
    have hmul : 1 / (2 * fcCpc) ≤ 4 * (1 - q) := by
      calc 1 / (2 * fcCpc) = (1 - q) * ((1 + q) * (1 + √fcShrink)) := by
            rw [← h1msh, ← hprod_id]; ring
        _ ≤ (1 - q) * 4 := mul_le_mul_of_nonneg_left hprod_le h1mq_pos.le
        _ = 4 * (1 - q) := by ring
    have hcpc := fcCpc_pos
    have hid4 : 1 / (2 * fcCpc) = 4 * (1 / (8 * fcCpc)) := by field_simp [hcpc.ne']; ring
    linarith only [hmul, hid4]
  have hgeom_sum : ∑ ℓ ∈ Finset.range L, q ^ ℓ ≤ 8 * fcCpc := by
    have hmul_eq : (∑ ℓ ∈ Finset.range L, q ^ ℓ) * (1 - q) = 1 - q ^ L :=
      geom_sum_mul_of_le_one hq_lt1.le L
    have hle1 : (∑ ℓ ∈ Finset.range L, q ^ ℓ) * (1 - q) ≤ 1 := by
      linarith only [hmul_eq, pow_nonneg hq_nn L]
    have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range L, q ^ ℓ :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq_nn _
    have hmul2 : (∑ ℓ ∈ Finset.range L, q ^ ℓ) * (1 / (8 * fcCpc)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1mq_lb hsum_nn).trans hle1
    have hcpc := fcCpc_pos
    calc ∑ ℓ ∈ Finset.range L, q ^ ℓ
        = ((∑ ℓ ∈ Finset.range L, q ^ ℓ) * (1 / (8 * fcCpc))) * (8 * fcCpc) := by
          field_simp [hcpc.ne']
      _ ≤ 1 * (8 * fcCpc) := mul_le_mul_of_nonneg_right hmul2 (by positivity)
      _ = 8 * fcCpc := one_mul _
  have hrad_nn : 0 ≤ √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := Real.sqrt_nonneg _
  have hsum_eq : ∑ ℓ ∈ Finset.range L, fcPhaseBound m n ℓ =
      (3 * fcCpc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) *
        ∑ ℓ ∈ Finset.range L, q ^ ℓ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by dsimp [q]; rw [fcPhaseBound]; ring
  rw [hsum_eq]
  calc (3 * fcCpc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) *
        ∑ ℓ ∈ Finset.range L, q ^ ℓ
      ≤ (3 * fcCpc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) * (8 * fcCpc) :=
        mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg (mul_nonneg (by norm_num) fcCpc_pos.le)
          hrad_nn)
    _ = 24 * fcCpc ^ 2 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by ring

private noncomputable def fcStepDiag {n : ℕ} (v : Fin n → ℝ) :
    Matrix (Fin (unfixedCoords v).card) (Fin (unfixedCoords v).card) ℝ :=
  Matrix.diagonal fun k ↦ 1 - |v ((unfixedCoords v).orderEmbOfFin rfl k)|

private def fcStepGood {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (Fin (unfixedCoords v).card → ℝ) → Prop := fun v' ↦
  let G := unfixedCoords v
  (∀ k, |v' k| ≤ 1) ∧
  (G.card : ℝ) / fcCpc ≤
    ((Finset.univ.filter fun k : Fin G.card ↦ v' k = 1 ∨ v' k = -1).card : ℝ) ∧
  vecLinfNorm (matVec (colRestrict A G * fcStepDiag v) v') ≤
    fcCpc * √((G.card : ℝ) * Real.log ((m : ℝ) / (G.card : ℝ) + 2))

/-- Single boosted partial-coloring step on the unfixed coordinates of `v`. -/
noncomputable def fullColoringStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  let G := unfixedCoords v
  if (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (G.card : ℝ) ∧ ∀ j, |v j| ≤ 1 then
    (boostTrial (partialColoring (colRestrict A G) (fcStepDiag v))
      (fcStepGood A v) (fcBoostTrials n)).bind
      fun v' ↦ Measure.dirac (updatePartialColoring v v')
  else
    Measure.dirac v

lemma fullColoringStep_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (h_go : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ ((unfixedCoords v).card : ℝ) ∧ ∀ j, |v j| ≤ 1) :
    fullColoringStep A v =
      let G := unfixedCoords v
      let A_G := colRestrict A G
      let Λ_G : Matrix (Fin G.card) (Fin G.card) ℝ :=
        Matrix.diagonal fun k ↦ 1 - |v (G.orderEmbOfFin rfl k)|
      let P_good : (Fin G.card → ℝ) → Prop := fun v' ↦
        (∀ k, |v' k| ≤ 1) ∧
        (G.card : ℝ) / fcCpc ≤
          ((Finset.univ.filter fun k : Fin G.card ↦ v' k = 1 ∨ v' k = -1).card : ℝ) ∧
        vecLinfNorm (matVec (A_G * Λ_G) v') ≤
          fcCpc * √((G.card : ℝ) * Real.log ((m : ℝ) / (G.card : ℝ) + 2))
      (boostTrial (partialColoring A_G Λ_G) P_good (fcBoostTrials n)).bind
        fun v' ↦ Measure.dirac (updatePartialColoring v v') := by
  classical
  rw [fullColoringStep]
  split_ifs; rfl

lemma fullColoringStep_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (hnot : ¬ ((n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ ((unfixedCoords v).card : ℝ) ∧
      ∀ j, |v j| ≤ 1)) :
    fullColoringStep A v = Measure.dirac v := by
  classical
  rw [fullColoringStep]
  split_ifs; rfl

/-- Iterated partial-coloring phase loop running `ℓ` steps from `0`. -/
noncomputable def fullColoringLoop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Measure (Fin n → ℝ)
  | 0 => Measure.dirac 0
  | ℓ + 1 => (fullColoringLoop A ℓ).bind (fullColoringStep A)

lemma fullColoringLoop_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fullColoringLoop A 0 = Measure.dirac 0 := by rfl

lemma fullColoringLoop_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ℓ : ℕ) :
    fullColoringLoop A (ℓ + 1) = (fullColoringLoop A ℓ).bind (fullColoringStep A) := by rfl

/-- Final independent coordinate rounding step completing `v` to a sign vector in $\{\pm 1\}^n$. -/
noncomputable def fullColoringRound {n : ℕ} (v : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  let G := unfixedCoords v
  let v_G : Fin G.card → ℝ := fun k ↦ v (G.orderEmbOfFin rfl k)
  let extend : (Fin G.card → ℝ) → Fin n → ℝ := fun u j ↦
    if hj : j ∈ G then u ((G.orderIsoOfFin rfl).symm ⟨j, hj⟩) else v j
  ((RandAlg.indepRoundSignVec v_G Finset.univ).map extend (4 * n)).dist.toMeasure

lemma fullColoringRound_def {n : ℕ} (v : Fin n → ℝ) :
    fullColoringRound v =
      let G := unfixedCoords v
      let v_G : Fin G.card → ℝ := fun k ↦ v (G.orderEmbOfFin rfl k)
      let extend : (Fin G.card → ℝ) → Fin n → ℝ := fun u j ↦
        if hj : j ∈ G then u ((G.orderIsoOfFin rfl).symm ⟨j, hj⟩) else v j
      ((RandAlg.indepRoundSignVec v_G Finset.univ).map extend (4 * n)).dist.toMeasure := by rfl

lemma hasCountableSupport_fullColoringStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : HasCountableSupport (fullColoringStep A v) := by
  have := measurableSingletonClass_finReal n
  have := measurableSingletonClass_finReal (unfixedCoords v).card
  rw [fullColoringStep]
  split_ifs
  · refine (hasCountableSupport_boostTrial _ (.partialColoring _ _) _ _).bind fun v' ↦ .dirac _
  · exact .dirac v

lemma isProbabilityMeasure_fullColoringStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : IsProbabilityMeasure (fullColoringStep A v) := by
  let G := unfixedCoords v
  have := measurableSingletonClass_finReal G.card
  rw [fullColoringStep]
  split_ifs
  · have hcs := hasCountableSupport_boostTrial
      (partialColoring (colRestrict A G) (fcStepDiag v)) (.partialColoring _ _)
      (fcStepGood A v) (fcBoostTrials n)
    have _hprob := isProbabilityMeasure_boostTrial
      (partialColoring (colRestrict A G) (fcStepDiag v)) (.partialColoring _ _)
      (fcStepGood A v) (fcBoostTrials n)
    exact MeasureTheory.isProbabilityMeasure_bind (hcs.aemeasurable _) (.of_forall fun _ ↦
      inferInstance)
  · infer_instance

lemma hasCountableSupport_fullColoringLoop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ℓ : ℕ) : HasCountableSupport (fullColoringLoop A ℓ) := by
  have := measurableSingletonClass_finReal n
  induction ℓ with
  | zero => exact .dirac 0
  | succ ℓ ih => exact ih.bind (hasCountableSupport_fullColoringStep A)

lemma isProbabilityMeasure_fullColoringLoop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ℓ : ℕ) : IsProbabilityMeasure (fullColoringLoop A ℓ) := by
  have := measurableSingletonClass_finReal n
  induction ℓ with
  | zero => rw [fullColoringLoop]; infer_instance
  | succ ℓ ih =>
    rw [fullColoringLoop]
    exact MeasureTheory.isProbabilityMeasure_bind
      ((hasCountableSupport_fullColoringLoop A ℓ).aemeasurable _)
      (.of_forall fun v ↦ isProbabilityMeasure_fullColoringStep A v)

lemma hasCountableSupport_fullColoringRound {n : ℕ} (v : Fin n → ℝ) :
    HasCountableSupport (fullColoringRound v) := by
  have := measurableSingletonClass_finReal n
  exact .of_pmf _

lemma isProbabilityMeasure_fullColoringRound {n : ℕ} (v : Fin n → ℝ) :
    IsProbabilityMeasure (fullColoringRound v) := by
  rw [fullColoringRound]; infer_instance

/-- `MeasRandAlg` packaging `fullColoringRound v` with its verified `RandAlg` budget. -/
noncomputable def fullColoringRoundAlg {n : ℕ} (v : Fin n → ℝ) : MeasRandAlg (Fin n → ℝ) :=
  let G := unfixedCoords v
  let v_G : Fin G.card → ℝ := fun k ↦ v (G.orderEmbOfFin rfl k)
  let extend : (Fin G.card → ℝ) → Fin n → ℝ := fun u j ↦
    if hj : j ∈ G then u ((G.orderIsoOfFin rfl).symm ⟨j, hj⟩) else v j
  MeasRandAlg.ofRandAlg ((RandAlg.indepRoundSignVec v_G Finset.univ).map extend (4 * n))

@[simp] lemma fullColoringRoundAlg_dist {n : ℕ} (v : Fin n → ℝ) :
    (fullColoringRoundAlg v).dist = fullColoringRound v := by
  rw [fullColoringRoundAlg, fullColoringRound_def]; rfl

/-- Worst-case operation count of `fullColoringRoundAlg v` is at most $8n$. -/
theorem fullColoringRoundAlg_maxOps_le {n : ℕ} (v : Fin n → ℝ) :
    (fullColoringRoundAlg v).maxOps ≤ 8 * n := by
  rw [fullColoringRoundAlg, MeasRandAlg.ofRandAlg_maxOps, RandAlg.map_maxOps,
    RandAlg.indepRoundSignVec_maxOps]
  have hcard : (unfixedCoords v).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

/-- `MeasRandAlg` packaging `fullColoringStep A v` with its verified operation budget. -/
noncomputable def fullColoringStepAlg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : MeasRandAlg (Fin n → ℝ) :=
  let G := unfixedCoords v
  if (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (G.card : ℝ) ∧ ∀ j, |v j| ≤ 1 then
    let alg₁ := boostTrialAlg (partialColoringAlg (colRestrict A G) (fcStepDiag v))
      (by rw [partialColoringAlg_dist]; exact .partialColoring _ _)
      (fcStepGood A v) (2 * matrixNnz A + 4 * n + 4) (fcBoostTrials n)
    alg₁.bind (fun v' ↦ MeasRandAlg.dirac (updatePartialColoring v v') (2 * matrixNnz A + 4 * n))
      (by
        have := measurableSingletonClass_finReal G.card
        dsimp [alg₁]
        rw [boostTrialAlg_dist, partialColoringAlg_dist]
        exact (hasCountableSupport_boostTrial _ (.partialColoring _ _) _ _).aemeasurable _)
  else
    MeasRandAlg.dirac v 0

@[simp] lemma fullColoringStepAlg_dist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (fullColoringStepAlg A v).dist = fullColoringStep A v := by
  classical
  rw [fullColoringStepAlg, fullColoringStep]
  split_ifs
  · simp [MeasRandAlg.bind_dist, boostTrialAlg_dist, partialColoringAlg_dist,
      MeasRandAlg.dirac_dist]
  · rfl

/-- Worst-case operation count of `fullColoringStepAlg A v`. -/
theorem fullColoringStepAlg_maxOps_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (fullColoringStepAlg A v).maxOps ≤
      fcBoostTrials n * ((10 ^ 20 + 10) * (matrixNnz A + n ^ 2 + 1) *
        (Nat.log2 (n + 2) + 2) ^ 28 + 4 * matrixNnz A + 8 * n + 4) := by
  rw [fullColoringStepAlg]
  split_ifs with h
  · let G := unfixedCoords v
    let A_G := colRestrict A G
    let Λ_G := fcStepDiag v
    refine (MeasRandAlg.bind_maxOps_le _ _ _ (2 * matrixNnz A + 4 * n) fun _ ↦ le_rfl).trans ?_
    have hpc : (partialColoringAlg A_G Λ_G).maxOps ≤
        (10 ^ 20 + 10) * (matrixNnz A + n ^ 2 + 1) * (Nat.log2 (n + 2) + 2) ^ 28 := by
      have h1 := partialColoringAlg_maxOps_le A_G Λ_G
      have h2 := partialColoringOps_le m G.card (matrixNnz A_G)
      have hG_le : G.card ≤ n := (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
      have hnnz : matrixNnz A_G ≤ matrixNnz A := matrixNnz_colRestrict_le A G
      have hlog : Nat.log2 (G.card + 2) + 2 ≤ Nat.log2 (n + 2) + 2 := by
        have hlg : Nat.log2 (G.card + 2) ≤ Nat.log2 (n + 2) :=
          (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
        omega
      have h3 : (10 ^ 20 + 10) * (matrixNnz A_G + G.card ^ 2 + 1) *
          (Nat.log2 (G.card + 2) + 2) ^ 28 ≤
          (10 ^ 20 + 10) * (matrixNnz A + n ^ 2 + 1) * (Nat.log2 (n + 2) + 2) ^ 28 := by
        gcongr
      exact h1.trans (h2.trans h3)
    have hboost := boostTrialAlg_maxOps_le (partialColoringAlg A_G Λ_G)
      (by rw [partialColoringAlg_dist]; exact .partialColoring _ _) (fcStepGood A v)
      (2 * matrixNnz A + 4 * n + 4) (fcBoostTrials n)
    have hR1 : 1 ≤ fcBoostTrials n := by rw [fcBoostTrials_def]; omega
    have htail : 2 * matrixNnz A + 4 * n ≤ fcBoostTrials n * (2 * matrixNnz A + 4 * n) :=
      Nat.le_mul_of_pos_left _ hR1
    set B_pc : ℕ := (10 ^ 20 + 10) * (matrixNnz A + n ^ 2 + 1) * (Nat.log2 (n + 2) + 2) ^ 28
    have hstep1 : (boostTrialAlg (partialColoringAlg A_G Λ_G)
        (by rw [partialColoringAlg_dist]; exact .partialColoring _ _) (fcStepGood A v)
        (2 * matrixNnz A + 4 * n + 4) (fcBoostTrials n)).maxOps + (2 * matrixNnz A + 4 * n) ≤
        fcBoostTrials n * (B_pc + (2 * matrixNnz A + 4 * n + 4)) +
          fcBoostTrials n * (2 * matrixNnz A + 4 * n) := by
      have hm1 : fcBoostTrials n * ((partialColoringAlg A_G Λ_G).maxOps +
          (2 * matrixNnz A + 4 * n + 4)) ≤
          fcBoostTrials n * (B_pc + (2 * matrixNnz A + 4 * n + 4)) := by gcongr
      omega
    have hstep2 : fcBoostTrials n * (B_pc + (2 * matrixNnz A + 4 * n + 4)) +
        fcBoostTrials n * (2 * matrixNnz A + 4 * n) =
        fcBoostTrials n * (B_pc + 4 * matrixNnz A + 8 * n + 4) := by ring
    exact hstep1.trans_eq hstep2
  · simp

private noncomputable def fullColoringLoopPair {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ ℓ : ℕ, { a : MeasRandAlg (Fin n → ℝ) // a.dist = fullColoringLoop A ℓ }
  | 0 => ⟨MeasRandAlg.dirac 0 0, rfl⟩
  | ℓ + 1 =>
    let prev := fullColoringLoopPair A ℓ
    ⟨prev.1.bind (fullColoringStepAlg A) (by
      have := measurableSingletonClass_finReal n
      rw [prev.2]
      exact (hasCountableSupport_fullColoringLoop A ℓ).aemeasurable _),
     by
       rw [MeasRandAlg.bind_dist, prev.2, fullColoringLoop_succ]
       congr 1; funext v; exact fullColoringStepAlg_dist A v⟩

/-- `MeasRandAlg` packaging `fullColoringLoop A ℓ` with its verified operation budget. -/
noncomputable def fullColoringLoopAlg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ℓ : ℕ) : MeasRandAlg (Fin n → ℝ) :=
  (fullColoringLoopPair A ℓ).1

@[simp] lemma fullColoringLoopAlg_dist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ℓ : ℕ) :
    (fullColoringLoopAlg A ℓ).dist = fullColoringLoop A ℓ :=
  (fullColoringLoopPair A ℓ).2

/-- Worst-case operation count of `fullColoringLoopAlg A ℓ`. -/
theorem fullColoringLoopAlg_maxOps_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ℓ : ℕ) :
    (fullColoringLoopAlg A ℓ).maxOps ≤
      ℓ * fcBoostTrials n * ((10 ^ 20 + 10) * (matrixNnz A + n ^ 2 + 1) *
        (Nat.log2 (n + 2) + 2) ^ 28 + 4 * matrixNnz A + 8 * n + 4) := by
  let stepB : ℕ := fcBoostTrials n * ((10 ^ 20 + 10) * (matrixNnz A + n ^ 2 + 1) *
    (Nat.log2 (n + 2) + 2) ^ 28 + 4 * matrixNnz A + 8 * n + 4)
  have hbound : ∀ k : ℕ, (fullColoringLoopAlg A k).maxOps ≤ k * stepB := by
    intro k; induction k with
    | zero => simp [fullColoringLoopAlg, fullColoringLoopPair]
    | succ k ih =>
      calc (fullColoringLoopAlg A (k + 1)).maxOps
          ≤ (fullColoringLoopAlg A k).maxOps + stepB := by
            rw [fullColoringLoopAlg, fullColoringLoopPair, fullColoringLoopAlg]
            dsimp only
            apply MeasRandAlg.bind_maxOps_le
            exact fun v ↦ fullColoringStepAlg_maxOps_le A v
        _ ≤ k * stepB + stepB := Nat.add_le_add_right ih stepB
        _ = (k + 1) * stepB := by ring
  exact (hbound ℓ).trans_eq (by dsimp [stepB]; ring)

end PhaseReduction

attribute [nolint defsWithUnderscore] HasCountableSupport fcCpc fcShrink fcPhaseBound
attribute [nolint defsWithUnderscore] fcThreshold fcBoostTrials fcMaxPhases unfixedCoords
attribute [nolint defsWithUnderscore] updatePartialColoring boostTrial boostTrialAlg
attribute [nolint defsWithUnderscore] fullColoringStep fullColoringStepAlg fullColoringLoop
attribute [nolint defsWithUnderscore] fullColoringLoopAlg fullColoringRound fullColoringRoundAlg

end Papers.arxiv_2206_04549
