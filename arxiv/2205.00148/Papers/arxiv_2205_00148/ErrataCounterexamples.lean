module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Ryland Williams, Hunter Scott
   Heidenreich, "To Know by the Company Words Keep and What Else Lies in the Vicinity",
   arXiv:2205.00148 (v1), https://arxiv.org/abs/2205.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00148.AnalogicalDissonance
public import Papers.arxiv_2205_00148.CoOccurrenceIFM
public import Papers.arxiv_2205_00148.CoOccurrenceIQR
public import Papers.arxiv_2205_00148.GloVeFrequencyRatios
public import Papers.arxiv_2205_00148.IQRLowerBound
public import Papers.arxiv_2205_00148.Word2VecSGNS

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Source Discrepancies in `arXiv:2205.00148v1`

Provides compiling, genuine-carrier counterexamples accompanying `README.md#formalization-notes`
for the five mathematical discrepancies identified in Williams and Heidenreich
(`arXiv:2205.00148v1`):

1. `Papers.arxiv_2205_00148.counterexample_clamped_glove_ifm_frp_sign`: under clamped GloVe
   (`κ = 0`) trained on the IFM, `⟨u_t - u_s, v_w⟩ = log(f_t / f_s)` rather than
   `log(f_s / f_t)` (`acl_latex.tex:133`).
2. `Papers.arxiv_2205_00148.counterexample_sgns_paper_convergence_sign`: the SGNS convergence
   equation printed in `acl_latex.tex:341-345` has an opposite overall sign from the exact
   stationary point of the SGNS objective (`sgnsPairObj`), so an exact stationary-point embedding
   fails `IsPaperSGNSConvergent` and conversely.
3. `Papers.arxiv_2205_00148.counterexample_analogical_dissonance_gt_one`: unrestricted two-dyad
   analogical dissonance `\Delta(x, y \mid \mathcal{D})` (`acl_latex.tex:200-205`) can reach `2`
   (exceeding `1`) when neither dyad has frequency ratio `1`.
4. `Papers.arxiv_2205_00148.counterexample_sentence_cooc_count_and_sum`: the per-sentence count
   `T_{L,m} = (min(m, L) - 1)(2L - min(m, L))` and sum limit `L ≤ m` (`acl_latex.tex:450-455`)
   shift the window radius by `1` (vanishing at `m = 1`) and omit sentences longer than `m`.
5. `Papers.arxiv_2205_00148.counterexample_positive_exponent_not_decay`: the statement prose of
   Appendix E.4 (`acl_latex.tex:482`) writes `M_k^\gamma` instead of `M_k^{-\gamma}`, which grows
   rather than decays for `γ > 0`.

## Main declarations

- `Papers.arxiv_2205_00148.counterexample_clamped_glove_ifm_frp_sign`
- `Papers.arxiv_2205_00148.counterexample_sgns_paper_convergence_sign`
- `Papers.arxiv_2205_00148.counterexample_analogical_dissonance_gt_one`
- `Papers.arxiv_2205_00148.counterexample_sentence_cooc_count_and_sum`
- `Papers.arxiv_2205_00148.counterexample_positive_exponent_not_decay`

## Source correspondence

- `acl_latex.tex:133` (Section 4.2.1, Clamped GloVe)
- `acl_latex.tex:200-205` (Section 5.1, Equation 9)
- `acl_latex.tex:341-345` (Appendix C, SGNS Frequency Ratios)
- `acl_latex.tex:450-455` (Appendix E.2, Forming Dependence Models)
- `acl_latex.tex:482` (Appendix E.4, Bounding Dependence from Below)

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00148

/-- **Erratum 1 counterexample (`acl_latex.tex:133`)**: on a 2-word vocabulary with positive
frequencies `f = ![2, 1]` and window `m = 1`, there exists an exact zero-loss clamped (`κ = 0`)
GloVe embedding in `EuclideanSpace ℝ (Fin 2)` for `ifmMatrix 1 f` that violates
`HasLeftFreqRatiosProp f u v` (`⟨u_0 - u_1, v_0⟩ = log 2 ≠ -log 2 = log(f_1 / f_0)`). -/
theorem counterexample_clamped_glove_ifm_frp_sign :
    ∃ (f : Fin 2 → ℝ) (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (a b : Fin 2 → ℝ),
      (∀ w, 0 < f w) ∧
      IsClampedGloveFactorization 0 (ifmMatrix 1 f) u v a b ∧
      ¬ HasLeftFreqRatiosProp f u v := by
  obtain ⟨u, v, _, _, hfac, _⟩ := exists_clamped_glove_ifm_model
  refine ⟨![2, 1], u, v, 0, 0, ?_, hfac, ?_⟩
  · intro w
    fin_cases w <;> norm_num
  · intro hfrp
    have h1 := clamped_glove_ifm_left_diff (by norm_num : 0 < 1)
      (fun w ↦ by fin_cases w <;> norm_num) hfac 0 1 0
    have h2 := (hasLeftFreqRatiosProp_iff _ _ _).mp hfrp 0 1 0
    have hlog : Real.log ((![2, 1] : Fin 2 → ℝ) 1 / (![2, 1] : Fin 2 → ℝ) 0) =
        -Real.log ((![2, 1] : Fin 2 → ℝ) 0 / (![2, 1] : Fin 2 → ℝ) 1) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← Real.log_inv, inv_div]
    have hpos : 0 < Real.log ((![2, 1] : Fin 2 → ℝ) 0 / (![2, 1] : Fin 2 → ℝ) 1) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Real.log_pos (by norm_num)
    linarith

/-- **Erratum 2 counterexample (`acl_latex.tex:341-345`)**: on a 2-word vocabulary with
`f_m = ![2, 1]`, `F = ifmMatrix 1 f_m`, `α = 3 / 4`, and `k = 5`, an exact stationary-point
embedding `(u, v)` of `sgnsPairObj` satisfies `IsTrueSGNSConvergent F f_m u v (3 / 4) 5` and
violates the sign-flipped equation `IsPaperSGNSConvergent F f_m u v (3 / 4) 5`. -/
theorem counterexample_sgns_paper_convergence_sign :
    ∃ (f_m : Fin 2 → ℝ) (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ w, 0 < f_m w) ∧
      IsTrueSGNSConvergent (ifmMatrix 1 f_m) f_m u v (3 / 4) 5 ∧
      ¬ IsPaperSGNSConvergent (ifmMatrix 1 f_m) f_m u v (3 / 4) 5 := by
  obtain ⟨u, v, _, _, htrue, _⟩ := exists_sgns_ifm_model
  refine ⟨![2, 1], u, v, ?_, htrue, ?_⟩
  · intro w
    fin_cases w <;> norm_num
  · intro hpaper
    have hfpos : ∀ w : Fin 2, 0 < (![2, 1] : Fin 2 → ℝ) w := by
      intro w; fin_cases w <;> norm_num
    have h1 := (sgns_true_ifm_right_frp (by norm_num : 0 < 1) hfpos (3 / 4) 5 htrue 0 0 1).1
    have h2 := sgns_paper_ifm_right_frp (by norm_num : 0 < 1) hfpos (3 / 4) 5 hpaper 0 0 1
    have hlog : Real.log ((![2, 1] : Fin 2 → ℝ) 1 / (![2, 1] : Fin 2 → ℝ) 0) =
        -Real.log ((![2, 1] : Fin 2 → ℝ) 0 / (![2, 1] : Fin 2 → ℝ) 1) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← Real.log_inv, inv_div]
    have hpos : 0 < (1 - (3 / 4 : ℝ)) *
        Real.log ((![2, 1] : Fin 2 → ℝ) 0 / (![2, 1] : Fin 2 → ℝ) 1) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    rw [hlog, mul_neg] at h2
    linarith

/-- **Erratum 3 counterexample (`acl_latex.tex:205`)**: on a 2-word vocabulary with frequencies
`f = ![4, 1]` (`≥ 1`), comparing `x = (0, 1)` against `y = (1, 0)` yields
`analogicalDissonance f (0, 1) (1, 0) = 2 > 1`, showing that unrestricted two-dyad dissonance
ranges over `[0, 2]` rather than `[0, 1]`. -/
theorem counterexample_analogical_dissonance_gt_one :
    let f : Fin 2 → ℝ := ![4, 1]
    (∀ w, 1 ≤ f w) ∧
      analogicalDissonance f (0, 1) (1, 0) = 2 ∧
      1 < analogicalDissonance f (0, 1) (1, 0) := by
  intro f
  have hf1 : ∀ w, 1 ≤ f w := by
    intro w; fin_cases w <;> norm_num [f]
  have hmax : maxLogFreq f = Real.log 4 := by
    rw [maxLogFreq_def]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty (fun w ↦ Real.log (f w)) fun w _ ↦ ?_
      fin_cases w
      · simp [f]
      · exact Real.log_le_log (by norm_num [f] : (0 : ℝ) < f 1) (by norm_num [f] : f 1 ≤ 4)
    · have h0 := Finset.le_sup' (fun w : Fin 2 ↦ Real.log (f w)) (Finset.mem_univ 0)
      simp only [f, Matrix.cons_val_zero] at h0
      exact h0
  have hunnorm : unnormDissonance f (0, 1) (1, 0) = 2 * Real.log 4 := by
    rw [unnormDissonance_def]
    have hval : (f 0 * f 0) / (f 1 * f 1) = (4 : ℝ) ^ 2 := by
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [hval, Real.log_pow, Nat.cast_ofNat,
      abs_of_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
  have hdis : analogicalDissonance f (0, 1) (1, 0) = 2 := by
    rw [analogicalDissonance_def, hunnorm, hmax]
    have hlog4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog4]
  exact ⟨hf1, hdis, by linarith⟩

/-- **Erratum 4 counterexample (`acl_latex.tex:450-455`)**: at window radius `m = 1`, the paper's
formula `paperSentenceCoocCount 3 1 = 0` whereas the exact ordered pair count in a 3-word sentence
is `exactSentenceCoocCount 3 1 = 4`, and for a single sentence of length `4` (`L_max = 4`),
`paperTotalCooc S 1 = 0` whereas `exactTotalCooc S 4 1 = 6`. -/
theorem counterexample_sentence_cooc_count_and_sum :
    paperSentenceCoocCount 3 1 = 0 ∧
      exactSentenceCoocCount 3 1 = 4 ∧
      paperTotalCooc (fun L ↦ if L = 4 then 1 else 0) 1 = 0 ∧
      exactTotalCooc (fun L ↦ if L = 4 then 1 else 0) 4 1 = 6 := by
  refine ⟨paperSentenceCoocCount_one 3, ?_, ?_, ?_⟩
  · rw [exactSentenceCoocCount_one (by norm_num)]
  · rw [paperTotalCooc_def]
    simp
  · rw [exactTotalCooc_def]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc,
      Nat.one_le_ofNat, Std.le_refl, and_self, ↓reduceIte]
    rw [exactSentenceCoocCount_one (by norm_num)]

/-- **Erratum 5 counterexample (`acl_latex.tex:482`)**: writing `δ_{2k, m} = M_k^{+γ} / 10^{b_m}`
with `γ = 1 > 0`, `b_m = 0`, and `M_k = 10 > 1` yields `δ_{2k, m} = 10 > 1` (so
`1 - δ_{2k, m} = -9 < 0` and the ratio grows with `M_k` instead of decaying), whereas
`M_k^{-γ} / 10^{b_m} = 1 / 10 < 1`. -/
theorem counterexample_positive_exponent_not_decay :
    let M_k : ℝ := 10
    let γ : ℝ := 1
    let b_m : ℝ := 0
    1 < M_k ^ γ / (10 : ℝ) ^ b_m ∧
      M_k ^ (-γ) / (10 : ℝ) ^ b_m = 1 / 10 := by
  dsimp only
  simp only [Real.rpow_one, Real.rpow_zero, Real.rpow_neg_one]
  norm_num

end Papers.arxiv_2205_00148

end
