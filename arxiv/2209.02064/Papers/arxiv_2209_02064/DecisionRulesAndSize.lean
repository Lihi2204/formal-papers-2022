module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Mohammad Mehrabi, "GRASP: A
   Goodness-of-Fit Test for Classification Learning", arXiv:2209.02064 (v1),
   https://arxiv.org/abs/2209.02064. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02064.Defs
public import Papers.arxiv_2209_02064.DivergenceAndSampling
import PaperLib.Statistics.GoodnessOfFit.MultinomialChiSq
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# GRASP Decision Rules, Size Control, P-Values, and Confidence Intervals (`arXiv:2209.02064v1`)

This module formalizes the decision-rule comparisons, finite-sample and asymptotic Type I error
control, $p$-value super-uniformity, one-sided confidence intervals, and perfect-fit CRT
super-uniformity of Javanmard and Mehrabi, *GRASP: A Goodness-of-Fit Test for Classification
Learning* (`arXiv:2209.02064v1`), under standard Lean axioms:

* **Proposition 2 (`propo: compare`)**: Monotonicity and comparison of `uFinite`, `uAsym`,
  `chiSqQuantile`, `finiteThreshold`, `phiFinite`, and `phiAsym` for `L ≥ 55` and `α ∈ (0, 1)`.
* **Theorems 2 & 4 (`thm: size-DF`, Model-X size control)**: Finite-sample Type I error control for
  `phiFinite` (via Balakrishnan–Wasserman truncated chi-squared tail bounds) and asymptotic Type I
  error control for `phiAsym` (via Pearson's $\chi^2_{L-1}$ weak convergence), transferred to
  arbitrary probability spaces via `HasLaw`.
* **$p$-Value Super-Uniformity**: Exact finite-sample super-uniformity of `pValFinite` and
  asymptotic super-uniformity of `pValAsym` across `t ∈ [0, 1]`.
* **Proposition 4 (`propo: CI`)**: Boundedness above of the confidence-bound feasible sets (under
  continuity of `f`) and finite-sample / asymptotic coverage guarantees `≥ 1 - α` for `tauFinite`
  and `tauAsym`.
* **Proposition 5 (`propo: pval-crt`)**: Exact finite-sample super-uniformity of `pValCRT` under
  exchangeability (including ties) and under the GRASP null hypothesis `η = ηHat`.
-/

namespace Papers.arxiv_2209_02064

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

public section

/-! ### Section 1: Monotonicity and Comparison of Test Statistics & Decision Rules -/

/-- The finite-sample objective `objFinite n V p` is nonnegative whenever `∀ ℓ, 0 ≤ p ℓ`. -/
theorem objFinite_nonneg {L : ℕ} (n : ℕ) (V : Fin L → ℕ) {p : Fin L → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) : 0 ≤ objFinite n V p := by
  rw [objFinite_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  exact Finset.sum_nonneg fun ℓ _ =>
    div_nonneg (sq_nonneg _) (add_nonneg (hp ℓ) (inv_nonneg.mpr (Nat.cast_nonneg L)))

/-- The asymptotic objective `objAsym n V p` is nonnegative whenever `∀ ℓ, 0 ≤ p ℓ`. -/
theorem objAsym_nonneg {L : ℕ} (n : ℕ) (V : Fin L → ℕ) {p : Fin L → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) : 0 ≤ objAsym n V p := by
  rw [objAsym_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  exact Finset.sum_nonneg fun ℓ _ => div_nonneg (sq_nonneg _) (hp ℓ)

/-- `uFinite f n τ V` is always nonnegative. -/
theorem uFinite_nonneg (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) :
    0 ≤ uFinite f n τ V := by
  rw [uFinite_def]
  by_cases hne : (objFinite n V '' fDivBall f L τ).Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_fDivBall_iff] at hp
    exact objFinite_nonneg n V hp.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- `uAsym f n τ V` is always nonnegative. -/
theorem uAsym_nonneg (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) :
    0 ≤ uAsym f n τ V := by
  rw [uAsym_def]
  by_cases hne : (objAsym n V '' fDivBallPos f L τ).Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_fDivBallPos_iff, mem_fDivBall_iff] at hp
    exact objAsym_nonneg n V hp.1.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma bddBelow_objFinite_image (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) :
    BddBelow (objFinite n V '' fDivBall f L τ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_fDivBall_iff] at hp
  exact objFinite_nonneg n V hp.1

private lemma bddBelow_objAsym_image (f : ℝ → ℝ) {L : ℕ} (n : ℕ) (τ : ℝ) (V : Fin L → ℕ) :
    BddBelow (objAsym n V '' fDivBallPos f L τ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_fDivBallPos_iff, mem_fDivBall_iff] at hp
  exact objAsym_nonneg n V hp.1.1

/-- Any feasible probability vector `p ∈ fDivBall f L τ` upper-bounds `uFinite f n τ V`. -/
theorem uFinite_le_objFinite {f : ℝ → ℝ} {L : ℕ} {n : ℕ} {τ : ℝ} {V : Fin L → ℕ}
    {p : Fin L → ℝ} (hp : p ∈ fDivBall f L τ) :
    uFinite f n τ V ≤ objFinite n V p := by
  rw [uFinite_def]
  exact csInf_le (bddBelow_objFinite_image f n τ V) ⟨p, hp, rfl⟩

/-- Any strictly positive feasible vector `p ∈ fDivBallPos f L τ` upper-bounds `uAsym f n τ V`. -/
theorem uAsym_le_objAsym {f : ℝ → ℝ} {L : ℕ} {n : ℕ} {τ : ℝ} {V : Fin L → ℕ}
    {p : Fin L → ℝ} (hp : p ∈ fDivBallPos f L τ) :
    uAsym f n τ V ≤ objAsym n V p := by
  rw [uAsym_def]
  exact csInf_le (bddBelow_objAsym_image f n τ V) ⟨p, hp, rfl⟩

/-- The uniform probability vector `ℓ ↦ (L : ℝ)⁻¹` lies in `fDivBallPos f L τ` whenever `0 < L`
and `f 1 ≤ τ`. -/
theorem uniformVec_mem_fDivBallPos {f : ℝ → ℝ} {L : ℕ} (hL : 0 < L) {τ : ℝ} (hf1 : f 1 ≤ τ) :
    (fun _ : Fin L => (L : ℝ)⁻¹) ∈ fDivBallPos f L τ := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [mem_fDivBallPos_iff, mem_fDivBall_iff]
  refine ⟨⟨fun _ => inv_nonneg.mpr hLpos.le, ?_, ?_⟩, fun _ => inv_pos.mpr hLpos⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hLpos.ne']
  · simp only [mul_inv_cancel₀ hLpos.ne', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rwa [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]

/-- The uniform probability vector `ℓ ↦ (L : ℝ)⁻¹` lies in `fDivBall f L τ` whenever `0 < L`
and `f 1 ≤ τ`. -/
theorem uniformVec_mem_fDivBall {f : ℝ → ℝ} {L : ℕ} (hL : 0 < L) {τ : ℝ} (hf1 : f 1 ≤ τ) :
    (fun _ : Fin L => (L : ℝ)⁻¹) ∈ fDivBall f L τ :=
  ((mem_fDivBallPos_iff).mp (uniformVec_mem_fDivBallPos hL hf1)).1

/-- Pointwise comparison of objectives: `objFinite n V p ≤ objAsym n V p` for `∀ ℓ, 0 < p ℓ`. -/
theorem objFinite_le_objAsym {L : ℕ} (n : ℕ) (V : Fin L → ℕ) {p : Fin L → ℝ}
    (hp : ∀ ℓ, 0 < p ℓ) : objFinite n V p ≤ objAsym n V p := by
  rw [objFinite_def, objAsym_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine Finset.sum_le_sum fun ℓ _ => ?_
  refine div_le_div_of_nonneg_left (sq_nonneg _) (hp ℓ) ?_
  exact le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg L))

/-- Test-statistic comparison: when `fDivBallPos f L τ` is nonempty,
`uFinite f n τ V ≤ uAsym f n τ V`. -/
theorem uFinite_le_uAsym {f : ℝ → ℝ} {L : ℕ} {n : ℕ} {τ : ℝ} {V : Fin L → ℕ}
    (hne : (fDivBallPos f L τ).Nonempty) :
    uFinite f n τ V ≤ uAsym f n τ V := by
  rw [uAsym_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_fDivBallPos_iff] at hp
  exact (uFinite_le_objFinite hp.1).trans (objFinite_le_objAsym n V hp.2)

/-- Antitonicity of `uFinite` in the tolerance parameter `τ`. -/
theorem uFinite_antitone_tau {f : ℝ → ℝ} {L : ℕ} (n : ℕ) (V : Fin L → ℕ) {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) (hne : (fDivBall f L τ₁).Nonempty) :
    uFinite f n τ₂ V ≤ uFinite f n τ₁ V := by
  rw [uFinite_def, uFinite_def]
  refine csInf_le_csInf (bddBelow_objFinite_image f n τ₂ V) (hne.image _) ?_
  refine Set.image_mono fun p hp => ?_
  rw [mem_fDivBall_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.trans hτ⟩

/-- Antitonicity of `uAsym` in the tolerance parameter `τ`. -/
theorem uAsym_antitone_tau {f : ℝ → ℝ} {L : ℕ} (n : ℕ) (V : Fin L → ℕ) {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) (hne : (fDivBallPos f L τ₁).Nonempty) :
    uAsym f n τ₂ V ≤ uAsym f n τ₁ V := by
  rw [uAsym_def, uAsym_def]
  refine csInf_le_csInf (bddBelow_objAsym_image f n τ₂ V) (hne.image _) ?_
  refine Set.image_mono fun p hp => ?_
  rw [mem_fDivBallPos_iff, mem_fDivBall_iff] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.trans hτ⟩, hp.2⟩

private lemma mul_log_inv_le_inv_exp {α : ℝ} (hα : 0 < α) :
    α * Real.log (1 / α) ≤ (Real.exp 1)⁻¹ := by
  set t : ℝ := Real.log (1 / α)
  have hle : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have hexp_t : Real.exp t = 1 / α := Real.exp_log (div_pos one_pos hα)
  have hsub : Real.exp (t - 1) = Real.exp t * (Real.exp 1)⁻¹ := by
    rw [Real.exp_sub, div_eq_mul_inv]
  rw [hsub, hexp_t] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hα.le
  rwa [← mul_assoc, mul_one_div_cancel hα.ne', one_mul] at hmul

private lemma sqrt_mul_log_inv_le_two_div_exp {α : ℝ} (hα : 0 < α) :
    Real.sqrt α * Real.log (1 / α) ≤ 2 / Real.exp 1 := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have h1 : Real.sqrt α * Real.log (1 / Real.sqrt α) ≤ (Real.exp 1)⁻¹ :=
    mul_log_inv_le_inv_exp hs
  have hlog : Real.log (1 / α) = 2 * Real.log (1 / Real.sqrt α) := by
    have hsq : (1 / Real.sqrt α) ^ 2 = 1 / α := by
      rw [div_pow, one_pow, Real.sq_sqrt hα.le]
    rw [← hsq, Real.log_pow]
    norm_num
  rw [hlog, show Real.sqrt α * (2 * Real.log (1 / Real.sqrt α)) =
    2 * (Real.sqrt α * Real.log (1 / Real.sqrt α)) by ring, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h1 two_pos.le

/-- Elementary threshold inequality from the proof of Proposition 2 (`propo: compare`):
for `55 ≤ L` and `α ∈ (0, 1)`, the Birgé chi-squared quantile upper bound is bounded above by
`finiteThreshold L α = L + √(2L / α)`. -/
theorem chiSq_upper_le_finiteThreshold {L : ℕ} (hL : 55 ≤ L) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ((L - 1 : ℕ) : ℝ) + 2 * Real.sqrt (((L - 1 : ℕ) : ℝ) * Real.log (1 / α)) +
        2 * Real.log (1 / α) ≤
      finiteThreshold L α := by
  rw [finiteThreshold_def]
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL55 : (55 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLm1_le : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.sub_le L 1
  have hlog_nn : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg ((one_le_div hα0).mpr hα1.le)
  have hsqrt_mono : Real.sqrt (((L - 1 : ℕ) : ℝ) * Real.log (1 / α)) ≤
      Real.sqrt ((L : ℝ) * Real.log (1 / α)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hLm1_le hlog_nn)
  have hstep : ((L - 1 : ℕ) : ℝ) + 2 * Real.sqrt (((L - 1 : ℕ) : ℝ) * Real.log (1 / α)) +
      2 * Real.log (1 / α) ≤
      (L : ℝ) + 2 * Real.sqrt ((L : ℝ) * Real.log (1 / α)) + 2 * Real.log (1 / α) := by
    linarith
  refine hstep.trans ?_
  suffices h : 2 * Real.sqrt ((L : ℝ) * Real.log (1 / α)) + 2 * Real.log (1 / α) ≤
      Real.sqrt (2 * (L : ℝ) / α) by linarith
  have hsLA : 0 < Real.sqrt ((L : ℝ) / α) := Real.sqrt_pos.mpr (div_pos hLpos hα0)
  have hA : Real.sqrt (α * Real.log (1 / α)) ≤ Real.sqrt ((Real.exp 1)⁻¹) :=
    Real.sqrt_le_sqrt (mul_log_inv_le_inv_exp hα0)
  have hB : Real.sqrt (α / (L : ℝ)) * Real.log (1 / α) ≤ 2 / (Real.exp 1 * Real.sqrt (L : ℝ)) := by
    rw [Real.sqrt_div hα0.le]
    have hmul := div_le_div_of_nonneg_right (sqrt_mul_log_inv_le_two_div_exp hα0)
      (Real.sqrt_nonneg (L : ℝ))
    calc Real.sqrt α / Real.sqrt (L : ℝ) * Real.log (1 / α)
        = (Real.sqrt α * Real.log (1 / α)) / Real.sqrt (L : ℝ) := by ring
      _ ≤ (2 / Real.exp 1) / Real.sqrt (L : ℝ) := hmul
      _ = 2 / (Real.exp 1 * Real.sqrt (L : ℝ)) := by ring
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hnum1 : Real.sqrt ((Real.exp 1)⁻¹) ≤ 607 / 1000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [inv_le_iff_one_le_mul₀ he_pos]
    nlinarith
  have hnum2 : 2 / (Real.exp 1 * Real.sqrt (L : ℝ)) ≤ 1 / 10 := by
    have hsq : (20 : ℝ) ^ 2 ≤ (Real.exp 1 * Real.sqrt (L : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLpos.le]
      nlinarith
    have hpos_prod : 0 < Real.exp 1 * Real.sqrt (L : ℝ) :=
      mul_pos he_pos (Real.sqrt_pos.mpr hLpos)
    have h20 : (20 : ℝ) ≤ Real.exp 1 * Real.sqrt (L : ℝ) := by nlinarith
    rw [div_le_div_iff₀ hpos_prod (by norm_num : (0 : ℝ) < 10)]
    linarith
  have hnum3 : (607 : ℝ) / 1000 + 1 / 10 ≤ 1 / Real.sqrt 2 := by
    have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [le_div_iff₀ hs2_pos]
    have hsq : ((707 : ℝ) / 1000 * Real.sqrt 2) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 707 / 1000) hs2_pos.le]
  have hcomb : Real.sqrt (α * Real.log (1 / α)) +
      Real.sqrt (α / (L : ℝ)) * Real.log (1 / α) ≤ 1 / Real.sqrt 2 :=
    (add_le_add hA hB).trans ((add_le_add hnum1 hnum2).trans hnum3)
  have hmul_pos := mul_le_mul_of_nonneg_left hcomb (mul_nonneg two_pos.le hsLA.le)
  have hlhs1 : 2 * Real.sqrt ((L : ℝ) / α) * Real.sqrt (α * Real.log (1 / α)) =
      2 * Real.sqrt ((L : ℝ) * Real.log (1 / α)) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hLpos.le hα0.le)]
    congr 2
    field_simp [hα0.ne']
  have hlhs2 : 2 * Real.sqrt ((L : ℝ) / α) * (Real.sqrt (α / (L : ℝ)) * Real.log (1 / α)) =
      2 * Real.log (1 / α) := by
    have hprod : Real.sqrt ((L : ℝ) / α) * Real.sqrt (α / (L : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hLpos.le hα0.le)]
      have hdiv : (L : ℝ) / α * (α / (L : ℝ)) = 1 := by field_simp [hα0.ne', hLpos.ne']
      rw [hdiv, Real.sqrt_one]
    calc 2 * Real.sqrt ((L : ℝ) / α) * (Real.sqrt (α / (L : ℝ)) * Real.log (1 / α))
        = 2 * (Real.sqrt ((L : ℝ) / α) * Real.sqrt (α / (L : ℝ))) * Real.log (1 / α) := by ring
      _ = 2 * 1 * Real.log (1 / α) := by rw [hprod]
      _ = 2 * Real.log (1 / α) := by ring
  have hrhs : 2 * Real.sqrt ((L : ℝ) / α) * (1 / Real.sqrt 2) = Real.sqrt (2 * (L : ℝ) / α) := by
    have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff (Real.sqrt_ne_zero'.mpr two_pos), Real.mul_self_sqrt (by norm_num)]
    calc 2 * Real.sqrt ((L : ℝ) / α) * (1 / Real.sqrt 2)
        = (2 / Real.sqrt 2) * Real.sqrt ((L : ℝ) / α) := by ring
      _ = Real.sqrt 2 * Real.sqrt ((L : ℝ) / α) := by rw [h2]
      _ = Real.sqrt (2 * ((L : ℝ) / α)) := (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _).symm
      _ = Real.sqrt (2 * (L : ℝ) / α) := by rw [mul_div_assoc']
  linarith [hmul_pos]

/-- Proposition 2 threshold comparison (`propo: compare`): for `55 ≤ L` and `α ∈ (0, 1)`,
`chiSqQuantile L α ≤ finiteThreshold L α`. -/
theorem chiSqQuantile_le_finiteThreshold {L : ℕ} (hL : 55 ≤ L) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    chiSqQuantile L α ≤ finiteThreshold L α := by
  rw [chiSqQuantile_def]
  exact (Statistics.quantile_chiSquaredMeasure_nat_le (L - 1) hα.1 hα.2).trans
    (chiSq_upper_le_finiteThreshold hL hα)

/-- Proposition 2 (`propo: compare`): for `55 ≤ L`, `α ∈ (0, 1)`, and nonempty `fDivBallPos f L τ`,
whenever `phiFinite f n α τ V = 1` we also have `phiAsym f n α τ V = 1`. -/
theorem phiFinite_eq_one_imp_phiAsym_eq_one {f : ℝ → ℝ} {n L : ℕ} (hL : 55 ≤ L)
    {α τ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hne : (fDivBallPos f L τ).Nonempty)
    (V : Fin L → ℕ) (h : phiFinite f n α τ V = 1) :
    phiAsym f n α τ V = 1 := by
  rw [phiFinite_eq_one_iff] at h
  rw [phiAsym_eq_one_iff]
  exact (chiSqQuantile_le_finiteThreshold hL hα).trans (h.trans (uFinite_le_uAsym hne))

/-- Pointwise dominance form of Proposition 2: `phiFinite f n α τ V ≤ phiAsym f n α τ V` for
`55 ≤ L`, `α ∈ (0, 1)`, and nonempty `fDivBallPos f L τ`. -/
theorem phiFinite_le_phiAsym {f : ℝ → ℝ} {n L : ℕ} (hL : 55 ≤ L)
    {α τ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hne : (fDivBallPos f L τ).Nonempty)
    (V : Fin L → ℕ) :
    phiFinite f n α τ V ≤ phiAsym f n α τ V := by
  rw [phiFinite_def]
  split_ifs with h
  · have h1 : phiFinite f n α τ V = 1 := by rw [phiFinite_eq_one_iff]; exact h
    rw [phiFinite_eq_one_imp_phiAsym_eq_one hL hα hne V h1]
  · exact Nat.zero_le _

/-! ### Section 2: Type I Error Control (Theorems 2 & 4) -/

private lemma objAsym_eq_pearsonChiSq {L : ℕ} (n : ℕ) (V : Fin L → ℕ) (q : Fin L → ℝ) :
    objAsym n V q = Statistics.pearsonChiSq n q V := by
  rw [objAsym_def, Statistics.pearsonChiSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [inv_mul_eq_div, div_div, mul_comm (q ℓ) (n : ℝ)]

private lemma sum_coe_weights_eq_one {L : ℕ} (q : StdSimplex ℝ≥0 (Fin L)) :
    ∑ ℓ : Fin L, (q.weights ℓ : ℝ) = 1 := by
  exact_mod_cast q.total_of_fintype

private lemma measureReal_preimage_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {L : ℕ} {P : Measure Ω} {μ : Measure (Fin L → ℕ)} {V : Ω → Fin L → ℕ}
    (hV : HasLaw V μ P) (S : Set (Fin L → ℕ)) :
    P.real (V ⁻¹' S) = μ.real S := by
  have h := hV.measureReal_eq (p := fun x => x ∈ S) MeasurableSet.of_discrete
  simpa only [Set.preimage, Set.ofPred_mem_eq] using h

/-- Finite-sample multinomial Type I error bound (Theorem 2 / Theorem 4 finite-sample core):
for `1 ≤ n`, `1 ≤ L`, `0 < α ≤ 1`, and `q ∈ fDivBall f L τ`, the rejection probability of
`phiFinite` under `multinomialMeasure n q` is at most `α`. -/
theorem multinomial_finite_size_le {f : ℝ → ℝ} {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (q : StdSimplex ℝ≥0 (Fin L))
    (hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBall f L τ) :
    (TauCeti.Probability.multinomialMeasure n q).real {V | phiFinite f n α τ V = 1} ≤ α := by
  let μ := TauCeti.Probability.multinomialMeasure n q
  have _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
  let S_sum : Set (Fin L → ℕ) := {V | ∑ ℓ : Fin L, V ℓ = n}
  have hsum_one : μ S_sum = 1 := TauCeti.Probability.multinomialMeasure_sum_eq n q
  have hcomp_zero : μ.real S_sumᶜ = 0 := by
    rw [measureReal_def, measure_compl MeasurableSet.of_discrete (measure_ne_top μ _),
      hsum_one, measure_univ, tsub_self, ENNReal.toReal_zero]
  let A : Set (Fin L → ℕ) := {V | phiFinite f n α τ V = 1}
  have hsplit : μ.real A ≤ μ.real (A ∩ S_sum) := by
    calc μ.real A
        ≤ μ.real ((A ∩ S_sum) ∪ S_sumᶜ) := measureReal_mono fun V hV => by
            by_cases hS : V ∈ S_sum
            · exact Or.inl ⟨hV, hS⟩
            · exact Or.inr hS
      _ ≤ μ.real (A ∩ S_sum) + μ.real S_sumᶜ := measureReal_union_le _ _
      _ = μ.real (A ∩ S_sum) := by rw [hcomp_zero, add_zero]
  let c : Fin L → ℝ := fun ℓ => max (q.weights ℓ : ℝ) (1 / (Fintype.card (Fin L) : ℝ))
  let B : Set (Fin L → ℕ) :=
    {V | (n : ℝ) * Real.sqrt ((2 / α) * ∑ ℓ : Fin L, ((q.weights ℓ : ℝ) / c ℓ) ^ 2) ≤
      Statistics.truncatedChiSq n (fun ℓ => (q.weights ℓ : ℝ)) c V}
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : ∀ ℓ : Fin L, 0 < c ℓ := fun ℓ => by
    dsimp [c]
    simp only [Fintype.card_fin]
    exact lt_of_lt_of_le (div_pos one_pos hLpos) (le_max_right _ _)
  have hc_ge_inv : ∀ ℓ : Fin L, (L : ℝ)⁻¹ ≤ c ℓ := fun ℓ => by
    dsimp [c]
    simp only [Fintype.card_fin, one_div]
    exact le_max_right _ _
  have hc_le_add : ∀ ℓ : Fin L, c ℓ ≤ (q.weights ℓ : ℝ) + (L : ℝ)⁻¹ := fun ℓ => by
    dsimp [c]
    simp only [Fintype.card_fin, one_div]
    exact max_le (le_add_of_nonneg_right (inv_nonneg.mpr hLpos.le))
      (le_add_of_nonneg_left (NNReal.coe_nonneg _))
  have hsub : A ∩ S_sum ⊆ B := by
    intro V ⟨hVA, hVS⟩
    simp only [A, Set.mem_ofPred_eq, phiFinite_eq_one_iff, finiteThreshold_def] at hVA
    simp only [S_sum, Set.mem_ofPred_eq] at hVS
    simp only [B, Set.mem_ofPred_eq]
    have hu : uFinite f n τ V ≤ objFinite n V (fun ℓ => (q.weights ℓ : ℝ)) :=
      uFinite_le_objFinite hq
    have hobj_le : objFinite n V (fun ℓ => (q.weights ℓ : ℝ)) ≤
        (n : ℝ)⁻¹ * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * (q.weights ℓ : ℝ)) ^ 2 / c ℓ := by
      rw [objFinite_def]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnpos.le)
      exact Finset.sum_le_sum fun ℓ _ =>
        div_le_div_of_nonneg_left (sq_nonneg _) (hc_pos ℓ) (hc_le_add ℓ)
    have h1 : (L : ℝ) + Real.sqrt (2 * (L : ℝ) / α) ≤
        (n : ℝ)⁻¹ * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * (q.weights ℓ : ℝ)) ^ 2 / c ℓ :=
      hVA.trans (hu.trans hobj_le)
    have h2 : (n : ℝ) * (L : ℝ) + (n : ℝ) * Real.sqrt (2 * (L : ℝ) / α) ≤
        ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * (q.weights ℓ : ℝ)) ^ 2 / c ℓ := by
      have := mul_le_mul_of_nonneg_left h1 hnpos.le
      rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul] at this
    have hVsum : ∑ ℓ : Fin L, (V ℓ : ℝ) / c ℓ ≤ (n : ℝ) * (L : ℝ) := by
      calc ∑ ℓ : Fin L, (V ℓ : ℝ) / c ℓ
          ≤ ∑ ℓ : Fin L, (V ℓ : ℝ) / (L : ℝ)⁻¹ :=
            Finset.sum_le_sum fun ℓ _ =>
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (inv_pos.mpr hLpos) (hc_ge_inv ℓ)
        _ = (L : ℝ) * ∑ ℓ : Fin L, (V ℓ : ℝ) := by
            simp_rw [div_inv_eq_mul, mul_comm _ (L : ℝ), ← Finset.mul_sum]
        _ = (n : ℝ) * (L : ℝ) := by
            have : (∑ ℓ : Fin L, (V ℓ : ℝ)) = (n : ℝ) := by exact_mod_cast hVS
            rw [this, mul_comm]
    have htrunc : (n : ℝ) * Real.sqrt (2 * (L : ℝ) / α) ≤
        Statistics.truncatedChiSq n (fun ℓ => (q.weights ℓ : ℝ)) c V := by
      rw [Statistics.truncatedChiSq_def]
      simp_rw [sub_div, Finset.sum_sub_distrib]
      linarith
    have hS2 : ∑ ℓ : Fin L, ((q.weights ℓ : ℝ) / c ℓ) ^ 2 ≤ (L : ℝ) := by
      have hterm : ∀ ℓ : Fin L, ((q.weights ℓ : ℝ) / c ℓ) ^ 2 ≤ 1 := fun ℓ => by
        have hqle : (q.weights ℓ : ℝ) / c ℓ ≤ 1 :=
          (div_le_one (hc_pos ℓ)).mpr (by dsimp [c]; exact le_max_left _ _)
        have hqnn : 0 ≤ (q.weights ℓ : ℝ) / c ℓ := div_nonneg (NNReal.coe_nonneg _) (hc_pos ℓ).le
        nlinarith
      calc ∑ ℓ : Fin L, ((q.weights ℓ : ℝ) / c ℓ) ^ 2
          ≤ ∑ _ℓ : Fin L, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ => hterm ℓ
        _ = (L : ℝ) := by simp
    have hsqrt_le : (n : ℝ) * Real.sqrt ((2 / α) * ∑ ℓ : Fin L, ((q.weights ℓ : ℝ) / c ℓ) ^ 2) ≤
        (n : ℝ) * Real.sqrt (2 * (L : ℝ) / α) := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hnpos.le
      calc (2 / α) * ∑ ℓ : Fin L, ((q.weights ℓ : ℝ) / c ℓ) ^ 2
          ≤ (2 / α) * (L : ℝ) := mul_le_mul_of_nonneg_left hS2 (div_nonneg two_pos.le hα₀.le)
        _ = 2 * (L : ℝ) / α := by ring
    exact hsqrt_le.trans htrunc
  exact hsplit.trans ((measureReal_mono hsub).trans
    (Statistics.measureReal_truncatedChiSq_max_ge_le hn q hα₀ hα₁))

/-- Asymptotic multinomial Type I error bound (Theorem 2 / Theorem 4 asymptotic core):
for `2 ≤ L`, `0 < α < 1`, and `q ∈ fDivBallPos f L τ`, the limsup rejection probability of
`phiAsym` under `multinomialMeasure n q` is at most `α`. -/
theorem multinomial_asym_size_le {f : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (q : StdSimplex ℝ≥0 (Fin L))
    (hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBallPos f L τ) :
    Filter.limsup (fun n => (TauCeti.Probability.multinomialMeasure n q).real
      {V | phiAsym f n α τ V = 1}) atTop ≤ α := by
  have hq_pos : ∀ ℓ, 0 < q.weights ℓ := fun ℓ => by
    rw [mem_fDivBallPos_iff] at hq
    exact NNReal.coe_pos.mp (hq.2 ℓ)
  have hmono : ∀ n : ℕ,
      (TauCeti.Probability.multinomialMeasure n q).real {V | phiAsym f n α τ V = 1} ≤
        (TauCeti.Probability.multinomialMeasure n q).real
          {V | (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).quantile (1 - α) ≤
            Statistics.pearsonChiSq n (fun ℓ => (q.weights ℓ : ℝ)) V} := by
    intro n
    have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
    refine measureReal_mono (h₂ := measure_ne_top _ _) fun V hV => ?_
    simp only [Set.mem_ofPred_eq, phiAsym_eq_one_iff, chiSqQuantile_def] at hV ⊢
    exact hV.trans ((uAsym_le_objAsym hq).trans_eq (objAsym_eq_pearsonChiSq n V _))
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n => (TauCeti.Probability.multinomialMeasure n q).real
        {V | phiAsym f n α τ V = 1}) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun _ => measureReal_nonneg
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n => (TauCeti.Probability.multinomialMeasure n q).real
        {V | (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).quantile (1 - α) ≤
          Statistics.pearsonChiSq n (fun ℓ => (q.weights ℓ : ℝ)) V}) :=
    Filter.isBoundedUnder_of_eventually_le <| Filter.Eventually.of_forall fun n => by
      have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
      exact measureReal_le_one
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hmono) hcobdd hbdd).trans
    (Statistics.limsup_measureReal_pearsonChiSq_ge_quantile_le hL q hq_pos hα₀ hα₁)

/-- Theorems 2 & 4 (finite-sample size control on an arbitrary probability space):
for any random bin-count vector `V` with `HasLaw V (multinomialMeasure n q) P` whose nominal
probabilities satisfy the discretization bound `(1 / L) ∑ f(L q_ℓ) ≤ expectedBernFDiv f P_X η ηHat`
and the null hypothesis `expectedBernFDiv f P_X η ηHat ≤ τ`, `P(phiFinite = 1) ≤ α`. -/
theorem grasp_finite_size_control {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} {P_X : Measure 𝒳} {f : ℝ → ℝ} {η ηHat : 𝒳 → ℝ}
    {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {q : StdSimplex ℝ≥0 (Fin L)} {V : Ω → Fin L → ℕ}
    (hV : HasLaw V (TauCeti.Probability.multinomialMeasure n q) P)
    (hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat)
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ) :
    P.real {ω | phiFinite f n α τ (V ω) = 1} ≤ α := by
  have hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBall f L τ := by
    rw [mem_fDivBall_iff]
    exact ⟨fun ℓ => NNReal.coe_nonneg _, sum_coe_weights_eq_one q, hdisc.trans hnull⟩
  have hpre : P.real {ω | phiFinite f n α τ (V ω) = 1} =
      (TauCeti.Probability.multinomialMeasure n q).real {V' | phiFinite f n α τ V' = 1} :=
    measureReal_preimage_eq_of_hasLaw hV {V' | phiFinite f n α τ V' = 1}
  rw [hpre]
  exact multinomial_finite_size_le hn hL hα₀ hα₁ q hq

/-- Theorems 2 & 4 (asymptotic size control on arbitrary probability spaces):
for any sequence `V n` with `HasLaw (V n) (multinomialMeasure n q) (P n)` having
`∀ ℓ, 0 < q.weights ℓ` and satisfying `(1 / L) ∑ f(L q_ℓ) ≤ expectedBernFDiv f P_X η ηHat ≤ τ`,
`limsup_{n → ∞} P_n(phiAsym = 1) ≤ α`. -/
theorem grasp_asym_size_control {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    {f : ℝ → ℝ} {η ηHat : 𝒳 → ℝ} {L : ℕ} (hL : 2 ≤ L) {α τ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) {q : StdSimplex ℝ≥0 (Fin L)}
    (hq_pos : ∀ ℓ, 0 < q.weights ℓ) {V : ∀ n, Ω n → Fin L → ℕ}
    (hV : ∀ n, HasLaw (V n) (TauCeti.Probability.multinomialMeasure n q) (P n))
    (hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat)
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ) :
    Filter.limsup (fun n => (P n).real {ω | phiAsym f n α τ (V n ω) = 1}) atTop ≤ α := by
  have hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBallPos f L τ := by
    rw [mem_fDivBallPos_iff, mem_fDivBall_iff]
    exact ⟨⟨fun ℓ => NNReal.coe_nonneg _, sum_coe_weights_eq_one q, hdisc.trans hnull⟩,
      fun ℓ => NNReal.coe_pos.mpr (hq_pos ℓ)⟩
  have heq : (fun n => (P n).real {ω | phiAsym f n α τ (V n ω) = 1}) =
      fun n => (TauCeti.Probability.multinomialMeasure n q).real {V' | phiAsym f n α τ V' = 1} := by
    ext n
    exact measureReal_preimage_eq_of_hasLaw (hV n) {V' | phiAsym f n α τ V' = 1}
  rw [heq]
  exact multinomial_asym_size_le hL hα₀ hα₁ q hq

/-! ### Section 3: P-Value Super-Uniformity -/

/-- For `1 ≤ L`, the finite-sample $p$-value `pValFinite` is strictly positive. -/
theorem pValFinite_pos (f : ℝ → ℝ) {n L : ℕ} (hL : 1 ≤ L) (τ : ℝ) (V : Fin L → ℕ) :
    0 < pValFinite f n τ V := by
  rw [pValFinite_def]
  split_ifs with h
  · exact one_pos
  · have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : 0 < uFinite f n τ V - (L : ℝ) := sub_pos.mpr (lt_of_not_ge h)
    exact lt_min one_pos (div_pos (mul_pos two_pos hLpos) (sq_pos_of_pos hsub))

/-- Rejection equivalence for `pValFinite` at any `t ∈ (0, 1)`:
`pValFinite f n τ V ≤ t ↔ finiteThreshold L t ≤ uFinite f n τ V`. -/
theorem pValFinite_le_iff (f : ℝ → ℝ) {n L : ℕ} (hL : 1 ≤ L) (τ : ℝ) (V : Fin L → ℕ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pValFinite f n τ V ≤ t ↔ finiteThreshold L t ≤ uFinite f n τ V := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (2 * (L : ℝ) / t) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hLpos) ht.1)
  rw [pValFinite_def, finiteThreshold_def]
  constructor
  · intro h
    split_ifs at h with hu
    · linarith [ht.2]
    · have hsub : 0 < uFinite f n τ V - (L : ℝ) := sub_pos.mpr (lt_of_not_ge hu)
      have hmin : 2 * (L : ℝ) / (uFinite f n τ V - (L : ℝ)) ^ 2 ≤ t := by
        rcases le_total 1 (2 * (L : ℝ) / (uFinite f n τ V - (L : ℝ)) ^ 2) with h1 | h1
        · rw [min_eq_left h1] at h; linarith [ht.2]
        · rwa [min_eq_right h1] at h
      have hsq : 2 * (L : ℝ) / t ≤ (uFinite f n τ V - (L : ℝ)) ^ 2 := by
        rw [div_le_iff₀ ht.1]
        rw [div_le_iff₀ (sq_pos_of_pos hsub)] at hmin
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hsub.le] at hrt
      linarith
  · intro h
    have hgt : ¬ (uFinite f n τ V ≤ (L : ℝ)) := by linarith
    rw [ite_eq_right_iff.mpr (fun hu => absurd hu hgt)]
    have hsub : 0 < uFinite f n τ V - (L : ℝ) := sub_pos.mpr (lt_of_not_ge hgt)
    have hrt : Real.sqrt (2 * (L : ℝ) / t) ≤ uFinite f n τ V - (L : ℝ) := by linarith
    have hsq : 2 * (L : ℝ) / t ≤ (uFinite f n τ V - (L : ℝ)) ^ 2 := by
      have := mul_self_le_mul_self hsqrt_pos.le hrt
      rwa [Real.mul_self_sqrt (div_nonneg (mul_nonneg two_pos.le hLpos.le) ht.1.le), ← sq] at this
    have hdiv : 2 * (L : ℝ) / (uFinite f n τ V - (L : ℝ)) ^ 2 ≤ t := by
      rw [div_le_iff₀ (sq_pos_of_pos hsub)]
      rw [div_le_iff₀ ht.1] at hsq
      linarith
    exact min_le_of_right_le hdiv

/-- Finite-sample super-uniformity of `pValFinite` (Section 3.4, Equation (661)):
for `1 ≤ n`, `1 ≤ L`, `t ∈ [0, 1]`, and `q ∈ fDivBall f L τ`,
`P(pValFinite f n τ V ≤ t) ≤ t`. -/
theorem pValFinite_superuniform {f : ℝ → ℝ} {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (τ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (q : StdSimplex ℝ≥0 (Fin L))
    (hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBall f L τ) :
    (TauCeti.Probability.multinomialMeasure n q).real {V | pValFinite f n τ V ≤ t} ≤ t := by
  have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hempty : {V : Fin L → ℕ | pValFinite f n τ V ≤ 0} = ∅ := by
      ext V
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact pValFinite_pos f hL τ V
    rw [hempty, measureReal_empty]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact measureReal_le_one
    · have hset : {V : Fin L → ℕ | pValFinite f n τ V ≤ t} = {V | phiFinite f n t τ V = 1} := by
        ext V
        simp only [Set.mem_ofPred_eq, phiFinite_eq_one_iff]
        exact pValFinite_le_iff f hL τ V ⟨ht0, ht1⟩
      rw [hset]
      exact multinomial_finite_size_le hn hL ht0 ht1.le q hq

/-- Arbitrary-space (`HasLaw`) form of finite-sample super-uniformity for `pValFinite`. -/
theorem grasp_pValFinite_superuniform {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} {P_X : Measure 𝒳} {f : ℝ → ℝ} {η ηHat : 𝒳 → ℝ}
    {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {τ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {q : StdSimplex ℝ≥0 (Fin L)} {V : Ω → Fin L → ℕ}
    (hV : HasLaw V (TauCeti.Probability.multinomialMeasure n q) P)
    (hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat)
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ) :
    P.real {ω | pValFinite f n τ (V ω) ≤ t} ≤ t := by
  have hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBall f L τ := by
    rw [mem_fDivBall_iff]
    exact ⟨fun ℓ => NNReal.coe_nonneg _, sum_coe_weights_eq_one q, hdisc.trans hnull⟩
  have hpre : P.real {ω | pValFinite f n τ (V ω) ≤ t} =
      (TauCeti.Probability.multinomialMeasure n q).real {V' | pValFinite f n τ V' ≤ t} :=
    measureReal_preimage_eq_of_hasLaw hV {V' | pValFinite f n τ V' ≤ t}
  rw [hpre]
  exact pValFinite_superuniform hn hL τ ht q hq

/-- For `2 ≤ L`, the asymptotic $p$-value `pValAsym` is strictly positive. -/
theorem pValAsym_pos (f : ℝ → ℝ) {n L : ℕ} (hL : 2 ≤ L) (τ : ℝ) (V : Fin L → ℕ) :
    0 < pValAsym f n τ V := by
  rw [pValAsym_def]
  have hk_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk_pos]
  exact sub_pos.mpr (TauCeti.Probability.cdf_gammaMeasure_lt_one (half_pos hk_pos)
    one_half_pos (uAsym f n τ V))

/-- Rejection equivalence for `pValAsym` at any `t ∈ (0, 1)`:
`pValAsym f n τ V ≤ t ↔ chiSqQuantile L t ≤ uAsym f n τ V`. -/
theorem pValAsym_le_iff (f : ℝ → ℝ) {n L : ℕ} (τ : ℝ) (V : Fin L → ℕ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pValAsym f n τ V ≤ t ↔ chiSqQuantile L t ≤ uAsym f n τ V := by
  rw [pValAsym_def, chiSqQuantile_def]
  have h1 : 1 - cdf (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)) (uAsym f n τ V) ≤ t ↔
      1 - t ≤ cdf (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)) (uAsym f n τ V) := by
    constructor <;> intro h <;> linarith
  rw [h1, MeasureTheory.Measure.quantile_le_iff _ (by linarith [ht.2]) (by linarith [ht.1])]

/-- Asymptotic super-uniformity of `pValAsym` (Section 3.4, Equation (662)):
for `2 ≤ L`, `t ∈ [0, 1]`, and `q ∈ fDivBallPos f L τ`,
`limsup_{n → ∞} P(pValAsym f n τ V ≤ t) ≤ t`. -/
theorem pValAsym_superuniform {f : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    (τ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (q : StdSimplex ℝ≥0 (Fin L))
    (hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBallPos f L τ) :
    Filter.limsup (fun n => (TauCeti.Probability.multinomialMeasure n q).real
      {V | pValAsym f n τ V ≤ t}) atTop ≤ t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hzero : (fun n => (TauCeti.Probability.multinomialMeasure n q).real
        {V | pValAsym f n τ V ≤ 0}) = fun _ => 0 := by
      ext n
      have hempty : {V : Fin L → ℕ | pValAsym f n τ V ≤ 0} = ∅ := by
        ext V
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact pValAsym_pos f hL τ V
      rw [hempty, measureReal_empty]
    rw [hzero, limsup_const]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · refine Filter.limsup_le_of_le
        (Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun _ => measureReal_nonneg) ?_
      refine Filter.Eventually.of_forall fun n => ?_
      have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
      exact measureReal_le_one
    · have heq : (fun n => (TauCeti.Probability.multinomialMeasure n q).real
          {V | pValAsym f n τ V ≤ t}) =
          fun n => (TauCeti.Probability.multinomialMeasure n q).real
            {V | phiAsym f n t τ V = 1} := by
        ext n
        congr 1
        ext V
        simp only [Set.mem_ofPred_eq, phiAsym_eq_one_iff]
        exact pValAsym_le_iff f τ V ⟨ht0, ht1⟩
      rw [heq]
      exact multinomial_asym_size_le hL ht0 ht1 q hq

/-- Arbitrary-space (`HasLaw`) form of asymptotic super-uniformity for `pValAsym`. -/
theorem grasp_pValAsym_superuniform {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    {f : ℝ → ℝ} {η ηHat : 𝒳 → ℝ} {L : ℕ} (hL : 2 ≤ L) {τ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {q : StdSimplex ℝ≥0 (Fin L)} (hq_pos : ∀ ℓ, 0 < q.weights ℓ) {V : ∀ n, Ω n → Fin L → ℕ}
    (hV : ∀ n, HasLaw (V n) (TauCeti.Probability.multinomialMeasure n q) (P n))
    (hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat)
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ) :
    Filter.limsup (fun n => (P n).real {ω | pValAsym f n τ (V n ω) ≤ t}) atTop ≤ t := by
  have hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBallPos f L τ := by
    rw [mem_fDivBallPos_iff, mem_fDivBall_iff]
    exact ⟨⟨fun ℓ => NNReal.coe_nonneg _, sum_coe_weights_eq_one q, hdisc.trans hnull⟩,
      fun ℓ => NNReal.coe_pos.mpr (hq_pos ℓ)⟩
  have heq : (fun n => (P n).real {ω | pValAsym f n τ (V n ω) ≤ t}) =
      fun n => (TauCeti.Probability.multinomialMeasure n q).real
        {V' | pValAsym f n τ V' ≤ t} := by
    ext n
    exact measureReal_preimage_eq_of_hasLaw (hV n) {V' | pValAsym f n τ V' ≤ t}
  rw [heq]
  exact pValAsym_superuniform hL τ ht q hq

/-! ### Section 4: One-Sided Confidence Intervals (Proposition 4 / `propo: CI`) -/

/-- Boundedness above of the feasible set for `tauFinite` when `f` is continuous on `[0, L]`
and `∑ ℓ, V ℓ = n` (`1 ≤ n`, `1 ≤ L`, `0 < α`). -/
theorem bddAbove_tauFinite_set {f : ℝ → ℝ} {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    {α : ℝ} (_hα : 0 < α) (hf : ContinuousOn f (Icc (0 : ℝ) (L : ℝ)))
    {V : Fin L → ℕ} (hV : ∑ ℓ : Fin L, V ℓ = n) :
    BddAbove {τ : ℝ | 0 ≤ τ ∧ finiteThreshold L α ≤ uFinite f n τ V} := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf
  refine ⟨M, fun τ hτ => ?_⟩
  by_contra hnot
  have hMlt : M < τ := lt_of_not_ge hnot
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : Fin L → ℝ := fun ℓ => (V ℓ : ℝ) / (n : ℝ)
  have hp_mem : p ∈ fDivBall f L τ := by
    rw [mem_fDivBall_iff]
    refine ⟨fun ℓ => div_nonneg (Nat.cast_nonneg _) hnpos.le, ?_, ?_⟩
    · rw [← Finset.sum_div]
      have hVn : ∑ ℓ : Fin L, (V ℓ : ℝ) = (n : ℝ) := by exact_mod_cast hV
      rw [hVn, div_self hnpos.ne']
    · have hle : ∀ ℓ : Fin L, f ((L : ℝ) * p ℓ) ≤ M := fun ℓ => by
        refine hM ⟨(L : ℝ) * p ℓ, ⟨?_, ?_⟩, rfl⟩
        · exact mul_nonneg hLpos.le (div_nonneg (Nat.cast_nonneg _) hnpos.le)
        · have hVle : (V ℓ : ℝ) ≤ (n : ℝ) := by
            have h1 : V ℓ ≤ n :=
              hV ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ)
            exact_mod_cast h1
          have hp1 : p ℓ ≤ 1 := (div_le_one hnpos).mpr hVle
          nlinarith
      calc (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * p ℓ)
          ≤ (L : ℝ)⁻¹ * ∑ _ℓ : Fin L, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hle ℓ) (inv_nonneg.mpr hLpos.le)
        _ = M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
        _ ≤ τ := hMlt.le
  have hobj0 : objFinite n V p = 0 := by
    rw [objFinite_def]
    have hnum : ∀ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + (L : ℝ)⁻¹) = 0 := fun ℓ => by
      dsimp [p]
      rw [mul_div_cancel₀ _ hnpos.ne', sub_self, zero_pow two_ne_zero, zero_div]
    simp [hnum]
  have hu0 : uFinite f n τ V ≤ 0 := (uFinite_le_objFinite hp_mem).trans_eq hobj0
  have hthresh_pos : 0 < finiteThreshold L α := by
    rw [finiteThreshold_def]
    exact add_pos_of_pos_of_nonneg hLpos (Real.sqrt_nonneg _)
  linarith [hτ.2]

/-- Boundedness above of the feasible set for `tauAsym` when `f` is continuous on `[0, L]`
and `∑ ℓ, V ℓ = n` (`1 ≤ n`, `2 ≤ L`, `α ∈ (0, 1)`). -/
theorem bddAbove_tauAsym_set {f : ℝ → ℝ} {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hf : ContinuousOn f (Icc (0 : ℝ) (L : ℝ)))
    {V : Fin L → ℕ} (hV : ∑ ℓ : Fin L, V ℓ = n) :
    BddAbove {τ : ℝ | 0 ≤ τ ∧ chiSqQuantile L α ≤ uAsym f n τ V} := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf
  refine ⟨M, fun τ hτ => ?_⟩
  by_contra hnot
  have hMlt : M < τ := lt_of_not_ge hnot
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < chiSqQuantile L α := by
    rw [chiSqQuantile_def]
    have hk_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [MeasureTheory.Measure.lt_quantile_iff _ (by linarith [hα.2]) (by linarith [hα.1]),
      TauCeti.Probability.cdf_chiSquaredMeasure_eq hk_pos, zero_div,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]
    linarith [hα.2]
  let C : ℝ := ((L : ℝ) / (n : ℝ)) * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) / (L : ℝ)) ^ 2
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg hLpos.le hnpos.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let ε : ℝ := min (1 / 2) (chiSqQuantile L α / (2 * (C + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hq_pos (by positivity))
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_bound : ε * C ≤ chiSqQuantile L α / 2 := by
    have h1 : ε ≤ chiSqQuantile L α / (2 * (C + 1)) := min_le_right _ _
    have hC_lt : C < C + 1 := lt_add_one C
    calc ε * C
        ≤ (chiSqQuantile L α / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right h1 hC_nn
      _ ≤ (chiSqQuantile L α / (2 * (C + 1))) * (C + 1) :=
          mul_le_mul_of_nonneg_left hC_lt.le (div_nonneg hq_pos.le (by positivity))
      _ = chiSqQuantile L α / 2 := by field_simp [(show C + 1 ≠ 0 by positivity)]
  let p : Fin L → ℝ := fun ℓ => (1 - ε) * ((V ℓ : ℝ) / (n : ℝ)) + ε * (L : ℝ)⁻¹
  have hp_pos : ∀ ℓ, 0 < p ℓ := fun ℓ =>
    add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hε_lt_one.le) (div_nonneg (Nat.cast_nonneg _) hnpos.le))
      (mul_pos hε_pos (inv_pos.mpr hLpos))
  have hp_ge : ∀ ℓ, ε * (L : ℝ)⁻¹ ≤ p ℓ := fun ℓ =>
    le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hε_lt_one.le) (div_nonneg (Nat.cast_nonneg _) hnpos.le))
  have hp_sum : ∑ ℓ : Fin L, p ℓ = 1 := by
    have hVn : ∑ ℓ : Fin L, (V ℓ : ℝ) = (n : ℝ) := by exact_mod_cast hV
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hVn,
      div_self hnpos.ne', mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hLpos.ne']
    ring
  have hp_mem : p ∈ fDivBallPos f L τ := by
    rw [mem_fDivBallPos_iff, mem_fDivBall_iff]
    refine ⟨⟨fun ℓ => (hp_pos ℓ).le, hp_sum, ?_⟩, hp_pos⟩
    have hle : ∀ ℓ : Fin L, f ((L : ℝ) * p ℓ) ≤ M := fun ℓ => by
      refine hM ⟨(L : ℝ) * p ℓ, ⟨?_, ?_⟩, rfl⟩
      · exact mul_nonneg hLpos.le (hp_pos ℓ).le
      · have hp1 : p ℓ ≤ 1 := by
          rw [← hp_sum]
          exact Finset.single_le_sum (fun j _ => (hp_pos j).le) (Finset.mem_univ ℓ)
        nlinarith
    calc (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * p ℓ)
        ≤ (L : ℝ)⁻¹ * ∑ _ℓ : Fin L, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hle ℓ) (inv_nonneg.mpr hLpos.le)
      _ = M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
      _ ≤ τ := hMlt.le
  have hobj : objAsym n V p ≤ ε * C := by
    rw [objAsym_def]
    have hdiff : ∀ ℓ : Fin L, (V ℓ : ℝ) - (n : ℝ) * p ℓ =
        ε * ((V ℓ : ℝ) - (n : ℝ) / (L : ℝ)) := fun ℓ => by
      dsimp [p]
      have h1 : (n : ℝ) * ((1 - ε) * ((V ℓ : ℝ) / (n : ℝ)) + ε * (L : ℝ)⁻¹) =
          (1 - ε) * (V ℓ : ℝ) + ε * ((n : ℝ) / (L : ℝ)) := by
        field_simp [hnpos.ne', hLpos.ne']
      rw [h1]
      ring
    calc (n : ℝ)⁻¹ * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / p ℓ
        = (n : ℝ)⁻¹ * ∑ ℓ : Fin L, (ε ^ 2 * ((V ℓ : ℝ) - (n : ℝ) / (L : ℝ)) ^ 2) / p ℓ := by
          congr 1
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [hdiff ℓ, mul_pow]
      _ ≤ (n : ℝ)⁻¹ * ∑ ℓ : Fin L,
            (ε ^ 2 * ((V ℓ : ℝ) - (n : ℝ) / (L : ℝ)) ^ 2) / (ε * (L : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_)
            (inv_nonneg.mpr hnpos.le)
          exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_pos hε_pos (inv_pos.mpr hLpos)) (hp_ge ℓ)
      _ = ε * C := by
          dsimp [C]
          have hterm : ∀ ℓ : Fin L,
              (ε ^ 2 * ((V ℓ : ℝ) - (n : ℝ) / (L : ℝ)) ^ 2) / (ε * (L : ℝ)⁻¹) =
                (ε * (L : ℝ)) * ((V ℓ : ℝ) - (n : ℝ) / (L : ℝ)) ^ 2 := fun ℓ => by
            field_simp [hε_pos.ne', hLpos.ne']
          simp_rw [hterm, ← Finset.mul_sum]
          ring
  have hu : uAsym f n τ V < chiSqQuantile L α :=
    (uAsym_le_objAsym hp_mem).trans_lt (hobj.trans_lt (hε_bound.trans_lt (half_lt_self hq_pos)))
  linarith [hτ.2]

/-- Nonnegativity of `bernFDiv` when `f` is convex on `[0, ∞)` and `f 1 = 0`. -/
theorem bernFDiv_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf1 : f 1 = 0)
    {η ηHat : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    0 ≤ bernFDiv f η ηHat := by
  rw [bernFDiv_def]
  have h1 : 0 ≤ η / ηHat := div_nonneg hη.1 hHat.1.le
  have h2 : 0 ≤ (1 - η) / (1 - ηHat) := div_nonneg (sub_nonneg.mpr hη.2) (sub_pos.mpr hHat.2).le
  have hconv := hf.2 h1 h2 hHat.1.le (sub_pos.mpr hHat.2).le (by ring)
  have harg : ηHat * (η / ηHat) + (1 - ηHat) * ((1 - η) / (1 - ηHat)) = 1 := by
    have hHat0 : ηHat ≠ 0 := hHat.1.ne'
    have hHat1 : 1 - ηHat ≠ 0 := (sub_pos.mpr hHat.2).ne'
    field_simp [hHat0, hHat1]
    ring
  simp only [smul_eq_mul] at hconv
  rw [harg, hf1] at hconv
  exact hconv

/-- Nonnegativity of `expectedBernFDiv` when `f` is convex on `[0, ∞)` and `f 1 = 0`. -/
theorem expectedBernFDiv_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf1 : f 1 = 0)
    (η ηHat : 𝒳 → ℝ) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ expectedBernFDiv f P_X η ηHat := by
  rw [expectedBernFDiv_def]
  exact integral_nonneg fun x => bernFDiv_nonneg hf hf1 (hη x) (hHat x)

/-- Multinomial-law finite-sample coverage for `tauFinite` (Proposition 4 / `propo: CI`):
for `1 ≤ n`, `1 ≤ L`, `0 < α ≤ 1`, `0 ≤ τ₀`, and `q ∈ fDivBall f L τ₀`,
`P(tauFinite f n α V ≤ τ₀) ≥ 1 - α`. -/
theorem propo_CI_finite_multinomial {f : ℝ → ℝ} {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    {α τ₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hτ₀ : 0 ≤ τ₀)
    (q : StdSimplex ℝ≥0 (Fin L)) (hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBall f L τ₀) :
    1 - α ≤ (TauCeti.Probability.multinomialMeasure n q).real
      {V | tauFinite f n α V ≤ τ₀} := by
  let μ := TauCeti.Probability.multinomialMeasure n q
  have _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
  have hsub : {V : Fin L → ℕ | τ₀ < tauFinite f n α V} ⊆ {V | phiFinite f n α τ₀ V = 1} := by
    intro V hV
    simp only [Set.mem_ofPred_eq, tauFinite_def] at hV
    simp only [Set.mem_ofPred_eq, phiFinite_eq_one_iff]
    let S : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ finiteThreshold L α ≤ uFinite f n τ V}
    have hSne : S.Nonempty := by
      by_contra h
      have hs := Set.not_nonempty_iff_eq_empty.mp h
      change S = ∅ at hs
      change τ₀ < sSup S at hV
      rw [hs, Real.sSup_empty] at hV
      linarith
    have hSbdd : BddAbove S := by
      by_contra h
      change τ₀ < sSup S at hV
      rw [Real.sSup_of_not_bddAbove h] at hV
      linarith
    obtain ⟨τ, hτS, hτgt⟩ := exists_lt_of_lt_csSup hSne hV
    have hanti := uFinite_antitone_tau n V hτgt.le ⟨_, hq⟩
    exact hτS.2.trans hanti
  have hcomp : {V : Fin L → ℕ | tauFinite f n α V ≤ τ₀} =
      {V : Fin L → ℕ | τ₀ < tauFinite f n α V}ᶜ := by
    ext V; simp
  have hbad : μ.real {V | τ₀ < tauFinite f n α V} ≤ α :=
    (measureReal_mono hsub).trans (multinomial_finite_size_le hn hL hα₀ hα₁ q hq)
  rw [hcomp, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  linarith

/-- Proposition 4 (`propo: CI`, finite-sample one-sided CI):
for any `V` with `HasLaw V (multinomialMeasure n q) P`, under the discretization bound and
nonnegative population divergence `τ₀ = expectedBernFDiv f P_X η ηHat`,
`P(tauFinite f n α V ≤ τ₀) ≥ 1 - α`. -/
theorem propo_CI_finite {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} {P_X : Measure 𝒳} {f : ℝ → ℝ} {η ηHat : 𝒳 → ℝ}
    {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {q : StdSimplex ℝ≥0 (Fin L)} {V : Ω → Fin L → ℕ}
    (hV : HasLaw V (TauCeti.Probability.multinomialMeasure n q) P)
    (hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat)
    (hτ₀ : 0 ≤ expectedBernFDiv f P_X η ηHat) :
    1 - α ≤ P.real {ω | tauFinite f n α (V ω) ≤ expectedBernFDiv f P_X η ηHat} := by
  have hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBall f L (expectedBernFDiv f P_X η ηHat) := by
    rw [mem_fDivBall_iff]
    exact ⟨fun ℓ => NNReal.coe_nonneg _, sum_coe_weights_eq_one q, hdisc⟩
  have hpre : P.real {ω | tauFinite f n α (V ω) ≤ expectedBernFDiv f P_X η ηHat} =
      (TauCeti.Probability.multinomialMeasure n q).real
        {V' | tauFinite f n α V' ≤ expectedBernFDiv f P_X η ηHat} :=
    measureReal_preimage_eq_of_hasLaw hV
      {V' | tauFinite f n α V' ≤ expectedBernFDiv f P_X η ηHat}
  rw [hpre]
  exact propo_CI_finite_multinomial hn hL hα₀ hα₁ hτ₀ q hq

/-- Multinomial-law asymptotic coverage for `tauAsym` (Proposition 4 / `propo: CI`):
for `2 ≤ L`, `0 < α < 1`, `0 ≤ τ₀`, and `q ∈ fDivBallPos f L τ₀`,
`1 - α ≤ liminf_{n → ∞} P(tauAsym f n α V ≤ τ₀)`. -/
theorem propo_CI_asym_multinomial {f : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L)
    {α τ₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hτ₀ : 0 ≤ τ₀)
    (q : StdSimplex ℝ≥0 (Fin L)) (hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBallPos f L τ₀) :
    1 - α ≤ Filter.liminf (fun n => (TauCeti.Probability.multinomialMeasure n q).real
      {V | tauAsym f n α V ≤ τ₀}) atTop := by
  have hsub : ∀ n : ℕ,
      {V : Fin L → ℕ | τ₀ < tauAsym f n α V} ⊆ {V | phiAsym f n α τ₀ V = 1} := by
    intro n V hV
    simp only [Set.mem_ofPred_eq, tauAsym_def] at hV
    simp only [Set.mem_ofPred_eq, phiAsym_eq_one_iff]
    let S : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ chiSqQuantile L α ≤ uAsym f n τ V}
    have hSne : S.Nonempty := by
      by_contra h
      have hs := Set.not_nonempty_iff_eq_empty.mp h
      change S = ∅ at hs
      change τ₀ < sSup S at hV
      rw [hs, Real.sSup_empty] at hV
      linarith
    have hSbdd : BddAbove S := by
      by_contra h
      change τ₀ < sSup S at hV
      rw [Real.sSup_of_not_bddAbove h] at hV
      linarith
    obtain ⟨τ, hτS, hτgt⟩ := exists_lt_of_lt_csSup hSne hV
    have hanti := uAsym_antitone_tau n V hτgt.le ⟨_, hq⟩
    exact hτS.2.trans hanti
  have hbad_lim : Filter.limsup (fun n => (TauCeti.Probability.multinomialMeasure n q).real
      {V | τ₀ < tauAsym f n α V}) atTop ≤ α := by
    have hmono : ∀ n : ℕ,
        (TauCeti.Probability.multinomialMeasure n q).real {V | τ₀ < tauAsym f n α V} ≤
          (TauCeti.Probability.multinomialMeasure n q).real {V | phiAsym f n α τ₀ V = 1} := by
      intro n
      have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
      exact measureReal_mono (h₂ := measure_ne_top _ _) (hsub n)
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun n => (TauCeti.Probability.multinomialMeasure n q).real
          {V | τ₀ < tauAsym f n α V}) :=
      Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun _ => measureReal_nonneg
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n => (TauCeti.Probability.multinomialMeasure n q).real
          {V | phiAsym f n α τ₀ V = 1}) :=
      Filter.isBoundedUnder_of_eventually_le <| Filter.Eventually.of_forall fun n => by
        have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
        exact measureReal_le_one
    exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hmono) hcobdd hbdd).trans
      (multinomial_asym_size_le hL hα₀ hα₁ q hq)
  have heq : (fun n => (TauCeti.Probability.multinomialMeasure n q).real
      {V | tauAsym f n α V ≤ τ₀}) =
      fun n => (1 : ℝ) - (TauCeti.Probability.multinomialMeasure n q).real
        {V | τ₀ < tauAsym f n α V} := by
    ext n
    have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
    have hcomp : {V : Fin L → ℕ | tauAsym f n α V ≤ τ₀} =
        {V : Fin L → ℕ | τ₀ < tauAsym f n α V}ᶜ := by
      ext V; simp
    rw [hcomp, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  rw [heq]
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n => (TauCeti.Probability.multinomialMeasure n q).real
        {V | τ₀ < tauAsym f n α V}) :=
    Filter.isBoundedUnder_of_eventually_le <| Filter.Eventually.of_forall fun n => by
      have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
      exact measureReal_le_one
  have hcobdd_below : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n => (TauCeti.Probability.multinomialMeasure n q).real
        {V | τ₀ < tauAsym f n α V}) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun _ => measureReal_nonneg
  rw [liminf_const_sub atTop _ 1 hbdd_above hcobdd_below]
  linarith

/-- Proposition 4 (`propo: CI`, asymptotic one-sided CI):
for any `V n` with `HasLaw (V n) (multinomialMeasure n q) (P n)` and `∀ ℓ, 0 < q.weights ℓ`,
under the discretization bound and nonnegative `τ₀ = expectedBernFDiv f P_X η ηHat`,
`1 - α ≤ liminf_{n → ∞} P_n(tauAsym f n α (V n) ≤ τ₀)`. -/
theorem propo_CI_asym {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    {f : ℝ → ℝ} {η ηHat : 𝒳 → ℝ} {L : ℕ} (hL : 2 ≤ L) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {q : StdSimplex ℝ≥0 (Fin L)} (hq_pos : ∀ ℓ, 0 < q.weights ℓ) {V : ∀ n, Ω n → Fin L → ℕ}
    (hV : ∀ n, HasLaw (V n) (TauCeti.Probability.multinomialMeasure n q) (P n))
    (hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat)
    (hτ₀ : 0 ≤ expectedBernFDiv f P_X η ηHat) :
    1 - α ≤ Filter.liminf (fun n => (P n).real
      {ω | tauAsym f n α (V n ω) ≤ expectedBernFDiv f P_X η ηHat}) atTop := by
  have hq : (fun ℓ => (q.weights ℓ : ℝ)) ∈ fDivBallPos f L (expectedBernFDiv f P_X η ηHat) := by
    rw [mem_fDivBallPos_iff, mem_fDivBall_iff]
    exact ⟨⟨fun ℓ => NNReal.coe_nonneg _, sum_coe_weights_eq_one q, hdisc⟩,
      fun ℓ => NNReal.coe_pos.mpr (hq_pos ℓ)⟩
  have heq : (fun n => (P n).real
      {ω | tauAsym f n α (V n ω) ≤ expectedBernFDiv f P_X η ηHat}) =
      fun n => (TauCeti.Probability.multinomialMeasure n q).real
        {V' | tauAsym f n α V' ≤ expectedBernFDiv f P_X η ηHat} := by
    ext n
    exact measureReal_preimage_eq_of_hasLaw (hV n)
      {V' | tauAsym f n α V' ≤ expectedBernFDiv f P_X η ηHat}
  rw [heq]
  exact propo_CI_asym_multinomial hL hα₀ hα₁ hτ₀ q hq

/-! ### Section 5: Dataset-Level Perfect-Fit CRT P-Value (Proposition 5 / `propo: pval-crt`) -/

private noncomputable def crtRank {M : ℕ} (x : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin (M + 1) => x j ≤ x i).card

private lemma crtRank_zero_eq {M : ℕ} (x : Fin (M + 1) → ℝ) :
    crtRank x 0 = 1 + (Finset.univ.filter fun j : Fin M => x j.succ ≤ x 0).card := by
  dsimp [crtRank]
  let S : Finset (Fin (M + 1)) := Finset.univ.filter fun j : Fin (M + 1) => x j ≤ x 0
  have h0 : (0 : Fin (M + 1)) ∈ S := by simp [S]
  have hcard : (S.erase 0).card + 1 = S.card := Finset.card_erase_add_one h0
  have heq : (S.erase 0).card =
      (Finset.univ.filter fun j : Fin M => x j.succ ≤ x 0).card := by
    refine Finset.card_bij (fun j hj => Fin.pred j (Finset.ne_of_mem_erase hj)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hj
      simp [hj.2]
    · intro a _ b _ hab
      exact Fin.pred_inj.mp hab
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.succ, ?_, Fin.pred_succ j⟩
      simp [S, Fin.succ_ne_zero, hj]
  change (Finset.univ.filter fun j : Fin (M + 1) => x j ≤ x 0).card = _
  change S.card = _
  omega

private lemma crtRank_comp_perm {M : ℕ} (x : Fin (M + 1) → ℝ) (σ : Equiv.Perm (Fin (M + 1)))
    (i : Fin (M + 1)) :
    crtRank (fun j => x (σ j)) i = crtRank x (σ i) := by
  dsimp [crtRank]
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro a _ b _ hab
    exact σ.injective hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp [hj]

private lemma card_filter_crtRank_le {M : ℕ} (x : Fin (M + 1) → ℝ) (k : ℕ) :
    (Finset.univ.filter fun i : Fin (M + 1) => crtRank x i ≤ k).card ≤ k := by
  let B : Finset (Fin (M + 1)) := Finset.univ.filter fun i : Fin (M + 1) => crtRank x i ≤ k
  change B.card ≤ k
  by_cases hB : B.Nonempty
  · obtain ⟨i₀, hi₀B, hi₀max⟩ := B.exists_max_image x hB
    have hsub : B ⊆ Finset.univ.filter fun j : Fin (M + 1) => x j ≤ x i₀ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi₀max j hj
    have hi₀le : crtRank x i₀ ≤ k := (Finset.mem_filter.mp hi₀B).2
    exact (Finset.card_le_card hsub).trans hi₀le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]
    exact Nat.zero_le k

/-- Proposition 5 (`propo: pval-crt`, general exchangeability form):
for any exchangeable family of measurable real scores `S : Fin (M + 1) → Ω → ℝ` (allowing arbitrary
ties), the CRT $p$-value `pValCRT (S 0 ω) (fun j => S j.succ ω)` is super-uniform on `[0, 1]`. -/
theorem pValCRT_superuniform_of_exchangeable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (S : Fin (M + 1) → Ω → ℝ)
    (hS : ∀ i, Measurable (S i))
    (hExch : ∀ σ : Equiv.Perm (Fin (M + 1)),
      P.map (fun ω i => S (σ i) ω) = P.map (fun ω i => S i ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | pValCRT (S 0 ω) (fun j : Fin M => S j.succ ω) ≤ t} ≤ t := by
  classical
  have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  let k : ℕ := Nat.floor (t * ((M + 1 : ℕ) : ℝ))
  have hk_le : (k : ℝ) ≤ t * ((M + 1 : ℕ) : ℝ) :=
    Nat.floor_le (mul_nonneg ht.1 hM1pos.le)
  have hp_iff : ∀ x : Fin (M + 1) → ℝ,
      pValCRT (x 0) (fun j : Fin M => x j.succ) ≤ t ↔ crtRank x 0 ≤ k := by
    intro x
    rw [pValCRT_def, ← crtRank_zero_eq x, div_le_iff₀ hM1pos]
    exact (Nat.le_floor_iff (mul_nonneg ht.1 hM1pos.le)).symm
  let A : Fin (M + 1) → Set Ω := fun i => {ω | crtRank (fun j => S j ω) i ≤ k}
  have hA_meas : ∀ i : Fin (M + 1), MeasurableSet (A i) := fun i => by
    have hfun : (fun ω : Ω => crtRank (fun j => S j ω) i) =
        fun ω => ∑ j : Fin (M + 1), if S j ω ≤ S i ω then (1 : ℕ) else 0 := by
      ext ω
      simp [crtRank, Finset.sum_boole]
    have hm : Measurable fun ω : Ω => crtRank (fun j => S j ω) i := by
      rw [hfun]
      refine Finset.measurable_sum _ fun j _ => ?_
      exact Measurable.ite (measurableSet_le (hS j) (hS i)) measurable_const measurable_const
    exact hm (MeasurableSet.of_discrete (s := {n : ℕ | n ≤ k}))
  have hperm_eq : ∀ i : Fin (M + 1), P.real (A i) = P.real (A 0) := by
    intro i
    let σ : Equiv.Perm (Fin (M + 1)) := Equiv.swap 0 i
    let E : Set (Fin (M + 1) → ℝ) := {x | crtRank x 0 ≤ k}
    have hE_meas : MeasurableSet E := by
      have hfun : (fun x : Fin (M + 1) → ℝ => crtRank x 0) =
          fun x => ∑ j : Fin (M + 1), if x j ≤ x 0 then (1 : ℕ) else 0 := by
        ext x
        simp [crtRank, Finset.sum_boole]
      have hm : Measurable fun x : Fin (M + 1) → ℝ => crtRank x 0 := by
        rw [hfun]
        refine Finset.measurable_sum _ fun j _ => ?_
        exact Measurable.ite (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply 0))
          measurable_const measurable_const
      exact hm (MeasurableSet.of_discrete (s := {n : ℕ | n ≤ k}))
    have hSvec : Measurable (fun ω => fun j : Fin (M + 1) => S j ω) :=
      Measurable.of_eval hS
    have hSσ : Measurable (fun ω => fun j : Fin (M + 1) => S (σ j) ω) :=
      Measurable.of_eval fun j => hS (σ j)
    have hpre_i : (fun ω => fun j : Fin (M + 1) => S (σ j) ω) ⁻¹' E = A i := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, A]
      rw [crtRank_comp_perm (fun j => S j ω) σ 0]
      simp [σ]
    have hpre_0 : (fun ω => fun j : Fin (M + 1) => S j ω) ⁻¹' E = A 0 := rfl
    rw [measureReal_def, ← hpre_i, ← Measure.map_apply hSσ hE_meas, hExch σ,
      Measure.map_apply hSvec hE_meas, hpre_0, ← measureReal_def]
  have hset0 : {ω | pValCRT (S 0 ω) (fun j : Fin M => S j.succ ω) ≤ t} = A 0 := by
    ext ω
    exact hp_iff (fun j => S j ω)
  have hsum_real : ((M + 1 : ℕ) : ℝ) * P.real (A 0) =
      ∫ ω, ∑ i : Fin (M + 1), (A i).indicator (fun _ => (1 : ℝ)) ω ∂P := by
    have h1 : ∀ i : Fin (M + 1), P.real (A i) =
        ∫ ω, (A i).indicator (fun _ => (1 : ℝ)) ω ∂P := fun i => by
      have hInd := (integral_indicator_one (μ := P) (hA_meas i)).symm
      exact hInd
    calc ((M + 1 : ℕ) : ℝ) * P.real (A 0)
        = ∑ i : Fin (M + 1), P.real (A i) := by
          simp [hperm_eq]
      _ = ∑ i : Fin (M + 1), ∫ ω, (A i).indicator (fun _ => (1 : ℝ)) ω ∂P := by
          refine Finset.sum_congr rfl fun i _ => h1 i
      _ = ∫ ω, ∑ i : Fin (M + 1), (A i).indicator (fun _ => (1 : ℝ)) ω ∂P := by
          symm
          exact integral_finsetSum Finset.univ fun i _ =>
            (integrable_indicator_iff (hA_meas i)).mpr integrableOn_const
  have hpoint : ∀ ω : Ω,
      ∑ i : Fin (M + 1), (A i).indicator (fun _ => (1 : ℝ)) ω ≤ (k : ℝ) := fun ω => by
    have hsum : ∑ i : Fin (M + 1), (A i).indicator (fun _ => (1 : ℝ)) ω =
        ((Finset.univ.filter fun i : Fin (M + 1) =>
          crtRank (fun j => S j ω) i ≤ k).card : ℝ) := by
      simp only [Set.indicator_apply, A, Set.mem_ofPred_eq, Finset.sum_boole]
    rw [hsum]
    exact_mod_cast card_filter_crtRank_le (fun j => S j ω) k
  have hint_le : ∫ ω, ∑ i : Fin (M + 1), (A i).indicator (fun _ => (1 : ℝ)) ω ∂P ≤ (k : ℝ) := by
    have hInt : Integrable (fun ω => ∑ i : Fin (M + 1),
        (A i).indicator (fun _ => (1 : ℝ)) ω) P :=
      integrable_finsetSum Finset.univ fun i _ =>
        (integrable_indicator_iff (hA_meas i)).mpr integrableOn_const
    calc ∫ ω, ∑ i : Fin (M + 1), (A i).indicator (fun _ => (1 : ℝ)) ω ∂P
        ≤ ∫ _ω : Ω, (k : ℝ) ∂P := integral_mono hInt (integrable_const (k : ℝ)) hpoint
      _ = (k : ℝ) := by simp
  rw [hset0]
  have hprod : ((M + 1 : ℕ) : ℝ) * P.real (A 0) ≤ t * ((M + 1 : ℕ) : ℝ) :=
    hsum_real.le.trans (hint_le.trans hk_le)
  rw [← le_div_iff₀' hM1pos, mul_div_cancel_right₀ _ hM1pos.ne'] at hprod
  exact hprod

/-- Proposition 5 (`propo: pval-crt`, general conditional/independence form):
if `X : Ω → 𝓧` and `W : Fin (M + 1) → Ω → 𝓦` satisfy `P.map (fun ω => (X ω, fun i => W (σ i) ω)) =
P.map (fun ω => (X ω, fun i => W i ω))` for every `σ : Equiv.Perm (Fin (M + 1))` (e.g. when `W_i`
are i.i.d. independent of `X`), then `pValCRT` formed from `T (X ω) (W i ω)` is super-uniform. -/
theorem pValCRT_superuniform_of_perm_invariant {Ω 𝓧 𝓦 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓦]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (X : Ω → 𝓧) (W : Fin (M + 1) → Ω → 𝓦) (T : 𝓧 → 𝓦 → ℝ)
    (hX : Measurable X) (hW : ∀ i, Measurable (W i)) (hT : Measurable (Function.uncurry T))
    (hInv : ∀ σ : Equiv.Perm (Fin (M + 1)),
      P.map (fun ω => (X ω, fun i => W (σ i) ω)) = P.map (fun ω => (X ω, fun i => W i ω)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | pValCRT (T (X ω) (W 0 ω)) (fun j : Fin M => T (X ω) (W j.succ ω)) ≤ t} ≤ t := by
  let S : Fin (M + 1) → Ω → ℝ := fun i ω => T (X ω) (W i ω)
  have hS : ∀ i, Measurable (S i) := fun i => hT.comp (hX.prodMk (hW i))
  have hExch : ∀ σ : Equiv.Perm (Fin (M + 1)),
      P.map (fun ω i => S (σ i) ω) = P.map (fun ω i => S i ω) := by
    intro σ
    let Φ : 𝓧 × (Fin (M + 1) → 𝓦) → Fin (M + 1) → ℝ := fun p i => T p.1 (p.2 i)
    have hΦ : Measurable Φ :=
      Measurable.of_eval fun i =>
        hT.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hXW : Measurable (fun ω => (X ω, fun i => W i ω)) :=
      hX.prodMk (Measurable.of_eval hW)
    have hXWσ : Measurable (fun ω => (X ω, fun i => W (σ i) ω)) :=
      hX.prodMk (Measurable.of_eval fun i => hW (σ i))
    calc P.map (fun ω i => S (σ i) ω)
        = P.map (Φ ∘ fun ω => (X ω, fun i => W (σ i) ω)) := rfl
      _ = (P.map (fun ω => (X ω, fun i => W (σ i) ω))).map Φ := (Measure.map_map hΦ hXWσ).symm
      _ = (P.map (fun ω => (X ω, fun i => W i ω))).map Φ := by rw [hInv σ]
      _ = P.map (Φ ∘ fun ω => (X ω, fun i => W i ω)) := Measure.map_map hΦ hXW
      _ = P.map (fun ω i => S i ω) := rfl
  exact pValCRT_superuniform_of_exchangeable S hS hExch ht

/-- Proposition 5 (`propo: pval-crt`, GRASP null-hypothesis dataset theorem):
under the perfect-fit null `η =ᵐ[P_X] ηHat`, let `n` i.i.d. sample pairs `(X_r, W_r)` be drawn from
`P_X ⊗ₘ graspKernel η ηHat` and `M` i.i.d. counterfeit vectors `W̃_j` be drawn from
`(Unif[0, 1])^n`. Then by Proposition 1 (`graspCondLaw_eq_uniform_of_eq`), `W` and
`W̃_1, ..., W̃_M` are i.i.d. `(Unif[0, 1])^n` independent of `X`, so `pValCRT` is super-uniform
on `[0, 1]`. -/
theorem pValCRT_superuniform_of_null {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) [IsProbabilityMeasure P_X]
    (η ηHat : 𝒳 → ℝ) (hη_meas : Measurable η) (hηHat_meas : Measurable ηHat)
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1)
    (hnull : η =ᵐ[P_X] ηHat) (n M : ℕ)
    (T : (Fin n → 𝒳) → (Fin n → ℝ) → ℝ) (hT : Measurable (Function.uncurry T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P_data : Measure (Fin n → 𝒳 × ℝ) :=
      Measure.pi fun _ : Fin n => P_X ⊗ₘ graspKernel η ηHat hη_meas hηHat_meas
    let P_cf : Measure (Fin M → Fin n → ℝ) :=
      Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin n => TauCeti.Probability.uniformMeasure 0 1
    let P : Measure ((Fin n → 𝒳 × ℝ) × (Fin M → Fin n → ℝ)) := P_data.prod P_cf
    P.real {ω | pValCRT (T (fun r => (ω.1 r).1) (fun r => (ω.1 r).2))
      (fun j : Fin M => T (fun r => (ω.1 r).1) (ω.2 j)) ≤ t} ≤ t := by
  intro P_data P_cf P
  have _ : IsMarkovKernel (graspKernel η ηHat hη_meas hηHat_meas) :=
    isMarkovKernel_graspKernel η ηHat hη_meas hηHat_meas hη hHat
  have hker_ae : graspKernel η ηHat hη_meas hηHat_meas =ᵐ[P_X]
      Kernel.const 𝒳 (TauCeti.Probability.uniformMeasure 0 1) := by
    filter_upwards [hnull] with x hx
    rw [graspKernel_apply, Kernel.const_apply, hx]
    exact graspCondLaw_eq_uniform_of_eq (hHat x)
  have hcomp_eq : P_X ⊗ₘ graspKernel η ηHat hη_meas hηHat_meas =
      P_X.prod (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [Measure.compProd_congr hker_ae, Measure.compProd_const]
  let νW : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => TauCeti.Probability.uniformMeasure 0 1
  let νX : Measure (Fin n → 𝒳) := Measure.pi fun _ : Fin n => P_X
  have _ : IsProbabilityMeasure νW := inferInstance
  have _ : IsProbabilityMeasure νX := inferInstance
  have _ : IsProbabilityMeasure (P_X ⊗ₘ graspKernel η ηHat hη_meas hηHat_meas) := inferInstance
  have _ : IsProbabilityMeasure P_data := inferInstance
  have _ : IsProbabilityMeasure P_cf := inferInstance
  have _ : IsProbabilityMeasure P := inferInstance
  let X : (Fin n → 𝒳 × ℝ) × (Fin M → Fin n → ℝ) → Fin n → 𝒳 := fun ω r => (ω.1 r).1
  let W : Fin (M + 1) → (Fin n → 𝒳 × ℝ) × (Fin M → Fin n → ℝ) → Fin n → ℝ :=
    Fin.cons (fun ω r => (ω.1 r).2) (fun j ω => ω.2 j)
  have hX_meas : Measurable X :=
    Measurable.of_eval fun r => measurable_fst.comp ((measurable_pi_apply r).comp measurable_fst)
  have hW_meas : ∀ i : Fin (M + 1), Measurable (W i) := fun i => by
    refine Fin.cases ?_ ?_ i
    · exact Measurable.of_eval fun r =>
        measurable_snd.comp ((measurable_pi_apply r).comp measurable_fst)
    · intro j
      exact (measurable_pi_apply j).comp measurable_snd
  have hW0_eq : W 0 = fun ω r => (ω.1 r).2 := rfl
  have hWsucc_eq : ∀ j : Fin M, W j.succ = fun ω => ω.2 j := fun _ => rfl
  have hlaw_base :
      P.map (fun ω => (X ω, fun i => W i ω)) = νX.prod (Measure.pi fun _ : Fin (M + 1) => νW) := by
    have hdata_mp : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow 𝒳 ℝ (Fin n))
        P_data (νX.prod νW) := by
      have hpi_data : P_data = Measure.pi fun _ : Fin n =>
          P_X.prod (TauCeti.Probability.uniformMeasure 0 1) := by
        dsimp [P_data]
        simp only [hcomp_eq]
      rw [hpi_data]
      exact measurePreserving_arrowProdEquivProdArrow 𝒳 ℝ (Fin n) (fun _ => P_X)
        (fun _ => TauCeti.Probability.uniformMeasure 0 1)
    let f₁ := MeasurableEquiv.arrowProdEquivProdArrow 𝒳 ℝ (Fin n)
    have hstep1 : MeasurePreserving (fun ω : (Fin n → 𝒳 × ℝ) × (Fin M → Fin n → ℝ) =>
        ((f₁ ω.1).1, ((f₁ ω.1).2, ω.2)))
        P (νX.prod (νW.prod P_cf)) := by
      have hmp_prod := hdata_mp.prod (MeasurePreserving.id P_cf)
      have hmp_assoc := measurePreserving_prodAssoc νX νW P_cf
      simpa [Function.comp_def, MeasurableEquiv.prodAssoc] using hmp_assoc.comp hmp_prod
    have hstep2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (M + 1) => (Fin n → ℝ)) 0).symm
        (νW.prod P_cf) (Measure.pi fun _ : Fin (M + 1) => νW) := by
      simpa [P_cf, νW] using (measurePreserving_piFinSuccAbove
        (fun _ : Fin (M + 1) => νW) 0).symm
    have hmp := ((MeasurePreserving.id νX).prod hstep2).comp hstep1
    have hfun : (Prod.map id
        (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => Fin n → ℝ) 0).symm) ∘
        fun ω : (Fin n → 𝒳 × ℝ) × (Fin M → Fin n → ℝ) => ((f₁ ω.1).1, ((f₁ ω.1).2, ω.2))) =
        (fun ω => (X ω, fun i => W i ω)) := by
      funext ω
      refine Prod.ext rfl ?_
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [W, f₁, MeasurableEquiv.arrowProdEquivProdArrow,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
      · intro j
        simp [W, f₁, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hfun] at hmp
    exact hmp.map_eq
  have hInv : ∀ σ : Equiv.Perm (Fin (M + 1)),
      P.map (fun ω => (X ω, fun i => W (σ i) ω)) = P.map (fun ω => (X ω, fun i => W i ω)) := by
    intro σ
    let g : (Fin n → 𝒳) × (Fin (M + 1) → Fin n → ℝ) →
        (Fin n → 𝒳) × (Fin (M + 1) → Fin n → ℝ) :=
      fun z => (z.1, fun i => z.2 (σ i))
    have hpi_mp : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) => (Fin n → ℝ)) σ.symm)
        (Measure.pi fun _ : Fin (M + 1) => νW)
        (Measure.pi fun _ : Fin (M + 1) => νW) :=
      measurePreserving_piCongrLeft (fun _ : Fin (M + 1) => νW) σ.symm
    have hmp : MeasurePreserving g (νX.prod (Measure.pi fun _ : Fin (M + 1) => νW))
        (νX.prod (Measure.pi fun _ : Fin (M + 1) => νW)) := by
      have hmp' := (MeasurePreserving.id νX).prod hpi_mp
      have heq : Prod.map id
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) => Fin n → ℝ) σ.symm) = g := by
        funext z
        refine Prod.ext rfl ?_
        funext i
        simp [g, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      rwa [heq] at hmp'
    have hXW : Measurable (fun ω => (X ω, fun i => W i ω)) :=
      hX_meas.prodMk (Measurable.of_eval hW_meas)
    have hcomp : (fun ω => (X ω, fun i => W (σ i) ω)) =
        g ∘ (fun ω => (X ω, fun i => W i ω)) := rfl
    rw [hcomp, ← Measure.map_map hmp.measurable hXW, hlaw_base, hmp.map_eq]
  simpa [X, hW0_eq, hWsucc_eq] using
    pValCRT_superuniform_of_perm_invariant X W T hX_meas hW_meas hT hInv ht

end

end Papers.arxiv_2209_02064
