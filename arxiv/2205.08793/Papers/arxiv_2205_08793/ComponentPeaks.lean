module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "No Feedback? No Worries! The art of guessing the right card",
   arXiv:2205.08793, https://arxiv.org/abs/2205.08793. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- Title: "No Feedback? No Worries! The art of guessing the right card"
- Source: arXiv:2205.08793 (arXiv:2205.08793v1), https://arxiv.org/abs/2205.08793
- Copyright: Copyright (c) 2022 Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement by
  the original authors or licensors.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_08793.RiffleMatrix
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Papers.arxiv_2205_08793.LyapunovBinomial
import Papers.arxiv_2205_08793.PoissonBinomialLocal

/-!
# Poisson–Binomial Mixture Components, Central Limit Theorem, and Peak Heights

Formalizes exact laws, central limit theorems, mean spacing, Bernstein tail bounds, and peak-height
dominance of the $2^k$ riffle-shuffle components $p_{L_t}$ (`arXiv:2205.08793v1`, Sections 3–5),
with `i : Fin n` ($i_{\mathrm{tex}} = i.\mathrm{val} + 1$) and `t : Fin (2 ^ k)` ($t + 1$).

## Main declarations

* `bisectionLeftProb`, `bisectionRightProb`, `bisectionBernoulliParams`, `bisectionShiftedParams`,
  `pgf_bisectionBernoulliParams_eq_eval`, `pgf_bisectionShiftedParams_eq_eval_branchGenPoly`,
  `branchComponentProb_bisectionWord_eq_poissonBinomial`,
  `branchComponentProb_bisectionWord_eq_shifted_poissonBinomial`,
  `hasLaw_add_bisectionBernoulliParams`, `hasLaw_add_one_bisectionShiftedParams`,
  `riffleProbMatrix_pow_apply_eq_avg_poissonBinomial`, `branchComponentProb_examples_forty_fifteen`.
* `branchComponentProb_replicate_false_eq_binomial`, `div_two_pow_lt_of_fin`,
  `branchComponentProb_replicate_true_eq_binomial`,
  `floor_sub_mul_one_sub_div_two_pow_add_lt`, `branchComponentProb_replicate_true_eq_binomial_rev`,
  `branchComponentProb_replicate_false_le_mode`, `branchComponentProb_replicate_true_le_mode`,
  `branchComponentProb_replicate_true_le_rev_mode`.
* `bisectionComponentMean`, `bisectionComponentVar`, `bisectionComponentStd`,
  `bisectionComponentMean_sub`, `branchComponentProb_bisectionWord_le_bernstein`,
  `branchComponentProb_bisectionWord_le_exp_of_half_gap`, `bisectionComponentVar_interior_ge`,
  `tendstoInDistribution_bisectionComponent_of_tendsto_var_atTop`,
  `tendstoInDistribution_bisectionComponent_interior`,
  `tendstoInDistribution_bisectionComponent_zero`, `tendstoInDistribution_bisectionComponent_last`,
  `cor_clt_boundary_fixed_pos_not_tendsto`.
* `componentPeak`, `componentPeak_rev`, `componentPeak_replicate_false`,
  `componentPeak_replicate_true`, `abs_componentPeak_sub_inv_std_sqrt_two_pi_le`,
  `tendsto_std_mul_componentPeak`, `prop_highest_peak_boundary_fixed_pos_gap`,
  `bisectionComponentVar_zero_le`, `bisectionComponentStd_zero_le`,
  `bisectionComponentVar_last_le`, `bisectionComponentStd_last_le`,
  `exists_interior_componentPeak_gap`, `eventually_componentPeak_bisectionWord_le`.

## Source correspondence

* `\label{cor:PoissonBinomial}` & example (`card2.tex`, 676–703): `bisectionShiftedParams`,
  `branchComponentProb_bisectionWord_eq_shifted_poissonBinomial`,
  `hasLaw_add_one_bisectionShiftedParams`, `riffleProbMatrix_pow_apply_eq_avg_poissonBinomial`,
  `branchComponentProb_examples_forty_fifteen`.
* `\label{eq:mode1}`, `\label{cor:CLT}` (`card2.tex`, 787–825):
  `branchComponentProb_replicate_false_le_mode`, `branchComponentProb_replicate_true_le_mode`,
  `tendstoInDistribution_bisectionComponent_interior`,
  `tendstoInDistribution_bisectionComponent_zero`, `tendstoInDistribution_bisectionComponent_last`,
  `cor_clt_boundary_fixed_pos_not_tendsto`.
* `\label{prop:highest peak}` & spacing (`card2.tex`, 864–935): `bisectionComponentMean_sub`,
  `branchComponentProb_bisectionWord_le_exp_of_half_gap`,
  `abs_componentPeak_sub_inv_std_sqrt_two_pi_le`, `tendsto_std_mul_componentPeak`,
  `prop_highest_peak_boundary_fixed_pos_gap`, `bisectionComponentStd_zero_le`,
  `bisectionComponentStd_last_le`, `exists_interior_componentPeak_gap`,
  `eventually_componentPeak_bisectionWord_le`.

## Formalization Notes

* `\label{cor:CLT}` (`card2.tex`, 811–825): $t_{\mathrm{tex}} \in \{1, 2^k\}$ requires
  $i_{\mathrm{tex}} \to \infty$ or $n - i_{\mathrm{tex}} \to \infty$ (lines 787–809); interior
  indices $2 \le t_{\mathrm{tex}} \le 2^k - 1$ hold unconditionally, while for fixed
  $i_{\mathrm{tex}} = 2$ the boundary component $t_{\mathrm{tex}} = 1$ fails to converge to
  $N(0, 1)$ (`cor_clt_boundary_fixed_pos_not_tendsto`).
* `\label{prop:highest peak}` (`card2.tex`, 864–885): $(\sigma_t \sqrt{2\pi})^{-1}$ peak scaling
  requires $\sigma_t^2 \to \infty$ (for fixed $i_{\mathrm{tex}} = 2$, $k = 1$,
  $t_{\mathrm{tex}} = 1$, `prop_highest_peak_boundary_fixed_pos_gap` shows exact peak $1/2$
  differs from $(\sigma_0 \sqrt{2\pi})^{-1}$ by $> 1/6$ for all $n \ge 2$), while highest-peak
  dominance holds uniformly over all $i \in \{1, \dots, n\}$ for $n \ge N_0(k)$, including
  bounded-boundary regimes (lines 934–935).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2205_08793

private lemma cast_sub_one_of_fin {n : ℕ} (i : Fin n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)), Nat.cast_one]
private lemma cast_sub_one_sub_val {n : ℕ} (i : Fin n) :
    ((n - 1 - i.val : ℕ) : ℝ) = (n - 1 - i.val : ℝ) := by
  rw [Nat.cast_sub (Nat.le_sub_one_of_lt i.isLt), cast_sub_one_of_fin i]
private lemma sub_one_sub_val_nonneg {n : ℕ} (i : Fin n) : 0 ≤ (n : ℝ) - 1 - (i.val : ℝ) := by
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  linarith
private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]
private noncomputable def unitIntervalInvTwoPow (k : ℕ) : unitInterval :=
  ⟨1 / (2 : ℝ) ^ k, Set.mem_Icc.mpr
    ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩⟩
@[simp] private lemma coe_unitIntervalInvTwoPow (k : ℕ) :
    (unitIntervalInvTwoPow k : ℝ) = 1 / (2 : ℝ) ^ k := rfl
private noncomputable def unitIntervalOneSubInvTwoPow (k : ℕ) : unitInterval :=
  ⟨1 - 1 / (2 : ℝ) ^ k, Set.mem_Icc.mpr
    ⟨sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)),
      sub_le_self 1 (by positivity)⟩⟩
@[simp] private lemma coe_unitIntervalOneSubInvTwoPow (k : ℕ) :
    (unitIntervalOneSubInvTwoPow k : ℝ) = 1 - 1 / (2 : ℝ) ^ k := rfl
private lemma inv_two_pow_lt_one {k : ℕ} (hk : 1 ≤ k) : 1 / (2 : ℝ) ^ k < 1 :=
  (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
private lemma var_factor_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k) :=
  mul_pos (by positivity) (sub_pos.mpr (inv_two_pow_lt_one hk))
private lemma measureReal_eq_of_pgf_eq_sum {n : ℕ} {ν : Measure ℕ} [IsFiniteMeasure ν]
    {w : Fin n → ℝ} (hw : ∀ s, 0 ≤ w s) {f : Fin n → ℕ} (hf : Function.Injective f)
    (hpgf : ∀ z : ℝ, pgf id ν z = ∑ s : Fin n, w s * z ^ f s) (j : Fin n) :
    ν.real {f j} = w j := by
  let μ : Measure ℕ := ∑ s : Fin n, ENNReal.ofReal (w s) • Measure.dirac (f s)
  have hfin : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]; rw [_root_.sum_apply]
    simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hμ_pgf : ∀ z : ℝ, pgf id μ z = ∑ s : Fin n, w s * z ^ f s := fun z ↦ by
    dsimp only [μ]; rw [pgf_def, integral_finsetSum_measure]
    · exact sum_congr rfl fun s _ ↦ by
        rw [integral_smul_measure, integral_dirac, id_eq, ENNReal.toReal_ofReal (hw s), smul_eq_mul]
    · exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [measure_eq_of_pgf_eqOn fun z _ ↦ (hpgf z).trans (hμ_pgf z).symm, measureReal_def]
  dsimp only [μ]; rw [_root_.sum_apply, sum_eq_single j]
  · rw [_root_.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (hw j)]
  · intro s _ hsj; rw [_root_.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (fun h ↦ hsj (hf (Set.mem_singleton_iff.mp h))), smul_zero]
  · intro hj; exact absurd (mem_univ j) hj

/-! ### Exact Poisson–Binomial and Two-Binomial Laws, Example, and Boundary Modes -/

/-- Left endpoint success probability $t / 2^k \in [0, 1]$ of the $t$-th depth-$k$ leaf. -/
noncomputable def bisectionLeftProb (k : ℕ) (t : Fin (2 ^ k)) : unitInterval :=
  ⟨(t.val : ℝ) / 2 ^ k, Set.mem_Icc.mpr
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast t.isLt.le) (by positivity)⟩⟩
lemma bisectionLeftProb_def (k : ℕ) (t : Fin (2 ^ k)) : bisectionLeftProb k t =
    ⟨(t.val : ℝ) / 2 ^ k, Set.mem_Icc.mpr
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast t.isLt.le) (by positivity)⟩⟩ := rfl
@[simp, grind =] theorem coe_bisectionLeftProb (k : ℕ) (t : Fin (2 ^ k)) :
    (bisectionLeftProb k t : ℝ) = (t.val : ℝ) / 2 ^ k := rfl
/-- Right endpoint success probability $(t + 1) / 2^k \in [0, 1]$ of the $t$-th depth-$k$ leaf. -/
noncomputable def bisectionRightProb (k : ℕ) (t : Fin (2 ^ k)) : unitInterval :=
  ⟨((t.val : ℝ) + 1) / 2 ^ k, Set.mem_Icc.mpr
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt t.isLt) (by positivity)⟩⟩
lemma bisectionRightProb_def (k : ℕ) (t : Fin (2 ^ k)) : bisectionRightProb k t =
    ⟨((t.val : ℝ) + 1) / 2 ^ k, Set.mem_Icc.mpr ⟨by positivity,
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt t.isLt) (by positivity)⟩⟩ := rfl
@[simp, grind =] theorem coe_bisectionRightProb (k : ℕ) (t : Fin (2 ^ k)) :
    (bisectionRightProb k t : ℝ) = ((t.val : ℝ) + 1) / 2 ^ k := rfl
/-- Unshifted $(n - 1)$-trial Bernoulli parameter family for bisection leaf `t` at position `i`. -/
noncomputable def bisectionBernoulliParams (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    Fin (n - 1 - i.val) ⊕ Fin i.val → unitInterval :=
  Sum.elim (fun _ ↦ bisectionLeftProb k t) (fun _ ↦ bisectionRightProb k t)
lemma bisectionBernoulliParams_def (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    bisectionBernoulliParams k n i t =
      Sum.elim (fun _ ↦ bisectionLeftProb k t) (fun _ ↦ bisectionRightProb k t) := rfl
@[simp, grind =] theorem bisectionBernoulliParams_inl (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k))
    (u : Fin (n - 1 - i.val)) :
    bisectionBernoulliParams k n i t (Sum.inl u) = bisectionLeftProb k t := rfl
@[simp, grind =] theorem bisectionBernoulliParams_inr (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k))
    (v : Fin i.val) : bisectionBernoulliParams k n i t (Sum.inr v) = bisectionRightProb k t := rfl
/-- Shifted $n$-trial Bernoulli parameter family adjoining a deterministic `Bernoulli(1)` trial. -/
noncomputable def bisectionShiftedParams (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    Option (Fin (n - 1 - i.val) ⊕ Fin i.val) → unitInterval :=
  fun o ↦ Option.elim o 1 (bisectionBernoulliParams k n i t)
lemma bisectionShiftedParams_def (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    bisectionShiftedParams k n i t =
      fun o ↦ Option.elim o 1 (bisectionBernoulliParams k n i t) := rfl
@[simp, grind =] theorem bisectionShiftedParams_none (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    bisectionShiftedParams k n i t none = 1 := rfl
@[simp, grind =] theorem bisectionShiftedParams_some (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k))
    (s : Fin (n - 1 - i.val) ⊕ Fin i.val) :
    bisectionShiftedParams k n i t (some s) = bisectionBernoulliParams k n i t s := rfl
/-- Probability-generating function of `bisectionShiftedParams`, matching `branchGenPoly` on `ℝ`. -/
theorem pgf_bisectionShiftedParams_eq_eval_branchGenPoly (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k))
    (x : ℝ) : pgf id (poissonBinomialMeasure (bisectionShiftedParams k n i t)) x =
      (branchGenPoly n i (bisectionWord k t)).eval x := by
  rw [pgf_poissonBinomialMeasure, Fintype.prod_option, bisectionShiftedParams_none]
  simp_rw [bisectionShiftedParams_some]
  rw [Fintype.prod_sum_type, eval_branchGenPoly_bisectionWord]
  simp only [bisectionBernoulliParams_inl, bisectionBernoulliParams_inr, coe_bisectionLeftProb,
    coe_bisectionRightProb, Set.Icc.coe_one, prod_const, card_univ, Fintype.card_fin]; ring
/-- Probability-generating function of `bisectionBernoulliParams` on `ℝ`. -/
theorem pgf_bisectionBernoulliParams_eq_eval (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) (x : ℝ) :
    pgf id (poissonBinomialMeasure (bisectionBernoulliParams k n i t)) x = (∑ j : Fin n,
      Polynomial.C (branchComponentProb n i (bisectionWord k t) j) *
        Polynomial.X ^ j.val).eval x := by
  let P₀ : Polynomial ℝ := ∑ j : Fin n,
    Polynomial.C (branchComponentProb n i (bisectionWord k t) j) * Polynomial.X ^ j.val
  let Q₀ : Polynomial ℝ := (Polynomial.C ((t.val : ℝ) / 2 ^ k) * Polynomial.X +
      Polynomial.C (1 - (t.val : ℝ) / 2 ^ k)) ^ (n - 1 - i.val) *
    (Polynomial.C (((t.val : ℝ) + 1) / 2 ^ k) * Polynomial.X +
      Polynomial.C (1 - ((t.val : ℝ) + 1) / 2 ^ k)) ^ i.val
  have hP : P₀ * Polynomial.X = branchGenPoly n i (bisectionWord k t) := by
    rw [branchGenPoly_def, sum_mul]; exact sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← pow_succ]
  have hPQ : P₀ = Q₀ := mul_right_cancel₀ Polynomial.X_ne_zero
    (by rw [hP, branchGenPoly_bisectionWord, bisectionPoly_def])
  change _ = P₀.eval x; rw [hPQ, pgf_poissonBinomialMeasure, Fintype.prod_sum_type]
  simp only [Q₀, bisectionBernoulliParams_inl, bisectionBernoulliParams_inr, coe_bisectionLeftProb,
    coe_bisectionRightProb, prod_const, card_univ, Fintype.card_fin, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; ring
/-- Unshifted Poisson–binomial singleton mass representation of `branchComponentProb` at `j.val`. -/
theorem branchComponentProb_bisectionWord_eq_poissonBinomial (k n : ℕ) (i j : Fin n)
    (t : Fin (2 ^ k)) : branchComponentProb n i (bisectionWord k t) j =
      (poissonBinomialMeasure (bisectionBernoulliParams k n i t)).real {j.val} := by
  symm; refine measureReal_eq_of_pgf_eq_sum (fun s ↦ branchComponentProb_nonneg n i _ s)
    (fun _ _ ↦ Fin.ext) (fun z ↦ ?_) j
  rw [pgf_bisectionBernoulliParams_eq_eval, poly_eval_finset_sum]; exact sum_congr rfl fun s _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
/-- Shifted Poisson–binomial singleton mass representation of `branchComponentProb` at `j + 1`. -/
theorem branchComponentProb_bisectionWord_eq_shifted_poissonBinomial (k n : ℕ) (i j : Fin n)
    (t : Fin (2 ^ k)) : branchComponentProb n i (bisectionWord k t) j =
      (poissonBinomialMeasure (bisectionShiftedParams k n i t)).real {j.val + 1} := by
  symm; refine measureReal_eq_of_pgf_eq_sum (fun s ↦ branchComponentProb_nonneg n i _ s)
    (fun _ _ h ↦ Fin.ext (Nat.succ.inj h)) (fun z ↦ ?_) j
  rw [pgf_bisectionShiftedParams_eq_eval_branchGenPoly, branchGenPoly_def, poly_eval_finset_sum]
  exact sum_congr rfl fun s _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
private lemma map_add_one_bisectionBernoulliParams (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    (poissonBinomialMeasure (bisectionBernoulliParams k n i t)).map (· + 1) =
      poissonBinomialMeasure (bisectionShiftedParams k n i t) := by
  let ν₀ := poissonBinomialMeasure (bisectionBernoulliParams k n i t)
  have : IsFiniteMeasure (ν₀.map (· + 1)) := Measure.isFiniteMeasure_map _ _
  apply measure_eq_of_pgf_eqOn; intro z _
  have hpow : (fun m : ℕ ↦ z ^ (m + 1)) = fun m : ℕ ↦ z ^ m * z := funext fun m ↦ pow_succ z m
  have hlhs : pgf id (ν₀.map (· + 1)) z = pgf id ν₀ z * z := by
    rw [pgf_map Measurable.of_discrete.aemeasurable, pgf_def, pgf_def, hpow, integral_mul_const]
    rfl
  rw [hlhs, pgf_bisectionBernoulliParams_eq_eval, pgf_bisectionShiftedParams_eq_eval_branchGenPoly,
    branchGenPoly_def, poly_eval_finset_sum, poly_eval_finset_sum, sum_mul]
  exact sum_congr rfl fun j _ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, pow_succ]; ring
/-- Distributional identity for the unshifted independent binomial sum $B_1 + B_2$. -/
theorem hasLaw_add_bisectionBernoulliParams {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n : ℕ} {i : Fin n} {t : Fin (2 ^ k)} {B₁ B₂ : Ω → ℕ}
    (hB₁ : HasLaw B₁ (binomial (n - 1 - i.val) (bisectionLeftProb k t)) P)
    (hB₂ : HasLaw B₂ (binomial i.val (bisectionRightProb k t)) P) (hindep : IndepFun B₁ B₂ P) :
    HasLaw (fun ω ↦ B₁ ω + B₂ ω) (poissonBinomialMeasure (bisectionBernoulliParams k n i t)) P :=
  bisectionBernoulliParams_def k n i t ▸
    hasLaw_add_poissonBinomialMeasure_of_hasLaw_binomial hB₁ hB₂ hindep
/-- Two-binomial law $S_{L_t} \sim B_1 + B_2 + 1$, generating function, and point masses. -/
theorem hasLaw_add_one_bisectionShiftedParams {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n : ℕ} {i : Fin n} {t : Fin (2 ^ k)} {B₁ B₂ : Ω → ℕ}
    (hB₁ : HasLaw B₁ (binomial (n - 1 - i.val) (bisectionLeftProb k t)) P)
    (hB₂ : HasLaw B₂ (binomial i.val (bisectionRightProb k t)) P) (hindep : IndepFun B₁ B₂ P) :
    HasLaw (fun ω ↦ B₁ ω + B₂ ω + 1) (poissonBinomialMeasure (bisectionShiftedParams k n i t)) P ∧
      (∀ x : ℝ, pgf (fun ω ↦ B₁ ω + B₂ ω + 1) P x =
        (branchGenPoly n i (bisectionWord k t)).eval x) ∧
      (∀ j : Fin n, P.real {ω | B₁ ω + B₂ ω + 1 = j.val + 1} =
        branchComponentProb n i (bisectionWord k t) j) := by
  have hshift : HasLaw (· + 1 : ℕ → ℕ) (poissonBinomialMeasure (bisectionShiftedParams k n i t))
      (poissonBinomialMeasure (bisectionBernoulliParams k n i t)) :=
    ⟨Measurable.of_discrete.aemeasurable, map_add_one_bisectionBernoulliParams k n i t⟩
  have hlaw : HasLaw (fun ω ↦ B₁ ω + B₂ ω + 1)
      (poissonBinomialMeasure (bisectionShiftedParams k n i t)) P := by
    simpa only [Function.comp_def] using
      hshift.comp (hasLaw_add_bisectionBernoulliParams hB₁ hB₂ hindep)
  refine ⟨hlaw, fun x ↦ ?_, fun j ↦ ?_⟩
  · rw [HasLaw.pgf_eq hlaw, pgf_bisectionShiftedParams_eq_eval_branchGenPoly]
  · change P.real ((fun ω ↦ B₁ ω + B₂ ω + 1) ⁻¹' {j.val + 1}) = _; rw [measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton (j.val + 1)),
      hlaw.map_eq, ← measureReal_def,
      ← branchComponentProb_bisectionWord_eq_shifted_poissonBinomial]
/-- Uniform $2^k$-component Poisson–binomial mixture formula for $(P^{(1)})^k_{i, j}$. -/
theorem riffleProbMatrix_pow_apply_eq_avg_poissonBinomial (k n : ℕ) (i j : Fin n) :
    (riffleProbMatrix n ^ k) i j = (1 / 2 ^ k : ℝ) * ∑ t : Fin (2 ^ k),
      (poissonBinomialMeasure (bisectionShiftedParams k n i t)).real {j.val + 1} := by
  rw [riffleProbMatrix_pow_apply_eq_avg_bisection]
  simp_rw [branchComponentProb_bisectionWord_eq_shifted_poissonBinomial]
/-- Binomial singleton-mass representation of the leftmost boundary component $p_{[1,\dots,1]}$. -/
theorem branchComponentProb_replicate_false_eq_binomial (k n : ℕ) (i j : Fin n) :
    branchComponentProb n i (List.replicate k false) j = (binomial i.val ⟨1 / (2 : ℝ) ^ k,
      Set.mem_Icc.mpr ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ (by norm_num))
        (by positivity)⟩⟩).real {j.val} := by
  rw [branchComponentProb_replicate_false, binomial_real_singleton]
/-- Shifted-binomial singleton-mass representation of the rightmost component $p_{[2,\dots,2]}$. -/
theorem branchComponentProb_replicate_true_eq_binomial (k n : ℕ) (i j : Fin n) :
    branchComponentProb n i (List.replicate k true) j = if i ≤ j then
      (binomial (n - 1 - i.val) ⟨1 - 1 / (2 : ℝ) ^ k, Set.mem_Icc.mpr
        ⟨sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)),
          sub_le_self 1 (by positivity)⟩⟩).real {j.val - i.val} else 0 := by
  rw [branchComponentProb_replicate_true]; split_ifs with hij
  · rw [binomial_real_singleton]
    have hij_val : i.val ≤ j.val := Fin.le_def.mp hij; have hj_lt : j.val < n := j.isLt
    rw [show n - 1 - i.val - (j.val - i.val) = n - 1 - j.val by omega]; simp
  · rfl
/-- Reflected binomial singleton-mass representation of $p_{[2,\dots,2]}$. -/
theorem branchComponentProb_replicate_true_eq_binomial_rev (k n : ℕ) (i j : Fin n) :
    branchComponentProb n i (List.replicate k true) j = (binomial (n - 1 - i.val)
      ⟨1 / (2 : ℝ) ^ k, Set.mem_Icc.mpr ⟨by positivity,
        div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩⟩).real {n - 1 - j.val} := by
  have hrev := branchComponentProb_rev n (Fin.rev i) (List.replicate k false) (Fin.rev j)
  rw [Fin.rev_rev, Fin.rev_rev, List.map_replicate, Bool.not_false] at hrev
  have hri : (Fin.rev i).val = n - 1 - i.val := by have := i.isLt; rw [Fin.val_rev]; omega
  have hrj : (Fin.rev j).val = n - 1 - j.val := by have := j.isLt; rw [Fin.val_rev]; omega
  rw [hrev, branchComponentProb_replicate_false_eq_binomial, hri, hrj]
/-- Concrete verification of the four $k = 2$ mixture components for $n = 40$ at `i = ⟨14, _⟩`. -/
theorem branchComponentProb_examples_forty_fifteen (j : Fin 40) :
    branchComponentProb 40 ⟨14, by decide⟩ [false, false] j = ((binomial 14
        ⟨1 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩).map (· + 1)).real {j.val + 1} ∧
      branchComponentProb 40 ⟨14, by decide⟩ [true, false] j = (poissonBinomialMeasure
        (bisectionShiftedParams 2 40 ⟨14, by decide⟩ ⟨1, by decide⟩)).real {j.val + 1} ∧
      branchComponentProb 40 ⟨14, by decide⟩ [false, true] j = (poissonBinomialMeasure
        (bisectionShiftedParams 2 40 ⟨14, by decide⟩ ⟨2, by decide⟩)).real {j.val + 1} ∧
      branchComponentProb 40 ⟨14, by decide⟩ [true, true] j = ((binomial 25
        ⟨3 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩).map (· + 15)).real {j.val + 1} := by
  have hw1 : bisectionWord 2 ⟨1, by decide⟩ = [true, false] := by
    rw [bisectionWord_succ, bisectionWord_succ, bisectionWord_zero_len]; rfl
  have hw2 : bisectionWord 2 ⟨2, by decide⟩ = [false, true] := by
    rw [bisectionWord_succ, bisectionWord_succ, bisectionWord_zero_len]; rfl
  refine ⟨?_, by rw [← hw1, branchComponentProb_bisectionWord_eq_shifted_poissonBinomial],
    by rw [← hw2, branchComponentProb_bisectionWord_eq_shifted_poissonBinomial], ?_⟩
  · change branchComponentProb 40 ⟨14, by decide⟩ (List.replicate 2 false) j = _
    rw [branchComponentProb_replicate_false_eq_binomial,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton (j.val + 1)),
      show (· + 1 : ℕ → ℕ) ⁻¹' {j.val + 1} = {j.val} by ext m; simp]
    exact congrArg (fun q ↦ (binomial 14 q).real {j.val})
      (Subtype.ext (by norm_num [coe_unitIntervalInvTwoPow]))
  · change branchComponentProb 40 ⟨14, by decide⟩ (List.replicate 2 true) j = _
    rw [branchComponentProb_replicate_true_eq_binomial,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton (j.val + 1))]
    split_ifs with hij
    · have hij_val : 14 ≤ j.val := Fin.le_def.mp hij
      rw [show (· + 15 : ℕ → ℕ) ⁻¹' {j.val + 1} = {j.val - 14} by ext m; simp; omega]
      exact congrArg (fun q ↦ (binomial 25 q).real {j.val - 14})
        (Subtype.ext (by norm_num [coe_unitIntervalOneSubInvTwoPow]))
    · have hij_lt : j.val < 14 := by rw [Fin.le_def] at hij; dsimp at hij; omega
      rw [show (· + 15 : ℕ → ℕ) ⁻¹' {j.val + 1} = ∅ by ext m; simp; omega, measureReal_empty]
/-- For $k \ge 1$ and `i : Fin n`, `(i.val + 1) / 2 ^ k < n`. -/
theorem div_two_pow_lt_of_fin {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (i : Fin n) :
    (i.val + 1) / 2 ^ k < n := by
  have h2k : 2 ≤ 2 ^ k := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  have hi := i.isLt; exact Nat.div_lt_of_lt_mul
    ((by omega : i.val + 1 < 2 * n).trans_le (Nat.mul_le_mul_right n h2k))
private lemma floor_div_two_pow_eq (m k : ℕ) : ⌊(m : ℝ) / (2 : ℝ) ^ k⌋₊ = m / 2 ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ h2pos, div_lt_iff₀ h2pos,
    show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by simp]
  refine ⟨by exact_mod_cast Nat.div_mul_le_self m (2 ^ k), ?_⟩
  have hlt : m < (m / 2 ^ k + 1) * 2 ^ k := by
    have := Nat.mod_lt m (Nat.two_pow_pos k); have := Nat.div_add_mod m (2 ^ k); nlinarith
  exact_mod_cast hlt
private lemma floor_add_one_mul_inv_two_pow (m k : ℕ) :
    ⌊((m : ℝ) + 1) * (unitIntervalInvTwoPow k : ℝ)⌋₊ = (m + 1) / 2 ^ k := by
  rw [coe_unitIntervalInvTwoPow, mul_one_div, ← Nat.cast_add_one, floor_div_two_pow_eq]
/-- For all `k : ℕ` and `i : Fin n`, `⌊(n - i.val) * (1 - 1 / 2 ^ k)⌋₊ + i.val < n`. -/
theorem floor_sub_mul_one_sub_div_two_pow_add_lt (k : ℕ) {n : ℕ} (i : Fin n) :
    ⌊((n - i.val : ℝ) * (1 - 1 / (2 : ℝ) ^ k))⌋₊ + i.val < n := by
  have hi := i.isLt; have hsub_pos : (0 : ℝ) < (n : ℝ) - i.val := sub_pos.mpr (Nat.cast_lt.mpr hi)
  have h1_ge : (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ k :=
    sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have hlt : ((n - i.val : ℝ) * (1 - 1 / (2 : ℝ) ^ k)) < ((n - i.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub hi.le]
    exact mul_lt_of_lt_one_right hsub_pos (sub_lt_self (1 : ℝ) (by positivity))
  have hfl := (Nat.floor_lt (mul_nonneg hsub_pos.le h1_ge)).mpr hlt; omega
/-- Exact discrete mode `(i.val + 1) / 2 ^ k` of $p_{[1,\dots,1]}$ for $k \ge 1$. -/
theorem branchComponentProb_replicate_false_le_mode {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (i j : Fin n) :
    branchComponentProb n i (List.replicate k false) j ≤
      branchComponentProb n i (List.replicate k false)
        ⟨(i.val + 1) / 2 ^ k, div_two_pow_lt_of_fin hk i⟩ := by
  rw [branchComponentProb_replicate_false_eq_binomial,
    branchComponentProb_replicate_false_eq_binomial]
  have hmode := isDiscreteMode_iff.mp (isDiscreteMode_binomial_floor_add_one i.val
    (q := unitIntervalInvTwoPow k) (inv_two_pow_lt_one hk)) j.val
  rwa [floor_add_one_mul_inv_two_pow] at hmode
/-- Exact discrete mode `⌊(n - i.val) * (1 - 1 / 2 ^ k)⌋₊ + i.val` of $p_{[2,\dots,2]}$. -/
theorem branchComponentProb_replicate_true_le_mode (k n : ℕ) (i j : Fin n) :
    branchComponentProb n i (List.replicate k true) j ≤ branchComponentProb n i
      (List.replicate k true) ⟨⌊((n - i.val : ℝ) * (1 - 1 / (2 : ℝ) ^ k))⌋₊ + i.val,
        floor_sub_mul_one_sub_div_two_pow_add_lt k i⟩ := by
  rw [branchComponentProb_replicate_true_eq_binomial,
    branchComponentProb_replicate_true_eq_binomial]
  set r₀ : ℕ := ⌊((n - i.val : ℝ) * (1 - 1 / (2 : ℝ) ^ k))⌋₊; split_ifs with hij him₀ him₀
  · have hmode := isDiscreteMode_iff.mp (isDiscreteMode_binomial_floor_add_one (n - 1 - i.val)
      (q := unitIntervalOneSubInvTwoPow k) (sub_lt_self (1 : ℝ) (by positivity))) (j.val - i.val)
    have hr₀_eq :
        ⌊(((n - 1 - i.val : ℕ) : ℝ) + 1) * (unitIntervalOneSubInvTwoPow k : ℝ)⌋₊ = r₀ := by
      rw [coe_unitIntervalOneSubInvTwoPow, cast_sub_one_sub_val i]; dsimp only [r₀]; congr 2; ring
    rw [hr₀_eq] at hmode
    rwa [show (⟨r₀ + i.val, floor_sub_mul_one_sub_div_two_pow_add_lt k i⟩ : Fin n).val - i.val = r₀
      from Nat.add_sub_cancel r₀ i.val]
  · exact absurd (Fin.le_def.mpr (Nat.le_add_left i.val r₀)) him₀
  · exact measureReal_nonneg
  · exact le_rfl
/-- Reflected discrete mode `Fin.rev ⟨((Fin.rev i).val + 1) / 2 ^ k, _⟩` of $p_{[2,\dots,2]}$. -/
theorem branchComponentProb_replicate_true_le_rev_mode {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (i j : Fin n) :
    branchComponentProb n i (List.replicate k true) j ≤ branchComponentProb n i
      (List.replicate k true)
      (Fin.rev ⟨((Fin.rev i).val + 1) / 2 ^ k, div_two_pow_lt_of_fin hk (Fin.rev i)⟩) := by
  have hL := branchComponentProb_rev n (Fin.rev i) (List.replicate k false) (Fin.rev j)
  have hR := branchComponentProb_rev n (Fin.rev i) (List.replicate k false)
    ⟨((Fin.rev i).val + 1) / 2 ^ k, div_two_pow_lt_of_fin hk (Fin.rev i)⟩
  rw [Fin.rev_rev, Fin.rev_rev, List.map_replicate, Bool.not_false] at hL
  rw [Fin.rev_rev, List.map_replicate, Bool.not_false] at hR
  rw [hL, hR]; exact branchComponentProb_replicate_false_le_mode hk (Fin.rev i) (Fin.rev j)

/-! ### Component Mean, Variance, Spacing, Concentration, and Central Limit Theorem -/

/-- Exact 1-based expectation $\mu_t = (n - 1 - i)(t / 2^k) + i ((t + 1) / 2^k) + 1$. -/
noncomputable def bisectionComponentMean (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) : ℝ :=
  (n - 1 - i.val : ℝ) * ((t.val : ℝ) / 2 ^ k) + (i.val : ℝ) * (((t.val : ℝ) + 1) / 2 ^ k) + 1
lemma bisectionComponentMean_def (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    bisectionComponentMean k n i t = (n - 1 - i.val : ℝ) * ((t.val : ℝ) / 2 ^ k) +
      (i.val : ℝ) * (((t.val : ℝ) + 1) / 2 ^ k) + 1 := rfl
/-- Exact variance $\sigma_t^2$ of leaf component `t` at position `i`. -/
noncomputable def bisectionComponentVar (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) : ℝ :=
  (n - 1 - i.val : ℝ) * ((t.val : ℝ) / 2 ^ k) * (1 - (t.val : ℝ) / 2 ^ k) +
    (i.val : ℝ) * (((t.val : ℝ) + 1) / 2 ^ k) * (1 - ((t.val : ℝ) + 1) / 2 ^ k)
lemma bisectionComponentVar_def (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    bisectionComponentVar k n i t =
      (n - 1 - i.val : ℝ) * ((t.val : ℝ) / 2 ^ k) * (1 - (t.val : ℝ) / 2 ^ k) +
        (i.val : ℝ) * (((t.val : ℝ) + 1) / 2 ^ k) * (1 - ((t.val : ℝ) + 1) / 2 ^ k) := rfl
/-- Standard deviation $\sigma_t = \sqrt{\sigma_t^2}$ of leaf component `t` at position `i`. -/
noncomputable def bisectionComponentStd (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) : ℝ :=
  Real.sqrt (bisectionComponentVar k n i t)
lemma bisectionComponentStd_def (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    bisectionComponentStd k n i t = Real.sqrt (bisectionComponentVar k n i t) := rfl
/-- Sum of success probabilities of `bisectionBernoulliParams`. -/
theorem sum_bisectionBernoulliParams_eq (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    ∑ x, (bisectionBernoulliParams k n i t x : ℝ) = bisectionComponentMean k n i t - 1 := by
  rw [bisectionBernoulliParams_def, bisectionComponentMean_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, coe_bisectionLeftProb, coe_bisectionRightProb, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, cast_sub_one_sub_val i]; ring
/-- Sum of success probabilities of `bisectionShiftedParams`. -/
theorem sum_bisectionShiftedParams_eq (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    ∑ x, (bisectionShiftedParams k n i t x : ℝ) = bisectionComponentMean k n i t := by
  rw [Fintype.sum_option, bisectionShiftedParams_none]; simp_rw [bisectionShiftedParams_some]
  rw [sum_bisectionBernoulliParams_eq, Set.Icc.coe_one]; ring
/-- Sum of Bernoulli variances of `bisectionBernoulliParams`. -/
theorem sum_var_bisectionBernoulliParams_eq (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    ∑ x, (bisectionBernoulliParams k n i t x : ℝ) *
        (1 - (bisectionBernoulliParams k n i t x : ℝ)) = bisectionComponentVar k n i t := by
  rw [bisectionBernoulliParams_def, bisectionComponentVar_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, coe_bisectionLeftProb, coe_bisectionRightProb, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, cast_sub_one_sub_val i, mul_assoc]
/-- Sum of Bernoulli variances of `bisectionShiftedParams`. -/
theorem sum_var_bisectionShiftedParams_eq (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    ∑ x, (bisectionShiftedParams k n i t x : ℝ) *
        (1 - (bisectionShiftedParams k n i t x : ℝ)) = bisectionComponentVar k n i t := by
  rw [Fintype.sum_option, bisectionShiftedParams_none]; simp_rw [bisectionShiftedParams_some]
  rw [sum_var_bisectionBernoulliParams_eq, Set.Icc.coe_one, sub_self, mul_zero, zero_add]
/-- Nonnegativity of `bisectionComponentVar`. -/
theorem bisectionComponentVar_nonneg (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    0 ≤ bisectionComponentVar k n i t := by
  rw [← sum_var_bisectionBernoulliParams_eq]; exact sum_nonneg fun x _ ↦
    mul_nonneg (unitInterval.nonneg _) (sub_nonneg.mpr (unitInterval.le_one _))
/-- Linear mean spacing $\mu_{t_2} - \mu_{t_1} = (t_2 - t_1)(n - 1)/2^k$. -/
theorem bisectionComponentMean_sub (k n : ℕ) (i : Fin n) (t₁ t₂ : Fin (2 ^ k)) :
    bisectionComponentMean k n i t₂ - bisectionComponentMean k n i t₁ =
      ((t₂.val : ℝ) - (t₁.val : ℝ)) * ((n - 1 : ℝ) / 2 ^ k) := by
  rw [bisectionComponentMean_def, bisectionComponentMean_def]; ring
private lemma bisectionComponentVar_zero_eq (k n : ℕ) (i : Fin n) :
    bisectionComponentVar k n i 0 = (i.val : ℝ) * ((1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k)) := by
  rw [bisectionComponentVar_def, show (0 : Fin (2 ^ k)).val = 0 from Nat.zero_mod _]
  push_cast; ring
private lemma bisectionComponentVar_le_quarter (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    bisectionComponentVar k n i t ≤ ((n - 1 : ℕ) : ℝ) / 4 := by
  rw [bisectionComponentVar_def, cast_sub_one_of_fin i]
  set a : ℝ := (t.val : ℝ) / 2 ^ k; set b : ℝ := ((t.val : ℝ) + 1) / 2 ^ k
  nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2), sub_one_sub_val_nonneg i,
    Nat.cast_nonneg (α := ℝ) i.val]
private lemma bisectionComponentVar_rev (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    bisectionComponentVar k n (Fin.rev i) (Fin.rev t) = bisectionComponentVar k n i t := by
  rw [bisectionComponentVar_def, bisectionComponentVar_def]
  have hi : (Fin.rev i).val = n - 1 - i.val := by have := i.isLt; rw [Fin.val_rev]; omega
  have ht : (Fin.rev t).val = 2 ^ k - 1 - t.val := by have := t.isLt; rw [Fin.val_rev]; omega
  rw [hi, ht, cast_sub_one_sub_val i, Nat.cast_sub (Nat.le_sub_one_of_lt t.isLt),
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  field_simp [hne]; ring
/-- Bernstein concentration bound on $p_{L_t}(j)$ whenever $|(j + 1) - \mu_t| \ge \delta \ge 0$. -/
theorem branchComponentProb_bisectionWord_le_bernstein {k n : ℕ} (i j : Fin n) (t : Fin (2 ^ k))
    {δ : ℝ} (hδ : 0 ≤ δ) (hdev : δ ≤ |(j.val + 1 : ℝ) - bisectionComponentMean k n i t|) :
    branchComponentProb n i (bisectionWord k t) j ≤
      2 * Real.exp (-δ ^ 2 / (2 * (bisectionComponentVar k n i t + δ / 3))) := by
  rw [branchComponentProb_bisectionWord_eq_shifted_poissonBinomial]
  have hsub : ({j.val + 1} : Set ℕ) ⊆
      {m : ℕ | δ ≤ |(m : ℝ) - ∑ x, (bisectionShiftedParams k n i t x : ℝ)|} := fun m hm ↦ by
    rw [Set.mem_singleton_iff.mp hm, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one,
      sum_bisectionShiftedParams_eq]; exact hdev
  exact (measureReal_mono hsub).trans ((poissonBinomialMeasure_abs_sub_ge_le_bernstein
    (bisectionShiftedParams k n i t) hδ).trans_eq (by rw [sum_var_bisectionShiftedParams_eq]))
/-- Exponential decay $p_{L_t}(j) \le 2 \exp(-(n - 1) / (4 \cdot 4^k))$ when
$|(j + 1) - \mu_t| \ge (n - 1)/2^{k + 1}$. -/
theorem branchComponentProb_bisectionWord_le_exp_of_half_gap {k n : ℕ} (i j : Fin n)
    (t : Fin (2 ^ k)) (hgap : ((n - 1 : ℕ) : ℝ) / 2 ^ (k + 1) ≤
      |(j.val + 1 : ℝ) - bisectionComponentMean k n i t|) :
    branchComponentProb n i (bisectionWord k t) j ≤
      2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) := by
  rcases eq_or_lt_of_le (Nat.zero_le (n - 1)) with hm0 | hm_pos
  · rw [← hm0, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one,
      branchComponentProb_bisectionWord_eq_shifted_poissonBinomial]
    exact measureReal_le_one.trans (by norm_num)
  · set m : ℝ := ((n - 1 : ℕ) : ℝ); have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
    set δ : ℝ := m / (2 : ℝ) ^ (k + 1); have hδ_pos : 0 < δ := by positivity
    have hbern := branchComponentProb_bisectionWord_le_bernstein i j t hδ_pos.le hgap
    set v : ℝ := bisectionComponentVar k n i t; have hv_nn := bisectionComponentVar_nonneg k n i t
    have hv_le := bisectionComponentVar_le_quarter k n i t
    have hδ_le : δ ≤ m / 2 := div_le_div_of_nonneg_left hm_pos'.le zero_lt_two
      (by rw [pow_succ']; exact le_mul_of_one_le_right zero_le_two (one_le_pow₀ (by norm_num)))
    have hsq : δ ^ 2 / m = m / (4 * (4 : ℝ) ^ k) := by
      dsimp only [δ]; rw [div_pow, show ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k by
          rw [pow_succ (2 : ℝ) k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring,
        div_div, mul_comm (4 * (4 : ℝ) ^ k) m, ← div_div, sq, mul_div_cancel_left₀ m hm_pos'.ne']
    have hquot : m / (4 * (4 : ℝ) ^ k) ≤ δ ^ 2 / (2 * (v + δ / 3)) :=
      hsq ▸ div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
    refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [neg_div]; linarith
/-- Uniform variance lower bound $\sigma_t^2 \ge (n - 1)(1/2^k)(1 - 1/2^k)$ for interior leaves. -/
theorem bisectionComponentVar_interior_ge {k n : ℕ} (i : Fin n) {t : Fin (2 ^ k)} (ht0 : 0 < t.val)
    (ht1 : t.val + 1 < 2 ^ k) : ((n - 1 : ℕ) : ℝ) * ((1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k)) ≤
      bisectionComponentVar k n i t := by
  rw [bisectionComponentVar_def, cast_sub_one_of_fin i]; set q₀ : ℝ := 1 / (2 : ℝ) ^ k
  set a : ℝ := (t.val : ℝ) / 2 ^ k; set b : ℝ := ((t.val : ℝ) + 1) / 2 ^ k
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have ht_ge1 : (1 : ℝ) ≤ t.val := by exact_mod_cast ht0
  have ht_le : (t.val : ℝ) + 1 ≤ (2 : ℝ) ^ k - 1 := by
    have hcast : (t.val : ℝ) + 1 + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast ht1
    linarith
  have h1q : 1 - q₀ = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k := by dsimp only [q₀]; field_simp
  have ha_ge : q₀ ≤ a := div_le_div_of_nonneg_right ht_ge1 h2pow_pos.le
  have ha_le : a ≤ 1 - q₀ := h1q.symm ▸ div_le_div_of_nonneg_right (by linarith) h2pow_pos.le
  have hb_ge : q₀ ≤ b := div_le_div_of_nonneg_right (by linarith) h2pow_pos.le
  have hb_le : b ≤ 1 - q₀ := h1q.symm ▸ div_le_div_of_nonneg_right ht_le h2pow_pos.le
  have ha_var : q₀ * (1 - q₀) ≤ a * (1 - a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha_ge) (sub_nonneg.mpr ha_le)]
  have hb_var : q₀ * (1 - q₀) ≤ b * (1 - b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb_ge) (sub_nonneg.mpr hb_le)]
  calc ((n : ℝ) - 1) * (q₀ * (1 - q₀))
      = (n - 1 - i.val : ℝ) * (q₀ * (1 - q₀)) + (i.val : ℝ) * (q₀ * (1 - q₀)) := by ring
    _ ≤ (n - 1 - i.val : ℝ) * (a * (1 - a)) + (i.val : ℝ) * (b * (1 - b)) := add_le_add
        (mul_le_mul_of_nonneg_left ha_var (sub_one_sub_val_nonneg i))
        (mul_le_mul_of_nonneg_left hb_var (Nat.cast_nonneg (α := ℝ) i.val))
    _ = (n - 1 - i.val : ℝ) * a * (1 - a) + (i.val : ℝ) * b * (1 - b) := by ring

section BisectionCLT

variable {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)] {P : (r : ℕ) → Measure (Ω r)}
  [∀ r, IsProbabilityMeasure (P r)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {k : ℕ} {n : ℕ → ℕ} {i : (r : ℕ) → Fin (n r)}
  {S : (r : ℕ) → Ω r → ℕ} {Z : Ω' → ℝ}

/-- Central limit theorem for bisection components under $\sigma_t(n_r, i_r)^2 \to \infty$. -/
theorem tendstoInDistribution_bisectionComponent_of_tendsto_var_atTop {t : Fin (2 ^ k)}
    (hS : ∀ r, HasLaw (S r) (poissonBinomialMeasure (bisectionShiftedParams k (n r) (i r) t)) (P r))
    (hvar : Tendsto (fun r ↦ bisectionComponentVar k (n r) (i r) t) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun r ω ↦ ((S r ω : ℝ) - bisectionComponentMean k (n r) (i r) t) /
      bisectionComponentStd k (n r) (i r) t) atTop Z P P' := by
  simpa only [sum_bisectionShiftedParams_eq, sum_var_bisectionShiftedParams_eq,
    ← bisectionComponentStd_def] using tendstoInDistribution_poissonBinomial_of_tendsto_var_atTop
      hS (by simpa only [sum_var_bisectionShiftedParams_eq] using hvar) hZ
/-- Unconditional central limit theorem for interior leaves ($0 < t$ and $t + 1 < 2^k$) as
$n_r \to \infty$, uniformly over arbitrary positions `i r : Fin (n r)`. -/
theorem tendstoInDistribution_bisectionComponent_interior {t : Fin (2 ^ k)}
    (ht0 : 0 < t.val) (ht1 : t.val + 1 < 2 ^ k) (hn : Tendsto n atTop atTop)
    (hS : ∀ r, HasLaw (S r) (poissonBinomialMeasure (bisectionShiftedParams k (n r) (i r) t)) (P r))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun r ω ↦ ((S r ω : ℝ) - bisectionComponentMean k (n r) (i r) t) /
      bisectionComponentStd k (n r) (i r) t) atTop Z P P' := by
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by subst hk0; omega
  have hn_sub : Tendsto (fun r ↦ ((n r - 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hn (b + 1)
      exact ⟨N, fun r hr ↦ Nat.le_sub_one_of_lt (Nat.lt_of_succ_le (hN r hr))⟩)
  exact tendstoInDistribution_bisectionComponent_of_tendsto_var_atTop hS
    (tendsto_atTop_mono (fun r ↦ bisectionComponentVar_interior_ge (i r) ht0 ht1)
      (Tendsto.atTop_mul_const (var_factor_pos hk1) hn_sub)) hZ
/-- Central limit theorem for the leftmost boundary component $t = 0$ when $i_r \to \infty$. -/
theorem tendstoInDistribution_bisectionComponent_zero (hk : 1 ≤ k)
    (hi : Tendsto (fun r ↦ (i r).val) atTop atTop)
    (hS : ∀ r, HasLaw (S r) (poissonBinomialMeasure (bisectionShiftedParams k (n r) (i r) 0)) (P r))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun r ω ↦ ((S r ω : ℝ) - bisectionComponentMean k (n r) (i r) 0) /
      bisectionComponentStd k (n r) (i r) 0) atTop Z P P' := by
  have hvar : Tendsto (fun r ↦ bisectionComponentVar k (n r) (i r) 0) atTop atTop := by
    simp_rw [bisectionComponentVar_zero_eq]
    exact Tendsto.atTop_mul_const (var_factor_pos hk) (tendsto_natCast_atTop_atTop.comp hi)
  exact tendstoInDistribution_bisectionComponent_of_tendsto_var_atTop hS hvar hZ
/-- Central limit theorem for the rightmost boundary component $t = 2^k - 1$ when
$n_r - 1 - i_r \to \infty$. -/
theorem tendstoInDistribution_bisectionComponent_last (hk : 1 ≤ k)
    (hi : Tendsto (fun r ↦ n r - 1 - (i r).val) atTop atTop)
    (hS : ∀ r, HasLaw (S r) (poissonBinomialMeasure (bisectionShiftedParams k (n r) (i r)
      ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩)) (P r))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun r ω ↦ ((S r ω : ℝ) - bisectionComponentMean k (n r) (i r)
        ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩) /
      bisectionComponentStd k (n r) (i r)
        ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩) atTop Z P P' := by
  have hvar_eq : ∀ r, bisectionComponentVar k (n r) (i r)
        ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ =
      ((n r - 1 - (i r).val : ℕ) : ℝ) * ((1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k)) := fun r ↦ by
    have hrev := bisectionComponentVar_rev k (n r) (i r)
      ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
    have h0 : Fin.rev (⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ : Fin (2 ^ k)) =
        0 := Fin.ext (by dsimp [Fin.val_rev]; have := Nat.two_pow_pos k; omega)
    have hri : (Fin.rev (i r)).val = n r - 1 - (i r).val := by
      have := (i r).isLt; rw [Fin.val_rev]; omega
    rw [← hrev, h0, bisectionComponentVar_zero_eq, hri]
  have hvar : Tendsto (fun r ↦ bisectionComponentVar k (n r) (i r)
      ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩) atTop atTop := by
    simp_rw [hvar_eq]
    exact Tendsto.atTop_mul_const (var_factor_pos hk) (tendsto_natCast_atTop_atTop.comp hi)
  exact tendstoInDistribution_bisectionComponent_of_tendsto_var_atTop hS hvar hZ

end BisectionCLT

/-- Concrete boundary counterexample to `\label{cor:CLT}` (`card2.tex`, lines 811–825) when
$i_{\mathrm{tex}} = 2$ stays fixed as $n_r = r + 2 \to \infty$ at $t_{\mathrm{tex}} = 1$ (`t = 0`):
on `P r := poissonBinomialMeasure (bisectionShiftedParams k (r + 2) ⟨1, _⟩ 0)` (the law of
$S_{L_0}$), the variance $\sigma_0^2 = 2^{-k}(1 - 2^{-k}) > 0$ stays constant in $r$ and the
standardized variable `(m - μ₀) / σ₀` fails to converge in distribution to `gaussianReal 0 1`. -/
theorem cor_clt_boundary_fixed_pos_not_tendsto {k : ℕ} (hk : 1 ≤ k)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let n : ℕ → ℕ := fun r ↦ r + 2
    let i : ∀ r, Fin (n r) := fun r ↦ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩
    let P : ℕ → Measure ℕ :=
      fun r ↦ poissonBinomialMeasure (bisectionShiftedParams k (n r) (i r) 0)
    Tendsto n atTop atTop ∧
      (∀ r, IsProbabilityMeasure (P r)) ∧
      (∀ r, 0 < bisectionComponentVar k (n r) (i r) 0) ∧
      ¬ TendstoInDistribution (fun r (m : ℕ) ↦
        ((m : ℝ) - bisectionComponentMean k (n r) (i r) 0) /
          bisectionComponentStd k (n r) (i r) 0) atTop Z P P' := by
  dsimp only
  let n : ℕ → ℕ := fun r ↦ r + 2
  let i : ∀ r, Fin (n r) := fun r ↦ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r)⟩
  let P : ℕ → Measure ℕ :=
    fun r ↦ poissonBinomialMeasure (bisectionShiftedParams k (n r) (i r) 0)
  have hvar_eq : ∀ r,
      bisectionComponentVar k (n r) (i r) 0 = (1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k) :=
    fun r ↦ by rw [bisectionComponentVar_zero_eq]; simp [i]
  have hmean_eq : ∀ r, bisectionComponentMean k (n r) (i r) 0 = 1 / (2 : ℝ) ^ k + 1 :=
    fun r ↦ by
      rw [bisectionComponentMean_def, show (0 : Fin (2 ^ k)).val = 0 from Nat.zero_mod _]
      simp [i]
  have hvar_pos : 0 < (1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k) := var_factor_pos hk
  refine ⟨tendsto_atTop_mono (fun r ↦ Nat.le_add_right r 2) tendsto_id, fun _ ↦ inferInstance,
    fun r ↦ (hvar_eq r).symm ▸ hvar_pos, fun htend ↦ ?_⟩
  set v₀ : ℝ := (1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k)
  set μ₀ : ℝ := 1 / (2 : ℝ) ^ k + 1
  set σ₀ : ℝ := Real.sqrt v₀
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr hvar_pos
  have hstd_eq : ∀ r, bisectionComponentStd k (n r) (i r) 0 = σ₀ := fun r ↦ by
    rw [bisectionComponentStd_def, hvar_eq r]
  set θ : ℝ := 2 * Real.pi * σ₀
  have hθ_pos : 0 < θ := mul_pos (mul_pos zero_lt_two Real.pi_pos) hσ₀_pos
  have hchar := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp htend.tendsto) θ
  have hchar_gauss : Tendsto (fun r ↦ charFun ((P r).map (fun m : ℕ ↦
      ((m : ℝ) - μ₀) / σ₀)) θ) atTop (𝓝 (charFun (gaussianReal 0 1) θ)) := by
    have hsub : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨gaussianReal 0 1, inferInstance⟩ := Subtype.ext hZ.map_eq
    simp only [ProbabilityMeasure.coe_mk, hsub] at hchar
    change Tendsto (fun r ↦ charFun ((P r).map (fun m : ℕ ↦
      ((m : ℝ) - bisectionComponentMean k (n r) (i r) 0) /
        bisectionComponentStd k (n r) (i r) 0)) θ) atTop (𝓝 (charFun (gaussianReal 0 1) θ))
      at hchar
    simp_rw [hmean_eq, hstd_eq] at hchar; exact hchar
  have hchar_const : ∀ r, charFun ((P r).map (fun m : ℕ ↦ ((m : ℝ) - μ₀) / σ₀)) θ =
      Complex.exp (-((2 * Real.pi * μ₀ : ℝ) : ℂ) * Complex.I) := fun r ↦ by
    rw [charFun_apply_real, integral_map (f := fun x : ℝ ↦ Complex.exp (↑θ * ↑x * Complex.I))
      Measurable.of_discrete.aemeasurable
      ((Continuous.cexp (((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const))).aestronglyMeasurable)]
    have hpt : ∀ m : ℕ, Complex.exp ((θ : ℂ) * (((((m : ℝ) - μ₀) / σ₀ : ℝ) : ℂ)) * Complex.I) =
        Complex.exp (-((2 * Real.pi * μ₀ : ℝ) : ℂ) * Complex.I) := fun m ↦ by
      have hreal : θ * (((m : ℝ) - μ₀) / σ₀) =
          (m : ℝ) * (2 * Real.pi) + -(2 * Real.pi * μ₀) := by
        dsimp only [θ]; field_simp [hσ₀_pos.ne']; ring
      have hexp_arg : (θ : ℂ) * (((((m : ℝ) - μ₀) / σ₀ : ℝ) : ℂ)) * Complex.I =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
            (-((2 * Real.pi * μ₀ : ℝ) : ℂ) * Complex.I) := by
        rw [show (θ : ℂ) * (((((m : ℝ) - μ₀) / σ₀ : ℝ) : ℂ)) =
          ((θ * (((m : ℝ) - μ₀) / σ₀) : ℝ) : ℂ) by push_cast; rfl, hreal]
        push_cast; ring
      rw [hexp_arg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have hnorm_tend : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 ‖charFun (gaussianReal 0 1) θ‖) := by
    refine (hchar_gauss.norm).congr fun r ↦ ?_
    rw [hchar_const r, show -((2 * Real.pi * μ₀ : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * μ₀) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [charFun_gaussianReal, show (θ : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
      (((1 : ℝ≥0) : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2 = ((-(θ ^ 2 / 2) : ℝ) : ℂ) by
        push_cast; ring,
    Complex.norm_exp_ofReal] at hnorm_tend
  have heq : (1 : ℝ) = Real.exp (-(θ ^ 2 / 2)) :=
    tendsto_nhds_unique tendsto_const_nhds hnorm_tend
  have hlt : Real.exp (-(θ ^ 2 / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  linarith

/-! ### Component Peak Heights, Gaussian Peak Approximation, and Highest Peak -/

/-- Peak height $\max_{j \in \mathrm{Fin}\,n} p_L(j)$ of mixture component `L` at position `i`. -/
noncomputable def componentPeak (n : ℕ) (i : Fin n) (L : List Bool) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ branchComponentProb n i L j)
lemma componentPeak_def (n : ℕ) (i : Fin n) (L : List Bool) : componentPeak n i L =
    (Finset.univ : Finset (Fin n)).sup' ⟨i, Finset.mem_univ i⟩
      (fun j ↦ branchComponentProb n i L j) := rfl
/-- Every component entry `branchComponentProb n i L j` is at most `componentPeak n i L`. -/
theorem branchComponentProb_le_componentPeak (n : ℕ) (i : Fin n) (L : List Bool) (j : Fin n) :
    branchComponentProb n i L j ≤ componentPeak n i L := by
  rw [componentPeak_def]; exact Finset.le_sup' (fun s ↦ branchComponentProb n i L s) (mem_univ j)
@[simp, grind =] theorem componentPeak_le_iff {n : ℕ} {i : Fin n} {L : List Bool} {c : ℝ} :
    componentPeak n i L ≤ c ↔ ∀ j : Fin n, branchComponentProb n i L j ≤ c := by
  rw [componentPeak_def]; exact ⟨fun h j ↦ (Finset.sup'_le_iff _ _).mp h j (mem_univ j),
    fun h ↦ (Finset.sup'_le_iff _ _).mpr fun j _ ↦ h j⟩
/-- Centrosymmetry of component peak heights under deck reversal and branch complementation. -/
theorem componentPeak_rev (n : ℕ) (i : Fin n) (L : List Bool) :
    componentPeak n (Fin.rev i) (L.map (!·)) = componentPeak n i L := by
  refine le_antisymm (componentPeak_le_iff.mpr fun j ↦ ?_) (componentPeak_le_iff.mpr fun j ↦ ?_)
  · rw [← Fin.rev_rev j, branchComponentProb_rev]
    exact branchComponentProb_le_componentPeak n i L (Fin.rev j)
  · rw [← branchComponentProb_rev n i L j]
    exact branchComponentProb_le_componentPeak n (Fin.rev i) (L.map (!·)) (Fin.rev j)
/-- Exact evaluation of `componentPeak n i (List.replicate k false)` at its mode for $k \ge 1$. -/
theorem componentPeak_replicate_false {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (i : Fin n) :
    componentPeak n i (List.replicate k false) = branchComponentProb n i (List.replicate k false)
      ⟨(i.val + 1) / 2 ^ k, div_two_pow_lt_of_fin hk i⟩ :=
  le_antisymm (componentPeak_le_iff.mpr (branchComponentProb_replicate_false_le_mode hk i))
    (branchComponentProb_le_componentPeak n i _ _)
/-- Exact evaluation of `componentPeak n i (List.replicate k true)` at its mode. -/
theorem componentPeak_replicate_true (k n : ℕ) (i : Fin n) :
    componentPeak n i (List.replicate k true) = branchComponentProb n i (List.replicate k true)
      ⟨⌊((n - i.val : ℝ) * (1 - 1 / (2 : ℝ) ^ k))⌋₊ + i.val,
        floor_sub_mul_one_sub_div_two_pow_add_lt k i⟩ :=
  le_antisymm (componentPeak_le_iff.mpr (branchComponentProb_replicate_true_le_mode k n i))
    (branchComponentProb_le_componentPeak n i _ _)
/-- Quantitative Gaussian peak-height bound: when $\sigma_t^2 \ge 1$,
$|\max_j p_{L_t}(j) - (\sigma_t \sqrt{2\pi})^{-1}| \le 201 / \sigma_t^2$. -/
theorem abs_componentPeak_sub_inv_std_sqrt_two_pi_le {k n : ℕ} {i : Fin n} {t : Fin (2 ^ k)}
    (hv : 1 ≤ bisectionComponentVar k n i t) : |componentPeak n i (bisectionWord k t) -
      1 / (bisectionComponentStd k n i t * Real.sqrt (2 * Real.pi))| ≤
        201 / bisectionComponentVar k n i t := by
  set v : ℝ := bisectionComponentVar k n i t; have hv_pos : 0 < v := by linarith
  rw [show bisectionComponentStd k n i t * Real.sqrt (2 * Real.pi) = Real.sqrt (2 * Real.pi * v) by
    rw [bisectionComponentStd_def, ← Real.sqrt_mul hv_pos.le, mul_comm]]
  set G₀ : ℝ := 1 / Real.sqrt (2 * Real.pi * v)
  have hvar_sum : ∑ x, (bisectionShiftedParams k n i t x : ℝ) *
      (1 - (bisectionShiftedParams k n i t x : ℝ)) = v := sum_var_bisectionShiftedParams_eq k n i t
  have hv_sum_pos := hvar_sum.symm ▸ hv_pos
  have hupper : componentPeak n i (bisectionWord k t) ≤ G₀ + 201 / v := by
    rw [componentPeak_le_iff]; intro j
    rw [branchComponentProb_bisectionWord_eq_shifted_poissonBinomial]
    have hub := poissonBinomialMeasure_real_singleton_le_inv_sqrt
      (bisectionShiftedParams k n i t) hv_sum_pos (j.val + 1)
    rw [hvar_sum, show 1 / Real.sqrt (2 * Real.pi * v) = G₀ from rfl] at hub
    linarith [div_le_div_of_nonneg_right (by norm_num : (200 : ℝ) ≤ 201) hv_pos.le]
  have hni := sub_one_sub_val_nonneg i
  have hμ_ge1 : 1 ≤ bisectionComponentMean k n i t := by
    rw [bisectionComponentMean_def]; linarith [mul_nonneg hni (by positivity :
      0 ≤ (t.val : ℝ) / 2 ^ k), (by positivity : 0 ≤ (i.val : ℝ) * (((t.val : ℝ) + 1) / 2 ^ k))]
  have hμ_le_n : bisectionComponentMean k n i t ≤ (n : ℝ) := by
    rw [bisectionComponentMean_def]; nlinarith [div_le_one_of_le₀
      (by exact_mod_cast t.isLt.le : (t.val : ℝ) ≤ 2 ^ k) (by positivity), div_le_one_of_le₀
      (by exact_mod_cast Nat.succ_le_of_lt t.isLt : (t.val : ℝ) + 1 ≤ 2 ^ k) (by positivity),
      Nat.cast_nonneg (α := ℝ) i.val]
  set m₀ : ℕ := ⌊bisectionComponentMean k n i t - 1⌋₊
  have hm₀_lt : m₀ < n := by
    have hi_lt := i.isLt
    have hm₀_le : (m₀ : ℝ) ≤ (n : ℝ) - 1 := (Nat.floor_le (by linarith)).trans (by linarith)
    rw [← cast_sub_one_of_fin i] at hm₀_le; have hnat : m₀ ≤ n - 1 := by exact_mod_cast hm₀_le
    omega
  let j₀ : Fin n := ⟨m₀, hm₀_lt⟩
  have hΔ_sq : (((j₀.val + 1 : ℕ) : ℝ) - bisectionComponentMean k n i t) ^ 2 ≤ 1 := by
    have h1 := Nat.floor_le (by linarith : 0 ≤ bisectionComponentMean k n i t - 1)
    have h2 := Nat.lt_floor_add_one (bisectionComponentMean k n i t - 1)
    rw [show ((j₀.val + 1 : ℕ) : ℝ) = (m₀ : ℝ) + 1 by push_cast; rfl]; nlinarith
  have hloc := abs_poissonBinomialMeasure_real_singleton_sub_gaussian_le
    (bisectionShiftedParams k n i t) hv_sum_pos (j₀.val + 1)
  rw [hvar_sum, sum_bisectionShiftedParams_eq,
    show 1 / Real.sqrt (2 * Real.pi * v) = G₀ from rfl] at hloc
  have harg : -(1 / (2 * v)) ≤
      -(((j₀.val + 1 : ℕ) : ℝ) - bisectionComponentMean k n i t) ^ 2 / (2 * v) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg hΔ_sq) (mul_nonneg zero_le_two hv_pos.le)
  have hexp_ge : 1 - 1 / (2 * v) ≤
      Real.exp (-(((j₀.val + 1 : ℕ) : ℝ) - bisectionComponentMean k n i t) ^ 2 / (2 * v)) := by
    linarith [Real.add_one_le_exp (-(1 / (2 * v))), Real.exp_le_exp.mpr harg]
  have hG₀_le1 : G₀ ≤ 1 := div_le_one_of_le₀
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three]))
    (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ G₀)
  have hsub : G₀ / (2 * v) ≤ 1 / v := (div_le_div_of_nonneg_right hG₀_le1 (by positivity)).trans
    (one_div_le_one_div_of_le hv_pos (by linarith))
  have hpt : G₀ - 201 / v ≤ branchComponentProb n i (bisectionWord k t) j₀ := by
    rw [branchComponentProb_bisectionWord_eq_shifted_poissonBinomial]
    linarith [(abs_le.mp hloc).1, show G₀ * (1 - 1 / (2 * v)) = G₀ - G₀ / (2 * v) by ring,
      show (1 : ℝ) / v + 200 / v = 201 / v by ring]
  have hlower := hpt.trans (branchComponentProb_le_componentPeak n i (bisectionWord k t) j₀)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Asymptotic Gaussian peak scaling $\sigma_t \cdot \max_j p_{L_t}(j) \to (2\pi)^{-1/2}$. -/
theorem tendsto_std_mul_componentPeak {k : ℕ} {t : Fin (2 ^ k)} {n : ℕ → ℕ} {i : ∀ r, Fin (n r)}
    (hvar : Tendsto (fun r ↦ bisectionComponentVar k (n r) (i r) t) atTop atTop) :
    Tendsto (fun r ↦ bisectionComponentStd k (n r) (i r) t *
      componentPeak (n r) (i r) (bisectionWord k t)) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinv : Tendsto (fun r ↦ 201 / bisectionComponentStd k (n r) (i r) t) atTop (𝓝 0) := by
    simp_rw [bisectionComponentStd_def, div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hvar)).const_mul 201
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hvar.eventually_ge_atTop 1] with r hvr
  set v : ℝ := bisectionComponentVar k (n r) (i r) t; have hv_pos : 0 < v := by linarith
  set sd : ℝ := bisectionComponentStd k (n r) (i r) t
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hv_pos
  have habs := abs_componentPeak_sub_inv_std_sqrt_two_pi_le hvr
  have hin : sd * componentPeak (n r) (i r) (bisectionWord k t) - 1 / Real.sqrt (2 * Real.pi) =
      sd * (componentPeak (n r) (i r) (bisectionWord k t) - 1 / (sd * Real.sqrt (2 * Real.pi))) :=
    by field_simp [hsd_pos.ne']
  rw [Real.norm_eq_abs, hin, abs_mul, abs_of_pos hsd_pos]
  calc sd * |componentPeak (n r) (i r) (bisectionWord k t) - 1 / (sd * Real.sqrt (2 * Real.pi))|
      ≤ sd * (201 / v) := mul_le_mul_of_nonneg_left habs hsd_pos.le
    _ = 201 / sd := by rw [← Real.mul_self_sqrt hv_pos.le]; field_simp [hsd_pos.ne']; rfl
/-- Concrete boundary counterexample to the Gaussian peak-height approximation in
`\label{prop:highest peak}` (`card2.tex`, lines 864–885): for $k = 1$, $t_{\mathrm{tex}} = 1$
(`t = 0`), and fixed position $i_{\mathrm{tex}} = 2$ (`i = ⟨1, _⟩`), for every deck size $n \ge 2$
the variance stays $\sigma_0^2 = 1/4 > 0$ and `componentPeak n i (bisectionWord 1 0) = 1 / 2`,
differing from $(\sigma_0 \sqrt{2\pi})^{-1}$ by strictly more than $1 / 6$. -/
theorem prop_highest_peak_boundary_fixed_pos_gap {n : ℕ} (hn : 2 ≤ n) :
    let i : Fin n := ⟨1, hn⟩
    bisectionComponentVar 1 n i 0 = 1 / 4 ∧
      componentPeak n i (bisectionWord 1 0) = 1 / 2 ∧
      (1 / 6 : ℝ) < |componentPeak n i (bisectionWord 1 0) -
        1 / (bisectionComponentStd 1 n i 0 * Real.sqrt (2 * Real.pi))| := by
  dsimp only
  let i : Fin n := ⟨1, hn⟩
  have hvar : bisectionComponentVar 1 n i 0 = 1 / 4 := by
    rw [bisectionComponentVar_zero_eq]; norm_num [i]
  have hstd : bisectionComponentStd 1 n i 0 = 1 / 2 := by
    rw [bisectionComponentStd_def, hvar,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpeak : componentPeak n i (bisectionWord 1 0) = 1 / 2 := by
    rw [bisectionWord_zero, componentPeak_replicate_false le_rfl i,
      branchComponentProb_replicate_false]
    norm_num [i, Nat.choose]
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  have hgauss_gt : (2 / 3 : ℝ) < 1 / (bisectionComponentStd 1 n i 0 * Real.sqrt (2 * Real.pi)) := by
    rw [hstd,
      show 1 / ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi)) = 2 / Real.sqrt (2 * Real.pi) by ring]
    exact div_lt_div_of_pos_left zero_lt_two hsqrt_pos hsqrt_lt
  refine ⟨hvar, hpeak, ?_⟩
  rw [hpeak]
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
/-- On the top half of the deck (`2 * i.val + 1 ≤ n`), $\sigma_t^2$ is minimized at $t = 0$. -/
theorem bisectionComponentVar_zero_le {k n : ℕ} (hk : 1 ≤ k) {i : Fin n} (hi : 2 * i.val + 1 ≤ n)
    (t : Fin (2 ^ k)) : bisectionComponentVar k n i 0 ≤ bisectionComponentVar k n i t := by
  set q₀ : ℝ := 1 / (2 : ℝ) ^ k; have hq₀_nn : 0 ≤ q₀ * (1 - q₀) := (var_factor_pos hk).le
  have hv0 := bisectionComponentVar_zero_eq k n i
  rcases eq_or_lt_of_le (Nat.zero_le t.val) with ht0 | ht0
  · rw [show t = 0 from Fin.ext (by rw [← ht0]; exact (Nat.zero_mod _).symm)]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt t.isLt) with ht_last | ht_int
    · have hcast : (t.val : ℝ) + 1 = (2 : ℝ) ^ k := by exact_mod_cast ht_last
      have hv_last : bisectionComponentVar k n i t = (n - 1 - i.val : ℝ) * (q₀ * (1 - q₀)) := by
        rw [bisectionComponentVar_def, show ((t.val : ℝ) + 1) / (2 : ℝ) ^ k = 1 from
          hcast ▸ div_self (by positivity), show (t.val : ℝ) / (2 : ℝ) ^ k = 1 - q₀ by
          dsimp only [q₀]; rw [← hcast]; field_simp; ring]; ring
      have hnat : 2 * (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
      rw [hv0, hv_last]; exact mul_le_mul_of_nonneg_right (by linarith) hq₀_nn
    · have hnat : 2 * (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
      have hi_le : (i.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [cast_sub_one_of_fin i]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
      exact hv0.symm ▸ (mul_le_mul_of_nonneg_right hi_le hq₀_nn).trans
        (bisectionComponentVar_interior_ge i ht0 ht_int)
/-- On the top half of the deck (`2 * i.val + 1 ≤ n`), $\sigma_t$ is minimized at $t = 0$. -/
theorem bisectionComponentStd_zero_le {k n : ℕ} (hk : 1 ≤ k) {i : Fin n} (hi : 2 * i.val + 1 ≤ n)
    (t : Fin (2 ^ k)) : bisectionComponentStd k n i 0 ≤ bisectionComponentStd k n i t :=
  Real.sqrt_le_sqrt (bisectionComponentVar_zero_le hk hi t)
/-- On the bottom half (`n ≤ 2 * i.val + 1`), $\sigma_t^2$ is minimized at $t = 2^k - 1$. -/
theorem bisectionComponentVar_last_le {k n : ℕ} (hk : 1 ≤ k) {i : Fin n} (hi : n ≤ 2 * i.val + 1)
    (t : Fin (2 ^ k)) :
    bisectionComponentVar k n i ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ ≤
      bisectionComponentVar k n i t := by
  have hrev0 : Fin.rev (0 : Fin (2 ^ k)) =
      ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ := Fin.ext (by simp [Fin.val_rev])
  have hi_rev : 2 * (Fin.rev i).val + 1 ≤ n := by have := i.isLt; rw [Fin.val_rev]; omega
  have hL := bisectionComponentVar_rev k n (Fin.rev i) 0
  rw [Fin.rev_rev, hrev0] at hL; rw [hL, ← bisectionComponentVar_rev k n i t]
  exact bisectionComponentVar_zero_le hk hi_rev (Fin.rev t)
/-- On the bottom half (`n ≤ 2 * i.val + 1`), $\sigma_t$ is minimized at $t = 2^k - 1$. -/
theorem bisectionComponentStd_last_le {k n : ℕ} (hk : 1 ≤ k) {i : Fin n} (hi : n ≤ 2 * i.val + 1)
    (t : Fin (2 ^ k)) :
    bisectionComponentStd k n i ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ ≤
      bisectionComponentStd k n i t :=
  Real.sqrt_le_sqrt (bisectionComponentVar_last_le hk hi t)
private lemma inv_sqrt_two_pi_sub_four_pi_ge :
    (2 / 21 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi) - 1 / Real.sqrt (4 * Real.pi) := by
  have hsqrt2_ge : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_sqrt2 : 1 / Real.sqrt 2 ≤ 5 / 7 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7 / 5) hsqrt2_ge
    norm_num at this ⊢; exact this
  have hinv_2pi : (1 / 3 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [Real.pi_gt_three]))
      (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four]))
  rw [show 1 / Real.sqrt (4 * Real.pi) = (1 / Real.sqrt 2) * (1 / Real.sqrt (2 * Real.pi)) by
    rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
      Real.sqrt_mul zero_le_two (2 * Real.pi), one_div_mul_one_div]]; nlinarith
/-- Uniform $\Omega(n^{-1/2})$ peak gap between $p_{[1,\dots,1]}$ and every interior leaf $L_t$
($0 < t$, $t + 1 < 2^k$) on the top half (`2 * i.val + 1 ≤ n`) for $k \ge 1$. -/
theorem exists_interior_componentPeak_gap {k : ℕ} (hk : 1 ≤ k) :
    ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (i : Fin n),
      2 * i.val + 1 ≤ n → ∀ (t : Fin (2 ^ k)), 0 < t.val → t.val + 1 < 2 ^ k →
      componentPeak n i (bisectionWord k t) + c / Real.sqrt (n : ℝ) ≤
        componentPeak n i (List.replicate k false) := by
  let q₀ : unitInterval := unitIntervalInvTwoPow k
  have hq₀_pos : 0 < (q₀ : ℝ) := by rw [coe_unitIntervalInvTwoPow]; positivity
  have hq₀_lt : (q₀ : ℝ) < 1 := inv_two_pow_lt_one hk
  set c₀ : ℝ := (q₀ : ℝ) * (1 - (q₀ : ℝ))
  have hc₀_pos : 0 < c₀ := mul_pos hq₀_pos (sub_pos.mpr hq₀_lt)
  set M : ℕ := ⌊(10 ^ 8 : ℝ) / c₀⌋₊; set r_M : ℕ := ⌊((M : ℝ) + 1) * (q₀ : ℝ)⌋₊
  have hr_M_le : r_M ≤ M := by
    have hlt : (r_M : ℝ) < (M : ℝ) + 1 :=
      (Nat.floor_le (by positivity)).trans_lt (mul_lt_of_lt_one_right (by positivity) hq₀_lt)
    rw [← Nat.cast_one, ← Nat.cast_add] at hlt; exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  set p_min : ℝ := (binomial M q₀).real {r_M}
  have hp_min_pos : 0 < p_min := by
    dsimp only [p_min]; rw [binomial_real_singleton]
    have hch : (0 : ℝ) < (M.choose r_M : ℝ) := by exact_mod_cast Nat.choose_pos hr_M_le
    have h1q : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr hq₀_lt; positivity
  set V_req : ℝ := max 1 ((404 / p_min) ^ 2); set N₀ : ℕ := max 2 (⌈V_req / c₀⌉₊ + 1)
  set c : ℝ := min ((1 / 20 : ℝ) / Real.sqrt c₀) (p_min / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨N₀, c, hc_pos, fun n hn i hi_top t ht0 ht1 ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hsqrt_n_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  set v_t : ℝ := bisectionComponentVar k n i t
  have hv_t_ge_n : ((n - 1 : ℕ) : ℝ) * c₀ ≤ v_t := bisectionComponentVar_interior_ge i ht0 ht1
  have hv_t_req : V_req ≤ v_t := ((div_le_iff₀ hc₀_pos).mp ((Nat.le_ceil _).trans
    (by exact_mod_cast Nat.le_sub_one_of_lt ((le_max_right 2 _).trans hn)))).trans hv_t_ge_n
  have hv_t_ge1 : 1 ≤ v_t := (le_max_left 1 _).trans hv_t_req
  have hv_t_pos : 0 < v_t := by linarith
  have hpeak_t_le : componentPeak n i (bisectionWord k t) ≤
      1 / Real.sqrt (2 * Real.pi * v_t) + 201 / v_t := by
    have h := (abs_le.mp (abs_componentPeak_sub_inv_std_sqrt_two_pi_le hv_t_ge1)).2
    rw [bisectionComponentStd_def, ← Real.sqrt_mul hv_t_pos.le, mul_comm] at h; linarith
  have hpeak_0_eq : componentPeak n i (List.replicate k false) =
      (binomial i.val q₀).real {(i.val + 1) / 2 ^ k} := by
    rw [componentPeak_replicate_false hk i, branchComponentProb_replicate_false_eq_binomial]; rfl
  set v₁ : ℝ := (i.val : ℝ) * c₀
  by_cases hv₁_big : (10 ^ 8 : ℝ) < v₁
  · have hi_pos_real : (0 : ℝ) < i.val := by by_contra hle; push Not at hle; nlinarith
    have hi_ge1 : 1 ≤ i.val := Nat.succ_le_of_lt (Nat.cast_pos.mp hi_pos_real)
    have h2v₁_le : 2 * v₁ ≤ v_t := by
      have hnat : 2 * (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi_top
      have hi2 : 2 * (i.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by rw [cast_sub_one_of_fin i]; linarith
      exact (show 2 * v₁ = (2 * (i.val : ℝ)) * c₀ by ring) ▸
        (mul_le_mul_of_nonneg_right hi2 hc₀_pos.le).trans hv_t_ge_n
    have hr₀_near : |(((i.val + 1) / 2 ^ k : ℕ) : ℝ) - (i.val : ℝ) * (q₀ : ℝ)| ≤ 1 := by
      rw [← floor_add_one_mul_inv_two_pow]
      exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (((i.val : ℝ) + 1) * (q₀ : ℝ))],
        by linarith [Nat.floor_le (by positivity : 0 ≤ ((i.val : ℝ) + 1) * (q₀ : ℝ))]⟩
    have hbin_loc := abs_binomial_real_singleton_sub_inv_sqrt_le_of_abs_sub_le_one hi_ge1 hq₀_pos
      hq₀_lt hr₀_near
    rw [show (i.val : ℝ) * (q₀ : ℝ) * (1 - (q₀ : ℝ)) = v₁ by ring] at hbin_loc
    set sd₁ : ℝ := Real.sqrt v₁; have hv₁_pos : 0 < v₁ := by linarith
    have hsd₁_pos : 0 < sd₁ := Real.sqrt_pos.mpr hv₁_pos
    have hsd₁_gt : (10 ^ 4 : ℝ) < sd₁ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 4)]; exact Real.sqrt_lt_sqrt (by norm_num)
        (by linarith)
    have hpeak_0_low : 1 / (Real.sqrt (2 * Real.pi) * sd₁) - 1000 / (v₁ * sd₁) ≤
        componentPeak n i (List.replicate k false) := by
      rw [hpeak_0_eq, show Real.sqrt (2 * Real.pi) * sd₁ = Real.sqrt (2 * Real.pi * v₁) from
        (Real.sqrt_mul (by positivity) v₁).symm]; linarith [(abs_le.mp hbin_loc).1]
    have h1 : 1 / Real.sqrt (2 * Real.pi * v_t) ≤ 1 / (Real.sqrt (4 * Real.pi) * sd₁) := by
      rw [show Real.sqrt (4 * Real.pi) * sd₁ = Real.sqrt (4 * Real.pi * v₁) from
        (Real.sqrt_mul (by positivity) v₁).symm]; exact one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (mul_pos (by linarith [Real.pi_gt_three]) hv₁_pos))
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three]))
    have h2 : 201 / v_t ≤ 101 / v₁ := (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 201)
      (by positivity : 0 < 2 * v₁) h2v₁_le).trans
      ((by rw [div_le_div_iff₀ (by positivity) hv₁_pos]; nlinarith : (201 : ℝ) / (2 * v₁) ≤ _))
    have herr1 : 1000 / (v₁ * sd₁) ≤ (1 / 10 ^ 5 : ℝ) / sd₁ := by
      rw [div_mul_eq_div_div]; refine div_le_div_of_nonneg_right ?_ hsd₁_pos.le
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1000) (by norm_num) hv₁_big.le
      norm_num at this ⊢; exact this
    have herr2 : 101 / v₁ ≤ (101 / 10 ^ 4 : ℝ) / sd₁ := by
      rw [← Real.mul_self_sqrt hv₁_pos.le, ← div_div]; exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsd₁_gt.le) hsd₁_pos.le
    have hlead : (1 / Real.sqrt (2 * Real.pi) - 1 / Real.sqrt (4 * Real.pi)) / sd₁ =
        1 / (Real.sqrt (2 * Real.pi) * sd₁) - 1 / (Real.sqrt (4 * Real.pi) * sd₁) := by
      field_simp [hsd₁_pos.ne']
    have hlead_ge := hlead ▸ div_le_div_of_nonneg_right inv_sqrt_two_pi_sub_four_pi_ge hsd₁_pos.le
    have hnum : (1 / 20 : ℝ) / sd₁ ≤
        (2 / 21 : ℝ) / sd₁ - (1 / 10 ^ 5 : ℝ) / sd₁ - (101 / 10 ^ 4 : ℝ) / sd₁ := by
      rw [← sub_div, ← sub_div]; exact div_le_div_of_nonneg_right (by norm_num) hsd₁_pos.le
    have hsd₁_le_n : sd₁ ≤ Real.sqrt c₀ * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul hc₀_pos.le, mul_comm]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hc₀_pos.le)
    have hc_le : c / Real.sqrt (n : ℝ) ≤ (1 / 20 : ℝ) / sd₁ :=
      (div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
        ((div_div _ _ _).le.trans (div_le_div_of_nonneg_left (by norm_num) hsd₁_pos hsd₁_le_n))
    linarith
  · push Not at hv₁_big
    have hpeak_0_ge_pmin : p_min ≤ componentPeak n i (List.replicate k false) := by
      rw [hpeak_0_eq, ← floor_add_one_mul_inv_two_pow]
      exact binomial_max_le_of_le (Nat.le_floor ((le_div_iff₀ hc₀_pos).mpr hv₁_big)) hq₀_lt r_M
    set sd_t : ℝ := Real.sqrt v_t; have hsd_t_ge1 : 1 ≤ sd_t := Real.sqrt_one ▸
      Real.sqrt_le_sqrt hv_t_ge1
    have hsd_t_req : 404 / p_min ≤ sd_t := Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 404 / p_min) ▸
      Real.sqrt_le_sqrt ((le_max_right 1 _).trans hv_t_req)
    have h1 : 1 / Real.sqrt (2 * Real.pi * v_t) ≤ 1 / sd_t := one_div_le_one_div_of_le (by linarith)
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left hv_t_pos.le (by linarith [Real.pi_gt_three])))
    have h2 : 201 / v_t ≤ 201 / sd_t := div_le_div_of_nonneg_left (by norm_num) (by linarith)
      (by nlinarith [Real.mul_self_sqrt hv_t_pos.le])
    have h202 : 202 / sd_t ≤ p_min / 2 := (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 202)
      (by positivity : 0 < 404 / p_min) hsd_t_req).trans_eq (by field_simp; ring)
    have hc_le_half : c / Real.sqrt (n : ℝ) ≤ p_min / 2 :=
      (div_le_div_of_nonneg_left hc_pos.le zero_lt_one hsqrt_n_ge1).trans
        ((div_one c).le.trans (min_le_right _ _))
    linarith [show 1 / sd_t + 201 / sd_t = 202 / sd_t by ring]
private lemma componentPeak_replicate_true_le_replicate_false {k n : ℕ} (hk : 1 ≤ k) {i : Fin n}
    (hi : 2 * i.val + 1 ≤ n) : componentPeak n i (List.replicate k true) ≤
      componentPeak n i (List.replicate k false) := by
  have hrev := componentPeak_rev n (Fin.rev i) (List.replicate k false)
  rw [Fin.rev_rev, List.map_replicate, Bool.not_false] at hrev
  rw [hrev, componentPeak_replicate_false hk (Fin.rev i), componentPeak_replicate_false hk i,
    branchComponentProb_replicate_false_eq_binomial,
    branchComponentProb_replicate_false_eq_binomial]
  have hm : i.val ≤ (Fin.rev i).val := by have := i.isLt; rw [Fin.val_rev]; omega
  have hmax := binomial_max_le_of_le hm (q := unitIntervalInvTwoPow k) (inv_two_pow_lt_one hk)
    (((Fin.rev i).val + 1) / 2 ^ k); rwa [floor_add_one_mul_inv_two_pow] at hmax
/-- Eventual highest-peak dominance across all positions and leaf components for $k \ge 1$. -/
theorem eventually_componentPeak_bisectionWord_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n in Filter.atTop, ∀ (i : Fin n) (t : Fin (2 ^ k)), componentPeak n i (bisectionWord k t) ≤
      if 2 * i.val + 1 ≤ n then componentPeak n i (List.replicate k false)
      else componentPeak n i (List.replicate k true) := by
  obtain ⟨N₀, c, hc_pos, hgap⟩ := exists_interior_componentPeak_gap hk
  have htop : ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (i : Fin n), 2 * i.val + 1 ≤ n → ∀ (t : Fin (2 ^ k)),
      componentPeak n i (bisectionWord k t) ≤ componentPeak n i (List.replicate k false) := by
    intro n hn i hi t; rcases eq_or_lt_of_le (Nat.zero_le t.val) with ht0 | ht0
    · rw [show t = 0 from Fin.ext (by rw [← ht0]; exact (Nat.zero_mod _).symm), bisectionWord_zero]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt t.isLt) with ht_last | ht_int
      · rw [show t = ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ from
          Fin.ext (by dsimp; omega), bisectionWord_last]
        exact componentPeak_replicate_true_le_replicate_false hk hi
      · linarith [hgap hn i hi t ht0 ht_int, div_nonneg hc_pos.le (Real.sqrt_nonneg (n : ℝ))]
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn i t; split_ifs with hi
  · exact htop hn i hi t
  · have hi_rev : 2 * (Fin.rev i).val + 1 ≤ n := by have := i.isLt; rw [Fin.val_rev]; omega
    have hL := componentPeak_rev n i (bisectionWord k t); rw [map_not_bisectionWord] at hL
    have hR := componentPeak_rev n (Fin.rev i) (List.replicate k false)
    rw [Fin.rev_rev, List.map_replicate, Bool.not_false] at hR
    rw [← hL, hR]; exact htop hn (Fin.rev i) hi_rev (Fin.rev t)
end Papers.arxiv_2205_08793
