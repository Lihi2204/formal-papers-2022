module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v2), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.BanditSetting

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Inverse Gap Weighting Action Selection Kernels and Policy Measurability

This module formalizes measurability of deterministic greedy and optimal policies, the Bochner
integral Cauchy-Schwarz inequality, and the inverse gap weighting (IGW) action selection kernel
`hteigwKernel` together with its parameterized counterpart `hteigwParamKernel` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2203_16668.measurable_greedyPolicy`,
  `Papers.arxiv_2203_16668.measurable_optimalPolicy`,
  `Papers.arxiv_2203_16668.integral_abs_mul_sq_le`,
  `Papers.arxiv_2203_16668.abs_integral_mul_le_sqrt`: measurability of greedy/optimal policies
  and Bochner integral Cauchy-Schwarz inequality.
- `Papers.arxiv_2203_16668.hteigwWeight`, `Papers.arxiv_2203_16668.hteigwKernel`,
  `Papers.arxiv_2203_16668.hteigwParamWeight`, `Papers.arxiv_2203_16668.hteigwParamKernel`,
  `Papers.arxiv_2203_16668.inv_hteigwWeight_le`,
  `Papers.arxiv_2203_16668.sum_hteigwWeight_mul_gap_le`: inverse gap weighting kernel,
  history-parameterized Markov kernel, inverse-probability bound, and gap sum bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v2`):
- Section 4: `hteigwWeight`, `hteigwKernel`, `hteigwParamWeight`,
  `hteigwParamKernel`, `inv_hteigwWeight_le`, `sum_hteigwWeight_mul_gap_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2203_16668

/-! ### 1. Policy Measurability and Cauchy-Schwarz for Bochner Integrals -/

section PolicyAndIntegralHelpers

/-- Every greedy policy induced by a coordinatewise measurable model is measurable. -/
@[fun_prop]
theorem measurable_greedyPolicy {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {g : X → A → ℝ} (hg : ∀ a, Measurable (fun x ↦ g x a)) :
    Measurable (greedyPolicy g) := by
  classical
  let e := Fintype.equivFin A
  have hpre : ∀ a : A, MeasurableSet {x : X | greedyPolicy g x = a} := by
    intro a
    have heq : {x : X | greedyPolicy g x = a} =
        (⋂ a' : A, {x : X | g x a' ≤ g x a}) ∩
          ⋂ j : Fin (Fintype.card A), ⋂ _ : j < e a,
            (⋂ a' : A, {x : X | g x a' ≤ g x (e.symm j)})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, greedyPolicy_apply, argmaxAction_eq_iff,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      rfl
    rw [heq]
    refine (MeasurableSet.iInter fun a' ↦ measurableSet_le (hg a') (hg a)).inter ?_
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (MeasurableSet.iInter fun a' ↦ measurableSet_le (hg a') (hg (e.symm j))).compl
  intro s _
  rw [show greedyPolicy g ⁻¹' s = ⋃ a ∈ s, {x : X | greedyPolicy g x = a} by ext x; simp]
  exact MeasurableSet.biUnion s.to_countable fun a _ ↦ hpre a

/-- The optimal policy `optimalPolicy D` is measurable. -/
@[fun_prop]
theorem measurable_optimalPolicy {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    Measurable (optimalPolicy D) := by
  have heq : optimalPolicy D = greedyPolicy (condMeanReward D) :=
    funext fun x ↦ by rw [optimalPolicy_apply, optimalAction_def, greedyPolicy_apply]
  rw [heq]
  exact measurable_greedyPolicy (measurable_condMeanReward D)

/-- Cauchy-Schwarz inequality for Bochner integrals:
$\big(\int |f\, g|\, d\mu\big)^2 \le \big(\int f^2\, d\mu\big)\big(\int g^2\, d\mu\big)$. -/
theorem integral_abs_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ |f x * g x|) μ) :
    (∫ x, |f x * g x| ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, f x ^ 2 ∂μ
  let B : ℝ := ∫ x, |f x * g x| ∂μ
  let C : ℝ := ∫ x, g x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA : A = 0
  · have hae : ∀ᵐ x ∂μ, f x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp hA
    have hae0 : ∀ᵐ x ∂μ, |f x * g x| = 0 := by
      filter_upwards [hae] with x hx
      rw [sq_eq_zero_iff.mp hx, zero_mul, abs_zero]
    have hB0' : B = 0 := integral_eq_zero_of_ae hae0
    change B ^ 2 ≤ A * C
    rw [hA, hB0']
    norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hnonneg : 0 ≤ ∫ x, (B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2 -
        2 * A * B * |f x * g x|) ∂μ := by
      refine integral_nonneg fun x ↦ ?_
      have hsq : (B * |f x| - A * |g x|) ^ 2 =
          B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2 - 2 * A * B * |f x * g x| := by
        rw [abs_mul]
        nlinarith [sq_abs (f x), sq_abs (g x)]
      rw [← hsq]
      exact sq_nonneg _
    have h12 : Integrable (fun x ↦ B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2) μ :=
      (hf2.const_mul (B ^ 2)).add (hg2.const_mul (A ^ 2))
    rw [integral_sub h12 (hfg.const_mul (2 * A * B)),
      integral_add (hf2.const_mul (B ^ 2)) (hg2.const_mul (A ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnonneg
    have hfact : ∀ a b c : ℝ, b ^ 2 * a + a ^ 2 * c - 2 * a * b * b = a * (a * c - b ^ 2) :=
      fun a b c ↦ by ring
    rw [hfact A B C] at hnonneg
    have hdiff : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hnonneg hA_pos
    linarith

/-- Square-root form of the Cauchy-Schwarz inequality for Bochner integrals:
$\big|\int f\, g\, d\mu\big| \le \sqrt{\int f^2\, d\mu}\,\sqrt{\int g^2\, d\mu}$. -/
theorem abs_integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hA0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ ∫ x, |f x * g x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  calc
    |∫ x, f x * g x ∂μ|
      ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ = √((∫ x, |f x * g x| ∂μ) ^ 2) := (Real.sqrt_sq hB0).symm
    _ ≤ √((∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ)) :=
        Real.sqrt_le_sqrt (integral_abs_mul_sq_le hf2 hg2 hfg.abs)
    _ = √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := Real.sqrt_mul hA0 _

end PolicyAndIntegralHelpers

/-! ### 2. Inverse Gap Weighting (IGW) Action Selection Kernel -/

section IGWKernel

/-- The inverse gap weighting (IGW) action probability assigned to action $a$ at context $x$
under model $g$ and exploration parameter $\gamma \ge 0$:
$$p(a \mid x) = \begin{cases}
\dfrac{1}{K + \gamma(g(x, \hat{a}(x)) - g(x, a))} & a \neq \hat{a}(x), \\
1 - \sum_{a' \neq \hat{a}(x)} p(a' \mid x) & a = \hat{a}(x),
\end{cases}$$
where $K = |\mathcal{A}|$ and $\hat{a}(x) = \pi_g(x)$. -/
def hteigwWeight {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) (γ : ℝ) (x : X) (a : A) : ℝ := by
  classical
  exact
    let K : ℝ := Fintype.card A
    let aHat := greedyPolicy g x
    if a = aHat then
      1 - ∑ a' ∈ Finset.univ.erase aHat, 1 / (K + γ * (g x aHat - g x a'))
    else
      1 / (K + γ * (g x aHat - g x a))

/-- Definitional unfolding of `hteigwWeight`. -/
theorem hteigwWeight_def {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) (γ : ℝ) (x : X) (a : A) :
    hteigwWeight g γ x a = by
      classical
      exact
        let K : ℝ := Fintype.card A
        let aHat := greedyPolicy g x
        if a = aHat then
          1 - ∑ a' ∈ Finset.univ.erase aHat, 1 / (K + γ * (g x aHat - g x a'))
        else
          1 / (K + γ * (g x aHat - g x a)) := by rfl

/-- Evaluation of `hteigwWeight` on non-greedy actions. -/
theorem hteigwWeight_apply_ne {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) (γ : ℝ) (x : X) {a : A} (hne : a ≠ greedyPolicy g x) :
    hteigwWeight g γ x a =
      1 / ((Fintype.card A : ℝ) + γ * (g x (greedyPolicy g x) - g x a)) := by
  classical
  rw [hteigwWeight_def]
  dsimp only
  split_ifs
  · contradiction
  · rfl

/-- Evaluation of `hteigwWeight` on the greedy action $\pi_g(x)$. -/
theorem hteigwWeight_apply_greedy {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) (γ : ℝ) (x : X) :
    hteigwWeight g γ x (greedyPolicy g x) = by
      classical
      exact 1 - ∑ a' ∈ Finset.univ.erase (greedyPolicy g x),
        1 / ((Fintype.card A : ℝ) + γ * (g x (greedyPolicy g x) - g x a')) := by
  classical
  rw [hteigwWeight_def]
  dsimp only
  split_ifs
  · rfl
  · contradiction

private lemma hteigwWeight_term_pos {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : X) (a : A) :
    0 < 1 / ((Fintype.card A : ℝ) + γ * (g x (greedyPolicy g x) - g x a)) := by
  have hK : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hgap : 0 ≤ g x (greedyPolicy g x) - g x a := sub_nonneg.mpr (le_greedyPolicy g x a)
  exact one_div_pos.mpr (by nlinarith)

private lemma hteigwWeight_term_le_one_div_card {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : X) (a : A) :
    1 / ((Fintype.card A : ℝ) + γ * (g x (greedyPolicy g x) - g x a)) ≤
      1 / (Fintype.card A : ℝ) := by
  have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hgap : 0 ≤ g x (greedyPolicy g x) - g x a := sub_nonneg.mpr (le_greedyPolicy g x a)
  exact one_div_le_one_div_of_le hK (by nlinarith)

/-- Lower bound $1 / K \le p(a_{\mathrm{greedy}} \mid x)$ on the greedy action probability. -/
theorem one_div_card_le_hteigwWeight_greedy {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : X) :
    1 / (Fintype.card A : ℝ) ≤ hteigwWeight g γ x (greedyPolicy g x) := by
  classical
  rw [hteigwWeight_apply_greedy]
  have hsum : ∑ a' ∈ Finset.univ.erase (greedyPolicy g x),
      1 / ((Fintype.card A : ℝ) + γ * (g x (greedyPolicy g x) - g x a')) ≤
      1 - 1 / (Fintype.card A : ℝ) := by
    calc
      ∑ a' ∈ Finset.univ.erase (greedyPolicy g x),
          1 / ((Fintype.card A : ℝ) + γ * (g x (greedyPolicy g x) - g x a'))
        ≤ ∑ _a' ∈ Finset.univ.erase (greedyPolicy g x), (1 / (Fintype.card A : ℝ)) :=
          Finset.sum_le_sum fun a' _ ↦ hteigwWeight_term_le_one_div_card g hγ x a'
      _ = ((Finset.univ.erase (greedyPolicy g x)).card : ℝ) * (1 / (Fintype.card A : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card A - 1 : ℕ) : ℝ) * (1 / (Fintype.card A : ℝ)) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      _ = 1 - 1 / (Fintype.card A : ℝ) := by
          have hK_ge : 1 ≤ Fintype.card A := Fintype.card_pos
          have hK_ne : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := A)
          rw [Nat.cast_sub hK_ge, Nat.cast_one]
          field_simp
  linarith

/-- Every action receives strictly positive probability under `hteigwWeight` when $\gamma \ge 0$. -/
theorem hteigwWeight_pos {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : X) (a : A) :
    0 < hteigwWeight g γ x a := by
  by_cases ha : a = greedyPolicy g x
  · subst ha
    have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
    exact lt_of_lt_of_le (one_div_pos.mpr hK) (one_div_card_le_hteigwWeight_greedy g hγ x)
  · rw [hteigwWeight_apply_ne g γ x ha]
    exact hteigwWeight_term_pos g hγ x a

/-- Nonnegativity of `hteigwWeight` when $\gamma \ge 0$. -/
theorem hteigwWeight_nonneg {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : X) (a : A) :
    0 ≤ hteigwWeight g γ x a :=
  (hteigwWeight_pos g hγ x a).le

/-- The IGW weights sum to $1$ over all actions at every context. -/
theorem sum_hteigwWeight_eq_one {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) (γ : ℝ) (x : X) :
    ∑ a : A, hteigwWeight g γ x a = 1 := by
  classical
  let aHat := greedyPolicy g x
  rw [← Finset.add_sum_erase Finset.univ (fun a ↦ hteigwWeight g γ x a) (Finset.mem_univ aHat),
    hteigwWeight_apply_greedy]
  have hcongr : ∑ a' ∈ Finset.univ.erase aHat, hteigwWeight g γ x a' =
      ∑ a' ∈ Finset.univ.erase aHat,
        1 / ((Fintype.card A : ℝ) + γ * (g x aHat - g x a')) :=
    Finset.sum_congr rfl fun a' ha' ↦ hteigwWeight_apply_ne g γ x (Finset.ne_of_mem_erase ha')
  rw [hcongr, sub_add_cancel]

/-- Pointwise inverse-probability bound for IGW weights: for all $a \in \mathcal{A}$,
$\frac{1}{p(a \mid x)} \le K + \gamma(g(x, \pi_g(x)) - g(x, a))$. -/
theorem inv_hteigwWeight_le {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : X) (a : A) :
    1 / hteigwWeight g γ x a ≤
      (Fintype.card A : ℝ) + γ * (g x (greedyPolicy g x) - g x a) := by
  by_cases ha : a = greedyPolicy g x
  · subst ha
    have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
    simpa using one_div_le_one_div_of_le (one_div_pos.mpr hK)
      (one_div_card_le_hteigwWeight_greedy g hγ x)
  · rw [hteigwWeight_apply_ne g γ x ha, one_div_one_div]

/-- Action-gap weighted sum bound for IGW weights: for $\gamma > 0$,
$\sum_{a \in \mathcal{A}} p(a \mid x)(g(x, \pi_g(x)) - g(x, a)) \le \frac{K}{\gamma}$. -/
theorem sum_hteigwWeight_mul_gap_le {X : Type*} {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) {γ : ℝ} (hγ : 0 < γ) (x : X) :
    ∑ a : A, hteigwWeight g γ x a * (g x (greedyPolicy g x) - g x a) ≤
      (Fintype.card A : ℝ) / γ := by
  have hterm : ∀ a : A,
      hteigwWeight g γ x a * (g x (greedyPolicy g x) - g x a) ≤ 1 / γ := by
    intro a
    by_cases ha : a = greedyPolicy g x
    · subst ha
      simp only [sub_self, mul_zero]
      exact one_div_nonneg.mpr hγ.le
    · rw [hteigwWeight_apply_ne g γ x ha, one_div_mul_eq_div]
      have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
      have hgap : 0 ≤ g x (greedyPolicy g x) - g x a := sub_nonneg.mpr (le_greedyPolicy g x a)
      have hden : 0 < (Fintype.card A : ℝ) + γ * (g x (greedyPolicy g x) - g x a) := by
        nlinarith
      rw [div_le_div_iff₀ hden hγ]
      nlinarith
  calc
    ∑ a : A, hteigwWeight g γ x a * (g x (greedyPolicy g x) - g x a)
      ≤ ∑ _a : A, (1 / γ) := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (Fintype.card A : ℝ) / γ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Measurability of `x ↦ hteigwWeight g (γ x) x a` for coordinatewise measurable `g` and
measurable `γ`. -/
@[fun_prop]
theorem measurable_hteigwWeight_var {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) (hg : ∀ a, Measurable (fun x ↦ g x a))
    (γ : X → ℝ) (hγ : Measurable γ) (a : A) :
    Measurable (fun x ↦ hteigwWeight g (γ x) x a) := by
  classical
  let : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  have hgp : Measurable (greedyPolicy g) := measurable_greedyPolicy hg
  have heq : (fun x ↦ hteigwWeight g (γ x) x a) = fun x ↦
      ∑ aHat : A, if greedyPolicy g x = aHat then
        (if a = aHat then
          1 - ∑ a' ∈ Finset.univ.erase aHat,
            1 / ((Fintype.card A : ℝ) + γ x * (g x aHat - g x a'))
        else
          1 / ((Fintype.card A : ℝ) + γ x * (g x aHat - g x a)))
      else 0 := by
    ext x
    simp [hteigwWeight_def]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun aHat _ ↦ ?_
  refine Measurable.ite (hgp (measurableSet_singleton aHat)) ?_ measurable_const
  split_ifs
  · refine measurable_const.sub (Finset.measurable_sum _ fun a' _ ↦ ?_)
    exact measurable_const.div (measurable_const.add (hγ.mul ((hg aHat).sub (hg a'))))
  · exact measurable_const.div (measurable_const.add (hγ.mul ((hg aHat).sub (hg a))))

/-- Measurability of `x ↦ hteigwWeight g γ x a` for coordinatewise measurable `g`. -/
@[fun_prop]
theorem measurable_hteigwWeight {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A]
    (g : X → A → ℝ) (hg : ∀ a, Measurable (fun x ↦ g x a)) (γ : ℝ) (a : A) :
    Measurable (fun x ↦ hteigwWeight g γ x a) :=
  measurable_hteigwWeight_var g hg (fun _ ↦ γ) measurable_const a

/-- The inverse gap weighting (IGW) action selection Markov kernel $p(\cdot \mid x)$ associated
with model $g$ and exploration parameter $\gamma \ge 0$. -/
def hteigwKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (g : X → A → ℝ) (hg : ∀ a, Measurable (fun x ↦ g x a))
    (γ : ℝ) (_hγ : 0 ≤ γ) : Kernel X A where
  toFun x := Measure.sum fun a : A ↦ ENNReal.ofReal (hteigwWeight g γ x a) • Measure.dirac a
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x ↦ (Measure.sum fun a : A ↦
        ENNReal.ofReal (hteigwWeight g γ x a) • Measure.dirac a) s) =
        fun x ↦ ∑ a : A, ENNReal.ofReal (hteigwWeight g γ x a) * Measure.dirac a s := by
      ext x
      rw [Measure.sum_apply
        (fun a : A ↦ ENNReal.ofReal (hteigwWeight g γ x a) • Measure.dirac a) hs, tsum_fintype]
      simp_rw [smul_apply, smul_eq_mul]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    rw [Measure.dirac_apply' a hs]
    exact (measurable_hteigwWeight g hg γ a).ennreal_ofReal.mul_const _

/-- Definitional unfolding of `hteigwKernel` at context `x`. -/
theorem hteigwKernel_apply {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (g : X → A → ℝ) (hg : ∀ a, Measurable (fun x ↦ g x a))
    (γ : ℝ) (hγ : 0 ≤ γ) (x : X) :
    hteigwKernel g hg γ hγ x =
      Measure.sum fun a : A ↦ ENNReal.ofReal (hteigwWeight g γ x a) • Measure.dirac a := by
  rfl

/-- Every IGW action selection kernel is a Markov kernel. -/
instance isMarkovKernel_hteigwKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (g : X → A → ℝ) (hg : ∀ a, Measurable (fun x ↦ g x a))
    (γ : ℝ) (hγ : 0 ≤ γ) :
    IsMarkovKernel (hteigwKernel g hg γ hγ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [hteigwKernel_apply,
    Measure.sum_apply (fun a : A ↦ ENNReal.ofReal (hteigwWeight g γ x a) • Measure.dirac a)
      MeasurableSet.univ,
    tsum_fintype]
  have hterm : ∀ a : A, (ENNReal.ofReal (hteigwWeight g γ x a) • Measure.dirac a) Set.univ =
      ENNReal.ofReal (hteigwWeight g γ x a) := fun a ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' a MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hteigwWeight_nonneg g hγ x a),
    sum_hteigwWeight_eq_one, ENNReal.ofReal_one]

/-- Singleton probability mass under `hteigwKernel g hg γ hγ`. -/
@[simp, grind =]
theorem hteigwKernel_real_singleton {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (g : X → A → ℝ) (hg : ∀ a, Measurable (fun x ↦ g x a))
    (γ : ℝ) (hγ : 0 ≤ γ) (x : X) (a : A) :
    (hteigwKernel g hg γ hγ x).real {a} = hteigwWeight g γ x a := by
  classical
  rw [Measure.real, hteigwKernel_apply,
    Measure.sum_apply (fun a' : A ↦ ENNReal.ofReal (hteigwWeight g γ x a') • Measure.dirac a')
      (measurableSet_singleton a),
    tsum_fintype]
  have hterm : ∀ a' : A, (ENNReal.ofReal (hteigwWeight g γ x a') • Measure.dirac a') {a} =
      if a' = a then ENNReal.ofReal (hteigwWeight g γ x a) else 0 := fun a' ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' a' (measurableSet_singleton a),
      Set.indicator_singleton, Pi.one_apply]
    by_cases h : a' = a
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp [ENNReal.toReal_ofReal (hteigwWeight_nonneg g hγ x a)]

/-- History- or parameter-indexed IGW action weight $p_\theta(a \mid x)$. -/
def hteigwParamWeight {Θ X A : Type*} [Fintype A] [Nonempty A]
    (g : Θ → X → A → ℝ) (γ : Θ → ℝ) (q : Θ × X) (a : A) : ℝ :=
  hteigwWeight (g q.1) (γ q.1) q.2 a

/-- Definitional unfolding of `hteigwParamWeight`. -/
theorem hteigwParamWeight_def {Θ X A : Type*} [Fintype A] [Nonempty A]
    (g : Θ → X → A → ℝ) (γ : Θ → ℝ) (q : Θ × X) (a : A) :
    hteigwParamWeight g γ q a = hteigwWeight (g q.1) (γ q.1) q.2 a := by rfl

/-- Joint measurability of `(θ, x) ↦ hteigwParamWeight g γ (θ, x) a`. -/
@[fun_prop]
theorem measurable_hteigwParamWeight {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Fintype A] [Nonempty A]
    (g : Θ → X → A → ℝ) (hg : ∀ a, Measurable (fun q : Θ × X ↦ g q.1 q.2 a))
    (γ : Θ → ℝ) (hγ : Measurable γ) (a : A) :
    Measurable (fun q : Θ × X ↦ hteigwParamWeight g γ q a) := by
  have heq : (fun q : Θ × X ↦ hteigwParamWeight g γ q a) =
      fun q ↦ hteigwWeight (fun q' : Θ × X ↦ g q'.1 q'.2) (γ q.1) q a := by
    ext ⟨θ, x⟩
    have hg_eq : greedyPolicy (fun q' : Θ × X ↦ g q'.1 q'.2) (θ, x) = greedyPolicy (g θ) x := by
      simp only [greedyPolicy_apply]
    rw [hteigwParamWeight_def]
    by_cases h1 : a = greedyPolicy (g θ) x
    · have h2 : a = greedyPolicy (fun q' : Θ × X ↦ g q'.1 q'.2) (θ, x) := h1.trans hg_eq.symm
      nth_rw 1 [h1]
      rw [hteigwWeight_apply_greedy, h2, hteigwWeight_apply_greedy, hg_eq]
    · have h2 : a ≠ greedyPolicy (fun q' : Θ × X ↦ g q'.1 q'.2) (θ, x) :=
        fun h ↦ h1 (h.trans hg_eq)
      rw [hteigwWeight_apply_ne _ _ _ h1, hteigwWeight_apply_ne _ _ _ h2, hg_eq]
  rw [heq]
  exact measurable_hteigwWeight_var (fun q' : Θ × X ↦ g q'.1 q'.2) hg
    (γ ∘ Prod.fst) (hγ.comp measurable_fst) a

/-- Parameterized IGW action-selection Markov kernel `Kernel (Θ × X) A` used when history
determines both the treatment effect estimate $g_\theta$ and exploration rate $\gamma_\theta$. -/
def hteigwParamKernel {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Fintype A] [Nonempty A] [MeasurableSpace A]
    (g : Θ → X → A → ℝ) (hg : ∀ a, Measurable (fun q : Θ × X ↦ g q.1 q.2 a))
    (γ : Θ → ℝ) (hγ_meas : Measurable γ) (_hγ_nonneg : ∀ θ, 0 ≤ γ θ) :
    Kernel (Θ × X) A where
  toFun q :=
    Measure.sum fun a : A ↦ ENNReal.ofReal (hteigwParamWeight g γ q a) • Measure.dirac a
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun q : Θ × X ↦ (Measure.sum fun a : A ↦
        ENNReal.ofReal (hteigwParamWeight g γ q a) • Measure.dirac a) s) =
        fun q ↦ ∑ a : A, ENNReal.ofReal (hteigwParamWeight g γ q a) * Measure.dirac a s := by
      ext q
      rw [Measure.sum_apply
        (fun a : A ↦ ENNReal.ofReal (hteigwParamWeight g γ q a) • Measure.dirac a) hs,
        tsum_fintype]
      simp_rw [smul_apply, smul_eq_mul]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    rw [Measure.dirac_apply' a hs]
    exact (measurable_hteigwParamWeight g hg γ hγ_meas a).ennreal_ofReal.mul_const _

/-- Definitional unfolding of `hteigwParamKernel` at `(θ, x)`. -/
theorem hteigwParamKernel_def {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Fintype A] [Nonempty A] [MeasurableSpace A]
    (g : Θ → X → A → ℝ) (hg : ∀ a, Measurable (fun q : Θ × X ↦ g q.1 q.2 a))
    (γ : Θ → ℝ) (hγ_meas : Measurable γ) (hγ_nonneg : ∀ θ, 0 ≤ γ θ) (q : Θ × X) :
    hteigwParamKernel g hg γ hγ_meas hγ_nonneg q =
      Measure.sum fun a : A ↦ ENNReal.ofReal (hteigwParamWeight g γ q a) • Measure.dirac a := by
  rfl

/-- Every parameterized IGW action selection kernel is a Markov kernel. -/
instance isMarkovKernel_hteigwParamKernel {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Fintype A] [Nonempty A] [MeasurableSpace A]
    (g : Θ → X → A → ℝ) (hg : ∀ a, Measurable (fun q : Θ × X ↦ g q.1 q.2 a))
    (γ : Θ → ℝ) (hγ_meas : Measurable γ) (hγ_nonneg : ∀ θ, 0 ≤ γ θ) :
    IsMarkovKernel (hteigwParamKernel g hg γ hγ_meas hγ_nonneg) := by
  refine ⟨fun ⟨θ, x⟩ ↦ ⟨?_⟩⟩
  rw [hteigwParamKernel_def,
    Measure.sum_apply
      (fun a : A ↦ ENNReal.ofReal (hteigwParamWeight g γ (θ, x) a) • Measure.dirac a)
      MeasurableSet.univ,
    tsum_fintype]
  have hterm : ∀ a : A, (ENNReal.ofReal (hteigwParamWeight g γ (θ, x) a) • Measure.dirac a)
      Set.univ = ENNReal.ofReal (hteigwWeight (g θ) (γ θ) x a) := fun a ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' a MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one, hteigwParamWeight_def]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hteigwWeight_nonneg (g θ) (hγ_nonneg θ) x a),
    sum_hteigwWeight_eq_one, ENNReal.ofReal_one]

/-- Fiberwise evaluation of `hteigwParamKernel` at `(θ, x)` coincides with `hteigwKernel` at
`(g θ, γ θ)`. -/
@[simp, grind =]
theorem hteigwParamKernel_apply {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [Fintype A] [Nonempty A] [MeasurableSpace A]
    (g : Θ → X → A → ℝ) (hg : ∀ a, Measurable (fun q : Θ × X ↦ g q.1 q.2 a))
    (γ : Θ → ℝ) (hγ_meas : Measurable γ) (hγ_nonneg : ∀ θ, 0 ≤ γ θ) (θ : Θ) (x : X) :
    hteigwParamKernel g hg γ hγ_meas hγ_nonneg (θ, x) =
      hteigwKernel (g θ) (fun a ↦ (hg a).comp measurable_prodMk_left) (γ θ) (hγ_nonneg θ) x := by
  ext s hs
  rw [hteigwParamKernel_def, hteigwKernel_apply]
  rfl

end IGWKernel

end Papers.arxiv_2203_16668
