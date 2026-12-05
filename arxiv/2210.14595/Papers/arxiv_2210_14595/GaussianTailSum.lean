module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2210_14595.Defs
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Exponentially Weighted Tail Sums and Gaussian Weighted-Norm Concentration

This module proves Theorem 2 (`\label{thm:exp_weight_sum}`) on sub-Gaussian-like tails of
exponentially weighted sums of dependent random variables, together with the multivariate
Gaussian weighted-norm union bound, the dimension-free $\chi^2(n)$ Chernoff bound (used for the
sharp constant $c$ in Corollary 1), and the Gaussian fourth-moment Loewner domination bound.

## Main declarations

- `Papers.«arxiv-2210.14595».thm_exp_weight_sum`: tail bound for
  $S_k = \sum_{i=0}^k \varrho^{k-i} X_i$ when each $X_i$ satisfies
  $\mathbb{P}(X_i \ge b) \le C_1 \exp(-C_2 b^2)$ (Theorem 2).
- `Papers.«arxiv-2210.14595».gaussian_weighted_norm_tail_union`: coordinate union-bound tail
  estimate $\mathbb{P}(\|Y\|_P \ge a) \le 2n \exp(-a^2 / (2n\|W\|\|P\|))$ for
  $Y \sim \mathcal{N}(0, W)$.
- `Papers.«arxiv-2210.14595».gaussian_weighted_norm_tail_chernoff`: dimension-free quadratic-form
  Chernoff bound $\mathbb{P}(\|Y\|_P \ge a) \le 2^n \exp(-a^2 / (4\|W\|\|P\|))$ for
  $Y \sim \mathcal{N}(0, W)$.
- `Papers.«arxiv-2210.14595».integrable_posDefVecNorm_pow_four_gaussian`: integrability of
  $\|Y\|_P^4$ for centered multivariate Gaussian $Y$.
- `Papers.«arxiv-2210.14595».gaussian_weighted_norm_pow_four_le`: fourth-moment bound
  $\mathbb{E}[\|Y\|_P^4] \le \|P\|_{\tilde{W}^{-1}}^2 (n^2 + 2n)$ when
  $Y \sim \mathcal{N}(0, W_s)$ and $0 \preceq W_s \preceq \tilde{W}$.

## Source correspondence

- `theory.tex` (`\label{thm:exp_weight_sum}`, lines 84–96):
  `thm_exp_weight_sum`.
- `proof_gauss.tex` (`Section Proof of Theorem 2`, lines 1–33):
  `thm_exp_weight_sum`.
- `proof_opt.tex` (lines 81, 111–114, 156):
  `gaussian_weighted_norm_tail_union`, `gaussian_weighted_norm_pow_four_le`.

## Formalization notes

None in the statement of Theorem 2 (`theory.tex` lines 84–96). In `proof_gauss.tex` line 17, the
proof writes $\alpha^i - 1 \le i(\alpha - 1)$ for $\alpha > 1$ (reversing Bernoulli's inequality;
the true inequality $\alpha^i - 1 \ge i(\alpha - 1)$ is what yields $\beta^{\alpha^i - 1} \le
\beta^{i(\alpha - 1)}$ since $0 < \beta \le 1/2$), and line 29 prints $\le (\alpha - 1)/2$ for
$\ge (\alpha - 1)/2$; the theorem conclusion itself is completely valid.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2210_14595

section TailSum

private lemma measureReal_biUnion_finset_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {α : Type*} (s : Finset α) (f : α → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma sum_beta_pow_alpha_le {α β : ℝ} (hα : 1 < α) (hβ_pos : 0 < β) (hβ_half : β ≤ 1 / 2)
    (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), β ^ (α ^ m) ≤ 2 * β / min (α - 1) 1 := by
  have hβ_lt_one : β < 1 := by linarith
  have hβ_le_one : β ≤ 1 := hβ_lt_one.le
  have hα_pos : 0 < α := by linarith
  have hαm1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hterm : ∀ m ∈ Finset.range (k + 1), β ^ (α ^ m) ≤ β * (β ^ (α - 1)) ^ m := by
    intro m _
    have hbern : 1 + (m : ℝ) * (α - 1) ≤ α ^ m := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ α - 1) m
      simpa [add_sub_cancel] using h1
    have hexp_ge : 1 + (m : ℝ) * (α - 1) ≤ α ^ m := hbern
    have hrpow : β ^ (α ^ m) ≤ β ^ (1 + (m : ℝ) * (α - 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_le_one hexp_ge
    calc β ^ (α ^ m)
        ≤ β ^ (1 + (m : ℝ) * (α - 1)) := hrpow
      _ = β ^ (1 : ℝ) * β ^ ((m : ℝ) * (α - 1)) := Real.rpow_add hβ_pos 1 _
      _ = β * (β ^ (α - 1)) ^ (m : ℝ) := by
          rw [Real.rpow_one, mul_comm (m : ℝ) (α - 1), Real.rpow_mul hβ_pos.le]
      _ = β * (β ^ (α - 1)) ^ m := by rw [Real.rpow_natCast]
  have hgeom_r_lt : β ^ (α - 1) < 1 := Real.rpow_lt_one hβ_pos.le hβ_lt_one hαm1_pos
  have hgeom_r_nn : 0 ≤ β ^ (α - 1) := Real.rpow_nonneg hβ_pos.le _
  have hsum_geom : ∑ m ∈ Finset.range (k + 1), (β ^ (α - 1)) ^ m ≤ (1 - β ^ (α - 1))⁻¹ := by
    rw [geom_sum_eq hgeom_r_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hgeom_r_nn (k + 1)])
      (sub_pos.mpr hgeom_r_lt).le
  have hdenom : min (α - 1) 1 / 2 ≤ 1 - β ^ (α - 1) := by
    rcases le_or_gt 2 α with hα2 | hα2
    · have hmin : min (α - 1) 1 = 1 := min_eq_right (by linarith)
      rw [hmin]
      have hpow1 : β ^ (α - 1) ≤ β := by
        calc β ^ (α - 1)
            ≤ β ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_le_one (by linarith)
          _ = β := Real.rpow_one β
      linarith
    · have hmin : min (α - 1) 1 = α - 1 := min_eq_left (by linarith)
      rw [hmin]
      have hr0 : 0 ≤ α - 1 := hαm1_pos.le
      have hr1 : 0 ≤ 1 - (α - 1) := by linarith
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hr0 hr1 hβ_pos.le zero_le_one
        (add_sub_cancel (α - 1) 1)
      rw [Real.one_rpow, mul_one, mul_one] at hamgm
      have h1mb : 1 / 2 ≤ 1 - β := by linarith
      calc (α - 1) / 2
          = (α - 1) * (1 / 2) := by ring
        _ ≤ (α - 1) * (1 - β) := mul_le_mul_of_nonneg_left h1mb hr0
        _ = 1 - ((α - 1) * β + (1 - (α - 1))) := by ring
        _ ≤ 1 - β ^ (α - 1) := sub_le_sub_left hamgm 1
  have hmin_pos : 0 < min (α - 1) 1 := lt_min hαm1_pos zero_lt_one
  have hdenom_pos : 0 < min (α - 1) 1 / 2 := half_pos hmin_pos
  have hinv_le : (1 - β ^ (α - 1))⁻¹ ≤ (min (α - 1) 1 / 2)⁻¹ :=
    inv_anti₀ hdenom_pos hdenom
  calc ∑ m ∈ Finset.range (k + 1), β ^ (α ^ m)
      ≤ ∑ m ∈ Finset.range (k + 1), β * (β ^ (α - 1)) ^ m := Finset.sum_le_sum hterm
    _ = β * ∑ m ∈ Finset.range (k + 1), (β ^ (α - 1)) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ β * (1 - β ^ (α - 1))⁻¹ := mul_le_mul_of_nonneg_left hsum_geom hβ_pos.le
    _ ≤ β * (min (α - 1) 1 / 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hβ_pos.le
    _ = 2 * β / min (α - 1) 1 := by field_simp

/-- **Theorem 2** (`\label{thm:exp_weight_sum}`): Tail bound for an exponentially weighted sum
$S_k = \sum_{i=0}^k \varrho^{k-i} X_i$ of potentially dependent random variables with
Gaussian-like tails $\mathbb{P}(X_i \ge b) \le C_1 \exp(-C_2 b^2)$. For $0 < \varrho < 1$ and
$a \ge 2 C_2^{-1/2} (1 - \varrho^{1/2})^{-1}$,
$$\mathbb{P}(S_k \ge a) \le \frac{2 C_1}{\min\{\varrho^{-1} - 1, 1\}}
  \exp\left(-(1 - \varrho^{1/2})^2 C_2 a^2\right).$$ -/
theorem thm_exp_weight_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (C₁ C₂ ϱ : ℝ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hϱ : 0 < ϱ ∧ ϱ < 1)
    (hX_tail : ∀ i : ℕ, ∀ b : ℝ, 0 < b →
      μ.real {ω | b ≤ X i ω} ≤ C₁ * Real.exp (-C₂ * b ^ 2))
    (k : ℕ) (a : ℝ) (ha : 2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - ϱ ^ (1 / 2 : ℝ))⁻¹ ≤ a) :
    μ.real {ω | a ≤ ∑ i ∈ Finset.range (k + 1), ϱ ^ (k - i) * X i ω} ≤
      (2 * C₁ * (min (ϱ⁻¹ - 1) 1)⁻¹) * Real.exp (-((1 - ϱ ^ (1 / 2 : ℝ)) ^ 2 * C₂) * a ^ 2) := by
  set σ : ℝ := ϱ ^ (1 / 2 : ℝ)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hϱ.1 _
  have hσ_lt : σ < 1 := Real.rpow_lt_one hϱ.1.le hϱ.2 (by norm_num)
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt
  have hσ_sq : σ ^ 2 = ϱ := by
    dsimp [σ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hϱ.1.le]
    norm_num
  have hC₂_rpow_pos : 0 < C₂ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hC₂ _
  have ha_pos : 0 < a := by
    have hpos : 0 < 2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - σ)⁻¹ := by positivity
    exact hpos.trans_le ha
  have hsum_weights : ∑ i ∈ Finset.range (k + 1), σ ^ (k - i) * ((1 - σ) * a) < a := by
    have hrefl : ∑ i ∈ Finset.range (k + 1), σ ^ (k - i) =
        ∑ m ∈ Finset.range (k + 1), σ ^ m := by
      simpa using Finset.sum_range_reflect (fun m ↦ σ ^ m) (k + 1)
    have hgeom : (∑ m ∈ Finset.range (k + 1), σ ^ m) * (1 - σ) = 1 - σ ^ (k + 1) := by
      rw [geom_sum_eq hσ_lt.ne]
      have hne : σ - 1 ≠ 0 := by linarith
      field_simp
      ring
    calc ∑ i ∈ Finset.range (k + 1), σ ^ (k - i) * ((1 - σ) * a)
        = ((∑ i ∈ Finset.range (k + 1), σ ^ (k - i)) * (1 - σ)) * a := by
            rw [← Finset.sum_mul]
            ring
      _ = (1 - σ ^ (k + 1)) * a := by rw [hrefl, hgeom]
      _ < 1 * a := mul_lt_mul_of_pos_right (by linarith [pow_pos hσ_pos (k + 1)]) ha_pos
      _ = a := one_mul a
  have hsub : {ω | a ≤ ∑ i ∈ Finset.range (k + 1), ϱ ^ (k - i) * X i ω} ⊆
      ⋃ i ∈ Finset.range (k + 1), {ω | (σ / ϱ) ^ (k - i) * (1 - σ) * a ≤ X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ i ∈ Finset.range (k + 1), ϱ ^ (k - i) * X i ω <
        ∑ i ∈ Finset.range (k + 1), σ ^ (k - i) * ((1 - σ) * a) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ fun i hi ↦ ?_
      have hi_lt := hall i hi
      have hϱ_pow_pos : 0 < ϱ ^ (k - i) := pow_pos hϱ.1 (k - i)
      have hmul : ϱ ^ (k - i) * X i ω < ϱ ^ (k - i) * ((σ / ϱ) ^ (k - i) * (1 - σ) * a) :=
        mul_lt_mul_of_pos_left hi_lt hϱ_pow_pos
      have heq_w : ϱ ^ (k - i) * ((σ / ϱ) ^ (k - i) * (1 - σ) * a) =
          σ ^ (k - i) * ((1 - σ) * a) := by
        rw [div_pow, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hϱ_pow_pos.ne']
        ring
      rwa [heq_w] at hmul
    linarith
  set β : ℝ := Real.exp (-((1 - σ) ^ 2 * C₂) * a ^ 2)
  set α : ℝ := ϱ⁻¹
  have hβ_pos : 0 < β := Real.exp_pos _
  have hβ_half : β ≤ 1 / 2 := by
    have hC₂_inv : C₂ ^ (-(1 / 2 : ℝ)) * C₂ ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hC₂]
      simp
    have hprod2 : 2 ≤ (1 - σ) * C₂ ^ (1 / 2 : ℝ) * a := by
      have hmul := mul_le_mul_of_nonneg_left ha
        (mul_nonneg h1mσ_pos.le (Real.rpow_nonneg hC₂.le (1 / 2 : ℝ)))
      have heq : (1 - σ) * C₂ ^ (1 / 2 : ℝ) * (2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - σ)⁻¹) = 2 := by
        calc (1 - σ) * C₂ ^ (1 / 2 : ℝ) * (2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - σ)⁻¹)
            = 2 * ((1 - σ) * (1 - σ)⁻¹) * (C₂ ^ (-(1 / 2 : ℝ)) * C₂ ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * 1 * 1 := by rw [mul_inv_cancel₀ h1mσ_pos.ne', hC₂_inv]
          _ = 2 := by ring
      linarith
    have hsq4 : 4 ≤ ((1 - σ) ^ 2 * C₂) * a ^ 2 := by
      have hsq := pow_le_pow_left₀ zero_le_two hprod2 2
      have hC₂_sq : (C₂ ^ (1 / 2 : ℝ)) ^ 2 = C₂ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC₂.le]
        norm_num
      have heq : ((1 - σ) * C₂ ^ (1 / 2 : ℝ) * a) ^ 2 = ((1 - σ) ^ 2 * C₂) * a ^ 2 := by
        calc ((1 - σ) * C₂ ^ (1 / 2 : ℝ) * a) ^ 2
            = (1 - σ) ^ 2 * (C₂ ^ (1 / 2 : ℝ)) ^ 2 * a ^ 2 := by ring
          _ = ((1 - σ) ^ 2 * C₂) * a ^ 2 := by rw [hC₂_sq]
      linarith
    have hexp_le : β ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc β ≤ Real.exp (-1) := hexp_le
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 2⁻¹ := inv_anti₀ zero_lt_two he1
      _ = 1 / 2 := by norm_num
  have hα_gt : 1 < α := (one_lt_inv₀ hϱ.1).mpr hϱ.2
  have hratio_sq : (σ / ϱ) ^ 2 = α := by
    rw [div_pow, hσ_sq, sq]
    dsimp [α]
    field_simp [hϱ.1.ne']
  have htail_i : ∀ i ∈ Finset.range (k + 1),
      μ.real {ω | (σ / ϱ) ^ (k - i) * (1 - σ) * a ≤ X i ω} ≤ C₁ * β ^ (α ^ (k - i)) := by
    intro i _
    have hb_pos : 0 < (σ / ϱ) ^ (k - i) * (1 - σ) * a :=
      mul_pos (mul_pos (pow_pos (div_pos hσ_pos hϱ.1) _) h1mσ_pos) ha_pos
    refine (hX_tail i _ hb_pos).trans_eq ?_
    congr 1
    have harg : -C₂ * ((σ / ϱ) ^ (k - i) * (1 - σ) * a) ^ 2 =
        (-((1 - σ) ^ 2 * C₂) * a ^ 2) * α ^ (k - i) := by
      calc -C₂ * ((σ / ϱ) ^ (k - i) * (1 - σ) * a) ^ 2
          = (-((1 - σ) ^ 2 * C₂) * a ^ 2) * ((σ / ϱ) ^ 2) ^ (k - i) := by ring
        _ = (-((1 - σ) ^ 2 * C₂) * a ^ 2) * α ^ (k - i) := by rw [hratio_sq]
    rw [harg, Real.exp_mul]
  have hrefl2 : ∑ i ∈ Finset.range (k + 1), β ^ (α ^ (k - i)) =
      ∑ m ∈ Finset.range (k + 1), β ^ (α ^ m) := by
    simpa using Finset.sum_range_reflect (fun m ↦ β ^ (α ^ m)) (k + 1)
  have hseries := sum_beta_pow_alpha_le hα_gt hβ_pos hβ_half k
  calc μ.real {ω | a ≤ ∑ i ∈ Finset.range (k + 1), ϱ ^ (k - i) * X i ω}
      ≤ μ.real (⋃ i ∈ Finset.range (k + 1), {ω | (σ / ϱ) ^ (k - i) * (1 - σ) * a ≤ X i ω}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i ∈ Finset.range (k + 1), μ.real {ω | (σ / ϱ) ^ (k - i) * (1 - σ) * a ≤ X i ω} :=
        measureReal_biUnion_finset_le μ _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), C₁ * β ^ (α ^ (k - i)) := Finset.sum_le_sum htail_i
    _ = C₁ * ∑ i ∈ Finset.range (k + 1), β ^ (α ^ (k - i)) := (Finset.mul_sum _ _ _).symm
    _ = C₁ * ∑ m ∈ Finset.range (k + 1), β ^ (α ^ m) := by rw [hrefl2]
    _ ≤ C₁ * (2 * β / min (α - 1) 1) := mul_le_mul_of_nonneg_left hseries hC₁.le
    _ = (2 * C₁ * (min (ϱ⁻¹ - 1) 1)⁻¹) * β := by
        dsimp [α]
        ring

end TailSum

section GaussianConcentration

variable {n : ℕ}

private lemma measureReal_abs_gaussianReal_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} {v : ℝ≥0} {c b : ℝ}
    (hc : 0 < c) (hv : (v : ℝ) ≤ c) (hb : 0 < b)
    (hU : HasLaw U (gaussianReal 0 v) μ) :
    μ.real {ω | b ≤ |U ω|} ≤ 2 * Real.exp (-b ^ 2 / (2 * c)) := by
  set t : ℝ := b / c
  have ht_pos : 0 < t := div_pos hb hc
  have hint_pos : Integrable (fun ω ↦ Real.exp (t * U ω)) μ := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 v) := by
      have hm := integrableExpSet_id_gaussianReal (μ := 0) (v := v)
      have ht_mem : t ∈ integrableExpSet id (gaussianReal 0 v) := by simp [hm]
      simpa [integrableExpSet] using ht_mem
    exact hU.integrable_fun_comp h1
  have htail_pos : μ.real {ω | b ≤ U ω} ≤ Real.exp (-b ^ 2 / (2 * c)) := by
    have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := U) (t := t) b ht_pos.le hint_pos
    rw [mgf_gaussianReal hU t, zero_mul, zero_add, ← Real.exp_add] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hv_mul : (v : ℝ) * t ^ 2 / 2 ≤ c * t ^ 2 / 2 := by gcongr
    have heq : -t * b + c * t ^ 2 / 2 = -b ^ 2 / (2 * c) := by
      dsimp [t]
      field_simp [hc.ne']
      ring
    linarith
  have hnegU : HasLaw (fun ω ↦ -U ω) (gaussianReal 0 v) μ := by
    have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ -1 * x) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul]
      simp
    have hcomp : (fun ω ↦ -U ω) = (fun x : ℝ ↦ -1 * x) ∘ U := by
      ext ω; simp
    rw [hcomp, ← hmap]
    exact HasLaw.comp ⟨by fun_prop, rfl⟩ hU
  have hint_neg : Integrable (fun ω ↦ Real.exp (t * (-U ω))) μ := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 v) := by
      have hm := integrableExpSet_id_gaussianReal (μ := 0) (v := v)
      have ht_mem : t ∈ integrableExpSet id (gaussianReal 0 v) := by simp [hm]
      simpa [integrableExpSet] using ht_mem
    exact hnegU.integrable_fun_comp h1
  have htail_neg : μ.real {ω | b ≤ -U ω} ≤ Real.exp (-b ^ 2 / (2 * c)) := by
    have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ -U ω) (t := t)
      b ht_pos.le hint_neg
    rw [mgf_gaussianReal hnegU t, zero_mul, zero_add, ← Real.exp_add] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hv_mul : (v : ℝ) * t ^ 2 / 2 ≤ c * t ^ 2 / 2 := by gcongr
    have heq : -t * b + c * t ^ 2 / 2 = -b ^ 2 / (2 * c) := by
      dsimp [t]
      field_simp [hc.ne']
      ring
    linarith
  calc μ.real {ω | b ≤ |U ω|}
      ≤ μ.real {ω | b ≤ U ω} + μ.real {ω | b ≤ -U ω} :=
        TauCeti.measureReal_le_abs_le_add (f := U)
    _ ≤ Real.exp (-b ^ 2 / (2 * c)) + Real.exp (-b ^ 2 / (2 * c)) :=
        add_le_add htail_pos htail_neg
    _ = 2 * Real.exp (-b ^ 2 / (2 * c)) := by ring

/-- Coordinate union-bound tail estimate for the $P$-weighted norm of a centered multivariate
Gaussian vector $Y \sim \mathcal{N}(0, W)$ (`proof_opt.tex`, line 113):
$$\mathbb{P}(\|Y\|_P \ge a) \le 2n \exp\left(-\frac{a^2}{2n\|W\|\|P\|}\right).$$ -/
theorem gaussian_weighted_norm_tail_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NeZero n]
    {W P : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) (hP : P.PosSemidef)
    (hWP_pos : 0 < ‖W‖ * ‖P‖)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (multivariateGaussian 0 W) μ)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ posDefVecNorm P (Y ω)} ≤
      2 * (n : ℝ) * Real.exp (-a ^ 2 / (2 * (n : ℝ) * (‖W‖ * ‖P‖))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let Z : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) (Y ω)
  set S_P : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P * W * (CFC.sqrt P)ᵀ
  have hZ_law : HasLaw Z (multivariateGaussian 0 S_P) μ := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hW (CFC.sqrt P) 0
    simp only [map_zero, zero_add] at hmap
    have hclm : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (CFC.sqrt P).toEuclideanLin x + 0) =
        ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)) := by
      ext x; simp [Matrix.toEuclideanCLM_apply]
    rw [hclm] at hmap
    have hstep : HasLaw (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P))
        (multivariateGaussian 0 S_P) (multivariateGaussian 0 W) :=
      ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.measurable.aemeasurable, hmap⟩
    exact hstep.fun_comp hY
  have hS_P_psd : S_P.PosSemidef := by
    have heq : S_P = CFC.sqrt P * W * (CFC.sqrt P)ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [heq]
    exact hW.mul_mul_conjTranspose_same (CFC.sqrt P)
  have hsqrtP_herm : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hsqrtP_norm : ‖CFC.sqrt P‖ ^ 2 = ‖P‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hsqrtP_herm.eq,
      CFC.sqrt_mul_sqrt_self P hP.nonneg]
  have hS_P_norm : ‖S_P‖ ≤ ‖W‖ * ‖P‖ := by
    have htr : ‖(CFC.sqrt P)ᵀ‖ = ‖CFC.sqrt P‖ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hsqrtP_herm.eq]
    calc ‖CFC.sqrt P * W * (CFC.sqrt P)ᵀ‖
        ≤ ‖CFC.sqrt P * W‖ * ‖(CFC.sqrt P)ᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖CFC.sqrt P‖ * ‖W‖) * ‖(CFC.sqrt P)ᵀ‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = ‖W‖ * ‖CFC.sqrt P‖ ^ 2 := by rw [htr]; ring
      _ = ‖W‖ * ‖P‖ := by rw [hsqrtP_norm]
  set b : ℝ := a / Real.sqrt n
  have hb_pos : 0 < b := div_pos ha (Real.sqrt_pos.mpr hn_pos)
  have hsub : {ω | a ≤ posDefVecNorm P (Y ω)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω | b ≤ |Z ω i|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hω ⊢
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ i : Fin n, (Z ω i) ^ 2 < a ^ 2 := by
      have hterm : ∀ i : Fin n, (Z ω i) ^ 2 < b ^ 2 := by
        intro i
        have hi := hall i
        have hsq : |Z ω i| ^ 2 < b ^ 2 := pow_lt_pow_left₀ hi (abs_nonneg _) two_ne_zero
        simpa [sq_abs] using hsq
      calc ∑ i : Fin n, (Z ω i) ^ 2
          < ∑ _i : Fin n, b ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
        _ = (n : ℝ) * b ^ 2 := by simp
        _ = a ^ 2 := by
            dsimp [b]
            rw [div_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne']
    have hnorm_sq : posDefVecNorm P (Y ω) ^ 2 = ∑ i : Fin n, (Z ω i) ^ 2 := by
      rw [posDefVecNorm_def, EuclideanSpace.real_norm_sq_eq]
    have ha_sq : a ^ 2 ≤ posDefVecNorm P (Y ω) ^ 2 := pow_le_pow_left₀ ha.le hω 2
    linarith
  have hcoord : ∀ i : Fin n, μ.real {ω | b ≤ |Z ω i|} ≤
      2 * Real.exp (-a ^ 2 / (2 * (n : ℝ) * (‖W‖ * ‖P‖))) := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS_P_psd (i := i)
    simp only [PiLp.zero_apply] at hmp
    have hZi_law : HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 (S_P i i).toNNReal) μ :=
      hmp.fun_comp_hasLaw hZ_law
    have hv_le : ((S_P i i).toNNReal : ℝ) ≤ ‖W‖ * ‖P‖ := by
      rw [Real.coe_toNNReal _ hS_P_psd.diag_nonneg]
      have hei : S_P i i =
          ⟪EuclideanSpace.single i (1 : ℝ),
            Matrix.toEuclideanCLM (𝕜 := ℝ) S_P (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
        rw [EuclideanSpace.inner_single_left, Matrix.toEuclideanCLM_apply]
        simp
      have hnorm1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i
      have hle_norm : S_P i i ≤ ‖S_P‖ := by
        rw [hei]
        calc ⟪EuclideanSpace.single i (1 : ℝ),
              Matrix.toEuclideanCLM (𝕜 := ℝ) S_P (EuclideanSpace.single i (1 : ℝ))⟫_ℝ
            ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ *
                ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S_P (EuclideanSpace.single i (1 : ℝ))‖ :=
              real_inner_le_norm _ _
          _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S_P‖ * 1) := by
              rw [hnorm1, one_mul, mul_one]
              simpa [hnorm1] using
                ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) S_P)
                  (EuclideanSpace.single i (1 : ℝ))
          _ = ‖S_P‖ := by
              rw [mul_one, one_mul, Matrix.l2_opNorm_toEuclideanCLM]
      exact hle_norm.trans hS_P_norm
    have htail := measureReal_abs_gaussianReal_ge_le hWP_pos hv_le hb_pos hZi_law
    have heq_exp : -b ^ 2 / (2 * (‖W‖ * ‖P‖)) = -a ^ 2 / (2 * (n : ℝ) * (‖W‖ * ‖P‖)) := by
      dsimp [b]
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne', hWP_pos.ne']
    rwa [heq_exp] at htail
  calc μ.real {ω | a ≤ posDefVecNorm P (Y ω)}
      ≤ μ.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω | b ≤ |Z ω i|}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), μ.real {ω | b ≤ |Z ω i|} :=
        measureReal_biUnion_finset_le μ _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)),
          2 * Real.exp (-a ^ 2 / (2 * (n : ℝ) * (‖W‖ * ‖P‖))) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 2 * (n : ℝ) * Real.exp (-a ^ 2 / (2 * (n : ℝ) * (‖W‖ * ‖P‖))) := by
        simp [mul_assoc, mul_left_comm, mul_comm]

/-- Dimension-free quadratic-form Chernoff tail bound for the $P$-weighted norm of a centered
multivariate Gaussian vector $Y \sim \mathcal{N}(0, W)$:
$$\mathbb{P}(\|Y\|_P \ge a) \le 2^n \exp\left(-\frac{a^2}{4\|W\|\|P\|}\right).$$ -/
theorem gaussian_weighted_norm_tail_chernoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {W P : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) (hP : P.PosSemidef)
    (hWP_pos : 0 < ‖W‖ * ‖P‖)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (multivariateGaussian 0 W) μ)
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ posDefVecNorm P (Y ω)} ≤
      (2 : ℝ) ^ n * Real.exp (-a ^ 2 / (4 * (‖W‖ * ‖P‖))) := by
  set c : ℝ := ‖W‖ * ‖P‖
  set t : ℝ := 1 / (4 * c)
  have ht_pos : 0 < t := by positivity
  set B : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt W * P * CFC.sqrt W
  have hP_herm : P.IsHermitian := hP.isHermitian
  have hB_herm : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt W hP_herm
  have hsqrtW_herm : (CFC.sqrt W).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
  have hB_psd : B.PosSemidef := by
    have heq : B = (CFC.sqrt W)ᴴ * P * CFC.sqrt W := by rw [hsqrtW_herm.eq]
    rw [heq]
    exact hP.conjTranspose_mul_mul_same (CFC.sqrt W)
  have hsqrtW_norm : ‖CFC.sqrt W‖ ^ 2 = ‖W‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hsqrtW_herm.eq,
      CFC.sqrt_mul_sqrt_self W hW.nonneg]
  have hB_norm : ‖B‖ ≤ c := by
    calc ‖CFC.sqrt W * P * CFC.sqrt W‖
        ≤ ‖CFC.sqrt W * P‖ * ‖CFC.sqrt W‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖CFC.sqrt W‖ * ‖P‖) * ‖CFC.sqrt W‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = ‖W‖ * ‖P‖ := by rw [← hsqrtW_norm]; ring
  have heig_bound : ∀ j : Fin n, 0 ≤ hB_herm.eigenvalues j ∧ hB_herm.eigenvalues j ≤ c := by
    intro j
    refine ⟨hB_psd.eigenvalues_nonneg j, ?_⟩
    have hv := hB_herm.toEuclideanLin_eigenvectorBasis j
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hv
    have hnorm1 : ‖hB_herm.eigenvectorBasis j‖ = 1 :=
      (hB_herm.eigenvectorBasis.orthonormal.1 j)
    have hnorm_eq : ‖B.toEuclideanLin (hB_herm.eigenvectorBasis j)‖ = |hB_herm.eigenvalues j| := by
      rw [hv, norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
    have hle_B : hB_herm.eigenvalues j ≤ ‖B‖ := by
      calc hB_herm.eigenvalues j
          ≤ |hB_herm.eigenvalues j| := le_abs_self _
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (hB_herm.eigenvectorBasis j)‖ := by
            rw [Matrix.toEuclideanCLM_apply, hnorm_eq]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖hB_herm.eigenvectorBasis j‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖B‖ := by rw [hnorm1, mul_one, Matrix.l2_opNorm_toEuclideanCLM]
    exact hle_B.trans hB_norm
  have heig_half : ∀ j : Fin n, 1 / 2 ≤ 1 - 2 * t * hB_herm.eigenvalues j := by
    intro j
    obtain ⟨h0, hc_le⟩ := heig_bound j
    have hmul : 2 * t * hB_herm.eigenvalues j ≤ 2 * t * c :=
      mul_le_mul_of_nonneg_left hc_le (by positivity)
    have h2tc : 2 * t * c = 1 / 2 := by
      dsimp [t]; field_simp [hWP_pos.ne']; ring
    linarith
  have ht_pd : (1 - (2 * t) • B).PosDef :=
    (hB_herm.posDef_one_sub_smul_iff (2 * t)).mpr fun j ↦ by linarith [heig_half j]
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪y, P.toEuclideanLin y⟫_ℝ
  have hq_meas : Measurable q := by
    have hcont : Continuous q :=
      continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous
    exact hcont.measurable
  have hint_q : Integrable (fun ω ↦ Real.exp (t * q (Y ω))) μ := by
    have hm :=
      (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff
        W hP_herm t).mpr ht_pd
    simp only [integrableExpSet, Set.mem_ofPred_eq] at hm
    exact hY.integrable_fun_comp hm
  have hmgf_le : mgf (fun ω ↦ q (Y ω)) μ t ≤ (2 : ℝ) ^ n := by
    have hmap : mgf (fun ω ↦ q (Y ω)) μ t = mgf q (multivariateGaussian 0 W) t := by
      rw [← hY.map_eq, mgf_map (X := q) hY.aemeasurable
        ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (t * q y))
          |>.aestronglyMeasurable)]
      rfl
    rw [hmap,
      TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian_sqrt W hP_herm ht_pd,
      hB_herm.det_one_sub_smul (2 * t)]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hdet_ge : (1 / 2 : ℝ) ^ n ≤ ∏ j : Fin n, (1 - 2 * t * hB_herm.eigenvalues j) := by
      calc (1 / 2 : ℝ) ^ n
          = ∏ _j : Fin n, (1 / 2 : ℝ) := by simp
        _ ≤ ∏ j : Fin n, (1 - 2 * t * hB_herm.eigenvalues j) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun j _ ↦ heig_half j)
    have hdet_pos : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have hrpow_le : (∏ j : Fin n, (1 - 2 * t * hB_herm.eigenvalues j)) ^ (-1 / 2 : ℝ) ≤
        ((1 / 2 : ℝ) ^ n) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hdet_pos hdet_ge (by norm_num)
    have hhalf_rpow : ((1 / 2 : ℝ) ^ n) ^ (-1 / 2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : ((1 / 2 : ℝ) ^ n) ^ (-1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (-1 / 2 : ℝ)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have h2 : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 := by
        have hpos : 0 ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
        have hsq : ((1 / 2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_sq_le_sq hsq zero_le_two
      rw [h1]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h2 n
    exact hrpow_le.trans hhalf_rpow
  have hsub : {ω | a ≤ posDefVecNorm P (Y ω)} ⊆ {ω | a ^ 2 ≤ q (Y ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq := pow_le_pow_left₀ ha hω 2
    rwa [posDefVecNorm_sq_eq_inner hP, Matrix.toEuclideanCLM_apply] at hsq
  calc μ.real {ω | a ≤ posDefVecNorm P (Y ω)}
      ≤ μ.real {ω | a ^ 2 ≤ q (Y ω)} := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ Real.exp (-t * a ^ 2) * mgf (fun ω ↦ q (Y ω)) μ t :=
        measure_ge_le_exp_mul_mgf (a ^ 2) ht_pos.le hint_q
    _ ≤ Real.exp (-t * a ^ 2) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
    _ = (2 : ℝ) ^ n * Real.exp (-a ^ 2 / (4 * (‖W‖ * ‖P‖))) := by
        have heq : -t * a ^ 2 = -a ^ 2 / (4 * (‖W‖ * ‖P‖)) := by
          dsimp [t, c]; ring
        rw [heq, mul_comm]

/-- Integrability of the fourth power of the $P$-weighted norm of a centered multivariate
Gaussian vector. -/
theorem integrable_posDefVecNorm_pow_four_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (multivariateGaussian 0 W) μ) :
    Integrable (fun ω ↦ posDefVecNorm P (Y ω) ^ 4) μ := by
  have hY4 : MemLp Y 4 μ := hY.memLp (ProbabilityTheory.IsGaussian.memLp_id _ 4 (by simp))
  have hnorm4 : Integrable (fun ω ↦ ‖Y ω‖ ^ (4 : ℝ)) μ :=
    hY4.integrable_norm_rpow (by norm_num) (by norm_num)
  have hmeas : AEStronglyMeasurable (fun ω ↦ posDefVecNorm P (Y ω) ^ 4) μ := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P y ^ 4) :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm).pow 4
    exact (hcont.measurable.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
  refine (hnorm4.const_mul (‖P‖ ^ 2)).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (posDefVecNorm_nonneg P _) 4), Real.rpow_ofNat]
  calc posDefVecNorm P (Y ω) ^ 4
      = (posDefVecNorm P (Y ω) ^ 2) ^ 2 := by ring
    _ ≤ (‖P‖ * ‖Y ω‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) (posDefVecNorm_sq_le_opNorm_mul_sq hP (Y ω)) 2
    _ = ‖P‖ ^ 2 * ‖Y ω‖ ^ 4 := by ring

/-- Fourth-moment Loewner domination bound (`proof_opt.tex`, lines 81, 156): if
$Y \sim \mathcal{N}(0, W_s)$ with $0 \preceq W_s \preceq \tilde{W}$ and $\tilde{W} \succ 0$, then
$$\mathbb{E}[\|Y\|_P^4] \le \|P\|_{\tilde{W}^{-1}}^2 (n^2 + 2n).$$ -/
theorem gaussian_weighted_norm_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W_s W_tilde P : Matrix (Fin n) (Fin n) ℝ}
    (hWs : W_s.PosSemidef) (hWt : W_tilde.PosDef) (hP : P.PosSemidef)
    (hsub : (W_tilde - W_s).PosSemidef)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (multivariateGaussian 0 W_s) μ) :
    ∫ ω, posDefVecNorm P (Y ω) ^ 4 ∂μ ≤
      posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ)) := by
  have hsqrtWt_herm : (CFC.sqrt W_tilde).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W_tilde)).isHermitian
  have hsqrtWs_herm : (CFC.sqrt W_s).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W_s)).isHermitian
  have hinv_sqrt_herm : ((CFC.sqrt W_tilde)⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hsqrtWt_herm.eq]
  have hunit_Wt : IsUnit (CFC.sqrt W_tilde).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt W_tilde)).mp
      (hWt.isStrictlyPositive.isUnit_cfcSqrt W_tilde)
  have hinv_sq : (CFC.sqrt W_tilde)⁻¹ * (CFC.sqrt W_tilde)⁻¹ = W_tilde⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self W_tilde hWt.posSemidef.nonneg]
  set M : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt W_tilde)⁻¹ * CFC.sqrt W_s
  have hMMt : M * Mᵀ = (CFC.sqrt W_tilde)⁻¹ * W_s * (CFC.sqrt W_tilde)⁻¹ := by
    have hMt : Mᵀ = CFC.sqrt W_s * (CFC.sqrt W_tilde)⁻¹ := by
      dsimp [M]
      rw [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial, hsqrtWs_herm.eq,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, hinv_sqrt_herm.eq]
    calc M * Mᵀ
        = ((CFC.sqrt W_tilde)⁻¹ * CFC.sqrt W_s) * (CFC.sqrt W_s * (CFC.sqrt W_tilde)⁻¹) := by
            rw [hMt]
      _ = (CFC.sqrt W_tilde)⁻¹ * (CFC.sqrt W_s * CFC.sqrt W_s) * (CFC.sqrt W_tilde)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt W_tilde)⁻¹ * W_s * (CFC.sqrt W_tilde)⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self W_s hWs.nonneg]
  have h1_sub_MMt : (1 - M * Mᵀ).PosSemidef := by
    have hconj := hsub.conjTranspose_mul_mul_same (CFC.sqrt W_tilde)⁻¹
    have heq : ((CFC.sqrt W_tilde)⁻¹)ᴴ * (W_tilde - W_s) * (CFC.sqrt W_tilde)⁻¹ = 1 - M * Mᵀ := by
      rw [hinv_sqrt_herm.eq, Matrix.mul_sub, Matrix.sub_mul, hMMt]
      congr 1
      calc (CFC.sqrt W_tilde)⁻¹ * W_tilde * (CFC.sqrt W_tilde)⁻¹
          = (CFC.sqrt W_tilde)⁻¹ * (CFC.sqrt W_tilde * CFC.sqrt W_tilde) *
              (CFC.sqrt W_tilde)⁻¹ := by
              rw [CFC.sqrt_mul_sqrt_self W_tilde hWt.posSemidef.nonneg]
        _ = ((CFC.sqrt W_tilde)⁻¹ * CFC.sqrt W_tilde) *
              (CFC.sqrt W_tilde * (CFC.sqrt W_tilde)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by
              rw [Matrix.nonsing_inv_mul _ hunit_Wt, Matrix.mul_nonsing_inv _ hunit_Wt]
        _ = 1 := mul_one 1
    rwa [heq] at hconj
  have hMMt_psd : (M * Mᵀ).PosSemidef := by
    have heq : M * Mᵀ = (Mᵀ)ᴴ * Mᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self Mᵀ
  have hM_norm_le_one : ‖M‖ ≤ 1 := by
    have hnorm_sq : ‖M‖ ^ 2 ≤ 1 := by
      have h1 : ‖M * Mᵀ‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
        opNorm_le_of_posSemidef_sub hMMt_psd h1_sub_MMt
      have h2 : ‖M‖ ^ 2 = ‖M * Mᵀ‖ := by
        have htr : ‖Mᵀ‖ = ‖M‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
        calc ‖M‖ ^ 2
            = ‖Mᵀ‖ ^ 2 := by rw [htr]
          _ = ‖(Mᵀ)ᴴ * Mᵀ‖ := by rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
          _ = ‖M * Mᵀ‖ := by
              rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      rw [h2]
      exact h1.trans Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg M]
  have hpt : ∀ g : EuclideanSpace ℝ (Fin n),
      posDefVecNorm P (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g) ^ 4 ≤
        posDefMatNorm W_tilde⁻¹ P ^ 2 * ‖g‖ ^ 4 := by
    intro g
    have h1 := posDefVecNorm_pow_four_le hWt.inv hP
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g)
    have h2 : posDefVecNorm W_tilde⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g) ^ 2 ≤
        ‖g‖ ^ 2 := by
      rw [posDefVecNorm_sq_eq_inner hWt.inv.posSemidef, Matrix.toEuclideanCLM_apply]
      have hquad : ⟪Matrix.toEuclideanLin (CFC.sqrt W_s) g,
          Matrix.toEuclideanCLM (𝕜 := ℝ) W_tilde⁻¹
            (Matrix.toEuclideanLin (CFC.sqrt W_s) g)⟫_ℝ =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M g‖ ^ 2 := by
        have hM1 := Matrix.inner_toEuclideanLin_toEuclideanLin M (1 : Matrix (Fin n) (Fin n) ℝ) g
        simp only [toEuclideanLin_one_apply, Matrix.mul_one] at hM1
        rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply,
          Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanLin_toEuclideanLin, hM1]
        congr 3
        have hM_conj : Mᴴ = CFC.sqrt W_s * (CFC.sqrt W_tilde)⁻¹ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
          dsimp [M]
          rw [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
            hsqrtWs_herm.eq, ← Matrix.conjTranspose_eq_transpose_of_trivial, hinv_sqrt_herm.eq]
        rw [hsqrtWs_herm.eq, hM_conj]
        dsimp [M]
        calc CFC.sqrt W_s * W_tilde⁻¹ * CFC.sqrt W_s
            = CFC.sqrt W_s * ((CFC.sqrt W_tilde)⁻¹ * (CFC.sqrt W_tilde)⁻¹) * CFC.sqrt W_s := by
                rw [hinv_sq]
          _ = CFC.sqrt W_s * (CFC.sqrt W_tilde)⁻¹ * ((CFC.sqrt W_tilde)⁻¹ * CFC.sqrt W_s) := by
                simp only [Matrix.mul_assoc]
      rw [hquad]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M g‖ ^ 2
          ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖g‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
        _ = ‖M‖ ^ 2 * ‖g‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
        _ ≤ 1 ^ 2 * ‖g‖ ^ 2 := by gcongr
        _ = ‖g‖ ^ 2 := by ring
    have h4 : posDefVecNorm W_tilde⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g) ^ 4 ≤
        ‖g‖ ^ 4 := by
      calc posDefVecNorm W_tilde⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g) ^ 4
          = (posDefVecNorm W_tilde⁻¹
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g) ^ 2) ^ 2 := by ring
        _ ≤ (‖g‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ = ‖g‖ ^ 4 := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
  have hint_g : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      posDefVecNorm P (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g) ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have hstd_law : HasLaw (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s))
        (multivariateGaussian 0 W_s) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s)).continuous.measurable.aemeasurable, by
        rw [multivariateGaussian]
        simp only [zero_add]⟩
    exact integrable_posDefVecNorm_pow_four_gaussian W_s P hP hstd_law
  have hint_std4 : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have h4 := (ProbabilityTheory.IsGaussian.memLp_id
      (stdGaussian (EuclideanSpace ℝ (Fin n))) 4 (by simp)).integrable_norm_rpow
      (by norm_num) (by norm_num)
    simpa [Real.rpow_ofNat] using h4
  have hcont_f : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P y ^ 4) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm).pow 4
  have heq_int : (∫ ω, posDefVecNorm P (Y ω) ^ 4 ∂μ) =
      ∫ g : EuclideanSpace ℝ (Fin n),
        posDefVecNorm P (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g) ^ 4
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    change (∫ ω, ((fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P y ^ 4) ∘ Y) ω ∂μ) = _
    rw [hY.integral_comp hcont_f.aestronglyMeasurable, multivariateGaussian,
      integral_map (by fun_prop) hcont_f.aestronglyMeasurable]
    simp [Matrix.toEuclideanCLM_apply]
  rw [heq_int]
  calc ∫ g : EuclideanSpace ℝ (Fin n),
        posDefVecNorm P (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W_s) g) ^ 4
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ ∫ g : EuclideanSpace ℝ (Fin n), posDefMatNorm W_tilde⁻¹ P ^ 2 * ‖g‖ ^ 4
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        integral_mono hint_g (hint_std4.const_mul _) hpt
    _ = posDefMatNorm W_tilde⁻¹ P ^ 2 *
          ∫ g : EuclideanSpace ℝ (Fin n), ‖g‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        integral_const_mul _ _
    _ = posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ)) := by
        rw [ProbabilityTheory.integral_norm_pow_four_stdGaussian]
        simp

end GaussianConcentration

end Papers.arxiv_2210_14595
