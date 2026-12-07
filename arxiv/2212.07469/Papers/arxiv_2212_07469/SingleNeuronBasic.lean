module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v2), https://arxiv.org/abs/2212.07469v2. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2212_07469.Losses

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Neuron Linear Network: Convergence, Approximate Conservation, and GF Regime

Formalization in Lean with standard axioms of the basic gradient descent dynamics for the
single-neuron objective $f(x, y) = \ell(x y)$ under assumptions `(A1)` and `(A2)`: invariant
region and monotonicity of $(x_t, y_t)$ and $D_t = y_t^2 - x_t^2$, global convergence to
$(0, y_\infty)$ with $y_\infty > 0$, approximate conservation of $y^2 - x^2$ up to
$t_0 \le C_1 / \eta$, and the gradient flow regime sharpness bounds.

## Main declarations

- `gdDiff`, `gdDiff_def`, `gdDiff_zero`, `gdDiff_succ`: the squared coordinate difference
  $D_t = y_t^2 - x_t^2$ and its multiplicative update along gradient descent.
- `gdY_pos_and_abs_gdX_lt`, `gdY_antitone`, `gdDiff_antitone`, `gdDiff_ge_pow`: invariant region
  $0 \le |x_t| < y_t$, monotonicity of $y_t$ and $D_t$, and geometric lower bound on $D_t$.
- `gd_converges`: global convergence $(x_t, y_t) \to (0, y_\infty)$ with $y_\infty > 0$ for any
  step size $\eta \in (0, 1)$ and initialization $|x_0| < y_0$.
- `singleNeuron_app_conserved_quantity`: approximate conservation of $y^2 - x^2$ up to an
  iterate $t_0 \le C_1 / \eta$ near the $y$-axis.
- `singleNeuron_gf_regime`: gradient flow regime sharpness bounds on
  $\lambda_{\max}(\nabla^2 f(0, y_\infty))$.

## Source correspondence

`main_neurips.tex` (`arXiv:2212.07469v2`, Sections 3.2–3.3 and
Appendices C.1–C.2):
- `Lemma 6`: `singleNeuron_app_conserved_quantity`.
- `Theorem 1`: `singleNeuron_gf_regime`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Module Real Set
open scoped Topology

namespace Papers.arxiv_2212_07469

/-! ### Invariant Region, Monotonicity, and Global Convergence -/

section BasicDynamics

/-- Squared coordinate difference $D_t = y_t^2 - x_t^2$ along gradient descent. -/
def gdDiff (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) : ℝ :=
  gdY ℓ η x₀ y₀ t ^ 2 - gdX ℓ η x₀ y₀ t ^ 2

/-- Definitional unfolding of `gdDiff`. -/
theorem gdDiff_def (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdDiff ℓ η x₀ y₀ t = gdY ℓ η x₀ y₀ t ^ 2 - gdX ℓ η x₀ y₀ t ^ 2 := by
  rfl

/-- Initial value of `gdDiff`. -/
@[simp]
theorem gdDiff_zero (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) :
    gdDiff ℓ η x₀ y₀ 0 = y₀ ^ 2 - x₀ ^ 2 := by
  simp [gdDiff_def]

/-- Multiplicative recurrence for $D_t = y_t^2 - x_t^2$ along gradient descent. -/
theorem gdDiff_succ (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdDiff ℓ η x₀ y₀ (t + 1) =
      (1 - η ^ 2 * deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2) * gdDiff ℓ η x₀ y₀ t := by
  simp only [gdDiff_def, gdX_succ, gdY_succ, gdStepX_def, gdStepY_def]
  ring

/-- Along gradient descent with $\eta \in (0, 1)$ and $|x_0| < y_0$, we have $0 < y_t$,
$|x_t| < y_t$, $0 < D_t$, $y_{t+1} \le y_t$, and $D_{t+1} \le D_t$ for all $t$. -/
theorem gdY_pos_and_abs_gdX_lt {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) (t : ℕ) :
    0 < gdY ℓ η x₀ y₀ t ∧
      |gdX ℓ η x₀ y₀ t| < gdY ℓ η x₀ y₀ t ∧
      0 < gdDiff ℓ η x₀ y₀ t ∧
      gdY ℓ η x₀ y₀ (t + 1) ≤ gdY ℓ η x₀ y₀ t ∧
      gdDiff ℓ η x₀ y₀ (t + 1) ≤ gdDiff ℓ η x₀ y₀ t := by
  have step_of_lt : ∀ u : ℕ, 0 < gdY ℓ η x₀ y₀ u → |gdX ℓ η x₀ y₀ u| < gdY ℓ η x₀ y₀ u →
      0 < gdDiff ℓ η x₀ y₀ u ∧
        gdY ℓ η x₀ y₀ (u + 1) ≤ gdY ℓ η x₀ y₀ u ∧
        gdDiff ℓ η x₀ y₀ (u + 1) ≤ gdDiff ℓ η x₀ y₀ u ∧
        0 < gdY ℓ η x₀ y₀ (u + 1) ∧
        |gdX ℓ η x₀ y₀ (u + 1)| < gdY ℓ η x₀ y₀ (u + 1) := by
    intro u hy_pos hxy_u
    set x := gdX ℓ η x₀ y₀ u
    set y := gdY ℓ η x₀ y₀ u
    set p := deriv ℓ (x * y)
    have hD_pos : 0 < gdDiff ℓ η x₀ y₀ u := by
      rw [gdDiff_def, sub_pos, ← sq_abs x]
      exact sq_lt_sq' (by linarith [abs_nonneg x]) hxy_u
    have hp_abs : |p| ≤ 1 := abs_deriv_le_one (x * y)
    have hp_sq : p ^ 2 ≤ 1 := by
      rw [← sq_abs p]
      nlinarith [abs_nonneg p]
    have hη_sq : η ^ 2 < 1 := by nlinarith
    have hfac_pos : 0 < 1 - η ^ 2 * p ^ 2 := by nlinarith [sq_nonneg η, sq_nonneg p]
    have hfac_le : 1 - η ^ 2 * p ^ 2 ≤ 1 := by nlinarith [sq_nonneg η, sq_nonneg p]
    have hD_succ_pos : 0 < gdDiff ℓ η x₀ y₀ (u + 1) := by
      rw [gdDiff_succ]
      exact mul_pos hfac_pos hD_pos
    have hD_succ_le : gdDiff ℓ η x₀ y₀ (u + 1) ≤ gdDiff ℓ η x₀ y₀ u := by
      rw [gdDiff_succ]
      exact mul_le_of_le_one_left hD_pos.le hfac_le
    have hmul_nn : 0 ≤ p * (x * y) := deriv_mul_nonneg (x * y)
    have hpx_nn : 0 ≤ p * x := by
      have h1 : 0 ≤ y * (p * x) := by linarith
      exact nonneg_of_mul_nonneg_right h1 hy_pos
    have hy_succ_le : gdY ℓ η x₀ y₀ (u + 1) ≤ y := by
      rw [gdY_succ, gdStepY_def]
      have hsub : 0 ≤ η * (p * x) := mul_nonneg hη₀.le hpx_nn
      linarith
    have hmul_lt : η * (p * (x * y)) < y ^ 2 := by
      have h1 : p * (x * y) ≤ |x| * y := by
        calc
          p * (x * y) ≤ |p * (x * y)| := le_abs_self _
          _ = |p| * (|x| * y) := by rw [abs_mul, abs_mul, abs_of_pos hy_pos]
          _ ≤ 1 * (|x| * y) :=
              mul_le_mul_of_nonneg_right hp_abs (mul_nonneg (abs_nonneg x) hy_pos.le)
          _ = |x| * y := one_mul _
      have h2 : |x| * y < y ^ 2 := by
        rw [sq]
        exact mul_lt_mul_of_pos_right hxy_u hy_pos
      have h3 : η * (p * (x * y)) ≤ 1 * (p * (x * y)) :=
        mul_le_mul_of_nonneg_right hη₁.le hmul_nn
      linarith
    have hy_succ_pos : 0 < gdY ℓ η x₀ y₀ (u + 1) := by
      have hyprod : 0 < y * gdY ℓ η x₀ y₀ (u + 1) := by
        rw [gdY_succ, gdStepY_def]
        linarith
      exact pos_of_mul_pos_right hyprod hy_pos.le
    have hxy_succ : |gdX ℓ η x₀ y₀ (u + 1)| < gdY ℓ η x₀ y₀ (u + 1) := by
      rw [gdDiff_def, sub_pos] at hD_succ_pos
      have hlt_abs : |gdX ℓ η x₀ y₀ (u + 1)| < |gdY ℓ η x₀ y₀ (u + 1)| :=
        sq_lt_sq.mp hD_succ_pos
      rwa [abs_of_pos hy_succ_pos] at hlt_abs
    exact ⟨hD_pos, hy_succ_le, hD_succ_le, hy_succ_pos, hxy_succ⟩
  have hbase : ∀ u : ℕ, 0 < gdY ℓ η x₀ y₀ u ∧ |gdX ℓ η x₀ y₀ u| < gdY ℓ η x₀ y₀ u := by
    intro u
    induction u with
    | zero =>
      simpa [gdX_zero, gdY_zero] using ⟨lt_of_le_of_lt (abs_nonneg x₀) hxy, hxy⟩
    | succ u ih =>
      have hs := step_of_lt u ih.1 ih.2
      exact ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  have hs := step_of_lt t (hbase t).1 (hbase t).2
  exact ⟨(hbase t).1, (hbase t).2, hs.1, hs.2.1, hs.2.2.1⟩

/-- Under $\eta \in (0, 1)$ and $|x_0| < y_0$, the sequence $y_t$ is antitone. -/
theorem gdY_antitone {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) :
    Antitone (gdY ℓ η x₀ y₀) :=
  antitone_nat_of_succ_le fun t ↦ (gdY_pos_and_abs_gdX_lt hη₀ hη₁ hxy t).2.2.2.1

/-- Under $\eta \in (0, 1)$ and $|x_0| < y_0$, the sequence $D_t = y_t^2 - x_t^2$ is antitone. -/
theorem gdDiff_antitone {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) :
    Antitone (gdDiff ℓ η x₀ y₀) :=
  antitone_nat_of_succ_le fun t ↦ (gdY_pos_and_abs_gdX_lt hη₀ hη₁ hxy t).2.2.2.2

/-- Geometric lower bound $(1 - \eta^2)^t (y_0^2 - x_0^2) \le D_t$ for $\eta \in (0, 1)$ and
$|x_0| < y_0$. -/
theorem gdDiff_ge_pow {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) (t : ℕ) :
    (1 - η ^ 2) ^ t * (y₀ ^ 2 - x₀ ^ 2) ≤ gdDiff ℓ η x₀ y₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gdDiff_succ, pow_succ', mul_assoc]
    have hD_pos : 0 < gdDiff ℓ η x₀ y₀ t := (gdY_pos_and_abs_gdX_lt hη₀ hη₁ hxy t).2.2.1
    have hp_abs : |deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)| ≤ 1 := abs_deriv_le_one _
    have hp_sq : deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 ≤ 1 := by
      rw [← sq_abs (deriv ℓ _)]
      nlinarith [abs_nonneg (deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t))]
    have hfac_ge : 1 - η ^ 2 ≤ 1 - η ^ 2 * deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 := by
      nlinarith [sq_nonneg η]
    have h1η_nn : 0 ≤ 1 - η ^ 2 := by nlinarith
    calc
      (1 - η ^ 2) * ((1 - η ^ 2) ^ t * (y₀ ^ 2 - x₀ ^ 2))
        ≤ (1 - η ^ 2) * gdDiff ℓ η x₀ y₀ t := mul_le_mul_of_nonneg_left ih h1η_nn
      _ ≤ (1 - η ^ 2 * deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2) * gdDiff ℓ η x₀ y₀ t :=
          mul_le_mul_of_nonneg_right hfac_ge hD_pos.le

private lemma one_sub_ge_exp_neg_div {a v : ℝ} (ha : a < 1) (hv0 : 0 ≤ v) (hva : v ≤ a) :
    Real.exp (-v / (1 - a)) ≤ 1 - v := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  have h1v : 0 < 1 - v := by linarith
  have hprod : 1 ≤ (1 - v) * (1 + v / (1 - a)) := by
    have heq : (1 - v) * (1 + v / (1 - a)) = 1 + v * (a - v) / (1 - a) := by
      field_simp [h1a.ne']
      ring
    rw [heq]
    have hnn : 0 ≤ v * (a - v) / (1 - a) :=
      div_nonneg (mul_nonneg hv0 (sub_nonneg.mpr hva)) h1a.le
    linarith
  have hexp : 1 + v / (1 - a) ≤ Real.exp (v / (1 - a)) := by
    linarith [Real.add_one_le_exp (v / (1 - a))]
  have hmul : 1 ≤ (1 - v) * Real.exp (v / (1 - a)) :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp h1v.le)
  have heq_neg : -v / (1 - a) = -(v / (1 - a)) := by ring
  rw [heq_neg, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr hmul

/-- For any single-neuron loss $\ell$, step size $\eta \in (0, 1)$, and initialization
$|x_0| < y_0$, gradient descent converges to $(0, y_\infty)$ with $y_\infty > 0$. -/
theorem gd_converges {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) :
    ∃ y_inf > 0, Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) := by
  let x := gdX ℓ η x₀ y₀
  let y := gdY ℓ η x₀ y₀
  let D := gdDiff ℓ η x₀ y₀
  have hprop (t : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t
  have hy_anti : Antitone y := gdY_antitone hη₀ hη₁ hxy
  have hy_bdd : BddBelow (range y) := ⟨0, forall_mem_range.mpr fun t ↦ (hprop t).1.le⟩
  let y_inf : ℝ := ⨅ t, y t
  have hy_tend : Tendsto y atTop (𝓝 y_inf) := tendsto_atTop_ciInf hy_anti hy_bdd
  have hps_term : ∀ t : ℕ, 0 ≤ deriv ℓ (x t * y t) * (x t * y t) ∧
      deriv ℓ (x t * y t) * (x t * y t) ≤ (y₀ / η) * (y t - y (t + 1)) := by
    intro t
    have hy_t_pos : 0 < y t := (hprop t).1
    have hy_t_le : y t ≤ y₀ := by simpa [y] using hy_anti (Nat.zero_le t)
    have hdiff : y t - y (t + 1) = η * deriv ℓ (x t * y t) * x t := by
      change gdY ℓ η x₀ y₀ t - gdY ℓ η x₀ y₀ (t + 1) = _
      rw [gdY_succ, gdStepY_def]
      ring
    have heq : deriv ℓ (x t * y t) * (x t * y t) = (y t / η) * (y t - y (t + 1)) := by
      rw [hdiff]
      field_simp [hη₀.ne']
    have hnn := deriv_mul_nonneg (ℓ := ℓ) (x t * y t)
    have hsub_nn : 0 ≤ y t - y (t + 1) := sub_nonneg.mpr (hprop t).2.2.2.1
    refine ⟨hnn, ?_⟩
    rw [heq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy_t_le hη₀.le) hsub_nn
  have hps_sum : ∀ N : ℕ, ∑ t ∈ Finset.range N, deriv ℓ (x t * y t) * (x t * y t) ≤
      y₀ ^ 2 / η := by
    intro N
    have hle : ∑ t ∈ Finset.range N, deriv ℓ (x t * y t) * (x t * y t) ≤
        ∑ t ∈ Finset.range N, (y₀ / η) * (y t - y (t + 1)) :=
      Finset.sum_le_sum fun t _ ↦ (hps_term t).2
    have htele : ∑ t ∈ Finset.range N, (y₀ / η) * (y t - y (t + 1)) =
        (y₀ / η) * (y 0 - y N) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' y N]
    have hy₀_pos : 0 < y₀ := lt_of_le_of_lt (abs_nonneg x₀) hxy
    have hyN_pos : 0 < y N := (hprop N).1
    calc
      ∑ t ∈ Finset.range N, deriv ℓ (x t * y t) * (x t * y t)
        ≤ (y₀ / η) * (y 0 - y N) := hle.trans_eq htele
      _ ≤ (y₀ / η) * y₀ := by
          gcongr
          simp only [y, gdY_zero]
          linarith
      _ = y₀ ^ 2 / η := by ring
  have hs_tend_ps : Tendsto (fun t ↦ deriv ℓ (x t * y t) * (x t * y t)) atTop (𝓝 0) := by
    have hsum : Summable (fun t ↦ deriv ℓ (x t * y t) * (x t * y t)) :=
      summable_of_sum_range_le (fun t ↦ (hps_term t).1) hps_sum
    exact hsum.tendsto_atTop_zero
  have hs_tend_zero : Tendsto (fun t ↦ x t * y t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨c₁, hc₁, hlb⟩ := exists_pos_lower_bound_deriv_of_ge (ℓ := ℓ) hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_tend_ps (c₁ * ε) (mul_pos hc₁ hε)
    refine ⟨N, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_contra hge
    push Not at hge
    have h1 : c₁ ≤ |deriv ℓ (x t * y t)| := hlb (x t * y t) hge
    have h2 : c₁ * ε ≤ deriv ℓ (x t * y t) * (x t * y t) := by
      have habs : deriv ℓ (x t * y t) * (x t * y t) = |deriv ℓ (x t * y t)| * |x t * y t| := by
        rw [← abs_mul, abs_of_nonneg (hps_term t).1]
      rw [habs]
      exact mul_le_mul h1 hge hε.le (abs_nonneg _)
    have hlt := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hps_term t).1] at hlt
    linarith
  have hev_small : ∀ᶠ s in 𝓝[≠] (0 : ℝ), deriv ℓ s / s < 2 :=
    (tendsto_deriv_div_zero (ℓ := ℓ)).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev_small
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hs_tend_zero δ₁ hδ₁
  have hderiv_sq_bound : ∀ t ≥ T₀,
      deriv ℓ (x t * y t) ^ 2 ≤ 2 * (deriv ℓ (x t * y t) * (x t * y t)) := by
    intro t ht
    set s := x t * y t
    rcases eq_or_ne s 0 with hs0 | hs_ne
    · simp [hs0, deriv_zero_eq_zero]
    · have hs_mem : s ∈ Metric.ball (0 : ℝ) δ₁ ∩ {0}ᶜ :=
        ⟨by simpa [s, Real.dist_eq] using hT₀ t ht, hs_ne⟩
      have hlt2 : deriv ℓ s / s < 2 := hδ₁_ball hs_mem
      have habs : |deriv ℓ s| ≤ 2 * |s| := by
        have hnn := deriv_div_nonneg (ℓ := ℓ) s
        have h1 : |deriv ℓ s| / |s| ≤ 2 := by
          rw [← abs_div, abs_of_nonneg hnn]
          exact hlt2.le
        exact (div_le_iff₀ (abs_pos.mpr hs_ne)).mp h1
      calc
        deriv ℓ s ^ 2 = |deriv ℓ s| * |deriv ℓ s| := by rw [← sq_abs, sq]
        _ ≤ (2 * |s|) * |deriv ℓ s| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        _ = 2 * |deriv ℓ s * s| := by
            dsimp [s]
            rw [abs_mul (deriv ℓ (x t * y t)) (x t * y t)]
            ring
        _ = 2 * (deriv ℓ s * s) := by rw [abs_of_nonneg (hps_term t).1]
  have hD_T₀_pos : 0 < D T₀ := (hprop T₀).2.2.1
  let cD : ℝ := D T₀ * Real.exp (-2 * η * y₀ ^ 2 / (1 - η ^ 2))
  have hcD_pos : 0 < cD := mul_pos hD_T₀_pos (Real.exp_pos _)
  have hD_tail_ge : ∀ k : ℕ,
      D T₀ * Real.exp (-(∑ j ∈ Finset.range k,
        η ^ 2 * deriv ℓ (x (T₀ + j) * y (T₀ + j)) ^ 2) / (1 - η ^ 2)) ≤ D (T₀ + k) := by
    intro k
    induction k with
    | zero => simp [D]
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, neg_add, add_div, Real.exp_add, ← mul_assoc]
      set v := η ^ 2 * deriv ℓ (x (T₀ + k) * y (T₀ + k)) ^ 2
      have hv0 : 0 ≤ v := by positivity
      have hva : v ≤ η ^ 2 := by
        have hp1 : deriv ℓ (x (T₀ + k) * y (T₀ + k)) ^ 2 ≤ 1 := by
          rw [← sq_abs (deriv ℓ _)]
          nlinarith [abs_deriv_le_one (ℓ := ℓ) (x (T₀ + k) * y (T₀ + k)),
            abs_nonneg (deriv ℓ (x (T₀ + k) * y (T₀ + k)))]
        nlinarith [sq_nonneg η]
      have hstep : Real.exp (-v / (1 - η ^ 2)) ≤ 1 - v :=
        one_sub_ge_exp_neg_div (by nlinarith) hv0 hva
      have hsucc : D (T₀ + k + 1) = (1 - v) * D (T₀ + k) := gdDiff_succ ℓ η x₀ y₀ (T₀ + k)
      rw [hsucc, mul_comm (1 - v) (D (T₀ + k))]
      exact mul_le_mul ih hstep (Real.exp_pos _).le (hprop (T₀ + k)).2.2.1.le
  have hD_ge_cD : ∀ t : ℕ, cD ≤ D t := by
    intro t
    have h1η : 0 < 1 - η ^ 2 := by nlinarith
    rcases le_or_gt T₀ t with ht | ht
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hsum_ub : ∑ j ∈ Finset.range k, η ^ 2 * deriv ℓ (x (T₀ + j) * y (T₀ + j)) ^ 2 ≤
          2 * η * y₀ ^ 2 := by
        have h1 : ∑ j ∈ Finset.range k, η ^ 2 * deriv ℓ (x (T₀ + j) * y (T₀ + j)) ^ 2 ≤
            ∑ j ∈ Finset.range k, 2 * η ^ 2 * (deriv ℓ (x (T₀ + j) * y (T₀ + j)) *
              (x (T₀ + j) * y (T₀ + j))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := hderiv_sq_bound (T₀ + j) (Nat.le_add_right T₀ j)
          nlinarith [sq_nonneg η]
        have h2 : ∑ j ∈ Finset.range k, 2 * η ^ 2 * (deriv ℓ (x (T₀ + j) * y (T₀ + j)) *
              (x (T₀ + j) * y (T₀ + j))) ≤
            2 * η ^ 2 * (∑ m ∈ Finset.range (T₀ + k),
              deriv ℓ (x m * y m) * (x m * y m)) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_add :=
            Finset.sum_range_add (fun m ↦ deriv ℓ (x m * y m) * (x m * y m)) T₀ k
          have hsum_nn :
              0 ≤ ∑ m ∈ Finset.range T₀, deriv ℓ (x m * y m) * (x m * y m) :=
            Finset.sum_nonneg fun m _ ↦ (hps_term m).1
          linarith
        have h3 : 2 * η ^ 2 * (∑ m ∈ Finset.range (T₀ + k),
              deriv ℓ (x m * y m) * (x m * y m)) ≤ 2 * η ^ 2 * (y₀ ^ 2 / η) :=
          mul_le_mul_of_nonneg_left (hps_sum (T₀ + k)) (by positivity)
        have h4 : 2 * η ^ 2 * (y₀ ^ 2 / η) = 2 * η * y₀ ^ 2 := by
          field_simp [hη₀.ne']
        exact h1.trans (h2.trans (h3.trans_eq h4))
      have hexp_le : Real.exp (-2 * η * y₀ ^ 2 / (1 - η ^ 2)) ≤
          Real.exp (-(∑ j ∈ Finset.range k,
            η ^ 2 * deriv ℓ (x (T₀ + j) * y (T₀ + j)) ^ 2) / (1 - η ^ 2)) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ h1η.le
        linarith
      calc
        cD = D T₀ * Real.exp (-2 * η * y₀ ^ 2 / (1 - η ^ 2)) := rfl
        _ ≤ D T₀ * Real.exp (-(∑ j ∈ Finset.range k,
              η ^ 2 * deriv ℓ (x (T₀ + j) * y (T₀ + j)) ^ 2) / (1 - η ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le hD_T₀_pos.le
        _ ≤ D (T₀ + k) := hD_tail_ge k
    · have hcD_le_DT₀ : cD ≤ D T₀ := by
        have hexp_le1 : Real.exp (-2 * η * y₀ ^ 2 / (1 - η ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg y₀]) h1η.le
        exact mul_le_of_le_one_right hD_T₀_pos.le hexp_le1
      exact hcD_le_DT₀.trans (gdDiff_antitone hη₀ hη₁ hxy ht.le)
  have hy_sq_ge : ∀ t : ℕ, cD ≤ y t ^ 2 := fun t ↦ by
    have h := hD_ge_cD t
    dsimp [D, gdDiff] at h
    nlinarith [sq_nonneg (x t)]
  have hy_inf_sq : cD ≤ y_inf ^ 2 :=
    ge_of_tendsto (hy_tend.pow 2) (Eventually.of_forall hy_sq_ge)
  have hy_inf_nn : 0 ≤ y_inf := ge_of_tendsto hy_tend (Eventually.of_forall fun t ↦ (hprop t).1.le)
  have hy_inf_pos : 0 < y_inf := by
    by_contra hle
    have h0 : y_inf = 0 := le_antisymm (not_lt.mp hle) hy_inf_nn
    rw [h0] at hy_inf_sq
    linarith
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t ↦ (x t * y t) / y t) atTop (𝓝 (0 / y_inf)) :=
      hs_tend_zero.div hy_tend hy_inf_pos.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr' (Eventually.of_forall fun t ↦ ?_)
    exact mul_div_cancel_right₀ (x t) (hprop t).1.ne'
  exact ⟨y_inf, hy_inf_pos, hx_tend, hy_tend⟩

end BasicDynamics

/-! ### Approximate Conservation and Gradient Flow Regime -/

section ApproximateConservationAndGF

private lemma abs_gdStepX_eq {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] (η x y : ℝ) :
    |gdStepX ℓ η x y| = abs (|x| - η * deriv ℓ (|x| * y) * y) := by
  rw [gdStepX_def]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    have heq : x - η * deriv ℓ (x * y) * y = -(-x - η * deriv ℓ (-x * y) * y) := by
      have hneg : x * y = -(-x * y) := by ring
      rw [hneg, even_deriv_odd]
      ring
    rw [heq, abs_neg]

private lemma sum_geom_le_inv_of_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  rw [le_div_iff₀ h1r]
  linarith

/-- Approximate conservation of $y^2 - x^2$ along gradient descent until the iterate lies near
the $y$-axis. -/
theorem singleNeuron_app_conserved_quantity {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {xTil yTil : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {γ η : ℝ}, 0 < γ → 0 < η → η < η₀ →
        let x₀ := Real.sqrt (γ / η) * xTil
        let y₀ := Real.sqrt (γ / η) * yTil
        ∃ t₀ : ℕ, (t₀ : ℝ) ≤ C₁ / η ∧
          (∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t| ≤ C₂ * Real.sqrt (max γ⁻¹ γ * η)) ∧
          (1 - C₃ * η) * (y₀ ^ 2 - x₀ ^ 2) ≤ gdDiff ℓ η x₀ y₀ t₀ ∧
          gdDiff ℓ η x₀ y₀ t₀ ≤ y₀ ^ 2 - x₀ ^ 2 := by
  classical
  obtain ⟨c₁, hc₁, hlb⟩ := exists_pos_lower_bound_deriv_of_ge (ℓ := ℓ) (r := 1) zero_lt_one
  let C₁ : ℝ := 4 * xTil * Real.sqrt 2 / c₁
  let C₂ : ℝ := max 2 yTil
  let C₃ : ℝ := C₁
  let η₀ : ℝ := min (1 / 2) (min (C₁ / 2) (1 / (2 * C₁)))
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 < C₃ := hC₁
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  have hη₀_lt1 : η₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨η₀, ⟨hη₀_pos, hη₀_lt1⟩, C₁, hC₁, C₂, hC₂, C₃, hC₃, ?_⟩
  intro γ η hγ hη_pos hη_lt
  dsimp only
  set x₀ := Real.sqrt (γ / η) * xTil
  set y₀ := Real.sqrt (γ / η) * yTil
  have hη_lt1 : η < 1 := hη_lt.trans hη₀_lt1
  have hη_le_C₁2 : η < C₁ / 2 := hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη_le_inv : η < 1 / (2 * C₁) :=
    hη_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrt_pos : 0 < Real.sqrt (γ / η) := Real.sqrt_pos.mpr (div_pos hγ hη_pos)
  have hxy : |x₀| < y₀ := by
    have hx₀_pos : 0 < x₀ := mul_pos hrt_pos hx
    rw [abs_of_pos hx₀_pos]
    exact mul_lt_mul_of_pos_left hyx hrt_pos
  have hprop (t : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη_pos hη_lt1 hxy t
  have hyTil_gt1 : 1 < yTil := by
    have hy_sq : 1 < yTil ^ 2 := by nlinarith [sq_pos_of_pos hx]
    have hy_pos : 0 < yTil := hx.trans hyx
    nlinarith
  have hD₀_eq : y₀ ^ 2 - x₀ ^ 2 = γ / η := by
    dsimp [x₀, y₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hγ hη_pos).le]
    calc
      γ / η * yTil ^ 2 - γ / η * xTil ^ 2 = γ / η * (yTil ^ 2 - xTil ^ 2) := by ring
      _ = γ / η * 1 := by rw [hdiff]
      _ = γ / η := mul_one _
  have hD_ge_of_le : ∀ t : ℕ, (t : ℝ) ≤ C₁ / η →
      (1 - C₃ * η) * (y₀ ^ 2 - x₀ ^ 2) ≤ gdDiff ℓ η x₀ y₀ t ∧
        (1 / 2 : ℝ) * (γ / η) ≤ gdDiff ℓ η x₀ y₀ t := by
    intro t ht
    have hpow := gdDiff_ge_pow (ℓ := ℓ) hη_pos hη_lt1 hxy t
    have hbern : 1 - (t : ℝ) * η ^ 2 ≤ (1 - η ^ 2) ^ t := by
      have h1 : -2 ≤ -(η ^ 2) := by nlinarith
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow h1 t
    have htη : (t : ℝ) * η ^ 2 ≤ C₃ * η := by
      have h1 : (t : ℝ) * η ^ 2 ≤ (C₁ / η) * η ^ 2 :=
        mul_le_mul_of_nonneg_right ht (sq_nonneg η)
      have h2 : (C₁ / η) * η ^ 2 = C₃ * η := by
        dsimp [C₃]
        field_simp [hη_pos.ne']
      exact h1.trans_eq h2
    have hC₃η : C₃ * η ≤ 1 / 2 := by
      have h1 : C₃ * η ≤ C₁ * (1 / (2 * C₁)) :=
        mul_le_mul_of_nonneg_left hη_le_inv.le hC₁.le
      have h2 : C₁ * (1 / (2 * C₁)) = 1 / 2 := by field_simp [hC₁.ne']
      exact h1.trans_eq h2
    have hD₀_pos : 0 < y₀ ^ 2 - x₀ ^ 2 := by rw [hD₀_eq]; exact div_pos hγ hη_pos
    have hge1 : (1 - C₃ * η) * (y₀ ^ 2 - x₀ ^ 2) ≤ gdDiff ℓ η x₀ y₀ t := by
      calc
        (1 - C₃ * η) * (y₀ ^ 2 - x₀ ^ 2) ≤ (1 - (t : ℝ) * η ^ 2) * (y₀ ^ 2 - x₀ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hD₀_pos.le
        _ ≤ (1 - η ^ 2) ^ t * (y₀ ^ 2 - x₀ ^ 2) :=
          mul_le_mul_of_nonneg_right hbern hD₀_pos.le
        _ ≤ gdDiff ℓ η x₀ y₀ t := hpow
    refine ⟨hge1, ?_⟩
    rw [hD₀_eq] at hge1
    have hhalf : (1 / 2 : ℝ) * (γ / η) ≤ (1 - C₃ * η) * (γ / η) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_pos hγ hη_pos).le
    exact hhalf.trans hge1
  let N : ℕ := Nat.floor (C₁ / η)
  have hN_le : (N : ℝ) ≤ C₁ / η := Nat.floor_le (div_pos hC₁ hη_pos).le
  have hN_gt : 2 * xTil * Real.sqrt 2 / (c₁ * η) < (N : ℝ) := by
    have hC₁_gt2 : 2 < C₁ / η := (lt_div_iff₀ hη_pos).mpr (by linarith)
    have hlt_add : C₁ / η < (N : ℝ) + 1 := Nat.lt_floor_add_one (C₁ / η)
    have hhalf_eq : C₁ / (2 * η) = (C₁ / η) / 2 := by ring
    have h1 : C₁ / (2 * η) < (N : ℝ) := by linarith
    have h2 : C₁ / (2 * η) = 2 * xTil * Real.sqrt 2 / (c₁ * η) := by
      dsimp [C₁]
      ring
    linarith
  have hrt_eq : η * Real.sqrt (γ / η) = Real.sqrt (γ * η) := by
    calc
      η * Real.sqrt (γ / η) = Real.sqrt (η ^ 2) * Real.sqrt (γ / η) := by
          rw [Real.sqrt_sq hη_pos.le]
      _ = Real.sqrt (η ^ 2 * (γ / η)) := by rw [← Real.sqrt_mul (sq_nonneg η)]
      _ = Real.sqrt (γ * η) := by congr 1; field_simp [hη_pos.ne']
  have hex : ∃ t ≤ N, gdX ℓ η x₀ y₀ t ≤ 0 ∨ gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t < 1 := by
    by_contra hnone
    push Not at hnone
    have hdec : ∀ k : ℕ, k ≤ N →
        gdX ℓ η x₀ y₀ k ≤ x₀ - (k : ℝ) * ((c₁ / Real.sqrt 2) * Real.sqrt (γ * η)) := by
      intro k hk
      induction k with
      | zero => simp [x₀]
      | succ k ih =>
        have hkN : k ≤ N := Nat.le_of_succ_le hk
        have hprev := ih hkN
        have hk_cond := hnone k hkN
        have hxk_pos : 0 < gdX ℓ η x₀ y₀ k := hk_cond.1
        have hsk_ge : 1 ≤ gdX ℓ η x₀ y₀ k * gdY ℓ η x₀ y₀ k := hk_cond.2
        have hDk := (hD_ge_of_le k (le_trans (Nat.cast_le.mpr hkN) hN_le)).2
        have hyk_sq : (1 / 2 : ℝ) * (γ / η) ≤ gdY ℓ η x₀ y₀ k ^ 2 := by
          rw [gdDiff_def] at hDk
          nlinarith [sq_nonneg (gdX ℓ η x₀ y₀ k)]
        have hyk_ge : Real.sqrt (γ / η) / Real.sqrt 2 ≤ gdY ℓ η x₀ y₀ k := by
          have h1 : (Real.sqrt (γ / η) / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) * (γ / η) := by
            rw [div_pow, Real.sq_sqrt (div_pos hγ hη_pos).le, Real.sq_sqrt (by norm_num)]
            ring
          rw [← h1] at hyk_sq
          exact (abs_le_of_sq_le_sq' hyk_sq (hprop k).1.le).2
        have hd_ge : c₁ ≤ deriv ℓ (gdX ℓ η x₀ y₀ k * gdY ℓ η x₀ y₀ k) := by
          have hs_pos : 0 ≤ gdX ℓ η x₀ y₀ k * gdY ℓ η x₀ y₀ k := by linarith
          have h1 := hlb (gdX ℓ η x₀ y₀ k * gdY ℓ η x₀ y₀ k) (by rwa [abs_of_nonneg hs_pos])
          rwa [abs_of_nonneg (deriv_nonneg_of_nonneg hs_pos)] at h1
        have hstep_ge : (c₁ / Real.sqrt 2) * Real.sqrt (γ * η) ≤
            η * deriv ℓ (gdX ℓ η x₀ y₀ k * gdY ℓ η x₀ y₀ k) * gdY ℓ η x₀ y₀ k := by
          have hmul : c₁ * (Real.sqrt (γ / η) / Real.sqrt 2) ≤
              deriv ℓ (gdX ℓ η x₀ y₀ k * gdY ℓ η x₀ y₀ k) * gdY ℓ η x₀ y₀ k :=
            mul_le_mul hd_ge hyk_ge (by positivity) (deriv_nonneg_of_nonneg (by linarith))
          calc
            (c₁ / Real.sqrt 2) * Real.sqrt (γ * η)
              = η * (c₁ * (Real.sqrt (γ / η) / Real.sqrt 2)) := by
                rw [← hrt_eq]; ring
            _ ≤ η * (deriv ℓ (gdX ℓ η x₀ y₀ k * gdY ℓ η x₀ y₀ k) * gdY ℓ η x₀ y₀ k) :=
                mul_le_mul_of_nonneg_left hmul hη_pos.le
            _ = η * deriv ℓ (gdX ℓ η x₀ y₀ k * gdY ℓ η x₀ y₀ k) * gdY ℓ η x₀ y₀ k := by ring
        rw [gdX_succ, gdStepX_def, Nat.cast_succ, add_mul, one_mul]
        linarith
    have hxN_pos : 0 < gdX ℓ η x₀ y₀ N := (hnone N le_rfl).1
    have hxN_le := hdec N le_rfl
    have hx₀_eq : x₀ = (xTil / η) * Real.sqrt (γ * η) := by
      dsimp [x₀]
      rw [← hrt_eq]
      field_simp [hη_pos.ne']
    have hcoef_gt : xTil / η < (N : ℝ) * (c₁ / Real.sqrt 2) := by
      have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : 2 * xTil / η < (N : ℝ) * (c₁ / Real.sqrt 2) := by
        refine (div_lt_iff₀ (div_pos hc₁ hrt2)).mp ?_
        have heq : (2 * xTil / η) / (c₁ / Real.sqrt 2) = 2 * xTil * Real.sqrt 2 / (c₁ * η) := by
          field_simp
        linarith
      have h2 : xTil / η < 2 * xTil / η :=
        div_lt_div_of_pos_right (by linarith) hη_pos
      exact h2.trans h1
    have hxN_neg : x₀ - (N : ℝ) * ((c₁ / Real.sqrt 2) * Real.sqrt (γ * η)) < 0 := by
      rw [hx₀_eq, ← mul_assoc, ← sub_mul]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hcoef_gt) (Real.sqrt_pos.mpr (mul_pos hγ hη_pos))
    linarith
  let t₀ := Nat.find hex
  have ht₀_spec := Nat.find_spec hex
  have ht₀_leN : t₀ ≤ N := ht₀_spec.1
  have ht₀_cond : gdX ℓ η x₀ y₀ t₀ ≤ 0 ∨ gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀ < 1 := ht₀_spec.2
  have ht₀_le : (t₀ : ℝ) ≤ C₁ / η := (Nat.cast_le.mpr ht₀_leN).trans hN_le
  have hDiff_t₀ := hD_ge_of_le t₀ ht₀_le
  have hγ_le : Real.sqrt (γ * η) ≤ Real.sqrt (max γ⁻¹ γ * η) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_right _ _) hη_pos.le)
  have hγ_inv_le : Real.sqrt (η / γ) ≤ Real.sqrt (max γ⁻¹ γ * η) := by
    rw [show η / γ = γ⁻¹ * η by ring]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left _ _) hη_pos.le)
  have hy_step_bound : ∀ t : ℕ, η * |deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)| *
      gdY ℓ η x₀ y₀ t ≤ C₂ * Real.sqrt (max γ⁻¹ γ * η) := by
    intro t
    have hy_le0 : gdY ℓ η x₀ y₀ t ≤ y₀ := by
      simpa using gdY_antitone hη_pos hη_lt1 hxy (Nat.zero_le t)
    have h1 : η * |deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)| * gdY ℓ η x₀ y₀ t ≤
        η * 1 * y₀ := by
      have hderiv_le := abs_deriv_le_one (ℓ := ℓ) (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)
      have hy_nn : 0 ≤ gdY ℓ η x₀ y₀ t := (hprop t).1.le
      calc
        η * |deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)| * gdY ℓ η x₀ y₀ t
          ≤ η * 1 * gdY ℓ η x₀ y₀ t := by gcongr
        _ ≤ η * 1 * y₀ := by gcongr
    have h2 : η * 1 * y₀ = yTil * Real.sqrt (γ * η) := by
      dsimp [y₀]
      rw [mul_one, ← mul_assoc, hrt_eq, mul_comm]
    have h3 : yTil * Real.sqrt (γ * η) ≤ C₂ * Real.sqrt (max γ⁻¹ γ * η) :=
      mul_le_mul (le_max_right 2 yTil) hγ_le (Real.sqrt_nonneg _) hC₂.le
    exact h1.trans (h2.le.trans h3)
  have hx_t₀_bound : |gdX ℓ η x₀ y₀ t₀| ≤ C₂ * Real.sqrt (max γ⁻¹ γ * η) := by
    rcases Nat.eq_zero_or_pos t₀ with ht₀_zero | ht₀_pos
    · rw [ht₀_zero] at ht₀_cond ⊢
      have hx₀_pos : 0 < gdX ℓ η x₀ y₀ 0 := by simpa [gdX_zero, x₀] using mul_pos hrt_pos hx
      have hsk_lt : gdX ℓ η x₀ y₀ 0 * gdY ℓ η x₀ y₀ 0 < 1 := by
        rcases ht₀_cond with hle | hlt
        · exact absurd hx₀_pos (not_lt.mpr hle)
        · exact hlt
      have hy₀_gt : Real.sqrt (γ / η) < y₀ := by
        simpa [y₀] using (lt_mul_iff_one_lt_right hrt_pos).mpr hyTil_gt1
      have hinv_eq : (Real.sqrt (γ / η))⁻¹ = Real.sqrt (η / γ) := by
        rw [← Real.sqrt_inv, inv_div]
      have hx₀_lt : gdX ℓ η x₀ y₀ 0 < Real.sqrt (η / γ) := by
        have h1 : gdX ℓ η x₀ y₀ 0 < 1 / gdY ℓ η x₀ y₀ 0 :=
          (lt_div_iff₀ (hprop 0).1).mpr hsk_lt
        have h2 : 1 / gdY ℓ η x₀ y₀ 0 < Real.sqrt (η / γ) := by
          rw [← hinv_eq, one_div]
          exact (inv_lt_inv₀ (hprop 0).1 hrt_pos).mpr (by simpa [gdY_zero] using hy₀_gt)
        linarith
      rw [abs_of_pos hx₀_pos]
      have hC₂_ge1 : (1 : ℝ) ≤ C₂ := by linarith [le_max_left (2 : ℝ) yTil]
      calc
        gdX ℓ η x₀ y₀ 0 ≤ Real.sqrt (η / γ) := hx₀_lt.le
        _ ≤ C₂ * Real.sqrt (η / γ) := le_mul_of_one_le_left (Real.sqrt_nonneg _) hC₂_ge1
        _ ≤ C₂ * Real.sqrt (max γ⁻¹ γ * η) := mul_le_mul_of_nonneg_left hγ_inv_le hC₂.le
    · obtain ⟨u, hu_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht₀_pos.ne'
      have hu_lt : u < t₀ := by omega
      have hu_not := Nat.find_min hex (m := u) hu_lt
      push Not at hu_not
      have hxu_pos : 0 < gdX ℓ η x₀ y₀ u := (hu_not (Nat.le_of_lt (hu_lt.trans_le ht₀_leN))).1
      rw [hu_eq] at ht₀_cond ⊢
      rcases ht₀_cond with hle0 | hlt1
      · have hderiv_nn : 0 ≤ deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) :=
          deriv_nonneg_of_nonneg (mul_nonneg hxu_pos.le (hprop u).1.le)
        rw [abs_of_nonpos hle0]
        have hle_step : -gdX ℓ η x₀ y₀ (u + 1) ≤
            η * |deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u)| * gdY ℓ η x₀ y₀ u := by
          rw [gdX_succ, gdStepX_def, abs_of_nonneg hderiv_nn]
          linarith
        exact hle_step.trans (hy_step_bound u)
      · rcases le_or_gt (gdX ℓ η x₀ y₀ (u + 1)) 0 with hle0 | hpos
        · have hderiv_nn : 0 ≤ deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) :=
            deriv_nonneg_of_nonneg (mul_nonneg hxu_pos.le (hprop u).1.le)
          rw [abs_of_nonpos hle0]
          have hle_step : -gdX ℓ η x₀ y₀ (u + 1) ≤
              η * |deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u)| * gdY ℓ η x₀ y₀ u := by
            rw [gdX_succ, gdStepX_def, abs_of_nonneg hderiv_nn]
            linarith
          exact hle_step.trans (hy_step_bound u)
        · have hy_sq : (1 / 2 : ℝ) * (γ / η) ≤ gdY ℓ η x₀ y₀ (u + 1) ^ 2 := by
            have hD := hDiff_t₀.2
            rw [hu_eq, gdDiff_def] at hD
            nlinarith [sq_nonneg (gdX ℓ η x₀ y₀ (u + 1))]
          have hy_ge : Real.sqrt (γ / η) / Real.sqrt 2 ≤ gdY ℓ η x₀ y₀ (u + 1) := by
            have h1 : (Real.sqrt (γ / η) / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) * (γ / η) := by
              rw [div_pow, Real.sq_sqrt (div_pos hγ hη_pos).le, Real.sq_sqrt (by norm_num)]
              ring
            rw [← h1] at hy_sq
            exact (abs_le_of_sq_le_sq' hy_sq (hprop (u + 1)).1.le).2
          have hrt2_pos : 0 < Real.sqrt (γ / η) / Real.sqrt 2 := by positivity
          have hx_lt : gdX ℓ η x₀ y₀ (u + 1) < 1 / gdY ℓ η x₀ y₀ (u + 1) :=
            (lt_div_iff₀ (hprop (u + 1)).1).mpr hlt1
          have hinv_le : 1 / gdY ℓ η x₀ y₀ (u + 1) ≤ Real.sqrt 2 * Real.sqrt (η / γ) := by
            have h1 : 1 / gdY ℓ η x₀ y₀ (u + 1) ≤ 1 / (Real.sqrt (γ / η) / Real.sqrt 2) :=
              one_div_le_one_div_of_le hrt2_pos hy_ge
            have h2 : 1 / (Real.sqrt (γ / η) / Real.sqrt 2) = Real.sqrt 2 * Real.sqrt (η / γ) := by
              rw [one_div_div, div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
            exact h1.trans_eq h2
          rw [abs_of_pos hpos]
          have hrt2_le2 : Real.sqrt 2 ≤ C₂ := by
            have hsq : Real.sqrt 2 ≤ 2 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
              exact Real.sqrt_le_sqrt (by norm_num)
            exact hsq.trans (le_max_left 2 yTil)
          calc
            gdX ℓ η x₀ y₀ (u + 1) ≤ Real.sqrt 2 * Real.sqrt (η / γ) := hx_lt.le.trans hinv_le
            _ ≤ C₂ * Real.sqrt (max γ⁻¹ γ * η) :=
                mul_le_mul hrt2_le2 hγ_inv_le (Real.sqrt_nonneg _) hC₂.le
  have hx_ge_t₀ : ∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t| ≤ C₂ * Real.sqrt (max γ⁻¹ γ * η) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => simpa using hx_t₀_bound
    | succ k ih =>
      have ihk := ih (Nat.le_add_right t₀ k)
      rw [← Nat.add_assoc]
      set u := t₀ + k
      have hyu_pos : 0 < gdY ℓ η x₀ y₀ u := (hprop u).1
      rw [gdX_succ, gdStepX_def]
      rcases le_total 0 (gdX ℓ η x₀ y₀ u) with hxu | hxu
      · have hd_nn : 0 ≤ deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) :=
          deriv_nonneg_of_nonneg (mul_nonneg hxu hyu_pos.le)
        by_cases hnext : 0 ≤ gdX ℓ η x₀ y₀ u -
            η * deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) * gdY ℓ η x₀ y₀ u
        · rw [abs_of_nonneg hnext]
          have hstep_nn : 0 ≤ η * deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) *
              gdY ℓ η x₀ y₀ u := by positivity
          have hle : gdX ℓ η x₀ y₀ u -
              η * deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) * gdY ℓ η x₀ y₀ u ≤
              |gdX ℓ η x₀ y₀ u| := by
            rw [abs_of_nonneg hxu]
            linarith
          exact hle.trans ihk
        · push Not at hnext
          rw [abs_of_neg hnext]
          have hle_step : -(gdX ℓ η x₀ y₀ u -
              η * deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) * gdY ℓ η x₀ y₀ u) ≤
              η * |deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u)| * gdY ℓ η x₀ y₀ u := by
            rw [abs_of_nonneg hd_nn]
            linarith
          exact hle_step.trans (hy_step_bound u)
      · have hs_np : gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hxu hyu_pos.le
        have hd_np : deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) ≤ 0 := by
          have h1 := deriv_nonneg_of_nonneg (ℓ := ℓ) (neg_nonneg.mpr hs_np)
          rw [even_deriv_odd] at h1
          linarith
        by_cases hnext : gdX ℓ η x₀ y₀ u -
            η * deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) * gdY ℓ η x₀ y₀ u ≤ 0
        · rw [abs_of_nonpos hnext]
          have hstep_np : η * deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) *
              gdY ℓ η x₀ y₀ u ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη_pos.le hd_np)
              hyu_pos.le
          have hle : -(gdX ℓ η x₀ y₀ u -
              η * deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) * gdY ℓ η x₀ y₀ u) ≤
              |gdX ℓ η x₀ y₀ u| := by
            rw [abs_of_nonpos hxu]
            linarith
          exact hle.trans ihk
        · push Not at hnext
          rw [abs_of_pos hnext]
          have hle_step : gdX ℓ η x₀ y₀ u -
              η * deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u) * gdY ℓ η x₀ y₀ u ≤
              η * |deriv ℓ (gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u)| * gdY ℓ η x₀ y₀ u := by
            rw [abs_of_nonpos hd_np]
            linarith
          exact hle_step.trans (hy_step_bound u)
  exact ⟨t₀, ht₀_le, hx_ge_t₀, hDiff_t₀.1,
    by simpa using gdDiff_antitone hη_pos hη_lt1 hxy (Nat.zero_le t₀)⟩

private lemma prod_step_one_sub_ge {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (f v : ℕ → ℝ)
    (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1)
    (hstep : ∀ j, (1 - f j) * v j ≤ v (j + 1)) (hv0 : y₀ ≤ v 0) (k : ℕ) :
    y₀ * (1 - ∑ j ∈ Finset.range k, f j) ≤ v k := by
  induction k with
  | zero => simpa using hv0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hS : 0 ≤ ∑ j ∈ Finset.range k, f j := Finset.sum_nonneg fun j _ ↦ hf0 j
    have h1f : 0 ≤ 1 - f k := sub_nonneg.mpr (hf1 k)
    have hmul := mul_le_mul_of_nonneg_left ih h1f
    have hcalc : (1 - f k) * (y₀ * (1 - ∑ j ∈ Finset.range k, f j)) =
        y₀ * ((1 - ∑ j ∈ Finset.range k, f j) * (1 - f k)) := by ring
    have hineq : 1 - (∑ j ∈ Finset.range k, f j + f k) ≤
        (1 - ∑ j ∈ Finset.range k, f j) * (1 - f k) := by
      have hnn : 0 ≤ (∑ j ∈ Finset.range k, f j) * f k := mul_nonneg hS (hf0 k)
      linarith
    exact (mul_le_mul_of_nonneg_left hineq hy₀).trans (hcalc ▸ hmul.trans (hstep k))

private lemma gf_sum_sq_bound {η x_t₀ r : ℝ} (hη₀ : 0 ≤ η) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (g : ℕ → ℝ) (k : ℕ) (hg : ∀ j < k, |g j| ≤ r ^ j * |x_t₀|) :
    ∑ j ∈ Finset.range k, η * g j ^ 2 ≤ η * x_t₀ ^ 2 / (1 - r) := by
  have hterm : ∀ j ∈ Finset.range k, η * g j ^ 2 ≤ (η * x_t₀ ^ 2) * r ^ j := by
    intro j hj
    have hxj := hg j (Finset.mem_range.mp hj)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hxj 2
    rw [sq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm j 2, pow_mul] at h1
    have hp2 : (r ^ 2) ^ j ≤ r ^ j :=
      pow_le_pow_left₀ (sq_nonneg r) (by nlinarith only [hr0, hr1]) j
    have hx_sq : g j ^ 2 ≤ r ^ j * x_t₀ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hp2 (sq_nonneg _))
    calc
      η * g j ^ 2 ≤ η * (r ^ j * x_t₀ ^ 2) := mul_le_mul_of_nonneg_left hx_sq hη₀
      _ = (η * x_t₀ ^ 2) * r ^ j := by ring
  have hsum1 : ∑ j ∈ Finset.range k, η * g j ^ 2 ≤
      (η * x_t₀ ^ 2) * ∑ j ∈ Finset.range k, r ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hgeom := sum_geom_le_inv_of_pos hr0 hr1 k
  have h2 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hη₀ (sq_nonneg x_t₀))
  exact hsum1.trans (h2.trans_eq (mul_one_div _ _))

private lemma gf_contraction_step {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η x y δ ε₀ M₀ c_α : ℝ}
    (hη₀ : 0 < η) (hδ₀ : 0 < δ) (hδ₂ : δ < 2) (hy_pos : 0 < y)
    (hM₀ : 0 < M₀) (hs_le : |x| * y ≤ M₀)
    (hε₀ : 0 < ε₀) (hlin : ∀ s, |s| < ε₀ → (1 / 2 : ℝ) * |s| ≤ |deriv ℓ s|)
    (_hc_α : 0 < c_α) (hc_α_le : c_α ≤ 1 / 4) (hc_α_M : c_α ≤ deriv ℓ ε₀ / (2 * M₀))
    (hy_lb : (1 / 2 : ℝ) * ((2 - δ) / η) ≤ y ^ 2) (hy_ub : y ^ 2 ≤ (2 - δ / 2) / η) :
    |gdStepX ℓ η x y| ≤ (1 - c_α * min δ (2 - δ)) * |x| := by
  rw [abs_gdStepX_eq]
  set γ : ℝ := 2 - δ
  set α : ℝ := min δ (2 - δ)
  set r_α : ℝ := 1 - c_α * α
  set u : ℝ := |x|
  have hγ_pos : 0 < γ := sub_pos.mpr hδ₂
  have hα_pos : 0 < α := lt_min hδ₀ hγ_pos
  rcases eq_or_lt_of_le (abs_nonneg x) with hu0 | hu_pos
  · have hu0' : u = 0 := hu0.symm
    simp [hu0', deriv_zero_eq_zero]
  · set s := u * y
    have hs_pos : 0 < s := mul_pos hu_pos hy_pos
    have hlower : -(r_α * u) ≤ u - η * deriv ℓ s * y := by
      have hd_le : deriv ℓ s ≤ s := by
        have h1 := abs_deriv_le_abs_of_hasOriginRate hβ s
        rwa [abs_of_nonneg (deriv_nonneg_of_nonneg hs_pos.le), abs_of_pos hs_pos] at h1
      have hηy2 : η * y ^ 2 ≤ 2 - δ / 2 := by
        have h1 := (le_div_iff₀ hη₀).mp hy_ub
        linarith
      have hstep : (1 - (2 - δ / 2)) * u ≤ u - η * deriv ℓ s * y := by
        have h1 : η * deriv ℓ s * y ≤ η * y ^ 2 * u := by
          calc
            η * deriv ℓ s * y ≤ η * (u * y) * y := by gcongr
            _ = η * y ^ 2 * u := by ring
        have h2 : η * y ^ 2 * u ≤ (2 - δ / 2) * u := mul_le_mul_of_nonneg_right hηy2 hu_pos.le
        linarith
      have hrate : -r_α ≤ 1 - (2 - δ / 2) := by
        dsimp [r_α]
        have hca : c_α * α ≤ δ / 2 := by
          calc
            c_α * α ≤ (1 / 4 : ℝ) * α := mul_le_mul_of_nonneg_right hc_α_le hα_pos.le
            _ ≤ (1 / 4 : ℝ) * δ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
            _ ≤ δ / 2 := by linarith
        linarith
      have h3 := (mul_le_mul_of_nonneg_right hrate hu_pos.le).trans hstep
      linarith
    have hupper : u - η * deriv ℓ s * y ≤ r_α * u := by
      by_cases hse : s < ε₀
      · have hd_ge : (1 / 2 : ℝ) * s ≤ deriv ℓ s := by
          have h1 := hlin s (by rwa [abs_of_pos hs_pos])
          rwa [abs_of_pos hs_pos, abs_of_nonneg (deriv_nonneg_of_nonneg hs_pos.le)] at h1
        have hηy2 : γ / 2 ≤ η * y ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hy_lb hη₀.le
          have h2 : η * ((1 / 2 : ℝ) * (γ / η)) = γ / 2 := by field_simp [hη₀.ne']
          linarith
        have hstep : u - η * deriv ℓ s * y ≤ (1 - γ / 4) * u := by
          have h1 : (γ / 4) * u ≤ η * deriv ℓ s * y := by
            calc
              (γ / 4) * u = (1 / 2 : ℝ) * (γ / 2) * u := by ring
              _ ≤ (1 / 2 : ℝ) * (η * y ^ 2) * u := by gcongr
              _ = η * ((1 / 2 : ℝ) * (u * y)) * y := by ring
              _ ≤ η * deriv ℓ s * y := by gcongr
          linarith
        have hrate : 1 - γ / 4 ≤ r_α := by
          dsimp [r_α]
          have hca : c_α * α ≤ γ / 4 := by
            calc
              c_α * α ≤ (1 / 4 : ℝ) * α := mul_le_mul_of_nonneg_right hc_α_le hα_pos.le
              _ ≤ (1 / 4 : ℝ) * γ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
              _ = γ / 4 := by ring
          linarith
        exact hstep.trans (mul_le_mul_of_nonneg_right hrate hu_pos.le)
      · push Not at hse
        have hd_ge : deriv ℓ ε₀ ≤ deriv ℓ s := monotone_deriv hse
        have hd_pos : 0 < deriv ℓ ε₀ := deriv_pos_of_pos hε₀
        have hy_ge_u : (1 / 2 : ℝ) * (γ / η) * (u / M₀) ≤ y := by
          have h1 : u / M₀ ≤ 1 / y := by
            rw [div_le_div_iff₀ hM₀ hy_pos]
            linarith
          have h2 : (1 / 2 : ℝ) * (γ / η) * (u / M₀) ≤ y ^ 2 * (1 / y) :=
            mul_le_mul hy_lb h1 (div_nonneg hu_pos.le hM₀.le) (by positivity)
          have h3 : y ^ 2 * (1 / y) = y := by field_simp [hy_pos.ne']
          linarith
        have hstep : (deriv ℓ ε₀ / (2 * M₀)) * γ * u ≤ η * deriv ℓ s * y := by
          calc
            (deriv ℓ ε₀ / (2 * M₀)) * γ * u
              = η * deriv ℓ ε₀ * ((1 / 2 : ℝ) * (γ / η) * (u / M₀)) := by
                field_simp [hη₀.ne', hM₀.ne']
            _ ≤ η * deriv ℓ s * y :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd_ge hη₀.le) hy_ge_u
                  (mul_nonneg (mul_nonneg (by norm_num) (div_pos hγ_pos hη₀).le)
                    (div_nonneg hu_pos.le hM₀.le))
                  (mul_nonneg hη₀.le (deriv_nonneg_of_nonneg hs_pos.le))
        have hrate : c_α * α ≤ (deriv ℓ ε₀ / (2 * M₀)) * γ :=
          mul_le_mul hc_α_M (min_le_right _ _) hα_pos.le (by positivity)
        dsimp [r_α]
        linarith [mul_le_mul_of_nonneg_right hrate hu_pos.le]
    exact abs_le.mpr ⟨hlower, hupper⟩

/-- Gradient flow regime: when $(x_0, y_0) = \sqrt{(2-\delta)/\eta}(\tilde x, \tilde y)$ with
$\delta \in (0, 2)$ and $\eta \le c_0 \min(\sqrt{\delta}, 2 - \delta)$, gradient descent converges
to $(0, y_\infty)$ and the limiting Hessian sharpness $y_\infty^2$ satisfies the near-conserved
bounds around $(2 - \delta)/\eta$. -/
theorem singleNeuron_gf_regime {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {β : WithTop ℝ} (hβ : HasOriginRate ℓ β)
    {xTil yTil : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1) :
    ∃ c₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {δ η : ℝ}, 0 < δ → δ < 2 →
        0 < η → η ≤ c₀ * min (Real.sqrt δ) (2 - δ) →
        let x₀ := Real.sqrt ((2 - δ) / η) * xTil
        let y₀ := Real.sqrt ((2 - δ) / η) * yTil
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y_inf])
            (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
          (2 - δ) / η - C₁ * (2 - δ) - C₂ * (η / min δ (2 - δ)) ≤ y_inf ^ 2 ∧
          y_inf ^ 2 ≤ (2 - δ) / η + C₃ * (η / (2 - δ)) := by
  obtain ⟨η₀_cq, hη₀_cq, _, _, K₂, hK₂_pos, K₃, hK₃_pos, hcq⟩ :=
    singleNeuron_app_conserved_quantity (ℓ := ℓ) hx hyx hdiff
  obtain ⟨ε₀, hε₀, hlin⟩ := exists_pos_linear_lower_bound_deriv (ℓ := ℓ)
  let B : ℝ := 2 * K₂
  let M₀ : ℝ := B * yTil
  let d₀ : ℝ := deriv ℓ ε₀
  have hB : 0 < B := by dsimp [B]; positivity
  have hyTil_pos : 0 < yTil := hx.trans hyx
  have hM₀ : 0 < M₀ := mul_pos hB hyTil_pos
  have hd₀ : 0 < d₀ := deriv_pos_of_pos hε₀
  let c_α : ℝ := min (1 / 4) (d₀ / (2 * M₀))
  have hc_α : 0 < c_α := by dsimp [c_α]; positivity
  have hc_α_le : c_α ≤ 1 / 4 := min_le_left _ _
  have hc_α_M : c_α ≤ d₀ / (2 * M₀) := min_le_right _ _
  let C₁ : ℝ := K₃
  let C₂ : ℝ := 2 * B ^ 2 / c_α
  let C₃ : ℝ := B ^ 2
  let c₀ : ℝ := min (η₀_cq / 2) (min (1 / (8 * K₃)) (Real.sqrt (c_α / (8 * B ^ 2))))
  have hc₀ : 0 < c₀ := by
    have hη₀_pos : 0 < η₀_cq := hη₀_cq.1
    dsimp [c₀]
    positivity
  refine ⟨c₀, hc₀, C₁, hK₃_pos, C₂, by dsimp [C₂]; positivity, C₃, by dsimp [C₃]; positivity, ?_⟩
  intro δ η hδ₀ hδ₂ hη₀ hη_le
  dsimp only
  set γ : ℝ := 2 - δ
  set α : ℝ := min δ (2 - δ)
  have hγ_pos : 0 < γ := sub_pos.mpr hδ₂
  have hα_pos : 0 < α := lt_min hδ₀ hγ_pos
  have hα_le1 : α ≤ 1 := by
    rcases le_total δ 1 with hδ1 | hδ1
    · exact (min_le_left δ (2 - δ)).trans hδ1
    · exact (min_le_right δ (2 - δ)).trans (by linarith)
  have hrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmin_le_rt2 : min (Real.sqrt δ) (2 - δ) ≤ Real.sqrt 2 :=
    (min_le_left _ _).trans (Real.sqrt_le_sqrt hδ₂.le)
  have hmin_nn : 0 ≤ min (Real.sqrt δ) (2 - δ) := le_min (Real.sqrt_nonneg _) hγ_pos.le
  have hmin_sq : min (Real.sqrt δ) (2 - δ) ^ 2 ≤ α * γ := by
    rcases le_or_gt δ 1 with hδ1 | hδ1
    · have hα_eq : α = δ := min_eq_left (by linarith)
      have h1 : min (Real.sqrt δ) (2 - δ) ^ 2 ≤ Real.sqrt δ ^ 2 :=
        pow_le_pow_left₀ hmin_nn (min_le_left _ _) 2
      rw [Real.sq_sqrt hδ₀.le] at h1
      rw [hα_eq]
      exact h1.trans (le_mul_of_one_le_right hδ₀.le (by dsimp [γ]; linarith))
    · have hα_eq : α = 2 - δ := min_eq_right (by linarith)
      have h1 : min (Real.sqrt δ) (2 - δ) ^ 2 ≤ (2 - δ) ^ 2 :=
        pow_le_pow_left₀ hmin_nn (min_le_right _ _) 2
      rw [hα_eq]
      exact h1.trans_eq (by dsimp [γ]; ring)
  have hη_lt_η₀ : η < η₀_cq := by
    have hc₀_le1 : c₀ ≤ η₀_cq / 2 := min_le_left _ _
    have hη₀_pos : 0 < η₀_cq := hη₀_cq.1
    calc
      η ≤ c₀ * min (Real.sqrt δ) (2 - δ) := hη_le
      _ ≤ (η₀_cq / 2) * Real.sqrt 2 := mul_le_mul hc₀_le1 hmin_le_rt2 hmin_nn (by positivity)
      _ < (η₀_cq / 2) * 2 := mul_lt_mul_of_pos_left hrt2_lt2 (by positivity)
      _ = η₀_cq := by ring
  have hη_lt1 : η < 1 := hη_lt_η₀.trans hη₀_cq.2
  have hK₃η : K₃ * η ≤ 1 / 4 := by
    have hc₀_le2 : c₀ ≤ 1 / (8 * K₃) := (min_le_right _ _).trans (min_le_left _ _)
    have hη_ub : η ≤ (1 / (8 * K₃)) * 2 :=
      hη_le.trans (mul_le_mul hc₀_le2 (hmin_le_rt2.trans hrt2_lt2.le) hmin_nn (by positivity))
    calc
      K₃ * η ≤ K₃ * ((1 / (8 * K₃)) * 2) := mul_le_mul_of_nonneg_left hη_ub hK₃_pos.le
      _ = 1 / 4 := by field_simp [hK₃_pos.ne']; norm_num
  have hBη2 : B ^ 2 * η ^ 2 ≤ (c_α / 8) * α * γ := by
    have hc₀_le3 : c₀ ≤ Real.sqrt (c_α / (8 * B ^ 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hη_sq : η ^ 2 ≤ (c_α / (8 * B ^ 2)) * (α * γ) := by
      have h1 : η ≤ Real.sqrt (c_α / (8 * B ^ 2)) * min (Real.sqrt δ) (2 - δ) :=
        hη_le.trans (mul_le_mul_of_nonneg_right hc₀_le3 hmin_nn)
      have h2 : η ^ 2 ≤ (Real.sqrt (c_α / (8 * B ^ 2)) * min (Real.sqrt δ) (2 - δ)) ^ 2 :=
        pow_le_pow_left₀ hη₀.le h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hmin_sq (by positivity))
    calc
      B ^ 2 * η ^ 2 ≤ B ^ 2 * ((c_α / (8 * B ^ 2)) * (α * γ)) :=
          mul_le_mul_of_nonneg_left hη_sq (sq_nonneg B)
      _ = (c_α / 8) * α * γ := by field_simp [hB.ne']
  set x₀ := Real.sqrt (γ / η) * xTil
  set y₀ := Real.sqrt (γ / η) * yTil
  have hrt_pos : 0 < Real.sqrt (γ / η) := Real.sqrt_pos.mpr (div_pos hγ_pos hη₀)
  have hxy : |x₀| < y₀ := by
    rw [abs_of_pos (mul_pos hrt_pos hx)]
    exact mul_lt_mul_of_pos_left hyx hrt_pos
  have hprop (t : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη_lt1 hxy t
  have hy_anti : Antitone (gdY ℓ η x₀ y₀) := gdY_antitone hη₀ hη_lt1 hxy
  have hD₀_eq : y₀ ^ 2 - x₀ ^ 2 = γ / η := by
    dsimp [x₀, y₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hγ_pos hη₀).le]
    calc
      γ / η * yTil ^ 2 - γ / η * xTil ^ 2 = γ / η * (yTil ^ 2 - xTil ^ 2) := by ring
      _ = γ / η := by rw [hdiff, mul_one]
  obtain ⟨t₀, _, hx_t₀_ge, hDiff_lb, hDiff_ub⟩ := hcq hγ_pos hη₀ hη_lt_η₀
  have hmax_le : max γ⁻¹ γ ≤ 4 / γ := by
    refine max_le ?_ ?_
    · rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) hγ_pos.le
    · rw [le_div_iff₀ hγ_pos]
      nlinarith only [sq_nonneg γ, hγ_pos, hδ₀]
  have hx_bound : ∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t| ≤ B * Real.sqrt (η / γ) := fun t ht ↦ by
    have h2 : Real.sqrt (max γ⁻¹ γ * η) ≤ 2 * Real.sqrt (η / γ) := by
      calc
        Real.sqrt (max γ⁻¹ γ * η) ≤ Real.sqrt (4 * (η / γ)) := by
            apply Real.sqrt_le_sqrt
            have heq : 4 * (η / γ) = (4 / γ) * η := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hmax_le hη₀.le
        _ = Real.sqrt (2 ^ 2) * Real.sqrt (η / γ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity)]
        _ = 2 * Real.sqrt (η / γ) := by rw [Real.sqrt_sq (by norm_num)]
    exact (hx_t₀_ge t ht).trans (calc
      K₂ * Real.sqrt (max γ⁻¹ γ * η) ≤ K₂ * (2 * Real.sqrt (η / γ)) :=
          mul_le_mul_of_nonneg_left h2 hK₂_pos.le
      _ = B * Real.sqrt (η / γ) := by dsimp [B]; ring)
  have hx_sq_bound : ∀ t ≥ t₀, gdX ℓ η x₀ y₀ t ^ 2 ≤ B ^ 2 * (η / γ) := fun t ht ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx_bound t ht) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (div_pos hη₀ hγ_pos).le] at h1
  have hy_t₀_ub : gdY ℓ η x₀ y₀ t₀ ^ 2 ≤ γ / η + C₃ * (η / γ) := by
    have hx₀_sq := hx_sq_bound t₀ le_rfl
    have hD_eq : gdY ℓ η x₀ y₀ t₀ ^ 2 = gdDiff ℓ η x₀ y₀ t₀ + gdX ℓ η x₀ y₀ t₀ ^ 2 := by
      rw [gdDiff_def]; ring
    dsimp [C₃]
    linarith [hD₀_eq ▸ hDiff_ub]
  have hy_ub_all : ∀ t ≥ t₀, gdY ℓ η x₀ y₀ t ^ 2 ≤ (2 - δ / 2) / η := fun t ht ↦ by
    have hy_sq_le : gdY ℓ η x₀ y₀ t ^ 2 ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 :=
      pow_le_pow_left₀ (hprop t).1.le (hy_anti ht) 2
    have hC₃_le_half : C₃ * (η / γ) ≤ δ / (2 * η) := by
      have hB_half : B ^ 2 * η ^ 2 ≤ (1 / 2) * δ * γ := by
        have hdg : 0 ≤ δ * γ := mul_nonneg hδ₀.le hγ_pos.le
        have h1 : (c_α / 8) * α * γ ≤ (1 / 32) * δ * γ := by
          have ha1 : c_α / 8 ≤ 1 / 32 := by linarith
          calc
            c_α / 8 * α * γ ≤ (1 / 32 : ℝ) * α * γ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha1 hα_pos.le) hγ_pos.le
            _ ≤ (1 / 32 : ℝ) * δ * γ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
                  (by norm_num)) hγ_pos.le
        linarith
      have hrew : C₃ * (η / γ) = (B ^ 2 * η ^ 2) / (η * γ) := by
        dsimp [C₃]; field_simp [hη₀.ne', hγ_pos.ne']
      rw [hrew, div_le_div_iff₀ (mul_pos hη₀ hγ_pos) (mul_pos two_pos hη₀)]
      calc
        B ^ 2 * η ^ 2 * (2 * η) = 2 * (B ^ 2 * η ^ 2) * η := by ring
        _ ≤ δ * γ * η := mul_le_mul_of_nonneg_right (by linarith) hη₀.le
        _ = δ * (η * γ) := by ring
    have hsum_eq : γ / η + δ / (2 * η) = (2 - δ / 2) / η := by
      dsimp [γ]; field_simp [hη₀.ne']; ring
    linarith
  have hy_t₀_lb : (3 / 4 : ℝ) * (γ / η) ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 := by
    have hD_le : gdDiff ℓ η x₀ y₀ t₀ ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 := by
      rw [gdDiff_def]; linarith [sq_nonneg (gdX ℓ η x₀ y₀ t₀)]
    have h1 : (3 / 4 : ℝ) * (γ / η) ≤ (1 - K₃ * η) * (y₀ ^ 2 - x₀ ^ 2) := by
      rw [hD₀_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_pos hγ_pos hη₀).le
    exact h1.trans (hDiff_lb.trans hD_le)
  have hηx_sq_le : ∀ t ≥ t₀, η * gdX ℓ η x₀ y₀ t ^ 2 ≤ (c_α / 8) * α := fun t ht ↦ by
    calc
      η * gdX ℓ η x₀ y₀ t ^ 2 ≤ η * (B ^ 2 * (η / γ)) :=
          mul_le_mul_of_nonneg_left (hx_sq_bound t ht) hη₀.le
      _ = (B ^ 2 * η ^ 2) / γ := by ring
      _ ≤ ((c_α / 8) * α * γ) / γ := div_le_div_of_nonneg_right hBη2 hγ_pos.le
      _ = (c_α / 8) * α := mul_div_cancel_right₀ _ hγ_pos.ne'
  have hηx_sq_le1 : ∀ t ≥ t₀, η * gdX ℓ η x₀ y₀ t ^ 2 ≤ 1 := fun t ht ↦ by
    have h1 := hηx_sq_le t ht
    have h2 : (c_α / 8) * α ≤ (1 / 32 : ℝ) := by nlinarith only [hc_α_le, hα_le1, hα_pos, hc_α]
    linarith
  have hs_le_M₀ : ∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t| * gdY ℓ η x₀ y₀ t ≤ M₀ := fun t ht ↦ by
    have hy_le0 : gdY ℓ η x₀ y₀ t ≤ y₀ := by simpa using hy_anti (Nat.zero_le t)
    have hmul_rt : Real.sqrt (η / γ) * Real.sqrt (γ / η) = 1 := by
      rw [← Real.sqrt_mul (div_pos hη₀ hγ_pos).le,
        show (η / γ) * (γ / η) = 1 by field_simp [hη₀.ne', hγ_pos.ne'], Real.sqrt_one]
    calc
      |gdX ℓ η x₀ y₀ t| * gdY ℓ η x₀ y₀ t ≤ (B * Real.sqrt (η / γ)) * y₀ :=
          mul_le_mul (hx_bound t ht) hy_le0 (hprop t).1.le (by positivity)
      _ = B * (Real.sqrt (η / γ) * Real.sqrt (γ / η)) * yTil := by dsimp [y₀]; ring
      _ = M₀ := by rw [hmul_rt, mul_one]
  have hy_step_lb : ∀ t : ℕ,
      (1 - η * gdX ℓ η x₀ y₀ t ^ 2) * gdY ℓ η x₀ y₀ t ≤ gdY ℓ η x₀ y₀ (t + 1) := fun t ↦ by
    have hy_pos := (hprop t).1
    have hderiv_le : deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) * gdX ℓ η x₀ y₀ t ≤
        gdX ℓ η x₀ y₀ t ^ 2 * gdY ℓ η x₀ y₀ t := by
      have h1 : deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) *
            (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ≤
          (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 := by
        have habs := abs_deriv_le_abs_of_hasOriginRate hβ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)
        calc
          deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) * (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)
            ≤ |deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)| *
                |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| := by
                rw [← abs_mul]; exact le_abs_self _
          _ ≤ |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| * |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| :=
                mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 := by rw [← sq, sq_abs]
      have h2 : gdY ℓ η x₀ y₀ t * (deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) *
            gdX ℓ η x₀ y₀ t) ≤
          gdY ℓ η x₀ y₀ t * (gdX ℓ η x₀ y₀ t ^ 2 * gdY ℓ η x₀ y₀ t) := by
        linarith
      exact le_of_mul_le_mul_left h2 hy_pos
    have hη_le' : η * (deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) * gdX ℓ η x₀ y₀ t) ≤
        η * (gdX ℓ η x₀ y₀ t ^ 2 * gdY ℓ η x₀ y₀ t) :=
      mul_le_mul_of_nonneg_left hderiv_le hη₀.le
    rw [gdY_succ, gdStepY_def]
    linarith
  let r_α : ℝ := 1 - c_α * α
  have hr_α_nn : 0 ≤ r_α := by dsimp [r_α]; nlinarith only [hc_α_le, hα_le1, hα_pos, hc_α]
  have hr_α_lt1 : r_α < 1 := by dsimp [r_α]; linarith [mul_pos hc_α hα_pos]
  have hind : ∀ k : ℕ,
      (1 / 2 : ℝ) * (γ / η) ≤ gdY ℓ η x₀ y₀ (t₀ + k) ^ 2 ∧
        |gdX ℓ η x₀ y₀ (t₀ + k)| ≤ r_α ^ k * |gdX ℓ η x₀ y₀ t₀| := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero =>
        refine ⟨?_, by simp⟩
        simpa using (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
          (div_pos hγ_pos hη₀).le).trans hy_t₀_lb
      | succ m =>
        have ihm := ih m (Nat.lt_succ_self m)
        have hx_succ : |gdX ℓ η x₀ y₀ (t₀ + (m + 1))| ≤ r_α ^ (m + 1) * |gdX ℓ η x₀ y₀ t₀| := by
          rw [← Nat.add_assoc, gdX_succ]
          have hcon := gf_contraction_step hβ hη₀ hδ₀ hδ₂ (hprop (t₀ + m)).1 hM₀
            (hs_le_M₀ (t₀ + m) (Nat.le_add_right t₀ m)) hε₀ hlin hc_α hc_α_le hc_α_M
            ihm.1 (hy_ub_all (t₀ + m) (Nat.le_add_right t₀ m))
          rw [pow_succ', mul_assoc]
          exact hcon.trans (mul_le_mul_of_nonneg_left ihm.2 hr_α_nn)
        have hS_bd := gf_sum_sq_bound hη₀.le hr_α_nn hr_α_lt1
          (fun j ↦ gdX ℓ η x₀ y₀ (t₀ + j)) (m + 1) (fun j hj ↦ (ih j hj).2)
        have hS_ub : ∑ j ∈ Finset.range (m + 1), η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2 ≤
            (1 / 8 : ℝ) := by
          have h1r : 1 - r_α = c_α * α := by dsimp [r_α]; ring
          have h2 : η * gdX ℓ η x₀ y₀ t₀ ^ 2 / (1 - r_α) ≤ 1 / 8 := by
            rw [h1r, div_le_iff₀ (mul_pos hc_α hα_pos)]
            linarith [hηx_sq_le t₀ le_rfl]
          exact hS_bd.trans h2
        have hy_prod := prod_step_one_sub_ge (hprop t₀).1.le
          (fun j ↦ η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2) (fun j ↦ gdY ℓ η x₀ y₀ (t₀ + j))
          (fun j ↦ by positivity) (fun j ↦ hηx_sq_le1 (t₀ + j) (Nat.le_add_right t₀ j))
          (fun j ↦ by rw [← Nat.add_assoc]; exact hy_step_lb (t₀ + j)) le_rfl (m + 1)
        have hy_sq_m1 : (1 / 2 : ℝ) * (γ / η) ≤ gdY ℓ η x₀ y₀ (t₀ + (m + 1)) ^ 2 := by
          have h78 : (7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀ ≤ gdY ℓ η x₀ y₀ (t₀ + (m + 1)) := by
            calc
              (7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀ = gdY ℓ η x₀ y₀ t₀ * (7 / 8 : ℝ) := by ring
              _ ≤ gdY ℓ η x₀ y₀ t₀ *
                    (1 - ∑ j ∈ Finset.range (m + 1), η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    (by linarith : (7 / 8 : ℝ) ≤
                      1 - ∑ j ∈ Finset.range (m + 1), η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2)
                    (hprop t₀).1.le
              _ ≤ gdY ℓ η x₀ y₀ (t₀ + (m + 1)) := hy_prod
          have hsq : ((7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀) ^ 2 ≤ gdY ℓ η x₀ y₀ (t₀ + (m + 1)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (hprop t₀).1.le) h78 2
          have hnum : (1 / 2 : ℝ) * (γ / η) ≤ ((7 / 8 : ℝ) ^ 2) * ((3 / 4 : ℝ) * (γ / η)) := by
            have hgy : 0 ≤ γ / η := (div_pos hγ_pos hη₀).le
            linarith
          have hsq2 : ((7 / 8 : ℝ) ^ 2) * ((3 / 4 : ℝ) * (γ / η)) ≤
              ((7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀) ^ 2 := by
            calc
              ((7 / 8 : ℝ) ^ 2) * ((3 / 4 : ℝ) * (γ / η))
                ≤ ((7 / 8 : ℝ) ^ 2) * gdY ℓ η x₀ y₀ t₀ ^ 2 :=
                    mul_le_mul_of_nonneg_left hy_t₀_lb (by positivity)
              _ = ((7 / 8 : ℝ) * gdY ℓ η x₀ y₀ t₀) ^ 2 := by ring
          linarith
        exact ⟨hy_sq_m1, hx_succ⟩
  have hy_all_lb : ∀ k : ℕ, γ / η - C₁ * γ - C₂ * (η / α) ≤ gdY ℓ η x₀ y₀ (t₀ + k) ^ 2 := by
    intro k
    have hS_bd := gf_sum_sq_bound hη₀.le hr_α_nn hr_α_lt1
      (fun j ↦ gdX ℓ η x₀ y₀ (t₀ + j)) k (fun j _ ↦ (hind j).2)
    have hS_ub : ∑ j ∈ Finset.range k, η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2 ≤
        (B ^ 2 * η ^ 2) / (c_α * α * γ) := by
      have h1r : 1 - r_α = c_α * α := by dsimp [r_α]; ring
      have hnum : η * gdX ℓ η x₀ y₀ t₀ ^ 2 ≤ B ^ 2 * η ^ 2 / γ := by
        calc
          η * gdX ℓ η x₀ y₀ t₀ ^ 2 ≤ η * (B ^ 2 * (η / γ)) :=
              mul_le_mul_of_nonneg_left (hx_sq_bound t₀ le_rfl) hη₀.le
          _ = B ^ 2 * η ^ 2 / γ := by ring
      have h2 : η * gdX ℓ η x₀ y₀ t₀ ^ 2 / (1 - r_α) ≤ (B ^ 2 * η ^ 2 / γ) / (c_α * α) := by
        rw [h1r]
        exact div_le_div_of_nonneg_right hnum (mul_pos hc_α hα_pos).le
      exact hS_bd.trans (h2.trans_eq (div_div _ _ _ |>.trans (by ring)))
    have hy_prod := prod_step_one_sub_ge (hprop t₀).1.le
      (fun j ↦ η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2) (fun j ↦ gdY ℓ η x₀ y₀ (t₀ + j))
      (fun j ↦ by positivity) (fun j ↦ hηx_sq_le1 (t₀ + j) (Nat.le_add_right t₀ j))
      (fun j ↦ by rw [← Nat.add_assoc]; exact hy_step_lb (t₀ + j)) le_rfl k
    set S := ∑ j ∈ Finset.range k, η * gdX ℓ η x₀ y₀ (t₀ + j) ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hS_le_18 : S ≤ 1 / 8 := by
      have h1 : (B ^ 2 * η ^ 2) / (c_α * α * γ) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact hS_ub.trans h1
    have hy_sq_prod : (1 - 2 * S) * gdY ℓ η x₀ y₀ t₀ ^ 2 ≤ gdY ℓ η x₀ y₀ (t₀ + k) ^ 2 := by
      have h1 : (1 - 2 * S) * gdY ℓ η x₀ y₀ t₀ ^ 2 ≤ (1 - S) ^ 2 * gdY ℓ η x₀ y₀ t₀ ^ 2 := by
        have hsq_ge : 1 - 2 * S ≤ (1 - S) ^ 2 := by nlinarith only [sq_nonneg S]
        exact mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
      have h2 : (gdY ℓ η x₀ y₀ t₀ * (1 - S)) ^ 2 ≤ gdY ℓ η x₀ y₀ (t₀ + k) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (hprop t₀).1.le (by linarith : 0 ≤ 1 - S)) hy_prod 2
      linarith
    have hy_t₀_D : (1 - K₃ * η) * (γ / η) ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 := by
      have hD_le : gdDiff ℓ η x₀ y₀ t₀ ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 := by
        rw [gdDiff_def]; linarith [sq_nonneg (gdX ℓ η x₀ y₀ t₀)]
      linarith [hD₀_eq ▸ hDiff_lb]
    have hprod_lb : (1 - K₃ * η - 2 * S) * (γ / η) ≤ gdY ℓ η x₀ y₀ (t₀ + k) ^ 2 := by
      have h1 : 1 - K₃ * η - 2 * S ≤ (1 - 2 * S) * (1 - K₃ * η) := by
        have hnn : 0 ≤ S * (K₃ * η) := mul_nonneg hS_nn (mul_nonneg hK₃_pos.le hη₀.le)
        linarith
      calc
        (1 - K₃ * η - 2 * S) * (γ / η) ≤ (1 - 2 * S) * (1 - K₃ * η) * (γ / η) :=
            mul_le_mul_of_nonneg_right h1 (div_pos hγ_pos hη₀).le
        _ = (1 - 2 * S) * ((1 - K₃ * η) * (γ / η)) := by ring
        _ ≤ (1 - 2 * S) * gdY ℓ η x₀ y₀ t₀ ^ 2 :=
            mul_le_mul_of_nonneg_left hy_t₀_D (by linarith : 0 ≤ 1 - 2 * S)
        _ ≤ gdY ℓ η x₀ y₀ (t₀ + k) ^ 2 := hy_sq_prod
    have hterm1 : K₃ * η * (γ / η) = C₁ * γ := by
      dsimp [C₁]; field_simp [hη₀.ne']
    have hterm2 : 2 * S * (γ / η) ≤ C₂ * (η / α) := by
      calc
        2 * S * (γ / η) ≤ 2 * ((B ^ 2 * η ^ 2) / (c_α * α * γ)) * (γ / η) := by gcongr
        _ = C₂ * (η / α) := by
            dsimp [C₂]; field_simp [hc_α.ne', hα_pos.ne', hγ_pos.ne', hη₀.ne']
    linarith
  obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend⟩ := gd_converges (ℓ := ℓ) hη₀ hη_lt1 hxy
  have hy_inf_lb : γ / η - C₁ * γ - C₂ * (η / α) ≤ y_inf ^ 2 := by
    have hshift : Tendsto (fun k : ℕ ↦ gdY ℓ η x₀ y₀ (t₀ + k) ^ 2) atTop (𝓝 (y_inf ^ 2)) :=
      (hy_tend.pow 2).comp ((tendsto_add_atTop_nat t₀).congr fun k ↦ Nat.add_comm k t₀)
    exact ge_of_tendsto hshift (Eventually.of_forall hy_all_lb)
  have hy_inf_ub : y_inf ^ 2 ≤ γ / η + C₃ * (η / γ) := by
    have hy_le : y_inf ≤ gdY ℓ η x₀ y₀ t₀ :=
      le_of_tendsto hy_tend ((eventually_ge_atTop t₀).mono fun t ht ↦ hy_anti ht)
    have hy_sq : y_inf ^ 2 ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 := pow_le_pow_left₀ hy_inf_pos.le hy_le 2
    exact hy_sq.trans hy_t₀_ub
  have heig : ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y_inf])
      (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 :=
    maxEigenvalue_hessian_singleNeuronObj_zero_left y_inf
      (IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))
      (deriv_zero_eq_zero (ℓ := ℓ)) (IsSingleNeuronLoss.secondDeriv_zero (ℓ := ℓ))
  exact ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, heig, hy_inf_lb, hy_inf_ub⟩

end ApproximateConservationAndGF

end Papers.arxiv_2212_07469

end
end
