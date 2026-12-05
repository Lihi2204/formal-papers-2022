module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "On the
   Thermodynamics of the q-Particles", arXiv:2209.05884 (v1), https://arxiv.org/abs/2209.05884v1,
   DOI: https://doi.org/10.3390/e24020159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05884.GrandPartition

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Joint and Higher-Order Smoothness of Grand Partition Functions

Formalizes the $C^\infty$ smoothness claims of Section 2 (`main.tex:526-528`) of Fabio Ciolli
and Francesco Fidaleo, *On the Thermodynamics of the $q$-Particles* (`arXiv:2209.05884v1`) under
standard Lean axioms:

1. **Joint $(\beta, \mu)$ smoothness**: $C^\infty$ differentiability (`ContDiffOn ℝ (⊤ : ℕ∞)`) of
   $Z_{-1}(\beta, e^{\beta \mu})$, $Z_1(\beta, e^{\beta \mu})$, $Z_0(\beta, e^{\beta \mu})$,
   and $Z_q(\beta, e^{\beta \mu})$ on their natural open parameter domains, proved locally via a
   compactly supported smooth cutoff and uniform iterated-derivative bounds for
   `contDiff_tsum_of_eventually`.
2. **One-variable $\beta$ and $\mu$ smoothness**: $C^\infty$ smoothness in $\beta$ (at fixed $\mu$
   or fixed fugacity $z \ge 0$) and in $\mu$ (at fixed $\beta > \beta_0$) for $Z_{-1}$, $Z_1$,
   $Z_0$, and $Z_q$.
3. **Higher-order eigenvalue perturbation smoothness**: $C^\infty$ smoothness with respect to a
   single perturbed eigenvalue $x \mapsto Z_q(H_{\varepsilon_0}(x); \beta, z)$ for all $q$,
   including at $\varepsilon_0 \in \sigma(H)$.

## Main declarations

* `contDiffOn_grandPartitionFermi_beta_mu`, `contDiffOn_grandPartitionBose_beta_mu`,
  `contDiffOn_grandPartitionBoltzmann_beta_mu`,
  `contDiffOn_grandPartition_beta_mu_of_nonpos`,
  `contDiffOn_grandPartition_beta_mu_of_pos`: joint $(\beta, \mu)$ smoothness.
* `contDiffOn_grandPartitionFermi_exp_beta`, `contDiff_grandPartitionFermi_exp_mu`,
  `contDiffOn_grandPartitionFermi_beta`, `contDiffOn_grandPartitionBose_exp_beta`,
  `contDiffOn_grandPartitionBose_exp_mu`, `contDiffOn_grandPartitionBose_beta`,
  `contDiffOn_grandPartitionBoltzmann_exp_beta`, `contDiffOn_grandPartitionBoltzmann_exp_mu`,
  `contDiffOn_grandPartitionBoltzmann_beta`, `contDiffOn_grandPartition_exp_beta`,
  `contDiffOn_grandPartition_exp_mu`, `contDiffOn_grandPartition_beta`: 1D smoothness in $\beta$
  and $\mu$.
* `contDiff_grandPartitionFermi_perturbEigenvalue`,
  `contDiffOn_grandPartitionBose_perturbEigenvalue`,
  `contDiffAt_grandPartitionBose_perturbEigenvalue`,
  `contDiffAt_grandPartitionBose_exp_perturbEigenvalue`,
  `contDiff_grandPartitionBoltzmann_perturbEigenvalue`,
  `contDiff_grandPartition_perturbEigenvalue_of_nonpos`,
  `contDiffOn_grandPartition_perturbEigenvalue_of_pos`,
  `contDiffAt_grandPartition_perturbEigenvalue`: $C^\infty$ eigenvalue perturbation smoothness.

## Source correspondence

* Section 2 (`main.tex:526-528`): smooth dependence of the grand partition functions $Z_{\pm 1}$,
  $Z_0$, and $Z_q$ on the parameters $\beta$, $\mu$, and the perturbed eigenvalues of $H$.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped LinearPMap

namespace Papers.arxiv_2209_05884

/-! ### Part 1: Analytic Bounds and Bump Cutoff Helpers -/

section SmoothHelpers

private lemma rpow_mul_exp_neg_le_aux {δ : ℝ} (hδ : 0 < δ) :
    ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → x ^ m * Real.exp (-δ * x) ≤ ((m : ℝ) / δ) ^ m
  | 0, x, hx => by simp only [pow_zero, one_mul, Real.exp_le_one_iff]; nlinarith
  | m + 1, x, hx => by
    let n : ℕ := m + 1
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hpow : (δ / n * x) ^ n ≤ Real.exp (δ * x) := by
      have h1 : (δ / n * x) ^ n ≤ (Real.exp (δ / n * x)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (δ / n * x)]) n
      rwa [← Real.exp_nat_mul, show (n : ℝ) * (δ / n * x) = δ * x by field_simp [hn.ne']] at h1
    have hmul : (δ / n) ^ n * (x ^ n * Real.exp (-δ * x)) ≤ 1 := by
      rw [show (δ / n) ^ n * (x ^ n * Real.exp (-δ * x)) =
        (δ / n * x) ^ n * Real.exp (-δ * x) by rw [mul_pow]; ring]
      exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq <| by
        rw [← Real.exp_add, show δ * x + -δ * x = 0 by ring, Real.exp_zero]
    have hinv : ((n : ℝ) / δ) ^ n * (δ / n) ^ n = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hδ.ne', div_self hn.ne', one_pow]
    have hle := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ ((n : ℝ) / δ) ^ n)
    rwa [← mul_assoc, hinv, one_mul, mul_one] at hle

private lemma one_add_pow_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ n * Real.exp (-δ * x) ≤ Real.exp δ * ((n : ℝ) / δ) ^ n := by
  have h1 : (1 + x) ^ n * Real.exp (-δ * (1 + x)) ≤ ((n : ℝ) / δ) ^ n :=
    rpow_mul_exp_neg_le_aux hδ n (by linarith)
  have heq : Real.exp (-δ * x) = Real.exp δ * Real.exp (-δ * (1 + x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le

private lemma abs_log_one_sub_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u)| ≤ 2 * |u| := by
  have hab := abs_le.mp hu
  have hpos : 0 < 1 - u := by linarith
  rcases le_or_gt 0 u with hu0 | hu0
  · have hle1 : 1 - u ≤ 1 := by linarith
    have hlog_np : Real.log (1 - u) ≤ 0 := Real.log_nonpos hpos.le hle1
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hdiv : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [hpos.ne']
      ring
    rw [hdiv] at hinv
    have hbound : u / (1 - u) ≤ 2 * u := by
      have h12 : (1 / 2 : ℝ) ≤ 1 - u := by linarith
      calc u / (1 - u) ≤ u / (1 / 2) := div_le_div_of_nonneg_left hu0 (by norm_num) h12
        _ = 2 * u := by ring
    rw [abs_of_nonpos hlog_np, abs_of_nonneg hu0]
    linarith
  · have hge1 : 1 ≤ 1 - u := by linarith
    have hlog_nn : 0 ≤ Real.log (1 - u) := Real.log_nonneg hge1
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [abs_of_nonneg hlog_nn, abs_of_neg hu0]
    linarith

private lemma iteratedDeriv_log_one_sub_mul {c : ℝ} (hc : |c| ≤ 1 / 2) :
    ∀ (m : ℕ) {w : ℝ}, w ∈ Set.Ioo (-1 : ℝ) (3 / 2) →
      iteratedDeriv (m + 1) (fun y : ℝ ↦ Real.log (1 - c * y)) w =
        -(m.factorial : ℝ) * c ^ (m + 1) / (1 - c * w) ^ (m + 1)
  | 0, w, hw => by
    have hwy : |w| < 3 / 2 := abs_lt.mpr ⟨by linarith [hw.1], hw.2⟩
    have hcw : |c * w| ≤ 3 / 4 := by
      rw [abs_mul]
      calc |c| * |w| ≤ (1 / 2) * (3 / 2) :=
            mul_le_mul hc hwy.le (abs_nonneg w) (by norm_num)
        _ = 3 / 4 := by norm_num
    have hpos : 0 < 1 - c * w := by linarith [(abs_le.mp hcw).2]
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 - c * y)) (-c / (1 - c * w)) w := by
      have hbase : HasDerivAt (fun y : ℝ ↦ 1 - c * y) (-c) w := by
        simpa using ((hasDerivAt_id' w).const_mul c).const_sub 1
      exact hbase.log hpos.ne'
    rw [iteratedDeriv_one, hd.deriv]
    simp [pow_one]
  | m + 1, w, hw => by
    have hwy : |w| < 3 / 2 := abs_lt.mpr ⟨by linarith [hw.1], hw.2⟩
    have hcw : |c * w| ≤ 3 / 4 := by
      rw [abs_mul]
      calc |c| * |w| ≤ (1 / 2) * (3 / 2) :=
            mul_le_mul hc hwy.le (abs_nonneg w) (by norm_num)
        _ = 3 / 4 := by norm_num
    have hpos : 0 < 1 - c * w := by linarith [(abs_le.mp hcw).2]
    have hev :
        iteratedDeriv (m + 1) (fun y : ℝ ↦ Real.log (1 - c * y)) =ᶠ[𝓝 w]
          fun y : ℝ ↦ -(m.factorial : ℝ) * c ^ (m + 1) * ((1 - c * y) ^ (m + 1))⁻¹ := by
      refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds hw) fun y hy ↦ ?_
      rw [iteratedDeriv_log_one_sub_mul hc m hy, div_eq_mul_inv]
    have hbase : HasDerivAt (fun y : ℝ ↦ 1 - c * y) (-c) w := by
      simpa using ((hasDerivAt_id' w).const_mul c).const_sub 1
    have hpow : HasDerivAt (fun y : ℝ ↦ (1 - c * y) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - c * w) ^ m * (-c)) w :=
      hbase.pow (m + 1)
    have hinv : HasDerivAt
        (fun y : ℝ ↦ -(m.factorial : ℝ) * c ^ (m + 1) * ((1 - c * y) ^ (m + 1))⁻¹)
        (-(m.factorial : ℝ) * c ^ (m + 1) * (-(((m + 1 : ℕ) : ℝ) * (1 - c * w) ^ m * (-c)) /
          ((1 - c * w) ^ (m + 1)) ^ 2)) w :=
      (hpow.inv (pow_ne_zero (m + 1) hpos.ne')).const_mul (-(m.factorial : ℝ) * c ^ (m + 1))
    rw [iteratedDeriv_succ, hev.deriv_eq, hinv.deriv]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hpow2 : ((1 - c * w) ^ (m + 1)) ^ 2 = (1 - c * w) ^ (m + 2) * (1 - c * w) ^ m := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have hne : (1 - c * w) ^ (m + 1) ≠ 0 := pow_ne_zero _ hpos.ne'
    have hne2 : (1 - c * w) ^ (m + 2) ≠ 0 := pow_ne_zero _ hpos.ne'
    field_simp [hne, hne2]
    rw [pow_succ c (m + 1)]
    ring

private lemma norm_iteratedFDerivWithin_log_one_sub_le {c : ℝ} (hc : |c| ≤ 1 / 2)
    {n i : ℕ} (hi : i ≤ n) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ‖iteratedFDerivWithin ℝ i (fun y : ℝ ↦ Real.log (1 - c * y)) (Set.Icc 0 1) w‖ ≤
      max 2 ((n.factorial : ℝ) * 2 ^ n) * |c| := by
  have hcw : |c * w| ≤ 1 / 2 := by
    rw [abs_mul]
    have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
    calc |c| * |w| ≤ (1 / 2) * 1 := mul_le_mul hc hw_abs (abs_nonneg w) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hpos : 0 < 1 - c * w := by linarith [(abs_le.mp hcw).2]
  have hcd : ContDiffAt ℝ i (fun y : ℝ ↦ Real.log (1 - c * y)) w :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).log hpos.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_Icc_zero_one hcd hw,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  cases i with
  | zero =>
    rw [iteratedDeriv_zero]
    have hlog := abs_log_one_sub_le_two_mul hcw
    have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
    calc |Real.log (1 - c * w)| ≤ 2 * |c * w| := hlog
      _ = 2 * (|c| * |w|) := by rw [abs_mul]
      _ ≤ 2 * (|c| * 1) := by gcongr
      _ = 2 * |c| := by ring
      _ ≤ max 2 ((n.factorial : ℝ) * 2 ^ n) * |c| := by
          gcongr
          exact le_max_left _ _
  | succ m =>
    have hw_ioo : w ∈ Set.Ioo (-1 : ℝ) (3 / 2) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [iteratedDeriv_log_one_sub_mul hc m hw_ioo, abs_div, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow, abs_of_pos hpos]
    have hm_le : m ≤ n := Nat.le_of_succ_le hi
    have hfact : (m.factorial : ℝ) ≤ n.factorial := Nat.cast_le.mpr (Nat.factorial_le hm_le)
    have hc1 : |c| ≤ 1 := hc.trans (by norm_num)
    have hpow_c : |c| ^ (m + 1) ≤ |c| := by
      rw [pow_succ]
      calc |c| ^ m * |c| ≤ 1 * |c| :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg c) hc1) (abs_nonneg c)
        _ = |c| := one_mul _
    have h12 : (1 / 2 : ℝ) ≤ 1 - c * w := by linarith [(abs_le.mp hcw).2]
    have hpow_den : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 - c * w) ^ (m + 1) :=
      pow_le_pow_left₀ (by norm_num) h12 _
    have hinv_den : ((1 - c * w) ^ (m + 1))⁻¹ ≤ 2 ^ (m + 1) := by
      calc ((1 - c * w) ^ (m + 1))⁻¹ ≤ ((1 / 2 : ℝ) ^ (m + 1))⁻¹ :=
            inv_anti₀ (by positivity) hpow_den
        _ = 2 ^ (m + 1) := by rw [← inv_pow]; norm_num
    have h2n : (2 : ℝ) ^ (m + 1) ≤ 2 ^ n :=
      pow_le_pow_right₀ (by norm_num) hi
    calc (m.factorial : ℝ) * |c| ^ (m + 1) / (1 - c * w) ^ (m + 1)
        = (m.factorial : ℝ) * |c| ^ (m + 1) * ((1 - c * w) ^ (m + 1))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (n.factorial : ℝ) * |c| * 2 ^ n := by
          gcongr
          · exact hinv_den.trans h2n
      _ = (n.factorial : ℝ) * 2 ^ n * |c| := by ring
      _ ≤ max 2 ((n.factorial : ℝ) * 2 ^ n) * |c| := by
          gcongr
          exact le_max_right _ _

private lemma norm_iteratedFDeriv_le_of_eqOn_compl_closedBall
    {p₀ : ℝ × ℝ} {r : ℝ} {g : ℝ × ℝ → ℝ} {c₀ : ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hconst : ∀ p, p ∉ Metric.closedBall p₀ r → g p = c₀) :
    ∀ {i : ℕ}, 1 ≤ i → ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i g p‖ ≤ B := by
  intro i hi
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ i g p) (Metric.closedBall p₀ r) :=
    (hg.continuous_iteratedFDeriv (by simp)).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall p₀ r).exists_bound_of_continuousOn hcont
  refine ⟨max B 0, le_max_right _ _, fun p ↦ ?_⟩
  by_cases hp : p ∈ Metric.closedBall p₀ r
  · exact (hB p hp).trans (le_max_left _ _)
  · have hopen : IsOpen (Metric.closedBall p₀ r)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hev : g =ᶠ[𝓝 p] fun _ ↦ c₀ :=
      Filter.Eventually.mono (hopen.mem_nhds hp) fun q hq ↦ hconst q hq
    have hi_ne : i ≠ 0 := Nat.pos_iff_ne_zero.mp hi
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi_ne, Pi.zero_apply,
      norm_zero]
    exact le_max_right _ _

private lemma contDiff_bump_cutoff_props (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ τ : ℝ × ℝ → ℝ × ℝ,
      ContDiff ℝ (⊤ : ℕ∞) τ ∧
      (∀ p : ℝ × ℝ,
        p₀.1 - r ≤ (τ p).1 ∧ (τ p).1 ≤ p₀.1 + r ∧
        p₀.2 - r ≤ (τ p).2 ∧ (τ p).2 ≤ p₀.2 + r) ∧
      (∀ p ∈ Metric.ball p₀ (r / 2), τ p = p) ∧
      (∀ n : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ (i : ℕ), 1 ≤ i → i ≤ n → ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (fun q ↦ (τ q).1) p‖ ≤ M ∧
        ‖iteratedFDeriv ℝ i (fun q ↦ (τ q).1 * (τ q).2) p‖ ≤ M) := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let τ : ℝ × ℝ → ℝ × ℝ := fun p ↦ p₀ + (b (p - p₀)) • (p - p₀)
  have hτ_cd : ContDiff ℝ (⊤ : ℕ∞) τ := by
    have hb : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ b (p - p₀)) :=
      b.contDiff.comp (contDiff_id.sub contDiff_const)
    exact contDiff_const.add (hb.smul (contDiff_id.sub contDiff_const))
  have hτ_ball : ∀ p : ℝ × ℝ, τ p ∈ Metric.closedBall p₀ r := fun p ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, show τ p - p₀ = (b (p - p₀)) • (p - p₀) by
      dsimp [τ]; abel]
    rw [norm_smul, Real.norm_of_nonneg b.nonneg]
    by_cases hp : ‖p - p₀‖ < r
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans hp.le
    · have hdist : b.rOut ≤ dist (p - p₀) 0 := by
        simpa [b, dist_zero_right] using le_of_not_gt hp
      rw [b.zero_of_le_dist hdist, zero_mul]
      exact hr.le
  have hτ_box : ∀ p : ℝ × ℝ,
      p₀.1 - r ≤ (τ p).1 ∧ (τ p).1 ≤ p₀.1 + r ∧
      p₀.2 - r ≤ (τ p).2 ∧ (τ p).2 ≤ p₀.2 + r := fun p ↦ by
    have hm : ‖τ p - p₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hτ_ball p
    have h1 : |(τ p).1 - p₀.1| ≤ r := (le_max_left _ _).trans hm
    have h2 : |(τ p).2 - p₀.2| ≤ r := (le_max_right _ _).trans hm
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hτ_id : ∀ p ∈ Metric.ball p₀ (r / 2), τ p = p := fun p hp ↦ by
    have hm : p - p₀ ∈ Metric.closedBall (0 : ℝ × ℝ) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm p p₀]
      exact (Metric.mem_ball.mp hp).le
    dsimp [τ]
    rw [b.one_of_mem_closedBall hm, one_smul, add_sub_cancel]
  have hτ_out : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall p₀ r → τ p = p₀ := fun p hp ↦ by
    have hdist : b.rOut ≤ dist (p - p₀) 0 := by
      rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hp
      simpa [b, dist_zero_right] using hp.le
    dsimp [τ]
    rw [b.zero_of_le_dist hdist, zero_smul, add_zero]
  have hf₁_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ (τ q).1) := contDiff_fst.comp hτ_cd
  have hf₂_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ (τ q).1 * (τ q).2) :=
    (contDiff_fst.comp hτ_cd).mul (contDiff_snd.comp hτ_cd)
  have hbd_all : ∀ n : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ (i : ℕ), 1 ≤ i → i ≤ n → ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun q ↦ (τ q).1) p‖ ≤ M ∧
      ‖iteratedFDeriv ℝ i (fun q ↦ (τ q).1 * (τ q).2) p‖ ≤ M := by
    intro n
    induction n with
    | zero =>
      exact ⟨1, le_rfl, fun i hi1 hi0 _ ↦ absurd (hi1.trans hi0) (by decide)⟩
    | succ n ih =>
      obtain ⟨M₀, hM₀, ih⟩ := ih
      obtain ⟨B₁, _, hB₁⟩ := norm_iteratedFDeriv_le_of_eqOn_compl_closedBall hf₁_cd
        (fun p hp ↦ by rw [hτ_out p hp]) (i := n + 1) (Nat.succ_pos n)
      obtain ⟨B₂, _, hB₂⟩ := norm_iteratedFDeriv_le_of_eqOn_compl_closedBall hf₂_cd
        (fun p hp ↦ by rw [hτ_out p hp]) (i := n + 1) (Nat.succ_pos n)
      refine ⟨max M₀ (max B₁ B₂), hM₀.trans (le_max_left _ _), fun i hi1 hin p ↦ ?_⟩
      rcases eq_or_lt_of_le hin with rfl | hlt
      · exact ⟨(hB₁ p).trans ((le_max_left _ _).trans (le_max_right _ _)),
          (hB₂ p).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
      · have hle : i ≤ n := Nat.lt_succ_iff.mp hlt
        exact ⟨(ih i hi1 hle p).1.trans (le_max_left _ _),
          (ih i hi1 hle p).2.trans (le_max_left _ _)⟩
  exact ⟨τ, hτ_cd, hτ_box, hτ_id, hbd_all⟩

end SmoothHelpers

/-! ### Part 2: Joint `(β, μ)` Smoothness (`main.tex:526-528`) -/

section JointBetaMuSmoothness

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private lemma contDiffOn_grandPartition_beta_mu_pm {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀)
    {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ grandPartition H hH σ p.1 (Real.exp (p.1 * p.2)))
      {p : ℝ × ℝ | β₀ < p.1 ∧ (σ = 1 → p.2 < minSpectrum H)} := by
  classical
  obtain ⟨κ, b_spec, lam, -, hmin, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hsum0 : Summable fun k : κ ↦ Real.exp (-β₀ * lam k) :=
    (isGibbsTraceClass_iff_summable hH b_spec hev hmin hβ₀).mp htc
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  intro p₀ hp₀
  let r : ℝ := if σ = 1 then min ((p₀.1 - β₀) / 2) ((minSpectrum H - p₀.2) / 2)
    else (p₀.1 - β₀) / 2
  have hr : 0 < r := by
    dsimp [r]
    split_ifs with h1
    · exact lt_min (by linarith [hp₀.1]) (by linarith [hp₀.2 h1])
    · linarith [hp₀.1]
  let β₁ : ℝ := p₀.1 - r
  let μ₂ : ℝ := p₀.2 + r
  have hr_le1 : r ≤ (p₀.1 - β₀) / 2 := by
    dsimp [r]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hβ₁_gt : β₀ < β₁ := by dsimp [β₁]; linarith [hp₀.1]
  have hβ₁_pos : 0 < β₁ := hβ₀.trans_lt hβ₁_gt
  have hδ_pos : 0 < β₁ - β₀ := sub_pos.mpr hβ₁_gt
  have hμ₂_lt : σ = 1 → μ₂ < minSpectrum H := fun h1 ↦ by
    have hr_le2 : r ≤ (minSpectrum H - p₀.2) / 2 := by
      dsimp [r]
      rw [ite_eq_left h1]
      exact min_le_right _ _
    dsimp [μ₂]
    linarith [hp₀.2 h1]
  obtain ⟨τ, hτ_cd, hτ_box, hτ_id, hτ_bd⟩ := contDiff_bump_cutoff_props p₀ hr
  let f₁ : ℝ × ℝ → ℝ := fun q ↦ (τ q).1
  let f₂ : ℝ × ℝ → ℝ := fun q ↦ (τ q).1 * (τ q).2
  have hf₁_cd : ContDiff ℝ (⊤ : ℕ∞) f₁ := contDiff_fst.comp hτ_cd
  have hf₂_cd : ContDiff ℝ (⊤ : ℕ∞) f₂ := (contDiff_fst.comp hτ_cd).mul (contDiff_snd.comp hτ_cd)
  have hf₁_ge : ∀ p : ℝ × ℝ, β₁ ≤ f₁ p := fun p ↦ (hτ_box p).1
  have hf₁_pos : ∀ p : ℝ × ℝ, 0 < f₁ p := fun p ↦ hβ₁_pos.trans_le (hf₁_ge p)
  have hτ₂_le : ∀ p : ℝ × ℝ, (τ p).2 ≤ μ₂ := fun p ↦ (hτ_box p).2.2.2
  have harg_pos : ∀ k : κ, ∀ p : ℝ × ℝ, 0 < 1 - σ * Real.exp (-f₁ p * (lam k - (τ p).2)) := by
    intro k p
    rcases hσ with rfl | rfl
    · have := Real.exp_pos (-f₁ p * (lam k - (τ p).2))
      linarith
    · have hlt : (τ p).2 < lam k := (hτ₂_le p).trans_lt ((hμ₂_lt rfl).trans_le (hmin k))
      have hneg : -f₁ p * (lam k - (τ p).2) < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hf₁_pos p)) (sub_pos.mpr hlt)
      have hexp : Real.exp (-f₁ p * (lam k - (τ p).2)) < 1 := Real.exp_lt_one_iff.mpr hneg
      linarith
  let term : κ → ℝ × ℝ → ℝ := fun k p ↦
    -(Real.log (1 - σ * Real.exp (-f₁ p * (lam k - (τ p).2)))) / σ
  have hterm_cd : ∀ k : κ, ContDiff ℝ (⊤ : ℕ∞) (term k) := fun k ↦ by
    have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ 1 - σ * Real.exp (-f₁ p * (lam k - (τ p).2))) :=
      contDiff_const.sub (contDiff_const.mul
        ((hf₁_cd.neg.mul (contDiff_const.sub (contDiff_snd.comp hτ_cd))).exp))
    exact (hexp_cd.log (fun p ↦ (harg_pos k p).ne')).neg.div_const σ
  let α : κ → ℝ := fun k ↦ Real.exp (-β₁ * (lam k - μ₂))
  let e : κ → ℝ × ℝ → ℝ := fun k p ↦ (-lam k) * f₁ p + f₂ p + β₁ * (lam k - μ₂)
  let w : κ → ℝ × ℝ → ℝ := fun k p ↦ Real.exp (e k p)
  have he_cd : ∀ k : κ, ContDiff ℝ (⊤ : ℕ∞) (e k) := fun k ↦
    ((contDiff_const.mul hf₁_cd).add hf₂_cd).add contDiff_const
  have hw_cd : ∀ k : κ, ContDiff ℝ (⊤ : ℕ∞) (w k) := fun k ↦ (he_cd k).exp
  have he_eq : ∀ k p, e k p = -f₁ p * (lam k - (τ p).2) + β₁ * (lam k - μ₂) := fun k p ↦ by
    dsimp [e, f₁, f₂]
    ring
  have hfac : ∀ k p, α k * w k p = Real.exp (-f₁ p * (lam k - (τ p).2)) := fun k p ↦ by
    dsimp [α, w]
    rw [← Real.exp_add, he_eq k p]
    congr 1
    ring
  have he_nonpos : ∀ {k : κ}, μ₂ ≤ lam k → ∀ p : ℝ × ℝ, e k p ≤ 0 := fun {k} hk p ↦ by
    have h1 : 0 ≤ f₁ p - β₁ := sub_nonneg.mpr (hf₁_ge p)
    have h2 : 0 ≤ lam k - (τ p).2 := sub_nonneg.mpr ((hτ₂_le p).trans hk)
    have h3 : 0 ≤ μ₂ - (τ p).2 := sub_nonneg.mpr (hτ₂_le p)
    have hid : e k p = -((f₁ p - β₁) * (lam k - (τ p).2) + β₁ * (μ₂ - (τ p).2)) := by
      rw [he_eq k p]
      ring
    rw [hid]
    nlinarith [hβ₁_pos]
  let B : ℝ := max 0 (max (μ₂ + 1) (μ₂ + Real.log 2 / β₁))
  let v : ℕ → κ → ℝ := fun n k ↦
    let M := (hτ_bd n).choose
    let K := max 2 ((n.factorial : ℝ) * 2 ^ n)
    let A := (n.factorial : ℝ) * K * ((n.factorial : ℝ) * M) ^ n * Real.exp (β₁ * μ₂) *
      Real.exp (β₁ - β₀) * ((n : ℝ) / (β₁ - β₀)) ^ n
    A * Real.exp (-β₀ * lam k)
  have hv_sum : ∀ n : ℕ, (n : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (v n) := fun n _ ↦ hsum0.mul_left _
  have hterm_bd : ∀ n : ℕ, (n : ℕ∞) ≤ (⊤ : ℕ∞) →
      ∀ᶠ k : κ in cofinite, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ n (term k) p‖ ≤ v n k := by
    intro n _
    let M : ℝ := (hτ_bd n).choose
    have hM : 1 ≤ M := (hτ_bd n).choose_spec.1
    have hM_bd := (hτ_bd n).choose_spec.2
    refine (Filter.tendsto_atTop.mp hlim B).mono fun k hk p ↦ ?_
    have hk_nn : 0 ≤ lam k := (le_max_left _ _).trans hk
    have hk_μ : μ₂ ≤ lam k :=
      (by linarith : μ₂ ≤ μ₂ + 1).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
    have hk_log : μ₂ + Real.log 2 / β₁ ≤ lam k :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have hα_half : α k ≤ 1 / 2 := by
      have hexp_le : -β₁ * (lam k - μ₂) ≤ -Real.log 2 := by
        have hmul : Real.log 2 ≤ β₁ * (lam k - μ₂) := by
          have := mul_le_mul_of_nonneg_left (by linarith : Real.log 2 / β₁ ≤ lam k - μ₂)
            hβ₁_pos.le
          rwa [mul_div_cancel₀ _ hβ₁_pos.ne'] at this
        linarith
      calc α k = Real.exp (-β₁ * (lam k - μ₂)) := rfl
        _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hexp_le
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have he_bd : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i (e k) p‖ ≤ (M * (1 + |lam k|)) ^ i := by
      intro i hi1 hin
      have hcd_sum : ContDiffAt ℝ i ((fun q ↦ (-lam k) • f₁ q) + f₂) p :=
        (((hf₁_cd.const_smul (-lam k)).add hf₂_cd).of_le (m := (i : ℕ∞))
          (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have he_split : e k = ((fun q ↦ (-lam k) • f₁ q) + f₂) +
          (fun _ ↦ β₁ * (lam k - μ₂)) := by
        ext q
        simp [e, smul_eq_mul]
      have he_fderiv : iteratedFDeriv ℝ i (e k) p =
          (-lam k) • iteratedFDeriv ℝ i f₁ p + iteratedFDeriv ℝ i f₂ p := by
        rw [he_split, iteratedFDeriv_add_apply hcd_sum contDiffAt_const,
          iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hi1), Pi.zero_apply, add_zero]
        rw [iteratedFDeriv_add_apply
          ((hf₁_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.const_smul (-lam k))
          (hf₂_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
          iteratedFDeriv_const_smul_apply'
            ((hf₁_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
      have hnorm_e : ‖iteratedFDeriv ℝ i (e k) p‖ ≤ M * (1 + |lam k|) := by
        rw [he_fderiv]
        calc ‖(-lam k) • iteratedFDeriv ℝ i f₁ p + iteratedFDeriv ℝ i f₂ p‖
            ≤ ‖(-lam k) • iteratedFDeriv ℝ i f₁ p‖ + ‖iteratedFDeriv ℝ i f₂ p‖ := norm_add_le _ _
          _ = |lam k| * ‖iteratedFDeriv ℝ i f₁ p‖ + ‖iteratedFDeriv ℝ i f₂ p‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_neg]
          _ ≤ |lam k| * M + M := by
              gcongr <;> [exact (hM_bd i hi1 hin p).1; exact (hM_bd i hi1 hin p).2]
          _ = M * (1 + |lam k|) := by ring
      have hge1 : 1 ≤ M * (1 + |lam k|) := by nlinarith [abs_nonneg (lam k)]
      exact hnorm_e.trans (le_self_pow₀ hge1 (Nat.pos_iff_ne_zero.mp hi1))
    have hw_bd : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i (w k) p‖ ≤ ((n.factorial : ℝ) * M * (1 + |lam k|)) ^ i := by
      intro i hi1 hin
      have hcomp_w := norm_iteratedFDeriv_comp_le' (g := Real.exp) (f := e k) (n := i)
        (N := (⊤ : ℕ∞)) (t := Set.Iic 0)
        (by rintro _ ⟨q, rfl⟩; exact Set.mem_Iic.mpr (he_nonpos hk_μ q))
        (uniqueDiffOn_Iic 0) Real.contDiff_exp.contDiffOn (he_cd k) (by simp) p (C := 1)
        (D := M * (1 + |lam k|))
        (fun j _ ↦ by
          rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic 0)
            Real.contDiff_exp.contDiffAt (he_nonpos hk_μ p),
            norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
            Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact he_nonpos hk_μ p)
        (fun j hj1 hji ↦ he_bd j hj1 (hji.trans hin))
      change ‖iteratedFDeriv ℝ i (w k) p‖ ≤ _ at hcomp_w
      have hfact_le : (i.factorial : ℝ) ≤ (n.factorial : ℝ) ^ i := by
        have h1 : (i.factorial : ℝ) ≤ n.factorial := Nat.cast_le.mpr (Nat.factorial_le hin)
        have h2 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
        exact h1.trans (le_self_pow₀ h2 (Nat.pos_iff_ne_zero.mp hi1))
      calc ‖iteratedFDeriv ℝ i (w k) p‖
          ≤ (i.factorial : ℝ) * 1 * (M * (1 + |lam k|)) ^ i := hcomp_w
        _ ≤ (n.factorial : ℝ) ^ i * (M * (1 + |lam k|)) ^ i := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right hfact_le (by positivity)
        _ = ((n.factorial : ℝ) * M * (1 + |lam k|)) ^ i := by
            simp only [mul_pow]; ring
    have hrange_w : Set.range (w k) ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨q, rfl⟩
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (he_nonpos hk_μ q)⟩
    have hc_abs : |σ * α k| ≤ 1 / 2 := by
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos _)]
      exact hα_half
    have hlog_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ Real.log (1 - (σ * α k) * y))
        (Set.Icc 0 1) := fun y hy ↦ by
      have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
      have hmul : |(σ * α k) * y| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |σ * α k| * |y| ≤ (1 / 2) * 1 := mul_le_mul hc_abs hy_abs (abs_nonneg y) (by norm_num)
          _ = 1 / 2 := mul_one _
      have hpos : 0 < 1 - (σ * α k) * y := by linarith [(abs_le.mp hmul).2]
      exact ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).log
        hpos.ne').contDiffWithinAt
    have hcomp_log := norm_iteratedFDeriv_comp_le'
      (g := fun y : ℝ ↦ Real.log (1 - (σ * α k) * y)) (f := w k) (n := n) (N := (⊤ : ℕ∞))
      (t := Set.Icc 0 1) hrange_w uniqueDiffOn_Icc_zero_one hlog_cd (hw_cd k) (by simp) p
      (C := max 2 ((n.factorial : ℝ) * 2 ^ n) * (α k))
      (D := (n.factorial : ℝ) * M * (1 + |lam k|))
      (fun j hj ↦ by
        have hw_mem : w k p ∈ Set.Icc (0 : ℝ) 1 := hrange_w ⟨p, rfl⟩
        have hbd := norm_iteratedFDerivWithin_log_one_sub_le hc_abs hj hw_mem
        rwa [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos _)] at hbd)
      (fun j hj1 hjn ↦ hw_bd j hj1 hjn)
    have hterm_eq : term k = fun q ↦ (-σ⁻¹) • (Real.log (1 - (σ * α k) * w k q)) := by
      ext q
      dsimp [term]
      rw [← hfac k q]
      ring
    have hcd_comp : ContDiffAt ℝ n (fun q ↦ Real.log (1 - (σ * α k) * w k q)) p := by
      have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ Real.log (1 - (σ * α k) * w k q)) := by
        refine (contDiff_const.sub (contDiff_const.mul (hw_cd k))).log fun q ↦ ?_
        rw [mul_assoc, hfac k q]
        exact (harg_pos k q).ne'
      exact (hcomp_cd.of_le (by simp)).contDiffAt
    rw [hterm_eq, iteratedFDeriv_const_smul_apply' hcd_comp, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_inv, hσ_abs, inv_one, one_mul]
    refine hcomp_log.trans ?_
    rw [abs_of_nonneg hk_nn]
    have hpow_exp : (1 + lam k) ^ n * α k ≤
        Real.exp (β₁ * μ₂) * Real.exp (β₁ - β₀) * ((n : ℝ) / (β₁ - β₀)) ^ n *
          Real.exp (-β₀ * lam k) := by
      have hα_eq : α k = Real.exp (β₁ * μ₂) * Real.exp (-(β₁ - β₀) * lam k) *
          Real.exp (-β₀ * lam k) := by
        dsimp [α]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hα_eq]
      have h1 := one_add_pow_mul_exp_neg_le hδ_pos n hk_nn
      calc (1 + lam k) ^ n * (Real.exp (β₁ * μ₂) * Real.exp (-(β₁ - β₀) * lam k) *
            Real.exp (-β₀ * lam k))
          = Real.exp (β₁ * μ₂) * ((1 + lam k) ^ n * Real.exp (-(β₁ - β₀) * lam k)) *
              Real.exp (-β₀ * lam k) := by ring
        _ ≤ Real.exp (β₁ * μ₂) * (Real.exp (β₁ - β₀) * ((n : ℝ) / (β₁ - β₀)) ^ n) *
              Real.exp (-β₀ * lam k) := by gcongr
        _ = Real.exp (β₁ * μ₂) * Real.exp (β₁ - β₀) * ((n : ℝ) / (β₁ - β₀)) ^ n *
              Real.exp (-β₀ * lam k) := by ring
    dsimp only [v]
    rw [mul_pow]
    calc (n.factorial : ℝ) * (max 2 ((n.factorial : ℝ) * 2 ^ n) * α k) *
          (((n.factorial : ℝ) * M) ^ n * (1 + lam k) ^ n)
        = (n.factorial : ℝ) * max 2 ((n.factorial : ℝ) * 2 ^ n) * ((n.factorial : ℝ) * M) ^ n *
            ((1 + lam k) ^ n * α k) := by ring
      _ ≤ (n.factorial : ℝ) * max 2 ((n.factorial : ℝ) * 2 ^ n) * ((n.factorial : ℝ) * M) ^ n *
            (Real.exp (β₁ * μ₂) * Real.exp (β₁ - β₀) * ((n : ℝ) / (β₁ - β₀)) ^ n *
              Real.exp (-β₀ * lam k)) := by gcongr
      _ = _ := by ring
  have htsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ ∑' k : κ, term k p) :=
    contDiff_tsum_of_eventually hterm_cd hv_sum hterm_bd
  have hev_log : (fun p : ℝ × ℝ ↦ ∑' k : κ, term k p) =ᶠ[𝓝 p₀]
      (fun p : ℝ × ℝ ↦ Real.log (grandPartition H hH σ p.1 (Real.exp (p.1 * p.2)))) := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds p₀ (half_pos hr)) fun p hp ↦ ?_
    have hτp : τ p = p := hτ_id p hp
    have hp_valid : ValidQuonRegion (minSpectrum H) σ p.1 (Real.exp (p.1 * p.2)) := by
      have hp1_gt : β₀ < p.1 := by
        have hbox := (hτ_box p).1
        rw [hτp] at hbox
        exact hβ₁_gt.trans_le hbox
      refine ⟨(hβ₀.trans_lt hp1_gt).le, (Real.exp_pos _).le, ?_⟩
      rcases hσ with rfl | rfl
      · exact Or.inl (by norm_num)
      · refine Or.inr ?_
        have hp2_lt : p.2 < minSpectrum H := by
          have := (hτ_box p).2.2.2
          rw [hτp] at this
          exact this.trans_lt (hμ₂_lt rfl)
        rw [mul_one, ← Real.exp_add, Real.exp_lt_one_iff]
        have hp1_pos : 0 < p.1 := hβ₀.trans_lt hp1_gt
        have hneg : p.1 * p.2 + -p.1 * minSpectrum H = p.1 * (p.2 - minSpectrum H) := by ring
        rw [hneg]
        exact mul_neg_of_pos_of_neg hp1_pos (sub_neg.mpr hp2_lt)
    dsimp only
    rw [log_grandPartition_eq_tsum hH b_spec hev hmin hp_valid, ite_eq_right hσ_ne]
    refine tsum_congr fun k ↦ ?_
    dsimp [term, f₁]
    rw [hτp]
    congr 3
    rw [mul_comm (Real.exp (p.1 * p.2)) σ, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hlog_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ Real.log (grandPartition H hH σ p.1 (Real.exp (p.1 * p.2)))) p₀ :=
    htsum_cd.contDiffAt.congr_of_eventuallyEq hev_log.symm
  have hexp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ Real.exp (Real.log (grandPartition H hH σ p.1 (Real.exp (p.1 * p.2)))))
      p₀ :=
    hlog_cd.exp
  have hgp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ grandPartition H hH σ p.1 (Real.exp (p.1 * p.2))) p₀ :=
    hexp_cd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
      (Real.exp_log (grandPartition_pos H hH σ p.1 (Real.exp (p.1 * p.2)))).symm)
  exact hgp_cd.contDiffWithinAt

/-- Joint $(\beta, \mu)$ $C^\infty$ smoothness of the Fermi grand partition function
$Z_{-1}(\beta, e^{\beta \mu})$ on $(\beta_0, \infty) \times \mathbb{R}$ (`main.tex:526-528`). -/
theorem contDiffOn_grandPartitionFermi_beta_mu {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ grandPartitionFermi H hH p.1 (Real.exp (p.1 * p.2)))
      (Set.Ioi β₀ ×ˢ Set.univ) := by
  have h := contDiffOn_grandPartition_beta_mu_pm hH hH_bd hH_cr hβ₀ htc (Or.inl rfl)
  have heq : {p : ℝ × ℝ | β₀ < p.1 ∧ ((-1 : ℝ) = 1 → p.2 < minSpectrum H)} =
      Set.Ioi β₀ ×ˢ Set.univ := by
    ext p
    constructor
    · rintro ⟨h1, _⟩
      exact ⟨h1, trivial⟩
    · rintro ⟨h1, _⟩
      exact ⟨h1, fun hbad ↦ absurd hbad (by norm_num)⟩
  rw [heq] at h
  refine h.congr fun p _ ↦ ?_
  exact (grandPartition_neg_one H hH p.1 (Real.exp (p.1 * p.2))).symm

/-- Joint $(\beta, \mu)$ $C^\infty$ smoothness of the Bose grand partition function
$Z_1(\beta, e^{\beta \mu})$ on $(\beta_0, \infty) \times (-\infty, \min \sigma(H))$
(`main.tex:526-528`). -/
theorem contDiffOn_grandPartitionBose_beta_mu {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ grandPartitionBose H hH p.1 (Real.exp (p.1 * p.2)))
      (Set.Ioi β₀ ×ˢ Set.Iio (minSpectrum H)) := by
  have h := contDiffOn_grandPartition_beta_mu_pm hH hH_bd hH_cr hβ₀ htc (Or.inr rfl)
  have heq : {p : ℝ × ℝ | β₀ < p.1 ∧ ((1 : ℝ) = 1 → p.2 < minSpectrum H)} =
      Set.Ioi β₀ ×ˢ Set.Iio (minSpectrum H) := by
    ext p
    simp [Set.mem_prod]
  rw [heq] at h
  refine h.congr fun p _ ↦ ?_
  exact (grandPartition_one H hH p.1 (Real.exp (p.1 * p.2))).symm

/-- Joint $(\beta, \mu)$ $C^\infty$ smoothness of the Boltzmann grand partition function
$Z_0(\beta, e^{\beta \mu})$ on $(\beta_0, \infty) \times \mathbb{R}$ (`main.tex:526-528`). -/
theorem contDiffOn_grandPartitionBoltzmann_beta_mu {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ grandPartitionBoltzmann H hH p.1 (Real.exp (p.1 * p.2)))
      (Set.Ioi β₀ ×ˢ Set.univ) := by
  have hζ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ partitionFunc H hH p.1)
      (Set.Ioi β₀ ×ˢ Set.univ) :=
    (contDiffOn_partitionFunc_beta hH hH_bd hH_cr hβ₀ htc).comp contDiffOn_fst fun _ hp ↦ hp.1
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.exp (p.1 * p.2))
      (Set.Ioi β₀ ×ˢ Set.univ) :=
    (contDiff_fst.mul contDiff_snd).exp.contDiffOn
  refine (hexp.mul hζ).exp.congr fun p _ ↦ ?_
  exact (grandPartitionBoltzmann_def H hH p.1 (Real.exp (p.1 * p.2))).symm

/-- Joint $(\beta, \mu)$ $C^\infty$ smoothness of the quon grand partition function
$Z_q(\beta, e^{\beta \mu})$ for $q \le 0$ on $(\beta_0, \infty) \times \mathbb{R}$
(`main.tex:526-528`). -/
theorem contDiffOn_grandPartition_beta_mu_of_nonpos {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {q β₀ : ℝ} (hq : q ≤ 0) (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ grandPartition H hH q p.1 (Real.exp (p.1 * p.2)))
      (Set.Ioi β₀ ×ˢ Set.univ) := by
  rcases eq_or_lt_of_le hq with rfl | hqn
  · refine (contDiffOn_grandPartitionBoltzmann_beta_mu hH hH_bd hH_cr hβ₀ htc).congr
      fun p _ ↦ ?_
    exact grandPartition_zero H hH p.1 (Real.exp (p.1 * p.2))
  · let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + Real.log (-q) / p.1)
    have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Ioi β₀ ×ˢ Set.univ) :=
      contDiffOn_fst.prodMk (contDiffOn_snd.add
        (contDiffOn_const.div contDiffOn_fst fun p hp ↦ (hβ₀.trans_lt hp.1).ne'))
    have hφ_maps : Set.MapsTo φ (Set.Ioi β₀ ×ˢ Set.univ) (Set.Ioi β₀ ×ˢ Set.univ) :=
      fun p hp ↦ ⟨hp.1, trivial⟩
    have hcomp :=
      (contDiffOn_grandPartitionFermi_beta_mu hH hH_bd hH_cr hβ₀ htc).comp hφ_cd hφ_maps
    have hrpow := hcomp.rpow_const_of_ne (p := (-q)⁻¹) fun p _ ↦ by
      dsimp only [Function.comp_def]
      rw [grandPartitionFermi_def]
      exact (Real.exp_pos _).ne'
    refine hrpow.congr fun p hp ↦ ?_
    have hp1_pos : 0 < p.1 := hβ₀.trans_lt hp.1
    have hnq_pos : 0 < -q := neg_pos.mpr hqn
    have hexp_eq : Real.exp ((φ p).1 * (φ p).2) = Real.exp (p.1 * p.2) * (-q) := by
      dsimp [φ]
      rw [mul_add, mul_div_cancel₀ _ hp1_pos.ne', Real.exp_add, Real.exp_log hnq_pos]
    dsimp only [Function.comp_def]
    rw [hexp_eq, ← grandPartition_eq_fermi_rescale H hH hqn]

/-- Joint $(\beta, \mu)$ $C^\infty$ smoothness of the quon grand partition function
$Z_q(\beta, e^{\beta \mu})$ for $q > 0$ on
$\{(\beta, \mu) \mid \beta_0 < \beta \wedge \beta (\mu - \min \sigma(H)) + \ln q < 0\}$
(`main.tex:526-528`). -/
theorem contDiffOn_grandPartition_beta_mu_of_pos {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {q β₀ : ℝ} (hq : 0 < q) (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ grandPartition H hH q p.1 (Real.exp (p.1 * p.2)))
      {p : ℝ × ℝ | β₀ < p.1 ∧ p.1 * (p.2 - minSpectrum H) + Real.log q < 0} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | β₀ < p.1 ∧ p.1 * (p.2 - minSpectrum H) + Real.log q < 0}
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + Real.log q / p.1)
  have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ S :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add
      (contDiffOn_const.div contDiffOn_fst fun p hp ↦ (hβ₀.trans_lt hp.1).ne'))
  have hφ_maps : Set.MapsTo φ S (Set.Ioi β₀ ×ˢ Set.Iio (minSpectrum H)) := by
    intro p hp
    have hp1_pos : 0 < p.1 := hβ₀.trans_lt hp.1
    refine ⟨hp.1, ?_⟩
    have hmul : p.1 * ((p.2 + Real.log q / p.1) - minSpectrum H) < 0 := by
      have heq : p.1 * ((p.2 + Real.log q / p.1) - minSpectrum H) =
          p.1 * (p.2 - minSpectrum H) + Real.log q := by
        field_simp [hp1_pos.ne']
        ring
      rw [heq]
      exact hp.2
    have hneg : (p.2 + Real.log q / p.1) - minSpectrum H < 0 := by nlinarith
    exact sub_neg.mp hneg
  have hcomp :=
    (contDiffOn_grandPartitionBose_beta_mu hH hH_bd hH_cr hβ₀ htc).comp hφ_cd hφ_maps
  have hrpow := hcomp.rpow_const_of_ne (p := q⁻¹) fun p _ ↦ by
    dsimp only [Function.comp_def]
    rw [grandPartitionBose_def]
    exact (Real.exp_pos _).ne'
  refine hrpow.congr fun p hp ↦ ?_
  have hp1_pos : 0 < p.1 := hβ₀.trans_lt hp.1
  have hexp_eq : Real.exp ((φ p).1 * (φ p).2) = Real.exp (p.1 * p.2) * q := by
    dsimp [φ]
    rw [mul_add, mul_div_cancel₀ _ hp1_pos.ne', Real.exp_add, Real.exp_log hq]
  dsimp only [Function.comp_def]
  rw [hexp_eq, ← grandPartition_eq_bose_rescale H hH hq]

end JointBetaMuSmoothness

/-! ### Part 3: One-Dimensional Smoothness in `β` and `μ` (`main.tex:528`) -/

section OneVariableSmoothness

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private lemma grandPartition_z_zero {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    (q : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    grandPartition H hH q β 0 = 1 := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [grandPartition_zero, grandPartitionBoltzmann_def, zero_mul, Real.exp_zero]
  · obtain ⟨κ, b, lam, -, hmin, -, hev⟩ :=
      exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
    have hv : ValidQuonRegion (minSpectrum H) q β 0 :=
      ⟨hβ, le_rfl, Or.inr (by norm_num)⟩
    have hlog := log_grandPartition_eq_tsum hH b hev hmin hv
    rw [ite_eq_right hq] at hlog
    have hlog0 : Real.log (grandPartition H hH q β 0) = 0 := by
      rw [hlog]
      simp
    rw [← Real.exp_log (grandPartition_pos H hH q β 0), hlog0, Real.exp_zero]

/-- $C^\infty$ smoothness of $\beta \mapsto Z_{-1}(\beta, e^{\beta \mu})$ on $(\beta_0, \infty)$
(`main.tex:528`). -/
theorem contDiffOn_grandPartitionFermi_exp_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) (μ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun β : ℝ ↦ grandPartitionFermi H hH β (Real.exp (β * μ))) (Set.Ioi β₀) :=
  (contDiffOn_grandPartitionFermi_beta_mu hH hH_bd hH_cr hβ₀ htc).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun _ hβ ↦ ⟨hβ, trivial⟩

/-- $C^\infty$ smoothness of $\mu \mapsto Z_{-1}(\beta, e^{\beta \mu})$ on $\mathbb{R}$ for
$\beta > \beta_0$ (`main.tex:528`). -/
theorem contDiff_grandPartitionFermi_exp_mu {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ β : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : β₀ < β) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiff ℝ (⊤ : ℕ∞) (fun μ : ℝ ↦ grandPartitionFermi H hH β (Real.exp (β * μ))) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_grandPartitionFermi_beta_mu hH hH_bd hH_cr hβ₀ htc).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hβ, trivial⟩

/-- $C^\infty$ smoothness of $\beta \mapsto Z_{-1}(\beta, z)$ on $(\beta_0, \infty)$ for all
$z \ge 0$ (`main.tex:528`). -/
theorem contDiffOn_grandPartitionFermi_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ z : ℝ} (hβ₀ : 0 ≤ β₀) (hz : 0 ≤ z) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun β : ℝ ↦ grandPartitionFermi H hH β z) (Set.Ioi β₀) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · refine (contDiffOn_const (c := (1 : ℝ))).congr fun β hβ ↦ ?_
    rw [← grandPartition_neg_one]
    exact grandPartition_z_zero hH hH_bd hH_cr (-1) (hβ₀.trans_lt hβ).le
  · let φ : ℝ → ℝ × ℝ := fun β ↦ (β, Real.log z / β)
    have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Ioi β₀) :=
      contDiffOn_id.prodMk (contDiffOn_const.div contDiffOn_id fun β hβ ↦ (hβ₀.trans_lt hβ).ne')
    have hcomp := (contDiffOn_grandPartitionFermi_beta_mu hH hH_bd hH_cr hβ₀ htc).comp hφ_cd
      fun _ hβ ↦ ⟨hβ, trivial⟩
    refine hcomp.congr fun β hβ ↦ ?_
    have hβ_pos : 0 < β := hβ₀.trans_lt hβ
    dsimp only [Function.comp_def, φ]
    rw [mul_div_cancel₀ _ hβ_pos.ne', Real.exp_log hz_pos]

/-- $C^\infty$ smoothness of $\beta \mapsto Z_1(\beta, e^{\beta \mu})$ on $(\beta_0, \infty)$
for $\mu < \min \sigma(H)$ (`main.tex:528`). -/
theorem contDiffOn_grandPartitionBose_exp_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀)
    {μ : ℝ} (hμ : μ < minSpectrum H) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun β : ℝ ↦ grandPartitionBose H hH β (Real.exp (β * μ))) (Set.Ioi β₀) :=
  (contDiffOn_grandPartitionBose_beta_mu hH hH_bd hH_cr hβ₀ htc).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun _ hβ ↦ ⟨hβ, hμ⟩

/-- $C^\infty$ smoothness of $\mu \mapsto Z_1(\beta, e^{\beta \mu})$ on $(-\infty, \min \sigma(H))$
for $\beta > \beta_0$ (`main.tex:528`). -/
theorem contDiffOn_grandPartitionBose_exp_mu {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ β : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : β₀ < β) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun μ : ℝ ↦ grandPartitionBose H hH β (Real.exp (β * μ)))
      (Set.Iio (minSpectrum H)) :=
  (contDiffOn_grandPartitionBose_beta_mu hH hH_bd hH_cr hβ₀ htc).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hμ ↦ ⟨hβ, hμ⟩

/-- $C^\infty$ smoothness of $\beta \mapsto Z_1(\beta, z)$ on
$\{\beta > \beta_0 \mid z e^{-\beta \min \sigma(H)} < 1\}$ for all $z \ge 0$
(`main.tex:528`). -/
theorem contDiffOn_grandPartitionBose_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ z : ℝ} (hβ₀ : 0 ≤ β₀) (hz : 0 ≤ z) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun β : ℝ ↦ grandPartitionBose H hH β z)
      {β : ℝ | β₀ < β ∧ z * Real.exp (-β * minSpectrum H) < 1} := by
  let S : Set ℝ := {β : ℝ | β₀ < β ∧ z * Real.exp (-β * minSpectrum H) < 1}
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · refine (contDiffOn_const (c := (1 : ℝ))).congr fun β hβ ↦ ?_
    rw [← grandPartition_one]
    exact grandPartition_z_zero hH hH_bd hH_cr 1 (hβ₀.trans_lt hβ.1).le
  · let φ : ℝ → ℝ × ℝ := fun β ↦ (β, Real.log z / β)
    have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ S :=
      contDiffOn_id.prodMk (contDiffOn_const.div contDiffOn_id fun β hβ ↦ (hβ₀.trans_lt hβ.1).ne')
    have hφ_maps : Set.MapsTo φ S (Set.Ioi β₀ ×ˢ Set.Iio (minSpectrum H)) := by
      intro β hβ
      have hβ_pos : 0 < β := hβ₀.trans_lt hβ.1
      refine ⟨hβ.1, ?_⟩
      have hlog_neg : Real.log (z * Real.exp (-β * minSpectrum H)) < 0 :=
        Real.log_neg (mul_pos hz_pos (Real.exp_pos _)) hβ.2
      rw [Real.log_mul hz_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_neg
      exact (div_lt_iff₀ hβ_pos).mpr (by linarith)
    have hcomp :=
      (contDiffOn_grandPartitionBose_beta_mu hH hH_bd hH_cr hβ₀ htc).comp hφ_cd hφ_maps
    refine hcomp.congr fun β hβ ↦ ?_
    have hβ_pos : 0 < β := hβ₀.trans_lt hβ.1
    dsimp only [Function.comp_def, φ]
    rw [mul_div_cancel₀ _ hβ_pos.ne', Real.exp_log hz_pos]

/-- $C^\infty$ smoothness of $\beta \mapsto Z_0(\beta, e^{\beta \mu})$ on $(\beta_0, \infty)$
(`main.tex:528`). -/
theorem contDiffOn_grandPartitionBoltzmann_exp_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) (μ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun β : ℝ ↦ grandPartitionBoltzmann H hH β (Real.exp (β * μ))) (Set.Ioi β₀) :=
  (contDiffOn_grandPartitionBoltzmann_beta_mu hH hH_bd hH_cr hβ₀ htc).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun _ hβ ↦ ⟨hβ, trivial⟩

/-- Global $C^\infty$ smoothness of $\mu \mapsto Z_0(\beta, e^{\beta \mu})$ (`main.tex:528`). -/
theorem contDiff_grandPartitionBoltzmann_exp_mu (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun μ : ℝ ↦ grandPartitionBoltzmann H hH β (Real.exp (β * μ))) := by
  rw [show (fun μ : ℝ ↦ grandPartitionBoltzmann H hH β (Real.exp (β * μ))) =
      fun μ : ℝ ↦ Real.exp (Real.exp (β * μ) * partitionFunc H hH β) from
    funext fun μ ↦ grandPartitionBoltzmann_def H hH β (Real.exp (β * μ))]
  exact (((contDiff_const.mul contDiff_id).exp).mul contDiff_const).exp

/-- $C^\infty$ smoothness of $\mu \mapsto Z_0(\beta, e^{\beta \mu})$ on $\mathbb{R}$
(`main.tex:528`). -/
theorem contDiffOn_grandPartitionBoltzmann_exp_mu (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (β : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun μ : ℝ ↦ grandPartitionBoltzmann H hH β (Real.exp (β * μ))) Set.univ :=
  (contDiff_grandPartitionBoltzmann_exp_mu H hH β).contDiffOn

/-- $C^\infty$ smoothness of $\beta \mapsto Z_0(\beta, z)$ on $(\beta_0, \infty)$ (`main.tex:528`).
-/
theorem contDiffOn_grandPartitionBoltzmann_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) (z : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun β : ℝ ↦ grandPartitionBoltzmann H hH β z) (Set.Ioi β₀) := by
  have hζ := contDiffOn_partitionFunc_beta hH hH_bd hH_cr hβ₀ htc
  refine ((contDiffOn_const (c := z)).mul hζ).exp.congr fun β _ ↦ ?_
  exact (grandPartitionBoltzmann_def H hH β z).symm

/-- Unified $C^\infty$ smoothness of $\beta \mapsto Z_q(\beta, e^{\beta \mu})$ on its natural
$\beta$-domain for all $q \in \mathbb{R}$ (`main.tex:528`). -/
theorem contDiffOn_grandPartition_exp_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    (q : ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) (μ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun β : ℝ ↦ grandPartition H hH q β (Real.exp (β * μ)))
      (if 0 < q then {β : ℝ | β₀ < β ∧ β * (μ - minSpectrum H) + Real.log q < 0}
        else Set.Ioi β₀) := by
  split_ifs with hqp
  · exact (contDiffOn_grandPartition_beta_mu_of_pos hH hH_bd hH_cr hqp hβ₀ htc).comp
      (contDiffOn_id.prodMk contDiffOn_const) fun _ hβ ↦ hβ
  · exact (contDiffOn_grandPartition_beta_mu_of_nonpos hH hH_bd hH_cr (not_lt.mp hqp) hβ₀
      htc).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hβ ↦ ⟨hβ, trivial⟩

/-- Unified $C^\infty$ smoothness of $\mu \mapsto Z_q(\beta, e^{\beta \mu})$ on its natural
$\mu$-domain for $\beta > \beta_0$ and all $q \in \mathbb{R}$ (`main.tex:528`). -/
theorem contDiffOn_grandPartition_exp_mu {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    (q : ℝ) {β₀ β : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : β₀ < β) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun μ : ℝ ↦ grandPartition H hH q β (Real.exp (β * μ)))
      (if 0 < q then Set.Iio (minSpectrum H - Real.log q / β) else Set.univ) := by
  split_ifs with hqp
  · have hβ_pos : 0 < β := hβ₀.trans_lt hβ
    refine (contDiffOn_grandPartition_beta_mu_of_pos hH hH_bd hH_cr hqp hβ₀ htc).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun μ hμ ↦ ⟨hβ, ?_⟩
    have hlt : μ - minSpectrum H < -(Real.log q / β) := by
      have : μ < minSpectrum H - Real.log q / β := hμ
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt hβ_pos
    rw [mul_neg, mul_div_cancel₀ _ hβ_pos.ne'] at hmul
    dsimp only [id]
    linarith
  · exact (contDiffOn_grandPartition_beta_mu_of_nonpos hH hH_bd hH_cr (not_lt.mp hqp) hβ₀
      htc).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hβ, trivial⟩

/-- Unified $C^\infty$ smoothness of $\beta \mapsto Z_q(\beta, z)$ on its natural $\beta$-domain
for all $q \in \mathbb{R}$ and $z \ge 0$ (`main.tex:528`). -/
theorem contDiffOn_grandPartition_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    (q : ℝ) {β₀ z : ℝ} (hβ₀ : 0 ≤ β₀) (hz : 0 ≤ z) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun β : ℝ ↦ grandPartition H hH q β z)
      (if 0 < q then {β : ℝ | β₀ < β ∧ z * q * Real.exp (-β * minSpectrum H) < 1}
        else Set.Ioi β₀) := by
  split_ifs with hqp
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · refine (contDiffOn_const (c := (1 : ℝ))).congr fun β hβ ↦ ?_
      exact grandPartition_z_zero hH hH_bd hH_cr q (hβ₀.trans_lt hβ.1).le
    · let S : Set ℝ := {β : ℝ | β₀ < β ∧ z * q * Real.exp (-β * minSpectrum H) < 1}
      let φ : ℝ → ℝ × ℝ := fun β ↦ (β, Real.log z / β)
      have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ S :=
        contDiffOn_id.prodMk (contDiffOn_const.div contDiffOn_id fun β hβ ↦
          (hβ₀.trans_lt hβ.1).ne')
      have hφ_maps : Set.MapsTo φ S
          {p : ℝ × ℝ | β₀ < p.1 ∧ p.1 * (p.2 - minSpectrum H) + Real.log q < 0} := by
        intro β hβ
        have hβ_pos : 0 < β := hβ₀.trans_lt hβ.1
        refine ⟨hβ.1, ?_⟩
        have hlog_neg : Real.log (z * q * Real.exp (-β * minSpectrum H)) < 0 :=
          Real.log_neg (mul_pos (mul_pos hz_pos hqp) (Real.exp_pos _)) hβ.2
        rw [Real.log_mul (mul_pos hz_pos hqp).ne' (Real.exp_pos _).ne',
          Real.log_mul hz_pos.ne' hqp.ne', Real.log_exp] at hlog_neg
        have heq : β * (Real.log z / β - minSpectrum H) + Real.log q =
            Real.log z + Real.log q + -β * minSpectrum H := by
          field_simp [hβ_pos.ne']
          ring
        dsimp only [φ]
        rwa [heq]
      have hcomp := (contDiffOn_grandPartition_beta_mu_of_pos hH hH_bd hH_cr hqp hβ₀ htc).comp
        hφ_cd hφ_maps
      refine hcomp.congr fun β hβ ↦ ?_
      have hβ_pos : 0 < β := hβ₀.trans_lt hβ.1
      dsimp only [Function.comp_def, φ]
      rw [mul_div_cancel₀ _ hβ_pos.ne', Real.exp_log hz_pos]
  · have hqn : q ≤ 0 := not_lt.mp hqp
    rcases eq_or_lt_of_le hz with rfl | hz_pos
    · refine (contDiffOn_const (c := (1 : ℝ))).congr fun β hβ ↦ ?_
      exact grandPartition_z_zero hH hH_bd hH_cr q (hβ₀.trans_lt hβ).le
    · let φ : ℝ → ℝ × ℝ := fun β ↦ (β, Real.log z / β)
      have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Ioi β₀) :=
        contDiffOn_id.prodMk (contDiffOn_const.div contDiffOn_id fun β hβ ↦
          (hβ₀.trans_lt hβ).ne')
      have hcomp := (contDiffOn_grandPartition_beta_mu_of_nonpos hH hH_bd hH_cr hqn hβ₀ htc).comp
        hφ_cd fun _ hβ ↦ ⟨hβ, trivial⟩
      refine hcomp.congr fun β hβ ↦ ?_
      have hβ_pos : 0 < β := hβ₀.trans_lt hβ
      dsimp only [Function.comp_def, φ]
      rw [mul_div_cancel₀ _ hβ_pos.ne', Real.exp_log hz_pos]

end OneVariableSmoothness

/-! ### Part 4: Higher-Order (`C^∞`) Eigenvalue Perturbation Smoothness (`main.tex:528`) -/

section PerturbEigenvalueSmoothness

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private lemma neg_log_one_sub_div_nonneg_aux {m q β z r : ℝ} (hq : q ≠ 0)
    (hv : ValidQuonRegion m q β z) (hm : m ≤ r) :
    0 ≤ -(Real.log (1 - z * q * Real.exp (-β * r))) / q := by
  have hexp_le : Real.exp (-β * r) ≤ Real.exp (-β * m) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hv.1)
  rcases lt_or_gt_of_ne hq with hqn | hqp
  · have h1 : 1 ≤ 1 - z * q * Real.exp (-β * r) := by
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv.2.1 hqn.le)
        (Real.exp_pos (-β * r)).le
      linarith
    rw [neg_div, neg_nonneg]
    exact div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg h1) hqn.le
  · have hr : z * q * Real.exp (-β * m) < 1 := hv.2.2.resolve_left (not_le_of_gt hqp)
    have hmul : z * q * Real.exp (-β * r) ≤ z * q * Real.exp (-β * m) :=
      mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hv.2.1 hqp.le)
    have hpos : 0 < 1 - z * q * Real.exp (-β * r) := by linarith
    have hle1 : 1 - z * q * Real.exp (-β * r) ≤ 1 := by
      have := mul_nonneg (mul_nonneg hv.2.1 hqp.le) (Real.exp_pos (-β * r)).le
      linarith
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)) hqp.le

private lemma min_le_minSpectrum_perturbEigenvalue_aux {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (x : ℝ) :
    min (minSpectrum H) x ≤ minSpectrum (perturbEigenvalue H hH ε₀ x) := by
  obtain ⟨κ, b, lam, -, hlam_ge, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hQ_sa := isSelfAdjoint_perturbEigenvalue hH ε₀ x
  have hQ_ev := perturbEigenvalue_eigenbasis hH b hev ε₀ x
  let lam' : κ → ℝ := fun k ↦ if lam k = ε₀ then x else lam k
  have hlim' : Tendsto lam' cofinite atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    refine (Filter.tendsto_atTop.mp hlim (max R (|ε₀| + 1))).mono fun k hk ↦ ?_
    have hne : lam k ≠ ε₀ := by
      have h1 : |ε₀| + 1 ≤ lam k := (le_max_right R _).trans hk
      linarith [le_abs_self ε₀]
    dsimp [lam']
    rw [ite_eq_right hne]
    exact (le_max_left R _).trans hk
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  have hspec' := (spectrum_eq_ofReal_range_eigenvalues hQ_sa b hlim' hQ_ev).2
  rw [hspec] at hε₀
  obtain ⟨k₀, hk₀⟩ := hε₀
  have hx_mem : x ∈ realSpectrum (perturbEigenvalue H hH ε₀ x) := by
    rw [hspec']
    refine ⟨k₀, ?_⟩
    dsimp [lam']
    rw [ite_eq_left hk₀]
  rw [minSpectrum_def]
  refine le_csInf ⟨x, hx_mem⟩ fun r hr ↦ ?_
  rw [hspec'] at hr
  obtain ⟨k, rfl⟩ := hr
  dsimp [lam']
  split_ifs
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (hlam_ge k)

private lemma grandPartition_perturbEigenvalue_eq_exp_of_ne_zero {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ q β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hq : q ≠ 0) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    ∃ C : ℝ, ∀ x ∈ if q < 0 then Set.univ else {x : ℝ | z * q * Real.exp (-β * x) < 1},
      grandPartition (perturbEigenvalue H hH ε₀ x) (isSelfAdjoint_perturbEigenvalue hH ε₀ x)
        q β z =
      Real.exp ((multiplicity H hH ε₀ : ℝ) *
        (-(Real.log (1 - z * q * Real.exp (-β * x))) / q) + C) := by
  classical
  obtain ⟨κ, b, lam, -, hlam_ge, hlim, hev⟩ :=
    exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  set s : Finset κ := (finite_eigenbasis_le hlim ε₀).toFinset.filter (fun k ↦ lam k = ε₀)
  have hmult : multiplicity H hH ε₀ = s.card :=
    (spectralProj_eq_sum_rankOne hH b hlim hev ε₀).2
  have hs_iff : ∀ k : κ, k ∈ s ↔ lam k = ε₀ := fun k ↦ by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  have hsum_full : Summable fun k : κ ↦ -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q := by
    refine (ContinuousLinearMap.summable_re_inner_of_mem_traceClass
      (neg_inv_smul_logOneSubOp_mem_traceClass H hH hq hv htc) b).congr fun k ↦ ?_
    rw [smul_apply, logOneSubOp_eigenbasis hH b hev hlam_ge hv k, smul_smul, inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 k, RCLike.re_to_complex, ← Complex.ofReal_mul]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
    ring
  let f_rem : κ → ℝ := fun k ↦
    if lam k = ε₀ then 0 else -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q
  have hterm_nn : ∀ k : κ, 0 ≤ -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q := fun k ↦
    neg_log_one_sub_div_nonneg_aux hq hv (hlam_ge k)
  have hsum_rem : Summable f_rem :=
    Summable.of_nonneg_of_le
      (fun k ↦ by dsimp [f_rem]; split_ifs <;> [exact le_rfl; exact hterm_nn k])
      (fun k ↦ by dsimp [f_rem]; split_ifs <;> [exact hterm_nn k; exact le_rfl]) hsum_full
  refine ⟨∑' k : κ, f_rem k, fun x hx ↦ ?_⟩
  let Q := perturbEigenvalue H hH ε₀ x
  have hQ_sa := isSelfAdjoint_perturbEigenvalue hH ε₀ x
  have hQ_bd := isSpectralBddBelow_perturbEigenvalue hH hH_bd hH_cr ε₀ x
  have hQ_ev := perturbEigenvalue_eigenbasis hH b hev ε₀ x
  let lam' : κ → ℝ := fun k ↦ if lam k = ε₀ then x else lam k
  have hQ_min : ∀ k : κ, minSpectrum Q ≤ lam' k := fun k ↦
    minSpectrum_le_of_mem_realSpectrum_of_bddBelow hQ_bd
      (mem_realSpectrum_iff.mpr (eigenvalue_mem_spectrum (b.orthonormal.ne_zero k) (hQ_ev k)))
  have hQ_valid : ValidQuonRegion (minSpectrum Q) q β z := by
    refine ⟨hβ, hz, ?_⟩
    rcases lt_or_gt_of_ne hq with hqn | hqp
    · exact Or.inl hqn.le
    · refine Or.inr ?_
      have hmin_le := min_le_minSpectrum_perturbEigenvalue_aux hH hH_bd hH_cr hε₀ x
      have hle_exp : Real.exp (-β * minSpectrum Q) ≤ Real.exp (-β * min (minSpectrum H) x) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left hmin_le (neg_nonpos.mpr hβ)
      have hlt_min : z * q * Real.exp (-β * min (minSpectrum H) x) < 1 := by
        rcases min_cases (minSpectrum H) x with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]
          exact hv.2.2.resolve_left (not_le_of_gt hqp)
        · rw [hm]
          rw [ite_eq_right (not_lt.mpr hqp.le)] at hx
          exact hx
      exact (mul_le_mul_of_nonneg_left hle_exp (mul_nonneg hz hqp.le)).trans_lt hlt_min
  have hlog := log_grandPartition_eq_tsum hQ_sa b hQ_ev hQ_min hQ_valid
  rw [ite_eq_right hq] at hlog
  let f_s : κ → ℝ := fun k ↦
    if lam k = ε₀ then -(Real.log (1 - z * q * Real.exp (-β * x))) / q else 0
  have hsum_s : Summable f_s :=
    summable_of_ne_finset_zero (s := s) fun k hk ↦ by
      dsimp [f_s]
      exact ite_eq_right ((not_iff_not.mpr (hs_iff k)).mp hk)
  have htsum_eq :
      (∑' k : κ, -(Real.log (1 - z * q * Real.exp (-β * lam' k))) / q) =
        (∑' k : κ, f_s k) + ∑' k : κ, f_rem k := by
    rw [← hsum_s.tsum_add hsum_rem]
    refine tsum_congr fun k ↦ ?_
    dsimp [lam', f_s, f_rem]
    split_ifs <;> ring
  have htsum_s :
      (∑' k : κ, f_s k) =
        (multiplicity H hH ε₀ : ℝ) * (-(Real.log (1 - z * q * Real.exp (-β * x))) / q) := by
    rw [tsum_eq_sum (s := s)]
    · rw [Finset.sum_congr rfl fun k hk ↦ ?_, Finset.sum_const, nsmul_eq_mul, hmult]
      dsimp [f_s]
      exact ite_eq_left ((hs_iff k).mp hk)
    · intro k hk
      dsimp [f_s]
      exact ite_eq_right ((not_iff_not.mpr (hs_iff k)).mp hk)
  rw [← Real.exp_log (grandPartition_pos Q hQ_sa q β z), hlog, htsum_eq, htsum_s]

/-- $C^\infty$ smoothness of $x \mapsto Z_0(H_{\varepsilon_0}(x); \beta, z)$ on $\mathbb{R}$
(`main.tex:528`). -/
theorem contDiff_grandPartitionBoltzmann_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    (ε₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) (htc : IsGibbsTraceClass H hH β) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      grandPartitionBoltzmann (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β z) := by
  have hζ : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      partitionFunc (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β) :=
    (contDiff_partitionFunc_perturbEigenvalue hH hH_bd hH_cr ε₀ hβ htc).of_le le_top
  rw [show (fun x : ℝ ↦ grandPartitionBoltzmann (perturbEigenvalue H hH ε₀ x)
      (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β z) =
      fun x : ℝ ↦ Real.exp (z * partitionFunc (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β) from
    funext fun x ↦ grandPartitionBoltzmann_def _ _ β z]
  exact ((contDiff_const (c := z)).mul hζ).exp

/-- $C^\infty$ smoothness of $x \mapsto Z_q(H_{\varepsilon_0}(x); \beta, z)$ on $\mathbb{R}$
for $q \le 0$ (`main.tex:528`). -/
theorem contDiff_grandPartition_perturbEigenvalue_of_nonpos {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ q β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hq : q ≤ 0) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (htc : IsGibbsTraceClass H hH β) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      grandPartition (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) q β z) := by
  rcases eq_or_lt_of_le hq with rfl | hqn
  · rw [show (fun x : ℝ ↦ grandPartition (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) 0 β z) =
        fun x : ℝ ↦ grandPartitionBoltzmann (perturbEigenvalue H hH ε₀ x)
          (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β z from
      funext fun x ↦ grandPartition_zero _ _ β z]
    exact contDiff_grandPartitionBoltzmann_perturbEigenvalue hH hH_bd hH_cr ε₀ hβ z htc
  · obtain ⟨C, hC⟩ := grandPartition_perturbEigenvalue_eq_exp_of_ne_zero hH hH_bd hH_cr hε₀ hqn.ne
      hβ hz ⟨hβ, hz, Or.inl hqn.le⟩ htc
    rw [ite_eq_left hqn] at hC
    have harg_ne : ∀ x : ℝ, 1 - z * q * Real.exp (-β * x) ≠ 0 := fun x ↦ by
      have hnp : z * q * Real.exp (-β * x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz hqn.le)
          (Real.exp_pos _).le
      linarith
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
        Real.exp ((multiplicity H hH ε₀ : ℝ) *
          (-(Real.log (1 - z * q * Real.exp (-β * x))) / q) + C)) := by
      have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 1 - z * q * Real.exp (-β * x)) :=
        contDiff_const.sub (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)
      exact ((contDiff_const.mul ((hinner.log harg_ne).neg.div_const q)).add contDiff_const).exp
    rwa [show (fun x : ℝ ↦ Real.exp ((multiplicity H hH ε₀ : ℝ) *
        (-(Real.log (1 - z * q * Real.exp (-β * x))) / q) + C)) =
        fun x : ℝ ↦ grandPartition (perturbEigenvalue H hH ε₀ x)
          (isSelfAdjoint_perturbEigenvalue hH ε₀ x) q β z from
      funext fun x ↦ (hC x trivial).symm] at hcd

/-- $C^\infty$ smoothness of $x \mapsto Z_{-1}(H_{\varepsilon_0}(x); \beta, z)$ on $\mathbb{R}$
(`main.tex:528`). -/
theorem contDiff_grandPartitionFermi_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (htc : IsGibbsTraceClass H hH β) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      grandPartitionFermi (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β z) := by
  have h := contDiff_grandPartition_perturbEigenvalue_of_nonpos hH hH_bd hH_cr hε₀
    (by norm_num : (-1 : ℝ) ≤ 0) hβ hz htc
  rwa [show (fun x : ℝ ↦ grandPartition (perturbEigenvalue H hH ε₀ x)
      (isSelfAdjoint_perturbEigenvalue hH ε₀ x) (-1) β z) =
      fun x : ℝ ↦ grandPartitionFermi (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β z from
    funext fun x ↦ grandPartition_neg_one _ _ β z] at h

/-- $C^\infty$ smoothness of $x \mapsto Z_q(H_{\varepsilon_0}(x); \beta, z)$ on
$\{x \mid z q e^{-\beta x} < 1\}$ for $q > 0$ (`main.tex:528`). -/
theorem contDiffOn_grandPartition_perturbEigenvalue_of_pos {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ q β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hq : 0 < q) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (hr : z * q * Real.exp (-β * minSpectrum H) < 1) (htc : IsGibbsTraceClass H hH β) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      grandPartition (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) q β z)
      {x : ℝ | z * q * Real.exp (-β * x) < 1} := by
  obtain ⟨C, hC⟩ := grandPartition_perturbEigenvalue_eq_exp_of_ne_zero hH hH_bd hH_cr hε₀ hq.ne'
    hβ hz ⟨hβ, hz, Or.inr hr⟩ htc
  rw [ite_eq_right (not_lt.mpr hq.le)] at hC
  have hinner : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 1 - z * q * Real.exp (-β * x))
      {x : ℝ | z * q * Real.exp (-β * x) < 1} :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)).contDiffOn
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      Real.exp ((multiplicity H hH ε₀ : ℝ) *
        (-(Real.log (1 - z * q * Real.exp (-β * x))) / q) + C))
      {x : ℝ | z * q * Real.exp (-β * x) < 1} :=
    ((contDiffOn_const.mul ((hinner.log fun _ hx ↦ sub_ne_zero.mpr hx.ne').neg.div_const q)).add
      contDiffOn_const).exp
  exact hcd.congr fun x hx ↦ hC x hx

/-- $C^\infty$ smoothness of $x \mapsto Z_1(H_{\varepsilon_0}(x); \beta, z)$ on
$\{x \mid z e^{-\beta x} < 1\}$ (`main.tex:528`). -/
theorem contDiffOn_grandPartitionBose_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (hr : z * Real.exp (-β * minSpectrum H) < 1) (htc : IsGibbsTraceClass H hH β) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      grandPartitionBose (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β z)
      {x : ℝ | z * Real.exp (-β * x) < 1} := by
  have h := contDiffOn_grandPartition_perturbEigenvalue_of_pos hH hH_bd hH_cr hε₀
    (zero_lt_one : (0 : ℝ) < 1) hβ hz (by simpa using hr) htc
  simp only [mul_one] at h
  refine h.congr fun x _ ↦ ?_
  exact (grandPartition_one _ _ β z).symm

/-- $C^\infty$ smoothness of $x \mapsto Z_1(H_{\varepsilon_0}(x); \beta, z)$ at $x = \varepsilon_0$
(`main.tex:528`). -/
theorem contDiffAt_grandPartitionBose_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (hr : z * Real.exp (-β * minSpectrum H) < 1) (htc : IsGibbsTraceClass H hH β) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      grandPartitionBose (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β z) ε₀ := by
  have hopen : IsOpen {x : ℝ | z * Real.exp (-β * x) < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hmem : ε₀ ∈ {x : ℝ | z * Real.exp (-β * x) < 1} := by
    have hmin := minSpectrum_le_of_mem_realSpectrum_of_bddBelow hH_bd hε₀
    have hexp : Real.exp (-β * ε₀) ≤ Real.exp (-β * minSpectrum H) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr hβ))
    exact (mul_le_mul_of_nonneg_left hexp hz).trans_lt hr
  exact (contDiffOn_grandPartitionBose_perturbEigenvalue hH hH_bd hH_cr hε₀ hβ hz hr htc).contDiffAt
    (hopen.mem_nhds hmem)

/-- Chemical-potential form of $C^\infty$ smoothness of
$x \mapsto Z_1(H_{\varepsilon_0}(x); \beta, e^{\beta \mu})$ at $x = \varepsilon_0$ for $\beta > 0$
and $\mu < \min \sigma(H)$ (`main.tex:528`). -/
theorem contDiffAt_grandPartitionBose_exp_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ β μ : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hβ : 0 < β) (hμ : μ < minSpectrum H)
    (htc : IsGibbsTraceClass H hH β) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      grandPartitionBose (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β (Real.exp (β * μ))) ε₀ := by
  have hr : Real.exp (β * μ) * Real.exp (-β * minSpectrum H) < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    nlinarith
  exact contDiffAt_grandPartitionBose_perturbEigenvalue hH hH_bd hH_cr hε₀ hβ.le
    (Real.exp_pos _).le hr htc

/-- Unified $C^\infty$ smoothness of $x \mapsto Z_q(H_{\varepsilon_0}(x); \beta, z)$ at
$x = \varepsilon_0$ for all $q \in \mathbb{R}$ in `ValidQuonRegion` (`main.tex:528`). -/
theorem contDiffAt_grandPartition_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {ε₀ q β z : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) (hβ : 0 ≤ β) (hz : 0 ≤ z)
    (hv : ValidQuonRegion (minSpectrum H) q β z) (htc : IsGibbsTraceClass H hH β) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      grandPartition (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) q β z) ε₀ := by
  rcases le_or_gt q 0 with hqn | hqp
  · exact (contDiff_grandPartition_perturbEigenvalue_of_nonpos hH hH_bd hH_cr hε₀ hqn hβ hz
      htc).contDiffAt
  · have hr : z * q * Real.exp (-β * minSpectrum H) < 1 :=
      hv.2.2.resolve_left (not_le_of_gt hqp)
    have hopen : IsOpen {x : ℝ | z * q * Real.exp (-β * x) < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have hmem : ε₀ ∈ {x : ℝ | z * q * Real.exp (-β * x) < 1} := by
      have hmin := minSpectrum_le_of_mem_realSpectrum_of_bddBelow hH_bd hε₀
      have hexp : Real.exp (-β * ε₀) ≤ Real.exp (-β * minSpectrum H) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr hβ))
      exact (mul_le_mul_of_nonneg_left hexp (mul_nonneg hz hqp.le)).trans_lt hr
    exact (contDiffOn_grandPartition_perturbEigenvalue_of_pos hH hH_bd hH_cr hε₀ hqp hβ hz hr
      htc).contDiffAt (hopen.mem_nhds hmem)

end PerturbEigenvalueSmoothness

end Papers.arxiv_2209_05884
