module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_04532.Preliminaries
public import Papers.arxiv_2203_04532.SpatialDiscretization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical and Discrete-Gronwall Helpers for GSAV-EI Error Analysis

Reusable analytical, matrix-Duhamel, one-step energy-error, local-Lipschitz, and discrete-Gronwall
estimates shared by the first- and second-order GSAV-EI temporal convergence proofs.

## Main declarations

* **Implicit discrete Gronwall inequality**:
  `discrete_gronwall_implicit_step`,
  `discrete_gronwall_implicit`,
  `discrete_gronwall_implicit_zero`,
  `add_le_of_weighted_sq_add_sq_le`.
* **Bulk-energy and GSAV nonlinearity Lipschitz bounds**:
  `discL2Norm_le_of_pointwise_abs_le`,
  `bulkEnergy_sub_abs_le`,
  `abs_sigma_div_sub_one_le`,
  `exists_abs_sigma_div_sub_one_le`,
  `exists_sav_ratio_bounds`,
  `exists_sav_ratio_lipschitz`,
  `exists_sav_nonlinear_lipschitz`.
* **Matrix Duhamel formula and discrete-$L^2$ Bochner integral bounds**:
  `duhamel_const_forcing_eq`,
  `duhamel_step_of_hasDerivAt_Icc`,
  `discInner_intervalIntegral_right`,
  `discL2Norm_intervalIntegral_le`,
  `discL2Norm_intervalIntegral_le_of_norm_le`,
  `discL2Norm_intervalIntegral_exp_neg_smul_mulVec_le`,
  `discL2Norm_one_add_smul_mulVec_intervalIntegral_exp_neg_smul_mulVec_le`,
  `discL2Norm_intervalIntegral_exp_neg_smul_sub_one_mulVec_le`.
* **Shared one-step $u$- and $s$-error energy inequalities**:
  `gsavLinearOp_posSemidef_and_spectrum_le`,
  `oneStep_u_error_energy_le`,
  `oneStep_s_error_sq_sub_sq_le`,
  `predictor_u_error_sq_le`,
  `predictor_s_error_sq_le`.
* **Smooth-function Taylor and midpoint quadrature remainder bounds**:
  `exists_norm_sub_le_of_contDiffOn_one`,
  `norm_taylor_two_le`,
  `norm_midpoint_avg_sub_le`,
  `norm_intervalIntegral_sub_midpoint_le`,
  `exists_midpoint_quadrature_bounds`,
  `contDiffOn_comp_grid`,
  `contDiffOn_bulkEnergy`,
  `IsSemidiscreteSolutionOn.contDiffOn_one`.

## Source correspondence

* `GSAV-EI_f.tex` (`arXiv:2203.04532`):
  * Lemma 3.6: `exists_sav_nonlinear_lipschitz`.
  * Theorem 3.7, Theorem 3.14, and
    Lemma 3.13 / Appendix B: `discrete_gronwall_implicit`,
    `oneStep_u_error_energy_le`, `oneStep_s_error_sq_sub_sq_le`,
    `predictor_u_error_sq_le`, `predictor_s_error_sq_le`.
  * Lemma 3.12 / Appendix A: `norm_taylor_two_le`,
    `norm_midpoint_avg_sub_le`,
    `norm_intervalIntegral_sub_midpoint_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2203_04532

open NumericalAnalysis

/-! ### 1. Implicit Discrete Gronwall Inequality -/

section DiscreteGronwall

private lemma one_add_div_one_sub_le_exp_four_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 + x) / (1 - x) ≤ Real.exp (4 * x) := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : (1 + x) / (1 - x) ≤ 1 + 4 * x := by rw [div_le_iff₀ hpos]; nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (4 * x)])

/-- Step-wise discrete Gronwall inequality with an implicit right-endpoint term: if
$E_{n+1} - E_n \le C \tau (E_n + E_{n+1}) + \tau R$ for all $n < N$ with $C, R, \tau \ge 0$,
$C \tau \le 1 / 2$, and $E_0 \ge 0$, then
$E_n \le e^{4 C n \tau} (E_0 + 2 n \tau R)$ for all $n \le N$. -/
theorem discrete_gronwall_implicit_step {E : ℕ → ℝ} {C R τ : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hτ : 0 ≤ τ) (hCτ : C * τ ≤ 1 / 2) (hE0 : 0 ≤ E 0)
    (hstep : ∀ n < N, E (n + 1) - E n ≤ C * τ * (E n + E (n + 1)) + τ * R) :
    ∀ n ≤ N, E n ≤ Real.exp (4 * C * ((n : ℝ) * τ)) * (E 0 + 2 * ((n : ℝ) * τ) * R) := by
  intro n hn
  induction n with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hn)
    have h1x_pos : 0 < 1 - C * τ := by linarith
    have hdiv : E (k + 1) ≤ ((1 + C * τ) / (1 - C * τ)) * E k + (τ / (1 - C * τ)) * R := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1x_pos]
      linarith [hstep k hn]
    have hfrac_nn : 0 ≤ (1 + C * τ) / (1 - C * τ) := div_nonneg (by nlinarith) h1x_pos.le
    have hexp_mul := one_add_div_one_sub_le_exp_four_mul (mul_nonneg hC hτ) hCτ
    have hrhs_nn : 0 ≤ E 0 + 2 * ((k : ℝ) * τ) * R := by positivity
    have hterm1 : ((1 + C * τ) / (1 - C * τ)) * E k ≤
        Real.exp (4 * C * (((k + 1 : ℕ) : ℝ) * τ)) * (E 0 + 2 * ((k : ℝ) * τ) * R) := by
      calc ((1 + C * τ) / (1 - C * τ)) * E k
          ≤ ((1 + C * τ) / (1 - C * τ)) *
              (Real.exp (4 * C * ((k : ℝ) * τ)) * (E 0 + 2 * ((k : ℝ) * τ) * R)) :=
            mul_le_mul_of_nonneg_left ihk hfrac_nn
        _ ≤ Real.exp (4 * (C * τ)) *
              (Real.exp (4 * C * ((k : ℝ) * τ)) * (E 0 + 2 * ((k : ℝ) * τ) * R)) :=
            mul_le_mul_of_nonneg_right hexp_mul (mul_nonneg (Real.exp_pos _).le hrhs_nn)
        _ = Real.exp (4 * C * (((k + 1 : ℕ) : ℝ) * τ)) * (E 0 + 2 * ((k : ℝ) * τ) * R) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have hinv_le : τ / (1 - C * τ) ≤ 2 * τ := by rw [div_le_iff₀ h1x_pos]; nlinarith
    have hterm2 : (τ / (1 - C * τ)) * R ≤
        Real.exp (4 * C * (((k + 1 : ℕ) : ℝ) * τ)) * (2 * τ * R) := by
      have hexp_ge1 : 1 ≤ Real.exp (4 * C * (((k + 1 : ℕ) : ℝ) * τ)) :=
        Real.one_le_exp (by positivity)
      calc (τ / (1 - C * τ)) * R ≤ (2 * τ) * R := mul_le_mul_of_nonneg_right hinv_le hR
        _ ≤ Real.exp (4 * C * (((k + 1 : ℕ) : ℝ) * τ)) * (2 * τ * R) := by
            simpa [mul_assoc] using
              mul_le_mul_of_nonneg_right hexp_ge1 (by positivity : 0 ≤ 2 * τ * R)
    calc E (k + 1) ≤ _ := hdiv
      _ ≤ _ := add_le_add hterm1 hterm2
      _ = Real.exp (4 * C * (((k + 1 : ℕ) : ℝ) * τ)) *
            (E 0 + 2 * (((k + 1 : ℕ) : ℝ) * τ) * R) := by push_cast; ring

/-- Uniform-horizon discrete Gronwall inequality with an implicit right-endpoint term: under the
step bound $E_{n+1} - E_n \le C \tau (E_n + E_{n+1}) + \tau R$ ($n < N$) and $N \tau \le T$,
$E_n \le e^{4 C T} (E_0 + 2 T R)$ for every $n \le N$. -/
theorem discrete_gronwall_implicit {E : ℕ → ℝ} {C R τ T : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hτ : 0 ≤ τ) (hCτ : C * τ ≤ 1 / 2) (hE0 : 0 ≤ E 0)
    (hN : (N : ℝ) * τ ≤ T)
    (hstep : ∀ n < N, E (n + 1) - E n ≤ C * τ * (E n + E (n + 1)) + τ * R) :
    ∀ n ≤ N, E n ≤ Real.exp (4 * C * T) * (E 0 + 2 * T * R) := by
  intro n hn
  have hnt : (n : ℝ) * τ ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ).trans hN
  refine (discrete_gronwall_implicit_step hC hR hτ hCτ hE0 hstep n hn).trans ?_
  refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnt (by positivity)))
    (by gcongr) (by positivity) (Real.exp_pos _).le

/-- Zero-initial specialization of `discrete_gronwall_implicit`: when $E_0 = 0$,
$E_n \le (2 T e^{4 C T}) R$ for every $n \le N$. -/
theorem discrete_gronwall_implicit_zero {E : ℕ → ℝ} {C R τ T : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hτ : 0 ≤ τ) (hCτ : C * τ ≤ 1 / 2) (hE0 : E 0 = 0)
    (hN : (N : ℝ) * τ ≤ T)
    (hstep : ∀ n < N, E (n + 1) - E n ≤ C * τ * (E n + E (n + 1)) + τ * R) :
    ∀ n ≤ N, E n ≤ (2 * T * Real.exp (4 * C * T)) * R := by
  intro n hn
  have h := discrete_gronwall_implicit hC hR hτ hCτ (by rw [hE0]) hN hstep n hn
  rw [hE0, zero_add] at h
  linarith [h]

/-- Recovers a linear combined bound $x + y \le (\sqrt{K / a} + \sqrt{K}) r$ from a weighted
quadratic error estimate $a x^2 + y^2 \le K r^2$. -/
theorem add_le_of_weighted_sq_add_sq_le {a x y K r : ℝ}
    (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hle : a * x ^ 2 + y ^ 2 ≤ K * r ^ 2) :
    x + y ≤ (Real.sqrt (K / a) + Real.sqrt K) * r := by
  have hx_sq : x ^ 2 ≤ (Real.sqrt (K / a) * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hK ha.le)]
    calc x ^ 2 = (a * x ^ 2) / a := by field_simp [ha.ne']
      _ ≤ (K * r ^ 2) / a := div_le_div_of_nonneg_right (by linarith [sq_nonneg y]) ha.le
      _ = (K / a) * r ^ 2 := by ring
  have hy_sq : y ^ 2 ≤ (Real.sqrt K * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]; nlinarith [sq_nonneg x]
  have hx_le : x ≤ Real.sqrt (K / a) * r := by
    rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hr)]
    exact Real.sqrt_le_sqrt hx_sq
  have hy_le : y ≤ Real.sqrt K * r := by
    rw [← Real.sqrt_sq hy, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hr)]
    exact Real.sqrt_le_sqrt hy_sq
  linarith

end DiscreteGronwall

/-! ### 2. Bulk Energy and GSAV Nonlinearity Lipschitz Estimates (Lemma 3.6) -/

section SAVLipschitz

variable {M : ℕ} [NeZero M]

/-- Monotonicity of `discL2Norm` under pointwise absolute-value domination. -/
theorem discL2Norm_le_of_pointwise_abs_le (h : ℝ) {v w : ZMod M × ZMod M → ℝ}
    (hpt : ∀ p : ZMod M × ZMod M, |v p| ≤ |w p|) :
    discL2Norm h v ≤ discL2Norm h w := by
  rw [discL2Norm_def, discL2Norm_def, discInner_def, discInner_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
    (sq_nonneg h))
  simpa only [sq] using sq_le_sq.mpr (hpt p)

/-- Lipschitz bound on the discrete bulk energy $E_{1h}$ over the $L^\infty$-ball
$\{v \mid \|v\|_\infty \le \beta\}$ when $F' = -f$ and $f$ is continuous on $[-\beta, \beta]$:
$|E_{1h}(v_1) - E_{1h}(v_2)| \le M h \|f\|_{C[-\beta, \beta]} \|v_1 - v_2\|$. -/
theorem bulkEnergy_sub_abs_le {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β) {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContinuousOn f (Set.Icc (-β) β))
    {v₁ v₂ : ZMod M × ZMod M → ℝ} (hv₁ : discLinfNorm v₁ ≤ β) (hv₂ : discLinfNorm v₂ ≤ β) :
    |bulkEnergy h F v₁ - bulkEnergy h F v₂| ≤
      ((M : ℝ) * h) * c0NormOn β f * discL2Norm h (v₁ - v₂) := by
  have hF_lip : ∀ x ∈ Set.Icc (-β) β, ∀ y ∈ Set.Icc (-β) β,
      |F x - F y| ≤ c0NormOn β f * |x - y| := fun x hx y hy ↦ by
    simpa only [Real.norm_eq_abs] using (convex_Icc (-β) β).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hF z).differentiableAt)
      (fun z hz ↦ by simpa only [Real.norm_eq_abs, (hF z).deriv, abs_neg] using
        abs_le_c0NormOn hf hz) hy hx
  have hsum : |∑ p : ZMod M × ZMod M, (F (v₁ p) - F (v₂ p))| ≤
      c0NormOn β f * ∑ p : ZMod M × ZMod M, |v₁ p - v₂ p| * 1 := by
    calc |∑ p, (F (v₁ p) - F (v₂ p))| ≤ ∑ p, |F (v₁ p) - F (v₂ p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, c0NormOn β f * |v₁ p - v₂ p| := Finset.sum_le_sum fun p _ ↦
          hF_lip _ (abs_le.mp ((abs_apply_le_discLinfNorm v₁ p).trans hv₁))
            _ (abs_le.mp ((abs_apply_le_discLinfNorm v₂ p).trans hv₂))
      _ = c0NormOn β f * ∑ p, |v₁ p - v₂ p| * 1 := by simp only [mul_one, Finset.mul_sum]
  have hnorm_abs : discL2Norm h (fun p ↦ |v₁ p - v₂ p|) = discL2Norm h (v₁ - v₂) := by
    rw [discL2Norm_def, discL2Norm_def, discInner_def, discInner_def]
    congr 2; exact Finset.sum_congr rfl fun p _ ↦ by rw [Pi.sub_apply, ← sq, sq_abs, sq]
  have hinner_bd : h ^ 2 * ∑ p : ZMod M × ZMod M, |v₁ p - v₂ p| * 1 ≤
      ((M : ℝ) * h) * discL2Norm h (v₁ - v₂) := by
    have h0 := (le_abs_self _).trans (abs_discInner_le h (fun p ↦ |v₁ p - v₂ p|) (fun _ ↦ 1))
    rw [discInner_def, hnorm_abs, discL2Norm_const (M := M) hh 1, abs_one, one_mul] at h0
    linarith
  rw [bulkEnergy_eq_sum, bulkEnergy_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (sq_nonneg h)]
  calc h ^ 2 * |∑ p, (F (v₁ p) - F (v₂ p))|
      ≤ c0NormOn β f * (h ^ 2 * ∑ p, |v₁ p - v₂ p| * 1) := by
        nlinarith [sq_nonneg h, hsum]
    _ ≤ c0NormOn β f * (((M : ℝ) * h) * discL2Norm h (v₁ - v₂)) :=
        mul_le_mul_of_nonneg_left hinner_bd (c0NormOn_nonneg hβ f)
    _ = ((M : ℝ) * h) * c0NormOn β f * discL2Norm h (v₁ - v₂) := by ring

/-- Estimate on $|\sigma(r) / \sigma(E) - 1|$ when $r, E \in [B_{\min}, B_{\max}]$ and $\sigma$
is bounded below by $\sigma_{\min} > 0$ with Lipschitz constant $L_\sigma$ on
$[B_{\min}, B_{\max}]$. -/
theorem abs_sigma_div_sub_one_le {B_min B_max σ_min L_σ : ℝ} {σ : ℝ → ℝ}
    (hσ_min : 0 < σ_min) (hσ_diff : ContDiff ℝ 1 σ)
    (hσ_lo : ∀ x ∈ Set.Icc B_min B_max, σ_min ≤ σ x)
    (hσ_deriv : ∀ x ∈ Set.Icc B_min B_max, |deriv σ x| ≤ L_σ)
    {r E : ℝ} (hr : r ∈ Set.Icc B_min B_max) (hE : E ∈ Set.Icc B_min B_max) :
    |σ r / σ E - 1| ≤ (L_σ / σ_min) * |r - E| := by
  have hE_pos : 0 < σ E := hσ_min.trans_le (hσ_lo E hE)
  have hlip : |σ r - σ E| ≤ L_σ * |r - E| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc B_min B_max).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hσ_diff.differentiable one_ne_zero z)
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hσ_deriv z hz) hE hr
  rw [show σ r / σ E - 1 = (σ r - σ E) / σ E by field_simp [hE_pos.ne'], abs_div, abs_of_pos hE_pos]
  calc |σ r - σ E| / σ E ≤ (L_σ * |r - E|) / σ E := div_le_div_of_nonneg_right hlip hE_pos.le
    _ ≤ (L_σ * |r - E|) / σ_min := div_le_div_of_nonneg_left
        ((abs_nonneg (σ r - σ E)).trans hlip) hσ_min (hσ_lo E hE)
    _ = (L_σ / σ_min) * |r - E| := by ring

private lemma sav_interval_bounds {h β S_min S_max : ℝ}
    (hS : S_min ≤ S_max) {F σ : ℝ → ℝ}
    (hF_cont : Continuous F) (hσ_pos : ∀ x, 0 < σ x) (hσ_diff : ContDiff ℝ 1 σ) :
    ∃ (E_bd σ_min σ_max L_σ : ℝ), 0 ≤ E_bd ∧ 0 < σ_min ∧ 0 ≤ σ_max ∧ 0 ≤ L_σ ∧
      (∀ v : ZMod M × ZMod M → ℝ, discLinfNorm v ≤ β →
        bulkEnergy h F v ∈ Set.Icc (-E_bd) E_bd) ∧
      (∀ x ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd),
        σ_min ≤ σ x ∧ |σ x| ≤ σ_max ∧ |deriv σ x| ≤ L_σ) ∧
      (∀ x ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd),
        ∀ y ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd), |σ x - σ y| ≤ L_σ * |x - y|) := by
  obtain ⟨C_sub, hC_sub, C_sup, hC_sup, hE_bd⟩ := exists_bulkEnergy_bounds (M := M) h β hF_cont
  let E_bd := max C_sub C_sup
  let B_min := min S_min (-E_bd)
  let B_max := max S_max E_bd
  have hB_ne : (Set.Icc B_min B_max).Nonempty :=
    Set.nonempty_Icc.mpr ((min_le_left _ _).trans (hS.trans (le_max_left _ _)))
  obtain ⟨x_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hB_ne hσ_diff.continuous.continuousOn
  obtain ⟨K_max, hK_max⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc B_min B_max) hσ_diff.continuous.continuousOn
  obtain ⟨K_der, hK_der⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc B_min B_max) (hσ_diff.continuous_deriv le_rfl).continuousOn
  refine ⟨E_bd, σ x_min, max K_max 0, max K_der 0, le_max_of_le_left hC_sub, hσ_pos x_min,
    le_max_right _ _, le_max_right _ _, fun v hv ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := hE_bd v hv
    exact ⟨by linarith [le_max_left C_sub C_sup], hhi.trans (le_max_right C_sub C_sup)⟩
  · exact ⟨hmin hx, by simpa only [Real.norm_eq_abs] using (hK_max x hx).trans (le_max_left _ _),
      by simpa only [Real.norm_eq_abs] using (hK_der x hx).trans (le_max_left _ _)⟩
  · simpa only [Real.norm_eq_abs] using (convex_Icc B_min B_max).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hσ_diff.differentiable one_ne_zero z)
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using (hK_der z hz).trans (le_max_left _ _))
      hy hx

/-- Existential form of `abs_sigma_div_sub_one_le`: on any compact interval $[B_{\min}, B_{\max}]$,
there exists $K > 0$ with $|\sigma(r)/\sigma(E) - 1| \le K |r - E|$. -/
theorem exists_abs_sigma_div_sub_one_le {B_min B_max : ℝ} (hB : B_min ≤ B_max) {σ : ℝ → ℝ}
    (hσ_pos : ∀ x, 0 < σ x) (hσ_diff : ContDiff ℝ 1 σ) :
    ∃ K > 0, ∀ r ∈ Set.Icc B_min B_max, ∀ E ∈ Set.Icc B_min B_max,
      |σ r / σ E - 1| ≤ K * |r - E| := by
  obtain ⟨x_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hB)
    hσ_diff.continuous.continuousOn
  obtain ⟨K_der, hK_der⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc B_min B_max) (hσ_diff.continuous_deriv le_rfl).continuousOn
  let L_σ := max K_der 0
  let K := max 1 (L_σ / σ x_min)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr E hE ↦ ?_⟩
  refine (abs_sigma_div_sub_one_le (L_σ := L_σ) (hσ_pos x_min) hσ_diff (fun x hx ↦ hmin hx)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using (hK_der x hx).trans (le_max_left K_der 0))
    hr hE).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Uniform positive lower and upper bounds on $\sigma(r) / \sigma(E_{1h}(v))$ over
$\{v \mid \|v\|_\infty \le \beta\} \times [S_{\min}, S_{\max}]$. -/
theorem exists_sav_ratio_bounds {h β S_min S_max : ℝ} (hS : S_min ≤ S_max) {F σ : ℝ → ℝ}
    (hF_cont : Continuous F) (hσ_pos : ∀ x, 0 < σ x) (hσ_diff : ContDiff ℝ 1 σ) :
    ∃ G_lo > 0, ∃ G_hi > 0, ∀ (v : ZMod M × ZMod M → ℝ) (r : ℝ),
      discLinfNorm v ≤ β → r ∈ Set.Icc S_min S_max →
      G_lo ≤ σ r / σ (bulkEnergy h F v) ∧ σ r / σ (bulkEnergy h F v) ≤ G_hi := by
  obtain ⟨E_bd, σ_min, σ_max, _, _, hσ_min, hσ_max, _, hE_mem, hB_bd, _⟩ :=
    sav_interval_bounds (M := M) hS hF_cont hσ_pos hσ_diff
  let σ_max_pos := max σ_max 1
  have hσ_max_pos : 0 < σ_max_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨σ_min / σ_max_pos, div_pos hσ_min hσ_max_pos,
    σ_max_pos / σ_min, div_pos hσ_max_pos hσ_min, fun v r hv hr ↦ ?_⟩
  have hr_B : r ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd) :=
    ⟨(min_le_left _ _).trans hr.1, hr.2.trans (le_max_left _ _)⟩
  have hE_B : bulkEnergy h F v ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd) :=
    ⟨(min_le_right _ _).trans (hE_mem v hv).1, (hE_mem v hv).2.trans (le_max_right _ _)⟩
  have hr_lo : σ_min ≤ σ r := (hB_bd r hr_B).1
  have hr_hi : σ r ≤ σ_max_pos :=
    (le_abs_self _).trans ((hB_bd r hr_B).2.1.trans (le_max_left _ _))
  have hE_lo : σ_min ≤ σ (bulkEnergy h F v) := (hB_bd _ hE_B).1
  have hE_hi : σ (bulkEnergy h F v) ≤ σ_max_pos :=
    (le_abs_self _).trans ((hB_bd _ hE_B).2.1.trans (le_max_left _ _))
  have hE_pos : 0 < σ (bulkEnergy h F v) := hσ_pos _
  refine ⟨?_, ?_⟩
  · calc σ_min / σ_max_pos ≤ σ r / σ_max_pos := div_le_div_of_nonneg_right hr_lo hσ_max_pos.le
      _ ≤ σ r / σ (bulkEnergy h F v) := div_le_div_of_nonneg_left (hσ_pos r).le hE_pos hE_hi
  · calc σ r / σ (bulkEnergy h F v) ≤ σ_max_pos / σ (bulkEnergy h F v) :=
        div_le_div_of_nonneg_right hr_hi hE_pos.le
      _ ≤ σ_max_pos / σ_min := div_le_div_of_nonneg_left hσ_max_pos.le hσ_min hE_lo

/-- Local Lipschitz bound for the GSAV ratio $(v, r) \mapsto \sigma(r) / \sigma(E_{1h}(v))$ on
$\{v \mid \|v\|_\infty \le \beta\} \times [S_{\min}, S_{\max}]$. -/
theorem exists_sav_ratio_lipschitz {h β S_min S_max : ℝ}
    (hh : 0 ≤ h) (hβ : 0 ≤ β) (hS : S_min ≤ S_max) {F f σ : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContinuousOn f (Set.Icc (-β) β))
    (hσ_pos : ∀ x, 0 < σ x) (hσ_diff : ContDiff ℝ 1 σ) :
    ∃ C_r > 0, ∀ (v₁ v₂ : ZMod M × ZMod M → ℝ) (r₁ r₂ : ℝ),
      discLinfNorm v₁ ≤ β → discLinfNorm v₂ ≤ β →
      r₁ ∈ Set.Icc S_min S_max → r₂ ∈ Set.Icc S_min S_max →
      |σ r₁ / σ (bulkEnergy h F v₁) - σ r₂ / σ (bulkEnergy h F v₂)| ≤
        C_r * (discL2Norm h (v₁ - v₂) + |r₁ - r₂|) := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  obtain ⟨E_bd, σ_min, σ_max, L_σ, _, hσ_min, hσ_max, hL_σ, hE_mem, hB_bd, hσ_lip⟩ :=
    sav_interval_bounds (M := M) hS hF_cont hσ_pos hσ_diff
  let F₀ := c0NormOn β f
  have hF₀ : 0 ≤ F₀ := c0NormOn_nonneg hβ f
  let C₁ := σ_max * L_σ * ((M : ℝ) * h) * F₀ / σ_min ^ 2
  let C₂ := L_σ / σ_min
  let C_r := max 1 (max C₁ C₂)
  refine ⟨C_r, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun v₁ v₂ r₁ r₂ hv₁ hv₂ hr₁ hr₂ ↦ ?_⟩
  have hr₁_B : r₁ ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd) :=
    ⟨(min_le_left _ _).trans hr₁.1, hr₁.2.trans (le_max_left _ _)⟩
  have hr₂_B : r₂ ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd) :=
    ⟨(min_le_left _ _).trans hr₂.1, hr₂.2.trans (le_max_left _ _)⟩
  have hE₁_B : bulkEnergy h F v₁ ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd) :=
    ⟨(min_le_right _ _).trans (hE_mem v₁ hv₁).1, (hE_mem v₁ hv₁).2.trans (le_max_right _ _)⟩
  have hE₂_B : bulkEnergy h F v₂ ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd) :=
    ⟨(min_le_right _ _).trans (hE_mem v₂ hv₂).1, (hE_mem v₂ hv₂).2.trans (le_max_right _ _)⟩
  have hE₁_pos : 0 < σ (bulkEnergy h F v₁) := hσ_pos _
  have hE₂_pos : 0 < σ (bulkEnergy h F v₂) := hσ_pos _
  have hsplit : σ r₁ / σ (bulkEnergy h F v₁) - σ r₂ / σ (bulkEnergy h F v₂) =
      (σ r₁ - σ r₂) / σ (bulkEnergy h F v₁) +
        σ r₂ * (σ (bulkEnergy h F v₂) - σ (bulkEnergy h F v₁)) /
          (σ (bulkEnergy h F v₁) * σ (bulkEnergy h F v₂)) := by
    field_simp [hE₁_pos.ne', hE₂_pos.ne']; ring
  have ht1 : |(σ r₁ - σ r₂) / σ (bulkEnergy h F v₁)| ≤ C₂ * |r₁ - r₂| := by
    rw [abs_div, abs_of_pos hE₁_pos]
    calc |σ r₁ - σ r₂| / σ (bulkEnergy h F v₁)
        ≤ (L_σ * |r₁ - r₂|) / σ (bulkEnergy h F v₁) :=
          div_le_div_of_nonneg_right (hσ_lip r₁ hr₁_B r₂ hr₂_B) hE₁_pos.le
      _ ≤ (L_σ * |r₁ - r₂|) / σ_min :=
          div_le_div_of_nonneg_left (mul_nonneg hL_σ (abs_nonneg _)) hσ_min (hB_bd _ hE₁_B).1
      _ = C₂ * |r₁ - r₂| := by simp only [C₂]; ring
  have hE_diff := bulkEnergy_sub_abs_le hh hβ hF hf hv₁ hv₂
  rw [abs_sub_comm] at hE_diff
  have ht2 : |σ r₂ * (σ (bulkEnergy h F v₂) - σ (bulkEnergy h F v₁)) /
        (σ (bulkEnergy h F v₁) * σ (bulkEnergy h F v₂))| ≤ C₁ * discL2Norm h (v₁ - v₂) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hE₁_pos hE₂_pos)]
    have hnum_nn : 0 ≤ σ_max * (L_σ * (((M : ℝ) * h) * F₀ * discL2Norm h (v₁ - v₂))) := by
      have := discL2Norm_nonneg h (v₁ - v₂); positivity
    have hnum : |σ r₂| * |σ (bulkEnergy h F v₂) - σ (bulkEnergy h F v₁)| ≤
        σ_max * (L_σ * (((M : ℝ) * h) * F₀ * discL2Norm h (v₁ - v₂))) :=
      mul_le_mul (hB_bd _ hr₂_B).2.1
        ((hσ_lip _ hE₂_B _ hE₁_B).trans (mul_le_mul_of_nonneg_left hE_diff hL_σ))
        (abs_nonneg _) hσ_max
    have hden : σ_min ^ 2 ≤ σ (bulkEnergy h F v₁) * σ (bulkEnergy h F v₂) := by
      nlinarith [(hB_bd _ hE₁_B).1, (hB_bd _ hE₂_B).1]
    calc |σ r₂| * |σ (bulkEnergy h F v₂) - σ (bulkEnergy h F v₁)| /
          (σ (bulkEnergy h F v₁) * σ (bulkEnergy h F v₂))
        ≤ (σ_max * (L_σ * (((M : ℝ) * h) * F₀ * discL2Norm h (v₁ - v₂)))) *
            (σ (bulkEnergy h F v₁) * σ (bulkEnergy h F v₂))⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (mul_pos hE₁_pos hE₂_pos).le)
      _ ≤ (σ_max * (L_σ * (((M : ℝ) * h) * F₀ * discL2Norm h (v₁ - v₂)))) * (σ_min ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hσ_min) hden) hnum_nn
      _ = C₁ * discL2Norm h (v₁ - v₂) := by simp only [C₁, F₀]; rw [div_eq_mul_inv]; ring
  have hC₁_le : C₁ ≤ C_r := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂_le : C₂ ≤ C_r := (le_max_right _ _).trans (le_max_right _ _)
  calc |σ r₁ / σ (bulkEnergy h F v₁) - σ r₂ / σ (bulkEnergy h F v₂)|
      ≤ |(σ r₁ - σ r₂) / σ (bulkEnergy h F v₁)| +
          |σ r₂ * (σ (bulkEnergy h F v₂) - σ (bulkEnergy h F v₁)) /
            (σ (bulkEnergy h F v₁) * σ (bulkEnergy h F v₂))| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ C₂ * |r₁ - r₂| + C₁ * discL2Norm h (v₁ - v₂) := add_le_add ht1 ht2
    _ ≤ C_r * (discL2Norm h (v₁ - v₂) + |r₁ - r₂|) := by
        nlinarith [abs_nonneg (r₁ - r₂), discL2Norm_nonneg h (v₁ - v₂)]

/-- Local Lipschitz bound for $(v, r) \mapsto (\sigma(r) / \sigma(E_{1h}(v))) f(v)$ on
$\{v \mid \|v\|_\infty \le \beta\} \times [S_{\min}, S_{\max}]$. -/
theorem exists_sav_nonlinear_lipschitz {h β S_min S_max : ℝ}
    (hh : 0 ≤ h) (hβ : 0 ≤ β) (hS : S_min ≤ S_max) {F f σ : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hσ_pos : ∀ x, 0 < σ x) (hσ_diff : ContDiff ℝ 1 σ) :
    ∃ C_g > 0, ∀ (v₁ v₂ : ZMod M × ZMod M → ℝ) (r₁ r₂ : ℝ),
      discLinfNorm v₁ ≤ β → discLinfNorm v₂ ≤ β →
      r₁ ∈ Set.Icc S_min S_max → r₂ ∈ Set.Icc S_min S_max →
      discL2Norm h (fun p ↦
          (σ r₁ / σ (bulkEnergy h F v₁)) * f (v₁ p) -
            (σ r₂ / σ (bulkEnergy h F v₂)) * f (v₂ p)) ≤
        C_g * (discL2Norm h (v₁ - v₂) + |r₁ - r₂|) := by
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) := hf.continuous.continuousOn
  obtain ⟨C_r, hC_r, hratio⟩ := exists_sav_ratio_lipschitz (M := M) hh hβ hS hF hf_cont
    hσ_pos hσ_diff
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  obtain ⟨E_bd, σ_min, σ_max, _, _, hσ_min, hσ_max, _, hE_mem, hB_bd, _⟩ :=
    sav_interval_bounds (M := M) hS hF_cont hσ_pos hσ_diff
  let F₀ := c0NormOn β f
  let L_f := c0NormOn β (deriv f)
  have hF₀ : 0 ≤ F₀ := c0NormOn_nonneg hβ f
  have hL_f : 0 ≤ L_f := c0NormOn_nonneg hβ (deriv f)
  let G_bd := σ_max / σ_min
  let C_u := C_r * (F₀ * ((M : ℝ) * h)) + G_bd * L_f
  let C_s := C_r * (F₀ * ((M : ℝ) * h))
  let C_g := max 1 (max C_u C_s)
  refine ⟨C_g, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun v₁ v₂ r₁ r₂ hv₁ hv₂ hr₁ hr₂ ↦ ?_⟩
  let g₁ := σ r₁ / σ (bulkEnergy h F v₁)
  let g₂ := σ r₂ / σ (bulkEnergy h F v₂)
  have hsplit : (fun p ↦ g₁ * f (v₁ p) - g₂ * f (v₂ p)) =
      (g₁ - g₂) • (fun p ↦ f (v₁ p)) + g₂ • (fun p ↦ f (v₁ p) - f (v₂ p)) := by
    ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hnorm_fv₁ : discL2Norm h (fun p ↦ f (v₁ p)) ≤ F₀ * ((M : ℝ) * h) := by
    calc discL2Norm h (fun p ↦ f (v₁ p))
        ≤ discL2Norm h (fun _ ↦ F₀) := discL2Norm_le_of_pointwise_abs_le h fun p ↦ by
          rw [abs_of_nonneg hF₀]
          exact abs_le_c0NormOn hf_cont (abs_le.mp ((abs_apply_le_discLinfNorm v₁ p).trans hv₁))
      _ = F₀ * ((M : ℝ) * h) := by rw [discL2Norm_const hh F₀, abs_of_nonneg hF₀]
  have hf_lip : ∀ x ∈ Set.Icc (-β) β, ∀ y ∈ Set.Icc (-β) β, |f x - f y| ≤ L_f * |x - y| :=
    fun x hx y hy ↦ by
      simpa only [Real.norm_eq_abs] using (convex_Icc (-β) β).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hf.differentiable one_ne_zero z)
        (fun z hz ↦ by simpa only [Real.norm_eq_abs] using
          abs_le_c0NormOn (hf.continuous_deriv le_rfl).continuousOn hz) hy hx
  have hnorm_fdiff : discL2Norm h (fun p ↦ f (v₁ p) - f (v₂ p)) ≤ L_f * discL2Norm h (v₁ - v₂) := by
    calc discL2Norm h (fun p ↦ f (v₁ p) - f (v₂ p))
        ≤ discL2Norm h (L_f • (v₁ - v₂)) := discL2Norm_le_of_pointwise_abs_le h fun p ↦ by
          rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_nonneg hL_f]
          exact hf_lip _ (abs_le.mp ((abs_apply_le_discLinfNorm v₁ p).trans hv₁))
            _ (abs_le.mp ((abs_apply_le_discLinfNorm v₂ p).trans hv₂))
      _ = L_f * discL2Norm h (v₁ - v₂) := by rw [discL2Norm_smul, abs_of_nonneg hL_f]
  have hr₂_B : r₂ ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd) :=
    ⟨(min_le_left _ _).trans hr₂.1, hr₂.2.trans (le_max_left _ _)⟩
  have hE₂_B : bulkEnergy h F v₂ ∈ Set.Icc (min S_min (-E_bd)) (max S_max E_bd) :=
    ⟨(min_le_right _ _).trans (hE_mem v₂ hv₂).1, (hE_mem v₂ hv₂).2.trans (le_max_right _ _)⟩
  have hg₂_le : |g₂| ≤ G_bd := by
    have hE₂_pos : 0 < σ (bulkEnergy h F v₂) := hσ_pos _
    rw [show g₂ = σ r₂ / σ (bulkEnergy h F v₂) by rfl, abs_div, abs_of_pos hE₂_pos]
    exact (div_le_div_of_nonneg_right (hB_bd _ hr₂_B).2.1 hE₂_pos.le).trans
      (div_le_div_of_nonneg_left hσ_max hσ_min (hB_bd _ hE₂_B).1)
  have htri : discL2Norm h (fun p ↦ g₁ * f (v₁ p) - g₂ * f (v₂ p)) ≤
      |g₁ - g₂| * (F₀ * ((M : ℝ) * h)) + G_bd * (L_f * discL2Norm h (v₁ - v₂)) := by
    rw [hsplit]
    refine (discL2Norm_add_le h _ _).trans ?_
    rw [discL2Norm_smul, discL2Norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hnorm_fv₁ (abs_nonneg _))
      (mul_le_mul hg₂_le hnorm_fdiff (discL2Norm_nonneg _ _) (div_nonneg hσ_max hσ_min.le))
  have hC_u_le : C_u ≤ C_g := (le_max_left _ _).trans (le_max_right _ _)
  have hC_s_le : C_s ≤ C_g := (le_max_right _ _).trans (le_max_right _ _)
  calc discL2Norm h (fun p ↦ g₁ * f (v₁ p) - g₂ * f (v₂ p))
      ≤ C_r * (discL2Norm h (v₁ - v₂) + |r₁ - r₂|) * (F₀ * ((M : ℝ) * h)) +
          G_bd * (L_f * discL2Norm h (v₁ - v₂)) :=
        htri.trans (add_le_add (mul_le_mul_of_nonneg_right
          (hratio v₁ v₂ r₁ r₂ hv₁ hv₂ hr₁ hr₂) (by positivity)) le_rfl)
    _ = C_u * discL2Norm h (v₁ - v₂) + C_s * |r₁ - r₂| := by simp only [C_u, C_s]; ring
    _ ≤ C_g * (discL2Norm h (v₁ - v₂) + |r₁ - r₂|) := by
        nlinarith [discL2Norm_nonneg h (v₁ - v₂), abs_nonneg (r₁ - r₂)]

end SAVLipschitz

/-! ### 3. Matrix Duhamel Formula and Discrete-$L^2$ Bochner Integral Bounds -/

section DuhamelAndIntegrals

/-- Exact integral representation for constant forcing:
$\int_0^\tau e^{-(\tau - \theta) L} c \, d\theta = \tau \varphi_1(-\tau L) c$. -/
theorem duhamel_const_forcing_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (τ : ℝ) (c : ι → ℝ) :
    ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ c =
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ c) := by
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, one_smul,
    pow_one, zero_add, smul_neg, neg_smul] using duhamelMonomialIntegral_eq (-L) 0 τ c

private lemma continuous_exp_neg_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (τ : ℝ) :
    Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L) := by
  open scoped Matrix.Norms.Operator in
  exact (differentiable_exp_smul_const ℝ L).continuous.comp
    (continuous_const.sub continuous_id).neg

/-- Local variation-of-constants (Duhamel) identity on $[0, \tau]$ ($\tau \ge 0$): if $z$ satisfies
$z'(\theta) = -L z(\theta) + q(\theta)$ for all $\theta \in [0, \tau]$ with $q$ continuous on
$[0, \tau]$, then
$z(\tau) = e^{-\tau L} z(0) + \int_0^\tau e^{-(\tau - \theta) L} q(\theta)\,d\theta$. -/
theorem duhamel_step_of_hasDerivAt_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {z q : ℝ → ι → ℝ}
    (hq : ContinuousOn q (Set.Icc 0 τ))
    (hz : ∀ θ ∈ Set.Icc 0 τ, HasDerivAt z (-(L *ᵥ z θ) + q θ) θ) :
    z τ = NormedSpace.exp (-τ • L) *ᵥ z 0 +
      ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ q θ := by
  let G : ℝ → ι → ℝ := fun θ ↦ NormedSpace.exp ((θ - τ) • L) *ᵥ z θ
  let integrand : ℝ → ι → ℝ := fun θ ↦ NormedSpace.exp (-(τ - θ) • L) *ᵥ q θ
  have hG_deriv : ∀ θ ∈ Set.Icc 0 τ, HasDerivAt G (integrand θ) θ := by
    intro θ hθ
    open scoped Matrix.Norms.Operator in
    have hA_deriv := (hasDerivAt_exp_smul_const L (θ - τ)).scomp θ ((hasDerivAt_id θ).sub_const τ)
    have hz_θ := (hasDerivAt_pi.mp (hz θ hθ))
    rw [hasDerivAt_pi]; intro i
    simp only [G, Matrix.mulVec, dotProduct]
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ j : ι, NormedSpace.exp ((s - τ) • L) i j * z s j)
        (∑ j : ι, (((1 : ℝ) • (NormedSpace.exp ((θ - τ) • L) * L)) i j * z θ j +
          NormedSpace.exp ((θ - τ) • L) i j * (-(L *ᵥ z θ) + q θ) j)) θ := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      open scoped Matrix.Norms.Operator in
      let e : Matrix ι ι ℝ →L[ℝ] ℝ :=
        { toLinearMap :=
            { toFun := fun A ↦ A i j
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl },
          cont := continuous_id.matrix_elem i j }
      exact (e.hasFDerivAt.comp_hasDerivAt θ hA_deriv).mul (hz_θ j)
    refine hsum.congr_deriv ?_
    simp only [one_smul]
    have h1 : ∑ j : ι, (NormedSpace.exp ((θ - τ) • L) * L) i j * z θ j =
        (NormedSpace.exp ((θ - τ) • L) *ᵥ (L *ᵥ z θ)) i := by rw [Matrix.mulVec_mulVec]; rfl
    have h2 : ∑ j : ι, NormedSpace.exp ((θ - τ) • L) i j * (-(L *ᵥ z θ) + q θ) j =
        (NormedSpace.exp ((θ - τ) • L) *ᵥ (-(L *ᵥ z θ) + q θ)) i := rfl
    rw [Finset.sum_add_distrib, h1, h2, ← Pi.add_apply, ← Matrix.mulVec_add, add_neg_cancel_left]
    simp only [integrand, neg_sub]
  have hint_cont : ContinuousOn integrand (Set.Icc 0 τ) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_exp_neg_sub_smul L τ).matrix_elem i j).continuousOn.mul
      ((continuous_apply j).comp_continuousOn hq)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ
    (fun θ hθ ↦ (hG_deriv θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ hG_deriv θ (Set.Ioo_subset_Icc_self hθ))
    (hint_cont.intervalIntegrable_of_Icc hτ)
  have hG0 : G 0 = NormedSpace.exp (-τ • L) *ᵥ z 0 := by simp [G]
  have hGτ : G τ = z τ := by simp [G]
  rw [hGτ, hG0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

section GridIntegrals

variable {M : ℕ} [NeZero M]

/-- Commutation of `discInner h v` with interval integration in the second slot. -/
theorem discInner_intervalIntegral_right (h : ℝ) (v : ZMod M × ZMod M → ℝ)
    {w : ℝ → ZMod M × ZMod M → ℝ} {a b : ℝ} (hw : IntervalIntegrable w volume a b) :
    discInner h v (∫ θ in a..b, w θ) = ∫ θ in a..b, discInner h v (w θ) := by
  let T : (ZMod M × ZMod M → ℝ) →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun u ↦ discInner h v u
          map_add' := fun u₁ u₂ ↦ discInner_add_right h v u₁ u₂
          map_smul' := fun c u ↦ discInner_smul_right h c v u },
      cont := by
        simp_rw [discInner_def]
        exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
          continuous_const.mul (continuous_apply p)) }
  exact (T.intervalIntegral_comp_comm hw).symm

private lemma intervalIntegrable_discL2Norm {h a b : ℝ} {q : ℝ → ZMod M × ZMod M → ℝ}
    (hq : IntervalIntegrable q volume a b) :
    IntervalIntegrable (fun θ ↦ discL2Norm h (q θ)) volume a b := by
  let e : (ZMod M × ZMod M → ℝ) ≃L[ℝ] EuclideanSpace ℝ (ZMod M × ZMod M) :=
    (EuclideanSpace.equiv (ZMod M × ZMod M) ℝ).symm
  have hq_lp : IntervalIntegrable (fun θ ↦ WithLp.toLp 2 (q θ)) volume a b :=
    ⟨e.toContinuousLinearMap.integrable_comp hq.1, e.toContinuousLinearMap.integrable_comp hq.2⟩
  have heq : (fun θ ↦ discL2Norm h (q θ)) = fun θ ↦ |h| * ‖WithLp.toLp 2 (q θ)‖ :=
    funext fun θ ↦ discL2Norm_eq_abs_mul_euclideanNorm h (q θ)
  rw [heq]
  exact hq_lp.norm.const_mul |h|

/-- Triangle inequality for `discL2Norm` of an interval integral when `0 ≤ h` and `a ≤ b`. -/
theorem discL2Norm_intervalIntegral_le {h a b : ℝ} (hh : 0 ≤ h) (hab : a ≤ b)
    {q : ℝ → ZMod M × ZMod M → ℝ} (hq : IntervalIntegrable q volume a b) :
    discL2Norm h (∫ θ in a..b, q θ) ≤ ∫ θ in a..b, discL2Norm h (q θ) := by
  let e : (ZMod M × ZMod M → ℝ) ≃L[ℝ] EuclideanSpace ℝ (ZMod M × ZMod M) :=
    (EuclideanSpace.equiv (ZMod M × ZMod M) ℝ).symm
  have hcomm : WithLp.toLp 2 (∫ θ in a..b, q θ) = ∫ θ in a..b, WithLp.toLp 2 (q θ) :=
    (e.toContinuousLinearMap.intervalIntegral_comp_comm hq).symm
  rw [discL2Norm_eq_mul_euclideanNorm hh, hcomm]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun θ ↦ WithLp.toLp 2 (q θ)) (μ := volume) hab
  calc h * ‖∫ θ in a..b, WithLp.toLp 2 (q θ)‖
      ≤ h * ∫ θ in a..b, ‖WithLp.toLp 2 (q θ)‖ := mul_le_mul_of_nonneg_left hnorm hh
    _ = ∫ θ in a..b, h * ‖WithLp.toLp 2 (q θ)‖ := (intervalIntegral.integral_const_mul h _).symm
    _ = ∫ θ in a..b, discL2Norm h (q θ) :=
        intervalIntegral.integral_congr fun θ _ ↦ (discL2Norm_eq_mul_euclideanNorm hh (q θ)).symm

/-- Uniform bound on `discL2Norm` of an interval integral on $[a, b]$. -/
theorem discL2Norm_intervalIntegral_le_of_norm_le {h a b C : ℝ} (hh : 0 ≤ h) (hab : a ≤ b)
    {q : ℝ → ZMod M × ZMod M → ℝ} (hq : IntervalIntegrable q volume a b)
    (hC : ∀ θ ∈ Set.Icc a b, discL2Norm h (q θ) ≤ C) :
    discL2Norm h (∫ θ in a..b, q θ) ≤ (b - a) * C := by
  have hmono := intervalIntegral.integral_mono_on hab (intervalIntegrable_discL2Norm hq)
    intervalIntegrable_const hC
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (discL2Norm_intervalIntegral_le hh hab hq).trans hmono

private lemma intervalIntegrable_exp_neg_sub_smul_mulVec
    (L : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {R : ℝ → ZMod M × ZMod M → ℝ} (hR_cont : ContinuousOn R (Set.Icc 0 τ)) :
    IntervalIntegrable (fun θ ↦ NormedSpace.exp (-(τ - θ) • L) *ᵥ R θ) volume 0 τ := by
  have hcont : ContinuousOn (fun θ ↦ NormedSpace.exp (-(τ - θ) • L) *ᵥ R θ) (Set.Icc 0 τ) :=
    continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum _ fun q _ ↦
      ((continuous_exp_neg_sub_smul L τ).matrix_elem p q).continuousOn.mul
        ((continuous_apply q).comp_continuousOn hR_cont)
  exact hcont.intervalIntegrable_of_Icc hτ

/-- Bound $\left\| \int_0^\tau e^{-(\tau - \theta) L} R(\theta)\, d\theta \right\| \le \tau C$ when
$L$ is positive semidefinite and $\|R(\theta)\| \le C$ on $[0, \tau]$. -/
theorem discL2Norm_intervalIntegral_exp_neg_smul_mulVec_le {h τ C : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ)
    {L : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ} (hL : L.PosSemidef)
    {R : ℝ → ZMod M × ZMod M → ℝ} (hR_cont : ContinuousOn R (Set.Icc 0 τ))
    (hR : ∀ θ ∈ Set.Icc 0 τ, discL2Norm h (R θ) ≤ C) :
    discL2Norm h (∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ R θ) ≤ τ * C := by
  have hint := discL2Norm_intervalIntegral_le_of_norm_le (C := C) hh hτ
    (intervalIntegrable_exp_neg_sub_smul_mulVec L hτ hR_cont) fun θ hθ ↦ by
    have hexp_le := l2_opNorm_exp_neg_smul_le_one hL (sub_nonneg.mpr hθ.2)
    calc discL2Norm h (NormedSpace.exp (-(τ - θ) • L) *ᵥ R θ)
        ≤ (open scoped Matrix.Norms.L2Operator in ‖NormedSpace.exp (-(τ - θ) • L)‖) *
            discL2Norm h (R θ) := discL2Norm_mulVec_le_l2OpNorm h _ _
      _ ≤ 1 * C := mul_le_mul hexp_le (hR θ hθ) (discL2Norm_nonneg _ _) zero_le_one
      _ = C := one_mul C
  exact hint.trans_eq (by ring)

/-- Bound
$\left\| (I + \tau L) \int_0^\tau e^{-(\tau - \theta) L} R(\theta)\, d\theta \right\| \le 2 \tau C$
when $L \succeq 0$, $\sigma(L) \subseteq (-\infty, M_h]$, $\tau M_h \le 1$, and
$\|R(\theta)\| \le C$ on $[0, \tau]$. -/
theorem discL2Norm_one_add_smul_mulVec_intervalIntegral_exp_neg_smul_mulVec_le
    {h τ M_h C : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hM_h : 0 ≤ M_h) (hτM : τ * M_h ≤ 1)
    {L : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ} (hL : L.PosSemidef)
    (hspec : ∀ μ ∈ spectrum ℝ L, μ ≤ M_h)
    {R : ℝ → ZMod M × ZMod M → ℝ} (hR_cont : ContinuousOn R (Set.Icc 0 τ))
    (hR : ∀ θ ∈ Set.Icc 0 τ, discL2Norm h (R θ) ≤ C) :
    discL2Norm h ((1 + τ • L) *ᵥ
        ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ R θ) ≤ 2 * τ * C := by
  have hQ : (open scoped Matrix.Norms.L2Operator in ‖1 + τ • L‖) ≤ 2 :=
    (l2_opNorm_one_add_smul_le hL hM_h hspec hτ).trans (by linarith)
  have hint := discL2Norm_intervalIntegral_exp_neg_smul_mulVec_le hh hτ hL hR_cont hR
  calc discL2Norm h ((1 + τ • L) *ᵥ ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ R θ)
      ≤ (open scoped Matrix.Norms.L2Operator in ‖1 + τ • L‖) *
          discL2Norm h (∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ R θ) :=
        discL2Norm_mulVec_le_l2OpNorm h _ _
    _ ≤ 2 * (τ * C) := mul_le_mul hQ hint (discL2Norm_nonneg _ _) (by norm_num)
    _ = 2 * τ * C := by ring

/-- Bound
$\left\| \int_0^\tau (e^{-(\tau - \theta) L} - I) R(\theta)\, d\theta \right\| \le
\frac{1}{2} M_h C \tau^2$
when $L \succeq 0$, $\sigma(L) \subseteq (-\infty, M_h]$, and $\|R(\theta)\| \le C$ on $[0, \tau]$.
-/
theorem discL2Norm_intervalIntegral_exp_neg_smul_sub_one_mulVec_le
    {h τ M_h C : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hM_h : 0 ≤ M_h)
    {L : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ} (hL : L.PosSemidef)
    (hspec : ∀ μ ∈ spectrum ℝ L, μ ≤ M_h)
    {R : ℝ → ZMod M × ZMod M → ℝ} (hR_cont : ContinuousOn R (Set.Icc 0 τ))
    (hR : ∀ θ ∈ Set.Icc 0 τ, discL2Norm h (R θ) ≤ C) :
    discL2Norm h (∫ θ in (0 : ℝ)..τ, (NormedSpace.exp (-(τ - θ) • L) - 1) *ᵥ R θ) ≤
      (1 / 2 : ℝ) * M_h * C * τ ^ 2 := by
  let f : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦ (NormedSpace.exp (-(τ - θ) • L) - 1) *ᵥ R θ
  have hcont : ContinuousOn f (Set.Icc 0 τ) := by
    refine continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum Finset.univ fun q _ ↦ ?_
    exact (((continuous_exp_neg_sub_smul L τ).sub continuous_const).matrix_elem p q).continuousOn
      |>.mul ((continuous_apply q).comp_continuousOn hR_cont)
  have hint_integrable : IntervalIntegrable f volume 0 τ := hcont.intervalIntegrable_of_Icc hτ
  have hpt : ∀ θ ∈ Set.Icc 0 τ,
      discL2Norm h ((NormedSpace.exp (-(τ - θ) • L) - 1) *ᵥ R θ) ≤ (M_h * C) * (τ - θ) := by
    intro θ hθ
    have hexp_le := l2_opNorm_exp_neg_smul_sub_one_le hL hM_h hspec (sub_nonneg.mpr hθ.2)
    calc discL2Norm h ((NormedSpace.exp (-(τ - θ) • L) - 1) *ᵥ R θ)
        ≤ (open scoped Matrix.Norms.L2Operator in
            ‖NormedSpace.exp (-(τ - θ) • L) - 1‖) * discL2Norm h (R θ) :=
          discL2Norm_mulVec_le_l2OpNorm h _ _
      _ ≤ ((τ - θ) * M_h) * C := mul_le_mul hexp_le (hR θ hθ) (discL2Norm_nonneg _ _)
          (mul_nonneg (sub_nonneg.mpr hθ.2) hM_h)
      _ = (M_h * C) * (τ - θ) := by ring
  have hmono := intervalIntegral.integral_mono_on hτ (intervalIntegrable_discL2Norm hint_integrable)
    (Continuous.intervalIntegrable (by fun_prop) 0 τ) hpt
  have hint_lin : ∫ θ in (0 : ℝ)..τ, (M_h * C) * (τ - θ) = (1 / 2 : ℝ) * M_h * C * τ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ -(M_h * C) / 2 * (τ - θ) ^ 2)
      (fun θ _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ τ - s) (-1) θ := (hasDerivAt_id θ).const_sub τ
        have h2 : HasDerivAt (fun s : ℝ ↦ (τ - s) ^ 2) (2 * (τ - θ) ^ 1 * (-1)) θ := h1.pow 2
        exact (h2.const_mul (-(M_h * C) / 2)).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
    ring
  rw [hint_lin] at hmono
  exact (discL2Norm_intervalIntegral_le hh hτ hint_integrable).trans hmono

end GridIntegrals

end DuhamelAndIntegrals

/-! ### 4. Shared One-Step Energy-Norm Error Inequalities -/

section OneStepErrors

variable {M : ℕ} [NeZero M]

/-- Positive semidefiniteness and spectral upper bound for the stabilized GSAV linear operator
$L = a I - \varepsilon^2 \Delta_h$ when $a \ge 0$. -/
theorem gsavLinearOp_posSemidef_and_spectrum_le (h ε : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    let L : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
      a • 1 - ε ^ 2 • discreteLaplacian M h
    L.PosSemidef ∧ ∀ μ ∈ spectrum ℝ L, μ ≤ a + ε ^ 2 * (8 / h ^ 2) := by
  intro L
  have hL_psd : L.PosSemidef := by
    have h1 : (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul ha
    have h2 : (ε ^ 2 • (-discreteLaplacian M h)).PosSemidef :=
      (posSemidef_neg_discreteLaplacian M h).smul (sq_nonneg ε)
    simpa only [L, smul_neg, sub_eq_add_neg] using h1.add h2
  refine ⟨hL_psd, fun μ hμ ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hL_psd.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hμ
  open scoped Matrix.Norms.L2Operator in
  have hnorm_eig : ‖hL_psd.isHermitian.eigenvalues‖ = ‖L‖ := by
    conv_rhs => rw [hL_psd.isHermitian.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal, RCLike.ofReal_real_eq_id,
      Function.id_comp]
  have heig_le : hL_psd.isHermitian.eigenvalues p ≤ ‖L‖ := by
    rw [← hnorm_eig]
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hL_psd.isHermitian.eigenvalues p)
  have hL_norm : ‖L‖ ≤ a + ε ^ 2 * (8 / h ^ 2) := by
    rw [show L = a • 1 + (-ε ^ 2) • discreteLaplacian M h by
      simp only [L, sub_eq_add_neg, neg_smul]]
    calc ‖a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
            (-ε ^ 2) • discreteLaplacian M h‖
        ≤ ‖a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ)‖ +
            ‖(-ε ^ 2) • discreteLaplacian M h‖ := norm_add_le _ _
      _ = a * 1 + |-ε ^ 2| * ‖discreteLaplacian M h‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, norm_one]
      _ ≤ a * 1 + ε ^ 2 * (8 / h ^ 2) := by
          rw [abs_neg, abs_of_nonneg (sq_nonneg ε)]
          gcongr
          exact l2_opNorm_discreteLaplacian_le M h
      _ = a + ε ^ 2 * (8 / h ^ 2) := by ring
  exact heig_le.trans hL_norm

/-- Shared one-step $u$-error energy-norm inequality for GSAV-EI1 and GSAV-EI2:
from $e_1 = e^{-\tau L} e_0 + \tau \varphi_1(-\tau L) \Delta N - \mathrm{res}$ with
$L = a I - \varepsilon^2 \Delta_h$, $0 \le a_{\mathrm{lo}} \le a$,
$a + \varepsilon^2 (8 / h^2) \le M_h$, $\tau M_h \le 1$, and
$\|(I + \tau L)\mathrm{res}\| \le 2 \tau r_{\mathrm{bd}}$, we obtain
$a_{\mathrm{lo}} (\|e_1\|^2 - \|e_0\|^2) + \frac{\tau}{2} \|\delta\|^2 \le
(8 M_h^2 + 8 a_{\mathrm{lo}}^2) \tau \|e_0\|^2 + 8 \tau \|\Delta N\|^2 + 8 \tau r_{\mathrm{bd}}^2$,
where $\delta = \tau^{-1}(e_1 - e_0)$. -/
theorem oneStep_u_error_energy_le {h ε τ a a_lo M_h r_bd : ℝ}
    (hτ : 0 < τ) (ha_lo : 0 ≤ a_lo) (ha : a_lo ≤ a)
    (hM_h : a + ε ^ 2 * (8 / h ^ 2) ≤ M_h) (hτM : τ * M_h ≤ 1)
    {e₀ e₁ dN res : ZMod M × ZMod M → ℝ}
    (heq : e₁ = NormedSpace.exp (-τ • (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ε ^ 2 • discreteLaplacian M h)) *ᵥ e₀ +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • (a • 1 - ε ^ 2 • discreteLaplacian M h)) *ᵥ dN) -
      res)
    (hres : discL2Norm h ((1 + τ • (a • 1 - ε ^ 2 • discreteLaplacian M h)) *ᵥ res) ≤
      2 * τ * r_bd) :
    let δ := τ⁻¹ • (e₁ - e₀)
    a_lo * discL2Norm h e₁ ^ 2 - a_lo * discL2Norm h e₀ ^ 2 +
        (τ / 2) * discL2Norm h δ ^ 2 ≤
      (8 * M_h ^ 2 + 8 * a_lo ^ 2) * τ * discL2Norm h e₀ ^ 2 +
        8 * τ * discL2Norm h dN ^ 2 + 8 * τ * r_bd ^ 2 := by
  intro δ
  set L : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ := a • 1 - ε ^ 2 • discreteLaplacian M h
  set Q : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ := 1 + τ • L
  have ha_nn : 0 ≤ a := ha_lo.trans ha
  obtain ⟨hL_psd, hspec0⟩ := gsavLinearOp_posSemidef_and_spectrum_le (M := M) h ε ha_nn
  have hspec : ∀ μ ∈ spectrum ℝ L, μ ≤ M_h := fun μ hμ ↦ (hspec0 μ hμ).trans hM_h
  have hM_h_nn : 0 ≤ M_h := (add_nonneg ha_nn (by positivity)).trans hM_h
  have hQ_eq : Q *ᵥ (e₁ - e₀) =
      (Q * (NormedSpace.exp (-τ • L) - 1)) *ᵥ e₀ +
        τ • ((Q * NumericalAnalysis.phiSeries 1 (-τ • L)) *ᵥ dN) - Q *ᵥ res := by
    rw [Matrix.mulVec_sub, heq]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec]; abel
  have hdiff_eq : e₁ - e₀ = τ • δ := by
    dsimp only [δ]; rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  have hlhs_expand : discInner h (Q *ᵥ (e₁ - e₀)) δ =
      τ * discL2Norm h δ ^ 2 + a * discL2Norm h (e₁ - e₀) ^ 2 +
        ε ^ 2 * (h ^ 2 * ((e₁ - e₀) ⬝ᵥ ((-discreteLaplacian M h) *ᵥ (e₁ - e₀)))) := by
    have hQv : Q *ᵥ (e₁ - e₀) = (e₁ - e₀) + (τ * a) • (e₁ - e₀) +
        (τ * ε ^ 2) • ((-discreteLaplacian M h) *ᵥ (e₁ - e₀)) := by
      simp only [Q, L, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
        Matrix.neg_mulVec, smul_sub, smul_smul, smul_neg]; abel
    rw [hQv, discInner_add_left, discInner_add_left, discInner_smul_left, discInner_smul_left]
    have h1 : discInner h (e₁ - e₀) δ = τ * discL2Norm h δ ^ 2 := by
      rw [hdiff_eq, discInner_smul_left, discL2Norm_sq]
    have h2 : τ * a * (τ * discL2Norm h δ ^ 2) = a * discL2Norm h (e₁ - e₀) ^ 2 := by
      calc τ * a * (τ * discL2Norm h δ ^ 2)
          = a * (|τ| * discL2Norm h δ) ^ 2 := by rw [abs_of_pos hτ]; ring
        _ = a * discL2Norm h (τ • δ) ^ 2 := by rw [← discL2Norm_smul]
        _ = a * discL2Norm h (e₁ - e₀) ^ 2 := by rw [← hdiff_eq]
    have h3 : τ * ε ^ 2 * discInner h ((-discreteLaplacian M h) *ᵥ (e₁ - e₀)) δ =
        ε ^ 2 * (h ^ 2 * ((e₁ - e₀) ⬝ᵥ ((-discreteLaplacian M h) *ᵥ (e₁ - e₀)))) := by
      dsimp only [δ]; rw [discInner_smul_right, discInner_comm, discInner_eq_h_sq_mul_dotProduct]
      field_simp [hτ.ne']
    rw [h1, h2, h3]
  have hlhs_ge : (7 * τ / 8) * discL2Norm h δ ^ 2 + a_lo * discL2Norm h e₁ ^ 2 -
      a_lo * discL2Norm h e₀ ^ 2 - 8 * a_lo ^ 2 * τ * discL2Norm h e₀ ^ 2 ≤
      discInner h (Q *ᵥ (e₁ - e₀)) δ := by
    have hlap_nn : 0 ≤ ε ^ 2 * (h ^ 2 * ((e₁ - e₀) ⬝ᵥ ((-discreteLaplacian M h) *ᵥ (e₁ - e₀)))) :=
      mul_nonneg (sq_nonneg ε) (mul_nonneg (sq_nonneg h)
        ((posSemidef_neg_discreteLaplacian M h).dotProduct_mulVec_nonneg (e₁ - e₀)))
    have hpol : discL2Norm h (e₁ - e₀) ^ 2 =
        discL2Norm h e₁ ^ 2 - discL2Norm h e₀ ^ 2 - 2 * τ * discInner h e₀ δ := by
      have hsub := discL2Norm_sub_sq_identity h e₁ e₀
      have h1 : discInner h e₁ (e₁ - e₀) =
          discInner h e₀ (e₁ - e₀) + discL2Norm h (e₁ - e₀) ^ 2 := by
        nth_rw 1 [show e₁ = e₀ + (e₁ - e₀) by abel]
        rw [discInner_add_left, discL2Norm_sq]
      have h2 : discInner h e₀ (e₁ - e₀) = τ * discInner h e₀ δ := by
        rw [hdiff_eq, discInner_smul_right]
      linarith
    have hyoung : 2 * a_lo * τ * discInner h e₀ δ ≤
        (τ / 8) * discL2Norm h δ ^ 2 + 8 * a_lo ^ 2 * τ * discL2Norm h e₀ ^ 2 := by
      have hcs : 2 * a_lo * τ * discInner h e₀ δ ≤
          2 * a_lo * τ * (discL2Norm h e₀ * discL2Norm h δ) :=
        mul_le_mul_of_nonneg_left (discInner_le_discL2Norm_mul h e₀ δ) (by positivity)
      nlinarith [mul_nonneg hτ.le (sq_nonneg (discL2Norm h δ - 8 * a_lo * discL2Norm h e₀)), hcs]
    have ha_diff : a_lo * discL2Norm h (e₁ - e₀) ^ 2 ≤ a * discL2Norm h (e₁ - e₀) ^ 2 :=
      mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    nlinarith
  have hrhs_le : discInner h (Q *ᵥ (e₁ - e₀)) δ ≤
      8 * τ * discL2Norm h dN ^ 2 + 8 * M_h ^ 2 * τ * discL2Norm h e₀ ^ 2 + 8 * τ * r_bd ^ 2 +
        (3 * τ / 8) * discL2Norm h δ ^ 2 := by
    rw [hQ_eq, discInner_sub_left, discInner_add_left, discInner_smul_left]
    have ht1 : τ * discInner h ((Q * NumericalAnalysis.phiSeries 1 (-τ • L)) *ᵥ dN) δ ≤
        8 * τ * discL2Norm h dN ^ 2 + (τ / 8) * discL2Norm h δ ^ 2 := by
      have hnorm : discL2Norm h ((Q * NumericalAnalysis.phiSeries 1 (-τ • L)) *ᵥ dN) ≤
          2 * discL2Norm h dN :=
        (discL2Norm_mulVec_le_l2OpNorm h _ _).trans (mul_le_mul_of_nonneg_right
          (l2_opNorm_one_add_smul_mul_phiSeries_one_le_two hL_psd hτ.le) (discL2Norm_nonneg _ _))
      have hprod : discInner h ((Q * NumericalAnalysis.phiSeries 1 (-τ • L)) *ᵥ dN) δ ≤
          2 * discL2Norm h dN * discL2Norm h δ :=
        (discInner_le_discL2Norm_mul h _ _).trans
          (mul_le_mul_of_nonneg_right hnorm (discL2Norm_nonneg _ _))
      nlinarith [mul_nonneg hτ.le (sq_nonneg (discL2Norm h δ - 8 * discL2Norm h dN)),
        mul_le_mul_of_nonneg_left hprod hτ.le]
    have ht2 : discInner h ((Q * (NormedSpace.exp (-τ • L) - 1)) *ᵥ e₀) δ ≤
        8 * M_h ^ 2 * τ * discL2Norm h e₀ ^ 2 + (τ / 8) * discL2Norm h δ ^ 2 := by
      open scoped Matrix.Norms.L2Operator in
      have hQ_op : ‖Q‖ ≤ 2 :=
        (l2_opNorm_one_add_smul_le hL_psd hM_h_nn hspec hτ.le).trans (by linarith)
      have hexp_op := l2_opNorm_exp_neg_smul_sub_one_le hL_psd hM_h_nn hspec hτ.le
      have hnorm : discL2Norm h ((Q * (NormedSpace.exp (-τ • L) - 1)) *ᵥ e₀) ≤
          2 * M_h * τ * discL2Norm h e₀ := by
        rw [← Matrix.mulVec_mulVec]
        calc discL2Norm h (Q *ᵥ ((NormedSpace.exp (-τ • L) - 1) *ᵥ e₀))
            ≤ (open scoped Matrix.Norms.L2Operator in ‖Q‖) *
                discL2Norm h ((NormedSpace.exp (-τ • L) - 1) *ᵥ e₀) :=
              discL2Norm_mulVec_le_l2OpNorm h _ _
          _ ≤ 2 * ((τ * M_h) * discL2Norm h e₀) := mul_le_mul hQ_op
              ((discL2Norm_mulVec_le_l2OpNorm h _ _).trans (mul_le_mul_of_nonneg_right hexp_op
                (discL2Norm_nonneg _ _))) (discL2Norm_nonneg _ _) (by norm_num)
          _ = 2 * M_h * τ * discL2Norm h e₀ := by ring
      have hprod := (discInner_le_discL2Norm_mul h
          ((Q * (NormedSpace.exp (-τ • L) - 1)) *ᵥ e₀) δ).trans
        (mul_le_mul_of_nonneg_right hnorm (discL2Norm_nonneg _ _))
      nlinarith [mul_nonneg hτ.le (sq_nonneg (discL2Norm h δ - 8 * M_h * discL2Norm h e₀))]
    have ht3 : -discInner h (Q *ᵥ res) δ ≤ 8 * τ * r_bd ^ 2 + (τ / 8) * discL2Norm h δ ^ 2 := by
      have hprod := ((neg_le_abs _).trans (abs_discInner_le h (Q *ᵥ res) δ)).trans
        (mul_le_mul_of_nonneg_right hres (discL2Norm_nonneg _ _))
      nlinarith [mul_nonneg hτ.le (sq_nonneg (discL2Norm h δ - 8 * r_bd))]
    linarith
  linarith

/-- One-step scalar $s$-error quadratic inequality: if
$|s_1 - s_0| \le \tau (a_{\mathrm{bd}} + b_{\mathrm{bd}} \mathrm{norm}_\delta + \mathrm{abs}_{R_s})$
with $\tau, a_{\mathrm{bd}}, b_{\mathrm{bd}}, \mathrm{norm}_\delta, \mathrm{abs}_{R_s} \ge 0$, then
$s_1^2 - s_0^2 \le \tau (2 + 2 b_{\mathrm{bd}}^2) s_1^2 + \tau a_{\mathrm{bd}}^2 +
\frac{\tau}{2} \mathrm{norm}_\delta^2 + \tau \mathrm{abs}_{R_s}^2$. -/
theorem oneStep_s_error_sq_sub_sq_le {s₀ s₁ τ a_bd b_bd norm_δ abs_Rs : ℝ}
    (hτ : 0 ≤ τ) (hdiff : |s₁ - s₀| ≤ τ * (a_bd + b_bd * norm_δ + abs_Rs)) :
    s₁ ^ 2 - s₀ ^ 2 ≤
      τ * (2 + 2 * b_bd ^ 2) * s₁ ^ 2 + τ * a_bd ^ 2 + (τ / 2) * norm_δ ^ 2 + τ * abs_Rs ^ 2 := by
  have h1 : s₁ ^ 2 - s₀ ^ 2 + (s₁ - s₀) ^ 2 = 2 * s₁ * (s₁ - s₀) := by ring
  have h2 : 2 * s₁ * (s₁ - s₀) ≤ 2 * |s₁| * |s₁ - s₀| := by
    simpa only [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      le_abs_self (2 * (s₁ * (s₁ - s₀)))
  have hprod : s₁ ^ 2 - s₀ ^ 2 ≤
      2 * τ * |s₁| * a_bd + 2 * τ * |s₁| * (b_bd * norm_δ) + 2 * τ * |s₁| * abs_Rs := by
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * |s₁|)
    nlinarith [sq_nonneg (s₁ - s₀)]
  have hy1 : 2 * τ * |s₁| * a_bd ≤ τ * s₁ ^ 2 + τ * a_bd ^ 2 := by
    have hsq := mul_nonneg hτ (sq_nonneg (|s₁| - a_bd))
    rw [sub_sq, sq_abs] at hsq
    linarith
  have hy2 : 2 * τ * |s₁| * (b_bd * norm_δ) ≤
      τ * (2 * b_bd ^ 2) * s₁ ^ 2 + (τ / 2) * norm_δ ^ 2 := by
    have hsq := mul_nonneg (by linarith : 0 ≤ τ / 2) (sq_nonneg (2 * b_bd * |s₁| - norm_δ))
    rw [sub_sq, mul_pow, mul_pow, sq_abs] at hsq
    linarith
  have hy3 : 2 * τ * |s₁| * abs_Rs ≤ τ * s₁ ^ 2 + τ * abs_Rs ^ 2 := by
    have hsq := mul_nonneg hτ (sq_nonneg (|s₁| - abs_Rs))
    rw [sub_sq, sq_abs] at hsq
    linarith
  linarith

/-- Predictor $u$-error quadratic bound: when $L \succeq 0$ and $\tau \ge 0$,
$e_1 = e^{-\tau L} e_0 + \tau \varphi_1(-\tau L) \Delta N - \mathrm{res}$ implies
$\|e_1\|^2 + 4 \|e_1 - e_0\|^2 \le
51 \|e_0\|^2 + 15 \tau^2 \|\Delta N\|^2 + 15 \|\mathrm{res}\|^2$. -/
theorem predictor_u_error_sq_le {h τ : ℝ} (hτ : 0 ≤ τ)
    {L : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ} (hL : L.PosSemidef)
    {e₀ e₁ dN res : ZMod M × ZMod M → ℝ}
    (heq : e₁ = NormedSpace.exp (-τ • L) *ᵥ e₀ +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ dN) - res) :
    discL2Norm h e₁ ^ 2 + 4 * discL2Norm h (e₁ - e₀) ^ 2 ≤
      51 * discL2Norm h e₀ ^ 2 + 15 * τ ^ 2 * discL2Norm h dN ^ 2 + 15 * discL2Norm h res ^ 2 := by
  have hphi_norm : discL2Norm h (τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ dN)) ≤
      τ * discL2Norm h dN := by
    rw [discL2Norm_smul, abs_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left ((discL2Norm_mulVec_le_l2OpNorm h _ _).trans (by
      simpa using mul_le_mul_of_nonneg_right
        (l2_opNorm_phiSeries_one_neg_smul_le_one hL hτ) (discL2Norm_nonneg _ _))) hτ
  have he1_le : discL2Norm h e₁ ≤ discL2Norm h e₀ + τ * discL2Norm h dN + discL2Norm h res := by
    rw [heq]
    have h1 := (discL2Norm_sub_le h
        (NormedSpace.exp (-τ • L) *ᵥ e₀ + τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ dN))
        res).trans
      (add_le_add (discL2Norm_add_le h (NormedSpace.exp (-τ • L) *ᵥ e₀)
        (τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ dN))) le_rfl)
    have hexp : discL2Norm h (NormedSpace.exp (-τ • L) *ᵥ e₀) ≤ discL2Norm h e₀ :=
      (discL2Norm_mulVec_le_l2OpNorm h _ _).trans (by
        simpa using mul_le_mul_of_nonneg_right
          (l2_opNorm_exp_neg_smul_le_one hL hτ) (discL2Norm_nonneg _ _))
    linarith
  have hdiff_le : discL2Norm h (e₁ - e₀) ≤
      2 * discL2Norm h e₀ + τ * discL2Norm h dN + discL2Norm h res := by
    have hrew : e₁ - e₀ = (NormedSpace.exp (-τ • L) - 1) *ᵥ e₀ +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ dN) - res := by
      rw [heq, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    rw [hrew]
    have h1 := (discL2Norm_sub_le h
        ((NormedSpace.exp (-τ • L) - 1) *ᵥ e₀ +
          τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ dN)) res).trans
      (add_le_add (discL2Norm_add_le h ((NormedSpace.exp (-τ • L) - 1) *ᵥ e₀)
        (τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ dN))) le_rfl)
    have hexp : discL2Norm h ((NormedSpace.exp (-τ • L) - 1) *ᵥ e₀) ≤ 2 * discL2Norm h e₀ :=
      (discL2Norm_mulVec_le_l2OpNorm h _ _).trans (mul_le_mul_of_nonneg_right
        (l2_opNorm_exp_neg_smul_sub_one_le_two hL hτ) (discL2Norm_nonneg _ _))
    linarith
  have hsq1 := pow_le_pow_left₀ (discL2Norm_nonneg h e₁) he1_le 2
  have hsq2 := pow_le_pow_left₀ (discL2Norm_nonneg h (e₁ - e₀)) hdiff_le 2
  nlinarith [sq_nonneg (discL2Norm h e₀ - τ * discL2Norm h dN),
    sq_nonneg (discL2Norm h e₀ - discL2Norm h res),
    sq_nonneg (2 * discL2Norm h e₀ - τ * discL2Norm h dN),
    sq_nonneg (2 * discL2Norm h e₀ - discL2Norm h res),
    sq_nonneg (τ * discL2Norm h dN - discL2Norm h res)]

/-- Predictor $s$-error quadratic bound: if
$|s_1 - s_0| \le \tau a_{\mathrm{bd}} + b_{\mathrm{bd}} \mathrm{diff}_u + \tau \mathrm{abs}_{R_s}$,
then
$s_1^2 \le 4 s_0^2 + 16 \tau^2 a_{\mathrm{bd}}^2 + 16 b_{\mathrm{bd}}^2 \mathrm{diff}_u^2 +
16 \tau^2 \mathrm{abs}_{R_s}^2$. -/
theorem predictor_s_error_sq_le {s₀ s₁ τ a_bd b_bd diff_u abs_Rs : ℝ}
    (hdiff : |s₁ - s₀| ≤ τ * a_bd + b_bd * diff_u + τ * abs_Rs) :
    s₁ ^ 2 ≤ 4 * s₀ ^ 2 + 16 * τ ^ 2 * a_bd ^ 2 + 16 * b_bd ^ 2 * diff_u ^ 2 +
      16 * τ ^ 2 * abs_Rs ^ 2 := by
  have h1 : s₁ ^ 2 - s₀ ^ 2 + (s₁ - s₀) ^ 2 = 2 * s₁ * (s₁ - s₀) := by ring
  have h2 : 2 * s₁ * (s₁ - s₀) ≤ 2 * |s₁| * |s₁ - s₀| := by
    simpa only [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      le_abs_self (2 * (s₁ * (s₁ - s₀)))
  have hprod : s₁ ^ 2 - s₀ ^ 2 ≤
      2 * |s₁| * (τ * a_bd) + 2 * |s₁| * (b_bd * diff_u) + 2 * |s₁| * (τ * abs_Rs) := by
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * |s₁|)
    nlinarith [sq_nonneg (s₁ - s₀)]
  have hy1 : 2 * |s₁| * (τ * a_bd) ≤ (1 / 4 : ℝ) * s₁ ^ 2 + 4 * τ ^ 2 * a_bd ^ 2 := by
    have hsq := sq_nonneg ((1 / 2 : ℝ) * |s₁| - 2 * τ * a_bd)
    rw [sub_sq, mul_pow, mul_pow, sq_abs] at hsq
    linarith
  have hy2 : 2 * |s₁| * (b_bd * diff_u) ≤ (1 / 4 : ℝ) * s₁ ^ 2 + 4 * b_bd ^ 2 * diff_u ^ 2 := by
    have hsq := sq_nonneg ((1 / 2 : ℝ) * |s₁| - 2 * b_bd * diff_u)
    rw [sub_sq, mul_pow, mul_pow, sq_abs] at hsq
    linarith
  have hy3 : 2 * |s₁| * (τ * abs_Rs) ≤ (1 / 4 : ℝ) * s₁ ^ 2 + 4 * τ ^ 2 * abs_Rs ^ 2 := by
    have hsq := sq_nonneg ((1 / 2 : ℝ) * |s₁| - 2 * τ * abs_Rs)
    rw [sub_sq, mul_pow, mul_pow, sq_abs] at hsq
    linarith
  linarith

end OneStepErrors

/-! ### 5. Smooth-Function Taylor and Midpoint Quadrature Remainder Estimates -/

section SmoothTaylorAndMidpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- First-order Lipschitz bound on `[a, b]` for any `C¹` map `φ : ℝ → E`. -/
theorem exists_norm_sub_le_of_contDiffOn_one {a b : ℝ} (hab : a ≤ b) {φ : ℝ → E}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc a b)) :
    ∃ K₁ ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖φ y - φ x‖ ≤ K₁ * |y - x| := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, le_rfl, fun x hx y hy ↦ ?_⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx hy; simp [hx, hy]
  · obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)
    refine ⟨max K 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le
      (hφ.differentiableOn one_ne_zero) (fun z hz ↦ (hK z hz).trans (le_max_left _ _)) hx hy

/-- Symmetric $C^2$ first-order Taylor remainder estimate on $[a, b]$ ($a < b$) in any real Banach
space $E$: $\| \varphi(y) - (\varphi(x) + (y - x) \varphi'(x)) \| \le \frac{K_2}{2} (y - x)^2$. -/
theorem norm_taylor_two_le {a b K₂ : ℝ} (hab : a < b) {φ : ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b))
    (hK₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 φ (Set.Icc a b) t‖ ≤ K₂)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ‖φ y - (φ x + (y - x) • derivWithin φ (Set.Icc a b) x)‖ ≤ (K₂ / 2) * (y - x) ^ 2 := by
  have hud := uniqueDiffOn_Icc hab
  have hφ_diff := hφ.differentiableOn (by decide)
  have hφ'_cd : ContDiffOn ℝ 1 (derivWithin φ (Set.Icc a b)) (Set.Icc a b) :=
    hφ.derivWithin hud (m := 1) (by decide)
  have hφ'_diff := hφ'_cd.differentiableOn one_ne_zero
  have hφ''_cont := hφ.continuousOn_iteratedDerivWithin le_rfl hud
  have hφ''_eq : derivWithin (derivWithin φ (Set.Icc a b)) (Set.Icc a b) =
      iteratedDerivWithin 2 φ (Set.Icc a b) := by
    ext t; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hftc_le : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      ‖derivWithin φ (Set.Icc a b) v - derivWithin φ (Set.Icc a b) u‖ ≤ K₂ * (v - u) := by
    intro u v hu hv huv
    have hsub := Set.Icc_subset_Icc hu.1 hv.2
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hφ'_cd.continuousOn.mono hsub)
      (fun s hs ↦ by
        have hs_ioo : s ∈ Set.Ioo a b := ⟨hu.1.trans_lt hs.1, hs.2.trans_le hv.2⟩
        have hdw := (hφ'_diff s (Set.Ioo_subset_Icc_self hs_ioo)).hasDerivWithinAt
        rw [hφ''_eq] at hdw; exact hdw.hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2))
      ((hφ''_cont.mono hsub).intervalIntegrable_of_Icc huv)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := K₂)
      fun s hs ↦ hK₂ s (hsub (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le huv] using hs)))
    rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hle
  let F : ℝ → E := fun s ↦ φ s - (φ x + (s - x) • derivWithin φ (Set.Icc a b) x)
  let g : ℝ → E := fun s ↦ derivWithin φ (Set.Icc a b) s - derivWithin φ (Set.Icc a b) x
  have hF_cont : ContinuousOn F (Set.Icc a b) := hφ.continuousOn.sub
    (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).smul continuousOn_const))
  have hg_cont : ContinuousOn g (Set.Icc a b) := hφ'_cd.continuousOn.sub continuousOn_const
  have hF_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt F (g s) s := fun s hs ↦
    ((hφ_diff s (Set.Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).sub (by
      simpa using (((hasDerivAt_id s).sub_const x).smul_const
        (derivWithin φ (Set.Icc a b) x)).const_add (φ x))
  have hFx : F x = 0 := by simp [F]
  rcases le_total x y with hxy | hyx
  · have hsub := Set.Icc_subset_Icc hx.1 hy.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hF_cont.mono hsub)
      (fun s hs ↦ hF_deriv s ⟨hx.1.trans_lt hs.1, hs.2.trans_le hy.2⟩)
      ((hg_cont.mono hsub).intervalIntegrable_of_Icc hxy)
    rw [hFx, sub_zero] at hftc; change ‖F y‖ ≤ _; rw [← hftc]
    have hle : ‖∫ s in x..y, g s‖ ≤ ∫ s in x..y, K₂ * (s - x) :=
      intervalIntegral.norm_integral_le_of_norm_le hxy
        (Filter.Eventually.of_forall fun s hs ↦ hftc_le x s hx (hsub ⟨hs.1.le, hs.2⟩) hs.1.le)
        (Continuous.intervalIntegrable (by fun_prop) x y)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ (K₂ / 2) * (s - x) ^ 2)
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t - x) 1 s := (hasDerivAt_id s).sub_const x
        have h2 : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2) (2 * (s - x) ^ 1 * 1) s := h1.pow 2
        exact (h2.const_mul (K₂ / 2)).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) x y)]
    ring
  · have hsub := Set.Icc_subset_Icc hy.1 hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx (hF_cont.mono hsub)
      (fun s hs ↦ hF_deriv s ⟨hy.1.trans_lt hs.1, hs.2.trans_le hx.2⟩)
      ((hg_cont.mono hsub).intervalIntegrable_of_Icc hyx)
    rw [hFx, zero_sub] at hftc; change ‖F y‖ ≤ _; rw [← norm_neg, ← hftc]
    have hle : ‖∫ s in y..x, g s‖ ≤ ∫ s in y..x, K₂ * (x - s) :=
      intervalIntegral.norm_integral_le_of_norm_le hyx
        (Filter.Eventually.of_forall fun s hs ↦ by
          rw [norm_sub_rev]; exact hftc_le s x (hsub ⟨hs.1.le, hs.2⟩) hx hs.2)
        (Continuous.intervalIntegrable (by fun_prop) y x)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -(K₂ / 2) * (x - s) ^ 2)
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) s := (hasDerivAt_id s).const_sub x
        have h2 : HasDerivAt (fun t : ℝ ↦ (x - t) ^ 2) (2 * (x - s) ^ 1 * (-1)) s := h1.pow 2
        exact (h2.const_mul (-(K₂ / 2))).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) y x)]
    ring

/-- Midpoint-average $O(\tau^2)$ remainder for a $C^2$ function $\varphi : \mathbb{R} \to E$:
$\left\| \frac{1}{2} (\varphi(t) + \varphi(t + \tau)) - \varphi(t + \tau / 2) \right\| \le
\frac{K_2}{8} \tau^2$. -/
theorem norm_midpoint_avg_sub_le {a b K₂ t τ : ℝ} (hab : a < b) (hτ : 0 ≤ τ)
    {φ : ℝ → E} (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b))
    (hK₂ : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin 2 φ (Set.Icc a b) s‖ ≤ K₂)
    (ht : t ∈ Set.Icc a b) (htτ : t + τ ∈ Set.Icc a b) :
    ‖(1 / 2 : ℝ) • (φ t + φ (t + τ)) - φ (t + τ / 2)‖ ≤ (K₂ / 8) * τ ^ 2 := by
  have hm : t + τ / 2 ∈ Set.Icc a b := ⟨by linarith [ht.1], by linarith [htτ.2]⟩
  have h1 := norm_taylor_two_le hab hφ hK₂ hm ht
  have h2 := norm_taylor_two_le hab hφ hK₂ hm htτ
  have hid : (1 / 2 : ℝ) • (φ t + φ (t + τ)) - φ (t + τ / 2) =
      (1 / 2 : ℝ) • ((φ t - (φ (t + τ / 2) + (t - (t + τ / 2)) •
          derivWithin φ (Set.Icc a b) (t + τ / 2))) +
        (φ (t + τ) - (φ (t + τ / 2) + ((t + τ) - (t + τ / 2)) •
          derivWithin φ (Set.Icc a b) (t + τ / 2)))) := by
    rw [show t - (t + τ / 2) = -(τ / 2) by ring, show (t + τ) - (t + τ / 2) = τ / 2 by ring,
      neg_smul]; module
  rw [hid, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hadd := (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [show (t - (t + τ / 2)) ^ 2 = τ ^ 2 / 4 by ring,
    show ((t + τ) - (t + τ / 2)) ^ 2 = τ ^ 2 / 4 by ring] at hadd
  linarith

/-- Midpoint quadrature $O(\tau^3)$ integral error for a $C^2$ map $\varphi : \mathbb{R} \to E$:
$\left\| \int_0^\tau \left(\varphi(t + \theta) - \frac{1}{2}(\varphi(t) + \varphi(t + \tau))\right)
d\theta \right\| \le \frac{K_2}{6} \tau^3$. -/
theorem norm_intervalIntegral_sub_midpoint_le {a b K₂ t τ : ℝ} (hab : a < b) (hτ : 0 ≤ τ)
    {φ : ℝ → E} (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b))
    (hK₂ : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin 2 φ (Set.Icc a b) s‖ ≤ K₂)
    (ht : t ∈ Set.Icc a b) (htτ : t + τ ∈ Set.Icc a b) :
    ‖∫ θ in (0 : ℝ)..τ, (φ (t + θ) - (1 / 2 : ℝ) • (φ t + φ (t + τ)))‖ ≤ (K₂ / 6) * τ ^ 3 := by
  have hm : t + τ / 2 ∈ Set.Icc a b := ⟨by linarith [ht.1], by linarith [htτ.2]⟩
  let m := t + τ / 2
  let d := derivWithin φ (Set.Icc a b) m
  let avg := (1 / 2 : ℝ) • (φ t + φ (t + τ))
  let r : ℝ → E := fun θ ↦ φ (t + θ) - (φ m + (θ - τ / 2) • d)
  have hφ_int : IntervalIntegrable (fun θ ↦ φ (t + θ)) volume 0 τ :=
    (hφ.continuousOn.comp (continuousOn_const.add continuousOn_id) fun θ hθ ↦ by
      dsimp
      exact ⟨by linarith [ht.1, hθ.1], by linarith [htτ.2, hθ.2]⟩).intervalIntegrable_of_Icc hτ
  have hlin_int : IntervalIntegrable (fun θ : ℝ ↦ (θ - τ / 2) • d) volume 0 τ :=
    ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable 0 τ
  have hzero_lin : ∫ θ in (0 : ℝ)..τ, (θ - τ / 2) • d = 0 := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ by simpa using (((hasDerivAt_id θ).sub_const (τ / 2)).pow 2).div_const 2)
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
    rw [show ((τ - τ / 2) ^ 2 / 2 - (0 - τ / 2) ^ 2 / 2 : ℝ) = 0 by ring, zero_smul]
  have hdecomp : ∫ θ in (0 : ℝ)..τ, (φ (t + θ) - avg) =
      (∫ θ in (0 : ℝ)..τ, r θ) + ∫ θ in (0 : ℝ)..τ, ((θ - τ / 2) • d + (φ m - avg)) := by
    rw [← intervalIntegral.integral_add (hφ_int.sub (intervalIntegrable_const.add hlin_int))
      (hlin_int.add intervalIntegrable_const)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [r, avg]; abel
  have hconst_int : ∫ θ in (0 : ℝ)..τ, ((θ - τ / 2) • d + (φ m - avg)) = τ • (φ m - avg) := by
    rw [intervalIntegral.integral_add hlin_int intervalIntegrable_const, hzero_lin, zero_add,
      intervalIntegral.integral_const, sub_zero]
  have hr_bd : ‖∫ θ in (0 : ℝ)..τ, r θ‖ ≤ (K₂ / 24) * τ ^ 3 := by
    have hle : ‖∫ θ in (0 : ℝ)..τ, r θ‖ ≤ ∫ θ in (0 : ℝ)..τ, (K₂ / 2) * (θ - τ / 2) ^ 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le hτ
        (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) 0 τ)
      have htθ : t + θ ∈ Set.Icc a b := ⟨by linarith [ht.1, hθ.1], by linarith [htτ.2, hθ.2]⟩
      have h := norm_taylor_two_le hab hφ hK₂ hm htθ
      simpa only [r, m, d, show t + θ - (t + τ / 2) = θ - τ / 2 by ring] using h
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ by simpa using (((hasDerivAt_id θ).sub_const (τ / 2)).pow 3).div_const 3)
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
    ring
  have hmid_bd : ‖τ • (φ m - avg)‖ ≤ (K₂ / 8) * τ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg hτ, norm_sub_rev]
    calc τ * ‖avg - φ m‖ ≤ τ * ((K₂ / 8) * τ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_midpoint_avg_sub_le hab hτ hφ hK₂ ht htτ) hτ
      _ = (K₂ / 8) * τ ^ 3 := by ring
  rw [hdecomp, hconst_int]
  calc ‖(∫ θ in (0 : ℝ)..τ, r θ) + τ • (φ m - avg)‖
      ≤ ‖∫ θ in (0 : ℝ)..τ, r θ‖ + ‖τ • (φ m - avg)‖ := norm_add_le _ _
    _ ≤ (K₂ / 24) * τ ^ 3 + (K₂ / 8) * τ ^ 3 := add_le_add hr_bd hmid_bd
    _ = (K₂ / 6) * τ ^ 3 := by ring

/-- Existential bundle of first- and second-order midpoint quadrature bounds on $[a, b]$ ($a \le b$)
for any $C^2$ map $\varphi : \mathbb{R} \to E$. -/
theorem exists_midpoint_quadrature_bounds {a b : ℝ} (hab : a ≤ b) {φ : ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b)) :
    ∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∀ t τ : ℝ, 0 ≤ τ → t ∈ Set.Icc a b → t + τ ∈ Set.Icc a b →
      (∀ θ ∈ Set.Icc 0 τ, ‖φ (t + θ) - (1 / 2 : ℝ) • (φ t + φ (t + τ))‖ ≤ K₁ * τ) ∧
      ‖(1 / 2 : ℝ) • (φ t + φ (t + τ)) - φ (t + τ / 2)‖ ≤ K₂ * τ ^ 2 ∧
      ‖∫ θ in (0 : ℝ)..τ, (φ (t + θ) - (1 / 2 : ℝ) • (φ t + φ (t + τ)))‖ ≤ K₂ * τ ^ 3 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, le_rfl, 0, le_rfl, fun t τ hτ ht htτ ↦ ?_⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht htτ
    obtain rfl : τ = 0 := by linarith
    refine ⟨fun θ hθ ↦ ?_, ?_, by simp⟩
    · obtain rfl : θ = 0 := by linarith [hθ.1, hθ.2]
      rw [add_zero, show (1 / 2 : ℝ) • (φ t + φ t) = φ t by module, sub_self, norm_zero, mul_zero]
    · rw [add_zero, zero_div, add_zero, show (1 / 2 : ℝ) • (φ t + φ t) = φ t by module,
        sub_self, norm_zero]
      simp
  · obtain ⟨K₁, hK₁, hlip⟩ := exists_norm_sub_le_of_contDiffOn_one hab (hφ.of_le (by norm_num))
    obtain ⟨K₂_raw, hK₂_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlt))
    let K₂ := max K₂_raw 0
    have hK₂_nn : 0 ≤ K₂ := le_max_right _ _
    have hK₂_bd : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin 2 φ (Set.Icc a b) s‖ ≤ K₂ :=
      fun s hs ↦ (hK₂_raw s hs).trans (le_max_left _ _)
    refine ⟨K₁, hK₁, K₂, hK₂_nn, fun t τ hτ ht htτ ↦ ⟨fun θ hθ ↦ ?_, ?_, ?_⟩⟩
    · have htθ : t + θ ∈ Set.Icc a b := ⟨by linarith [ht.1, hθ.1], by linarith [htτ.2, hθ.2]⟩
      rw [show φ (t + θ) - (1 / 2 : ℝ) • (φ t + φ (t + τ)) =
          (1 / 2 : ℝ) • ((φ (t + θ) - φ t) + (φ (t + θ) - φ (t + τ))) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h1 : ‖φ (t + θ) - φ t‖ ≤ K₁ * τ := (hlip t ht (t + θ) htθ).trans (by
        rw [show t + θ - t = θ by ring, abs_of_nonneg hθ.1]
        exact mul_le_mul_of_nonneg_left hθ.2 hK₁)
      have h2 : ‖φ (t + θ) - φ (t + τ)‖ ≤ K₁ * τ := (hlip (t + τ) htτ (t + θ) htθ).trans (by
        rw [show t + θ - (t + τ) = -(τ - θ) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
        exact mul_le_mul_of_nonneg_left (by linarith [hθ.1]) hK₁)
      linarith [norm_add_le (φ (t + θ) - φ t) (φ (t + θ) - φ (t + τ))]
    · exact (norm_midpoint_avg_sub_le hlt hτ hφ hK₂_bd ht htτ).trans (by nlinarith [sq_nonneg τ])
    · exact (norm_intervalIntegral_sub_midpoint_le hlt hτ hφ hK₂_bd ht htτ).trans
        (by nlinarith [pow_nonneg hτ 3])

/-- Gridwise `ContDiffOn` composition: if `f` is `Cⁿ` and `u` is `Cⁿ` on `s`, then
`t ↦ (fun p ↦ f (u t p))` is `Cⁿ` on `s`. -/
theorem contDiffOn_comp_grid {M : ℕ} [NeZero M] {n : WithTop ℕ∞} {f : ℝ → ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} {s : Set ℝ} (hf : ContDiff ℝ n f) (hu : ContDiffOn ℝ n u s) :
    ContDiffOn ℝ n (fun t p ↦ f (u t p)) s := by
  rw [contDiffOn_pi]
  exact fun p ↦ hf.contDiffOn.comp ((contDiffOn_pi.mp hu) p) (Set.mapsTo_univ _ _)

/-- Time-regularity of bulk energy along a `C²` grid trajectory: if `F' = -f`, `f` is `C¹`, and
`u` is `C²` on `s`, then `t ↦ bulkEnergy h F (u t)` is `C²` on `s`. -/
theorem contDiffOn_bulkEnergy {M : ℕ} [NeZero M] (h : ℝ) {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    {u : ℝ → ZMod M × ZMod M → ℝ} {s : Set ℝ} (hu : ContDiffOn ℝ 2 u s) :
    ContDiffOn ℝ 2 (fun t ↦ bulkEnergy h F (u t)) s := by
  have hF_diff : ContDiff ℝ 2 F := by
    change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) F
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hF x).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
    have hder : deriv F = fun x ↦ -f x := funext fun x ↦ (hF x).deriv
    rw [hder]
    exact hf.neg
  rw [show (fun t ↦ bulkEnergy h F (u t)) = fun t ↦ h ^ 2 * ∑ p : ZMod M × ZMod M, F (u t p) by
    exact funext fun t ↦ bulkEnergy_eq_sum h F (u t)]
  exact contDiffOn_const.mul (ContDiffOn.sum fun p _ ↦
    hF_diff.contDiffOn.comp ((contDiffOn_pi.mp hu) p) (Set.mapsTo_univ _ _))

/-- Every semidiscrete Allen--Cahn solution `u_e` with continuous `f` is `C¹` on `[0, T]`. -/
theorem IsSemidiscreteSolutionOn.contDiffOn_one {M : ℕ} [NeZero M] {h ε T : ℝ} {f : ℝ → ℝ}
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hf : Continuous f) :
    ContDiffOn ℝ 1 u_e (Set.Icc 0 T) := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · rw [Set.Icc_eq_empty_of_lt hT]; exact contDiffOn_empty
  · rw [Set.Icc_self]
    exact fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact contDiffWithinAt_singleton
  · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)]
    refine ⟨fun t ht ↦ (hu_e t ht).differentiableAt.differentiableWithinAt, ?_⟩
    have hcont_u : ContinuousOn u_e (Set.Icc 0 T) :=
      fun t ht ↦ (hu_e t ht).continuousAt.continuousWithinAt
    have hrhs_cont : ContinuousOn (fun t ↦ ε ^ 2 • (discreteLaplacian M h *ᵥ u_e t) +
        fun p ↦ f (u_e t p)) (Set.Icc 0 T) := by
      refine ContinuousOn.add (continuousOn_pi.mpr fun p ↦ ?_) (continuousOn_pi.mpr fun p ↦ ?_)
      · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        exact continuousOn_const.mul (continuousOn_finsetSum _ fun q _ ↦
          continuousOn_const.mul ((continuous_apply q).comp_continuousOn hcont_u))
      · exact hf.comp_continuousOn ((continuous_apply p).comp_continuousOn hcont_u)
    refine hrhs_cont.congr fun t ht ↦ ?_
    exact (hu_e t ht).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht)

end SmoothTaylorAndMidpoint

end Papers.arxiv_2203_04532
