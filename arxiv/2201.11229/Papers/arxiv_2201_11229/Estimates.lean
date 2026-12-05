module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munirah Alotaibi, Mohamed Jleli, Maria
   Alessandra Ragusa, Bessem Samet, "On the absence of global weak solutions for a nonlinear
   time-fractional Schr\"odinger equation", arXiv:2201.11229, https://arxiv.org/abs/2201.11229.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_11229.TestFunctions

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient

/-!
# A Priori Integral Estimates for Global Weak Solutions

Formalizes the Section 4 $\varepsilon$-Young a priori inequalities and separated space-time
test-function integral bounds from Alotaibi, Jleli, Ragusa, and Samet (`arXiv:2201.11229`):

- Pointwise weighted $\varepsilon$-Young inequality (`eps_young_ineq`) and the resulting
  a priori test-function bounds (`aPriori_test_bound_re`, `aPriori_test_bound_im`, equations
  `\eqref{gest1}`--`\eqref{estJ1J2}`) for global weak solutions `IsGlobalWeakSolution`.
- Exact evaluation of the singular logarithmic integral
  $\int_a^T (\log(t/a))^{-\beta} t^{-1}\,dt = (1 - \beta)^{-1}(\log(T/a))^{1 - \beta}$ for
  $\beta < 1$ (`integral_log_div_rpow_mul_inv`).
- Separated bounds for the temporal and spatial components $K_{11}, K_{12}, K_{21}, K_{22}$
  (equations `\eqref{K1term}`--`\eqref{est-K2}`) and the combined asymptotic inequality
  (`aPriori_cutoff_bound_re`, `aPriori_cutoff_bound_im`, equation `\eqref{finest-case1}`).

## Main declarations

- `Papers.arxiv_2201_11229.aPriori_test_bound_re`,
  `Papers.arxiv_2201_11229.aPriori_test_bound_im`: $\varepsilon$-Young test-function bounds
  `\eqref{estJ1J2}` for the real and imaginary weak identities.
- `Papers.arxiv_2201_11229.aPriori_cutoff_bound_re`,
  `Papers.arxiv_2201_11229.aPriori_cutoff_bound_im`: combined space-time scaling inequality
  `\eqref{finest-case1}` for the separable radial test function $\varphi = \eta\,\xi_R^\ell$.

## Source correspondence

* `main.tex`:
  - Section 4:
    - Equations `\eqref{gest1}`--`\eqref{estJ1J2}`: `aPriori_test_bound_re`,
      `aPriori_test_bound_im`.
    - Equations `\eqref{K1term}`--`\eqref{estK1phi}`: `K1_integral_le`.
    - Equations `\eqref{K2term}`--`\eqref{est-K2}`: `K2_integral_le`.
    - Equations `\eqref{right-term}`--`\eqref{finest-case1}`: `aPriori_cutoff_bound_re`,
      `aPriori_cutoff_bound_im`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_11229

/-! ### Weighted $\varepsilon$-Young Inequality and Logarithmic Integral Evaluation -/

section BasicInequalities

/-- **Weighted $\varepsilon$-Young inequality**: for $p > 1$, $\varepsilon > 0$, $w > 0$,
$A \ge 0$, and $B \ge 0$,
$$A B \le \varepsilon w A^p +
  \frac{p - 1}{p} (\varepsilon p)^{-(p - 1)^{-1}} w^{-(p - 1)^{-1}} B^{p / (p - 1)}.$$ -/
theorem eps_young_ineq {p ε w A B : ℝ} (hp : 1 < p) (hε : 0 < ε) (hw : 0 < w)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * B ≤ ε * (w * A ^ p) +
      ((p - 1) / p) * (ε * p) ^ (-(p - 1)⁻¹) * (w ^ (-(p - 1)⁻¹) * B ^ (p / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw1 : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  have hw2 : 0 ≤ (p - 1) / p := div_nonneg hp1.le hp0.le
  have hsum : p⁻¹ + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
  let X : ℝ := (ε * p) * w * A ^ p
  let Y : ℝ := (ε * p) ^ (-(p - 1)⁻¹) * w ^ (-(p - 1)⁻¹) * B ^ (p / (p - 1))
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hX hY hsum
  have hexp_cancel : p⁻¹ + -(p - 1)⁻¹ * ((p - 1) / p) = 0 := by
    field_simp [hp0.ne', hp1.ne']; ring
  have hX_pow : X ^ p⁻¹ = (ε * p) ^ p⁻¹ * w ^ p⁻¹ * A := by
    dsimp [X]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hw.le,
      ← Real.rpow_mul hA, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
  have hY_pow : Y ^ ((p - 1) / p) =
      ((ε * p) ^ (-(p - 1)⁻¹)) ^ ((p - 1) / p) *
      (w ^ (-(p - 1)⁻¹)) ^ ((p - 1) / p) * B := by
    dsimp [Y]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hB,
      show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1.ne'],
      Real.rpow_one]
  have hXY : X ^ p⁻¹ * Y ^ ((p - 1) / p) = A * B := by
    rw [hX_pow, hY_pow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hw.le]
    calc ((ε * p) ^ p⁻¹ * w ^ p⁻¹ * A) *
          ((ε * p) ^ (-(p - 1)⁻¹ * ((p - 1) / p)) * w ^ (-(p - 1)⁻¹ * ((p - 1) / p)) * B)
        = ((ε * p) ^ p⁻¹ * (ε * p) ^ (-(p - 1)⁻¹ * ((p - 1) / p))) *
          (w ^ p⁻¹ * w ^ (-(p - 1)⁻¹ * ((p - 1) / p))) * (A * B) := by ring
      _ = ((ε * p) ^ (p⁻¹ + -(p - 1)⁻¹ * ((p - 1) / p))) *
          (w ^ (p⁻¹ + -(p - 1)⁻¹ * ((p - 1) / p))) * (A * B) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add hw]
      _ = A * B := by rw [hexp_cancel, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
  have hrhs : p⁻¹ * X + (p - 1) / p * Y =
      ε * (w * A ^ p) +
        ((p - 1) / p) * (ε * p) ^ (-(p - 1)⁻¹) * (w ^ (-(p - 1)⁻¹) * B ^ (p / (p - 1))) := by
    dsimp [X, Y]
    field_simp [hp0.ne']
  linarith

private lemma image_exp_Ioo_log_eq {a T : ℝ} (ha : 0 < a) (haT : a < T) :
    Real.exp '' Ioo (Real.log a) (Real.log T) = Ioo a T := by
  ext t
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨by simpa [Real.exp_log ha] using Real.exp_lt_exp.mpr hu1,
      by simpa [Real.exp_log (ha.trans haT)] using Real.exp_lt_exp.mpr hu2⟩
  · rintro ⟨ht1, ht2⟩
    exact ⟨Real.log t, ⟨Real.log_lt_log ha ht1, Real.log_lt_log (ha.trans ht1) ht2⟩,
      Real.exp_log (ha.trans ht1)⟩

/-- Integrability of $t \mapsto (\log(t / a))^{-\beta} t^{-1}$ on $(a, T]$ for $\beta < 1$ and
$0 < a < T$. -/
theorem integrableOn_log_div_rpow_mul_inv {β a T : ℝ} (hβ : β < 1) (ha : 0 < a) (haT : a < T) :
    IntegrableOn (fun t : ℝ ↦ (Real.log (t / a)) ^ (-β) * t⁻¹) (Ioc a T) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← image_exp_Ioo_log_eq ha haT,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have hcongr : EqOn
      (fun u : ℝ ↦ |Real.exp u| • ((Real.log (Real.exp u / a)) ^ (-β) * (Real.exp u)⁻¹))
      (fun u : ℝ ↦ (u - Real.log a) ^ (-β)) (Ioo (Real.log a) (Real.log T)) := by
    intro u _
    dsimp only
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp, smul_eq_mul, Real.log_div hexp.ne' ha.ne', Real.log_exp]
    field_simp [hexp.ne']
  refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioo
  have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (-β)) volume 0 (Real.log T - Real.log a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (u - Real.log a) ^ (-β)) volume
      (Real.log a) (Real.log T) := by
    simpa [sub_self, sub_add_cancel] using h0.comp_sub_right (Real.log a)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (Real.log_le_log ha haT.le)).mp h1

/-- Exact evaluation of $\int_a^T (\log(t / a))^{-\beta} t^{-1}\,dt =
(1 - \beta)^{-1} (\log(T / a))^{1 - \beta}$ for $\beta < 1$ and $0 < a < T$. -/
theorem integral_log_div_rpow_mul_inv {β a T : ℝ} (hβ : β < 1) (ha : 0 < a) (haT : a < T) :
    (∫ t in Ioc a T, (Real.log (t / a)) ^ (-β) * t⁻¹) =
      (1 - β)⁻¹ * (Real.log (T / a)) ^ (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have h1β' : -β + 1 = 1 - β := by ring
  have hlog_le : Real.log a ≤ Real.log T := Real.log_le_log ha haT.le
  rw [integral_Ioc_eq_integral_Ioo, ← image_exp_Ioo_log_eq ha haT,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have hcongr : EqOn
      (fun u : ℝ ↦ |Real.exp u| • ((Real.log (Real.exp u / a)) ^ (-β) * (Real.exp u)⁻¹))
      (fun u : ℝ ↦ (u - Real.log a) ^ (-β)) (Ioo (Real.log a) (Real.log T)) := by
    intro u _
    dsimp only
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp, smul_eq_mul, Real.log_div hexp.ne' ha.ne', Real.log_exp]
    field_simp [hexp.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlog_le,
    intervalIntegral.integral_comp_sub_right (fun v : ℝ ↦ v ^ (-β)) (Real.log a),
    sub_self, integral_rpow (Or.inl (by linarith)), h1β',
    Real.zero_rpow h1β.ne', sub_zero, ← Real.log_div (ha.trans haT).ne' ha.ne']
  ring

end BasicInequalities

/-! ### Separated Space-Time Test-Function Bounds ($K_1$ and $K_2$) -/

section SeparatedEstimates

/-- The first separated test-function integral $K_1(\varphi)$ from Section 4 of
`arXiv:2201.11229`. -/
noncomputable def k1Integral {N : ℕ} (α a T γ p : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ q in Ioc a T ×ˢ univ,
    (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
      |deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
        (fun r ↦ r * φ (r, q.2)) s) q.1| ^ (p / (p - 1))

/-- The second separated test-function integral $K_2(\varphi)$ from Section 4 of
`arXiv:2201.11229`. -/
noncomputable def k2Integral {N : ℕ} (a T γ p : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ q in Ioc a T ×ˢ univ,
    (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
      |laplacian (fun y ↦ φ (q.1, y)) q.2| ^ (p / (p - 1))

private lemma k1_integrand_eq {N : ℕ} {α a T γ p κ : ℝ} {ℓ : ℕ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hα : α < 1) (hκ : 1 < κ) (hακ : α < κ) (ha : 0 < a) (haT : a < T) (hp : 1 < p)
    (hξ_nn : ∀ x, 0 ≤ ξ x) (hℓ : 1 ≤ ℓ)
    {t : ℝ} (ht : t ∈ Ioo a T) (x : EuclideanSpace ℝ (Fin N)) :
    let φ := phiTest a T κ ℓ ξ
    (Real.log (t / a)) ^ (-γ / (p - 1)) * (φ (t, x)) ^ (-(p - 1)⁻¹) *
      |deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
        (fun r ↦ r * φ (r, x)) s) t| ^ (p / (p - 1)) =
      ((Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
        (Real.log (T / a)) ^ (-κ) * (Real.log (t / a)) ^ (-γ / (p - 1)) *
        (Real.log (T / t)) ^ (κ - α * p / (p - 1)) * t⁻¹) * (ξ x) ^ ℓ := by
  intro φ
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have ht_pos : 0 < t := ha.trans ht.1
  have hT : 0 < T := ha.trans haT
  have hTa_pos : 0 < Real.log (T / a) := Real.log_pos ((one_lt_div ha).mpr haT)
  have hTt_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht_pos).mpr ht.2)
  have hη_pos : 0 < etaProfile a T κ t := by
    rw [etaProfile_def, muProfile_def]
    positivity
  have hderiv := deriv_hadamardIntegralRight_mul_phiTest (N := N) (α := α) (a := a)
    (T := T) (κ := κ) ℓ ξ x hα (zero_lt_one.trans hκ) hακ ha haT ht.1 ht.2
  by_cases hx : ξ x = 0
  · simp [φ, phiTest_def, hx, zero_pow (Nat.ne_of_gt hℓ),
      Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hp1.ne'))]
  · have hξ_pos : 0 < ξ x := lt_of_le_of_ne (hξ_nn x) (Ne.symm hx)
    have hξl_pos : 0 < (ξ x) ^ ℓ := pow_pos hξ_pos ℓ
    have hφ_eq : φ (t, x) = etaProfile a T κ t * (ξ x) ^ ℓ := rfl
    have hφ_rpow : (φ (t, x)) ^ (-(p - 1)⁻¹) =
        (etaProfile a T κ t) ^ (-(p - 1)⁻¹) * ((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) := by
      rw [hφ_eq, Real.mul_rpow hη_pos.le hξl_pos.le]
    have hgamma_nn : 0 ≤ Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le
    have habs_eq :
        |deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
          (fun r ↦ r * φ (r, x)) s) t| =
        ((Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
          (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - α) * t⁻¹) * (ξ x) ^ ℓ := by
      dsimp [φ]
      rw [hderiv, abs_mul, abs_of_nonneg hξl_pos.le]
      congr 1
      have hnonneg : 0 ≤ (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
          (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - α) * t⁻¹ := by positivity
      calc |-(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
            (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - α) * t⁻¹|
          = |-((Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
              (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - α) * t⁻¹)| := by ring_nf
        _ = (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
              (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - α) * t⁻¹ := by
            rw [abs_neg, abs_of_nonneg hnonneg]
    have habs_rpow :
        |deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
          (fun r ↦ r * φ (r, x)) s) t| ^ (p / (p - 1)) =
        (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
          ((Real.log (T / a)) ^ (-κ)) ^ (p / (p - 1)) *
          ((Real.log (T / t)) ^ (κ - α)) ^ (p / (p - 1)) *
          (t⁻¹) ^ (p / (p - 1)) * ((ξ x) ^ ℓ) ^ (p / (p - 1)) := by
      rw [habs_eq,
        Real.mul_rpow (by positivity) hξl_pos.le,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hgamma_nn (by positivity)]
    have hη_rpow : (etaProfile a T κ t) ^ (-(p - 1)⁻¹) =
        (t⁻¹) ^ (-(p - 1)⁻¹) * ((Real.log (T / a)) ^ (-κ)) ^ (-(p - 1)⁻¹) *
          ((Real.log (T / t)) ^ κ) ^ (-(p - 1)⁻¹) := by
      rw [etaProfile_def, muProfile_def,
        Real.mul_rpow (inv_nonneg.mpr ht_pos.le) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      ring
    have hexp_Ta : -κ * (-(p - 1)⁻¹) + -κ * (p / (p - 1)) = -κ := by
      field_simp [hp1.ne']; ring
    have hexp_Tt : κ * (-(p - 1)⁻¹) + (κ - α) * (p / (p - 1)) = κ - α * p / (p - 1) := by
      field_simp [hp1.ne']; ring
    have hexp_t : -(p - 1)⁻¹ + p / (p - 1) = 1 := by
      field_simp [hp1.ne']; ring
    rw [hφ_rpow, hη_rpow, habs_rpow]
    calc (Real.log (t / a)) ^ (-γ / (p - 1)) *
          ((t⁻¹) ^ (-(p - 1)⁻¹) * ((Real.log (T / a)) ^ (-κ)) ^ (-(p - 1)⁻¹) *
            ((Real.log (T / t)) ^ κ) ^ (-(p - 1)⁻¹) * ((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹)) *
          ((Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
            ((Real.log (T / a)) ^ (-κ)) ^ (p / (p - 1)) *
            ((Real.log (T / t)) ^ (κ - α)) ^ (p / (p - 1)) *
            (t⁻¹) ^ (p / (p - 1)) * ((ξ x) ^ ℓ) ^ (p / (p - 1)))
        = (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
          (((Real.log (T / a)) ^ (-κ)) ^ (-(p - 1)⁻¹) *
            ((Real.log (T / a)) ^ (-κ)) ^ (p / (p - 1))) *
          (Real.log (t / a)) ^ (-γ / (p - 1)) *
          (((Real.log (T / t)) ^ κ) ^ (-(p - 1)⁻¹) *
            ((Real.log (T / t)) ^ (κ - α)) ^ (p / (p - 1))) *
          ((t⁻¹) ^ (-(p - 1)⁻¹) * (t⁻¹) ^ (p / (p - 1))) *
          (((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) * ((ξ x) ^ ℓ) ^ (p / (p - 1))) := by ring
      _ = ((Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
            (Real.log (T / a)) ^ (-κ) * (Real.log (t / a)) ^ (-γ / (p - 1)) *
            (Real.log (T / t)) ^ (κ - α * p / (p - 1)) * t⁻¹) * (ξ x) ^ ℓ := by
          rw [← Real.rpow_mul hTa_pos.le, ← Real.rpow_mul hTa_pos.le,
            ← Real.rpow_add hTa_pos, hexp_Ta,
            ← Real.rpow_mul hTt_pos.le, ← Real.rpow_mul hTt_pos.le,
            ← Real.rpow_add hTt_pos, hexp_Tt,
            ← Real.rpow_add (inv_pos.mpr ht_pos), hexp_t, Real.rpow_one,
            ← Real.rpow_add hξl_pos, hexp_t, Real.rpow_one]

/-- **Bound on $K_1(\varphi)$ (equations `\eqref{K1term}`--`\eqref{estK1phi}`)**:
for $0 < \alpha < 1$, $0 < a < T$, $\gamma < p - 1$, $1 < p$, $\kappa > \max(1, \alpha p/(p-1))$,
$\ell \ge 2$, and $R \ge 1$,
$$K_1(\varphi) \le C_1(\alpha, \gamma, p, \kappa, N)\,
  (\log(T / a))^{1 - \frac{\gamma + \alpha p}{p - 1}} R^N.$$ -/
theorem k1Integral_le {N : ℕ} {α a T γ p κ R : ℝ} {ℓ : ℕ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hα1 : α < 1) (ha : 0 < a) (haT : a < T) (hp : 1 < p)
    (hγp : γ < p - 1) (hκ1 : 1 < κ) (hκ_exp : α * p / (p - 1) ≤ κ) (hℓ : 2 ≤ ℓ) (hR : 1 ≤ R)
    (hξ_cont : Continuous ξ) (hξ_nn : ∀ x, 0 ≤ ξ x) (hξ_le1 : ∀ x, ξ x ≤ 1)
    (hξ_supp : tsupport ξ ⊆ Metric.closedBall 0 (2 * R)) :
    let φ := phiTest a T κ ℓ ξ
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
        |deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
          (fun r ↦ r * φ (r, q.2)) s) q.1| ^ (p / (p - 1))) (Ioc a T ×ˢ univ) ∧
    k1Integral α a T γ p φ ≤
      ((Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
        (1 - γ / (p - 1))⁻¹ *
        ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))) *
        (Real.log (T / a)) ^ (1 - (γ + α * p) / (p - 1)) * R ^ N := by
  intro φ
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ : γ / (p - 1) < 1 := (div_lt_one hp1).mpr hγp
  have hTa_pos : 0 < Real.log (T / a) := Real.log_pos ((one_lt_div ha).mpr haT)
  let cG : ℝ := (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1))
  let fTime : ℝ → ℝ := fun t ↦ cG * (Real.log (T / a)) ^ (-κ) *
    (Real.log (t / a)) ^ (-γ / (p - 1)) * (Real.log (T / t)) ^ (κ - α * p / (p - 1)) * t⁻¹
  let gSpace : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (ξ x) ^ ℓ
  have hf_meas : Measurable fTime := by unfold fTime; fun_prop
  have hf_bound : ∀ t ∈ Ioo a T,
      |fTime t| ≤ (cG * (Real.log (T / a)) ^ (-(α * p / (p - 1)))) *
        ((Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹) := by
    intro t ht
    have ht_pos : 0 < t := ha.trans ht.1
    have hta_pos : 0 < Real.log (t / a) := Real.log_pos ((one_lt_div ha).mpr ht.1)
    have hTt_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht_pos).mpr ht.2)
    have hTt_le : Real.log (T / t) ≤ Real.log (T / a) :=
      Real.log_le_log (div_pos (ha.trans haT) ht_pos)
        (div_le_div_of_nonneg_left (ha.trans haT).le ha ht.1.le)
    have hf_nn : 0 ≤ fTime t := by unfold fTime; positivity
    rw [abs_of_nonneg hf_nn]
    have hrpow_le : (Real.log (T / t)) ^ (κ - α * p / (p - 1)) ≤
        (Real.log (T / a)) ^ (κ - α * p / (p - 1)) :=
      Real.rpow_le_rpow hTt_pos.le hTt_le (sub_nonneg.mpr hκ_exp)
    have hexp_add : -κ + (κ - α * p / (p - 1)) = -(α * p / (p - 1)) := by ring
    calc fTime t
        ≤ cG * (Real.log (T / a)) ^ (-κ) * (Real.log (t / a)) ^ (-γ / (p - 1)) *
            (Real.log (T / a)) ^ (κ - α * p / (p - 1)) * t⁻¹ := by
          unfold fTime; gcongr
      _ = cG * ((Real.log (T / a)) ^ (-κ) * (Real.log (T / a)) ^ (κ - α * p / (p - 1))) *
            ((Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹) := by ring
      _ = (cG * (Real.log (T / a)) ^ (-(α * p / (p - 1)))) *
            ((Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹) := by
          rw [← Real.rpow_add hTa_pos, hexp_add]
  have hlog_int :
      IntegrableOn (fun t : ℝ ↦ (Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹) (Ioc a T) := by
    simpa [neg_div] using integrableOn_log_div_rpow_mul_inv hβ ha haT
  have hf_int : IntegrableOn fTime (Ioc a T) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    refine ((hlog_int.mono_set Ioo_subset_Ioc_self).const_mul
      (cG * (Real.log (T / a)) ^ (-(α * p / (p - 1))))).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact hf_bound t ht
  have hg_cpt : HasCompactSupport gSpace := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
    intro x hx
    by_contra hxB
    have h0 : ξ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxB (hξ_supp h)
    simp [gSpace, h0, zero_pow (by omega : ℓ ≠ 0)] at hx
  have hg_int : Integrable gSpace := (hξ_cont.pow ℓ).integrable_of_hasCompactSupport hg_cpt
  have hprod_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ fTime q.1 * gSpace q.2)
      (Ioc a T ×ˢ univ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf_int.mul_prod hg_int.integrableOn
  have hae_eq :
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
          |deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
            (fun r ↦ r * φ (r, q.2)) s) q.1| ^ (p / (p - 1)))
      =ᶠ[ae (volume.restrict (Ioc a T ×ˢ univ))]
      fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ fTime q.1 * gSpace q.2 := by
    have hdiff : (Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) \
        (Ioo a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) ⊆
        ({T} : Set ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) := by
      rintro ⟨t, x⟩ ⟨⟨⟨hat, htT⟩, _⟩, hnot⟩
      refine ⟨?_, mem_univ _⟩
      simp only [mem_prod, mem_Ioo, mem_univ, and_true, not_and_or, not_lt] at hnot
      rcases hnot with h1 | h2
      · linarith
      · exact mem_singleton_iff.mpr (le_antisymm htT h2)
    have hnull : volume ((Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) \
        (Ioo a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))))) = 0 := by
      refine measure_mono_null hdiff ?_
      rw [Measure.volume_eq_prod (α := ℝ) (β := EuclideanSpace ℝ (Fin N)),
        Measure.prod_prod (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (EuclideanSpace ℝ (Fin N))))]
      simp
    have hae_Ioo : ∀ᵐ q ∂volume.restrict (Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))),
        q ∈ Ioo a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
      have hcompl :
          {q : ℝ × EuclideanSpace ℝ (Fin N) | q ∈ Ioc a T ×ˢ univ → q ∈ Ioo a T ×ˢ univ}ᶜ ⊆
          (Ioc a T ×ˢ univ) \ (Ioo a T ×ˢ univ) := by
        intro q hq
        simp only [mem_compl_iff, mem_ofPred_eq, not_imp] at hq
        exact ⟨hq.1, hq.2⟩
      exact measure_mono_null hcompl hnull
    filter_upwards [hae_Ioo] with q hq
    exact k1_integrand_eq hα1 hκ1 (by linarith) ha haT hp hξ_nn (by omega) hq.1 q.2
  refine ⟨hprod_int.congr_fun_ae hae_eq.symm, ?_⟩
  have hK1_eq : k1Integral α a T γ p φ = (∫ t in Ioc a T, fTime t) * (∫ x, gSpace x) := by
    unfold k1Integral
    rw [integral_congr_ae hae_eq, Measure.volume_eq_prod, setIntegral_prod_mul]
    simp
  have hcG_nn : 0 ≤ cG := by dsimp [cG]; positivity
  have hK11_le : (∫ t in Ioc a T, fTime t) ≤
      (cG * (1 - γ / (p - 1))⁻¹) * (Real.log (T / a)) ^ (1 - (γ + α * p) / (p - 1)) := by
    have hmono : (∫ t in Ioc a T, fTime t) ≤
        ∫ t in Ioc a T, (cG * (Real.log (T / a)) ^ (-(α * p / (p - 1)))) *
          ((Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹) := by
      refine setIntegral_mono_ae_restrict hf_int (hlog_int.const_mul _) ?_
      change ∀ᵐ t ∂volume.restrict (Ioc a T), fTime t ≤ _
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hae_Ioo : ∀ᵐ t ∂volume, t ∈ Ioc a T → t ∈ Ioo a T := by
        have hsub : {t : ℝ | t ∈ Ioc a T → t ∈ Ioo a T}ᶜ ⊆ {T} := by
          intro t ht
          simp only [mem_compl_iff, mem_ofPred_eq, mem_Ioc, mem_Ioo, not_imp, not_and_or,
            not_lt] at ht
          rcases ht.2 with h1 | h2
          · linarith [ht.1.1]
          · exact mem_singleton_iff.mpr (le_antisymm ht.1.2 h2)
        exact measure_mono_null hsub (measure_singleton T)
      filter_upwards [hae_Ioo] with t ht hIoc
      exact (le_abs_self (fTime t)).trans (hf_bound t (ht hIoc))
    have hlog_val : (∫ t in Ioc a T, (Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹) =
        (1 - γ / (p - 1))⁻¹ * (Real.log (T / a)) ^ (1 - γ / (p - 1)) := by
      simpa [neg_div] using integral_log_div_rpow_mul_inv hβ ha haT
    rw [integral_const_mul, hlog_val] at hmono
    have hexp_log : -(α * p / (p - 1)) + (1 - γ / (p - 1)) = 1 - (γ + α * p) / (p - 1) := by
      field_simp [hp1.ne']; ring
    calc (∫ t in Ioc a T, fTime t)
        ≤ cG * (Real.log (T / a)) ^ (-(α * p / (p - 1))) *
            ((1 - γ / (p - 1))⁻¹ * (Real.log (T / a)) ^ (1 - γ / (p - 1))) := hmono
      _ = (cG * (1 - γ / (p - 1))⁻¹) *
            ((Real.log (T / a)) ^ (-(α * p / (p - 1))) *
              (Real.log (T / a)) ^ (1 - γ / (p - 1))) := by ring
      _ = (cG * (1 - γ / (p - 1))⁻¹) * (Real.log (T / a)) ^ (1 - (γ + α * p) / (p - 1)) := by
          rw [← Real.rpow_add hTa_pos, hexp_log]
  have hvol_nn : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_nonneg
  have hK12_le : (∫ x, gSpace x) ≤
      ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) * R ^ N := by
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    have hbound : ∀ x : EuclideanSpace ℝ (Fin N),
        gSpace x ≤ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).indicator
          (fun _ ↦ (1 : ℝ)) x := by
      intro x
      by_cases hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
      · rw [Set.indicator_of_mem hxB]
        exact pow_le_one₀ (hξ_nn x) (hξ_le1 x)
      · rw [Set.indicator_of_notMem hxB]
        have h0 : ξ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxB (hξ_supp h)
        simp [gSpace, h0, zero_pow (by omega : ℓ ≠ 0)]
    have hind_int : Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).indicator (fun _ ↦ (1 : ℝ))) :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    calc (∫ x, gSpace x)
        ≤ ∫ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).indicator
            (fun _ ↦ (1 : ℝ)) x := integral_mono hg_int hind_int hbound
      _ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)) := by
          simp [integral_indicator Metric.isClosed_closedBall.measurableSet]
      _ = (2 * R) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
          rw [Measure.real, Measure.addHaar_closedBall volume 0 (by positivity),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
          rfl
      _ = ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) * R ^ N := by
          rw [mul_pow]; ring
  have hK11_nn : 0 ≤ ∫ t in Ioc a T, fTime t := setIntegral_nonneg measurableSet_Ioc fun t ht ↦ by
    have ht_pos : 0 < t := ha.trans ht.1
    have h1 : 0 ≤ Real.log (T / a) := Real.log_nonneg ((one_le_div ha).mpr haT.le)
    have h2 : 0 ≤ Real.log (t / a) := Real.log_nonneg ((one_le_div ha).mpr ht.1.le)
    have h3 : 0 ≤ Real.log (T / t) := Real.log_nonneg ((one_le_div ht_pos).mpr ht.2)
    dsimp [fTime]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcG_nn (Real.rpow_nonneg h1 _))
      (Real.rpow_nonneg h2 _)) (Real.rpow_nonneg h3 _)) (inv_nonneg.mpr ht_pos.le)
  have hK12_nn : 0 ≤ ∫ x, gSpace x := integral_nonneg fun x ↦ pow_nonneg (hξ_nn x) ℓ
  have hcoeff_nn : 0 ≤ (cG * (1 - γ / (p - 1))⁻¹) *
      (Real.log (T / a)) ^ (1 - (γ + α * p) / (p - 1)) :=
    mul_nonneg (mul_nonneg hcG_nn (by positivity)) (by positivity)
  rw [hK1_eq]
  calc (∫ t in Ioc a T, fTime t) * (∫ x, gSpace x)
      ≤ ((cG * (1 - γ / (p - 1))⁻¹) * (Real.log (T / a)) ^ (1 - (γ + α * p) / (p - 1))) *
          (((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) * R ^ N) :=
        mul_le_mul hK11_le hK12_le hK12_nn hcoeff_nn
    _ = ((Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
          (1 - γ / (p - 1))⁻¹ *
          ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))) *
          (Real.log (T / a)) ^ (1 - (γ + α * p) / (p - 1)) * R ^ N := by
        dsimp [cG]; ring

private lemma k2_integrand_eq {N : ℕ} {a T γ p κ : ℝ} {ℓ : ℕ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : 0 < a) (haT : a < T) (hp : 1 < p) (hξ_nn : ∀ x, 0 ≤ ξ x) (hℓ : 3 ≤ ℓ)
    {t : ℝ} (ht : t ∈ Ioo a T) (x : EuclideanSpace ℝ (Fin N)) :
    let φ := phiTest a T κ ℓ ξ
    (Real.log (t / a)) ^ (-γ / (p - 1)) * (φ (t, x)) ^ (-(p - 1)⁻¹) *
      |laplacian (fun y ↦ φ (t, y)) x| ^ (p / (p - 1)) =
      ((Real.log (t / a)) ^ (-γ / (p - 1)) * etaProfile a T κ t) *
        (((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) * |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1))) := by
  intro φ
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have ht_pos : 0 < t := ha.trans ht.1
  have hT : 0 < T := ha.trans haT
  have hTa_pos : 0 < Real.log (T / a) := Real.log_pos ((one_lt_div ha).mpr haT)
  have hTt_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht_pos).mpr ht.2)
  have hη_pos : 0 < etaProfile a T κ t := by
    rw [etaProfile_def, muProfile_def]
    positivity
  by_cases hx : ξ x = 0
  · simp [φ, phiTest_def, hx, zero_pow (by omega : ℓ ≠ 0),
      Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hp1.ne'))]
  · have hξ_pos : 0 < ξ x := lt_of_le_of_ne (hξ_nn x) (Ne.symm hx)
    have hξl_pos : 0 < (ξ x) ^ ℓ := pow_pos hξ_pos ℓ
    have hφ_rpow : (φ (t, x)) ^ (-(p - 1)⁻¹) =
        (etaProfile a T κ t) ^ (-(p - 1)⁻¹) * ((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) := by
      dsimp [φ]
      rw [phiTest_def, Real.mul_rpow hη_pos.le hξl_pos.le]
    have hlap_rpow : |laplacian (fun y ↦ φ (t, y)) x| ^ (p / (p - 1)) =
        (etaProfile a T κ t) ^ (p / (p - 1)) *
          |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1)) := by
      dsimp [φ]
      rw [laplacian_phiTest, abs_mul, abs_of_pos hη_pos,
        Real.mul_rpow hη_pos.le (abs_nonneg _)]
    have hexp_η : -(p - 1)⁻¹ + p / (p - 1) = 1 := by
      field_simp [hp1.ne']; ring
    rw [hφ_rpow, hlap_rpow]
    calc (Real.log (t / a)) ^ (-γ / (p - 1)) *
          ((etaProfile a T κ t) ^ (-(p - 1)⁻¹) * ((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹)) *
          ((etaProfile a T κ t) ^ (p / (p - 1)) *
            |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1)))
        = (Real.log (t / a)) ^ (-γ / (p - 1)) *
          ((etaProfile a T κ t) ^ (-(p - 1)⁻¹) * (etaProfile a T κ t) ^ (p / (p - 1))) *
          (((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) * |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1))) := by
          ring
      _ = ((Real.log (t / a)) ^ (-γ / (p - 1)) * etaProfile a T κ t) *
            (((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) * |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1))) := by
          rw [← Real.rpow_add hη_pos, hexp_η, Real.rpow_one]

/-- **Bound on $K_2(\varphi)$ (equations `\eqref{K2term}`--`\eqref{est-K2}`)**:
for $0 < a < T$, $1 < p$, $\gamma < p - 1$, $1 < \kappa$, $3 \le \ell$ with $2p/(p-1) \le \ell$,
and $R \ge 1$,
$$K_2(\varphi) \le C_2(C, \ell, p, \gamma, N)\,
  (\log(T / a))^{1 - \frac{\gamma}{p - 1}} R^{N - \frac{2p}{p - 1}}.$$ -/
theorem k2Integral_le {N : ℕ} {a T γ p κ R C : ℝ} {ℓ : ℕ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : 0 < a) (haT : a < T) (hp : 1 < p) (hγp : γ < p - 1) (hκ1 : 1 < κ)
    (hℓ3 : 3 ≤ ℓ) (hℓ_exp : 2 * p / (p - 1) ≤ (ℓ : ℝ)) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hξ_cd : ContDiff ℝ ∞ ξ) (hξ_rng : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1)
    (hξ_one : ∀ x, ‖x‖ < R → ξ x = 1)
    (hξ_supp : tsupport ξ ⊆ Metric.closedBall 0 (2 * R))
    (hξ_grad : ∀ x, ‖gradient ξ x‖ ≤ C / R)
    (hξ_lap : ∀ x, |laplacian ξ x| ≤ C / R ^ 2) :
    let φ := phiTest a T κ ℓ ξ
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
        |laplacian (fun y ↦ φ (q.1, y)) q.2| ^ (p / (p - 1))) (Ioc a T ×ˢ univ) ∧
    k2Integral a T γ p φ ≤
      ((1 - γ / (p - 1))⁻¹ *
        (((ℓ : ℝ) * (((ℓ : ℝ) - 1) * C ^ 2 + C)) ^ (p / (p - 1)) *
          ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)))) *
        (Real.log (T / a)) ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
  intro φ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ : γ / (p - 1) < 1 := (div_lt_one hp1).mpr hγp
  have hT : 0 < T := ha.trans haT
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hTa_pos : 0 < Real.log (T / a) := Real.log_pos ((one_lt_div ha).mpr haT)
  let fTime : ℝ → ℝ := fun t ↦ (Real.log (t / a)) ^ (-γ / (p - 1)) * etaProfile a T κ t
  let gSpace : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    ((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) * |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1))
  have hf_meas : Measurable fTime := by
    dsimp [fTime]
    simp_rw [etaProfile_def, muProfile_def]
    fun_prop
  have hf_bound : ∀ t ∈ Ioo a T,
      |fTime t| ≤ (Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := ha.trans ht.1
    have hta_pos : 0 < Real.log (t / a) := Real.log_pos ((one_lt_div ha).mpr ht.1)
    have hTt_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht_pos).mpr ht.2)
    have hTt_le : Real.log (T / t) ≤ Real.log (T / a) :=
      Real.log_le_log (div_pos hT ht_pos) (div_le_div_of_nonneg_left hT.le ha ht.1.le)
    have hf_nn : 0 ≤ fTime t := by
      dsimp [fTime]; rw [etaProfile_def, muProfile_def]; positivity
    rw [abs_of_nonneg hf_nn]
    have hmu_le : muProfile a T κ t ≤ 1 := by
      rw [muProfile_def]
      have hrpow_le : (Real.log (T / t)) ^ κ ≤ (Real.log (T / a)) ^ κ :=
        Real.rpow_le_rpow hTt_pos.le hTt_le (zero_lt_one.trans hκ1).le
      calc (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ κ
          ≤ (Real.log (T / a)) ^ (-κ) * (Real.log (T / a)) ^ κ := by gcongr
        _ = (Real.log (T / a)) ^ (-κ + κ) := (Real.rpow_add hTa_pos (-κ) κ).symm
        _ = 1 := by simp
    dsimp [fTime]
    rw [etaProfile_def]
    calc (Real.log (t / a)) ^ (-γ / (p - 1)) * (t⁻¹ * muProfile a T κ t)
        ≤ (Real.log (t / a)) ^ (-γ / (p - 1)) * (t⁻¹ * 1) := by gcongr
      _ = (Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹ := by ring
  have hlog_int :
      IntegrableOn (fun t : ℝ ↦ (Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹) (Ioc a T) := by
    simpa [neg_div] using integrableOn_log_div_rpow_mul_inv hβ ha haT
  have hf_int : IntegrableOn fTime (Ioc a T) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (hlog_int.mono_set Ioo_subset_Ioc_self).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact hf_bound t ht
  let cLap : ℝ := (ℓ : ℝ) * (((ℓ : ℝ) - 1) * C ^ 2 + C)
  have hcLap_nn : 0 ≤ cLap := by
    dsimp [cLap]
    have hℓ1 : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
      linarith
    positivity
  have hξ_cd2 : ContDiff ℝ 2 ξ := hξ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_zero_ball : ∀ x, ‖x‖ < R → gSpace x = 0 := by
    intro x hx
    have h1 : ξ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
        fun y hy ↦ hξ_one y hy
    have hgrad0 : gradient ξ x = 0 := by
      have hfd0 : fderiv ℝ ξ x = 0 := by
        rw [h1.fderiv_eq]
        simp
      simp [gradient, hfd0]
    have hlap0 : laplacian ξ x = 0 := by
      rw [laplacian_congr h1, laplacian_const]
    have hlap_pow0 : laplacian (fun y ↦ (ξ y) ^ ℓ) x = 0 := by
      rw [laplacian_pow hξ_cd2 (by omega)]
      simp [hgrad0, hlap0]
    simp [gSpace, hlap_pow0, Real.zero_rpow (div_ne_zero hp0.ne' hp1.ne')]
  have hg_zero_out : ∀ x, x ∉ Metric.closedBall 0 (2 * R) → gSpace x = 0 := by
    intro x hxB
    have h0 : ξ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxB (hξ_supp h)
    simp [gSpace, h0, zero_pow (by omega : ℓ ≠ 0),
      Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hp1.ne'))]
  have hg_bound : ∀ x : EuclideanSpace ℝ (Fin N),
      gSpace x ≤ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).indicator
        (fun _ ↦ cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1)))) x := by
    intro x
    by_cases hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
    · rw [Set.indicator_of_mem hxB]
      by_cases hxR : ‖x‖ < R
      · rw [hg_zero_ball x hxR]
        exact mul_nonneg (Real.rpow_nonneg hcLap_nn _) (Real.rpow_nonneg hR_pos.le _)
      · push Not at hxR
        by_cases hx0 : ξ x = 0
        · have hg0 : gSpace x = 0 := by
            simp [gSpace, hx0, zero_pow (by omega : ℓ ≠ 0),
              Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hp1.ne'))]
          rw [hg0]
          exact mul_nonneg (Real.rpow_nonneg hcLap_nn _) (Real.rpow_nonneg hR_pos.le _)
        · have hξ_pos : 0 < ξ x := lt_of_le_of_ne (hξ_rng x).1 (Ne.symm hx0)
          have hξ_le1 : ξ x ≤ 1 := (hξ_rng x).2
          have hξl_pos : 0 < (ξ x) ^ ℓ := pow_pos hξ_pos ℓ
          have hgrad_sq : ‖gradient ξ x‖ ^ 2 ≤ C ^ 2 * R ^ (-2 : ℝ) := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hξ_grad x) 2
            calc ‖gradient ξ x‖ ^ 2
                ≤ (C / R) ^ 2 := h1
              _ = C ^ 2 * (R ^ (2 : ℝ))⁻¹ := by
                  rw [div_pow, Real.rpow_two]
                  ring
              _ = C ^ 2 * R ^ (-2 : ℝ) := by rw [← Real.rpow_neg hR_pos.le]
          have hlap_abs : |ξ x * laplacian ξ x| ≤ C * R ^ (-2 : ℝ) := by
            rw [abs_mul, abs_of_pos hξ_pos]
            calc ξ x * |laplacian ξ x|
                ≤ 1 * (C / R ^ 2) := mul_le_mul hξ_le1 (hξ_lap x) (abs_nonneg _) zero_le_one
              _ = C * (R ^ (2 : ℝ))⁻¹ := by rw [Real.rpow_two]; ring
              _ = C * R ^ (-2 : ℝ) := by rw [← Real.rpow_neg hR_pos.le]
          have hℓ1_nn : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
            linarith
          have hinner_abs : |((ℓ : ℝ) - 1) * ‖gradient ξ x‖ ^ 2 + ξ x * laplacian ξ x| ≤
              (((ℓ : ℝ) - 1) * C ^ 2 + C) * R ^ (-2 : ℝ) := by
            calc |((ℓ : ℝ) - 1) * ‖gradient ξ x‖ ^ 2 + ξ x * laplacian ξ x|
                ≤ |((ℓ : ℝ) - 1) * ‖gradient ξ x‖ ^ 2| + |ξ x * laplacian ξ x| :=
                  abs_add_le _ _
              _ = ((ℓ : ℝ) - 1) * ‖gradient ξ x‖ ^ 2 + |ξ x * laplacian ξ x| := by
                  rw [abs_of_nonneg (mul_nonneg hℓ1_nn (sq_nonneg _))]
              _ ≤ ((ℓ : ℝ) - 1) * (C ^ 2 * R ^ (-2 : ℝ)) + C * R ^ (-2 : ℝ) := by gcongr
              _ = (((ℓ : ℝ) - 1) * C ^ 2 + C) * R ^ (-2 : ℝ) := by ring
          have hlap_pow_abs : |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ≤
              (cLap * R ^ (-2 : ℝ)) * (ξ x) ^ (ℓ - 2) := by
            rw [laplacian_pow hξ_cd2 (by omega), abs_mul, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg ℓ), abs_of_nonneg (pow_nonneg hξ_pos.le _)]
            calc (ℓ : ℝ) * (ξ x) ^ (ℓ - 2) *
                  |((ℓ : ℝ) - 1) * ‖gradient ξ x‖ ^ 2 + ξ x * laplacian ξ x|
                ≤ (ℓ : ℝ) * (ξ x) ^ (ℓ - 2) *
                    ((((ℓ : ℝ) - 1) * C ^ 2 + C) * R ^ (-2 : ℝ)) := by gcongr
              _ = (cLap * R ^ (-2 : ℝ)) * (ξ x) ^ (ℓ - 2) := by dsimp [cLap]; ring
          have hlap_rpow : |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1)) ≤
              (cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1)))) *
                ((ξ x) ^ (ℓ - 2)) ^ (p / (p - 1)) := by
            calc |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1))
                ≤ ((cLap * R ^ (-2 : ℝ)) * (ξ x) ^ (ℓ - 2)) ^ (p / (p - 1)) :=
                  Real.rpow_le_rpow (abs_nonneg _) hlap_pow_abs (by positivity)
              _ = (cLap ^ (p / (p - 1)) * (R ^ (-2 : ℝ)) ^ (p / (p - 1))) *
                    ((ξ x) ^ (ℓ - 2)) ^ (p / (p - 1)) := by
                  rw [Real.mul_rpow (by positivity) (pow_nonneg hξ_pos.le _),
                    Real.mul_rpow hcLap_nn (Real.rpow_nonneg hR_pos.le _)]
              _ = (cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1)))) *
                    ((ξ x) ^ (ℓ - 2)) ^ (p / (p - 1)) := by
                  rw [← Real.rpow_mul hR_pos.le,
                    show (-2 : ℝ) * (p / (p - 1)) = -(2 * p / (p - 1)) by ring]
          have hξ_pow_eq : ((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) * ((ξ x) ^ (ℓ - 2)) ^ (p / (p - 1)) =
              (ξ x) ^ ((ℓ : ℝ) - 2 * p / (p - 1)) := by
            rw [← Real.rpow_natCast (ξ x) ℓ, ← Real.rpow_natCast (ξ x) (ℓ - 2),
              ← Real.rpow_mul hξ_pos.le, ← Real.rpow_mul hξ_pos.le, ← Real.rpow_add hξ_pos]
            congr 1
            have hcast : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ ℓ), Nat.cast_two]
            rw [hcast]
            field_simp [hp1.ne']
            ring
          have hξ_pow_le1 : (ξ x) ^ ((ℓ : ℝ) - 2 * p / (p - 1)) ≤ 1 :=
            Real.rpow_le_one hξ_pos.le hξ_le1 (sub_nonneg.mpr hℓ_exp)
          dsimp [gSpace]
          calc ((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) * |laplacian (fun y ↦ (ξ y) ^ ℓ) x| ^ (p / (p - 1))
              ≤ ((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) *
                  ((cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1)))) *
                    ((ξ x) ^ (ℓ - 2)) ^ (p / (p - 1))) := by gcongr
            _ = (cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1)))) *
                  (((ξ x) ^ ℓ) ^ (-(p - 1)⁻¹) * ((ξ x) ^ (ℓ - 2)) ^ (p / (p - 1))) := by ring
            _ = (cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1)))) *
                  (ξ x) ^ ((ℓ : ℝ) - 2 * p / (p - 1)) := by rw [hξ_pow_eq]
            _ ≤ (cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1)))) * 1 := by gcongr
            _ = cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1))) := mul_one _
    · rw [Set.indicator_of_notMem hxB, hg_zero_out x hxB]
  have hg_meas : Measurable gSpace := by
    have hpow_cd2 : ContDiff ℝ 2 (fun y ↦ (ξ y) ^ ℓ) := hξ_cd2.pow ℓ
    have hgrad_cd : ContDiff ℝ 1 (gradient (fun y ↦ (ξ y) ^ ℓ)) :=
      ContDiff.gradient_right (n := 2) (m := 1) hpow_cd2 le_rfl
    have hhess_cont : Continuous (fderiv ℝ (gradient (fun y ↦ (ξ y) ^ ℓ))) :=
      hgrad_cd.continuous_fderiv one_ne_zero
    have hlap_cont : Continuous (laplacian (fun y ↦ (ξ y) ^ ℓ)) := by
      change Continuous (fun x ↦ ∑ i : Fin N,
        inner ℝ (fderiv ℝ (gradient (fun y ↦ ξ y ^ ℓ)) x (EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1))
      fun_prop
    have hξ_cont : Continuous ξ := hξ_cd.continuous
    exact ((hξ_cont.pow ℓ).measurable.pow_const _).mul (hlap_cont.abs.measurable.pow_const _)
  let cSpaceConst : ℝ := cLap ^ (p / (p - 1)) * R ^ (-(2 * p / (p - 1)))
  have hind_int : Integrable
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).indicator
        (fun _ ↦ cSpaceConst)) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hg_int : Integrable gSpace := by
    refine hind_int.mono' hg_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hg_nn : 0 ≤ gSpace x := by
      dsimp [gSpace]
      exact mul_nonneg (Real.rpow_nonneg (pow_nonneg (hξ_rng x).1 ℓ) _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
    exact hg_bound x
  have hprod_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ fTime q.1 * gSpace q.2)
      (Ioc a T ×ˢ univ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf_int.mul_prod hg_int.integrableOn
  have hae_eq :
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
          |laplacian (fun y ↦ φ (q.1, y)) q.2| ^ (p / (p - 1)))
      =ᶠ[ae (volume.restrict (Ioc a T ×ˢ univ))]
      fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ fTime q.1 * gSpace q.2 := by
    have hdiff : (Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) \
        (Ioo a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) ⊆
        ({T} : Set ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) := by
      rintro ⟨t, x⟩ ⟨⟨⟨hat, htT⟩, _⟩, hnot⟩
      refine ⟨?_, mem_univ _⟩
      simp only [mem_prod, mem_Ioo, mem_univ, and_true, not_and_or, not_lt] at hnot
      rcases hnot with h1 | h2
      · linarith
      · exact mem_singleton_iff.mpr (le_antisymm htT h2)
    have hnull : volume ((Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) \
        (Ioo a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))))) = 0 := by
      refine measure_mono_null hdiff ?_
      rw [Measure.volume_eq_prod (α := ℝ) (β := EuclideanSpace ℝ (Fin N)),
        Measure.prod_prod (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (EuclideanSpace ℝ (Fin N))))]
      simp
    have hae_Ioo : ∀ᵐ q ∂volume.restrict (Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))),
        q ∈ Ioo a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
      have hcompl :
          {q : ℝ × EuclideanSpace ℝ (Fin N) | q ∈ Ioc a T ×ˢ univ → q ∈ Ioo a T ×ˢ univ}ᶜ ⊆
          (Ioc a T ×ˢ univ) \ (Ioo a T ×ˢ univ) := by
        intro q hq
        simp only [mem_compl_iff, mem_ofPred_eq, not_imp] at hq
        exact ⟨hq.1, hq.2⟩
      exact measure_mono_null hcompl hnull
    filter_upwards [hae_Ioo] with q hq
    exact k2_integrand_eq ha haT hp (fun x ↦ (hξ_rng x).1) hℓ3 hq.1 q.2
  refine ⟨hprod_int.congr_fun_ae hae_eq.symm, ?_⟩
  have hK2_eq : k2Integral a T γ p φ = (∫ t in Ioc a T, fTime t) * (∫ x, gSpace x) := by
    unfold k2Integral
    rw [integral_congr_ae hae_eq, Measure.volume_eq_prod, setIntegral_prod_mul]
    simp
  have hK21_le : (∫ t in Ioc a T, fTime t) ≤
      (1 - γ / (p - 1))⁻¹ * (Real.log (T / a)) ^ (1 - γ / (p - 1)) := by
    have hmono : (∫ t in Ioc a T, fTime t) ≤
        ∫ t in Ioc a T, (Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹ := by
      refine setIntegral_mono_ae_restrict hf_int hlog_int ?_
      change ∀ᵐ t ∂volume.restrict (Ioc a T), fTime t ≤ _
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hae_Ioo : ∀ᵐ t ∂volume, t ∈ Ioc a T → t ∈ Ioo a T := by
        have hsub : {t : ℝ | t ∈ Ioc a T → t ∈ Ioo a T}ᶜ ⊆ {T} := by
          intro t ht
          simp only [mem_compl_iff, mem_ofPred_eq, mem_Ioc, mem_Ioo, not_imp, not_and_or,
            not_lt] at ht
          rcases ht.2 with h1 | h2
          · linarith [ht.1.1]
          · exact mem_singleton_iff.mpr (le_antisymm ht.1.2 h2)
        exact measure_mono_null hsub (measure_singleton T)
      filter_upwards [hae_Ioo] with t ht hIoc
      exact (le_abs_self (fTime t)).trans (hf_bound t (ht hIoc))
    have hlog_val : (∫ t in Ioc a T, (Real.log (t / a)) ^ (-γ / (p - 1)) * t⁻¹) =
        (1 - γ / (p - 1))⁻¹ * (Real.log (T / a)) ^ (1 - γ / (p - 1)) := by
      simpa [neg_div] using integral_log_div_rpow_mul_inv hβ ha haT
    rwa [hlog_val] at hmono
  have hvol_nn : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_nonneg
  have hK22_le : (∫ x, gSpace x) ≤
      (cLap ^ (p / (p - 1)) *
        ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))) *
        R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
    have hexp_R : -(2 * p / (p - 1)) + (N : ℝ) = (N : ℝ) - 2 * p / (p - 1) := by ring
    calc (∫ x, gSpace x)
        ≤ ∫ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).indicator
            (fun _ ↦ cSpaceConst) x := integral_mono hg_int hind_int hg_bound
      _ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)) * cSpaceConst := by
          rw [integral_indicator Metric.isClosed_closedBall.measurableSet]
          simp [Measure.real, smul_eq_mul]
      _ = ((2 * R) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) *
            cSpaceConst := by
          rw [Measure.real, Measure.addHaar_closedBall volume 0 (by positivity),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
          rfl
      _ = (cLap ^ (p / (p - 1)) *
            ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))) *
            (R ^ (-(2 * p / (p - 1))) * R ^ (N : ℝ)) := by
          dsimp [cSpaceConst]
          rw [mul_pow, ← Real.rpow_natCast R N]
          ring
      _ = (cLap ^ (p / (p - 1)) *
            ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))) *
            R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
          rw [← Real.rpow_add hR_pos, hexp_R]
  have hK21_nn : 0 ≤ ∫ t in Ioc a T, fTime t := setIntegral_nonneg measurableSet_Ioc fun t ht ↦ by
    dsimp [fTime]
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg ((one_le_div ha).mpr ht.1.le)) _)
      (etaProfile_nonneg ha haT ⟨ht.1.le, ht.2⟩)
  have hK22_nn : 0 ≤ ∫ x, gSpace x := integral_nonneg fun x ↦ by
    dsimp [gSpace]
    exact mul_nonneg (Real.rpow_nonneg (pow_nonneg (hξ_rng x).1 ℓ) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hcoeff_nn : 0 ≤ (1 - γ / (p - 1))⁻¹ * (Real.log (T / a)) ^ (1 - γ / (p - 1)) :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hβ.le))
      (Real.rpow_nonneg (Real.log_nonneg ((one_le_div ha).mpr haT.le)) _)
  rw [hK2_eq]
  calc (∫ t in Ioc a T, fTime t) * (∫ x, gSpace x)
      ≤ ((1 - γ / (p - 1))⁻¹ * (Real.log (T / a)) ^ (1 - γ / (p - 1))) *
          ((cLap ^ (p / (p - 1)) *
            ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))) *
            R ^ ((N : ℝ) - 2 * p / (p - 1))) :=
        mul_le_mul hK21_le hK22_le hK22_nn hcoeff_nn
    _ = ((1 - γ / (p - 1))⁻¹ *
          (((ℓ : ℝ) * (((ℓ : ℝ) - 1) * C ^ 2 + C)) ^ (p / (p - 1)) *
            ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)))) *
          (Real.log (T / a)) ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
        dsimp [cLap]; ring

end SeparatedEstimates

end Papers.arxiv_2201_11229
