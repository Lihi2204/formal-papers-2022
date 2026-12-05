module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cunha, Gauthier Gidel, Fabian
   Pedregosa, Damien Scieur, Courtney Paquette, "Only Tails Matter: Average-Case Universality
   and Robustness in the Convex Regime", arXiv:2206.09901v1, https://arxiv.org/abs/2206.09901.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09901.NesterovBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Average-Case Convergence Rates of Nesterov's Accelerated Method

Formalization of the three-regime average-case convergence rates of Nesterov's accelerated method
under edge-concentrated spectral distributions, together with a slow-logarithmic oscillatory
counterexample refuting strict asymptotic equivalence under the standing edge-concentration
assumption, from Cunha, Gidel, Pedregosa, Scieur, and Paquette, *Only Tails Matter: Average-Case
Universality and Robustness in the Convex Regime* (`arXiv:2206.09901v1`), under standard Lean
axioms.

## Main declarations

* `Optimization.integral_betaSpectralDist_nesterovPoly_sq_mul_pow_isTheta`,
  `Optimization.integral_nesterovPoly_sq_mul_pow_isTheta`,
  `Optimization.integral_nesterovPoly_sq_mul_id_isTheta`,
  `Optimization.integral_nesterovPoly_sq_mul_sq_isTheta`,
  `Optimization.expected_nesterovIter_averageCase_rates`.
* `Optimization.exists_hasEdgeConcentration_nesterov_not_tendsto`,
  `Optimization.nesterov_not_asymptotically_equiv_counterexample`.

## Source correspondence

* `main.tex` (Section 4, lines 577–598; Appendix C, lines
  974–1038): Theorem 4.4 (`\label{the: neste rates}`).

## Formalization notes

* Theorem 4.4 (`\label{the: neste rates}`, lines 579–594, 979–989): the stated rates hold up to
  two-sided multiplicative constants (`=Θ[Filter.atTop]`), whereas strict asymptotic equivalence
  `\sim C'_{1,\nu} t^{-(\xi + 7/2)}` fails in general under Standing Assumption 4.1
  (`HasEdgeConcentration`), as proved in `nesterov_not_asymptotically_equiv_counterexample` at
  `L = 1, τ = 0, ξ = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal NNReal Polynomial ProbabilityTheory Topology

namespace Papers.arxiv_2206_09901

namespace Optimization

/-! ### 5. Nesterov Average-Case Rates and Oscillatory Counterexample -/

/-- Three-regime average-case polynomial moment rate of Nesterov's accelerated method under
`betaSpectralDist L τ ξ` (`0 < L`, `-1 < τ`, `-1 < ξ`). -/
theorem integral_betaSpectralDist_nesterovPoly_sq_mul_pow_isTheta {L τ ξ : ℝ} (hL : 0 < L)
    (hτ : -1 < τ) (hξ : -1 < ξ) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.nesterovPoly L t).eval x) ^ 2 * x ^ l
        ∂(ProbabilityTheory.betaSpectralDist L τ ξ)) =Θ[atTop]
      nesterovAverageRate ξ l := by
  obtain ⟨c₀, C₀, hc₀, _, hsand⟩ := exists_betaSpectralDist_nesterovPoly_sandwich hL hτ hξ l
  refine ⟨Asymptotics.IsBigO.of_bound C₀ ?_, Asymptotics.IsBigO.of_bound c₀⁻¹ ?_⟩ <;>
    (filter_upwards [hsand, eventually_ge_atTop 2] with t ht ht2
     have hr := nesterovAverageRate_pos ξ l ht2
     simp only [Real.norm_of_nonneg (le_trans (mul_nonneg hc₀.le hr.le) ht.1),
       Real.norm_of_nonneg hr.le])
  · exact ht.2
  · exact (le_inv_mul_iff₀ hc₀).mpr ht.1

/-- Universal three-regime average-case polynomial moment rate of Nesterov's accelerated method
under any edge-concentrated spectral distribution `HasEdgeConcentration L τ ξ ν`. -/
theorem integral_nesterovPoly_sq_mul_pow_isTheta {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.nesterovPoly L t).eval x) ^ 2 * x ^ l ∂ν) =Θ[atTop]
      nesterovAverageRate ξ l :=
  ProbabilityTheory.isTheta_of_betaSpectralDist hν
    (fun t ↦ (((Polynomial.nesterovPoly L t).continuous).pow 2).mul (continuous_pow l))
    (fun _ _ hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx.1 l))
    (integral_betaSpectralDist_nesterovPoly_sq_mul_pow_isTheta hν.L_pos hν.τ_gt hν.ξ_gt l)

/-- Specialization of `integral_nesterovPoly_sq_mul_pow_isTheta` at `l = 1` (objective gap rate
`Θ(nesterovAverageRate ξ 1 t)`). -/
theorem integral_nesterovPoly_sq_mul_id_isTheta {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.nesterovPoly L t).eval x) ^ 2 * x ∂ν) =Θ[atTop]
      nesterovAverageRate ξ 1 := by
  simpa only [pow_one] using integral_nesterovPoly_sq_mul_pow_isTheta hν 1

/-- Specialization of `integral_nesterovPoly_sq_mul_pow_isTheta` at `l = 2` (squared gradient norm
rate `Θ(t ^ (-(ξ + 9 / 2)))`). -/
theorem integral_nesterovPoly_sq_mul_sq_isTheta {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.nesterovPoly L t).eval x) ^ 2 * x ^ 2 ∂ν) =Θ[atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + 9 / 2))) := by
  have h := integral_nesterovPoly_sq_mul_pow_isTheta hν 2
  rwa [show nesterovAverageRate ξ 2 = fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + 9 / 2)) from
    funext (nesterovAverageRate_two_of_gt hν.ξ_gt)] at h

/-- Three-regime average-case convergence rates of Nesterov's accelerated method
`nesterovIter H xStar L x₀` on random SPD quadratics whose expected spectral distribution satisfies
`HasEdgeConcentration L τ ξ` with independent initialization error of covariance `R ^ 2 • I_d`
(`R ≠ 0`): expected objective gap `Θ(nesterovAverageRate ξ 1 t)`, expected squared gradient norm
`Θ(t ^ (-(ξ + 9 / 2)))`, and expected squared iterate distance `Θ(nesterovAverageRate ξ 0 t)`. -/
theorem expected_nesterovIter_averageCase_rates {Ω : Type*} [MeasureSpace Ω] {d : ℕ} (hd : 0 < d)
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ} (hR : R ≠ 0)
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    {L τ ξ : ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ
      (ProbabilityTheory.expectedSpectralDist hd H hH)) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ nesterovIter (H ω) (xStar ω) L (x₀ ω) t
    ((fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ)
        =Θ[atTop] nesterovAverageRate ξ 1) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ)
        =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + 9 / 2)))) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ)
        =Θ[atTop] nesterovAverageRate ξ 0) := by
  intro x
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have hH_int : ∀ m : ℕ, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ :=
    ProbabilityTheory.integrable_trace_pow_of_hasFiniteMoments hd hH hH_meas
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  have hx_poly : ∀ t ω, x t ω - xStar ω =
      Polynomial.aeval (H ω).toEuclideanLin (Polynomial.nesterovPoly L t) (x₀ ω - xStar ω) :=
    fun t ω ↦ nesterovIter_eq_aeval_nesterovPoly (H ω) (xStar ω) L (x₀ ω) t
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun t : ℕ ↦
        ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2 / 2) * ∫ lam, ((Polynomial.nesterovPoly L t).eval lam) ^ 2 *
          lam ∂(ProbabilityTheory.expectedSpectralDist hd H hH) from funext fun t ↦ by
      simp only [quadObj_at_xStar, sub_zero]
      exact ProbabilityTheory.expected_quadObj_eq hd hH hH_meas x t (Polynomial.nesterovPoly L t)
        (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_nesterovPoly_sq_mul_id_isTheta hν).const_mul_left
      (div_ne_zero (mul_ne_zero hd_ne hR2_ne) two_ne_zero)
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((Polynomial.nesterovPoly L t).eval lam) ^ 2 *
          lam ^ 2 ∂(ProbabilityTheory.expectedSpectralDist hd H hH) from funext fun t ↦
      ProbabilityTheory.expected_sq_norm_quadGrad_eq hd hH hH_meas x t
        (Polynomial.nesterovPoly L t) (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_nesterovPoly_sq_mul_sq_isTheta hν).const_mul_left (mul_ne_zero hd_ne hR2_ne)
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((Polynomial.nesterovPoly L t).eval lam) ^ 2
          ∂(ProbabilityTheory.expectedSpectralDist hd H hH) from funext fun t ↦
      ProbabilityTheory.expected_sq_norm_sub_eq hd hH hH_meas x t (Polynomial.nesterovPoly L t)
        (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    have h0 := integral_nesterovPoly_sq_mul_pow_isTheta hν 0; simp only [pow_zero, mul_one] at h0
    exact h0.const_mul_left (mul_ne_zero hd_ne hR2_ne)

private lemma integral_betaSpectralDist_one_zero_zero (f : ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.betaSpectralDist 1 0 0) = ∫ x in (0 : ℝ)..1, f x := by
  have hb11 : _root_.ProbabilityTheory.beta (0 + 1) (0 + 1) = 1 := by
    rw [zero_add]
    have h := TauCeti.integral_rpow_mul_one_sub_rpow zero_lt_one zero_lt_one
    simp only [sub_self, Real.rpow_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one] at h
    exact h.symm
  rw [ProbabilityTheory.integral_betaSpectralDist_eq zero_lt_one (by norm_num) (by norm_num) f,
    hb11, Real.one_rpow, mul_one, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp

private lemma nesterovPoly_sq_mul_id_intervalIntegral_le {n : ℕ} (hn1 : 1 ≤ n)
    {u v r₁ r₂ : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ Real.sqrt (1 - v))
    (hr₂ : Real.sqrt (1 - u) ≤ r₂) (hr₂1 : r₂ ≤ 1) :
    ∫ x in u..v, ((Polynomial.nesterovPoly 1 (n + 1)).eval x) ^ 2 * x ≤
      4 * ((n : ℝ) ^ (-2 : ℝ) * ∫ r in r₁..r₂, nesCoreIntegrand (2 * (n : ℝ) + 5) 1 n r) := by
  let α : ℝ := Real.sqrt (1 - v); let β : ℝ := Real.sqrt (1 - u)
  let g : ℝ → ℝ := fun x ↦ ((Polynomial.nesterovPoly 1 (n + 1)).eval x) ^ 2 * x
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := fun r : ℝ ↦ 1 - r ^ 2) (f' := fun r : ℝ ↦ -2 * r) (g := g) (a := α) (b := β)
    (fun r _ ↦ ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).congr_deriv (by ring))
    (Continuous.continuousOn (by fun_prop))
    ((((Polynomial.nesterovPoly 1 (n + 1)).continuous).pow 2).mul continuous_id)
  rw [show 1 - α ^ 2 = v by dsimp [α]; rw [Real.sq_sqrt (by linarith)]; ring,
    show 1 - β ^ 2 = u by dsimp [β]; rw [Real.sq_sqrt (by linarith)]; ring] at hsub
  have ht_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have heq_int : ∫ x in u..v, g x = (2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
      ∫ r in α..β, nesSqIntegrand (2 * (n : ℝ) + 5) 1 n r := by
    rw [intervalIntegral.integral_symm v u, ← hsub, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext r
    have hnes := Polynomial.nesterovPoly_eval_one_sub_sq one_ne_zero (by omega : 1 ≤ n + 1) r
    rw [one_mul, Nat.add_sub_cancel] at hnes
    simp only [Function.comp_apply, g, hnes, nesSqIntegrand_def, Real.rpow_one]
    rw [show r ^ (2 * (n : ℝ) + 5) = r ^ (2 * n + 5) by
      rw [← Real.rpow_natCast r (2 * n + 5)]; congr 1; push_cast; ring]
    field_simp [ht_ne]; ring
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hαβ : α ≤ β := Real.sqrt_le_sqrt (by linarith)
  have hβ1 : β ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  obtain ⟨hsq_lo, hsq_hi⟩ := nesSqIntegrand_sandwich (q := 2 * (n : ℝ) + 5) (p := 1)
    (by positivity) (by norm_num) n α β hα0 hαβ hβ1
  rw [Real.rpow_one, max_eq_right one_le_two] at hsq_hi
  rw [Real.rpow_one, min_eq_left one_le_two, one_mul] at hsq_lo
  have hcore_nn : 0 ≤ ∫ r in α..β, nesCoreIntegrand (2 * (n : ℝ) + 5) 1 n r :=
    intervalIntegral.integral_nonneg hαβ fun _ hr ↦
      nesCoreIntegrand_nonneg n (hα0.trans hr.1) (hr.2.trans hβ1)
  have ht2_le : 2 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hn_pos)
      (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast Nat.le_succ n) 2)) zero_le_two
  have hext := intervalIntegral.integral_mono_interval hr₁ hαβ hr₂
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hy ↦
      nesCoreIntegrand_nonneg n (hr₁0.trans hy.1.le) (hy.2.trans hr₂1))
    (intervalIntegrable_nesCoreIntegrand (q := 2 * (n : ℝ) + 5) (p := 1)
      (by positivity) (by norm_num) n r₁ r₂ hr₁0 ((hr₁.trans hαβ).trans hr₂) hr₂1)
  rw [heq_int]
  exact ((mul_le_mul ht2_le hsq_hi (hcore_nn.trans hsq_lo) (by positivity)).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hext (Real.rpow_nonneg hn_pos.le _)) (by positivity))

private lemma tendsto_div_of_isEquivalent_const_mul {u r : ℕ → ℝ}
    (hr : ∀ᶠ t : ℕ in atTop, r t ≠ 0) {C : ℝ} (heq : u ~[atTop] fun t ↦ C * r t) :
    Tendsto (fun t ↦ u t / r t) atTop (nhds C) := by
  have ho : (fun t ↦ u t - C * r t) =o[atTop] r :=
    heq.isLittleO.trans_isBigO ((Asymptotics.isBigO_refl r atTop).const_mul_left C)
  have hlim := ho.tendsto_div_nhds_zero.add_const C; rw [zero_add] at hlim
  exact hlim.congr'
    (hr.mono fun t hrt ↦ by rw [sub_div, mul_div_cancel_right₀ C hrt, sub_add_cancel])

/-- Slow-logarithmic oscillatory spectral counterexample (`L = 1, τ = 0, ξ = 0`): there exists a
probability measure `ν` satisfying `HasEdgeConcentration 1 0 0 ν` on which the Nesterov objective
moment `∫ nesterovPoly(1, t)(λ)^2 λ dν` has exact order `Θ(t ^ (-7 / 2))` yet admits no asymptotic
constant `C` with `(∫ ...) / t ^ (-7 / 2) → C` or `(∫ ...) ~ C * t ^ (-7 / 2)`. -/
theorem exists_hasEdgeConcentration_nesterov_not_tendsto :
    ∃ ν : Measure ℝ, ProbabilityTheory.HasEdgeConcentration 1 0 0 ν ∧
      ((fun t : ℕ ↦ ∫ x, ((Polynomial.nesterovPoly 1 t).eval x) ^ 2 * x ∂ν) =Θ[atTop]
        (fun t : ℕ ↦ (t : ℝ) ^ (-(7 / 2 : ℝ)))) ∧
      (¬ ∃ C : ℝ, Tendsto
        (fun t : ℕ ↦ (∫ x, ((Polynomial.nesterovPoly 1 t).eval x) ^ 2 * x ∂ν) /
          (t : ℝ) ^ (-(7 / 2 : ℝ))) atTop (nhds C)) ∧
      (¬ ∃ C : ℝ, (fun t : ℕ ↦ ∫ x, ((Polynomial.nesterovPoly 1 t).eval x) ^ 2 * x ∂ν)
        ~[atTop] (fun t : ℕ ↦ C * (t : ℝ) ^ (-(7 / 2 : ℝ)))) := by
  let g : ℕ → ℝ → ℝ := fun t x ↦ ((Polynomial.nesterovPoly 1 t).eval x) ^ 2 * x
  let r : ℕ → ℝ := fun t ↦ (t : ℝ) ^ (-(7 / 2 : ℝ))
  have hrate_eq : nesterovAverageRate 0 1 = r := funext fun t ↦ by
    simpa only [zero_add] using nesterovAverageRate_one_of_gt (by norm_num : -1 / 2 < (0 : ℝ)) t
  obtain ⟨c₀, C₀, hc₀, hC₀, hsand_B⟩ := exists_betaSpectralDist_nesterovPoly_sandwich
    (L := 1) (τ := 0) (ξ := 0) zero_lt_one (by norm_num) (by norm_num) 1
  have hsand : ∀ᶠ t : ℕ in atTop,
      c₀ * r t ≤ (∫ x in (0 : ℝ)..1, g t x) ∧ (∫ x in (0 : ℝ)..1, g t x) ≤ C₀ * r t :=
    hsand_B.mono fun t ht ↦ by
      simpa only [pow_one, integral_betaSpectralDist_one_zero_zero, hrate_eq] using ht
  have hr_pos : ∀ᶠ t : ℕ in atTop, 0 < r t :=
    (eventually_ge_atTop 1).mono fun t ht ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _
  obtain ⟨δ₀, K₀, K_mid, K_far, _, hK₀, hK_mid, hK_far, hsplit⟩ :=
    nesCoreIntegrand_gt_theta_bounds (τ := 0) (p := 1) (by norm_num) (by norm_num)
  have hceil1 : ⌈(1 : ℝ)⌉₊ = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
      (Nat.lt_ceil.mpr (by norm_num : ((0 : ℕ) : ℝ) < 1))
  have hconc : ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ t : ℕ in atTop,
      (∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-1 : ℝ)), g t x) +
        (∫ x in (min 1 (δ⁻¹ * (t : ℝ) ^ (-1 : ℝ)))..1, g t x) ≤ ε * r t := by
    intro ε hε
    let K : ℝ := 64 * (K_mid + 8 * K_far); have hK : 0 < K := by positivity
    let δ : ℝ := min (1 / 8) ((ε / (2 * K)) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hε (by positivity)))
    have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
    have hδ_lt1 : δ < 1 := hδ_le8.trans_lt (by norm_num)
    have hδ_half : K * δ ^ (1 / 2 : ℝ) ≤ ε / 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
        (Real.sqrt_sq (div_pos hε (by positivity)).le)) hK.le).trans_eq (by field_simp [hK.ne'])
    have hev_err : ∀ᶠ t : ℕ in atTop, 64 * K₀ * ((t - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / 2 := by
      have hlim : Tendsto
          (fun t : ℕ ↦ 64 * K₀ * ((t - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
        simpa only [mul_zero, Function.comp_apply] using
          (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))).const_mul (64 * K₀))
      exact (hlim.eventually (gt_mem_nhds (half_pos hε))).mono fun _ ht ↦ ht.le
    let N_base : ℕ := max (max 2 (⌈2 * δ₀⌉₊ + 1))
      (max (⌈δ₀ / δ⌉₊ + 1) (max (⌈δ⁻¹⌉₊ + 1) (⌈(4 * δ)⁻¹⌉₊ + 1)))
    refine ⟨δ, ⟨hδ_pos, hδ_lt1⟩, ?_⟩
    filter_upwards [hev_err, eventually_ge_atTop (N_base + 1)] with t herr ht_N
    let n : ℕ := t - 1; have ht_eq : t = n + 1 := by omega
    have hn_N : N_base ≤ n := by omega
    have hn_base : max 2 (⌈2 * δ₀⌉₊ + 1) ≤ n := (le_max_left _ _).trans hn_N
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn_base
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hn_le_t : (n : ℝ) ≤ (t : ℝ) := by rw [ht_eq]; exact_mod_cast Nat.le_succ n
    have ht_le_2n : (t : ℝ) ≤ 2 * (n : ℝ) := by
      rw [ht_eq]; push_cast; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
    have hr_n_le : (n : ℝ) ^ (-(7 / 2 : ℝ)) ≤ 16 * r t := by
      have h1 := (nesterovAverageRate_succ_sandwich (by norm_num : (-1 : ℝ) < 0) 1 hn2).2
      rw [hrate_eq, ← ht_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; norm_num)).trans_eq
          (by norm_num : (2 : ℝ) ^ (4 : ℝ) = 16))
        (Real.rpow_nonneg ht_pos.le _))
    let a : ℝ := δ * (t : ℝ) ^ (-1 : ℝ)
    let b : ℝ := min 1 (δ⁻¹ * (t : ℝ) ^ (-1 : ℝ))
    have ha_pos : 0 < a := by positivity
    have ha_le_w1 : a ≤ δ / (n : ℝ) := by
      rw [show a = δ / (t : ℝ) by dsimp [a]; rw [Real.rpow_neg_one, div_eq_mul_inv]]
      exact div_le_div_of_nonneg_left hδ_pos.le hn_pos hn_le_t
    have hδ_lt_n : δ < (n : ℝ) := hδ_lt1.trans_le (by exact_mod_cast (by omega : 1 ≤ n))
    have hw1_lt1 : δ / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hδ_lt_n
    have hδ_n : δ₀ ≤ δ * (n : ℝ) := by
      have h1 : δ₀ / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans <| by
        exact_mod_cast (Nat.le_succ _).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans hn_N))
      linarith [(div_le_iff₀ hδ_pos).mp h1]
    have hsqrt_a : 1 - δ / (n : ℝ) ≤ Real.sqrt (1 - a) := (sub_le_sub_left ha_le_w1 1).trans <|
      (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    obtain ⟨hsp1, _⟩ := hsplit n hn_base δ hδ_pos hδ_n hδ_lt_n
    simp only [mul_zero, add_zero] at hsp1
    have htail1 : ∫ x in (0 : ℝ)..a, g t x ≤
        (64 * K₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + 64 * K_mid * δ ^ (1 / 2 : ℝ)) * r t := by
      have hstep1 := nesterovPoly_sq_mul_id_intervalIntegral_le (n := n) (by omega)
        le_rfl ha_pos.le (ha_le_w1.trans_lt hw1_lt1).le
        (sub_nonneg.mpr hw1_lt1.le) hsqrt_a (by rw [sub_zero, Real.sqrt_one]) le_rfl
      rw [← ht_eq] at hstep1
      rw [show -2 * ((1 : ℝ) + 1) = (-4 : ℝ) by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show -((1 : ℝ) + 5 / 2) = -(7 / 2 : ℝ) by norm_num,
        show (n : ℝ) ^ (-4 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(7 / 2 : ℝ)) by
          rw [← Real.rpow_add hn_pos]; norm_num] at hsp1
      exact (hstep1.trans (mul_le_mul_of_nonneg_left hsp1 (by positivity))).trans <|
        (by ring : 4 * (K₀ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(7 / 2 : ℝ))) +
            K_mid * δ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 2 : ℝ))) =
          4 * (K₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + K_mid * δ ^ (1 / 2 : ℝ)) *
            (n : ℝ) ^ (-(7 / 2 : ℝ))).trans_le
        ((mul_le_mul_of_nonneg_left hr_n_le (by positivity)).trans_eq (by ring))
    have hb_lt1 : δ⁻¹ * (t : ℝ) ^ (-1 : ℝ) < 1 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_one ht_pos]
      have h1 : δ⁻¹ < (n : ℝ) := (Nat.le_ceil _).trans_lt <| by
        exact_mod_cast (Nat.lt_succ_self ⌈δ⁻¹⌉₊).trans_le
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_N)))
      linarith
    have hθ2_lt_n : (4 * δ)⁻¹ < (n : ℝ) := (Nat.le_ceil _).trans_lt <| by
      exact_mod_cast (Nat.lt_succ_self _).trans_le
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_N)))
    have hθ2_ge : δ₀ ≤ (4 * δ)⁻¹ * (n : ℝ) := by
      have h2δ₀ : 2 * δ₀ ≤ (n : ℝ) := (Nat.le_ceil _).trans <| by
        exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn_base)
      have h1_inv : (1 : ℝ) ≤ (4 * δ)⁻¹ := (one_le_inv₀ (by positivity)).mpr (by linarith)
      nlinarith
    have hb_ge_2w2 : 2 * ((4 * δ)⁻¹ / (n : ℝ)) ≤ b := by
      dsimp [b]; rw [min_eq_right hb_lt1.le, Real.rpow_neg_one, ← div_eq_mul_inv]
      exact (by field_simp [hδ_pos.ne', hn_pos.ne']; ring :
        2 * ((4 * δ)⁻¹ / (n : ℝ)) = δ⁻¹ / (2 * (n : ℝ))).trans_le
        (div_le_div_of_nonneg_left (by positivity) ht_pos ht_le_2n)
    have hb_pos : 0 < b := by positivity
    have hb_lt1' : b < 1 := min_lt_iff.mpr (Or.inr hb_lt1)
    have hsqrt_b : Real.sqrt (1 - b) ≤ 1 - (4 * δ)⁻¹ / (n : ℝ) := by
      have h1 : Real.sqrt (1 - b) ≤ 1 - b / 2 :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
      linarith
    obtain ⟨_, hsp2⟩ := hsplit n hn_base (4 * δ)⁻¹ (by positivity) hθ2_ge hθ2_lt_n
    simp only [mul_zero, add_zero, hceil1] at hsp2
    have htail2 : ∫ x in b..1, g t x ≤ (64 * (8 * K_far) * δ ^ (1 / 2 : ℝ)) * r t := by
      have hstep1 := nesterovPoly_sq_mul_id_intervalIntegral_le (n := n) (by omega)
        hb_pos.le (min_le_left _ _) le_rfl
        le_rfl (by rw [sub_self, Real.sqrt_zero]) hsqrt_b (sub_le_self 1 (by positivity))
      rw [← ht_eq] at hstep1
      rw [show (1 : ℝ) - 1 / 2 - ((1 + 1 : ℕ) : ℝ) = -(3 / 2 : ℝ) by norm_num,
        show -((1 : ℝ) + 5 / 2) = -(7 / 2 : ℝ) by norm_num] at hsp2
      have h4_rpow : ((4 * δ)⁻¹) ^ (-(3 / 2 : ℝ)) ≤ 8 * δ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one (4 * δ), ← Real.rpow_mul (by positivity),
          show (-1 : ℝ) * -(3 / 2 : ℝ) = 3 / 2 by norm_num,
          Real.mul_rpow (by positivity) hδ_pos.le,
          show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
              ← Real.rpow_mul zero_le_two]; norm_num]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)) (by positivity)
      have hsp2' := hsp2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h4_rpow hK_far.le) (Real.rpow_nonneg hn_pos.le _))
      exact (hstep1.trans (mul_le_mul_of_nonneg_left hsp2' (by positivity))).trans <|
        (by ring : 4 * (K_far * (8 * δ ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (-(7 / 2 : ℝ))) =
          (4 * (8 * K_far) * δ ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (-(7 / 2 : ℝ))).trans_le
        ((mul_le_mul_of_nonneg_left hr_n_le (by positivity)).trans_eq (by ring))
    have hsum_coeff : 64 * K₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        (64 * K_mid * δ ^ (1 / 2 : ℝ) + 64 * (8 * K_far) * δ ^ (1 / 2 : ℝ)) ≤ ε := by
      have : 64 * K_mid * δ ^ (1 / 2 : ℝ) + 64 * (8 * K_far) * δ ^ (1 / 2 : ℝ) =
          K * δ ^ (1 / 2 : ℝ) := by dsimp [K]; ring
      linarith [herr, hδ_half]
    exact (by linarith [htail1, htail2] : (∫ x in (0 : ℝ)..a, g t x) + (∫ x in b..1, g t x) ≤
      (64 * K₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        (64 * K_mid * δ ^ (1 / 2 : ℝ) + 64 * (8 * K_far) * δ ^ (1 / 2 : ℝ))) * r t).trans
      (mul_le_mul_of_nonneg_right hsum_coeff (Real.rpow_nonneg (Nat.cast_nonneg t) _))
  obtain ⟨ν, hν, hnot_lim⟩ := ProbabilityTheory.exists_oscillatoryEdgeDist_not_tendsto
    (fun t ↦ (((Polynomial.nesterovPoly 1 t).continuous).pow 2).mul continuous_id)
    (fun _ _ hx ↦ mul_nonneg (sq_nonneg _) hx.1) hr_pos hc₀ hC₀ hsand zero_lt_one hconc
  have htheta : (fun t : ℕ ↦ ∫ x, g t x ∂ν) =Θ[atTop] r :=
    hrate_eq ▸ integral_nesterovPoly_sq_mul_id_isTheta hν
  exact ⟨ν, hν, htheta, hnot_lim, fun ⟨C, heqv⟩ ↦ hnot_lim
    ⟨C, tendsto_div_of_isEquivalent_const_mul (hr_pos.mono fun _ ht ↦ ht.ne') heqv⟩⟩

/-- **Random SPD quadratic counterexample to strict asymptotic equivalence in Theorem 4.4**:
there exists a `2 × 2` random positive-definite quadratic optimization problem `(H, xStar, x₀)`
with independent isotropic initialization error (`R = 1`) and edge-concentrated expected spectral
distribution (`HasEdgeConcentration 1 0 0`, i.e. `L = 1, τ = 0, ξ = 0`) on which Nesterov's
accelerated method achieves `𝔼[f(x_t) - f(x^\star)] = Θ(t ^ (-7 / 2))`, yet admits no constant
`C` with `𝔼[f(x_t) - f(x^\star)] / t ^ (-7 / 2) → C` or
`𝔼[f(x_t) - f(x^\star)] ~ C * t ^ (-7 / 2)` as `t → ∞`. -/
theorem nesterov_not_asymptotically_equiv_counterexample :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (H : Ω → Matrix (Fin 2) (Fin 2) ℝ) (hH : ∀ ω, (H ω).PosDef)
      (xStar x₀ : Ω → EuclideanSpace ℝ (Fin 2)),
      Measurable H ∧ Measurable xStar ∧ Measurable x₀ ∧
      H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω) ∧
      (∀ i j : Fin 2, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ) ∧
      (∀ i j : Fin 2,
        ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ =
          (1 : ℝ) ^ 2 * (if i = j then 1 else 0)) ∧
      (∀ m : ℕ, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) ∧
      ProbabilityTheory.HasEdgeConcentration 1 0 0
        (ProbabilityTheory.expectedSpectralDist (by decide) H hH) ∧
      let x : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ nesterovIter (H ω) (xStar ω) 1 (x₀ ω) t
      ((fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ)
          =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(7 / 2 : ℝ)))) ∧
      (¬ ∃ C : ℝ, Tendsto
        (fun t : ℕ ↦
          (∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) /
            (t : ℝ) ^ (-(7 / 2 : ℝ))) atTop (nhds C)) ∧
      (¬ ∃ C : ℝ,
        (fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ)
          ~[atTop] (fun t : ℕ ↦ C * (t : ℝ) ^ (-(7 / 2 : ℝ)))) := by
  obtain ⟨ν, hν, htheta, hnot_lim, hnot_eqv⟩ := exists_hasEdgeConcentration_nesterov_not_tendsto
  have := hν.isProbabilityMeasure
  obtain ⟨Ω, mΩ, hprob, H, hH, xStar, x₀, hH_meas, hxStar_meas, hx₀_meas, hIndep, _, hv_int, hcov,
    htr_int, hESD⟩ := ProbabilityTheory.exists_randomQuad_of_esd (d := 2) (by decide : 0 < 2)
      (R := 1) zero_lt_one (ProbabilityTheory.measure_Ioi_zero_of_hasEdgeConcentration hν)
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  refine ⟨Ω, mΩ, hprob, H, hH, xStar, x₀, hH_meas, hxStar_meas, hx₀_meas, hIndep, hv_int, hcov,
    htr_int, hESD.symm ▸ hν, ?_⟩
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ nesterovIter (H ω) (xStar ω) 1 (x₀ ω) t
  have hobj_eq : (fun t : ℕ ↦
      ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =
      fun t : ℕ ↦ ∫ lam, ((Polynomial.nesterovPoly 1 t).eval lam) ^ 2 * lam ∂ν :=
    funext fun t ↦ by
      simp only [quadObj_at_xStar, sub_zero]
      have h1 := ProbabilityTheory.expected_quadObj_eq (by decide : 0 < 2) hH hH_meas.aemeasurable
        x t (Polynomial.nesterovPoly 1 t)
        (fun ω ↦ nesterovIter_eq_aeval_nesterovPoly (H ω) (xStar ω) 1 (x₀ ω) t)
        (hx₀_meas.sub hxStar_meas).aemeasurable hv_int hIndep hcov fun m _ ↦ htr_int m
      rw [h1, hESD]; norm_num
  change ((fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) -
        quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =Θ[atTop] _) ∧
    (¬ ∃ C : ℝ, Tendsto (fun t : ℕ ↦ (fun s : ℕ ↦
        ∫ ω, (quadObj (H ω) (xStar ω) (x s ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) t / _)
      atTop (nhds C)) ∧
    (¬ ∃ C : ℝ, (fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) -
        quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) ~[atTop] _)
  rw [hobj_eq]
  exact ⟨htheta, hnot_lim, hnot_eqv⟩

end Optimization

end Papers.arxiv_2206_09901

end
