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

public import Papers.arxiv_2201_11229.Estimates

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Blow-Up A Priori Scaling Inequalities for Global Weak Solutions

Formalizes the Section 4 a priori test-function and cutoff scaling estimates from Alotaibi,
Jleli, Ragusa, and Samet (`arXiv:2201.11229`):

- `aPriori_test_bound_re` and `aPriori_test_bound_im` (`\eqref{gest1}`--`\eqref{estJ1J2}`):
  combining the weak identities `\eqref{ws1}`--`\eqref{ws2}` with the weighted $\varepsilon$-Young
  inequality to absorb the nonlinear term $\lambda_j^2 \int_{Q_T} (\ln(t/a))^\gamma |u|^p \varphi$
  into $K_1(\varphi) + K_2(\varphi)$.
- `aPriori_cutoff_bound_re` and `aPriori_cutoff_bound_im` (`\eqref{finest-case1}`):
  substituting the separated bounds for $K_1(\varphi)$, $K_2(\varphi)$, and
  $(J_{T^-}^{1-\alpha}(t\varphi))(a, x)$ to obtain the two-scale $(T, R)$ upper bound on the
  initial-data integral.

## Main declarations

- `Papers.arxiv_2201_11229.aPriori_test_bound_re`,
  `Papers.arxiv_2201_11229.aPriori_test_bound_im`: test-function energy inequality
  `\eqref{estJ1J2}`.
- `Papers.arxiv_2201_11229.aPriori_cutoff_bound_re`,
  `Papers.arxiv_2201_11229.aPriori_cutoff_bound_im`: combined $(T, R)$ scaling bound
  `\eqref{finest-case1}`.

## Source correspondence

* `main.tex`:
  - Section 4:
    - Equations `\eqref{gest1}`--`\eqref{estJ1J2}`: `aPriori_test_bound_re`,
      `aPriori_test_bound_im`.
    - Equations `\eqref{right-term}`--`\eqref{finest-case1}`: `aPriori_cutoff_bound_re`,
      `aPriori_cutoff_bound_im`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_11229

/-! ### Integrability Helpers and Weak-Solution Energy Bounds (`\eqref{estJ1J2}`) -/

section TestFunctionEnergyBounds

private lemma integrableOn_of_compact_mul {N : ℕ} {a T : ℝ}
    {K : Set (ℝ × EuclideanSpace ℝ (Fin N))} (hK_cpt : IsCompact K)
    (hK_meas : MeasurableSet K)
    {h G : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hh_int : IntegrableOn h K)
    (hG_cont : ContinuousOn G K)
    (hG_out : ∀ q ∉ K, G q = 0) :
    IntegrableOn (fun q ↦ h q * G q) (Ioc a T ×ˢ univ) := by
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hG_cont
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hK_int : IntegrableOn (fun q ↦ h q * G q) K := by
    refine (hh_int.norm.mul_const M').mono'
      (hh_int.aestronglyMeasurable.mul (hG_cont.aestronglyMeasurable hK_meas)) ?_
    filter_upwards [ae_restrict_mem hK_meas] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hM q hq).trans (le_max_left _ _))
      (abs_nonneg _)
  have h_all : Integrable (fun q ↦ h q * G q) := by
    have hind : K.indicator (fun q ↦ h q * G q) = fun q ↦ h q * G q := by
      ext q
      by_cases hq : q ∈ K
      · rw [Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq, hG_out q hq, mul_zero]
    rw [← hind]
    exact hK_int.integrable_indicator hK_meas
  exact h_all.integrableOn

private lemma continuousOn_etaProfile {a T κ : ℝ} (ha : 0 < a) (haT : a < T) (hκ : 0 < κ) :
    ContinuousOn (etaProfile a T κ) (Icc a T) := by
  have hT : 0 < T := ha.trans haT
  intro t ht
  have ht_pos : 0 < t := ha.trans_le ht.1
  rcases eq_or_lt_of_le ht.2 with hT_eq | hlt
  · rw [hT_eq, ContinuousWithinAt, etaProfile_def, muProfile_at_T hT hκ, mul_zero]
    have hinv : Tendsto (fun s : ℝ ↦ s⁻¹) (𝓝[Icc a T] T) (𝓝 T⁻¹) :=
      (continuousAt_inv₀ hT.ne').tendsto.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun s : ℝ ↦ T / s) (𝓝[Icc a T] T) (𝓝 (T / T)) :=
      tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hT.ne'
    rw [div_self hT.ne'] at hdiv
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (T / s)) (𝓝[Icc a T] T) (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    have hrpow : Tendsto (fun s : ℝ ↦ (Real.log (T / s)) ^ κ) (𝓝[Icc a T] T) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hκ.ne'] using
        (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto.comp hlog
    have hmu : Tendsto (muProfile a T κ) (𝓝[Icc a T] T) (𝓝 0) := by
      change Tendsto (fun x ↦ Real.log (T / a) ^ (-κ) * Real.log (T / x) ^ κ) (𝓝[Icc a T] T) (𝓝 0)
      simpa using hrpow.const_mul ((Real.log (T / a)) ^ (-κ))
    have hprod : Tendsto (fun x ↦ x⁻¹ * muProfile a T κ x) (𝓝[Icc a T] T) (𝓝 0) := by
      simpa using hinv.mul hmu
    exact hprod.congr fun x ↦ (etaProfile_def a T κ x).symm
  · have hlog_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht_pos).mpr hlt)
    have heq : etaProfile a T κ =
        fun s ↦ s⁻¹ * (Real.log (T / a) ^ (-κ) * Real.log (T / s) ^ κ) :=
      funext fun s ↦ by rw [etaProfile_def, muProfile_def]
    have hcont : ContinuousAt (etaProfile a T κ) t := by
      rw [heq]
      fun_prop (disch := positivity)
    exact hcont.continuousWithinAt

private lemma continuousOn_dt_kernel {a T α κ : ℝ} (ha : 0 < a) (haT : a < T) (hακ : α < κ) :
    ContinuousOn
      (fun t : ℝ ↦ -(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
        (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ (κ - α) * t⁻¹)
      (Icc a T) := by
  have hT : 0 < T := ha.trans haT
  have hκα : 0 < κ - α := sub_pos.mpr hακ
  intro t ht
  have ht_pos : 0 < t := ha.trans_le ht.1
  rcases eq_or_lt_of_le ht.2 with hT_eq | hlt
  · rw [hT_eq, ContinuousWithinAt]
    have hzero : -(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
        (Real.log (T / a)) ^ (-κ) * (Real.log (T / T)) ^ (κ - α) * T⁻¹ = 0 := by
      simp [div_self hT.ne', Real.log_one, Real.zero_rpow hκα.ne']
    rw [hzero]
    have hdiv : Tendsto (fun s : ℝ ↦ T / s) (𝓝[Icc a T] T) (𝓝 (T / T)) :=
      tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hT.ne'
    rw [div_self hT.ne'] at hdiv
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (T / s)) (𝓝[Icc a T] T) (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    have hrpow : Tendsto (fun s : ℝ ↦ (Real.log (T / s)) ^ (κ - α)) (𝓝[Icc a T] T) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hκα.ne'] using
        (Real.continuousAt_rpow_const 0 (κ - α) (Or.inr hκα.le)).tendsto.comp hlog
    have hinv : Tendsto (fun s : ℝ ↦ s⁻¹) (𝓝[Icc a T] T) (𝓝 T⁻¹) :=
      (continuousAt_inv₀ hT.ne').tendsto.mono_left nhdsWithin_le_nhds
    simpa using ((hrpow.const_mul
      (-(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) * (Real.log (T / a)) ^ (-κ))).mul hinv)
  · have hlog_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht_pos).mpr hlt)
    have hcont : ContinuousAt
        (fun s : ℝ ↦ -(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
          (Real.log (T / a)) ^ (-κ) * (Real.log (T / s)) ^ (κ - α) * s⁻¹) t := by
      fun_prop (disch := positivity)
    exact hcont.continuousWithinAt

private lemma ae_Ioo_prod_univ {N : ℕ} {a T : ℝ} :
    ∀ᵐ q ∂volume.restrict (Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))),
      q ∈ Ioo a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) := by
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
  rw [ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
  have hcompl :
      {q : ℝ × EuclideanSpace ℝ (Fin N) | q ∈ Ioc a T ×ˢ univ → q ∈ Ioo a T ×ˢ univ}ᶜ ⊆
      (Ioc a T ×ˢ univ) \ (Ioo a T ×ˢ univ) := by
    intro q hq
    simp only [mem_compl_iff, mem_ofPred_eq, not_imp] at hq
    exact ⟨hq.1, hq.2⟩
  exact measure_mono_null hcompl hnull

private lemma pointwise_young_bound {N : ℕ} {a T γ p κ ε : ℝ} {ℓ : ℕ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : 0 < a) (haT : a < T) (hp : 1 < p) (hε : 0 < ε)
    (hξ_nn : ∀ x, 0 ≤ ξ x) (hℓ : 3 ≤ ℓ)
    {G : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} (ht : t ∈ Ioo a T) (x : EuclideanSpace ℝ (Fin N))
    (hG_zero : ξ x = 0 → G (t, x) = 0) :
    let φ := phiTest a T κ ℓ ξ
    ‖u (t, x)‖ * |G (t, x)| ≤
      ε * (Real.log (t / a) ^ γ * ‖u (t, x)‖ ^ p * φ (t, x)) +
      ((p - 1) / p) * (ε * p) ^ (-(p - 1)⁻¹) *
        ((Real.log (t / a)) ^ (-γ / (p - 1)) * (φ (t, x)) ^ (-(p - 1)⁻¹) *
          |G (t, x)| ^ (p / (p - 1))) := by
  intro φ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have ht_pos : 0 < t := ha.trans ht.1
  have hT : 0 < T := ha.trans haT
  by_cases hx : ξ x = 0
  · simp [φ, phiTest_def, hx, hG_zero hx, zero_pow (by omega : ℓ ≠ 0),
      Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hp1.ne')),
      Real.zero_rpow (div_ne_zero hp0.ne' hp1.ne')]
  · have hξ_pos : 0 < ξ x := lt_of_le_of_ne (hξ_nn x) (Ne.symm hx)
    have hta_pos : 0 < Real.log (t / a) := Real.log_pos ((one_lt_div ha).mpr ht.1)
    have hTt_pos : 0 < Real.log (T / t) := Real.log_pos ((one_lt_div ht_pos).mpr ht.2)
    have hTa_pos : 0 < Real.log (T / a) := Real.log_pos ((one_lt_div ha).mpr haT)
    have hφ_pos : 0 < φ (t, x) := by
      dsimp [φ]
      rw [phiTest_def, etaProfile_def, muProfile_def]
      positivity
    let w : ℝ := Real.log (t / a) ^ γ * φ (t, x)
    have hw_pos : 0 < w := mul_pos (Real.rpow_pos_of_pos hta_pos γ) hφ_pos
    have hy := eps_young_ineq hp hε hw_pos (norm_nonneg (u (t, x))) (abs_nonneg (G (t, x)))
    have hw_rpow : w ^ (-(p - 1)⁻¹) =
        (Real.log (t / a)) ^ (-γ / (p - 1)) * (φ (t, x)) ^ (-(p - 1)⁻¹) := by
      dsimp [w]
      rw [Real.mul_rpow (Real.rpow_nonneg hta_pos.le γ) hφ_pos.le, ← Real.rpow_mul hta_pos.le]
      congr 2
      field_simp [hp1.ne']
    have hw_assoc : ε * (w * ‖u (t, x)‖ ^ p) =
        ε * (Real.log (t / a) ^ γ * ‖u (t, x)‖ ^ p * φ (t, x)) := by
      dsimp [w]; ring
    rw [hw_assoc, hw_rpow] at hy
    exact hy

/-- **A priori test-function energy inequality (real component, `\eqref{estJ1J2}`)**:
for a global weak solution `u` with $\lambda_1 = \Re\lambda \ne 0$, $0 < a < T$, $p > 1$,
$\kappa > \max(1, \alpha)$, $\ell \ge 3$, and a smooth radial cutoff $\xi \ge 0$ supported in
$\overline{B}_{2R}(0)$,
$$\lambda_1 \int_{\mathbb{R}^N} (r_\alpha f_1 - s_\alpha f_2)
  (J_{T^-}^{1-\alpha}(t\varphi))(a, x)\,dx
  \le C_1(\lambda_1, p)\,K_2(\varphi) + C_2(\lambda_1, p)\,K_1(\varphi).$$ -/
theorem aPriori_test_bound_re {N : ℕ} {a T α γ p κ R : ℝ} {ℓ : ℕ} {lam : ℂ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsGlobalWeakSolution N a α lam γ p f u)
    (ha : 0 < a) (haT : a < T) (hα1 : α < 1) (hp : 1 < p)
    (hκ1 : 1 < κ) (hακ : α < κ) (hℓ3 : 3 ≤ ℓ)
    (hξ_cd : ContDiff ℝ ∞ ξ) (hξ_nn : ∀ x, 0 ≤ ξ x)
    (hξ_supp : tsupport ξ ⊆ Metric.closedBall 0 (2 * R))
    (hlam1 : lam.re ≠ 0)
    (hK1_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (phiTest a T κ ℓ ξ q) ^ (-(p - 1)⁻¹) *
        |deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
          (fun r ↦ r * phiTest a T κ ℓ ξ (r, q.2)) s) q.1| ^ (p / (p - 1))) (Ioc a T ×ˢ univ))
    (hK2_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (phiTest a T κ ℓ ξ q) ^ (-(p - 1)⁻¹) *
        |laplacian (fun y ↦ phiTest a T κ ℓ ξ (q.1, y)) q.2| ^ (p / (p - 1))) (Ioc a T ×ˢ univ)) :
    let φ := phiTest a T κ ℓ ξ
    let rα : ℝ := Real.cos (Real.pi * α / 2)
    let sα : ℝ := Real.sin (Real.pi * α / 2)
    let Jφ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
      MeasureTheory.hadamardIntegralRight (1 - α) T (fun r ↦ r * φ (r, q.2)) q.1
    lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * Jφ (a, x) ≤
      |lam.re| * ((p - 1) / p) * ((|lam.re| / 2) * p) ^ (-(p - 1)⁻¹) * k2Integral a T γ p φ +
      2 * |lam.re| * ((p - 1) / p) * ((|lam.re| / 4) * p) ^ (-(p - 1)⁻¹) *
        k1Integral α a T γ p φ := by
  intro φ rα sα Jφ
  have hT : 0 < T := ha.trans haT
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hφ_tf : IsTestFunction a T φ := isTestFunction_phiTest ha haT hκ1 (by omega) hξ_cd hξ_supp
  obtain ⟨hws1, _⟩ := hu.2.2 T hT φ hφ_tf
  let K : Set (ℝ × EuclideanSpace ℝ (Fin N)) := Icc a T ×ˢ Metric.closedBall 0 (2 * R)
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hK_sub : K ⊆ Ici a ×ˢ univ := prod_mono Icc_subset_Ici_self (subset_univ _)
  have hu_K : IntegrableOn u K := hu.1.integrableOn_compact_subset hK_sub hK_cpt
  have hnonlin_K : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p) K :=
    hu.2.1.integrableOn_compact_subset hK_sub hK_cpt
  have hξ_cont : Continuous ξ := hξ_cd.continuous
  have hξ_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R), ξ x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hξ_supp h)
  let indT : ℝ → ℝ := (Icc a T).indicator (fun _ ↦ (1 : ℝ))
  have hindT_eq_K : ∀ q ∈ K, indT q.1 = 1 := fun q hq ↦ Set.indicator_of_mem hq.1 _
  have hindT_eq_Ioc : ∀ q ∈ Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))), indT q.1 = 1 :=
    fun q hq ↦ Set.indicator_of_mem (Ioc_subset_Icc_self hq.1) _
  -- Integrability of the nonlinear term on Ioc a T ×ˢ univ
  let Gφ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦ indT q.1 * φ q
  have hGφ_cont : ContinuousOn Gφ K := by
    refine (((continuousOn_etaProfile ha haT hκ0).comp continuousOn_fst
      fun _ (hq : _ ∈ K) ↦ hq.1).mul
      ((hξ_cont.pow ℓ).continuousOn.comp continuousOn_snd
        fun _ (_ : _ ∈ K) ↦ mem_univ _)).congr fun q hq ↦ ?_
    simp [Gφ, φ, phiTest_def, hindT_eq_K q hq]
  have hGφ_out : ∀ q ∉ K, Gφ q = 0 := by
    intro q hq
    by_cases h1 : q.1 ∈ Icc a T
    · have h2 : q.2 ∉ Metric.closedBall 0 (2 * R) := fun h2 ↦ hq ⟨h1, h2⟩
      simp [Gφ, φ, phiTest_def, hξ_out q.2 h2, zero_pow (by omega : ℓ ≠ 0)]
    · simp [Gφ, indT, Set.indicator_of_notMem h1]
  have h_nonlin_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q)
      (Ioc a T ×ˢ univ) := by
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hnonlin_K hGφ_cont hGφ_out).congr_fun
      (fun q hq ↦ ?_) (measurableSet_Ioc.prod MeasurableSet.univ)
    simp [Gφ, hindT_eq_Ioc q hq]
  -- Integrability of the spatial Laplacian terms on Ioc a T ×ˢ univ
  have hlap_cont : Continuous (laplacian (fun y ↦ (ξ y) ^ ℓ)) := by
    have hpow_cd2 : ContDiff ℝ 2 (fun y ↦ (ξ y) ^ ℓ) := (hξ_cd.of_le
      (WithTop.coe_le_coe.mpr le_top)).pow ℓ
    have hgrad_cd : ContDiff ℝ 1 (gradient (fun y ↦ (ξ y) ^ ℓ)) :=
      ContDiff.gradient_right (n := 2) (m := 1) hpow_cd2 le_rfl
    have hhess_cont : Continuous (fderiv ℝ (gradient (fun y ↦ (ξ y) ^ ℓ))) :=
      hgrad_cd.continuous_fderiv one_ne_zero
    change Continuous (fun x ↦ ∑ i : Fin N,
      inner ℝ (fderiv ℝ (gradient (fun y ↦ ξ y ^ ℓ)) x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1))
    fun_prop
  let Glap : ℝ × EuclideanSpace ℝ (Fin N) → ℝ :=
    fun q ↦ indT q.1 * laplacian (fun y ↦ φ (q.1, y)) q.2
  have hGlap_cont : ContinuousOn Glap K := by
    refine (((continuousOn_etaProfile ha haT hκ0).comp continuousOn_fst
      fun _ (hq : _ ∈ K) ↦ hq.1).mul
      (hlap_cont.continuousOn.comp continuousOn_snd
        fun _ (_ : _ ∈ K) ↦ mem_univ _)).congr fun q hq ↦ ?_
    simp [Glap, hindT_eq_K q hq, φ, laplacian_phiTest]
  have hGlap_out : ∀ q ∉ K, Glap q = 0 := by
    intro q hq
    by_cases h1 : q.1 ∈ Icc a T
    · have h2 : q.2 ∉ Metric.closedBall 0 (2 * R) := fun h2 ↦ hq ⟨h1, h2⟩
      have hlap0 : laplacian (fun y ↦ (ξ y) ^ ℓ) q.2 = 0 := by
        rw [laplacian_pow (hξ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (by omega)]
        simp [hξ_out q.2 h2, zero_pow (by omega : ℓ - 2 ≠ 0)]
      simp [Glap, φ, laplacian_phiTest, hlap0]
    · simp [Glap, indT, Set.indicator_of_notMem h1]
  have h_lap_abs_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2|)
      (Ioc a T ×ˢ univ) := by
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hu_K.norm hGlap_cont.abs
      (fun q hq ↦ by simp [hGlap_out q hq])).congr_fun
      (fun q hq ↦ ?_) (measurableSet_Ioc.prod MeasurableSet.univ)
    simp [Glap, hindT_eq_Ioc q hq]
  have h_u1_lap_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ (u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2)
      (Ioc a T ×ˢ univ) := by
    have hu1_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ (u q).re) K :=
      Complex.reCLM.integrable_comp hu_K
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hu1_K hGlap_cont hGlap_out).congr_fun
      (fun q hq ↦ ?_) (measurableSet_Ioc.prod MeasurableSet.univ)
    simp [Glap, hindT_eq_Ioc q hq]
  -- Integrability of the fractional time-derivative terms on Ioc a T ×ˢ univ
  let dJφ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
    deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
      (fun r ↦ r * φ (r, q.2)) s) q.1
  let Gdt : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
    indT q.1 * (-(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
      (Real.log (T / a)) ^ (-κ) * (Real.log (T / q.1)) ^ (κ - α) * q.1⁻¹ * (ξ q.2) ^ ℓ)
  have hGdt_cont : ContinuousOn Gdt K := by
    refine (((continuousOn_dt_kernel ha haT hακ).comp continuousOn_fst
      fun _ (hq : _ ∈ K) ↦ hq.1).mul
      ((hξ_cont.pow ℓ).continuousOn.comp continuousOn_snd
        fun _ (_ : _ ∈ K) ↦ mem_univ _)).congr fun q hq ↦ ?_
    simp [Gdt, hindT_eq_K q hq]
  have hGdt_out : ∀ q ∉ K, Gdt q = 0 := by
    intro q hq
    by_cases h1 : q.1 ∈ Icc a T
    · have h2 : q.2 ∉ Metric.closedBall 0 (2 * R) := fun h2 ↦ hq ⟨h1, h2⟩
      simp [Gdt, hξ_out q.2 h2, zero_pow (by omega : ℓ ≠ 0)]
    · simp [Gdt, indT, Set.indicator_of_notMem h1]
  have hdJφ_ae : ∀ᵐ q ∂volume.restrict (Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))),
      dJφ q = Gdt q := by
    filter_upwards [ae_Ioo_prod_univ] with q hq
    have hIoc : q ∈ Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
      ⟨Ioo_subset_Ioc_self hq.1, hq.2⟩
    dsimp [dJφ, Gdt, φ]
    rw [hindT_eq_Ioc q hIoc, one_mul,
      deriv_hadamardIntegralRight_mul_phiTest ℓ ξ q.2 hα1 hκ0 hακ ha haT hq.1.1 hq.1.2]
  have h_dt_abs_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ‖u q‖ * |dJφ q|) (Ioc a T ×ˢ univ) := by
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hu_K.norm hGdt_cont.abs
      (fun q hq ↦ by simp [hGdt_out q hq])).congr_fun_ae ?_
    filter_upwards [hdJφ_ae] with q hq
    rw [hq, abs_mul]
  have h_rot_dt_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ (rα * (u q).re - sα * (u q).im) * dJφ q)
      (Ioc a T ×ˢ univ) := by
    have hrot_K : IntegrableOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ rα * (u q).re - sα * (u q).im) K :=
      ((Complex.reCLM.integrable_comp hu_K).const_mul rα).sub
        ((Complex.imCLM.integrable_comp hu_K).const_mul sα)
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hrot_K hGdt_cont hGdt_out).congr_fun_ae ?_
    filter_upwards [hdJφ_ae] with q hq
    rw [hq]
  -- Integral bounds from weak identity (3.4)
  have h_lap_bound :
      lam.re * ∫ q in Ioc a T ×ˢ univ, (u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2 ≤
        |lam.re| * ∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2| := by
    calc lam.re * ∫ q in Ioc a T ×ˢ univ, (u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2
        ≤ |lam.re * ∫ q in Ioc a T ×ˢ univ, (u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2| :=
          le_abs_self _
      _ = |lam.re| * |∫ q in Ioc a T ×ˢ univ, (u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2| :=
          abs_mul _ _
      _ ≤ |lam.re| * ∫ q in Ioc a T ×ˢ univ, |(u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
      _ ≤ |lam.re| * ∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2| := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono h_u1_lap_int.abs h_lap_abs_int fun q ↦ ?_) (abs_nonneg _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (u q)) (abs_nonneg _)
  have h_dt_bound :
      -(lam.re * ∫ q in Ioc a T ×ˢ univ, (rα * (u q).re - sα * (u q).im) * dJφ q) ≤
        2 * |lam.re| * ∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |dJφ q| := by
    have hrot_le : ∀ q : ℝ × EuclideanSpace ℝ (Fin N),
        |rα * (u q).re - sα * (u q).im| ≤ 2 * ‖u q‖ := fun q ↦ by
      calc |rα * (u q).re - sα * (u q).im|
          ≤ |rα * (u q).re| + |sα * (u q).im| := abs_sub _ _
        _ = |rα| * |(u q).re| + |sα| * |(u q).im| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * ‖u q‖ + 1 * ‖u q‖ :=
            add_le_add (mul_le_mul (Real.abs_cos_le_one _) (Complex.abs_re_le_norm _)
              (abs_nonneg _) zero_le_one)
              (mul_le_mul (Real.abs_sin_le_one _) (Complex.abs_im_le_norm _)
              (abs_nonneg _) zero_le_one)
        _ = 2 * ‖u q‖ := by ring
    calc -(lam.re * ∫ q in Ioc a T ×ˢ univ, (rα * (u q).re - sα * (u q).im) * dJφ q)
        ≤ |lam.re * ∫ q in Ioc a T ×ˢ univ, (rα * (u q).re - sα * (u q).im) * dJφ q| :=
          neg_le_abs _
      _ = |lam.re| * |∫ q in Ioc a T ×ˢ univ, (rα * (u q).re - sα * (u q).im) * dJφ q| :=
          abs_mul _ _
      _ ≤ |lam.re| * ∫ q in Ioc a T ×ˢ univ, |(rα * (u q).re - sα * (u q).im) * dJφ q| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
      _ ≤ |lam.re| * ∫ q in Ioc a T ×ˢ univ, 2 * (‖u q‖ * |dJφ q|) := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono h_rot_dt_int.abs (h_dt_abs_int.const_mul 2) fun q ↦ ?_)
            (abs_nonneg _)
          rw [abs_mul]
          calc |rα * (u q).re - sα * (u q).im| * |dJφ q|
              ≤ (2 * ‖u q‖) * |dJφ q| :=
                mul_le_mul_of_nonneg_right (hrot_le q) (abs_nonneg _)
            _ = 2 * (‖u q‖ * |dJφ q|) := by ring
      _ = 2 * |lam.re| * ∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |dJφ q| := by
          rw [integral_const_mul]; ring
  -- Apply ε-Young to both right-hand integrals
  have hlam1_pos : 0 < |lam.re| := abs_pos.mpr hlam1
  let c1 : ℝ := ((p - 1) / p) * ((|lam.re| / 2) * p) ^ (-(p - 1)⁻¹)
  let c2 : ℝ := ((p - 1) / p) * ((|lam.re| / 4) * p) ^ (-(p - 1)⁻¹)
  have hy1 :
      (∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2|) ≤
        (|lam.re| / 2) *
          (∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        c1 * k2Integral a T γ p φ := by
    have hsum_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (|lam.re| / 2) * (Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        c1 * ((Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
          |laplacian (fun y ↦ φ (q.1, y)) q.2| ^ (p / (p - 1)))) (Ioc a T ×ˢ univ) :=
      (h_nonlin_int.const_mul _).add (hK2_int.const_mul _)
    have hmono : (∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2|) ≤
        ∫ q in Ioc a T ×ˢ univ,
          ((|lam.re| / 2) * (Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
          c1 * ((Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
            |laplacian (fun y ↦ φ (q.1, y)) q.2| ^ (p / (p - 1)))) := by
      refine setIntegral_mono_ae_restrict h_lap_abs_int hsum_int ?_
      filter_upwards [ae_Ioo_prod_univ] with q hq
      dsimp only [c1]
      exact pointwise_young_bound (γ := γ) (u := u)
        (G := fun r : ℝ × EuclideanSpace ℝ (Fin N) ↦ laplacian (fun y ↦ φ (r.1, y)) r.2)
        ha haT hp (half_pos hlam1_pos) hξ_nn hℓ3 hq.1 q.2 (fun hx ↦ by
          have hlap0 : laplacian (fun y ↦ (ξ y) ^ ℓ) q.2 = 0 := by
            rw [laplacian_pow (hξ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (by omega)]
            simp [hx, zero_pow (by omega : ℓ - 2 ≠ 0)]
          rw [laplacian_phiTest, hlap0, mul_zero])
    rw [integral_add (h_nonlin_int.const_mul _) (hK2_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hy2 :
      (∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |dJφ q|) ≤
        (|lam.re| / 4) *
          (∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        c2 * k1Integral α a T γ p φ := by
    have hsum_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (|lam.re| / 4) * (Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        c2 * ((Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
          |dJφ q| ^ (p / (p - 1)))) (Ioc a T ×ˢ univ) :=
      (h_nonlin_int.const_mul _).add (hK1_int.const_mul _)
    have hmono : (∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |dJφ q|) ≤
        ∫ q in Ioc a T ×ˢ univ,
          ((|lam.re| / 4) * (Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
          c2 * ((Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
            |dJφ q| ^ (p / (p - 1)))) := by
      refine setIntegral_mono_ae_restrict h_dt_abs_int hsum_int ?_
      filter_upwards [ae_Ioo_prod_univ] with q hq
      dsimp only [c2]
      exact pointwise_young_bound (γ := γ) (u := u) (G := dJφ)
        ha haT hp (by positivity) hξ_nn hℓ3 hq.1 q.2 (fun hx ↦ by
          dsimp [dJφ, φ]
          rw [deriv_hadamardIntegralRight_mul_phiTest ℓ ξ q.2 hα1 hκ0 hακ ha haT hq.1.1 hq.1.2]
          simp [hx, zero_pow (by omega : ℓ ≠ 0)])
    rw [integral_add (h_nonlin_int.const_mul _) (hK1_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hmul_ws :
      lam.re ^ 2 * (∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * Jφ (a, x) =
      lam.re * (∫ q in Ioc a T ×ˢ univ, (u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2) -
        lam.re * (∫ q in Ioc a T ×ˢ univ, (rα * (u q).re - sα * (u q).im) * dJφ q) := by
    let Inl := ∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q
    let If := ∫ x, (rα * (f x).re - sα * (f x).im) * Jφ (a, x)
    let Ilap := ∫ q in Ioc a T ×ˢ univ, (u q).re * laplacian (fun y ↦ φ (q.1, y)) q.2
    let Idt := ∫ q in Ioc a T ×ˢ univ, (rα * (u q).re - sα * (u q).im) * dJφ q
    have hws1' : lam.re * Inl + If = Ilap - Idt := by
      dsimp only [Inl, If, Ilap, Idt, rα, sα, Jφ, dJφ]
      exact hws1
    change lam.re ^ 2 * Inl + lam.re * If = lam.re * Ilap - lam.re * Idt
    calc lam.re ^ 2 * Inl + lam.re * If
        = lam.re * (lam.re * Inl + If) := by ring
      _ = lam.re * (Ilap - Idt) := by rw [hws1']
      _ = lam.re * Ilap - lam.re * Idt := by ring
  have hsq : lam.re ^ 2 = |lam.re| * (|lam.re| / 2) + 2 * |lam.re| * (|lam.re| / 4) := by
    rw [← sq_abs]
    ring
  have hnonlin_nn : 0 ≤ ∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q := by
    refine setIntegral_nonneg (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq ↦ ?_
    have hlog_nn : 0 ≤ Real.log (q.1 / a) := Real.log_nonneg ((one_le_div ha).mpr hq.1.1.le)
    have hφ_nn : 0 ≤ φ q := phiTest_nonneg ha haT hξ_nn (Ioc_subset_Icc_self hq.1) q.2
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hlog_nn γ) (Real.rpow_nonneg (norm_nonneg _) p))
      hφ_nn
  have h1 := mul_le_mul_of_nonneg_left hy1 hlam1_pos.le
  have h2 := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 2 * |lam.re|)
  dsimp only [c1, c2] at h1 h2
  nlinarith

/-- **A priori test-function energy inequality (imaginary component, `\eqref{estJ1J2}`)**:
for a global weak solution `u` with $\lambda_2 = \Im\lambda \ne 0$, $0 < a < T$, $p > 1$,
$\kappa > \max(1, \alpha)$, $\ell \ge 3$, and a smooth radial cutoff $\xi \ge 0$ supported in
$\overline{B}_{2R}(0)$,
$$\lambda_2 \int_{\mathbb{R}^N} (s_\alpha f_1 + r_\alpha f_2)
  (J_{T^-}^{1-\alpha}(t\varphi))(a, x)\,dx
  \le C_1(\lambda_2, p)\,K_2(\varphi) + C_2(\lambda_2, p)\,K_1(\varphi).$$ -/
theorem aPriori_test_bound_im {N : ℕ} {a T α γ p κ R : ℝ} {ℓ : ℕ} {lam : ℂ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ}
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsGlobalWeakSolution N a α lam γ p f u)
    (ha : 0 < a) (haT : a < T) (hα1 : α < 1) (hp : 1 < p)
    (hκ1 : 1 < κ) (hακ : α < κ) (hℓ3 : 3 ≤ ℓ)
    (hξ_cd : ContDiff ℝ ∞ ξ) (hξ_nn : ∀ x, 0 ≤ ξ x)
    (hξ_supp : tsupport ξ ⊆ Metric.closedBall 0 (2 * R))
    (hlam2 : lam.im ≠ 0)
    (hK1_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (phiTest a T κ ℓ ξ q) ^ (-(p - 1)⁻¹) *
        |deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
          (fun r ↦ r * phiTest a T κ ℓ ξ (r, q.2)) s) q.1| ^ (p / (p - 1))) (Ioc a T ×ˢ univ))
    (hK2_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (phiTest a T κ ℓ ξ q) ^ (-(p - 1)⁻¹) *
        |laplacian (fun y ↦ phiTest a T κ ℓ ξ (q.1, y)) q.2| ^ (p / (p - 1))) (Ioc a T ×ˢ univ)) :
    let φ := phiTest a T κ ℓ ξ
    let rα : ℝ := Real.cos (Real.pi * α / 2)
    let sα : ℝ := Real.sin (Real.pi * α / 2)
    let Jφ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
      MeasureTheory.hadamardIntegralRight (1 - α) T (fun r ↦ r * φ (r, q.2)) q.1
    lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * Jφ (a, x) ≤
      |lam.im| * ((p - 1) / p) * ((|lam.im| / 2) * p) ^ (-(p - 1)⁻¹) * k2Integral a T γ p φ +
      2 * |lam.im| * ((p - 1) / p) * ((|lam.im| / 4) * p) ^ (-(p - 1)⁻¹) *
        k1Integral α a T γ p φ := by
  intro φ rα sα Jφ
  have hT : 0 < T := ha.trans haT
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hφ_tf : IsTestFunction a T φ := isTestFunction_phiTest ha haT hκ1 (by omega) hξ_cd hξ_supp
  obtain ⟨_, hws2⟩ := hu.2.2 T hT φ hφ_tf
  let K : Set (ℝ × EuclideanSpace ℝ (Fin N)) := Icc a T ×ˢ Metric.closedBall 0 (2 * R)
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hK_sub : K ⊆ Ici a ×ˢ univ := prod_mono Icc_subset_Ici_self (subset_univ _)
  have hu_K : IntegrableOn u K := hu.1.integrableOn_compact_subset hK_sub hK_cpt
  have hnonlin_K : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p) K :=
    hu.2.1.integrableOn_compact_subset hK_sub hK_cpt
  have hξ_cont : Continuous ξ := hξ_cd.continuous
  have hξ_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R), ξ x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hξ_supp h)
  let indT : ℝ → ℝ := (Icc a T).indicator (fun _ ↦ (1 : ℝ))
  have hindT_eq_K : ∀ q ∈ K, indT q.1 = 1 := fun q hq ↦ Set.indicator_of_mem hq.1 _
  have hindT_eq_Ioc : ∀ q ∈ Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))), indT q.1 = 1 :=
    fun q hq ↦ Set.indicator_of_mem (Ioc_subset_Icc_self hq.1) _
  let Gφ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦ indT q.1 * φ q
  have hGφ_cont : ContinuousOn Gφ K := by
    refine (((continuousOn_etaProfile ha haT hκ0).comp continuousOn_fst
      fun _ (hq : _ ∈ K) ↦ hq.1).mul
      ((hξ_cont.pow ℓ).continuousOn.comp continuousOn_snd
        fun _ (_ : _ ∈ K) ↦ mem_univ _)).congr fun q hq ↦ ?_
    simp [Gφ, φ, phiTest_def, hindT_eq_K q hq]
  have hGφ_out : ∀ q ∉ K, Gφ q = 0 := by
    intro q hq
    by_cases h1 : q.1 ∈ Icc a T
    · have h2 : q.2 ∉ Metric.closedBall 0 (2 * R) := fun h2 ↦ hq ⟨h1, h2⟩
      simp [Gφ, φ, phiTest_def, hξ_out q.2 h2, zero_pow (by omega : ℓ ≠ 0)]
    · simp [Gφ, indT, Set.indicator_of_notMem h1]
  have h_nonlin_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q)
      (Ioc a T ×ˢ univ) := by
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hnonlin_K hGφ_cont hGφ_out).congr_fun
      (fun q hq ↦ ?_) (measurableSet_Ioc.prod MeasurableSet.univ)
    simp [Gφ, hindT_eq_Ioc q hq]
  have hlap_cont : Continuous (laplacian (fun y ↦ (ξ y) ^ ℓ)) := by
    have hpow_cd2 : ContDiff ℝ 2 (fun y ↦ (ξ y) ^ ℓ) := (hξ_cd.of_le
      (WithTop.coe_le_coe.mpr le_top)).pow ℓ
    have hgrad_cd : ContDiff ℝ 1 (gradient (fun y ↦ (ξ y) ^ ℓ)) :=
      ContDiff.gradient_right (n := 2) (m := 1) hpow_cd2 le_rfl
    have hhess_cont : Continuous (fderiv ℝ (gradient (fun y ↦ (ξ y) ^ ℓ))) :=
      hgrad_cd.continuous_fderiv one_ne_zero
    change Continuous (fun x ↦ ∑ i : Fin N,
      inner ℝ (fderiv ℝ (gradient (fun y ↦ ξ y ^ ℓ)) x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1))
    fun_prop
  let Glap : ℝ × EuclideanSpace ℝ (Fin N) → ℝ :=
    fun q ↦ indT q.1 * laplacian (fun y ↦ φ (q.1, y)) q.2
  have hGlap_cont : ContinuousOn Glap K := by
    refine (((continuousOn_etaProfile ha haT hκ0).comp continuousOn_fst
      fun _ (hq : _ ∈ K) ↦ hq.1).mul
      (hlap_cont.continuousOn.comp continuousOn_snd
        fun _ (_ : _ ∈ K) ↦ mem_univ _)).congr fun q hq ↦ ?_
    simp [Glap, hindT_eq_K q hq, φ, laplacian_phiTest]
  have hGlap_out : ∀ q ∉ K, Glap q = 0 := by
    intro q hq
    by_cases h1 : q.1 ∈ Icc a T
    · have h2 : q.2 ∉ Metric.closedBall 0 (2 * R) := fun h2 ↦ hq ⟨h1, h2⟩
      have hlap0 : laplacian (fun y ↦ (ξ y) ^ ℓ) q.2 = 0 := by
        rw [laplacian_pow (hξ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (by omega)]
        simp [hξ_out q.2 h2, zero_pow (by omega : ℓ - 2 ≠ 0)]
      simp [Glap, φ, laplacian_phiTest, hlap0]
    · simp [Glap, indT, Set.indicator_of_notMem h1]
  have h_lap_abs_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2|)
      (Ioc a T ×ˢ univ) := by
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hu_K.norm hGlap_cont.abs
      (fun q hq ↦ by simp [hGlap_out q hq])).congr_fun
      (fun q hq ↦ ?_) (measurableSet_Ioc.prod MeasurableSet.univ)
    simp [Glap, hindT_eq_Ioc q hq]
  have h_u2_lap_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ (u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2)
      (Ioc a T ×ˢ univ) := by
    have hu2_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ (u q).im) K :=
      Complex.imCLM.integrable_comp hu_K
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hu2_K hGlap_cont hGlap_out).congr_fun
      (fun q hq ↦ ?_) (measurableSet_Ioc.prod MeasurableSet.univ)
    simp [Glap, hindT_eq_Ioc q hq]
  let dJφ : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
    deriv (fun s ↦ MeasureTheory.hadamardIntegralRight (1 - α) T
      (fun r ↦ r * φ (r, q.2)) s) q.1
  let Gdt : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
    indT q.1 * (-(Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) *
      (Real.log (T / a)) ^ (-κ) * (Real.log (T / q.1)) ^ (κ - α) * q.1⁻¹ * (ξ q.2) ^ ℓ)
  have hGdt_cont : ContinuousOn Gdt K := by
    refine (((continuousOn_dt_kernel ha haT hακ).comp continuousOn_fst
      fun _ (hq : _ ∈ K) ↦ hq.1).mul
      ((hξ_cont.pow ℓ).continuousOn.comp continuousOn_snd
        fun _ (_ : _ ∈ K) ↦ mem_univ _)).congr fun q hq ↦ ?_
    simp [Gdt, hindT_eq_K q hq]
  have hGdt_out : ∀ q ∉ K, Gdt q = 0 := by
    intro q hq
    by_cases h1 : q.1 ∈ Icc a T
    · have h2 : q.2 ∉ Metric.closedBall 0 (2 * R) := fun h2 ↦ hq ⟨h1, h2⟩
      simp [Gdt, hξ_out q.2 h2, zero_pow (by omega : ℓ ≠ 0)]
    · simp [Gdt, indT, Set.indicator_of_notMem h1]
  have hdJφ_ae : ∀ᵐ q ∂volume.restrict (Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))),
      dJφ q = Gdt q := by
    filter_upwards [ae_Ioo_prod_univ] with q hq
    have hIoc : q ∈ Ioc a T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
      ⟨Ioo_subset_Ioc_self hq.1, hq.2⟩
    dsimp [dJφ, Gdt, φ]
    rw [hindT_eq_Ioc q hIoc, one_mul,
      deriv_hadamardIntegralRight_mul_phiTest ℓ ξ q.2 hα1 hκ0 hακ ha haT hq.1.1 hq.1.2]
  have h_dt_abs_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ‖u q‖ * |dJφ q|) (Ioc a T ×ˢ univ) := by
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hu_K.norm hGdt_cont.abs
      (fun q hq ↦ by simp [hGdt_out q hq])).congr_fun_ae ?_
    filter_upwards [hdJφ_ae] with q hq
    rw [hq, abs_mul]
  have h_rot_dt_int : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ (sα * (u q).re + rα * (u q).im) * dJφ q)
      (Ioc a T ×ˢ univ) := by
    have hrot_K : IntegrableOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ sα * (u q).re + rα * (u q).im) K :=
      ((Complex.reCLM.integrable_comp hu_K).const_mul sα).add
        ((Complex.imCLM.integrable_comp hu_K).const_mul rα)
    refine (integrableOn_of_compact_mul hK_cpt hK_meas hrot_K hGdt_cont hGdt_out).congr_fun_ae ?_
    filter_upwards [hdJφ_ae] with q hq
    rw [hq]
  have h_lap_bound :
      lam.im * ∫ q in Ioc a T ×ˢ univ, (u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2 ≤
        |lam.im| * ∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2| := by
    calc lam.im * ∫ q in Ioc a T ×ˢ univ, (u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2
        ≤ |lam.im * ∫ q in Ioc a T ×ˢ univ, (u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2| :=
          le_abs_self _
      _ = |lam.im| * |∫ q in Ioc a T ×ˢ univ, (u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2| :=
          abs_mul _ _
      _ ≤ |lam.im| * ∫ q in Ioc a T ×ˢ univ, |(u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
      _ ≤ |lam.im| * ∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2| := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono h_u2_lap_int.abs h_lap_abs_int fun q ↦ ?_) (abs_nonneg _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (u q)) (abs_nonneg _)
  have h_dt_bound :
      -(lam.im * ∫ q in Ioc a T ×ˢ univ, (sα * (u q).re + rα * (u q).im) * dJφ q) ≤
        2 * |lam.im| * ∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |dJφ q| := by
    have hrot_le : ∀ q : ℝ × EuclideanSpace ℝ (Fin N),
        |sα * (u q).re + rα * (u q).im| ≤ 2 * ‖u q‖ := fun q ↦ by
      calc |sα * (u q).re + rα * (u q).im|
          ≤ |sα * (u q).re| + |rα * (u q).im| := abs_add_le _ _
        _ = |sα| * |(u q).re| + |rα| * |(u q).im| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * ‖u q‖ + 1 * ‖u q‖ :=
            add_le_add (mul_le_mul (Real.abs_sin_le_one _) (Complex.abs_re_le_norm _)
              (abs_nonneg _) zero_le_one)
              (mul_le_mul (Real.abs_cos_le_one _) (Complex.abs_im_le_norm _)
              (abs_nonneg _) zero_le_one)
        _ = 2 * ‖u q‖ := by ring
    calc -(lam.im * ∫ q in Ioc a T ×ˢ univ, (sα * (u q).re + rα * (u q).im) * dJφ q)
        ≤ |lam.im * ∫ q in Ioc a T ×ˢ univ, (sα * (u q).re + rα * (u q).im) * dJφ q| :=
          neg_le_abs _
      _ = |lam.im| * |∫ q in Ioc a T ×ˢ univ, (sα * (u q).re + rα * (u q).im) * dJφ q| :=
          abs_mul _ _
      _ ≤ |lam.im| * ∫ q in Ioc a T ×ˢ univ, |(sα * (u q).re + rα * (u q).im) * dJφ q| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
      _ ≤ |lam.im| * ∫ q in Ioc a T ×ˢ univ, 2 * (‖u q‖ * |dJφ q|) := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono h_rot_dt_int.abs (h_dt_abs_int.const_mul 2) fun q ↦ ?_)
            (abs_nonneg _)
          rw [abs_mul]
          calc |sα * (u q).re + rα * (u q).im| * |dJφ q|
              ≤ (2 * ‖u q‖) * |dJφ q| :=
                mul_le_mul_of_nonneg_right (hrot_le q) (abs_nonneg _)
            _ = 2 * (‖u q‖ * |dJφ q|) := by ring
      _ = 2 * |lam.im| * ∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |dJφ q| := by
          rw [integral_const_mul]; ring
  have hlam2_pos : 0 < |lam.im| := abs_pos.mpr hlam2
  let c1 : ℝ := ((p - 1) / p) * ((|lam.im| / 2) * p) ^ (-(p - 1)⁻¹)
  let c2 : ℝ := ((p - 1) / p) * ((|lam.im| / 4) * p) ^ (-(p - 1)⁻¹)
  have hy1 :
      (∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2|) ≤
        (|lam.im| / 2) *
          (∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        c1 * k2Integral a T γ p φ := by
    have hsum_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (|lam.im| / 2) * (Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        c1 * ((Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
          |laplacian (fun y ↦ φ (q.1, y)) q.2| ^ (p / (p - 1)))) (Ioc a T ×ˢ univ) :=
      (h_nonlin_int.const_mul _).add (hK2_int.const_mul _)
    have hmono : (∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |laplacian (fun y ↦ φ (q.1, y)) q.2|) ≤
        ∫ q in Ioc a T ×ˢ univ,
          ((|lam.im| / 2) * (Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
          c1 * ((Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
            |laplacian (fun y ↦ φ (q.1, y)) q.2| ^ (p / (p - 1)))) := by
      refine setIntegral_mono_ae_restrict h_lap_abs_int hsum_int ?_
      filter_upwards [ae_Ioo_prod_univ] with q hq
      dsimp only [c1]
      exact pointwise_young_bound (γ := γ) (u := u)
        (G := fun r : ℝ × EuclideanSpace ℝ (Fin N) ↦ laplacian (fun y ↦ φ (r.1, y)) r.2)
        ha haT hp (half_pos hlam2_pos) hξ_nn hℓ3 hq.1 q.2 (fun hx ↦ by
          have hlap0 : laplacian (fun y ↦ (ξ y) ^ ℓ) q.2 = 0 := by
            rw [laplacian_pow (hξ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (by omega)]
            simp [hx, zero_pow (by omega : ℓ - 2 ≠ 0)]
          rw [laplacian_phiTest, hlap0, mul_zero])
    rw [integral_add (h_nonlin_int.const_mul _) (hK2_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hy2 :
      (∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |dJφ q|) ≤
        (|lam.im| / 4) *
          (∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        c2 * k1Integral α a T γ p φ := by
    have hsum_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (|lam.im| / 4) * (Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        c2 * ((Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
          |dJφ q| ^ (p / (p - 1)))) (Ioc a T ×ˢ univ) :=
      (h_nonlin_int.const_mul _).add (hK1_int.const_mul _)
    have hmono : (∫ q in Ioc a T ×ˢ univ, ‖u q‖ * |dJφ q|) ≤
        ∫ q in Ioc a T ×ˢ univ,
          ((|lam.im| / 4) * (Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
          c2 * ((Real.log (q.1 / a)) ^ (-γ / (p - 1)) * (φ q) ^ (-(p - 1)⁻¹) *
            |dJφ q| ^ (p / (p - 1)))) := by
      refine setIntegral_mono_ae_restrict h_dt_abs_int hsum_int ?_
      filter_upwards [ae_Ioo_prod_univ] with q hq
      dsimp only [c2]
      exact pointwise_young_bound (γ := γ) (u := u) (G := dJφ)
        ha haT hp (by positivity) hξ_nn hℓ3 hq.1 q.2 (fun hx ↦ by
          dsimp [dJφ, φ]
          rw [deriv_hadamardIntegralRight_mul_phiTest ℓ ξ q.2 hα1 hκ0 hακ ha haT hq.1.1 hq.1.2]
          simp [hx, zero_pow (by omega : ℓ ≠ 0)])
    rw [integral_add (h_nonlin_int.const_mul _) (hK1_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hmul_ws :
      lam.im ^ 2 * (∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q) +
        lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * Jφ (a, x) =
      lam.im * (∫ q in Ioc a T ×ˢ univ, (u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2) -
        lam.im * (∫ q in Ioc a T ×ˢ univ, (sα * (u q).re + rα * (u q).im) * dJφ q) := by
    let Inl := ∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q
    let If := ∫ x, (sα * (f x).re + rα * (f x).im) * Jφ (a, x)
    let Ilap := ∫ q in Ioc a T ×ˢ univ, (u q).im * laplacian (fun y ↦ φ (q.1, y)) q.2
    let Idt := ∫ q in Ioc a T ×ˢ univ, (sα * (u q).re + rα * (u q).im) * dJφ q
    dsimp only at hws2
    have hws2' : lam.im * Inl + If = Ilap - Idt := by
      dsimp only [Inl, If, Ilap, Idt, rα, sα, Jφ, dJφ]
      exact hws2
    change lam.im ^ 2 * Inl + lam.im * If = lam.im * Ilap - lam.im * Idt
    calc lam.im ^ 2 * Inl + lam.im * If
        = lam.im * (lam.im * Inl + If) := by ring
      _ = lam.im * (Ilap - Idt) := by rw [hws2']
      _ = lam.im * Ilap - lam.im * Idt := by ring
  have hsq : lam.im ^ 2 = |lam.im| * (|lam.im| / 2) + 2 * |lam.im| * (|lam.im| / 4) := by
    rw [← sq_abs]
    ring
  have hnonlin_nn : 0 ≤ ∫ q in Ioc a T ×ˢ univ, Real.log (q.1 / a) ^ γ * ‖u q‖ ^ p * φ q := by
    refine setIntegral_nonneg (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq ↦ ?_
    have hlog_nn : 0 ≤ Real.log (q.1 / a) := Real.log_nonneg ((one_le_div ha).mpr hq.1.1.le)
    have hφ_nn : 0 ≤ φ q := phiTest_nonneg ha haT hξ_nn (Ioc_subset_Icc_self hq.1) q.2
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hlog_nn γ) (Real.rpow_nonneg (norm_nonneg _) p))
      hφ_nn
  have h1 := mul_le_mul_of_nonneg_left hy1 hlam2_pos.le
  have h2 := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 2 * |lam.im|)
  dsimp only [c1, c2] at h1 h2
  nlinarith

end TestFunctionEnergyBounds

/-! ### Two-Scale $(T, R)$ Cutoff Scaling Bounds (`\eqref{finest-case1}`) -/

section CutoffScalingBounds

/-- **Two-scale $(T, R)$ cutoff bound (real component, `\eqref{finest-case1}`)**:
for any global weak solution `u` with $\lambda_1 = \Re\lambda \ne 0$, $a > 0$, $0 < \alpha < 1$,
and $p > \max\{1, 1+\gamma\}$, there exist a constant $C_0 \ge 0$, an exponent $\ell \ge 3$, and a
smooth radial cutoff family $\{\xi_R\}_{R \ge 1}$ (`0 ≤ ξ_R ≤ 1`, `ξ_R ≡ 1` on $B_R(0)$,
$\mathrm{supp}\xi_R \subseteq \overline{B}_{2R}(0)$) independent of $(T, R)$ such that for all
$T > a$ and $R \ge 1$,
$$\lambda_1 \int_{\mathbb{R}^N} (r_\alpha f_1(x) - s_\alpha f_2(x))(\xi_R(x))^\ell\,dx \le
  C_0 \left(\left(\ln\frac{T}{a}\right)^{\alpha - \frac{\gamma + \alpha p}{p - 1}} R^N +
  \left(\ln\frac{T}{a}\right)^{\alpha - \frac{\gamma}{p - 1}} R^{N - \frac{2p}{p - 1}}\right).$$ -/
theorem aPriori_cutoff_bound_re {N : ℕ} {a α γ p : ℝ} {lam : ℂ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : IsGlobalWeakSolution N a α lam γ p f u)
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p) (hγ : γ < p - 1)
    (hlam1 : lam.re ≠ 0) :
    ∃ (C0 : ℝ) (ℓ : ℕ) (ξ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      0 ≤ C0 ∧ 3 ≤ ℓ ∧
      (∀ {R : ℝ}, 1 ≤ R →
        ContDiff ℝ ∞ (ξ R) ∧
        (∀ x, 0 ≤ ξ R x ∧ ξ R x ≤ 1) ∧
        (∀ x, ‖x‖ < R → ξ R x = 1) ∧
        tsupport (ξ R) ⊆ Metric.closedBall 0 (2 * R) ∧
        HasCompactSupport (ξ R)) ∧
      (∀ {T R : ℝ}, a < T → 1 ≤ R →
        let rα : ℝ := Real.cos (Real.pi * α / 2)
        let sα : ℝ := Real.sin (Real.pi * α / 2)
        lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ R x) ^ ℓ ≤
          C0 * ((Real.log (T / a)) ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) +
            (Real.log (T / a)) ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)))) := by
  obtain ⟨C, ξ, hC_nn, hξ_props⟩ := exists_radial_cutoff_family N
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let κ : ℝ := max 2 (α * p / (p - 1) + 1)
  have hκ1 : 1 < κ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hκ_exp : α * p / (p - 1) < κ :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hακ : α < κ := by
    have h1 : α < α * p / (p - 1) := by
      rw [lt_div_iff₀ hp1]
      nlinarith
    exact h1.trans hκ_exp
  let ℓ : ℕ := ⌈2 * p / (p - 1)⌉₊ + 3
  have hℓ3 : 3 ≤ ℓ := Nat.le_add_left 3 _
  have hℓ_exp : 2 * p / (p - 1) ≤ (ℓ : ℝ) := by
    calc 2 * p / (p - 1) ≤ (⌈2 * p / (p - 1)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (ℓ : ℝ) := by exact_mod_cast Nat.le_add_right _ 3
  let cΓ : ℝ := Real.Gamma (κ + 1) / Real.Gamma (κ + 2 - α)
  have hcΓ_pos : 0 < cΓ :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  let c1 : ℝ := |lam.re| * ((p - 1) / p) * ((|lam.re| / 2) * p) ^ (-(p - 1)⁻¹)
  let c2 : ℝ := 2 * |lam.re| * ((p - 1) / p) * ((|lam.re| / 4) * p) ^ (-(p - 1)⁻¹)
  let cK1 : ℝ := (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
    (1 - γ / (p - 1))⁻¹ *
    ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))
  let cK2 : ℝ := (1 - γ / (p - 1))⁻¹ *
    (((ℓ : ℝ) * (((ℓ : ℝ) - 1) * C ^ 2 + C)) ^ (p / (p - 1)) *
      ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hβ_pos : 0 < 1 - γ / (p - 1) := sub_pos.mpr ((div_lt_one hp1).mpr hγ)
  have hvol_nn : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_nonneg
  have hcK1_nn : 0 ≤ cK1 := by
    dsimp [cK1]
    have hΓ_nn : 0 ≤ (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) :=
      Real.rpow_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le) _
    positivity
  have hcK2_nn : 0 ≤ cK2 := by
    dsimp [cK2]
    have hℓ1_nn : 0 ≤ (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
      linarith
    have hlap_nn : 0 ≤ ((ℓ : ℝ) * (((ℓ : ℝ) - 1) * C ^ 2 + C)) ^ (p / (p - 1)) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  let M : ℝ := max (c2 * cK1) (c1 * cK2)
  have hM_nn : 0 ≤ M := le_trans (mul_nonneg hc2_nn hcK1_nn) (le_max_left _ _)
  let C0 : ℝ := cΓ⁻¹ * M
  refine ⟨C0, ℓ, ξ, by positivity, hℓ3, ?_, ?_⟩
  · intro R hR
    obtain ⟨hcd, hrng, hball, hsupp, hcs, _, _⟩ := hξ_props hR
    exact ⟨hcd, hrng, hball, hsupp, hcs⟩
  · intro T R haT hR rα sα
    obtain ⟨hcd, hrng, hball, hsupp, _, hgrad, hlap⟩ := hξ_props hR
    have hξ_nn : ∀ x, 0 ≤ ξ R x := fun x ↦ (hrng x).1
    have hξ_le1 : ∀ x, ξ R x ≤ 1 := fun x ↦ (hrng x).2
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    let φ := phiTest a T κ ℓ (ξ R)
    obtain ⟨hK1_int, hK1_le⟩ := k1Integral_le (ℓ := ℓ) (ξ := ξ R) hα1 ha haT hp hγ hκ1 hκ_exp.le
      (by omega : 2 ≤ ℓ) hR hcd.continuous hξ_nn hξ_le1 hsupp
    obtain ⟨hK2_int, hK2_le⟩ := k2Integral_le (ξ := ξ R) ha haT hp hγ hκ1 hℓ3 hℓ_exp hR hC_nn
      hcd hrng hball hsupp hgrad hlap
    have h_ab := aPriori_test_bound_re hu ha haT hα1 hp hκ1 hακ hℓ3 hcd hξ_nn hsupp
      hlam1 hK1_int hK2_int
    let L : ℝ := Real.log (T / a)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div ha).mpr haT)
    have hJ_eq :
        (∫ x, (rα * (f x).re - sα * (f x).im) *
          MeasureTheory.hadamardIntegralRight (1 - α) T (fun r ↦ r * φ (r, x)) a) =
        (cΓ * L ^ (1 - α)) * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ R x) ^ ℓ := by
      have hpt : ∀ x, (rα * (f x).re - sα * (f x).im) *
          MeasureTheory.hadamardIntegralRight (1 - α) T (fun r ↦ r * φ (r, x)) a =
          (cΓ * L ^ (1 - α)) * ((rα * (f x).re - sα * (f x).im) * (ξ R x) ^ ℓ) := by
        intro x
        dsimp [φ, cΓ, L]
        rw [hadamardIntegralRight_mul_phiTest_at_a (a := a) (T := T) (α := α) (κ := κ)
          ℓ (ξ R) x hα1 hκ0 ha haT]
        ring
      simp_rw [hpt, integral_const_mul]
    have h_ab' :
        (cΓ * L ^ (1 - α)) * (lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ R x) ^ ℓ) ≤
          c2 * cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) +
          c1 * cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
      have h1 : lam.re * ((cΓ * L ^ (1 - α)) *
          ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ R x) ^ ℓ) ≤
          c1 * k2Integral a T γ p φ + c2 * k1Integral α a T γ p φ := by
        dsimp only [φ, rα, sα]
        rw [← hJ_eq]
        exact h_ab
      have h2 : c1 * k2Integral a T γ p φ + c2 * k1Integral α a T γ p φ ≤
          c2 * cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) +
          c1 * cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
        have hk1' : k1Integral α a T γ p φ ≤
            cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) := by
          dsimp only [φ, cK1, L]
          simpa [Real.rpow_natCast] using hK1_le
        have hk2' : k2Integral a T γ p φ ≤
            cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
          dsimp only [φ, cK2, L]; exact hK2_le
        nlinarith
      linarith
    have hscale_pos : 0 < cΓ * L ^ (1 - α) := mul_pos hcΓ_pos (Real.rpow_pos_of_pos hL_pos _)
    have h_div := mul_le_mul_of_nonneg_left h_ab' (inv_nonneg.mpr hscale_pos.le)
    have h_lhs : (cΓ * L ^ (1 - α))⁻¹ * ((cΓ * L ^ (1 - α)) *
        (lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ R x) ^ ℓ)) =
        lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ R x) ^ ℓ := by
      rw [← mul_assoc, inv_mul_cancel₀ hscale_pos.ne', one_mul]
    have h_exp1 : (cΓ * L ^ (1 - α))⁻¹ *
        (c2 * cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) =
        cΓ⁻¹ * (c2 * cK1) * (L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) := by
      have hL_rpow : (L ^ (1 - α))⁻¹ * L ^ (1 - (γ + α * p) / (p - 1)) =
          L ^ (α - (γ + α * p) / (p - 1)) := by
        rw [← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
        congr 1; ring
      rw [mul_inv, mul_comm cΓ⁻¹]
      calc (L ^ (1 - α))⁻¹ * cΓ⁻¹ *
              (c2 * cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ))
          = cΓ⁻¹ * (c2 * cK1) *
              (((L ^ (1 - α))⁻¹ * L ^ (1 - (γ + α * p) / (p - 1))) * R ^ (N : ℝ)) := by ring
        _ = cΓ⁻¹ * (c2 * cK1) * (L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) := by
            rw [hL_rpow]
    have h_exp2 : (cΓ * L ^ (1 - α))⁻¹ *
        (c1 * cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) =
        cΓ⁻¹ * (c1 * cK2) *
          (L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) := by
      have hL_rpow : (L ^ (1 - α))⁻¹ * L ^ (1 - γ / (p - 1)) =
          L ^ (α - γ / (p - 1)) := by
        rw [← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
        congr 1; ring
      rw [mul_inv, mul_comm cΓ⁻¹]
      calc (L ^ (1 - α))⁻¹ * cΓ⁻¹ *
              (c1 * cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)))
          = cΓ⁻¹ * (c1 * cK2) *
              (((L ^ (1 - α))⁻¹ * L ^ (1 - γ / (p - 1))) *
                R ^ ((N : ℝ) - 2 * p / (p - 1))) := by ring
        _ = cΓ⁻¹ * (c1 * cK2) *
              (L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) := by
            rw [hL_rpow]
    have h_term1_nn : 0 ≤ L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hR_pos.le _)
    have h_term2_nn : 0 ≤ L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) :=
      mul_nonneg (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hR_pos.le _)
    rw [h_lhs, mul_add, h_exp1, h_exp2] at h_div
    have h_m1 : cΓ⁻¹ * (c2 * cK1) * (L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) ≤
        C0 * (L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) := by
      dsimp [C0, M]
      gcongr
      exact le_max_left _ _
    have h_m2 : cΓ⁻¹ * (c1 * cK2) *
        (L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) ≤
        C0 * (L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) := by
      dsimp [C0, M]
      gcongr
      exact le_max_right _ _
    dsimp only [L] at h_div h_m1 h_m2
    linarith

/-- **Two-scale $(T, R)$ cutoff bound (imaginary component, `\eqref{finest-case1}`)**:
for any global weak solution `u` with $\lambda_2 = \Im\lambda \ne 0$, $a > 0$, $0 < \alpha < 1$,
and $p > \max\{1, 1+\gamma\}$, there exist a constant $C_0 \ge 0$, an exponent $\ell \ge 3$, and a
smooth radial cutoff family $\{\xi_R\}_{R \ge 1}$ (`0 ≤ ξ_R ≤ 1`, `ξ_R ≡ 1` on $B_R(0)$,
$\mathrm{supp}\xi_R \subseteq \overline{B}_{2R}(0)$) independent of $(T, R)$ such that for all
$T > a$ and $R \ge 1$,
$$\lambda_2 \int_{\mathbb{R}^N} (s_\alpha f_1(x) + r_\alpha f_2(x))(\xi_R(x))^\ell\,dx \le
  C_0 \left(\left(\ln\frac{T}{a}\right)^{\alpha - \frac{\gamma + \alpha p}{p - 1}} R^N +
  \left(\ln\frac{T}{a}\right)^{\alpha - \frac{\gamma}{p - 1}} R^{N - \frac{2p}{p - 1}}\right).$$ -/
theorem aPriori_cutoff_bound_im {N : ℕ} {a α γ p : ℝ} {lam : ℂ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : IsGlobalWeakSolution N a α lam γ p f u)
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p) (hγ : γ < p - 1)
    (hlam2 : lam.im ≠ 0) :
    ∃ (C0 : ℝ) (ℓ : ℕ) (ξ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      0 ≤ C0 ∧ 3 ≤ ℓ ∧
      (∀ {R : ℝ}, 1 ≤ R →
        ContDiff ℝ ∞ (ξ R) ∧
        (∀ x, 0 ≤ ξ R x ∧ ξ R x ≤ 1) ∧
        (∀ x, ‖x‖ < R → ξ R x = 1) ∧
        tsupport (ξ R) ⊆ Metric.closedBall 0 (2 * R) ∧
        HasCompactSupport (ξ R)) ∧
      (∀ {T R : ℝ}, a < T → 1 ≤ R →
        let rα : ℝ := Real.cos (Real.pi * α / 2)
        let sα : ℝ := Real.sin (Real.pi * α / 2)
        lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ R x) ^ ℓ ≤
          C0 * ((Real.log (T / a)) ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) +
            (Real.log (T / a)) ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)))) := by
  obtain ⟨C, ξ, hC_nn, hξ_props⟩ := exists_radial_cutoff_family N
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let κ : ℝ := max 2 (α * p / (p - 1) + 1)
  have hκ1 : 1 < κ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hκ_exp : α * p / (p - 1) < κ :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hακ : α < κ := by
    have h1 : α < α * p / (p - 1) := by
      rw [lt_div_iff₀ hp1]
      nlinarith
    exact h1.trans hκ_exp
  let ℓ : ℕ := ⌈2 * p / (p - 1)⌉₊ + 3
  have hℓ3 : 3 ≤ ℓ := Nat.le_add_left 3 _
  have hℓ_exp : 2 * p / (p - 1) ≤ (ℓ : ℝ) := by
    calc 2 * p / (p - 1) ≤ (⌈2 * p / (p - 1)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (ℓ : ℝ) := by exact_mod_cast Nat.le_add_right _ 3
  let cΓ : ℝ := Real.Gamma (κ + 1) / Real.Gamma (κ + 2 - α)
  have hcΓ_pos : 0 < cΓ :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  let c1 : ℝ := |lam.im| * ((p - 1) / p) * ((|lam.im| / 2) * p) ^ (-(p - 1)⁻¹)
  let c2 : ℝ := 2 * |lam.im| * ((p - 1) / p) * ((|lam.im| / 4) * p) ^ (-(p - 1)⁻¹)
  let cK1 : ℝ := (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) *
    (1 - γ / (p - 1))⁻¹ *
    ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))
  let cK2 : ℝ := (1 - γ / (p - 1))⁻¹ *
    (((ℓ : ℝ) * (((ℓ : ℝ) - 1) * C ^ 2 + C)) ^ (p / (p - 1)) *
      ((2 : ℝ) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hβ_pos : 0 < 1 - γ / (p - 1) := sub_pos.mpr ((div_lt_one hp1).mpr hγ)
  have hvol_nn : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_nonneg
  have hcK1_nn : 0 ≤ cK1 := by
    dsimp [cK1]
    have hΓ_nn : 0 ≤ (Real.Gamma (κ + 1) / Real.Gamma (1 - α + κ)) ^ (p / (p - 1)) :=
      Real.rpow_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le) _
    positivity
  have hcK2_nn : 0 ≤ cK2 := by
    dsimp [cK2]
    have hℓ1_nn : 0 ≤ (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
      linarith
    have hlap_nn : 0 ≤ ((ℓ : ℝ) * (((ℓ : ℝ) - 1) * C ^ 2 + C)) ^ (p / (p - 1)) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  let M : ℝ := max (c2 * cK1) (c1 * cK2)
  have hM_nn : 0 ≤ M := le_trans (mul_nonneg hc2_nn hcK1_nn) (le_max_left _ _)
  let C0 : ℝ := cΓ⁻¹ * M
  refine ⟨C0, ℓ, ξ, by positivity, hℓ3, ?_, ?_⟩
  · intro R hR
    obtain ⟨hcd, hrng, hball, hsupp, hcs, _, _⟩ := hξ_props hR
    exact ⟨hcd, hrng, hball, hsupp, hcs⟩
  · intro T R haT hR rα sα
    obtain ⟨hcd, hrng, hball, hsupp, _, hgrad, hlap⟩ := hξ_props hR
    have hξ_nn : ∀ x, 0 ≤ ξ R x := fun x ↦ (hrng x).1
    have hξ_le1 : ∀ x, ξ R x ≤ 1 := fun x ↦ (hrng x).2
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    let φ := phiTest a T κ ℓ (ξ R)
    obtain ⟨hK1_int, hK1_le⟩ := k1Integral_le (ℓ := ℓ) (ξ := ξ R) hα1 ha haT hp hγ hκ1 hκ_exp.le
      (by omega : 2 ≤ ℓ) hR hcd.continuous hξ_nn hξ_le1 hsupp
    obtain ⟨hK2_int, hK2_le⟩ := k2Integral_le (ξ := ξ R) ha haT hp hγ hκ1 hℓ3 hℓ_exp hR hC_nn
      hcd hrng hball hsupp hgrad hlap
    have h_ab := aPriori_test_bound_im hu ha haT hα1 hp hκ1 hακ hℓ3 hcd hξ_nn hsupp
      hlam2 hK1_int hK2_int
    let L : ℝ := Real.log (T / a)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div ha).mpr haT)
    have hJ_eq :
        (∫ x, (sα * (f x).re + rα * (f x).im) *
          MeasureTheory.hadamardIntegralRight (1 - α) T (fun r ↦ r * φ (r, x)) a) =
        (cΓ * L ^ (1 - α)) * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ R x) ^ ℓ := by
      have hpt : ∀ x, (sα * (f x).re + rα * (f x).im) *
          MeasureTheory.hadamardIntegralRight (1 - α) T (fun r ↦ r * φ (r, x)) a =
          (cΓ * L ^ (1 - α)) * ((sα * (f x).re + rα * (f x).im) * (ξ R x) ^ ℓ) := by
        intro x
        dsimp [φ, cΓ, L]
        rw [hadamardIntegralRight_mul_phiTest_at_a (a := a) (T := T) (α := α) (κ := κ)
          ℓ (ξ R) x hα1 hκ0 ha haT]
        ring
      simp_rw [hpt, integral_const_mul]
    have h_ab' :
        (cΓ * L ^ (1 - α)) * (lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ R x) ^ ℓ) ≤
          c2 * cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) +
          c1 * cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
      have h1 : lam.im * ((cΓ * L ^ (1 - α)) *
          ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ R x) ^ ℓ) ≤
          c1 * k2Integral a T γ p φ + c2 * k1Integral α a T γ p φ := by
        dsimp only [φ, rα, sα]
        rw [← hJ_eq]
        exact h_ab
      have h2 : c1 * k2Integral a T γ p φ + c2 * k1Integral α a T γ p φ ≤
          c2 * cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) +
          c1 * cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
        have hk1' : k1Integral α a T γ p φ ≤
            cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) := by
          dsimp only [φ, cK1, L]
          simpa [Real.rpow_natCast] using hK1_le
        have hk2' : k2Integral a T γ p φ ≤
            cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) := by
          dsimp only [φ, cK2, L]; exact hK2_le
        nlinarith
      linarith
    have hscale_pos : 0 < cΓ * L ^ (1 - α) := mul_pos hcΓ_pos (Real.rpow_pos_of_pos hL_pos _)
    have h_div := mul_le_mul_of_nonneg_left h_ab' (inv_nonneg.mpr hscale_pos.le)
    have h_lhs : (cΓ * L ^ (1 - α))⁻¹ * ((cΓ * L ^ (1 - α)) *
        (lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ R x) ^ ℓ)) =
        lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ R x) ^ ℓ := by
      rw [← mul_assoc, inv_mul_cancel₀ hscale_pos.ne', one_mul]
    have h_exp1 : (cΓ * L ^ (1 - α))⁻¹ *
        (c2 * cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) =
        cΓ⁻¹ * (c2 * cK1) * (L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) := by
      have hL_rpow : (L ^ (1 - α))⁻¹ * L ^ (1 - (γ + α * p) / (p - 1)) =
          L ^ (α - (γ + α * p) / (p - 1)) := by
        rw [← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
        congr 1; ring
      rw [mul_inv, mul_comm cΓ⁻¹]
      calc (L ^ (1 - α))⁻¹ * cΓ⁻¹ *
              (c2 * cK1 * L ^ (1 - (γ + α * p) / (p - 1)) * R ^ (N : ℝ))
          = cΓ⁻¹ * (c2 * cK1) *
              (((L ^ (1 - α))⁻¹ * L ^ (1 - (γ + α * p) / (p - 1))) * R ^ (N : ℝ)) := by ring
        _ = cΓ⁻¹ * (c2 * cK1) * (L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) := by
            rw [hL_rpow]
    have h_exp2 : (cΓ * L ^ (1 - α))⁻¹ *
        (c1 * cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) =
        cΓ⁻¹ * (c1 * cK2) *
          (L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) := by
      have hL_rpow : (L ^ (1 - α))⁻¹ * L ^ (1 - γ / (p - 1)) =
          L ^ (α - γ / (p - 1)) := by
        rw [← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
        congr 1; ring
      rw [mul_inv, mul_comm cΓ⁻¹]
      calc (L ^ (1 - α))⁻¹ * cΓ⁻¹ *
              (c1 * cK2 * L ^ (1 - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)))
          = cΓ⁻¹ * (c1 * cK2) *
              (((L ^ (1 - α))⁻¹ * L ^ (1 - γ / (p - 1))) *
                R ^ ((N : ℝ) - 2 * p / (p - 1))) := by ring
        _ = cΓ⁻¹ * (c1 * cK2) *
              (L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) := by
            rw [hL_rpow]
    have h_term1_nn : 0 ≤ L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hR_pos.le _)
    have h_term2_nn : 0 ≤ L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) :=
      mul_nonneg (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hR_pos.le _)
    rw [h_lhs, mul_add, h_exp1, h_exp2] at h_div
    have h_m1 : cΓ⁻¹ * (c2 * cK1) * (L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) ≤
        C0 * (L ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ)) := by
      dsimp [C0, M]
      gcongr
      exact le_max_left _ _
    have h_m2 : cΓ⁻¹ * (c1 * cK2) *
        (L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) ≤
        C0 * (L ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1))) := by
      dsimp [C0, M]
      gcongr
      exact le_max_right _ _
    dsimp only [L] at h_div h_m1 h_m2
    linarith

end CutoffScalingBounds

end Papers.arxiv_2201_11229
