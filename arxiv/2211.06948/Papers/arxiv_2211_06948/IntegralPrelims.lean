module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integral and Differential Inequality Preliminaries for Continuous Viscosity Approximation

This module formalizes the differential-inequality, Bochner-integral convexity, and damped
integral vanishing tools used in Sections 2, 3, and 4 of Ramzi May, *On the convergence of the
continuous version of the Moudafi's viscosity approximation method* (`arXiv:2211.06948`, staged
source `main.tex` dated September 27, 2023):

1. **Square-root Grönwall differential inequality**
   (`sqrt_le_exp_neg_integral_of_ae_deriv_le_locallyIntegrable`,
   `sqrt_le_exp_neg_integral_of_ae_deriv_le`): exponential damping and convolution bound for
   nonnegative absolutely continuous functions satisfying `u' + 2 v u ≤ 2 w √u` almost everywhere
   on `[0, ∞)`.
2. **Normalized weighted Bochner integrals in closed convex sets**
   (`inv_integral_smul_integral_mem`): invariance of closed convex sets under positive
   continuous-weight interval averaging.
3. **Exponentially damped integral vanishing lemma** (`tendsto_exp_neg_mul_integral_zero`):
   asymptotic vanishing of `e^{-γ Θ(t)} ∫_0^t e^{γ Θ(s)} g(s) ds` as `t → ∞` when
   `Θ(t) = ∫_0^t θ(τ) dτ → ∞` and either `g ∈ L¹([0, ∞))` or `g(t) / θ(t) → 0`.

## Main declarations

- `Papers.arxiv_2211_06948.sqrt_le_exp_neg_integral_of_ae_deriv_le_locallyIntegrable`,
  `Papers.arxiv_2211_06948.sqrt_le_exp_neg_integral_of_ae_deriv_le`.
- `Papers.arxiv_2211_06948.inv_integral_smul_integral_mem`.
- `Papers.arxiv_2211_06948.continuousOn_Ici_of_forall_ac`,
  `Papers.arxiv_2211_06948.continuousOn_integral_zero_Ici`,
  `Papers.arxiv_2211_06948.tendsto_exp_neg_mul_integral_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

-  (Section 2, Lemma 2.4):
  `sqrt_le_exp_neg_integral_of_ae_deriv_le_locallyIntegrable`,
  `sqrt_le_exp_neg_integral_of_ae_deriv_le`.
-  (Section 2, Lemma 2.5): `inv_integral_smul_integral_mem`.
- Section 3 (Theorem 3.1, Steps 3 and 5) and Section 4 (Theorem 4.1) damped integral vanishing
  argument: `tendsto_exp_neg_mul_integral_zero`.
-/

public section

namespace Papers.arxiv_2211_06948

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Square-root Grönwall differential inequality -/

section SquareRootGronwall

private lemma intervalIntegrable_continuousOn_mul_integrableOn {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : IntegrableOn g (Icc a b) volume) :
    IntervalIntegrable (fun s ↦ f s * g s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.norm.const_mul (max M 0)).mono'
    ((hf.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma ae_hasDerivAt_integral_of_continuousOn {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Ici 0)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, f τ) (f s) s := by
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), s ∈ Ioo 0 t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hdiff : Icc (0 : ℝ) t \ Ioo 0 t ⊆ {0, t} := by
      intro x hx
      rcases eq_or_lt_of_le hx.1.1 with rfl | h0
      · simp
      · rcases eq_or_lt_of_le hx.1.2 with rfl | ht'
        · simp
        · exact False.elim (hx.2 ⟨h0, ht'⟩)
    have hnull : volume (Icc (0 : ℝ) t \ Ioo 0 t) = 0 :=
      measure_mono_null hdiff ((Set.toFinite {0, t}).measure_zero volume)
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    push Not at hx
    exact ⟨hx.1, hx.2⟩
  filter_upwards [hae] with s hs
  have hii_s : IntervalIntegrable f volume 0 s :=
    (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1.le
  have hsub : Ioo (0 : ℝ) t ⊆ Ici 0 := fun _ hx ↦ hx.1.le
  have hmeas : StronglyMeasurableAtFilter f (𝓝 s) :=
    (hf.mono hsub).stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hcont_at : ContinuousAt f s :=
    ((hf.mono hsub) s hs).continuousAt (isOpen_Ioo.mem_nhds hs)
  exact (intervalIntegral.integral_hasStrictDerivAt_right hii_s hmeas hcont_at).hasDerivAt

private lemma sqrt_add_eps_gronwall_step {u v w : ℝ → ℝ} {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hu_ac : AbsolutelyContinuousOnInterval u 0 t) (hv_cont : ContinuousOn v (Ici 0))
    (hw_int : IntegrableOn w (Icc 0 t) volume) (hu_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ u s)
    (hv_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ v s) (hw_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ w s)
    (hderiv : ∀ᵐ s ∂volume.restrict (Ici 0),
      deriv u s + 2 * v s * u s ≤ 2 * w s * Real.sqrt (u s)) :
    Real.sqrt (u t + ε) ≤
      Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) * Real.sqrt (u 0 + ε) +
        Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) *
          (∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s) +
        Real.sqrt ε := by
  let V : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, v τ
  let uε : ℝ → ℝ := fun s ↦ Real.sqrt (u s + ε)
  let G : ℝ → ℝ := fun s ↦ Real.exp (V s) * (uε s - Real.sqrt ε)
  have hv_ii : IntervalIntegrable v volume 0 t :=
    (hv_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hV_ac : AbsolutelyContinuousOnInterval V 0 t :=
    hv_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hexpV_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (V s)) 0 t :=
    hV_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have huε_pos : ∀ s ∈ uIcc 0 t, 0 < u s + ε := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    linarith [hu_nonneg s hs.1]
  have huε_ac : AbsolutelyContinuousOnInterval uε 0 t :=
    (hu_ac.add (LipschitzWith.const ε).lipschitzOnWith.absolutelyContinuousOnInterval
      ).comp_of_contDiffAt fun _ ⟨s, hs, hval⟩ ↦ hval ▸ Real.contDiffAt_sqrt (huε_pos s hs).ne'
  have hG_ac : AbsolutelyContinuousOnInterval G 0 t :=
    hexpV_ac.mul (huε_ac.sub
      (LipschitzWith.const (Real.sqrt ε)).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hexpw_ii : IntervalIntegrable (fun s ↦ Real.exp (V s) * w s) volume 0 t :=
    intervalIntegrable_continuousOn_mul_integrableOn ht
      (uIcc_of_le ht ▸ hexpV_ac.continuousOn) hw_int
  have hderiv_Icc : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      deriv u s + 2 * v s * u s ≤ 2 * w s * Real.sqrt (u s) :=
    ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hderiv
  have hdG_le : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv G s ≤ Real.exp (V s) * w s := by
    have hV_deriv := ae_hasDerivAt_integral_of_continuousOn ht hv_cont
    rw [ae_restrict_iff' measurableSet_Icc] at hV_deriv hderiv_Icc ⊢
    filter_upwards [hV_deriv,
      hu_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      hderiv_Icc] with s hsV hsu hs_ineq hs_mem
    have hs_uIcc : s ∈ uIcc 0 t := uIcc_of_le ht ▸ hs_mem
    have hpos : 0 < u s + ε := huε_pos s hs_uIcc
    have hduε : HasDerivAt uε (deriv u s / (2 * uε s)) s := by
      have h1 := (Real.hasDerivAt_sqrt hpos.ne').comp s
        ((hsu hs_uIcc).hasDerivAt.add_const ε)
      exact h1.congr_deriv (by dsimp only [uε]; ring)
    have hdG : HasDerivAt G
        (Real.exp (V s) * (v s * (uε s - Real.sqrt ε) + deriv u s / (2 * uε s))) s := by
      have h1 := ((hsV hs_mem).exp).mul (hduε.sub_const (Real.sqrt ε))
      exact h1.congr_deriv (by dsimp only [V, uε, G]; ring)
    rw [hdG.deriv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have huε_p : 0 < uε s := Real.sqrt_pos.mpr hpos
    have hus_nn : 0 ≤ u s := hu_nonneg s hs_mem.1
    have hvs_nn : 0 ≤ v s := hv_nonneg s hs_mem.1
    have hws_nn : 0 ≤ w s := hw_nonneg s hs_mem.1
    have hdu_div : deriv u s / (2 * uε s) ≤
        -v s * (u s / uε s) + w s * (Real.sqrt (u s) / uε s) := by
      have h2pos : 0 < 2 * uε s := by positivity
      rw [div_le_iff₀ h2pos]
      have hcalc : (-v s * (u s / uε s) + w s * (Real.sqrt (u s) / uε s)) * (2 * uε s) =
          -2 * v s * u s + 2 * w s * Real.sqrt (u s) := by
        field_simp [huε_p.ne']
      linarith [hs_ineq hs_mem]
    have huε_sq : uε s ^ 2 = u s + ε := Real.sq_sqrt hpos.le
    have hdiff_uε : uε s - u s / uε s = ε / uε s := by
      field_simp [huε_p.ne']
      linarith
    have hsqrt_le_uε : Real.sqrt ε ≤ uε s :=
      Real.sqrt_le_sqrt (by linarith)
    have heps_div : ε / uε s ≤ Real.sqrt ε := by
      rw [div_le_iff₀ huε_p]
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
        _ ≤ Real.sqrt ε * uε s :=
          mul_le_mul_of_nonneg_left hsqrt_le_uε (Real.sqrt_nonneg _)
    have hv_term : v s * (uε s - u s / uε s) ≤ v s * Real.sqrt ε := by
      rw [hdiff_uε]
      exact mul_le_mul_of_nonneg_left heps_div hvs_nn
    have hw_term : w s * (Real.sqrt (u s) / uε s) ≤ w s := by
      have hle1 : Real.sqrt (u s) / uε s ≤ 1 :=
        (div_le_one huε_p).mpr (Real.sqrt_le_sqrt (by linarith))
      nlinarith
    linarith
  have hint_le : G t - G 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (V s) * w s := by
    rw [← hG_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht hG_ac.intervalIntegrable_deriv
      hexpw_ii hdG_le
  have hG0 : G 0 = uε 0 - Real.sqrt ε := by
    simp [G, V]
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg (-V t))
  have hexp_cancel : Real.exp (-V t) * G t = uε t - Real.sqrt ε := by
    dsimp only [G]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [mul_sub, hexp_cancel, hG0, mul_sub] at hmul_le
  have hnonneg_tail : 0 ≤ Real.exp (-V t) * Real.sqrt ε :=
    mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  dsimp only [V, uε] at hmul_le hnonneg_tail ⊢
  linarith

/-- **Square-root Grönwall differential inequality (locally integrable forcing)**: if `u` is
nonnegative and absolutely continuous on every compact subinterval of `[0, ∞)`, `v` is continuous
and nonnegative on `[0, ∞)`, `w` is locally integrable and nonnegative on `[0, ∞)`, and
`deriv u t + 2 * v t * u t ≤ 2 * w t * √(u t)` almost everywhere on `[0, ∞)`, then for every
`t ≥ 0`,
`√(u t) ≤ e^{-∫_0^t v} √(u 0) + e^{-∫_0^t v} ∫_0^t e^{∫_0^s v} w(s) ds`. -/
theorem sqrt_le_exp_neg_integral_of_ae_deriv_le_locallyIntegrable {u v w : ℝ → ℝ}
    (hu_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b)
    (hv_cont : ContinuousOn v (Ici 0)) (hw_int : LocallyIntegrableOn w (Ici 0) volume)
    (hu_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ u t) (hv_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t)
    (hw_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ w t)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici 0),
      deriv u t + 2 * v t * u t ≤ 2 * w t * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    Real.sqrt (u t) ≤
      Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) * Real.sqrt (u 0) +
        Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) *
          ∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s := by
  have hw_Icc : IntegrableOn w (Icc 0 t) volume :=
    hw_int.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun _ ↦ Nat.one_div_pos_of_nat
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep : ∀ n : ℕ,
      Real.sqrt (u t) ≤
        Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) * Real.sqrt (u 0 + ε n) +
          Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) *
            (∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s) +
          Real.sqrt (ε n) := by
    intro n
    have hle1 : Real.sqrt (u t) ≤ Real.sqrt (u t + ε n) :=
      Real.sqrt_le_sqrt (by linarith [hε_pos n])
    exact hle1.trans (sqrt_add_eps_gronwall_step ht (hε_pos n) (hu_ac 0 t le_rfl ht) hv_cont
      hw_Icc hu_nonneg hv_nonneg hw_nonneg hderiv)
  have hu0_tend : Tendsto (fun n ↦ Real.sqrt (u 0 + ε n)) atTop (𝓝 (Real.sqrt (u 0))) := by
    have hadd : Tendsto (fun n ↦ u 0 + ε n) atTop (𝓝 (u 0)) := by
      simpa using tendsto_const_nhds.add hε_tend
    exact (Real.continuous_sqrt.tendsto _).comp hadd
  have hsqrt_eps : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hε_tend
  have hrhs_tend : Tendsto
      (fun n ↦
        Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) * Real.sqrt (u 0 + ε n) +
          Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) *
            (∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s) +
          Real.sqrt (ε n))
      atTop
      (𝓝 (Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) * Real.sqrt (u 0) +
        Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) *
          ∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s)) := by
    simpa using ((hu0_tend.const_mul _).add tendsto_const_nhds).add hsqrt_eps
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall hstep)

/-- **Square-root Grönwall differential inequality (continuous coefficients)**: if `u` is
nonnegative and absolutely continuous on compact subintervals of `[0, ∞)`, `v` and `w` are
continuous and nonnegative on `[0, ∞)`, and `deriv u t + 2 * v t * u t ≤ 2 * w t * √(u t)` almost
everywhere on `[0, ∞)`, then for every `t ≥ 0`,
`√(u t) ≤ e^{-∫_0^t v} √(u 0) + e^{-∫_0^t v} ∫_0^t e^{∫_0^s v} w(s) ds`. -/
theorem sqrt_le_exp_neg_integral_of_ae_deriv_le {u v w : ℝ → ℝ}
    (hu_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b)
    (hv_cont : ContinuousOn v (Ici 0)) (hw_cont : ContinuousOn w (Ici 0))
    (hu_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ u t) (hv_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t)
    (hw_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ w t)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici 0),
      deriv u t + 2 * v t * u t ≤ 2 * w t * Real.sqrt (u t))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    Real.sqrt (u t) ≤
      Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) * Real.sqrt (u 0) +
        Real.exp (-(∫ τ in (0 : ℝ)..t, v τ)) *
          ∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s :=
  sqrt_le_exp_neg_integral_of_ae_deriv_le_locallyIntegrable hu_ac hv_cont
    (hw_cont.locallyIntegrableOn measurableSet_Ici) hu_nonneg hv_nonneg hw_nonneg hderiv ht

end SquareRootGronwall

/-! ### Weighted Bochner integrals in closed convex sets -/

section WeightedIntegralConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `K` is a closed convex subset of a real Banach space `E`, `a < b`, `w : ℝ → ℝ` is continuous
and nonnegative on `[a, b]` with `0 < ∫ t in a..b, w t`, and `v : ℝ → E` is continuous on `[a, b]`
with `v t ∈ K` for all `t ∈ [a, b]`, then `(∫ t in a..b, w t)⁻¹ • (∫ s in a..b, w s • v s) ∈ K`. -/
theorem inv_integral_smul_integral_mem {K : Set E} {a b : ℝ} {w : ℝ → ℝ} {v : ℝ → E}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hab : a < b)
    (hw_cont : ContinuousOn w (Icc a b)) (hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hw_pos : 0 < ∫ t in a..b, w t) (hv_cont : ContinuousOn v (Icc a b))
    (hv_mem : ∀ t ∈ Icc a b, v t ∈ K) :
    (∫ t in a..b, w t)⁻¹ • (∫ s in a..b, w s • v s) ∈ K := by
  let μ₀ : Measure ℝ := volume.restrict (Icc a b)
  let ρ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (w t)
  let ν : Measure ℝ := μ₀.withDensity ρ
  have hw_int : Integrable w μ₀ := hw_cont.integrableOn_Icc
  have hwv_int : Integrable (fun s ↦ w s • v s) μ₀ := (hw_cont.smul hv_cont).integrableOn_Icc
  have hρ_ae : AEMeasurable ρ μ₀ := hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hρ_top : ∀ᵐ t ∂μ₀, ρ t < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have htoReal_ae : (fun t ↦ (ρ t).toReal) =ᵐ[μ₀] w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ENNReal.toReal_ofReal (hw_nonneg t ht)
  have hν_real : ν.real Set.univ = ∫ t in a..b, w t := by
    have h1 : ν.real Set.univ = ∫ t, (1 : ℝ) ∂ν := by
      simp [measureReal_def]
    rw [h1, integral_withDensity_eq_integral_toReal_smul₀ hρ_ae hρ_top]
    simp only [smul_eq_mul, mul_one]
    rw [integral_congr_ae htoReal_ae]
    change ∫ t in Icc a b, w t = ∫ t in a..b, w t
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hν_ne_zero : ν Set.univ ≠ 0 := by
    intro h0
    have hr0 : ν.real Set.univ = 0 := by simp [measureReal_def, h0]
    linarith [hw_pos]
  have hν_ne_top : ν Set.univ ≠ ⊤ := by
    intro htop
    have hr0 : ν.real Set.univ = 0 := by simp [measureReal_def, htop]
    linarith [hw_pos]
  have hfin : IsFiniteMeasure ν := ⟨hν_ne_top.lt_top⟩
  have hne : NeZero ν := ⟨fun h0 ↦ hν_ne_zero (by simp [h0])⟩
  have hv_int_ν : Integrable v ν := by
    rw [integrable_withDensity_iff_integrable_smul₀' hρ_ae hρ_top]
    refine hwv_int.congr ?_
    filter_upwards [htoReal_ae] with s hs
    rw [hs]
  have hv_ae_ν : ∀ᵐ s ∂ν, v s ∈ K :=
    (withDensity_absolutelyContinuous μ₀ ρ).ae_le
      ((ae_restrict_mem measurableSet_Icc).mono hv_mem)
  have havg_mem : (⨍ s, v s ∂ν) ∈ K := hK_conv.average_mem hK_closed hv_ae_ν hv_int_ν
  have hν_int_v : ∫ s, v s ∂ν = ∫ s in a..b, w s • v s := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρ_ae hρ_top]
    have hcongr : ∫ s, (ρ s).toReal • v s ∂μ₀ = ∫ s, w s • v s ∂μ₀ := by
      refine integral_congr_ae ?_
      filter_upwards [htoReal_ae] with s hs
      rw [hs]
    rw [hcongr]
    change ∫ s in Icc a b, w s • v s = ∫ s in a..b, w s • v s
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  rwa [average_eq, hν_real, hν_int_v] at havg_mem

end WeightedIntegralConvex

/-! ### Exponential damping integral limit helper -/

section ExpDampingLimit

/-- Any function that is absolutely continuous on `[0, T₀]` for every `T₀ ≥ 0` is continuous on
`[0, ∞)`. -/
theorem continuousOn_Ici_of_forall_ac {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀) :
    ContinuousOn θ (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hb0 : 0 ≤ t + 1 := by linarith
  have hcont_Icc : ContinuousOn θ (Icc 0 (t + 1)) :=
    uIcc_of_le hb0 ▸ (hθ_ac (t + 1) hb0).continuousOn
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont_Icc t ⟨ht0, by linarith⟩).mono_left (nhdsWithin_le_of_mem hnhds)

/-- Continuity on `[0, ∞)` of the cumulative integral `s ↦ ∫ τ in 0..s, θ τ` for any `θ`
continuous on `[0, ∞)`. -/
theorem continuousOn_integral_zero_Ici {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0)) :
    ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hb0 : 0 ≤ t + 1 := by linarith
  have hii : IntervalIntegrable θ volume 0 (t + 1) :=
    (hθ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb0
  have hcont_Icc : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ) (Icc 0 (t + 1)) :=
    uIcc_of_le hb0 ▸
      (hii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont_Icc t ⟨ht0, by linarith⟩).mono_left (nhdsWithin_le_of_mem hnhds)

/-- Monotonicity on `[0, ∞)` of `s ↦ ∫ τ in 0..s, θ τ` when `θ` is continuous and nonnegative on
`[0, ∞)`. -/
private lemma integral_zero_mono_on_Ici {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ θ t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ τ in (0 : ℝ)..a, θ τ) ≤ ∫ τ in (0 : ℝ)..b, θ τ := by
  have h1 : IntervalIntegrable θ volume 0 a :=
    (hθ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ha
  have h2 : IntervalIntegrable θ volume a b :=
    (hθ_cont.mono fun s (hs : s ∈ Icc a b) ↦ le_trans ha hs.1).intervalIntegrable_of_Icc hab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ τ in a..b, θ τ :=
    intervalIntegral.integral_nonneg hab fun s hs ↦ hθ_nonneg s (le_trans ha hs.1)
  linarith

private lemma intervalIntegrable_exp_mul_primitive_mul {θ g : ℝ → ℝ} (γ : ℝ)
    (hθ_cont : ContinuousOn θ (Ici 0)) (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ) * g s) volume a b :=
  intervalIntegrable_continuousOn_mul_integrableOn hab
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul
        ((continuousOn_integral_zero_Ici hθ_cont).mono fun _ hs ↦ le_trans ha hs.1)))
    (hg_loc.integrableOn_compact_subset (fun _ hs ↦ le_trans ha hs.1) isCompact_Icc)

private lemma exp_neg_mul_integral_tail_le_of_integrable {θ g : ℝ → ℝ} {γ A t : ℝ} (hγ : 0 < γ)
    (hθ_cont : ContinuousOn θ (Ici 0)) (hθ_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ θ s)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume) (hg_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ g s)
    (hg_int : IntegrableOn g (Ici 0) volume) (hA : 0 ≤ A) (hat : A ≤ t) :
    Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) *
        (∫ s in A..t, Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ) * g s) ≤
      ∫ s in Ici (0 : ℝ), (Ici A).indicator g s := by
  let Θ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ
  have hg_At : IntegrableOn g (Icc A t) volume :=
    hg_loc.integrableOn_compact_subset (fun _ hs ↦ le_trans hA hs.1) isCompact_Icc
  have hg_ii : IntervalIntegrable (fun s ↦ Real.exp (γ * Θ t) * g s) volume A t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr hg_At).const_mul _
  have hmono_int : (∫ s in A..t, Real.exp (γ * Θ s) * g s) ≤
      ∫ s in A..t, Real.exp (γ * Θ t) * g s := by
    refine intervalIntegral.integral_mono_on hat
      (intervalIntegrable_exp_mul_primitive_mul γ hθ_cont hg_loc hA hat) hg_ii fun s hs ↦ ?_
    have hΘ_le : Θ s ≤ Θ t := integral_zero_mono_on_Ici hθ_cont hθ_nonneg (le_trans hA hs.1) hs.2
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΘ_le hγ.le))
      (hg_nonneg s (le_trans hA hs.1))
  rw [intervalIntegral.integral_const_mul] at hmono_int
  have hstep1 : Real.exp (-(γ * Θ t)) * (∫ s in A..t, Real.exp (γ * Θ s) * g s) ≤
      ∫ s in A..t, g s := by
    have hm := mul_le_mul_of_nonneg_left hmono_int (Real.exp_nonneg (-(γ * Θ t)))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
  refine hstep1.trans ?_
  have hIoc_sub : Ioc A t ⊆ Ici (0 : ℝ) := fun _ hs ↦ le_trans hA hs.1.le
  rw [intervalIntegral.integral_of_le hat,
    ← inter_eq_self_of_subset_right hIoc_sub, ← setIntegral_indicator measurableSet_Ioc]
  refine integral_mono_ae (hg_int.indicator measurableSet_Ioc)
    (hg_int.indicator measurableSet_Ici) (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Ioc A t
  · simp [hs, hs.1.le]
  · by_cases hsA : s ∈ Ici A
    · simp only [hs, not_false_eq_true, indicator_of_notMem, hsA, indicator_of_mem]
      exact hg_nonneg s (le_trans hA hsA)
    · simp [hs, hsA]

private lemma exp_neg_mul_integral_exp_theta_le {θ : ℝ → ℝ} {γ A t : ℝ} (hγ : 0 < γ)
    (hθ_cont : ContinuousOn θ (Ici 0)) (hA : 0 ≤ A) (hat : A ≤ t) :
    Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) *
        (∫ s in A..t, Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ) * θ s) ≤ 1 / γ := by
  let Θ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ
  let E : ℝ → ℝ := fun s ↦ Real.exp (γ * Θ s)
  have ht0 : 0 ≤ t := le_trans hA hat
  have hθ_ii0 : IntervalIntegrable θ volume 0 t :=
    (hθ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0
  have hsub : uIcc A t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat, uIcc_of_le ht0]; exact Icc_subset_Icc_left hA
  have hE_ac : AbsolutelyContinuousOnInterval E A t :=
    (((hθ_ii0.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_smul
      γ).comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).mono hsub
  have hdE : ∀ᵐ s ∂volume.restrict (Icc A t),
      deriv E s = γ * (Real.exp (γ * Θ s) * θ s) := by
    have hΘ_deriv := ae_hasDerivAt_integral_of_continuousOn ht0 hθ_cont
    have hsub_icc : Icc A t ⊆ Icc 0 t := Icc_subset_Icc_left hA
    rw [ae_restrict_iff' measurableSet_Icc] at hΘ_deriv ⊢
    filter_upwards [hΘ_deriv] with s hsΘ hs_mem
    exact ((((hsΘ (hsub_icc hs_mem)).const_mul γ).exp).congr_deriv
      (by dsimp only [Θ, E]; ring)).deriv
  have hint_eq : ∫ s in A..t, γ * (Real.exp (γ * Θ s) * θ s) = E t - E A := by
    rw [← hE_ac.integral_deriv_eq_sub]
    refine (intervalIntegral.integral_congr_ae_restrict ?_).symm
    rw [uIoc_of_le hat]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hdE
  rw [intervalIntegral.integral_const_mul] at hint_eq
  have hdiv : ∫ s in A..t, Real.exp (γ * Θ s) * θ s = (E t - E A) / γ := by
    rw [eq_div_iff hγ.ne', mul_comm, hint_eq]
  rw [hdiv]
  have hpos_EA : 0 ≤ Real.exp (-(γ * Θ t)) * E A :=
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hcancel : Real.exp (-(γ * Θ t)) * E t = 1 := by
    dsimp only [E]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-(γ * Θ t)) * ((E t - E A) / γ)
      = (1 - Real.exp (-(γ * Θ t)) * E A) / γ := by rw [← hcancel]; ring
    _ ≤ 1 / γ := div_le_div_of_nonneg_right (by linarith) hγ.le

private lemma tendsto_exp_neg_mul_integral_of_forall_tail_bound {θ g : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume) (hg_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t)
    (htail : ∀ ε > 0, ∃ A ≥ (0 : ℝ), ∀ t ≥ A,
      Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) *
        (∫ s in A..t, Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ) * g s) ≤ ε / 2) :
    Tendsto
      (fun t ↦ Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) *
        ∫ s in (0 : ℝ)..t, Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ) * g s)
      atTop (𝓝 0) := by
  let Θ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, θ τ
  let r : ℝ → ℝ := fun t ↦ Real.exp (-(γ * Θ t)) * ∫ s in (0 : ℝ)..t, Real.exp (γ * Θ s) * g s
  have hexp_zero : Tendsto (fun t ↦ Real.exp (-(γ * Θ t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hγ hθ_int)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA, htail_A⟩ := htail ε hε
  have hhead_tend : Tendsto
      (fun t ↦ Real.exp (-(γ * Θ t)) * ∫ s in (0 : ℝ)..A, Real.exp (γ * Θ s) * g s)
      atTop (𝓝 0) := by
    simpa using hexp_zero.mul_const (∫ s in (0 : ℝ)..A, Real.exp (γ * Θ s) * g s)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 2) (half_pos hε)
  refine ⟨max A T₁, fun t ht ↦ ?_⟩
  have hat : A ≤ t := (le_max_left A T₁).trans ht
  have ht0 : 0 ≤ t := le_trans hA hat
  have hhead_lt :
      Real.exp (-(γ * Θ t)) * (∫ s in (0 : ℝ)..A, Real.exp (γ * Θ s) * g s) < ε / 2 := by
    have hdist := hT₁ t ((le_max_right A T₁).trans ht)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hr_nonneg : 0 ≤ r t :=
    mul_nonneg (Real.exp_nonneg _)
      (intervalIntegral.integral_nonneg ht0 fun s hs ↦
        mul_nonneg (Real.exp_nonneg _) (hg_nonneg s hs.1))
  have hsplit : r t = Real.exp (-(γ * Θ t)) * (∫ s in (0 : ℝ)..A, Real.exp (γ * Θ s) * g s) +
      Real.exp (-(γ * Θ t)) * ∫ s in A..t, Real.exp (γ * Θ s) * g s := by
    dsimp only [r]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_mul_primitive_mul γ hθ_cont hg_loc le_rfl hA)
      (intervalIntegrable_exp_mul_primitive_mul γ hθ_cont hg_loc hA hat), mul_add]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nonneg, hsplit]
  linarith [htail_A t hat]

/-- **Exponential damping integral vanishing lemma**: if `γ > 0`, `θ` is continuous and strictly
positive on `[0, ∞)` with `∫_0^t θ(s) ds → ∞` as `t → ∞`, `g` is locally integrable and
nonnegative on `[0, ∞)`, and either `g` is integrable on `[0, ∞)` or `g(t) / θ(t) → 0` as
`t → ∞`, then
`e^{-γ ∫_0^t θ} ∫_0^t e^{γ ∫_0^s θ} g(s) ds → 0` as `t → ∞`. -/
theorem tendsto_exp_neg_mul_integral_zero {θ g : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hθ_cont : ContinuousOn θ (Ici 0)) (hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t)
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume) (hg_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t)
    (hcond : IntegrableOn g (Ici 0) volume ∨ Tendsto (fun t ↦ g t / θ t) atTop (𝓝 0)) :
    Tendsto
      (fun t ↦ Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) *
        ∫ s in (0 : ℝ)..t, Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ) * g s)
      atTop (𝓝 0) := by
  refine tendsto_exp_neg_mul_integral_of_forall_tail_bound hγ hθ_cont hθ_int hg_loc hg_nonneg
    fun ε hε ↦ ?_
  rcases hcond with hg_int | hratio
  · have htail_tend : Tendsto
        (fun n : ℕ ↦ ∫ s in Ici (0 : ℝ), (Ici (n : ℝ)).indicator g s) atTop (𝓝 0) := by
      have hmeas : ∀ n : ℕ,
          AEStronglyMeasurable ((Ici (n : ℝ)).indicator g) (volume.restrict (Ici 0)) :=
        fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici
      have hbound : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ici 0),
          ‖(Ici (n : ℝ)).indicator g s‖ ≤ ‖g s‖ :=
        fun _ ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self g s
      have hpt : ∀ᵐ s ∂volume.restrict (Ici 0),
          Tendsto (fun n : ℕ ↦ (Ici (n : ℝ)).indicator g s) atTop (𝓝 0) := by
        refine ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt s
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnot : s ∉ Ici (n : ℝ) := not_le.mpr (hN.trans_le (Nat.cast_le.mpr hn))
        simp [hnot]
      simpa using tendsto_integral_of_dominated_convergence (fun s ↦ ‖g s‖) hmeas hg_int.norm
        hbound hpt
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε / 2) (half_pos hε)
    refine ⟨(N : ℝ), Nat.cast_nonneg N, fun t hat ↦ ?_⟩
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    exact (exp_neg_mul_integral_tail_le_of_integrable hγ hθ_cont
      (fun s hs ↦ (hθ_pos s hs).le) hg_loc hg_nonneg hg_int
      (Nat.cast_nonneg N) hat).trans ((le_abs_self _).trans_lt hdist).le
  · obtain ⟨A₀, hA₀⟩ := (Metric.tendsto_atTop.mp hratio) (γ * (ε / 3)) (by positivity)
    let A : ℝ := max 0 A₀
    have hA : 0 ≤ A := le_max_left 0 A₀
    refine ⟨A, hA, fun t hat ↦ ?_⟩
    let Θ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ
    have hexpθ_ii : IntervalIntegrable
        (fun s ↦ Real.exp (γ * Θ s) * ((γ * (ε / 3)) * θ s)) volume A t := by
      have h1 := intervalIntegrable_exp_mul_primitive_mul γ hθ_cont
        (hθ_cont.locallyIntegrableOn measurableSet_Ici) hA hat
      have heq : (fun s ↦ Real.exp (γ * Θ s) * ((γ * (ε / 3)) * θ s)) =
          fun s ↦ (γ * (ε / 3)) * (Real.exp (γ * Θ s) * θ s) := by ext s; ring
      rw [heq]; exact h1.const_mul _
    have hint_dom : (∫ s in A..t, Real.exp (γ * Θ s) * g s) ≤
        (γ * (ε / 3)) * ∫ s in A..t, Real.exp (γ * Θ s) * θ s := by
      have hle := intervalIntegral.integral_mono_on hat
        (intervalIntegrable_exp_mul_primitive_mul γ hθ_cont hg_loc hA hat) hexpθ_ii fun s hs ↦ by
        have hθs_pos : 0 < θ s := hθ_pos s (le_trans hA hs.1)
        have hdist := hA₀ s ((le_max_right 0 A₀).trans hs.1)
        rw [Real.dist_eq, sub_zero] at hdist
        have hgs_le : g s ≤ γ * (ε / 3) * θ s :=
          (div_le_iff₀ hθs_pos).mp ((le_abs_self _).trans_lt hdist).le
        exact mul_le_mul_of_nonneg_left hgs_le (Real.exp_nonneg _)
      have heq : (∫ s in A..t, Real.exp (γ * Θ s) * ((γ * (ε / 3)) * θ s)) =
          (γ * (ε / 3)) * ∫ s in A..t, Real.exp (γ * Θ s) * θ s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rwa [heq] at hle
    have hm := mul_le_mul_of_nonneg_left hint_dom (Real.exp_nonneg (-(γ * Θ t)))
    have hbd := exp_neg_mul_integral_exp_theta_le hγ hθ_cont hA hat
    have hm2 : Real.exp (-(γ * Θ t)) * (∫ s in A..t, Real.exp (γ * Θ s) * g s) ≤
        γ * (ε / 3) * (1 / γ) := by
      calc Real.exp (-(γ * Θ t)) * (∫ s in A..t, Real.exp (γ * Θ s) * g s)
          ≤ (γ * (ε / 3)) * (Real.exp (-(γ * Θ t)) * ∫ s in A..t, Real.exp (γ * Θ s) * θ s) := by
            linarith
        _ ≤ (γ * (ε / 3)) * (1 / γ) := mul_le_mul_of_nonneg_left hbd (by positivity)
    have hcan : γ * (ε / 3) * (1 / γ) = ε / 3 := by field_simp [hγ.ne']
    linarith

end ExpDampingLimit

end Papers.arxiv_2211_06948
