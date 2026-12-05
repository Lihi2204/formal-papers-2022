module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2201_10397.ContinuousBalance

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Multi-Dimensional Continuous Vlasov--Poisson Balance Laws

Formalizes multi-dimensional (`EuclideanSpace ℝ (Fin d)`) Vlasov--Poisson mass, momentum, and
energy balance laws (`cont_mass_balance`, `cont_momentum_balance`, `cont_energy_balance`) and
a $d = 2$ Gaussian equilibrium witness (`cont_balance_multiD_witness`) from Guo--Qiu
(arXiv:2201.10397, Section 2; `\label{eq:mass}`, `\label{eq:mom}`, `\label{eq:ener}`).

## Source Notes

* Pointwise energy equation (`\label{eq:ener}` in Section 2): the printed source writes `= 0`
  on the right-hand side; the exact Vlasov--Poisson identity includes
  $\langle \mathbf{E}, \partial_t \mathbf{E} + \mathbf{J} \rangle$, proved in
  `cont_energy_balance`.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open MeasureTheory
open scoped RealInnerProductSpace Topology NNReal

section BalanceLawsMultiD

private lemma aestronglyMeasurable_of_hasDerivAt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℝ → α → ℝ} {g' : α → ℝ} {x₀ : ℝ}
    (hm : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (g x) μ)
    (hd : ∀ v, HasDerivAt (fun x ↦ g x v) (g' v) x₀) : AEStronglyMeasurable g' μ := by
  rcases Metric.mem_nhds_iff.mp hm with ⟨r, hr, hball⟩
  obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
  have hseq : Filter.Tendsto (fun n : ℕ ↦ x₀ + ((n + N + 1 : ℕ) : ℝ)⁻¹)
      Filter.atTop (𝓝[≠] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦
      (lt_add_of_pos_right x₀ (inv_pos.mpr (by positivity))).ne'⟩
    rw [show (fun n : ℕ ↦ x₀ + ((n + N + 1 : ℕ) : ℝ)⁻¹) =
      fun n : ℕ ↦ x₀ + ((((n + (N + 1) : ℕ) : ℝ))⁻¹) from funext fun n ↦ by simp [add_assoc]]
    simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (Filter.tendsto_add_atTop_nat (N + 1))))
  refine aestronglyMeasurable_of_tendsto_ae
    (f := fun n v ↦ ((n + N + 1 : ℕ) : ℝ) * (g (x₀ + ((n + N + 1 : ℕ) : ℝ)⁻¹) v - g x₀ v))
    Filter.atTop (fun n ↦ ?_) (Filter.Eventually.of_forall fun v ↦
      ((hasDerivAt_iff_tendsto_slope.mp (hd v)).comp hseq).congr fun n ↦ by
        simp only [Function.comp_def, slope_def_field, add_sub_cancel_left, div_eq_mul_inv,
          inv_inv, mul_comm])
  have hpos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
  refine ((hball ?_).sub (hball (Metric.mem_ball_self hr))).const_mul _
  rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_lt_of_inv_lt₀ hr (lt_of_lt_of_le hN (by norm_cast; omega))

private noncomputable abbrev eProj {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma fderiv_apply_eq_sum_single {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    L u = ∑ i : Fin d, L (EuclideanSpace.single i 1) * u i := by
  have hu : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hu, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma integral_fderiv_single_eq_zero {d : ℕ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {g' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    (hg : ∀ v, HasFDerivAt g (g' v) v) (hg_int : Integrable g)
    (hg'_int : Integrable (fun v ↦ g' v (EuclideanSpace.single i 1))) :
    ∫ v, g' v (EuclideanSpace.single i 1) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
      let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
      have he : MeasurePreserving e volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans
          (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
      have hg_prod := he.symm.integrable_comp_of_integrable hg_int
      have hg'_prod := he.symm.integrable_comp_of_integrable hg'_int
      have hline : ∀ (w : Fin n → ℝ) (s : ℝ),
          HasDerivAt (fun t : ℝ ↦ e.symm (t, w)) (EuclideanSpace.single i 1) s := fun w s ↦ by
        have haff : (fun t : ℝ ↦ e.symm (t, w)) =
            fun t : ℝ ↦ e.symm (0, w) + t • EuclideanSpace.single i 1 := by
          ext t j
          simp only [e, MeasurableEquiv.trans_symm, MeasurableEquiv.coe_trans, Function.comp_def,
            MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            PiLp.add_apply, PiLp.smul_apply, PiLp.ofLp_single, smul_eq_mul]
          cases j using i.succAboveCases <;> simp
        rw [haff]
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add (e.symm (0, w))
      have hg'_prod' : Integrable (fun x : ℝ × (Fin n → ℝ) ↦
          g' (e.symm x) (EuclideanSpace.single i 1)) (volume.prod volume) := hg'_prod
      rw [← he.symm.integral_comp' _, show (volume : Measure (ℝ × (Fin n → ℝ))) =
          volume.prod volume from rfl, integral_prod_symm _ hg'_prod']
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hg_prod.prod_left_ae, hg'_prod.prod_left_ae] with w hw₁ hw₂
      exact integral_eq_zero_of_hasDerivAt_of_integrable
        (fun s ↦ (hg (e.symm (s, w))).comp_hasDerivAt s (hline w s)) hw₂ hw₁

private lemma aestronglyMeasurable_fderiv_euclidean {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hm : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume)
    (hd : ∀ v, HasFDerivAt (fun x ↦ F x v) (F' x₀ v) x₀) :
    AEStronglyMeasurable (F' x₀) volume := by
  have hcomp : ∀ i : Fin d,
      AEStronglyMeasurable (fun v ↦ F' x₀ v (EuclideanSpace.single i 1)) volume := fun i ↦ by
    refine aestronglyMeasurable_of_hasDerivAt (x₀ := (0 : ℝ))
      (g := fun t v ↦ F (x₀ + t • EuclideanSpace.single i 1) v) ?_ (fun v ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ)) := by fun_prop
      exact (by simpa only [zero_smul, add_zero] using hcont.tendsto 0 :
        Filter.Tendsto (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ)) (𝓝 0)
          (𝓝 x₀)).eventually hm
    · have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
        simpa only [one_smul] using
          ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x₀
      exact (by simpa only [zero_smul, add_zero] using hd v :
        HasFDerivAt (fun x ↦ F x v) (F' x₀ v)
          (x₀ + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))).comp_hasDerivAt (0 : ℝ) hline
  rw [show F' x₀ = ∑ i : Fin d, fun v ↦
      ContinuousLinearMap.smulRight (eProj i) (F' x₀ v (EuclideanSpace.single i 1)) from by
    ext v u
    simp only [Finset.sum_apply, FunLike.coe_sum, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply, smul_eq_mul]
    rw [fderiv_apply_eq_sum_single (F' x₀ v) u]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℝ
      (eProj i)).continuous.comp_aestronglyMeasurable (hcomp i)

private lemma hasFDerivAt_smul_integral_multiD {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {m : EuclideanSpace ℝ (Fin d) → E} {B : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} (hs : s ∈ 𝓝 x₀)
    (hm_x : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume)
    (hm_int : Integrable (fun v ↦ F x₀ v • m v)) (hm_meas : AEStronglyMeasurable m volume)
    (hB_int : Integrable (fun v ↦ B v * ‖m v‖)) (hB : ∀ v, ∀ x ∈ s, ‖F' x v‖ ≤ B v)
    (hd : ∀ x ∈ s, ∀ v, HasFDerivAt (fun y ↦ F y v) (F' x v) x) :
    Integrable (fun v ↦ (F' x₀ v).smulRight (m v)) ∧
      HasFDerivAt (fun x ↦ ∫ v, F x v • m v) (∫ v, (F' x₀ v).smulRight (m v)) x₀ := by
  have hF'_meas := aestronglyMeasurable_fderiv_euclidean hm_x (hd x₀ (mem_of_mem_nhds hs))
  have hprod_meas := (ContinuousLinearMap.smulRightL ℝ
    (EuclideanSpace ℝ (Fin d)) E).continuous₂.comp_aestronglyMeasurable₂ hF'_meas hm_meas
  refine ⟨hB_int.mono' hprod_meas (Filter.Eventually.of_forall fun v ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hB v x₀ (mem_of_mem_nhds hs)) (norm_nonneg _)),
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x v ↦ F x v • m v) (F' := fun x v ↦ (F' x v).smulRight (m v))
      (bound := fun v ↦ B v * ‖m v‖) hs (hm_x.mono fun x hx ↦ hx.smul hm_meas) hm_int hprod_meas
      (Filter.Eventually.of_forall fun v x hx ↦ by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (hB v x hx) (norm_nonneg _))
      hB_int (Filter.Eventually.of_forall fun v x hx ↦ (hd x hx v).smul_const (m v))⟩

private lemma hasDerivAt_weighted_integral_multiD {d : ℕ}
    {F F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : EuclideanSpace ℝ (Fin d) → E} {B : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set ℝ} {t₀ : ℝ} (hs : s ∈ 𝓝 t₀)
    (hm_t : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume)
    (hF_int : Integrable (fun v ↦ F t₀ v • m v)) (hm_meas : AEStronglyMeasurable m volume)
    (hB_int : Integrable (fun v ↦ B v * ‖m v‖)) (hB : ∀ v, ∀ t ∈ s, |F' t v| ≤ B v)
    (hd : ∀ t ∈ s, ∀ v, HasDerivAt (fun τ ↦ F τ v) (F' t v) t) :
    Integrable (fun v ↦ F' t₀ v • m v) ∧
      HasDerivAt (fun t ↦ ∫ v, F t v • m v) (∫ v, F' t₀ v • m v) t₀ := by
  have hF'_meas := aestronglyMeasurable_of_hasDerivAt hm_t (hd t₀ (mem_of_mem_nhds hs))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t v ↦ F t v • m v) (F' := fun t v ↦ F' t v • m v)
    (bound := fun v ↦ B v * ‖m v‖) hs (hm_t.mono fun t ht ↦ ht.smul hm_meas)
    hF_int (hF'_meas.smul hm_meas)
    (Filter.Eventually.of_forall fun v t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB v t ht) (norm_nonneg _))
    hB_int (Filter.Eventually.of_forall fun v t ht ↦ (hd t ht v).smul_const (m v))

private lemma integral_fderiv_eval_eq_zero {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {g' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    (hg : ∀ v, HasFDerivAt g (g' v) v) (hg_int : Integrable g)
    (hg'_int : ∀ i : Fin d, Integrable (fun v ↦ g' v (EuclideanSpace.single i 1)))
    (u : EuclideanSpace ℝ (Fin d)) : ∫ v, g' v u = 0 := by
  rw [show (fun v ↦ g' v u) = fun v ↦ ∑ i : Fin d, u i * g' v (EuclideanSpace.single i 1) from
    funext fun v ↦ by rw [fderiv_apply_eq_sum_single (g' v) u]; simp_rw [mul_comm (u _)],
    integral_finsetSum _ fun i _ ↦ (hg'_int i).const_mul (u i)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_fderiv_single_eq_zero i hg hg_int (hg'_int i), mul_zero]

private lemma integral_divergence_smulRight {d : ℕ}
    {G m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hL_int : Integrable (fun v ↦ (L v).smulRight (m v)))
    (hG : HasFDerivAt G (∫ v, (L v).smulRight (m v)) x₀)
    (hmL_int : ∀ i : Fin d, Integrable (fun v ↦ L v (EuclideanSpace.single i 1) * m v i)) :
    ∑ i : Fin d, fderiv ℝ G x₀ (EuclideanSpace.single i 1) i =
      ∫ v, ∑ i : Fin d, L v (EuclideanSpace.single i 1) * m v i := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ hmL_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hG.fderiv, ContinuousLinearMap.integral_apply hL_int (EuclideanSpace.single i 1)]
  have hL_i : Integrable (fun v ↦ L v (EuclideanSpace.single i 1) • m v) := by
    simpa [ContinuousLinearMap.smulRight_apply] using
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1)).integrable_comp hL_int
  exact (by simpa only [ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.smul_apply,
    smul_eq_mul] using ((EuclideanSpace.proj i).integral_comp_comm hL_i).symm)

/-- **Continuous $d$-dimensional mass balance (`\label{eq:mass}`)**:
$\partial_t \rho + \nabla_{\mathbf{x}} \cdot \mathbf{J} = 0$. -/
theorem cont_mass_balance {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Df_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {Df_v : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B_t B_x : EuclideanSpace ℝ (Fin d) → ℝ} {s_t : Set ℝ}
    {s_x : Set (EuclideanSpace ℝ (Fin d))} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hs_t : s_t ∈ 𝓝 t₀) (hs_x : s_x ∈ 𝓝 x₀)
    (hf_t : ∀ t ∈ s_t, ∀ v, HasDerivAt (fun τ ↦ f τ x₀ v) (f_t t v) t)
    (hf_x : ∀ x ∈ s_x, ∀ v, HasFDerivAt (fun y ↦ f t₀ y v) (Df_x x v) x)
    (hf_v : ∀ v, HasFDerivAt (fun u ↦ f t₀ x₀ u) (Df_v v) v)
    (hvlasov : ∀ v, f_t t₀ v + Df_x x₀ v v + Df_v v (E t₀ x₀) = 0)
    (hm_t : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun v ↦ f t x₀ v) volume)
    (hm_x : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ f t₀ x v) volume)
    (hf_int : Integrable (fun v ↦ f t₀ x₀ v)) (hvf_int : Integrable (fun v ↦ f t₀ x₀ v • v))
    (hDfv_int : ∀ i : Fin d, Integrable (fun v ↦ Df_v v (EuclideanSpace.single i 1)))
    (hBt_int : Integrable B_t) (hBt : ∀ v, ∀ t ∈ s_t, |f_t t v| ≤ B_t v)
    (hBx_int : Integrable (fun v ↦ B_x v * ‖v‖)) (hBx : ∀ v, ∀ x ∈ s_x, ‖Df_x x v‖ ≤ B_x v) :
    DifferentiableAt ℝ (fun t ↦ contMassDensity (f t) x₀) t₀ ∧
      DifferentiableAt ℝ (fun x ↦ contCurrentDensity (f t₀) x) x₀ ∧
      deriv (fun t ↦ contMassDensity (f t) x₀) t₀ + ∑ i : Fin d,
        fderiv ℝ (fun x ↦ contCurrentDensity (f t₀) x) x₀ (EuclideanSpace.single i 1) i = 0 := by
  obtain ⟨hft_int, hdt⟩ := hasDerivAt_weighted_integral_multiD (m := fun _ ↦ (1 : ℝ)) hs_t hm_t
    (by simpa only [smul_eq_mul, mul_one] using hf_int) aestronglyMeasurable_const
    (by simpa only [norm_one, mul_one] using hBt_int) hBt hf_t
  obtain ⟨hDJ_int, hdx⟩ := hasFDerivAt_smul_integral_multiD (m := fun v ↦ v) hs_x hm_x
    hvf_int continuous_id.aestronglyMeasurable hBx_int hBx hf_x
  have hdt' : HasDerivAt (fun t ↦ contMassDensity (f t) x₀) (∫ v, f_t t₀ v) t₀ := by
    simpa only [contMassDensity_def, smul_eq_mul, mul_one] using hdt
  have hdx' : HasFDerivAt (fun x ↦ contCurrentDensity (f t₀) x)
      (∫ v, (Df_x x₀ v).smulRight v) x₀ := by simpa only [contCurrentDensity_def] using hdx
  have hcomp_int : ∀ i : Fin d, Integrable (fun v ↦ Df_x x₀ v (EuclideanSpace.single i 1) * v i) :=
    fun i ↦ by
      have hL : Integrable (fun v ↦ Df_x x₀ v (EuclideanSpace.single i 1) • v) := by
        simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply] using
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace.single i 1)).integrable_comp hDJ_int
      simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using (eProj i).integrable_comp hL
  have hDfx_eq : (fun v ↦ Df_x x₀ v v) =
      fun v ↦ ∑ i : Fin d, Df_x x₀ v (EuclideanSpace.single i 1) * v i :=
    funext fun v ↦ fderiv_apply_eq_sum_single (Df_x x₀ v) v
  refine ⟨hdt'.differentiableAt, hdx'.differentiableAt, ?_⟩
  rw [hdt'.deriv, integral_divergence_smulRight hDJ_int hdx' hcomp_int, ← hDfx_eq,
    ← integral_add (by simpa only [smul_eq_mul, mul_one] using hft_int)
      (hDfx_eq ▸ integrable_finsetSum _ fun i _ ↦ hcomp_int i),
    show (fun v ↦ f_t t₀ v + Df_x x₀ v v) = fun v ↦ -Df_v v (E t₀ x₀) from
      funext fun v ↦ by linarith [hvlasov v],
    integral_neg, integral_fderiv_eval_eq_zero hf_v hf_int hDfv_int (E t₀ x₀), neg_zero]

/-- **Continuous $d$-dimensional momentum balance (`\label{eq:mom}`)**:
$\partial_t \mathbf{J} + \nabla_{\mathbf{x}} \cdot \sigma = \rho \mathbf{E}$. -/
theorem cont_momentum_balance {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Df_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {Df_v : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B_t B_x : EuclideanSpace ℝ (Fin d) → ℝ} {s_t : Set ℝ}
    {s_x : Set (EuclideanSpace ℝ (Fin d))} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hs_t : s_t ∈ 𝓝 t₀) (hs_x : s_x ∈ 𝓝 x₀)
    (hf_t : ∀ t ∈ s_t, ∀ v, HasDerivAt (fun τ ↦ f τ x₀ v) (f_t t v) t)
    (hf_x : ∀ x ∈ s_x, ∀ v, HasFDerivAt (fun y ↦ f t₀ y v) (Df_x x v) x)
    (hf_v : ∀ v, HasFDerivAt (fun u ↦ f t₀ x₀ u) (Df_v v) v)
    (hvlasov : ∀ v, f_t t₀ v + Df_x x₀ v v + Df_v v (E t₀ x₀) = 0)
    (hm_t : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun v ↦ f t x₀ v) volume)
    (hm_x : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ f t₀ x v) volume)
    (hf_int : Integrable (fun v ↦ f t₀ x₀ v)) (hvf_int : Integrable (fun v ↦ f t₀ x₀ v • v))
    (hv2f_int : ∀ i j : Fin d, Integrable (fun v ↦ f t₀ x₀ v * (v i * v j)))
    (hDfv_int : ∀ i j : Fin d, Integrable (fun v ↦ v i * Df_v v (EuclideanSpace.single j 1)))
    (hBt_int : Integrable (fun v ↦ B_t v * ‖v‖)) (hBt : ∀ v, ∀ t ∈ s_t, |f_t t v| ≤ B_t v)
    (hBx_int : Integrable (fun v ↦ B_x v * ‖v‖ ^ 2)) (hBx : ∀ v, ∀ x ∈ s_x, ‖Df_x x v‖ ≤ B_x v) :
    DifferentiableAt ℝ (fun t ↦ contCurrentDensity (f t) x₀) t₀ ∧
      (∀ i j : Fin d, DifferentiableAt ℝ (fun x ↦ contStress (f t₀) x i j) x₀) ∧
      deriv (fun t ↦ contCurrentDensity (f t) x₀) t₀ + WithLp.toLp 2 (fun i : Fin d ↦
        ∑ j : Fin d, fderiv ℝ (fun x ↦ contStress (f t₀) x i j) x₀ (EuclideanSpace.single j 1)) =
        contMassDensity (f t₀) x₀ • E t₀ x₀ := by
  obtain ⟨hvft_int, hdt⟩ := hasDerivAt_weighted_integral_multiD (m := fun v ↦ v) hs_t hm_t
    hvf_int continuous_id.aestronglyMeasurable hBt_int hBt hf_t
  have hdt' : HasDerivAt (fun t ↦ contCurrentDensity (f t) x₀) (∫ v, f_t t₀ v • v) t₀ := by
    simpa only [contCurrentDensity_def] using hdt
  have hstress : ∀ i j : Fin d, Integrable (fun v ↦ (Df_x x₀ v).smulRight (v i * v j)) ∧
      HasFDerivAt (fun x ↦ contStress (f t₀) x i j)
        (∫ v, (Df_x x₀ v).smulRight (v i * v j)) x₀ := fun i j ↦ by
    have hBx_ij : Integrable (fun v ↦ B_x v * ‖v i * v j‖) := by
      refine hBx_int.mono' ((hBx_int.aestronglyMeasurable.mul (by fun_prop : Measurable
        (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v i * v j‖ / ‖v‖ ^ 2)).aestronglyMeasurable).congr
        (ae_of_all _ fun v ↦ ?_)) (ae_of_all _ fun v ↦ ?_)
      · dsimp only; simp only [Pi.mul_apply]
        by_cases hv : v = 0
        · subst hv; simp
        · rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
      · have hB0 : 0 ≤ B_x v := (norm_nonneg _).trans (hBx v x₀ (mem_of_mem_nhds hs_x))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB0, abs_norm, Real.norm_eq_abs, abs_mul]
        calc B_x v * (|v i| * |v j|) ≤ B_x v * (‖v‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (PiLp.norm_apply_le v i)
                (PiLp.norm_apply_le v j) (abs_nonneg _) (norm_nonneg _)) hB0
          _ = B_x v * ‖v‖ ^ 2 := by rw [sq]
    obtain ⟨hdx1, hdx2⟩ := hasFDerivAt_smul_integral_multiD (m := fun v ↦ v i * v j) hs_x hm_x
      (hv2f_int i j) (by fun_prop) hBx_ij hBx hf_x
    exact ⟨hdx1, by simpa only [contStress_def, Matrix.of_apply, smul_eq_mul, mul_comm] using hdx2⟩
  refine ⟨hdt'.differentiableAt, fun i j ↦ (hstress i j).2.differentiableAt, ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hdt'.deriv]
  have hcomp_int : ∀ j : Fin d,
      Integrable (fun v ↦ Df_x x₀ v (EuclideanSpace.single j 1) * (v i * v j)) := fun j ↦ by
    simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).integrable_comp (hstress i j).1
  have hsum_eq : (fun v ↦ v i * Df_x x₀ v v) =
      fun v ↦ ∑ j : Fin d, Df_x x₀ v (EuclideanSpace.single j 1) * (v i * v j) := funext fun v ↦ by
    rw [fderiv_apply_eq_sum_single (Df_x x₀ v) v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiv_i : ∑ j : Fin d,
      fderiv ℝ (fun x ↦ contStress (f t₀) x i j) x₀ (EuclideanSpace.single j 1) =
      ∫ v, v i * Df_x x₀ v v := by
    rw [hsum_eq, integral_finsetSum _ fun j _ ↦ hcomp_int j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hstress i j).2.fderiv,
      ContinuousLinearMap.integral_apply (hstress i j).1 (EuclideanSpace.single j 1)]
    simp only [ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hibp_coord : ∀ j : Fin d,
      ∫ v, v i * Df_v v (EuclideanSpace.single j 1) =
        if j = i then -contMassDensity (f t₀) x₀ else 0 := fun j ↦ by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ v i * f t₀ x₀ v
    let g' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      fun v ↦ f t₀ x₀ v • eProj i + v i • Df_v v
    have hg : ∀ v, HasFDerivAt g (g' v) v := fun v ↦ by
      rw [show g' v = (eProj i) v • Df_v v + f t₀ x₀ v • eProj i from by
        ext u; simp only [g', add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring]
      exact (eProj i).hasFDerivAt.fun_mul (hf_v v)
    have hg_int : Integrable g := by
      simpa only [g, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using
        (eProj i).integrable_comp hvf_int
    have hg'_int : Integrable (fun v ↦ g' v (EuclideanSpace.single j 1)) := by
      simp only [g', add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hji : j = i
      · subst j; simp only [↓reduceIte, mul_one]
        exact (hf_int.add (hDfv_int i i)).congr (ae_of_all _ fun _ ↦ rfl)
      · simpa only [Ne.symm hji, ↓reduceIte, mul_zero, zero_add] using hDfv_int i j
    have hzero := integral_fderiv_single_eq_zero j hg hg_int hg'_int
    simp only [g', add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, PiLp.single_apply] at hzero
    by_cases hji : j = i
    · subst j; simp only [↓reduceIte, mul_one] at hzero ⊢
      rw [integral_add hf_int (hDfv_int i i), ← contMassDensity_def] at hzero; linarith
    · simpa only [hji, Ne.symm hji, ↓reduceIte, mul_zero, zero_add] using hzero
  have hibp : ∫ v, v i * Df_v v (E t₀ x₀) = -contMassDensity (f t₀) x₀ * E t₀ x₀ i := by
    rw [show (fun v ↦ v i * Df_v v (E t₀ x₀)) = fun v ↦
        ∑ j : Fin d, E t₀ x₀ j * (v i * Df_v v (EuclideanSpace.single j 1)) from funext fun v ↦ by
        rw [fderiv_apply_eq_sum_single (Df_v v) (E t₀ x₀), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring,
      integral_finsetSum _ fun j _ ↦ (hDfv_int i j).const_mul (E t₀ x₀ j)]
    simp only [integral_const_mul, hibp_coord, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  rw [(by simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      ((eProj i).integral_comp_comm hvft_int).symm : (∫ v, f_t t₀ v • v) i = ∫ v, f_t t₀ v * v i),
    hdiv_i, show (fun v ↦ f_t t₀ v * v i) = fun v ↦ v i * f_t t₀ v by ext v; ring,
    ← integral_add (by simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using
      (eProj i).integrable_comp hvft_int)
      (hsum_eq ▸ integrable_finsetSum _ fun j _ ↦ hcomp_int j),
    show (fun v ↦ v i * f_t t₀ v + v i * Df_x x₀ v v) = fun v ↦ -(v i * Df_v v (E t₀ x₀)) from
      funext fun v ↦ by linear_combination v i * hvlasov v,
    integral_neg, hibp]; ring

/-- **Continuous $d$-dimensional energy balance (repaired `\label{eq:ener}`)**:
$\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} =
\langle \mathbf{E}, \partial_t \mathbf{E} + \mathbf{J} \rangle$. -/
theorem cont_energy_balance {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
    ℝ}
    {f_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Df_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {Df_v : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B_t B_x : EuclideanSpace ℝ (Fin d) → ℝ} {s_t : Set ℝ}
    {s_x : Set (EuclideanSpace ℝ (Fin d))} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hs_t : s_t ∈ 𝓝 t₀) (hs_x : s_x ∈ 𝓝 x₀)
    (hf_t : ∀ t ∈ s_t, ∀ v, HasDerivAt (fun τ ↦ f τ x₀ v) (f_t t v) t)
    (hf_x : ∀ x ∈ s_x, ∀ v, HasFDerivAt (fun y ↦ f t₀ y v) (Df_x x v) x)
    (hf_v : ∀ v, HasFDerivAt (fun u ↦ f t₀ x₀ u) (Df_v v) v)
    (hE_t : DifferentiableAt ℝ (fun t ↦ E t x₀) t₀)
    (hvlasov : ∀ v, f_t t₀ v + Df_x x₀ v v + Df_v v (E t₀ x₀) = 0)
    (hm_t : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun v ↦ f t x₀ v) volume)
    (hm_x : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ f t₀ x v) volume)
    (hvf_int : Integrable (fun v ↦ f t₀ x₀ v • v))
      (hv2f_int : Integrable (fun v ↦ ‖v‖ ^ 2 * f t₀ x₀ v))
    (hv3f_int : Integrable (fun v ↦ (‖v‖ ^ 2 * f t₀ x₀ v) • v))
    (hDfv_int : ∀ i : Fin d, Integrable (fun v ↦ ‖v‖ ^ 2 * Df_v v (EuclideanSpace.single i 1)))
    (hBt_int : Integrable (fun v ↦ B_t v * ‖v‖ ^ 2)) (hBt : ∀ v, ∀ t ∈ s_t, |f_t t v| ≤ B_t v)
    (hBx_int : Integrable (fun v ↦ B_x v * ‖v‖ ^ 3)) (hBx : ∀ v, ∀ x ∈ s_x, ‖Df_x x v‖ ≤ B_x v) :
    DifferentiableAt ℝ (fun t ↦ contEnergy (f t) (E t) x₀) t₀ ∧
      DifferentiableAt ℝ (fun x ↦ contHeatFlux (f t₀) x) x₀ ∧
      deriv (fun t ↦ contEnergy (f t) (E t) x₀) t₀ + ∑ i : Fin d,
        fderiv ℝ (fun x ↦ contHeatFlux (f t₀) x) x₀ (EuclideanSpace.single i 1) i =
        ⟪E t₀ x₀, deriv (fun t ↦ E t x₀) t₀ + contCurrentDensity (f t₀) x₀⟫ := by
  obtain ⟨hv2ft_int, hdt_k⟩ := hasDerivAt_weighted_integral_multiD (m := fun v ↦ ‖v‖ ^ 2)
    hs_t hm_t (by simpa only [smul_eq_mul, mul_comm] using hv2f_int) (by fun_prop)
    (by simpa only [norm_pow, Real.norm_eq_abs, sq_abs] using hBt_int) hBt hf_t
  obtain ⟨hDQ_int, hdx_Q⟩ := hasFDerivAt_smul_integral_multiD (m := fun v ↦ ‖v‖ ^ 2 • v)
    hs_x hm_x (by simpa only [smul_smul, mul_comm] using hv3f_int) (by fun_prop)
    (hBx_int.congr (ae_of_all _ fun v ↦ by
      dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_succ]))
    hBx hf_x
  have hdt_e : HasDerivAt (fun t ↦ contEnergy (f t) (E t) x₀)
      ((1 / 2 : ℝ) * (∫ v, ‖v‖ ^ 2 * f_t t₀ v) +
        ⟪E t₀ x₀, deriv (fun t ↦ E t x₀) t₀⟫) t₀ := by
    have hdt_k' : HasDerivAt (fun t ↦ contKineticEnergy (f t) x₀)
        ((1 / 2 : ℝ) * (∫ v, ‖v‖ ^ 2 * f_t t₀ v)) t₀ := by
      convert hdt_k.const_mul (1 / 2 : ℝ) using 1
      · ext t; simp [contKineticEnergy_def, mul_comm]
      · simp only [smul_eq_mul]; rw [integral_congr_ae (ae_of_all _ fun v ↦ mul_comm _ _)]
    have hdt_E : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖E t x₀‖ ^ 2)
        ⟪E t₀ x₀, deriv (fun t ↦ E t x₀) t₀⟫ t₀ := by
      convert (hE_t.hasDerivAt.norm_sq).const_mul (1 / 2 : ℝ) using 1; ring
    simpa only [contEnergy_def] using hdt_k'.fun_add hdt_E
  have hL_int' : Integrable (fun v ↦ (Df_x x₀ v).smulRight ((1 / 2 : ℝ) • (‖v‖ ^ 2 • v))) :=
    (hDQ_int.smul (1 / 2 : ℝ)).congr (ae_of_all _ fun v ↦ by
      ext u i; simp [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hdx_Q'' : HasFDerivAt (fun x ↦ contHeatFlux (f t₀) x)
      (∫ v, (Df_x x₀ v).smulRight ((1 / 2 : ℝ) • (‖v‖ ^ 2 • v))) x₀ := by
    convert hdx_Q.const_smul (1 / 2 : ℝ) using 1
    · ext x; simp [contHeatFlux_def, smul_smul, mul_comm]
    · rw [← integral_smul (1 / 2 : ℝ)]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by
        ext u i; simp [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hcomp_int : ∀ i : Fin d, Integrable (fun v ↦
      Df_x x₀ v (EuclideanSpace.single i 1) * ((1 / 2 : ℝ) • (‖v‖ ^ 2 • v)) i) := fun i ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      ((eProj i).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1))).integrable_comp hL_int'
  have hsum_eq : (fun v ↦ ‖v‖ ^ 2 * Df_x x₀ v v) =
      fun v ↦ ∑ i : Fin d, 2 * (Df_x x₀ v (EuclideanSpace.single i 1) *
        ((1 / 2 : ℝ) • (‖v‖ ^ 2 • v)) i) := funext fun v ↦ by
    rw [fderiv_apply_eq_sum_single (Df_x x₀ v) v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.smul_apply, smul_eq_mul]; ring
  have hdiv : ∑ i : Fin d,
      fderiv ℝ (fun x ↦ contHeatFlux (f t₀) x) x₀ (EuclideanSpace.single i 1) i =
      (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * Df_x x₀ v v := by
    rw [integral_divergence_smulRight hL_int' hdx_Q'' hcomp_int, hsum_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hibp_coord : ∀ k : Fin d,
      ∫ v, ‖v‖ ^ 2 * Df_v v (EuclideanSpace.single k 1) =
        -2 * contCurrentDensity (f t₀) x₀ k := fun k ↦ by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ‖v‖ ^ 2 * f t₀ x₀ v
    let g' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      fun v ↦ (2 * f t₀ x₀ v) • innerSL ℝ v + ‖v‖ ^ 2 • Df_v v
    have hg : ∀ v, HasFDerivAt g (g' v) v := fun v ↦ by
      have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ v) v := by
        convert (hasFDerivAt_id v).norm_sq using 1 <;> ext u <;> simp [sq, nsmul_eq_mul,
          smul_eq_mul]
      rw [show g' v = ‖v‖ ^ 2 • Df_v v + f t₀ x₀ v • ((2 : ℝ) • innerSL ℝ v) from by
        ext u; simp [g', smul_smul]; ring]
      exact hsq.fun_mul (hf_v v)
    have hvk_int : Integrable (fun v ↦ 2 * f t₀ x₀ v * v k) := by
      simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc] using
        ((eProj k).integrable_comp hvf_int).const_mul 2
    have hzero := integral_fderiv_single_eq_zero k hg hv2f_int (by
      simpa only [g', add_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply,
        PiLp.single_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
        (hvk_int.add (hDfv_int k)).congr (ae_of_all _ fun v ↦ Pi.add_apply _ _ v))
    simp only [g', add_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply,
      PiLp.single_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hzero
    rw [integral_add hvk_int (hDfv_int k)] at hzero
    have hJk : contCurrentDensity (f t₀) x₀ k = ∫ v, f t₀ x₀ v * v k := by
      simpa only [contCurrentDensity_def, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
        ((eProj k).integral_comp_comm hvf_int).symm
    rw [show (fun v ↦ 2 * f t₀ x₀ v * v k) = fun v ↦ 2 * (f t₀ x₀ v * v k) by ext v; ring,
      integral_const_mul, ← hJk] at hzero
    linarith
  refine ⟨hdt_e.differentiableAt, hdx_Q''.differentiableAt, ?_⟩
  have hibp : ∫ v, ‖v‖ ^ 2 * Df_v v (E t₀ x₀) = -2 * ⟪E t₀ x₀, contCurrentDensity (f t₀) x₀⟫ := by
    rw [show (fun v ↦ ‖v‖ ^ 2 * Df_v v (E t₀ x₀)) =
        fun v ↦ ∑ k : Fin d, E t₀ x₀ k * (‖v‖ ^ 2 * Df_v v (EuclideanSpace.single k 1)) from
      funext fun v ↦ by
        rw [fderiv_apply_eq_sum_single (Df_v v) (E t₀ x₀), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring,
      integral_finsetSum _ fun k _ ↦ (hDfv_int k).const_mul (E t₀ x₀ k)]
    simp only [integral_const_mul, hibp_coord, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [show (∑ x : Fin d, (E t₀ x₀).ofLp x * (-2 * (contCurrentDensity (f t₀) x₀).ofLp x)) =
      ∑ x : Fin d, (-2) * ((contCurrentDensity (f t₀) x₀).ofLp x * (E t₀ x₀).ofLp x) from
      Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.mul_sum]
  rw [hdt_e.deriv, hdiv, add_assoc, add_comm ⟪E t₀ x₀, deriv (fun t ↦ E t x₀) t₀⟫, ← add_assoc,
    ← mul_add (1 / 2 : ℝ), ← integral_add
      (by simpa only [smul_eq_mul, mul_comm] using hv2ft_int)
      (hsum_eq ▸ integrable_finsetSum _ fun i _ ↦ (hcomp_int i).const_mul 2),
    show (fun v ↦ ‖v‖ ^ 2 * f_t t₀ v + ‖v‖ ^ 2 * Df_x x₀ v v) =
      fun v ↦ -(‖v‖ ^ 2 * Df_v v (E t₀ x₀)) from
      funext fun v ↦ by linear_combination ‖v‖ ^ 2 * hvlasov v,
    integral_neg, hibp, inner_add_right]; ring

/-- Non-degenerate non-vacuity witness for the multi-dimensional Vlasov--Poisson balance laws:
at $d = 2$, a stationary spatially uniform Gaussian distribution with zero electric field satisfies
`cont_mass_balance`, `cont_momentum_balance`, and `cont_energy_balance`. -/
theorem cont_balance_multiD_witness :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ _ v ↦ Real.exp (-‖v‖ ^ 2)
    let E : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    (∀ t x v, 0 < f t x v) ∧
      (DifferentiableAt ℝ (fun t ↦ contMassDensity (f t) 0) 0 ∧
        DifferentiableAt ℝ (fun x ↦ contCurrentDensity (f 0) x) 0 ∧
        deriv (fun t ↦ contMassDensity (f t) 0) 0 + ∑ i : Fin 2,
          fderiv ℝ (fun x ↦ contCurrentDensity (f 0) x) 0 (EuclideanSpace.single i 1) i = 0) ∧
      (DifferentiableAt ℝ (fun t ↦ contCurrentDensity (f t) 0) 0 ∧
        (∀ i j : Fin 2, DifferentiableAt ℝ (fun x ↦ contStress (f 0) x i j) 0) ∧
        deriv (fun t ↦ contCurrentDensity (f t) 0) 0 + WithLp.toLp 2 (fun i : Fin 2 ↦
          ∑ j : Fin 2, fderiv ℝ (fun x ↦ contStress (f 0) x i j) 0
            (EuclideanSpace.single j 1)) = contMassDensity (f 0) 0 • E 0 0) ∧
      (DifferentiableAt ℝ (fun t ↦ contEnergy (f t) (E t) 0) 0 ∧
        DifferentiableAt ℝ (fun x ↦ contHeatFlux (f 0) x) 0 ∧
        deriv (fun t ↦ contEnergy (f t) (E t) 0) 0 + ∑ i : Fin 2,
          fderiv ℝ (fun x ↦ contHeatFlux (f 0) x) 0 (EuclideanSpace.single i 1) i =
          ⟪E 0 0, deriv (fun t ↦ E t 0) 0 + contCurrentDensity (f 0) 0⟫) := by
  intro f E
  let Df_v := fun v : EuclideanSpace ℝ (Fin 2) ↦ (-2 * Real.exp (-‖v‖ ^ 2)) • innerSL ℝ v
  have hf_v : ∀ v, HasFDerivAt (fun u ↦ f 0 0 u) (Df_v v) v := fun v ↦ by
    have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ v) v := by
      convert (hasFDerivAt_id v).norm_sq using 1 <;> ext u <;> simp [sq, nsmul_eq_mul, smul_eq_mul]
    have hEq : Real.exp (-‖v‖ ^ 2) • (-((2 : ℝ) • innerSL ℝ v)) = Df_v v := by
      ext u; simp only [Df_v, neg_apply, smul_apply, smul_eq_mul]; ring
    have hcomp := (Real.hasDerivAt_exp (-‖v‖ ^ 2)).comp_hasFDerivAt v hsq.neg
    change HasFDerivAt (fun u ↦ Real.exp (-‖u‖ ^ 2)) (Df_v v) v
    exact hEq ▸ hcomp
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  have hint2 : ∀ j k : ℕ,
      Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 ^ j * v 1 ^ k * f 0 0 v) := fun j k ↦ by
    have hint1 : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-(x ^ 2))) := fun m ↦
      (TauCeti.integrable_eval_mul_gaussianEnvelope 0 (Polynomial.X ^ m)
        (w := (2⁻¹ : ℝ≥0)) (by norm_num)).congr (ae_of_all _ fun x ↦ by simp)
    let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
    exact ((((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).integrable_comp_emb e.measurableEmbedding).mpr
      ((hint1 j).mul_prod (hint1 k))).congr (ae_of_all _ fun v ↦ by
        dsimp only [Function.comp_def, f]
        rw [show (e v).1 = v 0 from rfl, show (e v).2 = v 1 from rfl, hnorm v, neg_add,
          Real.exp_add]; ring)
  have hf_int : Integrable (f 0 0) := (hint2 0 0).congr (ae_of_all _ fun v ↦ by simp)
  have hvf_int : Integrable (fun v ↦ f 0 0 v • v) :=
    (((hint2 1 0).smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
      ((hint2 0 1).smul_const (EuclideanSpace.single 1 (1 : ℝ)))).congr
      (ae_of_all _ fun v ↦ by ext i; fin_cases i <;> simp <;> ring)
  have hv2f_int : ∀ i j : Fin 2, Integrable (fun v ↦ f 0 0 v * (v i * v j)) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      [exact (hint2 2 0).congr (ae_of_all _ fun v ↦ by simp only [Fin.zero_eta]; ring);
       exact (hint2 1 1).congr (ae_of_all _ fun v ↦ by simp; ring);
       exact (hint2 1 1).congr (ae_of_all _ fun v ↦ by simp; ring);
       exact (hint2 0 2).congr (ae_of_all _ fun v ↦ by simp only [Fin.mk_one]; ring)]
  have hv3f_int : Integrable (fun v ↦ (‖v‖ ^ 2 * f 0 0 v) • v) :=
    ((((hint2 3 0).add (hint2 1 2)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
      (((hint2 2 1).add (hint2 0 3)).smul_const (EuclideanSpace.single 1 (1 : ℝ)))).congr
      (ae_of_all _ fun v ↦ by ext i; fin_cases i <;> simp [hnorm v] <;> ring)
  have hDfv_eq (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
      Df_v v (EuclideanSpace.single i 1) = -2 * (v i * f 0 0 v) := by
    simp [Df_v, f, PiLp.inner_apply, PiLp.single_apply]; ring
  have hDfv1 : ∀ i : Fin 2, Integrable (fun v ↦ Df_v v (EuclideanSpace.single i 1)) := by
    intro i; fin_cases i
    · exact ((hint2 1 0).const_mul (-2)).congr
        (ae_of_all _ fun v ↦ by dsimp only; rw [hDfv_eq]; simp)
    · exact ((hint2 0 1).const_mul (-2)).congr
        (ae_of_all _ fun v ↦ by dsimp only; rw [hDfv_eq]; simp)
  have hDfv3 : ∀ i : Fin 2,
      Integrable (fun v ↦ ‖v‖ ^ 2 * Df_v v (EuclideanSpace.single i 1)) := by
    intro i; fin_cases i
    · exact (((hint2 3 0).add (hint2 1 2)).const_mul (-2)).congr
        (ae_of_all _ fun v ↦ by dsimp only; rw [hDfv_eq]; simp [hnorm v]; ring)
    · exact (((hint2 2 1).add (hint2 0 3)).const_mul (-2)).congr
        (ae_of_all _ fun v ↦ by dsimp only; rw [hDfv_eq]; simp [hnorm v]; ring)
  let hm : ∀ (α : Type) [TopologicalSpace α] (x : α),
      ∀ᶠ _ : α in 𝓝 x, AEStronglyMeasurable (fun v ↦ f 0 0 v) volume := fun _ _ _ ↦
    Filter.Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable
  have hz : ∀ v, (0 : ℝ) + 0 + Df_v v (E 0 0) = 0 := fun v ↦ by rw [show E = 0 from rfl]; simp
  exact ⟨fun _ _ _ ↦ Real.exp_pos _,
    cont_mass_balance (B_t := 0) (B_x := 0) Filter.univ_mem Filter.univ_mem
      (fun t _ _ ↦ hasDerivAt_const t _) (fun x _ _ ↦ hasFDerivAt_const _ x) hf_v
      hz (hm ℝ 0) (hm _ 0) hf_int hvf_int hDfv1
      (integrable_zero _ _ _) (fun _ _ _ ↦ by simp) (by simp) (fun _ _ _ ↦ by simp),
    cont_momentum_balance (B_t := 0) (B_x := 0) Filter.univ_mem Filter.univ_mem
      (fun t _ _ ↦ hasDerivAt_const t _) (fun x _ _ ↦ hasFDerivAt_const _ x) hf_v
      hz (hm ℝ 0) (hm _ 0) hf_int hvf_int hv2f_int
      (fun i j ↦ ((hv2f_int i j).const_mul (-2)).congr
        (ae_of_all _ fun v ↦ by dsimp only; rw [hDfv_eq]; ring))
      (by simp) (fun _ _ _ ↦ by simp) (by simp) (fun _ _ _ ↦ by simp),
    cont_energy_balance (B_t := 0) (B_x := 0) Filter.univ_mem Filter.univ_mem
      (fun t _ _ ↦ hasDerivAt_const t _) (fun x _ _ ↦ hasFDerivAt_const _ x) hf_v
      (differentiableAt_const _) hz (hm ℝ 0) (hm _ 0) hvf_int
      (((hint2 2 0).add (hint2 0 2)).congr
        (ae_of_all _ fun v ↦ by simp only [Pi.add_apply, hnorm v]; ring))
      hv3f_int hDfv3 (by simp) (fun _ _ _ ↦ by simp) (by simp) (fun _ _ _ ↦ by simp)⟩

end BalanceLawsMultiD

end Papers.arxiv_2201_10397
