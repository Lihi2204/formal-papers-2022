module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v3),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_13184.MM1QueueFullModel
public import PaperLib.Probability.Queueing.MM1Waiting
public import Mathlib.Probability.Distributions.Gamma
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# M/M/1 Queue Non-Vacuity Witnesses, Closed-Form Checks, and Canonical Queue Bridge

Provides closed-form $N = 2$ verification, unconditional joint-hypothesis non-vacuity witnesses,
and the canonical `ProbabilityTheory.IsMM1Queue` bridge for Section 3.3 of Cheng Jie and
Michael C. Fu, *Using Importance Sampling in Estimating Weak Derivative* (`arXiv:2209.13184v3`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology

namespace Papers.arxiv_2209_13184

section TwoCustomerCheck

private lemma fcfsSystemTime_two (x a : Fin 2 → ℝ) :
    fcfsSystemTime x a = max 0 (x 0 - a 0) + x 1 := by
  have h := fcfsSystemTime_succ_succ (N := 0) x a
  rwa [fcfsSystemTime_one] at h

private lemma exponentialPDFReal_eq_mul_kernel (r y : ℝ) :
    exponentialPDFReal r y = r * expMomentKernel r 0 y := by
  by_cases hy : 0 ≤ y <;> simp [exponentialPDFReal, gammaPDFReal, expMomentKernel_apply, hy]

private lemma integrable_and_integral_expPDFReal {r : ℝ} (hr : 0 < r) :
    Integrable (exponentialPDFReal r) volume ∧ ∫ y : ℝ, exponentialPDFReal r y = 1 := by
  have heq : exponentialPDFReal r = fun y ↦ r * expMomentKernel r 0 y :=
    funext (exponentialPDFReal_eq_mul_kernel r)
  refine ⟨heq ▸ (integrable_expMomentKernel hr 0).const_mul r, ?_⟩
  rw [heq, integral_const_mul, integral_expMomentKernel hr 0]
  simp [hr.ne']

private lemma integrable_and_integral_id_mul_expPDFReal {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : ℝ ↦ y * exponentialPDFReal r y) volume ∧
      ∫ y : ℝ, y * exponentialPDFReal r y = r⁻¹ := by
  have heq : (fun y : ℝ ↦ y * exponentialPDFReal r y) = fun y ↦ r * expMomentKernel r 1 y := by
    ext y
    by_cases hy : 0 ≤ y <;> simp [exponentialPDFReal, gammaPDFReal, expMomentKernel_apply, hy]
    ring
  refine ⟨heq ▸ (integrable_expMomentKernel hr 1).const_mul r, ?_⟩
  rw [heq, integral_const_mul, integral_expMomentKernel hr 1]
  simp only [Nat.factorial_one, Nat.cast_one]
  rw [pow_two]; field_simp [hr.ne']

private lemma integrable_and_integral_max_sub_mul_exp {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    Integrable (fun u : ℝ ↦ max 0 (u - c) * exponentialPDFReal t⁻¹ u) volume ∧
      (∫ u : ℝ, max 0 (u - c) * exponentialPDFReal t⁻¹ u) =
        t * Real.exp (-(t⁻¹ * c)) := by
  have hr : 0 < t⁻¹ := inv_pos.mpr ht
  let g : ℝ → ℝ := fun u ↦ max 0 (u - c) * exponentialPDFReal t⁻¹ u
  have hg_meas : Measurable g :=
    (measurable_const.max (measurable_id.sub_const c)).mul (measurable_exponentialPDFReal t⁻¹)
  have hg_shift : (fun v : ℝ ↦ g (v + c)) =
      fun v ↦ Real.exp (-(t⁻¹ * c)) * (v * exponentialPDFReal t⁻¹ v) := by
    ext v; dsimp only [g]; rw [add_sub_cancel_right]
    by_cases hv : 0 ≤ v
    · have hvc : 0 ≤ v + c := add_nonneg hv hc
      simp only [max_eq_right hv, exponentialPDFReal, gammaPDFReal, hv, hvc, ite_true,
        sub_self, Real.rpow_zero, Real.rpow_one, Real.Gamma_one, div_one, mul_one]
      rw [show -(t⁻¹ * (v + c)) = -(t⁻¹ * c) + -(t⁻¹ * v) by ring, Real.exp_add]; ring
    · have hv' : v ≤ 0 := (not_le.mp hv).le
      simp only [max_eq_left hv', zero_mul, exponentialPDFReal, gammaPDFReal, hv, ite_false,
        mul_zero]
  obtain ⟨h1_int, h1_val⟩ := integrable_and_integral_id_mul_expPDFReal hr
  have hint_g : Integrable g volume :=
    ((measurePreserving_add_right (volume : Measure ℝ) c).integrable_comp
      hg_meas.aestronglyMeasurable).mp
      (by rw [show g ∘ (fun v ↦ v + c) = fun v ↦ g (v + c) from rfl, hg_shift]
          exact h1_int.const_mul _)
  refine ⟨hint_g, ?_⟩
  rw [← integral_add_right_eq_self g c]
  change ∫ v : ℝ, g (v + c) = _
  rw [hg_shift, integral_const_mul, h1_val, inv_inv]; ring

private lemma integrable_fin2_mul {u v : ℝ → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    Integrable (fun x : Fin 2 → ℝ ↦ u (x 0) * v (x 1)) volume :=
  ((measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))).integrable_comp_emb
    (MeasurableEquiv.piFinTwo _).measurableEmbedding
    (g := fun p : ℝ × ℝ ↦ u p.1 * v p.2)).mpr (hu.mul_prod hv)

private lemma integral_fin2_mul (u v : ℝ → ℝ) :
    ∫ x : Fin 2 → ℝ, u (x 0) * v (x 1) = (∫ a : ℝ, u a) * ∫ b : ℝ, v b := by
  rw [← integral_prod_mul u v]
  exact (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))).integral_comp'
    (fun p : ℝ × ℝ ↦ u p.1 * v p.2)

private lemma integral_fcfsSystemTime_fin2_inner {t : ℝ} (ht : 0 < t)
    {a : Fin 2 → ℝ} (ha : 0 ≤ a 0) :
    (∫ x : Fin 2 → ℝ, fcfsSystemTime x a *
        prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) =
      t + t * Real.exp (-(t⁻¹ * a 0)) := by
  have hr : 0 < t⁻¹ := inv_pos.mpr ht
  obtain ⟨hmax_int, hmax_val⟩ := integrable_and_integral_max_sub_mul_exp ht ha
  obtain ⟨h0_int, h0_val⟩ := integrable_and_integral_expPDFReal hr
  obtain ⟨h1_int, h1_val⟩ := integrable_and_integral_id_mul_expPDFReal hr
  have hfun : (fun x : Fin 2 → ℝ ↦
      fcfsSystemTime x a * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) =
      fun x : Fin 2 → ℝ ↦
        (max 0 (x 0 - a 0) * exponentialPDFReal t⁻¹ (x 0)) * exponentialPDFReal t⁻¹ (x 1) +
        exponentialPDFReal t⁻¹ (x 0) * (x 1 * exponentialPDFReal t⁻¹ (x 1)) := by
    ext x; rw [fcfsSystemTime_two, prodDensity_apply, Fin.prod_univ_two]; ring
  rw [hfun, integral_add (integrable_fin2_mul hmax_int h0_int) (integrable_fin2_mul h0_int h1_int),
    integral_fin2_mul (fun u ↦ max 0 (u - a 0) * exponentialPDFReal t⁻¹ u)
      (exponentialPDFReal t⁻¹),
    integral_fin2_mul (exponentialPDFReal t⁻¹) (fun v ↦ v * exponentialPDFReal t⁻¹ v),
    hmax_val, h0_val, h1_val, inv_inv]; ring

private lemma integral_fcfsSystemTime_fin2_exp {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    let μA : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ expMeasure η⁻¹)
    (∫ a : Fin 2 → ℝ,
      (∫ x : Fin 2 → ℝ, fcfsSystemTime x a *
        prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) ∂μA) =
      t + t ^ 2 / (t + η) := by
  intro μA
  have hrη : 0 < η⁻¹ := inv_pos.mpr hη
  have hprob : IsProbabilityMeasure (expMeasure η⁻¹) := isProbabilityMeasure_expMeasure hrη
  have hae : (fun a : Fin 2 → ℝ ↦
      ∫ x : Fin 2 → ℝ, fcfsSystemTime x a *
        prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) =ᵐ[μA]
      fun a : Fin 2 → ℝ ↦ t + t * Real.exp (-(t⁻¹ * a 0)) := by
    filter_upwards [ae_pi_expMeasure_nonneg 2 hη] with a ha
    exact integral_fcfsSystemTime_fin2_inner ht (ha 0)
  rw [integral_congr_ae hae]
  have hmp : MeasurePreserving (Function.eval (0 : Fin 2)) μA (expMeasure η⁻¹) :=
    measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure η⁻¹) 0
  have hmeas_g : AEStronglyMeasurable (fun y : ℝ ↦ t + t * Real.exp (-(t⁻¹ * y)))
      (expMeasure η⁻¹) :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).aestronglyMeasurable
  have heq_eval : (∫ a : Fin 2 → ℝ, (t + t * Real.exp (-(t⁻¹ * a 0))) ∂μA) =
      ∫ y : ℝ, (t + t * Real.exp (-(t⁻¹ * y))) ∂(expMeasure η⁻¹) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hmeas_g)]
  have hlt : -t⁻¹ < η⁻¹ := by have : 0 < t⁻¹ := inv_pos.mpr ht; linarith
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-(t⁻¹ * y))) (expMeasure η⁻¹) := by
    simpa [neg_mul] using (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hrη).mpr hlt
  rw [heq_eval, integral_add (integrable_const t) (hint_exp.const_mul t), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    show (∫ y : ℝ, Real.exp (-(t⁻¹ * y)) ∂(expMeasure η⁻¹)) = η⁻¹ / (η⁻¹ - (-t⁻¹)) from by
      simpa [mgf, neg_mul] using TauCeti.Probability.mgf_id_expMeasure hrη hlt]
  have hsum_ne : t + η ≠ 0 := (add_pos ht hη).ne'
  field_simp [ht.ne', hη.ne', hsum_ne]; ring

/-- Non-vacuous closed-form verification for $N = 2$ customers in a genuine M/M/1 queue:
with i.i.d. $\mathrm{Exp}(\theta)$ service times ($\theta > 0$) and i.i.d. $\mathrm{Exp}(\eta)$
interarrival times ($\eta > 0$), $\mathbb{E}[T_2(\mathbf{X}, \mathbf{A})] =
\theta + \frac{\theta^2}{\theta + \eta}$ and the single-run ISWD estimator has expectation
$1 + \frac{\theta(\theta + 2\eta)}{(\theta + \eta)^2} = \frac{d}{d\theta}\mathbb{E}[T_2]$. -/
theorem mm1_two_customer_exp_check {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    let μA : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ expMeasure η⁻¹)
    (∫ a : Fin 2 → ℝ,
      (∫ x : Fin 2 → ℝ, fcfsSystemTime x a *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) ∂μA) =
      θ + θ ^ 2 / (θ + η) ∧
    (∫ a : Fin 2 → ℝ,
      (∫ x : Fin 2 → ℝ, mm1ExpIswdEstimator θ x a *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) ∂μA) =
      1 + θ * (θ + 2 * η) / (θ + η) ^ 2 := by
  intro μA
  refine ⟨integral_fcfsSystemTime_fin2_exp hθ hη, ?_⟩
  have hderiv := hasDerivAt_mm1_exp_interarrival (N := 2) hθ hη
  dsimp only at hderiv
  have hev : (fun t ↦ ∫ a : Fin 2 → ℝ,
      (∫ x : Fin 2 → ℝ, fcfsSystemTime x a *
        prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) ∂μA) =ᶠ[𝓝 θ]
      fun t ↦ t + t ^ 2 / (t + η) := by
    filter_upwards [Metric.ball_mem_nhds θ (half_pos hθ)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact integral_fcfsSystemTime_fin2_exp (by linarith) hη
  have hsum_ne : θ + η ≠ 0 := (add_pos hθ hη).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
  have hden : HasDerivAt (fun t : ℝ ↦ t + η) 1 θ := (hasDerivAt_id θ).add_const η
  have hquot := ((hasDerivAt_id θ).add (hnum.div hden hsum_ne)).congr_of_eventuallyEq hev
  rw [hderiv.unique hquot]
  field_simp [hsum_ne]; ring

end TwoCustomerCheck

section FullSpaceMM1Witness

private lemma pi_expMeasure_eq_withDensity (N : ℕ) {r : ℝ} (hr : 0 < r) :
    Measure.pi (fun _ : Fin N ↦ expMeasure r) =
      volume.withDensity (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal r y) x)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hexp : expMeasure r =
      volume.withDensity (fun y ↦ ENNReal.ofReal (exponentialPDFReal r y)) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]; rfl
  rw [show (Measure.pi fun _ : Fin N ↦ expMeasure r) =
      Measure.pi fun _ : Fin N ↦
        volume.withDensity (fun y ↦ ENNReal.ofReal (exponentialPDFReal r y)) by simp_rw [hexp],
    TauCeti.pi_withDensity (fun _ : Fin N ↦ (volume : Measure ℝ))
      fun _ ↦ (measurable_exponentialPDFReal r).ennreal_ofReal]
  congr 1; ext x; simp only [prodDensity_apply]
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ exponentialPDFReal_nonneg hr (x j)).symm

private lemma map_pi_update_measure {N : ℕ} (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (μᵢ : Measure ℝ) [IsProbabilityMeasure μᵢ] (i : Fin N) :
    ((Measure.pi (fun _ : Fin N ↦ μ₀)).prod μᵢ).map
      (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2) =
      Measure.pi (Function.update (fun _ : Fin N ↦ μ₀) i μᵢ) := by
  let P₀ := Measure.pi (fun _ : Fin N ↦ μ₀)
  have hpi_inst : ∀ j : Fin N,
      IsProbabilityMeasure (Function.update (fun _ : Fin N ↦ μ₀) i μᵢ j) := fun j ↦ by
    by_cases hj : j = i <;> simp [hj, ‹IsProbabilityMeasure μ₀›, ‹IsProbabilityMeasure μᵢ›]
  have hupd_meas : Measurable (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using measurable_snd
      · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, by simpa using h i⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  have hs_upd : ∀ j, MeasurableSet (Function.update s i Set.univ j) := fun j ↦ by
    by_cases hj : j = i <;> simp [hj, hs j]
  rw [Measure.map_apply hupd_meas (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi _ (Function.update s i Set.univ)]
  have hprod_upd : ∏ j : Fin N, μ₀ (Function.update s i Set.univ j) =
      ∏ j ∈ univ.erase i, μ₀ (s j) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hprod_upd, ← Finset.mul_prod_erase univ
    (fun j ↦ Function.update (fun _ ↦ μ₀) i μᵢ j (s j)) (mem_univ i),
    Function.update_self, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

private lemma map_prod_pi_update_withDensity_prod {N : ℕ} {β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ]
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (ν : Measure β) [IsProbabilityMeasure ν]
    (μᵢ : Measure ℝ) [IsProbabilityMeasure μᵢ] (μA : Measure γ) [IsProbabilityMeasure μA]
    (g : β → ℝ) (hg_meas : Measurable g) (h : β → γ) (hh_meas : Measurable h)
    (f₀ gᵢ : ℝ → ℝ) (hf₀_nn : ∀ y, 0 ≤ f₀ y) (hgᵢ_nn : ∀ y, 0 ≤ gᵢ y)
    (hf₀_m : Measurable f₀) (hgᵢ_m : Measurable gᵢ)
    (hμ₀ : μ₀ = volume.withDensity (fun y ↦ ENNReal.ofReal (f₀ y)))
    (hμᵢ : μᵢ = volume.withDensity (fun y ↦ ENNReal.ofReal (gᵢ y)))
    (hν : ν.map (fun b ↦ (g b, h b)) = μᵢ.prod μA) (i : Fin N) :
    ((Measure.pi (fun _ : Fin N ↦ μ₀)).prod ν).map
      (fun ω : (Fin N → ℝ) × β ↦ (Function.update ω.1 i (g ω.2), h ω.2)) =
      (volume.withDensity (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (prodDensity (Function.update (fun _ ↦ f₀) i gᵢ) x))).prod μA := by
  let P₀ := Measure.pi (fun _ : Fin N ↦ μ₀)
  have hupd_meas : Measurable (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using measurable_snd
      · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  have hstep1 : Measurable (fun ω : (Fin N → ℝ) × β ↦ (ω.1, (g ω.2, h ω.2))) :=
    measurable_fst.prodMk ((hg_meas.prodMk hh_meas).comp measurable_snd)
  have h1 : (P₀.prod ν).map (fun ω : (Fin N → ℝ) × β ↦ (ω.1, (g ω.2, h ω.2))) =
      P₀.prod (μᵢ.prod μA) :=
    ((MeasurePreserving.id P₀).prod
      (⟨hg_meas.prodMk hh_meas, hν⟩ :
        MeasurePreserving (fun b ↦ (g b, h b)) ν (μᵢ.prod μA))).map_eq
  have h2 : (P₀.prod ν).map (fun ω : (Fin N → ℝ) × β ↦ ((ω.1, g ω.2), h ω.2)) =
      (P₀.prod μᵢ).prod μA := by
    rw [show (fun ω : (Fin N → ℝ) × β ↦ ((ω.1, g ω.2), h ω.2)) =
        MeasurableEquiv.prodAssoc.symm ∘ (fun ω ↦ (ω.1, (g ω.2, h ω.2))) from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hstep1, h1,
      (measurePreserving_prodAssoc P₀ μᵢ μA).symm.map_eq]
  have hfun_meas : Measurable (fun q : ((Fin N → ℝ) × ℝ) × γ ↦
      (Function.update q.1.1 i q.1.2, q.2)) :=
    (hupd_meas.comp measurable_fst).prodMk measurable_snd
  have hstep2 : Measurable (fun ω : (Fin N → ℝ) × β ↦ ((ω.1, g ω.2), h ω.2)) :=
    (measurable_fst.prodMk (hg_meas.comp measurable_snd)).prodMk (hh_meas.comp measurable_snd)
  have hmap_final : (P₀.prod ν).map
      (fun ω : (Fin N → ℝ) × β ↦ (Function.update ω.1 i (g ω.2), h ω.2)) =
      ((P₀.prod μᵢ).map (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2)).prod μA := by
    rw [show (fun ω : (Fin N → ℝ) × β ↦ (Function.update ω.1 i (g ω.2), h ω.2)) =
        (fun q : ((Fin N → ℝ) × ℝ) × γ ↦ (Function.update q.1.1 i q.1.2, q.2)) ∘
          (fun ω ↦ ((ω.1, g ω.2), h ω.2)) from rfl,
      ← Measure.map_map hfun_meas hstep2, h2]
    exact ((⟨hupd_meas, rfl⟩ : MeasurePreserving
      (fun p : (Fin N → ℝ) × ℝ ↦ Function.update p.1 i p.2) (P₀.prod μᵢ) _).prod
      (MeasurePreserving.id μA)).map_eq
  rw [hmap_final, map_pi_update_measure μ₀ μᵢ i]
  congr 1
  have hpi : Measure.pi (Function.update (fun _ : Fin N ↦ μ₀) i μᵢ) =
      Measure.pi (fun j ↦ volume.withDensity (fun y ↦ ENNReal.ofReal
        (Function.update (fun _ ↦ f₀) i gᵢ j y))) := by
    congr 1; funext j; by_cases hj : j = i <;> simp [hj, hμ₀, hμᵢ]
  have _ : ∀ j : Fin N, SigmaFinite (volume.withDensity (fun y ↦ ENNReal.ofReal
      (Function.update (fun _ ↦ f₀) i gᵢ j y))) := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [← hμᵢ] using (inferInstance : SigmaFinite μᵢ)
    · simpa [hj, ← hμ₀] using (inferInstance : SigmaFinite μ₀)
  rw [hpi, TauCeti.pi_withDensity (fun _ : Fin N ↦ (volume : Measure ℝ)) fun j ↦ ?_]
  · congr 1; ext x; simp only [prodDensity_apply]
    refine (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ ?_).symm
    by_cases hj : j = i <;> simp [hj, hf₀_nn, hgᵢ_nn]
  · by_cases hj : j = i <;> simp [hj, hf₀_m.ennreal_ofReal, hgᵢ_m.ennreal_ofReal]

/-- **Unconditional Non-Degenerate Full-Space Witness for M/M/1 Classical WD and ISWD**:
on $\Omega = (\mathbb{R}^2)^4$ with $P = \mathrm{Exp}(1)^{\otimes 2} \otimes
\mathrm{Erlang}(2, 1)^{\otimes 2} \otimes \mathrm{Exp}(1)^{\otimes 2} \otimes
\mathrm{Exp}(2)^{\otimes 2}$ ($\theta = 1$, $\eta = 2$), the random-interarrival
WD-to-ISWD equivalence (`mm1_exp_interarrival_wd_eq_iswd`), classical WD unbiasedness
(`hasDerivAt_mm1_exp_interarrival_wd`), and ISWD unbiasedness (`hasDerivAt_mm1_exp_interarrival`)
hold jointly and evaluate to $1 + \frac{1(1 + 4)}{(1 + 2)^2} = \frac{14}{9}$. -/
theorem mm1_wd_iswd_nonvacuity_witness :
    let Ω := (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)
    let P : Measure Ω :=
      (Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)).prod
        ((Measure.pi (fun _ : Fin 2 ↦ gammaMeasure 2 1)).prod
          ((Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)).prod
            (Measure.pi (fun _ : Fin 2 ↦ expMeasure (2 : ℝ)⁻¹))))
    let X : Fin 2 → Ω → ℝ := fun j ω ↦ ω.1 j
    let XPos : Fin 2 → Ω → ℝ := fun i ω ↦ ω.2.1 i
    let XNeg : Fin 2 → Ω → ℝ := fun i ω ↦ ω.2.2.1 i
    let A : Fin 2 → Ω → ℝ := fun j ω ↦ ω.2.2.2 j
    let θ : ℝ := 1
    let η : ℝ := 2
    (∫ ω, mm1WdEstimator (expWeakCoeff θ) (fun j ↦ X j ω) (fun j ↦ XPos j ω)
        (fun j ↦ XNeg j ω) (fun j ↦ A j ω) ∂P =
      ∫ ω, mm1ExpIswdEstimator θ (fun j ↦ X j ω) (fun j ↦ A j ω) ∂P) ∧
    HasDerivAt
      (fun t ↦ ∫ a : Fin 2 → ℝ,
        (∫ x : Fin 2 → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x)
        ∂(Measure.pi (fun _ : Fin 2 ↦ expMeasure η⁻¹)))
      (∫ ω, mm1WdEstimator (expWeakCoeff θ) (fun j ↦ X j ω) (fun j ↦ XPos j ω)
        (fun j ↦ XNeg j ω) (fun j ↦ A j ω) ∂P)
      θ ∧
    HasDerivAt
      (fun t ↦ ∫ a : Fin 2 → ℝ,
        (∫ x : Fin 2 → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x)
        ∂(Measure.pi (fun _ : Fin 2 ↦ expMeasure η⁻¹)))
      (∫ a : Fin 2 → ℝ,
        (∫ x : Fin 2 → ℝ, mm1ExpIswdEstimator θ x a *
          prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x)
        ∂(Measure.pi (fun _ : Fin 2 ↦ expMeasure η⁻¹)))
      θ ∧
    (∫ ω, mm1ExpIswdEstimator θ (fun j ↦ X j ω) (fun j ↦ A j ω) ∂P = 14 / 9) := by
  intro Ω P X XPos XNeg A θ η
  have hθ : (0 : ℝ) < θ := zero_lt_one
  have hη : (0 : ℝ) < η := by norm_num
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure (gammaMeasure (2 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have _ : IsProbabilityMeasure (expMeasure (2 : ℝ)⁻¹) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hX_meas : ∀ j, AEMeasurable (X j) P :=
    fun j ↦ ((measurable_pi_apply j).comp measurable_fst).aemeasurable
  have hXPos_meas : ∀ i, AEMeasurable (XPos i) P :=
    fun i ↦ ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).aemeasurable
  have hXNeg_meas : ∀ i, AEMeasurable (XNeg i) P :=
    fun i ↦ ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).aemeasurable
  have hA_meas : ∀ j, AEMeasurable (A j) P :=
    fun j ↦ ((measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).aemeasurable
  have hμX_dens : expMeasure (1 : ℝ) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (exponentialPDFReal θ⁻¹ y)) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]; congr 1; ext y; simp [θ, exponentialPDF]
  have hμPos_dens : gammaMeasure (2 : ℝ) 1 =
      volume.withDensity (fun y ↦ ENNReal.ofReal (expPosDensity θ y)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    congr 1; ext y; simp [θ, expPosDensity_apply]
  have hμNeg_dens : expMeasure (1 : ℝ) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (expNegDensity θ y)) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]
    congr 1; ext y; simp [θ, expNegDensity_apply, exponentialPDF]
  let μX₀ := Measure.pi (fun _ : Fin 2 ↦ expMeasure (1 : ℝ))
  let μPos₀ := Measure.pi (fun _ : Fin 2 ↦ gammaMeasure (2 : ℝ) 1)
  let μNeg₀ := Measure.pi (fun _ : Fin 2 ↦ expMeasure (1 : ℝ))
  let μA₀ := Measure.pi (fun _ : Fin 2 ↦ expMeasure (2 : ℝ)⁻¹)
  have hXA_law : P.map (fun ω ↦ (fun j ↦ X j ω, fun j ↦ A j ω)) =
      (volume.withDensity (fun x : Fin 2 → ℝ ↦
        ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x))).prod
        (Measure.pi (fun _ : Fin 2 ↦ expMeasure η⁻¹)) := by
    have hmap : P.map (fun ω ↦ (ω.1, ω.2.2.2)) = μX₀.prod μA₀ :=
      ((MeasurePreserving.id μX₀).prod
        (measurePreserving_snd.comp measurePreserving_snd :
          MeasurePreserving (fun b : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ b.2.2)
            (μPos₀.prod (μNeg₀.prod μA₀)) μA₀)).map_eq
    change P.map (fun ω ↦ (ω.1, ω.2.2.2)) = _ at hmap ⊢
    rw [hmap, show μX₀ = volume.withDensity (fun x : Fin 2 → ℝ ↦
      ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x)) from by
      simpa [μX₀, θ] using pi_expMeasure_eq_withDensity 2 hθ]
  have hXPosA_law : ∀ i : Fin 2,
      P.map (fun ω ↦ (Function.update (fun j ↦ X j ω) i (XPos i ω), fun j ↦ A j ω)) =
        (volume.withDensity (fun x : Fin 2 → ℝ ↦
          ENNReal.ofReal (prodDensity (Function.update
            (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expPosDensity θ)) x))).prod
          (Measure.pi (fun _ : Fin 2 ↦ expMeasure η⁻¹)) := fun i ↦
    map_prod_pi_update_withDensity_prod (expMeasure 1) (μPos₀.prod (μNeg₀.prod μA₀))
      (gammaMeasure 2 1) μA₀ (fun b ↦ b.1 i) ((measurable_pi_apply i).comp measurable_fst)
      (fun b ↦ b.2.2) (measurable_snd.comp measurable_snd)
      (exponentialPDFReal θ⁻¹) (expPosDensity θ)
      (fun y ↦ exponentialPDFReal_nonneg (inv_pos.mpr hθ) y)
      (fun y ↦ by
        rw [expPosDensity_apply]
        exact gammaPDFReal_nonneg (by norm_num) (inv_pos.mpr hθ) y)
      (measurable_exponentialPDFReal θ⁻¹)
      (by rw [expPosDensity_def]; exact measurable_gammaPDFReal 2 θ⁻¹) hμX_dens hμPos_dens
      (((measurePreserving_eval (fun _ : Fin 2 ↦ gammaMeasure (2 : ℝ) 1) i).prod
        (measurePreserving_snd : MeasurePreserving Prod.snd (μNeg₀.prod μA₀) μA₀)).map_eq) i
  have hXNegA_law : ∀ i : Fin 2,
      P.map (fun ω ↦ (Function.update (fun j ↦ X j ω) i (XNeg i ω), fun j ↦ A j ω)) =
        (volume.withDensity (fun x : Fin 2 → ℝ ↦
          ENNReal.ofReal (prodDensity (Function.update
            (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i (expNegDensity θ)) x))).prod
          (Measure.pi (fun _ : Fin 2 ↦ expMeasure η⁻¹)) := fun i ↦
    map_prod_pi_update_withDensity_prod (expMeasure 1) (μPos₀.prod (μNeg₀.prod μA₀))
      (expMeasure 1) μA₀ (fun b ↦ b.2.1 i)
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
      (fun b ↦ b.2.2) (measurable_snd.comp measurable_snd)
      (exponentialPDFReal θ⁻¹) (expNegDensity θ)
      (fun y ↦ exponentialPDFReal_nonneg (inv_pos.mpr hθ) y)
      (fun y ↦ by rw [expNegDensity_apply]; exact exponentialPDFReal_nonneg (inv_pos.mpr hθ) y)
      (measurable_exponentialPDFReal θ⁻¹)
      (by rw [expNegDensity_def]; exact measurable_exponentialPDFReal θ⁻¹) hμX_dens hμNeg_dens
      ((((measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure 1) i).prod
        (MeasurePreserving.id μA₀)).comp (measurePreserving_snd :
          MeasurePreserving Prod.snd (μPos₀.prod (μNeg₀.prod μA₀)) (μNeg₀.prod μA₀))).map_eq) i
  refine ⟨mm1_exp_interarrival_wd_eq_iswd hθ hη hX_meas hXPos_meas hXNeg_meas hA_meas
      hXA_law hXPosA_law hXNegA_law,
    hasDerivAt_mm1_exp_interarrival_wd hθ hη hX_meas hXPos_meas hXNeg_meas hA_meas
      hXA_law hXPosA_law hXNegA_law,
    hasDerivAt_mm1_exp_interarrival (N := 2) hθ hη, ?_⟩
  rw [integral_mm1ExpIswd_prod_eq hθ hη hX_meas hA_meas hXA_law,
    (mm1_two_customer_exp_check hθ hη).2]
  norm_num [θ, η]

end FullSpaceMM1Witness

section CanonicalQueueBridge

private lemma integral_fcfsSystemTime_prod_eq {N : ℕ} {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X A : Fin N → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hA_meas : ∀ j, AEMeasurable (A j) P)
    (hXA_law : P.map (fun ω ↦ (fun j ↦ X j ω, fun j ↦ A j ω)) =
      (volume.withDensity (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x))).prod
        (Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹))) :
    ∫ ω, fcfsSystemTime (fun j ↦ X j ω) (fun j ↦ A j ω) ∂P =
      ∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x)
        ∂(Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have _ : IsProbabilityMeasure (expMeasure η⁻¹) := isProbabilityMeasure_expMeasure (inv_pos.mpr hη)
  let μA : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ expMeasure η⁻¹)
  let f₀ : Fin N → ℝ → ℝ := fun _ y ↦ exponentialPDFReal θ⁻¹ y
  let μX : Measure (Fin N → ℝ) :=
    volume.withDensity (fun x : Fin N → ℝ ↦ ENNReal.ofReal (prodDensity f₀ x))
  have hprod_meas : Measurable (prodDensity f₀) :=
    Finset.measurable_prod univ fun j _ ↦
      (measurable_exponentialPDFReal θ⁻¹).comp (measurable_pi_apply j)
  have hprod_nn : ∀ x : Fin N → ℝ, 0 ≤ prodDensity f₀ x :=
    fun x ↦ prod_nonneg fun j _ ↦ exponentialPDFReal_nonneg hr (x j)
  have hT_meas := measurable_fcfsSystemTime N
  have hp0_of_neg : ∀ x : Fin N → ℝ, ¬ (∀ j : Fin N, 0 ≤ x j) → prodDensity f₀ x = 0 := by
    intro x hx; push Not at hx; obtain ⟨j₀, hj₀⟩ := hx
    exact prod_eq_zero (mem_univ j₀)
      (by simp [f₀, exponentialPDFReal, gammaPDFReal, not_le.mpr hj₀])
  have hnn : ∀ a x : Fin N → ℝ, 0 ≤ fcfsSystemTime x a * prodDensity f₀ x := fun a x ↦ by
    by_cases hx : ∀ j : Fin N, 0 ≤ x j
    · exact mul_nonneg (fcfsSystemTime_nonneg hx) (hprod_nn x)
    · rw [hp0_of_neg x hx, mul_zero]
  have hwd_eq : ∀ g : (Fin N → ℝ) → ℝ,
      ∫ x : Fin N → ℝ, g x ∂μX = ∫ x : Fin N → ℝ, g x * prodDensity f₀ x := fun g ↦ by
    dsimp only [μX]; simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul hprod_meas.real_toNNReal]
    congr 1 with x; rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hprod_nn x), mul_comm]
  let dom : (Fin N → ℝ) → ℝ := fun x ↦
    ∑ k : Fin N, (θ⁻¹) ^ N * ∏ j : Fin N, expMomentKernel θ⁻¹ (if j = k then 1 else 0) (x j)
  have hint_dom : Integrable dom volume := by
    rw [show dom = ∑ k : Fin N, fun x : Fin N → ℝ ↦
        (θ⁻¹) ^ N * ∏ j : Fin N, expMomentKernel θ⁻¹ (if j = k then 1 else 0) (x j) by
      ext x; simp [dom]]
    exact Finset.sum_induction _ (fun g : (Fin N → ℝ) → ℝ ↦ Integrable g volume)
      (fun _ _ ha hb ↦ ha.add hb) (integrable_zero _ _ _)
      fun k _ ↦ (integrable_prod_expMomentKernel hr _).const_mul _
  have hG_int_x : ∀ᵐ a ∂μA,
      Integrable (fun x : Fin N → ℝ ↦ fcfsSystemTime x a * prodDensity f₀ x) volume := by
    filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
    refine hint_dom.mono' ((measurable_fcfsSystemTime_left N a).mul hprod_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hnn a x)]
    by_cases hx : ∀ j : Fin N, 0 ≤ x j
    · rw [show prodDensity f₀ x = (θ⁻¹) ^ N * ∏ j : Fin N, expMomentKernel θ⁻¹ 0 (x j) by
        simp only [prodDensity_apply, f₀, exponentialPDFReal_eq_mul_kernel,
          prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]]
      calc fcfsSystemTime x a * ((θ⁻¹) ^ N * ∏ j : Fin N, expMomentKernel θ⁻¹ 0 (x j)) ≤
            (∑ k : Fin N, x k) * ((θ⁻¹) ^ N * ∏ j : Fin N, expMomentKernel θ⁻¹ 0 (x j)) :=
          mul_le_mul (fcfsSystemTime_le_sum hx ha) le_rfl
            (mul_nonneg (pow_nonneg hr.le _) (prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _))
            (sum_nonneg fun _ _ ↦ hx _)
        _ = ∑ k : Fin N, (θ⁻¹) ^ N * (x k * ∏ j : Fin N, expMomentKernel θ⁻¹ 0 (x j)) := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
        _ = dom x := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [mul_prod_expMomentKernel_eq θ⁻¹ (fun _ ↦ 0) k (hx k)]; simp
    · rw [hp0_of_neg x hx, mul_zero]
      exact sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr.le _)
        (prod_nonneg fun _ _ ↦ expMomentKernel_nonneg _ _ _)
  have hG_int_a : Integrable
      (fun a : Fin N → ℝ ↦ ∫ x : Fin N → ℝ, ‖fcfsSystemTime x a‖ ∂μX) μA := by
    refine (integrable_const ((N : ℝ) * θ)).mono'
      (hT_meas.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable ?_
    filter_upwards [ae_pi_expMeasure_nonneg N hη] with a ha
    rw [hwd_eq (fun x ↦ ‖fcfsSystemTime x a‖),
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        rw [← Real.norm_of_nonneg (hprod_nn x), ← norm_mul, Real.norm_of_nonneg (hnn a x)]),
      Real.norm_of_nonneg (integral_nonneg fun x ↦ hnn a x)]
    exact (le_abs_self _).trans (norm_integral_fcfsSystemTime_exp_le hθ ha)
  have hG_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ fcfsSystemTime p.1 p.2)
      (μX.prod μA) := by
    rw [integrable_prod_iff' hT_meas.aestronglyMeasurable]
    refine ⟨?_, hG_int_a⟩
    filter_upwards [hG_int_x] with a ha
    rw [integrable_withDensity_iff hprod_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact ha.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hprod_nn x)])
  have hZ_meas : AEMeasurable (fun ω ↦ (fun j ↦ X j ω, fun j ↦ A j ω)) P :=
    (aemeasurable_pi_iff.mpr hX_meas).prodMk (aemeasurable_pi_iff.mpr hA_meas)
  rw [← integral_map hZ_meas hT_meas.aestronglyMeasurable, hXA_law, integral_prod_symm _ hG_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ hwd_eq _)

/-- **Canonical M/M/1 Queue Bridge**: for any `ProbabilityTheory.IsMM1Queue lam mu S A P` on a
probability space `(Ω, P)` and any horizon `N : ℕ`, the finite-horizon system time
`fcfsSystemTime` and single-run exponential ISWD estimator `mm1ExpIswdEstimator mu⁻¹` match
their i.i.d. product-density expectations under service rate `mu` and arrival rate `lam`, and
differentiating the parametric expected system time with respect to the mean service time
`θ = mu⁻¹` equals `∫ ω, mm1ExpIswdEstimator mu⁻¹ ... ∂P`. -/
theorem hasDerivAt_mm1_of_isMM1Queue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam mu : ℝ} {S A : ℕ → Ω → ℝ}
    (hQ : IsMM1Queue lam mu S A P) (N : ℕ) :
    (∫ ω, fcfsSystemTime (fun i : Fin N ↦ S i.1 ω) (fun i : Fin N ↦ A i.1 ω) ∂P =
      ∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal mu y) x)
        ∂(Measure.pi (fun _ : Fin N ↦ expMeasure lam))) ∧
    (∫ ω, mm1ExpIswdEstimator mu⁻¹ (fun i : Fin N ↦ S i.1 ω) (fun i : Fin N ↦ A i.1 ω) ∂P =
      ∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, mm1ExpIswdEstimator mu⁻¹ x a *
          prodDensity (fun _ y ↦ exponentialPDFReal mu y) x)
        ∂(Measure.pi (fun _ : Fin N ↦ expMeasure lam))) ∧
    HasDerivAt
      (fun t ↦ ∫ a : Fin N → ℝ,
        (∫ x : Fin N → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x)
        ∂(Measure.pi (fun _ : Fin N ↦ expMeasure lam)))
      (∫ ω, mm1ExpIswdEstimator mu⁻¹ (fun i : Fin N ↦ S i.1 ω) (fun i : Fin N ↦ A i.1 ω) ∂P)
      mu⁻¹ := by
  have hθ : 0 < mu⁻¹ := inv_pos.mpr hQ.mu_pos
  have hη : 0 < lam⁻¹ := inv_pos.mpr hQ.lam_pos
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hQ.mu_pos
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hQ.lam_pos
  let X : Fin N → Ω → ℝ := fun i ω ↦ S i.1 ω
  let AFin : Fin N → Ω → ℝ := fun i ω ↦ A i.1 ω
  let Y : Ω → Fin N → ℝ × ℝ := fun ω i ↦ (X i ω, AFin i ω)
  have hY_meas : ∀ i : Fin N, Measurable (fun ω ↦ Y ω i) :=
    fun i ↦ (hQ.measurable_service i.1).prodMk (hQ.measurable_arrival i.1)
  have hY_law : P.map Y = Measure.pi (fun _ : Fin N ↦ (expMeasure mu).prod (expMeasure lam)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable).mp
      (hQ.iIndepFun_pair.precomp Fin.val_injective)]
    congr 1; funext i; exact (hQ.hasLaw_pair i.1).map_eq
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
  have hZA_law : P.map (fun ω ↦ (fun i ↦ X i ω, fun i ↦ AFin i ω)) =
      (volume.withDensity (fun x : Fin N → ℝ ↦
        ENNReal.ofReal (prodDensity (fun _ y ↦ exponentialPDFReal (mu⁻¹)⁻¹ y) x))).prod
        (Measure.pi (fun _ : Fin N ↦ expMeasure (lam⁻¹)⁻¹)) := by
    rw [show (fun ω ↦ (fun i ↦ X i ω, fun i ↦ AFin i ω)) = e ∘ Y from rfl,
      ← Measure.map_map e.measurable (measurable_pi_iff.mpr hY_meas), hY_law,
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)
        (fun _ ↦ expMeasure mu) (fun _ ↦ expMeasure lam)).map_eq,
      inv_inv, inv_inv, pi_expMeasure_eq_withDensity N hQ.mu_pos]
  have hT := integral_fcfsSystemTime_prod_eq hθ hη
    (fun i ↦ (hQ.measurable_service i.1).aemeasurable)
    (fun i ↦ (hQ.measurable_arrival i.1).aemeasurable) hZA_law
  have hISWD := integral_mm1ExpIswd_prod_eq hθ hη
    (fun i ↦ (hQ.measurable_service i.1).aemeasurable)
    (fun i ↦ (hQ.measurable_arrival i.1).aemeasurable) hZA_law
  have hderiv := hasDerivAt_mm1_exp_interarrival (N := N) hθ hη
  dsimp only at hderiv
  rw [inv_inv, inv_inv] at hT hISWD hderiv
  exact ⟨hT, hISWD, hderiv.congr_deriv hISWD.symm⟩

/-- **Unconditional Witness on the Canonical Stationary M/M/1 Path Space**: instantiates
`hasDerivAt_mm1_of_isMM1Queue` on `ProbabilityTheory.mm1StationaryPathMeasure (1 / 2) 1` for
`N = 2` customers (`lam = 1 / 2`, `mu = 1`, i.e., `θ = 1`, `η = 2`), evaluating
$\mathbb{E}[T_2] = 4 / 3$ and $\mathbb{E}[\mathrm{ISWD}_2] = 14 / 9$. -/
theorem mm1_stationaryPathMeasure_iswd_witness :
    let P := ProbabilityTheory.mm1StationaryPathMeasure (1 / 2) 1
    let S : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := fun n p ↦ (p.2 n).1
    let A : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := fun n p ↦ (p.2 n).2
    HasDerivAt
      (fun t ↦ ∫ a : Fin 2 → ℝ,
        (∫ x : Fin 2 → ℝ, fcfsSystemTime x a *
          prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x)
        ∂(Measure.pi (fun _ : Fin 2 ↦ expMeasure (1 / 2))))
      (∫ ω, mm1ExpIswdEstimator 1 (fun i : Fin 2 ↦ S i.1 ω) (fun i : Fin 2 ↦ A i.1 ω) ∂P)
      1 ∧
    (∫ ω, fcfsSystemTime (fun i : Fin 2 ↦ S i.1 ω) (fun i : Fin 2 ↦ A i.1 ω) ∂P = 4 / 3) ∧
    (∫ ω, mm1ExpIswdEstimator 1 (fun i : Fin 2 ↦ S i.1 ω) (fun i : Fin 2 ↦ A i.1 ω) ∂P =
      14 / 9) := by
  intro P S A
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  have _ := isProbabilityMeasure_mm1StationaryPathMeasure hlam hmu
  obtain ⟨hT, hISWD, hderiv⟩ :=
    hasDerivAt_mm1_of_isMM1Queue (isMM1Queue_mm1StationaryPathMeasure hlam hmu) 2
  obtain ⟨hT_val, hISWD_val⟩ :=
    mm1_two_customer_exp_check (θ := 1) (η := 2) zero_lt_one (by norm_num)
  rw [inv_one] at hISWD hderiv hT_val hISWD_val
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hT_val hISWD_val
  refine ⟨hderiv, by rw [hT, hT_val]; norm_num, by rw [hISWD, hISWD_val]; norm_num⟩

end CanonicalQueueBridge

end Papers.arxiv_2209_13184
