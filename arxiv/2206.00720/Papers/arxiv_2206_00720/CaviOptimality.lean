module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Fasano, Giovanni Rebaudo, Niccolò
   Anceschi, "Bayesian Inference for the Multinomial Probit Model under Gaussian Prior
   Distribution", arXiv:2206.00720 (v1), https://arxiv.org/abs/2206.00720. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00720.ApproxMoments

/-!
# Section 3 (Part 4): Joint-KL Mean-Field Optimality & Unconditional CAVI Monotone Descent

This module formalizes the exact joint-KL coordinate optimality, Section 3 mean-field stationarity
equation (`main.tex:346–352, 399–405`), and unconditional monotone Kullback–Leibler descent of
Algorithm 2 (`main.tex:359–388`) of Fasano, Rebaudo, and Anceschi (`arXiv:2206.00720v1`):
1. **Factorized density & measure bridge**: `factorizedUnitPDFReal`,
   `factorizedUnitMeasure_eq_withDensity`, and `klDiv_withDensity_eq_ofReal_densityKLReal`.
2. **Exact Section 3 mean-field stationarity equation** (`main.tex:348–352, 399–404`):
   `meanField_logPosterior_expectation_eq`.
3. **Exact joint-KL coordinate decomposition & global coordinate optimality** (`main.tex:346–352,
   400–405`): `integrable_mul_log_truncatedNormalPDFReal_nonnegOrthant`,
   `factorized_densityKL_coord_update_gap`, `factorized_densityKL_coord_update_le`,
   `klDiv_pfmbJointMeasure_eq_marginal`, and `pfmb_klDiv_coord_update_le`.
4. **Unconditional monotone KL descent of Algorithm 2 (CAVI)** (`main.tex:359–388`):
   `caviLocFactorMeasure`, `caviLocZMeasure`, `caviLocJointMeasure`, `caviLocMeanVec`,
   `caviLocCoordUpdate`, `caviLocSweep`, `caviLocMeanVec_coordUpdate`, `caviLocMeanVec_sweep`,
   `caviLocCoordUpdate_klDiv_le`, and `caviLocSweep_klDiv_le`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_00720

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability InformationTheory
open scoped Matrix Kronecker ENNReal RealInnerProductSpace

variable {n m p : ℕ}

/-! ### 1. Factorized Density & Measure Bridge -/

/-- The stacked factorized density $q(\bar{\mathbf{z}}) = \prod_{j=1}^n q_j(\bar{\mathbf{z}}_j)$
on $\mathbb{R}^{n(L-1)}$ (`main.tex:336, 386`). -/
noncomputable def factorizedUnitPDFReal
    (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ :=
  ∏ j : Fin n, qUnit j (unitVec z j)

theorem factorizedUnitPDFReal_def (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ) :
    factorizedUnitPDFReal qUnit = fun z ↦ ∏ j : Fin n, qUnit j (unitVec z j) := by rfl

@[simp] theorem factorizedUnitPDFReal_apply (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    factorizedUnitPDFReal qUnit z = ∏ j : Fin n, qUnit j (unitVec z j) := by rfl

private theorem forall_update_of {α : Type*} {P : α → Prop} {f : Fin n → α} {i : Fin n} {a : α}
    (hf : ∀ j, P (f j)) (ha : P a) (j : Fin n) : P (Function.update f i a j) := by
  by_cases hji : j = i
  · subst hji; simpa using ha
  · simpa [hji] using hf j

private theorem forall_update_pdf {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ} {i : Fin n}
    {a : EuclideanSpace ℝ (Fin m) → ℝ} (P : (EuclideanSpace ℝ (Fin m) → ℝ) → Prop)
    (hf : ∀ j, P (f j)) (ha : P a) (j : Fin n) : P (Function.update f i a j) :=
  forall_update_of hf ha j

private theorem integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra h; rw [integral_undef h] at hf; norm_num at hf

private theorem integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    exact ((hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
        funext fun x ↦ Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_aux t ht),
      ih ht, Finset.sum_insert ha]

private theorem isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_one : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_one)
      (Filter.Eventually.of_forall hf_nn), hf_one, ENNReal.ofReal_one]

private theorem integrable_withDensity_ofReal_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) ↔
      Integrable (fun x ↦ f x * g x) μ := by
  rw [integrable_withDensity_iff hf_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hf_nn x), mul_comm])

private theorem integral_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x)) = ∫ x, f x * g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul])

private theorem withDensity_ofReal_apply_eq_ofReal_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_one : ∫ x, f x ∂μ = 1) {s : Set α} (hs : MeasurableSet s) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) s = ENNReal.ofReal (∫ x, s.indicator f x ∂μ) := by
  have : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    isProbabilityMeasure_withDensity_ofReal hf_nn hf_one
  have hreal : (μ.withDensity fun x ↦ ENNReal.ofReal (f x)).real s = ∫ x, s.indicator f x ∂μ := by
    rw [← integral_indicator_one hs, integral_withDensity_ofReal_eq hf_meas hf_nn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx])
  rw [← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ s)]

private theorem measurable_unitVec (j : Fin n) :
    Measurable (fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ unitVec z j) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦ unitVec z j) =
      fun z ↦ stackedBlockMeasurableEquiv n m z j := by
    ext z r; rw [unitVec_apply, stackedBlockMeasurableEquiv_apply]
  rw [heq]; exact (measurable_pi_apply j).comp (stackedBlockMeasurableEquiv n m).measurable

/-- Measurability of a factorized unit density `factorizedUnitPDFReal`. -/
theorem measurable_factorizedUnitPDFReal (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (hq_meas : ∀ j, Measurable (qUnit j)) :
    Measurable (factorizedUnitPDFReal qUnit) := by
  rw [factorizedUnitPDFReal_def]
  exact Finset.measurable_prod Finset.univ fun j _ ↦ (hq_meas j).comp (measurable_unitVec j)

/-- Non-negativity of a factorized unit density `factorizedUnitPDFReal`. -/
theorem factorizedUnitPDFReal_nonneg (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (hq_nn : ∀ j x, 0 ≤ qUnit j x) (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    0 ≤ factorizedUnitPDFReal qUnit z := by
  rw [factorizedUnitPDFReal_apply]
  exact Finset.prod_nonneg fun j _ ↦ hq_nn j (unitVec z j)

private theorem factorizedUnitPDFReal_eq_zero_of_notMem
    {qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hq_supp : ∀ j x, x ∉ nonnegOrthant (Fin m) → qUnit j x = 0)
    {z : EuclideanSpace ℝ (Fin m × Fin n)} (hz : z ∉ nonnegOrthant (Fin m × Fin n)) :
    factorizedUnitPDFReal qUnit z = 0 := by
  rw [mem_nonnegOrthant_iff] at hz; push Not at hz; obtain ⟨⟨r, j⟩, hj⟩ := hz
  rw [factorizedUnitPDFReal_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ j) (hq_supp j (unitVec z j) ?_)
  rw [mem_nonnegOrthant_iff]; push Not; exact ⟨r, by simpa [unitVec_apply] using hj⟩

/-- Normalization of `factorizedUnitPDFReal` when each unit density integrates to $1$. -/
theorem integral_factorizedUnitPDFReal_eq_one (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (hq_one : ∀ j, ∫ x, qUnit j x = 1) :
    ∫ z, factorizedUnitPDFReal qUnit z = 1 := by
  let e := stackedBlockMeasurableEquiv n m
  have hpoint : ∀ z, factorizedUnitPDFReal qUnit z = ∏ j : Fin n, qUnit j (e z j) := fun z ↦ by
    rw [factorizedUnitPDFReal_apply]
    refine Finset.prod_congr rfl fun j _ ↦ congrArg (qUnit j) ?_
    ext r; rw [unitVec_apply, stackedBlockMeasurableEquiv_apply]
  simp_rw [hpoint]
  rw [(measurePreserving_stackedBlockMeasurableEquiv n m).integral_comp e.measurableEmbedding
    (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin n, qUnit j (w j)),
    MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp [hq_one]

/-- **Factorized density–measure bridge**: the product measure `factorizedUnitMeasure` induced by
unit-level probability densities equals `volume.withDensity` of `factorizedUnitPDFReal`. -/
theorem factorizedUnitMeasure_eq_withDensity
    (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (hq_meas : ∀ j, Measurable (qUnit j))
    (hq_nn : ∀ j x, 0 ≤ qUnit j x)
    (hq_one : ∀ j, ∫ x, qUnit j x = 1) :
    factorizedUnitMeasure (fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (qUnit j x)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (factorizedUnitPDFReal qUnit z) := by
  let e := stackedBlockMeasurableEquiv n m
  let qMeas := fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (qUnit j x)
  have hprob : ∀ j, IsProbabilityMeasure (qMeas j) :=
    fun j ↦ isProbabilityMeasure_withDensity_ofReal (hq_nn j) (hq_one j)
  have hpi : Measure.pi qMeas =
      (volume.withDensity fun z ↦ ENNReal.ofReal (factorizedUnitPDFReal qUnit z)).map e := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hrect : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [Measure.map_apply e.measurable hrect,
      withDensity_ofReal_apply_eq_ofReal_integral
        (measurable_factorizedUnitPDFReal qUnit hq_meas)
        (factorizedUnitPDFReal_nonneg qUnit hq_nn)
        (integral_factorizedUnitPDFReal_eq_one qUnit hq_one) (e.measurable hrect)]
    let g : Fin n → EuclideanSpace ℝ (Fin m) → ℝ := fun j ↦ (s j).indicator (qUnit j)
    have hpoint : ∀ z, (e ⁻¹' Set.univ.pi s).indicator (factorizedUnitPDFReal qUnit) z =
        ∏ j : Fin n, g j (e z j) := fun z ↦ by
      by_cases hz : z ∈ e ⁻¹' Set.univ.pi s
      · rw [Set.indicator_of_mem hz, factorizedUnitPDFReal_apply]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [g]; rw [Set.indicator_of_mem (hz j (Set.mem_univ j))]
        congr 1; ext r; rw [unitVec_apply, stackedBlockMeasurableEquiv_apply]
      · rw [Set.indicator_of_notMem hz]
        have ⟨j₀, hj₀⟩ : ∃ j : Fin n, e z j ∉ s j := by
          by_contra hall; push Not at hall; exact hz fun j _ ↦ hall j
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
    simp_rw [hpoint]
    rw [(measurePreserving_stackedBlockMeasurableEquiv n m).integral_comp e.measurableEmbedding
      (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ ∏ j : Fin n, g j (w j)),
      MeasureTheory.integral_fintype_prod_volume_eq_prod,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ integral_nonneg fun x ↦
        Set.indicator_nonneg (fun x' _ ↦ hq_nn j x') x)]
    exact Finset.prod_congr rfl fun j _ ↦
      (withDensity_ofReal_apply_eq_ofReal_integral (hq_meas j) (hq_nn j) (hq_one j) (hs j)).symm
  rw [factorizedUnitMeasure_def, hpi, Measure.map_map e.symm.measurable e.measurable]
  have hid : (e.symm ∘ e : EuclideanSpace ℝ (Fin m × Fin n) → _) = id := funext e.symm_apply_apply
  rw [hid, Measure.map_id]

/-- **KL divergence bridge between `InformationTheory.klDiv` and `densityKLReal`**: for probability
densities $q, p$ with $q \ll p$ and integrable log-likelihood ratio $q \log(q / p)$, the
measure-theoretic `klDiv` equals `ENNReal.ofReal (densityKLReal volume q p)`. -/
theorem klDiv_withDensity_eq_ofReal_densityKLReal {α : Type*} [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] (q p : α → ℝ)
    (hq_meas : Measurable q) (hp_meas : Measurable p)
    (hq_nn : ∀ x, 0 ≤ q x) (hp_nn : ∀ x, 0 ≤ p x)
    (habs : ∀ x, q x ≠ 0 → p x ≠ 0)
    (hq_one : ∫ x, q x = 1) (hp_one : ∫ x, p x = 1)
    (hkl_int : Integrable (fun x ↦ q x * Real.log (q x / p x)) volume) :
    klDiv (volume.withDensity fun x ↦ ENNReal.ofReal (q x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      ENNReal.ofReal (densityKLReal volume q p) := by
  let νq : Measure α := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  let νp : Measure α := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have : IsProbabilityMeasure νq := isProbabilityMeasure_withDensity_ofReal hq_nn hq_one
  have : IsProbabilityMeasure νp := isProbabilityMeasure_withDensity_ofReal hp_nn hp_one
  let r : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (q x / p x)
  have hr_meas : Measurable r := (hq_meas.div hp_meas).ennreal_ofReal
  have hνq_eq : νq = νp.withDensity r := by
    dsimp only [νq, νp]
    rw [← withDensity_mul volume hp_meas.ennreal_ofReal hr_meas]
    congr 1; ext x; dsimp only [Pi.mul_apply, r]
    by_cases hqx : q x = 0
    · simp [hqx]
    · have hpx : 0 < p x := lt_of_le_of_ne (hp_nn x) (Ne.symm (habs x hqx))
      rw [← ENNReal.ofReal_mul (hp_nn x), mul_div_cancel₀ _ hpx.ne']
  have hac : νq ≪ νp := by rw [hνq_eq]; exact withDensity_absolutelyContinuous νp r
  have hrn_q : νq.rnDeriv νp =ᵐ[νq] r :=
    hac.ae_eq (by rw [hνq_eq]; exact Measure.rnDeriv_withDensity νp hr_meas)
  have hllr_ae : llr νq νp =ᵐ[νq] fun x ↦ Real.log (q x / p x) := by
    filter_upwards [hrn_q] with x hx
    rw [llr_def]; dsimp only; rw [hx]
    exact congrArg Real.log (ENNReal.toReal_ofReal (div_nonneg (hq_nn x) (hp_nn x)))
  have hllr_int : Integrable (llr νq νp) νq :=
    ((integrable_withDensity_ofReal_iff hq_meas hq_nn).mpr hkl_int).congr hllr_ae.symm
  rw [klDiv_of_ac_of_integrable hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr_ae, integral_withDensity_ofReal_eq hq_meas hq_nn, densityKLReal_def]

/-! ### 2. Exact Section 3 Mean-Field Stationarity Equation -/

private theorem integrable_bilinear_of_memLp_two {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {u v : α → EuclideanSpace ℝ ι} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (A : Matrix ι ι ℝ) : Integrable (fun x ↦ (u x).ofLp ⬝ᵥ (A *ᵥ (v x).ofLp)) μ := by
  have hexpand : (fun x ↦ (u x).ofLp ⬝ᵥ (A *ᵥ (v x).ofLp)) =
      fun x ↦ ∑ r : ι, ∑ s : ι, A r s * (u x r * v x s) := by
    ext x; change ∑ r : ι, u x r * ∑ s : ι, A r s * v x s = _
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hexpand]
  exact integrable_finset_sum_aux Finset.univ fun r _ ↦
    integrable_finset_sum_aux Finset.univ fun s _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hu).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' hv)).const_mul (A r s)

private theorem log_truncatedNormalPDFReal_nonnegOrthant_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef)
    {z : EuclideanSpace ℝ κ} (hz : z ∈ nonnegOrthant κ) :
    Real.log (truncatedNormalPDFReal μ W (nonnegOrthant κ) z) =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
          W.det ^ (-(1 : ℝ) / 2) /
          ∫ x in nonnegOrthant κ, multivariateGaussianPDFReal μ W x) -
        (1 / 2 : ℝ) * ((z - μ).ofLp ⬝ᵥ (W⁻¹ *ᵥ (z - μ).ofLp)) := by
  have hZ := setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos μ hW
  set c := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) /
    ∫ x in nonnegOrthant κ, multivariateGaussianPDFReal μ W x
  have hc : 0 < c := by have hdet := hW.det_pos; positivity
  have hnum : multivariateGaussianPDFReal μ W z =
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪z - μ, W⁻¹.toEuclideanLin (z - μ)⟫ / 2) := by
    rw [multivariateGaussianPDFReal_def]
  have hinner : ⟪z - μ, W⁻¹.toEuclideanLin (z - μ)⟫ = (z - μ).ofLp ⬝ᵥ (W⁻¹ *ᵥ (z - μ).ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [truncatedNormalPDFReal_def, Set.indicator_of_mem hz, hnum, mul_div_right_comm, hinner]
  change Real.log (c * Real.exp (-((z - μ).ofLp ⬝ᵥ (W⁻¹ *ᵥ (z - μ).ofLp)) / 2)) = _
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

private theorem log_dualMarginalZPosteriorPDFReal_eq {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    {z : EuclideanSpace ℝ (Fin m × Fin n)} (hz : z ∈ nonnegOrthant (Fin m × Fin n)) :
    Real.log (dualMarginalZPosteriorPDFReal ν S X y z) =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin n) : ℝ) / 2) *
          (mnpMarginalCov ν S X y).det ^ (-(1 : ℝ) / 2) /
          ∫ x in nonnegOrthant (Fin m × Fin n),
            multivariateGaussianPDFReal 0 (mnpMarginalCov ν S X y) x) -
        (1 / 2 : ℝ) *
          (z.ofLp ⬝ᵥ (((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) *ᵥ z.ofLp)) := by
  rw [dualMarginalZPosteriorPDFReal_apply,
    log_truncatedNormalPDFReal_nonnegOrthant_eq 0 (mnpMarginalCov_posDef ν hS X y) hz,
    sub_zero, woodbury_mnpMarginalCov_inv hν hS X y]

/-- **Exact Section 3 Mean-Field Stationarity Equation (`main.tex:348–352, 399–404`)**:
for any $L^2$-integrable factorized probability measure $\bigotimes_{j=1}^n q_j$ whose off-$i$
factors are supported on $[0, \infty)^{L-1}$, there exists a constant $C \in \mathbb{R}$
independent of $\bar{\mathbf{z}}_i$ such that for all $\bar{\mathbf{z}}_i \in [0, \infty)^{L-1}$,
$$\mathbb{E}_{q_{-i}}[\log p(\bar{\mathbf{z}}_i, \bar{\mathbf{z}}_{-i} \mid \bar{\mathbf{y}})] =
\log q^*(\bar{\mathbf{z}}_i) + C,$$
where $q^*(\bar{\mathbf{z}}_i) = \mathrm{TN}_{L-1}(\boldsymbol{\Sigma}_i^*
\mathbf{H}_{[i, -i]} \mathbf{m}_{-i}, \boldsymbol{\Sigma}_i^*; [0, \infty)^{L-1})$ with
$\mathbf{m}_j = \mathbb{E}_{q_j}[\bar{\mathbf{z}}_j]$. -/
theorem meanField_logPosterior_expectation_eq {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (qUnit : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ j, IsProbabilityMeasure (qUnit j)]
    (hq_L2 : ∀ j, MemLp id 2 (qUnit j))
    (hq_supp : ∀ j ≠ i, ∀ᵐ x ∂(qUnit j), x ∈ nonnegOrthant (Fin m)) :
    ∃ C : ℝ, ∀ z_i ∈ nonnegOrthant (Fin m),
      ∫ w, Real.log (dualMarginalZPosteriorPDFReal ν S X y (insertUnitVec w i z_i))
          ∂(Measure.pi qUnit) =
        Real.log (caviOptimalFactorPDFReal ν S X y i (fun j ↦ ∫ x, x ∂(qUnit j)) z_i) + C := by
  set M := mnpMarginalCov ν S X y
  set mVec : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ ∫ x, x ∂(qUnit j)
  set c₀ := (2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin n) : ℝ) / 2) *
    M.det ^ (-(1 : ℝ) / 2) /
    ∫ x in nonnegOrthant (Fin m × Fin n), multivariateGaussianPDFReal 0 M x
  set Z_i := ∫ u in nonnegOrthant (Fin m), caviBlockKernel ν S X y i mVec u
  have hZ_i : 0 < Z_i := setIntegral_nonnegOrthant_caviBlockKernel_pos hν hS X y i mVec
  set restQuad : (Fin n → EuclideanSpace ℝ (Fin m)) → ℝ := fun w ↦
    -(1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      (w j).ofLp ⬝ᵥ
        (unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) j k *ᵥ (w k).ofLp)
  have heval_L2 (j : Fin n) :
      MemLp (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦ w j) 2 (Measure.pi qUnit) :=
    (hq_L2 j).comp_measurePreserving (measurePreserving_eval qUnit j)
  have hrest_int : Integrable restQuad (Measure.pi qUnit) :=
    Integrable.const_mul (integrable_finset_sum_aux _ fun j _ ↦
      integrable_finset_sum_aux _ fun k _ ↦
        integrable_bilinear_of_memLp_two (heval_L2 j) (heval_L2 k) _) _
  have hq_int : ∀ j, Integrable id (qUnit j) := fun j ↦ (hq_L2 j).integrable one_le_two
  refine ⟨Real.log c₀ + (∫ w, restQuad w ∂(Measure.pi qUnit)) + Real.log Z_i, fun z_i hz_i ↦ ?_⟩
  have hae_supp : ∀ᵐ w ∂(Measure.pi qUnit), ∀ j ≠ i, w j ∈ nonnegOrthant (Fin m) := by
    rw [ae_all_iff]; intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hji).elim
    · filter_upwards [(measurePreserving_eval qUnit j).quasiMeasurePreserving.ae (hq_supp j hji)]
        with w hw _; exact hw
  have hae_log : ∀ᵐ w ∂(Measure.pi qUnit),
      Real.log (dualMarginalZPosteriorPDFReal ν S X y (insertUnitVec w i z_i)) =
        (Real.log c₀ + restQuad w) + Real.log (caviBlockKernel ν S X y i w z_i) := by
    filter_upwards [hae_supp] with w hw
    have hmem : insertUnitVec w i z_i ∈ nonnegOrthant (Fin m × Fin n) := by
      rw [mem_nonnegOrthant_iff]; intro ⟨r, j⟩; rw [← unitVec_apply]
      by_cases hji : j = i
      · subst hji; rw [unitVec_insertUnitVec_self]; exact (mem_nonnegOrthant_iff z_i).mp hz_i r
      · rw [unitVec_insertUnitVec_ne w hji]; exact (mem_nonnegOrthant_iff (w j)).mp (hw j hji) r
    rw [log_dualMarginalZPosteriorPDFReal_eq hν hS X y hmem]
    have hdecomp := quadForm_sub_woodburyHMatrix_decomp hν hS X y (insertUnitVec w i z_i) i
    have hcross_eq : caviCrossPredictor ν S X y i (unitVec (insertUnitVec w i z_i)) =
        caviCrossPredictor ν S X y i w := by
      rw [caviCrossPredictor_def, caviCrossPredictor_def]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [unitVec_insertUnitVec_ne w (Finset.mem_erase.mp hj).1 z_i]
    have hrest_eq : ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          (unitVec (insertUnitVec w i z_i) j).ofLp ⬝ᵥ
            (unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) j k *ᵥ
              (unitVec (insertUnitVec w i z_i) k).ofLp) =
        ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          (w j).ofLp ⬝ᵥ
            (unitBlock ((stackedCovMatrix S y)⁻¹ - woodburyHMatrix ν S X y) j k *ᵥ (w k).ofLp) :=
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by
        rw [unitVec_insertUnitVec_ne w (Finset.mem_erase.mp hj).1 z_i,
          unitVec_insertUnitVec_ne w (Finset.mem_erase.mp hk).1 z_i]
    rw [unitVec_insertUnitVec_self, hcross_eq, hrest_eq] at hdecomp
    rw [caviBlockKernel_def, Real.log_exp]; dsimp only [restQuad, c₀, M]; linarith [hdecomp]
  have hker_int : Integrable (fun w ↦ Real.log (caviBlockKernel ν S X y i w z_i))
      (Measure.pi qUnit) := by
    simp_rw [caviBlockKernel_def, Real.log_exp]
    refine (integrable_const _).add ?_
    rw [show (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
          z_i.ofLp ⬝ᵥ (caviCrossPredictor ν S X y i w).ofLp) =
        fun w ↦ ∑ j ∈ Finset.univ.erase i,
          z_i.ofLp ⬝ᵥ (unitBlock (woodburyHMatrix ν S X y) i j *ᵥ (w j).ofLp) from
      funext fun w ↦ by
        rw [caviCrossPredictor_def, WithLp.ofLp_toLp]
        exact dotProduct_sum z_i.ofLp (Finset.univ.erase i) _]
    exact integrable_finset_sum_aux _ fun j _ ↦
      integrable_bilinear_of_memLp_two (memLp_const z_i) (heval_L2 j) _
  have hcr_int : Integrable (fun w ↦ Real.log c₀ + restQuad w) (Measure.pi qUnit) :=
    (integrable_const (Real.log c₀)).add hrest_int
  rw [integral_congr_ae hae_log, integral_add hcr_int hker_int,
    integral_add (integrable_const _) hrest_int, integral_const, probReal_univ, one_smul,
    meanField_logKernel_expectation_eq ν S X y i qUnit hq_int z_i]
  have hopt_eq : caviOptimalFactorPDFReal ν S X y i mVec z_i =
      caviBlockKernel ν S X y i mVec z_i / Z_i := by
    rw [← caviBlock_normalized_kernel_eq_caviOptimalFactorPDFReal hν hS X y i mVec z_i,
      Set.indicator_of_mem hz_i]
  have hker_pos : 0 < caviBlockKernel ν S X y i mVec z_i := by
    rw [caviBlockKernel_def]; exact Real.exp_pos _
  rw [hopt_eq, Real.log_div hker_pos.ne' hZ_i.ne']; ring

/-! ### 3. Exact Joint-KL Coordinate Decomposition & Global Coordinate Optimality -/

private theorem measurable_truncatedNormalPDFReal_nonnegOrthant {κ : Type*} [Fintype κ]
    [DecidableEq κ] (μ : EuclideanSpace ℝ κ) (W : Matrix κ κ ℝ) :
    Measurable (truncatedNormalPDFReal μ W (nonnegOrthant κ)) := by
  have hfun : truncatedNormalPDFReal μ W (nonnegOrthant κ) =
      (nonnegOrthant κ).indicator (fun x ↦ multivariateGaussianPDFReal μ W x /
        ∫ y in nonnegOrthant κ, multivariateGaussianPDFReal μ W y) :=
    funext fun z ↦ truncatedNormalPDFReal_def μ W (nonnegOrthant κ) z
  rw [hfun]
  exact ((measurable_multivariateGaussianPDFReal μ W).div_const _).indicator
    measurableSet_nonnegOrthant

private theorem truncatedNormalPDFReal_nonnegOrthant_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef) (z : EuclideanSpace ℝ κ) :
    0 ≤ truncatedNormalPDFReal μ W (nonnegOrthant κ) z := by
  rw [truncatedNormalPDFReal_def]
  exact Set.indicator_nonneg (fun x _ ↦ div_nonneg (multivariateGaussianPDFReal_nonneg μ W x)
    (setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos μ hW).le) z

private theorem truncatedNormalPDFReal_nonnegOrthant_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef)
    {z : EuclideanSpace ℝ κ} (hz : z ∈ nonnegOrthant κ) :
    0 < truncatedNormalPDFReal μ W (nonnegOrthant κ) z := by
  rw [truncatedNormalPDFReal_def, Set.indicator_of_mem hz]
  exact div_pos (multivariateGaussianPDFReal_pos hW.det_pos μ z)
    (setIntegral_nonnegOrthant_multivariateGaussianPDFReal_pos μ hW)

private theorem truncatedNormalPDFReal_nonnegOrthant_eq_zero_of_notMem {κ : Type*} [Fintype κ]
    [DecidableEq κ] (μ : EuclideanSpace ℝ κ) (W : Matrix κ κ ℝ)
    {z : EuclideanSpace ℝ κ} (hz : z ∉ nonnegOrthant κ) :
    truncatedNormalPDFReal μ W (nonnegOrthant κ) z = 0 := by
  rw [truncatedNormalPDFReal_def, Set.indicator_of_notMem hz]

private theorem ae_mem_nonnegOrthant_of_supp {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → ℝ} (hf_supp : ∀ x, x ∉ nonnegOrthant κ → f x = 0) :
    ∀ᵐ x ∂(volume.withDensity fun y ↦ ENNReal.ofReal (f y)), x ∈ nonnegOrthant κ := by
  rw [ae_iff]
  change (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) (nonnegOrthant κ)ᶜ = 0
  rw [withDensity_apply _ measurableSet_nonnegOrthant.compl,
    setLIntegral_congr_fun measurableSet_nonnegOrthant.compl fun x hx ↦ by
      rw [hf_supp x hx, ENNReal.ofReal_zero], lintegral_zero]

private theorem integrable_log_truncatedNormalPDFReal_of_memLp_two {κ : Type*} [Fintype κ]
    [DecidableEq κ] (μ : EuclideanSpace ℝ κ) {W : Matrix κ κ ℝ} (hW : W.PosDef)
    {νm : Measure (EuclideanSpace ℝ κ)} [IsFiniteMeasure νm] (hL2 : MemLp id 2 νm)
    (hae : ∀ᵐ z ∂νm, z ∈ nonnegOrthant κ) :
    Integrable (fun z ↦ Real.log (truncatedNormalPDFReal μ W (nonnegOrthant κ) z)) νm := by
  set c := Real.log ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) /
    ∫ x in nonnegOrthant κ, multivariateGaussianPDFReal μ W x)
  have hsub := hL2.sub (memLp_const μ)
  refine Integrable.congr ((integrable_const c).sub
    ((integrable_bilinear_of_memLp_two hsub hsub W⁻¹).const_mul (1 / 2 : ℝ))) ?_
  filter_upwards [hae] with z hz
  exact (log_truncatedNormalPDFReal_nonnegOrthant_eq μ hW hz).symm

/-- **Integrability of the differential entropy integrand of a truncated multivariate normal on
$[0, \infty)^{L-1}$**: for any positive-definite covariance $\mathbf{W}$ and location
$\boldsymbol{\mu}$, $z \mapsto f(z) \log f(z)$ is Lebesgue integrable. -/
theorem integrable_mul_log_truncatedNormalPDFReal_nonnegOrthant
    (μ : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) :
    Integrable (fun z ↦ truncatedNormalPDFReal μ W (nonnegOrthant (Fin m)) z *
      Real.log (truncatedNormalPDFReal μ W (nonnegOrthant (Fin m)) z)) volume := by
  have : IsProbabilityMeasure (truncatedNormalMeasure μ W (nonnegOrthant (Fin m))) :=
    isProbabilityMeasure_truncatedNormalMeasure_nonnegOrthant μ hW
  have hlog := integrable_log_truncatedNormalPDFReal_of_memLp_two μ hW
    (memLp_two_id_truncatedNormalMeasure_nonnegOrthant μ hW)
    (by rw [truncatedNormalMeasure_def]; exact ae_mem_nonnegOrthant_of_supp
          fun _ hx ↦ truncatedNormalPDFReal_nonnegOrthant_eq_zero_of_notMem μ W hx)
  rw [truncatedNormalMeasure_def] at hlog
  exact (integrable_withDensity_ofReal_iff (measurable_truncatedNormalPDFReal_nonnegOrthant μ W)
    (truncatedNormalPDFReal_nonnegOrthant_nonneg μ hW)).mp hlog

private theorem measurePreserving_insertUnitVec (i : Fin n)
    (r_i : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure r_i]
    (qMeas : Fin n → Measure (EuclideanSpace ℝ (Fin m)))
    [∀ j, IsProbabilityMeasure (qMeas j)] :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) ↦
        insertUnitVec p.2 i p.1)
      (r_i.prod (Measure.pi qMeas))
      (factorizedUnitMeasure (Function.update qMeas i r_i)) := by
  let e := stackedBlockMeasurableEquiv n m
  let Φ : EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) →
      (Fin n → EuclideanSpace ℝ (Fin m)) := fun p ↦ Function.update p.2 i p.1
  have hΦ_meas : Measurable Φ := by
    rw [measurable_pi_iff]; intro j
    by_cases hji : j = i
    · subst hji; simpa [Φ] using measurable_fst
    · rw [show (fun p ↦ Φ p j) = Function.eval j ∘ Prod.snd from funext fun p ↦ by simp [Φ, hji]]
      exact (measurable_pi_apply j).comp measurable_snd
  have : ∀ j, IsProbabilityMeasure (Function.update qMeas i r_i j) :=
    forall_update_of (fun j ↦ ‹∀ k, IsProbabilityMeasure (qMeas k)› j) ‹IsProbabilityMeasure r_i›
  have hmp_Φ : MeasurePreserving Φ (r_i.prod (Measure.pi qMeas))
      (Measure.pi (Function.update qMeas i r_i)) := by
    refine ⟨hΦ_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
    have hpre : Φ ⁻¹' Set.univ.pi s = (s i) ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
      ext ⟨x, w⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, Φ]
      exact ⟨fun h ↦ ⟨by simpa using h i, fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simpa [hji] using h j⟩,
        fun ⟨hxi, hw⟩ j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using hxi
          · simpa [hji] using hw j⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact congrArg (r_i (s i) * ·) (Finset.prod_congr rfl fun j hj ↦ by
      simp [(Finset.mem_erase.mp hj).1])
  have hmp_symm : MeasurePreserving e.symm (Measure.pi (Function.update qMeas i r_i))
      (factorizedUnitMeasure (Function.update qMeas i r_i)) :=
    ⟨e.symm.measurable, by rw [factorizedUnitMeasure_def]⟩
  exact (funext fun p ↦ (insertUnitVec_def p.2 i p.1).symm :
    (e.symm ∘ Φ) = fun p ↦ insertUnitVec p.2 i p.1) ▸ hmp_symm.comp hmp_Φ

private theorem caviOptimalFactor_props {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (mVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    let q := caviOptimalFactorPDFReal ν S X y i mVec
    Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∀ x, x ∉ nonnegOrthant (Fin m) → q x = 0) ∧
    (∫ x, q x = 1) ∧ MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ∧
    Integrable (fun x ↦ q x * Real.log (q x)) volume ∧ (∀ x ∈ nonnegOrthant (Fin m), 0 < q x) := by
  have hWi : (caviBlockCov ν S X y i).PosDef := caviBlockCov_posDef hν hS X y i
  have hfun : caviOptimalFactorPDFReal ν S X y i mVec =
      truncatedNormalPDFReal (caviBlockMean ν S X y i mVec) (caviBlockCov ν S X y i)
        (nonnegOrthant (Fin m)) := funext fun x ↦ caviOptimalFactorPDFReal_def ν S X y i mVec x
  refine ⟨hfun ▸ measurable_truncatedNormalPDFReal_nonnegOrthant _ _,
    fun x ↦ hfun ▸ truncatedNormalPDFReal_nonnegOrthant_nonneg _ hWi x,
    fun x hx ↦ hfun ▸ truncatedNormalPDFReal_nonnegOrthant_eq_zero_of_notMem _ _ hx,
    hfun ▸ integral_truncatedNormalPDFReal_nonnegOrthant_eq_one _ hWi,
    by
      have h := memLp_two_id_caviOptimalFactorMeasure hν hS X y i mVec
      rw [caviOptimalFactorMeasure_def, truncatedNormalMeasure_def] at h
      simpa only [← hfun] using h,
    hfun ▸ integrable_mul_log_truncatedNormalPDFReal_nonnegOrthant _ hWi,
    fun x hx ↦ hfun ▸ truncatedNormalPDFReal_nonnegOrthant_pos _ hWi hx⟩

/-- For any finite latent measure $q(\bar{\mathbf{z}})$, the joint PFM-B KL divergence against
`dualJointPosteriorMeasure` collapses to the marginal latent KL divergence against
`dualMarginalZPosteriorMeasure` (`main.tex:338–346`). -/
theorem klDiv_pfmbJointMeasure_eq_marginal {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (qz : Measure (EuclideanSpace ℝ (Fin m × Fin n))) [IsFiniteMeasure qz] :
    klDiv (pfmbJointMeasure ν S X y qz) (dualJointPosteriorMeasure ν S X y) =
      klDiv qz (dualMarginalZPosteriorMeasure ν S X y) := by
  have : IsMarkovKernel (optimalCondBetaKernel ν S X y) :=
    isMarkovKernel_optimalCondBetaKernel ν S X y
  rw [pfmbJointMeasure_def,
    pfmb_klDiv_chain_rule_dualJointPosterior hν hS X y qz (optimalCondBetaKernel ν S X y)]
  have h0 : ∀ z, klDiv (optimalCondBetaKernel ν S X y z)
      (optimalCondBetaMeasure ν S X y z) = 0 := fun z ↦ by
    rw [optimalCondBetaKernel_apply, optimalCondBetaMeasure_def]; exact klDiv_self _
  simp_rw [h0]; rw [lintegral_zero, add_zero]

private theorem klDiv_factorized_dualMarginal_eq_ofReal (ν : ℝ)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (rUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (hr_meas : ∀ j, Measurable (rUnit j)) (hr_nn : ∀ j x, 0 ≤ rUnit j x)
    (hr_supp : ∀ j x, x ∉ nonnegOrthant (Fin m) → rUnit j x = 0)
    (hr_one : ∀ j, ∫ x, rUnit j x = 1)
    (hkl_int : Integrable (fun z ↦ factorizedUnitPDFReal rUnit z *
      Real.log (factorizedUnitPDFReal rUnit z / dualMarginalZPosteriorPDFReal ν S X y z)) volume) :
    klDiv (factorizedUnitMeasure fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (rUnit j x))
        (dualMarginalZPosteriorMeasure ν S X y) =
      ENNReal.ofReal (densityKLReal volume (factorizedUnitPDFReal rUnit)
        (dualMarginalZPosteriorPDFReal ν S X y)) := by
  have hM : (mnpMarginalCov ν S X y).PosDef := mnpMarginalCov_posDef ν hS X y
  rw [factorizedUnitMeasure_eq_withDensity rUnit hr_meas hr_nn hr_one]
  have hp_wd : dualMarginalZPosteriorMeasure ν S X y =
      volume.withDensity fun z ↦ ENNReal.ofReal (dualMarginalZPosteriorPDFReal ν S X y z) := by
    rw [dualMarginalZPosteriorMeasure_def, truncatedNormalMeasure_def]
    congr 1; funext z; rw [dualMarginalZPosteriorPDFReal_apply]
  rw [hp_wd]
  exact klDiv_withDensity_eq_ofReal_densityKLReal _ _
    (measurable_factorizedUnitPDFReal rUnit hr_meas)
    (by
      rw [dualMarginalZPosteriorPDFReal_def]
      exact measurable_truncatedNormalPDFReal_nonnegOrthant 0 _)
    (factorizedUnitPDFReal_nonneg rUnit hr_nn)
    (fun z ↦ by
      rw [dualMarginalZPosteriorPDFReal_apply]
      exact truncatedNormalPDFReal_nonnegOrthant_nonneg 0 hM z)
    (fun z hrz ↦ by
      rw [dualMarginalZPosteriorPDFReal_apply]
      exact (truncatedNormalPDFReal_nonnegOrthant_pos 0 hM
        (by by_contra hnot; exact hrz (factorizedUnitPDFReal_eq_zero_of_notMem hr_supp hnot))).ne')
    (integral_factorizedUnitPDFReal_eq_one rUnit hr_one)
    (by
      rw [dualMarginalZPosteriorPDFReal_def]
      exact integral_truncatedNormalPDFReal_nonnegOrthant_eq_one 0 hM)
    hkl_int

section CoordUpdate

variable {ν : ℝ} (hν : ν ≠ 0) {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
  (i : Fin n) (qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
  (hq_meas : ∀ j, Measurable (qUnit j)) (hq_nn : ∀ j x, 0 ≤ qUnit j x)
  (hq_supp : ∀ j x, x ∉ nonnegOrthant (Fin m) → qUnit j x = 0)
  (hq_one : ∀ j, ∫ x, qUnit j x = 1)
  (hq_L2 : ∀ j, MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (qUnit j x)))
  (hq_ent : ∀ j, Integrable (fun x ↦ qUnit j x * Real.log (qUnit j x)) volume)

include hν hS hq_meas hq_nn hq_supp hq_one hq_L2 hq_ent in
private theorem factorized_densityKL_decomp_at_coord (C : ℝ)
    (hC : ∀ z_i ∈ nonnegOrthant (Fin m),
      ∫ w, Real.log (dualMarginalZPosteriorPDFReal ν S X y (insertUnitVec w i z_i))
          ∂(Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (qUnit j x)) =
        Real.log (caviOptimalFactorPDFReal ν S X y i
          (fun j ↦ ∫ x, x ∂(volume.withDensity fun z ↦ ENNReal.ofReal (qUnit j z))) z_i) + C)
    (r_i : EuclideanSpace ℝ (Fin m) → ℝ)
    (hr_meas : Measurable r_i) (hr_nn : ∀ x, 0 ≤ r_i x)
    (hr_supp : ∀ x, x ∉ nonnegOrthant (Fin m) → r_i x = 0) (hr_one : ∫ x, r_i x = 1)
    (hr_L2 : MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (r_i x)))
    (hr_ent : Integrable (fun x ↦ r_i x * Real.log (r_i x)) volume) :
    let mVec := fun j ↦ ∫ x, x ∂(volume.withDensity fun z ↦ ENNReal.ofReal (qUnit j z))
    let qStar_i := caviOptimalFactorPDFReal ν S X y i mVec
    let rUnit := Function.update qUnit i r_i
    Integrable (fun z ↦ factorizedUnitPDFReal rUnit z *
      Real.log (factorizedUnitPDFReal rUnit z / dualMarginalZPosteriorPDFReal ν S X y z)) volume ∧
    Integrable (fun x ↦ r_i x * Real.log (r_i x / qStar_i x)) volume ∧
    densityKLReal volume (factorizedUnitPDFReal rUnit) (dualMarginalZPosteriorPDFReal ν S X y) =
      (∑ j ∈ Finset.univ.erase i, ∫ x, qUnit j x * Real.log (qUnit j x)) - C +
        densityKLReal volume r_i qStar_i := by
  intro mVec qStar_i rUnit
  let qMeas := fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (qUnit j x)
  let rMeas_i := volume.withDensity fun x ↦ ENNReal.ofReal (r_i x)
  let rMeas := Function.update qMeas i rMeas_i
  let μ_r := factorizedUnitMeasure rMeas
  have hprob_q : ∀ j, IsProbabilityMeasure (qMeas j) :=
    fun j ↦ isProbabilityMeasure_withDensity_ofReal (hq_nn j) (hq_one j)
  have hprob_ri : IsProbabilityMeasure rMeas_i :=
    isProbabilityMeasure_withDensity_ofReal hr_nn hr_one
  have hrUnit_meas : ∀ j, Measurable (rUnit j) := forall_update_of hq_meas hr_meas
  have hrUnit_nn : ∀ j x, 0 ≤ rUnit j x :=
    forall_update_pdf (fun f ↦ ∀ x, 0 ≤ f x) hq_nn hr_nn
  have hrUnit_supp : ∀ j x, x ∉ nonnegOrthant (Fin m) → rUnit j x = 0 :=
    forall_update_pdf (fun f ↦ ∀ x, x ∉ nonnegOrthant (Fin m) → f x = 0) hq_supp hr_supp
  have hrUnit_one : ∀ j, ∫ x, rUnit j x = 1 :=
    forall_update_pdf (fun f ↦ ∫ x, f x = 1) hq_one hr_one
  have hrUnit_L2 : ∀ j, MemLp id 2 (rMeas j) := forall_update_of hq_L2 hr_L2
  have hrUnit_ent : ∀ j, Integrable (fun x ↦ rUnit j x * Real.log (rUnit j x)) volume :=
    forall_update_pdf (fun f ↦ Integrable (fun x ↦ f x * Real.log (f x)) volume) hq_ent hr_ent
  have hprob_r : ∀ j, IsProbabilityMeasure (rMeas j) := forall_update_of hprob_q hprob_ri
  have hrMeas_eq : rMeas = fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (rUnit j x) := by
    funext j; dsimp only [rMeas, rUnit]; by_cases hji : j = i
    · subst hji; simp [rMeas_i]
    · simp [hji, qMeas]
  have hμr_wd : μ_r =
      volume.withDensity fun z ↦ ENNReal.ofReal (factorizedUnitPDFReal rUnit z) := by
    dsimp only [μ_r]; rw [hrMeas_eq]
    exact factorizedUnitMeasure_eq_withDensity rUnit hrUnit_meas hrUnit_nn hrUnit_one
  have : IsProbabilityMeasure μ_r := isProbabilityMeasure_factorizedUnitMeasure rMeas
  have hL2_μr : MemLp id 2 μ_r := memLp_two_id_factorizedUnitMeasure rMeas hrUnit_L2
  have hsupp_prod : ∀ z, z ∉ nonnegOrthant (Fin m × Fin n) → factorizedUnitPDFReal rUnit z = 0 :=
    fun _ hz ↦ factorizedUnitPDFReal_eq_zero_of_notMem hrUnit_supp hz
  have hae_μr_supp : ∀ᵐ z ∂μ_r, z ∈ nonnegOrthant (Fin m × Fin n) := by
    rw [hμr_wd]; exact ae_mem_nonnegOrthant_of_supp hsupp_prod
  have hfac_meas := measurable_factorizedUnitPDFReal rUnit hrUnit_meas
  have hfac_nn := factorizedUnitPDFReal_nonneg rUnit hrUnit_nn
  have hent_term : ∀ j : Fin n,
      Integrable (fun z ↦ factorizedUnitPDFReal rUnit z *
        Real.log (rUnit j (unitVec z j))) volume ∧
      ∫ z, factorizedUnitPDFReal rUnit z * Real.log (rUnit j (unitVec z j)) =
        ∫ x, rUnit j x * Real.log (rUnit j x) := fun j ↦ by
    have hlog_j : Integrable (fun x ↦ Real.log (rUnit j x)) (rMeas j) := by
      rw [hrMeas_eq]
      exact (integrable_withDensity_ofReal_iff (hrUnit_meas j) (hrUnit_nn j)).mpr (hrUnit_ent j)
    have hmeas_z : Measurable (fun z : EuclideanSpace ℝ (Fin m × Fin n) ↦
        Real.log (rUnit j (unitVec z j))) := ((hrUnit_meas j).comp (measurable_unitVec j)).log
    have hcomp_eq : (fun w : Fin n → EuclideanSpace ℝ (Fin m) ↦
          Real.log (rUnit j (unitVec ((stackedBlockMeasurableEquiv n m).symm w) j))) =
        fun w ↦ Real.log (rUnit j (w j)) := by
      ext w; congr 2; ext r; rw [unitVec_apply, stackedBlockMeasurableEquiv_symm_apply]
    have hlog_μr : Integrable (fun z ↦ Real.log (rUnit j (unitVec z j))) μ_r := by
      dsimp only [μ_r]; rw [factorizedUnitMeasure_def,
        integrable_map_measure hmeas_z.aestronglyMeasurable
          (stackedBlockMeasurableEquiv n m).symm.measurable.aemeasurable]
      exact ((measurePreserving_eval rMeas j).integrable_comp_of_integrable hlog_j).congr
        (Filter.Eventually.of_forall fun w ↦ (congrFun hcomp_eq w).symm)
    refine ⟨(integrable_withDensity_ofReal_iff hfac_meas hfac_nn).mp (hμr_wd ▸ hlog_μr), ?_⟩
    rw [← integral_withDensity_ofReal_eq hfac_meas hfac_nn, ← hμr_wd]
    dsimp only [μ_r]
    rw [factorizedUnitMeasure_def, integral_map
      (stackedBlockMeasurableEquiv n m).symm.measurable.aemeasurable hmeas_z.aestronglyMeasurable]
    have hmap_eval := integral_map (μ := Measure.pi rMeas) (measurable_pi_apply j).aemeasurable
      (hrUnit_meas j).log.aestronglyMeasurable
    rw [(measurePreserving_eval rMeas j).map_eq] at hmap_eval
    rw [show (fun w ↦ Real.log (rUnit j (unitVec ((stackedBlockMeasurableEquiv n m).symm w) j))) =
        fun w ↦ Real.log (rUnit j (w j)) from hcomp_eq, ← hmap_eval, hrMeas_eq,
      integral_withDensity_ofReal_eq (hrUnit_meas j) (hrUnit_nn j)]
  have hp_meas : Measurable (dualMarginalZPosteriorPDFReal ν S X y) := by
    rw [dualMarginalZPosteriorPDFReal_def]
    exact measurable_truncatedNormalPDFReal_nonnegOrthant 0 (mnpMarginalCov ν S X y)
  have hlogp_μr : Integrable (fun z ↦ Real.log (dualMarginalZPosteriorPDFReal ν S X y z)) μ_r := by
    simp_rw [dualMarginalZPosteriorPDFReal_apply]
    exact integrable_log_truncatedNormalPDFReal_of_memLp_two 0 (mnpMarginalCov_posDef ν hS X y)
      hL2_μr hae_μr_supp
  have hlogp_vol : Integrable (fun z ↦ factorizedUnitPDFReal rUnit z *
      Real.log (dualMarginalZPosteriorPDFReal ν S X y z)) volume :=
    (integrable_withDensity_ofReal_iff hfac_meas hfac_nn).mp (hμr_wd ▸ hlogp_μr)
  have hlogqStar_ri : Integrable (fun x ↦ Real.log (qStar_i x)) rMeas_i := by
    dsimp only [qStar_i]; simp_rw [caviOptimalFactorPDFReal_def]
    exact integrable_log_truncatedNormalPDFReal_of_memLp_two (caviBlockMean ν S X y i mVec)
      (caviBlockCov_posDef hν hS X y i) hr_L2 (ae_mem_nonnegOrthant_of_supp hr_supp)
  have hlogqStar_vol : Integrable (fun x ↦ r_i x * Real.log (qStar_i x)) volume :=
    (integrable_withDensity_ofReal_iff hr_meas hr_nn).mp hlogqStar_ri
  have hpt_joint : ∀ z, factorizedUnitPDFReal rUnit z *
        Real.log (factorizedUnitPDFReal rUnit z / dualMarginalZPosteriorPDFReal ν S X y z) =
      (∑ j : Fin n, factorizedUnitPDFReal rUnit z * Real.log (rUnit j (unitVec z j))) -
        factorizedUnitPDFReal rUnit z * Real.log (dualMarginalZPosteriorPDFReal ν S X y z) := by
    intro z
    by_cases hrz : factorizedUnitPDFReal rUnit z = 0
    · rw [hrz]; simp
    · have hp_pos : 0 < dualMarginalZPosteriorPDFReal ν S X y z := by
        rw [dualMarginalZPosteriorPDFReal_apply]
        exact truncatedNormalPDFReal_nonnegOrthant_pos 0 (mnpMarginalCov_posDef ν hS X y)
          (by by_contra hnot; exact hrz (hsupp_prod z hnot))
      have hfac_ne : ∀ j : Fin n, rUnit j (unitVec z j) ≠ 0 := fun j hj ↦
        hrz (by rw [factorizedUnitPDFReal_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj)
      rw [Real.log_div hrz hp_pos.ne', mul_sub, factorizedUnitPDFReal_apply,
        Real.log_prod fun j _ ↦ hfac_ne j, Finset.mul_sum]
  have hpt_coord : ∀ x, r_i x * Real.log (r_i x / qStar_i x) =
      r_i x * Real.log (r_i x) - r_i x * Real.log (qStar_i x) := fun x ↦ by
    by_cases hrx : r_i x = 0
    · simp [hrx]
    · have hqs_pos : 0 < qStar_i x := (caviOptimalFactor_props hν hS X y i mVec).2.2.2.2.2.2 x
        (by by_contra hnot; exact hrx (hr_supp x hnot))
      rw [Real.log_div hrx hqs_pos.ne', mul_sub]
  have hlogp_eq : ∫ z, factorizedUnitPDFReal rUnit z *
        Real.log (dualMarginalZPosteriorPDFReal ν S X y z) =
      (∫ x, r_i x * Real.log (qStar_i x)) + C := by
    rw [← integral_withDensity_ofReal_eq hfac_meas hfac_nn, ← hμr_wd]
    have hmp := measurePreserving_insertUnitVec i rMeas_i qMeas
    have hmap := integral_map (μ := rMeas_i.prod (Measure.pi qMeas))
      hmp.measurable.aemeasurable hp_meas.log.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin m) ×
        (Fin n → EuclideanSpace ℝ (Fin m)) ↦
        Real.log (dualMarginalZPosteriorPDFReal ν S X y (insertUnitVec p.2 i p.1)))
        (rMeas_i.prod (Measure.pi qMeas)) := hmp.integrable_comp_of_integrable hlogp_μr
    rw [hmap, integral_prod _ hint_prod]
    have hae_inner : ∀ᵐ z_i ∂rMeas_i,
        (∫ w, Real.log (dualMarginalZPosteriorPDFReal ν S X y (insertUnitVec w i z_i))
            ∂(Measure.pi qMeas)) = Real.log (qStar_i z_i) + C := by
      filter_upwards [ae_mem_nonnegOrthant_of_supp hr_supp] with z_i hz_i; exact hC z_i hz_i
    rw [integral_congr_ae hae_inner, integral_add hlogqStar_ri (integrable_const C),
      integral_const, probReal_univ, one_smul, integral_withDensity_ofReal_eq hr_meas hr_nn]
  refine ⟨((integrable_finset_sum_aux Finset.univ fun j _ ↦ (hent_term j).1).sub hlogp_vol).congr
      (Filter.Eventually.of_forall fun z ↦ (hpt_joint z).symm),
    (hr_ent.sub hlogqStar_vol).congr (Filter.Eventually.of_forall fun x ↦ (hpt_coord x).symm), ?_⟩
  rw [densityKLReal_def, densityKLReal_def]
  simp_rw [hpt_joint, hpt_coord]
  rw [integral_sub (integrable_finset_sum_aux Finset.univ fun j _ ↦ (hent_term j).1) hlogp_vol,
    integral_finset_sum_aux Finset.univ fun j _ ↦ (hent_term j).1,
    integral_sub hr_ent hlogqStar_vol, hlogp_eq]
  simp_rw [(hent_term _).2]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, ∫ x, rUnit j x * Real.log (rUnit j x) =
      ∑ j ∈ Finset.univ.erase i, ∫ x, qUnit j x * Real.log (qUnit j x) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [rUnit, (Finset.mem_erase.mp hj).1]
  have hself : rUnit i = r_i := by simp [rUnit]
  rw [hsum_erase, hself]; ring

include hν hS hq_meas hq_nn hq_supp hq_one hq_L2 hq_ent in
private theorem factorized_densityKL_update_summary :
    let mVec := fun j ↦ ∫ x, x ∂(volume.withDensity fun z ↦ ENNReal.ofReal (qUnit j z))
    let qStar_i := caviOptimalFactorPDFReal ν S X y i mVec
    Integrable (fun z ↦ factorizedUnitPDFReal qUnit z *
      Real.log (factorizedUnitPDFReal qUnit z / dualMarginalZPosteriorPDFReal ν S X y z)) volume ∧
    Integrable (fun z ↦ factorizedUnitPDFReal (Function.update qUnit i qStar_i) z *
      Real.log (factorizedUnitPDFReal (Function.update qUnit i qStar_i) z /
        dualMarginalZPosteriorPDFReal ν S X y z)) volume ∧
    (densityKLReal volume (factorizedUnitPDFReal qUnit) (dualMarginalZPosteriorPDFReal ν S X y) -
      densityKLReal volume (factorizedUnitPDFReal (Function.update qUnit i qStar_i))
        (dualMarginalZPosteriorPDFReal ν S X y) = densityKLReal volume (qUnit i) qStar_i) ∧
    (densityKLReal volume (factorizedUnitPDFReal (Function.update qUnit i qStar_i))
        (dualMarginalZPosteriorPDFReal ν S X y) ≤
      densityKLReal volume (factorizedUnitPDFReal qUnit)
        (dualMarginalZPosteriorPDFReal ν S X y)) := by
  intro mVec qStar_i
  let qMeas := fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (qUnit j x)
  have : ∀ j, IsProbabilityMeasure (qMeas j) :=
    fun j ↦ isProbabilityMeasure_withDensity_ofReal (hq_nn j) (hq_one j)
  obtain ⟨C, hC⟩ := meanField_logPosterior_expectation_eq hν hS X y i qMeas hq_L2
    fun j _ ↦ ae_mem_nonnegOrthant_of_supp (hq_supp j)
  obtain ⟨h1_int, hkl_int, h1_eq⟩ := factorized_densityKL_decomp_at_coord hν hS X y i qUnit
    hq_meas hq_nn hq_supp hq_one hq_L2 hq_ent C hC (qUnit i) (hq_meas i) (hq_nn i) (hq_supp i)
    (hq_one i) (hq_L2 i) (hq_ent i)
  rw [Function.update_eq_self] at h1_int h1_eq
  obtain ⟨hsm, hsnn, hssupp, hsone, hsL2, hsent, hspos⟩ := caviOptimalFactor_props hν hS X y i mVec
  obtain ⟨h2_int, _, h2_eq⟩ := factorized_densityKL_decomp_at_coord hν hS X y i qUnit
    hq_meas hq_nn hq_supp hq_one hq_L2 hq_ent C hC qStar_i hsm hsnn hssupp hsone hsL2 hsent
  rw [densityKLReal_self] at h2_eq
  have hnonneg := densityKLReal_nonneg volume (qUnit i) qStar_i (hq_nn i) hsnn
    (fun x hqx ↦ (hspos x (by by_contra hnot; exact hqx (hq_supp i x hnot))).ne')
    (integrable_of_integral_eq_one (hq_one i)) (integrable_of_integral_eq_one hsone)
    (hq_one i) hsone hkl_int
  exact ⟨h1_int, h2_int, by linarith, by linarith⟩

include hν hS hq_meas hq_nn hq_supp hq_one hq_L2 hq_ent in
/-- **Exact Joint-KL Coordinate Update Gap (`main.tex:346–352, 400–405`)**:
replacing the $i$-th factor $q_i$ of a factorized density $\prod_{j=1}^n q_j$ by the CAVI optimal
truncated normal $q_i^* = \mathrm{TN}_{L-1}(\boldsymbol{\mu}_i^*, \boldsymbol{\Sigma}_i^*;
[0, \infty)^{L-1})$ reduces the joint marginal-latent KL divergence
$\mathrm{KL}[\prod_j q_j \,\|\, p(\bar{\mathbf{z}} \mid \bar{\mathbf{y}})]$ by exactly
$\mathrm{KL}(q_i \,\|\, q_i^*)$. -/
theorem factorized_densityKL_coord_update_gap :
    let mVec := fun j ↦ ∫ x, x ∂(volume.withDensity fun z ↦ ENNReal.ofReal (qUnit j z))
    let qStar_i := caviOptimalFactorPDFReal ν S X y i mVec
    densityKLReal volume (factorizedUnitPDFReal qUnit)
        (dualMarginalZPosteriorPDFReal ν S X y) -
      densityKLReal volume (factorizedUnitPDFReal (Function.update qUnit i qStar_i))
        (dualMarginalZPosteriorPDFReal ν S X y) =
      densityKLReal volume (qUnit i) qStar_i :=
  (factorized_densityKL_update_summary hν hS X y i qUnit hq_meas hq_nn hq_supp hq_one hq_L2
    hq_ent).2.2.1

include hν hS hq_meas hq_nn hq_supp hq_one hq_L2 hq_ent in
/-- **Global Coordinate Optimality in `densityKLReal` (`main.tex:346–352, 400–405`)**:
updating the $i$-th factor density to `caviOptimalFactorPDFReal` never increases the joint
marginal-latent KL divergence. -/
theorem factorized_densityKL_coord_update_le :
    let mVec := fun j ↦ ∫ x, x ∂(volume.withDensity fun z ↦ ENNReal.ofReal (qUnit j z))
    let qStar_i := caviOptimalFactorPDFReal ν S X y i mVec
    densityKLReal volume (factorizedUnitPDFReal (Function.update qUnit i qStar_i))
        (dualMarginalZPosteriorPDFReal ν S X y) ≤
      densityKLReal volume (factorizedUnitPDFReal qUnit)
        (dualMarginalZPosteriorPDFReal ν S X y) :=
  (factorized_densityKL_update_summary hν hS X y i qUnit hq_meas hq_nn hq_supp hq_one hq_L2
    hq_ent).2.2.2

include hν hS hq_meas hq_nn hq_supp hq_one hq_L2 hq_ent in
/-- **Measure-Theoretic Global Coordinate Optimality in `InformationTheory.klDiv`
(`main.tex:346–352, 400–405`)**: updating the $i$-th latent factor measure to
`caviOptimalFactorMeasure` decreases (or maintains) the joint PFM-B KL divergence against the
exact dual joint posterior `dualJointPosteriorMeasure`. -/
theorem pfmb_klDiv_coord_update_le :
    let qMeas := fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (qUnit j x)
    let mVec := fun j ↦ ∫ x, x ∂(qMeas j)
    klDiv
        (pfmbJointMeasure ν S X y
          (factorizedUnitMeasure
            (Function.update qMeas i (caviOptimalFactorMeasure ν S X y i mVec))))
        (dualJointPosteriorMeasure ν S X y) ≤
      klDiv (pfmbJointMeasure ν S X y (factorizedUnitMeasure qMeas))
        (dualJointPosteriorMeasure ν S X y) := by
  intro qMeas mVec
  let qStar_i := caviOptimalFactorPDFReal ν S X y i mVec
  let qUnit' := Function.update qUnit i qStar_i
  have hprob_q : ∀ j, IsProbabilityMeasure (qMeas j) :=
    fun j ↦ isProbabilityMeasure_withDensity_ofReal (hq_nn j) (hq_one j)
  have : ∀ j,
      IsProbabilityMeasure (Function.update qMeas i (caviOptimalFactorMeasure ν S X y i mVec) j) :=
    forall_update_of hprob_q (isProbabilityMeasure_caviOptimalFactorMeasure hν hS X y i mVec)
  have : IsProbabilityMeasure (factorizedUnitMeasure qMeas) :=
    isProbabilityMeasure_factorizedUnitMeasure qMeas
  have : IsProbabilityMeasure
      (factorizedUnitMeasure
        (Function.update qMeas i (caviOptimalFactorMeasure ν S X y i mVec))) :=
    isProbabilityMeasure_factorizedUnitMeasure _
  rw [klDiv_pfmbJointMeasure_eq_marginal hν hS X y, klDiv_pfmbJointMeasure_eq_marginal hν hS X y]
  obtain ⟨hsm, hsnn, hssupp, hsone, _, _, _⟩ := caviOptimalFactor_props hν hS X y i mVec
  have hupd_eq : Function.update qMeas i (caviOptimalFactorMeasure ν S X y i mVec) =
      fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (qUnit' j x) := by
    funext j; dsimp only [qUnit']; by_cases hji : j = i
    · subst hji
      rw [Function.update_self, Function.update_self, caviOptimalFactorMeasure_def,
        truncatedNormalMeasure_def]
      congr 1; funext x; dsimp only [qStar_i]; rw [caviOptimalFactorPDFReal_def]
    · simp [hji, qMeas]
  obtain ⟨hkl_int_orig, hkl_int_upd, _, hle⟩ := factorized_densityKL_update_summary hν hS X y i
    qUnit hq_meas hq_nn hq_supp hq_one hq_L2 hq_ent
  rw [hupd_eq,
    klDiv_factorized_dualMarginal_eq_ofReal ν hS X y qUnit'
      (forall_update_of hq_meas hsm)
      (forall_update_pdf (fun f ↦ ∀ x, 0 ≤ f x) hq_nn hsnn)
      (forall_update_pdf (fun f ↦ ∀ x, x ∉ nonnegOrthant (Fin m) → f x = 0) hq_supp hssupp)
      (forall_update_pdf (fun f ↦ ∫ x, f x = 1) hq_one hsone) hkl_int_upd,
    klDiv_factorized_dualMarginal_eq_ofReal ν hS X y qUnit hq_meas hq_nn hq_supp hq_one
      hkl_int_orig]
  exact ENNReal.ofReal_le_ofReal hle

end CoordUpdate

/-! ### 4. Unconditional Monotone KL Descent of Algorithm 2 (CAVI) -/

section CaviLoc

variable (ν : ℝ) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))

/-- The $j$-th truncated-normal latent factor measure
$\mathrm{TN}_{L-1}(\boldsymbol{\mu}_j, \boldsymbol{\Sigma}_j^*; [0, \infty)^{L-1})$
parameterized by location profile $\boldsymbol{\mu} = (\boldsymbol{\mu}_1, \ldots,
\boldsymbol{\mu}_n)$ (`main.tex:373–375`). -/
noncomputable def caviLocFactorMeasure
    (μVec : Fin n → EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  truncatedNormalMeasure (μVec j) (caviBlockCov ν S X y j) (nonnegOrthant (Fin m))

theorem caviLocFactorMeasure_def (μVec : Fin n → EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    caviLocFactorMeasure ν S X y μVec j =
      truncatedNormalMeasure (μVec j) (caviBlockCov ν S X y j) (nonnegOrthant (Fin m)) := by rfl

/-- The stacked factorized latent variational measure $q(\bar{\mathbf{z}})$ associated with
location profile $\boldsymbol{\mu}$ (`main.tex:386`). -/
noncomputable def caviLocZMeasure (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin m × Fin n)) :=
  factorizedUnitMeasure (caviLocFactorMeasure ν S X y μVec)

theorem caviLocZMeasure_def (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocZMeasure ν S X y μVec =
      factorizedUnitMeasure (caviLocFactorMeasure ν S X y μVec) := by rfl

/-- The joint PFM-B variational measure $q(\bar{\mathbf{z}}, \boldsymbol{\beta}) =
q(\bar{\mathbf{z}}) \otimes_{\mathrm{compProd}} q^*(\boldsymbol{\beta} \mid \bar{\mathbf{z}})$
associated with location profile $\boldsymbol{\mu}$ (`main.tex:386`). -/
noncomputable def caviLocJointMeasure (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin p)) :=
  pfmbJointMeasure ν S X y (caviLocZMeasure ν S X y μVec)

theorem caviLocJointMeasure_def (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocJointMeasure ν S X y μVec =
      pfmbJointMeasure ν S X y (caviLocZMeasure ν S X y μVec) := by rfl

/-- The profile of truncated-normal first moments
$\mathbf{m}_j = \mathbb{E}_{q_j}[\bar{\mathbf{z}}_j]$ associated with location profile
$\boldsymbol{\mu}$ (`main.tex:375`). -/
noncomputable def caviLocMeanVec (μVec : Fin n → EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  truncatedNormalMean (μVec j) (caviBlockCov ν S X y j)

theorem caviLocMeanVec_def (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocMeanVec ν S X y μVec =
      fun j ↦ truncatedNormalMean (μVec j) (caviBlockCov ν S X y j) := by rfl

@[simp] theorem caviLocMeanVec_apply (μVec : Fin n → EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    caviLocMeanVec ν S X y μVec j =
      truncatedNormalMean (μVec j) (caviBlockCov ν S X y j) := by rfl

/-- Single-coordinate location update of Algorithm 2 Step [2.1] (`main.tex:373`):
replaces $\boldsymbol{\mu}_i$ by $\boldsymbol{\Sigma}_i^* \mathbf{H}_{[i, -i]} \mathbf{m}_{-i}$. -/
noncomputable def caviLocCoordUpdate (i : Fin n)
    (μVec : Fin n → EuclideanSpace ℝ (Fin m)) : Fin n → EuclideanSpace ℝ (Fin m) :=
  Function.update μVec i (caviBlockMean ν S X y i (caviLocMeanVec ν S X y μVec))

theorem caviLocCoordUpdate_def (i : Fin n) (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocCoordUpdate ν S X y i μVec =
      Function.update μVec i (caviBlockMean ν S X y i (caviLocMeanVec ν S X y μVec)) := by rfl

@[simp] theorem caviLocCoordUpdate_self (i : Fin n)
    (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocCoordUpdate ν S X y i μVec i =
      caviBlockMean ν S X y i (caviLocMeanVec ν S X y μVec) := by
  simp [caviLocCoordUpdate_def]

theorem caviLocCoordUpdate_ne {i j : Fin n} (hji : j ≠ i)
    (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocCoordUpdate ν S X y i μVec j = μVec j := by
  simp [caviLocCoordUpdate_def, hji]

/-- A full Gauss–Seidel sweep of Algorithm 2 over locations $i = 1, \ldots, n$
(`main.tex:371–376`). -/
noncomputable def caviLocSweep (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    Fin n → EuclideanSpace ℝ (Fin m) :=
  (List.finRange n).foldl (fun acc i ↦ caviLocCoordUpdate ν S X y i acc) μVec

theorem caviLocSweep_def (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocSweep ν S X y μVec =
      (List.finRange n).foldl (fun acc i ↦ caviLocCoordUpdate ν S X y i acc) μVec := by rfl

/-- Commutation of `caviLocMeanVec` with a single-coordinate CAVI update: updating location $i$
induces the exact Algorithm 2 mean update `caviCoordUpdate` (`main.tex:373–375`). -/
theorem caviLocMeanVec_coordUpdate (i : Fin n) (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocMeanVec ν S X y (caviLocCoordUpdate ν S X y i μVec) =
      caviCoordUpdate ν S X y i (caviLocMeanVec ν S X y μVec) := by
  ext j r
  by_cases hji : j = i
  · subst hji; simp [caviLocMeanVec_apply, caviCoordUpdate_self, caviLocCoordUpdate_self]
  · simp [caviLocMeanVec_apply, caviCoordUpdate_ne ν S X y hji,
      caviLocCoordUpdate_ne ν S X y hji]

/-- Commutation of `caviLocMeanVec` with a full Gauss–Seidel sweep of Algorithm 2
(`main.tex:371–376`). -/
theorem caviLocMeanVec_sweep (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    caviLocMeanVec ν S X y (caviLocSweep ν S X y μVec) =
      caviSweep ν S X y (caviLocMeanVec ν S X y μVec) := by
  rw [caviLocSweep_def, caviSweep_def]
  have hfold : ∀ (L : List (Fin n)) (s : Fin n → EuclideanSpace ℝ (Fin m)),
      caviLocMeanVec ν S X y (L.foldl (fun acc i ↦ caviLocCoordUpdate ν S X y i acc) s) =
        L.foldl (fun acc i ↦ caviCoordUpdate ν S X y i acc) (caviLocMeanVec ν S X y s) := by
    intro L; induction L with
    | nil => intro s; rfl
    | cons i tl ih => intro s; rw [List.foldl_cons, List.foldl_cons, ih, caviLocMeanVec_coordUpdate]
  exact hfold (List.finRange n) μVec

end CaviLoc

/-- **Unconditional Single-Coordinate Monotone KL Descent of Algorithm 2 (`main.tex:359–388`)**:
assuming only $\nu \neq 0$ and $\boldsymbol{\Sigma} \succ 0$, every coordinate update of
Algorithm 2 non-increases the joint PFM-B KL divergence against `dualJointPosteriorMeasure`. -/
theorem caviLocCoordUpdate_klDiv_le {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (i : Fin n) (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    klDiv (caviLocJointMeasure ν S X y (caviLocCoordUpdate ν S X y i μVec))
        (dualJointPosteriorMeasure ν S X y) ≤
      klDiv (caviLocJointMeasure ν S X y μVec)
        (dualJointPosteriorMeasure ν S X y) := by
  let qUnit : Fin n → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun j ↦ truncatedNormalPDFReal (μVec j) (caviBlockCov ν S X y j) (nonnegOrthant (Fin m))
  have hW : ∀ j, (caviBlockCov ν S X y j).PosDef := fun j ↦ caviBlockCov_posDef hν hS X y j
  have hle := pfmb_klDiv_coord_update_le hν hS X y i qUnit
    (fun j ↦ measurable_truncatedNormalPDFReal_nonnegOrthant (μVec j) (caviBlockCov ν S X y j))
    (fun j x ↦ truncatedNormalPDFReal_nonnegOrthant_nonneg (μVec j) (hW j) x)
    (fun j x hx ↦ truncatedNormalPDFReal_nonnegOrthant_eq_zero_of_notMem _ _ hx)
    (fun j ↦ integral_truncatedNormalPDFReal_nonnegOrthant_eq_one (μVec j) (hW j))
    (fun j ↦ by
      have h := memLp_two_id_truncatedNormalMeasure_nonnegOrthant (μVec j) (hW j)
      rwa [truncatedNormalMeasure_def] at h)
    (fun j ↦ integrable_mul_log_truncatedNormalPDFReal_nonnegOrthant (μVec j) (hW j))
  have hqMeas_eq : (fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (qUnit j x)) =
      caviLocFactorMeasure ν S X y μVec := by
    ext j s; rw [caviLocFactorMeasure_def, truncatedNormalMeasure_def]
  have hmVec_eq : (fun j ↦ ∫ x, x ∂(volume.withDensity fun z ↦ ENNReal.ofReal (qUnit j z))) =
      caviLocMeanVec ν S X y μVec := by
    ext j r; rw [caviLocMeanVec_apply, truncatedNormalMean_def, truncatedNormalMeasure_def]
  have hupd_eq : Function.update (caviLocFactorMeasure ν S X y μVec) i
        (caviOptimalFactorMeasure ν S X y i (caviLocMeanVec ν S X y μVec)) =
      caviLocFactorMeasure ν S X y (caviLocCoordUpdate ν S X y i μVec) := by
    ext j s
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, caviOptimalFactorMeasure_def, caviLocFactorMeasure_def,
        caviLocCoordUpdate_self]
    · rw [Function.update_of_ne hji, caviLocFactorMeasure_def, caviLocFactorMeasure_def,
        caviLocCoordUpdate_ne ν S X y hji]
  dsimp only at hle
  rw [hqMeas_eq, hmVec_eq, hupd_eq] at hle
  rw [caviLocJointMeasure_def, caviLocJointMeasure_def, caviLocZMeasure_def, caviLocZMeasure_def]
  exact hle

/-- **Unconditional Full-Sweep Monotone KL Descent of Algorithm 2 (`main.tex:359–388`)**:
assuming only $\nu \neq 0$ and $\boldsymbol{\Sigma} \succ 0$, every full Gauss–Seidel sweep of
Algorithm 2 non-increases the joint PFM-B KL divergence against `dualJointPosteriorMeasure`. -/
theorem caviLocSweep_klDiv_le {ν : ℝ} (hν : ν ≠ 0)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (μVec : Fin n → EuclideanSpace ℝ (Fin m)) :
    klDiv (caviLocJointMeasure ν S X y (caviLocSweep ν S X y μVec))
        (dualJointPosteriorMeasure ν S X y) ≤
      klDiv (caviLocJointMeasure ν S X y μVec)
        (dualJointPosteriorMeasure ν S X y) := by
  rw [caviLocSweep_def]
  have hfold : ∀ (L : List (Fin n)) (s : Fin n → EuclideanSpace ℝ (Fin m)),
      klDiv (caviLocJointMeasure ν S X y
          (L.foldl (fun acc i ↦ caviLocCoordUpdate ν S X y i acc) s))
          (dualJointPosteriorMeasure ν S X y) ≤
        klDiv (caviLocJointMeasure ν S X y s)
          (dualJointPosteriorMeasure ν S X y) := by
    intro L; induction L with
    | nil => intro s; exact le_rfl
    | cons i tl ih =>
      intro s; rw [List.foldl_cons]
      exact (ih _).trans (caviLocCoordUpdate_klDiv_le hν hS X y i s)
  exact hfold (List.finRange n) μVec

end Papers.arxiv_2206_00720
