module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao,
   "Semiparametric Efficient Fusion of Individual Data and Summary Statistics", arXiv:2210.00200
   (v7), https://arxiv.org/abs/2210.00200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import PaperLib.Statistics.Semiparametric.InfluenceFunction.AIPW

/-!
# Section 2, Example 1: Causal ATE Influence and Internal AIPW (`arXiv:2210.00200v7`)

Formalizes Example 1 (`\label{causal}`, `EFusion.tex` lines 261–281): `ateEfficientInfluence`,
`internalAIPWEstimator`, and causal ATE identification.
-/

public section
open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2210_00200

/-! ### 3. Example 1: Two-Arm Causal ATE Efficient Influence Function and Internal AIPW -/

section CausalExample

variable {𝒲 : Type*}
/-- **Example 1 (`\label{causal}`, `EFusion.tex:268–272`)**: two-arm causal ATE efficient influence
function on `𝒲 × Bool × ℝ`. -/
noncomputable def ateEfficientInfluence (p μ₁ μ₀ : 𝒲 → ℝ) (τ : ℝ) (z : 𝒲 × Bool × ℝ) : ℝ :=
  trtInd z / p z.1 * (z.2.2 - μ₁ z.1) -
    (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) + μ₁ z.1 - μ₀ z.1 - τ
/-- Pointwise evaluation of `ateEfficientInfluence`. -/
theorem ateEfficientInfluence_apply (p μ₁ μ₀ : 𝒲 → ℝ) (τ : ℝ) (z : 𝒲 × Bool × ℝ) :
    ateEfficientInfluence p μ₁ μ₀ τ z = trtInd z / p z.1 * (z.2.2 - μ₁ z.1) -
      (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) + μ₁ z.1 - μ₀ z.1 - τ := by rfl
/-- Decomposition of `ateEfficientInfluence` into the treated `MeasureTheory.aipwScore` minus the
control-arm IPW-augmented score. -/
theorem ateEfficientInfluence_eq_aipwScore_sub (p μ₁ μ₀ : 𝒲 → ℝ) (τ₁ τ₀ : ℝ) (z : 𝒲 × Bool × ℝ) :
    ateEfficientInfluence p μ₁ μ₀ (τ₁ - τ₀) z =
      aipwScore p μ₁ τ₁ z - (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) - μ₀ z.1 + τ₀ := by
  simp only [ateEfficientInfluence_apply, aipwScore_apply]; ring
/-- **Example 1 (`\label{causal}`, `EFusion.tex:273–280`)**: plug-in internal AIPW estimator
$\hat{\tau}_{\mathrm{eff}}^{\mathrm{int}}$. -/
noncomputable def internalAIPWEstimator {n : ℕ} (p_hat μ₁_hat μ₀_hat : 𝒲 → ℝ)
    (sample : Fin n → 𝒲 × Bool × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    (trtInd (sample i) / p_hat (sample i).1 * ((sample i).2.2 - μ₁_hat (sample i).1) -
      (1 - trtInd (sample i)) / (1 - p_hat (sample i).1) * ((sample i).2.2 - μ₀_hat (sample i).1) +
      μ₁_hat (sample i).1 - μ₀_hat (sample i).1)
/-- Definitional unfolding of `internalAIPWEstimator`. -/
theorem internalAIPWEstimator_def {n : ℕ} (p_hat μ₁_hat μ₀_hat : 𝒲 → ℝ)
    (sample : Fin n → 𝒲 × Bool × ℝ) :
    internalAIPWEstimator p_hat μ₁_hat μ₀_hat sample = (n : ℝ)⁻¹ * ∑ i : Fin n,
      (trtInd (sample i) / p_hat (sample i).1 * ((sample i).2.2 - μ₁_hat (sample i).1) -
        (1 - trtInd (sample i)) / (1 - p_hat (sample i).1) *
          ((sample i).2.2 - μ₀_hat (sample i).1) + μ₁_hat (sample i).1 - μ₀_hat (sample i).1) := by
            rfl
/-- For `n ≠ 0`, the empirical average $\hat{E}\{\phi_{\mathrm{eff}}(Z; \tau)\}$ equals
`internalAIPWEstimator p_hat μ₁_hat μ₀_hat sample - τ`. -/
theorem empiricalMean_ateEfficientInfluence_eq_sub {n : ℕ} (hn : n ≠ 0)
    (p_hat μ₁_hat μ₀_hat : 𝒲 → ℝ) (τ : ℝ) (sample : Fin n → 𝒲 × Bool × ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ateEfficientInfluence p_hat μ₁_hat μ₀_hat τ (sample i) =
      internalAIPWEstimator p_hat μ₁_hat μ₀_hat sample - τ := by
  simp only [ateEfficientInfluence_apply, internalAIPWEstimator_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]
/-- **Empirical estimating equation characterization (`\label{causal}`, `EFusion.tex:273–280`)**:
for $n \ge 1$ (`n ≠ 0`), $\hat{E}\{\phi_{\mathrm{eff}}(Z; \tau)\} = 0$ iff
$\tau = \hat{\tau}_{\mathrm{eff}}^{\mathrm{int}}$. -/
theorem empiricalMean_ateEfficientInfluence_eq_zero_iff {n : ℕ} (hn : n ≠ 0)
    (p_hat μ₁_hat μ₀_hat : 𝒲 → ℝ) (τ : ℝ) (sample : Fin n → 𝒲 × Bool × ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ateEfficientInfluence p_hat μ₁_hat μ₀_hat τ (sample i) = 0 ↔
      τ = internalAIPWEstimator p_hat μ₁_hat μ₀_hat sample := by
  rw [empiricalMean_ateEfficientInfluence_eq_sub hn, sub_eq_zero, eq_comm]
/-- **Identification of `avgTreatmentEffect` under ignorability (`EFusion.tex:266–267`)**. -/
theorem avgTreatmentEffect_eq_integral_sub_of_condExp {Ω : Type*} {mX mΩ : MeasurableSpace Ω}
    {P₀ : Measure Ω} [IsFiniteMeasure P₀] (hmX : mX ≤ mΩ) {Y : Bool → Ω → ℝ} {X : Ω → 𝒲}
    {μ₁ μ₀ : 𝒲 → ℝ} (hY₀ : Integrable (Y false) P₀) (hY₁ : Integrable (Y true) P₀)
    (hμ₁ : P₀[Y true | mX] =ᵐ[P₀] fun ω ↦ μ₁ (X ω))
    (hμ₀ : P₀[Y false | mX] =ᵐ[P₀] fun ω ↦ μ₀ (X ω)) :
    avgTreatmentEffect Y P₀ = ∫ ω, (μ₁ (X ω) - μ₀ (X ω)) ∂P₀ := by
  rw [← integral_condAvgTreatmentEffect hmX Y]
  exact integral_congr_ae ((condAvgTreatmentEffect_ae_eq_sub mX hY₀ hY₁).trans (hμ₁.sub hμ₀))
/-- **Observed-data regression identification of `avgTreatmentEffect` under `IsUnconfounded`
(`EFusion.tex:266–267`)**. -/
theorem avgTreatmentEffect_eq_integral_sub_of_isUnconfounded
    {Ω : Type*} {mX mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P₀ : Measure Ω}
    [IsFiniteMeasure P₀] (hmX : mX ≤ mΩ) {A : Ω → Bool} {Y : Bool → Ω → ℝ} {X : Ω → 𝒲}
    {μ₁ μ₀ : 𝒲 → ℝ} (hA : Measurable A) (hY₀_meas : Measurable (Y false))
    (hY₁_meas : Measurable (Y true)) (hY₀_int : Integrable (Y false) P₀)
    (hY₁_int : Integrable (Y true) P₀) (hUnc : IsUnconfounded A (Y false) (Y true) mX hmX P₀)
    (hpos : ∀ᵐ ω ∂P₀, 0 < propensityScore A mX P₀ ω ∧ propensityScore A mX P₀ ω < 1)
    (hreg₁ : P₀[fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        realizedOutcome A Y ω | mX] =ᵐ[P₀] fun ω ↦ propensityScore A mX P₀ ω * μ₁ (X ω))
    (hreg₀ : P₀[fun ω ↦ {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
        realizedOutcome A Y ω | mX] =ᵐ[P₀] fun ω ↦ (1 - propensityScore A mX P₀ ω) * μ₀ (X ω)) :
    avgTreatmentEffect Y P₀ = ∫ ω, (μ₁ (X ω) - μ₀ (X ω)) ∂P₀ := by
  have hce₁ : P₀[Y true | mX] =ᵐ[P₀] fun ω ↦ μ₁ (X ω) := by
    filter_upwards [condExp_indicator_true_mul_realizedOutcome_ae_eq hmX hA hY₀_meas hY₁_meas
      hY₁_int hUnc, hreg₁, hpos] with ω hfact hreg hω_pos
    exact mul_left_cancel₀ hω_pos.1.ne' (hfact.symm.trans hreg)
  have hce₀ : P₀[Y false | mX] =ᵐ[P₀] fun ω ↦ μ₀ (X ω) := by
    filter_upwards [condExp_indicator_false_mul_realizedOutcome_ae_eq hmX hA hY₀_meas hY₁_meas
      hY₀_int hUnc, hreg₀, hpos] with ω hfact hreg hω_pos
    exact mul_left_cancel₀ (sub_ne_zero.mpr hω_pos.2.ne') (hfact.symm.trans hreg)
  exact avgTreatmentEffect_eq_integral_sub_of_condExp hmX hY₀_int hY₁_int hce₁ hce₀
private theorem norm_one_sub_trtInd_le_one (z : 𝒲 × Bool × ℝ) : ‖1 - trtInd z‖ ≤ 1 := by
  rcases z with ⟨w, b, y⟩; cases b <;> norm_num
variable [MeasurableSpace 𝒲] {P₀ : Measure (𝒲 × Bool × ℝ)} [IsProbabilityMeasure P₀]
  {p₀ μ₁₀ μ₀₀ p μ₁ μ₀ : 𝒲 → ℝ} {δ : ℝ}
omit [IsProbabilityMeasure P₀] in
private theorem measurable_one_sub_trtInd : Measurable (fun z : 𝒲 × Bool × ℝ ↦ 1 - trtInd z) :=
  measurable_const.sub <|
    Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
      measurable_const measurable_const
private theorem control_vonMisesRemainder_eq (hY : Integrable (fun z : 𝒲 × Bool × ℝ ↦ z.2.2) P₀)
    (hμ₀₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀₀ z.1) P₀)
    (h_prop : P₀[trtInd | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1)
    (h_out₀ : P₀[fun z ↦ (1 - trtInd z) * z.2.2 | covarSigma 𝒲] =ᵐ[P₀]
      fun z ↦ (1 - p₀ z.1) * μ₀₀ z.1) (hp_meas : Measurable p) (hμ₀_meas : Measurable μ₀)
    (hμ₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀ z.1) P₀)
    (hδ_pos : 0 < δ) (hδ₀ : ∀ᵐ z ∂P₀, p z.1 ≤ 1 - δ) : (∫ z, μ₀ z.1 ∂P₀) - (∫ z, μ₀₀ z.1 ∂P₀) +
        ∫ z, ((1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) + μ₀ z.1 - ∫ z', μ₀ z'.1 ∂P₀) ∂P₀ =
      ∫ z, ((p₀ z.1 - p z.1) / (1 - p z.1)) * (μ₀ z.1 - μ₀₀ z.1) ∂P₀ := by
  have hcov_le : covarSigma 𝒲 ≤ (inferInstance : MeasurableSpace (𝒲 × Bool × ℝ)) :=
    covarSigma_le_covarTrtSigma.trans covarTrtSigma_le
  let q : 𝒲 → ℝ := fun w ↦ 1 - p w; let ind₀ : 𝒲 × Bool × ℝ → ℝ := fun z ↦ 1 - trtInd z
  have hq_meas : Measurable q := measurable_const.sub hp_meas
  have hq_lb : ∀ᵐ z ∂P₀, δ ≤ q z.1 := hδ₀.mono fun z hz ↦ by dsimp [q]; linarith
  have h1_trt_int : Integrable ind₀ P₀ := (integrable_const (1 : ℝ)).mono'
    measurable_one_sub_trtInd.aestronglyMeasurable (Eventually.of_forall norm_one_sub_trtInd_le_one)
  have h_prop₀ : P₀[ind₀ | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ 1 - p₀ z.1 := by
    have htrt_int : Integrable (trtInd (𝒲 := 𝒲)) P₀ := (integrable_const (1 : ℝ)).mono'
      (Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
        measurable_const measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by rcases z with ⟨w, b, y⟩; cases b <;> norm_num)
    change P₀[(fun _ ↦ (1 : ℝ)) - trtInd | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ 1 - p₀ z.1
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) htrt_int (covarSigma 𝒲),
      h_prop] with z hsub hpz
    rw [hsub, Pi.sub_apply, condExp_const hcov_le (1 : ℝ), hpz]
  let gY : 𝒲 × Bool × ℝ → ℝ := fun z ↦ ind₀ z * z.2.2
  let w₁ : 𝒲 × Bool × ℝ → ℝ := fun z ↦ (q z.1)⁻¹
  let w₂ : 𝒲 × Bool × ℝ → ℝ := fun z ↦ (q z.1)⁻¹ * μ₀ z.1
  have hgY_int : Integrable gY P₀ := hY.bdd_mul measurable_one_sub_trtInd.aestronglyMeasurable
    (Eventually.of_forall norm_one_sub_trtInd_le_one)
  have hw_bd : ∀ᵐ z ∂P₀, ‖(q z.1)⁻¹ * ind₀ z‖ ≤ δ⁻¹ := hq_lb.mono fun z hz ↦ by
    rw [norm_mul, norm_inv, Real.norm_eq_abs (q z.1), abs_of_pos (hδ_pos.trans_le hz)]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (hδ_pos.trans_le hz).le)
      (norm_one_sub_trtInd_le_one z)).trans (inv_anti₀ hδ_pos hz)
  have hw_aesm : AEStronglyMeasurable (fun z : 𝒲 × Bool × ℝ ↦ (q z.1)⁻¹ * ind₀ z) P₀ :=
    ((hq_meas.inv.comp measurable_fst).mul measurable_one_sub_trtInd).aestronglyMeasurable
  have hw₁gY_int : Integrable (w₁ * gY) P₀ := (hY.bdd_mul (c := δ⁻¹) hw_aesm hw_bd).congr
    (Eventually.of_forall fun z ↦ by simp [w₁, gY, mul_assoc])
  have hw₂A_int : Integrable (w₂ * ind₀) P₀ := (hμ₀.bdd_mul (c := δ⁻¹) hw_aesm hw_bd).congr
    (Eventually.of_forall fun z ↦ by simp [w₂]; ring)
  have hce₁ : P₀[w₁ * gY | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ (q z.1)⁻¹ * ((1 - p₀ z.1) * μ₀₀ z.1) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      (hq_meas.inv.comp (comap_measurable Prod.fst)).stronglyMeasurable hw₁gY_int hgY_int,
      h_out₀] with z hz₁ hz₂
    change P₀[w₁ * gY | covarSigma 𝒲] z = (q z.1)⁻¹ * P₀[gY | covarSigma 𝒲] z at hz₁; rw [hz₁, hz₂]
  have hce₂ : P₀[w₂ * ind₀ | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ ((q z.1)⁻¹ * μ₀ z.1) * (1 - p₀ z.1) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      ((hq_meas.inv.mul hμ₀_meas).comp (comap_measurable Prod.fst)).stronglyMeasurable
      hw₂A_int h1_trt_int, h_prop₀] with z hz₁ hz₂
    change P₀[w₂ * ind₀ | covarSigma 𝒲] z =
      ((q z.1)⁻¹ * μ₀ z.1) * P₀[ind₀ | covarSigma 𝒲] z at hz₁; rw [hz₁, hz₂]
  have hquot_eq : (fun z : 𝒲 × Bool × ℝ ↦ (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1)) =
      w₁ * gY - w₂ * ind₀ := by ext z; simp [w₁, w₂, gY, q, ind₀, div_eq_mul_inv]; ring
  have hquot_int : Integrable
      (fun z : 𝒲 × Bool × ℝ ↦ (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1)) P₀ :=
    hquot_eq ▸ hw₁gY_int.sub hw₂A_int
  have hce : P₀[fun z : 𝒲 × Bool × ℝ ↦
      (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) | covarSigma 𝒲] =ᵐ[P₀]
      fun z ↦ -((1 - p₀ z.1) / (1 - p z.1)) * (μ₀ z.1 - μ₀₀ z.1) := by
    rw [hquot_eq]
    filter_upwards [condExp_sub hw₁gY_int hw₂A_int (covarSigma 𝒲), hce₁, hce₂] with z hsub hz₁ hz₂
    simp only [Pi.sub_apply] at hsub; rw [hsub, hz₁, hz₂]; dsimp [q]; ring
  set θ₀ := ∫ z, μ₀ z.1 ∂P₀
  have hrem_zero : ∫ z, (μ₀ z.1 - θ₀) ∂P₀ = 0 := by
    rw [integral_sub hμ₀ (integrable_const θ₀), integral_const, probReal_univ, one_smul, sub_self]
  have hscore_int : ∫ z, ((1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) + μ₀ z.1 - θ₀) ∂P₀ =
      ∫ z, -((1 - p₀ z.1) / (1 - p z.1)) * (μ₀ z.1 - μ₀₀ z.1) ∂P₀ := by
    have hsplit : (fun z : 𝒲 × Bool × ℝ ↦
        (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) + μ₀ z.1 - θ₀) =
        fun z ↦ (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) + (μ₀ z.1 - θ₀) := by ext z; ring
    have hg₁_int : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀ z.1 - θ₀) P₀ :=
      hμ₀.sub (integrable_const θ₀)
    rw [hsplit, integral_add hquot_int hg₁_int, hrem_zero, add_zero,
      ← integral_condExp hcov_le, integral_congr_ae hce]
  have hrhs_int : Integrable
      (fun z : 𝒲 × Bool × ℝ ↦ -((1 - p₀ z.1) / (1 - p z.1)) * (μ₀ z.1 - μ₀₀ z.1)) P₀ :=
    integrable_condExp.congr hce
  have hdiff_int : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀ z.1 - μ₀₀ z.1) P₀ := hμ₀.sub hμ₀₀
  rw [hscore_int, ← integral_sub hμ₀ hμ₀₀, ← integral_add hdiff_int hrhs_int]
  refine integral_congr_ae (hq_lb.mono fun z hz ↦ ?_)
  have hq_ne : 1 - p z.1 ≠ 0 := (hδ_pos.trans_le hz).ne'
  field_simp [hq_ne]; ring
/-- **Two-arm product-bias identity for `ateEfficientInfluence` (`\label{causal}`,
`EFusion.tex:268–272`)**. -/
theorem integral_ateEfficientInfluence_eq_product_bias
    (hY : Integrable (fun z : 𝒲 × Bool × ℝ ↦ z.2.2) P₀)
    (hμ₁₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₁₀ z.1) P₀)
    (hμ₀₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀₀ z.1) P₀)
    (h_prop : P₀[trtInd | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1)
    (h_out₁ : P₀[fun z ↦ trtInd z * z.2.2 | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1 * μ₁₀ z.1)
    (h_out₀ : P₀[fun z ↦ (1 - trtInd z) * z.2.2 | covarSigma 𝒲] =ᵐ[P₀]
      fun z ↦ (1 - p₀ z.1) * μ₀₀ z.1)
    (hp_meas : Measurable p) (hμ₁_meas : Measurable μ₁) (hμ₀_meas : Measurable μ₀)
    (hμ₁ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₁ z.1) P₀)
    (hμ₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀ z.1) P₀)
    (hδ_pos : 0 < δ) (hδ₁ : ∀ᵐ z ∂P₀, δ ≤ p z.1) (hδ₀ : ∀ᵐ z ∂P₀, p z.1 ≤ 1 - δ) :
    ∫ z, ateEfficientInfluence p μ₁ μ₀ (∫ z', (μ₁₀ z'.1 - μ₀₀ z'.1) ∂P₀) z ∂P₀ =
      (∫ z, ((p z.1 - p₀ z.1) / p z.1) * (μ₁ z.1 - μ₁₀ z.1) ∂P₀) -
        ∫ z, ((p₀ z.1 - p z.1) / (1 - p z.1)) * (μ₀ z.1 - μ₀₀ z.1) ∂P₀ := by
  set θ₁ := ∫ z, μ₁ z.1 ∂P₀; set θ₀ := ∫ z, μ₀ z.1 ∂P₀
  set θ₁₀ := ∫ z, μ₁₀ z.1 ∂P₀; set θ₀₀ := ∫ z, μ₀₀ z.1 ∂P₀
  have hτ₀ : (∫ z, (μ₁₀ z.1 - μ₀₀ z.1) ∂P₀) = θ₁₀ - θ₀₀ := integral_sub hμ₁₀ hμ₀₀
  have h1 := aipw_vonMisesRemainder_eq hY hμ₁₀ h_prop h_out₁ hp_meas hμ₁_meas hμ₁ hδ_pos hδ₁
  have h0 := control_vonMisesRemainder_eq hY hμ₀₀ h_prop h_out₀ hp_meas hμ₀_meas hμ₀ hδ_pos hδ₀
  let s₀ : 𝒲 × Bool × ℝ → ℝ := fun z ↦ (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1) + μ₀ z.1 - θ₀
  have hint₁ : Integrable (aipwScore p μ₁ θ₁) P₀ := integrable_aipwScore hY hp_meas hμ₁ hδ_pos hδ₁
  have hint₀ : Integrable s₀ P₀ := by
    have hq_lb : ∀ᵐ z ∂P₀, δ ≤ 1 - p z.1 := hδ₀.mono fun z hz ↦ by linarith
    have hq_int : Integrable (fun z : 𝒲 × Bool × ℝ ↦
        (1 - trtInd z) / (1 - p z.1) * (z.2.2 - μ₀ z.1)) P₀ := by
      refine (hY.sub hμ₀).bdd_mul (c := δ⁻¹) (measurable_one_sub_trtInd.div
          ((measurable_const.sub hp_meas).comp measurable_fst)).aestronglyMeasurable ?_
      filter_upwards [hq_lb] with z hz
      rw [norm_div, Real.norm_eq_abs (1 - p z.1), abs_of_pos (hδ_pos.trans_le hz), ← one_div]
      exact div_le_div₀ zero_le_one (norm_one_sub_trtInd_le_one z) hδ_pos hz
    exact (hq_int.add hμ₀).sub (integrable_const θ₀)
  have hint₁' : Integrable (fun z ↦ aipwScore p μ₁ θ₁ z + (θ₁ - θ₁₀)) P₀ :=
    hint₁.add (integrable_const (θ₁ - θ₁₀))
  have hint₀' : Integrable (fun z ↦ s₀ z + (θ₀ - θ₀₀)) P₀ := hint₀.add (integrable_const (θ₀ - θ₀₀))
  have hdecomp (z : 𝒲 × Bool × ℝ) : ateEfficientInfluence p μ₁ μ₀ (θ₁₀ - θ₀₀) z =
      (aipwScore p μ₁ θ₁ z + (θ₁ - θ₁₀)) - (s₀ z + (θ₀ - θ₀₀)) := by
    dsimp only [s₀]; simp only [ateEfficientInfluence_apply, aipwScore_apply]; ring
  rw [hτ₀]; simp_rw [hdecomp]
  rw [integral_sub hint₁' hint₀', integral_add hint₁ (integrable_const (θ₁ - θ₁₀)),
    integral_add hint₀ (integrable_const (θ₀ - θ₀₀)), integral_const, integral_const,
    probReal_univ, one_smul, one_smul]
  dsimp only [s₀]; linarith [h1, h0]
/-- **Propensity double robustness of `ateEfficientInfluence`**: if $p(X) = p_0(X)$ $P_0$-a.e.,
then $\int \phi_{\mathrm{eff}}(Z; \tau_0; p, \mu_1, \mu_0)\,dP_0 = 0$. -/
theorem integral_ateEfficientInfluence_eq_zero_of_propensity_ae_eq
    (hY : Integrable (fun z : 𝒲 × Bool × ℝ ↦ z.2.2) P₀)
    (hμ₁₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₁₀ z.1) P₀)
    (hμ₀₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀₀ z.1) P₀)
    (h_prop : P₀[trtInd | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1)
    (h_out₁ : P₀[fun z ↦ trtInd z * z.2.2 | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1 * μ₁₀ z.1)
    (h_out₀ : P₀[fun z ↦ (1 - trtInd z) * z.2.2 | covarSigma 𝒲] =ᵐ[P₀]
      fun z ↦ (1 - p₀ z.1) * μ₀₀ z.1)
    (hp_meas : Measurable p) (hμ₁_meas : Measurable μ₁) (hμ₀_meas : Measurable μ₀)
    (hμ₁ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₁ z.1) P₀)
    (hμ₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀ z.1) P₀)
    (hδ_pos : 0 < δ) (hδ₁ : ∀ᵐ z ∂P₀, δ ≤ p z.1) (hδ₀ : ∀ᵐ z ∂P₀, p z.1 ≤ 1 - δ)
    (hp_eq : (fun z : 𝒲 × Bool × ℝ ↦ p z.1) =ᵐ[P₀] fun z ↦ p₀ z.1) :
    ∫ z, ateEfficientInfluence p μ₁ μ₀ (∫ z', (μ₁₀ z'.1 - μ₀₀ z'.1) ∂P₀) z ∂P₀ = 0 := by
  rw [integral_ateEfficientInfluence_eq_product_bias hY hμ₁₀ hμ₀₀ h_prop h_out₁ h_out₀
    hp_meas hμ₁_meas hμ₀_meas hμ₁ hμ₀ hδ_pos hδ₁ hδ₀]
  have hz₁ : (fun z : 𝒲 × Bool × ℝ ↦ ((p z.1 - p₀ z.1) / p z.1) * (μ₁ z.1 - μ₁₀ z.1)) =ᵐ[P₀]
      fun _ ↦ (0 : ℝ) := by filter_upwards [hp_eq] with z hz; simp [hz]
  have hz₀ : (fun z : 𝒲 × Bool × ℝ ↦ ((p₀ z.1 - p z.1) / (1 - p z.1)) * (μ₀ z.1 - μ₀₀ z.1)) =ᵐ[P₀]
      fun _ ↦ (0 : ℝ) := by filter_upwards [hp_eq] with z hz; simp [hz]
  rw [integral_congr_ae hz₁, integral_congr_ae hz₀]; simp
/-- **Outcome double robustness of `ateEfficientInfluence`**: if $\mu_1(X) = \mu_{1,0}(X)$ and
$\mu_0(X) = \mu_{0,0}(X)$ $P_0$-a.e., then
$\int \phi_{\mathrm{eff}}(Z; \tau_0; p, \mu_1, \mu_0)\,dP_0 = 0$. -/
theorem integral_ateEfficientInfluence_eq_zero_of_outcome_ae_eq
    (hY : Integrable (fun z : 𝒲 × Bool × ℝ ↦ z.2.2) P₀)
    (hμ₁₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₁₀ z.1) P₀)
    (hμ₀₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀₀ z.1) P₀)
    (h_prop : P₀[trtInd | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1)
    (h_out₁ : P₀[fun z ↦ trtInd z * z.2.2 | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1 * μ₁₀ z.1)
    (h_out₀ : P₀[fun z ↦ (1 - trtInd z) * z.2.2 | covarSigma 𝒲] =ᵐ[P₀]
      fun z ↦ (1 - p₀ z.1) * μ₀₀ z.1)
    (hp_meas : Measurable p) (hμ₁_meas : Measurable μ₁) (hμ₀_meas : Measurable μ₀)
    (hμ₁ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₁ z.1) P₀)
    (hμ₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀ z.1) P₀)
    (hδ_pos : 0 < δ) (hδ₁ : ∀ᵐ z ∂P₀, δ ≤ p z.1) (hδ₀ : ∀ᵐ z ∂P₀, p z.1 ≤ 1 - δ)
    (hμ₁_eq : (fun z : 𝒲 × Bool × ℝ ↦ μ₁ z.1) =ᵐ[P₀] fun z ↦ μ₁₀ z.1)
    (hμ₀_eq : (fun z : 𝒲 × Bool × ℝ ↦ μ₀ z.1) =ᵐ[P₀] fun z ↦ μ₀₀ z.1) :
    ∫ z, ateEfficientInfluence p μ₁ μ₀ (∫ z', (μ₁₀ z'.1 - μ₀₀ z'.1) ∂P₀) z ∂P₀ = 0 := by
  rw [integral_ateEfficientInfluence_eq_product_bias hY hμ₁₀ hμ₀₀ h_prop h_out₁ h_out₀
    hp_meas hμ₁_meas hμ₀_meas hμ₁ hμ₀ hδ_pos hδ₁ hδ₀]
  have hz₁ : (fun z : 𝒲 × Bool × ℝ ↦ ((p z.1 - p₀ z.1) / p z.1) * (μ₁ z.1 - μ₁₀ z.1)) =ᵐ[P₀]
      fun _ ↦ (0 : ℝ) := by filter_upwards [hμ₁_eq] with z hz; simp [hz]
  have hz₀ : (fun z : 𝒲 × Bool × ℝ ↦ ((p₀ z.1 - p z.1) / (1 - p z.1)) * (μ₀ z.1 - μ₀₀ z.1)) =ᵐ[P₀]
      fun _ ↦ (0 : ℝ) := by filter_upwards [hμ₀_eq] with z hz; simp [hz]
  rw [integral_congr_ae hz₁, integral_congr_ae hz₀]; simp
/-- **Zero-mean property of the true causal ATE efficient influence function
(`\label{causal}`, `EFusion.tex:268–272`)**: at the true nuisances $(p_0, \mu_{1,0}, \mu_{0,0})$
and $\tau_0 = \int (\mu_{1,0}(X) - \mu_{0,0}(X))\,dP_0$,
$E\{\phi_{\mathrm{eff}}(Z; \tau_0)\} = 0$. -/
theorem integral_ateEfficientInfluence_true_eq_zero
    (hY : Integrable (fun z : 𝒲 × Bool × ℝ ↦ z.2.2) P₀)
    (hp₀_meas : Measurable p₀) (hμ₁₀_meas : Measurable μ₁₀) (hμ₀₀_meas : Measurable μ₀₀)
    (hμ₁₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₁₀ z.1) P₀)
    (hμ₀₀ : Integrable (fun z : 𝒲 × Bool × ℝ ↦ μ₀₀ z.1) P₀)
    (h_prop : P₀[trtInd | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1)
    (h_out₁ : P₀[fun z ↦ trtInd z * z.2.2 | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ p₀ z.1 * μ₁₀ z.1)
    (h_out₀ : P₀[fun z ↦ (1 - trtInd z) * z.2.2 | covarSigma 𝒲] =ᵐ[P₀]
      fun z ↦ (1 - p₀ z.1) * μ₀₀ z.1)
    (hδ_pos : 0 < δ) (hδ₁ : ∀ᵐ z ∂P₀, δ ≤ p₀ z.1) (hδ₀ : ∀ᵐ z ∂P₀, p₀ z.1 ≤ 1 - δ) :
    ∫ z, ateEfficientInfluence p₀ μ₁₀ μ₀₀ (∫ z', (μ₁₀ z'.1 - μ₀₀ z'.1) ∂P₀) z ∂P₀ = 0 :=
  integral_ateEfficientInfluence_eq_zero_of_propensity_ae_eq hY hμ₁₀ hμ₀₀ h_prop h_out₁ h_out₀
    hp₀_meas hμ₁₀_meas hμ₀₀_meas hμ₁₀ hμ₀₀ hδ_pos hδ₁ hδ₀ EventuallyEq.rfl
end CausalExample

end Papers.arxiv_2210_00200
