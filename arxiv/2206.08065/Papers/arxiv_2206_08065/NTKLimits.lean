module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v3), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08065.NTKJointTail
import PaperLib.Probability.CentralLimitTheorem.MultivariateStableAttraction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Joint and Full Large-Width NTK Limits (`lem_joint`, `grad_asy`)

This module formalizes Lemma `lem_joint` (`FFP_ntk.tex`, lines 873–950, with Erratum #2 corrected
pair `(rescaledNTKOne, rescaledNTKTwo)`) and Theorem 2 (`\label{grad_asy}`, `FFP_ntk.tex`, lines
337–366, 952–954, with Erratum #1 corrected spectral-measure constants in `ntkSpectralMeasureOne`
and `ntkSpectralMeasureTwo`) of Favaro, Fortini, and Peluchetti (`arXiv:2206.08065v3`).

## Main declarations

* `Papers.arxiv_2206_08065.lem_joint_lp`
* `Papers.arxiv_2206_08065.map_toLp_prod_multivariateStableMeasure`
* `Papers.arxiv_2206_08065.map_ofLp_multivariateStableMeasure_joint`
* `Papers.arxiv_2206_08065.lem_joint`
* `Papers.arxiv_2206_08065.multivariateStableMeasure_ntk_eq_conv`
* `Papers.arxiv_2206_08065.indepFun_fst_snd_prod_multivariateStableMeasure`
* `Papers.arxiv_2206_08065.grad_asy`
* `Papers.arxiv_2206_08065.ae_posSemidef_multivariateStableMeasure_ntk`

## Source correspondence

* Section 3.1 (`\label{grad_asy}`, lines 337–366) and Appendix B.2 (`\label{lem:joint}`, lines
  873–954): `lem_joint_lp`, `lem_joint`, `grad_asy`, `multivariateStableMeasure_ntk_eq_conv`,
  `indepFun_fst_snd_prod_multivariateStableMeasure`, `ae_posSemidef_multivariateStableMeasure_ntk`.

## Formalization Notes

* Lemma `\ref{lem:joint}` (line 876) prints `(\tilde H_m^{(1)}, \tilde H_m^{(1)})` instead of
  `(\tilde H_m^{(1)}, \tilde H_m^{(2)})`; `lem_joint` formalizes the true pair.
* Equations `\eqref{spectral_1}` and `\eqref{spectral2}` print leading constant `C_{α/2}` instead
  of `C_α / C_{α/2}` and `C_α / (2 * C_{α/2})`; `ntkSpectralMeasureOne` and
  `ntkSpectralMeasureTwo` formalize the exact constants.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
open scoped RealInnerProductSpace Topology Papers.arxiv_2206_08065

private lemma ofLp_sum_withLp_matrix_prod {k : ℕ} {m : ℕ}
    (f : Fin m → Matrix (Fin k) (Fin k) ℝ) (g : Fin m → Matrix (Fin k) (Fin k) ℝ) :
    ∑ i : Fin m, WithLp.toLp 2 (f i, g i) =
      WithLp.toLp 2 (∑ i : Fin m, f i, ∑ i : Fin m, g i) := by
  apply WithLp.ofLp_injective 2
  classical
  have hind : ∀ s : Finset (Fin m),
      WithLp.ofLp (∑ i ∈ s, WithLp.toLp 2 (f i, g i)) =
        (∑ i ∈ s, f i, ∑ i ∈ s, g i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp; rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, WithLp.ofLp_add, ih, Finset.sum_insert ha,
        Finset.sum_insert ha]
      rfl
  exact hind Finset.univ

/-- Joint weak convergence in the `L²`-product space `WithLp 2 (Matrix × Matrix)` to
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureJoint α X)`. -/
theorem lem_joint_lp {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    let _ : BorelSpace (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
      borelSpace_withLp_matrix_prod k
    let _ : SecondCountableTopology
        (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
      secondCountableTopology_withLp_matrix_prod k
    TendstoInDistribution
      (fun m ω ↦ WithLp.toLp 2
        (rescaledNTKOne α m X ((init m).W0 ω), rescaledNTKTwo α m X ((init m).W0 ω)))
      atTop id P (multivariateStableMeasure (α / 2) (ntkSpectralMeasureJoint α X)) := by
  intro _ _ _
  have hα2 : α / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let νw0 : Measure (EuclideanSpace ℝ (Fin d)) := canonicalFirstLayerLaw α d
  let _ : IsProbabilityMeasure νw0 := isProbabilityMeasure_canonicalFirstLayerLaw ⟨hα.1, hα.2.le⟩ d
  let Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := νw0.prod σS
  let _ : IsProbabilityMeasure Q := inferInstance
  let E := WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)
  let Z : EuclideanSpace ℝ (Fin d) × ℝ → E :=
    fun p ↦ WithLp.toLp 2 (ntkOneTerm X p.1 p.2, reluOuterMat X p.1)
  have hZ_meas : Measurable Z :=
    (WithLp.measurable_toLp 2 _).comp
      ((measurable_ntkOneTerm X).prodMk ((measurable_reluOuterMat X).comp measurable_fst))
  let μ : Measure E := Q.map Z
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  let ξ : ∀ m, Fin m → Ω m → E := fun m i ω ↦
    Z (((init m).W0 ω).w0 i, ((init m).W0 ω).w i)
  have hξ_indep : ∀ m, iIndepFun (ξ m) (P m) := fun m ↦
    (init m).iIndepFun_neurons.comp (fun _ ↦ Z) (fun _ ↦ hZ_meas)
  have hξ_law : ∀ m i, HasLaw (ξ m i) μ (P m) := fun m i ↦ by
    have hn := (init m).hasLaw_neuron i
    refine ⟨hZ_meas.comp_aemeasurable hn.aemeasurable, ?_⟩
    change (P m).map (Z ∘ fun ω ↦ (((init m).W0 ω).w0 i, ((init m).W0 ω).w i)) = Q.map Z
    rw [← hZ_meas.aemeasurable.map_map_of_aemeasurable hn.aemeasurable, hn.map_eq]
    simp only [canonicalFirstLayerLaw_def, νw0, σS, Q]
  have htail : HasMultivariateStableTail μ (α / 2) (ntkSpectralMeasureJoint α X) := by
    dsimp only [μ, Q, νw0, σS, Z]
    exact hasMultivariateStableTail_ntkJoint hα X
  have hsmul_inner_eq : ∀ (c : ℝ) (y : E),
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E
        (@WithLp.instProdInnerProductSpace ℝ (Matrix (Fin k) (Fin k) ℝ)
          (Matrix (Fin k) (Fin k) ℝ) _ _ _ _ _).toNormedSpace.toModule.toMulAction.toSMul)
        c y = c • y := fun c y ↦ by
    let S_inner : ℝ → E → E := @HSMul.hSMul ℝ E E (@instHSMul ℝ E
      (@WithLp.instProdInnerProductSpace ℝ (Matrix (Fin k) (Fin k) ℝ)
        (Matrix (Fin k) (Fin k) ℝ) _ _ _ _ _).toNormedSpace.toModule.toMulAction.toSMul)
    change S_inner c y = c • y
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have h1 : ⟪S_inner c y, S_inner c y - c • y⟫_ℝ = c * ⟪y, S_inner c y - c • y⟫_ℝ := by
      simpa [S_inner, conj_trivial] using (inner_smul_left (𝕜 := ℝ) y (S_inner c y - c • y) c)
    have h2 : ⟪c • y, S_inner c y - c • y⟫_ℝ = c * ⟪y, S_inner c y - c • y⟫_ℝ := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_smul]
      change ⟪c • y.ofLp.1, (S_inner c y - c • y).ofLp.1⟫_ℝ +
          ⟪c • y.ofLp.2, (S_inner c y - c • y).ofLp.2⟫_ℝ =
        c * (⟪y.ofLp.1, (S_inner c y - c • y).ofLp.1⟫_ℝ +
          ⟪y.ofLp.2, (S_inner c y - c • y).ofLp.2⟫_ℝ)
      rw [Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, mul_add]
      rfl
    rw [inner_sub_left, h1, h2, sub_self]
  have htail_inner :
      @HasMultivariateStableTail E
        (WithLp.instProdNormedAddCommGroup 2 (Matrix (Fin k) (Fin k) ℝ)
          (Matrix (Fin k) (Fin k) ℝ))
        (@WithLp.instProdInnerProductSpace ℝ (Matrix (Fin k) (Fin k) ℝ)
          (Matrix (Fin k) (Fin k) ℝ) _ _ _ _ _).toNormedSpace
        _ μ (α / 2) (ntkSpectralMeasureJoint α X) := by
    rw [@hasMultivariateStableTail_iff E
      (WithLp.instProdNormedAddCommGroup 2 (Matrix (Fin k) (Fin k) ℝ)
        (Matrix (Fin k) (Fin k) ℝ))
      (@WithLp.instProdInnerProductSpace ℝ (Matrix (Fin k) (Fin k) ℝ)
        (Matrix (Fin k) (Fin k) ℝ) _ _ _ _ _).toNormedSpace _]
    intro x hx B hBm hBf
    have horig := (hasMultivariateStableTail_iff _ _ _).mp htail hx hBm hBf
    refine horig.congr fun n ↦ ?_
    congr 2
    ext y
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ iff_of_eq (congrArg (· ∈ B) ?_)
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left]
    simp only [conj_trivial, inner_smul_left]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_smul]
    change ⟪‖y‖⁻¹ • y.ofLp.1, _⟫_ℝ + ⟪‖y‖⁻¹ • y.ofLp.2, _⟫_ℝ -
        ‖y‖⁻¹ * (⟪y.ofLp.1, _⟫_ℝ + ⟪y.ofLp.2, _⟫_ℝ) = 0
    rw [Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left]
    simp only [conj_trivial]
    ring
  have hclt := tendstoInDistribution_sum_inv_rpow_multivariateStable_of_lt_one
    hξ_indep hξ_law hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureJoint α X) htail_inner
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateStableMeasure (α / 2) (ntkSpectralMeasureJoint α X))
        (multivariateStableMeasure (α / 2) (ntkSpectralMeasureJoint α X)))
  refine hclt.congr (fun m ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [ξ, Z]
  rw [hsmul_inner_eq, ofLp_sum_withLp_matrix_prod, toLp_pair_smul]
  apply congrArg (WithLp.toLp 2)
  have hpow : -(1 / (α / 2)) = -(2 / α) := by ring
  refine Prod.ext ?_ ?_
  · ext j j'
    simp only [rescaledNTKOne_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hpow,
      ntkOneTerm_apply]
  · ext j j'
    simp only [rescaledNTKTwo_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hpow,
      reluOuterMat_apply]

private lemma multivariateStableExponent_map_inner_eq
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [MeasurableSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    {α : ℝ} (hα : 0 < α) (Γ : Measure E₁) {f : E₁ → E₂} (hf : Measurable f)
    (u : E₂) (v : E₁) (hinner : ∀ s : E₁, ⟪u, f s⟫_ℝ = ⟪v, s⟫_ℝ) :
    multivariateStableExponent α (Γ.map f) u = multivariateStableExponent α Γ v := by
  by_cases h1 : α = 1
  · simp only [multivariateStableExponent_def, h1, ↓reduceIte]
    congr 1
    have haesm : AEStronglyMeasurable
        (fun s : E₂ ↦ ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) *
          (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
            (Real.log |⟪u, s⟫_ℝ| : ℂ))) (Γ.map f) := by
      have hlog : Continuous (fun t : ℝ ↦ ((|t| : ℝ) : ℂ) *
          (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign t : ℂ) * (Real.log |t| : ℂ))) := by
        have heq : (fun t : ℝ ↦ ((|t| : ℝ) : ℂ) *
            (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign t : ℂ) * (Real.log |t| : ℂ))) =
            fun t : ℝ ↦ ((|t| : ℝ) : ℂ) +
              Complex.I * ((2 / Real.pi : ℝ) : ℂ) * ((t * Real.log |t| : ℝ) : ℂ) := by
          ext t
          by_cases ht : t = 0
          · simp [ht]
          · have hsign : |t| * Real.sign t = t := by
              rcases lt_or_gt_of_ne ht with h | h
              · rw [abs_of_neg h, Real.sign_of_neg h]; ring
              · rw [abs_of_pos h, Real.sign_of_pos h, mul_one]
            simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul]
            have hsc : ((|t| : ℝ) : ℂ) * (Real.sign t : ℂ) = (t : ℂ) := by
              rw [← Complex.ofReal_mul, hsign]
            linear_combination (Complex.I * (2 / (Real.pi : ℂ)) * (Real.log |t| : ℂ)) * hsc
        rw [heq]
        have hml : Continuous (fun t : ℝ ↦ t * Real.log |t|) := by
          simpa only [Real.log_abs] using Real.continuous_mul_log
        exact (Complex.continuous_ofReal.comp continuous_abs).add
          (continuous_const.mul (Complex.continuous_ofReal.comp hml))
      exact (hlog.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    rw [integral_map hf.aemeasurable haesm]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [hinner s]
  · simp only [multivariateStableExponent_def, h1, ↓reduceIte]
    congr 1
    have haesm : AEStronglyMeasurable
        (fun s : E₂ ↦ ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)))
        (Γ.map f) := by
      refine Measurable.aestronglyMeasurable ?_
      have hsign_meas : Measurable Real.sign := by
        have heq :
            Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
          ext r
          rcases lt_trichotomy r 0 with h | rfl | h
          · simp [h, Real.sign_of_neg h]
          · simp
          · simp [h, not_lt.mpr h.le, Real.sign_of_pos h]
        rw [heq]
        exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          (Measurable.ite (measurableSet_lt measurable_const measurable_id)
            measurable_const measurable_const)
      have hinn : Measurable (fun s : E₂ ↦ ⟪u, s⟫_ℝ) :=
        (continuous_const.inner continuous_id).measurable
      exact ((Complex.continuous_ofReal.comp
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.le))).measurable.comp hinn).mul
        (measurable_const.sub ((measurable_const.mul
          ((Complex.measurable_ofReal.comp hsign_meas).comp hinn)).mul measurable_const))
    rw [integral_map hf.aemeasurable haesm]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [hinner s]

/-- Pushforward of the independent product of marginal NTK limit laws under `WithLp.toLp 2` equals
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureJoint α X)`. -/
theorem map_toLp_prod_multivariateStableMeasure {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let _ : BorelSpace (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
      borelSpace_withLp_matrix_prod k
    let _ : SecondCountableTopology
        (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
      secondCountableTopology_withLp_matrix_prod k
    ((multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)).prod
        (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X))).map
      (WithLp.toLp 2) =
      multivariateStableMeasure (α / 2) (ntkSpectralMeasureJoint α X) := by
  intro _ _
  have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let E := WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)
  let μ₁ := multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)
  let μ₂ := multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)
  have _ : IsProbabilityMeasure ((μ₁.prod μ₂).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).mpr
      inferInstance
  refine eq_multivariateStableMeasure_of_charFun hα2
    (isAmbientSpectralMeasure_ntkSpectralMeasureJoint α X) fun u ↦ ?_
  let u₁ : Matrix (Fin k) (Fin k) ℝ := (WithLp.ofLp u).1
  let u₂ : Matrix (Fin k) (Fin k) ℝ := (WithLp.ofLp u).2
  have hcf_lhs : charFun ((μ₁.prod μ₂).map (WithLp.toLp 2)) u =
      charFun μ₁ u₁ * charFun μ₂ u₂ := by
    rw [charFun_apply]
    have haesm : AEStronglyMeasurable
        (fun x : E ↦ Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I))
        ((μ₁.prod μ₂).map (WithLp.toLp 2)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    rw [integral_map (WithLp.measurable_toLp 2 _).aemeasurable haesm]
    have hsplit : (fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ ↦
        Complex.exp ((⟪WithLp.toLp 2 p, u⟫_ℝ : ℂ) * Complex.I)) =
        fun p ↦ Complex.exp ((⟪p.1, u₁⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp ((⟪p.2, u₂⟫_ℝ : ℂ) * Complex.I) := by
      ext ⟨A, B⟩
      have hin : ⟪WithLp.toLp 2 (A, B), u⟫_ℝ = ⟪A, u₁⟫_ℝ + ⟪B, u₂⟫_ℝ :=
        WithLp.prod_inner_apply (WithLp.toLp 2 (A, B)) u
      rw [hin, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hsplit, MeasureTheory.integral_prod_mul
      (f := fun A : Matrix (Fin k) (Fin k) ℝ ↦ Complex.exp ((⟪A, u₁⟫_ℝ : ℂ) * Complex.I))
      (g := fun B : Matrix (Fin k) (Fin k) ℝ ↦ Complex.exp ((⟪B, u₂⟫_ℝ : ℂ) * Complex.I))]
    simp only [← charFun_apply]
  rw [hcf_lhs,
    charFun_multivariateStableMeasure hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureOne α X),
    charFun_multivariateStableMeasure hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X),
    ← Complex.exp_add]
  congr 1
  let F₁ : Matrix (Fin k) (Fin k) ℝ → E :=
    fun A ↦ WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ))
  let F₂ : Matrix (Fin k) (Fin k) ℝ → E :=
    fun B ↦ WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B)
  have isSpec_map : ∀ {Γ : Measure (Matrix (Fin k) (Fin k) ℝ)} (hΓ : IsAmbientSpectralMeasure Γ)
      (f : Matrix (Fin k) (Fin k) ℝ → E), Measurable f → (∀ x, ‖f x‖ = ‖x‖) →
      IsAmbientSpectralMeasure (Γ.map f) := fun {Γ} hΓ f hf_meas hf_norm ↦ by
    have := hΓ.isFiniteMeasure
    refine isAmbientSpectralMeasure_iff.mpr
      ⟨(Measure.isFiniteMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance, ?_⟩
    have hclosed : MeasurableSet (Metric.sphere (0 : E) 1)ᶜ :=
      (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet.compl
    rw [Measure.map_apply hf_meas hclosed]
    have hpre : f ⁻¹' (Metric.sphere (0 : E) 1)ᶜ =
        (Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1)ᶜ := by
      ext x; simp [hf_norm x]
    rw [hpre, hΓ.measure_compl_sphere]
  have hΓ₁ : IsAmbientSpectralMeasure ((ntkSpectralMeasureOne α X).map F₁) :=
    isSpec_map (isAmbientSpectralMeasure_ntkSpectralMeasureOne α X) F₁
      continuous_toLp_inl.measurable fun A ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          WithLp.prod_inner_apply]
        simp [F₁]
  have hΓ₂ : IsAmbientSpectralMeasure ((ntkSpectralMeasureTwo α X).map F₂) :=
    isSpec_map (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X) F₂
      continuous_toLp_inr.measurable fun B ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          WithLp.prod_inner_apply]
        simp [F₂]
  have hexp₁ : multivariateStableExponent (α / 2) ((ntkSpectralMeasureOne α X).map F₁) u =
      multivariateStableExponent (α / 2) (ntkSpectralMeasureOne α X) u₁ :=
    multivariateStableExponent_map_inner_eq hα2.1 _ continuous_toLp_inl.measurable u u₁
      fun A ↦ by rw [WithLp.prod_inner_apply]; simp [u₁]
  have hexp₂ : multivariateStableExponent (α / 2) ((ntkSpectralMeasureTwo α X).map F₂) u =
      multivariateStableExponent (α / 2) (ntkSpectralMeasureTwo α X) u₂ :=
    multivariateStableExponent_map_inner_eq hα2.1 _ continuous_toLp_inr.measurable u u₂
      fun B ↦ by rw [WithLp.prod_inner_apply]; simp [u₂]
  rw [ntkSpectralMeasureJoint_def, multivariateStableExponent_add hα2.1 hΓ₁ hΓ₂ u, hexp₁, hexp₂]

/-- Pushforward of `multivariateStableMeasure (α / 2) (ntkSpectralMeasureJoint α X)` under
`WithLp.ofLp` recovers the independent product of the marginal limiting laws. -/
theorem map_ofLp_multivariateStableMeasure_joint {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let _ : BorelSpace (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
      borelSpace_withLp_matrix_prod k
    let _ : SecondCountableTopology
        (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
      secondCountableTopology_withLp_matrix_prod k
    (multivariateStableMeasure (α / 2) (ntkSpectralMeasureJoint α X)).map WithLp.ofLp =
      (multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)).prod
        (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)) := by
  intro _ _
  have hcomp :
      (WithLp.ofLp ∘ WithLp.toLp 2 :
        Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ →
          Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) = id := rfl
  rw [← map_toLp_prod_multivariateStableMeasure hα X,
    Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _), hcomp,
    Measure.map_id]

private lemma tendstoInDistribution_target_map
    {ι F Ω' : Type*} {Ω : ι → Type*}
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ν : Measure F} [IsProbabilityMeasure ν]
    {X : ∀ i, Ω i → F} {g : Ω' → F} {l : Filter ι}
    (h : TendstoInDistribution X l g μ μ') (hmap : μ'.map g = ν) :
    TendstoInDistribution X l id μ ν where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    have hEq : (⟨ν.map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr
        inferInstance⟩ : ProbabilityMeasure F) =
        ⟨μ'.map g, (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).mpr
          inferInstance⟩ := by
      ext1
      simp [hmap]
    simpa only [hEq] using h.tendsto

/-- **Lemma `lem:joint`** (`FFP_ntk.tex`, lines 873–950, with Erratum #2 corrected pair): the joint
law of `(rescaledNTKOne α m X ((init m).W0 ω), rescaledNTKTwo α m X ((init m).W0 ω))` converges
weakly as `m → +∞` to the independent product of
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)` and
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)`. -/
theorem lem_joint {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    let _ : SecondCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℝ))
    TendstoInDistribution
      (fun m ω ↦ (rescaledNTKOne α m X ((init m).W0 ω),
        rescaledNTKTwo α m X ((init m).W0 ω)))
      atTop id P
      ((multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)).prod
        (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X))) := by
  intro _ _
  let _ : BorelSpace (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
    borelSpace_withLp_matrix_prod k
  let _ : SecondCountableTopology
      (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
    secondCountableTopology_withLp_matrix_prod k
  have hpush := (lem_joint_lp hα X init).continuous_comp (continuous_ofLp_matrix_prod k)
  exact (tendstoInDistribution_target_map hpush
    (map_ofLp_multivariateStableMeasure_joint hα X)).congr
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)

/-- Convolution identity for the full NTK limiting distribution:
`μ₁ ∗ μ₂ = multivariateStableMeasure (α / 2) (Γ₁* + Γ₂*)`. -/
theorem multivariateStableMeasure_ntk_eq_conv {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X) ∗
        multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X) =
      multivariateStableMeasure (α / 2)
        (ntkSpectralMeasureOne α X + ntkSpectralMeasureTwo α X) :=
  multivariateStableMeasure_conv ⟨half_pos hα.1, by linarith [hα.2]⟩
    (isAmbientSpectralMeasure_ntkSpectralMeasureOne α X)
      (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X)

/-- On the limiting product law `μ₁.prod μ₂` of Theorem `grad_asy` / Lemma `lem:joint`, the two
marginal random matrices `Prod.fst` and `Prod.snd` are stochastically independent. -/
theorem indepFun_fst_snd_prod_multivariateStableMeasure {d k : ℕ} {α : ℝ}
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let μ₁ := multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)
    let μ₂ := multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)
    IndepFun (Prod.fst : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ → _)
      Prod.snd (μ₁.prod μ₂) :=
  ProbabilityTheory.indepFun_prod measurable_id measurable_id

/-- **Theorem 2 (`grad_asy`)** (`FFP_ntk.tex`, lines 337–366, 952–954, with Erratum #1 corrected
leading constants in `ntkSpectralMeasureOne` and `ntkSpectralMeasureTwo`): the full rescaled NTK
matrix `rescaledNTK α m X ((init m).W0 ω)` converges weakly as `m → +∞` to
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X + ntkSpectralMeasureTwo α X)`. -/
theorem grad_asy {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    TendstoInDistribution
      (fun m ω ↦ rescaledNTK α m X ((init m).W0 ω))
      atTop id P
      (multivariateStableMeasure (α / 2)
        (ntkSpectralMeasureOne α X + ntkSpectralMeasureTwo α X)) := by
  intro _
  let _ : SecondCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℝ))
  have hcont_add : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ ↦
      p.1 + p.2) := continuous_add
  have hpush := (lem_joint hα X init).continuous_comp hcont_add
  have hmap : ((multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)).prod
        (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X))).map
      (fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ ↦ p.1 + p.2) =
      multivariateStableMeasure (α / 2)
        (ntkSpectralMeasureOne α X + ntkSpectralMeasureTwo α X) :=
    multivariateStableMeasure_ntk_eq_conv hα X
  exact (tendstoInDistribution_target_map hpush hmap).congr
    (fun m ↦ Eventually.of_forall fun ω ↦ by rw [rescaledNTK_def]; rfl)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Almost every sample from the limiting NTK distribution
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X + ntkSpectralMeasureTwo α X)` is
positive semi-definite. -/
theorem ae_posSemidef_multivariateStableMeasure_ntk {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ M ∂multivariateStableMeasure (α / 2)
        (ntkSpectralMeasureOne α X + ntkSpectralMeasureTwo α X),
      M.PosSemidef := by
  let _ : ∀ m, IsProbabilityMeasure (canonicalInitMeasure α d m) := fun m ↦
    isProbabilityMeasure_canonicalInitMeasure ⟨hα.1, hα.2.le⟩ d m
  exact ae_posSemidef_of_tendstoInDistribution
    (fun m ω ↦ posSemidef_rescaledNTK α m X ((canonicalInit ⟨hα.1, hα.2.le⟩ d m).W0 ω))
    (grad_asy hα X (fun m ↦ canonicalInit ⟨hα.1, hα.2.le⟩ d m))

end Papers.arxiv_2206_08065
