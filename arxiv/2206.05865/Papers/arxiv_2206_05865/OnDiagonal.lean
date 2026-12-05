module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05865.Defs
public import Papers.arxiv_2206_05865.Homogeneous
public import Papers.arxiv_2206_05865.TechnicalEstimates
public import Papers.arxiv_2206_05865.HomogeneousExamples
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 3: On-Diagonal Asymptotics (`arxiv-2206.05865`)

Formalization of Section 3 (and the Section 6 dual on-diagonal equality) of Randles–Saloff-Coste
(`arXiv:2206.05865`), *On-diagonal asymptotics for heat kernels of a class of inhomogeneous
partial differential operators*, proved under standard Lean axioms.

## Main declarations

- `onDiag_comp_shearMap`, `onDiag_eq_tilde`: shear-invariance of the on-diagonal heat kernel
  `φ(t) = H_P^t(0) = H_{P ∘ T}^t(0)`.
- `onDiag_smallTime_rep`, `onDiag_largeTime_rep`: scaled small-time and large-time integral
  representations of `φ(t)`.
- `integrable_exp_neg_mul_symbol`, `integrable_heatKernel_integrand`, `norm_heatKernel_le_onDiag`:
  integrability of the heat kernel integrand and the pointwise bound `‖H_P^t(x)‖ ≤ φ(t)`.
- `thm_onDiagonal`, `thm_onDiagonal_trace`: two-sided small-time and large-time on-diagonal
  asymptotics (Theorem 3.1 and Remark 3.2).
- `thm_trueAsymptotic_zero`, `thm_trueAsymptotic_atTop`, `thm_trueAsymptotic`: exact small-time
  and large-time limits when `{t^{E₁ - E₂}}` is contracting (Theorem 3.6).
- `integral_exp_neg_even_pow`, `integral_exp_neg_even_pow_fin1`: 1D Gamma evaluation for even
  powers.
- `motivatingFamilyP`, `motivatingP`, `example33_onDiagonal`, `example37_trueAsymptotic`,
  `motivatingP_onDiagonal`, `motivatingP_trueAsymptotic_zero`,
  `motivatingP_trueAsymptotic_atTop`, `motivatingP_p2p1Estimates`: Examples 3.3 and 3.7 and the
  motivating-example specialization of Lemma 3.5.
- `prop34_canonicalNMH_onDiagonal`: Example 3.4 and its proposition for canonical multivariate
  homogeneous shear maps.

## Source correspondence

- `InHomOnDiagEst_ArXiv.tex`: `thm:OnDiagonal` (L622–645, proof L786–864), `rmk:OrderTrace`
  (L646–655), `ex:OnDiagonalMotivatingExample` (L668–706), `ex:CanonicalNMHFollowUp` (L708–751),
  motivating-example specialization of `lem:P2P1Estimates` (L773–784), `thm:TrueAsymptotic`
  (L867–892), `ex:OnDiagonalMotivatingExampleTrueAsymptotics` (L894–915), and Section 6 dual
  equality (L1739).

## Formalization Notes

- At L702 (`ex:OnDiagonalMotivatingExample`), the displayed large-time branch `t^{-5/8}` prints
  the range `0 < t ≤ 1` in place of `t ≥ 1` (compare L689 and L705); we formalize the intended
  range `t ∈ Set.Ici 1`.
-/

namespace Papers.arxiv_2206_05865

open Filter MeasureTheory Topology

public section

/-! ### 1. Core representations, integrability, and Theorem 3.1 -/

section CoreRepresentations

private lemma volume_isAddHaarMeasure_prod {a b : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma integrable_exp_neg_mul_prod {a b : ℕ}
    {P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ}
    (hP : IsPositiveHomogeneous P) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => Real.exp (-ε * P ξ)) := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
    volume_isAddHaarMeasure_prod
  exact integrable_exp_neg_mul volume hP hε

private lemma integral_exp_neg_mul_pos_prod {a b : ℕ}
    {P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ}
    (hP : IsPositiveHomogeneous P) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ ξ, Real.exp (-ε * P ξ) := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
    volume_isAddHaarMeasure_prod
  exact integral_exp_neg_mul_pos volume hP hε

private lemma integrable_comp_oneParamGroup_iff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F]
    (G : V →L[ℝ] V) {t : ℝ} (ht : 0 < t) (f : V → F) :
    Integrable (fun ξ => f (oneParamGroup G t ξ)) μ ↔ Integrable f μ := by
  have hdet_pos : 0 < LinearMap.det (oneParamGroup G t).toLinearMap :=
    oneParamGroup_det_pos G ht
  have hdet_ne : LinearMap.det (oneParamGroup G t).toLinearMap ≠ 0 := hdet_pos.ne'
  let e : V ≃L[ℝ] V :=
    ((oneParamGroup G t).toLinearMap.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  have he_map : Measure.map e μ =
      ENNReal.ofReal |(LinearMap.det (oneParamGroup G t).toLinearMap)⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet_ne
  have hc_pos : 0 < |(LinearMap.det (oneParamGroup G t).toLinearMap)⁻¹| :=
    abs_pos.mpr (inv_ne_zero hdet_ne)
  have hc_ne0 : ENNReal.ofReal |(LinearMap.det (oneParamGroup G t).toLinearMap)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have h1 : Integrable (fun ξ => f (e.toHomeomorph.toMeasurableEquiv ξ)) μ ↔
      Integrable f (Measure.map e.toHomeomorph.toMeasurableEquiv μ) :=
    (e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integrable_map_iff).symm
  have hmap_eq : Measure.map e.toHomeomorph.toMeasurableEquiv μ = Measure.map e μ := rfl
  have hfun : (fun ξ => f (e.toHomeomorph.toMeasurableEquiv ξ)) =
      (fun ξ => f (oneParamGroup G t ξ)) := rfl
  rw [← hfun, h1, hmap_eq, he_map, integrable_smul_measure hc_ne0 ENNReal.ofReal_ne_top]

private lemma norm_heatKernel_integrand {a b : ℕ}
    (P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ)
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    ‖Complex.exp (-(t : ℂ) * (P ξ : ℂ)) *
        Complex.exp (-Complex.I * (prodInner x ξ : ℂ))‖ =
      Real.exp (-t * P ξ) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre1 : (-(t : ℂ) * (P ξ : ℂ)).re = -t * P ξ := by
    simp [Complex.mul_re]
  have hre2 : (-Complex.I * (prodInner x ξ : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre1, hre2, Real.exp_zero, mul_one]

/-- Precomposition with the measure-preserving shear map `shearMap Q` leaves the on-diagonal
heat kernel unchanged. -/
theorem onDiag_comp_shearMap {a b : ℕ}
    (P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ)
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hQ : Continuous Q) (t : ℝ) :
    onDiag (P ∘ shearMap Q) t = onDiag P t := by
  rw [onDiag_apply, onDiag_apply]
  congr 1
  have hcoe : ∀ p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
      (shearHomeomorph hQ).toMeasurableEquiv p = shearMap Q p :=
    fun p => shearHomeomorph_apply hQ p
  have hmp : MeasurePreserving (shearHomeomorph hQ).toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) volume := by
    have hfun : ((shearHomeomorph hQ).toMeasurableEquiv :
        EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → _) = shearMap Q :=
      funext hcoe
    rw [Measure.volume_eq_prod, hfun]
    exact shearMap_measurePreserving hQ volume volume
  have hint := hmp.integral_comp' (fun p => Real.exp (-t * P p))
  simp_rw [hcoe] at hint
  exact hint

/-- Dual on-diagonal identity `onDiag (P₁(η + Q ζ) + P₂ η) t = onDiag (P₁ η + P₂(η - Q ζ)) t`. -/
theorem onDiag_eq_tilde {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hQ : Continuous Q) (t : ℝ) :
    onDiag (fun p => P₁ (p.1 + Q p.2) + P₂ p.1) t =
      onDiag (fun p => P₁ p.1 + P₂ (p.1 - Q p.2)) t := by
  have hcomp :
      ((fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
          P₁ (p.1 + Q p.2) + P₂ p.1) ∘ shearMap Q) =
        fun p => P₁ p.1 + P₂ (p.1 - Q p.2) := by
    funext ⟨η, ζ⟩
    simp [shearMap_apply]
  rw [← hcomp, onDiag_comp_shearMap _ hQ t]

/-- Pointwise bound `‖H_P^t(x)‖ ≤ φ(t)` for any real-valued symbol `P`. -/
theorem norm_heatKernel_le_onDiag {a b : ℕ}
    (P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    ‖heatKernel (fun ξ => (P ξ : ℂ)) t x‖ ≤ onDiag P t := by
  rw [heatKernel_apply, onDiag_apply, norm_mul, norm_inv, norm_pow]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_pi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
  rw [hnorm_pi]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ ξ, Complex.exp (-(t : ℂ) * (P ξ : ℂ)) *
          Complex.exp (-Complex.I * (prodInner x ξ : ℂ))‖
      ≤ ∫ ξ, ‖Complex.exp (-(t : ℂ) * (P ξ : ℂ)) *
          Complex.exp (-Complex.I * (prodInner x ξ : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ, Real.exp (-t * P ξ) := by
        simp_rw [norm_heatKernel_integrand]

/-- Small-time scaled integral representation of the on-diagonal heat kernel. -/
theorem onDiag_smallTime_rep {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hcomm : Commute E₁ E₂)
    {t : ℝ} (ht : 0 < t) :
    onDiag (fun p => P₁ (p.1 + Q p.2) + P₂ p.1) t =
      ((2 * Real.pi) ^ (a + b))⁻¹ *
        t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) *
        ∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
          Real.exp (-(P₁ (oneParamGroup (E₁ - E₂) t ξ.1 + Q ξ.2) + P₂ ξ.1)) := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
    volume_isAddHaarMeasure_prod
  let G := E₂.prodMap F₁
  let f : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun ξ => Real.exp (-(P₁ (oneParamGroup (E₁ - E₂) t ξ.1 + Q ξ.2) + P₂ ξ.1))
  have hcomp : ∀ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
      f (oneParamGroup G t ξ) = Real.exp (-t * (P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1)) := by
    intro ξ
    dsimp only [f, G]
    rw [oneParamGroup_prodMap]
    dsimp only
    have hE12 : oneParamGroup (E₁ - E₂) t (oneParamGroup E₂ t ξ.1) =
        oneParamGroup E₁ t ξ.1 := by
      have hmul : oneParamGroup (E₁ - E₂) t * oneParamGroup E₂ t = oneParamGroup E₁ t := by
        rw [← oneParamGroup_add_of_commute (Commute.sub_left hcomm rfl) t, sub_add_cancel]
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
        congr_arg (fun L : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a) => L ξ.1) hmul
    rw [hE12, ← (isHomogeneousPair_iff.mp hHom₁) t ht ξ.2, ← map_add,
      ← (mem_expSet_iff.mp hE₁) t ht (ξ.1 + Q ξ.2),
      ← (mem_expSet_iff.mp hE₂) t ht ξ.1]
    congr 1
    ring
  have htr : LinearMap.trace ℝ _ G.toLinearMap = homOrder P₂ + homOrder (P₁ ∘ Q) := by
    change LinearMap.trace ℝ _ (E₂.toLinearMap.prodMap F₁.toLinearMap) = _
    rw [LinearMap.trace_prodMap', homOrder_eq_trace hP₂ hE₂, (comp_nmh hP₁ hQ hE₁ hHom₁).2.2]
  have hint := integral_comp_oneParamGroup (μ := (volume : Measure _)) G ht f
  simp_rw [hcomp] at hint
  rw [onDiag_apply, hint, htr, smul_eq_mul, mul_assoc]

/-- Large-time scaled integral representation of the on-diagonal heat kernel. -/
theorem onDiag_largeTime_rep {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂) (hcomm : Commute E₁ E₂)
    {t : ℝ} (ht : 0 < t) :
    onDiag (fun p => P₁ (p.1 + Q p.2) + P₂ p.1) t =
      ((2 * Real.pi) ^ (a + b))⁻¹ *
        t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) *
        ∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
          Real.exp (-(P₁ ξ.1 + P₂ (oneParamGroup (E₂ - E₁) t ξ.1 - Q ξ.2))) := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
    volume_isAddHaarMeasure_prod
  rw [onDiag_eq_tilde (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1 t]
  let G := E₁.prodMap F₂
  let f : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun ξ => Real.exp (-(P₁ ξ.1 + P₂ (oneParamGroup (E₂ - E₁) t ξ.1 - Q ξ.2)))
  have hcomp : ∀ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
      f (oneParamGroup G t ξ) = Real.exp (-t * (P₁ ξ.1 + P₂ (ξ.1 - Q ξ.2))) := by
    intro ξ
    dsimp only [f, G]
    rw [oneParamGroup_prodMap]
    dsimp only
    have hE21 : oneParamGroup (E₂ - E₁) t (oneParamGroup E₁ t ξ.1) =
        oneParamGroup E₂ t ξ.1 := by
      have hmul : oneParamGroup (E₂ - E₁) t * oneParamGroup E₁ t = oneParamGroup E₂ t := by
        rw [← oneParamGroup_add_of_commute (Commute.sub_left hcomm.symm rfl) t, sub_add_cancel]
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
        congr_arg (fun L : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a) => L ξ.1) hmul
    rw [hE21, ← (isHomogeneousPair_iff.mp hHom₂) t ht ξ.2, ← map_sub,
      ← (mem_expSet_iff.mp hE₁) t ht ξ.1,
      ← (mem_expSet_iff.mp hE₂) t ht (ξ.1 - Q ξ.2)]
    congr 1
    ring
  have htr : LinearMap.trace ℝ _ G.toLinearMap = homOrder P₁ + homOrder (P₂ ∘ (-Q)) := by
    change LinearMap.trace ℝ _ (E₁.toLinearMap.prodMap F₂.toLinearMap) = _
    have hneg : P₂ ∘ (-Q) = P₂ ∘ fun ζ => -Q ζ := rfl
    rw [LinearMap.trace_prodMap', homOrder_eq_trace hP₁ hE₁, hneg,
      (comp_neg_nmh hP₂ hQ hE₂ hHom₂).2.2]
  have hint := integral_comp_oneParamGroup (μ := (volume : Measure _)) G ht f
  simp_rw [hcomp] at hint
  rw [onDiag_apply, hint, htr, smul_eq_mul, mul_assoc]

/-- Exponential integrability of `ξ ↦ exp (-t * P ξ)` for all `t > 0`. -/
theorem integrable_exp_neg_mul_symbol {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hcomm : Commute E₁ E₂)
    (hne : IsNonExpanding (E₁ - E₂))
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Real.exp (-t * (P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1))) := by
  have hP₁Cont := (isPositiveHomogeneous_iff.mp hP₁).1
  have hP₂Cont := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hP₁_nn := (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₁).2.1).1
  have hP₂_nn := (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₂).2.1).1
  let s : ℝ := min t 1
  have hs_pos : 0 < s := lt_min ht zero_lt_one
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs_pos, min_le_right t 1⟩
  have hP₀ : IsPositiveHomogeneous
      (fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) => P₂ p.1 + (P₁ ∘ Q) p.2) :=
    hP₂.prod_add (comp_nmh hP₁ hQ hE₁ hHom₁).1
  obtain ⟨C, _, M, _, hC_pos, _, _, _, hsmall⟩ :=
    p2p1_smallTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne
  have hint_scaled : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        Real.exp (-(P₁ (oneParamGroup (E₁ - E₂) s ξ.1 + Q ξ.2) + P₂ ξ.1))) := by
    have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        Real.exp M * Real.exp (-C * (P₂ ξ.1 + (P₁ ∘ Q) ξ.2))) :=
      (integrable_exp_neg_mul_prod hP₀ hC_pos).const_mul (Real.exp M)
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        Real.exp (-(P₁ (oneParamGroup (E₁ - E₂) s ξ.1 + Q ξ.2) + P₂ ξ.1))) :=
      Real.continuous_exp.comp
        (((hP₁Cont.comp (((oneParamGroup (E₁ - E₂) s).continuous.comp continuous_fst).add
          (hQCont.comp continuous_snd))).add (hP₂Cont.comp continuous_fst)).neg)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlo := (hsmall (Q ξ.2) ξ.1 s hs_mem).1
    simp only [Function.comp_apply]
    linarith
  have hint_s : Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Real.exp (-s * (P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1))) := by
    have : (volume :
        Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
      volume_isAddHaarMeasure_prod
    have hcomp : (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        Real.exp (-(P₁ (oneParamGroup (E₁ - E₂) s (oneParamGroup (E₂.prodMap F₁) s ξ).1 +
            Q (oneParamGroup (E₂.prodMap F₁) s ξ).2) +
          P₂ (oneParamGroup (E₂.prodMap F₁) s ξ).1))) =
        fun ξ => Real.exp (-s * (P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1)) := by
      funext ξ
      rw [oneParamGroup_prodMap]
      dsimp only
      have hE12 : oneParamGroup (E₁ - E₂) s (oneParamGroup E₂ s ξ.1) =
          oneParamGroup E₁ s ξ.1 := by
        have hmul : oneParamGroup (E₁ - E₂) s * oneParamGroup E₂ s = oneParamGroup E₁ s := by
          rw [← oneParamGroup_add_of_commute (Commute.sub_left hcomm rfl) s, sub_add_cancel]
        simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
          congr_arg (fun L : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a) => L ξ.1) hmul
      rw [hE12, ← (isHomogeneousPair_iff.mp hHom₁) s hs_pos ξ.2, ← map_add,
        ← (mem_expSet_iff.mp hE₁) s hs_pos (ξ.1 + Q ξ.2),
        ← (mem_expSet_iff.mp hE₂) s hs_pos ξ.1]
      congr 1; ring
    rw [← hcomp]
    exact (integrable_comp_oneParamGroup_iff (E₂.prodMap F₁) hs_pos _).mpr hint_scaled
  have hcont_t : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Real.exp (-t * (P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1))) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((hP₁Cont.comp (continuous_fst.add
        (hQCont.comp continuous_snd))).add (hP₂Cont.comp continuous_fst)))
  refine hint_s.mono' hcont_t.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hP_nn : 0 ≤ P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 := add_nonneg (hP₁_nn _) (hP₂_nn _)
  have hst : s ≤ t := min_le_left t 1
  nlinarith

/-- Integrability of the complex heat kernel integrand for all `t > 0` and `x ∈ ℝ^a × ℝ^b`. -/
theorem integrable_heatKernel_integrand {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hcomm : Commute E₁ E₂)
    (hne : IsNonExpanding (E₁ - E₂))
    {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Complex.exp (-(t : ℂ) * ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (prodInner x ξ : ℂ))) := by
  have hP₁Cont := (isPositiveHomogeneous_iff.mp hP₁).1
  have hP₂Cont := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hPCont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1) :=
    (hP₁Cont.comp (continuous_fst.add (hQCont.comp continuous_snd))).add
      (hP₂Cont.comp continuous_fst)
  have hinnerCont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      prodInner x ξ) := by
    simp_rw [prodInner_apply]
    exact (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Complex.exp (-(t : ℂ) * ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (prodInner x ξ : ℂ))) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hPCont))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hinnerCont)))
  refine (integrable_exp_neg_mul_symbol hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm hne ht).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  exact (norm_heatKernel_integrand
    (fun p => P₁ (p.1 + Q p.2) + P₂ p.1) t x ξ).le

/-- Existence of the heat kernel and two-sided small-time and large-time on-diagonal
asymptotics for `P(η, ζ) = P₁(η + Q ζ) + P₂(η)`. -/
theorem thm_onDiagonal {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂)) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    (∀ t : ℝ, 0 < t → ∀ x, Integrable (fun ξ =>
        Complex.exp (-(t : ℂ) * (P ξ : ℂ)) *
          Complex.exp (-Complex.I * (prodInner x ξ : ℂ)))) ∧
      AsympEquivOn (onDiag P)
        (fun t => t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q)))) (Set.Ioc 0 1) ∧
      AsympEquivOn (onDiag P)
        (fun t => t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q))))) (Set.Ici 1) := by
  dsimp only
  have hP₁Cont := (isPositiveHomogeneous_iff.mp hP₁).1
  have hP₂Cont := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hc_pos : 0 < ((2 * Real.pi) ^ (a + b))⁻¹ := by positivity
  refine ⟨fun t ht x =>
    integrable_heatKernel_integrand hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm hne ht x, ?_, ?_⟩
  · -- Small-time asymptotics on `(0, 1]`
    let P₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₂ p.1 + (P₁ ∘ Q) p.2
    have hP₀ : IsPositiveHomogeneous P₀ := hP₂.prod_add (comp_nmh hP₁ hQ hE₁ hHom₁).1
    obtain ⟨C, C', M, M', hC_pos, hC'_pos, _, _, hsmall⟩ :=
      p2p1_smallTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne
    let I_lo : ℝ := Real.exp (-M') * ∫ ξ, Real.exp (-C' * P₀ ξ)
    let I_hi : ℝ := Real.exp M * ∫ ξ, Real.exp (-C * P₀ ξ)
    have hI_lo_pos : 0 < I_lo :=
      mul_pos (Real.exp_pos _) (integral_exp_neg_mul_pos_prod hP₀ hC'_pos)
    have hI_hi_pos : 0 < I_hi :=
      mul_pos (Real.exp_pos _) (integral_exp_neg_mul_pos_prod hP₀ hC_pos)
    rw [asympEquivOn_iff]
    refine ⟨((2 * Real.pi) ^ (a + b))⁻¹ * I_lo, ((2 * Real.pi) ^ (a + b))⁻¹ * I_hi,
      mul_pos hc_pos hI_lo_pos, mul_pos hc_pos hI_hi_pos, fun t ht => ?_⟩
    rw [onDiag_smallTime_rep hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm ht.1]
    let g : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => Real.exp (-(P₁ (oneParamGroup (E₁ - E₂) t ξ.1 + Q ξ.2) + P₂ ξ.1))
    have hdom_lo : Integrable (fun ξ => Real.exp (-M') * Real.exp (-C' * P₀ ξ)) :=
      (integrable_exp_neg_mul_prod hP₀ hC'_pos).const_mul _
    have hdom_hi : Integrable (fun ξ => Real.exp M * Real.exp (-C * P₀ ξ)) :=
      (integrable_exp_neg_mul_prod hP₀ hC_pos).const_mul _
    have hcont_mid : Continuous g :=
      Real.continuous_exp.comp
        (((hP₁Cont.comp (((oneParamGroup (E₁ - E₂) t).continuous.comp continuous_fst).add
          (hQCont.comp continuous_snd))).add (hP₂Cont.comp continuous_fst)).neg)
    have hle_lo : ∀ ξ, Real.exp (-M') * Real.exp (-C' * P₀ ξ) ≤ g ξ := fun ξ => by
      dsimp only [g]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hhi := (hsmall (Q ξ.2) ξ.1 t ht).2
      dsimp only [P₀, Function.comp_apply]
      linarith
    have hle_hi : ∀ ξ, g ξ ≤ Real.exp M * Real.exp (-C * P₀ ξ) := fun ξ => by
      dsimp only [g]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlo := (hsmall (Q ξ.2) ξ.1 t ht).1
      dsimp only [P₀, Function.comp_apply]
      linarith
    have hint_mid : Integrable g :=
      hdom_hi.mono' hcont_mid.aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle_hi ξ)
    have hInt_lo : I_lo ≤ ∫ ξ, g ξ := by
      dsimp only [I_lo]; rw [← integral_const_mul]; exact integral_mono hdom_lo hint_mid hle_lo
    have hInt_hi : (∫ ξ, g ξ) ≤ I_hi := by
      dsimp only [I_hi]; rw [← integral_const_mul]; exact integral_mono hint_mid hdom_hi hle_hi
    have hpow_pos : 0 < t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) :=
      Real.rpow_pos_of_pos ht.1 _
    change ((2 * Real.pi) ^ (a + b))⁻¹ * I_lo * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) ≤
        ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) * (∫ ξ, g ξ) ∧
      ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) * (∫ ξ, g ξ) ≤
        ((2 * Real.pi) ^ (a + b))⁻¹ * I_hi * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q)))
    constructor
    · calc ((2 * Real.pi) ^ (a + b))⁻¹ * I_lo * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q)))
          = ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) * I_lo := by
            ring
        _ ≤ ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) *
              ∫ ξ, g ξ := mul_le_mul_of_nonneg_left hInt_lo (mul_pos hc_pos hpow_pos).le
    · calc ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) * ∫ ξ, g ξ
          ≤ ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) * I_hi :=
            mul_le_mul_of_nonneg_left hInt_hi (mul_pos hc_pos hpow_pos).le
        _ = ((2 * Real.pi) ^ (a + b))⁻¹ * I_hi * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) := by
            ring
  · -- Large-time asymptotics on `[1, ∞)`
    let Q₁ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ p.1 + (P₁ ∘ fun ζ => -Q ζ) p.2
    let Q₂ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₂ p.1 + (P₂ ∘ fun ζ => -Q ζ) p.2
    have hQ₁ : IsPositiveHomogeneous Q₁ := hP₁.prod_add (comp_neg_nmh hP₁ hQ hE₁ hHom₁).1
    have hQ₂ : IsPositiveHomogeneous Q₂ := hP₂.prod_add (comp_neg_nmh hP₂ hQ hE₂ hHom₂).1
    obtain ⟨C, C', M, M', hC_pos, hC'_pos, _, _, hlarge⟩ :=
      p2p1_largeTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne
    let I_lo : ℝ := Real.exp (-M') * ∫ ξ, Real.exp (-C' * Q₂ ξ)
    let I_hi : ℝ := Real.exp M * ∫ ξ, Real.exp (-C * Q₁ ξ)
    have hI_lo_pos : 0 < I_lo :=
      mul_pos (Real.exp_pos _) (integral_exp_neg_mul_pos_prod hQ₂ hC'_pos)
    have hI_hi_pos : 0 < I_hi :=
      mul_pos (Real.exp_pos _) (integral_exp_neg_mul_pos_prod hQ₁ hC_pos)
    rw [asympEquivOn_iff]
    refine ⟨((2 * Real.pi) ^ (a + b))⁻¹ * I_lo, ((2 * Real.pi) ^ (a + b))⁻¹ * I_hi,
      mul_pos hc_pos hI_lo_pos, mul_pos hc_pos hI_hi_pos, fun t ht => ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have ht_inv_mem : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht_pos, inv_le_one_of_one_le₀ ht⟩
    rw [onDiag_largeTime_rep hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hcomm ht_pos]
    let g : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => Real.exp (-(P₁ ξ.1 + P₂ (oneParamGroup (E₂ - E₁) t ξ.1 - Q ξ.2)))
    have hgroup_eq : oneParamGroup (E₂ - E₁) t = oneParamGroup (E₁ - E₂) t⁻¹ := by
      rw [oneParamGroup_inv, neg_sub]
    have hdom_lo : Integrable (fun ξ => Real.exp (-M') * Real.exp (-C' * Q₂ ξ)) :=
      (integrable_exp_neg_mul_prod hQ₂ hC'_pos).const_mul _
    have hdom_hi : Integrable (fun ξ => Real.exp M * Real.exp (-C * Q₁ ξ)) :=
      (integrable_exp_neg_mul_prod hQ₁ hC_pos).const_mul _
    have hcont_mid : Continuous g :=
      Real.continuous_exp.comp
        (((hP₁Cont.comp continuous_fst).add
          (hP₂Cont.comp (((oneParamGroup (E₂ - E₁) t).continuous.comp continuous_fst).sub
            (hQCont.comp continuous_snd)))).neg)
    have hle_lo : ∀ ξ, Real.exp (-M') * Real.exp (-C' * Q₂ ξ) ≤ g ξ := fun ξ => by
      dsimp only [g]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hhi := (hlarge ξ.1 (-Q ξ.2) t⁻¹ ht_inv_mem).2
      rw [← sub_eq_add_neg, ← hgroup_eq] at hhi
      dsimp only [Q₂, Function.comp_apply]
      linarith
    have hle_hi : ∀ ξ, g ξ ≤ Real.exp M * Real.exp (-C * Q₁ ξ) := fun ξ => by
      dsimp only [g]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlo := (hlarge ξ.1 (-Q ξ.2) t⁻¹ ht_inv_mem).1
      rw [← sub_eq_add_neg, ← hgroup_eq] at hlo
      dsimp only [Q₁, Function.comp_apply]
      linarith
    have hint_mid : Integrable g :=
      hdom_hi.mono' hcont_mid.aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle_hi ξ)
    have hInt_lo : I_lo ≤ ∫ ξ, g ξ := by
      dsimp only [I_lo]; rw [← integral_const_mul]; exact integral_mono hdom_lo hint_mid hle_lo
    have hInt_hi : (∫ ξ, g ξ) ≤ I_hi := by
      dsimp only [I_hi]; rw [← integral_const_mul]; exact integral_mono hint_mid hdom_hi hle_hi
    have hpow_pos : 0 < t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) :=
      Real.rpow_pos_of_pos ht_pos _
    change ((2 * Real.pi) ^ (a + b))⁻¹ * I_lo * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) ≤
        ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) * (∫ ξ, g ξ) ∧
      ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) * (∫ ξ, g ξ) ≤
        ((2 * Real.pi) ^ (a + b))⁻¹ * I_hi * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q))))
    constructor
    · calc ((2 * Real.pi) ^ (a + b))⁻¹ * I_lo * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q))))
          = ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) * I_lo := by
            ring
        _ ≤ ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) *
              ∫ ξ, g ξ := mul_le_mul_of_nonneg_left hInt_lo (mul_pos hc_pos hpow_pos).le
    · calc ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) * ∫ ξ, g ξ
          ≤ ((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) * I_hi :=
            mul_le_mul_of_nonneg_left hInt_hi (mul_pos hc_pos hpow_pos).le
        _ = ((2 * Real.pi) ^ (a + b))⁻¹ * I_hi * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) := by
            ring

/-- On-diagonal asymptotics restated directly in terms of operator traces
`tr E₂ + tr F₁` and `tr E₁ + tr F₂`. -/
theorem thm_onDiagonal_trace {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂)) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    AsympEquivOn (onDiag P)
      (fun t => t ^ (-(LinearMap.trace ℝ _ E₂.toLinearMap +
        LinearMap.trace ℝ _ F₁.toLinearMap))) (Set.Ioc 0 1) ∧
    AsympEquivOn (onDiag P)
      (fun t => t ^ (-(LinearMap.trace ℝ _ E₁.toLinearMap +
        LinearMap.trace ℝ _ F₂.toLinearMap))) (Set.Ici 1) := by
  have h := thm_onDiagonal hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne
  have h1 : homOrder P₂ + homOrder (P₁ ∘ Q) =
      LinearMap.trace ℝ _ E₂.toLinearMap + LinearMap.trace ℝ _ F₁.toLinearMap := by
    rw [homOrder_eq_trace hP₂ hE₂, (comp_nmh hP₁ hQ hE₁ hHom₁).2.2]
  have h2 : homOrder P₁ + homOrder (P₂ ∘ (-Q)) =
      LinearMap.trace ℝ _ E₁.toLinearMap + LinearMap.trace ℝ _ F₂.toLinearMap := by
    have hneg : P₂ ∘ (-Q) = P₂ ∘ fun ζ => -Q ζ := rfl
    rw [homOrder_eq_trace hP₁ hE₁, hneg, (comp_neg_nmh hP₂ hQ hE₂ hHom₂).2.2]
  rw [h1, h2] at h
  exact ⟨h.2.1, h.2.2⟩

end CoreRepresentations

/-! ### 2. Exact small-time and large-time true asymptotics -/

section TrueAsymptotics

/-- Small-time true asymptotic limit: when `{t^{E₁ - E₂}}` is contracting,
`t^{μ₀} φ(t) → H_{P₀}^1(0) > 0` as `t → 0⁺`. -/
theorem thm_trueAsymptotic_zero {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hcomm : Commute E₁ E₂)
    (hc : IsContracting (E₁ - E₂)) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    let P₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (Q p.2) + P₂ p.1
    let μ₀ : ℝ := homOrder P₂ + homOrder (P₁ ∘ Q)
    Tendsto (fun t => t ^ μ₀ * onDiag P t) (𝓝[>] 0) (𝓝 (onDiag P₀ 1)) ∧
      0 < onDiag P₀ 1 := by
  dsimp only
  have hP₁Cont := (isPositiveHomogeneous_iff.mp hP₁).1
  have hP₂Cont := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  let P₀' : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun p => P₂ p.1 + (P₁ ∘ Q) p.2
  have hP₀' : IsPositiveHomogeneous P₀' := hP₂.prod_add (comp_nmh hP₁ hQ hE₁ hHom₁).1
  obtain ⟨C, _, M, _, hC_pos, _, _, _, hsmall⟩ :=
    p2p1_smallTime_est hP₁ hP₂ hE₁ hE₂ hcomm hc.isNonExpanding
  have hdom_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Real.exp M * Real.exp (-C * P₀' ξ)) :=
    (integrable_exp_neg_mul_prod hP₀' hC_pos).const_mul (Real.exp M)
  have hlim_int : Tendsto
      (fun t : ℝ => ∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
        Real.exp (-(P₁ (oneParamGroup (E₁ - E₂) t ξ.1 + Q ξ.2) + P₂ ξ.1)))
      (𝓝[>] 0)
      (𝓝 (∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
        Real.exp (-(P₁ (Q ξ.2) + P₂ ξ.1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => Real.exp M * Real.exp (-C * P₀' ξ)) ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun t => ?_
      exact (Real.continuous_exp.comp
        (((hP₁Cont.comp (((oneParamGroup (E₁ - E₂) t).continuous.comp continuous_fst).add
          (hQCont.comp continuous_snd))).add
            (hP₂Cont.comp continuous_fst)).neg)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlo := (hsmall (Q ξ.2) ξ.1 t ⟨ht.1, ht.2.le⟩).1
      dsimp only [P₀', Function.comp_apply]
      linarith
    · refine Eventually.of_forall fun ξ => ?_
      have h1 : Tendsto (fun t => oneParamGroup (E₁ - E₂) t ξ.1 + Q ξ.2) (𝓝[>] 0) (𝓝 (Q ξ.2)) := by
        simpa using (hc.tendsto_apply ξ.1).add tendsto_const_nhds
      have h2 := (hP₁Cont.continuousAt.tendsto.comp h1).add
        (tendsto_const_nhds (x := P₂ ξ.1))
      exact Real.continuous_exp.continuousAt.tendsto.comp h2.neg
  have hlim_scaled : Tendsto
      (fun t : ℝ => t ^ (homOrder P₂ + homOrder (P₁ ∘ Q)) *
        onDiag (fun p => P₁ (p.1 + Q p.2) + P₂ p.1) t)
      (𝓝[>] 0)
      (𝓝 (onDiag (fun p => P₁ (Q p.2) + P₂ p.1) 1)) := by
    have htarget : onDiag (fun p => P₁ (Q p.2) + P₂ p.1) 1 =
        ((2 * Real.pi) ^ (a + b))⁻¹ *
          ∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
            Real.exp (-(P₁ (Q ξ.2) + P₂ ξ.1)) := by
      simp [onDiag_apply]
    rw [htarget]
    refine (hlim_int.const_mul ((2 * Real.pi) ^ (a + b))⁻¹).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [onDiag_smallTime_rep hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm ht]
    have hpow : t ^ (homOrder P₂ + homOrder (P₁ ∘ Q)) *
        t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    let I : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
      Real.exp (-(P₁ (oneParamGroup (E₁ - E₂) t ξ.1 + Q ξ.2) + P₂ ξ.1))
    change ((2 * Real.pi) ^ (a + b))⁻¹ * I =
      t ^ (homOrder P₂ + homOrder (P₁ ∘ Q)) *
        (((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) * I)
    calc ((2 * Real.pi) ^ (a + b))⁻¹ * I
        = (t ^ (homOrder P₂ + homOrder (P₁ ∘ Q)) *
            t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q)))) *
            (((2 * Real.pi) ^ (a + b))⁻¹ * I) := by rw [hpow, one_mul]
      _ = t ^ (homOrder P₂ + homOrder (P₁ ∘ Q)) *
            (((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₂ + homOrder (P₁ ∘ Q))) * I) := by
          ring
  refine ⟨hlim_scaled, ?_⟩
  rw [onDiag_apply]
  have hcomm_add : ∀ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
      P₁ (Q ξ.2) + P₂ ξ.1 = P₀' ξ := fun ξ => add_comm _ _
  simp_rw [hcomm_add]
  exact mul_pos (by positivity) (integral_exp_neg_mul_pos_prod hP₀' zero_lt_one)

/-- Large-time true asymptotic limit: when `{t^{E₁ - E₂}}` is contracting,
`t^{μ_∞} φ(t) → H_{P_∞}^1(0) > 0` as `t → ∞`. -/
theorem thm_trueAsymptotic_atTop {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hc : IsContracting (E₁ - E₂)) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    let P_inf : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ p.1 + P₂ (-Q p.2)
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    Tendsto (fun t => t ^ μ_inf * onDiag P t) atTop (𝓝 (onDiag P_inf 1)) ∧
      0 < onDiag P_inf 1 := by
  dsimp only
  have hP₁Cont := (isPositiveHomogeneous_iff.mp hP₁).1
  have hP₂Cont := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  let Q₁ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun p => P₁ p.1 + (P₁ ∘ fun ζ => -Q ζ) p.2
  have hQ₁ : IsPositiveHomogeneous Q₁ := hP₁.prod_add (comp_neg_nmh hP₁ hQ hE₁ hHom₁).1
  have hP_inf : IsPositiveHomogeneous
      (fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) => P₁ p.1 + P₂ (-Q p.2)) :=
    hP₁.prod_add (comp_neg_nmh hP₂ hQ hE₂ hHom₂).1
  obtain ⟨C, _, M, _, hC_pos, _, _, _, hlarge⟩ :=
    p2p1_largeTime_est hP₁ hP₂ hE₁ hE₂ hcomm hc.isNonExpanding
  have hdom_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Real.exp M * Real.exp (-C * Q₁ ξ)) :=
    (integrable_exp_neg_mul_prod hQ₁ hC_pos).const_mul (Real.exp M)
  have hlim_int : Tendsto
      (fun t : ℝ => ∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
        Real.exp (-(P₁ ξ.1 + P₂ (oneParamGroup (E₂ - E₁) t ξ.1 - Q ξ.2))))
      atTop
      (𝓝 (∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
        Real.exp (-(P₁ ξ.1 + P₂ (-Q ξ.2))))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => Real.exp M * Real.exp (-C * Q₁ ξ)) ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun t => ?_
      exact (Real.continuous_exp.comp
        (((hP₁Cont.comp continuous_fst).add
          (hP₂Cont.comp (((oneParamGroup (E₂ - E₁) t).continuous.comp continuous_fst).sub
            (hQCont.comp continuous_snd)))).neg)).aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have ht_inv_mem : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht_pos, inv_le_one_of_one_le₀ ht⟩
      have hgroup_eq : oneParamGroup (E₂ - E₁) t = oneParamGroup (E₁ - E₂) t⁻¹ := by
        rw [oneParamGroup_inv, neg_sub]
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlo := (hlarge ξ.1 (-Q ξ.2) t⁻¹ ht_inv_mem).1
      rw [← sub_eq_add_neg, ← hgroup_eq] at hlo
      dsimp only [Q₁, Function.comp_apply]
      linarith
    · refine Eventually.of_forall fun ξ => ?_
      have hgroup_lim : Tendsto (fun t : ℝ => oneParamGroup (E₂ - E₁) t ξ.1) atTop (𝓝 0) := by
        have heq : (fun t : ℝ => oneParamGroup (E₂ - E₁) t ξ.1) =
            fun t => oneParamGroup (E₁ - E₂) t⁻¹ ξ.1 := by
          funext t; rw [oneParamGroup_inv, neg_sub]
        rw [heq]
        exact (hc.tendsto_apply ξ.1).comp tendsto_inv_atTop_nhdsGT_zero
      have h1 : Tendsto (fun t => oneParamGroup (E₂ - E₁) t ξ.1 - Q ξ.2)
          atTop (𝓝 (-Q ξ.2)) := by
        simpa using hgroup_lim.sub tendsto_const_nhds
      have h2 := (tendsto_const_nhds (x := P₁ ξ.1)).add
        (hP₂Cont.continuousAt.tendsto.comp h1)
      exact Real.continuous_exp.continuousAt.tendsto.comp h2.neg
  have hlim_scaled : Tendsto
      (fun t : ℝ => t ^ (homOrder P₁ + homOrder (P₂ ∘ (-Q))) *
        onDiag (fun p => P₁ (p.1 + Q p.2) + P₂ p.1) t)
      atTop
      (𝓝 (onDiag (fun p => P₁ p.1 + P₂ (-Q p.2)) 1)) := by
    have htarget : onDiag (fun p => P₁ p.1 + P₂ (-Q p.2)) 1 =
        ((2 * Real.pi) ^ (a + b))⁻¹ *
          ∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
            Real.exp (-(P₁ ξ.1 + P₂ (-Q ξ.2))) := by
      simp [onDiag_apply]
    rw [htarget]
    refine (hlim_int.const_mul ((2 * Real.pi) ^ (a + b))⁻¹).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [onDiag_largeTime_rep hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hcomm ht]
    have hpow : t ^ (homOrder P₁ + homOrder (P₂ ∘ (-Q))) *
        t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    let I : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
      Real.exp (-(P₁ ξ.1 + P₂ (oneParamGroup (E₂ - E₁) t ξ.1 - Q ξ.2)))
    change ((2 * Real.pi) ^ (a + b))⁻¹ * I =
      t ^ (homOrder P₁ + homOrder (P₂ ∘ (-Q))) *
        (((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) * I)
    calc ((2 * Real.pi) ^ (a + b))⁻¹ * I
        = (t ^ (homOrder P₁ + homOrder (P₂ ∘ (-Q))) *
            t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q))))) *
            (((2 * Real.pi) ^ (a + b))⁻¹ * I) := by rw [hpow, one_mul]
      _ = t ^ (homOrder P₁ + homOrder (P₂ ∘ (-Q))) *
            (((2 * Real.pi) ^ (a + b))⁻¹ * t ^ (-(homOrder P₁ + homOrder (P₂ ∘ (-Q)))) * I) := by
          ring
  refine ⟨hlim_scaled, ?_⟩
  rw [onDiag_apply]
  exact mul_pos (by positivity) (integral_exp_neg_mul_pos_prod hP_inf zero_lt_one)

/-- Combined small-time and large-time true asymptotics when `{t^{E₁ - E₂}}` is contracting. -/
theorem thm_trueAsymptotic {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hc : IsContracting (E₁ - E₂)) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    let P₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (Q p.2) + P₂ p.1
    let P_inf : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ p.1 + P₂ (-Q p.2)
    let μ₀ : ℝ := homOrder P₂ + homOrder (P₁ ∘ Q)
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    Tendsto (fun t => t ^ μ₀ * onDiag P t) (𝓝[>] 0) (𝓝 (onDiag P₀ 1)) ∧
      0 < onDiag P₀ 1 ∧
      Tendsto (fun t => t ^ μ_inf * onDiag P t) atTop (𝓝 (onDiag P_inf 1)) ∧
      0 < onDiag P_inf 1 := by
  have h0 := thm_trueAsymptotic_zero hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm hc
  have hinf := thm_trueAsymptotic_atTop hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc
  exact ⟨h0.1, h0.2, hinf.1, hinf.2⟩

end TrueAsymptotics

/-! ### 3. Section 3 examples and Gamma-integral helper -/

section Examples

private lemma isPositiveHomogeneous_even_pow_real {k : ℕ} (hk : 0 < k) (hk_even : Even k) :
    IsPositiveHomogeneous (fun x : ℝ => x ^ k) ∧
      (k : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ ∈ ExpSet (fun x : ℝ => x ^ k) := by
  have hE : (k : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ ∈ ExpSet (fun x : ℝ => x ^ k) := by
    rw [mem_expSet_iff]
    intro t ht x
    rw [oneParamGroup_smul_id (k : ℝ)⁻¹ ht x, smul_eq_mul, mul_pow,
      ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  refine ⟨isPositiveHomogeneous_iff.mpr ⟨continuous_pow k, ?_,
    (k : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ, hE,
    isContracting_smul_id (inv_pos.mpr (Nat.cast_pos.mpr hk))⟩, hE⟩
  rw [isPositiveDefinite_iff]
  exact ⟨fun x => hk_even.pow_nonneg x, fun x => pow_eq_zero_iff hk.ne'⟩

/-- 1D power-exponential Gamma integral: for even `k > 0`,
`∫ x : ℝ, exp (-x^k) = 2 * Γ(1 + 1/k)`. -/
theorem integral_exp_neg_even_pow {k : ℕ} (hk : 0 < k) (hk_even : Even k) :
    ∫ x : ℝ, Real.exp (-(x ^ k)) = 2 * Real.Gamma (1 + (k : ℝ)⁻¹) := by
  obtain ⟨hP, hE⟩ := isPositiveHomogeneous_even_pow_real hk hk_even
  have hord : homOrder (fun x : ℝ => x ^ k) = (k : ℝ)⁻¹ := by
    rw [homOrder_eq_trace hP hE]
    simp [ContinuousLinearMap.toLinearMap_smul, LinearMap.trace_id]
  have hball : unitBall (fun x : ℝ => x ^ k) = Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp only [mem_unitBall_iff, Set.mem_Ioo, ← abs_lt]
    rw [← hk_even.pow_abs x]
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have : (1 : ℝ) ≤ |x| ^ k := one_le_pow₀ hge
      linarith
    · intro hlt
      exact pow_lt_one₀ (abs_nonneg x) hlt hk.ne'
  have hvol : volume.real (unitBall (fun x : ℝ => x ^ k)) = 2 := by
    rw [hball, Measure.real, Real.volume_Ioo]
    norm_num
  rw [integral_exp_neg volume hP, hvol, hord, add_comm]

/-- Euclidean `Fin 1` version of `integral_exp_neg_even_pow`. -/
theorem integral_exp_neg_even_pow_fin1 {k : ℕ} (hk : 0 < k) (hk_even : Even k) :
    ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-((x 0) ^ k)) =
      2 * Real.Gamma (1 + (k : ℝ)⁻¹) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have heq : ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-((x 0) ^ k)) =
      ∫ y : ℝ, Real.exp (-(y ^ k)) := by
    simpa [e] using hmp.integral_comp' (fun y : ℝ => Real.exp (-(y ^ k)))
  rw [heq, integral_exp_neg_even_pow hk hk_even]

/-- Two-parameter motivating symbol family `P(η, ζ) = (η + ζ^p)^q + η^l` on `ℝ^1 × ℝ^1`. -/
def motivatingFamilyP (q l p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (ξ.1 0 + (ξ.2 0) ^ p) ^ q + (ξ.1 0) ^ l

theorem motivatingFamilyP_def (q l p : ℕ) :
    motivatingFamilyP q l p =
      fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        (ξ.1 0 + (ξ.2 0) ^ p) ^ q + (ξ.1 0) ^ l := by rfl

@[simp]
theorem motivatingFamilyP_apply (q l p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    motivatingFamilyP q l p ξ = (ξ.1 0 + (ξ.2 0) ^ p) ^ q + (ξ.1 0) ^ l := by rfl

/-- The motivating symbol `P(η, ζ) = (η + ζ^2)^2 + η^4` on `ℝ^1 × ℝ^1`. -/
def motivatingP (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (ξ.1 0 + (ξ.2 0) ^ 2) ^ 2 + (ξ.1 0) ^ 4

theorem motivatingP_def :
    motivatingP = fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (ξ.1 0 + (ξ.2 0) ^ 2) ^ 2 + (ξ.1 0) ^ 4 := by rfl

@[simp]
theorem motivatingP_apply (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    motivatingP ξ = (ξ.1 0 + (ξ.2 0) ^ 2) ^ 2 + (ξ.1 0) ^ 4 := by rfl

private lemma isPositiveHomogeneous_even_pow_fin1 {k : ℕ} (hk : 0 < k) (hk_even : Even k) :
    IsPositiveHomogeneous (fun η : EuclideanSpace ℝ (Fin 1) => (η 0) ^ k) ∧
      diagCLM (fun _ : Fin 1 => (k : ℝ)⁻¹) ∈
        ExpSet (fun η : EuclideanSpace ℝ (Fin 1) => (η 0) ^ k) := by
  have hE : diagCLM (fun _ : Fin 1 => (k : ℝ)⁻¹) ∈
      ExpSet (fun η : EuclideanSpace ℝ (Fin 1) => (η 0) ^ k) := by
    rw [mem_expSet_iff]
    intro t ht η
    rw [oneParamGroup_diagCLM _ ht η 0, mul_pow, ← Real.rpow_natCast (t ^ _),
      ← Real.rpow_mul ht.le, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  refine ⟨isPositiveHomogeneous_iff.mpr
    ⟨((EuclideanSpace.proj (0 : Fin 1)).continuous).pow k, ?_,
      diagCLM (fun _ : Fin 1 => (k : ℝ)⁻¹), hE,
      isContracting_diagCLM fun _ => inv_pos.mpr (Nat.cast_pos.mpr hk)⟩, hE⟩
  rw [isPositiveDefinite_iff]
  refine ⟨fun η => hk_even.pow_nonneg (η 0), fun η => ?_⟩
  rw [pow_eq_zero_iff hk.ne']
  exact ⟨fun h0 => by ext i; fin_cases i; exact h0, fun h0 => by rw [h0]; rfl⟩

private lemma isHomogeneousPair_pow_fin1 {k p : ℕ} (hp : 0 < p) :
    IsHomogeneousPair
      (canonicalNMH (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => p))
      (diagCLM (fun _ : Fin 1 => (k : ℝ)⁻¹))
      (diagCLM (fun _ : Fin 1 => ((k * p : ℕ) : ℝ)⁻¹)) := by
  rw [isHomogeneousPair_iff]
  intro t ht ζ
  ext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  rw [oneParamGroup_diagCLM _ ht _ 0, canonicalNMH_apply, canonicalNMH_apply,
    oneParamGroup_diagCLM _ ht ζ 0, mul_pow, ← Real.rpow_natCast (t ^ _),
    ← Real.rpow_mul ht.le]
  congr 2
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  push_cast
  field_simp [hp_ne]

/-- On-diagonal asymptotics for `P(η, ζ) = (η + ζ^p)^q + η^l` with even `0 < q ≤ l` and
`p > 0`. -/
theorem example33_onDiagonal {q l p : ℕ} (hq_even : Even q) (hl_even : Even l)
    (hq_pos : 0 < q) (hql : q ≤ l) (hp_pos : 0 < p) :
    AsympEquivOn (onDiag (motivatingFamilyP q l p))
      (fun t => t ^ (-((l : ℝ)⁻¹ + ((q * p : ℕ) : ℝ)⁻¹))) (Set.Ioc 0 1) ∧
    AsympEquivOn (onDiag (motivatingFamilyP q l p))
      (fun t => t ^ (-((q : ℝ)⁻¹ + ((l * p : ℕ) : ℝ)⁻¹))) (Set.Ici 1) := by
  have hl_pos : 0 < l := lt_of_lt_of_le hq_pos hql
  let P₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ q
  let P₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ l
  let Q := canonicalNMH (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => p)
  obtain ⟨hP₁, hE₁⟩ := isPositiveHomogeneous_even_pow_fin1 hq_pos hq_even
  obtain ⟨hP₂, hE₂⟩ := isPositiveHomogeneous_even_pow_fin1 hl_pos hl_even
  have hQ : IsNondegenerateMultivariateHomogeneous Q :=
    isNondegenerateMultivariateHomogeneous_canonicalNMH
      (fun j => ⟨0, Subsingleton.elim _ _⟩) (fun _ => hp_pos)
  have hHom₁ := isHomogeneousPair_pow_fin1 (k := q) hp_pos
  have hHom₂ := isHomogeneousPair_pow_fin1 (k := l) hp_pos
  have hcomm := commute_diagCLM (fun _ : Fin 1 => (q : ℝ)⁻¹) (fun _ : Fin 1 => (l : ℝ)⁻¹)
  have hne : IsNonExpanding
      (diagCLM (fun _ : Fin 1 => (q : ℝ)⁻¹) - diagCLM (fun _ : Fin 1 => (l : ℝ)⁻¹)) := by
    rw [← diagCLM_sub]
    refine isNonExpanding_diagCLM fun _ => ?_
    change 0 ≤ (q : ℝ)⁻¹ - (l : ℝ)⁻¹
    have hql' : (q : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hql
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    exact sub_nonneg.mpr (inv_anti₀ hq_rpos hql')
  have hres := thm_onDiagonal_trace hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne
  have hPeq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      P₁ (p.1 + Q p.2) + P₂ p.1) = motivatingFamilyP q l p := by
    funext ξ; simp [P₁, P₂, Q]
  rw [hPeq, trace_diagCLM, trace_diagCLM, trace_diagCLM, trace_diagCLM] at hres
  simpa using hres

/-- Exact small-time and large-time true asymptotic limits for `P(η, ζ) = (η + ζ^p)^q + η^l` when
`q < l`. -/
theorem example37_trueAsymptotic {q l p : ℕ} (hq_even : Even q) (hl_even : Even l)
    (hq_pos : 0 < q) (hql : q < l) (hp_pos : 0 < p) :
    Tendsto
      (fun t => t ^ ((l : ℝ)⁻¹ + ((q * p : ℕ) : ℝ)⁻¹) * onDiag (motivatingFamilyP q l p) t)
      (𝓝[>] 0)
      (𝓝 (1 / Real.pi ^ 2 * Real.Gamma (1 + ((q * p : ℕ) : ℝ)⁻¹) *
        Real.Gamma (1 + (l : ℝ)⁻¹))) ∧
    Tendsto
      (fun t => t ^ ((q : ℝ)⁻¹ + ((l * p : ℕ) : ℝ)⁻¹) * onDiag (motivatingFamilyP q l p) t)
      atTop
      (𝓝 (1 / Real.pi ^ 2 * Real.Gamma (1 + (q : ℝ)⁻¹) *
        Real.Gamma (1 + ((l * p : ℕ) : ℝ)⁻¹))) := by
  have hl_pos : 0 < l := lt_trans hq_pos hql
  let P₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ q
  let P₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ l
  let Q := canonicalNMH (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => p)
  obtain ⟨hP₁, hE₁⟩ := isPositiveHomogeneous_even_pow_fin1 hq_pos hq_even
  obtain ⟨hP₂, hE₂⟩ := isPositiveHomogeneous_even_pow_fin1 hl_pos hl_even
  have hQ : IsNondegenerateMultivariateHomogeneous Q :=
    isNondegenerateMultivariateHomogeneous_canonicalNMH
      (fun j => ⟨0, Subsingleton.elim _ _⟩) (fun _ => hp_pos)
  have hHom₁ := isHomogeneousPair_pow_fin1 (k := q) hp_pos
  have hHom₂ := isHomogeneousPair_pow_fin1 (k := l) hp_pos
  have hcomm := commute_diagCLM (fun _ : Fin 1 => (q : ℝ)⁻¹) (fun _ : Fin 1 => (l : ℝ)⁻¹)
  have hc : IsContracting
      (diagCLM (fun _ : Fin 1 => (q : ℝ)⁻¹) - diagCLM (fun _ : Fin 1 => (l : ℝ)⁻¹)) := by
    rw [← diagCLM_sub]
    refine isContracting_diagCLM fun _ => ?_
    change 0 < (q : ℝ)⁻¹ - (l : ℝ)⁻¹
    exact sub_pos.mpr (inv_strictAnti₀ (Nat.cast_pos.mpr hq_pos) (Nat.cast_lt.mpr hql))
  have hres := thm_trueAsymptotic hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc
  have hPeq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      P₁ (p.1 + Q p.2) + P₂ p.1) = motivatingFamilyP q l p := by
    funext ξ; simp [P₁, P₂, Q]
  have hμ0 : homOrder P₂ + homOrder (P₁ ∘ Q) = (l : ℝ)⁻¹ + ((q * p : ℕ) : ℝ)⁻¹ := by
    rw [homOrder_eq_trace hP₂ hE₂, (comp_nmh hP₁ hQ hE₁ hHom₁).2.2,
      trace_diagCLM, trace_diagCLM]
    simp
  have hμinf : homOrder P₁ + homOrder (P₂ ∘ (-Q)) = (q : ℝ)⁻¹ + ((l * p : ℕ) : ℝ)⁻¹ := by
    have hneg : P₂ ∘ (-Q) = P₂ ∘ fun ζ => -Q ζ := rfl
    rw [homOrder_eq_trace hP₁ hE₁, hneg, (comp_neg_nmh hP₂ hQ hE₂ hHom₂).2.2,
      trace_diagCLM, trace_diagCLM]
    simp
  have hlim0 : onDiag (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        P₁ (Q p.2) + P₂ p.1) 1 =
      1 / Real.pi ^ 2 * Real.Gamma (1 + ((q * p : ℕ) : ℝ)⁻¹) * Real.Gamma (1 + (l : ℝ)⁻¹) := by
    rw [onDiag_apply]
    have hsplit : (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        Real.exp (-1 * (P₁ (Q ξ.2) + P₂ ξ.1))) =
        fun ξ => Real.exp (-((ξ.1 0) ^ l)) * Real.exp (-((ξ.2 0) ^ (q * p))) := by
      funext ξ
      dsimp only [P₁, P₂, Q]
      rw [canonicalNMH_apply, ← pow_mul, mul_comm p q, ← Real.exp_add]
      congr 1; ring
    rw [hsplit]
    have hprod : (∫ ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        Real.exp (-((ξ.1 0) ^ l)) * Real.exp (-((ξ.2 0) ^ (q * p)))) =
        (∫ η : EuclideanSpace ℝ (Fin 1), Real.exp (-((η 0) ^ l))) *
          (∫ ζ : EuclideanSpace ℝ (Fin 1), Real.exp (-((ζ 0) ^ (q * p)))) := by
      rw [Measure.volume_eq_prod]
      exact MeasureTheory.integral_prod_mul (L := ℝ)
        (fun η : EuclideanSpace ℝ (Fin 1) => Real.exp (-((η 0) ^ l)))
        (fun ζ : EuclideanSpace ℝ (Fin 1) => Real.exp (-((ζ 0) ^ (q * p))))
    rw [hprod, integral_exp_neg_even_pow_fin1 hl_pos hl_even,
      integral_exp_neg_even_pow_fin1 (Nat.mul_pos hq_pos hp_pos) (hq_even.mul_right p)]
    ring
  have hliminf : onDiag (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        P₁ p.1 + P₂ (-Q p.2)) 1 =
      1 / Real.pi ^ 2 * Real.Gamma (1 + (q : ℝ)⁻¹) * Real.Gamma (1 + ((l * p : ℕ) : ℝ)⁻¹) := by
    rw [onDiag_apply]
    have hsplit : (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        Real.exp (-1 * (P₁ ξ.1 + P₂ (-Q ξ.2)))) =
        fun ξ => Real.exp (-((ξ.1 0) ^ q)) * Real.exp (-((ξ.2 0) ^ (l * p))) := by
      funext ξ
      dsimp only [P₁, P₂, Q]
      rw [PiLp.neg_apply, canonicalNMH_apply, hl_even.neg_pow, ← pow_mul, mul_comm p l,
        ← Real.exp_add]
      congr 1; ring
    rw [hsplit]
    have hprod : (∫ ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        Real.exp (-((ξ.1 0) ^ q)) * Real.exp (-((ξ.2 0) ^ (l * p)))) =
        (∫ η : EuclideanSpace ℝ (Fin 1), Real.exp (-((η 0) ^ q))) *
          (∫ ζ : EuclideanSpace ℝ (Fin 1), Real.exp (-((ζ 0) ^ (l * p)))) := by
      rw [Measure.volume_eq_prod]
      exact MeasureTheory.integral_prod_mul (L := ℝ)
        (fun η : EuclideanSpace ℝ (Fin 1) => Real.exp (-((η 0) ^ q)))
        (fun ζ : EuclideanSpace ℝ (Fin 1) => Real.exp (-((ζ 0) ^ (l * p))))
    rw [hprod, integral_exp_neg_even_pow_fin1 hq_pos hq_even,
      integral_exp_neg_even_pow_fin1 (Nat.mul_pos hl_pos hp_pos) (hl_even.mul_right p)]
    ring
  dsimp only at hres
  rw [hPeq, hμ0, hμinf, hlim0, hliminf] at hres
  exact ⟨hres.1, hres.2.2.1⟩

/-- On-diagonal asymptotics for `P(η, ζ) = (η + ζ^2)^2 + η^4`:
`φ(t) ≍ t^{-1/2}` on `(0, 1]` and `φ(t) ≍ t^{-5/8}` on `[1, ∞)`. -/
theorem motivatingP_onDiagonal :
    AsympEquivOn (onDiag motivatingP) (fun t => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) ∧
    AsympEquivOn (onDiag motivatingP) (fun t => t ^ (-(5 / 8 : ℝ))) (Set.Ici 1) := by
  have h := example33_onDiagonal (q := 2) (l := 4) (p := 2)
    ⟨1, rfl⟩ ⟨2, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  have heq : motivatingFamilyP 2 4 2 = motivatingP := rfl
  have h1 : -(((4 : ℕ) : ℝ)⁻¹ + ((2 * 2 : ℕ) : ℝ)⁻¹) = -(1 / 2 : ℝ) := by norm_num
  have h2 : -(((2 : ℕ) : ℝ)⁻¹ + ((4 * 2 : ℕ) : ℝ)⁻¹) = -(5 / 8 : ℝ) := by norm_num
  rw [heq, h1, h2] at h
  exact h

/-- Small-time true asymptotic limit for `motivatingP`:
`t^{1/2} φ(t) → Γ(5/4)^2 / π^2` as `t → 0⁺`. -/
theorem motivatingP_trueAsymptotic_zero :
    Tendsto (fun t => t ^ (1 / 2 : ℝ) * onDiag motivatingP t) (𝓝[>] 0)
      (𝓝 (Real.Gamma (5 / 4) ^ 2 / Real.pi ^ 2)) := by
  have h := (example37_trueAsymptotic (q := 2) (l := 4) (p := 2)
    ⟨1, rfl⟩ ⟨2, rfl⟩ (by norm_num) (by norm_num) (by norm_num)).1
  have heq : motivatingFamilyP 2 4 2 = motivatingP := rfl
  rw [heq] at h
  have hexp : (((4 : ℕ) : ℝ)⁻¹ + ((2 * 2 : ℕ) : ℝ)⁻¹ : ℝ) = 1 / 2 := by norm_num
  have hlim : 1 / Real.pi ^ 2 * Real.Gamma (1 + ((2 * 2 : ℕ) : ℝ)⁻¹) *
      Real.Gamma (1 + ((4 : ℕ) : ℝ)⁻¹) = Real.Gamma (5 / 4) ^ 2 / Real.pi ^ 2 := by
    have h54 : (1 + ((4 : ℕ) : ℝ)⁻¹ : ℝ) = 5 / 4 := by norm_num
    rw [show (2 * 2 : ℕ) = 4 from rfl, h54]
    ring
  rw [hexp, hlim] at h
  exact h

/-- Large-time true asymptotic limit for `motivatingP`:
`t^{5/8} φ(t) → Γ(9/8) / (2 π^{3/2})` as `t → ∞`. -/
theorem motivatingP_trueAsymptotic_atTop :
    Tendsto (fun t => t ^ (5 / 8 : ℝ) * onDiag motivatingP t) atTop
      (𝓝 (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)))) := by
  have h := (example37_trueAsymptotic (q := 2) (l := 4) (p := 2)
    ⟨1, rfl⟩ ⟨2, rfl⟩ (by norm_num) (by norm_num) (by norm_num)).2
  have heq : motivatingFamilyP 2 4 2 = motivatingP := rfl
  rw [heq] at h
  have hgam : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    have hadd : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [hadd, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi_eq : 1 / Real.pi ^ 2 * (Real.sqrt Real.pi / 2) =
      (2 * Real.pi ^ (3 / 2 : ℝ))⁻¹ := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt : Real.sqrt Real.pi = Real.pi ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Real.pi
    have hpow : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (3 / 2 : ℝ) = Real.pi ^ 2 := by
      rw [← Real.rpow_add hpi_pos]
      norm_num
    rw [hsqrt]
    have hne2 : Real.pi ^ 2 ≠ 0 := by positivity
    have hne32 : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi_pos _).ne'
    field_simp [hne2, hne32]
    linarith
  have hexp : (((2 : ℕ) : ℝ)⁻¹ + ((4 * 2 : ℕ) : ℝ)⁻¹ : ℝ) = 5 / 8 := by norm_num
  have hlim : 1 / Real.pi ^ 2 * Real.Gamma (1 + ((2 : ℕ) : ℝ)⁻¹) *
      Real.Gamma (1 + ((4 * 2 : ℕ) : ℝ)⁻¹) =
      Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)) := by
    have h1 : (1 + ((2 : ℕ) : ℝ)⁻¹ : ℝ) = 3 / 2 := by norm_num
    have h2 : (1 + ((4 * 2 : ℕ) : ℝ)⁻¹ : ℝ) = 9 / 8 := by norm_num
    rw [h1, h2, hgam, hpi_eq, mul_comm, ← div_eq_mul_inv]
  rw [hexp, hlim] at h
  exact h

/-- Two-sided small-time and large-time comparison estimates specialized to
`P(η, ζ) = (η + ζ^2)^2 + η^4`. -/
theorem motivatingP_p2p1Estimates :
    (∃ C C' M M' : ℝ, 0 < C ∧ 0 < C' ∧ 0 < M ∧ 0 < M' ∧
      ∀ (η ζ : ℝ), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        C * (ζ ^ 4 + η ^ 4) - M ≤ (t ^ (1 / 4 : ℝ) * η + ζ ^ 2) ^ 2 + η ^ 4 ∧
        (t ^ (1 / 4 : ℝ) * η + ζ ^ 2) ^ 2 + η ^ 4 ≤ C' * (ζ ^ 4 + η ^ 4) + M') ∧
    (∃ C C' M M' : ℝ, 0 < C ∧ 0 < C' ∧ 0 < M ∧ 0 < M' ∧
      ∀ (η ζ : ℝ), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        C * (η ^ 2 + ζ ^ 4) - M ≤ η ^ 2 + (t ^ (1 / 4 : ℝ) * η - ζ ^ 2) ^ 4 ∧
        η ^ 2 + (t ^ (1 / 4 : ℝ) * η - ζ ^ 2) ^ 4 ≤ C' * (η ^ 4 + ζ ^ 8) + M') := by
  obtain ⟨hP₁, hE₁⟩ := isPositiveHomogeneous_even_pow_real (k := 2) (by norm_num) ⟨1, rfl⟩
  obtain ⟨hP₂, hE₂⟩ := isPositiveHomogeneous_even_pow_real (k := 4) (by norm_num) ⟨2, rfl⟩
  have hsub : ((2 : ℕ) : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ -
      ((4 : ℕ) : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ =
      (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [← sub_smul]; congr 1; norm_num
  have hcomm : Commute (((2 : ℕ) : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (((4 : ℕ) : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by
    rw [← ContinuousLinearMap.one_def]
    exact (Commute.one_left _).smul_left _ |>.smul_right _
  have hne : IsNonExpanding (((2 : ℕ) : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ -
      ((4 : ℕ) : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by
    rw [hsub]
    exact (isContracting_smul_id (by norm_num : (0 : ℝ) < 1 / 4)).isNonExpanding
  obtain ⟨h1, h2⟩ := p2p1Estimates hP₁ hP₂ hE₁ hE₂ hcomm hne
  constructor
  · obtain ⟨C, C', M, M', hC, hC', hM, hM', hsmall⟩ := h1
    refine ⟨C, C', M, M', hC, hC', hM, hM', fun η ζ t ht => ?_⟩
    have hspec := hsmall (ζ ^ 2) η t ht
    rw [hsub, oneParamGroup_smul_id (1 / 4 : ℝ) ht.1 η, smul_eq_mul] at hspec
    have hpow4 : (ζ ^ 2) ^ 2 = ζ ^ 4 := by ring
    simpa [hpow4] using hspec
  · obtain ⟨C, C', M, M', hC, hC', hM, hM', hlarge⟩ := h2
    refine ⟨C, C', M, M', hC, hC', hM, hM', fun η ζ t ht => ?_⟩
    have hspec := hlarge η (-(ζ ^ 2)) t ht
    rw [hsub, oneParamGroup_smul_id (1 / 4 : ℝ) ht.1 η, smul_eq_mul, ← sub_eq_add_neg] at hspec
    have hpow4 : (-(ζ ^ 2)) ^ 2 = ζ ^ 4 := by ring
    have hpow8 : (-(ζ ^ 2)) ^ 4 = ζ ^ 8 := by ring
    simpa [hpow4, hpow8] using hspec

/-- On-diagonal asymptotics for `P(η, ζ) = P₁(η + canonicalNMH σ α ζ) + P₂(η)` with a
permutation `σ ∈ Perm (Fin a)` and diagonal exponents. -/
theorem prop34_canonicalNMH_onDiagonal {a : ℕ}
    (σ : Equiv.Perm (Fin a)) {α : Fin a → ℕ} (hα : ∀ j, 0 < α j)
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    {d₁ d₂ : Fin a → ℝ}
    (hE₁ : diagCLM d₁ ∈ ExpSet P₁) (hE₂ : diagCLM d₂ ∈ ExpSet P₂)
    (hle : ∀ j, d₂ j ≤ d₁ j) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin a) → ℝ :=
      fun p => P₁ (p.1 + canonicalNMH σ α p.2) + P₂ p.1
    AsympEquivOn (onDiag P)
      (fun t => t ^ (-(∑ j : Fin a, (d₂ j + d₁ j / (α j : ℝ))))) (Set.Ioc 0 1) ∧
    AsympEquivOn (onDiag P)
      (fun t => t ^ (-(∑ j : Fin a, (d₁ j + d₂ j / (α j : ℝ))))) (Set.Ici 1) := by
  dsimp only
  have hQ : IsNondegenerateMultivariateHomogeneous (canonicalNMH σ α) :=
    isNondegenerateMultivariateHomogeneous_canonicalNMH σ.surjective hα
  let F₁ := diagCLM (fun j : Fin a => d₁ (σ.symm j) / (α (σ.symm j) : ℝ))
  let F₂ := diagCLM (fun j : Fin a => d₂ (σ.symm j) / (α (σ.symm j) : ℝ))
  have hHom : ∀ (d : Fin a → ℝ),
      IsHomogeneousPair (canonicalNMH σ α) (diagCLM d)
        (diagCLM (fun j : Fin a => d (σ.symm j) / (α (σ.symm j) : ℝ))) := fun d => by
    rw [isHomogeneousPair_iff]
    intro t ht ζ
    ext j
    rw [oneParamGroup_diagCLM _ ht _ j, canonicalNMH_apply, canonicalNMH_apply,
      oneParamGroup_diagCLM _ ht ζ (σ j), Equiv.symm_apply_apply, mul_pow,
      ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hα j).ne')]
  have hcomm : Commute (diagCLM d₁) (diagCLM d₂) := commute_diagCLM d₁ d₂
  have hne : IsNonExpanding (diagCLM d₁ - diagCLM d₂) := by
    rw [← diagCLM_sub]
    exact isNonExpanding_diagCLM fun j => sub_nonneg.mpr (hle j)
  have hres := thm_onDiagonal_trace hP₁ hP₂ hQ hE₁ hE₂ (hHom d₁) (hHom d₂) hcomm hne
  have hsum₁ : LinearMap.trace ℝ _ (diagCLM d₂).toLinearMap +
      LinearMap.trace ℝ _ F₁.toLinearMap =
      ∑ j : Fin a, (d₂ j + d₁ j / (α j : ℝ)) := by
    rw [trace_diagCLM, trace_diagCLM,
      Equiv.sum_comp σ.symm (fun j : Fin a => d₁ j / (α j : ℝ)), Finset.sum_add_distrib]
  have hsum₂ : LinearMap.trace ℝ _ (diagCLM d₁).toLinearMap +
      LinearMap.trace ℝ _ F₂.toLinearMap =
      ∑ j : Fin a, (d₁ j + d₂ j / (α j : ℝ)) := by
    rw [trace_diagCLM, trace_diagCLM,
      Equiv.sum_comp σ.symm (fun j : Fin a => d₂ j / (α j : ℝ)), Finset.sum_add_distrib]
  dsimp only [F₁, F₂] at hsum₁ hsum₂
  rw [hsum₁, hsum₂] at hres
  exact hres

end Examples

end

end Papers.arxiv_2206_05865
