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
public import Papers.arxiv_2206_05865.HomogeneousExamples
public import Papers.arxiv_2206_05865.TechnicalEstimates
public import Papers.arxiv_2206_05865.OnDiagonal
public import Papers.arxiv_2206_05865.NonHypoelliptic
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4: Perturbation Theory and Section 6: Proposition 6.1 (`arxiv-2206.05865`)

Formalization of Section 4 (`thm:Perturbation`, Examples 4.3–4.8, `prop:CanonicalPerturbation`,
`cor:LaplaceCompareSemiElliptic`) and Section 6 (`prop61_widetildeLambda`) of Randles–Saloff-Coste
(`arXiv:2206.05865`), proved under standard Lean axioms.

## Formalization Notes
- At L932–935 (`thm:Perturbation`, Item 1), for general complex-valued `R` with `Re(R) ≥ 0` and
  `R = o(P)`, the integral `H_{P+R}^1(0)` can vanish at `t = 1`
  (`thm_perturbation_complex_vanishes_at_one`), so `|H_{P+R}^t(0)| ≍ t^{-μ_∞}` holds on `[t₀, ∞)`
  for large `t₀ ≥ 1` (`thm_perturbation_onDiagonal_eventually`) and on all of `[1, ∞)` when `R` is
  real-valued nonnegative (`thm_perturbation_onDiagonal_real`).
- At L1266 (`cor:LaplaceCompareSemiElliptic`), the printed Hadamard product `α₁ β₂` is a typo for
  the componentwise product `α₁ β₁`.
-/

namespace Papers.arxiv_2206_05865

open Filter MeasureTheory Topology

public section

/-! ### 1. Theorem 4.1 (`thm:Perturbation`) -/

section PerturbationTheorem

variable {a b : ℕ} {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
  {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
  {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
  {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}

private lemma volume_isAddHaarMeasure_prod {a b : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

private lemma integrable_exp_neg_mul_prod {a b : ℕ}
    {P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ}
    (hP : IsPositiveHomogeneous P) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => Real.exp (-ε * P ξ)) := by
  have := volume_isAddHaarMeasure_prod (a := a) (b := b); exact integrable_exp_neg_mul volume hP hε

private lemma continuous_symbol_prod
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1) :=
  ((isPositiveHomogeneous_iff.mp hP₁).1.comp (continuous_fst.add
    ((isNondegenerateMultivariateHomogeneous_iff.mp hQ).1.comp continuous_snd))).add
    ((isPositiveHomogeneous_iff.mp hP₂).1.comp continuous_fst)

private lemma symbol_prod_nonneg (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) : 0 ≤ P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 :=
  add_nonneg ((isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₁).2.1).1 _)
    ((isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₂).2.1).1 _)

private lemma norm_exp_neg_mul_sub_one_le {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-(t : ℂ) * z) - 1‖ ≤ 2 := by
  have h1 : ‖Complex.exp (-(t : ℂ) * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, show (-(t : ℂ) * z).re = -t * z.re by simp [Complex.mul_re]]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  linarith [norm_sub_le (Complex.exp (-(t : ℂ) * z)) 1, norm_one (α := ℂ)]

private lemma nmh_map_zero_of_expSet (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂) : Q 0 = 0 :=
  ((isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₂).2.1).2 (Q 0)).mp
    (((isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp
      (comp_nmh hP₂ hQ hE₂ hHom₂).1).2.1).2 0).mpr rfl)

private lemma onDiag_nonneg {a b : ℕ}
    (P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ) (t : ℝ) : 0 ≤ onDiag P t := by
  rw [onDiag_apply]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- Existence / integrability of the perturbed heat kernel integrand `e^{-t(P + R)} e^{-i x·ξ}`
for all `t > 0` and `x ∈ ℝ^a × ℝ^b` when `Re(R) ≥ 0`. -/
theorem integrable_perturbed_heatKernel_integrand
    {R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hcomm : Commute E₁ E₂)
    (hne : IsNonExpanding (E₁ - E₂)) (hR_cont : Continuous R) (hR_re_nonneg : ∀ ξ, 0 ≤ (R ξ).re)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Complex.exp (-(t : ℂ) * (((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) + R ξ)) *
        Complex.exp (-Complex.I * (prodInner x ξ : ℂ))) := by
  have hinnerCont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      prodInner x ξ) := by
    simp_rw [prodInner_apply]
    exact (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)
  refine (integrable_exp_neg_mul_symbol hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm hne ht).mono'
    ((Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_symbol_prod hP₁ hP₂ hQ)).add hR_cont))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hinnerCont)))).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
    show (-(t : ℂ) * (((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) + R ξ)).re =
      -t * (P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1) + (-t * (R ξ).re) by simp [Complex.mul_re]; ring,
    show (-Complex.I * (prodInner x ξ : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero, mul_one, Real.exp_add]
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (by nlinarith [hR_re_nonneg ξ])) (Real.exp_pos _).le).trans_eq
    (mul_one _)

section Main

variable (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
  (hQ : IsNondegenerateMultivariateHomogeneous Q)
  (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
  (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
  (hcomm : Commute E₁ E₂)
include hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm

/-- Uniform perturbation estimate (Theorem 4.1, `eq:PerturbationUniform`):
`t ^ μ_∞ * ‖H_{P+R}^t(x) - H_P^t(x)‖ → 0` uniformly in `x ∈ ℝ^a × ℝ^b` as `t → ∞`. -/
theorem thm_perturbation_uniform
    {R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ}
    (hne : IsNonExpanding (E₁ - E₂)) (hR_cont : Continuous R)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) R (fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1))
    (hR_re_nonneg : ∀ ξ, 0 ≤ (R ξ).re) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    ∀ ε > 0, ∃ t₀ ≥ (1 : ℝ), ∀ t ≥ t₀, ∀ x,
      t ^ μ_inf * ‖heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t x -
          heatKernel (fun ξ => (P ξ : ℂ)) t x‖ < ε := by
  dsimp only
  let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
  let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q)); let G := E₁.prodMap F₂
  let P_star : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun ξ => P₁ ξ.1 + P₁ (-Q ξ.2)
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hP_star : IsPositiveHomogeneous P_star := hP₁.prod_add (comp_neg_nmh hP₁ hQ hE₁ hHom₁).1
  have hR_tilde_cont : Continuous (R ∘ shearMap Q) :=
    hR_cont.comp (funext (shearHomeomorph_apply hQCont) ▸ (shearHomeomorph hQCont).continuous)
  obtain ⟨C, _, M, _, hC_pos, _, _, _, hlarge⟩ := p2p1_largeTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne
  have hSub : IsSubhomogeneous (R ∘ shearMap Q) G :=
    isSubhomogeneous_of_isLittleO hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hcomm hne
      ((isLittleO_shearMap_iff hQCont (nmh_map_zero_of_expSet hP₂ hQ hE₂ hHom₂)).mp hR_littleO)
  have htr : LinearMap.trace ℝ _ G.toLinearMap = μ_inf := by
    change LinearMap.trace ℝ _ (E₁.toLinearMap.prodMap F₂.toLinearMap) = _
    dsimp only [μ_inf]; have hneg : P₂ ∘ (-Q) = P₂ ∘ fun ζ => -Q ζ := rfl
    rw [LinearMap.trace_prodMap', homOrder_eq_trace hP₁ hE₁, hneg,
      (comp_neg_nmh hP₂ hQ hE₂ hHom₂).2.2]
  let f_t : ℝ → EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ := fun t ξ =>
    Real.exp (-C * P_star ξ) *
      ‖Complex.exp (-(t : ℂ) * (R ∘ shearMap Q) (oneParamGroup G t⁻¹ ξ)) - 1‖
  have hf_cont : ∀ t : ℝ, Continuous (f_t t) := fun t =>
    (Real.continuous_exp.comp (continuous_const.mul (isPositiveHomogeneous_iff.mp hP_star).1)).mul
      (((Complex.continuous_exp.comp (continuous_const.mul
        (hR_tilde_cont.comp (oneParamGroup G t⁻¹).continuous))).sub continuous_const).norm)
  have hf_bnd : ∀ {t : ℝ}, 0 < t → ∀ ξ, ‖f_t t ξ‖ ≤ Real.exp (-C * P_star ξ) * 2 := fun ht ξ => by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_exp_neg_mul_sub_one_le ht (hR_re_nonneg _))
      (Real.exp_pos _).le
  have hf_int : ∀ {t : ℝ}, 0 < t → Integrable (f_t t) := fun ht =>
    ((integrable_exp_neg_mul_prod hP_star hC_pos).mul_const 2).mono'
      (hf_cont _).aestronglyMeasurable (Eventually.of_forall (hf_bnd ht))
  have hbound : ∀ t ≥ (1 : ℝ), ∀ x,
      t ^ μ_inf * ‖heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t x -
          heatKernel (fun ξ => (P ξ : ℂ)) t x‖ ≤
        ((2 * Real.pi) ^ (a + b))⁻¹ * Real.exp M * ∫ ξ, f_t t ξ := by
    intro t ht1 x; have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hnorm_le :
        ‖heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t x - heatKernel (fun ξ => (P ξ : ℂ)) t x‖ ≤
          ((2 * Real.pi) ^ (a + b))⁻¹ *
            ∫ ξ, Real.exp (-t * P ξ) * ‖Complex.exp (-(t : ℂ) * R ξ) - 1‖ := by
      rw [heatKernel_apply, heatKernel_apply, ← mul_sub,
        ← integral_sub (integrable_perturbed_heatKernel_integrand hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm
          hne hR_cont hR_re_nonneg ht x)
          (integrable_heatKernel_integrand hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm hne ht x),
        norm_mul, norm_inv, norm_pow,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Eventually.of_forall fun ξ => ?_))) (by positivity)
      dsimp only [P]
      have hfac : Complex.exp (-(t : ℂ) * (((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) + R ξ)) *
            Complex.exp (-Complex.I * (prodInner x ξ : ℂ)) -
          Complex.exp (-(t : ℂ) * ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (prodInner x ξ : ℂ)) =
          Complex.exp (-(t : ℂ) * ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ)) *
            (Complex.exp (-(t : ℂ) * R ξ) - 1) * Complex.exp (-Complex.I * (prodInner x ξ : ℂ)) :=
        by rw [mul_add, Complex.exp_add]; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
        show (-(t : ℂ) * ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ)).re =
          -t * (P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1) by simp [Complex.mul_re],
        show (-Complex.I * (prodInner x ξ : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
    have hshear : ∫ ξ, Real.exp (-t * P ξ) * ‖Complex.exp (-(t : ℂ) * R ξ) - 1‖ =
        ∫ ξ, Real.exp (-t * (P ∘ shearMap Q) ξ) *
          ‖Complex.exp (-(t : ℂ) * (R ∘ shearMap Q) ξ) - 1‖ := by
      have hcoe : ∀ p, (shearHomeomorph hQCont).toMeasurableEquiv p = shearMap Q p :=
        shearHomeomorph_apply hQCont
      have hmp : MeasurePreserving (shearHomeomorph hQCont).toMeasurableEquiv
          (volume : Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) volume := by
        rw [Measure.volume_eq_prod, show ((shearHomeomorph hQCont).toMeasurableEquiv : _ → _) =
          shearMap Q from funext hcoe]
        exact shearMap_measurePreserving hQCont volume volume
      simpa only [hcoe, Function.comp_apply] using (hmp.integral_comp'
        (fun p => Real.exp (-t * P p) * ‖Complex.exp (-(t : ℂ) * R p) - 1‖)).symm
    let g_t : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ := fun ξ =>
      Real.exp (-(P₁ ξ.1 + P₂ (oneParamGroup (E₂ - E₁) t ξ.1 - Q ξ.2))) *
        ‖Complex.exp (-(t : ℂ) * (R ∘ shearMap Q) (oneParamGroup G t⁻¹ ξ)) - 1‖
    have hscale : ∫ ξ, Real.exp (-t * (P ∘ shearMap Q) ξ) *
            ‖Complex.exp (-(t : ℂ) * (R ∘ shearMap Q) ξ) - 1‖ = t ^ (-μ_inf) * ∫ ξ, g_t ξ := by
      have := volume_isAddHaarMeasure_prod (a := a) (b := b)
      have hcomp : ∀ ξ, g_t (oneParamGroup G t ξ) =
            Real.exp (-t * (P ∘ shearMap Q) ξ) *
              ‖Complex.exp (-(t : ℂ) * (R ∘ shearMap Q) ξ) - 1‖ := fun ξ => by
        dsimp only [g_t, P, G, Function.comp_apply]
        rw [oneParamGroup_inv, oneParamGroup_apply_neg_cancel _ ht,
          oneParamGroup_prodMap, shearMap_apply]; dsimp only; rw [sub_add_cancel]
        have hE21 : oneParamGroup (E₂ - E₁) t (oneParamGroup E₁ t ξ.1) =
            oneParamGroup E₂ t ξ.1 := by
          have hmul : oneParamGroup (E₂ - E₁) t * oneParamGroup E₁ t = oneParamGroup E₂ t := by
            rw [← oneParamGroup_add_of_commute (Commute.sub_left hcomm.symm rfl) t, sub_add_cancel]
          simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
            congr_arg (fun L : _ →L[ℝ] _ => L ξ.1) hmul
        rw [hE21, ← (isHomogeneousPair_iff.mp hHom₂) t ht ξ.2, ← map_sub,
          ← (mem_expSet_iff.mp hE₁) t ht ξ.1, ← (mem_expSet_iff.mp hE₂) t ht (ξ.1 - Q ξ.2)]
        congr 2; ring
      have hint := integral_comp_oneParamGroup (μ := (volume : Measure _)) G ht g_t
      simp_rw [hcomp] at hint; rw [hint, htr, smul_eq_mul]
    have hgt_le : ∀ ξ, g_t ξ ≤ Real.exp M * f_t t ξ := fun ξ => by
      dsimp only [g_t, f_t, P_star]; rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [show oneParamGroup (E₂ - E₁) t ξ.1 = oneParamGroup (E₁ - E₂) t⁻¹ ξ.1 by
        rw [oneParamGroup_inv, oneParamGroup_def, oneParamGroup_def,
          show E₂ - E₁ = -(E₁ - E₂) by abel, smul_neg, ← neg_smul]]
      have hlo := (hlarge ξ.1 (-Q ξ.2) t⁻¹ ⟨inv_pos.mpr ht, inv_le_one_of_one_le₀ ht1⟩).1
      rw [← sub_eq_add_neg] at hlo; linarith
    have hgt_int : Integrable g_t := ((hf_int ht).const_mul (Real.exp M)).mono'
      ((Real.continuous_exp.comp ((((isPositiveHomogeneous_iff.mp hP₁).1.comp continuous_fst).add
        ((isPositiveHomogeneous_iff.mp hP₂).1.comp (((oneParamGroup (E₂ - E₁) t).continuous.comp
          continuous_fst).sub (hQCont.comp continuous_snd)))).neg)).mul
      (((Complex.continuous_exp.comp (continuous_const.mul
        (hR_tilde_cont.comp (oneParamGroup G t⁻¹).continuous))).sub
        continuous_const).norm)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]; exact hgt_le ξ)
    have hint_le : ∫ ξ, g_t ξ ≤ Real.exp M * ∫ ξ, f_t t ξ := by
      rw [← integral_const_mul]; exact integral_mono hgt_int ((hf_int ht).const_mul _) hgt_le
    calc _ ≤ t ^ μ_inf * (((2 * Real.pi) ^ (a + b))⁻¹ * (t ^ (-μ_inf) * ∫ ξ, g_t ξ)) :=
          mul_le_mul_of_nonneg_left (by rwa [hshear, hscale] at hnorm_le) (Real.rpow_nonneg ht.le _)
      _ = ((2 * Real.pi) ^ (a + b))⁻¹ * ((t ^ μ_inf * t ^ (-μ_inf)) * ∫ ξ, g_t ξ) := by ring
      _ = ((2 * Real.pi) ^ (a + b))⁻¹ * ∫ ξ, g_t ξ := by
          rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ ((2 * Real.pi) ^ (a + b))⁻¹ * (Real.exp M * ∫ ξ, f_t t ξ) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = _ := by ring
  have hlim_int : Tendsto (fun t : ℝ => ∫ ξ, f_t t ξ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => Real.exp (-C * P_star ξ) * 2)
      (Eventually.of_forall fun t => (hf_cont t).aestronglyMeasurable)
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht1 =>
        Eventually.of_forall (hf_bnd (lt_of_lt_of_le zero_lt_one ht1)))
      ((integrable_exp_neg_mul_prod hP_star hC_pos).mul_const 2) (Eventually.of_forall fun ξ => ?_)
    have harg : Tendsto (fun t : ℝ =>
        -(t : ℂ) * (R ∘ shearMap Q) (oneParamGroup G t⁻¹ ξ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨s₀, hs₀_pos, hs₀⟩ :=
        (isSubhomogeneous_iff.mp hSub) (δ / 2) (half_pos hδ) {ξ} isCompact_singleton
      refine ⟨max 1 s₀⁻¹, fun t ht => ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ht)
      have hts : t⁻¹ ≤ s₀ := by
        simpa using inv_anti₀ (inv_pos.mpr hs₀_pos) (le_trans (le_max_right _ _) ht)
      have hle := hs₀ t⁻¹ ⟨inv_pos.mpr ht_pos, hts⟩ ξ (Set.mem_singleton ξ)
      rw [dist_zero_right, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖(R ∘ shearMap Q) (oneParamGroup G t⁻¹ ξ)‖
          ≤ t * (δ / 2 * t⁻¹) := mul_le_mul_of_nonneg_left hle ht_pos.le
        _ = δ / 2 := by field_simp [ht_pos.ne']
        _ < δ := half_lt_self hδ
    have hexp : Tendsto (fun t : ℝ =>
        ‖Complex.exp (-(t : ℂ) * (R ∘ shearMap Q) (oneParamGroup G t⁻¹ ξ)) - 1‖) atTop (𝓝 0) := by
      simpa using ((Complex.continuous_exp.continuousAt.tendsto.comp harg).sub
        (tendsto_const_nhds (x := (1 : ℂ)))).norm
    simpa [f_t] using hexp.const_mul (Real.exp (-C * P_star ξ))
  have hlim_rhs : Tendsto (fun t : ℝ =>
      ((2 * Real.pi) ^ (a + b))⁻¹ * Real.exp M * ∫ ξ, f_t t ξ) atTop (𝓝 0) := by
    simpa using hlim_int.const_mul (((2 * Real.pi) ^ (a + b))⁻¹ * Real.exp M)
  intro ε hε; obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hlim_rhs ε hε
  refine ⟨max 1 t₁, le_max_left 1 t₁, fun t ht x => ?_⟩
  have h1 := ht₁ t (le_trans (le_max_right 1 t₁) ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun ξ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))] at h1
  exact lt_of_le_of_lt (hbound t (le_trans (le_max_left 1 t₁) ht) x) h1

/-- Large-time on-diagonal asymptotics for complex-valued perturbations `R` with `Re(R) ≥ 0`
(Theorem 4.1, Item 1): holds on `[t₀, ∞)` for sufficiently large `t₀ ≥ 1`. -/
theorem thm_perturbation_onDiagonal_eventually
    {R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ}
    (hne : IsNonExpanding (E₁ - E₂)) (hR_cont : Continuous R)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) R (fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1))
    (hR_re_nonneg : ∀ ξ, 0 ≤ (R ξ).re) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    ∃ t₀ ≥ (1 : ℝ), AsympEquivOn (fun t => ‖heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t 0‖)
        (fun t => t ^ (-μ_inf)) (Set.Ici t₀) := by
  dsimp only; set P := fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
    P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1; set μ_inf := homOrder P₁ + homOrder (P₂ ∘ (-Q))
  obtain ⟨c₁, c₂, hc₁_pos, _, hP_asymp⟩ :=
    asympEquivOn_iff.mp (thm_onDiagonal hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne).2.2
  obtain ⟨t₀, ht₀_ge1, ht₀⟩ := thm_perturbation_uniform hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne
    hR_cont hR_littleO hR_re_nonneg (c₁ / 2) (half_pos hc₁_pos)
  refine ⟨t₀, ht₀_ge1, asympEquivOn_iff.mpr
    ⟨c₁ / 2, c₂ + c₁ / 2, half_pos hc₁_pos, by linarith, fun t ht => ?_⟩⟩
  have ht1 : (1 : ℝ) ≤ t := le_trans ht₀_ge1 ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hP_t := hP_asymp t ht1
  have hdiff_lt : ‖heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t 0 -
      heatKernel (fun ξ => (P ξ : ℂ)) t 0‖ < (c₁ / 2) * t ^ (-μ_inf) := by
    have hmul := mul_lt_mul_of_pos_left (ht₀ t ht 0) (Real.rpow_pos_of_pos ht_pos (-μ_inf))
    rwa [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      mul_comm] at hmul
  have hnorm_P : ‖heatKernel (fun ξ => (P ξ : ℂ)) t 0‖ = onDiag P t := by
    rw [heatKernel_real_zero, Complex.norm_real, Real.norm_of_nonneg (onDiag_nonneg P t)]
  have htri_lo := norm_sub_norm_le (heatKernel (fun ξ => (P ξ : ℂ)) t 0)
    (heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t 0)
  have htri_hi := norm_sub_norm_le (heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t 0)
    (heatKernel (fun ξ => (P ξ : ℂ)) t 0)
  rw [norm_sub_rev, hnorm_P] at htri_lo; rw [hnorm_P] at htri_hi; constructor <;> linarith

/-- Large-time on-diagonal asymptotics for real-valued nonnegative perturbations `R ≥ 0`
(Theorem 4.1, Item 1): holds on all of `[1, ∞)`. -/
theorem thm_perturbation_onDiagonal_real
    {R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ}
    (hne : IsNonExpanding (E₁ - E₂)) (hR_cont : Continuous R)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) (fun ξ => (R ξ : ℂ))
      (fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1)) (hR_nonneg : ∀ ξ, 0 ≤ R ξ) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    AsympEquivOn (onDiag (fun ξ => P ξ + R ξ)) (fun t => t ^ (-μ_inf)) (Set.Ici 1) := by
  dsimp only; set P := fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
    P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1; set μ_inf := homOrder P₁ + homOrder (P₂ ∘ (-Q))
  have hPR_int : ∀ {t : ℝ}, 0 < t → Integrable (fun ξ => Real.exp (-t * (P ξ + R ξ))) := fun ht =>
    (integrable_exp_neg_mul_symbol hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm hne ht).mono'
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_symbol_prod hP₁ hP₂ hQ).add hR_cont))).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [hR_nonneg ξ]))
  obtain ⟨t₀, ht₀_ge1, hEv⟩ := thm_perturbation_onDiagonal_eventually (R := fun ξ => (R ξ : ℂ))
    hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne (Complex.continuous_ofReal.comp hR_cont) hR_littleO
    (fun ξ => by simpa using hR_nonneg ξ)
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hEv_bnd⟩ := asympEquivOn_iff.mp hEv
  obtain ⟨_, C_hi, _, _, hP_asymp⟩ :=
    asympEquivOn_iff.mp (thm_onDiagonal hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne).2.2
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge1
  let M_pow : ℝ := max 1 (t₀ ^ (-μ_inf))
  have hM_pow_pos : 0 < M_pow := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_lo : ℝ := min c₁ (c₁ * t₀ ^ (-μ_inf) / M_pow)
  have hnorm_eq : ∀ s : ℝ,
      ‖heatKernel (fun ξ => (P ξ : ℂ) + (R ξ : ℂ)) s 0‖ = onDiag (fun ξ => P ξ + R ξ) s := fun s =>
    by rw [show (fun ξ => (P ξ : ℂ) + (R ξ : ℂ)) = fun ξ => ((P ξ + R ξ : ℝ) : ℂ) by
        funext ξ; push_cast; rfl, heatKernel_real_zero, Complex.norm_real,
        Real.norm_of_nonneg (onDiag_nonneg _ s)]
  rw [asympEquivOn_iff]; refine ⟨c_lo, max c₂ C_hi,
    lt_min hc₁_pos (div_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos ht₀_pos _)) hM_pow_pos),
    lt_of_lt_of_le hc₂_pos (le_max_left _ _), fun t ht1 => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  constructor
  · by_cases hge : t₀ ≤ t
    · have h1 := (hEv_bnd t hge).1; rw [hnorm_eq t] at h1
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg ht_pos.le _)) h1
    · push Not at hge
      have hanti : onDiag (fun ξ => P ξ + R ξ) t₀ ≤ onDiag (fun ξ => P ξ + R ξ) t := by
        rw [onDiag_apply, onDiag_apply]
        exact mul_le_mul_of_nonneg_left (integral_mono (hPR_int ht₀_pos) (hPR_int ht_pos)
          fun ξ => Real.exp_le_exp.mpr
            (by nlinarith [symbol_prod_nonneg hP₁ hP₂ (Q := Q) ξ, hR_nonneg ξ])) (by positivity)
      have ht₀_lo : c₁ * t₀ ^ (-μ_inf) ≤ onDiag (fun ξ => P ξ + R ξ) t₀ := by
        have h1 := (hEv_bnd t₀ le_rfl).1; rwa [hnorm_eq t₀] at h1
      have hpow_le : t ^ (-μ_inf) ≤ M_pow := by
        rcases le_or_gt 0 (-μ_inf) with hμ | hμ
        · exact le_trans (Real.rpow_le_rpow ht_pos.le hge.le hμ) (le_max_right _ _)
        · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos ht1 hμ.le) (le_max_left _ _)
      calc c_lo * t ^ (-μ_inf) ≤ (c₁ * t₀ ^ (-μ_inf) / M_pow) * t ^ (-μ_inf) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht_pos.le _)
        _ ≤ (c₁ * t₀ ^ (-μ_inf) / M_pow) * M_pow := mul_le_mul_of_nonneg_left hpow_le
            (div_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos ht₀_pos _)) hM_pow_pos).le
        _ = c₁ * t₀ ^ (-μ_inf) := div_mul_cancel₀ _ hM_pow_pos.ne'
        _ ≤ onDiag (fun ξ => P ξ + R ξ) t := le_trans ht₀_lo hanti
  · have hle_P : onDiag (fun ξ => P ξ + R ξ) t ≤ onDiag P t := by
      rw [onDiag_apply, onDiag_apply]
      exact mul_le_mul_of_nonneg_left (integral_mono (hPR_int ht_pos)
        (integrable_exp_neg_mul_symbol hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hcomm hne ht_pos)
        fun ξ => Real.exp_le_exp.mpr (by nlinarith [hR_nonneg ξ])) (by positivity)
    exact le_trans hle_P (le_trans (hP_asymp t ht1).2
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)))

/-- True large-time asymptotic limit for perturbed heat kernels when `{t^{E₁ - E₂}}` is
contracting (Theorem 4.1, Item 2). -/
theorem thm_perturbation_trueAsymptotic
    {R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ}
    (hc : IsContracting (E₁ - E₂)) (hR_cont : Continuous R)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) R (fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1))
    (hR_re_nonneg : ∀ ξ, 0 ≤ (R ξ).re) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    let P_inf : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ ξ.1 + P₂ (-Q ξ.2)
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    Tendsto (fun t : ℝ => (t : ℂ) ^ (μ_inf : ℂ) * heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t 0)
      atTop (𝓝 ((onDiag P_inf 1 : ℝ) : ℂ)) := by
  dsimp only; set P := fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
    P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1; set μ_inf := homOrder P₁ + homOrder (P₂ ∘ (-Q))
  have hP_lim_c := (Complex.continuous_ofReal.continuousAt.tendsto).comp
    (thm_trueAsymptotic_atTop hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc).1
  have hdiff_lim : Tendsto (fun t : ℝ => (t : ℂ) ^ (μ_inf : ℂ) *
      (heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t 0 - heatKernel (fun ξ => (P ξ : ℂ)) t 0))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨t₀, ht₀_ge1, ht₀⟩ := thm_perturbation_uniform hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm
      hc.isNonExpanding hR_cont hR_littleO hR_re_nonneg ε hε
    refine ⟨t₀, fun t ht => ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans ht₀_ge1 ht)
    rw [dist_zero_right, norm_mul, ← Complex.ofReal_cpow ht_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]; exact ht₀ t ht 0
  have hsum := hdiff_lim.add hP_lim_c; rw [zero_add] at hsum
  refine hsum.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht1 => ?_)
  dsimp only [Function.comp_apply, P, μ_inf]
  rw [← Complex.ofReal_cpow (lt_of_lt_of_le zero_lt_one ht1).le, Complex.ofReal_mul,
    ← heatKernel_real_zero (fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1) t]; ring

/-- Norm version of the true large-time asymptotic limit (Theorem 4.1, Item 2). -/
theorem thm_perturbation_trueAsymptotic_norm
    {R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ}
    (hc : IsContracting (E₁ - E₂)) (hR_cont : Continuous R)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) R (fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1))
    (hR_re_nonneg : ∀ ξ, 0 ≤ (R ξ).re) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    let P_inf : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ ξ.1 + P₂ (-Q ξ.2)
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    Tendsto (fun t : ℝ => t ^ μ_inf * ‖heatKernel (fun ξ => (P ξ : ℂ) + R ξ) t 0‖)
      atTop (𝓝 (onDiag P_inf 1)) := by
  dsimp only
  have hlim := (thm_perturbation_trueAsymptotic hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc
    hR_cont hR_littleO hR_re_nonneg).norm
  rw [Complex.norm_real,
    Real.norm_of_nonneg (thm_trueAsymptotic_atTop hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc).2.le]
    at hlim
  refine hlim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht1 => ?_)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [norm_mul, ← Complex.ofReal_cpow ht_pos.le, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]

/-- Real-valued version of the true large-time asymptotic limit (Theorem 4.1, Item 2). -/
theorem thm_perturbation_trueAsymptotic_real
    {R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ}
    (hc : IsContracting (E₁ - E₂)) (hR_cont : Continuous R)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) (fun ξ => (R ξ : ℂ))
      (fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1)) (hR_nonneg : ∀ ξ, 0 ≤ R ξ) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    let P_inf : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ ξ.1 + P₂ (-Q ξ.2)
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    Tendsto (fun t : ℝ => t ^ μ_inf * onDiag (fun ξ => P ξ + R ξ) t)
      atTop (𝓝 (onDiag P_inf 1)) := by
  dsimp only
  refine (thm_perturbation_trueAsymptotic_norm (R := fun ξ => (R ξ : ℂ))
    hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc (Complex.continuous_ofReal.comp hR_cont)
    hR_littleO (fun ξ => by simpa using hR_nonneg ξ)).congr fun t => ?_
  rw [show (fun ξ => ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) + (R ξ : ℂ)) =
      fun ξ => ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 + R ξ : ℝ) : ℂ) by funext ξ; push_cast; rfl,
    heatKernel_real_zero, Complex.norm_real, Real.norm_of_nonneg (onDiag_nonneg _ t)]

end Main

end PerturbationTheorem

/-! ### 2. Shared motivating-symbol helpers and complex vanishing counterexample -/

section MotivatingSetup

private lemma isPositiveHomogeneous_even_pow_fin1 {k : ℕ} (hk : 0 < k) (hk_even : Even k) :
    IsPositiveHomogeneous (fun η : EuclideanSpace ℝ (Fin 1) => (η 0) ^ k) ∧
      diagCLM (fun _ : Fin 1 => (k : ℝ)⁻¹) ∈
        ExpSet (fun η : EuclideanSpace ℝ (Fin 1) => (η 0) ^ k) := by
  have hE : diagCLM (fun _ : Fin 1 => (k : ℝ)⁻¹) ∈
      ExpSet (fun η : EuclideanSpace ℝ (Fin 1) => (η 0) ^ k) := by
    rw [mem_expSet_iff]; intro t ht η
    rw [oneParamGroup_diagCLM _ ht η 0, mul_pow, ← Real.rpow_natCast (t ^ _),
      ← Real.rpow_mul ht.le, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  refine ⟨isPositiveHomogeneous_iff.mpr ⟨((EuclideanSpace.proj (0 : Fin 1)).continuous).pow k,
    isPositiveDefinite_iff.mpr ⟨fun η => hk_even.pow_nonneg (η 0), fun η => by
      rw [pow_eq_zero_iff hk.ne']
      exact ⟨fun h0 => by ext i; fin_cases i; exact h0, fun h0 => by rw [h0]; rfl⟩⟩,
    diagCLM (fun _ : Fin 1 => (k : ℝ)⁻¹), hE,
    isContracting_diagCLM fun _ => inv_pos.mpr (Nat.cast_pos.mpr hk)⟩, hE⟩

private lemma isHomogeneousPair_pow_fin1 {k p : ℕ} (hp : 0 < p) :
    IsHomogeneousPair (canonicalNMH (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => p))
      (diagCLM (fun _ : Fin 1 => (k : ℝ)⁻¹))
      (diagCLM (fun _ : Fin 1 => ((k * p : ℕ) : ℝ)⁻¹)) := by
  rw [isHomogeneousPair_iff]; intro t ht ζ; ext i
  rw [Subsingleton.elim i (0 : Fin 1), oneParamGroup_diagCLM _ ht _ 0, canonicalNMH_apply,
    canonicalNMH_apply, oneParamGroup_diagCLM _ ht ζ 0, mul_pow, ← Real.rpow_natCast (t ^ _),
    ← Real.rpow_mul ht.le]; congr 2; push_cast; field_simp [Nat.cast_ne_zero.mpr hp.ne']

private abbrev motP1 : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ 2
private abbrev motP2 : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ 4
private abbrev motQ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  canonicalNMH (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 2)
private noncomputable abbrev motE1 := diagCLM (fun _ : Fin 1 => ((2 : ℕ) : ℝ)⁻¹)
private noncomputable abbrev motE2 := diagCLM (fun _ : Fin 1 => ((4 : ℕ) : ℝ)⁻¹)
private noncomputable abbrev motF1 := diagCLM (fun _ : Fin 1 => ((2 * 2 : ℕ) : ℝ)⁻¹)
private noncomputable abbrev motF2 := diagCLM (fun _ : Fin 1 => ((4 * 2 : ℕ) : ℝ)⁻¹)

private lemma motP_apply (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    motP1 (ξ.1 + motQ ξ.2) + motP2 ξ.1 = motivatingP ξ := by simp [motP1, motP2, motQ]
private lemma motP_eq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
    motP1 (p.1 + motQ p.2) + motP2 p.1) = motivatingP := funext motP_apply
private lemma continuous_fst0 :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => ξ.1 0) :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
private lemma continuous_snd0 :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => ξ.2 0) :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
private lemma continuous_motivatingP : Continuous motivatingP := by
  rw [motivatingP_def]
  exact ((continuous_fst0.add (continuous_snd0.pow 2)).pow 2).add (continuous_fst0.pow 4)

private lemma mot_hP1 : IsPositiveHomogeneous motP1 ∧ motE1 ∈ ExpSet motP1 :=
  isPositiveHomogeneous_even_pow_fin1 (k := 2) (by norm_num) ⟨1, rfl⟩
private lemma mot_hP2 : IsPositiveHomogeneous motP2 ∧ motE2 ∈ ExpSet motP2 :=
  isPositiveHomogeneous_even_pow_fin1 (k := 4) (by norm_num) ⟨2, rfl⟩
private lemma mot_hQ : IsNondegenerateMultivariateHomogeneous motQ :=
  isNondegenerateMultivariateHomogeneous_canonicalNMH
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => by norm_num)
private lemma mot_hHom1 : IsHomogeneousPair motQ motE1 motF1 :=
  isHomogeneousPair_pow_fin1 (k := 2) (p := 2) (by norm_num)
private lemma mot_hHom2 : IsHomogeneousPair motQ motE2 motF2 :=
  isHomogeneousPair_pow_fin1 (k := 4) (p := 2) (by norm_num)
private lemma mot_hcomm : Commute motE1 motE2 := commute_diagCLM _ _
private lemma mot_hc : IsContracting (motE1 - motE2) := by
  rw [show motE1 - motE2 = diagCLM (fun _ : Fin 1 => ((2 : ℕ) : ℝ)⁻¹ - ((4 : ℕ) : ℝ)⁻¹) from
    (diagCLM_sub _ _).symm]; exact isContracting_diagCLM fun _ => by norm_num
private lemma mot_homOrder : homOrder motP1 + homOrder (motP2 ∘ (-motQ)) = 5 / 8 := by
  have hneg : motP2 ∘ (-motQ) = motP2 ∘ fun ζ => -motQ ζ := rfl
  rw [homOrder_eq_trace mot_hP1.1 mot_hP1.2, hneg,
    (comp_neg_nmh mot_hP2.1 mot_hQ mot_hP2.2 mot_hHom2).2.2, trace_diagCLM, trace_diagCLM]
  norm_num
private lemma mot_onDiag_inf :
    onDiag (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        motP1 p.1 + motP2 (-motQ p.2)) 1 = Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)) := by
  have h1 := (thm_trueAsymptotic_atTop mot_hP1.1 mot_hP2.1 mot_hQ
    mot_hP1.2 mot_hP2.2 mot_hHom1 mot_hHom2 mot_hcomm mot_hc).1
  rw [motP_eq, mot_homOrder] at h1; exact tendsto_nhds_unique h1 motivatingP_trueAsymptotic_atTop

private lemma mot_perturbation_real
    {R : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ} (hR_cont : Continuous R)
    (hR_lo : Asymptotics.IsLittleO (𝓝 0) (fun ξ => (R ξ : ℂ)) motivatingP)
    (hR_nn : ∀ ξ, 0 ≤ R ξ) :
    AsympEquivOn (onDiag (fun ξ => motivatingP ξ + R ξ))
      (fun t => t ^ (-(5 / 8 : ℝ))) (Set.Ici 1) ∧
    Tendsto (fun t => t ^ (5 / 8 : ℝ) * onDiag (fun ξ => motivatingP ξ + R ξ) t)
      atTop (𝓝 (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)))) := by
  have hlo' : Asymptotics.IsLittleO (𝓝 0) (fun ξ => (R ξ : ℂ))
      (fun ξ => motP1 (ξ.1 + motQ ξ.2) + motP2 ξ.1) := by rwa [motP_eq]
  have h1 := thm_perturbation_onDiagonal_real mot_hP1.1 mot_hP2.1 mot_hQ
    mot_hP1.2 mot_hP2.2 mot_hHom1 mot_hHom2 mot_hcomm mot_hc.isNonExpanding hR_cont hlo' hR_nn
  have h2 := thm_perturbation_trueAsymptotic_real mot_hP1.1 mot_hP2.1 mot_hQ
    mot_hP1.2 mot_hP2.2 mot_hHom1 mot_hHom2 mot_hcomm mot_hc hR_cont hlo' hR_nn
  dsimp only at h1 h2; simp_rw [motP_apply] at h1 h2; rw [mot_homOrder] at h1 h2
  rw [mot_onDiag_inf] at h2; exact ⟨h1, h2⟩

/-- Counterexample showing that for general complex-valued perturbations `R` with `Re(R) ≥ 0` and
`R = o(P)` (Theorem 4.1), the on-diagonal heat kernel `H_{P+R}^1(0)` can vanish at `t = 1`,
so `|H_{P+R}^t(0)| ≍ t^{-μ_∞}` holds on `[t₀, ∞)` for large `t₀` rather than all of `[1, ∞)`. -/
theorem thm_perturbation_complex_vanishes_at_one :
    ∃ R : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℂ,
      Continuous R ∧ Asymptotics.IsLittleO (𝓝 0) R motivatingP ∧ (∀ ξ, 0 ≤ (R ξ).re) ∧
      heatKernel (fun ξ => (motivatingP ξ : ℂ) + R ξ) 1 0 = 0 ∧
      ¬ AsympEquivOn (fun t => ‖heatKernel (fun ξ => (motivatingP ξ : ℂ) + R ξ) t 0‖)
          (fun t => t ^ (-(5 / 8 : ℝ))) (Set.Ici 1) := by
  let g : ℝ → ℝ → ℝ := fun δ z => min 1 (max 0 (z / δ - 1)) - min 1 (max 0 (-z / δ - 1))
  have hg_cont : ∀ δ : ℝ, Continuous (g δ) := fun δ =>
    (continuous_const.min (continuous_const.max ((continuous_id.div_const δ).sub continuous_const)))
      |>.sub (continuous_const.min (continuous_const.max
        ((continuous_neg.div_const δ).sub continuous_const)))
  have hg_odd : ∀ δ z : ℝ, g δ (-z) = -g δ z := fun δ z => by dsimp only [g]; rw [neg_neg]; ring
  have hg_zero : ∀ {δ z : ℝ}, 0 < δ → |z| ≤ δ → g δ z = 0 := fun {δ z} hδ hz => by
    have h1 : z / δ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hδ]; exact (abs_le.mp hz).2
    have h2 : -z / δ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hδ]; linarith [(abs_le.mp hz).1]
    dsimp only [g]; rw [max_eq_left h1, max_eq_left h2, min_eq_right zero_le_one]; ring
  have hg_pos_one : ∀ {δ z : ℝ}, 0 < δ → 2 * δ ≤ z → g δ z = 1 := fun {δ z} hδ hz => by
    have h1 : 1 ≤ z / δ - 1 := by
      rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hδ]; exact hz
    have h2 : -z / δ - 1 ≤ 0 := by
      linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : -z ≤ 0) hδ.le]
    dsimp only [g]; rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1, max_eq_left h2,
      min_eq_right zero_le_one, sub_zero]
  have hg_abs_one : ∀ {δ z : ℝ}, 0 < δ → 2 * δ ≤ |z| → |g δ z| = 1 := fun {δ z} hδ hz => by
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [hg_pos_one hδ (by rwa [abs_of_nonneg hz0] at hz), abs_one]
    · have h1 := hg_pos_one hδ (z := -z) (by rwa [abs_of_neg hz0] at hz)
      rw [hg_odd] at h1; rw [show g δ z = -1 by linarith, abs_neg, abs_one]
  have hint_P : Integrable (fun ξ => Real.exp (-motivatingP ξ)) := by
    have h := integrable_exp_neg_mul_symbol mot_hP1.1 mot_hP2.1 mot_hQ
      mot_hP1.2 mot_hP2.2 mot_hHom1 mot_hcomm mot_hc.isNonExpanding zero_lt_one
    simp_rw [motP_apply] at h; simpa using h
  have hint_P_pos : 0 < ∫ ξ, Real.exp (-motivatingP ξ) := by
    obtain ⟨c₁, _, hc₁_pos, _, hlo⟩ := asympEquivOn_iff.mp motivatingP_onDiagonal.2
    have h1' := (hlo 1 le_rfl).1; rw [Real.one_rpow, mul_one, onDiag_apply] at h1'
    simpa using (mul_pos_iff_of_pos_left (by positivity : 0 < ((2 * Real.pi) ^ (1 + 1))⁻¹)).mp
      (lt_of_lt_of_le hc₁_pos h1')
  have hcos_meas : ∀ (c δ : ℝ), AEStronglyMeasurable (fun ξ =>
      Real.exp (-motivatingP ξ) * Real.cos (c * g δ (ξ.2 0))) := fun c δ =>
    ((Real.continuous_exp.comp continuous_motivatingP.neg).mul (Real.continuous_cos.comp
      (continuous_const.mul ((hg_cont δ).comp continuous_snd0)))).aestronglyMeasurable
  have hcos_bnd : ∀ (c δ : ℝ) (ξ),
      ‖Real.exp (-motivatingP ξ) * Real.cos (c * g δ (ξ.2 0))‖ ≤ Real.exp (-motivatingP ξ) :=
    fun c δ ξ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)
  have hlim_neg : Tendsto (fun δ : ℝ =>
      ∫ ξ, Real.exp (-motivatingP ξ) * Real.cos (Real.pi * g δ (ξ.2 0)))
      (𝓝[>] 0) (𝓝 (-(∫ ξ, Real.exp (-motivatingP ξ)))) := by
    rw [show -(∫ ξ, Real.exp (-motivatingP ξ)) = ∫ ξ, Real.exp (-motivatingP ξ) * (-1) by
      simp [integral_neg]]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => Real.exp (-motivatingP ξ))
      (Eventually.of_forall fun δ => hcos_meas Real.pi δ)
      (Eventually.of_forall fun δ => Eventually.of_forall (hcos_bnd Real.pi δ)) hint_P ?_
    have hae_ne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), ξ.2 0 ≠ 0 := by
      have hset : {ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | ξ.2 0 = 0} =
          (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ {(0 : EuclideanSpace ℝ (Fin 1))} := by
        ext ⟨η, ζ⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
        exact ⟨fun h => by ext i; fin_cases i; exact h, fun h => by rw [h]; rfl⟩
      rw [ae_iff]
      change volume {ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | ¬ ξ.2 0 ≠ 0} = 0
      simp_rw [not_not]; simp [hset, Measure.volume_eq_prod, Measure.prod_prod]
    filter_upwards [hae_ne] with ξ hξ; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (abs_pos.mpr hξ))] with δ hδ
    rcases (abs_eq zero_le_one).mp (hg_abs_one hδ.1 (by linarith [hδ.2])) with h1 | h1
    · rw [h1, mul_one, Real.cos_pi]
    · rw [h1]; simp [Real.cos_pi]
  obtain ⟨δ, hδ_pos, hδ_neg⟩ : ∃ δ > (0 : ℝ),
      ∫ ξ, Real.exp (-motivatingP ξ) * Real.cos (Real.pi * g δ (ξ.2 0)) < 0 :=
    ((tendsto_order.mp hlim_neg).2 0 (neg_lt_zero.mpr hint_P_pos) |>.and
      self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2, h.1⟩
  let F : ℝ → ℝ := fun c => ∫ ξ, Real.exp (-motivatingP ξ) * Real.cos (c * g δ (ξ.2 0))
  have hF_cont : Continuous F := continuous_of_dominated
    (bound := fun ξ => Real.exp (-motivatingP ξ)) (fun c => hcos_meas c δ)
    (fun c => Eventually.of_forall (hcos_bnd c δ)) hint_P (Eventually.of_forall fun _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
  obtain ⟨c, _, hc0⟩ := intermediate_value_Icc' Real.pi_pos.le hF_cont.continuousOn
    (⟨hδ_neg.le, (by simpa [F] using hint_P_pos : 0 < F 0).le⟩ :
      (0 : ℝ) ∈ Set.Icc (F Real.pi) (F 0))
  let R : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun ξ => Complex.I * ((c * g δ (ξ.2 0) : ℝ) : ℂ)
  have hR_cont : Continuous R := continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul ((hg_cont δ).comp continuous_snd0)))
  have hR_littleO : Asymptotics.IsLittleO (𝓝 0) R motivatingP := by
    have hev : ∀ᶠ ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) in 𝓝 0, R ξ = 0 := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd0) continuous_const).mem_nhds
        (by simpa using hδ_pos)] with ξ hξ
      dsimp only [R]; rw [hg_zero hδ_pos hξ.le]; simp
    exact (Asymptotics.isLittleO_zero motivatingP (𝓝 0)).congr' (hev.mono fun _ h => h.symm)
      EventuallyEq.rfl
  have hsin_zero : ∫ ξ, Real.exp (-motivatingP ξ) * Real.sin (c * g δ (ξ.2 0)) = 0 := by
    let flip := (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 1))).prodCongr
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 1)))
    have hmp : MeasurePreserving flip volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    have hcomp := hmp.integral_comp'
      (fun ξ => Real.exp (-motivatingP ξ) * Real.sin (c * g δ (ξ.2 0)))
    have hneg_eq : (fun ξ => Real.exp (-motivatingP (flip ξ)) * Real.sin (c * g δ ((flip ξ).2 0))) =
        fun ξ => -(Real.exp (-motivatingP ξ) * Real.sin (c * g δ (ξ.2 0))) := by
      funext ⟨η, ζ⟩; change Real.exp (-motivatingP (η, -ζ)) * Real.sin (c * g δ ((-ζ) 0)) = _
      rw [show motivatingP (η, -ζ) = motivatingP (η, ζ) by simp [motivatingP_apply],
        PiLp.neg_apply, hg_odd, mul_neg, Real.sin_neg, mul_neg]
    rw [hneg_eq, integral_neg] at hcomp; linarith
  have hH_zero : heatKernel (fun ξ => (motivatingP ξ : ℂ) + R ξ) 1 0 = 0 := by
    rw [heatKernel_apply, Complex.ofReal_one]
    have hsplit : (fun ξ => Complex.exp (-1 * ((motivatingP ξ : ℂ) + R ξ)) *
          Complex.exp (-Complex.I * (prodInner 0 ξ : ℂ))) =
        fun ξ => ((Real.exp (-motivatingP ξ) * Real.cos (c * g δ (ξ.2 0)) : ℝ) : ℂ) +
          (-Complex.I) * ((Real.exp (-motivatingP ξ) * Real.sin (c * g δ (ξ.2 0)) : ℝ) : ℂ) := by
      funext ξ; rw [prodInner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        neg_one_mul, neg_add, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      dsimp only [R]; rw [show -(Complex.I * ((c * g δ (ξ.2 0) : ℝ) : ℂ)) =
          ((-(c * g δ (ξ.2 0)) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hcos_int : Integrable (fun ξ =>
        ((Real.exp (-motivatingP ξ) * Real.cos (c * g δ (ξ.2 0)) : ℝ) : ℂ)) :=
      (hint_P.mono' (hcos_meas c δ) (Eventually.of_forall (hcos_bnd c δ))).ofReal
    have hsin_r : Integrable (fun ξ => Real.exp (-motivatingP ξ) * Real.sin (c * g δ (ξ.2 0))) :=
      hint_P.mono' ((Real.continuous_exp.comp continuous_motivatingP.neg).mul
        (Real.continuous_sin.comp (continuous_const.mul
          ((hg_cont δ).comp continuous_snd0)))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (Real.exp_pos _).le).trans_eq (mul_one _))
    have hsin_int : Integrable (fun ξ =>
        (-Complex.I) * ((Real.exp (-motivatingP ξ) * Real.sin (c * g δ (ξ.2 0)) : ℝ) : ℂ)) :=
      hsin_r.ofReal.const_mul (-Complex.I)
    rw [hsplit, integral_add hcos_int hsin_int, integral_const_mul,
      show (∫ ξ, ((Real.exp (-motivatingP ξ) * Real.cos (c * g δ (ξ.2 0)) : ℝ) : ℂ)) =
        ((F c : ℝ) : ℂ) from integral_ofReal,
      show (∫ ξ, ((Real.exp (-motivatingP ξ) * Real.sin (c * g δ (ξ.2 0)) : ℝ) : ℂ)) =
        ((∫ ξ, Real.exp (-motivatingP ξ) * Real.sin (c * g δ (ξ.2 0)) : ℝ) : ℂ) from
        integral_ofReal, hc0, hsin_zero]; simp
  refine ⟨R, hR_cont, hR_littleO, fun ξ => by simp [R], hH_zero, fun hasymp => ?_⟩
  obtain ⟨c₁, _, hc₁_pos, _, hbnd⟩ := asympEquivOn_iff.mp hasymp
  have h1 := (hbnd 1 le_rfl).1; rw [hH_zero, norm_zero, Real.one_rpow, mul_one] at h1; linarith

end MotivatingSetup

/-! ### 3. Examples 4.3, 4.4, and 4.5 -/

section PerturbationExamples

/-- Example 4.3 (`Λ + Λ²`): `P(ξ)² = o(P(ξ))` at `0` for `motivatingP`. -/
theorem example43_isLittleO :
    Asymptotics.IsLittleO (𝓝 0)
      (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        ((motivatingP ξ ^ 2 : ℝ) : ℂ)) motivatingP := by
  have hP_tend : Tendsto motivatingP (𝓝 0) (𝓝 0) := by
    simpa [motivatingP_apply] using (continuous_motivatingP.continuousAt (x := 0)).tendsto
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hP_tend (Metric.ball_mem_nhds 0 hc)] with ξ hξ
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hξ
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq, abs_mul]
  exact mul_le_mul_of_nonneg_right hξ.le (abs_nonneg _)

/-- Example 4.3 (`Λ + Λ²`): uniform perturbation estimate for `P + P²`. -/
theorem example43_uniform :
    ∀ ε > 0, ∃ t₀ ≥ (1 : ℝ), ∀ t ≥ t₀, ∀ x,
      t ^ (5 / 8 : ℝ) *
        ‖heatKernel (fun ξ => (motivatingP ξ : ℂ) + ((motivatingP ξ ^ 2 : ℝ) : ℂ)) t x -
          heatKernel (fun ξ => (motivatingP ξ : ℂ)) t x‖ < ε := by
  have hres := thm_perturbation_uniform (R := fun ξ => ((motivatingP ξ ^ 2 : ℝ) : ℂ))
    mot_hP1.1 mot_hP2.1 mot_hQ mot_hP1.2 mot_hP2.2 mot_hHom1 mot_hHom2 mot_hcomm
    mot_hc.isNonExpanding (Complex.continuous_ofReal.comp (continuous_motivatingP.pow 2))
    (by rw [motP_eq]; exact example43_isLittleO)
    (fun _ => by rw [Complex.ofReal_re]; exact sq_nonneg _)
  dsimp only at hres; simp_rw [motP_apply] at hres; rwa [mot_homOrder] at hres

/-- Example 4.3 (`Λ + Λ²`): large-time on-diagonal asymptotics `≍ t^{-5/8}` on `[1, ∞)`. -/
theorem example43_onDiagonal :
    AsympEquivOn (onDiag (fun ξ => motivatingP ξ + motivatingP ξ ^ 2))
      (fun t => t ^ (-(5 / 8 : ℝ))) (Set.Ici 1) :=
  (mot_perturbation_real (R := fun ξ => motivatingP ξ ^ 2)
    (continuous_motivatingP.pow 2) example43_isLittleO (fun _ => sq_nonneg _)).1

/-- Example 4.3 (`Λ + Λ²`): exact large-time limit `Γ(9/8) / (2 π^{3/2})`. -/
theorem example43_trueAsymptotic :
    Tendsto (fun t => t ^ (5 / 8 : ℝ) * onDiag (fun ξ => motivatingP ξ + motivatingP ξ ^ 2) t)
      atTop (𝓝 (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)))) :=
  (mot_perturbation_real (R := fun ξ => motivatingP ξ ^ 2)
    (continuous_motivatingP.pow 2) example43_isLittleO (fun _ => sq_nonneg _)).2

section Example44

variable {a b : ℕ} {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
  {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
  {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
  {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
  (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
  (hQ : IsNondegenerateMultivariateHomogeneous Q)
  (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
include hP₁ hP₂ hQ hE₁ hE₂

/-- Example 4.4 (`q(Λ)`): `q(P(ξ)) - P(ξ) = o(P(ξ))` at `0` when `q(0) = 0, q'(0) = 1`. -/
theorem example44_isLittleO (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    {q : Polynomial ℝ} (hq0 : q.eval 0 = 0) (hq1 : q.derivative.eval 0 = 1) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    Asymptotics.IsLittleO (𝓝 0) (fun ξ => ((q.eval (P ξ) - P ξ : ℝ) : ℂ)) P := by
  dsimp only; set P := fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
    P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
  have hP0 : P 0 = 0 := by
    dsimp only [P]
    rw [Prod.fst_zero, Prod.snd_zero, nmh_map_zero_of_expSet hP₂ hQ hE₂ hHom₂, add_zero,
      map_zero_of_mem_expSet hE₁, map_zero_of_mem_expSet hE₂, add_zero]
  have hP_tend : Tendsto P (𝓝 0) (𝓝 0) :=
    hP0 ▸ ((continuous_symbol_prod hP₁ hP₂ hQ).continuousAt (x := 0)).tendsto
  have hderiv : HasDerivAt (fun x : ℝ => q.eval x - x) 0 0 := by
    have h := (q.hasDerivAt (0 : ℝ)).sub (hasDerivAt_id (0 : ℝ)); rwa [hq1, sub_self] at h
  have hlo_real : Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (fun x : ℝ => q.eval x - x) id := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hderiv) hc] with x hx
    simpa [hq0] using hx
  have hlo_comp := hlo_real.comp_tendsto hP_tend
  rw [Asymptotics.isLittleO_iff] at hlo_comp ⊢
  intro c hc; filter_upwards [hlo_comp hc] with ξ hξ; rwa [Complex.norm_real]

/-- Example 4.4 (`q(Λ)`): large-time on-diagonal asymptotics `onDiag (q ∘ P) ≍ t^{-μ_∞}` on
`[1, ∞)`. -/
theorem example44_onDiagonal (hHom₁ : IsHomogeneousPair Q E₁ F₁)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂) (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    {q : Polynomial ℝ} (hq0 : q.eval 0 = 0) (hq1 : q.derivative.eval 0 = 1)
    (hq_ge : ∀ l : ℝ, 0 ≤ l → l ≤ q.eval l) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    AsympEquivOn (onDiag (fun ξ => q.eval (P ξ))) (fun t => t ^ (-μ_inf)) (Set.Ici 1) := by
  dsimp only; set P := fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
    P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1; have hPCont := continuous_symbol_prod hP₁ hP₂ hQ
  have hres := thm_perturbation_onDiagonal_real (R := fun ξ => q.eval (P ξ) - P ξ)
    hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne ((q.continuous.comp hPCont).sub hPCont)
    (example44_isLittleO hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hq0 hq1)
    (fun ξ => sub_nonneg.mpr (hq_ge (P ξ) (symbol_prod_nonneg hP₁ hP₂ ξ)))
  dsimp only at hres
  rwa [show (fun ξ => P ξ + (q.eval (P ξ) - P ξ)) = fun ξ => q.eval (P ξ) by funext ξ; ring]
    at hres

/-- Example 4.4 (`q(Λ)`): true large-time asymptotic limit when `{t^{E₁ - E₂}}` is contracting. -/
theorem example44_trueAsymptotic (hHom₁ : IsHomogeneousPair Q E₁ F₁)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂) (hcomm : Commute E₁ E₂) (hc : IsContracting (E₁ - E₂))
    {q : Polynomial ℝ} (hq0 : q.eval 0 = 0) (hq1 : q.derivative.eval 0 = 1)
    (hq_ge : ∀ l : ℝ, 0 ≤ l → l ≤ q.eval l) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1
    let P_inf : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => P₁ ξ.1 + P₂ (-Q ξ.2)
    let μ_inf : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    Tendsto (fun t => t ^ μ_inf * onDiag (fun ξ => q.eval (P ξ)) t)
      atTop (𝓝 (onDiag P_inf 1)) := by
  dsimp only; set P := fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
    P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1; have hPCont := continuous_symbol_prod hP₁ hP₂ hQ
  have hres := thm_perturbation_trueAsymptotic_real (R := fun ξ => q.eval (P ξ) - P ξ)
    hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc ((q.continuous.comp hPCont).sub hPCont)
    (example44_isLittleO hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hq0 hq1)
    (fun ξ => sub_nonneg.mpr (hq_ge (P ξ) (symbol_prod_nonneg hP₁ hP₂ ξ)))
  dsimp only at hres
  rwa [show (fun ξ => P ξ + (q.eval (P ξ) - P ξ)) = fun ξ => q.eval (P ξ) by funext ξ; ring]
    at hres

end Example44

/-- Example 4.5 (`ex:PerturbByLaplace`): region-decomposition bound on `{motivatingP < 1}` giving
`(η² + ζ²)⁵ = o(motivatingP)` at `0`. -/
theorem example45_isLittleO :
    Asymptotics.IsLittleO (𝓝 0)
      (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        ((((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2) ^ 5 : ℝ) : ℂ)) motivatingP := by
  have hbound_open : ∀ ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      motivatingP ξ < 1 →
      ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2) ^ 5 ≤ 625 * ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2) * motivatingP ξ := by
    intro ξ hlt; set η := ξ.1 0; set ζ := ξ.2 0; set p := motivatingP ξ
    have hp_eq : p = (η + ζ ^ 2) ^ 2 + η ^ 4 := motivatingP_apply ξ
    have hp_nn : 0 ≤ p := by rw [hp_eq]; positivity
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_lt2 : Real.sqrt 2 < 2 := by nlinarith [show Real.sqrt 2 ^ 2 < 2 ^ 2 by linarith]
    have hη_le : η ^ 2 ≤ p ^ (1 / 2 : ℝ) := by
      refine le_of_sq_le_sq ?_ (Real.rpow_nonneg hp_nn _)
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp_nn]; norm_num
      rw [hp_eq]; nlinarith [sq_nonneg (η + ζ ^ 2)]
    have hp12_le14 : p ^ (1 / 2 : ℝ) ≤ p ^ (1 / 4 : ℝ) := by
      rcases eq_or_lt_of_le hp_nn with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hlt.le (by norm_num)
    have hmain : η ^ 2 + ζ ^ 2 ≤ 5 * p ^ (1 / 4 : ℝ) := by
      by_cases hR1 : |η + ζ ^ 2| ≤ (1 - 1 / Real.sqrt 2) * ζ ^ 2
      · have hpos_le : 1 / Real.sqrt 2 * ζ ^ 2 ≤ -η := by
          linarith [(abs_le.mp hR1).2,
            show (1 - 1 / Real.sqrt 2) * ζ ^ 2 = ζ ^ 2 - 1 / Real.sqrt 2 * ζ ^ 2 by ring]
        have hζ_le_η : ζ ^ 2 ≤ -(Real.sqrt 2 * η) := by
          have h2 := mul_le_mul_of_nonneg_left hpos_le hsqrt2_pos.le
          rw [← mul_assoc, mul_one_div_cancel hsqrt2_pos.ne', one_mul] at h2; linarith
        have hζ8 : ζ ^ 8 ≤ 4 * p := by
          have h1 := pow_le_pow_left₀ (sq_nonneg ζ) hζ_le_η 4
          have h2 : (-(Real.sqrt 2 * η)) ^ 4 = 4 * η ^ 4 := by
            rw [show (-(Real.sqrt 2 * η)) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 * η ^ 4 by ring, hsqrt2_sq]
            norm_num
          have h3 : η ^ 4 ≤ p := by rw [hp_eq]; linarith [sq_nonneg (η + ζ ^ 2)]
          linarith [show (ζ ^ 2) ^ 4 = ζ ^ 8 by ring]
        have hζ2_le : ζ ^ 2 ≤ Real.sqrt 2 * p ^ (1 / 4 : ℝ) := by
          have h4 : (ζ ^ 2) ^ 4 ≤ (Real.sqrt 2 * p ^ (1 / 4 : ℝ)) ^ 4 := by
            rw [mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsqrt2_sq,
              ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp_nn]
            norm_num; linarith [show (ζ ^ 2) ^ 4 = ζ ^ 8 by ring]
          have hsq4 : ((ζ ^ 2) ^ 2) ^ 2 ≤ ((Real.sqrt 2 * p ^ (1 / 4 : ℝ)) ^ 2) ^ 2 := by
            linarith [show ((ζ ^ 2) ^ 2) ^ 2 = (ζ ^ 2) ^ 4 by ring,
              show ((Real.sqrt 2 * p ^ (1 / 4 : ℝ)) ^ 2) ^ 2 =
                (Real.sqrt 2 * p ^ (1 / 4 : ℝ)) ^ 4 by ring]
          exact le_of_sq_le_sq (le_of_sq_le_sq hsq4 (sq_nonneg _))
            (mul_nonneg hsqrt2_pos.le (Real.rpow_nonneg hp_nn _))
        nlinarith [Real.rpow_nonneg hp_nn (1 / 4 : ℝ)]
      · push Not at hR1
        have hc_pos : 0 < 1 - 1 / Real.sqrt 2 := by
          have h1 : 1 < Real.sqrt 2 := by nlinarith [show 1 ^ 2 < Real.sqrt 2 ^ 2 by linarith]
          linarith [(div_lt_one hsqrt2_pos).mpr h1]
        have hinv : (1 - 1 / Real.sqrt 2)⁻¹ = 2 + Real.sqrt 2 := by
          refine inv_eq_of_mul_eq_one_right ?_
          rw [show (1 - 1 / Real.sqrt 2) * (2 + Real.sqrt 2) =
              (Real.sqrt 2 - 1) * (2 + Real.sqrt 2) / Real.sqrt 2 by field_simp [hsqrt2_pos.ne'],
            div_eq_one_iff_eq hsqrt2_pos.ne']; nlinarith [hsqrt2_sq]
        have hsq : ((1 - 1 / Real.sqrt 2) * ζ ^ 2) ^ 2 ≤ p := by
          have h1 := pow_le_pow_left₀ (mul_nonneg hc_pos.le (sq_nonneg ζ)) hR1.le 2
          rw [sq_abs] at h1
          exact le_trans h1 (by rw [hp_eq]; linarith [show 0 ≤ η ^ 4 by positivity])
        have hζ2_le : ζ ^ 2 ≤ (2 + Real.sqrt 2) * p ^ (1 / 2 : ℝ) := by
          have h1 : (1 - 1 / Real.sqrt 2) * ζ ^ 2 ≤ p ^ (1 / 2 : ℝ) := by
            refine le_of_sq_le_sq ?_ (Real.rpow_nonneg hp_nn _)
            rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp_nn,
              show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]; exact hsq
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc_pos).le
          rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, hinv] at h2
        nlinarith [Real.rpow_nonneg hp_nn (1 / 4 : ℝ)]
    have hpow4 : (η ^ 2 + ζ ^ 2) ^ 4 ≤ 625 * p := by
      have h1 := pow_le_pow_left₀ (by positivity) hmain 4
      rw [mul_pow, ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp_nn] at h1
      norm_num at h1; exact h1
    rw [show (η ^ 2 + ζ ^ 2) ^ 5 = (η ^ 2 + ζ ^ 2) * (η ^ 2 + ζ ^ 2) ^ 4 by ring]
    nlinarith [show 0 ≤ η ^ 2 + ζ ^ 2 by positivity]
  have hopen1 : {ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      motivatingP ξ < 1} ∈ 𝓝 0 :=
    (isOpen_lt continuous_motivatingP continuous_const).mem_nhds (by simp [motivatingP_apply])
  have hrad_tend : Tendsto (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      625 * ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        625 * ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2)) :=
      continuous_const.mul ((continuous_fst0.pow 2).add (continuous_snd0.pow 2))
    simpa using (hcont.continuousAt (x := 0)).tendsto
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hopen1, hrad_tend (Metric.ball_mem_nhds 0 hc)] with ξ hξ1 hξ2
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (by positivity)] at hξ2
  have hp_nn : 0 ≤ motivatingP ξ := by rw [motivatingP_apply]; positivity
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp_nn]
  exact le_trans (hbound_open ξ hξ1) (mul_le_mul_of_nonneg_right hξ2.le hp_nn)

/-- Example 4.5 (`ex:PerturbByLaplace`): large-time on-diagonal asymptotics for `Λ + (-Δ)⁵`. -/
theorem example45_onDiagonal :
    AsympEquivOn (onDiag (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        motivatingP ξ + ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2) ^ 5))
      (fun t => t ^ (-(5 / 8 : ℝ))) (Set.Ici 1) :=
  (mot_perturbation_real (R := fun ξ => ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2) ^ 5)
    (((continuous_fst0.pow 2).add (continuous_snd0.pow 2)).pow 5)
    example45_isLittleO (fun _ => by positivity)).1

/-- Example 4.5 (`ex:PerturbByLaplace`): exact large-time limit for `Λ + (-Δ)⁵`. -/
theorem example45_trueAsymptotic :
    Tendsto (fun t => t ^ (5 / 8 : ℝ) *
        onDiag (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
          motivatingP ξ + ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2) ^ 5) t)
      atTop (𝓝 (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)))) :=
  (mot_perturbation_real (R := fun ξ => ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 2) ^ 5)
    (((continuous_fst0.pow 2).add (continuous_snd0.pow 2)).pow 5)
    example45_isLittleO (fun _ => by positivity)).2

end PerturbationExamples

/-! ### 4. Example 4.7 (`ex:R1R2Details`) -/

section Example47

/-- First perturbation polynomial in Example 4.7: `R₁(η, ζ) = η² ζ² + 2 η ζ⁴ + ζ⁶`. -/
def example47_R1 (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (ξ.1 0) ^ 2 * (ξ.2 0) ^ 2 + 2 * (ξ.1 0) * (ξ.2 0) ^ 4 + (ξ.2 0) ^ 6

theorem example47_R1_def : example47_R1 = fun ξ =>
    (ξ.1 0) ^ 2 * (ξ.2 0) ^ 2 + 2 * (ξ.1 0) * (ξ.2 0) ^ 4 + (ξ.2 0) ^ 6 := by rfl

@[simp]
theorem example47_R1_apply (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    example47_R1 ξ = (ξ.1 0) ^ 2 * (ξ.2 0) ^ 2 + 2 * (ξ.1 0) * (ξ.2 0) ^ 4 + (ξ.2 0) ^ 6 := by rfl

/-- Second perturbation polynomial in Example 4.7: `R₂(η, ζ) = η² ζ⁴`. -/
def example47_R2 (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (ξ.1 0) ^ 2 * (ξ.2 0) ^ 4

theorem example47_R2_def : example47_R2 = fun ξ => (ξ.1 0) ^ 2 * (ξ.2 0) ^ 4 := by rfl

@[simp]
theorem example47_R2_apply (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    example47_R2 ξ = (ξ.1 0) ^ 2 * (ξ.2 0) ^ 4 := by rfl

/-- Example 4.7: `R₁(ξ) = o(motivatingP ξ)` as `ξ → 0`, proved via `rTildeVeryNice_tfae`. -/
theorem example47_R1_isLittleO :
    Asymptotics.IsLittleO (𝓝 0) (fun ξ => (example47_R1 ξ : ℂ)) motivatingP := by
  have hR1_cont : Continuous (fun ξ => (example47_R1 ξ : ℂ)) := Complex.continuous_ofReal.comp <| by
    rw [example47_R1_def]
    exact (((continuous_fst0.pow 2).mul (continuous_snd0.pow 2)).add
      ((continuous_const.mul continuous_fst0).mul (continuous_snd0.pow 4))).add
      (continuous_snd0.pow 6)
  have htfae := rTildeVeryNice_tfae mot_hP1.1 mot_hP2.1 mot_hQ mot_hP1.2 mot_hP2.2 mot_hHom2
    mot_hcomm mot_hc isOpen_univ (Set.mem_univ 0) hR1_cont.continuousOn
  rw [motP_eq] at htfae; refine (htfae.out 1 3).mpr ?_; rw [isSubhomogeneous_iff]; intro ε hε K hK
  obtain ⟨M₀, hM₀⟩ := (hK.image ((continuous_fst0.pow 2).mul (continuous_snd0.pow 2))).bddAbove
  let M : ℝ := max M₀ 0 + 1; have hM_pos : 0 < M := by linarith [le_max_right M₀ 0]
  refine ⟨(ε / M) ^ 4, pow_pos (div_pos hε hM_pos) 4, fun t ht ξ hξ => ?_⟩
  have hval : ((fun p => (example47_R1 p : ℂ)) ∘ shearMap motQ)
      (oneParamGroup (motE1.prodMap motF2) t ξ) =
      ((t ^ (5 / 4 : ℝ) * ((ξ.1 0) ^ 2 * (ξ.2 0) ^ 2) : ℝ) : ℂ) := by
    simp only [Function.comp_apply, oneParamGroup_prodMap, shearMap_apply, example47_R1_apply,
      PiLp.sub_apply, motQ, canonicalNMH_apply, oneParamGroup_diagCLM _ ht.1]
    have h1 : (t ^ ((2 : ℕ) : ℝ)⁻¹ * ξ.1 0 - (t ^ ((4 * 2 : ℕ) : ℝ)⁻¹ * ξ.2 0) ^ 2) ^ 2 *
        (t ^ ((4 * 2 : ℕ) : ℝ)⁻¹ * ξ.2 0) ^ 2 +
        2 * (t ^ ((2 : ℕ) : ℝ)⁻¹ * ξ.1 0 - (t ^ ((4 * 2 : ℕ) : ℝ)⁻¹ * ξ.2 0) ^ 2) *
          (t ^ ((4 * 2 : ℕ) : ℝ)⁻¹ * ξ.2 0) ^ 4 + (t ^ ((4 * 2 : ℕ) : ℝ)⁻¹ * ξ.2 0) ^ 6 =
        (t ^ ((2 : ℕ) : ℝ)⁻¹) ^ 2 * (t ^ ((4 * 2 : ℕ) : ℝ)⁻¹) ^ 2 *
          ((ξ.1 0) ^ 2 * (ξ.2 0) ^ 2) := by ring
    rw [h1, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.1.le,
      ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]
    congr 3; norm_num
  rw [hval, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (by positivity))]
  have hle_M0 : (ξ.1 0) ^ 2 * (ξ.2 0) ^ 2 ≤ M₀ := hM₀ ⟨ξ, hξ, rfl⟩
  have hle_M : (ξ.1 0) ^ 2 * (ξ.2 0) ^ 2 ≤ M := by linarith [le_max_left M₀ 0]
  have ht14 : t ^ (1 / 4 : ℝ) ≤ ε / M := by
    have h1 := Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (ε / M), ← Real.rpow_mul (div_pos hε hM_pos).le] at h1
    norm_num at h1; exact h1
  rw [show t ^ (5 / 4 : ℝ) = t * t ^ (1 / 4 : ℝ) by
    rw [← Real.rpow_one_add' ht.1.le (by norm_num)]; norm_num]
  calc t * t ^ (1 / 4 : ℝ) * ((ξ.1 0) ^ 2 * (ξ.2 0) ^ 2)
      ≤ t * (ε / M) * M := mul_le_mul (mul_le_mul_of_nonneg_left ht14 ht.1.le) hle_M
        (by positivity) (mul_nonneg ht.1.le (div_pos hε hM_pos).le)
    _ = ε * t := by field_simp [hM_pos.ne']

/-- Example 4.7: `R₂(ξ) ≠ o(motivatingP ξ)` as `ξ → 0`, proved via `rTildeVeryNice_tfae`. -/
theorem example47_R2_not_isLittleO :
    ¬ Asymptotics.IsLittleO (𝓝 0) (fun ξ => (example47_R2 ξ : ℂ)) motivatingP := by
  intro hlo
  have hR2_cont : Continuous (fun ξ => (example47_R2 ξ : ℂ)) := Complex.continuous_ofReal.comp <| by
    rw [example47_R2_def]; exact (continuous_fst0.pow 2).mul (continuous_snd0.pow 4)
  have htfae := rTildeVeryNice_tfae mot_hP1.1 mot_hP2.1 mot_hQ mot_hP1.2 mot_hP2.2 mot_hHom2
    mot_hcomm mot_hc isOpen_univ (Set.mem_univ 0) hR2_cont.continuousOn
  rw [motP_eq] at htfae
  let ξ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (0, WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := (isSubhomogeneous_iff.mp ((htfae.out 1 3).mp hlo))
    (1 / 2) (by norm_num) {ξ₀} isCompact_singleton
  have hbound := ht₀ t₀ ⟨ht₀_pos, le_rfl⟩ ξ₀ (Set.mem_singleton ξ₀)
  have hval : ((fun p => (example47_R2 p : ℂ)) ∘ shearMap motQ)
      (oneParamGroup (motE1.prodMap motF2) t₀ ξ₀) = (t₀ : ℂ) := by
    simp only [Function.comp_apply, oneParamGroup_prodMap, shearMap_apply, example47_R2_apply,
      PiLp.sub_apply, motQ, canonicalNMH_apply, oneParamGroup_diagCLM _ ht₀_pos]
    rw [show ξ₀.1 0 = 0 from rfl, show ξ₀.2 0 = 1 from rfl, mul_zero, mul_one, zero_sub, neg_sq]
    norm_cast; rw [← pow_mul, ← pow_add, ← Real.rpow_natCast (t₀ ^ _), ← Real.rpow_mul ht₀_pos.le]
    norm_num
  rw [hval, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le] at hbound; linarith

end Example47

/-! ### 5. Example 4.8, Proposition 4.9, and Corollary 4.10 -/

section CanonicalPerturbation

/-- The Laplacian-power perturbation symbol `L_k(η, ζ) = (‖η‖² + ‖ζ‖²)^k` on `ℝ^a × ℝ^b`. -/
noncomputable def laplacePow {a b : ℕ} (k : ℝ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) : ℝ := (‖ξ.1‖ ^ 2 + ‖ξ.2‖ ^ 2) ^ k

theorem laplacePow_def {a b : ℕ} (k : ℝ) :
    laplacePow (a := a) (b := b) k = fun ξ => (‖ξ.1‖ ^ 2 + ‖ξ.2‖ ^ 2) ^ k := by rfl

@[simp]
theorem laplacePow_apply {a b : ℕ} (k : ℝ)
    (ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    laplacePow k ξ = (‖ξ.1‖ ^ 2 + ‖ξ.2‖ ^ 2) ^ k := by rfl

private lemma continuous_laplacePow {a b : ℕ} {k : ℝ} (hk : 0 ≤ k) :
    Continuous (laplacePow (a := a) (b := b) k) := by
  rw [laplacePow_def]
  exact ((continuous_norm.comp continuous_fst).pow 2 |>.add
    ((continuous_norm.comp continuous_snd).pow 2)).rpow_const fun _ => Or.inr hk

private lemma diagCLM_pos_of_isContracting {a : ℕ} {d : Fin a → ℝ}
    (hc : IsContracting (diagCLM d)) (j : Fin a) : 0 < d j := by
  by_contra hle; push Not at hle
  obtain ⟨t, ht_lt, ht_pos, ht_le1⟩ := (((tendsto_order.mp (isContracting_iff.mp hc)).2 (1 / 2)
    (by norm_num)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let e : EuclideanSpace ℝ (Fin a) := PiLp.single 2 j 1
  have hge : 1 ≤ ‖oneParamGroup (diagCLM d) t e‖ := by
    have hcoord : |oneParamGroup (diagCLM d) t e j| ≤ ‖oneParamGroup (diagCLM d) t e‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (oneParamGroup (diagCLM d) t e) j
    rw [oneParamGroup_diagCLM d ht_pos e j, show e j = 1 by simp [e], mul_one,
      abs_of_pos (Real.rpow_pos_of_pos ht_pos _)] at hcoord
    exact le_trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht_le1.le hle) hcoord
  have hle' := ContinuousLinearMap.le_opNorm (oneParamGroup (diagCLM d) t) e
  rw [show ‖e‖ = 1 by simp [e], mul_one] at hle'; linarith

private lemma isHomogeneousPair_canonicalNMH_perm {a : ℕ} (σ : Equiv.Perm (Fin a))
    {α : Fin a → ℕ} (hα : ∀ j, 0 < α j) (d : Fin a → ℝ) :
    IsHomogeneousPair (canonicalNMH σ α) (diagCLM d)
      (diagCLM (fun j : Fin a => d (σ.symm j) / (α (σ.symm j) : ℝ))) := by
  rw [isHomogeneousPair_iff]; intro t ht ζ; ext j
  rw [oneParamGroup_diagCLM _ ht _ j, canonicalNMH_apply, canonicalNMH_apply,
    oneParamGroup_diagCLM _ ht ζ (σ j), Equiv.symm_apply_apply, mul_pow,
    ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.le,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hα j).ne')]

/-- Proposition 4.9 (`prop:CanonicalPerturbation`): for canonical multivariate homogeneous `Q`
with permutation `σ`, exponents `α_j > 0`, and diagonal exponents `d₁ j > d₂ j`, the
Laplacian power `L_k(ξ) = (‖η‖² + ‖ζ‖²)^k` satisfies `L_k = o(P)` at `0` whenever `k > 0` and
`2 * k * (d₂ j / α j) > 1` for all `j`. -/
theorem prop49_canonicalPerturbation {a : ℕ}
    (σ : Equiv.Perm (Fin a)) {α : Fin a → ℕ} (hα : ∀ j, 0 < α j)
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    {d₁ d₂ : Fin a → ℝ} (hE₁ : diagCLM d₁ ∈ ExpSet P₁) (hE₂ : diagCLM d₂ ∈ ExpSet P₂)
    (hlt : ∀ j, d₂ j < d₁ j) {k : ℝ} (hk_pos : 0 < k)
    (hk : ∀ j, 1 < 2 * k * (d₂ j / (α j : ℝ))) :
    Asymptotics.IsLittleO (𝓝 0)
      (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin a) => (laplacePow k ξ : ℂ))
      (fun ξ => P₁ (ξ.1 + canonicalNMH σ α ξ.2) + P₂ ξ.1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hzero : (fun ξ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0) =>
        (laplacePow k ξ : ℂ)) = 0 := by
      funext ξ; simp [laplacePow_apply, Subsingleton.elim ξ.1 0, Subsingleton.elim ξ.2 0,
        Real.zero_rpow hk_pos.ne']
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  · have hQ := isNondegenerateMultivariateHomogeneous_canonicalNMH σ.surjective hα
    let F₂ := diagCLM (fun j : Fin a => d₂ (σ.symm j) / (α (σ.symm j) : ℝ))
    have hHom₂ := isHomogeneousPair_canonicalNMH_perm σ hα d₂
    have hc : IsContracting (diagCLM d₁ - diagCLM d₂) := by
      rw [← diagCLM_sub]; exact isContracting_diagCLM fun j => sub_pos.mpr (hlt j)
    refine ((rTildeVeryNice_tfae hP₁ hP₂ hQ hE₁ hE₂ hHom₂ (commute_diagCLM d₁ d₂) hc isOpen_univ
      (Set.mem_univ 0) (Complex.continuous_ofReal.comp
        (continuous_laplacePow hk_pos.le)).continuousOn).out 1 3).mpr ?_
    have hd₂_pos := diagCLM_pos_of_isContracting (hP₂.isContracting_of_mem_expSet hE₂)
    have hne : (Finset.univ : Finset (Fin a)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero ha))
    let ω : ℝ := Finset.univ.inf' hne (fun j : Fin a => d₂ j / (α j : ℝ))
    have hω_le_div : ∀ j : Fin a, ω ≤ d₂ j / (α j : ℝ) := fun j =>
      Finset.inf'_le (fun j : Fin a => d₂ j / (α j : ℝ)) (Finset.mem_univ j)
    have hω_le_d₂ : ∀ j : Fin a, ω ≤ d₂ j := fun j => le_trans (hω_le_div j)
      (div_le_self (hd₂_pos j).le (by exact_mod_cast Nat.succ_le_of_lt (hα j)))
    have hpow_pos : 0 < 2 * k * ω - 1 := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin a => d₂ j / (α j : ℝ))
      exact sub_pos.mpr (by rw [show ω = d₂ j₀ / (α j₀ : ℝ) from hj₀]; exact hk j₀)
    rw [isSubhomogeneous_iff]; intro ε hε K hK
    have hB_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin a) =>
        ((‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) ^ 2 + ‖ξ.2‖ ^ 2) ^ k) :=
      (((continuous_norm.comp continuous_fst).add
        (continuous_norm.comp ((continuous_canonicalNMH σ α).comp continuous_snd))).pow 2 |>.add
        ((continuous_norm.comp continuous_snd).pow 2)).rpow_const fun _ => Or.inr hk_pos.le
    obtain ⟨M₀, hM₀⟩ := (hK.image hB_cont).bddAbove
    let M : ℝ := max M₀ 0 + 1; have hM_pos : 0 < M := by linarith [le_max_right M₀ 0]
    refine ⟨min 1 ((ε / M) ^ (2 * k * ω - 1)⁻¹),
      lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε hM_pos) _), fun t ht ξ hξ => ?_⟩
    have ht_le1 : t ≤ 1 := le_trans ht.2 (min_le_left _ _)
    have hnorm12 : ‖oneParamGroup (diagCLM d₁ - diagCLM d₂) t‖ ≤ 1 := by
      rw [← diagCLM_sub]
      simpa using opNorm_oneParamGroup_diagCLM_le (d := d₁ - d₂) (ω := 0)
        (fun j => sub_nonneg.mpr (hlt j).le) ht.1 ht_le1
    have hnormE2 := opNorm_oneParamGroup_diagCLM_le hω_le_d₂ ht.1 ht_le1
    have hnormF2 : ‖oneParamGroup F₂ t‖ ≤ t ^ ω :=
      opNorm_oneParamGroup_diagCLM_le (fun j => hω_le_div (σ.symm j)) ht.1 ht_le1
    have hfst : ‖oneParamGroup (diagCLM d₁) t ξ.1 - canonicalNMH σ α (oneParamGroup F₂ t ξ.2)‖ ≤
        t ^ ω * (‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) := by
      have hE1_eq : oneParamGroup (diagCLM d₁) t ξ.1 =
          oneParamGroup (diagCLM d₂) t (oneParamGroup (diagCLM d₁ - diagCLM d₂) t ξ.1) := by
        ext j
        rw [← diagCLM_sub, oneParamGroup_diagCLM _ ht.1, oneParamGroup_diagCLM _ ht.1,
          oneParamGroup_diagCLM _ ht.1, ← mul_assoc, ← Real.rpow_add ht.1, Pi.sub_apply,
          add_sub_cancel]
      have h12 : ‖oneParamGroup (diagCLM d₁ - diagCLM d₂) t ξ.1‖ ≤ ‖ξ.1‖ :=
        (ContinuousLinearMap.le_opNorm _ ξ.1).trans (by nlinarith [norm_nonneg ξ.1])
      rw [hE1_eq, ← (isHomogeneousPair_iff.mp hHom₂) t ht.1 ξ.2, ← map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hnormE2 (norm_sub_le _ _) (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)).trans
          (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht.1.le _))
    have hsnd : ‖oneParamGroup F₂ t ξ.2‖ ≤ t ^ ω * ‖ξ.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnormF2 (norm_nonneg _))
    have hsq_le :
        ‖oneParamGroup (diagCLM d₁) t ξ.1 - canonicalNMH σ α (oneParamGroup F₂ t ξ.2)‖ ^ 2 +
          ‖oneParamGroup F₂ t ξ.2‖ ^ 2 ≤
        t ^ (2 * ω) * ((‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) ^ 2 + ‖ξ.2‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hfst 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hsnd 2
      rw [mul_pow, show (t ^ ω) ^ 2 = t ^ (2 * ω) by
        rw [← Real.rpow_natCast (t ^ ω), ← Real.rpow_mul ht.1.le]; congr 1; ring] at h1 h2
      linarith
    have hL_le : laplacePow k (shearMap (canonicalNMH σ α)
        (oneParamGroup ((diagCLM d₁).prodMap F₂) t ξ)) ≤
        t ^ (2 * k * ω) * ((‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) ^ 2 + ‖ξ.2‖ ^ 2) ^ k := by
      rw [oneParamGroup_prodMap, shearMap_apply, laplacePow_apply]
      calc _ ≤ (t ^ (2 * ω) * ((‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) ^ 2 + ‖ξ.2‖ ^ 2)) ^ k :=
            Real.rpow_le_rpow (by positivity) hsq_le hk_pos.le
        _ = (t ^ (2 * ω)) ^ k * ((‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) ^ 2 + ‖ξ.2‖ ^ 2) ^ k :=
            Real.mul_rpow (Real.rpow_nonneg ht.1.le _) (by positivity)
        _ = t ^ (2 * k * ω) * ((‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) ^ 2 + ‖ξ.2‖ ^ 2) ^ k := by
            rw [← Real.rpow_mul ht.1.le]; congr 2; ring
    have hle_M : ((‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) ^ 2 + ‖ξ.2‖ ^ 2) ^ k ≤ M := by
      linarith [hM₀ ⟨ξ, hξ, rfl⟩, le_max_left M₀ 0]
    have ht_pow : t ^ (2 * k * ω - 1) ≤ ε / M := by
      have h1 := Real.rpow_le_rpow ht.1.le (le_trans ht.2 (min_le_right _ _)) hpow_pos.le
      rwa [← Real.rpow_mul (div_pos hε hM_pos).le, inv_mul_cancel₀ hpow_pos.ne',
        Real.rpow_one] at h1
    simp only [Function.comp_apply, Complex.norm_real]
    rw [Real.norm_of_nonneg (by rw [laplacePow_apply]; positivity)]
    calc _ ≤ t * t ^ (2 * k * ω - 1) * ((‖ξ.1‖ + ‖canonicalNMH σ α ξ.2‖) ^ 2 + ‖ξ.2‖ ^ 2) ^ k := by
          rwa [← show t ^ (2 * k * ω) = t * t ^ (2 * k * ω - 1) by
            rw [← Real.rpow_one_add' ht.1.le (by linarith)]; congr 1; ring]
      _ ≤ t * (ε / M) * M := mul_le_mul (mul_le_mul_of_nonneg_left ht_pow ht.1.le) hle_M
          (by positivity) (mul_nonneg ht.1.le (div_pos hε hM_pos).le)
      _ = ε * t := by field_simp [hM_pos.ne']

/-- Explicit expansion of `P₂(-Q(ζ))` in Corollary 4.10 for a semi-elliptic polynomial `P₂` and
canonical multivariate homogeneous map `Q = canonicalNMH σ α`. -/
theorem semiEllipticPoly_neg_canonicalNMH {a : ℕ}
    (σ : Equiv.Perm (Fin a)) (α m₂ : Fin a → ℕ)
    (S₂ : Finset (Fin a → ℕ)) (b₂ : (Fin a → ℕ) → ℝ)
    (ζ : EuclideanSpace ℝ (Fin a)) :
    semiEllipticPoly m₂ S₂ b₂ (-canonicalNMH σ α ζ) =
      ∑ β ∈ S₂,
        @ite ℝ (weightedDeg m₂ β = 1) (Classical.propDecidable _)
          (b₂ β * (-1 : ℝ) ^ (∑ j : Fin a, β j) *
            ∏ j : Fin a, (ζ (σ j)) ^ (α j * β j)) 0 := by
  rw [semiEllipticPoly_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · have hterm : ∀ j : Fin a,
        ((-canonicalNMH σ α ζ) j) ^ (β j) = (-1 : ℝ) ^ (β j) * (ζ (σ j)) ^ (α j * β j) :=
      fun j => by rw [PiLp.neg_apply, canonicalNMH_apply, neg_eq_neg_one_mul, mul_pow, pow_mul]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  · rfl

/-- Corollary 4.10 (`cor:LaplaceCompareSemiElliptic`): large-time on-diagonal asymptotics and
exact limit for `P + L_k` where `P₁, P₂` are positive-definite semi-elliptic polynomials with
`m₁ j < m₂ j` and `k > max_j (α j * m₂ j) / 2`. -/
theorem cor410_laplaceCompareSemiElliptic {a : ℕ}
    (σ : Equiv.Perm (Fin a)) {α : Fin a → ℕ} (hα : ∀ j, 0 < α j)
    {m₁ m₂ : Fin a → ℕ} (hm₁_pos : ∀ j, 0 < m₁ j) (hm₁₂ : ∀ j, m₁ j < m₂ j)
    {S₁ S₂ : Finset (Fin a → ℕ)} {b₁ b₂ : (Fin a → ℕ) → ℝ}
    (hPd₁ : IsPositiveDefinite (semiEllipticPoly m₁ S₁ b₁))
    (hPd₂ : IsPositiveDefinite (semiEllipticPoly m₂ S₂ b₂))
    {k : ℕ} (hk_pos : 0 < k) (hk : ∀ j, ((α j * m₂ j : ℕ) : ℝ) / 2 < (k : ℝ)) :
    let P₁ := semiEllipticPoly m₁ S₁ b₁
    let P₂ := semiEllipticPoly m₂ S₂ b₂
    let Q := canonicalNMH σ α
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin a) → ℝ :=
      fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    let P_inf : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin a) → ℝ :=
      fun p => P₁ p.1 + P₂ (-Q p.2)
    let μ_inf : ℝ := ∑ j : Fin a, ((m₁ j : ℝ)⁻¹ + ((α j : ℝ) * (m₂ j : ℝ))⁻¹)
    AsympEquivOn (onDiag (fun ξ => P ξ + laplacePow (k : ℝ) ξ))
      (fun t => t ^ (-μ_inf)) (Set.Ici 1) ∧
    Tendsto (fun t => t ^ μ_inf * onDiag (fun ξ => P ξ + laplacePow (k : ℝ) ξ) t)
      atTop (𝓝 (onDiag P_inf 1)) := by
  dsimp only; have hm₂_pos : ∀ j, 0 < m₂ j := fun j => lt_trans (hm₁_pos j) (hm₁₂ j)
  let d₁ : Fin a → ℝ := fun j => (m₁ j : ℝ)⁻¹; let d₂ : Fin a → ℝ := fun j => (m₂ j : ℝ)⁻¹
  have hP₁ := isPositiveHomogeneous_semiEllipticPoly hm₁_pos hPd₁
  have hP₂ := isPositiveHomogeneous_semiEllipticPoly hm₂_pos hPd₂
  have hE₁ := diagCLM_mem_expSet_semiEllipticPoly m₁ S₁ b₁
  have hE₂ := diagCLM_mem_expSet_semiEllipticPoly m₂ S₂ b₂
  have hQ := isNondegenerateMultivariateHomogeneous_canonicalNMH σ.surjective hα
  have hHom₁ := isHomogeneousPair_canonicalNMH_perm σ hα d₁
  have hHom₂ := isHomogeneousPair_canonicalNMH_perm σ hα d₂
  have hlt : ∀ j, d₂ j < d₁ j := fun j =>
    inv_strictAnti₀ (Nat.cast_pos.mpr (hm₁_pos j)) (Nat.cast_lt.mpr (hm₁₂ j))
  have hc : IsContracting (diagCLM d₁ - diagCLM d₂) := by
    rw [← diagCLM_sub]; exact isContracting_diagCLM fun j => sub_pos.mpr (hlt j)
  have hk_real : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk' : ∀ j, 1 < 2 * (k : ℝ) * (d₂ j / (α j : ℝ)) := fun j => by
    have h1 := hk j; push_cast at h1
    have hprod_pos : (0 : ℝ) < (α j : ℝ) * (m₂ j : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (hα j)) (Nat.cast_pos.mpr (hm₂_pos j))
    dsimp only [d₂]; rw [div_eq_mul_inv, ← mul_inv, mul_comm (m₂ j : ℝ) (α j : ℝ),
      show 2 * (k : ℝ) * ((α j : ℝ) * (m₂ j : ℝ))⁻¹ =
        (2 * (k : ℝ)) / ((α j : ℝ) * (m₂ j : ℝ)) by ring, one_lt_div hprod_pos]; linarith
  have hlo := prop49_canonicalPerturbation σ hα hP₁ hP₂ hE₁ hE₂ hlt hk_real hk'
  have hμ : homOrder (semiEllipticPoly m₁ S₁ b₁) +
      homOrder (semiEllipticPoly m₂ S₂ b₂ ∘ (-canonicalNMH σ α)) =
      ∑ j : Fin a, ((m₁ j : ℝ)⁻¹ + ((α j : ℝ) * (m₂ j : ℝ))⁻¹) := by
    have hneg : semiEllipticPoly m₂ S₂ b₂ ∘ (-canonicalNMH σ α) =
        semiEllipticPoly m₂ S₂ b₂ ∘ fun ζ => -canonicalNMH σ α ζ := rfl
    rw [homOrder_eq_trace hP₁ hE₁, hneg, (comp_neg_nmh hP₂ hQ hE₂ hHom₂).2.2, trace_diagCLM,
      trace_diagCLM, Equiv.sum_comp σ.symm (fun j : Fin a => d₂ j / (α j : ℝ)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      dsimp only [d₁, d₂]; rw [div_eq_mul_inv, ← mul_inv, mul_comm (m₂ j : ℝ) (α j : ℝ)]
  have hnn : ∀ ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin a),
      0 ≤ laplacePow (k : ℝ) ξ := fun _ => by rw [laplacePow_apply]; positivity
  have h1 := thm_perturbation_onDiagonal_real hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ (commute_diagCLM d₁ d₂)
    hc.isNonExpanding (continuous_laplacePow hk_real.le) hlo hnn
  have h2 := thm_perturbation_trueAsymptotic_real hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂
    (commute_diagCLM d₁ d₂) hc (continuous_laplacePow hk_real.le) hlo hnn
  dsimp only at h1 h2; rw [hμ] at h1 h2; exact ⟨h1, h2⟩

/-- Motivating-example recapture of Corollary 4.10: for every integer `k > 4` (in particular
`k = 5`), `motivatingP + laplacePow k` satisfies the large-time asymptotics `≍ t^{-5/8}` and
exact limit `Γ(9/8) / (2 π^{3/2})`. -/
theorem cor410_motivatingP {k : ℕ} (hk : 4 < k) :
    AsympEquivOn (onDiag (fun ξ => motivatingP ξ + laplacePow (k : ℝ) ξ))
      (fun t => t ^ (-(5 / 8 : ℝ))) (Set.Ici 1) ∧
    Tendsto (fun t => t ^ (5 / 8 : ℝ) * onDiag (fun ξ => motivatingP ξ + laplacePow (k : ℝ) ξ) t)
      atTop (𝓝 (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)))) := by
  have hk_real : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : Asymptotics.IsLittleO (𝓝 0) (fun ξ => (laplacePow (k : ℝ) ξ : ℂ)) motivatingP := by
    have h := prop49_canonicalPerturbation (Equiv.refl (Fin 1)) (α := fun _ => 2)
      (fun _ => by norm_num) mot_hP1.1 mot_hP2.1 mot_hP1.2 mot_hP2.2
      (fun _ => by norm_num) hk_real (fun _ => by
        have hk' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        norm_num; linarith)
    have hQeq : canonicalNMH (Equiv.refl (Fin 1)) (fun _ => 2) = motQ := by
      funext ζ; ext i; fin_cases i; simp [motQ, canonicalNMH_apply]
    rwa [hQeq, motP_eq] at h
  exact mot_perturbation_real (continuous_laplacePow hk_real.le) hlo
    (fun _ => by rw [laplacePow_apply]; positivity)

end CanonicalPerturbation

/-! ### 6. Section 6 Proposition 6.1 Combined Theorem -/

section Prop61

/-- The dual motivating symbol `P̃(η, ζ) = η² + (η - ζ²)⁴` on `ℝ¹ × ℝ¹`. -/
def motivatingP_tilde (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (ξ.1 0) ^ 2 + (ξ.1 0 - (ξ.2 0) ^ 2) ^ 4

theorem motivatingP_tilde_def :
    motivatingP_tilde = fun ξ => (ξ.1 0) ^ 2 + (ξ.1 0 - (ξ.2 0) ^ 2) ^ 4 := by rfl

@[simp]
theorem motivatingP_tilde_apply (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    motivatingP_tilde ξ = (ξ.1 0) ^ 2 + (ξ.1 0 - (ξ.2 0) ^ 2) ^ 4 := by rfl

/-- `motivatingP_tilde` equals `motivatingP ∘ shearMap (canonicalNMH id (fun _ => 2))`. -/
theorem motivatingP_tilde_eq_comp_shearMap :
    motivatingP_tilde =
      motivatingP ∘ shearMap (canonicalNMH (id : Fin 1 → Fin 1) (fun _ => 2)) := by
  funext ⟨η, ζ⟩
  simp [motivatingP_tilde_apply, motivatingP_apply, shearMap_apply, canonicalNMH_apply]

/-- `motivatingP_tilde` agrees pointwise with `widetildeP` from `NonHypoelliptic.lean`. -/
theorem motivatingP_tilde_eq_widetildeP (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    motivatingP_tilde ξ = widetildeP (ξ.1 0, ξ.2 0) := by
  simp [motivatingP_tilde_apply, widetildeP_apply]

/-- Shear-invariance identity `onDiag motivatingP_tilde t = onDiag motivatingP t` for all `t`. -/
theorem onDiag_motivatingP_tilde (t : ℝ) : onDiag motivatingP_tilde t = onDiag motivatingP t := by
  rw [motivatingP_tilde_eq_comp_shearMap]
  exact onDiag_comp_shearMap motivatingP (continuous_canonicalNMH id (fun _ => 2)) t

/-- Section 6, Proposition 6.1: the dual operator `Λ̃` with symbol `P̃(η, ζ) = η² + (η - ζ²)⁴`
is not hypoelliptic, yet its heat kernel satisfies the exact small-time and large-time
on-diagonal asymptotics of `motivatingP` via `onDiag motivatingP_tilde = onDiag motivatingP`. -/
theorem prop61_widetildeLambda :
    ¬ Distribution.IsHypoellipticOp widetildeLambda ∧
    (∀ t > 0, onDiag motivatingP_tilde t = onDiag motivatingP t) ∧
    AsympEquivOn (onDiag motivatingP_tilde) (fun t => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) ∧
    AsympEquivOn (onDiag motivatingP_tilde) (fun t => t ^ (-(5 / 8 : ℝ))) (Set.Ici 1) ∧
    Tendsto (fun t => t ^ (1 / 2 : ℝ) * onDiag motivatingP_tilde t) (𝓝[>] 0)
      (𝓝 (Real.Gamma (5 / 4) ^ 2 / Real.pi ^ 2)) ∧
    Tendsto (fun t => t ^ (5 / 8 : ℝ) * onDiag motivatingP_tilde t) atTop
      (𝓝 (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)))) := by
  have heq : onDiag motivatingP_tilde = onDiag motivatingP := funext onDiag_motivatingP_tilde
  exact ⟨not_isHypoellipticOp_widetildeLambda, fun t _ => onDiag_motivatingP_tilde t,
    heq ▸ motivatingP_onDiagonal.1, heq ▸ motivatingP_onDiagonal.2,
    heq ▸ motivatingP_trueAsymptotic_zero, heq ▸ motivatingP_trueAsymptotic_atTop⟩

end Prop61

end

end Papers.arxiv_2206_05865
