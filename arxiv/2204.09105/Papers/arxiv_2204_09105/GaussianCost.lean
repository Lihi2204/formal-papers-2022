module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v2), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure

/-!
# Closed-Form Entropic Cost for Isotropic Gaussians (**Section 6**)

Formalization of the exact closed-form quadratic entropic transportation cost between the
isotropic Gaussian probability measures $P = \mathcal{N}(0, \frac{1}{2} I_d)$ and
$Q = \mathcal{N}((1, \dots, 1)^\top, \frac{1}{2} I_d)$ (`sinkhornFINAL.tex:1108–1113`) of
`arXiv:2204.09105v2`.

## Main declarations

- `Papers.arxiv_2204_09105.isotropicHalfGaussian`: isotropic Gaussian probability measure
  $\mathcal{N}((m, \dots, m)^\top, \frac{1}{2} I_d)$ on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2204_09105.instIsProbabilityMeasureIsotropicHalfGaussian`: probability-measure
  instance on `isotropicHalfGaussian d m`.
- `Papers.arxiv_2204_09105.entropicCost_isotropicHalfGaussian`: exact closed-form identity for
  `entropicCost ε (isotropicHalfGaussian d 0) (isotropicHalfGaussian d 1)`.

## Source correspondence

- Isotropic Gaussian benchmark (`sinkhornFINAL.tex:1108–1113`): `isotropicHalfGaussian`,
  `entropicCost_isotropicHalfGaussian`.

## Formalization Notes

- On `sinkhornFINAL.tex:1112`, the displayed formula
  $2 d - \frac{\varepsilon}{2}(d\sqrt{1 + 4/\varepsilon^2} - d\log(1 + \sqrt{1 + 4/\varepsilon^2}) +
  d\log 2 - d)$ equals $2 S_{\varepsilon/2}(P, Q)$ (corresponding to the unhalved quadratic cost
  $\|x - y\|^2$); under this paper's cost $\frac{1}{2}\|x - y\|^2$ (`\eqref{kanto_entrop}`), the
  exact value is $d - \frac{\varepsilon}{2}(d\sqrt{1 + 1/\varepsilon^2} -
  d\log(1 + \sqrt{1 + 1/\varepsilon^2}) + d\log 2 - d)$ (see `entropicCost_isotropicHalfGaussian`
  and `Papers.arxiv_2204_09105.gaussian_closed_form_cost_discrepancy` in `Counterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-- Isotropic Gaussian probability measure $\mathcal{N}((m, \dots, m)^\top, \frac{1}{2} I_d)$ on
`EuclideanSpace ℝ (Fin d)` (`sinkhornFINAL.tex:1108–1110`). -/
@[expose] def isotropicHalfGaussian (d : ℕ) (m : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal m ⟨1 / 2, by norm_num⟩).map
    (EuclideanSpace.equiv (Fin d) ℝ).symm

theorem isotropicHalfGaussian_def (d : ℕ) (m : ℝ) :
    isotropicHalfGaussian d m =
      (Measure.pi fun _ : Fin d ↦ gaussianReal m ⟨1 / 2, by norm_num⟩).map
        (EuclideanSpace.equiv (Fin d) ℝ).symm := rfl

/-- `isotropicHalfGaussian d m` is a probability measure. -/
instance instIsProbabilityMeasureIsotropicHalfGaussian (d : ℕ) (m : ℝ) :
    IsProbabilityMeasure (isotropicHalfGaussian d m) := by
  rw [isotropicHalfGaussian_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.aemeasurable).2
    (@Measure.pi.instIsProbabilityMeasure (Fin d) (fun _ ↦ ℝ) inferInstance
      (fun _ ↦ inferInstance) (fun _ ↦ gaussianReal m ⟨1 / 2, by norm_num⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal _ _))

private lemma integrable_and_integral_prod_pi_fin :
    ∀ (d : ℕ) {ν : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
      {ψ : Fin d → ℝ → ℝ},
      (∀ i, Measurable (ψ i)) → (∀ i, Integrable (ψ i) (ν i)) →
      Integrable (fun w : Fin d → ℝ ↦ ∏ i : Fin d, ψ i (w i)) (Measure.pi ν) ∧
      (∫ w, (∏ i : Fin d, ψ i (w i)) ∂Measure.pi ν) = ∏ i : Fin d, ∫ t, ψ i t ∂ν i
  | 0, ν, _, ψ, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact ⟨integrable_const 1, by rw [integral_const, probReal_univ, one_smul]⟩
  | d + 1, ν, _, ψ, hψ_m, hψ_i => by
      obtain ⟨hi_tail, hval_tail⟩ := integrable_and_integral_prod_pi_fin d
        (ν := fun j : Fin d ↦ ν j.succ) (ψ := fun j : Fin d ↦ ψ j.succ)
        (fun j ↦ hψ_m j.succ) (fun j ↦ hψ_i j.succ)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove ν 0
      let G : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ ψ 0 p.1 * ∏ j : Fin d, ψ j.succ (p.2 j)
      have hG_i : Integrable G ((ν 0).prod (Measure.pi fun j : Fin d ↦ ν j.succ)) := by
        simpa only [G, smul_eq_mul] using (hψ_i 0).smul_prod hi_tail
      have hcomp : (fun w : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), ψ i (w i)) = G ∘ e :=
        funext fun w ↦ by
          dsimp only [G, e, Function.comp_apply]
          rw [Fin.prod_univ_succ]
          rfl
      have hfn : (fun w : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), ψ i (w i)) = fun w ↦ G (e w) :=
        funext fun w ↦ congr_fun hcomp w
      refine ⟨?_, ?_⟩
      · rw [hcomp]
        exact (hmp.integrable_comp_emb e.measurableEmbedding).2 hG_i
      · rw [hfn, hmp.integral_comp e.measurableEmbedding,
          integral_prod_mul (ψ 0) (fun u : Fin d → ℝ ↦ ∏ j : Fin d, ψ j.succ (u j))]
        simp only [Fin.succAbove_zero]
        rw [hval_tail, Fin.prod_univ_succ]

/-- Exact closed-form entropic transportation cost between $P = \mathcal{N}(0, \frac{1}{2} I_d)$
and $Q = \mathcal{N}((1, \dots, 1)^\top, \frac{1}{2} I_d)$ (`sinkhornFINAL.tex:1108–1112`):
for every $\varepsilon > 0$,
$$S_\varepsilon(P, Q) = d - \frac{\varepsilon}{2}\left(d\sqrt{1 + \frac{1}{\varepsilon^2}} -
  d\log\left(1 + \sqrt{1 + \frac{1}{\varepsilon^2}}\right) + d\log 2 - d\right).$$ -/
theorem entropicCost_isotropicHalfGaussian (d : ℕ) {ε : ℝ≥0} (hε : ε ≠ 0) :
    entropicCost ε (isotropicHalfGaussian d 0) (isotropicHalfGaussian d 1) =
      (d : ℝ) - ((ε : ℝ) / 2) *
        ((d : ℝ) * Real.sqrt (1 + 1 / (ε : ℝ) ^ 2) -
          (d : ℝ) * Real.log (1 + Real.sqrt (1 + 1 / (ε : ℝ) ^ 2)) +
          (d : ℝ) * Real.log 2 - (d : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  let v_half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hv_ne : v_half ≠ 0 := by
    intro h
    have hc : (v_half : ℝ) = (0 : ℝ) := by
      rw [h]
      rfl
    change (1 / 2 : ℝ) = 0 at hc
    norm_num at hc
  let P₁ : Measure ℝ := gaussianReal 0 v_half
  let Q₁ : Measure ℝ := gaussianReal 1 v_half
  let r : ℝ := Real.sqrt ((ε : ℝ) ^ 2 + 1)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r ^ 2 = (ε : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  let a : ℝ := (1 + (ε : ℝ) - r) / 2
  let γ : ℝ := (r + (ε : ℝ)) / (2 * (ε : ℝ))
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  let c₀ : ℝ := (1 + (ε : ℝ) * Real.log γ) / 4
  let u₁ : ℝ → ℝ := fun x ↦ a * x ^ 2 - x + c₀
  let v₁ : ℝ → ℝ := fun y ↦ a * (y - 1) ^ 2 + (y - 1) + c₀
  have hu₁_m : Measurable u₁ := by
    dsimp only [u₁]
    fun_prop
  have hv₁_m : Measurable v₁ := by
    dsimp only [v₁]
    fun_prop
  -- 1D Gaussian completion of the square for the row Schrödinger equation
  let v_γ : ℝ≥0 := ⟨1 / (2 * γ), by positivity⟩
  have hvγ_ne : v_γ ≠ 0 := by
    intro h
    have hc : (v_γ : ℝ) = (0 : ℝ) := by
      rw [h]
      rfl
    have hp : (0 : ℝ) < 1 / (2 * γ) := by positivity
    change 1 / (2 * γ) = 0 at hc
    linarith
  have h1D_row : ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ Real.exp ((u₁ x + v₁ y - (x - y) ^ 2 / 2) / (ε : ℝ))) Q₁ ∧
      (∫ y : ℝ, Real.exp ((u₁ x + v₁ y - (x - y) ^ 2 / 2) / (ε : ℝ)) ∂Q₁) = 1 := fun x ↦ by
    let m_x : ℝ := 1 + x / (2 * (ε : ℝ) * γ)
    have hpt_pdf : ∀ y : ℝ, gaussianPDFReal 1 v_half y *
        Real.exp ((u₁ x + v₁ y - (x - y) ^ 2 / 2) / (ε : ℝ)) =
        gaussianPDFReal m_x v_γ y := fun y ↦ by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      dsimp only
      have hv_coe : (v_half : ℝ) = 1 / 2 := rfl
      have hvγ_coe : (v_γ : ℝ) = 1 / (2 * γ) := rfl
      rw [hv_coe, hvγ_coe]
      have hscale : (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ =
          (Real.sqrt (2 * Real.pi * (1 / (2 * γ))))⁻¹ * Real.exp (-(Real.log γ / 2)) := by
        have h1 : 2 * Real.pi * (1 / 2) = Real.pi := by ring
        have h2 : 2 * Real.pi * (1 / (2 * γ)) = Real.pi / γ := by field_simp [hγ_pos.ne']
        have hexp_γ : Real.exp (-(Real.log γ / 2)) = (Real.sqrt γ)⁻¹ := by
          rw [Real.exp_neg, show Real.log γ / 2 = Real.log (Real.sqrt γ) from
            (Real.log_sqrt hγ_pos.le).symm, Real.exp_log (Real.sqrt_pos.2 hγ_pos)]
        rw [h1, h2, hexp_γ, Real.sqrt_div Real.pi_pos.le, inv_div]
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
        have hrt_γ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.2 hγ_pos).ne'
        field_simp [hpi_ne, hrt_γ]
      rw [hscale, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      have hγ_a : 1 + (1 - 2 * a) / (2 * (ε : ℝ)) = γ := by
        dsimp only [a, γ]
        field_simp [hε_pos.ne']
        ring
      have hγ_inv : 1 / (4 * (ε : ℝ) ^ 2 * γ) = (r - (ε : ℝ)) / (2 * (ε : ℝ)) := by
        dsimp only [γ]
        have hne_rε : r + (ε : ℝ) ≠ 0 := by positivity
        field_simp [hε_pos.ne', hne_rε]
        nlinarith [hr_sq]
      dsimp only [u₁, v₁, c₀, m_x]
      have hexp_alg :
          -(Real.log γ / 2) + (-(y - 1) ^ 2 / (2 * (1 / 2)) +
            ((a * x ^ 2 - x + (1 + (ε : ℝ) * Real.log γ) / 4) +
              (a * (y - 1) ^ 2 + (y - 1) + (1 + (ε : ℝ) * Real.log γ) / 4) -
              (x - y) ^ 2 / 2) / (ε : ℝ)) =
          -(y - (1 + x / (2 * (ε : ℝ) * γ))) ^ 2 / (2 * (1 / (2 * γ))) +
            ((a / (ε : ℝ) - 1 / (2 * (ε : ℝ)) + 1 / (4 * (ε : ℝ) ^ 2 * γ)) * x ^ 2 +
              (γ - (1 + (1 - 2 * a) / (2 * (ε : ℝ)))) * (y - 1) ^ 2) := by
        field_simp [hε_pos.ne', hγ_pos.ne']
        ring
      have hzero_x : a / (ε : ℝ) - 1 / (2 * (ε : ℝ)) + 1 / (4 * (ε : ℝ) ^ 2 * γ) = 0 := by
        rw [hγ_inv]
        dsimp only [a]
        field_simp [hε_pos.ne']
        ring
      rw [hexp_alg, hzero_x, zero_mul, zero_add, hγ_a, sub_self, zero_mul, add_zero]
    have hint_leb : Integrable (fun y : ℝ ↦ gaussianPDFReal 1 v_half y *
        Real.exp ((u₁ x + v₁ y - (x - y) ^ 2 / 2) / (ε : ℝ))) volume := by
      simp_rw [hpt_pdf]
      exact integrable_gaussianPDFReal m_x v_γ
    have hint_Q₁ : Integrable (fun y : ℝ ↦
        Real.exp ((u₁ x + v₁ y - (x - y) ^ 2 / 2) / (ε : ℝ))) Q₁ := by
      dsimp only [Q₁]
      rw [gaussianReal_of_var_ne_zero 1 hv_ne,
        integrable_withDensity_iff (measurable_gaussianPDF 1 v_half)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
      refine hint_leb.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [toReal_gaussianPDF, mul_comm]
    refine ⟨hint_Q₁, ?_⟩
    dsimp only [Q₁]
    rw [integral_gaussianReal_eq_integral_smul hv_ne]
    simp_rw [smul_eq_mul, hpt_pdf]
    exact integral_gaussianPDFReal_eq_one m_x hvγ_ne
  -- Deduce 1D column equation by reflection `z ↦ 1 - z` sending `P₁` to `Q₁`
  have hmap_sub : P₁.map (fun z : ℝ ↦ 1 - z) = Q₁ := by
    dsimp only [P₁, Q₁]
    simpa only [sub_zero] using (gaussianReal_map_const_sub (μ := 0) (v := v_half) 1)
  have h1D_col : ∀ y : ℝ,
      Integrable (fun x : ℝ ↦ Real.exp ((u₁ x + v₁ y - (x - y) ^ 2 / 2) / (ε : ℝ))) P₁ ∧
      (∫ x : ℝ, Real.exp ((u₁ x + v₁ y - (x - y) ^ 2 / 2) / (ε : ℝ)) ∂P₁) = 1 := fun y ↦ by
    obtain ⟨hi_r, hv_r⟩ := h1D_row (1 - y)
    rw [← hmap_sub] at hi_r hv_r
    have hm_sub : Measurable (fun z : ℝ ↦ 1 - z) := continuous_const.sub continuous_id |>.measurable
    have hm_exp : Measurable (fun z : ℝ ↦
        Real.exp ((u₁ (1 - y) + v₁ z - (1 - y - z) ^ 2 / 2) / (ε : ℝ))) := by
      dsimp only [u₁, v₁]
      fun_prop
    rw [integrable_map_measure hm_exp.aestronglyMeasurable hm_sub.aemeasurable] at hi_r
    rw [integral_map hm_sub.aemeasurable hm_exp.aestronglyMeasurable] at hv_r
    have hfn_eq : (fun x : ℝ ↦
        Real.exp ((u₁ (1 - y) + v₁ (1 - x) - (1 - y - (1 - x)) ^ 2 / 2) / (ε : ℝ))) =
        fun x : ℝ ↦ Real.exp ((u₁ x + v₁ y - (x - y) ^ 2 / 2) / (ε : ℝ)) := by
      ext x
      dsimp only [u₁, v₁]
      congr 1
      ring
    exact ⟨hi_r.congr (ae_of_all _ fun x ↦ congr_fun hfn_eq x), by rwa [hfn_eq] at hv_r⟩
  -- 1D expectations `∫ u₁ dP₁ = a / 2 + c₀` and `∫ v₁ dQ₁ = a / 2 + c₀`
  have h1D_u_int : Integrable u₁ P₁ ∧ (∫ x, u₁ x ∂P₁) = a / 2 + c₀ := by
    have hlp2 : MemLp (id : ℝ → ℝ) 2 P₁ := memLp_id_gaussianReal 2
    have hx2_i : Integrable (fun x : ℝ ↦ x ^ 2) P₁ :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).1 hlp2
    have hx1_i : Integrable (fun x : ℝ ↦ x) P₁ := hlp2.integrable one_le_two
    have hu_i : Integrable u₁ P₁ := ((hx2_i.const_mul a).sub hx1_i).add (integrable_const c₀)
    have hmean0 : ∫ x, x ∂P₁ = 0 := integral_id_gaussianReal
    have hx2_val : ∫ x, x ^ 2 ∂P₁ = 1 / 2 := by
      have hv : Var[id; P₁] = v_half := variance_fun_id_gaussianReal (μ := 0) (v := v_half)
      have hsub : Var[id; P₁] = (∫ x, x ^ 2 ∂P₁) - (∫ x, x ∂P₁) ^ 2 := by
        simpa only [Pi.pow_apply, id_eq] using variance_eq_sub hlp2
      rw [hsub, hmean0] at hv
      have hv_c : (v_half : ℝ) = 1 / 2 := rfl
      linarith
    refine ⟨hu_i, ?_⟩
    dsimp only [u₁]
    have hsub_ax : Integrable (fun x : ℝ ↦ a * x ^ 2 - x) P₁ := (hx2_i.const_mul a).sub hx1_i
    rw [integral_add hsub_ax (integrable_const c₀), integral_sub (hx2_i.const_mul a) hx1_i,
      integral_const_mul, hx2_val, hmean0, integral_const, probReal_univ, one_smul]
    ring
  have h1D_v_int : Integrable v₁ Q₁ ∧ (∫ y, v₁ y ∂Q₁) = a / 2 + c₀ := by
    have hm_sub : Measurable (fun z : ℝ ↦ 1 - z) := continuous_const.sub continuous_id |>.measurable
    have hcomp : v₁ ∘ (fun z : ℝ ↦ 1 - z) = u₁ := by
      ext z
      dsimp only [Function.comp_apply, u₁, v₁]
      ring
    have hi : Integrable v₁ Q₁ := by
      rw [← hmap_sub, integrable_map_measure hv₁_m.aestronglyMeasurable hm_sub.aemeasurable, hcomp]
      exact h1D_u_int.1
    refine ⟨hi, ?_⟩
    rw [← hmap_sub, integral_map hm_sub.aemeasurable hv₁_m.aestronglyMeasurable]
    have hfn : (fun x : ℝ ↦ v₁ (1 - x)) = u₁ := funext fun x ↦ congr_fun hcomp x
    rw [hfn, h1D_u_int.2]
  -- Tensorize to `E = EuclideanSpace ℝ (Fin d)`
  let e_E := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv
  let P_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ P₁
  let Q_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ Q₁
  have hP_eq : isotropicHalfGaussian d 0 = P_pi.map e_E.symm := rfl
  have hQ_eq : isotropicHalfGaussian d 1 = Q_pi.map e_E.symm := rfl
  let u_d : E → ℝ := fun x ↦ ∑ i : Fin d, u₁ (x i)
  let v_d : E → ℝ := fun y ↦ ∑ i : Fin d, v₁ (y i)
  have hproj_m : ∀ i : Fin d, Measurable (fun x : E ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i : E →L[ℝ] ℝ).measurable
  have hu_d_m : Measurable u_d :=
    Finset.univ.measurable_fun_sum fun i _ ↦ hu₁_m.comp (hproj_m i)
  have hv_d_m : Measurable v_d :=
    Finset.univ.measurable_fun_sum fun i _ ↦ hv₁_m.comp (hproj_m i)
  have hsymm_i : ∀ (w : Fin d → ℝ) (i : Fin d), (e_E.symm w) i = w i := fun _ _ ↦ rfl
  have hu_d_int : Integrable u_d (isotropicHalfGaussian d 0) ∧
      (∫ x, u_d x ∂isotropicHalfGaussian d 0) = (d : ℝ) * (a / 2 + c₀) := by
    rw [hP_eq, integrable_map_measure hu_d_m.aestronglyMeasurable e_E.symm.measurable.aemeasurable,
      integral_map e_E.symm.measurable.aemeasurable hu_d_m.aestronglyMeasurable]
    have hterm : ∀ i : Fin d, Integrable (fun w : Fin d → ℝ ↦ u₁ (w i)) P_pi ∧
        (∫ w : Fin d → ℝ, u₁ (w i) ∂P_pi) = a / 2 + c₀ := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ P₁) i
      have hi : Integrable u₁ (P_pi.map (Function.eval i)) := by
        rw [hmp.map_eq]
        exact h1D_u_int.1
      refine ⟨(integrable_map_measure hu₁_m.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).1 hi, ?_⟩
      rw [← h1D_u_int.2, ← hmp.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable hu₁_m.aestronglyMeasurable]
    have hcomp : u_d ∘ e_E.symm = fun w : Fin d → ℝ ↦ ∑ i : Fin d, u₁ (w i) :=
      funext fun w ↦ by simp only [u_d, Function.comp_apply, hsymm_i]
    refine ⟨by
      rw [hcomp]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hterm i).1, ?_⟩
    have hfn : (fun w : Fin d → ℝ ↦ u_d (e_E.symm w)) =
        fun w : Fin d → ℝ ↦ ∑ i : Fin d, u₁ (w i) := funext fun w ↦ congr_fun hcomp w
    rw [hfn, integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1]
    simp_rw [(hterm _).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv_d_int : Integrable v_d (isotropicHalfGaussian d 1) ∧
      (∫ y, v_d y ∂isotropicHalfGaussian d 1) = (d : ℝ) * (a / 2 + c₀) := by
    rw [hQ_eq, integrable_map_measure hv_d_m.aestronglyMeasurable e_E.symm.measurable.aemeasurable,
      integral_map e_E.symm.measurable.aemeasurable hv_d_m.aestronglyMeasurable]
    have hterm : ∀ i : Fin d, Integrable (fun w : Fin d → ℝ ↦ v₁ (w i)) Q_pi ∧
        (∫ w : Fin d → ℝ, v₁ (w i) ∂Q_pi) = a / 2 + c₀ := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ Q₁) i
      have hi : Integrable v₁ (Q_pi.map (Function.eval i)) := by
        rw [hmp.map_eq]
        exact h1D_v_int.1
      refine ⟨(integrable_map_measure hv₁_m.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).1 hi, ?_⟩
      rw [← h1D_v_int.2, ← hmp.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable hv₁_m.aestronglyMeasurable]
    have hcomp : v_d ∘ e_E.symm = fun w : Fin d → ℝ ↦ ∑ i : Fin d, v₁ (w i) :=
      funext fun w ↦ by simp only [v_d, Function.comp_apply, hsymm_i]
    refine ⟨by
      rw [hcomp]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hterm i).1, ?_⟩
    have hfn : (fun w : Fin d → ℝ ↦ v_d (e_E.symm w)) =
        fun w : Fin d → ℝ ↦ ∑ i : Fin d, v₁ (w i) := funext fun w ↦ congr_fun hcomp w
    rw [hfn, integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1]
    simp_rw [(hterm _).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hker_prod : ∀ x y : E,
      Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ)) =
        ∏ i : Fin d, Real.exp ((u₁ (x i) + v₁ (y i) - (x i - y i) ^ 2 / 2) / (ε : ℝ)) :=
    fun x y ↦ by
      rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq (x - y)]
      congr 1
      dsimp only [u_d, v_d]
      have hsub_sq : (∑ i : Fin d, ((x - y) i) ^ 2) / 2 =
          ∑ i : Fin d, (x i - y i) ^ 2 / 2 := by
        rw [Finset.sum_div]
        rfl
      rw [hsub_sq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  have hrow_d : ∀ x : E,
      Integrable (fun y : E ↦ Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ)))
        (isotropicHalfGaussian d 1) ∧
      (∫ y : E, Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ))
        ∂isotropicHalfGaussian d 1) = 1 := fun x ↦ by
    let φ : E → ℝ := fun y ↦ Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ))
    have hφ_m : Measurable φ :=
      Real.measurable_exp.comp (((measurable_const.add hv_d_m).sub
        ((((continuous_const.sub continuous_id).norm.pow 2).measurable).div_const 2)).div_const _)
    rw [show (fun y : E ↦ Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ))) = φ from rfl,
      hQ_eq, integrable_map_measure hφ_m.aestronglyMeasurable e_E.symm.measurable.aemeasurable,
      integral_map e_E.symm.measurable.aemeasurable hφ_m.aestronglyMeasurable]
    have hcomp : φ ∘ e_E.symm = fun w : Fin d → ℝ ↦
        ∏ i : Fin d, Real.exp ((u₁ (x i) + v₁ (w i) - (x i - w i) ^ 2 / 2) / (ε : ℝ)) :=
      funext fun w ↦ by
        dsimp only [φ, Function.comp_apply]
        exact hker_prod x (e_E.symm w)
    obtain ⟨hi_pi, hv_pi⟩ := integrable_and_integral_prod_pi_fin d
      (ν := fun _ : Fin d ↦ Q₁)
      (ψ := fun i t ↦ Real.exp ((u₁ (x i) + v₁ t - (x i - t) ^ 2 / 2) / (ε : ℝ)))
      (fun i ↦ by
        dsimp only [u₁, v₁]
        fun_prop)
      (fun i ↦ (h1D_row (x i)).1)
    refine ⟨by rwa [hcomp], ?_⟩
    have hfn : (fun w : Fin d → ℝ ↦ φ (e_E.symm w)) = _ := funext fun w ↦ congr_fun hcomp w
    rw [hfn, hv_pi]
    simp_rw [(h1D_row _).2]
    exact Finset.prod_const_one
  have hcol_d : ∀ y : E,
      Integrable (fun x : E ↦ Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ)))
        (isotropicHalfGaussian d 0) ∧
      (∫ x : E, Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ))
        ∂isotropicHalfGaussian d 0) = 1 := fun y ↦ by
    let φ : E → ℝ := fun x ↦ Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ))
    have hφ_m : Measurable φ :=
      Real.measurable_exp.comp (((hu_d_m.add measurable_const).sub
        ((((continuous_id.sub continuous_const).norm.pow 2).measurable).div_const 2)).div_const _)
    rw [show (fun x : E ↦ Real.exp ((u_d x + v_d y - ‖x - y‖ ^ 2 / 2) / (ε : ℝ))) = φ from rfl,
      hP_eq, integrable_map_measure hφ_m.aestronglyMeasurable e_E.symm.measurable.aemeasurable,
      integral_map e_E.symm.measurable.aemeasurable hφ_m.aestronglyMeasurable]
    have hcomp : φ ∘ e_E.symm = fun w : Fin d → ℝ ↦
        ∏ i : Fin d, Real.exp ((u₁ (w i) + v₁ (y i) - (w i - y i) ^ 2 / 2) / (ε : ℝ)) :=
      funext fun w ↦ by
        dsimp only [φ, Function.comp_apply]
        exact hker_prod (e_E.symm w) y
    obtain ⟨hi_pi, hv_pi⟩ := integrable_and_integral_prod_pi_fin d
      (ν := fun _ : Fin d ↦ P₁)
      (ψ := fun i t ↦ Real.exp ((u₁ t + v₁ (y i) - (t - y i) ^ 2 / 2) / (ε : ℝ)))
      (fun i ↦ by
        dsimp only [u₁, v₁]
        fun_prop)
      (fun i ↦ (h1D_col (y i)).1)
    refine ⟨by rwa [hcomp], ?_⟩
    have hfn : (fun w : Fin d → ℝ ↦ φ (e_E.symm w)) = _ := funext fun w ↦ congr_fun hcomp w
    rw [hfn, hv_pi]
    simp_rw [(h1D_col _).2]
    exact Finset.prod_const_one
  have hpair : IsSchroedingerPotentialPair ε
      (isotropicHalfGaussian d 0) (isotropicHalfGaussian d 1) u_d v_d :=
    ⟨hu_d_m, hv_d_m, hu_d_int.1, hv_d_int.1, hrow_d, hcol_d⟩
  rw [entropicCost_def, (hpair.entropicTransportCost_toReal_eq hε).2, hu_d_int.2, hv_d_int.2]
  let s : ℝ := Real.sqrt (1 + 1 / (ε : ℝ) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hr_eq : r = (ε : ℝ) * s := by
    dsimp only [r, s]
    have h1 : 1 + 1 / (ε : ℝ) ^ 2 = ((ε : ℝ) ^ 2 + 1) / (ε : ℝ) ^ 2 := by
      field_simp [hε_pos.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hε_pos.le]
    field_simp [hε_pos.ne']
  have hγ_eq : γ = (1 + s) / 2 := by
    dsimp only [γ]
    rw [hr_eq]
    field_simp [hε_pos.ne']
    ring
  have hlog_γ : Real.log γ = Real.log (1 + s) - Real.log 2 := by
    rw [hγ_eq, Real.log_div (by positivity) two_ne_zero]
  change (d : ℝ) * (a / 2 + c₀) + (d : ℝ) * (a / 2 + c₀) =
    (d : ℝ) - ((ε : ℝ) / 2) * ((d : ℝ) * s - (d : ℝ) * Real.log (1 + s) +
      (d : ℝ) * Real.log 2 - (d : ℝ))
  dsimp only [a, c₀]
  rw [hr_eq, hlog_γ]
  ring

end Papers.arxiv_2204_09105
