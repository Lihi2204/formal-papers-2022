module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2208_03199.ComplexOneSoliton
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complex-Moduli Target Metrics, Degeneracy, Dyson Scaling, and Reduced Potential

Exact two-dimensional complex-moduli target metrics, non-resonance witnesses, metric
non-invertibility (`\det g^\pm = 0`), single-channel kinetic reductions, Dyson scaling operator
conjugation, printed vs repaired `b`-channel angles, and vanishing vacuum-normalized printed
reduced potentials for the Type-II Bullough–Dodd one-soliton family of `arXiv:2208.03199v1` under
standard Lean axioms.

## Main declarations

- **Exact 2D target metrics, non-resonance witness & metric degeneracy**:
  `moduliMetric_phiComplexTwoModuliPlus`, `moduliMetric_phiComplexTwoModuliMinus`,
  `complexTwoModuliPlus_nonresonant_witness`, `complexTwoModuliMinus_nonresonant_witness`,
  `det_complexModuliMetricPlus`, `det_complexModuliMetricMinus`,
  `det_printedComplexModuliMetricMinus`.
- **1D kinetic reductions, Dyson scaling conjugation & vanishing reduced potential**:
  `complexModuliKineticPlus_channel_a`, `complexModuliKineticPlus_channel_b`,
  `complexModuliKineticMinus_channel_a`, `complexModuliKineticMinus_channel_b`,
  `dysonScale_conj_quadDiffOp`, `dysonScale_channel_a_plus`, `dysonScale_channel_a_minus`,
  `dysonScale_channel_b_printed_plus`, `dysonScale_channel_b_printed_minus`,
  `dysonScale_channel_b_repaired_plus`, `dysonScale_channel_b_repaired_minus`,
  `printedReducedPotentialIntegrand_phiComplexTwoModuliPlus`,
  `printedReducedPotentialIntegrand_phiComplexTwoModuliMinus`,
  `printedReducedPotential_phiComplexTwoModuliPlus_eq_zero`,
  `printedReducedPotential_phiComplexTwoModuliMinus_eq_zero`.

## Source correspondence

Corresponds to Section 3.2 of `NHModuli.tex` (`arXiv:2208.03199v1`,
lines 198–221): target metrics `g^\pm`, `\det g^\pm = 0`, single-coordinate kinetic terms
`T^\pm(a)` and `T^\pm(b)`, Dyson maps `\eta_a^\pm` and `\eta_b^\pm`, and vanishing of the printed
reduced potential.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Exact 2D target metrics, non-resonance witness, and metric degeneracy -/

private def antiderivH32 (u : ℂ) : ℂ :=
  2 * (1 - u) / (1 + u) - (u ^ 2 - 1) / (u ^ 2 - 4 * u + 1)

private lemma hasDerivAt_antiderivH32_exp {c α : ℂ} (hα : α ≠ 0)
    (hnonres : ∀ x : ℝ, c * Complex.exp (α * (x : ℂ)) + 1 ≠ 0 ∧
      (c * Complex.exp (α * (x : ℂ))) ^ 2 - 4 * (c * Complex.exp (α * (x : ℂ))) + 1 ≠ 0)
    (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ α⁻¹ * antiderivH32 (c * Complex.exp (α * (y : ℂ))))
      ((6 * (c * Complex.exp (α * (x : ℂ))) * (c * Complex.exp (α * (x : ℂ)) - 1) /
        ((1 + c * Complex.exp (α * (x : ℂ))) *
          (1 - 4 * (c * Complex.exp (α * (x : ℂ))) +
            (c * Complex.exp (α * (x : ℂ))) ^ 2))) ^ 2) x := by
  let ufn : ℝ → ℂ := fun y ↦ c * Complex.exp (α * (y : ℂ))
  set u := ufn x
  have h1 : 1 + u ≠ 0 := by rw [add_comm]; exact (hnonres x).1
  have hquad : u ^ 2 - 4 * u + 1 ≠ 0 := (hnonres x).2
  have hu_deriv : HasDerivAt ufn (α * u) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ α * (y : ℂ)) α x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul α
    simpa [ufn, u, mul_assoc, mul_left_comm, mul_comm] using (hlin.cexp).const_mul c
  have hterm1 : HasDerivAt (fun y ↦ 2 * (1 - ufn y) / (1 + ufn y))
      ((-2 * (α * u) * (1 + u) - 2 * (1 - u) * (α * u)) / (1 + u) ^ 2) x := by
    have hn : HasDerivAt (fun y ↦ 2 * (1 - ufn y)) (-2 * (α * u)) x := by
      simpa [mul_neg] using ((hasDerivAt_const x (1 : ℂ)).sub hu_deriv).const_mul 2
    exact hn.div (hu_deriv.const_add 1) h1
  have hsq : HasDerivAt (fun y ↦ (ufn y) ^ 2) (2 * u * (α * u)) x := by
    rw [show (fun y ↦ (ufn y) ^ 2) = ufn * ufn by ext y; exact sq _]
    exact (hu_deriv.mul hu_deriv).congr_deriv (by dsimp only [u]; ring)
  have hden2 : HasDerivAt (fun y ↦ (ufn y) ^ 2 - 4 * ufn y + 1)
      (2 * u * (α * u) - 4 * (α * u)) x := by
    simpa using (hsq.sub (hu_deriv.const_mul 4)).add_const 1
  have hterm2 : HasDerivAt (fun y ↦ ((ufn y) ^ 2 - 1) / ((ufn y) ^ 2 - 4 * ufn y + 1))
      ((2 * u * (α * u) * (u ^ 2 - 4 * u + 1) -
        (u ^ 2 - 1) * (2 * u * (α * u) - 4 * (α * u))) / (u ^ 2 - 4 * u + 1) ^ 2) x :=
    (hsq.sub_const 1).div hden2 hquad
  refine ((hterm1.sub hterm2).const_mul α⁻¹).congr_deriv ?_
  change α⁻¹ * ((-2 * (α * u) * (1 + u) - 2 * (1 - u) * (α * u)) / (1 + u) ^ 2 -
      (2 * u * (α * u) * (u ^ 2 - 4 * u + 1) -
        (u ^ 2 - 1) * (2 * u * (α * u) - 4 * (α * u))) / (u ^ 2 - 4 * u + 1) ^ 2) =
    (6 * u * (u - 1) / ((1 + u) * (1 - 4 * u + u ^ 2))) ^ 2
  rw [show 1 - 4 * u + u ^ 2 = u ^ 2 - 4 * u + 1 by ring]
  set A := 1 + u; set B := u ^ 2 - 4 * u + 1
  have heq : α⁻¹ * ((-2 * (α * u) * A - 2 * (1 - u) * (α * u)) / A ^ 2 -
      (2 * u * (α * u) * B - (u ^ 2 - 1) * (2 * u * (α * u) - 4 * (α * u))) / B ^ 2) =
      ((-2 * u * A - 2 * (1 - u) * u) * B ^ 2 -
        (2 * u ^ 2 * B - (u ^ 2 - 1) * (2 * u ^ 2 - 4 * u)) * A ^ 2) / (A ^ 2 * B ^ 2) := by
    field_simp [hα, h1, hquad]
  rw [heq, div_pow, mul_pow A B]; congr 1; dsimp only [A, B]; ring

private lemma integrableOn_Ioi_typeII_sq {c α : ℂ} (hre : α.re = -(√3 / 2))
    (hnonres : ∀ x : ℝ, c * Complex.exp (α * (x : ℂ)) + 1 ≠ 0 ∧
      (c * Complex.exp (α * (x : ℂ))) ^ 2 - 4 * (c * Complex.exp (α * (x : ℂ))) + 1 ≠ 0) :
    IntegrableOn (fun x : ℝ ↦
      (6 * (c * Complex.exp (α * (x : ℂ))) * (c * Complex.exp (α * (x : ℂ)) - 1) /
        ((1 + c * Complex.exp (α * (x : ℂ))) *
          (1 - 4 * (c * Complex.exp (α * (x : ℂ))) +
            (c * Complex.exp (α * (x : ℂ))) ^ 2))) ^ 2) (Ioi 0) := by
  let ufn : ℝ → ℂ := fun x ↦ c * Complex.exp (α * (x : ℂ))
  let f' : ℝ → ℂ := fun x ↦
    (6 * ufn x * (ufn x - 1) / ((1 + ufn x) * (1 - 4 * ufn x + (ufn x) ^ 2))) ^ 2
  have hnorm_u : ∀ x : ℝ, ‖ufn x‖ = ‖c‖ * Real.exp (-(√3 / 2) * x) := fun x ↦ by
    simp only [ufn, norm_mul, Complex.norm_exp]; congr 2
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre]
  have hf'_cont : Continuous f' := by
    refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_) 2
    exact mul_ne_zero (by rw [add_comm]; exact (hnonres x).1)
      (fun h0 ↦ (hnonres x).2 (by linear_combination h0))
  rw [IntegrableOn, ← integrable_norm_iff hf'_cont.aestronglyMeasurable.restrict]
  refine integrable_of_isBigO_exp_neg (by positivity : (0 : ℝ) < √3)
    hf'_cont.norm.continuousOn ?_
  let q : ℂ → ℝ := fun z ↦ ‖(6 * (z - 1) / ((1 + z) * (1 - 4 * z + z ^ 2))) ^ 2‖
  have hq_cont : ContinuousAt q 0 := by simp only [q]; fun_prop (disch := norm_num)
  have hq_lim : Tendsto (fun x ↦ ‖c‖ ^ 2 * q (ufn x)) atTop (𝓝 (‖c‖ ^ 2 * q 0)) := by
    simpa only [Function.comp_def] using
      (hq_cont.tendsto.comp (tendsto_const_mul_cexp_atTop hre)).const_mul (‖c‖ ^ 2)
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖ ^ 2 * q 0 + 1, ?_⟩
  filter_upwards [hq_lim.eventually (ge_mem_nhds (lt_add_one (‖c‖ ^ 2 * q 0)))] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsq : ‖ufn x‖ ^ 2 = ‖c‖ ^ 2 * Real.exp (-√3 * x) := by
    rw [hnorm_u, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hmul : 6 * ufn x * (ufn x - 1) / ((1 + ufn x) * (1 - 4 * ufn x + (ufn x) ^ 2)) =
      ufn x * (6 * (ufn x - 1) / ((1 + ufn x) * (1 - 4 * ufn x + (ufn x) ^ 2))) := by ring
  have hf_eq : ‖f' x‖ = (‖c‖ ^ 2 * q (ufn x)) * Real.exp (-√3 * x) := by
    calc ‖f' x‖ = ‖ufn x‖ ^ 2 * q (ufn x) := by
          simp only [f', q, hmul, mul_pow, norm_mul, norm_pow]
      _ = (‖c‖ ^ 2 * q (ufn x)) * Real.exp (-√3 * x) := by rw [hsq]; ring
  rw [hf_eq]; exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le

private lemma integral_typeII_sq_master {c α : ℂ} (hc : c ≠ 0) (hre : α.re = -(√3 / 2))
    (hnonres : ∀ x : ℝ, c * Complex.exp (α * (x : ℂ)) + 1 ≠ 0 ∧
      (c * Complex.exp (α * (x : ℂ))) ^ 2 - 4 * (c * Complex.exp (α * (x : ℂ))) + 1 ≠ 0) :
    (∫ x : ℝ, (6 * (c * Complex.exp (α * (x : ℂ))) * (c * Complex.exp (α * (x : ℂ)) - 1) /
      ((1 + c * Complex.exp (α * (x : ℂ))) *
        (1 - 4 * (c * Complex.exp (α * (x : ℂ))) +
          (c * Complex.exp (α * (x : ℂ))) ^ 2))) ^ 2) = 6 * α⁻¹ := by
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre; linarith [show (0 : ℝ) < √3 / 2 by positivity]
  let ufn : ℝ → ℂ := fun x ↦ c * Complex.exp (α * (x : ℂ))
  let F : ℝ → ℂ := fun x ↦ α⁻¹ * antiderivH32 (ufn x)
  let f' : ℝ → ℂ := fun x ↦
    (6 * ufn x * (ufn x - 1) / ((1 + ufn x) * (1 - 4 * ufn x + (ufn x) ^ 2))) ^ 2
  have hnorm_u : ∀ x : ℝ, ‖ufn x‖ = ‖c‖ * Real.exp (-(√3 / 2) * x) := fun x ↦ by
    simp only [ufn, norm_mul, Complex.norm_exp]; congr 2
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre]
  have hu_inv_bot : Tendsto (fun x : ℝ ↦ (ufn x)⁻¹) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_inv : ∀ x : ℝ, ‖(ufn x)⁻¹‖ = ‖c‖⁻¹ * Real.exp ((√3 / 2) * x) := fun x ↦ by
      rw [norm_inv, hnorm_u, mul_inv, ← Real.exp_neg, neg_mul, neg_neg]
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp ((√3 / 2) * x)) atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq] using
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (by positivity) tendsto_id)
    rw [← mul_zero ‖c‖⁻¹]; exact (hexp.const_mul ‖c‖⁻¹).congr (fun x ↦ (hnorm_inv x).symm)
  have hF_top : Tendsto F atTop (𝓝 (α⁻¹ * 3)) := by
    have hcont : ContinuousAt antiderivH32 0 := by
      rw [show antiderivH32 =
        fun u ↦ 2 * (1 - u) / (1 + u) - (u ^ 2 - 1) / (u ^ 2 - 4 * u + 1) by rfl]
      fun_prop (disch := norm_num)
    have h0 : antiderivH32 0 = 3 := by simp [antiderivH32]; norm_num
    simpa only [Function.comp_def, F, h0] using
      (hcont.tendsto.comp (tendsto_const_mul_cexp_atTop hre)).const_mul α⁻¹
  have hF_bot : Tendsto F atBot (𝓝 (α⁻¹ * (-3))) := by
    let g_inv : ℂ → ℂ := fun w ↦ 2 * (w - 1) / (w + 1) - (1 - w ^ 2) / (1 - 4 * w + w ^ 2)
    have hg_cont : ContinuousAt g_inv 0 := by simp only [g_inv]; fun_prop (disch := norm_num)
    have hg0 : g_inv 0 = -3 := by simp [g_inv]; norm_num
    have hH_eq : ∀ x : ℝ, antiderivH32 (ufn x) = g_inv (ufn x)⁻¹ := fun x ↦ by
      have hu0 : ufn x ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
      have h1 : 1 + ufn x ≠ 0 := by rw [add_comm]; exact (hnonres x).1
      have h1w : (ufn x)⁻¹ + 1 ≠ 0 := fun hw ↦
        h1 (by field_simp [hu0] at hw; linear_combination hw)
      have hq : (ufn x) ^ 2 - 4 * ufn x + 1 ≠ 0 := (hnonres x).2
      have hqw : 1 - 4 * (ufn x)⁻¹ + ((ufn x)⁻¹) ^ 2 ≠ 0 := fun hw ↦
        hq (by field_simp [hu0] at hw; linear_combination hw)
      simp only [antiderivH32, g_inv]; field_simp [hu0, h1, h1w, hq, hqw]
    have hlim : Tendsto (fun x ↦ α⁻¹ * g_inv (ufn x)⁻¹) atBot (𝓝 (α⁻¹ * (-3))) := by
      simpa only [Function.comp_def, hg0] using (hg_cont.tendsto.comp hu_inv_bot).const_mul α⁻¹
    exact hlim.congr (fun x ↦ by simp [F, hH_eq x])
  have hf'_int : Integrable f' := by
    have hint_Ioi : IntegrableOn f' (Ioi 0) := integrableOn_Ioi_typeII_sq hre hnonres
    have hnonres_inv : ∀ x : ℝ, c⁻¹ * Complex.exp (α * (x : ℂ)) + 1 ≠ 0 ∧
        (c⁻¹ * Complex.exp (α * (x : ℂ))) ^ 2 - 4 * (c⁻¹ * Complex.exp (α * (x : ℂ))) + 1 ≠
          0 := fun x ↦ by
      have hu_neg : c⁻¹ * Complex.exp (α * (x : ℂ)) = (ufn (-x))⁻¹ := by
        simp only [ufn, Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_inv, inv_inv]
      rw [hu_neg]
      have hu0 : ufn (-x) ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
      exact ⟨fun hw ↦ (hnonres (-x)).1 (by field_simp [hu0] at hw; linear_combination hw),
        fun hw ↦ (hnonres (-x)).2 (by field_simp [hu0] at hw; linear_combination hw)⟩
    have hint_neg_Ioi : IntegrableOn (fun x : ℝ ↦ f' (-x)) (Ioi 0) := by
      refine (integrableOn_Ioi_typeII_sq (c := c⁻¹) hre hnonres_inv).congr_fun (fun x _ ↦ ?_)
        measurableSet_Ioi
      dsimp only
      have hu_neg : c⁻¹ * Complex.exp (α * (x : ℂ)) = (ufn (-x))⁻¹ := by
        simp only [ufn, Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_inv, inv_inv]
      rw [hu_neg]; set u := ufn (-x)
      have hu0 : u ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
      have h1 : 1 + u ≠ 0 := by rw [add_comm]; exact (hnonres (-x)).1
      have hq : 1 - 4 * u + u ^ 2 ≠ 0 := fun h0 ↦ (hnonres (-x)).2 (by linear_combination h0)
      have hbase : 6 * u⁻¹ * (u⁻¹ - 1) / ((1 + u⁻¹) * (1 - 4 * u⁻¹ + (u⁻¹) ^ 2)) =
          -(6 * u * (u - 1) / ((1 + u) * (1 - 4 * u + u ^ 2))) := by
        have hnum_w : 6 * u⁻¹ * (u⁻¹ - 1) = -6 * u * (u - 1) / u ^ 3 := by field_simp [hu0]; ring
        have hden_w : (1 + u⁻¹) * (1 - 4 * u⁻¹ + (u⁻¹) ^ 2) =
            (1 + u) * (1 - 4 * u + u ^ 2) / u ^ 3 := by field_simp [hu0]; ring
        rw [hnum_w, hden_w]; field_simp [hu0, h1, hq]
      simp only [f']; rw [hbase, neg_sq]
    have hint_Iic : IntegrableOn f' (Iic 0) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext x; simp
      rw [← hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding, hpre,
        integrableOn_Ici_iff_integrableOn_Ioi]
      exact hint_neg_Ioi
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := 0)]; exact hint_Iic.union hint_Ioi
  linear_combination integral_of_hasDerivAt_of_tendsto (hasDerivAt_antiderivH32_exp hα_ne hnonres)
    hf'_int hF_bot hF_top

private lemma moduliPartial_twoModuli_eq_of_slit {w₀ β₀ β₁ α : ℂ} {x : ℝ} {ab : Fin 2 → ℝ}
    (hβ₀ : β₀ ≠ 0)
    (h1 : (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
        Complex.exp (α * (x : ℂ)) + 1 ≠ 0)
    (hslit : typeIIRatio w₀ ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
        Complex.exp (α * (x : ℂ))) ∈ Complex.slitPlane) :
    let u := (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
      Complex.exp (α * (x : ℂ))
    let φ : ℝ → (Fin 2 → ℝ) → ℂ := fun y uv ↦
      Complex.log (w₀ * (1 - 6 * β₀ * β₁ *
        Complex.exp ((uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) + ((y : ℂ) * α)) /
        (β₀ + β₁ * Complex.exp ((uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) + ((y : ℂ) * α))) ^ 2))
    moduliPartial 2 φ 0 x ab = 6 * u * (u - 1) / ((1 + u) * (1 - 4 * u + u ^ 2)) ∧
      moduliPartial 2 φ 1 x ab =
        Complex.I * (6 * u * (u - 1) / ((1 + u) * (1 - 4 * u + u ^ 2))) := by
  intro u φ
  have hφ_eq : ∀ uv : Fin 2 → ℝ, φ x uv =
      Complex.log (typeIIRatio w₀ ((β₁ / β₀) *
        Complex.exp ((uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) + ((x : ℂ) * α)))) := fun uv ↦ by
    simp only [φ, typeIIRatio_apply, typeIIBetaRatio_eq hβ₀]
  refine ⟨?_, ?_⟩
  · rw [moduliPartial_apply]
    let c₀ := (β₁ / β₀) * Complex.exp (Complex.I * (ab 1 : ℂ) + (x : ℂ) * α)
    have hfn : (fun s : ℝ ↦ φ x (Function.update ab 0 s)) =
        fun s : ℝ ↦ Complex.log (typeIIRatio w₀ (c₀ * Complex.exp ((1 : ℂ) * (s : ℂ)))) := by
      ext s; rw [hφ_eq, Function.update_self 0 s ab, Function.update_of_ne (by decide) s ab]
      congr 2; simp only [c₀, one_mul]; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hc₀ : c₀ * Complex.exp ((1 : ℂ) * (ab 0 : ℂ)) = u := by
      simp only [c₀, u, one_mul]
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
    have h1' : 1 + c₀ * Complex.exp ((1 : ℂ) * (ab 0 : ℂ)) ≠ 0 := by rwa [hc₀, add_comm]
    rw [hfn, (hasDerivAt_log_typeIIRatio_exp h1' (by rwa [hc₀])).deriv, hc₀, one_mul]
  · rw [moduliPartial_apply]
    let c₁ := (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + (x : ℂ) * α)
    have hfn : (fun s : ℝ ↦ φ x (Function.update ab 1 s)) =
        fun s : ℝ ↦ Complex.log (typeIIRatio w₀ (c₁ * Complex.exp (Complex.I * (s : ℂ)))) := by
      ext s; rw [hφ_eq, Function.update_of_ne (by decide) s ab, Function.update_self 1 s ab]
      congr 2; simp only [c₁]; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hc₁ : c₁ * Complex.exp (Complex.I * (ab 1 : ℂ)) = u := by
      simp only [c₁, u]
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
    have h1' : 1 + c₁ * Complex.exp (Complex.I * (ab 1 : ℂ)) ≠ 0 := by rwa [hc₁, add_comm]
    rw [hfn, (hasDerivAt_log_typeIIRatio_exp h1' (by rwa [hc₁])).deriv, hc₁]; ring

private lemma six_mul_inv_sqrt_three : (6 : ℂ) * ((√3 : ℝ) : ℂ)⁻¹ = ((2 * √3 : ℝ) : ℂ) := by
  have hs : (√3 : ℝ) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hs (by
    rw [mul_assoc, inv_mul_cancel₀ hs, mul_one, mul_assoc, Real.mul_self_sqrt (by positivity)]
    norm_num)

private lemma moduliMetric_twoModuli_master {w₀ β₀ β₁ ω2 : ℂ} {ab : Fin 2 → ℝ}
    {φ : ℝ → (Fin 2 → ℝ) → ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hβ₀ : β₀ ≠ 0) (hβ₁ : β₁ ≠ 0) (hw_im : w₀.im ≠ 0) (hω2_re : ω2.re = -1 / 2)
    (hφ : ∀ y uv, φ y uv = Complex.log (w₀ * (1 - 6 * β₀ * β₁ *
      Complex.exp ((uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) + ((√3 * y : ℝ) : ℂ) * ω2) /
      (β₀ + β₁ * Complex.exp ((uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) +
        ((√3 * y : ℝ) : ℂ) * ω2)) ^ 2)))
    (hM00 : M 0 0 = 6 * ((√3 : ℂ) * ω2)⁻¹)
    (hM01 : M 0 1 = Complex.I * (6 * ((√3 : ℂ) * ω2)⁻¹))
    (hM10 : M 1 0 = Complex.I * (6 * ((√3 : ℂ) * ω2)⁻¹))
    (hM11 : M 1 1 = -(6 * ((√3 : ℂ) * ω2)⁻¹))
    (hnonres : ∀ x : ℝ,
      (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * ω2) + 1 ≠ 0 ∧
        ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * ω2)) ^ 2 -
          4 * ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * ω2)) + 1 ≠ 0) :
    moduliMetric 2 φ ab = M := by
  let α := (√3 : ℂ) * ω2
  have hre : α.re = -(√3 / 2) := by
    simp only [α, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hω2_re]; ring
  have hφ_eq : φ = fun (y : ℝ) (uv : Fin 2 → ℝ) ↦
      Complex.log (w₀ * (1 - 6 * β₀ * β₁ *
        Complex.exp ((uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) + ((y : ℂ) * α)) /
        (β₀ + β₁ * Complex.exp ((uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) + ((y : ℂ) * α))) ^ 2)) := by
    ext y uv; rw [hφ]
    have hexp : (uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) + ((√3 * y : ℝ) : ℂ) * ω2 =
        (uv 0 : ℂ) + Complex.I * (uv 1 : ℂ) + (y : ℂ) * α := by
      simp only [α]; push_cast; ring
    rw [hexp]
  rw [hφ_eq]
  let c := (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ))
  have hc : c ≠ 0 := mul_ne_zero (div_ne_zero hβ₁ hβ₀) (Complex.exp_ne_zero _)
  have hnonres' : ∀ x : ℝ, c * Complex.exp (α * (x : ℂ)) + 1 ≠ 0 ∧
      (c * Complex.exp (α * (x : ℂ))) ^ 2 - 4 * (c * Complex.exp (α * (x : ℂ))) + 1 ≠ 0 :=
    fun x ↦ by
      have hu : c * Complex.exp (α * (x : ℂ)) = (β₁ / β₀) *
          Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) + ((√3 * x : ℝ) : ℂ) * ω2) := by
        simp only [c, α]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hu]; exact hnonres x
  have hae_slit := ae_slitPlane_typeIIRatio hw_im hre (fun x ↦ (hnonres' x).1)
  let f' : ℝ → ℂ := fun x ↦
    (6 * (c * Complex.exp (α * (x : ℂ))) * (c * Complex.exp (α * (x : ℂ)) - 1) /
      ((1 + c * Complex.exp (α * (x : ℂ))) *
        (1 - 4 * (c * Complex.exp (α * (x : ℂ))) +
          (c * Complex.exp (α * (x : ℂ))) ^ 2))) ^ 2
  have hI0 : ∫ x : ℝ, f' x = 6 * α⁻¹ := integral_typeII_sq_master hc hre hnonres'
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    moduliMetric_apply]
  · rw [hM00, ← hI0]; refine integral_congr_ae ?_
    filter_upwards [hae_slit] with x hx
    rw [(moduliPartial_twoModuli_eq_of_slit (ab := ab) hβ₀ (hnonres' x).1 hx).1]
    simp only [f', c, sq]
  · rw [hM01, ← hI0, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hae_slit] with x hx
    have hp := moduliPartial_twoModuli_eq_of_slit (ab := ab) hβ₀ (hnonres' x).1 hx
    rw [hp.1, hp.2]; simp only [f', c]; ring
  · rw [hM10, ← hI0, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hae_slit] with x hx
    have hp := moduliPartial_twoModuli_eq_of_slit (ab := ab) hβ₀ (hnonres' x).1 hx
    rw [hp.1, hp.2]; simp only [f', c]; ring
  · rw [hM11, show -(6 * α⁻¹) = (-1 : ℂ) * (6 * α⁻¹) by ring, ← hI0, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_slit] with x hx
    rw [(moduliPartial_twoModuli_eq_of_slit (ab := ab) hβ₀ (hnonres' x).1 hx).2]
    have hI2 : ∀ z : ℂ, Complex.I * z * (Complex.I * z) = (-1 : ℂ) * z ^ 2 := fun z ↦ by
      linear_combination z ^ 2 * Complex.I_sq
    exact hI2 _

/-- Exact 2×2 moduli-space metric `g^+` of `\phi_2^+(x, a, b)` for non-resonant parameters. -/
theorem moduliMetric_phiComplexTwoModuliPlus {β₀ β₁ : ℂ} {ab : Fin 2 → ℝ}
    (hβ₀ : β₀ ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hnonres : ∀ x : ℝ,
      (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) + 1 ≠ 0 ∧
        ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) ^ 2 -
          4 * ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) + 1 ≠ 0) :
    moduliMetric 2 (phiComplexTwoModuliPlus β₀ β₁) ab = complexModuliMetricPlus := by
  have h6α : 6 * ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ))⁻¹ =
      ((2 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (4 : ℤ) := by
    have hw_inv : (sixthRootOmega ^ (2 : ℤ))⁻¹ = sixthRootOmega ^ (4 : ℤ) :=
      inv_eq_of_mul_eq_one_right (by
        rw [← zpow_add₀ sixthRootOmega_ne_zero, show (2 : ℤ) + 4 = ((6 : ℕ) : ℤ) by norm_num,
          zpow_natCast, sixthRootOmega_pow_six])
    rw [mul_inv, hw_inv, ← mul_assoc, six_mul_inv_sqrt_three]
  refine moduliMetric_twoModuli_master hβ₀ hβ₁ ?_ sixthRootOmega_zpow_two_re
    (fun y uv ↦ phiComplexTwoModuliPlus_apply β₀ β₁ y uv) ?_ ?_ ?_ ?_ hnonres
  · rw [sixthRootOmega_zpow_neg_two_im]; exact neg_ne_zero.mpr (by positivity)
  · rw [complexModuliMetricPlus_00, h6α]
  · rw [complexModuliMetricPlus_01, h6α, ← mul_left_comm, mul_I_sixthRootOmega_zpow_four]; ring
  · rw [complexModuliMetricPlus_10, h6α, ← mul_left_comm, mul_I_sixthRootOmega_zpow_four]; ring
  · rw [complexModuliMetricPlus_11, h6α, ← mul_neg, neg_sixthRootOmega_zpow_four]

/-- Exact 2×2 moduli-space metric `g^-` of `\phi_2^-(x, a, b)` for non-resonant parameters. -/
theorem moduliMetric_phiComplexTwoModuliMinus {β₀ β₁ : ℂ} {ab : Fin 2 → ℝ}
    (hβ₀ : β₀ ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hnonres : ∀ x : ℝ,
      (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) + 1 ≠ 0 ∧
        ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) ^ 2 -
          4 * ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) + 1 ≠ 0) :
    moduliMetric 2 (phiComplexTwoModuliMinus β₀ β₁) ab = complexModuliMetricMinus := by
  have h6α : 6 * ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ))⁻¹ =
      ((2 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (-4 : ℤ) := by
    have hw_inv : (sixthRootOmega ^ (-2 : ℤ))⁻¹ = sixthRootOmega ^ (-4 : ℤ) :=
      inv_eq_of_mul_eq_one_right (by
        rw [← zpow_add₀ sixthRootOmega_ne_zero, show (-2 : ℤ) + -4 = -((6 : ℕ) : ℤ) by norm_num,
          zpow_neg, zpow_natCast, sixthRootOmega_pow_six, inv_one])
    rw [mul_inv, hw_inv, ← mul_assoc, six_mul_inv_sqrt_three]
  refine moduliMetric_twoModuli_master hβ₀ hβ₁ ?_ sixthRootOmega_zpow_neg_two_re
    (fun y uv ↦ phiComplexTwoModuliMinus_apply β₀ β₁ y uv) ?_ ?_ ?_ ?_ hnonres
  · rw [sixthRootOmega_zpow_two_im]; positivity
  · rw [complexModuliMetricMinus_00, h6α]
  · rw [complexModuliMetricMinus_01, h6α, ← mul_left_comm, mul_I_sixthRootOmega_zpow_neg_four]
  · rw [complexModuliMetricMinus_10, h6α, ← mul_left_comm, mul_I_sixthRootOmega_zpow_neg_four]
  · rw [complexModuliMetricMinus_11, h6α, ← mul_neg, neg_sixthRootOmega_zpow_neg_four]

private lemma sqrt_three_mul_arcosh_two_bounds :
    (3 / 2 : ℝ) < √3 * Real.arcosh 2 ∧ √3 * Real.arcosh 2 < 29 / 10 := by
  have hsqrt_gt : (3 / 2 : ℝ) < √3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : √3 < (2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have harc_gt : (1 : ℝ) < Real.arcosh 2 := by
    rw [Real.arcosh_two_eq, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have harc_lt : Real.arcosh 2 < 29 / 20 := by
    rw [Real.arcosh_two_eq]
    have hlog4 := Real.log_lt_log (by positivity) (by linarith : 2 + √3 < (4 : ℝ))
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  exact ⟨by nlinarith, by nlinarith [Real.arcosh_two_pos]⟩

private lemma nonresonant_exp_witness_master {ω2 : ℂ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hω2 : ω2 = (-1 / 2 : ℂ) + s * ((√3 / 2 : ℝ) : ℂ) * Complex.I) (x : ℝ) :
    ((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
        Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) + ((√3 * x : ℝ) : ℂ) * ω2) + 1 ≠ 0 ∧
      (((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
        Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) + ((√3 * x : ℝ) : ℂ) * ω2)) ^ 2 -
        4 * (((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
          Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) + ((√3 * x : ℝ) : ℂ) * ω2)) + 1 ≠ 0 := by
  let r : ℝ := -(√3 / 2) * x; let θ : ℝ := 1 + s * (3 / 2) * x
  let u : ℂ := Complex.exp ((r : ℂ) + Complex.I * (θ : ℂ))
  have hu_eq : ((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
      Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) + ((√3 * x : ℝ) : ℂ) * ω2) = u := by
    simp only [div_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      Complex.ofReal_one, hω2, u, r, θ]
    congr 1; have h3 : ((√3 : ℝ) : ℂ) * (√3 : ℂ) = 3 := by
      norm_cast; exact Real.mul_self_sqrt (by positivity)
    push_cast; linear_combination ((s : ℂ) * (x : ℂ) * Complex.I / 2) * h3
  rw [hu_eq]
  have hu_rect : u = (Real.exp r * Real.cos θ : ℝ) +
      (Real.exp r * Real.sin θ : ℝ) * Complex.I := by
    simp only [u]; rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm Complex.I (θ : ℂ),
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hre_simp : u.re = Real.exp r * Real.cos θ := by
    rw [hu_rect]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero]; ring
  have him_simp : u.im = Real.exp r * Real.sin θ := by
    rw [hu_rect]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hu_norm : ‖u‖ = Real.exp r := by
    simp only [u, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring_nf
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨fun h1 ↦ ?_, fun hquad ↦ ?_⟩
  · have hueq : u = -1 := by linear_combination h1
    have hn : Real.exp r = 1 := by simpa [hu_norm] using congrArg norm hueq
    have hr0 : r = 0 := Real.exp_injective (by rwa [Real.exp_zero])
    have hx0 : x = 0 := (mul_eq_zero.mp (hr0 : -(√3 / 2) * x = 0)).resolve_left
      (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])
    have him : u.im = 0 := by rw [hueq]; simp
    rw [him_simp, hr0, show θ = 1 by simp [θ, hx0], Real.exp_zero, one_mul] at him
    linarith [Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1) (by linarith)]
  · have hroots : u = ((2 + √3 : ℝ) : ℂ) ∨ u = ((2 - √3 : ℝ) : ℂ) := by
      have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by positivity)
      have hsq : (u - 2) ^ 2 - ((√3 : ℝ) : ℂ) ^ 2 = 0 := by rw [h3]; linear_combination hquad
      rw [sq_sub_sq, mul_eq_zero] at hsq
      rcases hsq with hp | hm
      · right; push_cast; linear_combination hp
      · left; push_cast; linear_combination hm
    have hpos_m : (0 : ℝ) < 2 - √3 := by
      have hlt : √3 < (2 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hprod : (2 - √3 : ℝ) * (2 + √3) = 1 := by
      calc (2 - √3 : ℝ) * (2 + √3) = 4 - √3 ^ 2 := by ring
        _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hr_abs : r = Real.arcosh 2 ∨ r = -Real.arcosh 2 := by
      rcases hroots with hu_p | hu_m
      · left; have hn := congrArg norm hu_p
        rw [hu_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
        have hl := congrArg Real.log hn; rwa [Real.log_exp, ← Real.arcosh_two_eq] at hl
      · right; have hn := congrArg norm hu_m
        rw [hu_norm, Complex.norm_real, Real.norm_of_nonneg hpos_m.le] at hn
        have hl := congrArg Real.log hn; have h0 := congrArg Real.log hprod
        rw [Real.log_mul hpos_m.ne' (by positivity), Real.log_one, ← Real.arcosh_two_eq] at h0
        rw [Real.log_exp] at hl; linarith
    have hθ_val : θ = 1 + √3 * Real.arcosh 2 ∨ θ = 1 - √3 * Real.arcosh 2 := by
      have hrel : (3 / 2 : ℝ) * x = -√3 * r := by
        simp only [r]
        calc (3 / 2 : ℝ) * x = (√3 ^ 2 / 2) * x := by rw [Real.sq_sqrt (by norm_num)]
          _ = -√3 * (-(√3 / 2) * x) := by ring
      have hθr : θ = 1 + s * (-√3 * r) := by simp only [θ]; rw [mul_assoc, hrel]
      rcases hs with rfl | rfl <;> rcases hr_abs with hr1 | hr2 <;> rw [hθr]
      · right; rw [hr1]; ring
      · left; rw [hr2]; ring
      · left; rw [hr1]; ring
      · right; rw [hr2]; ring
    have hre_pos : 0 < Real.exp r * Real.cos θ := by
      rw [← hre_simp]
      rcases hroots with hu_p | hu_m
      · rw [hu_p, Complex.ofReal_re]; positivity
      · rw [hu_m, Complex.ofReal_re]; exact hpos_m
    have him_zero : Real.exp r * Real.sin θ = 0 := by
      rw [← him_simp]
      rcases hroots with hu_p | hu_m
      · simp [hu_p]
      · simp [hu_m]
    have hcos_pos : 0 < Real.cos θ := pos_of_mul_pos_right hre_pos (Real.exp_pos r).le
    have hsin_zero : Real.sin θ = 0 :=
      (mul_eq_zero.mp him_zero).resolve_left (Real.exp_pos r).ne'
    have hcos_one : Real.cos θ = 1 := by
      have hsc := Real.sin_sq_add_cos_sq θ; rw [hsin_zero] at hsc; nlinarith
    have hbds := sqrt_three_mul_arcosh_two_bounds
    rcases hθ_val with hθ_p | hθ_m
    · have h1 : 0 < θ := by linarith [hbds.1]
      have hlt1 : Real.cos θ < 1 := by
        by_cases hle : θ ≤ Real.pi
        · have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h1.le, hle⟩ h1
          rwa [Real.cos_zero] at hlt
        · push Not at hle
          have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
            ⟨by linarith [hbds.2], by linarith⟩ (by linarith [hbds.2] : 0 < 2 * Real.pi - θ)
          rwa [Real.cos_zero, Real.cos_two_pi_sub] at hlt
      linarith
    · have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨by linarith [hbds.1], by linarith [hbds.2]⟩ (by linarith [hbds.1] : 0 < -θ)
      rw [Real.cos_zero, Real.cos_neg] at hlt; linarith

/-- Non-vacuity witness: at `\beta_0 = 1`, `\beta_1 = 1`, `a = 0`, `b = 1`, the positive-branch
profile `\phi_2^+` avoids all poles and zeros along the entire real line. -/
theorem complexTwoModuliPlus_nonresonant_witness (x : ℝ) :
    ((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
        Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) + 1 ≠ 0 ∧
      (((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
        Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) ^ 2 -
        4 * (((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
          Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) + 1 ≠ 0 :=
  nonresonant_exp_witness_master (Or.inl rfl)
    (by rw [sixthRootOmega_zpow_two_eq_rect]; push_cast; ring) x

/-- Non-vacuity witness: at `\beta_0 = 1`, `\beta_1 = 1`, `a = 0`, `b = 1`, the negative-branch
profile `\phi_2^-` avoids all poles and zeros along the entire real line. -/
theorem complexTwoModuliMinus_nonresonant_witness (x : ℝ) :
    ((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
        Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) + 1 ≠ 0 ∧
      (((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
        Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) ^ 2 -
        4 * (((1 : ℂ) / 1) * Complex.exp (((![0, 1] : Fin 2 → ℝ) 0 : ℂ) +
          Complex.I * ((![0, 1] : Fin 2 → ℝ) 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) + 1 ≠ 0 :=
  nonresonant_exp_witness_master (Or.inr rfl)
    (by rw [sixthRootOmega_zpow_neg_two_eq_rect]; push_cast; ring) x

private lemma halfSixthRootOmegaMinus_pow_five_sq :
    (halfSixthRootOmegaMinus ^ (5 : ℕ)) ^ 2 =
      sixthRootOmega ^ (-4 : ℤ) * sixthRootOmega ^ (-1 : ℤ) := by
  rw [show (halfSixthRootOmegaMinus ^ (5 : ℕ)) ^ 2 = (halfSixthRootOmegaMinus ^ 2) ^ (5 : ℕ) by
    ring, halfSixthRootOmegaMinus_sq, ← zpow_natCast, ← zpow_mul,
    ← zpow_add₀ sixthRootOmega_ne_zero, show (-1 : ℤ) * (5 : ℕ) = -4 + -1 by norm_num]

/-- Non-invertibility `\det g^+ = 0` of the positive-branch complex-moduli target metric. -/
theorem det_complexModuliMetricPlus : complexModuliMetricPlus.det = 0 := by
  rw [Matrix.det_fin_two, complexModuliMetricPlus_00, complexModuliMetricPlus_01,
    complexModuliMetricPlus_10, complexModuliMetricPlus_11]
  have h5 : (halfSixthRootOmegaPlus ^ (5 : ℕ)) ^ 2 =
      sixthRootOmega ^ (4 : ℤ) * sixthRootOmega := by
    rw [show (halfSixthRootOmegaPlus ^ (5 : ℕ)) ^ 2 = (halfSixthRootOmegaPlus ^ 2) ^ (5 : ℕ) by
      ring, halfSixthRootOmegaPlus_sq,
      show sixthRootOmega ^ (4 : ℤ) = sixthRootOmega ^ (4 : ℕ) by rfl]; ring
  linear_combination -((2 * √3 : ℝ) : ℂ) ^ 2 * h5

/-- Non-invertibility `\det g^- = 0` of the true negative-branch complex-moduli target metric. -/
theorem det_complexModuliMetricMinus : complexModuliMetricMinus.det = 0 := by
  rw [Matrix.det_fin_two, complexModuliMetricMinus_00, complexModuliMetricMinus_01,
    complexModuliMetricMinus_10, complexModuliMetricMinus_11]
  linear_combination -((2 * √3 : ℝ) : ℂ) ^ 2 * halfSixthRootOmegaMinus_pow_five_sq

/-- Non-invertibility `\det g_{\mathrm{printed}}^- = 0` of the printed negative-branch matrix. -/
theorem det_printedComplexModuliMetricMinus : printedComplexModuliMetricMinus.det = 0 := by
  rw [Matrix.det_fin_two, printedComplexModuliMetricMinus_00, printedComplexModuliMetricMinus_01,
    printedComplexModuliMetricMinus_10, printedComplexModuliMetricMinus_11]
  linear_combination -((2 * √3 : ℝ) : ℂ) ^ 2 * halfSixthRootOmegaMinus_pow_five_sq

/-! ### 1D kinetic reductions, Dyson scaling conjugation, and vanishing reduced potential -/

/-- Positive-branch 1D kinetic energy `T^+(a) = \sqrt{3}\omega^4 \dot{a}^2` when `\dot{b} = 0`. -/
theorem complexModuliKineticPlus_channel_a (aDot : ℝ) :
    (1 / 2 : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2,
      complexModuliMetricPlus i j * (![aDot, 0] i : ℂ) * (![aDot, 0] j : ℂ) =
      (√3 : ℂ) * sixthRootOmega ^ (4 : ℤ) * (aDot : ℂ) ^ 2 := by
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, zero_mul, add_zero, complexModuliMetricPlus_00]
  push_cast; ring

/-- Positive-branch 1D kinetic energy `T^+(b) = \sqrt{3}\omega \dot{b}^2` when `\dot{a} = 0`. -/
theorem complexModuliKineticPlus_channel_b (bDot : ℝ) :
    (1 / 2 : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2,
      complexModuliMetricPlus i j * (![0, bDot] i : ℂ) * (![0, bDot] j : ℂ) =
      (√3 : ℂ) * sixthRootOmega * (bDot : ℂ) ^ 2 := by
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_add, complexModuliMetricPlus_11]
  push_cast; ring

/-- Negative-branch 1D kinetic energy `T^-(a) = \sqrt{3}\omega^{-4} \dot{a}^2` when
`\dot{b} = 0`. -/
theorem complexModuliKineticMinus_channel_a (aDot : ℝ) :
    (1 / 2 : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2,
      complexModuliMetricMinus i j * (![aDot, 0] i : ℂ) * (![aDot, 0] j : ℂ) =
      (√3 : ℂ) * sixthRootOmega ^ (-4 : ℤ) * (aDot : ℂ) ^ 2 := by
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, zero_mul, add_zero, complexModuliMetricMinus_00]
  push_cast; ring

/-- Negative-branch 1D kinetic energy `T^-(b) = \sqrt{3}\omega^{-1} \dot{b}^2` when
`\dot{a} = 0`. -/
theorem complexModuliKineticMinus_channel_b (bDot : ℝ) :
    (1 / 2 : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2,
      complexModuliMetricMinus i j * (![0, bDot] i : ℂ) * (![0, bDot] j : ℂ) =
      (√3 : ℂ) * sixthRootOmega ^ (-1 : ℤ) * (bDot : ℂ) ^ 2 := by
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_add, complexModuliMetricMinus_11]
  push_cast; ring

/-- General Dyson similarity transformation `\eta_{-\theta} T_c \eta_\theta = T_{c e^{2i\theta}}`
for twice continuously complex-differentiable wavefunctions. -/
theorem dysonScale_conj_quadDiffOp {ψ : ℂ → ℂ} (hψ : ContDiff ℂ 2 ψ) (c : ℂ) (θ : ℝ) (z : ℂ) :
    dysonScale (-θ) (quadDiffOp c (dysonScale θ ψ)) z =
      quadDiffOp (c * Complex.exp (2 * Complex.I * (θ : ℂ))) ψ z := by
  set α := Complex.exp (Complex.I * (θ : ℂ))
  have hdiff₀ : Differentiable ℂ ψ := hψ.differentiable (by decide)
  have hψ1 : ContDiff ℂ ((1 : ℕ∞) + 1) ψ := hψ
  have hdiff₁ : Differentiable ℂ (deriv ψ) :=
    ((contDiff_succ_iff_deriv.mp hψ1).2.2).differentiable (by decide)
  have hlin : ∀ w : ℂ, HasDerivAt (fun y : ℂ ↦ α * y) α w := fun w ↦ by
    simpa using (hasDerivAt_id w).const_mul α
  have hd1 : deriv (dysonScale θ ψ) = fun w ↦ α * deriv ψ (α * w) := by
    ext w
    have hw : HasDerivAt (dysonScale θ ψ) (deriv ψ (α * w) * α) w := by
      rw [dysonScale_def]; exact (hdiff₀ (α * w)).hasDerivAt.comp w (hlin w)
    rw [hw.deriv, mul_comm]
  have hd2 : ∀ w : ℂ, deriv (deriv (dysonScale θ ψ)) w = α ^ 2 * deriv (deriv ψ) (α * w) :=
    fun w ↦ by
      rw [hd1]
      exact (((hdiff₁ (α * w)).hasDerivAt.comp w (hlin w)).const_mul α).deriv.trans (by ring)
  rw [dysonScale_apply, quadDiffOp_apply, quadDiffOp_apply, hd2]
  have hcancel : α * (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * z) = z := by
    simp only [α, Complex.ofReal_neg, mul_neg, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_mul]
  have hsq : α ^ 2 = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    simp only [α, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hcancel, hsq]; ring

private lemma dysonScale_conj_quadDiffOp_neg {ψ : ℂ → ℂ} (hψ : ContDiff ℂ 2 ψ) (c : ℂ) (θ : ℝ)
    (z : ℂ) :
    dysonScale θ (quadDiffOp c (dysonScale (-θ) ψ)) z =
      quadDiffOp (c * Complex.exp (2 * Complex.I * ((-θ : ℝ) : ℂ))) ψ z := by
  simpa only [neg_neg] using dysonScale_conj_quadDiffOp hψ c (-θ) z

private lemma sixthRootOmega_zpow_mul_cexp (m : ℤ) (c : ℝ) :
    sixthRootOmega ^ m * Complex.exp (2 * Complex.I * ((c * Real.pi : ℝ) : ℂ)) =
      Complex.exp (((m : ℂ) / 3 + 2 * (c : ℂ)) * (Real.pi * Complex.I)) := by
  rw [sixthRootOmega_def, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Positive-branch `a`-channel Dyson map (`\theta = 4\pi/3`) conjugates
`\sqrt{3}\omega^4 \hat{p}^2` to the Hermitian operator `\sqrt{3}\hat{p}^2`. -/
theorem dysonScale_channel_a_plus {ψ : ℂ → ℂ} (hψ : ContDiff ℂ 2 ψ) (z : ℂ) :
    dysonScale (-(4 / 3 * Real.pi))
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega ^ (4 : ℤ))
          (dysonScale (4 / 3 * Real.pi) ψ)) z =
      quadDiffOp (√3 : ℂ) ψ z := by
  rw [dysonScale_conj_quadDiffOp hψ, mul_assoc, sixthRootOmega_zpow_mul_cexp 4 (4 / 3),
    show ((4 : ℤ) / 3 + 2 * ((4 / 3 : ℝ) : ℂ)) * (Real.pi * Complex.I) =
      (2 : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Negative-branch `a`-channel Dyson map (`\theta = -4\pi/3`) conjugates
`\sqrt{3}\omega^{-4} \hat{p}^2` to the Hermitian operator `\sqrt{3}\hat{p}^2`. -/
theorem dysonScale_channel_a_minus {ψ : ℂ → ℂ} (hψ : ContDiff ℂ 2 ψ) (z : ℂ) :
    dysonScale (4 / 3 * Real.pi)
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega ^ (-4 : ℤ))
          (dysonScale (-(4 / 3 * Real.pi)) ψ)) z =
      quadDiffOp (√3 : ℂ) ψ z := by
  rw [dysonScale_conj_quadDiffOp_neg hψ, mul_assoc,
    show -(4 / 3 * Real.pi) = -(4 / 3) * Real.pi by ring,
    sixthRootOmega_zpow_mul_cexp (-4) (-(4 / 3)),
    show ((-4 : ℤ) / 3 + 2 * ((-(4 / 3) : ℝ) : ℂ)) * (Real.pi * Complex.I) =
      -((2 : ℕ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
    Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one, mul_one]

/-- Printed positive-branch `b`-channel angle (`\theta = -2\pi/3`) maps `\sqrt{3}\omega \hat{p}^2`
to `-\sqrt{3}\hat{p}^2`. -/
theorem dysonScale_channel_b_printed_plus {ψ : ℂ → ℂ} (hψ : ContDiff ℂ 2 ψ) (z : ℂ) :
    dysonScale (2 / 3 * Real.pi)
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega)
          (dysonScale (-(2 / 3 * Real.pi)) ψ)) z =
      quadDiffOp (-(√3 : ℂ)) ψ z := by
  rw [dysonScale_conj_quadDiffOp_neg hψ, mul_assoc, ← zpow_one sixthRootOmega,
    show -(2 / 3 * Real.pi) = -(2 / 3) * Real.pi by ring,
    sixthRootOmega_zpow_mul_cexp 1 (-(2 / 3)),
    show ((1 : ℤ) / 3 + 2 * ((-(2 / 3) : ℝ) : ℂ)) * (Real.pi * Complex.I) =
      -(Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]

/-- Printed negative-branch `b`-channel angle (`\theta = 2\pi/3`) maps
`\sqrt{3}\omega^{-1} \hat{p}^2` to `-\sqrt{3}\hat{p}^2`. -/
theorem dysonScale_channel_b_printed_minus {ψ : ℂ → ℂ} (hψ : ContDiff ℂ 2 ψ) (z : ℂ) :
    dysonScale (-(2 / 3 * Real.pi))
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega ^ (-1 : ℤ))
          (dysonScale (2 / 3 * Real.pi) ψ)) z =
      quadDiffOp (-(√3 : ℂ)) ψ z := by
  rw [dysonScale_conj_quadDiffOp hψ, mul_assoc, sixthRootOmega_zpow_mul_cexp (-1) (2 / 3),
    show ((-1 : ℤ) / 3 + 2 * ((2 / 3 : ℝ) : ℂ)) * (Real.pi * Complex.I) =
      Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I, mul_neg_one]

/-- Repaired positive-branch `b`-channel angle (`\theta = -\pi/6`) maps `\sqrt{3}\omega \hat{p}^2`
to `+\sqrt{3}\hat{p}^2`. -/
theorem dysonScale_channel_b_repaired_plus {ψ : ℂ → ℂ} (hψ : ContDiff ℂ 2 ψ) (z : ℂ) :
    dysonScale (1 / 6 * Real.pi)
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega)
          (dysonScale (-(1 / 6 * Real.pi)) ψ)) z =
      quadDiffOp (√3 : ℂ) ψ z := by
  rw [dysonScale_conj_quadDiffOp_neg hψ, mul_assoc, ← zpow_one sixthRootOmega,
    show -(1 / 6 * Real.pi) = -(1 / 6) * Real.pi by ring,
    sixthRootOmega_zpow_mul_cexp 1 (-(1 / 6)),
    show ((1 : ℤ) / 3 + 2 * ((-(1 / 6) : ℝ) : ℂ)) * (Real.pi * Complex.I) = 0 by push_cast; ring,
    Complex.exp_zero, mul_one]

/-- Repaired negative-branch `b`-channel angle (`\theta = \pi/6`) maps
`\sqrt{3}\omega^{-1} \hat{p}^2` to `+\sqrt{3}\hat{p}^2`. -/
theorem dysonScale_channel_b_repaired_minus {ψ : ℂ → ℂ} (hψ : ContDiff ℂ 2 ψ) (z : ℂ) :
    dysonScale (-(1 / 6 * Real.pi))
        (quadDiffOp ((√3 : ℂ) * sixthRootOmega ^ (-1 : ℤ))
          (dysonScale (1 / 6 * Real.pi) ψ)) z =
      quadDiffOp (√3 : ℂ) ψ z := by
  rw [dysonScale_conj_quadDiffOp hψ, mul_assoc, sixthRootOmega_zpow_mul_cexp (-1) (1 / 6),
    show ((-1 : ℤ) / 3 + 2 * ((1 / 6 : ℝ) : ℂ)) * (Real.pi * Complex.I) = 0 by push_cast; ring,
    Complex.exp_zero, mul_one]

private lemma twoModuli_bogomolny_integrand_master {w₀ β₀ β₁ : ℂ} {x : ℝ} {ab : Fin 2 → ℝ}
    {φ : ℝ → (Fin 2 → ℝ) → ℂ} (hβ₀ : β₀ ≠ 0) (hw₃ : w₀ ^ 3 = 1)
    (hφ : ∀ y : ℝ, φ y ab = Complex.log (typeIIRatio w₀ ((β₁ / β₀) *
      Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
      Complex.exp ((√3 : ℂ) * w₀⁻¹ * (y : ℂ)))))
    (hden : β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * w₀⁻¹) ≠ 0)
    (hslit : w₀ * (1 - 6 * β₀ * β₁ *
      Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) + ((√3 * x : ℝ) : ℂ) * w₀⁻¹) /
      (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * w₀⁻¹)) ^ 2) ∈ Complex.slitPlane) :
    (1 / 2 : ℂ) * (deriv (fun y ↦ φ y ab) x) ^ 2 -
      (Complex.exp (φ x ab) + (1 / 2 : ℂ) * Complex.exp (-2 * φ x ab) - (3 / 2 : ℂ) * w₀) =
      0 := by
  have hfn := funext hφ; rw [hfn, hφ x]
  have hexp : (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
      Complex.exp ((√3 : ℂ) * w₀⁻¹ * (x : ℂ)) = (β₁ / β₀) *
        Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) + ((√3 * x : ℝ) : ℂ) * w₀⁻¹) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  refine typeIIRatio_bogomolny_eq_zero hw₃ ?_ ?_
  · rw [hexp]; exact (typeIIBetaDen_ne_iff hβ₀).mp hden
  · simp only [typeIIRatio_apply, hexp, ← typeIIBetaRatio_eq hβ₀]; exact hslit

/-- Pointwise vanishing of the vacuum-normalized printed reduced-potential integrand for
`\phi_2^+(x, a, b)` off the pole locus and branch cut. -/
theorem printedReducedPotentialIntegrand_phiComplexTwoModuliPlus {β₀ β₁ : ℂ} {x : ℝ}
    {ab : Fin 2 → ℝ} (hβ₀ : β₀ ≠ 0)
    (hden : β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) ≠ 0)
    (hslit : sixthRootOmega ^ (-2 : ℤ) *
      (1 - 6 * β₀ * β₁ *
        Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) /
        (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) ^ 2) ∈ Complex.slitPlane) :
    (1 / 2 : ℂ) * (deriv (fun y ↦ phiComplexTwoModuliPlus β₀ β₁ y ab) x) ^ 2 -
      (Complex.exp (phiComplexTwoModuliPlus β₀ β₁ x ab) +
        (1 / 2 : ℂ) * Complex.exp (-2 * phiComplexTwoModuliPlus β₀ β₁ x ab) -
        (3 / 2 : ℂ) * sixthRootOmega ^ (-2 : ℤ)) = 0 := by
  have hw_inv : (sixthRootOmega ^ (-2 : ℤ))⁻¹ = sixthRootOmega ^ (2 : ℤ) := by
    rw [zpow_neg, inv_inv]
  exact twoModuli_bogomolny_integrand_master hβ₀ sixthRootOmega_zpow_neg_two_pow_three
    (fun y ↦ by rw [hw_inv, phiComplexTwoModuliPlus_eq_phiComplexOnePlus hβ₀,
      phiComplexOnePlus_apply, zero_mul, zero_add, ← typeIIRatio_apply])
    (by rwa [hw_inv]) (by rwa [hw_inv])

/-- Pointwise vanishing of the vacuum-normalized printed reduced-potential integrand for
`\phi_2^-(x, a, b)` off the pole locus and branch cut. -/
theorem printedReducedPotentialIntegrand_phiComplexTwoModuliMinus {β₀ β₁ : ℂ} {x : ℝ}
    {ab : Fin 2 → ℝ} (hβ₀ : β₀ ≠ 0)
    (hden : β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) ≠ 0)
    (hslit : sixthRootOmega ^ (2 : ℤ) *
      (1 - 6 * β₀ * β₁ *
        Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) /
        (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) ^ 2) ∈ Complex.slitPlane) :
    (1 / 2 : ℂ) * (deriv (fun y ↦ phiComplexTwoModuliMinus β₀ β₁ y ab) x) ^ 2 -
      (Complex.exp (phiComplexTwoModuliMinus β₀ β₁ x ab) +
        (1 / 2 : ℂ) * Complex.exp (-2 * phiComplexTwoModuliMinus β₀ β₁ x ab) -
        (3 / 2 : ℂ) * sixthRootOmega ^ (2 : ℤ)) = 0 := by
  have hw_inv : (sixthRootOmega ^ (2 : ℤ))⁻¹ = sixthRootOmega ^ (-2 : ℤ) := by rw [zpow_neg]
  exact twoModuli_bogomolny_integrand_master hβ₀ sixthRootOmega_zpow_two_pow_three
    (fun y ↦ by rw [hw_inv, phiComplexTwoModuliMinus_eq_phiComplexOneMinus hβ₀,
      phiComplexOneMinus_apply, zero_mul, zero_add, ← typeIIRatio_apply])
    (by rwa [hw_inv]) (by rwa [hw_inv])

private lemma printedReducedPotential_twoModuli_master {w₀ β₀ β₁ : ℂ} {ab : Fin 2 → ℝ}
    {φ : ℝ → (Fin 2 → ℝ) → ℂ} (hβ₀ : β₀ ≠ 0) (hw₃ : w₀ ^ 3 = 1) (hw_im : w₀.im ≠ 0)
    (hre : w₀⁻¹.re = -1 / 2)
    (hφ : ∀ y : ℝ, φ y ab = Complex.log (typeIIRatio w₀ ((β₁ / β₀) *
      Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
      Complex.exp ((√3 : ℂ) * w₀⁻¹ * (y : ℂ)))))
    (hden : ∀ x : ℝ, β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * w₀⁻¹) ≠ 0) :
    printedReducedPotential 2
      (fun z ↦ Complex.exp z + (1 / 2 : ℂ) * Complex.exp (-2 * z) - (3 / 2 : ℂ) * w₀)
      φ ab = 0 := by
  rw [printedReducedPotential_apply]
  have hre' : ((√3 : ℂ) * w₀⁻¹).re = -(√3 / 2) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    ring
  have h1 : ∀ x : ℝ, (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
      Complex.exp (((√3 : ℂ) * w₀⁻¹) * (x : ℂ)) + 1 ≠ 0 := fun x ↦ by
    have hexp : (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
        Complex.exp (((√3 : ℂ) * w₀⁻¹) * (x : ℂ)) = (β₁ / β₀) *
          Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) + ((√3 * x : ℝ) : ℂ) * w₀⁻¹) := by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hexp, add_comm]; exact (typeIIBetaDen_ne_iff hβ₀).mp (hden x)
  have hae_zero : ∀ᵐ x : ℝ ∂volume,
      (1 / 2 : ℂ) * (deriv (fun y ↦ φ y ab) x) ^ 2 -
        (Complex.exp (φ x ab) + (1 / 2 : ℂ) * Complex.exp (-2 * φ x ab) - (3 / 2 : ℂ) * w₀) =
        0 := by
    filter_upwards [ae_slitPlane_typeIIRatio hw_im hre' h1] with x hx
    rw [funext hφ, hφ x]
    exact typeIIRatio_bogomolny_eq_zero hw₃ (by rw [add_comm]; exact h1 x) hx
  rw [integral_congr_ae hae_zero, integral_zero]

/-- Vanishing of the vacuum-normalized printed reduced potential on `\phi_2^+(x, a, b)`. -/
theorem printedReducedPotential_phiComplexTwoModuliPlus_eq_zero {β₀ β₁ : ℂ} {ab : Fin 2 → ℝ}
    (hβ₀ : β₀ ≠ 0)
    (hden : ∀ x : ℝ, β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) ≠ 0) :
    printedReducedPotential 2
      (fun z ↦ Complex.exp z + (1 / 2 : ℂ) * Complex.exp (-2 * z) -
        (3 / 2 : ℂ) * sixthRootOmega ^ (-2 : ℤ))
      (phiComplexTwoModuliPlus β₀ β₁) ab = 0 := by
  have hw_inv : (sixthRootOmega ^ (-2 : ℤ))⁻¹ = sixthRootOmega ^ (2 : ℤ) := by
    rw [zpow_neg, inv_inv]
  refine printedReducedPotential_twoModuli_master hβ₀ sixthRootOmega_zpow_neg_two_pow_three ?_
    (by rw [hw_inv, sixthRootOmega_zpow_two_re]) ?_ (fun x ↦ by rw [hw_inv]; exact hden x)
  · rw [sixthRootOmega_zpow_neg_two_im]; exact neg_ne_zero.mpr (by positivity)
  · intro y; rw [hw_inv, phiComplexTwoModuliPlus_eq_phiComplexOnePlus hβ₀,
      phiComplexOnePlus_apply, zero_mul, zero_add, ← typeIIRatio_apply]

/-- Vanishing of the vacuum-normalized printed reduced potential on `\phi_2^-(x, a, b)`. -/
theorem printedReducedPotential_phiComplexTwoModuliMinus_eq_zero {β₀ β₁ : ℂ} {ab : Fin 2 → ℝ}
    (hβ₀ : β₀ ≠ 0)
    (hden : ∀ x : ℝ, β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) ≠ 0) :
    printedReducedPotential 2
      (fun z ↦ Complex.exp z + (1 / 2 : ℂ) * Complex.exp (-2 * z) -
        (3 / 2 : ℂ) * sixthRootOmega ^ (2 : ℤ))
      (phiComplexTwoModuliMinus β₀ β₁) ab = 0 := by
  have hw_inv : (sixthRootOmega ^ (2 : ℤ))⁻¹ = sixthRootOmega ^ (-2 : ℤ) := by rw [zpow_neg]
  refine printedReducedPotential_twoModuli_master hβ₀ sixthRootOmega_zpow_two_pow_three ?_
    (by rw [hw_inv, sixthRootOmega_zpow_neg_two_re]) ?_ (fun x ↦ by rw [hw_inv]; exact hden x)
  · rw [sixthRootOmega_zpow_two_im]; positivity
  · intro y; rw [hw_inv, phiComplexTwoModuliMinus_eq_phiComplexOneMinus hβ₀,
      phiComplexOneMinus_apply, zero_mul, zero_add, ← typeIIRatio_apply]

end Papers.arxiv_2208_03199
