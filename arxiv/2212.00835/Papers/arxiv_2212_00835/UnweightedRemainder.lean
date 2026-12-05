module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Canale, "Multipolar potentials and
   weighted Hardy inequalities", arXiv:2212.00835, https://arxiv.org/abs/2212.00835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00835.Defs
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.Sobolev.Hardy.Hilbert
import PaperLib.Analysis.Sobolev.Hardy.Operator
import PaperLib.Analysis.Sobolev.WeightedSpace.GroundState
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unweighted Multipolar Remainder, Cazacu–Zuazua Inequality, and `L¹_loc` Field Estimates

Develops the unweighted single-pole radial divergence and Cazacu–Zuazua multipolar Hardy remainder
identities on `W1p volume (⊤ : Opens E) 2` for `3 ≤ Module.finrank ℝ E`, together with the
`L¹_loc` Cauchy–Schwarz and classical Hardy estimates for Canale's multipolar vector field `F`, its
directional derivatives `∂_j F_j`, and its divergence from Section 2 of A. Canale, *Multipolar
potentials and weighted Hardy inequalities* (`arXiv:2212.00835v1`).

## Main declarations

* `Papers.arxiv_2212_00835.w1pIntegralValueSqDivNormSubSqLe`,
  `Papers.arxiv_2212_00835.w1pIntegralTwoMulValueInnerGradientRadialEq`:
  unweighted single-pole Hardy inequality and exact radial divergence identity on `W1p volume ⊤ 2`.
* `Papers.arxiv_2212_00835.w1pIntegralNormGradientSqEqMultipolarRemainder`,
  `Papers.arxiv_2212_00835.w1pIntegralMultipolarPotentialMulValueSqLe`:
  unweighted multipolar integral remainder identity and Cazacu–Zuazua inequality.
* `Papers.arxiv_2212_00835.multipolarFieldCoordDeriv`,
  `Papers.arxiv_2212_00835.multipolarFieldDiv`,
  `Papers.arxiv_2212_00835.integral_abs_multipolarField_inner_le`,
  `Papers.arxiv_2212_00835.locallyIntegrable_multipolarField`,
  `Papers.arxiv_2212_00835.locallyIntegrable_multipolarField_div_norm_sub`,
  `Papers.arxiv_2212_00835.integral_abs_multipolarFieldCoordDeriv_le`,
  `Papers.arxiv_2212_00835.locallyIntegrable_multipolarFieldCoordDeriv`,
  `Papers.arxiv_2212_00835.locallyIntegrable_multipolarFieldDiv`:
  quantitative compact-set and `L¹_loc` estimates for `F_j`, `∂_j F_j`, and `div F`.

## Source correspondence

* `main.tex` (`arXiv:2212.00835v1`, Section 2):
  * Cazacu–Zuazua single-pole Hardy background (`L114–120`, `L182–188`, `L407–442`):
    `w1pIntegralValueSqDivNormSubSqLe`, `w1pIntegralMultipolarPotentialMulValueSqLe`.
  * Local `L¹_loc` bounds for `F_j` and `∂_j F_j` (`L403–443`):
    `integral_abs_multipolarField_inner_le`, `locallyIntegrable_multipolarField`,
    `multipolarFieldCoordDeriv`, `integral_abs_multipolarFieldCoordDeriv_le`,
    `locallyIntegrable_multipolarFieldCoordDeriv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_00835

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### Unweighted single-pole Hardy and Cazacu–Zuazua remainder identities -/

section CazacuZuazua

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- In dimension `3 ≤ Module.finrank ℝ E`, `W1p.value u / ‖· - x₀‖ ∈ L²(E, volume)` for
`u : W1p volume (⊤ : Opens E) 2`. -/
theorem w1pMemLpValueDivNormSubTop (hn : 3 ≤ Module.finrank ℝ E) (x₀ : E)
    (u : W1p volume (⊤ : Opens E) 2) :
    MemLp (fun x ↦ W1p.value u x / ‖x - x₀‖) 2 volume := by
  have hu0 : u ∈ w1p0Submodule volume ⊤ 2 :=
    W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u
  have h2lt : (2 : ℝ≥0∞).toReal < Module.finrank ℝ E := by
    simp only [ENNReal.toReal_ofNat]; exact_mod_cast hn
  exact (W1p.memLp_value_div_norm_sub x₀ ENNReal.ofNat_ne_top h2lt hu0).mono_measure (by simp)

/-- In dimension `3 ≤ Module.finrank ℝ E`, `W1p.value u ^ 2 / ‖· - x₀‖ ^ 2 ∈ L¹(E, volume)`. -/
theorem w1pIntegrableValueSqDivNormSubSq (hn : 3 ≤ Module.finrank ℝ E) (x₀ : E)
    (u : W1p volume (⊤ : Opens E) 2) :
    Integrable (fun x ↦ W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2) volume := by
  simpa only [div_pow] using (w1pMemLpValueDivNormSubTop hn x₀ u).integrable_sq

/-- Sharp whole-space single-pole `L²` Hardy inequality on `W1p volume (⊤ : Opens E) 2`. -/
theorem w1pIntegralValueSqDivNormSubSqLe (hn : 3 ≤ Module.finrank ℝ E) (x₀ : E)
    (u : W1p volume (⊤ : Opens E) 2) :
    (∫ x, W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2 ∂volume) ≤
      4 / ((Module.finrank ℝ E : ℝ) - 2) ^ 2 * ∫ x, ‖W1p.gradient u x‖ ^ 2 ∂volume := by
  have hu0 : u ∈ w1p0Submodule volume ⊤ 2 :=
    W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u
  have hrem := W1p.integral_norm_gradient_sq_sub_eq_remainder x₀ hn hu0
  simp only [Opens.coe_top, Measure.restrict_univ, div_pow] at hrem
  have hrhs_nn : 0 ≤ ∫ x, ‖W1p.gradient u x +
      (((Module.finrank ℝ E : ℝ) - 2) / 2 * (W1p.value u x / ‖x - x₀‖ ^ 2)) •
        (x - x₀)‖ ^ 2 ∂volume := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_pos : 0 < (Module.finrank ℝ E : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  have hmul : (((Module.finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
      (∫ x, W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2 ∂volume) ≤
      ∫ x, ‖W1p.gradient u x‖ ^ 2 ∂volume := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hsub_pos)]
  nlinarith

private lemma w1pMemLpValueSmulInvNormSubSqSmul (hn : 3 ≤ Module.finrank ℝ E) (x₀ : E)
    (u : W1p volume (⊤ : Opens E) 2) :
    MemLp (fun x ↦ W1p.value u x • ((‖x - x₀‖ ^ 2)⁻¹ • (x - x₀))) 2 volume := by
  have hm_val : AEStronglyMeasurable (W1p.value u) volume :=
    (Lp.aestronglyMeasurable (W1p.value u)).mono_measure (by simp)
  have hm_rad : Measurable (fun x : E ↦ (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)) :=
    (((continuous_id.sub continuous_const).norm.pow 2).measurable.inv).smul
      (continuous_id.sub continuous_const).measurable
  refine MemLp.of_le_mul (c := 1) (w1pMemLpValueDivNormSubTop hn x₀ u)
    (hm_val.smul hm_rad.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [one_mul, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), Real.norm_eq_abs]
  by_cases hx : x = x₀
  · subst hx; simp
  · have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
    rw [abs_div, abs_of_pos hp]; field_simp [hp.ne']; exact le_rfl

/-- Integrability of the unweighted radial divergence pairing
`2 * u(x) * ⟪∇u(x), (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ` on `W1p volume (⊤ : Opens E) 2`. -/
theorem w1pIntegrableTwoMulValueInnerGradientRadial (hn : 3 ≤ Module.finrank ℝ E) (x₀ : E)
    (u : W1p volume (⊤ : Opens E) 2) :
    Integrable
      (fun x ↦ 2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ)
      volume := by
  set Z : E → E := fun x ↦ W1p.value u x • ((‖x - x₀‖ ^ 2)⁻¹ • (x - x₀))
  have hg : MemLp (W1p.gradient u) 2 volume :=
    (Lp.memLp (W1p.gradient u)).mono_measure (by simp)
  have hZ : MemLp Z 2 volume := w1pMemLpValueSmulInvNormSubSqSmul hn x₀ u
  have hdom : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2 + ‖Z x‖ ^ 2) volume :=
    (hg.integrable_norm_pow two_ne_zero).add (hZ.integrable_norm_pow two_ne_zero)
  have hm : AEStronglyMeasurable
      (fun x ↦ 2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ) volume := by
    have heq : (fun x ↦ 2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ) =
        fun x ↦ 2 * ⟪W1p.gradient u x, Z x⟫_ℝ := by
      ext x; simp only [Z, real_inner_smul_right]; ring
    rw [heq]
    exact aestronglyMeasurable_const.mul (hg.aestronglyMeasurable.inner hZ.aestronglyMeasurable)
  refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
  have heq : 2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ =
      2 * ⟪W1p.gradient u x, Z x⟫_ℝ := by simp only [Z, real_inner_smul_right]; ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hcs : |⟪W1p.gradient u x, Z x⟫_ℝ| ≤ ‖W1p.gradient u x‖ * ‖Z x‖ :=
    abs_real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖W1p.gradient u x‖ - ‖Z x‖)]

/-- Exact unweighted single-pole radial divergence identity on `W1p volume (⊤ : Opens E) 2` for
`3 ≤ Module.finrank ℝ E`. -/
theorem w1pIntegralTwoMulValueInnerGradientRadialEq (hn : 3 ≤ Module.finrank ℝ E) (x₀ : E)
    (u : W1p volume (⊤ : Opens E) 2) :
    (∫ x, 2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ ∂volume) =
      -((Module.finrank ℝ E : ℝ) - 2) *
        ∫ x, W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2 ∂volume := by
  have hu0 : u ∈ w1p0Submodule volume ⊤ 2 :=
    W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u
  have hrem := W1p.integral_norm_gradient_sq_sub_eq_remainder x₀ hn hu0
  simp only [Opens.coe_top, Measure.restrict_univ, div_pow] at hrem
  set α : ℝ := ((Module.finrank ℝ E : ℝ) - 2) / 2
  have hα : 0 < α := by
    have h3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    dsimp [α]; linarith
  have hexpand : ∀ x : E,
      ‖W1p.gradient u x + (α * (W1p.value u x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖ ^ 2 =
        ‖W1p.gradient u x‖ ^ 2 +
          α * (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ) +
          α ^ 2 * (W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2) := by
    intro x
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hx : x = x₀
    · subst hx; simp
    · have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      field_simp [hp.ne']
  have hi_g : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2) volume :=
    ((Lp.memLp (W1p.gradient u)).mono_measure (by simp)).integrable_norm_pow two_ne_zero
  have hi_ip := w1pIntegrableTwoMulValueInnerGradientRadial hn x₀ u
  have hi_sq := w1pIntegrableValueSqDivNormSubSq hn x₀ u
  simp_rw [hexpand] at hrem
  rw [integral_add
      (f := fun x ↦ ‖W1p.gradient u x‖ ^ 2 +
        α * (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ))
      (g := fun x ↦ α ^ 2 * (W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2))
      (hi_g.add (hi_ip.const_mul α)) (hi_sq.const_mul (α ^ 2)),
    integral_add (f := fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (g := fun x ↦ α * (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ))
      hi_g (hi_ip.const_mul α),
    integral_const_mul, integral_const_mul] at hrem
  have hlin : α *
      (∫ x, 2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ ∂volume) =
      α * (-((Module.finrank ℝ E : ℝ) - 2) *
        ∫ x, W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2 ∂volume) := by dsimp [α] at hrem ⊢; linarith
  exact mul_left_cancel₀ hα.ne' hlin

/-- Integrability of `multipolarPotential a * (W1p.value u) ^ 2` on `W1p volume (⊤ : Opens E) 2`.
-/
theorem w1pIntegrableMultipolarPotentialMulValueSq (hn : 3 ≤ Module.finrank ℝ E)
    {n : ℕ} (a : Fin n → E) (u : W1p volume (⊤ : Opens E) 2) :
    Integrable (fun x ↦ multipolarPotential a x * W1p.value u x ^ 2) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  have hdom : Integrable
      (fun x ↦ ∑ i : Fin n, 2 * ((n : ℝ) - 1) * (W1p.value u x ^ 2 / ‖x - a i‖ ^ 2)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (w1pIntegrableValueSqDivNormSubSq hn (a i) u).const_mul _
  have hm_val : AEStronglyMeasurable (W1p.value u) volume :=
    (Lp.aestronglyMeasurable (W1p.value u)).mono_measure (by simp)
  have hm : AEStronglyMeasurable (fun x ↦ multipolarPotential a x * W1p.value u x ^ 2) volume :=
    (measurable_multipolarPotential a).aestronglyMeasurable.mul (hm_val.pow 2)
  refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))]
  calc multipolarPotential a x * W1p.value u x ^ 2
      ≤ (2 * ((n : ℝ) - 1) * ∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) * W1p.value u x ^ 2 :=
        mul_le_mul_of_nonneg_right (multipolarPotential_le_two_mul_pred_sum_inv_sq a x)
          (sq_nonneg _)
    _ = ∑ i : Fin n, 2 * ((n : ℝ) - 1) * (W1p.value u x ^ 2 / ‖x - a i‖ ^ 2) := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma memLp_sum_finset {ι : Type*} (s : Finset ι) {f : ι → E → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine (h1.add h2).ae_eq (Eventually.of_forall fun x ↦ ?_)
      simp [Finset.sum_insert ha]

/-- Integrability of `‖W1p.gradient u - W1p.value u • multipolarLogGrad a β‖ ^ 2` on
`W1p volume (⊤ : Opens E) 2`. -/
theorem w1pIntegrableNormGradientSubMultipolarLogGradSq
    (hn : 3 ≤ Module.finrank ℝ E) {n : ℕ} (a : Fin n → E) (β : ℝ)
    (u : W1p volume (⊤ : Opens E) 2) :
    Integrable (fun x ↦ ‖W1p.gradient u x - W1p.value u x • multipolarLogGrad a β x‖ ^ 2)
      volume := by
  have hg : MemLp (W1p.gradient u) 2 volume := (Lp.memLp (W1p.gradient u)).mono_measure (by simp)
  have hsum : MemLp (fun x ↦ ∑ i : Fin n,
      β • (W1p.value u x • ((‖x - a i‖ ^ 2)⁻¹ • (x - a i)))) 2 volume :=
    memLp_sum_finset Finset.univ fun i _ ↦
      (w1pMemLpValueSmulInvNormSubSqSmul hn (a i) u).const_smul β
  have hG : MemLp (fun x ↦ W1p.value u x • multipolarLogGrad a β x) 2 volume := by
    refine hsum.neg.ae_eq (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.neg_apply, multipolarLogGrad_def, smul_neg, neg_inj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul, div_eq_mul_inv]; congr 1; ring
  exact (hg.sub hG).integrable_norm_pow two_ne_zero

/-- Parametric unweighted multipolar integral remainder identity on `W1p volume (⊤ : Opens E) 2`.
-/
theorem w1pIntegralNormGradientSqEqMultipolarRemainder (hn : 3 ≤ Module.finrank ℝ E)
    {n : ℕ} (a : Fin n → E) (β : ℝ) (u : W1p volume (⊤ : Opens E) 2) :
    (∫ x, ‖W1p.gradient u x‖ ^ 2 ∂volume) =
      (∫ x, ‖W1p.gradient u x - W1p.value u x • multipolarLogGrad a β x‖ ^ 2 ∂volume) +
        (β * ((Module.finrank ℝ E : ℝ) - 2) - (n : ℝ) * β ^ 2) *
          (∑ i : Fin n, ∫ x, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2 ∂volume) +
        β ^ 2 * ∫ x, multipolarPotential a x * W1p.value u x ^ 2 ∂volume := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hn)
  have hae : ∀ᵐ x ∂(volume : Measure E), x ∉ Set.range a :=
    compl_mem_ae_iff.mpr ((Set.finite_range a).countable.measure_zero volume)
  have hpt : (fun x ↦ ‖W1p.gradient u x - W1p.value u x • multipolarLogGrad a β x‖ ^ 2) =ᵐ[volume]
      fun x ↦ ‖W1p.gradient u x‖ ^ 2 +
        (∑ i : Fin n, β *
          (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) +
        ((n : ℝ) * β ^ 2 * (∑ i : Fin n, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2) -
          β ^ 2 * (multipolarPotential a x * W1p.value u x ^ 2)) := by
    filter_upwards [hae] with x hx
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_multipolarLogGrad_sq_eq a β hx, multipolarLogGrad_def, smul_neg, inner_neg_right,
      real_inner_smul_right, inner_sum]
    have hip : 2 * (W1p.value u x *
          ∑ i : Fin n, ⟪W1p.gradient u x, (β / ‖x - a i‖ ^ 2) • (x - a i)⟫_ℝ) =
        ∑ i : Fin n, β *
          (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, div_eq_mul_inv]; ring
    have h1 : W1p.value u x ^ 2 * (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) =
        ∑ i : Fin n, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (div_eq_mul_inv _ _).symm
    have hsq : W1p.value u x ^ 2 *
          ((n : ℝ) * β ^ 2 * (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) -
            β ^ 2 * multipolarPotential a x) =
        (n : ℝ) * β ^ 2 * (∑ i : Fin n, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2) -
          β ^ 2 * (multipolarPotential a x * W1p.value u x ^ 2) := by
      calc W1p.value u x ^ 2 *
              ((n : ℝ) * β ^ 2 * (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) -
                β ^ 2 * multipolarPotential a x)
          = (n : ℝ) * β ^ 2 * (W1p.value u x ^ 2 * ∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) -
              β ^ 2 * (multipolarPotential a x * W1p.value u x ^ 2) := by ring
        _ = (n : ℝ) * β ^ 2 * (∑ i : Fin n, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2) -
              β ^ 2 * (multipolarPotential a x * W1p.value u x ^ 2) := by rw [h1]
    linarith [hip, hsq]
  have hi_g : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2) volume :=
    ((Lp.memLp (W1p.gradient u)).mono_measure (by simp)).integrable_norm_pow two_ne_zero
  have hi_ip : Integrable (fun x ↦ ∑ i : Fin n, β *
      (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (w1pIntegrableTwoMulValueInnerGradientRadial hn (a i) u).const_mul β
  have hi_sum_sq : Integrable (fun x ↦ ∑ i : Fin n, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ w1pIntegrableValueSqDivNormSubSq hn (a i) u
  have hi_pot : Integrable (fun x ↦ multipolarPotential a x * W1p.value u x ^ 2) volume :=
    w1pIntegrableMultipolarPotentialMulValueSq hn a u
  have hrem_int := integral_congr_ae hpt
  rw [integral_add
      (f := fun x ↦ ‖W1p.gradient u x‖ ^ 2 + ∑ i : Fin n, β *
        (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ))
      (g := fun x ↦ (n : ℝ) * β ^ 2 * (∑ i : Fin n, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2) -
        β ^ 2 * (multipolarPotential a x * W1p.value u x ^ 2))
      (hi_g.add hi_ip)
      ((hi_sum_sq.const_mul ((n : ℝ) * β ^ 2)).sub (hi_pot.const_mul (β ^ 2))),
    integral_add (f := fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (g := fun x ↦ ∑ i : Fin n, β *
        (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ))
      hi_g hi_ip,
    integral_sub (f := fun x ↦ (n : ℝ) * β ^ 2 * ∑ i : Fin n, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2)
      (g := fun x ↦ β ^ 2 * (multipolarPotential a x * W1p.value u x ^ 2))
      (hi_sum_sq.const_mul ((n : ℝ) * β ^ 2)) (hi_pot.const_mul (β ^ 2)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦
      (w1pIntegrableTwoMulValueInnerGradientRadial hn (a i) u).const_mul β),
    integral_finsetSum Finset.univ (fun i _ ↦
      w1pIntegrableValueSqDivNormSubSq hn (a i) u)] at hrem_int
  have hip_eval :
      (∑ i : Fin n, ∫ x, β *
          (2 * W1p.value u x * ⟪W1p.gradient u x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ) ∂volume) =
        -(β * ((Module.finrank ℝ E : ℝ) - 2)) *
          ∑ i : Fin n, ∫ x, W1p.value u x ^ 2 / ‖x - a i‖ ^ 2 ∂volume := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, w1pIntegralTwoMulValueInnerGradientRadialEq hn (a i) u]; ring
  rw [hip_eval] at hrem_int; linarith

/-- Cazacu–Zuazua unweighted multipolar Hardy inequality on `W1p volume (⊤ : Opens E) 2`. -/
theorem w1pIntegralMultipolarPotentialMulValueSqLe (hn : 3 ≤ Module.finrank ℝ E)
    {n : ℕ} (hpoles : 1 ≤ n) (a : Fin n → E) (u : W1p volume (⊤ : Opens E) 2) :
    ((Module.finrank ℝ E : ℝ) - 2) ^ 2 / (n : ℝ) ^ 2 *
        (∫ x, multipolarPotential a x * W1p.value u x ^ 2 ∂volume) ≤
      ∫ x, ‖W1p.gradient u x‖ ^ 2 ∂volume := by
  set β : ℝ := ((Module.finrank ℝ E : ℝ) - 2) / (n : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrem := w1pIntegralNormGradientSqEqMultipolarRemainder hn a β u
  have hcancel : β * ((Module.finrank ℝ E : ℝ) - 2) - (n : ℝ) * β ^ 2 = 0 := by
    dsimp [β]; field_simp [hn0]; ring
  have hβ_sq : β ^ 2 = ((Module.finrank ℝ E : ℝ) - 2) ^ 2 / (n : ℝ) ^ 2 := by
    dsimp [β]; rw [div_pow]
  have hnonneg : 0 ≤ ∫ x, ‖W1p.gradient u x - W1p.value u x • multipolarLogGrad a β x‖ ^ 2
      ∂volume := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hcancel, zero_mul, add_zero, hβ_sq] at hrem; linarith

end CazacuZuazua

/-! ### Canale `L¹_loc` estimates for `multipolarField`, `∂_j F_j`, and `div F` -/

section FieldLocalIntegrability

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma aestronglyMeasurable_finsetSum {F : Type*} [NormedAddCommGroup F] {ν : Measure E}
    {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) ν) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : E ↦ (0 : F)) ν)
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine (h1.add h2).congr (Eventually.of_forall fun x ↦ ?_)
      simp [Finset.sum_insert ha]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_abs_mul_of_memLp_two {μ : Measure E} {f g : E → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ |f x * g x|) μ := by
  refine ((hf.integrable_sq.add hg.integrable_sq).const_mul (2 : ℝ)⁻¹).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).norm (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integral_abs_mul_le_sqrt_integral_sq {μ : Measure E} {f g : E → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x * g x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  set u : Lp ℝ 2 μ := hf.norm.toLp (fun x ↦ ‖f x‖)
  set v : Lp ℝ 2 μ := hg.norm.toLp (fun x ↦ ‖g x‖)
  have heq_int : ∫ x, |f x * g x| ∂μ = ⟪u, v⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    ring
  have hnu : ‖u‖ = √(∫ x, f x ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg u), ← Lp.integral_norm_sq_eq_norm_sq u]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, sq_abs]
  have hnv : ‖v‖ = √(∫ x, g x ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Lp.integral_norm_sq_eq_norm_sq v]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hg.norm.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, sq_abs]
  calc ∫ x, |f x * g x| ∂μ = ⟪u, v⟫_ℝ := heq_int
    _ ≤ |⟪u, v⟫_ℝ| := le_abs_self _
    _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ = √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by rw [hnu, hnv]

private lemma memLp_sqrt_mu_on_compact {μ : E → ℝ}
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {K : Set E} (hK : IsCompact K) :
    MemLp (fun x ↦ √(μ x)) 2 (volume.restrict K) :=
  isLocallyMemLpOn_top_iff.mp hμ_sqrt.isLocallyMemLpOn K hK

/-- Under `μ ≥ 0` a.e. and `√μ ∈ W^{1,2}_loc(E)`, `μ` itself is locally integrable on `E`. -/
theorem locallyIntegrable_of_memW1pLoc_sqrt {μ : E → ℝ} (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) :
    LocallyIntegrable μ volume := by
  rw [← isLocallyMemLpOn_one_top_iff, isLocallyMemLpOn_top_iff]
  intro K hK; rw [memLp_one_iff_integrable]
  exact ((memLp_sqrt_mu_on_compact hμ_sqrt hK).integrable_sq).congr
    ((ae_restrict_of_ae hμ_nn).mono fun _ h ↦ Real.sq_sqrt h)

private lemma memLp_sqrt_div_norm_on_compact (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {K : Set E} (hK : IsCompact K)
    (x₀ : E) :
    MemLp (fun x ↦ √(μ x) / ‖x - x₀‖) 2 (volume.restrict K) := by
  have hm : AEStronglyMeasurable (fun x ↦ √(μ x) / ‖x - x₀‖) (volume.restrict K) :=
    ((memLp_sqrt_mu_on_compact hμ_sqrt hK).aestronglyMeasurable.mul
      ((continuous_id.sub continuous_const).norm.measurable.inv.aestronglyMeasurable)).congr
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hloc := (locallyIntegrable_div_norm_sub_sq_of_memW1pLoc_sqrt hμ_nn hμ_sqrt hdim
    x₀).integrableOn_isCompact hK
  refine hloc.congr_fun_ae ((ae_restrict_of_ae hμ_nn).mono fun x hx ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hx]

private lemma integrable_mu_div_norm_sq_on_compact (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {K : Set E} (hK : IsCompact K)
    (x₀ : E) :
    Integrable (fun x ↦ μ x / ‖x - x₀‖ ^ 2) (volume.restrict K) :=
  (locallyIntegrable_div_norm_sub_sq_of_memW1pLoc_sqrt hμ_nn hμ_sqrt hdim x₀).integrableOn_isCompact
    hK

private lemma aestronglyMeasurable_multipolarField {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    {n : ℕ} (a : Fin n → E) (β : ℝ) {K : Set E} :
    AEStronglyMeasurable (multipolarField μ a β) (volume.restrict K) := by
  have heq : multipolarField μ a β = fun x ↦
      ∑ i : Fin n, (β * μ x / ‖x - a i‖ ^ 2) • (x - a i) :=
    funext (multipolarField_def μ a β)
  rw [heq]; refine aestronglyMeasurable_finsetSum Finset.univ fun i _ ↦ ?_
  exact (((aestronglyMeasurable_const.mul hμ_meas.aestronglyMeasurable.restrict).mul
    ((continuous_id.sub continuous_const).norm.pow 2).measurable.inv.aestronglyMeasurable
    ).congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).smul
    (continuous_id.sub continuous_const).measurable.aestronglyMeasurable

/-- Quantitative compact-set Cauchy–Schwarz + Hardy bound on `∫_K |⟪multipolarField μ a β x, e⟫|`
from Canale (`arXiv:2212.00835v1`, Section 2, `L412–418`). -/
theorem integral_abs_multipolarField_inner_le (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {n : ℕ} (a : Fin n → E) (β : ℝ)
    (e : E) {K : Set E} (hK : IsCompact K) :
    ∫ x in K, |⟪multipolarField μ a β x, e⟫_ℝ| ∂volume ≤
      |β| * ‖e‖ * ∑ i : Fin n,
        √(∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume) * √(∫ x in K, μ x ∂volume) := by
  have hm_sq : MemLp (fun x ↦ √(μ x)) 2 (volume.restrict K) := memLp_sqrt_mu_on_compact hμ_sqrt hK
  have hm_div : ∀ i : Fin n, MemLp (fun x ↦ √(μ x) / ‖x - a i‖) 2 (volume.restrict K) :=
    fun i ↦ memLp_sqrt_div_norm_on_compact hdim hμ_nn hμ_sqrt hK (a i)
  have hsum_int : Integrable (fun x ↦ ∑ i : Fin n, |β| * ‖e‖ *
      |(√(μ x) / ‖x - a i‖) * √(μ x)|) (volume.restrict K) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_abs_mul_of_memLp_two (hm_div i) hm_sq).const_mul (|β| * ‖e‖)
  have hpt : (fun x ↦ |⟪multipolarField μ a β x, e⟫_ℝ|) ≤ᵐ[volume.restrict K]
      fun x ↦ ∑ i : Fin n, |β| * ‖e‖ * |(√(μ x) / ‖x - a i‖) * √(μ x)| := by
    filter_upwards [ae_restrict_of_ae hμ_nn] with x hx
    have hnorm : |⟪multipolarField μ a β x, e⟫_ℝ| ≤ ∑ i : Fin n, |β| * ‖e‖ * (μ x / ‖x - a i‖) := by
      calc |⟪multipolarField μ a β x, e⟫_ℝ|
          ≤ ‖multipolarField μ a β x‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ (∑ i : Fin n, |β| * |μ x| / ‖x - a i‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right (norm_multipolarField_le μ a β x) (norm_nonneg _)
        _ = ∑ i : Fin n, |β| * ‖e‖ * (μ x / ‖x - a i‖) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_of_nonneg hx]; ring
    refine hnorm.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hsq : |(√(μ x) / ‖x - a i‖) * √(μ x)| = μ x / ‖x - a i‖ := by
      rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _),
        div_mul_eq_mul_div, Real.mul_self_sqrt hx]
    rw [hsq]
  have hm_lhs : Integrable (fun x ↦ |⟪multipolarField μ a β x, e⟫_ℝ|) (volume.restrict K) :=
    hsum_int.mono' (((aestronglyMeasurable_multipolarField hμ_meas a β).inner
      aestronglyMeasurable_const).norm.congr (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))
      (hpt.mono fun x hx ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hx)
  calc ∫ x in K, |⟪multipolarField μ a β x, e⟫_ℝ| ∂volume
      ≤ ∫ x in K, ∑ i : Fin n, |β| * ‖e‖ * |(√(μ x) / ‖x - a i‖) * √(μ x)| ∂volume :=
        integral_mono_ae hm_lhs hsum_int hpt
    _ = ∑ i : Fin n, |β| * ‖e‖ * ∫ x in K, |(√(μ x) / ‖x - a i‖) * √(μ x)| ∂volume := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          (integrable_abs_mul_of_memLp_two (hm_div i) hm_sq).const_mul (|β| * ‖e‖)]
        refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    _ ≤ ∑ i : Fin n, |β| * ‖e‖ * (√(∫ x in K, (√(μ x) / ‖x - a i‖) ^ 2 ∂volume) *
          √(∫ x in K, √(μ x) ^ 2 ∂volume)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (integral_abs_mul_le_sqrt_integral_sq (hm_div i) hm_sq) (by positivity)
    _ = |β| * ‖e‖ * ∑ i : Fin n,
          √(∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume) * √(∫ x in K, μ x ∂volume) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
        have h1 : ∫ x in K, (√(μ x) / ‖x - a i‖) ^ 2 ∂volume =
            ∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume :=
          integral_congr_ae ((ae_restrict_of_ae hμ_nn).mono fun x hx ↦ by
            dsimp only; rw [div_pow, Real.sq_sqrt hx])
        have h2 : ∫ x in K, √(μ x) ^ 2 ∂volume = ∫ x in K, μ x ∂volume :=
          integral_congr_ae ((ae_restrict_of_ae hμ_nn).mono fun x hx ↦ Real.sq_sqrt hx)
        rw [h1, h2]

/-- Under `3 ≤ Module.finrank ℝ E`, `μ ≥ 0` a.e., and `√μ ∈ W^{1,2}_loc(E)`, the multipolar
vector field `multipolarField μ a β` is locally integrable on `E`. -/
theorem locallyIntegrable_multipolarField (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {n : ℕ} (a : Fin n → E) (β : ℝ) :
    LocallyIntegrable (multipolarField μ a β) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  have hdom : Integrable (fun x ↦ ∑ i : Fin n, |β| * |(√(μ x) / ‖x - a i‖) * √(μ x)|)
      (volume.restrict K) :=
    integrable_finsetSum Finset.univ fun i _ ↦ (integrable_abs_mul_of_memLp_two
      (memLp_sqrt_div_norm_on_compact hdim hμ_nn hμ_sqrt hK (a i))
      (memLp_sqrt_mu_on_compact hμ_sqrt hK)).const_mul |β|
  refine hdom.mono' (aestronglyMeasurable_multipolarField hμ_meas a β) ?_
  filter_upwards [ae_restrict_of_ae hμ_nn] with x hx
  refine (norm_multipolarField_le μ a β x).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [abs_of_nonneg hx, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (norm_nonneg _), mul_div_assoc]
  congr 1; rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx]

/-- Every coordinate component `x ↦ ⟪multipolarField μ a β x, e⟫_ℝ` is locally integrable on `E`.
-/
theorem locallyIntegrable_multipolarField_inner (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {n : ℕ} (a : Fin n → E) (β : ℝ)
    (e : E) :
    LocallyIntegrable (fun x ↦ ⟪multipolarField μ a β x, e⟫_ℝ) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  have hF :=
    (locallyIntegrable_multipolarField hdim hμ_meas hμ_nn hμ_sqrt a β).integrableOn_isCompact hK
  refine (hF.norm.mul_const ‖e‖).mono' (hF.aestronglyMeasurable.inner aestronglyMeasurable_const) ?_
  filter_upwards with x; exact abs_real_inner_le_norm _ _

/-- Away-from-pole local integrability `‖multipolarField μ a β x‖ / ‖x - x₀‖ ∈ L¹_loc(E)`, needed
for applying removable finite-pole integration by parts to `F`. -/
theorem locallyIntegrable_multipolarField_div_norm_sub (hdim : 3 ≤ Module.finrank ℝ E)
    {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume) (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {n : ℕ} (a : Fin n → E) (β : ℝ)
    (x₀ : E) :
    LocallyIntegrable (fun x ↦ ‖multipolarField μ a β x‖ / ‖x - x₀‖) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  have hmF : AEStronglyMeasurable (fun x ↦ ‖multipolarField μ a β x‖ / ‖x - x₀‖)
      (volume.restrict K) :=
    ((aestronglyMeasurable_multipolarField hμ_meas a β).norm.mul
      (continuous_id.sub continuous_const).norm.measurable.inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hx₀ := integrable_mu_div_norm_sq_on_compact hdim hμ_nn hμ_sqrt hK x₀
  have hdom : Integrable (fun x ↦ ∑ i : Fin n, (|β| / 2) *
      (μ x / ‖x - a i‖ ^ 2 + μ x / ‖x - x₀‖ ^ 2)) (volume.restrict K) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_mu_div_norm_sq_on_compact hdim hμ_nn hμ_sqrt hK (a i)).add hx₀).const_mul _
  refine hdom.mono' hmF ?_
  filter_upwards [ae_restrict_of_ae hμ_nn] with x hx
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖multipolarField μ a β x‖ / ‖x - x₀‖
      ≤ (∑ i : Fin n, |β| * |μ x| / ‖x - a i‖) / ‖x - x₀‖ :=
        div_le_div_of_nonneg_right (norm_multipolarField_le μ a β x) (norm_nonneg _)
    _ = ∑ i : Fin n, |β| * (μ x / (‖x - a i‖ * ‖x - x₀‖)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_of_nonneg hx]; ring
    _ ≤ ∑ i : Fin n, (|β| / 2) * (μ x / ‖x - a i‖ ^ 2 + μ x / ‖x - x₀‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : ‖x - a i‖ = 0
        · rw [hi, zero_mul, div_zero, mul_zero, zero_pow two_ne_zero, div_zero, zero_add]
          exact mul_nonneg (div_nonneg (abs_nonneg _) zero_le_two) (div_nonneg hx (sq_nonneg _))
        · by_cases h0 : ‖x - x₀‖ = 0
          · rw [h0, mul_zero, div_zero, mul_zero, zero_pow two_ne_zero, div_zero, add_zero]
            exact mul_nonneg (div_nonneg (abs_nonneg _) zero_le_two) (div_nonneg hx (sq_nonneg _))
          · have hpi : 0 < ‖x - a i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)
            have hp0 : 0 < ‖x - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
            have hle : 2 / (‖x - a i‖ * ‖x - x₀‖) ≤ (‖x - a i‖ ^ 2)⁻¹ + (‖x - x₀‖ ^ 2)⁻¹ := by
              rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ (pow_pos hpi 2).ne'
                (pow_pos hp0 2).ne', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg (‖x - a i‖ - ‖x - x₀‖), mul_pos hpi hp0]
            calc |β| * (μ x / (‖x - a i‖ * ‖x - x₀‖))
                = (|β| * μ x / 2) * (2 / (‖x - a i‖ * ‖x - x₀‖)) := by ring
              _ ≤ (|β| * μ x / 2) * ((‖x - a i‖ ^ 2)⁻¹ + (‖x - x₀‖ ^ 2)⁻¹) :=
                  mul_le_mul_of_nonneg_left hle (by positivity)
              _ = (|β| / 2) * (μ x / ‖x - a i‖ ^ 2 + μ x / ‖x - x₀‖ ^ 2) := by ring

/-- Weak directional partial derivative expression `∂_e ⟪F, e⟫` from Canale (`arXiv:2212.00835v1`,
Section 2, `L421–424`), expressed in terms of `locWeakGrad ⊤ (√μ)`. -/
def multipolarFieldCoordDeriv {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β : ℝ) (e x : E) : ℝ :=
  ∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
    ((‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) * μ x +
      ⟪x - a i, e⟫_ℝ * ⟪(2 * √(μ x)) • locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, e⟫_ℝ)

/-- Unfolding formula for `multipolarFieldCoordDeriv`. -/
theorem multipolarFieldCoordDeriv_def {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β : ℝ) (e x : E) :
    multipolarFieldCoordDeriv μ a β e x = ∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
      ((‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) * μ x +
        ⟪x - a i, e⟫_ℝ * ⟪(2 * √(μ x)) • locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, e⟫_ℝ) :=
  rfl

/-- Weak divergence expression `div F` from Canale (`arXiv:2212.00835v1`, `\label{div F left}`,
`L399–401`). -/
def multipolarFieldDiv {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β : ℝ) (x : E) : ℝ :=
  ∑ i : Fin n, (β / ‖x - a i‖ ^ 2) * (((Module.finrank ℝ E : ℝ) - 2) * μ x +
    ⟪x - a i, (2 * √(μ x)) • locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ)

/-- Unfolding formula for `multipolarFieldDiv`. -/
theorem multipolarFieldDiv_def {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β : ℝ) (x : E) :
    multipolarFieldDiv μ a β x = ∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
      (((Module.finrank ℝ E : ℝ) - 2) * μ x +
        ⟪x - a i, (2 * √(μ x)) • locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ) := rfl

private lemma aestronglyMeasurable_multipolarFieldCoordDeriv {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    {n : ℕ} (a : Fin n → E) (β : ℝ) (e : E) {K : Set E} (hK : IsCompact K) :
    AEStronglyMeasurable (multipolarFieldCoordDeriv μ a β e) (volume.restrict K) := by
  set g_σ : E → E := locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y))
  have hm_gσ : AEStronglyMeasurable g_σ (volume.restrict K) :=
    (isLocallyMemLpOn_top_iff.mp hμ_sqrt.isLocallyMemLpOn_locWeakGrad K hK).aestronglyMeasurable
  have heq : multipolarFieldCoordDeriv μ a β e = fun x ↦ ∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
      ((‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) * μ x +
        ⟪x - a i, e⟫_ℝ * ⟪(2 * √(μ x)) • g_σ x, e⟫_ℝ) :=
    funext (multipolarFieldCoordDeriv_def μ a β e)
  rw [heq]; refine aestronglyMeasurable_finsetSum Finset.univ fun i _ ↦ ?_
  have hm_t0 : Measurable (fun x : E ↦ ‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) :=
    measurable_const.sub ((measurable_const.mul
      (((continuous_id.sub continuous_const).inner continuous_const).pow 2).measurable).div
      ((continuous_id.sub continuous_const).norm.pow 2).measurable)
  have hm_t1 : AEStronglyMeasurable
      (fun x ↦ (‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) * μ x) (volume.restrict K) :=
    hm_t0.aestronglyMeasurable.mul hμ_meas.aestronglyMeasurable.restrict
  have hm_t2 : AEStronglyMeasurable
      (fun x ↦ ⟪x - a i, e⟫_ℝ * ⟪(2 * √(μ x)) • g_σ x, e⟫_ℝ) (volume.restrict K) :=
    ((continuous_id.sub continuous_const).inner
      continuous_const).measurable.aestronglyMeasurable.mul
      (((aestronglyMeasurable_const.mul
        hμ_meas.sqrt.aestronglyMeasurable.restrict).smul hm_gσ).inner aestronglyMeasurable_const)
  exact ((measurable_const.div
    ((continuous_id.sub continuous_const).norm.pow 2).measurable).aestronglyMeasurable).mul
    (hm_t1.add hm_t2)

private lemma abs_multipolarFieldCoordDeriv_le {μ : E → ℝ} {n : ℕ} (a : Fin n → E) (β : ℝ) (e : E)
    {x : E} (hx : 0 ≤ μ x) :
    |multipolarFieldCoordDeriv μ a β e x| ≤ ∑ i : Fin n, (3 * |β| * ‖e‖ ^ 2 *
      (μ x / ‖x - a i‖ ^ 2) + 2 * |β| * ‖e‖ ^ 2 *
        |(√(μ x) / ‖x - a i‖) * ‖locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x‖|) := by
  set g_σ : E → E := locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y))
  rw [multipolarFieldCoordDeriv_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖x - a i‖)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_; rw [mul_add]
  have hc1 : |‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2| ≤ 3 * ‖e‖ ^ 2 := by
    refine (abs_sub _ _).trans ?_
    have hcs : ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2 ≤ ‖e‖ ^ 2 := by
      by_cases hxi : ‖x - a i‖ = 0
      · rw [hxi, zero_pow two_ne_zero, div_zero]; positivity
      · have hp : 0 < ‖x - a i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
        have h1 : ⟪x - a i, e⟫_ℝ ^ 2 ≤ (‖x - a i‖ * ‖e‖) ^ 2 := by
          rw [← sq_abs ⟪x - a i, e⟫_ℝ]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        rw [div_le_iff₀ (pow_pos hp 2)]; linarith [show (‖x - a i‖ * ‖e‖) ^ 2 =
          ‖e‖ ^ 2 * ‖x - a i‖ ^ 2 by ring]
    rw [abs_of_nonneg (sq_nonneg ‖e‖), abs_of_nonneg (by positivity), mul_div_assoc]; linarith
  have h1 : |β| / ‖x - a i‖ ^ 2 *
        |(‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) * μ x| ≤
      3 * |β| * ‖e‖ ^ 2 * (μ x / ‖x - a i‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg hx]
    calc |β| / ‖x - a i‖ ^ 2 * (|(‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2)| * μ x)
        ≤ |β| / ‖x - a i‖ ^ 2 * ((3 * ‖e‖ ^ 2) * μ x) := by gcongr
      _ = 3 * |β| * ‖e‖ ^ 2 * (μ x / ‖x - a i‖ ^ 2) := by ring
  have h2 : |β| / ‖x - a i‖ ^ 2 *
        |⟪x - a i, e⟫_ℝ * ⟪(2 * √(μ x)) • g_σ x, e⟫_ℝ| ≤
      2 * |β| * ‖e‖ ^ 2 * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖| := by
    have habs2 : |(2 : ℝ)| = 2 := by norm_num
    rw [real_inner_smul_left, abs_mul, abs_mul, abs_mul, habs2,
      abs_of_nonneg (Real.sqrt_nonneg (μ x))]
    have hcs1 : |⟪x - a i, e⟫_ℝ| ≤ ‖x - a i‖ * ‖e‖ := abs_real_inner_le_norm _ _
    have hcs2 : |⟪g_σ x, e⟫_ℝ| ≤ ‖g_σ x‖ * ‖e‖ := abs_real_inner_le_norm _ _
    by_cases hxi : ‖x - a i‖ = 0
    · rw [hxi, zero_pow two_ne_zero, div_zero, zero_mul, div_zero, zero_mul, abs_zero, mul_zero]
    · have hp : 0 < ‖x - a i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
      calc |β| / ‖x - a i‖ ^ 2 * (|⟪x - a i, e⟫_ℝ| * (2 * √(μ x) * |⟪g_σ x, e⟫_ℝ|))
          ≤ |β| / ‖x - a i‖ ^ 2 * ((‖x - a i‖ * ‖e‖) * (2 * √(μ x) * (‖g_σ x‖ * ‖e‖))) := by
            gcongr
        _ = 2 * |β| * ‖e‖ ^ 2 * ((√(μ x) / ‖x - a i‖) * ‖g_σ x‖) := by field_simp [hp.ne']
        _ ≤ 2 * |β| * ‖e‖ ^ 2 * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖| := by
            gcongr; exact le_abs_self _
  exact add_le_add h1 h2

/-- Quantitative compact-set `L¹` estimate on `∂_e ⟪F, e⟫` from Canale (`arXiv:2212.00835v1`,
Section 2, `L429–439`). -/
theorem integral_abs_multipolarFieldCoordDeriv_le (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {n : ℕ} (a : Fin n → E) (β : ℝ)
    (e : E) {K : Set E} (hK : IsCompact K) :
    ∫ x in K, |multipolarFieldCoordDeriv μ a β e x| ∂volume ≤
      3 * |β| * ‖e‖ ^ 2 * (∑ i : Fin n, ∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume) +
        2 * |β| * ‖e‖ ^ 2 * ∑ i : Fin n,
          √(∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume) *
            √(∫ x in K, ‖locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x‖ ^ 2 ∂volume) := by
  set g_σ : E → E := locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y))
  have hm_g : MemLp (fun x ↦ ‖g_σ x‖) 2 (volume.restrict K) :=
    (isLocallyMemLpOn_top_iff.mp hμ_sqrt.isLocallyMemLpOn_locWeakGrad K hK).norm
  have hm_div : ∀ i : Fin n, MemLp (fun x ↦ √(μ x) / ‖x - a i‖) 2 (volume.restrict K) :=
    fun i ↦ memLp_sqrt_div_norm_on_compact hdim hμ_nn hμ_sqrt hK (a i)
  have hi_dom : Integrable (fun x ↦ ∑ i : Fin n, (3 * |β| * ‖e‖ ^ 2 * (μ x / ‖x - a i‖ ^ 2) +
      2 * |β| * ‖e‖ ^ 2 * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖|)) (volume.restrict K) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_mu_div_norm_sq_on_compact hdim hμ_nn hμ_sqrt hK (a i)).const_mul _).add
        ((integrable_abs_mul_of_memLp_two (hm_div i) hm_g).const_mul _)
  have hi_target : Integrable (fun x ↦ |multipolarFieldCoordDeriv μ a β e x|) (volume.restrict K) :=
    hi_dom.mono' ((aestronglyMeasurable_multipolarFieldCoordDeriv hμ_meas hμ_sqrt a β e hK).norm)
      ((ae_restrict_of_ae hμ_nn).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_multipolarFieldCoordDeriv_le a β e hx)
  have hi_sum : Integrable (fun x ↦ ∑ i : Fin n, 3 * |β| * ‖e‖ ^ 2 * (μ x / ‖x - a i‖ ^ 2))
      (volume.restrict K) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_mu_div_norm_sq_on_compact hdim hμ_nn hμ_sqrt hK (a i)).const_mul _
  have hi_cs : Integrable (fun x ↦ ∑ i : Fin n,
      2 * |β| * ‖e‖ ^ 2 * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖|) (volume.restrict K) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_abs_mul_of_memLp_two (hm_div i) hm_g).const_mul _
  calc ∫ x in K, |multipolarFieldCoordDeriv μ a β e x| ∂volume
      ≤ ∫ x in K, ∑ i : Fin n, (3 * |β| * ‖e‖ ^ 2 * (μ x / ‖x - a i‖ ^ 2) +
          2 * |β| * ‖e‖ ^ 2 * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖|) ∂volume :=
        integral_mono_ae hi_target hi_dom
          ((ae_restrict_of_ae hμ_nn).mono fun _ hx ↦ abs_multipolarFieldCoordDeriv_le a β e hx)
    _ = (∫ x in K, ∑ i : Fin n, 3 * |β| * ‖e‖ ^ 2 * (μ x / ‖x - a i‖ ^ 2) ∂volume) +
          ∫ x in K, ∑ i : Fin n,
            2 * |β| * ‖e‖ ^ 2 * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖| ∂volume := by
        simp_rw [Finset.sum_add_distrib]; exact integral_add hi_sum hi_cs
    _ ≤ 3 * |β| * ‖e‖ ^ 2 * (∑ i : Fin n, ∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume) +
          2 * |β| * ‖e‖ ^ 2 * ∑ i : Fin n,
            √(∫ x in K, μ x / ‖x - a i‖ ^ 2 ∂volume) * √(∫ x in K, ‖g_σ x‖ ^ 2 ∂volume) := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [integral_finsetSum Finset.univ fun i _ ↦
            (integrable_mu_div_norm_sq_on_compact hdim hμ_nn hμ_sqrt hK (a i)).const_mul _,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
        · rw [integral_finsetSum Finset.univ fun i _ ↦
            (integrable_abs_mul_of_memLp_two (hm_div i) hm_g).const_mul _, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (integral_abs_mul_le_sqrt_integral_sq (hm_div i) hm_g).trans_eq ?_
          congr 2; exact integral_congr_ae ((ae_restrict_of_ae hμ_nn).mono fun x hx ↦ by
            dsimp only; rw [div_pow, Real.sq_sqrt hx])

/-- Under `3 ≤ Module.finrank ℝ E`, `μ ≥ 0` a.e., and `√μ ∈ W^{1,2}_loc(E)`,
`multipolarFieldCoordDeriv μ a β e` is locally integrable on `E`. -/
theorem locallyIntegrable_multipolarFieldCoordDeriv (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {n : ℕ} (a : Fin n → E) (β : ℝ)
    (e : E) :
    LocallyIntegrable (multipolarFieldCoordDeriv μ a β e) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  set g_σ : E → E := locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y))
  have hm_g : MemLp (fun x ↦ ‖g_σ x‖) 2 (volume.restrict K) :=
    (isLocallyMemLpOn_top_iff.mp hμ_sqrt.isLocallyMemLpOn_locWeakGrad K hK).norm
  have hm_div : ∀ i : Fin n, MemLp (fun x ↦ √(μ x) / ‖x - a i‖) 2 (volume.restrict K) :=
    fun i ↦ memLp_sqrt_div_norm_on_compact hdim hμ_nn hμ_sqrt hK (a i)
  have hdom : Integrable (fun x ↦ ∑ i : Fin n, (3 * |β| * ‖e‖ ^ 2 * (μ x / ‖x - a i‖ ^ 2) +
      2 * |β| * ‖e‖ ^ 2 * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖|)) (volume.restrict K) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_mu_div_norm_sq_on_compact hdim hμ_nn hμ_sqrt hK (a i)).const_mul _).add
        ((integrable_abs_mul_of_memLp_two (hm_div i) hm_g).const_mul _)
  refine hdom.mono' (aestronglyMeasurable_multipolarFieldCoordDeriv hμ_meas hμ_sqrt a β e hK) ?_
  filter_upwards [ae_restrict_of_ae hμ_nn] with x hx
  rw [Real.norm_eq_abs]; exact abs_multipolarFieldCoordDeriv_le a β e hx

/-- Under `3 ≤ Module.finrank ℝ E`, `μ ≥ 0` a.e., and `√μ ∈ W^{1,2}_loc(E)`, the weak divergence
expression `multipolarFieldDiv μ a β` is locally integrable on `E`. -/
theorem locallyIntegrable_multipolarFieldDiv (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) {n : ℕ} (a : Fin n → E) (β : ℝ) :
    LocallyIntegrable (multipolarFieldDiv μ a β) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  set g_σ : E → E := locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y))
  have hm_gσ : AEStronglyMeasurable g_σ (volume.restrict K) :=
    (isLocallyMemLpOn_top_iff.mp hμ_sqrt.isLocallyMemLpOn_locWeakGrad K hK).aestronglyMeasurable
  have hm_g : MemLp (fun x ↦ ‖g_σ x‖) 2 (volume.restrict K) :=
    (isLocallyMemLpOn_top_iff.mp hμ_sqrt.isLocallyMemLpOn_locWeakGrad K hK).norm
  have hm_div : ∀ i : Fin n, MemLp (fun x ↦ √(μ x) / ‖x - a i‖) 2 (volume.restrict K) :=
    fun i ↦ memLp_sqrt_div_norm_on_compact hdim hμ_nn hμ_sqrt hK (a i)
  have hm_target : AEStronglyMeasurable (multipolarFieldDiv μ a β) (volume.restrict K) := by
    have heq : multipolarFieldDiv μ a β = fun x ↦ ∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
        (((Module.finrank ℝ E : ℝ) - 2) * μ x +
          ⟪x - a i, (2 * √(μ x)) • g_σ x⟫_ℝ) := funext (multipolarFieldDiv_def μ a β)
    rw [heq]; refine aestronglyMeasurable_finsetSum Finset.univ fun i _ ↦ ?_
    have hm_t1 : AEStronglyMeasurable (fun x ↦ ((Module.finrank ℝ E : ℝ) - 2) * μ x)
        (volume.restrict K) :=
      aestronglyMeasurable_const.mul hμ_meas.aestronglyMeasurable.restrict
    have hm_t2 : AEStronglyMeasurable (fun x ↦ ⟪x - a i, (2 * √(μ x)) • g_σ x⟫_ℝ)
        (volume.restrict K) :=
      (continuous_id.sub continuous_const).measurable.aestronglyMeasurable.inner
        ((aestronglyMeasurable_const.mul hμ_meas.sqrt.aestronglyMeasurable.restrict).smul hm_gσ)
    exact ((measurable_const.div
      ((continuous_id.sub continuous_const).norm.pow 2).measurable).aestronglyMeasurable).mul
      (hm_t1.add hm_t2)
  have hdom : Integrable (fun x ↦ ∑ i : Fin n,
      (|β| * |(Module.finrank ℝ E : ℝ) - 2| * (μ x / ‖x - a i‖ ^ 2) +
        2 * |β| * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖|)) (volume.restrict K) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_mu_div_norm_sq_on_compact hdim hμ_nn hμ_sqrt hK (a i)).const_mul _).add
        ((integrable_abs_mul_of_memLp_two (hm_div i) hm_g).const_mul _)
  refine hdom.mono' hm_target ?_
  filter_upwards [ae_restrict_of_ae hμ_nn] with x hx
  rw [Real.norm_eq_abs, multipolarFieldDiv_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖x - a i‖)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_; rw [mul_add]
  have h1 : |β| / ‖x - a i‖ ^ 2 * |((Module.finrank ℝ E : ℝ) - 2) * μ x| =
      |β| * |(Module.finrank ℝ E : ℝ) - 2| * (μ x / ‖x - a i‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg hx]; ring
  have h2 : |β| / ‖x - a i‖ ^ 2 * |⟪x - a i, (2 * √(μ x)) • g_σ x⟫_ℝ| ≤
      2 * |β| * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖| := by
    have habs2 : |(2 : ℝ)| = 2 := by norm_num
    rw [real_inner_smul_right, abs_mul, abs_mul, habs2, abs_of_nonneg (Real.sqrt_nonneg (μ x))]
    have hcs : |⟪x - a i, g_σ x⟫_ℝ| ≤ ‖x - a i‖ * ‖g_σ x‖ := abs_real_inner_le_norm _ _
    by_cases hxi : ‖x - a i‖ = 0
    · rw [hxi, zero_pow two_ne_zero, div_zero, zero_mul, div_zero, zero_mul, abs_zero, mul_zero]
    · have hp : 0 < ‖x - a i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
      calc |β| / ‖x - a i‖ ^ 2 * (2 * √(μ x) * |⟪x - a i, g_σ x⟫_ℝ|)
          ≤ |β| / ‖x - a i‖ ^ 2 * (2 * √(μ x) * (‖x - a i‖ * ‖g_σ x‖)) := by gcongr
        _ = 2 * |β| * ((√(μ x) / ‖x - a i‖) * ‖g_σ x‖) := by field_simp [hp.ne']
        _ ≤ 2 * |β| * |(√(μ x) / ‖x - a i‖) * ‖g_σ x‖| := by gcongr; exact le_abs_self _
  linarith [h1, h2]

end FieldLocalIntegrability

end Papers.arxiv_2212_00835

end
