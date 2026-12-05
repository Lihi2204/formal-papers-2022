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
public import Papers.arxiv_2212_00835.Remainder
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.Sobolev.WeightedSpace.GroundState
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Multipolar Hardy Inequalities and Density / Specialization Remarks

Proves Theorem 2.1 (`\label{Thm inequality}`, `\label{ineq 1}`, `\label{ineq 2}`), Remark 2.2
(implication `H_1) → H_3)` and `H_3)`-approximation away from the poles), and Remark 2.3 (recovery
of the unweighted Cazacu–Zuazua inequality at `μ = 1, K_μ = C_μ = 0`) from Section 2 of A. Canale,
*Multipolar potentials and weighted Hardy inequalities* (`arXiv:2212.00835v1`).

## Main declarations

* `Papers.arxiv_2212_00835.weightedMultipolarHardy`: Theorem 2.1 (`\label{ineq 1}` and
  `\label{ineq 2}`) for all `φ : WeightedH1 μ (⊤ : Opens E)`.
* `Papers.arxiv_2212_00835.hypothesisH3_of_hypothesisH1`,
  `Papers.arxiv_2212_00835.exists_testFunction_compl_poles_approx`,
  `Papers.arxiv_2212_00835.exists_bdd_compactSupport_compl_poles_approx`,
  `Papers.arxiv_2212_00835.weightedMultipolarHardy_testFunction`,
  `Papers.arxiv_2212_00835.weightedMultipolarHardy_testFunction_of_compl_poles`: Remark 2.2.
* `Papers.arxiv_2212_00835.hypothesisH1_const_one`,
  `Papers.arxiv_2212_00835.hypothesisH2_const_one`,
  `Papers.arxiv_2212_00835.cazacuZuazua_of_weightedMultipolarHardy`: Remark 2.3 (`μ = 1`).

## Source correspondence

* `main.tex` (`arXiv:2212.00835v1`, Section 2):
  * Theorem `\label{Thm inequality}` (`L314–330`, `\label{ineq 1}`, `\label{ineq 2}`):
    `weightedMultipolarHardy`.
  * Hypothesis `H_3)` & Remark `L530–535`: `hypothesisH3_of_hypothesisH1`,
    `exists_testFunction_compl_poles_approx`, `exists_bdd_compactSupport_compl_poles_approx`,
    `weightedMultipolarHardy_testFunction`, `weightedMultipolarHardy_testFunction_of_compl_poles`.
  * Remark `L537–539`: `cazacuZuazua_of_weightedMultipolarHardy`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_00835

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

section Helpers

private lemma aestronglyMeasurable_weightedLebesgue_of_volume {E : Type*} [MeasureSpace E]
    {μ : E → ℝ} {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable g (weightedLebesgue μ) := by
  rw [weightedLebesgue_def]
  exact hg.mono_ac (withDensity_absolutelyContinuous _ _)

private lemma ae_real_of_ae_volume_nonempty {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [Nonempty E] {ν : Measure E} [ν.IsOpenPosMeasure] {P : Prop} (h : ∀ᵐ _ : E ∂ν, P) : P := by
  by_contra hP
  have h0 : ν (univ : Set E) = 0 := by simpa [ae_iff, hP] using h
  exact (IsOpen.measure_pos ν isOpen_univ univ_nonempty).ne' h0

private lemma integrable_and_integral_le_of_lintegral_ofReal {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {f : E → ℝ} (hm : AEStronglyMeasurable f ν) (hf_nn : 0 ≤ᵐ[ν] f)
    {B : ℝ} (hB : 0 ≤ B) (hle : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal B) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ B := by
  have hfi : HasFiniteIntegral f ν := by
    rw [HasFiniteIntegral]
    have hcon : (fun x ↦ ‖f x‖ₑ) =ᵐ[ν] fun x ↦ ENNReal.ofReal (f x) :=
      hf_nn.mono fun x hx ↦ Real.eNorm_eq_ofReal hx
    rw [lintegral_congr_ae hcon]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable f ν := ⟨hm, hfi⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint hf_nn]
  exact hle

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma aestronglyMeasurable_weightedMultipolarDrift {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    {n : ℕ} (a : Fin n → E) (β K_μ : ℝ) :
    AEStronglyMeasurable (weightedMultipolarDrift μ a β K_μ) volume := by
  have heq : weightedMultipolarDrift μ a β K_μ = fun x ↦ -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
      (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ) :=
    funext (weightedMultipolarDrift_def μ a β K_μ)
  rw [heq]
  have hg_meas : AEStronglyMeasurable (locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y))) volume :=
    (hμ_sqrt.locallyIntegrableOn_locWeakGrad one_le_two).aestronglyMeasurable.mono_measure (by simp)
  have hσ_inv : AEStronglyMeasurable (fun x ↦ (√(μ x))⁻¹) volume :=
    hμ_meas.sqrt.inv.aestronglyMeasurable
  refine AEStronglyMeasurable.neg ?_
  have hterm : ∀ i : Fin n, AEStronglyMeasurable (fun x ↦ (β / ‖x - a i‖ ^ 2) *
      (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ)) volume :=
    fun i ↦ ((measurable_const.div
      ((continuous_id.sub continuous_const).norm.pow 2).measurable).aestronglyMeasurable).mul
      ((((aestronglyMeasurable_const.mul
        ((continuous_id.sub continuous_const).measurable.aestronglyMeasurable.inner
          hg_meas)).mul hσ_inv).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).sub aestronglyMeasurable_const)
  classical
  have hsum : ∀ s : Finset (Fin n), AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, (β / ‖x - a i‖ ^ 2) *
      (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ)) volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | insert b s hb ih =>
        refine ((hterm b).add ih).congr (Eventually.of_forall fun x ↦ ?_)
        simp [Finset.sum_insert hb]
  exact hsum Finset.univ

private lemma integral_value_sq_eq_norm_sq {μ : E → ℝ} (u : WeightedH1 μ (⊤ : Opens E)) :
    (∫ x, WeightedH1.value u x ^ 2 ∂weightedLebesgue μ) = ‖WeightedH1.value u‖ ^ 2 := by
  have heq : (∫ x, WeightedH1.value u x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ‖WeightedH1.value u x‖ ^ 2 ∂(weightedLebesgue μ).restrict (⊤ : Opens E) := by
    simp only [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs, sq_abs]
  rw [heq, Lp.integral_norm_sq_eq_norm_sq]

private lemma integral_norm_gradient_sq_eq_norm_sq {μ : E → ℝ} (u : WeightedH1 μ (⊤ : Opens E)) :
    (∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂weightedLebesgue μ) = ‖WeightedH1.gradient u‖ ^ 2 := by
  have heq : (∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂(weightedLebesgue μ).restrict (⊤ : Opens E) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  rw [heq, Lp.integral_norm_sq_eq_norm_sq]

private lemma tendsto_integral_value_sq_of_tendsto_weightedH1 {μ : E → ℝ}
    {v : ℕ → WeightedH1 μ (⊤ : Opens E)} {φ : WeightedH1 μ (⊤ : Opens E)}
    (htend : Tendsto v atTop (𝓝 φ)) :
    Tendsto (fun j ↦ ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) atTop
      (𝓝 (∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ)) := by
  simp_rw [integral_value_sq_eq_norm_sq]
  exact (WeightedH1.tendsto_iff_value_gradient.mp htend).1.norm.pow 2

private lemma tendsto_integral_norm_gradient_sq_of_tendsto_weightedH1 {μ : E → ℝ}
    {v : ℕ → WeightedH1 μ (⊤ : Opens E)} {φ : WeightedH1 μ (⊤ : Opens E)}
    (htend : Tendsto v atTop (𝓝 φ)) :
    Tendsto (fun j ↦ ∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) atTop
      (𝓝 (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ)) := by
  simp_rw [integral_norm_gradient_sq_eq_norm_sq]
  exact (WeightedH1.tendsto_iff_value_gradient.mp htend).2.norm.pow 2

private lemma exists_seq_bdd_compactSupport_ae_tendsto {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x)
    (φ : WeightedH1 μ (⊤ : Opens E)) :
    ∃ (v : ℕ → WeightedH1 μ (⊤ : Opens E)) (M : ℕ → ℝ) (K : ℕ → Set E),
      (∀ j, 0 ≤ M j) ∧ (∀ j, IsCompact (K j)) ∧
      (∀ j, ∀ᵐ x ∂volume, |WeightedH1.value (v j) x| ≤ M j) ∧
      (∀ j, ∀ᵐ x ∂volume, x ∉ K j →
        WeightedH1.value (v j) x = 0 ∧ WeightedH1.gradient (v j) x = 0) ∧
      Tendsto v atTop (𝓝 φ) ∧
      ∀ᵐ x ∂weightedLebesgue μ,
        Tendsto (fun j ↦ WeightedH1.value (v j) x) atTop (𝓝 (WeightedH1.value φ x)) := by
  obtain ⟨v, M, K, hM0, hK, hbdd, hsupp, htend⟩ :=
    WeightedH1.exists_seq_bdd_compactSupport_tendsto hμ_meas hμ_pos φ
  have hval := (WeightedH1.tendsto_iff_value_gradient.mp htend).1
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hae' : ∀ᵐ x ∂weightedLebesgue μ,
      Tendsto (fun j ↦ WeightedH1.value (v (ns j)) x) atTop (𝓝 (WeightedH1.value φ x)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hae
  exact ⟨fun j ↦ v (ns j), fun j ↦ M (ns j), fun j ↦ K (ns j), fun j ↦ hM0 (ns j),
    fun j ↦ hK (ns j), fun j ↦ hbdd (ns j), fun j ↦ hsupp (ns j),
    htend.comp hns.tendsto_atTop, hae'⟩

end Helpers

/-! ### Theorem 2.1: Weighted multipolar Hardy inequality (`\label{Thm inequality}`) -/

section Theorem21

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Weighted multipolar Hardy inequality (Theorem 2.1, `\label{Thm inequality}`, `\label{ineq 1}`,
`\label{ineq 2}`).** Under `3 ≤ Module.finrank ℝ E`, `HypothesisH1 μ`, and
`HypothesisH2 μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ C_μ`, every `φ : WeightedH1 μ ⊤`
satisfies `V φ² ∈ L¹(μ)`, `W φ² ∈ L¹(μ)`, and both `\label{ineq 1}` and `\label{ineq 2}` with
constant `canaleConstant (Module.finrank ℝ E) n K_μ = (N + K_μ - 2)² / n²`. -/
theorem weightedMultipolarHardy (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ C_μ)
    (φ : WeightedH1 μ (⊤ : Opens E)) :
    Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2)
        (weightedLebesgue μ) ∧
      Integrable
        (fun x ↦ weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
          WeightedH1.value φ x ^ 2)
        (weightedLebesgue μ) ∧
      canaleConstant (Module.finrank ℝ E) n K_μ *
          (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) ≤
        (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
          ∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
            WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ ∧
      canaleConstant (Module.finrank ℝ E) n K_μ *
          (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) ≤
        (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
          C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
  set c := canaleConstant (Module.finrank ℝ E) n K_μ
  set β := canaleBeta (Module.finrank ℝ E) n K_μ
  set W := weightedMultipolarDrift μ a β K_μ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC0 : 0 ≤ C_μ := ae_real_of_ae_volume_nonempty (ν := (volume : Measure E))
      (by simpa [W] using h2.2)
    have hV0 : ∀ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 = 0 := fun x ↦ by
      simp [multipolarPotential_zero]
    have hW0 : ∀ x, W x * WeightedH1.value φ x ^ 2 = 0 := fun x ↦ by
      simp [W, weightedMultipolarDrift_zero_poles]
    refine ⟨by simp, by simp [hW0], ?_, ?_⟩
    · simp only [c, canaleConstant_def, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, zero_mul, hV0, hW0, integral_zero, add_zero]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    · simp only [c, canaleConstant_def, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, zero_mul, hV0, integral_zero]
      exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg hC0 (integral_nonneg fun _ ↦ sq_nonneg _))
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1
  obtain ⟨hK_gt, hW_le_vol⟩ := h2
  have hc_pos : 0 < c := by
    have hnum : 0 < (Module.finrank ℝ E : ℝ) + K_μ - 2 := by linarith
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show c = canaleConstant (Module.finrank ℝ E) n K_μ from rfl, canaleConstant_def]
    positivity
  have hW_le : ∀ᵐ x ∂weightedLebesgue μ, W x ≤ C_μ :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr hW_le_vol
  obtain ⟨v, M, K, _, hK, hbdd, hsupp, htend, hae_lim⟩ :=
    exists_seq_bdd_compactSupport_ae_tendsto hμ_meas hμ_pos φ
  have hsupp_val : ∀ j, ∀ᵐ x ∂volume, x ∉ K j → WeightedH1.value (v j) x = 0 :=
    fun j ↦ (hsupp j).mono fun _ h hx ↦ (h hx).1
  set G : (E → ℝ) → E → ℝ := fun u x ↦
    c * multipolarPotential a x * u x ^ 2 + max (C_μ - W x) 0 * u x ^ 2
  have hG_nn : ∀ (u : E → ℝ) (x : E), 0 ≤ G u x := fun u x ↦
    add_nonneg (mul_nonneg (mul_nonneg hc_pos.le (multipolarPotential_nonneg a x)) (sq_nonneg _))
      (mul_nonneg (le_max_right _ _) (sq_nonneg _))
  have hφ_int_sq : Integrable (fun x ↦ WeightedH1.value φ x ^ 2) (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (WeightedH1.value φ)).integrable_sq
  have hW_meas : AEStronglyMeasurable W (weightedLebesgue μ) :=
    aestronglyMeasurable_weightedLebesgue_of_volume
      (aestronglyMeasurable_weightedMultipolarDrift hμ_meas hμ_sqrt a β K_μ)
  have hG_meas : ∀ u : WeightedH1 μ (⊤ : Opens E),
      AEStronglyMeasurable (G (WeightedH1.value u)) (weightedLebesgue μ) := fun u ↦ by
    have hu_m : AEStronglyMeasurable (WeightedH1.value u) (weightedLebesgue μ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (WeightedH1.value u)
    have hV_m : AEStronglyMeasurable (multipolarPotential a) (weightedLebesgue μ) :=
      (measurable_multipolarPotential a).aestronglyMeasurable
    have hmax_m : AEStronglyMeasurable (fun x ↦ max (C_μ - W x) 0) (weightedLebesgue μ) :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub hW_meas)
    exact ((hV_m.const_mul c).mul (hu_m.pow 2)).add (hmax_m.mul (hu_m.pow 2))
  have hG_int_j : ∀ j, Integrable (G (WeightedH1.value (v j))) (weightedLebesgue μ) ∧
      (∫ x, G (WeightedH1.value (v j)) x ∂weightedLebesgue μ) ≤
        (∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) +
          C_μ * ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ := fun j ↦ by
    have hi_V := (integrable_multipolarPotential_mul_value_sq_of_bdd_compactSupport hdim hμ_meas
      hμ_pos hμ_sqrt (v j) (hbdd j) (hK j) (hsupp_val j) a).const_mul c
    have hi_W := integrable_weightedMultipolarDrift_mul_value_sq_of_bdd_compactSupport hdim hμ_meas
      hμ_pos hμ_sqrt (v j) (hbdd j) (hK j) (hsupp_val j) a β K_μ
    have hi_v2 : Integrable (fun x ↦ WeightedH1.value (v j) x ^ 2) (weightedLebesgue μ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (WeightedH1.value (v j))).integrable_sq
    have hcon : (fun x ↦ C_μ * WeightedH1.value (v j) x ^ 2 - W x * WeightedH1.value (v j) x ^ 2)
        =ᵐ[weightedLebesgue μ] fun x ↦ max (C_μ - W x) 0 * WeightedH1.value (v j) x ^ 2 :=
      hW_le.mono fun x hx ↦ by dsimp only; rw [max_eq_left (sub_nonneg.mpr hx)]; ring
    have hi_max : Integrable (fun x ↦ max (C_μ - W x) 0 * WeightedH1.value (v j) x ^ 2)
        (weightedLebesgue μ) := ((hi_v2.const_mul C_μ).sub hi_W).congr hcon
    have hi_sum : Integrable (G (WeightedH1.value (v j))) (weightedLebesgue μ) :=
      (hi_V.add hi_max).congr (Eventually.of_forall fun _ ↦ by dsimp [G]; ring)
    refine ⟨hi_sum, ?_⟩
    have hrem := integral_norm_gradient_sq_eq_optimal_multipolar_remainder hdim hμ_meas hμ_pos
      hμ_sqrt (v j) (hbdd j) (hK j) (hsupp_val j) a K_μ
    have hrem_nn : 0 ≤ ∫ x, ‖WeightedH1.gradient (v j) x -
        WeightedH1.value (v j) x • multipolarLogGrad a β x‖ ^ 2 ∂weightedLebesgue μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hG_split : G (WeightedH1.value (v j)) =
        fun x ↦ c * (multipolarPotential a x * WeightedH1.value (v j) x ^ 2) +
          max (C_μ - W x) 0 * WeightedH1.value (v j) x ^ 2 := by
      ext x; dsimp [G]; ring
    have heq_G : ∫ x, G (WeightedH1.value (v j)) x ∂weightedLebesgue μ =
        c * (∫ x, multipolarPotential a x * WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) +
          (C_μ * (∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) -
            ∫ x, W x * WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) := by
      rw [hG_split, integral_add
          (f := fun x ↦ c * (multipolarPotential a x * WeightedH1.value (v j) x ^ 2))
          (g := fun x ↦ max (C_μ - W x) 0 * WeightedH1.value (v j) x ^ 2) hi_V hi_max,
        integral_const_mul, ← integral_congr_ae hcon,
        integral_sub (hi_v2.const_mul C_μ) hi_W, integral_const_mul]
    rw [heq_G]; linarith
  set B : ℝ := (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
    C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ
  have hB_tend : Tendsto (fun j ↦ (∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) +
      C_μ * ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) atTop (𝓝 B) :=
    (tendsto_integral_norm_gradient_sq_of_tendsto_weightedH1 htend).add
      ((tendsto_integral_value_sq_of_tendsto_weightedH1 htend).const_mul C_μ)
  have hG_nn_int : ∀ j, 0 ≤ ∫ x, G (WeightedH1.value (v j)) x ∂weightedLebesgue μ :=
    fun j ↦ integral_nonneg fun x ↦ hG_nn _ x
  have hB_nn : 0 ≤ B := ge_of_tendsto hB_tend (Eventually.of_forall fun j ↦
    (hG_nn_int j).trans (hG_int_j j).2)
  have hfatou : ∫⁻ x, ENNReal.ofReal (G (WeightedH1.value φ) x) ∂weightedLebesgue μ ≤
      ENNReal.ofReal B := by
    have hlim_ae : (fun x ↦ ENNReal.ofReal (G (WeightedH1.value φ) x)) =ᵐ[weightedLebesgue μ]
        fun x ↦ liminf (fun j ↦ ENNReal.ofReal (G (WeightedH1.value (v j)) x)) atTop :=
      hae_lim.mono fun x hx ↦ by
        have htG : Tendsto (fun j ↦ ENNReal.ofReal (G (WeightedH1.value (v j)) x)) atTop
            (𝓝 (ENNReal.ofReal (G (WeightedH1.value φ) x))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((hx.pow 2).const_mul _).add ((hx.pow 2).const_mul _))
        exact htG.liminf_eq.symm
    rw [lintegral_congr_ae hlim_ae]
    have hm_ofReal : ∀ j, AEMeasurable (fun x ↦ ENNReal.ofReal (G (WeightedH1.value (v j)) x))
        (weightedLebesgue μ) := fun j ↦ (hG_meas (v j)).aemeasurable.ennreal_ofReal
    have hle_liminf : liminf
        (fun j ↦ ∫⁻ x, ENNReal.ofReal (G (WeightedH1.value (v j)) x) ∂weightedLebesgue μ)
        atTop ≤ ENNReal.ofReal B := by
      have h_int_j : ∀ j,
          ∫⁻ x, ENNReal.ofReal (G (WeightedH1.value (v j)) x) ∂weightedLebesgue μ ≤
            ENNReal.ofReal ((∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) +
              C_μ * ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) := fun j ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hG_int_j j).1
          (Eventually.of_forall fun x ↦ hG_nn _ x)]
        exact ENNReal.ofReal_le_ofReal (hG_int_j j).2
      have hlim_B : Tendsto
          (fun j ↦ ENNReal.ofReal ((∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) +
            C_μ * ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ))
          atTop (𝓝 (ENNReal.ofReal B)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB_tend
      calc liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (G (WeightedH1.value (v j)) x)
              ∂weightedLebesgue μ) atTop
          ≤ liminf (fun j ↦ ENNReal.ofReal
              ((∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) +
                C_μ * ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ)) atTop :=
            liminf_le_liminf (Eventually.of_forall h_int_j)
        _ = ENNReal.ofReal B := hlim_B.liminf_eq
    exact (lintegral_liminf_le' hm_ofReal).trans hle_liminf
  obtain ⟨hG_int, hG_le⟩ := integrable_and_integral_le_of_lintegral_ofReal
    (hG_meas φ) (Eventually.of_forall fun x ↦ hG_nn _ x) hB_nn hfatou
  have hφ_meas : AEStronglyMeasurable (WeightedH1.value φ) (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (WeightedH1.value φ)
  have hV_int : Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2)
      (weightedLebesgue μ) := by
    have hcV_int : Integrable (fun x ↦ c * (multipolarPotential a x * WeightedH1.value φ x ^ 2))
        (weightedLebesgue μ) :=
      hG_int.mono' (((measurable_multipolarPotential a).aestronglyMeasurable.mul
        (hφ_meas.pow 2)).const_mul c) (Eventually.of_forall fun x ↦ by
        have h1' : 0 ≤ c * (multipolarPotential a x * WeightedH1.value φ x ^ 2) :=
          mul_nonneg hc_pos.le (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))
        rw [Real.norm_of_nonneg h1']
        have hle' : c * (multipolarPotential a x * WeightedH1.value φ x ^ 2) ≤
            G (WeightedH1.value φ) x := by
          dsimp [G]
          linarith [mul_nonneg (le_max_right (C_μ - W x) 0) (sq_nonneg (WeightedH1.value φ x))]
        exact hle')
    simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using hcV_int.const_mul c⁻¹
  have hmax_int : Integrable (fun x ↦ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2)
      (weightedLebesgue μ) := by
    refine hG_int.mono' (((continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub hW_meas)).mul (hφ_meas.pow 2))
      (Eventually.of_forall fun x ↦ ?_)
    have hnn' : 0 ≤ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 :=
      mul_nonneg (le_max_right _ _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn']
    have hle' : max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 ≤ G (WeightedH1.value φ) x := by
      dsimp [G]
      linarith [mul_nonneg (mul_nonneg hc_pos.le (multipolarPotential_nonneg a x))
        (sq_nonneg (WeightedH1.value φ x))]
    exact hle'
  have hcon_φ : (fun x ↦ C_μ * WeightedH1.value φ x ^ 2 - max (C_μ - W x) 0 *
      WeightedH1.value φ x ^ 2) =ᵐ[weightedLebesgue μ] fun x ↦ W x * WeightedH1.value φ x ^ 2 :=
    hW_le.mono fun x hx ↦ by dsimp only; rw [max_eq_left (sub_nonneg.mpr hx)]; ring
  have hW_int : Integrable (fun x ↦ W x * WeightedH1.value φ x ^ 2) (weightedLebesgue μ) :=
    ((hφ_int_sq.const_mul C_μ).sub hmax_int).congr hcon_φ
  have hG_eq : ∫ x, G (WeightedH1.value φ) x ∂weightedLebesgue μ =
      c * (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) +
        (C_μ * (∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) -
          ∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) := by
    have hG_split : G (WeightedH1.value φ) =
        fun x ↦ c * (multipolarPotential a x * WeightedH1.value φ x ^ 2) +
          max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 := by
      ext x; dsimp [G]; ring
    have hmax_eq : ∫ x, max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ =
        C_μ * (∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) -
          ∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
      have hcon' : (fun x ↦ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2) =ᵐ[weightedLebesgue μ]
          fun x ↦ C_μ * WeightedH1.value φ x ^ 2 - W x * WeightedH1.value φ x ^ 2 :=
        hcon_φ.mono fun x hx ↦ by linarith
      rw [integral_congr_ae hcon', integral_sub (hφ_int_sq.const_mul C_μ) hW_int,
        integral_const_mul]
    rw [hG_split, integral_add
        (f := fun x ↦ c * (multipolarPotential a x * WeightedH1.value φ x ^ 2))
        (g := fun x ↦ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2)
        (hV_int.const_mul c) hmax_int,
      integral_const_mul, hmax_eq]
  rw [hG_eq] at hG_le
  have hineq1 : c * (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) ≤
      (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
        ∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
    dsimp [B] at hG_le; linarith
  have hW_le_C : ∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ ≤
      C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hW_int (hφ_int_sq.const_mul C_μ)
      (hW_le.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  exact ⟨hV_int, hW_int, hineq1, hineq1.trans (by dsimp [B]; linarith [hW_le_C])⟩

end Theorem21

/-! ### Remark 2.2: Condition `H_3)` from `H_1)` and `H_3)`-approximation away from the poles -/

section Remark22

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_poleCutoff_props {n : ℕ} (a : Fin n → E) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ δ : ℝ, 0 < δ → ∃ η : E → ℝ,
      ContDiff ℝ ∞ η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ i : Fin n, ∀ x ∈ ball (a i) δ, η x = 0) ∧
      (∀ x, (∀ i : Fin n, 2 * δ < ‖x - a i‖) → η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) ∧
      (∀ x, ‖∇ η x‖ ≤ ∑ i : Fin n,
        (ball (a i) (3 * δ)).indicator (fun _ ↦ C₀ * δ⁻¹) x) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hgc : Continuous (fderiv ℝ (b : E → ℝ)) :=
    (b.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuousOn hgc.continuousOn
  set C₀ := max M₀ 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hf_le : ∀ z : E, ‖fderiv ℝ (b : E → ℝ) z‖ ≤ C₀ := fun z ↦ by
    by_cases hz : z ∈ tsupport (fderiv ℝ (b : E → ℝ))
    · exact (hM₀ z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact hC₀
  refine ⟨C₀, hC₀, fun δ hδ ↦ ?_⟩
  let θ : Fin n → E → ℝ := fun i x ↦ 1 - (b : E → ℝ) (δ⁻¹ • (x - a i))
  let η : E → ℝ := fun x ↦ ∏ i : Fin n, θ i x
  have hθ_sm : ∀ i : Fin n, ContDiff ℝ ∞ (θ i) := fun i ↦
    contDiff_const.sub (b.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹))
  have hη_sm : ContDiff ℝ ∞ η := contDiff_prod fun i _ ↦ hθ_sm i
  have hθ_01 : ∀ i x, 0 ≤ θ i x ∧ θ i x ≤ 1 := fun i x ↦
    ⟨sub_nonneg.2 b.le_one, sub_le_self _ b.nonneg⟩
  have hη_01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦
    ⟨Finset.prod_nonneg fun i _ ↦ (hθ_01 i x).1,
      Finset.prod_le_one₀ (fun i _ ↦ (hθ_01 i x).1) fun i _ ↦ (hθ_01 i x).2⟩
  have hη_0 : ∀ i : Fin n, ∀ x ∈ ball (a i) δ, η x = 0 := fun i x hx ↦ by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hlt : ‖δ⁻¹ • (x - a i)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
      have hxb : ‖x - a i‖ < δ := by simpa [mem_ball, dist_eq_norm] using hx
      exact (inv_mul_le_iff₀ hδ).2 (by linarith)
    simp [θ, b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hlt)]
  have hθ_ev1 : ∀ (i : Fin n) (x : E), 2 * δ < ‖x - a i‖ → θ i =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    fun i x hx ↦ by
      have hopen : IsOpen {y : E | 2 * δ < ‖y - a i‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ ?_
      have hdist : 2 ≤ dist (δ⁻¹ • (y - a i)) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
        exact (le_inv_mul_iff₀ hδ).2 (by linarith [show 2 * δ < ‖y - a i‖ from hy])
      simp [θ, b.zero_of_le_dist hdist]
  have hη_1 : ∀ x, (∀ i : Fin n, 2 * δ < ‖x - a i‖) → η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := fun x hx ↦ by
    have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, θ i y = 1 :=
      (eventually_all).2 fun i ↦ hθ_ev1 i x (hx i)
    exact hall.mono fun y hy ↦ Finset.prod_eq_one fun i _ ↦ hy i
  have hθ_fd : ∀ (i : Fin n) (x : E),
      ‖fderiv ℝ (θ i) x‖ ≤ (ball (a i) (3 * δ)).indicator (fun _ ↦ C₀ * δ⁻¹) x := fun i x ↦ by
    by_cases hx : x ∈ ball (a i) (3 * δ)
    · rw [indicator_of_mem hx]
      have hlin : HasFDerivAt (fun y : E ↦ δ⁻¹ • (y - a i))
          (δ⁻¹ • ContinuousLinearMap.id ℝ E) x :=
        ((hasFDerivAt_id x).sub_const (a i)).const_smul δ⁻¹
      have hbump : HasFDerivAt
          (fun y : E ↦ (b : E → ℝ) (δ⁻¹ • (y - a i)))
          ((fderiv ℝ (b : E → ℝ) (δ⁻¹ • (x - a i))).comp
            (δ⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
        ((b.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x hlin
      have hsub : fderiv ℝ (θ i) x =
          -((fderiv ℝ (b : E → ℝ) (δ⁻¹ • (x - a i))).comp
            (δ⁻¹ • ContinuousLinearMap.id ℝ E)) :=
        ((hasFDerivAt_const 1 x).sub hbump).congr_fderiv (zero_sub _)|>.fderiv
      rw [hsub, norm_neg]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (hf_le _) ((ContinuousLinearMap.opNorm_smul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le))
        (norm_nonneg _) hC₀).trans_eq ?_
      rw [Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
    · rw [indicator_of_notMem hx]
      have hgt : 2 * δ < ‖x - a i‖ := by
        rw [mem_ball, dist_eq_norm, not_lt] at hx; linarith
      rw [(hθ_ev1 i x hgt).fderiv_eq, fderiv_const_apply, norm_zero]
  refine ⟨η, hη_sm, hη_01, hη_0, hη_1, fun x ↦ ?_⟩
  rw [norm_gradient_eq_norm_fderiv,
    fderiv_finsetProd (fun i _ ↦ (hθ_sm i).differentiable (by simp) x)]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hp0 := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦ (hθ_01 j x).1
  have hp1 := Finset.prod_le_one₀ (fun j (_ : j ∈ Finset.univ.erase i) ↦ (hθ_01 j x).1)
    fun j _ ↦ (hθ_01 j x).2
  rw [norm_smul, Real.norm_of_nonneg hp0]
  calc (∏ j ∈ Finset.univ.erase i, θ j x) * ‖fderiv ℝ (θ i) x‖
      ≤ 1 * ‖fderiv ℝ (θ i) x‖ := mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)
    _ = ‖fderiv ℝ (θ i) x‖ := one_mul _
    _ ≤ (ball (a i) (3 * δ)).indicator (fun _ ↦ C₀ * δ⁻¹) x := hθ_fd i x

variable [MeasurableSpace E] [BorelSpace E]

/-- **Remark 2.2 (part 1):** In dimension `3 ≤ Module.finrank ℝ E`, `HypothesisH1 μ` implies
`HypothesisH3 μ a` (`δ⁻² ∫_{B(a_i, δ)} μ dx → 0` as `δ → 0⁺`) at every pole `a i`. -/
theorem hypothesisH3_of_hypothesisH1 (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) : HypothesisH3 μ a := fun i ↦
  tendsto_inv_sq_mul_setIntegral_ball_of_memW1pLoc_sqrt (h1.2.1.mono fun _ h ↦ h.le) h1.2.2.1
    hdim (a i)

private lemma nontrivial_of_hypothesisH3 {μ : E → ℝ} (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → E) (h3 : HypothesisH3 μ a) : Nontrivial E := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hμ0 : 0 < μ (0 : E) := ae_real_of_ae_volume_nonempty (ν := (volume : Measure E))
    (hμ_pos.mono fun x hx ↦ by rwa [Subsingleton.elim x 0] at hx)
  have hvol_pos : 0 < volume.real (univ : Set E) := by
    have hlt : volume (univ : Set E) < ⊤ := by
      have huniv : (univ : Set E) = closedBall (0 : E) 1 := by
        ext x; simp [Subsingleton.elim x 0]
      rw [huniv]; exact measure_closedBall_lt_top
    exact ENNReal.toReal_pos (IsOpen.measure_pos volume isOpen_univ ⟨0, trivial⟩).ne' hlt.ne
  let i0 : Fin n := ⟨0, hn⟩
  have hball : ∀ {δ : ℝ}, 0 < δ → ball (a i0) δ = univ := fun hδ ↦ by
    ext x; simp [Subsingleton.elim x (a i0), hδ]
  have heq : ∀ {δ : ℝ}, 0 < δ →
      δ⁻¹ ^ 2 * (∫ x in ball (a i0) δ, μ x ∂volume) = δ⁻¹ ^ 2 * (μ 0 * volume.real univ) :=
    fun hδ ↦ by
      rw [hball hδ, setIntegral_univ]
      have hconst : (fun x : E ↦ μ x) = fun _ ↦ μ 0 := funext fun x ↦ by
        rw [Subsingleton.elim x 0]
      rw [hconst, integral_const, smul_eq_mul]; ring
  have hcon : (fun δ : ℝ ↦ δ⁻¹ ^ 2 * ∫ x in ball (a i0) δ, μ x ∂volume) =ᶠ[𝓝[>] 0]
      fun δ ↦ δ⁻¹ ^ 2 * (μ 0 * volume.real univ) :=
    eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ heq hδ
  have hlim0 := (h3 i0).congr' hcon
  have hdiv : Tendsto (fun δ : ℝ ↦ δ⁻¹ ^ 2 * (μ 0 * volume.real univ)) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).atTop_mul_const
      (mul_pos hμ0 hvol_pos)
  obtain ⟨δ, hlt, hgt⟩ :=
    ((hlim0.eventually (gt_mem_nhds zero_lt_one)).and (hdiv.eventually_gt_atTop 1)).exists
  linarith

private lemma tendsto_finsetSum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_poleCutoff_error_sq {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_loc : LocallyIntegrable μ volume) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → E) (h3 : HypothesisH3 μ a) {u₀ : E → ℝ} {g₀ : E → E} {M : ℝ}
    (hu_mem : MemLp u₀ 2 (weightedLebesgue μ)) (hg_mem : MemLp g₀ 2 (weightedLebesgue μ))
    (hu_bdd : ∀ᵐ x ∂weightedLebesgue μ, |u₀ x| ≤ M) :
    ∃ (C₀ : ℝ) (r : ℕ → ℝ) (η : ℕ → E → ℝ), 0 ≤ C₀ ∧ (∀ k, 0 < r k) ∧
      (∀ k, ContDiff ℝ ∞ (η k)) ∧ (∀ k x, 0 ≤ η k x ∧ η k x ≤ 1) ∧
      (∀ k (i : Fin n), ∀ x ∈ ball (a i) (r k), η k x = 0) ∧
      (∀ k x, ‖∇ (η k) x‖ ≤ ∑ i : Fin n,
        (ball (a i) (3 * r k)).indicator (fun _ ↦ C₀ * (r k)⁻¹) x) ∧
      Tendsto (fun k ↦ (∫ x, ((η k x - 1) * u₀ x) ^ 2 ∂weightedLebesgue μ) +
        (2 * (∫ x, ‖(η k x - 1) • g₀ x‖ ^ 2 ∂weightedLebesgue μ) +
         2 * ∫ x, ‖u₀ x • ∇ (η k) x‖ ^ 2 ∂weightedLebesgue μ)) atTop (𝓝 0) := by
  have _ : Nontrivial E := nontrivial_of_hypothesisH3 hμ_pos hn a h3
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := hμ_pos.mono fun _ h ↦ h.le
  obtain ⟨C₀, hC₀, hcut⟩ := exists_poleCutoff_props a
  let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hr : ∀ k, 0 < r k := fun k ↦ inv_pos.2 (by positivity)
  choose η hη_sm hη_01 hη_0 hη_1 hη_grad using fun k ↦ hcut (r k) (hr k)
  have h_sub1 : ∀ k x, |η k x - 1| ≤ 1 := fun k x ↦ abs_le.mpr
    ⟨by linarith [(hη_01 k x).1], by linarith [(hη_01 k x).2]⟩
  have hae : ∀ᵐ x ∂weightedLebesgue μ, x ∉ Set.range a :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr
      (compl_mem_ae_iff.mpr ((Set.finite_range a).countable.measure_zero volume))
  have hη_lim : ∀ᵐ x ∂weightedLebesgue μ, Tendsto (fun k ↦ η k x) atTop (𝓝 1) := by
    refine hae.mono fun x hx ↦ tendsto_const_nhds.congr' ?_
    have hall : ∀ i : Fin n, ∀ᶠ k in atTop, 2 * r k < ‖x - a i‖ := fun i ↦ by
      have hne : 0 < ‖x - a i‖ := norm_sub_pos_iff.2 fun h ↦ hx ⟨i, h.symm⟩
      have hrt : Tendsto (fun k : ℕ ↦ 2 * r k) atTop (𝓝 0) := by
        simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      exact hrt.eventually (gt_mem_nhds hne)
    filter_upwards [(eventually_all).2 hall] with k hk
    exact (hη_1 k x hk).eq_of_nhds.symm
  have h1 : Tendsto (fun k ↦ ∫ x, ((η k x - 1) * u₀ x) ^ 2 ∂weightedLebesgue μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂weightedLebesgue μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ u₀ x ^ 2)
      (fun k ↦ (((hη_sm k).continuous.sub continuous_const).aestronglyMeasurable.mul
        hu_mem.aestronglyMeasurable).pow 2) hu_mem.integrable_sq (fun k ↦ Eventually.of_forall
        fun x ↦ ?_) (hη_lim.mono fun x hx ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      have hsq : (η k x - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs (η k x - 1)]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h_sub1 k x) 2
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    · simpa only [sub_self, zero_mul, zero_pow two_ne_zero] using
        ((hx.sub_const 1).mul_const (u₀ x)).pow 2
  have h2 : Tendsto (fun k ↦ ∫ x, ‖(η k x - 1) • g₀ x‖ ^ 2 ∂weightedLebesgue μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂weightedLebesgue μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g₀ x‖ ^ 2)
      (fun k ↦ (((hη_sm k).continuous.sub continuous_const).aestronglyMeasurable.smul
        hg_mem.aestronglyMeasurable).norm.pow 2) hg_mem.norm.integrable_sq
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) (hη_lim.mono fun x hx ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq : (η k x - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs (η k x - 1)]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h_sub1 k x) 2
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    · simpa only [sub_self, zero_smul, norm_zero, zero_pow two_ne_zero] using
        (((hx.sub_const 1).smul_const (g₀ x)).norm).pow 2
  have h3_lim : Tendsto (fun k ↦ ∫ x, ‖u₀ x • ∇ (η k) x‖ ^ 2 ∂weightedLebesgue μ) atTop
      (𝓝 0) := by
    let B_ball : ℕ → ℝ := fun k ↦ M ^ 2 * (n : ℝ) * (9 * C₀ ^ 2) *
      ∑ i : Fin n, (3 * r k)⁻¹ ^ 2 * ∫ x in ball (a i) (3 * r k), μ x ∂volume
    have hB_tend : Tendsto B_ball atTop (𝓝 0) := by
      have hsum : Tendsto (fun k ↦ ∑ i : Fin n, (3 * r k)⁻¹ ^ 2 *
          ∫ x in ball (a i) (3 * r k), μ x ∂volume) atTop (𝓝 (∑ _i : Fin n, (0 : ℝ))) := by
        refine tendsto_finsetSum_real Finset.univ fun i _ ↦ ?_
        have h3r : Tendsto (fun k : ℕ ↦ 3 * r k) atTop (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun k ↦ mul_pos (by norm_num) (hr k))
          simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
        exact (h3 i).comp h3r
      simpa [B_ball] using hsum.const_mul (M ^ 2 * (n : ℝ) * (9 * C₀ ^ 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun k ↦ ?_) hB_tend
    have hgη_c : Continuous (∇ (η k)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (((hη_sm k).of_le (by simp)).continuous_fderiv one_ne_zero)
    have h_meas : AEStronglyMeasurable (fun x ↦ ‖u₀ x • ∇ (η k) x‖ ^ 2) (weightedLebesgue μ) :=
      (hu_mem.aestronglyMeasurable.smul hgη_c.aestronglyMeasurable).norm.pow 2
    have h_ball_int : ∀ i : Fin n,
        Integrable (fun x ↦ (ball (a i) (3 * r k)).indicator (fun _ ↦ (1 : ℝ)) x)
          (weightedLebesgue μ) := fun i ↦ by
      rw [integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable hμ_nn]
      have heq_ind : (fun x ↦ μ x • (ball (a i) (3 * r k)).indicator (fun _ ↦ (1 : ℝ)) x) =
          (ball (a i) (3 * r k)).indicator μ := by
        ext x; by_cases hx : x ∈ ball (a i) (3 * r k) <;> simp [hx]
      rw [heq_ind, integrable_indicator_iff measurableSet_ball]
      exact (hμ_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    let Dom : E → ℝ := fun x ↦ M ^ 2 * (n : ℝ) * (C₀ ^ 2 * (r k)⁻¹ ^ 2) *
      ∑ i : Fin n, (ball (a i) (3 * r k)).indicator (fun _ ↦ (1 : ℝ)) x
    have hDom_int : Integrable Dom (weightedLebesgue μ) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ h_ball_int i).const_mul _
    have h_pt : (fun x ↦ ‖u₀ x • ∇ (η k) x‖ ^ 2) ≤ᵐ[weightedLebesgue μ] Dom := by
      filter_upwards [hu_bdd] with x hxM
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hu2 : u₀ x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (u₀ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hxM 2
      have hg2 : ‖∇ (η k) x‖ ^ 2 ≤ (n : ℝ) * (C₀ ^ 2 * (r k)⁻¹ ^ 2) *
          ∑ i : Fin n, (ball (a i) (3 * r k)).indicator (fun _ ↦ (1 : ℝ)) x := by
        have h1' : ‖∇ (η k) x‖ ^ 2 ≤ (∑ i : Fin n,
            (ball (a i) (3 * r k)).indicator (fun _ ↦ C₀ * (r k)⁻¹) x) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hη_grad k x) 2
        have h2' : (∑ i : Fin n,
            (ball (a i) (3 * r k)).indicator (fun _ ↦ C₀ * (r k)⁻¹) x) ^ 2 ≤
            ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ i : Fin n,
              ((ball (a i) (3 * r k)).indicator (fun _ ↦ C₀ * (r k)⁻¹) x) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        refine h1'.trans (h2'.trans_eq ?_)
        rw [Finset.card_univ, Fintype.card_fin, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : x ∈ ball (a i) (3 * r k)
        · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
        · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring
      calc u₀ x ^ 2 * ‖∇ (η k) x‖ ^ 2
          ≤ M ^ 2 * ((n : ℝ) * (C₀ ^ 2 * (r k)⁻¹ ^ 2) *
              ∑ i : Fin n, (ball (a i) (3 * r k)).indicator (fun _ ↦ (1 : ℝ)) x) :=
            mul_le_mul hu2 hg2 (sq_nonneg _) (sq_nonneg _)
        _ = Dom x := by dsimp [Dom]; ring
    have hint_k : Integrable (fun x ↦ ‖u₀ x • ∇ (η k) x‖ ^ 2) (weightedLebesgue μ) :=
      hDom_int.mono' h_meas (h_pt.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
    refine (integral_mono_ae hint_k hDom_int h_pt).trans_eq ?_
    dsimp [Dom, B_ball]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ h_ball_int i),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_weightedLebesgue_real hμ_meas hμ_nn]
    have heq_ball : ∫ x, (ball (a i) (3 * r k)).indicator (fun _ ↦ (1 : ℝ)) x * μ x ∂volume =
        ∫ x in ball (a i) (3 * r k), μ x ∂volume := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball (a i) (3 * r k) <;> simp [hx]
    rw [heq_ball, mul_inv, mul_pow, show (3 : ℝ)⁻¹ ^ 2 = (9 : ℝ)⁻¹ by norm_num]
    ring
  refine ⟨C₀, r, η, hC₀, hr, hη_sm, hη_01, hη_0, hη_grad, ?_⟩
  simpa using h1.add ((h2.const_mul 2).add (h3_lim.const_mul 2))

private lemma norm_sub_poleCutoff_sq_le {μ : E → ℝ} (u₁ u₂ : WeightedH1 μ (⊤ : Opens E))
    {η : E → ℝ} (hη_sm : ContDiff ℝ ∞ η) (hη_01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {u₀ : E → ℝ} {g₀ : E → E}
    (hu_mem : MemLp u₀ 2 (weightedLebesgue μ)) (hg_mem : MemLp g₀ 2 (weightedLebesgue μ))
    (hgrad_bdd : Integrable (fun x ↦ ‖u₀ x • ∇ η x‖ ^ 2) (weightedLebesgue μ))
    (hval1 : ⇑(WeightedH1.value u₁) =ᵐ[weightedLebesgue μ] fun x ↦ η x * u₀ x)
    (hgrad1 : ⇑(WeightedH1.gradient u₁) =ᵐ[weightedLebesgue μ] fun x ↦ η x • g₀ x + u₀ x • ∇ η x)
    (hval2 : ⇑(WeightedH1.value u₂) =ᵐ[weightedLebesgue μ] u₀)
    (hgrad2 : ⇑(WeightedH1.gradient u₂) =ᵐ[weightedLebesgue μ] g₀) :
    ‖u₁ - u₂‖ ^ 2 ≤ (∫ x, ((η x - 1) * u₀ x) ^ 2 ∂weightedLebesgue μ) +
      (2 * (∫ x, ‖(η x - 1) • g₀ x‖ ^ 2 ∂weightedLebesgue μ) +
       2 * ∫ x, ‖u₀ x • ∇ η x‖ ^ 2 ∂weightedLebesgue μ) := by
  rw [WeightedH1.norm_sq_eq_top]
  simp only [Opens.coe_top, WeightedH1.value_sub, WeightedH1.gradient_sub]
  have hval_sub_ae : ⇑(WeightedH1.value u₁ - WeightedH1.value u₂) =ᵐ[weightedLebesgue μ]
      ⇑(WeightedH1.value u₁) - ⇑(WeightedH1.value u₂) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_sub (WeightedH1.value u₁) (WeightedH1.value u₂)
  have hgrad_sub_ae : ⇑(WeightedH1.gradient u₁ - WeightedH1.gradient u₂) =ᵐ[weightedLebesgue μ]
      ⇑(WeightedH1.gradient u₁) - ⇑(WeightedH1.gradient u₂) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_sub (WeightedH1.gradient u₁) (WeightedH1.gradient u₂)
  have hval_sub : (∫ x, (WeightedH1.value u₁ - WeightedH1.value u₂) x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ((η x - 1) * u₀ x) ^ 2 ∂weightedLebesgue μ := by
    refine integral_congr_ae ?_
    filter_upwards [hval1, hval2, hval_sub_ae] with x hp hq hsub
    rw [hsub, Pi.sub_apply, hp, hq]; ring
  have h_sub1 : ∀ x, |η x - 1| ≤ 1 := fun x ↦ abs_le.mpr
    ⟨by linarith [(hη_01 x).1], by linarith [(hη_01 x).2]⟩
  have hi_a : Integrable (fun x ↦ ‖(η x - 1) • g₀ x‖ ^ 2) (weightedLebesgue μ) := by
    have hm : MemLp (fun x ↦ (η x - 1) • g₀ x) 2 (weightedLebesgue μ) :=
      MemLp.of_le_mul (c := 1) hg_mem
        ((hη_sm.continuous.sub continuous_const).aestronglyMeasurable.smul
          hg_mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
            rw [one_mul, norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (h_sub1 x))
    exact hm.norm.integrable_sq
  have hgη_c : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hη_sm.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hsq_add (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hgrad_le :
      (∫ x, ‖(WeightedH1.gradient u₁ - WeightedH1.gradient u₂) x‖ ^ 2 ∂weightedLebesgue μ) ≤
        2 * (∫ x, ‖(η x - 1) • g₀ x‖ ^ 2 ∂weightedLebesgue μ) +
          2 * ∫ x, ‖u₀ x • ∇ η x‖ ^ 2 ∂weightedLebesgue μ := by
    have hpt : (fun x ↦ ‖(WeightedH1.gradient u₁ - WeightedH1.gradient u₂) x‖ ^ 2)
        =ᵐ[weightedLebesgue μ] fun x ↦ ‖(η x - 1) • g₀ x + u₀ x • ∇ η x‖ ^ 2 := by
      filter_upwards [hgrad1, hgrad2, hgrad_sub_ae] with x hp hq hsub
      rw [hsub, Pi.sub_apply, hp, hq]
      congr 1; rw [sub_smul, one_smul]; abel_nf
    have h_meas_sum : AEStronglyMeasurable (fun x ↦ ‖(η x - 1) • g₀ x + u₀ x • ∇ η x‖ ^ 2)
        (weightedLebesgue μ) :=
      ((((hη_sm.continuous.sub continuous_const).aestronglyMeasurable.smul
        hg_mem.aestronglyMeasurable).add
        (hu_mem.aestronglyMeasurable.smul hgη_c.aestronglyMeasurable)).norm.pow 2)
    have h_lhs_int : Integrable (fun x ↦ ‖(η x - 1) • g₀ x + u₀ x • ∇ η x‖ ^ 2)
        (weightedLebesgue μ) :=
      ((hi_a.const_mul 2).add (hgrad_bdd.const_mul 2)).mono' h_meas_sum
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hsq_add _ _)
    rw [integral_congr_ae hpt, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi_a.const_mul 2) (hgrad_bdd.const_mul 2)]
    exact integral_mono h_lhs_int ((hi_a.const_mul 2).add (hgrad_bdd.const_mul 2)) fun x ↦
      hsq_add _ _
  rw [hval_sub]; linarith

/-- **Remark 2.2 (part 2):** Smooth compactly supported functions supported away from `Set.range a`
(`tsupport ψ ⊆ (Set.range a)ᶜ`) are dense in `𝓓((⊤ : Opens E), ℝ)` with respect to the
`WeightedH1 μ ⊤` norm under `HypothesisH3 μ a`. -/
theorem exists_testFunction_compl_poles_approx {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_loc : LocallyIntegrable μ volume) {n : ℕ}
    (a : Fin n → E) (h3 : HypothesisH3 μ a) (φ : 𝓓((⊤ : Opens E), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓((⊤ : Opens E), ℝ), tsupport (ψ : E → ℝ) ⊆ (Set.range a)ᶜ ∧
      ‖WeightedH1.ofContDiffCompactSupport (w := μ) (Ω := (⊤ : Opens E)) (ψ : E → ℝ)
          (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport (subset_univ _)
          (hμ_loc.locallyIntegrableOn _) -
        WeightedH1.ofContDiffCompactSupport (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
          (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
          (hμ_loc.locallyIntegrableOn _)‖ < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨φ, by simp, by simpa using hε⟩
  let u_φ : WeightedH1 μ (⊤ : Opens E) := WeightedH1.ofContDiffCompactSupport
    (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    (subset_univ _) (hμ_loc.locallyIntegrableOn _)
  have hval_φ : ⇑(WeightedH1.value u_φ) =ᵐ[weightedLebesgue μ] (φ : E → ℝ) := by
    simpa only [u_φ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hgrad_φ : ⇑(WeightedH1.gradient u_φ) =ᵐ[weightedLebesgue μ] ∇ (φ : E → ℝ) := by
    simpa only [u_φ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn φ.continuous.continuousOn
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hφ_bdd : ∀ x, |(φ : E → ℝ) x| ≤ M := fun x ↦ by
    by_cases hxt : x ∈ tsupport (φ : E → ℝ)
    · exact (hM₀ x hxt).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxt, abs_zero]; exact hM
  have hu_mem : MemLp (φ : E → ℝ) 2 (weightedLebesgue μ) := by
    have h0 : MemLp (WeightedH1.value u_φ) 2 (weightedLebesgue μ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.value u_φ)
    exact h0.ae_eq hval_φ
  have hg_mem : MemLp (∇ (φ : E → ℝ)) 2 (weightedLebesgue μ) := by
    have h0 : MemLp (WeightedH1.gradient u_φ) 2 (weightedLebesgue μ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient u_φ)
    exact h0.ae_eq hgrad_φ
  obtain ⟨C₀, r, η, hC₀, hr, hη_sm, hη_01, hη_0, hη_grad, hlim⟩ :=
    tendsto_poleCutoff_error_sq hμ_meas hμ_pos hμ_loc hn a h3 hu_mem hg_mem
      (Eventually.of_forall hφ_bdd)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  let ψ_fun : E → ℝ := fun x ↦ η k x * (φ : E → ℝ) x
  have hψ_sm : ContDiff ℝ ∞ ψ_fun := (hη_sm k).mul φ.contDiff
  have hψ_cpt : HasCompactSupport ψ_fun := φ.hasCompactSupport.mul_left
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ_fun, hψ_sm, hψ_cpt, subset_univ _⟩
  let u_ψ : WeightedH1 μ (⊤ : Opens E) := WeightedH1.ofContDiffCompactSupport
    (w := μ) (Ω := (⊤ : Opens E)) (ψ : E → ℝ) (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
    (subset_univ _) (hμ_loc.locallyIntegrableOn _)
  have htsupp : tsupport (ψ : E → ℝ) ⊆ (Set.range a)ᶜ := by
    refine (closure_minimal (t := (⋃ i : Fin n, ball (a i) (r k))ᶜ) (fun x hx hmem ↦ ?_)
      (isOpen_iUnion fun _ ↦ isOpen_ball).isClosed_compl).trans ?_
    · rw [mem_iUnion] at hmem
      rcases hmem with ⟨i, hi⟩
      exact hx (by simp [ψ, ψ_fun, hη_0 k i x hi])
    · intro x hx hmem
      rcases hmem with ⟨i, rfl⟩
      exact hx (mem_iUnion.mpr ⟨i, mem_ball_self (hr k)⟩)
  refine ⟨ψ, htsupp, ?_⟩
  have hval_ψ : ⇑(WeightedH1.value u_ψ) =ᵐ[weightedLebesgue μ] fun x ↦ η k x * (φ : E → ℝ) x := by
    have h0 : ⇑(WeightedH1.value u_ψ) =ᵐ[weightedLebesgue μ] (ψ : E → ℝ) := by
      simpa only [u_ψ, Opens.coe_top, Measure.restrict_univ] using
        WeightedH1.value_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (ψ : E → ℝ)
          (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport (subset_univ _)
          (hμ_loc.locallyIntegrableOn _)
    exact h0.trans (Eventually.of_forall fun _ ↦ rfl)
  have hgrad_ψ : ⇑(WeightedH1.gradient u_ψ) =ᵐ[weightedLebesgue μ]
      fun x ↦ η k x • ∇ (φ : E → ℝ) x + (φ : E → ℝ) x • ∇ (η k) x := by
    have h1' : ⇑(WeightedH1.gradient u_ψ) =ᵐ[weightedLebesgue μ] ∇ (ψ : E → ℝ) := by
      simpa only [u_ψ, Opens.coe_top, Measure.restrict_univ] using
        WeightedH1.gradient_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (ψ : E → ℝ)
          (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport (subset_univ _)
          (hμ_loc.locallyIntegrableOn _)
    refine h1'.trans (Eventually.of_forall fun x ↦ ?_)
    have hdη := (hη_sm k).differentiable (by simp) x
    have hdφ := φ.contDiff.differentiable (by simp) x
    have hmul : HasFDerivAt ψ_fun (η k x • fderiv ℝ (φ : E → ℝ) x +
        (φ : E → ℝ) x • fderiv ℝ (η k) x) x :=
      hdη.hasFDerivAt.mul hdφ.hasFDerivAt
    apply (hasGradientAt_iff_hasFDerivAt.mpr _).gradient
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  have hgη_bd : ∀ x, ‖∇ (η k) x‖ ≤ (n : ℝ) * (C₀ * (r k)⁻¹) := fun x ↦ by
    refine (hη_grad k x).trans ?_
    calc (∑ i : Fin n, (ball (a i) (3 * r k)).indicator (fun _ ↦ C₀ * (r k)⁻¹) x)
        ≤ ∑ _i : Fin n, C₀ * (r k)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          by_cases hx : x ∈ ball (a i) (3 * r k)
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx]; exact mul_nonneg hC₀ (inv_nonneg.mpr (hr k).le)
      _ = (n : ℝ) * (C₀ * (r k)⁻¹) := by simp
  have hgη_c : Continuous (∇ (η k)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (((hη_sm k).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hgrad_bdd : Integrable (fun x ↦ ‖(φ : E → ℝ) x • ∇ (η k) x‖ ^ 2) (weightedLebesgue μ) := by
    have hm : MemLp (fun x ↦ (φ : E → ℝ) x • ∇ (η k) x) 2 (weightedLebesgue μ) :=
      MemLp.of_le_mul (c := (n : ℝ) * (C₀ * (r k)⁻¹)) hu_mem
        (φ.continuous.aestronglyMeasurable.smul hgη_c.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm ((n : ℝ) * (C₀ * (r k)⁻¹))]
          exact mul_le_mul_of_nonneg_left (hgη_bd x) (abs_nonneg _))
    exact hm.norm.integrable_sq
  have hnorm_sq := norm_sub_poleCutoff_sq_le u_ψ u_φ (hη_sm k) (hη_01 k) hu_mem hg_mem
    hgrad_bdd hval_ψ hgrad_ψ hval_φ hgrad_φ
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hnorm_sq.trans_lt hk)

/-- **Remark 2.2 (part 3):** Under `HypothesisH1 μ` and `HypothesisH3 μ a`, bounded compactly
supported functions in `WeightedH1 μ ⊤` vanishing a.e. in an open neighborhood of `Set.range a`
are dense in `WeightedH1 μ ⊤`. -/
theorem exists_bdd_compactSupport_compl_poles_approx {μ : E → ℝ} (h1 : HypothesisH1 μ)
    {n : ℕ} (a : Fin n → E) (h3 : HypothesisH3 μ a) (u : WeightedH1 μ (⊤ : Opens E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : WeightedH1 μ (⊤ : Opens E)) (M r : ℝ) (K : Set E), 0 ≤ M ∧ 0 < r ∧ IsCompact K ∧
      (∀ᵐ x ∂volume, |WeightedH1.value v x| ≤ M) ∧
      (∀ᵐ x ∂volume, x ∉ K → WeightedH1.value v x = 0 ∧ WeightedH1.gradient v x = 0) ∧
      (∀ᵐ x ∂volume, (∃ i : Fin n, x ∈ ball (a i) r) →
        WeightedH1.value v x = 0 ∧ WeightedH1.gradient v x = 0) ∧
      ‖u - v‖ < ε := by
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1
  obtain ⟨w, M, K, hM0, hK, hw_bdd, hw_supp, huw⟩ :=
    WeightedH1.exists_bdd_compactSupport_approx hμ_meas hμ_pos u (half_pos hε)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨w, M, 1, K, hM0, zero_lt_one, hK, hw_bdd, hw_supp, ?_, huw.trans (half_lt_self hε)⟩
    exact Eventually.of_forall fun _ ⟨i, _⟩ ↦ Fin.elim0 i
  have hμ_loc : LocallyIntegrable μ volume :=
    locallyIntegrable_of_memW1pLoc_sqrt (hμ_pos.mono fun _ h ↦ h.le) hμ_sqrt
  have hu_mem : MemLp (WeightedH1.value w) 2 (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.value w)
  have hg_mem : MemLp (WeightedH1.gradient w) 2 (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient w)
  have hw_bdd_w : ∀ᵐ x ∂weightedLebesgue μ, |WeightedH1.value w x| ≤ M :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr hw_bdd
  obtain ⟨C₀, r, η, hC₀, hr, hη_sm, hη_01, hη_0, hη_grad, hlim⟩ :=
    tendsto_poleCutoff_error_sq hμ_meas hμ_pos hμ_loc hn a h3 hu_mem hg_mem hw_bdd_w
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε)))).exists
  have hη_abs : ∀ x, |η k x| ≤ 1 := fun x ↦ (abs_of_nonneg (hη_01 k x).1).symm ▸ (hη_01 k x).2
  have hgη_bd : ∀ x, ‖∇ (η k) x‖ ≤ (n : ℝ) * (C₀ * (r k)⁻¹) := fun x ↦ by
    refine (hη_grad k x).trans ?_
    calc (∑ i : Fin n, (ball (a i) (3 * r k)).indicator (fun _ ↦ C₀ * (r k)⁻¹) x)
        ≤ ∑ _i : Fin n, C₀ * (r k)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          by_cases hx : x ∈ ball (a i) (3 * r k)
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx]; exact mul_nonneg hC₀ (inv_nonneg.mpr (hr k).le)
      _ = (n : ℝ) * (C₀ * (r k)⁻¹) := by simp
  let v := WeightedH1.contDiffSMul hμ_meas (ae_restrict_of_ae hμ_pos) (η k) (hη_sm k)
    hη_abs hgη_bd w
  have hv_val_w : ⇑(WeightedH1.value v) =ᵐ[weightedLebesgue μ]
      fun x ↦ η k x * WeightedH1.value w x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_contDiffSMul_ae hμ_meas (ae_restrict_of_ae hμ_pos) (η k) (hη_sm k)
        hη_abs hgη_bd w
  have hv_grad_w : ⇑(WeightedH1.gradient v) =ᵐ[weightedLebesgue μ]
      fun x ↦ η k x • WeightedH1.gradient w x + WeightedH1.value w x • ∇ (η k) x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_contDiffSMul_ae hμ_meas (ae_restrict_of_ae hμ_pos) (η k) (hη_sm k)
        hη_abs hgη_bd w
  have hv_val : ⇑(WeightedH1.value v) =ᵐ[volume] fun x ↦ η k x * WeightedH1.value w x :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mp hv_val_w
  have hv_grad : ⇑(WeightedH1.gradient v) =ᵐ[volume]
      fun x ↦ η k x • WeightedH1.gradient w x + WeightedH1.value w x • ∇ (η k) x :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mp hv_grad_w
  have hgη_c : Continuous (∇ (η k)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (((hη_sm k).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hgrad_bdd : Integrable (fun x ↦ ‖WeightedH1.value w x • ∇ (η k) x‖ ^ 2)
      (weightedLebesgue μ) := by
    have hm : MemLp (fun x ↦ WeightedH1.value w x • ∇ (η k) x) 2 (weightedLebesgue μ) :=
      MemLp.of_le_mul (c := (n : ℝ) * (C₀ * (r k)⁻¹)) hu_mem
        (hu_mem.aestronglyMeasurable.smul hgη_c.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm ((n : ℝ) * (C₀ * (r k)⁻¹))]
          exact mul_le_mul_of_nonneg_left (hgη_bd x) (abs_nonneg _))
    exact hm.norm.integrable_sq
  have hvw_sq := norm_sub_poleCutoff_sq_le v w (hη_sm k) (hη_01 k) hu_mem hg_mem hgrad_bdd
    hv_val_w hv_grad_w EventuallyEq.rfl EventuallyEq.rfl
  have hvw : ‖w - v‖ < ε / 2 := by
    rw [norm_sub_rev]
    exact (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp (hvw_sq.trans_lt hk)
  refine ⟨v, M, r k, K, hM0, hr k, hK, ?_, ?_, ?_,
    (norm_sub_le_norm_sub_add_norm_sub u w v).trans_lt (by linarith)⟩
  · filter_upwards [hv_val, hw_bdd] with x hv hw
    rw [hv, abs_mul]
    exact (mul_le_mul (hη_abs x) hw (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · filter_upwards [hv_val, hv_grad, hw_supp] with x hv hg hws hxK
    have hw0 := hws hxK
    simp [hv, hg, hw0.1, hw0.2]
  · filter_upwards [hv_val, hv_grad] with x hv hg ⟨i, hi⟩
    have hev : η k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hi) fun y hy ↦ hη_0 k i y hy
    have hgrad0 : ∇ (η k) x = 0 := by
      rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    simp [hv, hg, hev.eq_of_nhds, hgrad0]

/-- Specialization of Theorem 2.1 (`\label{ineq 1}` and `\label{ineq 2}`) to smooth compactly
supported test functions `φ : 𝓓((⊤ : Opens E), ℝ)`. -/
theorem weightedMultipolarHardy_testFunction (hdim : 3 ≤ Module.finrank ℝ E)
    {μ : E → ℝ} (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ C_μ)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    canaleConstant (Module.finrank ℝ E) n K_μ *
        (∫ x, multipolarPotential a x * (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ) ≤
      (∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
        ∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
          (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ ∧
    canaleConstant (Module.finrank ℝ E) n K_μ *
        (∫ x, multipolarPotential a x * (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ) ≤
      (∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ := by
  have hμ_loc : LocallyIntegrable μ volume :=
    locallyIntegrable_of_memW1pLoc_sqrt (h1.2.1.mono fun _ h ↦ h.le) h1.2.2.1
  let ψ := WeightedH1.ofContDiffCompactSupport (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _) (hμ_loc.locallyIntegrableOn _)
  have hval : ⇑(WeightedH1.value ψ) =ᵐ[weightedLebesgue μ] (φ : E → ℝ) := by
    simpa only [ψ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hgrad : ⇑(WeightedH1.gradient ψ) =ᵐ[weightedLebesgue μ] ∇ (φ : E → ℝ) := by
    simpa only [ψ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hineq := weightedMultipolarHardy hdim h1 a h2 ψ
  have h1' : (∫ x, multipolarPotential a x * WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, multipolarPotential a x * (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ :=
    integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2' : (∫ x, ‖WeightedH1.gradient ψ x‖ ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ :=
    integral_congr_ae (hgrad.mono fun x hx ↦ by dsimp only; rw [hx])
  have h3' : (∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
      WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
        (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ :=
    integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
  have h4' : (∫ x, WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ :=
    integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
  refine ⟨?_, ?_⟩
  · have ha := hineq.2.2.1
    rwa [h1', h2', h3'] at ha
  · have hb := hineq.2.2.2
    rwa [h1', h2', h4'] at hb

private lemma continuousOn_finsetSum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_multipolarPotential {X : Type*} [NormedAddCommGroup X]
    {n : ℕ} (a : Fin n → X) :
    ContinuousOn (multipolarPotential a) (Set.range a)ᶜ := by
  have heq : multipolarPotential a = fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) := funext (multipolarPotential_def a)
  rw [heq]
  refine continuousOn_const.mul (continuousOn_finsetSum_real Finset.univ fun i _ ↦
    continuousOn_finsetSum_real (Finset.univ.erase i) fun j _ ↦
      continuousOn_const.div ?_ fun x hx ↦ ?_)
  · exact (((continuous_id.sub continuous_const).norm.pow 2).mul
      ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  · have hxi : ‖x - a i‖ ≠ 0 := (norm_sub_pos_iff.2 fun h ↦ hx ⟨i, h.symm⟩).ne'
    have hxj : ‖x - a j‖ ≠ 0 := (norm_sub_pos_iff.2 fun h ↦ hx ⟨j, h.symm⟩).ne'
    positivity

private lemma integrable_multipolarPotential_mul_testFunction_sq {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x)
    (hμ_loc : LocallyIntegrable μ volume) {n : ℕ} (a : Fin n → E)
    (ψ : 𝓓((⊤ : Opens E), ℝ)) (hsupp : tsupport (ψ : E → ℝ) ⊆ (Set.range a)ᶜ) :
    Integrable (fun x ↦ multipolarPotential a x * (ψ : E → ℝ) x ^ 2) (weightedLebesgue μ) := by
  rw [integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable
    (hμ_pos.mono fun _ h ↦ h.le)]
  set K : Set E := tsupport (ψ : E → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport
  obtain ⟨M_V, hM_V⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_multipolarPotential a).mono hsupp)
  obtain ⟨M_ψ, hM_ψ⟩ := hK.exists_bound_of_continuousOn ψ.continuous.continuousOn
  set C : ℝ := max M_V 0 * (max M_ψ 0) ^ 2
  have hdom : Integrable (K.indicator fun x ↦ C * ‖μ x‖) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr
      ((hμ_loc.integrableOn_isCompact hK).norm.const_mul C)
  have hg_meas : AEStronglyMeasurable
      (fun x ↦ μ x • (multipolarPotential a x * (ψ : E → ℝ) x ^ 2)) volume :=
    hμ_meas.aestronglyMeasurable.smul
      ((measurable_multipolarPotential a).mul
        (ψ.continuous.measurable.pow_const 2)).aestronglyMeasurable
  refine hdom.mono' hg_meas (Eventually.of_forall fun x ↦ ?_)
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have hV : ‖multipolarPotential a x‖ ≤ max M_V 0 := (hM_V x hxK).trans (le_max_left _ _)
    have hψ : |(ψ : E → ℝ) x| ≤ max M_ψ 0 := by
      simpa only [Real.norm_eq_abs] using (hM_ψ x hxK).trans (le_max_left _ _)
    have hψ2 : (ψ : E → ℝ) x ^ 2 ≤ (max M_ψ 0) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ψ : E → ℝ) x)]) hψ
    calc ‖μ x‖ * (‖multipolarPotential a x‖ * (ψ : E → ℝ) x ^ 2)
        ≤ ‖μ x‖ * (max M_V 0 * (max M_ψ 0) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hV hψ2 (sq_nonneg _) (le_max_right _ _)) (norm_nonneg _)
      _ = C * ‖μ x‖ := by ring
  · rw [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK]
    simp

/-- **Remark 2.2 (part 4):** Under `HypothesisH1 μ` and `HypothesisH3 μ a`, if the weighted
multipolar Hardy inequality (`\label{ineq 2}`) with constant `c > 0` holds for all smooth
compactly supported test functions supported away from the poles (`tsupport ψ ⊆ (Set.range a)ᶜ`),
then it extends by `H_3)`-density (`exists_testFunction_compl_poles_approx`) and Fatou's lemma
to every test function `φ : 𝓓((⊤ : Opens E), ℝ)`. -/
theorem weightedMultipolarHardy_testFunction_of_compl_poles {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {c C_μ : ℝ} (hc : 0 < c)
    (h3 : HypothesisH3 μ a)
    (hbase : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), tsupport (ψ : E → ℝ) ⊆ (Set.range a)ᶜ →
      c * (∫ x, multipolarPotential a x * (ψ : E → ℝ) x ^ 2 ∂weightedLebesgue μ) ≤
        (∫ x, ‖∇ (ψ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
          C_μ * ∫ x, (ψ : E → ℝ) x ^ 2 ∂weightedLebesgue μ)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x ↦ multipolarPotential a x * (φ : E → ℝ) x ^ 2)
        (weightedLebesgue μ) ∧
      c * (∫ x, multipolarPotential a x * (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ) ≤
        (∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
          C_μ * ∫ x, (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ := by
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1
  have hμ_loc : LocallyIntegrable μ volume :=
    locallyIntegrable_of_memW1pLoc_sqrt (hμ_pos.mono fun _ h ↦ h.le) hμ_sqrt
  let toWH1 : 𝓓((⊤ : Opens E), ℝ) → WeightedH1 μ (⊤ : Opens E) := fun η ↦
    WeightedH1.ofContDiffCompactSupport (w := μ) (Ω := (⊤ : Opens E)) (η : E → ℝ)
      (η.contDiff.of_le (by simp)) η.hasCompactSupport (subset_univ _)
      (hμ_loc.locallyIntegrableOn _)
  have hval : ∀ η : 𝓓((⊤ : Opens E), ℝ),
      ⇑(WeightedH1.value (toWH1 η)) =ᵐ[weightedLebesgue μ] (η : E → ℝ) := fun η ↦ by
    simpa only [toWH1, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (η : E → ℝ)
        (η.contDiff.of_le (by simp)) η.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hgrad : ∀ η : 𝓓((⊤ : Opens E), ℝ),
      ⇑(WeightedH1.gradient (toWH1 η)) =ᵐ[weightedLebesgue μ] ∇ (η : E → ℝ) := fun η ↦ by
    simpa only [toWH1, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (η : E → ℝ)
        (η.contDiff.of_le (by simp)) η.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hex : ∀ k : ℕ, ∃ ψ_k : 𝓓((⊤ : Opens E), ℝ), tsupport (ψ_k : E → ℝ) ⊆ (Set.range a)ᶜ ∧
      ‖toWH1 ψ_k - toWH1 φ‖ < ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ exists_testFunction_compl_poles_approx hμ_meas hμ_pos hμ_loc a h3 φ (by positivity)
  choose ψ hψ_supp hψ_norm using hex
  have htend : Tendsto (fun k ↦ toWH1 (ψ k)) atTop (𝓝 (toWH1 φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) (fun k ↦ (hψ_norm k).le)
  have hval_tend := (WeightedH1.tendsto_iff_value_gradient.mp htend).1
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
  have hae_wh1 : ∀ᵐ x ∂weightedLebesgue μ,
      Tendsto (fun j ↦ WeightedH1.value (toWH1 (ψ (ns j))) x) atTop
        (𝓝 (WeightedH1.value (toWH1 φ) x)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hae
  have hae_lim : ∀ᵐ x ∂weightedLebesgue μ,
      Tendsto (fun j ↦ (ψ (ns j) : E → ℝ) x) atTop (𝓝 ((φ : E → ℝ) x)) := by
    filter_upwards [hae_wh1, ae_all_iff.mpr fun j ↦ hval (ψ (ns j)), hval φ]
      with x hx hj hφ
    simpa only [hj, hφ] using hx
  have htend_sub : Tendsto (fun j ↦ toWH1 (ψ (ns j))) atTop (𝓝 (toWH1 φ)) :=
    htend.comp hns.tendsto_atTop
  have hint_val_eq : ∀ η : 𝓓((⊤ : Opens E), ℝ),
      (∫ x, (η : E → ℝ) x ^ 2 ∂weightedLebesgue μ) =
        ∫ x, WeightedH1.value (toWH1 η) x ^ 2 ∂weightedLebesgue μ := fun η ↦
    integral_congr_ae ((hval η).symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_grad_eq : ∀ η : 𝓓((⊤ : Opens E), ℝ),
      (∫ x, ‖∇ (η : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) =
        ∫ x, ‖WeightedH1.gradient (toWH1 η) x‖ ^ 2 ∂weightedLebesgue μ := fun η ↦
    integral_congr_ae ((hgrad η).symm.mono fun x hx ↦ by dsimp only; rw [hx])
  set B : ℝ := (∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
    C_μ * ∫ x, (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ
  have hB_tend : Tendsto
      (fun j ↦ (∫ x, ‖∇ (ψ (ns j) : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, (ψ (ns j) : E → ℝ) x ^ 2 ∂weightedLebesgue μ)
      atTop (𝓝 B) := by
    simp_rw [hint_grad_eq, hint_val_eq]
    rw [show B = (∫ x, ‖WeightedH1.gradient (toWH1 φ) x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, WeightedH1.value (toWH1 φ) x ^ 2 ∂weightedLebesgue μ by
      dsimp only [B]; rw [hint_grad_eq φ, hint_val_eq φ]]
    exact (tendsto_integral_norm_gradient_sq_of_tendsto_weightedH1 htend_sub).add
      ((tendsto_integral_value_sq_of_tendsto_weightedH1 htend_sub).const_mul C_μ)
  set f_φ : E → ℝ := fun x ↦ c * (multipolarPotential a x * (φ : E → ℝ) x ^ 2)
  set f_j : ℕ → E → ℝ := fun j x ↦ c * (multipolarPotential a x * (ψ (ns j) : E → ℝ) x ^ 2)
  have hf_φ_nn : ∀ x, 0 ≤ f_φ x := fun x ↦
    mul_nonneg hc.le (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))
  have hf_j_nn : ∀ j x, 0 ≤ f_j j x := fun j x ↦
    mul_nonneg hc.le (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))
  have hf_φ_meas : AEStronglyMeasurable f_φ (weightedLebesgue μ) :=
    (measurable_const.mul ((measurable_multipolarPotential a).mul
      (φ.continuous.measurable.pow_const 2))).aestronglyMeasurable
  have hf_j_meas : ∀ j, AEStronglyMeasurable (f_j j) (weightedLebesgue μ) := fun j ↦
    (measurable_const.mul ((measurable_multipolarPotential a).mul
      ((ψ (ns j)).continuous.measurable.pow_const 2))).aestronglyMeasurable
  have hf_j_int : ∀ j, Integrable (f_j j) (weightedLebesgue μ) := fun j ↦
    (integrable_multipolarPotential_mul_testFunction_sq hμ_meas hμ_pos hμ_loc a
      (ψ (ns j)) (hψ_supp (ns j))).const_mul c
  have hf_j_le : ∀ j, ∫ x, f_j j x ∂weightedLebesgue μ ≤
      (∫ x, ‖∇ (ψ (ns j) : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, (ψ (ns j) : E → ℝ) x ^ 2 ∂weightedLebesgue μ := fun j ↦ by
    simpa only [f_j, integral_const_mul] using hbase (ψ (ns j)) (hψ_supp (ns j))
  have hB_nn : 0 ≤ B := ge_of_tendsto hB_tend (Eventually.of_forall fun j ↦
    (integral_nonneg (hf_j_nn j)).trans (hf_j_le j))
  have hfatou : ∫⁻ x, ENNReal.ofReal (f_φ x) ∂weightedLebesgue μ ≤ ENNReal.ofReal B := by
    have hlim_ae : (fun x ↦ ENNReal.ofReal (f_φ x)) =ᵐ[weightedLebesgue μ]
        fun x ↦ liminf (fun j ↦ ENNReal.ofReal (f_j j x)) atTop :=
      hae_lim.mono fun x hx ↦ by
        have ht : Tendsto (fun j ↦ ENNReal.ofReal (f_j j x)) atTop
            (𝓝 (ENNReal.ofReal (f_φ x))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((hx.pow 2).const_mul _).const_mul _)
        exact ht.liminf_eq.symm
    rw [lintegral_congr_ae hlim_ae]
    have hm_ofReal : ∀ j, AEMeasurable (fun x ↦ ENNReal.ofReal (f_j j x)) (weightedLebesgue μ) :=
      fun j ↦ (hf_j_meas j).aemeasurable.ennreal_ofReal
    have hle_liminf : liminf
        (fun j ↦ ∫⁻ x, ENNReal.ofReal (f_j j x) ∂weightedLebesgue μ) atTop ≤ ENNReal.ofReal B := by
      have h_int_j : ∀ j,
          ∫⁻ x, ENNReal.ofReal (f_j j x) ∂weightedLebesgue μ ≤
            ENNReal.ofReal ((∫ x, ‖∇ (ψ (ns j) : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
              C_μ * ∫ x, (ψ (ns j) : E → ℝ) x ^ 2 ∂weightedLebesgue μ) := fun j ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hf_j_int j)
          (Eventually.of_forall (hf_j_nn j))]
        exact ENNReal.ofReal_le_ofReal (hf_j_le j)
      have hlim_B : Tendsto
          (fun j ↦ ENNReal.ofReal ((∫ x, ‖∇ (ψ (ns j) : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
            C_μ * ∫ x, (ψ (ns j) : E → ℝ) x ^ 2 ∂weightedLebesgue μ))
          atTop (𝓝 (ENNReal.ofReal B)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB_tend
      calc liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (f_j j x) ∂weightedLebesgue μ) atTop
          ≤ liminf (fun j ↦ ENNReal.ofReal
              ((∫ x, ‖∇ (ψ (ns j) : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
                C_μ * ∫ x, (ψ (ns j) : E → ℝ) x ^ 2 ∂weightedLebesgue μ)) atTop :=
            liminf_le_liminf (Eventually.of_forall h_int_j)
        _ = ENNReal.ofReal B := hlim_B.liminf_eq
    exact (lintegral_liminf_le' hm_ofReal).trans hle_liminf
  obtain ⟨hf_φ_int, hf_φ_le⟩ := integrable_and_integral_le_of_lintegral_ofReal
    hf_φ_meas (Eventually.of_forall hf_φ_nn) hB_nn hfatou
  refine ⟨?_, ?_⟩
  · simpa only [f_φ, inv_mul_cancel_left₀ hc.ne'] using hf_φ_int.const_mul c⁻¹
  · simpa only [f_φ, integral_const_mul] using hf_φ_le

end Remark22

/-! ### Remark 2.3: Unit-weight specialization (`μ = 1, K_μ = 0, C_μ = 0`) -/

section Remark23

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Constant unit weight `μ = 1` satisfies `HypothesisH1`. -/
theorem hypothesisH1_const_one : HypothesisH1 (fun _ : E ↦ (1 : ℝ)) := by
  refine ⟨aemeasurable_const, ae_of_all _ fun _ ↦ zero_lt_one, memW1pLoc_const 2 ⊤ (√1), ?_⟩
  simpa using (locallyIntegrable_const (1 : ℝ) : LocallyIntegrable (fun _ : E ↦ (1 : ℝ)) volume)

/-- Constant unit weight `μ = 1` satisfies `HypothesisH2` with `K_μ = 0` and `C_μ = 0` whenever
`3 ≤ Module.finrank ℝ E`. -/
theorem hypothesisH2_const_one (hdim : 3 ≤ Module.finrank ℝ E) {n : ℕ} (a : Fin n → E)
    (β : ℝ) : HypothesisH2 (fun _ : E ↦ (1 : ℝ)) a β 0 0 := by
  refine ⟨?_, ?_⟩
  · have h3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  · exact (weightedMultipolarDrift_const_zero_ae 1 a β).mono fun _ h ↦ h.le

/-- **Remark 2.3:** Specializing `weightedMultipolarHardy` to `μ = 1, K_μ = 0, C_μ = 0` via
`WeightedH1.equivW1pConstOne` recovers the unweighted Cazacu–Zuazua multipolar Hardy inequality on
`W1p volume (⊤ : Opens E) 2`. -/
theorem cazacuZuazua_of_weightedMultipolarHardy (hdim : 3 ≤ Module.finrank ℝ E) {n : ℕ}
    (a : Fin n → E) (u : W1p volume (⊤ : Opens E) 2) :
    ((Module.finrank ℝ E : ℝ) - 2) ^ 2 / (n : ℝ) ^ 2 *
        (∫ x, multipolarPotential a x * W1p.value u x ^ 2 ∂volume) ≤
      ∫ x, ‖W1p.gradient u x‖ ^ 2 ∂volume := by
  set φ : WeightedH1 (fun _ : E ↦ (1 : ℝ)) (⊤ : Opens E) :=
    (WeightedH1.equivW1pConstOne (E := E) (Ω := (⊤ : Opens E))).symm u
  have huφ : WeightedH1.equivW1pConstOne φ = u :=
    (WeightedH1.equivW1pConstOne (E := E) (Ω := (⊤ : Opens E))).apply_symm_apply u
  have hval : ⇑(W1p.value u) =ᵐ[volume] ⇑(WeightedH1.value φ) := by
    simpa only [huφ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_equivW1pConstOne_ae φ
  have hgrad : ⇑(W1p.gradient u) =ᵐ[volume] ⇑(WeightedH1.gradient φ) := by
    simpa only [huφ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_equivW1pConstOne_ae φ
  have hineq := (weightedMultipolarHardy hdim hypothesisH1_const_one a
    (hypothesisH2_const_one hdim a _) φ).2.2.2
  simp only [canaleConstant_def, add_zero, zero_mul, weightedLebesgue_const_one] at hineq
  have hv_eq : (∫ x, multipolarPotential a x * W1p.value u x ^ 2 ∂volume) =
      ∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂volume :=
    integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
  have hg_eq : (∫ x, ‖W1p.gradient u x‖ ^ 2 ∂volume) =
      ∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂volume :=
    integral_congr_ae (hgrad.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hv_eq, hg_eq]
  linarith

end Remark23

end Papers.arxiv_2212_00835

end
