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
public import Papers.arxiv_2212_00835.WeightedInequality

import PaperLib.Analysis.Sobolev.WeightedSpace.GroundState
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Parametric Multipolar Weighted Hardy Inequalities and Optimal Pole-Splitting Constants

Proves Remark 2.4 (`\label{ineq beta}` and its specialization at `β = canaleBetaOpt`) from
Section 2 of A. Canale, *Multipolar potentials and weighted Hardy inequalities*
(`arXiv:2212.00835v1`), including the quadratic maximization of the pole-splitting coefficient
`β * (N + K_μ - 2) - n * β²` and full `WeightedH1 μ ⊤` integrability and estimates.

## Main declarations

* `Papers.arxiv_2212_00835.canaleQuadratic_eq`,
  `Papers.arxiv_2212_00835.canaleQuadratic_le_canaleConstantOpt`,
  `Papers.arxiv_2212_00835.canaleQuadratic_eq_canaleConstantOpt_iff`,
  `Papers.arxiv_2212_00835.canaleBetaOpt_sq_eq_canaleConstantOpt_div`:
  exact quadratic completion and maximization showing `c_{N,n,μ}` is attained at `canaleBetaOpt`.
* `Papers.arxiv_2212_00835.hypothesisH2_scale`, `Papers.arxiv_2212_00835.hypothesisH2_of_le`:
  scaling and monotonicity of `HypothesisH2` in `β`.
* `Papers.arxiv_2212_00835.weightedMultipolarHardy_parametric_of_bdd_compactSupport`,
  `Papers.arxiv_2212_00835.weightedMultipolarHardy_parametric_testFunction`,
  `Papers.arxiv_2212_00835.weightedMultipolarHardy_parametric`,
  `Papers.arxiv_2212_00835.weightedMultipolarHardy_parametric_doubleSum`:
  parametric weighted multipolar Hardy inequalities (`\label{ineq beta}`).
* `Papers.arxiv_2212_00835.weightedMultipolarHardy_optBeta`,
  `Papers.arxiv_2212_00835.weightedMultipolarHardy_optBeta_doubleSum`:
  optimal pole-splitting inequality with constants `c_{N,n,μ}` and `c_{N,n,μ} / (2n)`.

## Source correspondence

* `main.tex` (`arXiv:2212.00835v1`, Section 2, Remark `L541–568`):
  * Eq. `\label{ineq beta}` (`L544–552`): `weightedMultipolarHardy_parametric`,
    `weightedMultipolarHardy_parametric_doubleSum`.
  * Maximization `c_{N,n,μ} = (N + K_μ - 2)² / (4n)` at `β = (N + K_μ - 2)/(2n)` (`L553–565`):
    `canaleQuadratic_le_canaleConstantOpt`, `weightedMultipolarHardy_optBeta`,
    `weightedMultipolarHardy_optBeta_doubleSum`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_00835

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Quadratic maximization and `HypothesisH2` scaling -/

section AlgebraicParametric

/-- Exact quadratic completion for the single-pole coefficient
`β * (N + K_μ - 2) - n * β² = c_{N,n,μ} - n * (β - β_opt)²`. -/
theorem canaleQuadratic_eq {N n : ℕ} (hn : 1 ≤ n) (K_μ β : ℝ) :
    β * ((N : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2 =
      canaleConstantOpt N n K_μ - (n : ℝ) * (β - canaleBetaOpt N n K_μ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [canaleConstantOpt_def, canaleBetaOpt_def]
  field_simp [hn0]
  ring

/-- Upper bound `β * (N + K_μ - 2) - n * β² ≤ c_{N,n,μ}` for `1 ≤ n`. -/
theorem canaleQuadratic_le_canaleConstantOpt {N n : ℕ} (hn : 1 ≤ n) (K_μ β : ℝ) :
    β * ((N : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2 ≤ canaleConstantOpt N n K_μ := by
  rw [canaleQuadratic_eq hn]
  have hnn : 0 ≤ (n : ℝ) * (β - canaleBetaOpt N n K_μ) ^ 2 := by positivity
  linarith

/-- The maximum `c_{N,n,μ}` of `β * (N + K_μ - 2) - n * β²` is attained iff `β = β_opt`. -/
theorem canaleQuadratic_eq_canaleConstantOpt_iff {N n : ℕ} (hn : 1 ≤ n) (K_μ β : ℝ) :
    β * ((N : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2 = canaleConstantOpt N n K_μ ↔
      β = canaleBetaOpt N n K_μ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [canaleQuadratic_eq hn]
  constructor
  · intro h
    have hsq : (β - canaleBetaOpt N n K_μ) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h; subst h; simp

/-- Identity `canaleBetaOpt N n K_μ ^ 2 = canaleConstantOpt N n K_μ / n` for `1 ≤ n`. -/
theorem canaleBetaOpt_sq_eq_canaleConstantOpt_div {N n : ℕ} (hn : 1 ≤ n) (K_μ : ℝ) :
    canaleBetaOpt N n K_μ ^ 2 = canaleConstantOpt N n K_μ / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [canaleBetaOpt_def, canaleConstantOpt_def]
  field_simp [hn0]
  ring

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Nonnegative rescaling of `HypothesisH2` in `β`: if `0 < β₀` and `0 ≤ β`, then
`HypothesisH2 μ a β₀ K_μ C_μ` implies `HypothesisH2 μ a β K_μ ((β / β₀) * C_μ)`. -/
theorem hypothesisH2_scale {μ : E → ℝ} {n : ℕ} {a : Fin n → E} {β₀ β K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a β₀ K_μ C_μ) (hβ₀ : 0 < β₀) (hβ : 0 ≤ β) :
    HypothesisH2 μ a β K_μ ((β / β₀) * C_μ) := by
  refine ⟨h2.1, h2.2.mono fun x hx ↦ ?_⟩
  have hW : weightedMultipolarDrift μ a β K_μ x =
      (β / β₀) * weightedMultipolarDrift μ a β₀ K_μ x := by
    have hβ_eq : β = (β / β₀) * β₀ := by field_simp [hβ₀.ne']
    conv_lhs => rw [hβ_eq, weightedMultipolarDrift_mul_beta]
  rw [hW]
  exact mul_le_mul_of_nonneg_left hx (div_nonneg hβ hβ₀.le)

/-- Monotonicity of `HypothesisH2` for `0 ≤ β ≤ β₀` when `0 ≤ C_μ`. -/
theorem hypothesisH2_of_le {μ : E → ℝ} {n : ℕ} {a : Fin n → E} {β₀ β K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a β₀ K_μ C_μ) (hβ₀ : 0 < β₀) (hβ : 0 ≤ β) (hble : β ≤ β₀)
    (hC : 0 ≤ C_μ) : HypothesisH2 μ a β K_μ C_μ := by
  have hsc := hypothesisH2_scale h2 hβ₀ hβ
  refine ⟨hsc.1, hsc.2.mono fun x hx ↦ hx.trans ?_⟩
  have hratio : β / β₀ ≤ 1 := (div_le_one hβ₀).2 hble
  exact mul_le_of_le_one_left hC hratio

end AlgebraicParametric

/-! ### Private Helpers -/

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

private lemma integral_param_G_eq {E : Type*} [MeasurableSpace E] {ν : Measure E}
    (α₁ α₂ : ℝ) {S_u V_u max_u : E → ℝ}
    (hS : Integrable S_u ν) (hV : Integrable V_u ν) (hmax : Integrable max_u ν) :
    ∫ x, (α₁ * S_u x + α₂ * V_u x + max_u x) ∂ν =
      α₁ * (∫ x, S_u x ∂ν) + α₂ * (∫ x, V_u x ∂ν) + ∫ x, max_u x ∂ν := by
  rw [integral_add
      (f := fun x ↦ α₁ * S_u x + α₂ * V_u x) (g := max_u)
      ((hS.const_mul α₁).add (hV.const_mul α₂)) hmax,
    integral_add (f := fun x ↦ α₁ * S_u x) (g := fun x ↦ α₂ * V_u x)
      (hS.const_mul α₁) (hV.const_mul α₂),
    integral_const_mul, integral_const_mul]

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma aestronglyMeasurable_weightedMultipolarDrift_local {μ : E → ℝ}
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

private lemma integral_value_sq_eq_norm_sq_local {μ : E → ℝ} (u : WeightedH1 μ (⊤ : Opens E)) :
    (∫ x, WeightedH1.value u x ^ 2 ∂weightedLebesgue μ) = ‖WeightedH1.value u‖ ^ 2 := by
  have heq : (∫ x, WeightedH1.value u x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ‖WeightedH1.value u x‖ ^ 2 ∂(weightedLebesgue μ).restrict (⊤ : Opens E) := by
    simp only [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs, sq_abs]
  rw [heq, Lp.integral_norm_sq_eq_norm_sq]

private lemma integral_norm_gradient_sq_eq_norm_sq_local {μ : E → ℝ}
    (u : WeightedH1 μ (⊤ : Opens E)) :
    (∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂weightedLebesgue μ) = ‖WeightedH1.gradient u‖ ^ 2 := by
  have heq : (∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂(weightedLebesgue μ).restrict (⊤ : Opens E) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  rw [heq, Lp.integral_norm_sq_eq_norm_sq]

private lemma tendsto_integral_value_sq_of_tendsto_weightedH1_local {μ : E → ℝ}
    {v : ℕ → WeightedH1 μ (⊤ : Opens E)} {φ : WeightedH1 μ (⊤ : Opens E)}
    (htend : Tendsto v atTop (𝓝 φ)) :
    Tendsto (fun j ↦ ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) atTop
      (𝓝 (∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ)) := by
  simp_rw [integral_value_sq_eq_norm_sq_local]
  exact (WeightedH1.tendsto_iff_value_gradient.mp htend).1.norm.pow 2

private lemma tendsto_integral_norm_gradient_sq_of_tendsto_weightedH1_local {μ : E → ℝ}
    {v : ℕ → WeightedH1 μ (⊤ : Opens E)} {φ : WeightedH1 μ (⊤ : Opens E)}
    (htend : Tendsto v atTop (𝓝 φ)) :
    Tendsto (fun j ↦ ∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) atTop
      (𝓝 (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ)) := by
  simp_rw [integral_norm_gradient_sq_eq_norm_sq_local]
  exact (WeightedH1.tendsto_iff_value_gradient.mp htend).2.norm.pow 2

private lemma exists_seq_bdd_compactSupport_ae_tendsto_local {μ : E → ℝ}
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

private lemma tendsto_finsetSum_real_local {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### Parametric multipolar Hardy inequality (`\label{ineq beta}`) and optimal pole-splitting -/

section Remark24

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Parametric weighted multipolar Hardy inequality for bounded compactly supported
`ψ : WeightedH1 μ ⊤` (valid for any `β : ℝ`). -/
theorem weightedMultipolarHardy_parametric_of_bdd_compactSupport (hdim : 3 ≤ Module.finrank ℝ E)
    {μ : E → ℝ} (h1 : HypothesisH1 μ) (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0) {n : ℕ} (a : Fin n → E)
    {β K_μ C_μ : ℝ} (h2 : HypothesisH2 μ a β K_μ C_μ) :
    (β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2) *
        (∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
      β ^ 2 * (∫ x, multipolarPotential a x * WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) ≤
      (∫ x, ‖WeightedH1.gradient ψ x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ := by
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1
  have hrem := integral_norm_gradient_sq_eq_multipolar_remainder hdim hμ_meas hμ_pos hμ_sqrt
    ψ hM hK hsupp a β K_μ
  have hrem_nn : 0 ≤ ∫ x, ‖WeightedH1.gradient ψ x -
      WeightedH1.value ψ x • multipolarLogGrad a β x‖ ^ 2 ∂weightedLebesgue μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hi_W := integrable_weightedMultipolarDrift_mul_value_sq_of_bdd_compactSupport hdim hμ_meas
    hμ_pos hμ_sqrt ψ hM hK hsupp a β K_μ
  have hi_sq : Integrable (fun x ↦ WeightedH1.value ψ x ^ 2) (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (WeightedH1.value ψ)).integrable_sq
  have hW_le : ∫ x, weightedMultipolarDrift μ a β K_μ x * WeightedH1.value ψ x ^ 2
      ∂weightedLebesgue μ ≤ C_μ * ∫ x, WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hi_W (hi_sq.const_mul C_μ)
      (((ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr h2.2).mono fun x hx ↦
        mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  linarith

/-- Parametric weighted multipolar Hardy inequality (`\label{ineq beta}`) on smooth compactly
supported test functions `φ : 𝓓((⊤ : Opens E), ℝ)` (valid for any `β : ℝ`). -/
theorem weightedMultipolarHardy_parametric_testFunction (hdim : 3 ≤ Module.finrank ℝ E)
    {μ : E → ℝ} (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {β K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a β K_μ C_μ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2) *
        (∫ x, ∑ i : Fin n, (φ : E → ℝ) x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
      β ^ 2 * (∫ x, multipolarPotential a x * (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ) ≤
      (∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ := by
  have h1' : HypothesisH1 μ := h1
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1'
  have hμ_loc : LocallyIntegrable μ volume :=
    locallyIntegrable_of_memW1pLoc_sqrt (hμ_pos.mono fun _ h ↦ h.le) hμ_sqrt
  let ψ := WeightedH1.ofContDiffCompactSupport (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _) (hμ_loc.locallyIntegrableOn _)
  have hval_w : ⇑(WeightedH1.value ψ) =ᵐ[weightedLebesgue μ] (φ : E → ℝ) := by
    simpa only [ψ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hgrad_w : ⇑(WeightedH1.gradient ψ) =ᵐ[weightedLebesgue μ] ∇ (φ : E → ℝ) := by
    simpa only [ψ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hval : ⇑(WeightedH1.value ψ) =ᵐ[volume] (φ : E → ℝ) :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mp hval_w
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn φ.continuous.continuousOn
  have hbdd : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ max M₀ 0 := by
    filter_upwards [hval] with x hx
    rw [hx]
    by_cases hxt : x ∈ tsupport (φ : E → ℝ)
    · exact (hM₀ x hxt).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxt, abs_zero]; exact le_max_right _ _
  have hsupp : ∀ᵐ x ∂volume, x ∉ tsupport (φ : E → ℝ) → WeightedH1.value ψ x = 0 := by
    filter_upwards [hval] with x hx hxt
    rw [hx, image_eq_zero_of_notMem_tsupport hxt]
  have hineq := weightedMultipolarHardy_parametric_of_bdd_compactSupport hdim h1 ψ hbdd
    φ.hasCompactSupport hsupp a h2
  have hi_sq : ∀ i : Fin n,
      Integrable (fun x ↦ WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) (weightedLebesgue μ) :=
    fun i ↦ integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport hdim hμ_meas hμ_pos hμ_sqrt ψ
      hbdd φ.hasCompactSupport hsupp (a i)
  have hsum_eq : (∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2
        ∂weightedLebesgue μ) =
      ∫ x, ∑ i : Fin n, (φ : E → ℝ) x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_sq i]
    exact integral_congr_ae (hval_w.mono fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hx])
  have hpot_eq : (∫ x, multipolarPotential a x * WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, multipolarPotential a x * (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ :=
    integral_congr_ae (hval_w.mono fun x hx ↦ by dsimp only; rw [hx])
  have hgrad_eq : (∫ x, ‖WeightedH1.gradient ψ x‖ ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ :=
    integral_congr_ae (hgrad_w.mono fun x hx ↦ by dsimp only; rw [hx])
  have hphi_eq : (∫ x, WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ :=
    integral_congr_ae (hval_w.mono fun x hx ↦ by dsimp only; rw [hx])
  rwa [hsum_eq, hpot_eq, hgrad_eq, hphi_eq] at hineq

/-- **Parametric weighted multipolar Hardy inequality (Remark 2.4, `\label{ineq beta}`).**
For `0 < β < canaleBeta (Module.finrank ℝ E) n K_μ` (`3 ≤ Module.finrank ℝ E`, `HypothesisH1 μ`,
`HypothesisH2 μ a β K_μ C_μ`), every `φ : WeightedH1 μ ⊤` satisfies `φ² / ‖· - a_i‖² ∈ L¹(μ)`,
`V φ² ∈ L¹(μ)`, `W φ² ∈ L¹(μ)`, and both the `W`-form and `C_μ`-form parametric bounds. -/
theorem weightedMultipolarHardy_parametric (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {β K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a β K_μ C_μ)
    (hβ0 : 0 < β) (hβlt : β < canaleBeta (Module.finrank ℝ E) n K_μ)
    (φ : WeightedH1 μ (⊤ : Opens E)) :
    (∀ i : Fin n, Integrable (fun x ↦ WeightedH1.value φ x ^ 2 / ‖x - a i‖ ^ 2)
        (weightedLebesgue μ)) ∧
      Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2)
        (weightedLebesgue μ) ∧
      Integrable (fun x ↦ weightedMultipolarDrift μ a β K_μ x * WeightedH1.value φ x ^ 2)
        (weightedLebesgue μ) ∧
      (β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2) *
          (∫ x, ∑ i : Fin n, WeightedH1.value φ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
        β ^ 2 * (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) ≤
        (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
          ∫ x, weightedMultipolarDrift μ a β K_μ x * WeightedH1.value φ x ^ 2
            ∂weightedLebesgue μ ∧
      (β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2) *
          (∫ x, ∑ i : Fin n, WeightedH1.value φ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
        β ^ 2 * (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) ≤
        (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
          C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1
  obtain ⟨hK_gt, hW_le_vol⟩ := h2
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    simp [canaleBeta_def] at hβlt
    linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  set α₁ : ℝ := β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2
  set α₂ : ℝ := β ^ 2
  set W : E → ℝ := weightedMultipolarDrift μ a β K_μ
  have hα₁_pos : 0 < α₁ := by
    have hlt' : (n : ℝ) * β < (Module.finrank ℝ E : ℝ) + K_μ - 2 := by
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rwa [canaleBeta_def, lt_div_iff₀ hn_r, mul_comm] at hβlt
    have hfac : α₁ = β * (((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β) := by
      dsimp [α₁]; ring
    rw [hfac]
    exact mul_pos hβ0 (sub_pos.mpr hlt')
  have hα₂_pos : 0 < α₂ := sq_pos_of_pos hβ0
  have hW_le : ∀ᵐ x ∂weightedLebesgue μ, W x ≤ C_μ :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr hW_le_vol
  obtain ⟨v, M, K, _, hK, hbdd, hsupp, htend, hae_lim⟩ :=
    exists_seq_bdd_compactSupport_ae_tendsto_local hμ_meas hμ_pos φ
  have hsupp_val : ∀ j, ∀ᵐ x ∂volume, x ∉ K j → WeightedH1.value (v j) x = 0 :=
    fun j ↦ (hsupp j).mono fun _ h hx ↦ (h hx).1
  set S : (E → ℝ) → E → ℝ := fun u x ↦ ∑ i : Fin n, u x ^ 2 / ‖x - a i‖ ^ 2
  set G : (E → ℝ) → E → ℝ := fun u x ↦
    α₁ * S u x + α₂ * (multipolarPotential a x * u x ^ 2) + max (C_μ - W x) 0 * u x ^ 2
  have hS_nn : ∀ (u : E → ℝ) (x : E), 0 ≤ S u x := fun u x ↦
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG_nn : ∀ (u : E → ℝ) (x : E), 0 ≤ G u x := fun u x ↦
    add_nonneg
      (add_nonneg (mul_nonneg hα₁_pos.le (hS_nn u x))
        (mul_nonneg hα₂_pos.le (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))))
      (mul_nonneg (le_max_right _ _) (sq_nonneg _))
  have hφ_int_sq : Integrable (fun x ↦ WeightedH1.value φ x ^ 2) (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (WeightedH1.value φ)).integrable_sq
  have hW_meas : AEStronglyMeasurable W (weightedLebesgue μ) :=
    aestronglyMeasurable_weightedLebesgue_of_volume
      (aestronglyMeasurable_weightedMultipolarDrift_local hμ_meas hμ_sqrt a β K_μ)
  have hS_meas : ∀ u : WeightedH1 μ (⊤ : Opens E),
      AEStronglyMeasurable (S (WeightedH1.value u)) (weightedLebesgue μ) := fun u ↦ by
    have hu_m : AEStronglyMeasurable (WeightedH1.value u) (weightedLebesgue μ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (WeightedH1.value u)
    have hinv_m : ∀ i : Fin n, AEStronglyMeasurable (fun x ↦ (‖x - a i‖ ^ 2)⁻¹)
        (weightedLebesgue μ) := fun i ↦
      ((continuous_id.sub continuous_const).norm.pow 2).measurable.inv.aestronglyMeasurable
    have hterm : ∀ i : Fin n, AEStronglyMeasurable
        (fun x ↦ WeightedH1.value u x ^ 2 / ‖x - a i‖ ^ 2) (weightedLebesgue μ) := fun i ↦
      ((hu_m.pow 2).mul (hinv_m i)).congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    classical
    have hfin : ∀ s : Finset (Fin n), AEStronglyMeasurable
        (fun x ↦ ∑ i ∈ s, WeightedH1.value u x ^ 2 / ‖x - a i‖ ^ 2) (weightedLebesgue μ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [aestronglyMeasurable_const]
      | insert b s hb ih =>
          refine ((hterm b).add ih).congr (Eventually.of_forall fun x ↦ ?_)
          simp [Finset.sum_insert hb]
    exact hfin Finset.univ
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
    exact (((hS_meas u).const_mul α₁).add ((hV_m.mul (hu_m.pow 2)).const_mul α₂)).add
      (hmax_m.mul (hu_m.pow 2))
  have hG_int_j : ∀ j, Integrable (G (WeightedH1.value (v j))) (weightedLebesgue μ) ∧
      (∫ x, G (WeightedH1.value (v j)) x ∂weightedLebesgue μ) ≤
        (∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) +
          C_μ * ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ := fun j ↦ by
    have hi_Si : ∀ i : Fin n,
        Integrable (fun x ↦ WeightedH1.value (v j) x ^ 2 / ‖x - a i‖ ^ 2) (weightedLebesgue μ) :=
      fun i ↦ integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport hdim hμ_meas hμ_pos hμ_sqrt
        (v j) (hbdd j) (hK j) (hsupp_val j) (a i)
    have hi_S : Integrable (S (WeightedH1.value (v j))) (weightedLebesgue μ) :=
      integrable_finsetSum Finset.univ fun i _ ↦ hi_Si i
    have hi_V := integrable_multipolarPotential_mul_value_sq_of_bdd_compactSupport hdim hμ_meas
      hμ_pos hμ_sqrt (v j) (hbdd j) (hK j) (hsupp_val j) a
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
      ((hi_S.const_mul α₁).add (hi_V.const_mul α₂)).add hi_max
    refine ⟨hi_sum, ?_⟩
    have hrem := integral_norm_gradient_sq_eq_multipolar_remainder hdim hμ_meas hμ_pos hμ_sqrt
      (v j) (hbdd j) (hK j) (hsupp_val j) a β K_μ
    have hrem_nn : 0 ≤ ∫ x, ‖WeightedH1.gradient (v j) x -
        WeightedH1.value (v j) x • multipolarLogGrad a β x‖ ^ 2 ∂weightedLebesgue μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have heq_G : ∫ x, G (WeightedH1.value (v j)) x ∂weightedLebesgue μ =
        α₁ * (∑ i : Fin n, ∫ x, WeightedH1.value (v j) x ^ 2 / ‖x - a i‖ ^ 2
            ∂weightedLebesgue μ) +
          α₂ * (∫ x, multipolarPotential a x * WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) +
          (C_μ * (∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) -
            ∫ x, W x * WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) := by
      have hG_split : G (WeightedH1.value (v j)) = fun x ↦
          α₁ * S (WeightedH1.value (v j)) x +
            α₂ * (multipolarPotential a x * WeightedH1.value (v j) x ^ 2) +
          max (C_μ - W x) 0 * WeightedH1.value (v j) x ^ 2 := rfl
      rw [hG_split, integral_param_G_eq α₁ α₂ hi_S hi_V hi_max,
        integral_finsetSum Finset.univ (fun i _ ↦ hi_Si i),
        ← integral_congr_ae hcon, integral_sub (hi_v2.const_mul C_μ) hi_W, integral_const_mul]
    rw [heq_G]; dsimp [α₁, α₂, W] at *; linarith
  set B : ℝ := (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
    C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ
  have hB_tend : Tendsto (fun j ↦ (∫ x, ‖WeightedH1.gradient (v j) x‖ ^ 2 ∂weightedLebesgue μ) +
      C_μ * ∫ x, WeightedH1.value (v j) x ^ 2 ∂weightedLebesgue μ) atTop (𝓝 B) :=
    (tendsto_integral_norm_gradient_sq_of_tendsto_weightedH1_local htend).add
      ((tendsto_integral_value_sq_of_tendsto_weightedH1_local htend).const_mul C_μ)
  have hG_nn_int : ∀ j, 0 ≤ ∫ x, G (WeightedH1.value (v j)) x ∂weightedLebesgue μ :=
    fun j ↦ integral_nonneg fun x ↦ hG_nn _ x
  have hB_nn : 0 ≤ B := ge_of_tendsto hB_tend (Eventually.of_forall fun j ↦
    (hG_nn_int j).trans (hG_int_j j).2)
  have hfatou : ∫⁻ x, ENNReal.ofReal (G (WeightedH1.value φ) x) ∂weightedLebesgue μ ≤
      ENNReal.ofReal B := by
    have hlim_ae : (fun x ↦ ENNReal.ofReal (G (WeightedH1.value φ) x)) =ᵐ[weightedLebesgue μ]
        fun x ↦ liminf (fun j ↦ ENNReal.ofReal (G (WeightedH1.value (v j)) x)) atTop :=
      hae_lim.mono fun x hx ↦ by
        have htS : Tendsto (fun j ↦ S (WeightedH1.value (v j)) x) atTop
            (𝓝 (S (WeightedH1.value φ) x)) := by
          dsimp [S]
          exact tendsto_finsetSum_real_local Finset.univ fun i _ ↦ ((hx.pow 2).div_const _)
        have htG : Tendsto (fun j ↦ ENNReal.ofReal (G (WeightedH1.value (v j)) x)) atTop
            (𝓝 (ENNReal.ofReal (G (WeightedH1.value φ) x))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((htS.const_mul _).add (((hx.pow 2).const_mul _).const_mul _)).add
              ((hx.pow 2).const_mul _))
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
  have hS_int : Integrable (S (WeightedH1.value φ)) (weightedLebesgue μ) := by
    have haS : Integrable (fun x ↦ α₁ * S (WeightedH1.value φ) x) (weightedLebesgue μ) :=
      hG_int.mono' ((hS_meas φ).const_mul α₁) (Eventually.of_forall fun x ↦ by
        have h1' : 0 ≤ α₁ * S (WeightedH1.value φ) x := mul_nonneg hα₁_pos.le (hS_nn _ x)
        rw [Real.norm_of_nonneg h1']
        have h2' : 0 ≤ α₂ * (multipolarPotential a x * WeightedH1.value φ x ^ 2) :=
          mul_nonneg hα₂_pos.le (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))
        have h3' : 0 ≤ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 :=
          mul_nonneg (le_max_right _ _) (sq_nonneg _)
        dsimp [G]; linarith)
    simpa only [inv_mul_cancel_left₀ hα₁_pos.ne'] using haS.const_mul α₁⁻¹
  have hi_Si : ∀ i : Fin n,
      Integrable (fun x ↦ WeightedH1.value φ x ^ 2 / ‖x - a i‖ ^ 2) (weightedLebesgue μ) :=
    fun i ↦ hS_int.mono'
      (((hφ_meas.pow 2).mul
        ((continuous_id.sub continuous_const).norm.pow 2).measurable.inv.aestronglyMeasurable).congr
          (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact Finset.single_le_sum (f := fun j ↦ WeightedH1.value φ x ^ 2 / ‖x - a j‖ ^ 2)
          (fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
  have hV_int : Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2)
      (weightedLebesgue μ) := by
    have haV : Integrable (fun x ↦ α₂ * (multipolarPotential a x * WeightedH1.value φ x ^ 2))
        (weightedLebesgue μ) :=
      hG_int.mono' (((measurable_multipolarPotential a).aestronglyMeasurable.mul
        (hφ_meas.pow 2)).const_mul α₂) (Eventually.of_forall fun x ↦ by
        have h1' : 0 ≤ α₂ * (multipolarPotential a x * WeightedH1.value φ x ^ 2) :=
          mul_nonneg hα₂_pos.le (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))
        rw [Real.norm_of_nonneg h1']
        have h2' : 0 ≤ α₁ * S (WeightedH1.value φ) x := mul_nonneg hα₁_pos.le (hS_nn _ x)
        have h3' : 0 ≤ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 :=
          mul_nonneg (le_max_right _ _) (sq_nonneg _)
        dsimp [G]; linarith)
    simpa only [inv_mul_cancel_left₀ hα₂_pos.ne'] using haV.const_mul α₂⁻¹
  have hmax_int : Integrable (fun x ↦ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2)
      (weightedLebesgue μ) := by
    refine hG_int.mono' (((continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub hW_meas)).mul (hφ_meas.pow 2))
      (Eventually.of_forall fun x ↦ ?_)
    have hnn' : 0 ≤ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 :=
      mul_nonneg (le_max_right _ _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn']
    have h1' : 0 ≤ α₁ * S (WeightedH1.value φ) x := mul_nonneg hα₁_pos.le (hS_nn _ x)
    have h2' : 0 ≤ α₂ * (multipolarPotential a x * WeightedH1.value φ x ^ 2) :=
      mul_nonneg hα₂_pos.le (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))
    dsimp [G]; linarith
  have hcon_φ : (fun x ↦ C_μ * WeightedH1.value φ x ^ 2 - max (C_μ - W x) 0 *
      WeightedH1.value φ x ^ 2) =ᵐ[weightedLebesgue μ] fun x ↦ W x * WeightedH1.value φ x ^ 2 :=
    hW_le.mono fun x hx ↦ by dsimp only; rw [max_eq_left (sub_nonneg.mpr hx)]; ring
  have hW_int : Integrable (fun x ↦ W x * WeightedH1.value φ x ^ 2) (weightedLebesgue μ) :=
    ((hφ_int_sq.const_mul C_μ).sub hmax_int).congr hcon_φ
  have hG_eq : ∫ x, G (WeightedH1.value φ) x ∂weightedLebesgue μ =
      α₁ * (∫ x, S (WeightedH1.value φ) x ∂weightedLebesgue μ) +
        α₂ * (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) +
        (C_μ * (∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) -
          ∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) := by
    have hmax_eq : ∫ x, max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ =
        C_μ * (∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) -
          ∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
      have hcon' : (fun x ↦ max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2) =ᵐ[weightedLebesgue μ]
          fun x ↦ C_μ * WeightedH1.value φ x ^ 2 - W x * WeightedH1.value φ x ^ 2 :=
        hcon_φ.mono fun x hx ↦ by linarith
      rw [integral_congr_ae hcon', integral_sub (hφ_int_sq.const_mul C_μ) hW_int,
        integral_const_mul]
    have hG_split : G (WeightedH1.value φ) = fun x ↦
        α₁ * S (WeightedH1.value φ) x +
          α₂ * (multipolarPotential a x * WeightedH1.value φ x ^ 2) +
        max (C_μ - W x) 0 * WeightedH1.value φ x ^ 2 := rfl
    rw [hG_split, integral_param_G_eq α₁ α₂ hS_int hV_int hmax_int, hmax_eq]
  rw [hG_eq] at hG_le
  have hineq1 : α₁ * (∫ x, S (WeightedH1.value φ) x ∂weightedLebesgue μ) +
        α₂ * (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) ≤
      (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
        ∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
    dsimp [B] at hG_le; linarith
  have hW_le_C : ∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ ≤
      C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hW_int (hφ_int_sq.const_mul C_μ)
      (hW_le.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  exact ⟨hi_Si, hV_int, hW_int, hineq1, hineq1.trans (by linarith [hW_le_C])⟩

/-- Double-sum form of `\label{ineq beta}` matching `main.tex` L544–552:
`(β(N + K_μ - 2) - n β²) ∫ ∑_i φ²/‖x - a_i‖² dμ +
(β²/2) ∫ ∑_{i≠j} (‖a_i-a_j‖²/(‖x-a_i‖²‖x-a_j‖²)) φ² dμ ≤ ∫ ‖∇φ‖² dμ + C_μ ∫ φ² dμ`. -/
theorem weightedMultipolarHardy_parametric_doubleSum (hdim : 3 ≤ Module.finrank ℝ E)
    {μ : E → ℝ} (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {β K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a β K_μ C_μ)
    (hβ0 : 0 < β) (hβlt : β < canaleBeta (Module.finrank ℝ E) n K_μ)
    (φ : WeightedH1 μ (⊤ : Opens E)) :
    (β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2) *
        (∫ x, ∑ i : Fin n, WeightedH1.value φ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
      (β ^ 2 / 2) *
        (∫ x, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) * WeightedH1.value φ x ^ 2
          ∂weightedLebesgue μ) ≤
      (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
  have hineq := (weightedMultipolarHardy_parametric hdim h1 a h2 hβ0 hβlt φ).2.2.2.2
  have hpot_eq : β ^ 2 *
        (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) =
      (β ^ 2 / 2) *
        (∫ x, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) * WeightedH1.value φ x ^ 2
          ∂weightedLebesgue μ) := by
    have hpt : (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2) =
        fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) * WeightedH1.value φ x ^ 2 := by
      ext x
      rw [multipolarPotential_def, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hpt, integral_const_mul]; ring
  rwa [hpot_eq] at hineq

/-- **Optimal pole-splitting inequality (Remark 2.4, `main.tex` L553–565):** At
`β = canaleBetaOpt N n K_μ = (N + K_μ - 2)/(2n)`,
`c_{N,n,μ} ∫ ∑_i φ² / ‖x - a_i‖² dμ + (c_{N,n,μ} / n) ∫ V φ² dμ ≤ ∫ ‖∇φ‖² dμ + C_μ ∫ φ² dμ`. -/
theorem weightedMultipolarHardy_optBeta (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a (canaleBetaOpt (Module.finrank ℝ E) n K_μ) K_μ C_μ)
    (φ : WeightedH1 μ (⊤ : Opens E)) :
    canaleConstantOpt (Module.finrank ℝ E) n K_μ *
        (∫ x, ∑ i : Fin n, WeightedH1.value φ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
      (canaleConstantOpt (Module.finrank ℝ E) n K_μ / (n : ℝ)) *
        (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) ≤
      (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC0 : 0 ≤ C_μ := ae_real_of_ae_volume_nonempty (ν := (volume : Measure E))
      (by simpa [weightedMultipolarDrift_zero_poles] using h2.2)
    simp only [canaleConstantOpt_def, Nat.cast_zero, mul_zero, div_zero, zero_mul,
      Finset.univ_eq_empty, Finset.sum_empty, integral_zero, add_zero]
    exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hC0 (integral_nonneg fun _ ↦ sq_nonneg _))
  · set β : ℝ := canaleBetaOpt (Module.finrank ℝ E) n K_μ
    have hnum : 0 < (Module.finrank ℝ E : ℝ) + K_μ - 2 := by linarith [h2.1]
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hβ0 : 0 < β := by dsimp [β]; rw [canaleBetaOpt_def]; positivity
    have hβlt : β < canaleBeta (Module.finrank ℝ E) n K_μ := by
      dsimp [β]; rw [canaleBetaOpt_def, canaleBeta_def]
      exact div_lt_div_of_pos_left hnum hn_r (by linarith)
    have hineq := (weightedMultipolarHardy_parametric hdim h1 a h2 hβ0 hβlt φ).2.2.2.2
    have hq : β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2 =
        canaleConstantOpt (Module.finrank ℝ E) n K_μ :=
      (canaleQuadratic_eq_canaleConstantOpt_iff hn K_μ β).mpr rfl
    have hsq : β ^ 2 = canaleConstantOpt (Module.finrank ℝ E) n K_μ / (n : ℝ) :=
      canaleBetaOpt_sq_eq_canaleConstantOpt_div hn K_μ
    rwa [hq, hsq] at hineq

/-- Double-sum form of the optimal pole-splitting inequality matching `main.tex` L559–562:
`c_{N,n,μ} ∫ ∑_i φ² / ‖x - a_i‖² dμ + (c_{N,n,μ} / (2n)) ∫ ∑_{i≠j} ... dμ
 ≤ ∫ ‖∇φ‖² dμ + C_μ ∫ φ² dμ`. -/
theorem weightedMultipolarHardy_optBeta_doubleSum (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a (canaleBetaOpt (Module.finrank ℝ E) n K_μ) K_μ C_μ)
    (φ : WeightedH1 μ (⊤ : Opens E)) :
    canaleConstantOpt (Module.finrank ℝ E) n K_μ *
        (∫ x, ∑ i : Fin n, WeightedH1.value φ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
      (canaleConstantOpt (Module.finrank ℝ E) n K_μ / (2 * (n : ℝ))) *
        (∫ x, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) * WeightedH1.value φ x ^ 2
          ∂weightedLebesgue μ) ≤
      (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
        C_μ * ∫ x, WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
  have hineq := weightedMultipolarHardy_optBeta hdim h1 a h2 φ
  have hpot_eq : (canaleConstantOpt (Module.finrank ℝ E) n K_μ / (n : ℝ)) *
        (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) =
      (canaleConstantOpt (Module.finrank ℝ E) n K_μ / (2 * (n : ℝ))) *
        (∫ x, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) * WeightedH1.value φ x ^ 2
          ∂weightedLebesgue μ) := by
    have hpt : (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2) =
        fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) * WeightedH1.value φ x ^ 2 := by
      ext x
      rw [multipolarPotential_def, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hpt, integral_const_mul]; ring
  rwa [hpot_eq] at hineq

end Remark24

end Papers.arxiv_2212_00835

end

