module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Central Limit Theorem for Random Neural Networks

Formalization of Section 5 (*A Central Limit Theorem for Reservoir Computing*) of Allen G. Hart,
*"Generalised Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir
Computers"*, `arXiv:2211.09515` (`CC BY 4.0`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `tanhNeuron`: standard `tanh` random neural network activation `tanh (⟪α, x⟫ + β)`, with
  `tanhNeuron_def`, `tanhNeuron_apply`, `continuous_tanhNeuron`, `measurable_tanhNeuron`, and
  `abs_tanhNeuron_le_one`.
- `gaussianReal_real_Ioo_eq_setIntegral`, `gaussianReal_real_Ioo_eq_intervalIntegral`,
  `gaussianReal_real_Ioo_div_eq_intervalIntegral`: explicit Lebesgue and interval integral
  identities for centered Gaussian measures on open intervals `(a, b)`.
- `centralLimitTheorem_tendstoInDistribution`, `centralLimitTheorem_tendstoInDistribution_sub`,
  `centralLimitTheorem_interval_tendsto`, `centralLimitTheorem_interval_integral_tendsto`,
  `centralLimitTheorem_unnormalized_diff_tendsto`,
  `centralLimitTheorem_unnormalized_integral_diff_tendsto`: Section 5 Central Limit Theorem
  in both normalized weak-convergence form and unnormalized Gaussian-difference form.
- `rnnVariance_eq_integral`, `clt_rnns_tendstoInDistribution`, `clt_rnns_interval_tendsto`,
  `clt_rnns_interval_integral_tendsto`, `clt_rnns_unnormalized_diff_tendsto`,
  `clt_rnns_unnormalized_integral_diff_tendsto`: Section 5 CLT for random neural networks
  (`CLT_RNNs`).
- `centralLimitTheorem_nonempty_witness`, `clt_rnns_tanh_nonempty_witness`: non-vacuity checks
  for both theorems on Rademacher sequences and `N`-dimensional `tanh` random neural networks.

## Source correspondence (`elsarticle-template-num.tex`)

- `L810-812`: `tanh` random neuron `h(x, α, β) = tanh(αᵀ x + β)` → `tanhNeuron`.
- `L824-838` (Central Limit Theorem): → `centralLimitTheorem_tendstoInDistribution`,
  `centralLimitTheorem_tendstoInDistribution_sub`, `centralLimitTheorem_interval_tendsto`,
  `centralLimitTheorem_interval_integral_tendsto`,
  `centralLimitTheorem_unnormalized_diff_tendsto`,
  `centralLimitTheorem_unnormalized_integral_diff_tendsto`.
- `L840-868` (`\label{CLT_RNNs}` and proof): → `rnnVariance_eq_integral`,
  `clt_rnns_tendstoInDistribution`, `clt_rnns_interval_tendsto`,
  `clt_rnns_interval_integral_tendsto`, `clt_rnns_unnormalized_diff_tendsto`,
  `clt_rnns_unnormalized_integral_diff_tendsto`.

## Formalization Notes

- In the Central Limit Theorem (`L825`, `L831`, `L835`) and `CLT_RNNs` (`L842`, `L852`, `L856`),
  the paper calls the `ℝ`-valued variables `Y_i` "`Θ`-valued" (`L825`), calls the i.i.d.
  `Θ`-valued parameters `θ_i` "real valued IID `Θ`-valued" (`L842`), writes `∑_{i=1}^N` instead
  of `∑_{i=1}^D` (`L831`), writes `lim_{N → ∞}` instead of `lim_{D → ∞}` (`L835`), puts the
  free parameter `D` inside the limit target `𝓝(0, σ² / D)` instead of scaling by `√D` to
  obtain the fixed limit `𝓝(0, σ²)`, and omits `0 < σ` in the density denominator. Both the
  normalized `√D`-scaled weak limit to `𝓝(0, σ²)` and the asymptotic difference convergence
  `|P[μ - Ȳ_D ∈ (a, b)] - 𝓝(0, σ² / D)(a, b)| → 0` (for every `a, b : ℝ`) are proved below.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2211_09515

/-! ### 1. Random Neural Network Neuron Activation -/

section TanhNeuron

/-- Random neural network activation `h(x, (α, β)) = tanh (⟪α, x⟫ + β)` on
`EuclideanSpace ℝ (Fin N) × ℝ`. -/
@[expose] def tanhNeuron {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  Real.tanh (inner ℝ θ.1 x + θ.2)

/-- Definitional characterization of `tanhNeuron`. -/
theorem tanhNeuron_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    tanhNeuron x = fun θ ↦ Real.tanh (inner ℝ θ.1 x + θ.2) :=
  rfl

/-- Evaluation of `tanhNeuron` at `(α, β)`. -/
@[simp, grind =]
theorem tanhNeuron_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin N) × ℝ) :
    tanhNeuron x θ = Real.tanh (inner ℝ θ.1 x + θ.2) :=
  rfl

/-- `tanhNeuron x` is continuous in the parameter `(α, β)`. -/
theorem continuous_tanhNeuron {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    Continuous (tanhNeuron x) := by
  have hcont_tanh : Continuous Real.tanh := by
    have h_eq : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [h_eq]
    exact Real.continuous_sinh.div Real.continuous_cosh fun t ↦ (Real.cosh_pos t).ne'
  refine hcont_tanh.comp ?_
  exact (Continuous.inner continuous_fst continuous_const).add continuous_snd

/-- `tanhNeuron x` is Borel measurable in the parameter `(α, β)`. -/
@[fun_prop]
theorem measurable_tanhNeuron {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    Measurable (tanhNeuron x) :=
  (continuous_tanhNeuron x).measurable

/-- `tanhNeuron x` is uniformly bounded by `1`. -/
theorem abs_tanhNeuron_le_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin N) × ℝ) :
    |tanhNeuron x θ| ≤ 1 := by
  rw [tanhNeuron_apply, abs_le]
  exact ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩

end TanhNeuron

/-! ### 2. Centered Gaussian Interval Densities and Tail Bounds -/

section GaussianIntervals

private lemma gaussianReal_zero_frontier_Ioo {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    gaussianReal 0 v (frontier (Ioo a b)) = 0 := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  by_cases hab : a < b
  · rw [frontier_Ioo hab, Set.insert_eq]
    exact measure_union_null (measure_singleton a) (measure_singleton b)
  · rw [Ioo_eq_empty hab, frontier_empty, measure_empty]

private lemma gaussianReal_zero_frontier_Ioi {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (frontier (Ioi (0 : ℝ))) = 0 := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  rw [frontier_Ioi]
  exact measure_singleton 0

private lemma gaussianReal_zero_frontier_Iio {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (frontier (Iio (0 : ℝ))) = 0 := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  rw [frontier_Iio]
  exact measure_singleton 0

/-- Explicit Lebesgue integral formula for the probability `(gaussianReal 0 v).real (Ioo a b)`
when `0 < (v : ℝ)`. -/
theorem gaussianReal_real_Ioo_eq_setIntegral {v : ℝ≥0} (hv : 0 < (v : ℝ)) (a b : ℝ) :
    (gaussianReal 0 v).real (Ioo a b) =
      (√(2 * π) * √(v : ℝ))⁻¹ * ∫ z in Ioo a b, Real.exp (-z ^ 2 / (2 * v)) := by
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv_ne (Ioo a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      gaussianPDFReal_nonneg _ _ _)]
  have hpdf : (fun z ↦ gaussianPDFReal 0 v z) =
      fun z ↦ (√(2 * π) * √(v : ℝ))⁻¹ * Real.exp (-z ^ 2 / (2 * v)) := by
    ext z
    simp only [gaussianPDFReal_def, sub_zero]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
  rw [hpdf, integral_const_mul]

/-- Explicit interval integral formula for `(gaussianReal 0 v).real (Ioo a b)` when
`0 < (v : ℝ)` and `a ≤ b`. -/
theorem gaussianReal_real_Ioo_eq_intervalIntegral {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Ioo a b) =
      (√(2 * π) * √(v : ℝ))⁻¹ * ∫ z in a..b, Real.exp (-z ^ 2 / (2 * v)) := by
  rw [gaussianReal_real_Ioo_eq_setIntegral hv a b,
    MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab]

/-- Explicit interval integral formula for `(gaussianReal 0 (v / D)).real (Ioo a b)` when
`0 < (v : ℝ)`, `0 < D`, and `a ≤ b`, matching the density in the Section 5 statements. -/
theorem gaussianReal_real_Ioo_div_eq_intervalIntegral {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {D : ℕ} (hD : 0 < D) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 (v / D)).real (Ioo a b) =
      (√D / (√(2 * π) * √(v : ℝ))) * ∫ z in a..b, Real.exp (-z ^ 2 * D / (2 * v)) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hvD_pos : 0 < ((v / (D : ℝ≥0) : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    exact div_pos hv hD_pos
  rw [gaussianReal_real_Ioo_eq_intervalIntegral hvD_pos hab]
  simp only [NNReal.coe_div, NNReal.coe_natCast]
  have hsqrt : (√(2 * π) * √((v : ℝ) / D))⁻¹ = √D / (√(2 * π) * √(v : ℝ)) := by
    rw [Real.sqrt_div hv.le, ← mul_div_assoc, inv_div, div_eq_mul_inv, mul_comm (√D)]
  rw [hsqrt]
  congr 1
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  congr 1
  field_simp

private lemma tendsto_gaussianReal_div_norm_ge (v : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun D : ℕ ↦ (gaussianReal 0 (v / D)).real {z | c ≤ |z|}) atTop (𝓝 0) := by
  have hbound : ∀ D : ℕ, 1 ≤ D →
      (gaussianReal 0 (v / D)).real {z | c ≤ |z|} ≤ ((v : ℝ) / D) / c ^ 2 := by
    intro D _
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (v / D)) := memLp_id_gaussianReal 2
    have hcheb := meas_ge_le_variance_div_sq hmem hc
    simp only [variance_id_gaussianReal, NNReal.coe_div, NNReal.coe_natCast] at hcheb
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
    simpa [Measure.real] using htoReal
  have hlim : Tendsto (fun D : ℕ ↦ ((v : ℝ) / D) / c ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ ↦ (v : ℝ) / (D : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.div_const (c ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ measureReal_nonneg) (eventually_atTop.mpr ⟨1, hbound⟩)

private lemma tendsto_gaussianReal_div_subset_abs_ge (v : ℝ≥0) {c : ℝ} (hc : 0 < c)
    {s : Set ℝ} (hs : s ⊆ {z : ℝ | c ≤ |z|}) :
    Tendsto (fun D : ℕ ↦ (gaussianReal 0 (v / D)).real s) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_gaussianReal_div_norm_ge v hc)
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono hs)

private lemma gaussianReal_div_map (v : ℝ≥0) {D : ℕ} (hD : 0 < D) :
    (gaussianReal 0 v).map ((√D)⁻¹ * ·) = gaussianReal 0 (v / D) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_natCast, inv_pow,
    Real.sq_sqrt hD_pos.le]
  ring

private lemma gaussianReal_div_Ioi_zero (v : ℝ≥0) {D : ℕ} (hD : 0 < D) :
    (gaussianReal 0 (v / D)).real (Ioi 0) = (gaussianReal 0 v).real (Ioi 0) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsqrt_pos : 0 < (√D)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hD_pos)
  have hpre : ((√D)⁻¹ * ·) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
    ext z
    rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioi]
    exact ⟨fun h ↦ pos_of_mul_pos_right h hsqrt_pos.le, fun h ↦ mul_pos hsqrt_pos h⟩
  rw [← gaussianReal_div_map v hD,
    map_measureReal_apply_of_aemeasurable (by fun_prop) measurableSet_Ioi, hpre]

private lemma gaussianReal_div_Iio_zero (v : ℝ≥0) {D : ℕ} (hD : 0 < D) :
    (gaussianReal 0 (v / D)).real (Iio 0) = (gaussianReal 0 v).real (Iio 0) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsqrt_pos : 0 < (√D)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hD_pos)
  have hpre : ((√D)⁻¹ * ·) ⁻¹' Iio (0 : ℝ) = Iio 0 := by
    ext z
    rw [Set.mem_preimage, Set.mem_Iio, Set.mem_Iio]
    exact ⟨fun h ↦ neg_of_mul_neg_right h hsqrt_pos.le,
      fun h ↦ mul_neg_of_pos_of_neg hsqrt_pos h⟩
  rw [← gaussianReal_div_map v hD,
    map_measureReal_apply_of_aemeasurable (by fun_prop) measurableSet_Iio, hpre]

end GaussianIntervals

/-! ### 3. Section 5 Central Limit Theorem (`Theorem 5.1`) -/

section CentralLimitTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ}

private lemma scaled_sub_mean_eq_neg (D : ℕ) (μ : ℝ) (S : ℝ) :
    √D * (μ - (D : ℝ)⁻¹ * S) = -((√D)⁻¹ * (S - D * μ)) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hsqrt_ne : √D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    field_simp [hD_pos.ne', hsqrt_ne]
    rw [Real.sq_sqrt hD_pos.le]
    ring

private lemma ae_eq_mean_of_variance_eq_zero
    (hY : MemLp (Y 0) 2 P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hvar : Var[Y 0; P] = 0) :
    ∀ᵐ ω ∂P, ∀ i, Y i ω = P[Y 0] := by
  refine ae_all_iff.2 fun i ↦ ?_
  have hi_mem : MemLp (Y i) 2 P := (hident i).memLp_iff.2 hY
  have hi_var : Var[Y i; P] = 0 := by rw [(hident i).variance_eq, hvar]
  have hi_int : P[Y i] = P[Y 0] := (hident i).integral_eq
  filter_upwards [ae_eq_integral_of_variance_eq_zero hi_mem hi_var] with ω hω
  rwa [hi_int] at hω

private lemma tendsto_sampleError_norm_ge
    (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun D : ℕ ↦ P.real {ω | c ≤ |P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω|})
      atTop (𝓝 0) := by
  let Z : ℕ → Ω → ℝ := fun D ω ↦ P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω
  have hmemY : ∀ i, MemLp (Y i) 2 P := fun i ↦ (hident i).memLp_iff.2 hY
  have hintY : ∀ i, Integrable (Y i) P := fun i ↦ (hmemY i).integrable one_le_two
  have hmemZ : ∀ D, MemLp (Z D) 2 P := fun D ↦ by
    have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range D, Y i ω) = ∑ i ∈ Finset.range D, Y i := by
      ext ω; simp
    have hZ_eq : Z D = fun ω ↦ P[Y 0] - (D : ℝ)⁻¹ * (∑ i ∈ Finset.range D, Y i) ω := by
      rw [← hsum_fn]
    rw [hZ_eq]
    exact (memLp_const (μ := P) P[Y 0]).sub
      ((memLp_finsetSum' (Finset.range D) fun i _ ↦ hmemY i).const_mul _)
  have hbound : ∀ D : ℕ, 1 ≤ D → P.real {ω | c ≤ |Z D ω|} ≤ (Var[Y 0; P] / D) / c ^ 2 := by
    intro D hD
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hD
    have hint_sum : Integrable (fun ω ↦ ∑ i ∈ Finset.range D, Y i ω) P :=
      integrable_finsetSum (Finset.range D) fun i _ ↦ hintY i
    have hmeanZ : P[Z D] = 0 := by
      change ∫ ω, P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω ∂P = 0
      rw [integral_sub (integrable_const _) (hint_sum.const_mul _), integral_const, smul_eq_mul,
        show P.real Set.univ = 1 by simp [Measure.real], one_mul, integral_const_mul,
        integral_finsetSum (Finset.range D) fun i _ ↦ hintY i]
      have hsum_eq : ∑ i ∈ Finset.range D, P[Y i] = (D : ℝ) * P[Y 0] := by
        rw [Finset.sum_congr rfl fun i _ ↦ (hident i).integral_eq,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hD_pos.ne', one_mul, sub_self]
    have hvarZ : Var[Z D; P] = Var[Y 0; P] / D := by
      have hae : AEStronglyMeasurable (fun ω ↦ (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω) P :=
        (hint_sum.const_mul _).aestronglyMeasurable
      change Var[fun ω ↦ P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω; P] = _
      rw [variance_const_sub hae P[Y 0], variance_const_mul]
      have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range D, Y i ω) = ∑ i ∈ Finset.range D, Y i := by
        ext ω; simp
      have hvar_sum : Var[fun ω ↦ ∑ i ∈ Finset.range D, Y i ω; P] = (D : ℝ) * Var[Y 0; P] := by
        rw [hsum_fn, IndepFun.variance_sum (fun i _ ↦ hmemY i)
          fun i _ j _ hij ↦ hindep.indepFun hij,
          Finset.sum_congr rfl fun i _ ↦ (hident i).variance_eq,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hvar_sum]
      field_simp [hD_pos.ne']
    have hcheb := meas_ge_le_variance_div_sq (hmemZ D) hc
    simp only [hmeanZ, sub_zero, hvarZ] at hcheb
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (div_nonneg (variance_nonneg _ _)
      (Nat.cast_nonneg _)) (sq_nonneg _))] at htoReal
    simpa [Measure.real, Z] using htoReal
  have hlim : Tendsto (fun D : ℕ ↦ (Var[Y 0; P] / D) / c ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ ↦ Var[Y 0; P] / (D : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.div_const (c ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ measureReal_nonneg) (eventually_atTop.mpr ⟨1, hbound⟩)

private lemma tendsto_sampleError_subset_abs_ge
    (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) {c : ℝ} (hc : 0 < c)
    {s : Set ℝ} (hs : s ⊆ {z : ℝ | c ≤ |z|}) :
    Tendsto (fun D : ℕ ↦ P.real {ω | P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω ∈ s})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sampleError_norm_ge hY hindep hident hc)
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono (Set.preimage_mono hs))

/-- **Central Limit Theorem (Mathlib canonical sign)**: for i.i.d. `L²` real random variables
`Y i` on `(Ω, P)`, `(√D)⁻¹ * (∑ i < D, Y i - D * 𝔼[Y 0])` converges in distribution to
`𝓝(0, Var[Y 0])`. -/
theorem centralLimitTheorem_tendstoInDistribution
    (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    TendstoInDistribution
      (fun (D : ℕ) ω ↦ (√D)⁻¹ * (∑ i ∈ Finset.range D, Y i ω - D * P[Y 0]))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 Var[Y 0; P].toNNReal) :=
  tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id hY hindep hident

/-- **Central Limit Theorem (normalized Section 5 sign)**: for i.i.d. `L²` real random variables
`Y i` on `(Ω, P)`, `√D * (𝔼[Y 0] - D⁻¹ * ∑ i < D, Y i)` converges in distribution to
`𝓝(0, Var[Y 0])`. -/
theorem centralLimitTheorem_tendstoInDistribution_sub
    (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    TendstoInDistribution
      (fun (D : ℕ) ω ↦ √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 Var[Y 0; P].toNNReal) := by
  have hneg := (centralLimitTheorem_tendstoInDistribution hY hindep hident).continuous_comp
    continuous_neg
  have h_eq : ∀ D : ℕ, (fun x ↦ -x) ∘
      (fun ω ↦ (√D)⁻¹ * (∑ i ∈ Finset.range D, Y i ω - D * P[Y 0])) =
      fun ω ↦ √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω) := by
    intro D
    ext ω
    exact (scaled_sub_mean_eq_neg D P[Y 0] (∑ i ∈ Finset.range D, Y i ω)).symm
  refine ⟨fun D ↦ ?_, aemeasurable_id, ?_⟩
  · rw [← h_eq D]
    exact hneg.forall_aemeasurable D
  · have hlim_eq :
        (⟨(gaussianReal 0 Var[Y 0; P].toNNReal).map (fun x : ℝ ↦ -x), inferInstance⟩ :
          ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 Var[Y 0; P].toNNReal).map id, inferInstance⟩ :=
      Subtype.ext (by simp [gaussianReal_map_neg])
    simpa [h_eq, hlim_eq] using hneg.tendsto

private lemma centralLimitTheorem_tendsto_measure_null_frontier
    (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_bdry : gaussianReal 0 Var[Y 0; P].toNNReal (frontier s) = 0) :
    Tendsto
      (fun D : ℕ ↦ P.real {ω | √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω) ∈ s})
      atTop (𝓝 ((gaussianReal 0 Var[Y 0; P].toNNReal).real s)) := by
  have hclt := centralLimitTheorem_tendstoInDistribution_sub hY hindep hident
  have h_rhs_eq :
      (⟨(gaussianReal 0 Var[Y 0; P].toNNReal).map id, inferInstance⟩ :
        ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 Var[Y 0; P].toNNReal, inferInstance⟩ :=
    Subtype.ext Measure.map_id
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (μ := ⟨gaussianReal 0 Var[Y 0; P].toNNReal, inferInstance⟩)
    (h_rhs_eq ▸ hclt.tendsto) (by simpa using hs_bdry)
  have hreal := (ENNReal.tendsto_toReal
    (measure_ne_top (gaussianReal 0 Var[Y 0; P].toNNReal) s)).comp hport
  have h_ae : ∀ D : ℕ,
      AEMeasurable (fun ω ↦ √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω)) P :=
    hclt.forall_aemeasurable
  have h_lhs : ∀ D : ℕ,
      ((⟨P.map (fun ω ↦ √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω)),
        inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ).real s =
        P.real {ω | √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω) ∈ s} := by
    intro D
    change (P.map (fun ω ↦ √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω))).real s = _
    rw [map_measureReal_apply_of_aemeasurable (h_ae D) hs_meas]
    rfl
  exact hreal.congr fun D ↦ h_lhs D

/-- **Central Limit Theorem (interval probability convergence)**: for i.i.d. `L²` real random
variables with positive variance `0 < Var[Y 0; P]`, the probability that
`√D * (𝔼[Y 0] - D⁻¹ * ∑ i < D, Y i)` lies in `(a, b)` converges to
`(gaussianReal 0 v).real (a, b)`. -/
theorem centralLimitTheorem_interval_tendsto
    (hY : MemLp (Y 0) 2 P) (hvar : 0 < Var[Y 0; P])
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (a b : ℝ) :
    Tendsto
      (fun D : ℕ ↦
        P.real {ω | √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω) ∈ Ioo a b})
      atTop (𝓝 ((gaussianReal 0 Var[Y 0; P].toNNReal).real (Ioo a b))) := by
  have hv_ne : Var[Y 0; P].toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvar).ne'
  exact centralLimitTheorem_tendsto_measure_null_frontier hY hindep hident
    measurableSet_Ioo (gaussianReal_zero_frontier_Ioo hv_ne a b)

/-- **Central Limit Theorem (explicit Gaussian interval integral)**: when `0 < Var[Y 0; P]` and
`a ≤ b`, the interval probability of `√D * (𝔼[Y 0] - D⁻¹ * ∑ i < D, Y i)` converges to the
explicit Gaussian density integral over `a..b`. -/
theorem centralLimitTheorem_interval_integral_tendsto
    (hY : MemLp (Y 0) 2 P) (hvar : 0 < Var[Y 0; P])
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto
      (fun D : ℕ ↦
        P.real {ω | √D * (P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω) ∈ Ioo a b})
      atTop
      (𝓝 ((√(2 * π) * √Var[Y 0; P])⁻¹ * ∫ z in a..b, Real.exp (-z ^ 2 / (2 * Var[Y 0; P])))) := by
  have hv_pos : 0 < (Var[Y 0; P].toNNReal : ℝ) := by
    simpa [Real.coe_toNNReal _ hvar.le] using hvar
  have h_eq := gaussianReal_real_Ioo_eq_intervalIntegral hv_pos hab
  simp only [Real.coe_toNNReal _ hvar.le] at h_eq
  rw [← h_eq]
  exact centralLimitTheorem_interval_tendsto hY hvar hindep hident a b

private lemma measureReal_Ioo_zero_left_eq_Ioi_sub_Ici {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : AEMeasurable f μ)
    {b : ℝ} (hb : 0 < b) :
    μ.real {ω | f ω ∈ Ioo 0 b} = μ.real {ω | f ω ∈ Ioi 0} - μ.real {ω | f ω ∈ Ici b} := by
  have h_disj : Disjoint (Ioo (0 : ℝ) b) (Ici b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2
  have hadd := measureReal_union (μ := μ.map f) h_disj measurableSet_Ici
    (measure_ne_top _ _) (measure_ne_top _ _)
  rw [Set.Ioo_union_Ici_eq_Ioi hb,
    map_measureReal_apply_of_aemeasurable hf measurableSet_Ioi,
    map_measureReal_apply_of_aemeasurable hf measurableSet_Ioo,
    map_measureReal_apply_of_aemeasurable hf measurableSet_Ici] at hadd
  change μ.real {ω | f ω ∈ Ioi 0} =
    μ.real {ω | f ω ∈ Ioo 0 b} + μ.real {ω | f ω ∈ Ici b} at hadd
  linarith

private lemma measureReal_Ioo_zero_right_eq_Iio_sub_Iic {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : AEMeasurable f μ)
    {a : ℝ} (ha : a < 0) :
    μ.real {ω | f ω ∈ Ioo a 0} = μ.real {ω | f ω ∈ Iio 0} - μ.real {ω | f ω ∈ Iic a} := by
  have h_disj : Disjoint (Iic a) (Ioo a (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
  have hadd := measureReal_union (μ := μ.map f) h_disj measurableSet_Ioo
    (measure_ne_top _ _) (measure_ne_top _ _)
  rw [Set.Iic_union_Ioo_eq_Iio ha,
    map_measureReal_apply_of_aemeasurable hf measurableSet_Iio,
    map_measureReal_apply_of_aemeasurable hf measurableSet_Iic,
    map_measureReal_apply_of_aemeasurable hf measurableSet_Ioo] at hadd
  change μ.real {ω | f ω ∈ Iio 0} =
    μ.real {ω | f ω ∈ Iic a} + μ.real {ω | f ω ∈ Ioo a 0} at hadd
  linarith

private lemma measureReal_compl_eq_one_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (hf : AEMeasurable f μ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real {ω | f ω ∈ s} = 1 - μ.real {ω | f ω ∈ sᶜ} := by
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have hcompl := measureReal_compl (μ := μ.map f) hs
  have huniv : (μ.map f).real Set.univ = 1 := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hf MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one]
  rw [huniv, map_measureReal_apply_of_aemeasurable hf hs.compl,
    map_measureReal_apply_of_aemeasurable hf hs] at hcompl
  change μ.real {ω | f ω ∈ sᶜ} = 1 - μ.real {ω | f ω ∈ s} at hcompl
  linarith

/-- **Central Limit Theorem (unnormalized asymptotic Gaussian difference)**: for i.i.d. `L²` real
random variables `Y i` on `(Ω, P)` and every `a, b : ℝ`, the interval probabilities of
`𝔼[Y 0] - D⁻¹ * ∑ i < D, Y i` and `gaussianReal 0 (Var[Y 0] / D)` have difference tending to
`0`. -/
theorem centralLimitTheorem_unnormalized_diff_tendsto
    (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (a b : ℝ) :
    Tendsto
      (fun D : ℕ ↦
        |P.real {ω | P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω ∈ Ioo a b} -
          (gaussianReal 0 (Var[Y 0; P].toNNReal / D)).real (Ioo a b)|)
      atTop (𝓝 0) := by
  let v := Var[Y 0; P].toNNReal
  let Z : ℕ → Ω → ℝ := fun D ω ↦ P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω
  have hZ_meas : ∀ D, AEMeasurable (Z D) P := fun D ↦ aemeasurable_const.sub
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _)
  by_cases hvar_eq : Var[Y 0; P] = 0
  · have hv_eq : v = 0 := by simp [v, hvar_eq]
    have hae := ae_eq_mean_of_variance_eq_zero hY hident hvar_eq
    have h_ev : ∀ᶠ D in atTop,
        |P.real {ω | Z D ω ∈ Ioo a b} - (gaussianReal 0 (v / D)).real (Ioo a b)| = 0 := by
      refine eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩
      have hD_pos : (0 : ℝ) < D := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hD
      have hZ_zero : Z D =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with ω hω
        have hsum : ∑ i ∈ Finset.range D, Y i ω = D * P[Y 0] := by
          simp [Finset.sum_congr rfl fun i _ ↦ hω i]
        simp [Z, hsum, ← mul_assoc, inv_mul_cancel₀ hD_pos.ne']
      have h_eq_map : P.real {ω | Z D ω ∈ Ioo a b} = (Measure.dirac (0 : ℝ)).real (Ioo a b) := by
        have h1 : P.real {ω | Z D ω ∈ Ioo a b} = (P.map (Z D)).real (Ioo a b) := by
          rw [map_measureReal_apply_of_aemeasurable (hZ_meas D) measurableSet_Ioo]; rfl
        have h2 : P.map (Z D) = Measure.dirac 0 := by
          rw [Measure.map_congr hZ_zero, Measure.map_const, measure_univ, one_smul]
        rw [h1, h2]
      rw [hv_eq, zero_div, gaussianReal_zero_var, h_eq_map, sub_self, abs_zero]
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ hD ↦ hD.symm)
  have hvar : 0 < Var[Y 0; P] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hvar_eq)
  have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr hvar).ne'
  have hdiff : ∀ {L : ℝ} {f g : ℕ → ℝ}, Tendsto f atTop (𝓝 L) → Tendsto g atTop (𝓝 L) →
      Tendsto (fun D ↦ |f D - g D|) atTop (𝓝 0) :=
    fun hf hg ↦ by simpa [sub_self, abs_zero] using (hf.sub hg).abs
  rcases le_or_gt b a with hba | hab
  · exact tendsto_const_nhds.congr fun D ↦ by
      rw [Ioo_eq_empty_of_le hba]; simp [Measure.real]
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hsub : Ioo a b ⊆ {z : ℝ | -b ≤ |z|} := fun z hz ↦ by
        rw [Set.mem_ofPred_eq, abs_of_neg (hz.2.trans hb_neg)]; linarith [hz.2]
      exact hdiff (tendsto_sampleError_subset_abs_ge hY hindep hident (neg_pos.mpr hb_neg) hsub)
        (tendsto_gaussianReal_div_subset_abs_ge v (neg_pos.mpr hb_neg) hsub)
    · have hsub : Iic a ⊆ {z : ℝ | -a ≤ |z|} := fun z hz ↦ by
        rw [Set.mem_ofPred_eq, abs_of_neg (lt_of_le_of_lt hz ha_neg)]
        linarith [Set.mem_Iic.mp hz]
      have h_lhs_iio : Tendsto (fun D : ℕ ↦ P.real {ω | Z D ω ∈ Iio 0}) atTop
          (𝓝 ((gaussianReal 0 v).real (Iio 0))) := by
        refine (centralLimitTheorem_tendsto_measure_null_frontier hY hindep hident
          measurableSet_Iio (gaussianReal_zero_frontier_Iio hv_ne)).congr'
          (eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩)
        have hsqrt : 0 < √D := Real.sqrt_pos.mpr (by exact_mod_cast Nat.lt_of_lt_of_le one_pos hD)
        congr 1; ext ω; change √D * Z D ω < 0 ↔ Z D ω < 0
        exact ⟨fun h ↦ neg_of_mul_neg_right h hsqrt.le, fun h ↦ mul_neg_of_pos_of_neg hsqrt h⟩
      have h_lhs : Tendsto (fun D : ℕ ↦ P.real {ω | Z D ω ∈ Ioo a 0}) atTop
          (𝓝 ((gaussianReal 0 v).real (Iio 0))) := by
        have h_eq := h_lhs_iio.sub
          (tendsto_sampleError_subset_abs_ge hY hindep hident (neg_pos.mpr ha_neg) hsub)
        rw [sub_zero] at h_eq
        exact h_eq.congr fun D ↦
          (measureReal_Ioo_zero_right_eq_Iio_sub_Iic P (Z D) (hZ_meas D) ha_neg).symm
      have h_rhs_iio : Tendsto (fun D : ℕ ↦ (gaussianReal 0 (v / D)).real (Iio 0)) atTop
          (𝓝 ((gaussianReal 0 v).real (Iio 0))) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun D hD ↦
          (gaussianReal_div_Iio_zero v hD).symm⟩)
      have h_rhs : Tendsto (fun D : ℕ ↦ (gaussianReal 0 (v / D)).real (Ioo a 0)) atTop
          (𝓝 ((gaussianReal 0 v).real (Iio 0))) := by
        have h_eq := h_rhs_iio.sub
          (tendsto_gaussianReal_div_subset_abs_ge v (neg_pos.mpr ha_neg) hsub)
        rw [sub_zero] at h_eq
        exact h_eq.congr fun D ↦ (measureReal_Ioo_zero_right_eq_Iio_sub_Iic
          (gaussianReal 0 (v / D)) id aemeasurable_id ha_neg).symm
      exact hdiff h_lhs h_rhs
    · let c := min (-a) b
      have hc : 0 < c := lt_min (neg_pos.mpr ha_neg) hb_pos
      have hsub : (Ioo a b)ᶜ ⊆ {z : ℝ | c ≤ |z|} := fun z hz ↦ by
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hz
        rw [Set.mem_ofPred_eq]
        rcases hz with hza | hbz
        · exact (min_le_left _ _).trans (by rw [abs_of_nonpos (hza.trans ha_neg.le)]; linarith)
        · exact (min_le_right _ _).trans (by rw [abs_of_nonneg (hb_pos.le.trans hbz)]; exact hbz)
      have h_lhs : Tendsto (fun D : ℕ ↦ P.real {ω | Z D ω ∈ Ioo a b}) atTop (𝓝 1) := by
        have hsub1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_sampleError_subset_abs_ge hY hindep hident hc hsub)
        rw [sub_zero] at hsub1
        exact hsub1.congr fun D ↦
          (measureReal_compl_eq_one_sub P (Z D) (hZ_meas D) measurableSet_Ioo).symm
      have h_rhs : Tendsto (fun D : ℕ ↦ (gaussianReal 0 (v / D)).real (Ioo a b)) atTop (𝓝 1) := by
        have hsub1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_gaussianReal_div_subset_abs_ge v hc hsub)
        rw [sub_zero] at hsub1
        exact hsub1.congr fun D ↦ (measureReal_compl_eq_one_sub
          (gaussianReal 0 (v / D)) id aemeasurable_id measurableSet_Ioo).symm
      exact hdiff h_lhs h_rhs
  · have hsub : Ici b ⊆ {z : ℝ | b ≤ |z|} := fun z hz ↦ by
      rw [Set.mem_ofPred_eq, abs_of_nonneg (hab.le.trans (Set.mem_Ici.mp hz))]
      exact Set.mem_Ici.mp hz
    have h_lhs_ioi : Tendsto (fun D : ℕ ↦ P.real {ω | Z D ω ∈ Ioi 0}) atTop
        (𝓝 ((gaussianReal 0 v).real (Ioi 0))) := by
      refine (centralLimitTheorem_tendsto_measure_null_frontier hY hindep hident
        measurableSet_Ioi (gaussianReal_zero_frontier_Ioi hv_ne)).congr'
        (eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩)
      have hsqrt : 0 < √D := Real.sqrt_pos.mpr (by exact_mod_cast Nat.lt_of_lt_of_le one_pos hD)
      congr 1; ext ω; change 0 < √D * Z D ω ↔ 0 < Z D ω
      exact ⟨fun h ↦ pos_of_mul_pos_right h hsqrt.le, fun h ↦ mul_pos hsqrt h⟩
    have h_lhs : Tendsto (fun D : ℕ ↦ P.real {ω | Z D ω ∈ Ioo 0 b}) atTop
        (𝓝 ((gaussianReal 0 v).real (Ioi 0))) := by
      have h_eq := h_lhs_ioi.sub (tendsto_sampleError_subset_abs_ge hY hindep hident hab hsub)
      rw [sub_zero] at h_eq
      exact h_eq.congr fun D ↦
        (measureReal_Ioo_zero_left_eq_Ioi_sub_Ici P (Z D) (hZ_meas D) hab).symm
    have h_rhs_ioi : Tendsto (fun D : ℕ ↦ (gaussianReal 0 (v / D)).real (Ioi 0)) atTop
        (𝓝 ((gaussianReal 0 v).real (Ioi 0))) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun D hD ↦
        (gaussianReal_div_Ioi_zero v hD).symm⟩)
    have h_rhs : Tendsto (fun D : ℕ ↦ (gaussianReal 0 (v / D)).real (Ioo 0 b)) atTop
        (𝓝 ((gaussianReal 0 v).real (Ioi 0))) := by
      have h_eq := h_rhs_ioi.sub (tendsto_gaussianReal_div_subset_abs_ge v hab hsub)
      rw [sub_zero] at h_eq
      exact h_eq.congr fun D ↦ (measureReal_Ioo_zero_left_eq_Ioi_sub_Ici
        (gaussianReal 0 (v / D)) id aemeasurable_id hab).symm
    exact hdiff h_lhs h_rhs
  · have hsub : Ioo a b ⊆ {z : ℝ | a ≤ |z|} := fun z hz ↦ by
      rw [Set.mem_ofPred_eq, abs_of_pos (ha_pos.trans hz.1)]; exact hz.1.le
    exact hdiff (tendsto_sampleError_subset_abs_ge hY hindep hident ha_pos hsub)
      (tendsto_gaussianReal_div_subset_abs_ge v ha_pos hsub)

/-- **Central Limit Theorem (unnormalized explicit integral difference)**: for i.i.d. `L²` real
random variables with `0 < Var[Y 0; P]` and `a ≤ b`, the difference between
`P[𝔼[Y 0] - D⁻¹ ∑ Y_i ∈ (a, b)]` and the explicit Gaussian density integral
`(√D / (√(2 * π) * √Var[Y 0])) * ∫ z in a..b, exp(-z² D / (2 Var[Y 0]))` tends to `0`. -/
theorem centralLimitTheorem_unnormalized_integral_diff_tendsto
    (hY : MemLp (Y 0) 2 P) (hvar : 0 < Var[Y 0; P])
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto
      (fun D : ℕ ↦
        |P.real {ω | P[Y 0] - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, Y i ω ∈ Ioo a b} -
          (√D / (√(2 * π) * √Var[Y 0; P])) *
            ∫ z in a..b, Real.exp (-z ^ 2 * D / (2 * Var[Y 0; P]))|)
      atTop (𝓝 0) := by
  have hv_pos : 0 < (Var[Y 0; P].toNNReal : ℝ) := by
    simpa [Real.coe_toNNReal _ hvar.le] using hvar
  have hbase := centralLimitTheorem_unnormalized_diff_tendsto hY hindep hident a b
  refine hbase.congr' (eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩)
  have h_eq := gaussianReal_real_Ioo_div_eq_intervalIntegral hv_pos hD hab
  simp only [Real.coe_toNNReal _ hvar.le] at h_eq
  rw [h_eq]

end CentralLimitTheorem

/-! ### 4. Section 5 CLT for Random Neural Networks (`Theorem 5.2`, `CLT_RNNs`) -/

section CLTRNNs

section VarianceFormula

variable {Θ : Type*} {mΘ : MeasurableSpace Θ} {μΘ : Measure Θ}
  {N : ℕ} {h : EuclideanSpace ℝ (Fin N) → Θ → ℝ} {w : Θ → ℝ}
  {u : EuclideanSpace ℝ (Fin N) → ℝ}

/-- Variance formula `σ²(x) = ∫_Θ |w(θ) h(x, θ) - u(x)|² dμ_Θ(θ)` in `CLT_RNNs`. -/
theorem rnnVariance_eq_integral (x : EuclideanSpace ℝ (Fin N))
    (hw : Measurable w) (hhx : Measurable (h x))
    (hux : u x = ∫ t, w t * h x t ∂μΘ) :
    Var[fun t ↦ w t * h x t; μΘ] = ∫ t, (w t * h x t - u x) ^ 2 ∂μΘ := by
  have hm : AEMeasurable (fun t ↦ w t * h x t) μΘ := (hw.mul hhx).aemeasurable
  rw [variance_eq_integral hm, hux]

end VarianceFormula

section RNNHelpers

variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω} {mΘ : MeasurableSpace Θ}
  {P : Measure Ω} {μΘ : Measure Θ} {N : ℕ} {θ : ℕ → Ω → Θ}
  {h : EuclideanSpace ℝ (Fin N) → Θ → ℝ} {w : Θ → ℝ}
  {u : EuclideanSpace ℝ (Fin N) → ℝ}

private lemma rnn_expectation_eq (x : EuclideanSpace ℝ (Fin N))
    (h_law : HasLaw (θ 0) μΘ P) (hw : Measurable w) (hhx : Measurable (h x))
    (hux : u x = ∫ t, w t * h x t ∂μΘ) :
    P[fun ω ↦ w (θ 0 ω) * h x (θ 0 ω)] = u x := by
  have hcomp := h_law.integral_comp (f := fun t ↦ w t * h x t) (hw.mul hhx).aestronglyMeasurable
  exact hcomp.trans hux.symm

private lemma rnn_variance_eq (x : EuclideanSpace ℝ (Fin N))
    (h_law : HasLaw (θ 0) μΘ P) (hw : Measurable w) (hhx : Measurable (h x)) :
    Var[fun ω ↦ w (θ 0 ω) * h x (θ 0 ω); P] = Var[fun t ↦ w t * h x t; μΘ] := by
  have hg : AEMeasurable (fun t ↦ w t * h x t) μΘ := (hw.mul hhx).aemeasurable
  have hmap := variance_map (μ := P) (Y := θ 0) (X := fun t ↦ w t * h x t)
    (by rwa [h_law.map_eq]) h_law.aemeasurable
  rw [h_law.map_eq] at hmap
  exact hmap.symm

private lemma rnn_terms_properties (x : EuclideanSpace ℝ (Fin N))
    (h_law : HasLaw (θ 0) μΘ P) (h_indep : iIndepFun θ P)
    (h_ident : ∀ i, IdentDistrib (θ i) (θ 0) P P)
    (hhx : Measurable (h x)) (hw : Measurable w)
    (hux : u x = ∫ t, w t * h x t ∂μΘ)
    (h_memLp : MemLp (fun t ↦ w t * h x t) 2 μΘ) :
    MemLp (fun ω ↦ w (θ 0 ω) * h x (θ 0 ω)) 2 P ∧
      iIndepFun (fun i ω ↦ w (θ i ω) * h x (θ i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ w (θ i ω) * h x (θ i ω))
        (fun ω ↦ w (θ 0 ω) * h x (θ 0 ω)) P P) ∧
      P[fun ω ↦ w (θ 0 ω) * h x (θ 0 ω)] = u x ∧
      Var[fun ω ↦ w (θ 0 ω) * h x (θ 0 ω); P] = Var[fun t ↦ w t * h x t; μΘ] :=
  ⟨h_law.memLp_comp h_memLp,
    h_indep.comp (fun _ t ↦ w t * h x t) fun _ ↦ hw.mul hhx,
    fun i ↦ (h_ident i).comp (hw.mul hhx),
    rnn_expectation_eq x h_law hw hhx hux,
    rnn_variance_eq x h_law hw hhx⟩

end RNNHelpers

variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω} {mΘ : MeasurableSpace Θ}
  {P : Measure Ω} [IsProbabilityMeasure P] {μΘ : Measure Θ}
  {N : ℕ} {θ : ℕ → Ω → Θ}
  {h : EuclideanSpace ℝ (Fin N) → Θ → ℝ} {w : Θ → ℝ}
  {u : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **CLT for Random Neural Networks (normalized weak convergence)**: for i.i.d. parameters
`θ i ∼ μΘ`, measurable `w` and `h x`, target `u x = ∫ t, w t * h x t ∂μΘ`, and finite variance
`MemLp (fun t ↦ w t * h x t) 2 μΘ`, `√D * (u x - D⁻¹ * ∑ i < D, w (θ i) * h x (θ i))`
converges in distribution to `𝓝(0, σ²(x))`. -/
theorem clt_rnns_tendstoInDistribution
    (h_law : HasLaw (θ 0) μΘ P) (h_indep : iIndepFun θ P)
    (h_ident : ∀ i, IdentDistrib (θ i) (θ 0) P P)
    (hh : ∀ x, Measurable (h x)) (hw : Measurable w)
    (hu : ∀ x, u x = ∫ t, w t * h x t ∂μΘ)
    (h_memLp : ∀ x, MemLp (fun t ↦ w t * h x t) 2 μΘ)
    (x : EuclideanSpace ℝ (Fin N)) :
    TendstoInDistribution
      (fun (D : ℕ) ω ↦ √D * (u x - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, w (θ i ω) * h x (θ i ω)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 Var[fun t ↦ w t * h x t; μΘ].toNNReal) := by
  obtain ⟨hY_mem, hY_indep, hY_ident, h_exp, h_var⟩ :=
    rnn_terms_properties x h_law h_indep h_ident (hh x) hw (hu x) (h_memLp x)
  have hclt := centralLimitTheorem_tendstoInDistribution_sub
    (Y := fun i ω ↦ w (θ i ω) * h x (θ i ω)) hY_mem hY_indep hY_ident
  rw [h_exp, h_var] at hclt
  exact hclt

/-- **CLT for Random Neural Networks (normalized interval probability convergence)**: when
`0 < Var[fun t ↦ w t * h x t; μΘ]`, the probability that
`√D * (u x - D⁻¹ * ∑ i < D, w (θ i) * h x (θ i))` lies in `(a, b)` converges to
`(gaussianReal 0 σ²(x)).real (a, b)`. -/
theorem clt_rnns_interval_tendsto
    (h_law : HasLaw (θ 0) μΘ P) (h_indep : iIndepFun θ P)
    (h_ident : ∀ i, IdentDistrib (θ i) (θ 0) P P)
    (hh : ∀ x, Measurable (h x)) (hw : Measurable w)
    (hu : ∀ x, u x = ∫ t, w t * h x t ∂μΘ)
    (h_memLp : ∀ x, MemLp (fun t ↦ w t * h x t) 2 μΘ)
    (x : EuclideanSpace ℝ (Fin N)) (hvar : 0 < Var[fun t ↦ w t * h x t; μΘ])
    (a b : ℝ) :
    Tendsto
      (fun D : ℕ ↦
        P.real {ω |
          √D * (u x - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, w (θ i ω) * h x (θ i ω)) ∈ Ioo a b})
      atTop (𝓝 ((gaussianReal 0 Var[fun t ↦ w t * h x t; μΘ].toNNReal).real (Ioo a b))) := by
  obtain ⟨hY_mem, hY_indep, hY_ident, h_exp, h_var⟩ :=
    rnn_terms_properties x h_law h_indep h_ident (hh x) hw (hu x) (h_memLp x)
  have hclt := centralLimitTheorem_interval_tendsto
    (Y := fun i ω ↦ w (θ i ω) * h x (θ i ω)) hY_mem (h_var.symm ▸ hvar) hY_indep hY_ident a b
  rw [h_exp, h_var] at hclt
  exact hclt

/-- **CLT for Random Neural Networks (normalized explicit Gaussian integral)**: when
`0 < Var[fun t ↦ w t * h x t; μΘ]` and `a ≤ b`, the interval probability converges to the
explicit Gaussian density integral over `a..b`. -/
theorem clt_rnns_interval_integral_tendsto
    (h_law : HasLaw (θ 0) μΘ P) (h_indep : iIndepFun θ P)
    (h_ident : ∀ i, IdentDistrib (θ i) (θ 0) P P)
    (hh : ∀ x, Measurable (h x)) (hw : Measurable w)
    (hu : ∀ x, u x = ∫ t, w t * h x t ∂μΘ)
    (h_memLp : ∀ x, MemLp (fun t ↦ w t * h x t) 2 μΘ)
    (x : EuclideanSpace ℝ (Fin N)) (hvar : 0 < Var[fun t ↦ w t * h x t; μΘ])
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto
      (fun D : ℕ ↦
        P.real {ω |
          √D * (u x - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, w (θ i ω) * h x (θ i ω)) ∈ Ioo a b})
      atTop
      (𝓝 ((√(2 * π) * √Var[fun t ↦ w t * h x t; μΘ])⁻¹ *
        ∫ z in a..b, Real.exp (-z ^ 2 / (2 * Var[fun t ↦ w t * h x t; μΘ])))) := by
  obtain ⟨hY_mem, hY_indep, hY_ident, h_exp, h_var⟩ :=
    rnn_terms_properties x h_law h_indep h_ident (hh x) hw (hu x) (h_memLp x)
  have hclt := centralLimitTheorem_interval_integral_tendsto
    (Y := fun i ω ↦ w (θ i ω) * h x (θ i ω)) hY_mem (h_var.symm ▸ hvar) hY_indep hY_ident hab
  rw [h_exp, h_var] at hclt
  exact hclt

/-- **CLT for Random Neural Networks (unnormalized asymptotic Gaussian difference)**: for every
`a, b : ℝ`, the difference between `P[u x - D⁻¹ ∑ w(θ_i) h(x, θ_i) ∈ (a, b)]` and
`gaussianReal 0 (σ²(x) / D) (a, b)` tends to `0` as `D → ∞`. -/
theorem clt_rnns_unnormalized_diff_tendsto
    (h_law : HasLaw (θ 0) μΘ P) (h_indep : iIndepFun θ P)
    (h_ident : ∀ i, IdentDistrib (θ i) (θ 0) P P)
    (hh : ∀ x, Measurable (h x)) (hw : Measurable w)
    (hu : ∀ x, u x = ∫ t, w t * h x t ∂μΘ)
    (h_memLp : ∀ x, MemLp (fun t ↦ w t * h x t) 2 μΘ)
    (x : EuclideanSpace ℝ (Fin N)) (a b : ℝ) :
    Tendsto
      (fun D : ℕ ↦
        |P.real {ω | u x - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, w (θ i ω) * h x (θ i ω) ∈ Ioo a b} -
          (gaussianReal 0 (Var[fun t ↦ w t * h x t; μΘ].toNNReal / D)).real (Ioo a b)|)
      atTop (𝓝 0) := by
  obtain ⟨hY_mem, hY_indep, hY_ident, h_exp, h_var⟩ :=
    rnn_terms_properties x h_law h_indep h_ident (hh x) hw (hu x) (h_memLp x)
  have hclt := centralLimitTheorem_unnormalized_diff_tendsto
    (Y := fun i ω ↦ w (θ i ω) * h x (θ i ω)) hY_mem hY_indep hY_ident a b
  rw [h_exp, h_var] at hclt
  exact hclt

/-- **CLT for Random Neural Networks (unnormalized explicit integral difference)**: when
`0 < σ²(x)` and `a ≤ b`, the difference between `P[u x - D⁻¹ ∑ w(θ_i) h(x, θ_i) ∈ (a, b)]` and
`(√D / (√(2 * π) * σ(x))) * ∫ z in a..b, exp(-z² D / (2 σ²(x)))` tends to `0`. -/
theorem clt_rnns_unnormalized_integral_diff_tendsto
    (h_law : HasLaw (θ 0) μΘ P) (h_indep : iIndepFun θ P)
    (h_ident : ∀ i, IdentDistrib (θ i) (θ 0) P P)
    (hh : ∀ x, Measurable (h x)) (hw : Measurable w)
    (hu : ∀ x, u x = ∫ t, w t * h x t ∂μΘ)
    (h_memLp : ∀ x, MemLp (fun t ↦ w t * h x t) 2 μΘ)
    (x : EuclideanSpace ℝ (Fin N)) (hvar : 0 < Var[fun t ↦ w t * h x t; μΘ])
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto
      (fun D : ℕ ↦
        |P.real {ω | u x - (D : ℝ)⁻¹ * ∑ i ∈ Finset.range D, w (θ i ω) * h x (θ i ω) ∈ Ioo a b} -
          (√D / (√(2 * π) * √Var[fun t ↦ w t * h x t; μΘ])) *
            ∫ z in a..b, Real.exp (-z ^ 2 * D / (2 * Var[fun t ↦ w t * h x t; μΘ]))|)
      atTop (𝓝 0) := by
  obtain ⟨hY_mem, hY_indep, hY_ident, h_exp, h_var⟩ :=
    rnn_terms_properties x h_law h_indep h_ident (hh x) hw (hu x) (h_memLp x)
  have hclt := centralLimitTheorem_unnormalized_integral_diff_tendsto
    (Y := fun i ω ↦ w (θ i ω) * h x (θ i ω)) hY_mem (h_var.symm ▸ hvar) hY_indep hY_ident hab
  rw [h_exp, h_var] at hclt
  exact hclt

end CLTRNNs

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

/-- **Non-vacuity check for Theorem 5.1**: an infinite i.i.d. Rademacher sequence on
`ℕ → ℝ` jointly satisfies all hypotheses of `centralLimitTheorem_tendstoInDistribution` and
`centralLimitTheorem_interval_integral_tendsto` with mean `0` and variance `1`. -/
theorem centralLimitTheorem_nonempty_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ),
      iIndepFun Y P ∧ (∀ i, IdentDistrib (Y i) (Y 0) P P) ∧ MemLp (Y 0) 2 P ∧
      P[Y 0] = 0 ∧ Var[Y 0; P] = 1 := by
  let Ω := ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let Y : ℕ → Ω → ℝ := fun i ω ↦ ω i
  have h_law : ∀ i, HasLaw (Y i) TauCeti.Probability.rademacherMeasure P := fun i ↦
    ⟨measurable_pi_apply i |>.aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have h_indep : iIndepFun Y P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have h_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P :=
    fun i ↦ (h_law i).identDistrib (h_law 0)
  have h_mem0 : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (ε := id) Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> norm_num
  have h_mem : MemLp (Y 0) 2 P := (h_law 0).memLp h_mem0
  have h_mean : P[Y 0] = 0 := by
    rw [(h_law 0).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have h_var : Var[Y 0; P] = 1 := by
    rw [(h_law 0).variance_eq, TauCeti.Probability.variance_id_rademacherMeasure]
  exact ⟨Ω, inferInstance, P, inferInstance, Y, h_indep, h_ident, h_mem, h_mean, h_var⟩

/-- **Non-vacuity check for Theorem 5.2 (`CLT_RNNs`)**: for every input dimension `N`, an
`N`-dimensional `tanhNeuron` random neural network with i.i.d. Rademacher weights `α ∈ ℝ^N` and
bias `β ∈ ℝ` jointly satisfies every hypothesis of `clt_rnns_interval_integral_tendsto` and
`clt_rnns_unnormalized_integral_diff_tendsto` with strictly positive variance `0 < σ²(x)` for
all `x : EuclideanSpace ℝ (Fin N)`. -/
theorem clt_rnns_tanh_nonempty_witness (N : ℕ) :
    ∃ (Ω Θ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Θ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μΘ : Measure Θ) (_ : IsProbabilityMeasure μΘ)
      (θ : ℕ → Ω → Θ) (h : EuclideanSpace ℝ (Fin N) → Θ → ℝ)
      (w : Θ → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ),
      HasLaw (θ 0) μΘ P ∧ iIndepFun θ P ∧ (∀ i, IdentDistrib (θ i) (θ 0) P P) ∧
      (∀ x, Measurable (h x)) ∧ Measurable w ∧
      (∀ x, u x = ∫ t, w t * h x t ∂μΘ) ∧
      (∀ x, MemLp (fun t ↦ w t * h x t) 2 μΘ) ∧
      (∀ x, 0 < Var[fun t ↦ w t * h x t; μΘ]) := by
  let e := (EuclideanSpace.equiv (Fin N) ℝ).symm
  let μα : Measure (EuclideanSpace ℝ (Fin N)) :=
    (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure).map e
  have hμα_prob : IsProbabilityMeasure μα :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.aemeasurable).mpr inferInstance
  let Θ := EuclideanSpace ℝ (Fin N) × ℝ
  let μΘ : Measure Θ := μα.prod TauCeti.Probability.rademacherMeasure
  let Ω := ℕ → Θ
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μΘ
  let θ : ℕ → Ω → Θ := fun i ω ↦ ω i
  let h : EuclideanSpace ℝ (Fin N) → Θ → ℝ := tanhNeuron
  let w : Θ → ℝ := fun _ ↦ 1
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∫ t, w t * h x t ∂μΘ
  have h_law_all : ∀ i, HasLaw (θ i) μΘ P := fun i ↦
    ⟨measurable_pi_apply i |>.aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have h_indep : iIndepFun θ P :=
    iIndepFun_infinitePi (X := fun _ (t : Θ) ↦ t) fun _ ↦ measurable_id
  have h_ident : ∀ i, IdentDistrib (θ i) (θ 0) P P :=
    fun i ↦ (h_law_all i).identDistrib (h_law_all 0)
  have h_memLp : ∀ x, MemLp (fun t ↦ w t * h x t) 2 μΘ := fun x ↦ by
    refine MemLp.of_bound ((measurable_const.mul (measurable_tanhNeuron x)).aestronglyMeasurable)
      1 (.of_forall fun t ↦ ?_)
    simpa [w, h, Real.norm_eq_abs] using abs_tanhNeuron_le_one x t
  have h_var_pos : ∀ x, 0 < Var[fun t ↦ w t * h x t; μΘ] := by
    intro x
    refine lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm fun h0 ↦ ?_)
    have hae := ae_eq_integral_of_variance_eq_zero (h_memLp x) h0
    let α₀ : EuclideanSpace ℝ (Fin N) := e (fun _ ↦ 1)
    have hα₀_pos : 0 < μα {α₀} := by
      have hpre : e ⁻¹' {α₀} = Set.univ.pi fun _ : Fin N ↦ {(1 : ℝ)} := by
        ext v
        simp [α₀, e.injective.eq_iff, funext_iff]
      rw [Measure.map_apply e.continuous.measurable (measurableSet_singleton _), hpre,
        Measure.pi_pi]
      simp only [TauCeti.Probability.rademacherMeasure_singleton, or_true, ↓reduceIte,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_pos (by norm_num) N
    have hpt_pos : ∀ b : ℝ, b = -1 ∨ b = 1 → 0 < μΘ {(α₀, b)} := by
      intro b hb
      have hprod : ({(α₀, b)} : Set Θ) = {α₀} ×ˢ {b} := Set.singleton_prod_singleton.symm
      have hrad : TauCeti.Probability.rademacherMeasure {b} = 1 / 2 := by simp [hb]
      rw [hprod, Measure.prod_prod, hrad]
      exact ENNReal.mul_pos hα₀_pos.ne' (by norm_num)
    have hval : ∀ b : ℝ, b = -1 ∨ b = 1 →
        w (α₀, b) * h x (α₀, b) = ∫ t, w t * h x t ∂μΘ := by
      intro b hb
      by_contra hne
      have hle : μΘ {(α₀, b)} ≤ μΘ {t | w t * h x t ≠ ∫ s, w s * h x s ∂μΘ} :=
        measure_mono (Set.singleton_subset_iff.mpr hne)
      rw [ae_iff.mp hae, nonpos_iff_eq_zero] at hle
      exact (hpt_pos b hb).ne' hle
    have h_eq_tanh : Real.tanh (inner ℝ α₀ x + 1) = Real.tanh (inner ℝ α₀ x + (-1)) := by
      have h1 := hval 1 (Or.inr rfl)
      have h2 := hval (-1) (Or.inl rfl)
      simpa [w, h, tanhNeuron_apply] using h1.trans h2.symm
    have h_inj := Real.tanh_injective h_eq_tanh
    linarith
  exact ⟨Ω, Θ, inferInstance, inferInstance, P, inferInstance, μΘ, inferInstance,
    θ, h, w, u, h_law_all 0, h_indep, h_ident, measurable_tanhNeuron, measurable_const,
    fun _ ↦ rfl, h_memLp, h_var_pos⟩

end NonVacuity

end Papers.arxiv_2211_09515
