module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.Algorithms
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Useful Lemmas: Operator Calculus, Linearization, SC–SC Equivalence, and WOR Sampling

Analytical and probabilistic foundations used across the convergence proofs of GDA, PPM, and AGDA
in `arXiv:2206.02953`.

## Main declarations

- **Lipschitz and strongly monotone operator calculus**:
  `le_of_isStronglyMonotone_lipschitz`, `lipschitz_ae_differentiableAt`,
  `opNorm_fderiv_le_of_lipschitz`, `existsUnique_root_of_lipschitz_stronglyMonotone`,
  `inner_fderiv_ge_of_stronglyMonotone`.
- **Linearization engine and operator-norm bounds**:
  `exists_linearization_of_lipschitz`, `exists_simultaneous_linearization`,
  `opNorm_id_sub_smul_le`, `norm_sq_id_add_smul_ge`.
- **Smooth SC–SC minimax and root-finding equivalence**:
  `isStronglyMonotone_gradOperator_of_isSCSC`, `scsc_minimax_root_equivalence`.
- **Without-replacement sample mean expectations and variances**:
  `unifExpect_perm_apply`, `unifExpect_wor_partial_mean`, `unifExpect_perm_inner_ne`,
  `unifExpect_wor_partial_sum_norm_sq`, `unifExpect_wor_sample_mean_var`,
  `sum_unifExpect_wor_partial_sum_norm_sq_eq`, `sum_unifExpect_wor_partial_sum_norm_sq_le`,
  `sum_range_unifExpect_wor_partial_sum_norm_sq_le`.

## Source correspondence

From `arXiv:2206.02953` (`supplement.tex`, Section B; `neurips_2022.tex`, Section 3.1):

- : `le_of_isStronglyMonotone_lipschitz`,
  `lipschitz_ae_differentiableAt`, `opNorm_fderiv_le_of_lipschitz`,
  `existsUnique_root_of_lipschitz_stronglyMonotone`, `inner_fderiv_ge_of_stronglyMonotone`.
- , :
  `isStronglyMonotone_gradOperator_of_isSCSC`, `scsc_minimax_root_equivalence`.
- : `unifExpect_perm_apply`, `unifExpect_wor_partial_mean`,
  `unifExpect_perm_inner_ne`, `unifExpect_wor_partial_sum_norm_sq`,
  `unifExpect_wor_sample_mean_var`, `sum_unifExpect_wor_partial_sum_norm_sq_eq`,
  `sum_unifExpect_wor_partial_sum_norm_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_02953

/-! ### Differentiability and Root-Existence Properties of Lipschitz Monotone Operators -/

section LipOperatorNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tendsto_slope_fderiv {ν : E → E} {z : E} (hd : DifferentiableAt ℝ ν z) (v : E) :
    Tendsto (slope (fun t : ℝ ↦ ν (z + t • v)) 0) (𝓝[>] 0) (𝓝 (fderiv ℝ ν z v)) := by
  have hpath : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hcomp : HasDerivAt (fun t : ℝ ↦ ν (z + t • v)) (fderiv ℝ ν z v) 0 := by
    have hd0 : HasFDerivAt ν (fderiv ℝ ν z) (z + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    simpa [Function.comp_def] using hd0.comp_hasDerivAt (0 : ℝ) hpath
  exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hcomp.hasDerivWithinAt

/-- By Rademacher's theorem, every Lipschitz operator on a finite-dimensional real normed space is
Fréchet differentiable almost everywhere with respect to any additive Haar measure. -/
theorem lipschitz_ae_differentiableAt [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {l : ℝ≥0} {ν : E → E} (hl : LipschitzWith l ν) :
    ∀ᵐ z ∂m, DifferentiableAt ℝ ν z :=
  hl.ae_differentiableAt

/-- At any point of differentiability, the Fréchet derivative of an `l`-Lipschitz operator has
operator norm at most `l`. -/
theorem opNorm_fderiv_le_of_lipschitz {l : ℝ≥0} {ν : E → E} {z : E}
    (hl : LipschitzWith l ν) (hd : DifferentiableAt ℝ ν z) :
    ‖fderiv ℝ ν z‖ ≤ l := by
  refine ContinuousLinearMap.opNorm_le_bound _ l.coe_nonneg fun v ↦ ?_
  refine le_of_tendsto (tendsto_slope_fderiv hd v).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [slope_def_module, sub_zero, zero_smul, add_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  have hlip := (lipschitzWith_iff_norm_sub_le.1 hl) (z + t • v) z
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
  calc t⁻¹ * ‖ν (z + t • v) - ν z‖
      ≤ t⁻¹ * ((l : ℝ) * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 ht.le)
    _ = (l : ℝ) * ‖v‖ := by
        rw [← mul_assoc, mul_comm t⁻¹ (l : ℝ), mul_assoc, inv_mul_cancel_left₀ ht.ne']

end LipOperatorNormed

section LipOperatorInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a nontrivial real inner product space, the strong monotonicity modulus `μ` of an
`l`-Lipschitz operator cannot exceed `l`. -/
theorem le_of_isStronglyMonotone_lipschitz [Nontrivial E] {μ : ℝ} {l : ℝ≥0} {ν : E → E}
    (hμ : IsStronglyMonotone μ ν) (hl : LipschitzWith l ν) : μ ≤ l := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v - 0‖ := norm_pos_iff.2 (by simpa using hv)
  exact le_of_mul_le_mul_right
    ((hμ.mul_norm_le v 0).trans ((lipschitzWith_iff_norm_sub_le.1 hl) v 0)) hvpos

/-- Every `l`-Lipschitz, `μ`-strongly monotone operator on a Hilbert space admits a unique root
`ν z* = 0`, constructed via Banach's fixed-point theorem on `z ↦ z - (μ / l ^ 2) • ν z`. -/
theorem existsUnique_root_of_lipschitz_stronglyMonotone [CompleteSpace E]
    {l : ℝ≥0} {μ : ℝ} {ν : E → E} (hl : LipschitzWith l ν) (hμ : IsStronglyMonotone μ ν) :
    ∃! zStar : E, ν zStar = 0 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨0, Subsingleton.elim _ _, fun z _ ↦ Subsingleton.elim z 0⟩
  · have hμl : μ ≤ l := le_of_isStronglyMonotone_lipschitz hμ hl
    have hlpos : (0 : ℝ) < l := hμ.pos.trans_le hμl
    set c : ℝ := μ / (l : ℝ) ^ 2
    have hcpos : 0 < c := div_pos hμ.pos (sq_pos_of_pos hlpos)
    have hq_nonneg : 0 ≤ 1 - μ ^ 2 / (l : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hlpos)]
      nlinarith [hμ.pos]
    have hq_lt : 1 - μ ^ 2 / (l : ℝ) ^ 2 < 1 := by
      linarith [div_pos (sq_pos_of_pos hμ.pos) (sq_pos_of_pos hlpos)]
    set q : ℝ := Real.sqrt (1 - μ ^ 2 / (l : ℝ) ^ 2)
    have hq_lt_one : q < 1 := by simpa using Real.sqrt_lt_sqrt hq_nonneg hq_lt
    let K : ℝ≥0 := ⟨q, Real.sqrt_nonneg _⟩
    have hK : K < 1 := by exact_mod_cast hq_lt_one
    let ζ : E → E := fun z ↦ z - c • ν z
    have hlip : LipschitzWith K ζ := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro z₁ z₂
      have hdiff : ζ z₁ - ζ z₂ = (z₁ - z₂) - c • (ν z₁ - ν z₂) := by simp only [ζ]; module
      have hsq : ‖ζ z₁ - ζ z₂‖ ^ 2 ≤ (q * ‖z₁ - z₂‖) ^ 2 := by
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hcpos.le,
          real_inner_smul_right, real_inner_comm (ν z₁ - ν z₂) (z₁ - z₂),
          mul_pow, mul_pow, Real.sq_sqrt hq_nonneg]
        have hmon := hμ.bound z₁ z₂
        have hnsq : ‖ν z₁ - ν z₂‖ ^ 2 ≤ ((l : ℝ) * ‖z₁ - z₂‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((lipschitzWith_iff_norm_sub_le.1 hl) z₁ z₂) 2
        have hc_id : 1 - 2 * c * μ + c ^ 2 * (l : ℝ) ^ 2 = 1 - μ ^ 2 / (l : ℝ) ^ 2 := by
          simp only [c]; field_simp [hlpos.ne']; ring
        nlinarith [sq_nonneg c]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq
    have hcon : ContractingWith K ζ := ⟨hK, hlip⟩
    have hfix : ∀ z : E, ζ z = z ↔ ν z = 0 := fun z ↦ by
      simp only [ζ, sub_eq_self, smul_eq_zero, hcpos.ne', false_or]
    exact ⟨hcon.fixedPoint _, (hfix _).1 hcon.fixedPoint_isFixedPt,
      fun z hz ↦ hcon.fixedPoint_unique ((hfix z).2 hz)⟩

/-- At any point of differentiability, the directional quadratic form of the Fréchet derivative of
a `μ`-strongly monotone operator satisfies `μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ ν z v⟫`. -/
theorem inner_fderiv_ge_of_stronglyMonotone {μ : ℝ} {ν : E → E} {z : E}
    (hμ : IsStronglyMonotone μ ν) (hd : DifferentiableAt ℝ ν z) (v : E) :
    μ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ ν z v⟫ := by
  have hinner : Tendsto (fun t : ℝ ↦ ⟪v, slope (fun t : ℝ ↦ ν (z + t • v)) 0 t⟫)
      (𝓝[>] 0) (𝓝 ⟪v, fderiv ℝ ν z v⟫) :=
    (innerSL ℝ v).continuous.continuousAt.tendsto.comp (tendsto_slope_fderiv hd v)
  refine ge_of_tendsto hinner ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [slope_def_module, sub_zero, zero_smul, add_zero, real_inner_smul_right]
  have hmon := hμ.bound (z + t • v) z
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right,
    real_inner_comm v (ν (z + t • v) - ν z)] at hmon
  have hmul : (t ^ 2)⁻¹ * (μ * (t * ‖v‖) ^ 2) ≤ (t ^ 2)⁻¹ * (t * ⟪v, ν (z + t • v) - ν z⟫) :=
    mul_le_mul_of_nonneg_left hmon (by positivity)
  have hlhs : (t ^ 2)⁻¹ * (μ * (t * ‖v‖) ^ 2) = μ * ‖v‖ ^ 2 := by field_simp [ht.ne']
  have hrhs : (t ^ 2)⁻¹ * (t * ⟪v, ν (z + t • v) - ν z⟫) = t⁻¹ * ⟪v, ν (z + t • v) - ν z⟫ := by
    field_simp [ht.ne']
  linarith

end LipOperatorInner

/-! ### Linearization Engine and Operator-Norm Bounds -/

section LinearizationEngine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank-one exact linearization for any `l`-Lipschitz operator on a real inner product space:
there exists a bounded linear operator `J` with `‖J‖ ≤ l` and `ω z₁ - ω z₂ = J (z₁ - z₂)`. -/
theorem exists_linearization_of_lipschitz {l : ℝ≥0} {ω : E → E}
    (hω : LipschitzWith l ω) (z₁ z₂ : E) :
    ∃ J : E →L[ℝ] E, ‖J‖ ≤ l ∧ ω z₁ - ω z₂ = J (z₁ - z₂) := by
  by_cases hEq : z₁ = z₂
  · subst hEq; exact ⟨0, by simp, by simp⟩
  · set d : E := z₁ - z₂
    set w : E := ω z₁ - ω z₂
    have hdpos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hEq)
    have hdsq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hdpos
    let J : E →L[ℝ] E := (‖d‖ ^ 2)⁻¹ • (innerSL ℝ d).smulRight w
    refine ⟨J, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound J l.coe_nonneg fun v ↦ ?_
      simp only [J, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hdsq.le), Real.norm_eq_abs]
      have hcs : |⟪d, v⟫| ≤ ‖d‖ * ‖v‖ := abs_real_inner_le_norm d v
      have hlip : ‖w‖ ≤ (l : ℝ) * ‖d‖ := (lipschitzWith_iff_norm_sub_le.1 hω) z₁ z₂
      calc (‖d‖ ^ 2)⁻¹ * (|⟪d, v⟫| * ‖w‖)
          ≤ (‖d‖ ^ 2)⁻¹ * ((‖d‖ * ‖v‖) * ((l : ℝ) * ‖d‖)) := by gcongr
        _ = (l : ℝ) * ‖v‖ := by field_simp [hdpos.ne']
    · simp only [J, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, smul_smul, inv_mul_cancel₀ hdsq.ne', one_smul]

/-- Operator-norm bound for `I - c • M`: if `‖M‖ ≤ l`, `⟪v, M v⟫ ≥ μ ‖v‖ ^ 2`, `0 ≤ c`, and
`0 ≤ 1 - 2 * c * μ + c ^ 2 * l ^ 2`, then `‖I - c • M‖ ≤ √(1 - 2 * c * μ + c ^ 2 * l ^ 2)`. -/
theorem opNorm_id_sub_smul_le {M : E →L[ℝ] E} {l μ c : ℝ}
    (hM : ‖M‖ ≤ l) (hmono : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫)
    (hc : 0 ≤ c) (hdisc : 0 ≤ 1 - 2 * c * μ + c ^ 2 * l ^ 2) :
    ‖ContinuousLinearMap.id ℝ E - c • M‖ ≤ Real.sqrt (1 - 2 * c * μ + c ^ 2 * l ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hMv : ‖M v‖ ≤ l * ‖v‖ :=
    (M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v))
  have hMv_sq : ‖M v‖ ^ 2 ≤ (l * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMv 2
  have hsq : ‖(ContinuousLinearMap.id ℝ E - c • M) v‖ ^ 2 ≤
      (Real.sqrt (1 - 2 * c * μ + c ^ 2 * l ^ 2) * ‖v‖) ^ 2 := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc, real_inner_smul_right,
      mul_pow, mul_pow, Real.sq_sqrt hdisc]
    nlinarith [hmono v, sq_nonneg c]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq

/-- Lower quadratic bound for `I + c • M`: if `⟪v, M v⟫ ≥ μ ‖v‖ ^ 2` and `0 ≤ c`, then
`(1 + 2 * c * μ) * ‖v‖ ^ 2 ≤ ‖(I + c • M) v‖ ^ 2` for every `v`. -/
theorem norm_sq_id_add_smul_ge {M : E →L[ℝ] E} {μ c : ℝ}
    (hmono : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫) (hc : 0 ≤ c) (v : E) :
    (1 + 2 * c * μ) * ‖v‖ ^ 2 ≤ ‖(ContinuousLinearMap.id ℝ E + c • M) v‖ ^ 2 := by
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply]
  rw [norm_add_sq_real, real_inner_smul_right]
  nlinarith [hmono v, sq_nonneg ‖c • M v‖]

private theorem norm_avg_clm_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {M : Fin n → E →L[ℝ] E}
    (hM : ∀ i, ‖M i‖ ≤ l) : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i‖ ≤ l := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
  have hsum : ‖∑ i : Fin n, M i‖ ≤ ∑ _i : Fin n, (l : ℝ) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hM i)
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, M i‖
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (l : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
    _ = (l : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

private theorem opNorm_fderiv_le_everywhere {l : ℝ≥0} {f : E → E} (hf : LipschitzWith l f)
    (x : E) : ‖fderiv ℝ f x‖ ≤ l := by
  by_cases hd : DifferentiableAt ℝ f x
  · exact opNorm_fderiv_le_of_lipschitz hf hd
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; exact l.coe_nonneg

private theorem hasFDerivAt_avgOperator_of_forall {n : ℕ} {ω : Fin n → E → E} {x : E}
    (hd : ∀ i : Fin n, DifferentiableAt ℝ (ω i) x) :
    HasFDerivAt (avgOperator ω) ((n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (ω i) x) x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, ω i z) (∑ i : Fin n, fderiv ℝ (ω i) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hd i).hasFDerivAt
  simpa only [avgOperator_def, Pi.smul_def] using hsum.const_smul (n : ℝ)⁻¹

private theorem exists_shifted_linearization_of_ae_diff [FiniteDimensional ℝ E]
    {n : ℕ} {l : ℝ≥0} {μ : ℝ} {ω : Fin n → E → E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (z₁ z₂ h : E)
    (hdiff : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ∀ i : Fin n, DifferentiableAt ℝ (ω i) ((z₂ + h) + t • (z₁ - z₂))) :
    ∃ M : Fin n → E →L[ℝ] E,
      (∀ i, ‖M i‖ ≤ l) ∧
      (∀ i, ω i (z₁ + h) - ω i (z₂ + h) = M i (z₁ - z₂)) ∧
      (∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, ((n : ℝ)⁻¹ • ∑ i : Fin n, M i) v⟫) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let d : E := z₁ - z₂
  let p : ℝ → E := fun t ↦ (z₂ + h) + t • d
  have hp_cont : Continuous p := by fun_prop
  have hp0 : p 0 = z₂ + h := by simp [p]
  have hp1 : p 1 = z₁ + h := by simp only [p, d, one_smul]; abel
  have hint : ∀ i : Fin n, IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (ω i) (p t)) volume 0 1 := by
    intro i
    have hasm : AEStronglyMeasurable (fun t : ℝ ↦ fderiv ℝ (ω i) (p t))
        (volume.restrict (uIoc (0 : ℝ) 1)) :=
      ((measurable_fderiv ℝ (ω i)).comp hp_cont.measurable).stronglyMeasurable.aestronglyMeasurable
    exact (intervalIntegrable_const (c := (l : ℝ))).mono_fun' hasm
      (Eventually.of_forall fun t ↦ opNorm_fderiv_le_everywhere (hω i) (p t))
  let M : Fin n → E →L[ℝ] E := fun i ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ (ω i) (p t)
  refine ⟨M, fun i ↦ ?_, fun i ↦ ?_, fun v ↦ ?_⟩
  · simpa [M] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (l : ℝ)) (fun t _ ↦ opNorm_fderiv_le_everywhere (hω i) (p t))
  · have hev : M i d = ∫ t in (0 : ℝ)..1, fderiv ℝ (ω i) (p t) d :=
      ContinuousLinearMap.intervalIntegral_apply (hint i) d
    have hp_lip : LipschitzWith ‖d‖₊ p := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro s t
      have : p s - p t = (s - t) • d := by simp only [p]; module
      rw [this, norm_smul, Real.norm_eq_abs, mul_comm]; rfl
    have hγ_ac : AbsolutelyContinuousOnInterval (fun t ↦ ω i (p t)) 0 1 :=
      ((hω i).comp hp_lip).lipschitzOnWith.absolutelyContinuousOnInterval
    have hγ_deriv : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (fun s ↦ ω i (p s)) (fderiv ℝ (ω i) (p t) d) t := by
      rw [ae_restrict_iff' measurableSet_Icc] at hdiff
      filter_upwards [hdiff] with t ht hmem
      have ht_icc : t ∈ Icc (0 : ℝ) 1 :=
        Set.Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ hmem)
      have hpd : HasDerivAt p d t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add (z₂ + h)
      exact ((ht ht_icc i).hasFDerivAt).comp_hasDerivAt t hpd
    have hftc := hγ_ac.integral_eq_sub_of_ae_hasDerivAt hγ_deriv
    rw [hp1, hp0] at hftc
    rw [hev, hftc]
  · let ev : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E v)
    let g : ℝ → E →L[ℝ] E := fun t ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (ω i) (p t)
    have hsum_int : IntervalIntegrable g volume 0 1 := by
      have hs := (IntervalIntegrable.sum Finset.univ fun i _ ↦ hint i).smul (n : ℝ)⁻¹
      convert hs using 1
      ext t
      simp [g]
    have havg_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, M i = ∫ t in (0 : ℝ)..1, g t := by
      rw [intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
    have hquad_eq : ⟪v, ((n : ℝ)⁻¹ • ∑ i : Fin n, M i) v⟫ = ∫ t in (0 : ℝ)..1, ev (g t) := by
      rw [havg_eq]
      exact (ev.intervalIntegral_comp_comm hsum_int).symm
    have hquad_int : IntervalIntegrable (fun t : ℝ ↦ ev (g t)) volume 0 1 :=
      ⟨ev.integrable_comp hsum_int.1, ev.integrable_comp hsum_int.2⟩
    have hae_le : (fun _ : ℝ ↦ μ * ‖v‖ ^ 2) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun t ↦ ev (g t) := by
      filter_upwards [hdiff] with t ht
      have hfd := hasFDerivAt_avgOperator_of_forall ht
      have hge := inner_fderiv_ge_of_stronglyMonotone hμ hfd.differentiableAt v
      rw [hfd.fderiv] at hge
      exact hge
    have hmono := intervalIntegral.integral_mono_ae_restrict zero_le_one
      intervalIntegrable_const hquad_int hae_le
    rw [← hquad_eq] at hmono
    simpa using hmono

/-- Simultaneous exact linearization of `l`-Lipschitz component operators `ω : Fin n → E → E`
with `μ`-strongly monotone finite-sum average `avgOperator ω` on a finite-dimensional real inner
product space. Constructed via Rademacher differentiability along Haar-almost-every shifted line
segment and compactness in the closed operator ball of radius `l`. -/
theorem exists_simultaneous_linearization [FiniteDimensional ℝ E] {n : ℕ} (hn : 0 < n)
    {l : ℝ≥0} {μ : ℝ} {ω : Fin n → E → E} (hω : ∀ i, LipschitzWith l (ω i))
    (hμ : IsStronglyMonotone μ (avgOperator ω)) (z₁ z₂ : E) :
    ∃ M : Fin n → E →L[ℝ] E,
      (∀ i, ‖M i‖ ≤ l) ∧
      (∀ i, ω i z₁ - ω i z₂ = M i (z₁ - z₂)) ∧
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i‖ ≤ l ∧
      (∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, ((n : ℝ)⁻¹ • ∑ i : Fin n, M i) v⟫) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ ↦ Subsingleton.elim _ _, by simp, fun v ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  · by_cases hEq : z₁ = z₂
    · subst hEq
      have hμl : μ ≤ l := le_of_isStronglyMonotone_lipschitz hμ (lipschitzWith_avgOperator hn hω)
      let M : Fin n → E →L[ℝ] E := fun _ ↦ μ • ContinuousLinearMap.id ℝ E
      have hM_norm : ∀ i : Fin n, ‖M i‖ ≤ l := fun i ↦ by
        simp only [M, norm_smul, Real.norm_of_nonneg hμ.pos.le]
        exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hμ.pos.le).trans
          (by simpa using hμl)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have hM_avg : (n : ℝ)⁻¹ • ∑ i : Fin n, M i = μ • ContinuousLinearMap.id ℝ E := by
        simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      refine ⟨M, hM_norm, fun i ↦ by simp, norm_avg_clm_le hn hM_norm, fun v ↦ ?_⟩
      rw [hM_avg, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    · let _ : MeasurableSpace E := borel E
      have _ : BorelSpace E := ⟨rfl⟩
      let m : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
      let μI : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
      let Sgood : Set E := ⋂ i : Fin n, {x : E | DifferentiableAt ℝ (ω i) x}
      have hSgood_meas : MeasurableSet Sgood :=
        MeasurableSet.iInter fun i ↦ measurableSet_of_differentiableAt ℝ (ω i)
      have hSgood_ae : ∀ᵐ x ∂m, x ∈ Sgood := by
        filter_upwards [ae_all_iff.2 fun i ↦ (hω i).ae_differentiableAt (μ := m)] with x hx
        exact Set.mem_iInter.2 hx
      let φ : E × ℝ → E := fun q ↦ (z₂ + q.1) + q.2 • (z₁ - z₂)
      have hprod_meas : MeasurableSet {q : E × ℝ | φ q ∈ Sgood} :=
        hSgood_meas.preimage (by fun_prop)
      have hae_t_h : ∀ᵐ t ∂μI, ∀ᵐ h ∂m, φ (h, t) ∈ Sgood := by
        refine Eventually.of_forall fun t ↦ ?_
        have hshift : {h : E | φ (h, t) ∉ Sgood} =
            (fun h : E ↦ h + (z₂ + t • (z₁ - z₂))) ⁻¹' Sgoodᶜ := by
          ext h
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, φ]
          rw [show (z₂ + h) + t • (z₁ - z₂) = h + (z₂ + t • (z₁ - z₂)) by abel]
        rw [ae_iff, hshift, measure_preimage_add_right]
        exact ae_iff.1 hSgood_ae
      have hae_h_t : ∀ᵐ h ∂m, ∀ᵐ t ∂μI,
          ∀ i : Fin n, DifferentiableAt ℝ (ω i) ((z₂ + h) + t • (z₁ - z₂)) := by
        filter_upwards [(Measure.ae_ae_comm (μ := m) (ν := μI) hprod_meas).2 hae_t_h] with h hh
        filter_upwards [hh] with t ht
        exact Set.mem_iInter.1 ht
      have hdense : Dense {h : E | ∀ᵐ t ∂μI,
          ∀ i : Fin n, DifferentiableAt ℝ (ω i) ((z₂ + h) + t • (z₁ - z₂))} :=
        Measure.dense_of_ae hae_h_t
      have hex_seq : ∀ k : ℕ, ∃ h : E, ‖h‖ < 1 / ((k : ℝ) + 1) ∧
          ∃ M : Fin n → E →L[ℝ] E,
            (∀ i, ‖M i‖ ≤ l) ∧
            (∀ i, ω i (z₁ + h) - ω i (z₂ + h) = M i (z₁ - z₂)) ∧
            (∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, ((n : ℝ)⁻¹ • ∑ i : Fin n, M i) v⟫) := by
        intro k
        obtain ⟨h, hh_ball, hh_diff⟩ :=
          Metric.dense_iff.1 hdense 0 (1 / ((k : ℝ) + 1)) (by positivity)
        have hnorm : ‖h‖ < 1 / ((k : ℝ) + 1) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hh_ball
        obtain ⟨M, hMn, hMeq, hMmon⟩ :=
          exists_shifted_linearization_of_ae_diff hω hμ z₁ z₂ h hh_diff
        exact ⟨h, hnorm, M, hMn, hMeq, hMmon⟩
      choose hSeq hhNorm MSeq hMNorm hMEq hMMon using hex_seq
      have hM_mem : ∀ k : ℕ,
          MSeq k ∈ Metric.closedBall (0 : Fin n → E →L[ℝ] E) (l : ℝ) := fun k ↦ by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg l.coe_nonneg]
        exact hMNorm k
      obtain ⟨M, hM_ball, φsub, hφ_mono, hM_tend⟩ :=
        (isCompact_closedBall (0 : Fin n → E →L[ℝ] E) (l : ℝ)).tendsto_subseq hM_mem
      have hM_bound : ∀ i : Fin n, ‖M i‖ ≤ l := fun i ↦
        (norm_le_pi_norm M i).trans (mem_closedBall_zero_iff.1 hM_ball)
      have hh_tend0 : Tendsto (fun j ↦ hSeq (φsub j)) atTop (𝓝 (0 : E)) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (hhNorm (φsub j)).le)
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop))
      refine ⟨M, hM_bound, fun i ↦ ?_, norm_avg_clm_le hn hM_bound, fun v ↦ ?_⟩
      · have h1 : Tendsto (fun j ↦ z₁ + hSeq (φsub j)) atTop (𝓝 z₁) := by
          simpa using (tendsto_const_nhds (x := z₁)).add hh_tend0
        have h2 : Tendsto (fun j ↦ z₂ + hSeq (φsub j)) atTop (𝓝 z₂) := by
          simpa using (tendsto_const_nhds (x := z₂)).add hh_tend0
        have hlhs : Tendsto (fun j ↦ ω i (z₁ + hSeq (φsub j)) - ω i (z₂ + hSeq (φsub j)))
            atTop (𝓝 (ω i z₁ - ω i z₂)) :=
          ((hω i).continuous.continuousAt.tendsto.comp h1).sub
            ((hω i).continuous.continuousAt.tendsto.comp h2)
        have hrhs : Tendsto (fun j ↦ MSeq (φsub j) i (z₁ - z₂)) atTop (𝓝 (M i (z₁ - z₂))) :=
          (ContinuousLinearMap.apply ℝ E (z₁ - z₂)).continuous.continuousAt.tendsto.comp
            ((continuous_apply i).continuousAt.tendsto.comp hM_tend)
        rw [show (fun j ↦ ω i (z₁ + hSeq (φsub j)) - ω i (z₂ + hSeq (φsub j))) =
            fun j ↦ MSeq (φsub j) i (z₁ - z₂) from funext fun j ↦ hMEq (φsub j) i] at hlhs
        exact tendsto_nhds_unique hlhs hrhs
      · have hcont : Continuous (fun A : Fin n → E →L[ℝ] E ↦
            ⟪v, ((n : ℝ)⁻¹ • ∑ i : Fin n, A i) v⟫) := by fun_prop
        exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hM_tend)
          (Eventually.of_forall fun j ↦ hMMon (φsub j) v)

end LinearizationEngine

/-! ### Equivalence of Smooth SC–SC Minimax Optimization and Root Finding -/

section SCSCMinimaxEquivalence

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private theorem hasFDerivAt_fst_of_hasLipschitzGrad {l : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hsmooth : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (x : E₁) (y : E₂) :
    HasFDerivAt (fun x' : E₁ ↦ F (WithLp.toLp 2 (x', y)))
      (innerSL ℝ (gx (WithLp.toLp 2 (x, y)))) x := by
  let inlL : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E₁ E₂)
  have hpath : HasFDerivAt (fun x' : E₁ ↦ WithLp.toLp 2 (x', y)) inlL x := by
    have hfun : (fun x' : E₁ ↦ WithLp.toLp 2 (x', y)) =
        fun x' : E₁ ↦ WithLp.toLp 2 ((0 : E₁), y) + inlL x' := by
      funext x'; apply (WithLp.equiv 2 (E₁ × E₂)).injective; ext <;> simp [inlL]
    rw [hfun]
    exact inlL.hasFDerivAt.const_add (WithLp.toLp 2 ((0 : E₁), y))
  refine ((hsmooth.hasFDerivAt (WithLp.toLp 2 (x, y))).comp x hpath).congr_fderiv ?_
  ext u; simp [inlL, WithLp.prod_inner_apply]

private theorem hasFDerivAt_snd_of_hasLipschitzGrad {l : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hsmooth : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (x : E₁) (y : E₂) :
    HasFDerivAt (fun y' : E₂ ↦ F (WithLp.toLp 2 (x, y')))
      (innerSL ℝ (gy (WithLp.toLp 2 (x, y)))) y := by
  let inrL : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E₁ E₂)
  have hpath : HasFDerivAt (fun y' : E₂ ↦ WithLp.toLp 2 (x, y')) inrL y := by
    have hfun : (fun y' : E₂ ↦ WithLp.toLp 2 (x, y')) =
        fun y' : E₂ ↦ WithLp.toLp 2 (x, (0 : E₂)) + inrL y' := by
      funext y'; apply (WithLp.equiv 2 (E₁ × E₂)).injective; ext <;> simp [inrL]
    rw [hfun]
    exact inrL.hasFDerivAt.const_add (WithLp.toLp 2 (x, (0 : E₂)))
  refine ((hsmooth.hasFDerivAt (WithLp.toLp 2 (x, y))).comp y hpath).congr_fderiv ?_
  ext v; simp [inrL, WithLp.prod_inner_apply]

/-- For a smooth `μ`-strongly convex–strongly concave objective `F` with partial gradients
`(gx, gy)`, the gradient operator `gradOperator gx gy` is `μ`-strongly monotone. -/
theorem isStronglyMonotone_gradOperator_of_isSCSC {l μ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hsmooth : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (hscsc : IsSCSC μ F) :
    IsStronglyMonotone μ (gradOperator gx gy) := by
  refine ⟨hscsc.1, fun z₁ z₂ ↦ ?_⟩
  let x₁ := (WithLp.ofLp z₁).1; let y₁ := (WithLp.ofLp z₁).2
  let x₂ := (WithLp.ofLp z₂).1; let y₂ := (WithLp.ofLp z₂).2
  have h1 := (hscsc.2.1 y₁).add_inner_add_half_le_of_hasFDerivAt
    (g := fun x' ↦ gx (WithLp.toLp 2 (x', y₁)))
    (hasFDerivAt_fst_of_hasLipschitzGrad hsmooth x₁ y₁) x₂
  have h2 := (hscsc.2.1 y₂).add_inner_add_half_le_of_hasFDerivAt
    (g := fun x' ↦ gx (WithLp.toLp 2 (x', y₂)))
    (hasFDerivAt_fst_of_hasLipschitzGrad hsmooth x₂ y₂) x₁
  have h3 := Optimization.le_add_inner_sub_half_of_strongConcaveOn
    (hscsc.2.2 x₂) (mem_univ y₂) (mem_univ y₁)
    (hasFDerivAt_snd_of_hasLipschitzGrad hsmooth x₂ y₂)
  have h4 := Optimization.le_add_inner_sub_half_of_strongConcaveOn
    (hscsc.2.2 x₁) (mem_univ y₁) (mem_univ y₂)
    (hasFDerivAt_snd_of_hasLipschitzGrad hsmooth x₁ y₁)
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, norm_neg] at h1
  rw [show y₂ - y₁ = -(y₁ - y₂) by abel, inner_neg_right, norm_neg] at h4
  have hinner : ⟪gradOperator gx gy z₁ - gradOperator gx gy z₂, z₁ - z₂⟫ =
      (⟪gx z₁, x₁ - x₂⟫ - ⟪gx z₂, x₁ - x₂⟫) +
        (⟪gy z₂, y₁ - y₂⟫ - ⟪gy z₁, y₁ - y₂⟫) := by
    simp only [gradOperator_apply, inner_sub_left, WithLp.prod_inner_apply, WithLp.ofLp_sub,
      Prod.fst_sub, Prod.snd_sub, inner_neg_left]
    ring
  have hnorm : ‖z₁ - z₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [hinner, hnorm]
  linarith

/-- Equivalence of smooth SC–SC minimax optimization and strongly monotone root finding on
complete real inner product spaces: `ν = gradOperator gx gy` is `l`-Lipschitz, `μ`-strongly
monotone, admits a unique root `z*`, and `ν z = 0 ↔ IsMinimaxPoint F z` for every `z`. -/
theorem scsc_minimax_root_equivalence [CompleteSpace E₁] [CompleteSpace E₂]
    {l : ℝ≥0} {μ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hsmooth : TauCeti.HasLipschitzGrad (l : ℝ) F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (hscsc : IsSCSC μ F) :
    LipschitzWith l (gradOperator gx gy) ∧
      IsStronglyMonotone μ (gradOperator gx gy) ∧
      (∃! zStar : WithLp 2 (E₁ × E₂), gradOperator gx gy zStar = 0) ∧
      (∀ z : WithLp 2 (E₁ × E₂), gradOperator gx gy z = 0 ↔ IsMinimaxPoint F z) ∧
      (∃! zStar : WithLp 2 (E₁ × E₂), IsMinimaxPoint F zStar) := by
  have hlip : LipschitzWith l (gradOperator gx gy) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro z₁ z₂; rw [norm_gradOperator_sub_eq]; exact hsmooth.lipschitz z₁ z₂
  have hmono : IsStronglyMonotone μ (gradOperator gx gy) :=
    isStronglyMonotone_gradOperator_of_isSCSC hsmooth hscsc
  have hroot : ∃! zStar : WithLp 2 (E₁ × E₂), gradOperator gx gy zStar = 0 :=
    existsUnique_root_of_lipschitz_stronglyMonotone hlip hmono
  have hroot_parts : ∀ z : WithLp 2 (E₁ × E₂),
      gradOperator gx gy z = 0 → gx z = 0 ∧ gy z = 0 := fun z hz ↦ by
    have h1 := congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp w).1) hz
    have h2 := congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp w).2) hz
    simp only [gradOperator_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Prod.fst_zero,
      Prod.snd_zero, neg_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hroot_imp_minimax : ∀ z : WithLp 2 (E₁ × E₂),
      gradOperator gx gy z = 0 → IsMinimaxPoint F z := by
    intro z hz
    obtain ⟨hgx, hgy⟩ := hroot_parts z hz
    let x := (WithLp.ofLp z).1; let y := (WithLp.ofLp z).2
    have hymax : y ∈ argmaxSet F x := by
      rw [mem_argmaxSet_iff]
      intro y'
      have hle := Optimization.le_add_inner_sub_half_of_strongConcaveOn
        (hscsc.2.2 x) (mem_univ y) (mem_univ y')
        (hasFDerivAt_snd_of_hasLipschitzGrad hsmooth x y)
      change F (WithLp.toLp 2 (x, y')) ≤ F z + ⟪gy z, y' - y⟫ - μ / 2 * ‖y' - y‖ ^ 2 at hle
      rw [hgy, inner_zero_left, add_zero] at hle
      nlinarith [hscsc.1, sq_nonneg ‖y' - y‖]
    have hxmin : x ∈ argminBestResponse F := by
      rw [mem_argminBestResponse_iff]
      intro x'
      rw [bestResponse_eq_of_mem_argmaxSet hymax]
      have hcx := (hscsc.2.1 y).add_inner_add_half_le_of_hasFDerivAt
        (g := fun x'' ↦ gx (WithLp.toLp 2 (x'', y)))
        (hasFDerivAt_fst_of_hasLipschitzGrad hsmooth x y) x'
      change F z + ⟪gx z, x' - x⟫ + μ / 2 * ‖x' - x‖ ^ 2 ≤ F (WithLp.toLp 2 (x', y)) at hcx
      rw [hgx, inner_zero_left, add_zero] at hcx
      have hcont_y : ContinuousOn (fun y' : E₂ ↦ F (WithLp.toLp 2 (x', y'))) univ :=
        (hsmooth.continuous.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
            (continuous_const.prodMk continuous_id))).continuousOn
      have hbdd : BddAbove ((fun y' : E₂ ↦ F (WithLp.toLp 2 (x', y'))) '' univ) :=
        Optimization.bddAbove_image_of_strongConcaveOn hcont_y (hscsc.2.2 x') hscsc.1
      have hle_sup : F (WithLp.toLp 2 (x', y)) ≤ bestResponse F x' :=
        le_csSup hbdd ⟨y, mem_univ y, rfl⟩
      nlinarith [hscsc.1, sq_nonneg ‖x' - x‖]
    exact ⟨hxmin, hymax⟩
  have hiff : ∀ z : WithLp 2 (E₁ × E₂), gradOperator gx gy z = 0 ↔ IsMinimaxPoint F z := by
    intro z
    refine ⟨hroot_imp_minimax z, fun hmin ↦ ?_⟩
    obtain ⟨zStar, hzStar, _⟩ := hroot
    obtain ⟨hgxStar, hgyStar⟩ := hroot_parts zStar hzStar
    have hminStar : IsMinimaxPoint F zStar := hroot_imp_minimax zStar hzStar
    let x := (WithLp.ofLp z).1; let y := (WithLp.ofLp z).2
    let xStar := (WithLp.ofLp zStar).1; let yStar := (WithLp.ofLp zStar).2
    have h1 : bestResponse F x ≤ bestResponse F xStar :=
      (mem_argminBestResponse_iff.1 hmin.1) xStar
    have h2 : bestResponse F xStar = F zStar := bestResponse_eq_of_mem_argmaxSet hminStar.2
    have h3 : bestResponse F x = F z := bestResponse_eq_of_mem_argmaxSet hmin.2
    have h4 : F (WithLp.toLp 2 (x, yStar)) ≤ F z := (mem_argmaxSet_iff.1 hmin.2) yStar
    have hcx := (hscsc.2.1 yStar).add_inner_add_half_le_of_hasFDerivAt
      (g := fun x' ↦ gx (WithLp.toLp 2 (x', yStar)))
      (hasFDerivAt_fst_of_hasLipschitzGrad hsmooth xStar yStar) x
    change F zStar + ⟪gx zStar, x - xStar⟫ + μ / 2 * ‖x - xStar‖ ^ 2 ≤
      F (WithLp.toLp 2 (x, yStar)) at hcx
    rw [hgxStar, inner_zero_left, add_zero] at hcx
    have hx_eq : x = xStar := sub_eq_zero.1 <| norm_eq_zero.1 <| by
      have : ‖x - xStar‖ ^ 2 ≤ 0 := by nlinarith [hscsc.1]
      nlinarith [norm_nonneg (x - xStar)]
    have hcc := Optimization.le_add_inner_sub_half_of_strongConcaveOn
      (hscsc.2.2 xStar) (mem_univ yStar) (mem_univ y)
      (hasFDerivAt_snd_of_hasLipschitzGrad hsmooth xStar yStar)
    change F (WithLp.toLp 2 (xStar, y)) ≤ F zStar + ⟪gy zStar, y - yStar⟫ -
      μ / 2 * ‖y - yStar‖ ^ 2 at hcc
    rw [hgyStar, inner_zero_left, add_zero] at hcc
    have hy_ge : F zStar ≤ F (WithLp.toLp 2 (xStar, y)) := by
      have hmax := (mem_argmaxSet_iff.1 hmin.2) yStar
      change F (WithLp.toLp 2 (x, yStar)) ≤ F (WithLp.toLp 2 (x, y)) at hmax
      rwa [hx_eq] at hmax
    have hy_eq : y = yStar := sub_eq_zero.1 <| norm_eq_zero.1 <| by
      have : ‖y - yStar‖ ^ 2 ≤ 0 := by nlinarith [hscsc.1]
      nlinarith [norm_nonneg (y - yStar)]
    have hz_eq : z = zStar :=
      (WithLp.equiv 2 (E₁ × E₂)).injective (Prod.ext hx_eq hy_eq)
    rwa [hz_eq]
  obtain ⟨zStar, hzStar, huniq⟩ := hroot
  exact ⟨hlip, hmono, ⟨zStar, hzStar, huniq⟩, hiff,
    ⟨zStar, (hiff zStar).1 hzStar, fun z hz ↦ huniq z ((hiff z).2 hz)⟩⟩

end SCSCMinimaxEquivalence

/-! ### Without-Replacement Sample Mean Expectations and Variances -/

section WorSampleMeanNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For a uniformly sampled permutation `τ` of `Fin n` (`0 < n`), the expected value of `v (τ j)`
equals the population mean `(n : ℝ)⁻¹ • ∑ k, v k`. -/
theorem unifExpect_perm_apply {n : ℕ} (hn : 0 < n) (v : Fin n → E) (j : Fin n) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ v (τ j)) =
      (n : ℝ)⁻¹ • ∑ k : Fin n, v k := by
  have heq : ∀ j' : Fin n,
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ v (τ j')) =
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦ v (τ j)) := fun j' ↦ by
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun τ ↦ (Equiv.swap j' j).trans τ
        invFun := fun τ ↦ (Equiv.swap j' j).trans τ
        left_inv := fun τ ↦ by ext k; simp
        right_inv := fun τ ↦ by ext k; simp }
    simpa [e] using (unifExpect_comp_equiv e (fun τ : Equiv.Perm (Fin n) ↦ v (τ j'))).symm
  have hsum : ∑ j' : Fin n, unifExpect (fun τ : Equiv.Perm (Fin n) ↦ v (τ j')) =
      ∑ k : Fin n, v k := by
    rw [← unifExpect_finset_sum Finset.univ (fun j' (τ : Equiv.Perm (Fin n)) ↦ v (τ j')),
      show (fun τ : Equiv.Perm (Fin n) ↦ ∑ j' : Fin n, v (τ j')) =
        fun _ ↦ ∑ k : Fin n, v k from funext fun τ ↦ Equiv.sum_comp τ v, unifExpect_const]
  rw [Finset.sum_congr rfl fun j' _ ↦ heq j', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at hsum
  rw [← hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]

/-- Unbiasedness of the without-replacement prefix sample mean: for `0 < i ≤ n`, the expected
value of `(i : ℝ)⁻¹ • ∑ j : Fin i, v (τ j)` equals the population mean `(n : ℝ)⁻¹ • ∑ k, v k`. -/
theorem unifExpect_wor_partial_mean {n : ℕ} (hn : 0 < n) (v : Fin n → E)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ n) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        (i : ℝ)⁻¹ • ∑ j : Fin i, v (τ (Fin.castLE hi j))) =
      (n : ℝ)⁻¹ • ∑ k : Fin n, v k := by
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi0.ne'
  rw [unifExpect_const_smul, unifExpect_finset_sum]
  simp only [unifExpect_perm_apply hn v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel_left₀ hi_ne]

end WorSampleMeanNormed

section WorSampleMeanInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_perm_pair {n : ℕ} {j₁ j₂ k₁ k₂ : Fin n}
    (hj : j₁ ≠ j₂) (hk : k₁ ≠ k₂) :
    ∃ σ : Equiv.Perm (Fin n), σ j₁ = k₁ ∧ σ j₂ = k₂ := by
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap j₁ k₁
  have h1 : σ₁ j₁ = k₁ := Equiv.swap_apply_left j₁ k₁
  have h2ne : σ₁ j₂ ≠ k₁ := fun h ↦ hj (σ₁.injective (h1.trans h.symm))
  refine ⟨σ₁.trans (Equiv.swap (σ₁ j₂) k₂), ?_, by simp⟩
  simp only [Equiv.trans_apply, h1]
  exact Equiv.swap_apply_of_ne_of_ne h2ne.symm hk

/-- Negative covariance between distinct without-replacement samples: for `2 ≤ n` and `j₁ ≠ j₂`,
`E[⟪v (τ j₁) - m, v (τ j₂) - m⟫] = -σ² / (n - 1)`. -/
theorem unifExpect_perm_inner_ne {n : ℕ} (hn : 2 ≤ n) (v : Fin n → E)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ⟪v (τ j₁) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k,
          v (τ j₂) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k⟫) =
      -((n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2) / ((n : ℝ) - 1) := by
  have hn0 : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k
  set u : Fin n → E := fun k ↦ v k - m
  set σsq : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ‖u k‖ ^ 2
  set c : ℝ := unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ⟪u (τ j₁), u (τ j₂)⟫)
  have hu_sum : ∑ k : Fin n, u k = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, m, smul_smul, mul_inv_cancel₀ hn_ne, one_smul, sub_self]
  have hsym : ∀ {a b : Fin n}, a ≠ b →
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ⟪u (τ a), u (τ b)⟫) = c := by
    intro a b hab
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_pair hne hab
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun τ ↦ σ.trans τ
        invFun := fun τ ↦ σ.symm.trans τ
        left_inv := fun τ ↦ by ext k; simp
        right_inv := fun τ ↦ by ext k; simp }
    have hcomp := unifExpect_comp_equiv e (fun τ : Equiv.Perm (Fin n) ↦ ⟪u (τ j₁), u (τ j₂)⟫)
    simpa [c, e, hσ1, hσ2] using hcomp
  have hdiag : ∀ a : Fin n,
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ⟪u (τ a), u (τ a)⟫) = σsq := fun a ↦ by
    simp only [real_inner_self_eq_norm_sq]
    simpa [σsq, smul_eq_mul] using unifExpect_perm_apply hn0 (fun k ↦ ‖u k‖ ^ 2) a
  have htotal : ∑ a : Fin n, ∑ b : Fin n,
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ⟪u (τ a), u (τ b)⟫) = 0 := by
    rw [show (∑ a : Fin n, ∑ b : Fin n, unifExpect (fun τ : Equiv.Perm (Fin n) ↦
          ⟪u (τ a), u (τ b)⟫)) =
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ∑ a : Fin n, ∑ b : Fin n,
          ⟪u (τ a), u (τ b)⟫) by
      rw [unifExpect_finset_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (unifExpect_finset_sum Finset.univ _).symm]
    have hzero : (fun τ : Equiv.Perm (Fin n) ↦ ∑ a : Fin n, ∑ b : Fin n, ⟪u (τ a), u (τ b)⟫) =
        fun _ ↦ (0 : ℝ) := funext fun τ ↦ by
      have hinner_sum : ∑ a : Fin n, ∑ b : Fin n, ⟪u (τ a), u (τ b)⟫ =
          ⟪∑ a : Fin n, u (τ a), ∑ b : Fin n, u (τ b)⟫ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun a _ ↦ (inner_sum _ _ _).symm
      rw [hinner_sum, Equiv.sum_comp τ u, hu_sum, inner_zero_left]
    rw [hzero, unifExpect_const]
  have hsplit : ∑ a : Fin n, ∑ b : Fin n,
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ⟪u (τ a), u (τ b)⟫) =
      (n : ℝ) * σsq + (n : ℝ) * ((n : ℝ) - 1) * c := by
    have hinner_a : ∀ a : Fin n,
        ∑ b : Fin n, unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ⟪u (τ a), u (τ b)⟫) =
          σsq + ((n : ℝ) - 1) * c := fun a ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a]
      congr 1
      rw [Finset.sum_congr rfl fun b hb ↦ hsym (Finset.ne_of_mem_erase hb).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [Finset.sum_congr rfl fun a _ ↦ hinner_a a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlin : (n : ℝ) * σsq + (n : ℝ) * ((n : ℝ) - 1) * c = 0 := hsplit.symm.trans htotal
  change c = -σsq / ((n : ℝ) - 1)
  have hinner0 : ((n : ℝ) - 1) * c + σsq = 0 :=
    (mul_eq_zero.1 (show (n : ℝ) * (((n : ℝ) - 1) * c + σsq) = 0 by linarith)).resolve_left hn_ne
  rw [eq_div_iff hn1_ne]; linarith

/-- Expected squared norm of a centered without-replacement partial sum of length `i ≤ n`:
`E[‖∑ j : Fin i, (v (τ j) - m)‖ ^ 2] = (i * (n - i) / (n - 1)) * σ²`. -/
theorem unifExpect_wor_partial_sum_norm_sq {n : ℕ} (hn : 2 ≤ n) (v : Fin n → E)
    {i : ℕ} (hi : i ≤ n) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖∑ j : Fin i,
          (v (τ (Fin.castLE hi j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖ ^ 2) =
      ((i : ℝ) * ((n : ℝ) - (i : ℝ)) / ((n : ℝ) - 1)) *
        ((n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2) := by
  have hn0 : 0 < n := by omega
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k
  set u : Fin n → E := fun k ↦ v k - m
  set σsq : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ‖u k‖ ^ 2
  cases i with
  | zero => simp [unifExpect_const]
  | succ i' =>
    have hexpand : ∀ τ : Equiv.Perm (Fin n),
        ‖∑ j : Fin (i' + 1), u (τ (Fin.castLE hi j))‖ ^ 2 =
          ∑ j : Fin (i' + 1), ∑ k : Fin (i' + 1),
            ⟪u (τ (Fin.castLE hi j)), u (τ (Fin.castLE hi k))⟫ := fun τ ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
    simp_rw [show (fun τ : Equiv.Perm (Fin n) ↦
        ‖∑ j : Fin (i' + 1), (v (τ (Fin.castLE hi j)) - m)‖ ^ 2) =
        fun τ : Equiv.Perm (Fin n) ↦
          ∑ j : Fin (i' + 1), ∑ k : Fin (i' + 1),
            ⟪u (τ (Fin.castLE hi j)), u (τ (Fin.castLE hi k))⟫ from funext hexpand]
    rw [unifExpect_finset_sum]
    have hinner : ∀ j : Fin (i' + 1),
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦
          ∑ k : Fin (i' + 1), ⟪u (τ (Fin.castLE hi j)), u (τ (Fin.castLE hi k))⟫) =
        σsq + (i' : ℝ) * (-σsq / ((n : ℝ) - 1)) := fun j ↦ by
      rw [unifExpect_finset_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp only [real_inner_self_eq_norm_sq]
        simpa [σsq, smul_eq_mul] using
          unifExpect_perm_apply hn0 (fun r ↦ ‖u r‖ ^ 2) (Fin.castLE hi j)
      · have hoff : ∀ k ∈ Finset.univ.erase j,
            unifExpect (fun τ : Equiv.Perm (Fin n) ↦
              ⟪u (τ (Fin.castLE hi j)), u (τ (Fin.castLE hi k))⟫) = -σsq / ((n : ℝ) - 1) :=
          fun k hk ↦ unifExpect_perm_inner_ne hn v fun h ↦
            (Finset.ne_of_mem_erase hk).symm (Fin.castLE_injective hi h)
        rw [Finset.sum_congr rfl hoff, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hn1_ne]; ring

/-- Variance of the without-replacement sample mean estimator:
for `2 ≤ n` and `0 < i ≤ n`,
`E[‖(1 / i) ∑_{j < i} v (τ j) - m‖ ^ 2] = ((n - i) / (n - 1)) * (σ² / i)`. -/
theorem unifExpect_wor_sample_mean_var {n : ℕ} (hn : 2 ≤ n) (v : Fin n → E)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ n) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖(i : ℝ)⁻¹ • (∑ j : Fin i, v (τ (Fin.castLE hi j))) -
          (n : ℝ)⁻¹ • ∑ k : Fin n, v k‖ ^ 2) =
      (((n : ℝ) - (i : ℝ)) / ((n : ℝ) - 1)) *
        (((n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2) / (i : ℝ)) := by
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi0.ne'
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.2 hi0
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set m : E := (n : ℝ)⁻¹ • ∑ k : Fin n, v k
  set σsq : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - m‖ ^ 2
  have hrew : ∀ τ : Equiv.Perm (Fin n),
      ‖(i : ℝ)⁻¹ • (∑ j : Fin i, v (τ (Fin.castLE hi j))) - m‖ ^ 2 =
        ((i : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin i, (v (τ (Fin.castLE hi j)) - m)‖ ^ 2 := fun τ ↦ by
    have hvec : (i : ℝ)⁻¹ • (∑ j : Fin i, v (τ (Fin.castLE hi j))) - m =
        (i : ℝ)⁻¹ • ∑ j : Fin i, (v (τ (Fin.castLE hi j)) - m) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hi_ne, one_smul]
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hi_pos.le), mul_pow]
  simp_rw [hrew]
  rw [unifExpect_const_mul, unifExpect_wor_partial_sum_norm_sq hn v hi]
  change ((i : ℝ)⁻¹) ^ 2 * (((i : ℝ) * ((n : ℝ) - (i : ℝ)) / ((n : ℝ) - 1)) * σsq) =
    (((n : ℝ) - (i : ℝ)) / ((n : ℝ) - 1)) * (σsq / (i : ℝ))
  field_simp [hi_ne, hn1_ne]

private theorem sum_range_nat_cast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_nat_cast_sq (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_fin_mul_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 6 := by
  have h1 : ∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range n, (i : ℝ) * ((n : ℝ) - (i : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * ((n : ℝ) - ((i + 1 : ℕ) : ℝ)))]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_range_succ']; simp
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) * ((n : ℝ) - (i : ℝ)) =
      (n : ℝ) * (∑ i ∈ Finset.range n, (i : ℝ)) - ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, sum_range_nat_cast, sum_range_nat_cast_sq]; ring

/-- Exact closed form for the sum of expected squared norms of centered without-replacement
prefix sums for `2 ≤ n`: `∑_{i=1}^{n-1} E[‖∑_{j < i} (v (τ j) - m)‖ ^ 2] = (n (n + 1) / 6) σ²`. -/
theorem sum_unifExpect_wor_partial_sum_norm_sq_eq {n : ℕ} (hn : 2 ≤ n) (v : Fin n → E) :
    ∑ i : Fin (n - 1),
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦
          ‖∑ j : Fin (i.1 + 1),
            (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖ ^ 2) =
      ((n : ℝ) * ((n : ℝ) + 1) / 6) *
        ((n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2) := by
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set σsq : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2
  have hterm : ∀ i : Fin (n - 1),
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖∑ j : Fin (i.1 + 1),
          (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖ ^ 2) =
        (((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ))) * (σsq / ((n : ℝ) - 1)) := by
    intro i; rw [unifExpect_wor_partial_sum_norm_sq hn v (by omega : i.1 + 1 ≤ n)]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, sum_fin_mul_sub n (by omega)]
  field_simp [hn1_ne]

/-- Upper bound for the sum of expected squared norms of centered without-replacement prefix sums,
valid for all `1 ≤ n` (including `n = 1` where the sum is empty). -/
theorem sum_unifExpect_wor_partial_sum_norm_sq_le {n : ℕ} (hn : 1 ≤ n) (v : Fin n → E) :
    ∑ i : Fin (n - 1),
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦
          ‖∑ j : Fin (i.1 + 1),
            (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖ ^ 2) ≤
      ((n : ℝ) * ((n : ℝ) + 1) / 6) *
        ((n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [Fin.sum_univ_zero]; positivity
  · exact (sum_unifExpect_wor_partial_sum_norm_sq_eq (by omega) v).le

/-- `Finset.range`-indexed form of `sum_unifExpect_wor_partial_sum_norm_sq_le` matching the indexing
of `sum_revProd_add_smul_eq` for all `1 ≤ n`. -/
theorem sum_range_unifExpect_wor_partial_sum_norm_sq_le {n : ℕ} (hn : 1 ≤ n) (v : Fin n → E) :
    ∑ i ∈ Finset.range (n - 1),
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦
          ‖∑ j ∈ Finset.range (i + 1),
            (if h : j < n then v (τ ⟨j, h⟩) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k else 0)‖ ^ 2) ≤
      ((n : ℝ) * ((n : ℝ) + 1) / 6) *
        ((n : ℝ)⁻¹ * ∑ k : Fin n, ‖v k - (n : ℝ)⁻¹ • ∑ r : Fin n, v r‖ ^ 2) := by
  have heq : ∑ i ∈ Finset.range (n - 1),
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦
          ‖∑ j ∈ Finset.range (i + 1),
            (if h : j < n then v (τ ⟨j, h⟩) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k else 0)‖ ^ 2) =
      ∑ i : Fin (n - 1),
        unifExpect (fun τ : Equiv.Perm (Fin n) ↦
          ‖∑ j : Fin (i.1 + 1),
            (v (τ (Fin.castLE (by omega) j)) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k)‖ ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖∑ j ∈ Finset.range (i + 1),
          (if h : j < n then v (τ ⟨j, h⟩) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k else 0)‖ ^ 2))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; funext τ; congr 2
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      if h : j < n then v (τ ⟨j, h⟩) - (n : ℝ)⁻¹ • ∑ k : Fin n, v k else 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < n := by omega
    simp [hj, Fin.castLE]
  rw [heq]
  exact sum_unifExpect_wor_partial_sum_norm_sq_le hn v

end WorSampleMeanInner

end Papers.arxiv_2206_02953
