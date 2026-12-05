module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Papers.arxiv_2208_06215.CircleBridge
public import Papers.arxiv_2208_06215.NuHankel
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Papers.arxiv_2208_06215.Boundedness
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Example 3: Integral $\nu$-Hankel Operators on the Closed Unit Disk (`arXiv:2208.06215v1`)

Unconditional Lean 4 formalization of Example 3 (`main.tex:729-759`) on `Circle` for `q : ℂ` with
`1 < ‖q‖` and a complex Borel measure `τ : ComplexMeasure ℂ` under standard Lean axioms:

1. **Closed-disk moments & analytic polynomial evaluation**:
   `closedDiskMoment`, `hardyPolyEval`, `example3Nu`, and `example3Symbol`.
2. **Span operators $\mathbf{B}$ and $J\mathbf{B}$**:
   `example3OpBSpan`, `example3JBSpan`, almost-everywhere Cauchy integral representations
   (`coeFn_example3OpBSpan`, `coeFn_example3JBSpan`), matrix entries
   (`inner_negHardyBasis_example3OpBSpan`), and `isNuHankelOnSpan_example3OpBSpan`.
3. **Boundedness iff $\gamma \in \ell^2$, norm bound, nuclearity, and trace**:
   `example3OpB_extend_iff`, `example3JB_extend_iff`, `example3OpB`, `example3JB`,
   `norm_example3OpB_le`, `norm_example3JB_le`, `example3OpB_mem_nuclearOperators`,
   `example3JB_mem_nuclearOperators`, `operatorTrace_example3JB`, and concrete Dirac witness
   `example3_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace Filter Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Papers.arxiv_2208_06215

/-! ### 1. Closed-Disk Moments, Polynomial Evaluation, and $\nu$-Hankel Parameters -/

section Setup

/-- The $n$-th closed-disk moment
$\gamma_n(\tau) := \int_{\overline{\mathbb{D}}} \zeta^n \, d\tau(\zeta)$
of a complex Borel measure `τ` on `ℂ`. -/
def closedDiskMoment (τ : ComplexMeasure ℂ) (n : ℕ) : ℂ :=
  ∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1, ζ ^ n ∂[ContinuousLinearMap.mul ℝ ℂ; τ]

/-- Definitional unfolding of `closedDiskMoment`. -/
theorem closedDiskMoment_def (τ : ComplexMeasure ℂ) (n : ℕ) :
    closedDiskMoment τ n =
      ∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1, ζ ^ n ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by rfl

private lemma opNorm_mul_le_one_ex3 : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by
      simpa only [one_mul, ContinuousLinearMap.mul_apply'] using norm_mul_le _ _

/-- Uniform bound `‖closedDiskMoment τ n‖ ≤ (τ.variation (closedBall 0 1)).toReal`. -/
theorem norm_closedDiskMoment_le (τ : ComplexMeasure ℂ) (n : ℕ) :
    ‖closedDiskMoment τ n‖ ≤ (τ.variation (Metric.closedBall (0 : ℂ) 1)).toReal := by
  have hint : Integrable (fun ζ : ℂ ↦ ‖ζ ^ n‖)
      (τ.variation.restrict (Metric.closedBall (0 : ℂ) 1)) :=
    Integrable.of_bound ((continuous_id.pow n).norm.aestronglyMeasurable.restrict) 1 <| by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hζ)
  have hle := VectorMeasure.norm_integral_le_integral_norm
    (μ := τ.restrict (Metric.closedBall (0 : ℂ) 1)) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun ζ : ℂ ↦ ζ ^ n)
  rw [VectorMeasure.variation_restrict measurableSet_closedBall] at hle
  refine hle.trans <| (mul_le_mul_of_nonneg_right opNorm_mul_le_one_ex3
    (integral_nonneg fun _ ↦ norm_nonneg _)).trans <| by
      rw [one_mul]
      refine (setIntegral_mono_on hint
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
        measurableSet_closedBall fun ζ hζ ↦ ?_).trans_eq (by
          rw [setIntegral_const, smul_eq_mul, mul_one]; rfl)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hζ)

/-- Exact polynomial evaluation of `f : hardyTrigSpan Circle` at any `ζ : ℂ`. -/
def hardyPolyEval (f : hardyTrigSpan Circle) (ζ : ℂ) : ℂ :=
  ((hardyTrigBasis Circle).repr f).sum fun χ c ↦ c * ζ ^ (circlePosCharEquiv.symm χ)

/-- Definitional unfolding of `hardyPolyEval`. -/
theorem hardyPolyEval_def (f : hardyTrigSpan Circle) (ζ : ℂ) :
    hardyPolyEval f ζ =
      ((hardyTrigBasis Circle).repr f).sum fun χ c ↦ c * ζ ^ (circlePosCharEquiv.symm χ) := by
  rfl

/-- Evaluation of `hardyPolyEval` at `0 : hardyTrigSpan Circle`. -/
@[simp]
theorem hardyPolyEval_zero (ζ : ℂ) : hardyPolyEval 0 ζ = 0 := by
  simp [hardyPolyEval_def]

/-- Evaluation of `hardyPolyEval` on a basis character `hardyBasis Circle (circlePosChar k)`. -/
@[simp]
theorem hardyPolyEval_basis (k : ℕ) (ζ : ℂ) :
    hardyPolyEval ⟨hardyBasis Circle (circlePosChar k), hardyBasis_mem_hardyTrigSpan _⟩ ζ =
      ζ ^ k := by
  rw [hardyPolyEval_def, ← hardyTrigBasis_apply, (hardyTrigBasis Circle).repr_self,
    Finsupp.sum_single_index (by simp), one_mul, ← circlePosCharEquiv_apply k,
    Equiv.symm_apply_apply]

/-- Additivity of `hardyPolyEval`. -/
@[simp]
theorem hardyPolyEval_add (f₁ f₂ : hardyTrigSpan Circle) (ζ : ℂ) :
    hardyPolyEval (f₁ + f₂) ζ = hardyPolyEval f₁ ζ + hardyPolyEval f₂ ζ := by
  rw [hardyPolyEval_def, map_add, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
  rfl

/-- Complex homogeneity of `hardyPolyEval`. -/
@[simp]
theorem hardyPolyEval_smul (c : ℂ) (f : hardyTrigSpan Circle) (ζ : ℂ) :
    hardyPolyEval (c • f) ζ = c * hardyPolyEval f ζ := by
  rw [hardyPolyEval_def, map_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp),
    hardyPolyEval_def, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, mul_assoc]

/-- Continuity of `hardyPolyEval f` on `ℂ`. -/
theorem continuous_hardyPolyEval (f : hardyTrigSpan Circle) : Continuous (hardyPolyEval f) := by
  have h : hardyPolyEval f = fun ζ : ℂ ↦
      ∑ χ ∈ ((hardyTrigBasis Circle).repr f).support,
        ((hardyTrigBasis Circle).repr f χ) * ζ ^ (circlePosCharEquiv.symm χ) := by
    funext ζ; rw [hardyPolyEval_def, Finsupp.sum]
  rw [h]
  fun_prop

/-- `hardyPolyEval f` agrees with `circleDiskFunction f.1` on the open unit disk `ball 0 1`. -/
theorem hardyPolyEval_eq_circleDiskFunction (f : hardyTrigSpan Circle) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    hardyPolyEval f ζ = circleDiskFunction f.1 ζ := by
  have hf_sum : f = ∑ χ ∈ ((hardyTrigBasis Circle).repr f).support,
      ((hardyTrigBasis Circle).repr f χ) • hardyTrigBasis Circle χ := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      ((hardyTrigBasis Circle).linearCombination_repr f).symm
  have hrec : ∀ s : Finset (positiveCone Circle),
      hardyPolyEval (∑ χ ∈ s, ((hardyTrigBasis Circle).repr f χ) • hardyTrigBasis Circle χ) ζ =
        circleDiskFunction
          ((∑ χ ∈ s, ((hardyTrigBasis Circle).repr f χ) • hardyTrigBasis Circle χ :
            hardyTrigSpan Circle) : HardySpace Circle) ζ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert χ s hχ ih =>
      rw [Finset.sum_insert hχ, hardyPolyEval_add, Submodule.coe_add,
        circleDiskFunction_add _ _ hζ, ih, hardyPolyEval_smul, Submodule.coe_smul,
        circleDiskFunction_smul]
      obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
      rw [hardyTrigBasis_apply, hardyPolyEval_basis, circleDiskFunction_hardyBasis]
  conv_lhs => rw [hf_sum]
  conv_rhs => rw [hf_sum]
  exact hrec _

/-- Uniform boundedness of `hardyPolyEval f` on `closedBall (0 : ℂ) 1`. -/
theorem exists_bound_hardyPolyEval_closedBall (f : hardyTrigSpan Circle) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, ‖hardyPolyEval f ζ‖ ≤ C := by
  refine ⟨((hardyTrigBasis Circle).repr f).sum fun _ c ↦ ‖c‖,
    Finsupp.sum_nonneg fun _ _ ↦ norm_nonneg _, fun ζ hζ ↦ ?_⟩
  rw [hardyPolyEval_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hζ))

/-- Generalized semicharacter `ν(χ_k) = (1 / q) ^ k` on `positiveCone Circle`. -/
def example3Nu (q : ℂ) (χ : positiveCone Circle) : ℂ :=
  (1 / q) ^ (circlePosCharEquiv.symm χ)

/-- Definitional unfolding of `example3Nu`. -/
theorem example3Nu_def (q : ℂ) (χ : positiveCone Circle) :
    example3Nu q χ = (1 / q) ^ (circlePosCharEquiv.symm χ) := by rfl

/-- Evaluation of `example3Nu q` on `circlePosChar k`. -/
@[simp]
theorem example3Nu_circlePosChar (q : ℂ) (k : ℕ) :
    example3Nu q (circlePosChar k) = (1 / q) ^ k := by
  rw [example3Nu_def, ← circlePosCharEquiv_apply k, Equiv.symm_apply_apply]

private lemma circlePosChar_add_ex3 (m n : ℕ) :
    circlePosChar (m + n) = circlePosChar m * circlePosChar n :=
  Subtype.ext (PontryaginDual.ext fun _ ↦ by simp [PontryaginDual.zpowHom_apply])

private lemma posCharOfLeast_circle_eq_ex3 :
    posCharOfLeast zpowHom_one_isLeast_strictPosCone = circlePosChar 1 :=
  Subtype.ext (by simp [posCharOfLeast_def, circlePosChar_def])

private lemma circleStrictChar_add_pos_ex3 (k j : ℕ) :
    posConeMulStrict (circlePosChar k) (circleStrictChar j) = circleStrictChar (k + j) :=
  Subtype.ext (PontryaginDual.ext fun _ ↦ by
    simp only [coe_posConeMulStrict, PontryaginDual.mul_apply, coe_circlePosChar,
      coe_circleStrictChar, PontryaginDual.zpowHom_apply, ← zpow_add]; congr 1)

/-- `example3Nu q` is a generalized semicharacter on `positiveCone Circle`. -/
theorem isSemiCharacter_example3Nu (q : ℂ) : IsSemiCharacter (example3Nu q) := by
  refine (isSemiCharacter_iff _).mpr ⟨?_, fun χ ψ ↦ ?_⟩
  · rw [show (1 : positiveCone Circle) = circlePosChar 0 from Subtype.ext (by simp),
      example3Nu_circlePosChar, pow_zero]
  · obtain ⟨m, rfl⟩ := circlePosChar_surjective χ; obtain ⟨n, rfl⟩ := circlePosChar_surjective ψ
    rw [← circlePosChar_add_ex3, example3Nu_circlePosChar, example3Nu_circlePosChar,
      example3Nu_circlePosChar, pow_add]

/-- Nonvanishing of `example3Nu q` everywhere on `positiveCone Circle` when `1 < ‖q‖`. -/
theorem example3Nu_ne_zero {q : ℂ} (hq1 : 1 < ‖q‖) (χ : positiveCone Circle) :
    example3Nu q χ ≠ 0 := by
  obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
  rw [example3Nu_circlePosChar]
  exact pow_ne_zero k (div_ne_zero one_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hq1)))

/-- `example3Nu q` belongs to `ℓ^2(positiveCone Circle)` when `1 < ‖q‖`. -/
theorem memℓp_example3Nu {q : ℂ} (hq1 : 1 < ‖q‖) : Memℓp (example3Nu q) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine circlePosCharEquiv.summable_iff.mp ?_
  have hlt : ‖1 / q‖ ^ 2 < 1 := by
    have hq0 : 0 < ‖q‖ := zero_lt_one.trans hq1
    rw [norm_div, norm_one, one_div, inv_pow, inv_lt_one₀ (sq_pos_of_pos hq0)]
    nlinarith
  exact (summable_geometric_of_lt_one (sq_nonneg _) hlt).congr fun n ↦ by
    simp only [Function.comp_apply, circlePosCharEquiv_apply, example3Nu_circlePosChar, norm_pow]
    rw [← pow_mul, ← pow_mul, mul_comm]

/-- Exact `ℓ^2`-norm of `ν` restricted to `{ξ : PontryaginDual Circle // 1 < ξ}` when `1 < ‖q‖`:
`(Real.sqrt (‖q‖ ^ 2 - 1))⁻¹`. -/
theorem norm_lp_example3Nu_strict {q : ℂ} (hq1 : 1 < ‖q‖)
    (hν2 : Memℓp (example3Nu q) 2 := memℓp_example3Nu hq1) :
    ‖(⟨fun ξ : {ξ : PontryaginDual Circle // 1 < ξ} ↦
        example3Nu q (posConeStrictToPos ξ), memℓp_posConeStrictToPos hν2⟩ :
      lp (fun _ : {ξ : PontryaginDual Circle // 1 < ξ} ↦ ℂ) 2)‖ =
      (Real.sqrt (‖q‖ ^ 2 - 1))⁻¹ := by
  have hq0 : 0 < ‖q‖ := zero_lt_one.trans hq1
  have hr : ‖1 / q‖ ^ 2 < 1 := by
    rw [norm_div, norm_one, one_div, inv_pow, inv_lt_one₀ (sq_pos_of_pos hq0)]
    nlinarith
  have hts :
      (∑' ξ : {ξ : PontryaginDual Circle // 1 < ξ},
        ‖example3Nu q (posConeStrictToPos ξ)‖ ^ 2) = (‖q‖ ^ 2 - 1)⁻¹ := by
    rw [← circleStrictCharEquiv.tsum_eq]
    have hterm :
        (fun j : ℕ ↦ ‖example3Nu q (posConeStrictToPos (circleStrictCharEquiv j))‖ ^ 2) =
          fun j : ℕ ↦ (‖1 / q‖ ^ 2) * (‖1 / q‖ ^ 2) ^ j := by
      funext j
      rw [circleStrictCharEquiv_apply,
        show posConeStrictToPos (circleStrictChar j) = circlePosChar (j + 1) from
          Subtype.ext (by simp [coe_posConeStrictToPos, coe_circleStrictChar, coe_circlePosChar]),
        example3Nu_circlePosChar, norm_pow, ← pow_mul, ← pow_mul,
        show (j + 1) * 2 = 2 + 2 * j by omega, pow_add]
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hr, norm_div, norm_one,
      one_div, inv_pow]
    have hsub : ‖q‖ ^ 2 - 1 ≠ 0 := by nlinarith
    have hq2 : ‖q‖ ^ 2 ≠ 0 := (sq_pos_of_pos hq0).ne'
    field_simp [hsub, hq2]
  have hlp := lp.norm_rpow_eq_tsum (p := 2) (by simp)
    (⟨fun ξ : {ξ : PontryaginDual Circle // 1 < ξ} ↦
      example3Nu q (posConeStrictToPos ξ), memℓp_posConeStrictToPos hν2⟩ :
      lp (fun _ : {ξ : PontryaginDual Circle // 1 < ξ} ↦ ℂ) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  have h := congrArg Real.sqrt (hts ▸ hlp.symm)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv] at h
  exact h.symm

/-- Hankel symbol `example3Symbol τ` mapping `circleStrictChar j` to `closedDiskMoment τ j`. -/
def example3Symbol (τ : ComplexMeasure ℂ) (ξ : {ξ : PontryaginDual Circle // 1 < ξ}) : ℂ :=
  closedDiskMoment τ (circleStrictCharEquiv.symm ξ)

/-- Definitional unfolding of `example3Symbol`. -/
theorem example3Symbol_def (τ : ComplexMeasure ℂ) (ξ : {ξ : PontryaginDual Circle // 1 < ξ}) :
    example3Symbol τ ξ = closedDiskMoment τ (circleStrictCharEquiv.symm ξ) := by rfl

/-- Evaluation of `example3Symbol τ` on `circleStrictChar j`. -/
@[simp]
theorem example3Symbol_circleStrictChar (τ : ComplexMeasure ℂ) (j : ℕ) :
    example3Symbol τ (circleStrictChar j) = closedDiskMoment τ j := by
  rw [example3Symbol_def, ← circleStrictCharEquiv_apply j, Equiv.symm_apply_apply]

/-- `example3Symbol τ` belongs to `ℓ^2` iff `closedDiskMoment τ` belongs to `ℓ^2`. -/
theorem memℓp_example3Symbol_iff (τ : ComplexMeasure ℂ) :
    Memℓp (example3Symbol τ) 2 ↔ Memℓp (closedDiskMoment τ) 2 := by
  simp only [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal), ENNReal.toReal_ofNat,
    Real.rpow_two]
  rw [← circleStrictCharEquiv.summable_iff]
  simp only [Function.comp_def, circleStrictCharEquiv_apply, example3Symbol_circleStrictChar]

/-- The `ℓ^2` norm of `example3Symbol τ` equals that of `closedDiskMoment τ`. -/
theorem norm_lp_example3Symbol (τ : ComplexMeasure ℂ) (hγ : Memℓp (closedDiskMoment τ) 2)
    (ha : Memℓp (example3Symbol τ) 2 := (memℓp_example3Symbol_iff τ).mpr hγ) :
    ‖(⟨example3Symbol τ, ha⟩ : lp (fun _ : {ξ : PontryaginDual Circle // 1 < ξ} ↦ ℂ) 2)‖ =
      ‖(⟨closedDiskMoment τ, hγ⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by simp)
    (⟨example3Symbol τ, ha⟩ : lp (fun _ : {ξ : PontryaginDual Circle // 1 < ξ} ↦ ℂ) 2)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by simp)
    (⟨closedDiskMoment τ, hγ⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| h1.trans ?_
  rw [← circleStrictCharEquiv.tsum_eq]
  simp only [circleStrictCharEquiv_apply, example3Symbol_circleStrictChar]
  exact h2.symm

end Setup

/-! ### 2. Span Operators $\mathbf{B}$ and $J\mathbf{B}$ and Cauchy Representations -/

section SpanOperators

private lemma circle_mul_star_ex3 (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

private lemma sub_le_norm_q_circle_mul_sub {q : ℂ} (z : Circle) {ζ : ℂ}
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) : ‖q‖ - 1 ≤ ‖q * (z : ℂ) - ζ‖ := by
  have h1 := norm_sub_norm_le (q * (z : ℂ)) ζ
  rw [norm_mul, Circle.norm_coe, mul_one] at h1
  linarith [mem_closedBall_zero_iff.mp hζ]

private lemma q_circle_mul_sub_ne_zero {q : ℂ} (hq1 : 1 < ‖q‖) (z : Circle) {ζ : ℂ}
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) : q * (z : ℂ) - ζ ≠ 0 :=
  norm_ne_zero_iff.mp ((sub_pos.mpr hq1).trans_le (sub_le_norm_q_circle_mul_sub z hζ)).ne'

private lemma q_sub_mul_circle_ne_zero {q : ℂ} (hq1 : 1 < ‖q‖) (z : Circle) {ζ : ℂ}
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) : q - ζ * (z : ℂ) ≠ 0 := by
  have h1 := norm_sub_norm_le q (ζ * (z : ℂ))
  rw [norm_mul, Circle.norm_coe, mul_one] at h1
  have hpos : 0 < ‖q‖ - ‖ζ‖ := sub_pos.mpr ((mem_closedBall_zero_iff.mp hζ).trans_lt hq1)
  exact norm_ne_zero_iff.mp (hpos.trans_le h1).ne'

private lemma inv_q_circle_mul_sub_eq {q : ℂ} (hq0 : q ≠ 0) (z : Circle) (ζ : ℂ) :
    (q * (z : ℂ) - ζ)⁻¹ = (star (z : ℂ) / q) * (1 - (star (z : ℂ) / q) * ζ)⁻¹ := by
  have hz_star : (z : ℂ) * star (z : ℂ) = 1 := circle_mul_star_ex3 z
  have hfac : q * (z : ℂ) - ζ = (q * (z : ℂ)) * (1 - (star (z : ℂ) / q) * ζ) := by
    calc q * (z : ℂ) - ζ = q * (z : ℂ) - 1 * ζ := by rw [one_mul]
      _ = q * (z : ℂ) - ((z : ℂ) * star (z : ℂ)) * ζ := by rw [hz_star]
      _ = (q * (z : ℂ)) * (1 - (star (z : ℂ) / q) * ζ) := by field_simp [hq0]
  have hinv : (q * (z : ℂ))⁻¹ = star (z : ℂ) / q := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc (q * (z : ℂ)) * (star (z : ℂ) / q) = ((z : ℂ) * star (z : ℂ)) * (q / q) := by ring
      _ = 1 := by rw [hz_star, div_self hq0, mul_one]
  rw [hfac, mul_inv, hinv, mul_comm]

private lemma vm_integrable_closedBall {τ : ComplexMeasure ℂ} {g : ℂ → ℂ}
    (hg : Integrable g (τ.variation.restrict (Metric.closedBall (0 : ℂ) 1))) :
    (τ.restrict (Metric.closedBall (0 : ℂ) 1)).Integrable g := by
  simpa [VectorMeasure.Integrable, VectorMeasure.variation_restrict measurableSet_closedBall]
    using hg

private lemma hasSum_closedBall_geom {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ)
    (m step : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) (c : ℂ) :
    HasSum (fun n : ℕ ↦ (c * (w / q) ^ n) * closedDiskMoment τ (m + step * n))
      (∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1,
        c * ζ ^ m / (1 - (w / q) * ζ ^ step) ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) := by
  have hq0 : 0 < ‖q‖ := zero_lt_one.trans hq1
  have hqinv : ‖q‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hdom : HasSum
      (fun n : ℕ ↦ ∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1,
        (c * (w / q) ^ n) * ζ ^ (m + step * n) ∂[ContinuousLinearMap.mul ℝ ℂ; τ])
      (∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1,
        c * ζ ^ m / (1 - (w / q) * ζ ^ step) ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) := by
    refine VectorMeasure.hasSum_integral_of_dominated_convergence (fun n _ ↦ ‖c‖ * (‖q‖⁻¹) ^ n)
      (fun n ↦ (continuous_const.mul (continuous_id.pow (m + step * n))).aestronglyMeasurable)
      (fun n ↦ ?_) ?_ ?_ ?_ <;> rw [VectorMeasure.variation_restrict measurableSet_closedBall]
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_div]
      have hwq : ‖w‖ / ‖q‖ ≤ ‖q‖⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hq0.le) hw
      calc ‖c‖ * (‖w‖ / ‖q‖) ^ n * ‖ζ‖ ^ (m + step * n)
          ≤ ‖c‖ * (‖q‖⁻¹) ^ n * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwq n) (norm_nonneg c))
            (pow_le_one₀ (norm_nonneg ζ) (mem_closedBall_zero_iff.mp hζ))
            (pow_nonneg (norm_nonneg ζ) _) (by positivity)
        _ = ‖c‖ * (‖q‖⁻¹) ^ n := mul_one _
    · exact Eventually.of_forall fun _ ↦
        (summable_geometric_of_lt_one (by positivity) hqinv).mul_left ‖c‖
    · exact integrableOn_const (hs := measure_ne_top _ _)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
      have hlt : ‖(w / q) * ζ ^ step‖ < 1 := by
        rw [norm_mul, norm_div, norm_pow]
        have h1 : ‖w‖ / ‖q‖ ≤ ‖q‖⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hq0.le) hw
        exact (mul_le_mul h1 (pow_le_one₀ (norm_nonneg ζ) (mem_closedBall_zero_iff.mp hζ))
          (pow_nonneg (norm_nonneg ζ) step) (inv_nonneg.mpr hq0.le)).trans_lt
            (by simpa using hqinv)
      have hhas := (hasSum_geometric_of_norm_lt_one hlt).mul_left (c * ζ ^ m)
      rw [← div_eq_mul_inv] at hhas
      exact hhas.congr_fun fun n ↦ by rw [mul_pow, ← pow_mul, pow_add]; ring
  exact hdom.congr_fun fun n ↦ by rw [VectorMeasure.integral_const_mul]; rfl

private lemma poly_div_integrableOn {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ)
    (f : hardyTrigSpan Circle) (z : Circle) :
    Integrable (fun ζ : ℂ ↦ hardyPolyEval f ζ / (q * (z : ℂ) - ζ))
      (τ.variation.restrict (Metric.closedBall (0 : ℂ) 1)) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_hardyPolyEval_closedBall f
  have hcont : ContinuousOn (fun ζ : ℂ ↦ hardyPolyEval f ζ / (q * (z : ℂ) - ζ))
      (Metric.closedBall (0 : ℂ) 1) :=
    (continuous_hardyPolyEval f).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
      fun _ hζ ↦ q_circle_mul_sub_ne_zero hq1 z hζ
  refine Integrable.of_bound (hcont.aestronglyMeasurable measurableSet_closedBall)
    (C / (‖q‖ - 1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
  rw [norm_div]
  exact div_le_div₀ hC (hbd ζ hζ) (sub_pos.mpr hq1) (sub_le_norm_q_circle_mul_sub z hζ)

private def example3OpBSpanCont {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ)
    (f : hardyTrigSpan Circle) : C(Circle, ℂ) where
  toFun z := ∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1,
    hardyPolyEval f ζ / (q * (z : ℂ) - ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; τ]
  continuous_toFun := by
    obtain ⟨C, hC, hbd⟩ := exists_bound_hardyPolyEval_closedBall f
    refine VectorMeasure.continuous_of_dominated
      (μ := τ.restrict (Metric.closedBall (0 : ℂ) 1))
      (B := ContinuousLinearMap.mul ℝ ℂ) (bound := fun _ ↦ C / (‖q‖ - 1))
      (fun z ↦ ?_) (fun z ↦ ?_) ?_ ?_ <;>
        rw [VectorMeasure.variation_restrict measurableSet_closedBall]
    · exact (poly_div_integrableOn hq1 τ f z).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
      rw [norm_div]
      exact div_le_div₀ hC (hbd ζ hζ) (sub_pos.mpr hq1) (sub_le_norm_q_circle_mul_sub z hζ)
    · exact integrableOn_const (hs := measure_ne_top _ _)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
      exact continuous_const.div
        ((continuous_const.mul continuous_subtype_val).sub continuous_const)
        fun z ↦ q_circle_mul_sub_ne_zero hq1 z hζ

private def example3OpBSpanL2 {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ) :
    hardyTrigSpan Circle →ₗ[ℂ] Lp ℂ 2 (TauCeti.haarProb Circle) where
  toFun f := ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ (example3OpBSpanCont hq1 τ f)
  map_add' f₁ f₂ := by
    rw [← map_add (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ)]
    congr 1
    refine ContinuousMap.ext fun z ↦ ?_
    simp only [ContinuousMap.add_apply, example3OpBSpanCont, ContinuousMap.coe_mk]
    rw [← VectorMeasure.integral_add (B := ContinuousLinearMap.mul ℝ ℂ)
      (vm_integrable_closedBall (poly_div_integrableOn hq1 τ f₁ z))
      (vm_integrable_closedBall (poly_div_integrableOn hq1 τ f₂ z))]
    exact VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ by
      rw [hardyPolyEval_add, add_div]; rfl
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ) c]
    congr 1
    refine ContinuousMap.ext fun z ↦ ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, example3OpBSpanCont, ContinuousMap.coe_mk]
    rw [← VectorMeasure.integral_const_mul]
    exact VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ by rw [hardyPolyEval_smul, mul_div_assoc]

private lemma toLp_cont_eq_tsum_negHardy {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ ‖c n‖)
    (F : C(Circle, ℂ))
    (hF : ∀ z : Circle, HasSum (fun n : ℕ ↦ c n * star (z : ℂ) ^ (n + 1)) (F z)) :
    HasSum (fun n : ℕ ↦ c n • (negHardyBasis Circle (circleStrictChar n) :
        Lp ℂ 2 (TauCeti.haarProb Circle)))
      (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ F) := by
  let g : ℕ → C(Circle, ℂ) :=
    fun n ↦ c n • PontryaginDual.toContinuousMap (PontryaginDual.zpowHom (-(n : ℤ) - 1))
  have hg : Summable g := Summable.of_norm_bounded hc fun n ↦ (norm_smul _ _).trans_le <|
    mul_le_of_le_one_right (norm_nonneg _)
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp [Circle.norm_coe])
  have hF_eq : F = ∑' n : ℕ, g n := ContinuousMap.ext fun z ↦ by
    have hFz : HasSum (fun n : ℕ ↦ g n z) (F z) := (hF z).congr_fun fun n ↦ by
      simp only [g, ContinuousMap.smul_apply, smul_eq_mul, PontryaginDual.toContinuousMap_apply,
        PontryaginDual.zpowHom_apply, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg,
        zpow_natCast, Circle.coe_inv_eq_conj, Circle.coe_pow, ← Complex.star_def, star_pow]
    exact hFz.unique (hg.hasSum.mapL (ContinuousMap.evalCLM ℂ z))
  refine hF_eq ▸ ((ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ).hasSum hg.hasSum).congr_fun
    fun n ↦ ?_
  rw [map_smul, ← PontryaginDual.toLp_def, coe_negHardyBasis, coe_circleStrictChar,
    ← PontryaginDual.zpowHom_neg, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]

private lemma example3OpBSpanL2_basis_hasSum {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ)
    (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((1 / q) ^ (n + 1) * closedDiskMoment τ (k + n)) •
        (negHardyBasis Circle (circleStrictChar n) : Lp ℂ 2 (TauCeti.haarProb Circle)))
      (example3OpBSpanL2 hq1 τ
        ⟨hardyBasis Circle (circlePosChar k), hardyBasis_mem_hardyTrigSpan _⟩) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq1)
  have hqinv : ‖q‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hc : Summable fun n : ℕ ↦ ‖(1 / q) ^ (n + 1) * closedDiskMoment τ (k + n)‖ := by
    let M : ℝ := (τ.variation (Metric.closedBall (0 : ℂ) 1)).toReal
    have hgeom : Summable fun n : ℕ ↦ ‖q‖⁻¹ * (‖q‖⁻¹) ^ n * M :=
      ((summable_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg q)) hqinv).mul_left
        ‖q‖⁻¹).mul_right M
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    rw [norm_mul, norm_pow, norm_div, norm_one, one_div, pow_succ']
    exact mul_le_mul_of_nonneg_left (norm_closedDiskMoment_le τ (k + n)) (by positivity)
  refine toLp_cont_eq_tsum_negHardy hc _ fun z ↦ ?_
  simp only [example3OpBSpanCont, ContinuousMap.coe_mk]
  have hsum := hasSum_closedBall_geom hq1 τ k 1 (star (z : ℂ))
    (by simp [Circle.norm_coe]) (star (z : ℂ) / q)
  rw [show (fun ζ : ℂ ↦ (star (z : ℂ) / q) * ζ ^ k / (1 - (star (z : ℂ) / q) * ζ ^ 1)) =
      fun ζ : ℂ ↦ hardyPolyEval
        ⟨hardyBasis Circle (circlePosChar k), hardyBasis_mem_hardyTrigSpan _⟩ ζ /
          (q * (z : ℂ) - ζ) from funext fun ζ ↦ by
      rw [pow_one, hardyPolyEval_basis, div_eq_mul_inv (ζ ^ k),
        inv_q_circle_mul_sub_eq hq0 z ζ]; ring]
    at hsum
  exact hsum.congr_fun fun n ↦ by
    rw [one_mul, div_pow, one_pow, div_pow]
    field_simp [hq0]
    ring

/-- Linear operator $\mathbf{B} : \mathrm{span}(X_+) \to H^2_-(\mathbb{T})$ from Example 3
(`main.tex:731`). -/
def example3OpBSpan {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ) :
    hardyTrigSpan Circle →ₗ[ℂ] NegHardySpace Circle :=
  (example3OpBSpanL2 hq1 τ).codRestrict (negHardySubmodule Circle) fun f ↦ by
    have hmem : ∀ χ : positiveCone Circle,
        example3OpBSpanL2 hq1 τ (hardyTrigBasis Circle χ) ∈ negHardySubmodule Circle := by
      intro χ
      obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
      rw [hardyTrigBasis_apply]
      exact (isClosed_negHardySubmodule Circle).mem_of_tendsto
        (example3OpBSpanL2_basis_hasSum hq1 τ k)
        (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun _ _ ↦
          Submodule.smul_mem _ _ (Subtype.coe_prop _))
    have hf_sum : f = ∑ χ ∈ ((hardyTrigBasis Circle).repr f).support,
        ((hardyTrigBasis Circle).repr f χ) • hardyTrigBasis Circle χ := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((hardyTrigBasis Circle).linearCombination_repr f).symm
    rw [hf_sum, map_sum]
    exact Submodule.sum_mem _ fun χ _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (hmem χ)

/-- Norm-convergent expansion of `example3OpBSpan hq1 τ` on `hardyBasis Circle (circlePosChar k)`
(`main.tex:736-739`). -/
theorem hasSum_example3OpBSpan_basis {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((1 / q) ^ (n + 1) * closedDiskMoment τ (k + n)) •
        (negHardyBasis Circle (circleStrictChar n) : Lp ℂ 2 (TauCeti.haarProb Circle)))
      (example3OpBSpan hq1 τ
        ⟨hardyBasis Circle (circlePosChar k), hardyBasis_mem_hardyTrigSpan _⟩) :=
  example3OpBSpanL2_basis_hasSum hq1 τ k

/-- Almost-everywhere Cauchy integral formula for `example3OpBSpan hq1 τ f` on `Circle`. -/
theorem coeFn_example3OpBSpan {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ)
    (f : hardyTrigSpan Circle) :
    ((example3OpBSpan hq1 τ f : Lp ℂ 2 (TauCeti.haarProb Circle)) : Circle → ℂ)
        =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ ∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1,
        hardyPolyEval f ζ / (q * (z : ℂ) - ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; τ] :=
  ContinuousMap.coeFn_toLp (TauCeti.haarProb Circle) (example3OpBSpanCont hq1 τ f)

/-- Matrix entries of `example3OpBSpan hq1 τ`: `(1 / q) ^ (j + 1) * closedDiskMoment τ (k + j)`. -/
theorem inner_negHardyBasis_example3OpBSpan {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ)
    (j k : ℕ) :
    ⟪negHardyBasis Circle (circleStrictChar j),
        example3OpBSpan hq1 τ
          ⟨hardyBasis Circle (circlePosChar k), hardyBasis_mem_hardyTrigSpan _⟩⟫_ℂ =
      (1 / q) ^ (j + 1) * closedDiskMoment τ (k + j) := by
  let v := negHardyBasis Circle (circleStrictChar j)
  have hL : (innerSL ℂ (v : Lp ℂ 2 (TauCeti.haarProb Circle)))
      (((1 / q) ^ (j + 1) * closedDiskMoment τ (k + j)) • (v : Lp ℂ 2 (TauCeti.haarProb Circle))) =
      (1 / q) ^ (j + 1) * closedDiskMoment τ (k + j) := by
    rw [innerSL_apply_apply, inner_smul_right, ← Submodule.coe_inner,
      inner_self_eq_norm_sq_to_K, (negHardyBasis Circle).orthonormal.norm_eq_one]
    simp
  rw [Submodule.coe_inner]
  refine ((example3OpBSpanL2_basis_hasSum hq1 τ k).mapL
    (innerSL ℂ (v : Lp ℂ 2 (TauCeti.haarProb Circle)))).unique
      (hL ▸ hasSum_single j fun n hn ↦ ?_)
  rw [map_smul, innerSL_apply_apply, smul_eq_mul, ← Submodule.coe_inner,
    (negHardyBasis Circle).orthonormal.inner_eq_zero
      (fun h ↦ hn (circleStrictChar_injective h).symm), mul_zero]

/-- `example3OpBSpan hq1 τ` is `(example3Nu q)`-Hankel on `hardyTrigSpan Circle` with symbol
`example3Symbol τ`. -/
theorem isNuHankelOnSpan_example3OpBSpan {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ) :
    IsNuHankelOnSpan (example3Nu q) (example3Symbol τ) (example3OpBSpan hq1 τ) := by
  rw [isNuHankelOnSpan_iff]
  intro χ ξ
  obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
  obtain ⟨j, rfl⟩ := circleStrictChar_surjective ξ
  rw [inner_negHardyBasis_example3OpBSpan,
    show posConeStrictToPos (circleStrictChar j) = circlePosChar (j + 1) from
      Subtype.ext (by simp [coe_posConeStrictToPos, coe_circleStrictChar, coe_circlePosChar]),
    example3Nu_circlePosChar, circleStrictChar_add_pos_ex3, example3Symbol_circleStrictChar]

/-- Flipped span operator $J\mathbf{B} : \mathrm{span}(X_+) \to H^2(\mathbb{T})$ from Example 3
(`main.tex:753`). -/
def example3JBSpan {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ) :
    hardyTrigSpan Circle →ₗ[ℂ] HardySpace Circle :=
  circleFlip.toLinearEquiv.toLinearMap.comp (example3OpBSpan hq1 τ)

/-- Definitional unfolding of `example3JBSpan`. -/
theorem example3JBSpan_def {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ) :
    example3JBSpan hq1 τ =
      circleFlip.toLinearEquiv.toLinearMap.comp (example3OpBSpan hq1 τ) := by rfl

/-- Almost-everywhere integral formula for `example3JBSpan hq1 τ f` on `Circle`
(`main.tex:753`). -/
theorem coeFn_example3JBSpan {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ)
    (f : hardyTrigSpan Circle) :
    ((example3JBSpan hq1 τ f : Lp ℂ 2 (TauCeti.haarProb Circle)) : Circle → ℂ)
        =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ ∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1,
        hardyPolyEval f ζ / (q - ζ * (z : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
  have hcoe : ((example3JBSpan hq1 τ f : HardySpace Circle) : Lp ℂ 2 (TauCeti.haarProb Circle)) =
      circleFlipL2 ((example3OpBSpan hq1 τ f : NegHardySpace Circle) :
        Lp ℂ 2 (TauCeti.haarProb Circle)) := by
    rw [example3JBSpan_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, coe_circleFlip]
  have hinv := (Measure.measurePreserving_inv
    (TauCeti.haarProb Circle)).quasiMeasurePreserving.ae_eq_comp (coeFn_example3OpBSpan hq1 τ f)
  filter_upwards [hcoe ▸ coeFn_circleFlipL2 _, hinv] with z hz1 hz2
  simp only [Function.comp_apply] at hz2
  rw [hz1, hz2, ← VectorMeasure.integral_const_mul]
  refine VectorMeasure.setIntegral_congr_fun fun ζ hζ ↦ ?_
  have h1 : q * star (z : ℂ) - ζ ≠ 0 := by
    have h := q_circle_mul_sub_ne_zero hq1 z⁻¹ hζ
    rwa [Circle.coe_inv_eq_conj, ← Complex.star_def] at h
  have h2 : q - ζ * (z : ℂ) ≠ 0 := q_sub_mul_circle_ne_zero hq1 z hζ
  rw [Circle.coe_inv_eq_conj, ← Complex.star_def, mul_div_assoc', div_eq_div_iff h1 h2,
    show (star (z : ℂ) * hardyPolyEval f ζ) * (q - ζ * (z : ℂ)) =
      hardyPolyEval f ζ * (q * star (z : ℂ) - ζ * ((z : ℂ) * star (z : ℂ))) by ring,
    circle_mul_star_ex3 z, mul_one]

/-- Matrix entries of `example3JBSpan hq1 τ`: `(1 / q) ^ (j + 1) * closedDiskMoment τ (k + j)`. -/
theorem inner_hardyBasis_example3JBSpan {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ)
    (j k : ℕ) :
    ⟪hardyBasis Circle (circlePosChar j),
        example3JBSpan hq1 τ
          ⟨hardyBasis Circle (circlePosChar k), hardyBasis_mem_hardyTrigSpan _⟩⟫_ℂ =
      (1 / q) ^ (j + 1) * closedDiskMoment τ (k + j) := by
  rw [example3JBSpan_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ← circleFlip_negBasis j, circleFlip.inner_map_map,
    inner_negHardyBasis_example3OpBSpan]

end SpanOperators

/-! ### 3. Boundedness Iff $\gamma \in \ell^2$, Norm Bound, Nuclearity, and Trace -/

section BoundedNuclearTrace

/-- **Example 3 boundedness equivalence for $\mathbf{B}$** (`main.tex:746`): for `1 < ‖q‖`,
`example3OpBSpan hq1 τ` extends to a bounded operator `HardySpace Circle →L[ℂ] NegHardySpace Circle`
iff `Memℓp (closedDiskMoment τ) 2`. -/
theorem example3OpB_extend_iff {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ) :
    (∃ B : HardySpace Circle →L[ℂ] NegHardySpace Circle,
        B.toLinearMap.comp (hardyTrigSpan Circle).subtype = example3OpBSpan hq1 τ) ↔
      Memℓp (closedDiskMoment τ) 2 := by
  have hν_ne : example3Nu q (posCharOfLeast zpowHom_one_isLeast_strictPosCone) ≠ 0 :=
    example3Nu_ne_zero hq1 _
  have hiff := thmBddNu_extend (isSemiCharacter_example3Nu q) zpowHom_one_isLeast_strictPosCone
    hν_ne (memℓp_example3Nu hq1) (isNuHankelOnSpan_example3OpBSpan hq1 τ)
  exact hiff.trans (memℓp_example3Symbol_iff τ)

/-- **Example 3 boundedness equivalence for $J\mathbf{B}$** (`main.tex:756`): for `1 < ‖q‖`,
`example3JBSpan hq1 τ` extends to a bounded operator `HardySpace Circle →L[ℂ] HardySpace Circle`
iff `Memℓp (closedDiskMoment τ) 2`. -/
theorem example3JB_extend_iff {q : ℂ} (hq1 : 1 < ‖q‖) (τ : ComplexMeasure ℂ) :
    (∃ T : HardySpace Circle →L[ℂ] HardySpace Circle,
        T.toLinearMap.comp (hardyTrigSpan Circle).subtype = example3JBSpan hq1 τ) ↔
      Memℓp (closedDiskMoment τ) 2 := by
  rw [← example3OpB_extend_iff hq1 τ]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨circleFlip.symm.toLinearIsometry.toContinuousLinearMap ∘L T, LinearMap.ext fun f ↦ ?_⟩
    have hf := LinearMap.congr_fun hT f
    change T f.1 = circleFlip (example3OpBSpan hq1 τ f) at hf
    change circleFlip.symm (T f.1) = example3OpBSpan hq1 τ f
    rw [hf, circleFlip.symm_apply_apply]
  · rintro ⟨B, hB⟩
    refine ⟨circleFlip.toLinearIsometry.toContinuousLinearMap ∘L B, LinearMap.ext fun f ↦ ?_⟩
    have hf := LinearMap.congr_fun hB f
    change B f.1 = example3OpBSpan hq1 τ f at hf
    change circleFlip (B f.1) = circleFlip (example3OpBSpan hq1 τ f)
    rw [hf]

/-- Bounded extension $\mathbf{B} : H^2(\mathbb{T}) \to H^2_-(\mathbb{T})$ when
`Memℓp (closedDiskMoment τ) 2`. -/
def example3OpB (q : ℂ) (τ : ComplexMeasure ℂ) (hq1 : 1 < ‖q‖)
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    HardySpace Circle →L[ℂ] NegHardySpace Circle :=
  nuHankelOfMemLp (memℓp_example3Nu hq1) ((memℓp_example3Symbol_iff τ).mpr hγ)

/-- Definitional unfolding of `example3OpB`. -/
theorem example3OpB_def (q : ℂ) (τ : ComplexMeasure ℂ) (hq1 : 1 < ‖q‖)
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    example3OpB q τ hq1 hγ =
      nuHankelOfMemLp (memℓp_example3Nu hq1) ((memℓp_example3Symbol_iff τ).mpr hγ) := by rfl

/-- Bounded extension $J\mathbf{B} : H^2(\mathbb{T}) \to H^2(\mathbb{T})$ when
`Memℓp (closedDiskMoment τ) 2`. -/
def example3JB (q : ℂ) (τ : ComplexMeasure ℂ) (hq1 : 1 < ‖q‖)
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    HardySpace Circle →L[ℂ] HardySpace Circle :=
  circleFlip.toLinearIsometry.toContinuousLinearMap ∘L example3OpB q τ hq1 hγ

/-- Definitional unfolding of `example3JB`. -/
theorem example3JB_def (q : ℂ) (τ : ComplexMeasure ℂ) (hq1 : 1 < ‖q‖)
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    example3JB q τ hq1 hγ =
      circleFlip.toLinearIsometry.toContinuousLinearMap ∘L example3OpB q τ hq1 hγ := by rfl

/-- `example3OpB` is `(example3Nu q)`-Hankel with symbol `example3Symbol τ`. -/
theorem isNuHankel_example3OpB {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    IsNuHankel (example3Nu q) (example3Symbol τ) (example3OpB q τ hq1 hγ) :=
  isNuHankel_nuHankelOfMemLp _ _

/-- `example3OpB` restricts on `hardyTrigSpan Circle` to `example3OpBSpan`. -/
theorem example3OpB_comp_subtype {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    (example3OpB q τ hq1 hγ).toLinearMap.comp (hardyTrigSpan Circle).subtype =
      example3OpBSpan hq1 τ := by
  refine (hardyTrigBasis Circle).ext fun χ ↦ ?_
  rw [hardyTrigBasis_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.subtype_apply]
  apply (negHardyBasis Circle).repr.injective; apply lp.ext; funext ξ
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    (isNuHankel_iff _ _ _).mp (isNuHankel_example3OpB hq1 hγ) χ ξ,
    (isNuHankelOnSpan_iff _ _ _).mp (isNuHankelOnSpan_example3OpBSpan hq1 τ) χ ξ]

/-- `example3JB` restricts on `hardyTrigSpan Circle` to `example3JBSpan`. -/
theorem example3JB_comp_subtype {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    (example3JB q τ hq1 hγ).toLinearMap.comp (hardyTrigSpan Circle).subtype =
      example3JBSpan hq1 τ := by
  ext1 f
  have hf := LinearMap.congr_fun (example3OpB_comp_subtype hq1 hγ) f
  change example3OpB q τ hq1 hγ f.1 = example3OpBSpan hq1 τ f at hf
  change circleFlip (example3OpB q τ hq1 hγ f.1) = circleFlip (example3OpBSpan hq1 τ f)
  rw [hf]

/-- Operator norm estimate (`normB`, `main.tex:748`):
`‖example3OpB q τ hq1 hγ‖ ≤ ‖γ‖_{ℓ²} / √(‖q‖ ^ 2 - 1)`. -/
theorem norm_example3OpB_le {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    ‖example3OpB q τ hq1 hγ‖ ≤
      ‖(⟨closedDiskMoment τ, hγ⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ / Real.sqrt (‖q‖ ^ 2 - 1) := by
  have hle := norm_nuHankelOfMemLp_le (memℓp_example3Nu hq1) ((memℓp_example3Symbol_iff τ).mpr hγ)
  rwa [norm_lp_example3Nu_strict hq1, norm_lp_example3Symbol τ hγ, mul_comm, ← div_eq_mul_inv] at
    hle

/-- `example3JB` has the same operator norm as `example3OpB`. -/
theorem norm_example3JB_eq {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    ‖example3JB q τ hq1 hγ‖ = ‖example3OpB q τ hq1 hγ‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (example3OpB q τ hq1 hγ)) fun f ↦ by
      change ‖circleFlip (example3OpB q τ hq1 hγ f)‖ ≤ _
      rw [circleFlip.norm_map]; exact (example3OpB q τ hq1 hγ).le_opNorm f)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (example3JB q τ hq1 hγ)) fun f ↦ by
      rw [← circleFlip.norm_map (example3OpB q τ hq1 hγ f)]
      exact (example3JB q τ hq1 hγ).le_opNorm f)

/-- Operator norm estimate for `example3JB` (`main.tex:756`):
`‖example3JB q τ hq1 hγ‖ ≤ ‖γ‖_{ℓ²} / √(‖q‖ ^ 2 - 1)`. -/
theorem norm_example3JB_le {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    ‖example3JB q τ hq1 hγ‖ ≤
      ‖(⟨closedDiskMoment τ, hγ⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ / Real.sqrt (‖q‖ ^ 2 - 1) :=
  (norm_example3JB_eq hq1 hγ).trans_le (norm_example3OpB_le hq1 hγ)

/-- `example3OpB` is nuclear in `TauCeti.nuclearOperators` (via Remark 2 subcritical $\nu$-Hankel
structure). -/
theorem example3OpB_mem_nuclearOperators {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    example3OpB q τ hq1 hγ ∈
      TauCeti.nuclearOperators ℂ (HardySpace Circle) (NegHardySpace Circle) := by
  have hq0 : 0 < ‖example3Nu q (posCharOfLeast zpowHom_one_isLeast_strictPosCone)‖ := by
    rw [posCharOfLeast_circle_eq_ex3, example3Nu_circlePosChar, pow_one, norm_div, norm_one]
    exact one_div_pos.mpr (zero_lt_one.trans hq1)
  have hq1' : ‖example3Nu q (posCharOfLeast zpowHom_one_isLeast_strictPosCone)‖ < 1 := by
    rw [posCharOfLeast_circle_eq_ex3, example3Nu_circlePosChar, pow_one, norm_div, norm_one,
      one_div]
    exact inv_lt_one_of_one_lt₀ hq1
  exact (remark2_nu_subcritical (isSemiCharacter_example3Nu q) (example3Nu_ne_zero hq1)
    zpowHom_one_isLeast_strictPosCone (isNuHankel_example3OpB hq1 hγ) hq0 hq1').2.2.2.2.2.1

/-- `example3JB` is nuclear in `TauCeti.nuclearOperators` (`main.tex:756`). -/
theorem example3JB_mem_nuclearOperators {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    example3JB q τ hq1 hγ ∈
      TauCeti.nuclearOperators ℂ (HardySpace Circle) (HardySpace Circle) :=
  TauCeti.comp_left_mem_nuclearOperators _ (example3OpB_mem_nuclearOperators hq1 hγ)

/-- Matrix entries of `example3JB` in `hardyBasis Circle`:
`(1 / q) ^ (j + 1) * closedDiskMoment τ (k + j)`. -/
theorem inner_hardyBasis_example3JB_hardyBasis {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) (j k : ℕ) :
    ⟪hardyBasis Circle (circlePosChar j),
        example3JB q τ hq1 hγ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
      (1 / q) ^ (j + 1) * closedDiskMoment τ (k + j) := by
  have hsub := LinearMap.congr_fun (example3JB_comp_subtype hq1 hγ)
    ⟨hardyBasis Circle (circlePosChar k), hardyBasis_mem_hardyTrigSpan _⟩
  change example3JB q τ hq1 hγ (hardyBasis Circle (circlePosChar k)) =
    example3JBSpan hq1 τ ⟨hardyBasis Circle (circlePosChar k), _⟩ at hsub
  rw [hsub, inner_hardyBasis_example3JBSpan]

/-- Trace formula (`main.tex:758`):
`(example3JB q τ hq1 hγ).operatorTrace = ∫ᵛ ζ in closedBall 0 1, (q - ζ ^ 2)⁻¹ ∂[mul ℝ ℂ; τ]`. -/
theorem operatorTrace_example3JB {q : ℂ} (hq1 : 1 < ‖q‖) {τ : ComplexMeasure ℂ}
    (hγ : Memℓp (closedDiskMoment τ) 2) :
    (example3JB q τ hq1 hγ).operatorTrace =
      ∫ᵛ ζ in Metric.closedBall (0 : ℂ) 1,
        (q - ζ ^ 2)⁻¹ ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq1)
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
        (example3JB_mem_nuclearOperators hq1 hγ)) (hardyBasis Circle),
    ← circlePosCharEquiv.tsum_eq]
  simp_rw [circlePosCharEquiv_apply, inner_hardyBasis_example3JB_hardyBasis,
    show ∀ k : ℕ, k + k = 2 * k from fun k ↦ by omega]
  have hsum := hasSum_closedBall_geom hq1 τ 0 2 1 norm_one.le (1 / q)
  have hterm : (fun k : ℕ ↦ (1 / q) ^ (k + 1) * closedDiskMoment τ (2 * k)) =
      fun k : ℕ ↦ (1 / q * (1 / q) ^ k) * closedDiskMoment τ (0 + 2 * k) := funext fun k ↦ by
    rw [zero_add, pow_succ']
  have hintegrand :
      (fun ζ : ℂ ↦ (1 / q) * ζ ^ 0 / (1 - (1 / q) * ζ ^ 2)) = fun ζ : ℂ ↦ (q - ζ ^ 2)⁻¹ :=
    funext fun ζ ↦ by rw [pow_zero, mul_one]; field_simp [hq0]
  rw [hterm]
  rw [hintegrand] at hsum
  exact hsum.tsum_eq

end BoundedNuclearTrace

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness for Example 3 using `q = 2` (`1 < ‖2‖`) and
`τ = VectorMeasure.dirac (1 / 2 : ℂ) (1 : ℂ)`: `γ ∈ ℓ^2`, `example3JB` is nuclear and nonzero,
and its operator trace equals `(2 - (1 / 2) ^ 2)⁻¹ = 4 / 7`. -/
theorem example3_nonvacuity_witness :
    let q : ℂ := 2
    let τ : ComplexMeasure ℂ := VectorMeasure.dirac (1 / 2 : ℂ) (1 : ℂ)
    have hq1 : 1 < ‖q‖ := by norm_num [q]
    ∃ hγ : Memℓp (closedDiskMoment τ) 2,
      example3JB q τ hq1 hγ ∈
        TauCeti.nuclearOperators ℂ (HardySpace Circle) (HardySpace Circle) ∧
      (example3JB q τ hq1 hγ).operatorTrace = (4 / 7 : ℂ) ∧
      example3JB q τ hq1 hγ ≠ 0 := by
  intro q τ hq1
  have hmom : ∀ n : ℕ, closedDiskMoment τ n = (1 / 2 : ℂ) ^ n := fun n ↦ by
    classical
    have hmem : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; norm_num
    rw [closedDiskMoment_def, VectorMeasure.setIntegral_dirac measurableSet_closedBall,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ContinuousLinearMap.mul_apply', mul_one]
  have hγ : Memℓp (closedDiskMoment τ) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hmom, norm_pow]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (‖(1 / 2 : ℂ)‖) ^ 2 < 1)).congr
      fun n ↦ by rw [← pow_mul, mul_comm 2 n, pow_mul]
  refine ⟨hγ, example3JB_mem_nuclearOperators hq1 hγ, ?_, fun h0 ↦ ?_⟩
  · classical
    have hmem : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; norm_num
    rw [operatorTrace_example3JB hq1 hγ,
      VectorMeasure.setIntegral_dirac measurableSet_closedBall,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ContinuousLinearMap.mul_apply', mul_one]
    dsimp only [q]; norm_num
  · have htr := operatorTrace_example3JB hq1 hγ
    have h47 : (example3JB q τ hq1 hγ).operatorTrace = 4 / 7 := by
      classical
      have hmem : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]; norm_num
      rw [htr, VectorMeasure.setIntegral_dirac measurableSet_closedBall,
        ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ContinuousLinearMap.mul_apply', mul_one]
      dsimp only [q]; norm_num
    have hzero : (example3JB q τ hq1 hγ).operatorTrace = 0 := by rw [h0]; simp
    rw [hzero] at h47
    norm_num at h47

end NonVacuity

end Papers.arxiv_2208_06215

end
