module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wnuk, "A Short Note on Compact
   Embeddings of Reproducing Kernel Hilbert Spaces in $L^2$ and Infinite-variate Function
   Approximation", arXiv:2206.07432, https://arxiv.org/abs/2206.07432. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2206_07432.Defs

import Mathlib.Analysis.PSeries
import Papers.arxiv_2206_07432.CompactOperator
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Weighted Sequence Reproducing Kernel Hilbert Spaces and Non-Product-$L^2$ Benchmarks

Formalization of the weighted sequence space example on $\mathbb{N}_+$ (`PNat`) showing that when
the reproducing kernel fails to lie in $L^2(\Omega \times \Omega, \mu \otimes \mu)$ (and even when
its diagonal trace is infinite), the canonical identity embedding $S : \ell^2(\nu) \to \ell^2(\mu)$
may be either non-compact or compact:

1. **Weighted counting measures and $\ell^2(\nu)$ RKHS on `ℕ+`**: `weightedCountMeasure`,
   `diagonalKernel`, `WeightedEll2`, linear isometric equivalences with `lp (fun _ : ℕ+ ↦ ℝ) 2`
   (`weightedEll2EquivLp`) and `Lp ℝ 2 (weightedCountMeasure ν)` (`weightedEll2EquivL2Measure`),
   weighted series characterizations of membership, norm, and inner product, separability, and
   infinite-dimensionality.
2. **Exact characterizations of product-$L^2$ kernel membership, boundedness, and compactness**:
   `memLp_diagonalKernel_prod_iff`, `integrable_scalarKernel_diag_weightedEll2_iff`,
   `forall_memLp_weightedEll2_iff_bddAbove`, `exists_clm_weightedEll2_iff_bddAbove`,
   `norm_sq_rkhsToL2CLM_weightedEll2`, `isCompactOperator_weightedEll2_iff_tendsto_cofinite`, and
   `isCompactOperator_weightedEll2_iff_tendsto_atTop`.
3. **Concrete benchmark witnesses**: equal weights $\nu = \mu$ giving a bounded non-compact
   embedding (`not_isCompactOperator_weightedEll2_self`, `not_memLp_diagonalKernel_self_prod`), and
   logarithmically separated finite-measure weights $\mu_i = 1 / i^2$,
   $\nu_i = \log(i + 1) / i^2$ giving a compact embedding whose kernel is neither product-$L^2$
   (`not_memLp_diagonalKernel_logInvSqWeight_prod`) nor trace-integrable
   (`not_integrable_diagonalKernel_diag_logInvSqWeight`).

## Main declarations

* `weightedCountMeasure`, `weightedCountMeasure_singleton`,
  `instSigmaFiniteWeightedCountMeasure`, `isFiniteMeasure_weightedCountMeasure`,
  `integrable_weightedCountMeasure_iff`, `memLp_two_weightedCountMeasure_iff`
* `diagonalKernel`, `posSemidef_diagonalKernel`, `WeightedEll2`, `scalarKernel_weightedEll2`,
  `weightedEll2EquivLp`, `weightedEll2EquivL2Measure`, `norm_sq_weightedEll2`,
  `exists_coe_weightedEll2_eq_iff`, `separableSpace_weightedEll2`,
  `not_finiteDimensional_weightedEll2`, `separableSpace_l2_weightedCountMeasure`,
  `not_finiteDimensional_l2_weightedCountMeasure`
* `memLp_diagonalKernel_prod_iff`, `memLp_scalarKernel_weightedEll2_prod_iff`,
  `integrable_scalarKernel_diag_weightedEll2_iff`, `forall_memLp_weightedEll2_iff_bddAbove`,
  `exists_clm_weightedEll2_iff_bddAbove`, `norm_sq_rkhsToL2CLM_weightedEll2`,
  `isCompactOperator_weightedEll2_iff_tendsto_cofinite`,
  `isCompactOperator_weightedEll2_iff_tendsto_atTop`
* `not_isCompactOperator_weightedEll2_self`, `not_memLp_diagonalKernel_self_prod`, `invSqWeight`,
  `logInvSqWeight`, `summable_invSqWeight`, `summable_logInvSqWeight`,
  `tendsto_invSqWeight_div_logInvSqWeight`, `memLp_logInvSqWeight`,
  `isCompactOperator_logInvSqWeight`, `not_summable_sq_invSqWeight_div_logInvSqWeight`,
  `not_memLp_diagonalKernel_logInvSqWeight_prod`,
  `not_integrable_diagonalKernel_diag_logInvSqWeight`

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 1, separability and infinite-dimensionality standing assumptions (line 151) and
    infinite-trace compact embeddings violating Eq. (2) (lines 162–166):
    `separableSpace_weightedEll2`, `not_finiteDimensional_weightedEll2`,
    `separableSpace_l2_weightedCountMeasure`, `not_finiteDimensional_l2_weightedCountMeasure`,
    `integrable_scalarKernel_diag_weightedEll2_iff`,
    `not_integrable_diagonalKernel_diag_logInvSqWeight`.
  - Section 1.1, weighted sequence space example (lines 314–331): `weightedCountMeasure`,
    `diagonalKernel`, `WeightedEll2`, `memLp_diagonalKernel_prod_iff`,
    `forall_memLp_weightedEll2_iff_bddAbove`, `exists_clm_weightedEll2_iff_bddAbove`,
    `norm_sq_rkhsToL2CLM_weightedEll2`, `isCompactOperator_weightedEll2_iff_tendsto_cofinite`,
    `isCompactOperator_weightedEll2_iff_tendsto_atTop`, `not_isCompactOperator_weightedEll2_self`,
    `invSqWeight`, `logInvSqWeight`, `isCompactOperator_logInvSqWeight`,
    `not_memLp_diagonalKernel_logInvSqWeight_prod`.

## Formalization notes

* In the third itemized criterion of the weighted-sequence example (line 323),
  $\lim_{n \to \infty} \frac{\mu_i}{\nu_i} = 0$ has a typographical limit-variable mismatch for
  $\lim_{i \to \infty} \frac{\mu_i}{\nu_i} = 0$ (as written on line 327).
-/

public section

namespace Papers.arxiv_2206_07432

open Bornology Filter MeasureTheory RKHS Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology lp

/-! ### 1. Weighted Counting Measure on `ℕ+` -/

section WeightedMeasure

/-- Discrete measurable space structure on `ℕ+`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Singletons are measurable in the discrete measurable space on `ℕ+`. -/
scoped instance instMeasurableSingletonClassPNat : MeasurableSingletonClass ℕ+ := ⟨fun _ ↦ trivial⟩

/-- Weighted counting measure $\sum_{i \in \mathbb{N}_+} w_i \delta_i$ on `ℕ+`, defined with
density `i ↦ ENNReal.ofReal (w i)` relative to counting measure. -/
noncomputable def weightedCountMeasure (w : ℕ+ → ℝ) : Measure ℕ+ :=
  Measure.count.withDensity (fun i : ℕ+ ↦ ENNReal.ofReal (w i))

/-- Explicit unfolding equation for `weightedCountMeasure`. -/
theorem weightedCountMeasure_def (w : ℕ+ → ℝ) :
    weightedCountMeasure w = Measure.count.withDensity (fun i : ℕ+ ↦ ENNReal.ofReal (w i)) := by
  rfl

/-- Evaluating `weightedCountMeasure w` on a singleton `{i}` gives `ENNReal.ofReal (w i)`. -/
@[simp, grind =]
theorem weightedCountMeasure_singleton (w : ℕ+ → ℝ) (i : ℕ+) :
    weightedCountMeasure w {i} = ENNReal.ofReal (w i) := by
  rw [weightedCountMeasure_def, withDensity_apply _ (MeasurableSet.singleton i),
    Measure.restrict_singleton, Measure.count_singleton, one_smul,
    lintegral_dirac' _ Measurable.of_discrete]

/-- Every weighted counting measure `weightedCountMeasure w` on `ℕ+` is $\sigma$-finite. -/
instance instSigmaFiniteWeightedCountMeasure (w : ℕ+ → ℝ) :
    SigmaFinite (weightedCountMeasure w) := by
  rw [weightedCountMeasure_def]; infer_instance

/-- Total mass of `weightedCountMeasure w` for a nonnegative summable weight sequence `w`. -/
theorem weightedCountMeasure_univ {w : ℕ+ → ℝ} (hw_nonneg : ∀ i : ℕ+, 0 ≤ w i)
    (hw_sum : Summable w) :
    weightedCountMeasure w univ = ENNReal.ofReal (∑' i : ℕ+, w i) := by
  rw [weightedCountMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum]

/-- When `w : ℕ+ → ℝ` is nonnegative and summable, `weightedCountMeasure w` is a finite measure. -/
theorem isFiniteMeasure_weightedCountMeasure {w : ℕ+ → ℝ} (hw_nonneg : ∀ i : ℕ+, 0 ≤ w i)
    (hw_sum : Summable w) : IsFiniteMeasure (weightedCountMeasure w) :=
  ⟨by rw [weightedCountMeasure_univ hw_nonneg hw_sum]; exact ENNReal.ofReal_lt_top⟩

private lemma lintegral_weightedCountMeasure (w : ℕ+ → ℝ) (f : ℕ+ → ℝ≥0∞) :
    ∫⁻ i, f i ∂weightedCountMeasure w = ∑' i : ℕ+, ENNReal.ofReal (w i) * f i := by
  rw [weightedCountMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
    lintegral_count]
  rfl

/-- Under strictly positive weights `∀ i, 0 < w i`, a property holds `weightedCountMeasure w`-almost
everywhere if and only if it holds at every `i : ℕ+`. -/
theorem ae_weightedCountMeasure_iff {w : ℕ+ → ℝ} (hw : ∀ i : ℕ+, 0 < w i) {P : ℕ+ → Prop} :
    (∀ᵐ i ∂weightedCountMeasure w, P i) ↔ ∀ i : ℕ+, P i := by
  refine ⟨fun h i ↦ ?_, Eventually.of_forall⟩
  by_contra hni
  have hle : weightedCountMeasure w {i} ≤ weightedCountMeasure w {x : ℕ+ | ¬ P x} :=
    measure_mono (singleton_subset_iff.mpr hni)
  rw [ae_iff.mp h, weightedCountMeasure_singleton, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hle
  exact (hw i).not_ge hle

/-- Under strictly positive weights `∀ i, 0 < w i`, two functions are equal
`weightedCountMeasure w`-almost everywhere if and only if they are equal everywhere on `ℕ+`. -/
theorem ae_eq_weightedCountMeasure_iff {w : ℕ+ → ℝ} (hw : ∀ i : ℕ+, 0 < w i) {f g : ℕ+ → ℝ} :
    f =ᵐ[weightedCountMeasure w] g ↔ f = g :=
  (ae_weightedCountMeasure_iff hw).trans funext_iff.symm

private lemma tsum_ofReal_lt_top_iff_summable {α : Type*} {f : α → ℝ} (hf : ∀ a : α, 0 ≤ f a) :
    (∑' a : α, ENNReal.ofReal (f a)) < ⊤ ↔ Summable f := by
  rw [lt_top_iff_ne_top]
  refine ⟨fun hne ↦ (ENNReal.summable_toReal hne).congr fun a ↦ ENNReal.toReal_ofReal (hf a),
    fun hsum ↦ ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum]
  exact ENNReal.ofReal_ne_top

/-- For nonnegative weights `w : ℕ+ → ℝ`, a function `g : ℕ+ → ℝ` is integrable with respect to
`weightedCountMeasure w` if and only if `∑' i, |g i| * w i` is summable. -/
theorem integrable_weightedCountMeasure_iff {w : ℕ+ → ℝ} (hw : ∀ i : ℕ+, 0 ≤ w i)
    {g : ℕ+ → ℝ} :
    Integrable g (weightedCountMeasure w) ↔ Summable (fun i : ℕ+ ↦ |g i| * w i) := by
  rw [Integrable, and_iff_right Measurable.of_discrete.aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm, lintegral_weightedCountMeasure]
  have hterm : (fun i : ℕ+ ↦ ENNReal.ofReal (w i) * ‖g i‖ₑ) =
      fun i : ℕ+ ↦ ENNReal.ofReal (|g i| * w i) :=
    funext fun i ↦ by rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hw i), mul_comm]
  rw [hterm]
  exact tsum_ofReal_lt_top_iff_summable fun i ↦ mul_nonneg (abs_nonneg _) (hw i)

/-- For nonnegative weights `w : ℕ+ → ℝ`, a function `g : ℕ+ → ℝ` belongs to
`MemLp · 2 (weightedCountMeasure w)` if and only if `∑' i, (g i) ^ 2 * w i` is summable. -/
theorem memLp_two_weightedCountMeasure_iff {w : ℕ+ → ℝ} (hw : ∀ i : ℕ+, 0 ≤ w i)
    {g : ℕ+ → ℝ} :
    MemLp g 2 (weightedCountMeasure w) ↔ Summable (fun i : ℕ+ ↦ (g i) ^ 2 * w i) := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable,
    integrable_weightedCountMeasure_iff hw]
  exact summable_congr fun i ↦ by rw [abs_of_nonneg (sq_nonneg _)]

private lemma norm_sq_toLp_weightedCountMeasure {w : ℕ+ → ℝ} (hw : ∀ i : ℕ+, 0 ≤ w i)
    {g : ℕ+ → ℝ} (hg : MemLp g 2 (weightedCountMeasure w)) :
    ‖hg.toLp g‖ ^ 2 = ∑' i : ℕ+, (g i) ^ 2 * w i := by
  have hint : Integrable (fun i : ℕ+ ↦ (g i) ^ 2) (weightedCountMeasure w) := hg.integrable_sq
  have hsum : Summable (fun i : ℕ+ ↦ (g i) ^ 2 * w i) :=
    (memLp_two_weightedCountMeasure_iff hw).mp hg
  have hnorm : ‖hg.toLp g‖ ^ 2 = ∫ i, (g i) ^ 2 ∂weightedCountMeasure w := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with i hi
    rw [hi, RCLike.inner_apply, conj_trivial, sq]
  have hofReal : ENNReal.ofReal (∫ i, (g i) ^ 2 ∂weightedCountMeasure w) =
      ENNReal.ofReal (∑' i : ℕ+, (g i) ^ 2 * w i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun i ↦ sq_nonneg (g i)),
      lintegral_weightedCountMeasure,
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (sq_nonneg _) (hw i)) hsum]
    exact tsum_congr fun i ↦ by rw [← ENNReal.ofReal_mul (hw i), mul_comm]
  rw [hnorm, ← ENNReal.toReal_ofReal (integral_nonneg fun i ↦ sq_nonneg (g i)), hofReal,
    ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ mul_nonneg (sq_nonneg _) (hw i))]

end WeightedMeasure

/-! ### 2. Diagonal Kernel and Genuine Weighted $\ell^2(\nu)$ RKHS on `ℕ+` -/

section WeightedEll2

/-- Diagonal kernel $k(i, j) = \delta_{i, j} / \nu_i$ on `ℕ+` associated with a weight sequence
`ν : ℕ+ → ℝ`. -/
noncomputable def diagonalKernel (ν : ℕ+ → ℝ) (i j : ℕ+) : ℝ :=
  if i = j then (ν i)⁻¹ else 0

/-- Explicit unfolding equation for `diagonalKernel`. -/
theorem diagonalKernel_def (ν : ℕ+ → ℝ) (i j : ℕ+) :
    diagonalKernel ν i j = if i = j then (ν i)⁻¹ else 0 := by rfl

/-- Diagonal evaluation `diagonalKernel ν i i = (ν i)⁻¹`. -/
@[simp, grind =]
theorem diagonalKernel_self (ν : ℕ+ → ℝ) (i : ℕ+) : diagonalKernel ν i i = (ν i)⁻¹ := by
  simp [diagonalKernel_def]

/-- Off-diagonal vanishing `diagonalKernel ν i j = 0` for `i ≠ j`. -/
theorem diagonalKernel_of_ne (ν : ℕ+ → ℝ) {i j : ℕ+} (hij : i ≠ j) :
    diagonalKernel ν i j = 0 := by
  simp [diagonalKernel_def, hij]

/-- Symmetry of `diagonalKernel`. -/
theorem diagonalKernel_symm (ν : ℕ+ → ℝ) (i j : ℕ+) :
    diagonalKernel ν i j = diagonalKernel ν j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [diagonalKernel_of_ne ν hij, diagonalKernel_of_ne ν (Ne.symm hij)]

private noncomputable def diagonalFeature (ν : ℕ+ → ℝ) (i : ℕ+) : lp (fun _ : ℕ+ ↦ ℝ) 2 :=
  lp.single 2 i ((Real.sqrt (ν i))⁻¹)

private lemma inner_diagonalFeature {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) (i j : ℕ+) :
    ⟪diagonalFeature ν i, diagonalFeature ν j⟫_ℝ = diagonalKernel ν i j := by
  rw [diagonalFeature, diagonalFeature, lp.inner_single_left]
  by_cases hij : i = j
  · subst hij
    rw [lp.single_apply_self, diagonalKernel_self, RCLike.inner_apply, conj_trivial,
      ← mul_inv, Real.mul_self_sqrt (hν i).le]
  · rw [lp.single_apply_ne 2 j _ hij, inner_zero_right, diagonalKernel_of_ne ν hij]

private lemma dense_span_diagonalFeature {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) :
    (Submodule.span ℝ (range (diagonalFeature ν))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hsingle_mem : ∀ (i : ℕ+) (c : ℝ),
      lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i c ∈ Submodule.span ℝ (range (diagonalFeature ν)) := by
    intro i c
    have hpos : 0 < Real.sqrt (ν i) := Real.sqrt_pos.mpr (hν i)
    have heq : lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i c =
        (c * Real.sqrt (ν i)) • diagonalFeature ν i := by
      rw [diagonalFeature, ← lp.single_smul, smul_eq_mul, mul_assoc,
        mul_inv_cancel₀ hpos.ne', mul_one]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num) u)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦ hsingle_mem i (u i))

/-- Positive semidefiniteness of `diagonalKernel ν` for strictly positive weights `ν : ℕ+ → ℝ`. -/
theorem posSemidef_diagonalKernel {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) :
    Matrix.PosSemidef (diagonalKernel ν) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun i j ↦ by rw [star_trivial, diagonalKernel_symm], fun {ι} _ v c ↦ ?_⟩
  have hsum : (∑ i : ι, ∑ j : ι, star (c i) * diagonalKernel ν (v i) (v j) * c j) =
      ‖∑ i : ι, c i • diagonalFeature ν (v i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_diagonalFeature hν, star_trivial]
    ring
  rw [hsum]
  exact sq_nonneg _

/-- Genuine weighted sequence reproducing kernel Hilbert space $\ell^2(\nu) = H(k)$ on `ℕ+`
realized as the Kolmogorov space of `diagonalKernel ν` for strictly positive weights `ν`. -/
noncomputable abbrev WeightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) :=
  (posSemidef_diagonalKernel hν).KolmogorovSpace

/-- Scalar reproducing kernel of `WeightedEll2 hν`:
`scalarKernel (WeightedEll2 hν) i j = if i = j then (ν i)⁻¹ else 0`. -/
theorem scalarKernel_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) (i j : ℕ+) :
    scalarKernel (WeightedEll2 hν) i j = if i = j then (ν i)⁻¹ else 0 := by
  rw [scalarKernel_kolmogorovSpace, diagonalKernel_def]

private lemma inner_kerFun_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) (i j : ℕ+) :
    ⟪RKHS.kerFun (WeightedEll2 hν) i 1, RKHS.kerFun (WeightedEll2 hν) j 1⟫_ℝ =
      diagonalKernel ν i j := by
  rw [inner_kerFun_one, kerFun_one_apply, scalarKernel_kolmogorovSpace, diagonalKernel_symm]

private lemma dense_span_kerFun_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) :
    (Submodule.span ℝ (range fun i : ℕ+ ↦ RKHS.kerFun (WeightedEll2 hν) i 1)).topologicalClosure =
      ⊤ := by
  have hspan :
      Submodule.span ℝ {y | ∃ (i : ℕ+) (z : ℝ), RKHS.kerFun (WeightedEll2 hν) i z = y} =
        Submodule.span ℝ (range fun i : ℕ+ ↦ RKHS.kerFun (WeightedEll2 hν) i 1) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, z, rfl⟩
      have hz : RKHS.kerFun (WeightedEll2 hν) i z = z • RKHS.kerFun (WeightedEll2 hν) i 1 := by
        simpa using (RKHS.kerFun (WeightedEll2 hν) i).map_smul z (1 : ℝ)
      rw [hz]
      exact Submodule.smul_mem _ z (Submodule.subset_span (mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, 1, rfl⟩
  have hdense := RKHS.kerFun_dense (H := WeightedEll2 hν)
  rwa [hspan] at hdense

/-- Canonical linear isometric equivalence between `WeightedEll2 hν` and unweighted
`lp (fun _ : ℕ+ ↦ ℝ) 2`, acting coordinatewise by `f ↦ (i ↦ f i * √(ν i))`. -/
noncomputable def weightedEll2EquivLp {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) :
    WeightedEll2 hν ≃ₗᵢ[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2 :=
  ((posSemidef_diagonalKernel hν).kolmogorovEquiv
      (fun i : ℕ+ ↦ RKHS.kerFun (WeightedEll2 hν) i 1)
      (inner_kerFun_weightedEll2 hν) (dense_span_kerFun_weightedEll2 hν)).symm.trans
    ((posSemidef_diagonalKernel hν).kolmogorovEquiv (diagonalFeature ν)
      (inner_diagonalFeature hν) (dense_span_diagonalFeature hν))

@[simp, grind =]
theorem weightedEll2EquivLp_apply {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) (f : WeightedEll2 hν)
    (i : ℕ+) :
    weightedEll2EquivLp hν f i = f i * Real.sqrt (ν i) := by
  have hpos : 0 < Real.sqrt (ν i) := Real.sqrt_pos.mpr (hν i)
  let e₁ := (posSemidef_diagonalKernel hν).kolmogorovEquiv
    (fun j : ℕ+ ↦ RKHS.kerFun (WeightedEll2 hν) j 1)
    (inner_kerFun_weightedEll2 hν) (dense_span_kerFun_weightedEll2 hν)
  let e₂ := (posSemidef_diagonalKernel hν).kolmogorovEquiv (diagonalFeature ν)
    (inner_diagonalFeature hν) (dense_span_diagonalFeature hν)
  have he₁ : e₁ ((posSemidef_diagonalKernel hν).kolmogorovFeature i) =
      RKHS.kerFun (WeightedEll2 hν) i 1 :=
    (posSemidef_diagonalKernel hν).kolmogorovEquiv_apply _ _ _ i
  have he₂ : e₂ ((posSemidef_diagonalKernel hν).kolmogorovFeature i) = diagonalFeature ν i :=
    (posSemidef_diagonalKernel hν).kolmogorovEquiv_apply _ _ _ i
  have hfeat : weightedEll2EquivLp hν (RKHS.kerFun (WeightedEll2 hν) i 1) =
      diagonalFeature ν i := by
    change e₂ (e₁.symm (RKHS.kerFun (WeightedEll2 hν) i 1)) = diagonalFeature ν i
    rw [← he₁, LinearIsometryEquiv.symm_apply_apply, he₂]
  have hinner : ⟪weightedEll2EquivLp hν f, diagonalFeature ν i⟫_ℝ = f i := by
    rw [← hfeat, LinearIsometryEquiv.inner_map_map, inner_kerFun_one]
  rw [diagonalFeature, lp.inner_single_right, RCLike.inner_apply, conj_trivial] at hinner
  have hne : Real.sqrt (ν i) ≠ 0 := hpos.ne'
  calc
    weightedEll2EquivLp hν f i
      = ((Real.sqrt (ν i))⁻¹ * weightedEll2EquivLp hν f i) * Real.sqrt (ν i) := by field_simp
    _ = f i * Real.sqrt (ν i) := by rw [hinner]

@[simp, grind =]
theorem weightedEll2EquivLp_symm_apply {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i)
    (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (i : ℕ+) :
    (weightedEll2EquivLp hν).symm u i = u i / Real.sqrt (ν i) := by
  have hpos : 0 < Real.sqrt (ν i) := Real.sqrt_pos.mpr (hν i)
  have happ := weightedEll2EquivLp_apply hν ((weightedEll2EquivLp hν).symm u) i
  rw [LinearIsometryEquiv.apply_symm_apply] at happ
  exact (eq_div_iff hpos.ne').mpr happ.symm

/-- Every `f : WeightedEll2 hν` has summable weighted square series `∑' i, (f i) ^ 2 * ν i`. -/
theorem summable_sq_mul_of_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i)
    (f : WeightedEll2 hν) :
    Summable (fun i : ℕ+ ↦ (f i) ^ 2 * ν i) := by
  have hlp := (lp.memℓp (weightedEll2EquivLp hν f)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine hlp.congr fun i ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, weightedEll2EquivLp_apply, Real.norm_eq_abs, sq_abs,
    mul_pow, Real.sq_sqrt (hν i).le]

/-- Squared norm formula on `WeightedEll2 hν`: `‖f‖ ^ 2 = ∑' i : ℕ+, (f i) ^ 2 * ν i`. -/
theorem norm_sq_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) (f : WeightedEll2 hν) :
    ‖f‖ ^ 2 = ∑' i : ℕ+, (f i) ^ 2 * ν i := by
  rw [← (weightedEll2EquivLp hν).norm_map f]
  have hrpow := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (weightedEll2EquivLp hν f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hrpow
  rw [hrpow]
  exact tsum_congr fun i ↦ by
    rw [weightedEll2EquivLp_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hν i).le]

/-- Inner product formula on `WeightedEll2 hν`: `⟪f, g⟫_ℝ = ∑' i : ℕ+, f i * g i * ν i`. -/
theorem inner_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) (f g : WeightedEll2 hν) :
    ⟪f, g⟫_ℝ = ∑' i : ℕ+, f i * g i * ν i := by
  rw [← (weightedEll2EquivLp hν).inner_map_map f g, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [weightedEll2EquivLp_apply, weightedEll2EquivLp_apply, RCLike.inner_apply, conj_trivial]
  calc
    g i * Real.sqrt (ν i) * (f i * Real.sqrt (ν i))
      = f i * g i * (Real.sqrt (ν i) * Real.sqrt (ν i)) := by ring
    _ = f i * g i * ν i := by rw [Real.mul_self_sqrt (hν i).le]

/-- Pointwise membership characterization of `WeightedEll2 hν`: a sequence `g : ℕ+ → ℝ` is the
underlying function of an element of `WeightedEll2 hν` if and only if `∑' i, (g i) ^ 2 * ν i` is
summable. -/
theorem exists_coe_weightedEll2_eq_iff {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) (g : ℕ+ → ℝ) :
    (∃ f : WeightedEll2 hν, ⇑f = g) ↔ Summable (fun i : ℕ+ ↦ (g i) ^ 2 * ν i) := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ summable_sq_mul_of_weightedEll2 hν f, fun hg ↦ ?_⟩
  have hmem : Memℓp (fun i : ℕ+ ↦ g i * Real.sqrt (ν i)) 2 :=
    memℓp_gen (hg.congr fun i ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (hν i).le])
  refine ⟨(weightedEll2EquivLp hν).symm ⟨fun i ↦ g i * Real.sqrt (ν i), hmem⟩, funext fun i ↦ ?_⟩
  rw [weightedEll2EquivLp_symm_apply]
  exact mul_div_cancel_right₀ (g i) (Real.sqrt_pos.mpr (hν i)).ne'

/-- Every `f : WeightedEll2 hν` belongs to `MemLp · 2 (weightedCountMeasure ν)`. -/
theorem memLp_self_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) (f : WeightedEll2 hν) :
    MemLp (⇑f) 2 (weightedCountMeasure ν) :=
  (memLp_two_weightedCountMeasure_iff fun i ↦ (hν i).le).mpr
    (summable_sq_mul_of_weightedEll2 hν f)

/-- Canonical linear isometric equivalence between the reproducing kernel Hilbert space
`WeightedEll2 hν` and `Lp ℝ 2 (weightedCountMeasure ν)` preserving pointwise evaluation everywhere
on `ℕ+`. -/
noncomputable def weightedEll2EquivL2Measure {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) :
    WeightedEll2 hν ≃ₗᵢ[ℝ] Lp ℝ 2 (weightedCountMeasure ν) := by
  let L : WeightedEll2 hν →ₗᵢ[ℝ] Lp ℝ 2 (weightedCountMeasure ν) :=
    { toLinearMap := (rkhsToL2CLM (memLp_self_weightedEll2 hν)).toLinearMap
      norm_map' := fun f ↦ sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp <| by
        rw [ContinuousLinearMap.coe_coe, rkhsToL2CLM_apply_eq_toLp,
          norm_sq_toLp_weightedCountMeasure (fun i ↦ (hν i).le), norm_sq_weightedEll2 hν] }
  refine LinearIsometryEquiv.ofSurjective L fun F ↦ ?_
  obtain ⟨f, hf⟩ := (exists_coe_weightedEll2_eq_iff hν ⇑F).mpr
    ((memLp_two_weightedCountMeasure_iff fun i ↦ (hν i).le).mp (Lp.memLp F))
  refine ⟨f, Lp.ext <| (ae_eq_weightedCountMeasure_iff hν).mpr ?_⟩
  exact ((ae_eq_weightedCountMeasure_iff hν).mp
    (coeFn_rkhsToL2CLM (memLp_self_weightedEll2 hν) f)).trans hf

@[simp, grind =]
theorem weightedEll2EquivL2Measure_apply_coeFn {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i)
    (f : WeightedEll2 hν) (i : ℕ+) :
    (weightedEll2EquivL2Measure hν f : ℕ+ → ℝ) i = f i :=
  congr_fun ((ae_eq_weightedCountMeasure_iff hν).mp
    (coeFn_rkhsToL2CLM (memLp_self_weightedEll2 hν) f)) i

@[simp, grind =]
theorem weightedEll2EquivL2Measure_symm_apply {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i)
    (F : Lp ℝ 2 (weightedCountMeasure ν)) (i : ℕ+) :
    (weightedEll2EquivL2Measure hν).symm F i = (F : ℕ+ → ℝ) i := by
  have happ := weightedEll2EquivL2Measure_apply_coeFn hν
    ((weightedEll2EquivL2Measure hν).symm F) i
  rw [LinearIsometryEquiv.apply_symm_apply] at happ
  exact happ.symm

/-- `WeightedEll2 hν` is separable for every strictly positive weight sequence `ν : ℕ+ → ℝ`. -/
theorem separableSpace_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) :
    SeparableSpace (WeightedEll2 hν) := by
  have : SeparableSpace (lp (fun _ : ℕ+ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  exact (weightedEll2EquivLp hν).symm.toHomeomorph.isQuotientMap.separableSpace

/-- `WeightedEll2 hν` is infinite-dimensional over `ℝ` for every strictly positive weight sequence
`ν : ℕ+ → ℝ`. -/
theorem not_finiteDimensional_weightedEll2 {ν : ℕ+ → ℝ} (hν : ∀ i : ℕ+, 0 < ν i) :
    ¬ FiniteDimensional ℝ (WeightedEll2 hν) := by
  intro hfin
  have : FiniteDimensional ℝ (lp (fun _ : ℕ+ ↦ ℝ) 2) :=
    Module.Finite.equiv (weightedEll2EquivLp hν).toLinearEquiv
  have : Finite ℕ+ := (lp.linearIndependent_single_one (ι := ℕ+) (𝕜 := ℝ) (p := 2)).finite
  exact not_finite ℕ+

/-- `Lp ℝ 2 (weightedCountMeasure μ)` is separable for every strictly positive weight sequence
`μ : ℕ+ → ℝ`. -/
theorem separableSpace_l2_weightedCountMeasure {μ : ℕ+ → ℝ} (hμ : ∀ i : ℕ+, 0 < μ i) :
    SeparableSpace (Lp ℝ 2 (weightedCountMeasure μ)) := by
  have : SeparableSpace (WeightedEll2 hμ) := separableSpace_weightedEll2 hμ
  exact (weightedEll2EquivL2Measure hμ).toHomeomorph.isQuotientMap.separableSpace

/-- `Lp ℝ 2 (weightedCountMeasure μ)` is infinite-dimensional over `ℝ` for every strictly positive
weight sequence `μ : ℕ+ → ℝ`. -/
theorem not_finiteDimensional_l2_weightedCountMeasure {μ : ℕ+ → ℝ} (hμ : ∀ i : ℕ+, 0 < μ i) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (weightedCountMeasure μ)) := by
  intro hfin
  exact not_finiteDimensional_weightedEll2 hμ
    (Module.Finite.equiv (weightedEll2EquivL2Measure hμ).symm.toLinearEquiv)

end WeightedEll2

/-! ### 3. Three Exact Characterizations for Weighted Sequence Embeddings -/

section Characterizations

variable {ν μ : ℕ+ → ℝ}

/-- **Product-$L^2$ criterion for the diagonal kernel**: for strictly positive weight sequences
`ν, μ : ℕ+ → ℝ`, `(i, j) ↦ diagonalKernel ν i j` belongs to
$L^2(\mathbb{N}_+ \times \mathbb{N}_+, \mu \otimes \mu)$ if and only if
`∑' i : ℕ+, (μ i / ν i) ^ 2` is summable. -/
theorem memLp_diagonalKernel_prod_iff (hν : ∀ i : ℕ+, 0 < ν i) (hμ : ∀ i : ℕ+, 0 < μ i) :
    MemLp (fun p : ℕ+ × ℕ+ ↦ diagonalKernel ν p.1 p.2) 2
        ((weightedCountMeasure μ).prod (weightedCountMeasure μ)) ↔
      Summable (fun i : ℕ+ ↦ (μ i / ν i) ^ 2) := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable, Integrable,
    and_iff_right Measurable.of_discrete.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm,
    lintegral_prod _ Measurable.of_discrete.aemeasurable]
  have hinner : ∀ i : ℕ+,
      (∫⁻ j : ℕ+, ‖(diagonalKernel ν i j) ^ 2‖ₑ ∂weightedCountMeasure μ) =
        ENNReal.ofReal (μ i) * ENNReal.ofReal (((ν i)⁻¹) ^ 2) := fun i ↦ by
    rw [lintegral_weightedCountMeasure,
      tsum_eq_single i fun j hji ↦ by
        rw [diagonalKernel_of_ne ν hji.symm, sq, mul_zero, eNorm_zero, mul_zero]]
    rw [diagonalKernel_self, Real.eNorm_of_nonneg (pow_nonneg (inv_nonneg.mpr (hν i).le) 2)]
  simp_rw [hinner, lintegral_weightedCountMeasure]
  have hterm : (fun i : ℕ+ ↦
      ENNReal.ofReal (μ i) * (ENNReal.ofReal (μ i) * ENNReal.ofReal (((ν i)⁻¹) ^ 2))) =
      fun i : ℕ+ ↦ ENNReal.ofReal ((μ i / ν i) ^ 2) := funext fun i ↦ by
    rw [← ENNReal.ofReal_mul (hμ i).le, ← ENNReal.ofReal_mul (hμ i).le, div_eq_mul_inv]
    congr 1; ring
  rw [hterm]
  exact tsum_ofReal_lt_top_iff_summable fun i ↦ sq_nonneg (μ i / ν i)

/-- **Product-$L^2$ criterion for `WeightedEll2 hν`**: for strictly positive weight sequences
`ν, μ : ℕ+ → ℝ`, `(i, j) ↦ scalarKernel (WeightedEll2 hν) i j` belongs to
$L^2(\mathbb{N}_+ \times \mathbb{N}_+, \mu \otimes \mu)$ if and only if
`∑' i : ℕ+, (μ i / ν i) ^ 2` is summable. -/
theorem memLp_scalarKernel_weightedEll2_prod_iff (hν : ∀ i : ℕ+, 0 < ν i)
    (hμ : ∀ i : ℕ+, 0 < μ i) :
    MemLp (fun p : ℕ+ × ℕ+ ↦ scalarKernel (WeightedEll2 hν) p.1 p.2) 2
        ((weightedCountMeasure μ).prod (weightedCountMeasure μ)) ↔
      Summable (fun i : ℕ+ ↦ (μ i / ν i) ^ 2) := by
  have heq : (fun p : ℕ+ × ℕ+ ↦ scalarKernel (WeightedEll2 hν) p.1 p.2) =
      fun p : ℕ+ × ℕ+ ↦ diagonalKernel ν p.1 p.2 :=
    funext fun p ↦ scalarKernel_kolmogorovSpace (posSemidef_diagonalKernel hν) p.1 p.2
  rw [heq]
  exact memLp_diagonalKernel_prod_iff hν hμ

/-- **Diagonal trace criterion for `WeightedEll2 hν`**: the kernel diagonal
`i ↦ scalarKernel (WeightedEll2 hν) i i` is integrable with respect to `weightedCountMeasure μ`
if and only if `∑' i : ℕ+, μ i / ν i` is summable. -/
theorem integrable_scalarKernel_diag_weightedEll2_iff (hν : ∀ i : ℕ+, 0 < ν i)
    (hμ : ∀ i : ℕ+, 0 < μ i) :
    Integrable (fun i : ℕ+ ↦ scalarKernel (WeightedEll2 hν) i i) (weightedCountMeasure μ) ↔
      Summable (fun i : ℕ+ ↦ μ i / ν i) := by
  rw [integrable_weightedCountMeasure_iff fun i ↦ (hμ i).le]
  refine summable_congr fun i ↦ ?_
  rw [scalarKernel_kolmogorovSpace, diagonalKernel_self,
    abs_of_pos (inv_pos.mpr (hν i)), div_eq_mul_inv, mul_comm]

/-- If `i ↦ μ i / ν i` is bounded above, every function in `WeightedEll2 hν` belongs to
`MemLp · 2 (weightedCountMeasure μ)`. -/
theorem memLp_weightedEll2_of_bddAbove (hν : ∀ i : ℕ+, 0 < ν i) (hμ : ∀ i : ℕ+, 0 < μ i)
    (hbdd : BddAbove (range fun i : ℕ+ ↦ μ i / ν i)) (f : WeightedEll2 hν) :
    MemLp (⇑f) 2 (weightedCountMeasure μ) := by
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 0
  rw [memLp_two_weightedCountMeasure_iff fun i ↦ (hμ i).le]
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (hμ i).le)
    (fun i ↦ ?_) ((summable_sq_mul_of_weightedEll2 hν f).mul_left M)
  have hle : μ i / ν i ≤ M := (hC (mem_range_self i)).trans (le_max_left C 0)
  have hrew : (f i) ^ 2 * μ i = (μ i / ν i) * ((f i) ^ 2 * ν i) := by
    have hne : ν i ≠ 0 := (hν i).ne'
    field_simp
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg _) (hν i).le)

private noncomputable def unitCoordWeightedEll2 (hν : ∀ i : ℕ+, 0 < ν i) (i : ℕ+) :
    WeightedEll2 hν :=
  (weightedEll2EquivLp hν).symm (lp.single 2 i 1)

private lemma norm_unitCoordWeightedEll2 (hν : ∀ i : ℕ+, 0 < ν i) (i : ℕ+) :
    ‖unitCoordWeightedEll2 hν i‖ = 1 := by
  rw [unitCoordWeightedEll2, LinearIsometryEquiv.norm_map,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private lemma norm_sq_rkhsToL2CLM_unitCoord (hν : ∀ i : ℕ+, 0 < ν i) (hμ : ∀ i : ℕ+, 0 < μ i)
    (hL2 : ∀ f : WeightedEll2 hν, MemLp (⇑f) 2 (weightedCountMeasure μ)) (i : ℕ+) :
    ‖rkhsToL2CLM hL2 (unitCoordWeightedEll2 hν i)‖ ^ 2 = μ i / ν i := by
  rw [rkhsToL2CLM_apply_eq_toLp, norm_sq_toLp_weightedCountMeasure fun j ↦ (hμ j).le,
    tsum_eq_single i fun j hji ↦ by
      rw [unitCoordWeightedEll2, weightedEll2EquivLp_symm_apply,
        lp.single_apply_ne 2 i 1 hji, zero_div, sq, zero_mul, zero_mul]]
  rw [unitCoordWeightedEll2, weightedEll2EquivLp_symm_apply, lp.single_apply_self, div_pow,
    one_pow, Real.sq_sqrt (hν i).le, one_div_mul_eq_div]

private lemma ratio_le_norm_sq_rkhsToL2CLM (hν : ∀ i : ℕ+, 0 < ν i) (hμ : ∀ i : ℕ+, 0 < μ i)
    (hL2 : ∀ f : WeightedEll2 hν, MemLp (⇑f) 2 (weightedCountMeasure μ)) (i : ℕ+) :
    μ i / ν i ≤ ‖rkhsToL2CLM hL2‖ ^ 2 := by
  rw [← norm_sq_rkhsToL2CLM_unitCoord hν hμ hL2 i]
  have hle : ‖rkhsToL2CLM hL2 (unitCoordWeightedEll2 hν i)‖ ≤ ‖rkhsToL2CLM hL2‖ := by
    simpa [norm_unitCoordWeightedEll2 hν i] using
      (rkhsToL2CLM hL2).le_opNorm (unitCoordWeightedEll2 hν i)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Boundedness criterion for the weighted sequence embedding**: every `f : WeightedEll2 hν`
belongs to `MemLp · 2 (weightedCountMeasure μ)` if and only if the weight ratios `i ↦ μ i / ν i`
are bounded above on `ℕ+`. -/
theorem forall_memLp_weightedEll2_iff_bddAbove (hν : ∀ i : ℕ+, 0 < ν i)
    (hμ : ∀ i : ℕ+, 0 < μ i) :
    (∀ f : WeightedEll2 hν, MemLp (⇑f) 2 (weightedCountMeasure μ)) ↔
      BddAbove (range fun i : ℕ+ ↦ μ i / ν i) := by
  refine ⟨fun hL2 ↦ ⟨‖rkhsToL2CLM hL2‖ ^ 2, ?_⟩, memLp_weightedEll2_of_bddAbove hν hμ⟩
  rintro _ ⟨i, rfl⟩
  exact ratio_le_norm_sq_rkhsToL2CLM hν hμ hL2 i

/-- **Continuous linear operator criterion for the weighted sequence embedding**: there exists a
continuous linear identity operator `S : WeightedEll2 hν →L[ℝ] Lp ℝ 2 (weightedCountMeasure μ)` if
and only if `i ↦ μ i / ν i` is bounded above on `ℕ+`. -/
theorem exists_clm_weightedEll2_iff_bddAbove (hν : ∀ i : ℕ+, 0 < ν i)
    (hμ : ∀ i : ℕ+, 0 < μ i) :
    (∃ S : WeightedEll2 hν →L[ℝ] Lp ℝ 2 (weightedCountMeasure μ),
        ∀ f : WeightedEll2 hν, (S f : ℕ+ → ℝ) =ᵐ[weightedCountMeasure μ] ⇑f) ↔
      BddAbove (range fun i : ℕ+ ↦ μ i / ν i) :=
  forall_memLp_iff_exists_clm_ae_eq.symm.trans (forall_memLp_weightedEll2_iff_bddAbove hν hμ)

/-- Exact squared operator norm of `rkhsToL2CLM hL2 : WeightedEll2 hν →L[ℝ] Lp ℝ 2
(weightedCountMeasure μ)` (where `hL2` guarantees `BddAbove (range fun i ↦ μ i / ν i)`):
`‖rkhsToL2CLM hL2‖ ^ 2 = ⨆ i : ℕ+, μ i / ν i`. -/
theorem norm_sq_rkhsToL2CLM_weightedEll2 (hν : ∀ i : ℕ+, 0 < ν i) (hμ : ∀ i : ℕ+, 0 < μ i)
    (hL2 : ∀ f : WeightedEll2 hν, MemLp (⇑f) 2 (weightedCountMeasure μ)) :
    ‖rkhsToL2CLM hL2‖ ^ 2 = ⨆ i : ℕ+, μ i / ν i := by
  have hbdd : BddAbove (range fun i : ℕ+ ↦ μ i / ν i) :=
    (forall_memLp_weightedEll2_iff_bddAbove hν hμ).mp hL2
  refine le_antisymm ?_ (ciSup_le (ratio_le_norm_sq_rkhsToL2CLM hν hμ hL2))
  let C : ℝ := ⨆ i : ℕ+, μ i / ν i
  have hC_nonneg : 0 ≤ C := (div_pos (hμ 1) (hν 1)).le.trans (le_ciSup hbdd (1 : ℕ+))
  have hop : ‖rkhsToL2CLM hL2‖ ≤ Real.sqrt C := by
    refine (rkhsToL2CLM hL2).opNorm_le_bound (Real.sqrt_nonneg C) fun f ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hC_nonneg, rkhsToL2CLM_apply_eq_toLp,
      norm_sq_toLp_weightedCountMeasure (fun i ↦ (hμ i).le), norm_sq_weightedEll2 hν,
      ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i ↦ ?_)
      ((memLp_two_weightedCountMeasure_iff fun i ↦ (hμ i).le).mp (hL2 f))
      ((summable_sq_mul_of_weightedEll2 hν f).mul_left C)
    have hrew : (f i) ^ 2 * μ i = (μ i / ν i) * ((f i) ^ 2 * ν i) := by
      have hne : ν i ≠ 0 := (hν i).ne'
      field_simp
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (le_ciSup hbdd i) (mul_nonneg (sq_nonneg _) (hν i).le)
  calc
    ‖rkhsToL2CLM hL2‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = C := Real.sq_sqrt hC_nonneg

/-- Exact squared operator norm of the weighted sequence embedding constructed directly from an
explicit `BddAbove` witness `hbdd : BddAbove (range fun i : ℕ+ ↦ μ i / ν i)`. -/
theorem norm_sq_rkhsToL2CLM_weightedEll2_of_bddAbove (hν : ∀ i : ℕ+, 0 < ν i)
    (hμ : ∀ i : ℕ+, 0 < μ i) (hbdd : BddAbove (range fun i : ℕ+ ↦ μ i / ν i)) :
    ‖rkhsToL2CLM (memLp_weightedEll2_of_bddAbove hν hμ hbdd)‖ ^ 2 = ⨆ i : ℕ+, μ i / ν i :=
  norm_sq_rkhsToL2CLM_weightedEll2 hν hμ (memLp_weightedEll2_of_bddAbove hν hμ hbdd)

private noncomputable def sqrtRatioSeq (hν : ∀ i : ℕ+, 0 < ν i) (hμ : ∀ i : ℕ+, 0 < μ i)
    (hL2 : ∀ f : WeightedEll2 hν, MemLp (⇑f) 2 (weightedCountMeasure μ)) : ℓ^∞(ℕ+, ℝ) :=
  ⟨fun i : ℕ+ ↦ Real.sqrt (μ i / ν i), memℓp_infty ⟨‖rkhsToL2CLM hL2‖, by
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (ratio_le_norm_sq_rkhsToL2CLM hν hμ hL2 i)).trans_eq
      (Real.sqrt_sq (norm_nonneg _))⟩⟩

private lemma rkhsToL2CLM_eq_conj_diagonalCLM (hν : ∀ i : ℕ+, 0 < ν i) (hμ : ∀ i : ℕ+, 0 < μ i)
    (hL2 : ∀ f : WeightedEll2 hν, MemLp (⇑f) 2 (weightedCountMeasure μ)) :
    let eCod : Lp ℝ 2 (weightedCountMeasure μ) ≃ₗᵢ[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2 :=
      (weightedEll2EquivL2Measure hμ).symm.trans (weightedEll2EquivLp hμ)
    rkhsToL2CLM hL2 =
      eCod.symm.toLinearIsometry.toContinuousLinearMap ∘L
        lp.diagonalCLM (p := 2) (sqrtRatioSeq hν hμ hL2) ∘L
        (weightedEll2EquivLp hν).toLinearIsometry.toContinuousLinearMap := by
  intro eCod
  ext f : 1
  refine eCod.injective ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change eCod (rkhsToL2CLM hL2 f) =
    eCod (eCod.symm (lp.diagonalCLM (p := 2) (sqrtRatioSeq hν hμ hL2)
      (weightedEll2EquivLp hν f)))
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  have hf_eq : (rkhsToL2CLM hL2 f : ℕ+ → ℝ) i = f i :=
    congr_fun ((ae_eq_weightedCountMeasure_iff hμ).mp (coeFn_rkhsToL2CLM hL2 f)) i
  change weightedEll2EquivLp hμ ((weightedEll2EquivL2Measure hμ).symm (rkhsToL2CLM hL2 f)) i =
    lp.diagonalCLM (p := 2) (sqrtRatioSeq hν hμ hL2) (weightedEll2EquivLp hν f) i
  rw [weightedEll2EquivLp_apply, weightedEll2EquivL2Measure_symm_apply, hf_eq,
    lp.diagonalCLM_apply, weightedEll2EquivLp_apply]
  change f i * Real.sqrt (μ i) = Real.sqrt (μ i / ν i) * (f i * Real.sqrt (ν i))
  rw [mul_left_comm, ← Real.sqrt_mul (div_pos (hμ i) (hν i)).le,
    div_mul_cancel₀ _ (hν i).ne', mul_comm]

/-- **Cofinite compactness criterion for the weighted sequence embedding**:
`rkhsToL2CLM hL2 : WeightedEll2 hν →L[ℝ] Lp ℝ 2 (weightedCountMeasure μ)` is compact if and only if
`i ↦ μ i / ν i` tends to `0` along `Filter.cofinite`. -/
theorem isCompactOperator_weightedEll2_iff_tendsto_cofinite (hν : ∀ i : ℕ+, 0 < ν i)
    (hμ : ∀ i : ℕ+, 0 < μ i)
    (hL2 : ∀ f : WeightedEll2 hν, MemLp (⇑f) 2 (weightedCountMeasure μ)) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2) ↔
      Tendsto (fun i : ℕ+ ↦ μ i / ν i) Filter.cofinite (𝓝 0) := by
  let eCod : Lp ℝ 2 (weightedCountMeasure μ) ≃ₗᵢ[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2 :=
    (weightedEll2EquivL2Measure hμ).symm.trans (weightedEll2EquivLp hμ)
  let d : ℓ^∞(ℕ+, ℝ) := sqrtRatioSeq hν hμ hL2
  have hconj := rkhsToL2CLM_eq_conj_diagonalCLM hν hμ hL2
  constructor
  · intro hcpt
    by_contra hnot
    have hnot' : ¬ ∀ ε > 0, {i : ℕ+ | ¬ dist (μ i / ν i) 0 < ε}.Finite := by
      simpa only [Metric.tendsto_nhds, Filter.Eventually, mem_cofinite, Set.compl_ofPred] using hnot
    push Not at hnot'
    obtain ⟨ε, hε, hinf⟩ := hnot'
    let S : Set ℕ+ := {i : ℕ+ | ε ≤ μ i / ν i}
    have hS : S.Infinite := hinf.mono fun i hi ↦ by
      rwa [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_pos (div_pos (hμ i) (hν i))] at hi
    let ψ : ℕ ↪ S := Set.Infinite.natEmbedding S hS
    let φ : ℕ → ℕ+ := fun n ↦ (ψ n).1
    have hφ_inj : Function.Injective φ := Subtype.val_injective.comp ψ.injective
    let u : ℕ → WeightedEll2 hν := fun n ↦ unitCoordWeightedEll2 hν (φ n)
    have hu_ortho : Orthonormal ℝ u := by
      refine ⟨fun n ↦ norm_unitCoordWeightedEll2 hν (φ n), fun {m n} hmn ↦ ?_⟩
      dsimp only [u]
      rw [unitCoordWeightedEll2, unitCoordWeightedEll2,
        LinearIsometryEquiv.inner_map_map, lp.inner_single_left,
        lp.single_apply_ne 2 (φ n) 1 (hφ_inj.ne hmn), inner_zero_right]
    have hlim : Tendsto (fun n ↦ rkhsToL2CLM hL2 (u n)) atTop (𝓝 0) :=
      (isCompactOperator_iff_forall_tendstoWeakZero.mp hcpt) u
        (tendstoWeakZero_of_orthonormal hu_ortho)
    have hsq_lim : Tendsto (fun n ↦ ‖rkhsToL2CLM hL2 (u n)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hlim).pow 2
    obtain ⟨n, hn⟩ := (hsq_lim.eventually (gt_mem_nhds hε)).exists
    have hge : ε ≤ ‖rkhsToL2CLM hL2 (u n)‖ ^ 2 := by
      rw [norm_sq_rkhsToL2CLM_unitCoord hν hμ hL2 (φ n)]; exact (ψ n).2
    linarith
  · intro htend
    have hsqrt : Tendsto (fun i : ℕ+ ↦ ‖d i‖) Filter.cofinite (𝓝 0) := by
      have h0 : Tendsto (fun i : ℕ+ ↦ Real.sqrt (μ i / ν i)) Filter.cofinite (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp htend
      rw [Real.sqrt_zero] at h0
      exact h0.congr fun i ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).symm
    have hdiag_cpt : IsCompactOperator ⇑(lp.diagonalCLM (p := 2) d) :=
      lp.isCompactOperator_diagonalCLM (p := 2) d hsqrt
    rw [hconj]
    exact (hdiag_cpt.comp_clm
      (weightedEll2EquivLp hν).toLinearIsometry.toContinuousLinearMap).clm_comp
      eCod.symm.toLinearIsometry.toContinuousLinearMap

/-- **Sequential compactness criterion for the weighted sequence embedding**:
`rkhsToL2CLM hL2 : WeightedEll2 hν →L[ℝ] Lp ℝ 2 (weightedCountMeasure μ)` is compact if and only if
`μ ⟨n + 1, _⟩ / ν ⟨n + 1, _⟩ → 0` as `n → ∞`. -/
theorem isCompactOperator_weightedEll2_iff_tendsto_atTop (hν : ∀ i : ℕ+, 0 < ν i)
    (hμ : ∀ i : ℕ+, 0 < μ i)
    (hL2 : ∀ f : WeightedEll2 hν, MemLp (⇑f) 2 (weightedCountMeasure μ)) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2) ↔
      Tendsto (fun n : ℕ ↦ μ ⟨n + 1, Nat.succ_pos n⟩ / ν ⟨n + 1, Nat.succ_pos n⟩)
        atTop (𝓝 0) := by
  rw [isCompactOperator_weightedEll2_iff_tendsto_cofinite hν hμ hL2, ← Nat.cofinite_eq_atTop]
  let e : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  have hmap : Filter.map e Filter.cofinite = Filter.cofinite := by
    ext s
    simp only [mem_map, mem_cofinite, ← preimage_compl]
    exact ⟨fun hs ↦ by simpa [preimage_preimage] using hs.preimage e.symm.injective.injOn,
      fun hs ↦ hs.preimage e.injective.injOn⟩
  rw [← hmap, tendsto_map'_iff]
  rfl

end Characterizations

/-! ### 4. Concrete Non-Compact and Compact Non-$L^2(\mu \otimes \mu)$ Benchmark Witnesses -/

section EqualWeights

private lemma not_summable_const_one_pnat : ¬ Summable (fun _ : ℕ+ ↦ (1 : ℝ)) := fun hsum ↦ by
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_cofinite_zero
  norm_num at h10

/-- For equal strictly positive weights `ν = μ`, the identity operator
`rkhsToL2CLM (memLp_self_weightedEll2 hμ)` has operator norm `1`. -/
theorem norm_rkhsToL2CLM_weightedEll2_self {μ : ℕ+ → ℝ} (hμ : ∀ i : ℕ+, 0 < μ i) :
    ‖rkhsToL2CLM (memLp_self_weightedEll2 hμ)‖ = 1 := by
  have hsq := norm_sq_rkhsToL2CLM_weightedEll2 hμ hμ (memLp_self_weightedEll2 hμ)
  have hdiv : (fun i : ℕ+ ↦ μ i / μ i) = fun _ : ℕ+ ↦ (1 : ℝ) := funext fun i ↦ div_self (hμ i).ne'
  rw [hdiv, ciSup_const] at hsq
  nlinarith [norm_nonneg (rkhsToL2CLM (memLp_self_weightedEll2 hμ))]

/-- **Equal-measure non-compact witness ($\nu = \mu$)**: for any strictly positive weight sequence
`μ : ℕ+ → ℝ`, the bounded identity embedding
`rkhsToL2CLM (memLp_self_weightedEll2 hμ) : WeightedEll2 hμ →L[ℝ] Lp ℝ 2 (weightedCountMeasure μ)`
is not compact. -/
theorem not_isCompactOperator_weightedEll2_self {μ : ℕ+ → ℝ} (hμ : ∀ i : ℕ+, 0 < μ i) :
    ¬ IsCompactOperator ⇑(rkhsToL2CLM (memLp_self_weightedEll2 hμ)) := by
  rw [isCompactOperator_weightedEll2_iff_tendsto_atTop hμ hμ]
  have hdiv : (fun n : ℕ ↦ μ ⟨n + 1, Nat.succ_pos n⟩ / μ ⟨n + 1, Nat.succ_pos n⟩) =
      fun _ : ℕ ↦ (1 : ℝ) := funext fun n ↦ div_self (hμ ⟨n + 1, Nat.succ_pos n⟩).ne'
  rw [hdiv]
  intro hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

/-- For any strictly positive weight sequence `μ : ℕ+ → ℝ`, `diagonalKernel μ` does not belong to
$L^2(\mathbb{N}_+ \times \mathbb{N}_+, \mu \otimes \mu)$. -/
theorem not_memLp_diagonalKernel_self_prod {μ : ℕ+ → ℝ} (hμ : ∀ i : ℕ+, 0 < μ i) :
    ¬ MemLp (fun p : ℕ+ × ℕ+ ↦ diagonalKernel μ p.1 p.2) 2
        ((weightedCountMeasure μ).prod (weightedCountMeasure μ)) := by
  rw [memLp_diagonalKernel_prod_iff hμ hμ]
  refine fun hsum ↦ not_summable_const_one_pnat (hsum.congr fun i ↦ ?_)
  rw [div_self (hμ i).ne', one_pow]

/-- For any strictly positive weight sequence `μ : ℕ+ → ℝ`, the diagonal
`i ↦ scalarKernel (WeightedEll2 hμ) i i` is not integrable with respect to
`weightedCountMeasure μ`. -/
theorem not_integrable_scalarKernel_diag_self {μ : ℕ+ → ℝ} (hμ : ∀ i : ℕ+, 0 < μ i) :
    ¬ Integrable (fun i : ℕ+ ↦ scalarKernel (WeightedEll2 hμ) i i) (weightedCountMeasure μ) := by
  rw [integrable_scalarKernel_diag_weightedEll2_iff hμ hμ]
  exact fun hsum ↦ not_summable_const_one_pnat (hsum.congr fun i ↦ div_self (hμ i).ne')

end EqualWeights

section LogWeights

/-- Inverse-square weight sequence $\mu_i = 1 / i^2$ on `ℕ+`. -/
noncomputable def invSqWeight (i : ℕ+) : ℝ := 1 / (i : ℝ) ^ 2

/-- Explicit unfolding equation for `invSqWeight`. -/
theorem invSqWeight_def (i : ℕ+) : invSqWeight i = 1 / (i : ℝ) ^ 2 := by rfl

/-- Logarithmically scaled inverse-square weight sequence $\nu_i = \log(i + 1) / i^2$ on `ℕ+`. -/
noncomputable def logInvSqWeight (i : ℕ+) : ℝ := Real.log ((i : ℝ) + 1) / (i : ℝ) ^ 2

/-- Explicit unfolding equation for `logInvSqWeight`. -/
theorem logInvSqWeight_def (i : ℕ+) :
    logInvSqWeight i = Real.log ((i : ℝ) + 1) / (i : ℝ) ^ 2 := by rfl

/-- Strict positivity `0 < invSqWeight i` for every `i : ℕ+`. -/
theorem invSqWeight_pos (i : ℕ+) : 0 < invSqWeight i := by
  have hi : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr i.2
  rw [invSqWeight_def]; positivity

/-- Strict positivity `0 < logInvSqWeight i` for every `i : ℕ+`. -/
theorem logInvSqWeight_pos (i : ℕ+) : 0 < logInvSqWeight i := by
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr i.2
  rw [logInvSqWeight_def]
  exact div_pos (Real.log_pos (by linarith)) (sq_pos_of_pos (Nat.cast_pos.mpr i.2))

/-- Summability of $\mu_i = 1 / i^2$ on `ℕ+`. -/
theorem summable_invSqWeight : Summable invSqWeight :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).subtype _

private lemma log_add_one_le_two_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ 2 * Real.sqrt (x + 1) := by
  have hy : 0 < x + 1 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1
  linarith

/-- Summability of $\nu_i = \log(i + 1) / i^2$ on `ℕ+`. -/
theorem summable_logInvSqWeight : Summable logInvSqWeight := by
  have hp : Summable (fun i : ℕ+ ↦ 4 * (1 / ((i : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).subtype _).mul_left 4
  refine Summable.of_nonneg_of_le (fun i ↦ (logInvSqWeight_pos i).le) (fun i ↦ ?_) hp
  let x : ℝ := (i : ℝ)
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr i.2
  have hx_pos : 0 < x := by linarith
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_le : Real.log (x + 1) ≤ 4 * Real.sqrt x := by
    have h2 : Real.sqrt (x + 1) ≤ 2 * Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hx_pos.le]; linarith
    linarith [log_add_one_le_two_sqrt x hx_pos.le]
  have hrpow : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hx2 : x ^ 2 = x * (Real.sqrt x * Real.sqrt x) := by rw [sq, Real.mul_self_sqrt hx_pos.le]
  rw [logInvSqWeight_def]
  calc
    Real.log (x + 1) / x ^ 2 ≤ (4 * Real.sqrt x) / x ^ 2 :=
      div_le_div_of_nonneg_right hlog_le (sq_nonneg x)
    _ = 4 * (Real.sqrt x / (x * (Real.sqrt x * Real.sqrt x))) := by rw [hx2]; ring
    _ = 4 * (1 / (x * Real.sqrt x)) := by congr 1; field_simp
    _ = 4 * (1 / x ^ (3 / 2 : ℝ)) := by rw [hrpow]

/-- `weightedCountMeasure invSqWeight` is a finite measure on `ℕ+`. -/
theorem isFiniteMeasure_invSqWeight : IsFiniteMeasure (weightedCountMeasure invSqWeight) :=
  isFiniteMeasure_weightedCountMeasure (fun i ↦ (invSqWeight_pos i).le) summable_invSqWeight

/-- `weightedCountMeasure logInvSqWeight` is a finite measure on `ℕ+`. -/
theorem isFiniteMeasure_logInvSqWeight : IsFiniteMeasure (weightedCountMeasure logInvSqWeight) :=
  isFiniteMeasure_weightedCountMeasure (fun i ↦ (logInvSqWeight_pos i).le) summable_logInvSqWeight

/-- Exact ratio identity `invSqWeight i / logInvSqWeight i = 1 / Real.log ((i : ℝ) + 1)`. -/
@[simp, grind =]
theorem invSqWeight_div_logInvSqWeight (i : ℕ+) :
    invSqWeight i / logInvSqWeight i = 1 / Real.log ((i : ℝ) + 1) := by
  have hi : ((i : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_pos.mpr i.2).ne'
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr i.2
  have hlog : Real.log ((i : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [invSqWeight_def, logInvSqWeight_def]; field_simp

/-- Decay of the weight ratio `invSqWeight / logInvSqWeight` to `0` as `n → ∞`. -/
theorem tendsto_invSqWeight_div_logInvSqWeight :
    Tendsto (fun n : ℕ ↦
        invSqWeight ⟨n + 1, Nat.succ_pos n⟩ / logInvSqWeight ⟨n + 1, Nat.succ_pos n⟩)
      atTop (𝓝 0) := by
  have hrew : (fun n : ℕ ↦
      invSqWeight ⟨n + 1, Nat.succ_pos n⟩ / logInvSqWeight ⟨n + 1, Nat.succ_pos n⟩) =
      fun n : ℕ ↦ 1 / Real.log (((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) + 1) :=
    funext fun n ↦ invSqWeight_div_logInvSqWeight ⟨n + 1, Nat.succ_pos n⟩
  rw [hrew]
  have harg : Tendsto (fun n : ℕ ↦ (((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun n ↦ by
      change (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1; push_cast; ring
  exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp harg)

/-- Every element of `WeightedEll2 logInvSqWeight_pos` belongs to
`MemLp · 2 (weightedCountMeasure invSqWeight)`. -/
theorem memLp_logInvSqWeight (f : WeightedEll2 logInvSqWeight_pos) :
    MemLp (⇑f) 2 (weightedCountMeasure invSqWeight) := by
  refine memLp_weightedEll2_of_bddAbove logInvSqWeight_pos invSqWeight_pos ⟨1 / Real.log 2, ?_⟩ f
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [invSqWeight_div_logInvSqWeight]
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr i.2
  exact one_div_le_one_div_of_le (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) (by linarith))

/-- **Compactness of the logarithmically weighted sequence embedding**:
`rkhsToL2CLM memLp_logInvSqWeight` is a compact operator from
`WeightedEll2 logInvSqWeight_pos` into `Lp ℝ 2 (weightedCountMeasure invSqWeight)`. -/
theorem isCompactOperator_logInvSqWeight :
    IsCompactOperator ⇑(rkhsToL2CLM memLp_logInvSqWeight) :=
  (isCompactOperator_weightedEll2_iff_tendsto_atTop logInvSqWeight_pos invSqWeight_pos
    memLp_logInvSqWeight).mpr tendsto_invSqWeight_div_logInvSqWeight

/-- Divergence of $\sum_{i=1}^\infty (\mu_i / \nu_i)^2 = \sum_{i=1}^\infty 1 / \log(i + 1)^2$ on
`ℕ+`. -/
theorem not_summable_sq_invSqWeight_div_logInvSqWeight :
    ¬ Summable (fun i : ℕ+ ↦ (invSqWeight i / logInvSqWeight i) ^ 2) := by
  intro hsum
  have hcomp : Summable (fun i : ℕ+ ↦ (1 / 4 : ℝ) * (1 / ((i : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hsum
    rw [invSqWeight_div_logInvSqWeight, div_pow, one_pow, one_div_mul_one_div]
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr i.2
    have hlog_pos : 0 < Real.log ((i : ℝ) + 1) := Real.log_pos (by linarith)
    refine one_div_le_one_div_of_le (sq_pos_of_pos hlog_pos) ?_
    calc
      (Real.log ((i : ℝ) + 1)) ^ 2 ≤ (2 * Real.sqrt ((i : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le (log_add_one_le_two_sqrt (i : ℝ) (by positivity)) 2
      _ = 4 * ((i : ℝ) + 1) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ)) := by
    refine ((Equiv.pnatEquivNat.symm.summable_iff.mpr hcomp).mul_left 4).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have heq : (((Equiv.pnatEquivNat.symm n : ℕ+) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) := by
      change ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ); push_cast; ring
    rw [heq]; ring
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ)) 2).mp hshift)

/-- **Failure of the product-$L^2$ condition for the compact logarithmically weighted witness**:
`diagonalKernel logInvSqWeight` does not belong to
$L^2(\mathbb{N}_+ \times \mathbb{N}_+, \mu \otimes \mu)$ for $\mu = \mathrm{invSqWeight}$. -/
theorem not_memLp_diagonalKernel_logInvSqWeight_prod :
    ¬ MemLp (fun p : ℕ+ × ℕ+ ↦ diagonalKernel logInvSqWeight p.1 p.2) 2
        ((weightedCountMeasure invSqWeight).prod (weightedCountMeasure invSqWeight)) :=
  (memLp_diagonalKernel_prod_iff logInvSqWeight_pos invSqWeight_pos).not.mpr
    not_summable_sq_invSqWeight_div_logInvSqWeight

/-- **Infinite diagonal trace of the compact logarithmically weighted witness**:
`i ↦ scalarKernel (WeightedEll2 logInvSqWeight_pos) i i` is not integrable with respect to
`weightedCountMeasure invSqWeight`, so `rkhsToL2CLM memLp_logInvSqWeight` is compact without being
Hilbert–Schmidt. -/
theorem not_integrable_diagonalKernel_diag_logInvSqWeight :
    ¬ Integrable (fun i : ℕ+ ↦ scalarKernel (WeightedEll2 logInvSqWeight_pos) i i)
        (weightedCountMeasure invSqWeight) := by
  rw [integrable_scalarKernel_diag_weightedEll2_iff logInvSqWeight_pos invSqWeight_pos]
  intro hsum
  have hharm : Summable (fun i : ℕ+ ↦ 1 / (i : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hsum
    rw [invSqWeight_div_logInvSqWeight]
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr i.2
    refine one_div_le_one_div_of_le (Real.log_pos (by linarith)) ?_
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (i : ℝ) + 1)]
  have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) :=
    (Equiv.pnatEquivNat.symm.summable_iff.mpr hharm).congr fun _ ↦ rfl
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ)) 1).mp hshift)

end LogWeights

end Papers.arxiv_2206_07432

end
