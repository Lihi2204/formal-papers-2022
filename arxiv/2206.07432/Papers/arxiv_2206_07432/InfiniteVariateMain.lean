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

public import Papers.arxiv_2206_07432.InfiniteVariateEmbedding

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Unconditional Infinite-Variate Compactness Characterization (Theorem `InfDimThm`)

Eliminates the auxiliary boundedness hypothesis on
`u ↦ γ u * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card)` in Theorem 2.1 (`InfDimThm` of
`arXiv:2206.07432v1`) by showing that it follows automatically from the standing embedding
assumption `∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ, MemLp (⇑f) 2
(infiniteDomainMeasure (scalarKernel H) γ μ)`, and states Theorem 2.1 directly for
`rkhsToL2CLM hL2_γ`.

## Main declarations

* `subsetInclInfiniteVariateCLM`, `norm_subsetInclInfiniteVariateCLM_le`,
  `subsetInclInfiniteVariateCLM_apply`
* `bddAbove_of_forall_memLp_infiniteVariateSpace`,
  `forall_memLp_infiniteVariateSpace_iff_bddAbove`,
  `rkhsToL2CLM_infiniteVariateSpace_eq`
* `isCompactOperator_rkhsToL2CLM_infiniteVariateSpace_iff_tendsto_cofinite`,
  `isCompactOperator_rkhsToL2CLM_infiniteVariateSpace_iff_tendsto_atTop_enum`,
  `isCompactOperator_rkhsToL2CLM_infiniteVariateSpace_iff_limsup_eq_zero`,
  `isCompactOperator_rkhsToL2CLM_infiniteVariateSpace_iff_limsup_bijOn_eq_zero`

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 2, `\label{InfDim}` and `\label{InfDimThm}` (lines 553–636): automatic boundedness
    of `(γ_u ‖S‖^{2|u|})_{u ∈ U_γ}` from continuity of
    $S_\gamma : H_\gamma \to L^2(\mathcal{X}, \mu^{\mathbb{N}})$, and full characterization of
    compactness of `rkhsToL2CLM hL2_γ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07432

open Bornology ContinuousLinearMap Filter MeasureTheory RKHS Set TopologicalSpace UniformSpace
open scoped ENNReal InnerProductSpace Topology

section InfiniteVariateMain

variable {Ω H : Type*} [Nonempty Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-! ### 1. Aronszajn Summand Contraction $J_u : H_u \to L[ℝ] H_\gamma$ -/

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma norm_sq_linearCombination_kerFun_subsetSpace {γ : Finset ℕ → ℝ}
    (u : activeSubsets γ) (l : infiniteDomain (scalarKernel H) γ →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ
        (fun x : infiniteDomain (scalarKernel H) γ ↦
          Real.sqrt (γ u.1) •
            RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) x.1 1) l‖ ^ 2 =
      γ u.1 *
        ∑ x ∈ l.support, ∑ y ∈ l.support,
          l x * l y * subsetKernel (scalarKernel H) u.1 x.1 y.1 := by
  let ψ : infiniteDomain (scalarKernel H) γ →
      SubsetSpace (posSemidef_scalarKernel (H := H)) u.1 :=
    fun x ↦ Real.sqrt (γ u.1) •
      RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) x.1 1
  have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
  rw [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum_inner,
    Finsupp.sum.eq_1]
  have h1 :
      (∑ x ∈ l.support, ⟪l x • ψ x, l.sum fun y b ↦ b • ψ y⟫_ℝ) =
        ∑ x ∈ l.support, ∑ y ∈ l.support,
          γ u.1 * (l x * l y * subsetKernel (scalarKernel H) u.1 x.1 y.1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finsupp.inner_sum, Finsupp.sum.eq_1]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [ψ]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, inner_kerFun_one, kerFun_one_apply, scalarKernel_subsetSpace,
      subsetKernel_symm (posSemidef_scalarKernel (H := H)) u.1 y.1 x.1]
    have hsq : Real.sqrt (γ u.1) * Real.sqrt (γ u.1) = γ u.1 := Real.mul_self_sqrt hu.le
    calc
      l x * (l y * (Real.sqrt (γ u.1) * (Real.sqrt (γ u.1) *
          subsetKernel (scalarKernel H) u.1 x.1 y.1)))
        = (Real.sqrt (γ u.1) * Real.sqrt (γ u.1)) *
            (l x * l y * subsetKernel (scalarKernel H) u.1 x.1 y.1) := by ring
      _ = γ u.1 * (l x * l y * subsetKernel (scalarKernel H) u.1 x.1 y.1) := by rw [hsq]
  rw [h1]
  simp_rw [← Finset.mul_sum]

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma norm_sq_linearCombination_kerFun_infiniteVariateSpace (γ : Finset ℕ → ℝ)
    (l : infiniteDomain (scalarKernel H) γ →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ
        (fun x : infiniteDomain (scalarKernel H) γ ↦
          RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1) l‖ ^ 2 =
      ∑' u : activeSubsets γ,
        γ u.1 *
          ∑ x ∈ l.support, ∑ y ∈ l.support,
            l x * l y * subsetKernel (scalarKernel H) u.1 x.1 y.1 := by
  let φ : infiniteDomain (scalarKernel H) γ →
      InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ :=
    fun x ↦ RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1
  rw [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum_inner,
    Finsupp.sum.eq_1]
  have h1 :
      (∑ x ∈ l.support, ⟪l x • φ x, l.sum fun y b ↦ b • φ y⟫_ℝ) =
        ∑ x ∈ l.support, ∑ y ∈ l.support,
          ∑' u : activeSubsets γ,
            l x * l y * (γ u.1 * subsetKernel (scalarKernel H) u.1 x.1 y.1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finsupp.inner_sum, Finsupp.sum.eq_1]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [φ]
    rw [real_inner_smul_left, real_inner_smul_right, inner_kerFun_one, kerFun_one_apply,
      scalarKernel_infiniteVariateSpace]
    have hsymm : infiniteKernel (scalarKernel H) γ y x = infiniteKernel (scalarKernel H) γ x y := by
      simpa only [star_trivial] using
        (posSemidef_infiniteKernel (posSemidef_scalarKernel (H := H)) γ).isHermitian.apply x y
    rw [hsymm, infiniteKernel_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    ring
  rw [h1]
  have hsumm : ∀ x ∈ l.support, ∀ y ∈ l.support,
      Summable fun u : activeSubsets γ ↦
        l x * l y * (γ u.1 * subsetKernel (scalarKernel H) u.1 x.1 y.1) := fun x _ y _ ↦
    (summable_infiniteKernel_term (posSemidef_scalarKernel (H := H)) γ x y).mul_left (l x * l y)
  have hswap1 :
      (∑ x ∈ l.support, ∑ y ∈ l.support,
          ∑' u : activeSubsets γ,
            l x * l y * (γ u.1 * subsetKernel (scalarKernel H) u.1 x.1 y.1)) =
        ∑ x ∈ l.support, ∑' u : activeSubsets γ,
          ∑ y ∈ l.support,
            l x * l y * (γ u.1 * subsetKernel (scalarKernel H) u.1 x.1 y.1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact (Summable.tsum_finsetSum fun y hy ↦ hsumm x hx y hy).symm
  rw [hswap1, ← Summable.tsum_finsetSum fun x hx ↦
    summable_sum fun y hy ↦ hsumm x hx y hy]
  refine tsum_congr fun u ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma norm_linearCombination_kerFun_subsetSpace_le (γ : Finset ℕ → ℝ)
    (u : activeSubsets γ) (l : infiniteDomain (scalarKernel H) γ →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ
        (fun x : infiniteDomain (scalarKernel H) γ ↦
          Real.sqrt (γ u.1) •
            RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) x.1 1) l‖ ≤
      1 *
        ‖Finsupp.linearCombination ℝ
          (fun x : infiniteDomain (scalarKernel H) γ ↦
            RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1) l‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_linearCombination_kerFun_subsetSpace u l,
    norm_sq_linearCombination_kerFun_infiniteVariateSpace γ l]
  have hsumm0 :
      Summable fun w : activeSubsets γ ↦
        ∑ x ∈ l.support, ∑ y ∈ l.support,
          l x * l y * (γ w.1 * subsetKernel (scalarKernel H) w.1 x.1 y.1) :=
    summable_sum fun x _ ↦ summable_sum fun y _ ↦
      (summable_infiniteKernel_term (posSemidef_scalarKernel (H := H)) γ x y).mul_left (l x * l y)
  have hsumm :
      Summable fun w : activeSubsets γ ↦
        γ w.1 * ∑ x ∈ l.support, ∑ y ∈ l.support,
          l x * l y * subsetKernel (scalarKernel H) w.1 x.1 y.1 := by
    refine hsumm0.congr fun w ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  refine hsumm.le_tsum u fun w _ ↦ ?_
  have hw_pos : 0 < γ w.1 := mem_activeSubsets_iff.mp w.2
  have hquad :
      0 ≤ ∑ x ∈ l.support, ∑ y ∈ l.support,
        l x * l y * subsetKernel (scalarKernel H) w.1 x.1 y.1 := by
    have hpsd := ((posSemidef_subsetKernel (posSemidef_scalarKernel (H := H)) w.1).submatrix
      (fun x : l.support ↦ x.1.1)).dotProduct_mulVec_nonneg
      (fun x : l.support ↦ l x.1)
    simp only [dotProduct, Matrix.mulVec, star_trivial] at hpsd
    rw [← Finset.sum_coe_sort l.support]
    have hsum_eq :
        (∑ x : l.support, ∑ y ∈ l.support,
            l x.1 * l y * subsetKernel (scalarKernel H) w.1 x.1.1 y.1) =
          ∑ x : l.support, l x.1 * ∑ y : l.support,
            subsetKernel (scalarKernel H) w.1 x.1.1 y.1.1 * l y.1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_coe_sort l.support, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hsum_eq]
    exact hpsd
  exact mul_nonneg hw_pos.le hquad

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma denseRange_linearCombination_kerFun_infiniteVariateSpace (γ : Finset ℕ → ℝ) :
    DenseRange (Finsupp.linearCombination ℝ
      (fun x : infiniteDomain (scalarKernel H) γ ↦
        RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1)) := by
  have hdense :
      Dense ((Finsupp.linearCombination ℝ
        (fun x : infiniteDomain (scalarKernel H) γ ↦
          RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1)).range :
        Set (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ)) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    rw [Finsupp.range_linearCombination]
    have hspan :
        Submodule.span ℝ {z | ∃ (x : infiniteDomain (scalarKernel H) γ) (v : ℝ),
          RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x v = z} =
          Submodule.span ℝ (range fun x : infiniteDomain (scalarKernel H) γ ↦
            RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, v, rfl⟩
        have hv :
            RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x v =
              v • RKHS.kerFun
                (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1 := by
          simpa using (RKHS.kerFun
            (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x).map_smul v (1 : ℝ)
        rw [hv]
        exact Submodule.smul_mem _ v (Submodule.subset_span (mem_range_self x))
      · rintro _ ⟨x, rfl⟩
        exact Submodule.subset_span ⟨x, 1, rfl⟩
    have hker := RKHS.kerFun_dense
      (H := InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ)
    rwa [hspan] at hker
  exact hdense

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private noncomputable def infiniteVariateToSubsetAdjCLM (γ : Finset ℕ → ℝ)
    (u : activeSubsets γ) :
    InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ →L[ℝ]
      SubsetSpace (posSemidef_scalarKernel (H := H)) u.1 :=
  (Finsupp.linearCombination ℝ
      (fun x : infiniteDomain (scalarKernel H) γ ↦
        Real.sqrt (γ u.1) •
          RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) x.1 1)).extendOfNorm
    (Finsupp.linearCombination ℝ
      (fun x : infiniteDomain (scalarKernel H) γ ↦
        RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1))

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma norm_infiniteVariateToSubsetAdjCLM_le (γ : Finset ℕ → ℝ) (u : activeSubsets γ) :
    ‖infiniteVariateToSubsetAdjCLM (H := H) γ u‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le
    (denseRange_linearCombination_kerFun_infiniteVariateSpace (H := H) γ)
    zero_le_one
    (norm_linearCombination_kerFun_subsetSpace_le (H := H) γ u)

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma infiniteVariateToSubsetAdjCLM_kerFun (γ : Finset ℕ → ℝ) (u : activeSubsets γ)
    (x : infiniteDomain (scalarKernel H) γ) :
    infiniteVariateToSubsetAdjCLM (H := H) γ u
        (RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1) =
      Real.sqrt (γ u.1) •
        RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) x.1 1 := by
  have happ := LinearMap.extendOfNorm_eq
    (f := Finsupp.linearCombination ℝ
      (fun y : infiniteDomain (scalarKernel H) γ ↦
        Real.sqrt (γ u.1) •
          RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) y.1 1))
    (e := Finsupp.linearCombination ℝ
      (fun y : infiniteDomain (scalarKernel H) γ ↦
        RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) y 1))
    (denseRange_linearCombination_kerFun_infiniteVariateSpace (H := H) γ)
    ⟨1, norm_linearCombination_kerFun_subsetSpace_le (H := H) γ u⟩
    (Finsupp.single x 1)
  simpa only [infiniteVariateToSubsetAdjCLM, ContinuousLinearMap.coe_coe,
    Finsupp.linearCombination_single, one_smul] using happ

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Canonical Aronszajn summand contraction embedding `SubsetSpace u.1` into
`InfiniteVariateSpace γ`, scaling by `√(γ u.1)`. -/
noncomputable def subsetInclInfiniteVariateCLM (γ : Finset ℕ → ℝ) (u : activeSubsets γ) :
    SubsetSpace (posSemidef_scalarKernel (H := H)) u.1 →L[ℝ]
      InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ :=
  (infiniteVariateToSubsetAdjCLM (H := H) γ u).adjoint

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Operator norm bound `‖subsetInclInfiniteVariateCLM γ u‖ ≤ 1`. -/
theorem norm_subsetInclInfiniteVariateCLM_le (γ : Finset ℕ → ℝ) (u : activeSubsets γ) :
    ‖subsetInclInfiniteVariateCLM (H := H) γ u‖ ≤ 1 := by
  rw [subsetInclInfiniteVariateCLM, ContinuousLinearMap.adjoint.norm_map]
  exact norm_infiniteVariateToSubsetAdjCLM_le (H := H) γ u

omit [Nonempty Ω] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Pointwise evaluation formula for `subsetInclInfiniteVariateCLM`:
`subsetInclInfiniteVariateCLM γ u f x = √(γ u.1) * f x.1`. -/
theorem subsetInclInfiniteVariateCLM_apply (γ : Finset ℕ → ℝ) (u : activeSubsets γ)
    (f : SubsetSpace (posSemidef_scalarKernel (H := H)) u.1)
    (x : infiniteDomain (scalarKernel H) γ) :
    subsetInclInfiniteVariateCLM (H := H) γ u f x = Real.sqrt (γ u.1) * f x.1 := by
  rw [← inner_kerFun_one (subsetInclInfiniteVariateCLM (H := H) γ u f) x,
    subsetInclInfiniteVariateCLM, ContinuousLinearMap.adjoint_inner_left,
    infiniteVariateToSubsetAdjCLM_kerFun, real_inner_smul_right, inner_kerFun_one]

/-! ### 2. Automatic Boundedness and Equivalence with $L^2(\mathcal{X},
  \mu^{\mathbb{N}})$ Embedding -/

omit [Nonempty Ω] [IsProbabilityMeasure μ] in
private lemma measurePreserving_infiniteDomain_val (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    MeasurePreserving (Subtype.val : infiniteDomain (scalarKernel H) γ → (ℕ → Ω))
      (infiniteDomainMeasure (scalarKernel H) γ μ) (infiniteProductMeasure μ) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [infiniteDomainMeasure_def, (MeasurableEmbedding.subtype_coe hX_meas).map_comap,
    Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hX_ae]

private lemma norm_rkhsToL2CLM_subsetInclInfiniteVariateCLM
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (hL2_γ : ∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ,
      MemLp (⇑f) 2 (infiniteDomainMeasure (scalarKernel H) γ μ))
    (u : activeSubsets γ) (f : SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) :
    ‖rkhsToL2CLM hL2_γ (subsetInclInfiniteVariateCLM (H := H) γ u f)‖ =
      ‖Real.sqrt (γ u.1) • subsetToInfiniteL2CLM hL2 u.1 f‖ := by
  let hmp := measurePreserving_infiniteDomain_val (H := H) γ hX_meas hX_ae
  let z : Lp ℝ 2 (infiniteProductMeasure μ) :=
    Real.sqrt (γ u.1) • subsetToInfiniteL2CLM hL2 u.1 f
  have heq :
      rkhsToL2CLM hL2_γ (subsetInclInfiniteVariateCLM (H := H) γ u f) =
        Lp.compMeasurePreserving Subtype.val hmp z := by
    have h1 := Lp.coeFn_compMeasurePreserving z hmp
    have h2 := hmp.quasiMeasurePreserving.ae
      (Lp.coeFn_smul (Real.sqrt (γ u.1)) (subsetToInfiniteL2CLM hL2 u.1 f))
    have h3 := hmp.quasiMeasurePreserving.ae
      (coeFn_subsetToInfiniteL2CLM hL2 u.1 f)
    refine Lp.ext ?_
    filter_upwards [coeFn_rkhsToL2CLM hL2_γ (subsetInclInfiniteVariateCLM (H := H) γ u f),
      h1, h2, h3] with x hx_lhs hx1 hx2 hx3
    rw [hx_lhs, subsetInclInfiniteVariateCLM_apply, hx1, Function.comp_apply]
    have hz_eq : (z : (ℕ → Ω) → ℝ) x.1 =
        (Real.sqrt (γ u.1) • (subsetToInfiniteL2CLM hL2 u.1 f : (ℕ → Ω) → ℝ)) x.1 := hx2
    rw [hz_eq, Pi.smul_apply, smul_eq_mul, hx3]
  rw [heq]
  exact (Lp.compMeasurePreservingₗᵢ ℝ Subtype.val hmp).norm_map z

/-- Automatic boundedness of `(γ u * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card))_{u ∈ activeSubsets γ}`
from the standing $L^2(\mathcal{X}, \mu^{\mathbb{N}})$ embedding assumption on
`InfiniteVariateSpace`. -/
theorem bddAbove_of_forall_memLp_infiniteVariateSpace
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (hL2_γ : ∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ,
      MemLp (⇑f) 2 (infiniteDomainMeasure (scalarKernel H) γ μ)) :
    BddAbove (range fun u : activeSubsets γ ↦
      γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)) := by
  refine ⟨2 * ‖rkhsToL2CLM hL2_γ‖ ^ 2, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
  by_cases hpos : 0 < ‖rkhsToL2CLM hL2‖ ∨ u.1 = ∅
  · obtain ⟨f, hf_norm, hf_gt⟩ := exists_norm_sq_subsetToInfiniteL2CLM_gt hL2 u.1 hpos
    have hnorm_eq :
        ‖rkhsToL2CLM hL2_γ (subsetInclInfiniteVariateCLM (H := H) γ u f)‖ ^ 2 =
          γ u.1 * ‖subsetToInfiniteL2CLM hL2 u.1 f‖ ^ 2 := by
      rw [norm_rkhsToL2CLM_subsetInclInfiniteVariateCLM hL2 γ hX_meas hX_ae hL2_γ u f,
        norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hu.le]
    have hnorm_le :
        ‖rkhsToL2CLM hL2_γ (subsetInclInfiniteVariateCLM (H := H) γ u f)‖ ^ 2 ≤
          ‖rkhsToL2CLM hL2_γ‖ ^ 2 := by
      have h1 :
          ‖rkhsToL2CLM hL2_γ (subsetInclInfiniteVariateCLM (H := H) γ u f)‖ ≤
            ‖rkhsToL2CLM hL2_γ‖ * 1 := by
        calc
          ‖rkhsToL2CLM hL2_γ (subsetInclInfiniteVariateCLM (H := H) γ u f)‖
            ≤ ‖rkhsToL2CLM hL2_γ‖ * ‖subsetInclInfiniteVariateCLM (H := H) γ u f‖ :=
              (rkhsToL2CLM hL2_γ).le_opNorm _
          _ ≤ ‖rkhsToL2CLM hL2_γ‖ *
              (‖subsetInclInfiniteVariateCLM (H := H) γ u‖ * ‖f‖) := by
              gcongr
              exact (subsetInclInfiniteVariateCLM (H := H) γ u).le_opNorm f
          _ ≤ ‖rkhsToL2CLM hL2_γ‖ * (1 * 1) := by
              gcongr
              · exact norm_subsetInclInfiniteVariateCLM_le (H := H) γ u
              · exact hf_norm.le
          _ = ‖rkhsToL2CLM hL2_γ‖ * 1 := by ring
      rw [mul_one] at h1
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
    have hlt :
        (1 / 2 : ℝ) * (γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)) <
          ‖rkhsToL2CLM hL2_γ‖ ^ 2 := by
      calc
        (1 / 2 : ℝ) * (γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card))
          = γ u.1 * ((1 / 2 : ℝ) * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)) := by ring
        _ < γ u.1 * ‖subsetToInfiniteL2CLM hL2 u.1 f‖ ^ 2 :=
            mul_lt_mul_of_pos_left hf_gt hu
        _ = ‖rkhsToL2CLM hL2_γ (subsetInclInfiniteVariateCLM (H := H) γ u f)‖ ^ 2 :=
            hnorm_eq.symm
        _ ≤ ‖rkhsToL2CLM hL2_γ‖ ^ 2 := hnorm_le
    linarith
  · have hnorm0 : ‖rkhsToL2CLM hL2‖ = 0 :=
      le_antisymm (not_lt.mp fun h ↦ hpos (Or.inl h)) (norm_nonneg _)
    have hexp0 : 2 * u.1.card ≠ 0 :=
      fun h0 ↦ hpos (Or.inr (Finset.card_eq_zero.mp (by omega)))
    dsimp only
    rw [hnorm0, zero_pow hexp0, mul_zero]
    positivity

/-- Exact equivalence between pointwise $L^2(\mathcal{X}, \mu^{\mathbb{N}})$ membership of all
functions in `InfiniteVariateSpace` and boundedness of
`(γ u * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card))_{u ∈ activeSubsets γ}`. -/
theorem forall_memLp_infiniteVariateSpace_iff_bddAbove
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    (∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ,
        MemLp (⇑f) 2 (infiniteDomainMeasure (scalarKernel H) γ μ)) ↔
      BddAbove (range fun u : activeSubsets γ ↦
        γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)) := by
  refine ⟨fun hL2_γ ↦
    bddAbove_of_forall_memLp_infiniteVariateSpace hL2 γ hX_meas hX_ae hL2_γ,
    fun hbdd f ↦ ?_⟩
  exact (Lp.memLp (infiniteVariateToDomainL2CLM hL2 hA hS_inj γ hbdd hX_meas hX_ae f)).ae_eq
    (coeFn_infiniteVariateToDomainL2CLM hL2 hA hS_inj γ hbdd hX_meas hX_ae f)

/-- Canonical identification between the closed-graph embedding `rkhsToL2CLM hL2_γ` and
`infiniteVariateToDomainL2CLM`. -/
theorem rkhsToL2CLM_infiniteVariateSpace_eq
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (hL2_γ : ∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ,
      MemLp (⇑f) 2 (infiniteDomainMeasure (scalarKernel H) γ μ)) :
    rkhsToL2CLM hL2_γ =
      infiniteVariateToDomainL2CLM hL2 hA hS_inj γ
        (bddAbove_of_forall_memLp_infiniteVariateSpace hL2 γ hX_meas hX_ae hL2_γ)
        hX_meas hX_ae := by
  ext f : 1
  refine Lp.ext ?_
  let hbdd := bddAbove_of_forall_memLp_infiniteVariateSpace hL2 γ hX_meas hX_ae hL2_γ
  filter_upwards [coeFn_rkhsToL2CLM hL2_γ f,
    coeFn_infiniteVariateToDomainL2CLM hL2 hA hS_inj γ hbdd hX_meas hX_ae f] with x hx1 hx2
  exact hx1.trans hx2.symm

/-! ### 3. Unconditional Main Theorem `InfDimThm` on `rkhsToL2CLM hL2_γ` -/

/-- **Cofinite compactness criterion for `rkhsToL2CLM hL2_γ` (Theorem `InfDimThm` of
`arXiv:2206.07432v1`)**: without any auxiliary boundedness assumption, `rkhsToL2CLM hL2_γ` is
compact if and only if `u ↦ γ u * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card)` tends to `0` along
`Filter.cofinite`. -/
theorem isCompactOperator_rkhsToL2CLM_infiniteVariateSpace_iff_tendsto_cofinite
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2))
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (hL2_γ : ∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ,
      MemLp (⇑f) 2 (infiniteDomainMeasure (scalarKernel H) γ μ)) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2_γ) ↔
      Tendsto (fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card))
        Filter.cofinite (𝓝 0) := by
  let hbdd := bddAbove_of_forall_memLp_infiniteVariateSpace hL2 γ hX_meas hX_ae hL2_γ
  rw [rkhsToL2CLM_infiniteVariateSpace_eq hL2 hA hS_inj γ hX_meas hX_ae hL2_γ]
  exact isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_cofinite
    hL2 hA hS hS_inj γ hbdd hX_meas hX_ae

/-- **Sequential compactness criterion for `rkhsToL2CLM hL2_γ` along an enumeration of
$\mathcal{U}_\gamma$**: for any bijection `e : ℕ ≃ activeSubsets γ`, `rkhsToL2CLM hL2_γ` is
compact if and only if `γ (e j) * ‖rkhsToL2CLM hL2‖ ^ (2 * (e j).card) → 0` as `j → ∞`. -/
theorem isCompactOperator_rkhsToL2CLM_infiniteVariateSpace_iff_tendsto_atTop_enum
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2))
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (hL2_γ : ∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ,
      MemLp (⇑f) 2 (infiniteDomainMeasure (scalarKernel H) γ μ))
    (e : ℕ ≃ activeSubsets γ) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2_γ) ↔
      Tendsto (fun j : ℕ ↦ γ (e j).1 * ‖rkhsToL2CLM hL2‖ ^ (2 * (e j).1.card))
        atTop (𝓝 0) := by
  let hbdd := bddAbove_of_forall_memLp_infiniteVariateSpace hL2 γ hX_meas hX_ae hL2_γ
  rw [rkhsToL2CLM_infiniteVariateSpace_eq hL2 hA hS_inj γ hX_meas hX_ae hL2_γ]
  exact isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_atTop_enum
    hL2 hA hS hS_inj γ hbdd hX_meas hX_ae e

/-- **Main infinite-variate compactness theorem (Theorem `InfDimThm` of `arXiv:2206.07432v1`)**:
when the univariate embedding `rkhsToL2CLM hL2` is compact, for any enumeration
`e : ℕ ≃ activeSubsets γ` of $\mathcal{U}_\gamma$, the canonical infinite-variate identity
embedding `rkhsToL2CLM hL2_γ` is compact if and only if
`Filter.limsup (fun j ↦ γ (e j) * ‖rkhsToL2CLM hL2‖ ^ (2 * (e j).card)) atTop = 0`. -/
theorem isCompactOperator_rkhsToL2CLM_infiniteVariateSpace_iff_limsup_eq_zero
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2))
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (hL2_γ : ∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ,
      MemLp (⇑f) 2 (infiniteDomainMeasure (scalarKernel H) γ μ))
    (e : ℕ ≃ activeSubsets γ) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2_γ) ↔
      Filter.limsup (fun j : ℕ ↦ γ (e j).1 * ‖rkhsToL2CLM hL2‖ ^ (2 * (e j).1.card))
        atTop = 0 := by
  let hbdd := bddAbove_of_forall_memLp_infiniteVariateSpace hL2 γ hX_meas hX_ae hL2_γ
  rw [rkhsToL2CLM_infiniteVariateSpace_eq hL2 hA hS_inj γ hX_meas hX_ae hL2_γ]
  exact isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_eq_zero
    hL2 hA hS hS_inj γ hbdd hX_meas hX_ae e

/-- Sequence-indexed formulation of Theorem `InfDimThm` on `rkhsToL2CLM hL2_γ` for any
enumeration `u : ℕ → Finset ℕ` bijecting `Set.univ` onto `activeSubsets γ`. -/
theorem isCompactOperator_rkhsToL2CLM_infiniteVariateSpace_iff_limsup_bijOn_eq_zero
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2))
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hX_meas : MeasurableSet (infiniteDomain (scalarKernel H) γ))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (hL2_γ : ∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ,
      MemLp (⇑f) 2 (infiniteDomainMeasure (scalarKernel H) γ μ))
    {u : ℕ → Finset ℕ} (hu : BijOn u univ (activeSubsets γ)) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2_γ) ↔
      Filter.limsup (fun j : ℕ ↦ γ (u j) * ‖rkhsToL2CLM hL2‖ ^ (2 * (u j).card))
        atTop = 0 := by
  let hbdd := bddAbove_of_forall_memLp_infiniteVariateSpace hL2 γ hX_meas hX_ae hL2_γ
  rw [rkhsToL2CLM_infiniteVariateSpace_eq hL2 hA hS_inj γ hX_meas hX_ae hL2_γ]
  exact isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_bijOn_eq_zero
    hL2 hA hS hS_inj γ hbdd hX_meas hX_ae hu

end InfiniteVariateMain

end Papers.arxiv_2206_07432

end
