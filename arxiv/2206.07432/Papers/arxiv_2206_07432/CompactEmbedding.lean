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

public import Papers.arxiv_2206_07432.CompactOperator
public import Papers.arxiv_2206_07432.Defs
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Compact Embeddings of Reproducing Kernel Hilbert Spaces into $L^2(\Omega, \mu)$

Necessary and sufficient kernel criteria, Hilbert–Schmidt diagonal trace characterizations, and
product-$L^2$ sufficiency conditions for compactness of the canonical identity embedding
`S : H →L[ℝ] Lp ℝ 2 μ` (`rkhsToL2CLM`) of a scalar reproducing kernel Hilbert space into
$L^2(\Omega, \mu)$:

1. **Weak-zero convergence in an RKHS**: equivalence between weak convergence to `0` in `H` and
   norm-boundedness together with pointwise convergence to `0` on `Ω`
   (`tendstoWeakZero_rkhs_iff`).
2. **Diagonal kernel trace and Hilbert–Schmidt embedding**: `μ`-almost-everywhere strong
   measurability of the kernel diagonal `t ↦ scalarKernel H t t` for separable `H`
   (`aeStronglyMeasurable_scalarKernel_diag`), equivalence between `μ`-integrability of the
   diagonal and membership of `rkhsToL2CLM hL2` in the Hilbert–Schmidt operator ideal
   (`integrable_scalarKernel_diag_iff_mem_hilbertSchmidt`), exact Hilbert–Schmidt squared norm
   formula `(rkhsToL2CLM hL2).hilbertSchmidtNorm ^ 2 = ∫ t, scalarKernel H t t ∂μ`
   (`hilbertSchmidtNorm_sq_rkhsToL2CLM`), and resulting compactness
   (`isCompactOperator_rkhsToL2CLM_of_integrable_scalarKernel_diag`).
3. **Kernel and integral-operator characterization of compact $L^2$ embeddings**: seven-way
   equivalence (`isCompactOperator_rkhsToL2CLM_tfae`) between compactness of `rkhsToL2CLM`,
   compactness of all or any one of the three kernel integral operators `rkhsIntegralOpHH`,
   `rkhsIntegralOpHL2`, `rkhsIntegralOpL2L2`, and decay to `0` of the iterated squared integral
   `∫ s, (∫ t, scalarKernel H s t * f n t ∂μ) ^ 2 ∂μ` along norm-bounded sequences converging
   pointwise to `0`, together with individual `↔` characterizations and the direct Kolmogorov-space
   specialization (`isCompactOperator_kolmogorov_rkhsToL2CLM_tfae`).
4. **Product-$L^2$ kernel sufficiency**: compactness of `rkhsIntegralOpL2L2` and `rkhsToL2CLM`
   whenever `(s, t) ↦ scalarKernel H s t` belongs to $L^2(\Omega \times \Omega, \mu \otimes \mu)$
   for $\sigma$-finite `μ` (`isCompactOperator_rkhsIntegralOpL2L2_of_memLp_prod`,
   `isCompactOperator_rkhsToL2CLM_of_memLp_prod`, `isCompactOperator_kolmogorov_of_memLp_prod`).

## Main declarations

* `tendstoWeakZero_rkhs_iff`
* `aeStronglyMeasurable_scalarKernel_diag`, `integrable_scalarKernel_diag_iff_mem_hilbertSchmidt`,
  `hilbertSchmidtNorm_sq_rkhsToL2CLM`,
  `isCompactOperator_rkhsToL2CLM_of_integrable_scalarKernel_diag`
* `isCompactOperator_rkhsIntegralOpHH_iff`, `isCompactOperator_rkhsIntegralOpHL2_iff`,
  `isCompactOperator_rkhsIntegralOpL2L2_iff`,
  `isCompactOperator_rkhsToL2CLM_iff_forall_bounded_tendsto_zero`,
  `isCompactOperator_rkhsToL2CLM_tfae`, `isCompactOperator_kolmogorov_rkhsToL2CLM_tfae`
* `isCompactOperator_rkhsIntegralOpL2L2_of_memLp_prod`,
  `isCompactOperator_rkhsToL2CLM_of_memLp_prod`, `isCompactOperator_kolmogorov_of_memLp_prod`

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 1, `\label{kDiag}` (lines 162–166): `aeStronglyMeasurable_scalarKernel_diag`,
    `integrable_scalarKernel_diag_iff_mem_hilbertSchmidt`, `hilbertSchmidtNorm_sq_rkhsToL2CLM`,
    `isCompactOperator_rkhsToL2CLM_of_integrable_scalarKernel_diag`.
  - Section 1.1, `\label{MainTheorem}` and weak-zero characterization in its proof (lines 205–218,
    251–288): `tendstoWeakZero_rkhs_iff`, `isCompactOperator_rkhsIntegralOpHH_iff`,
    `isCompactOperator_rkhsIntegralOpHL2_iff`, `isCompactOperator_rkhsIntegralOpL2L2_iff`,
    `isCompactOperator_rkhsToL2CLM_iff_forall_bounded_tendsto_zero`,
    `isCompactOperator_rkhsToL2CLM_tfae`, `isCompactOperator_kolmogorov_rkhsToL2CLM_tfae`.
  - Section 1.1, product-$L^2$ corollary (lines 306–312):
    `isCompactOperator_rkhsIntegralOpL2L2_of_memLp_prod`,
    `isCompactOperator_rkhsToL2CLM_of_memLp_prod`, `isCompactOperator_kolmogorov_of_memLp_prod`.
-/

public section

namespace Papers.arxiv_2206_07432

open Bornology Filter MeasureTheory RKHS Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Weak-Zero Convergence in a Scalar Reproducing Kernel Hilbert Space -/

section WeakZero

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

/-- In a scalar reproducing kernel Hilbert space `H` of functions `Ω → ℝ`, a sequence `f : ℕ → H`
converges weakly to `0` if and only if its range is norm-bounded and `f n s → 0` as `n → ∞` for
every point `s : Ω`. -/
theorem tendstoWeakZero_rkhs_iff {f : ℕ → H} :
    TendstoWeakZero f ↔
      IsBounded (range f) ∧ ∀ s : Ω, Tendsto (fun n ↦ f n s) atTop (𝓝 0) := by
  constructor
  · intro hf
    refine ⟨isBounded_range_of_tendstoWeakZero hf, fun s ↦ ?_⟩
    have hinner :=
      (tendstoWeakZero_iff_forall_inner f).mp hf (RKHS.kerFun H s 1)
    exact hinner.congr fun n ↦ inner_kerFun_one (f n) s
  · rintro ⟨hbdd, hpt⟩
    rw [tendstoWeakZero_iff_forall_inner]
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    let B : ℝ := max M 0 + 1
    have hB_pos : 0 < B := by positivity
    have hfB : ∀ n, ‖f n‖ ≤ B := fun n ↦
      (hM _ (mem_range_self n)).trans ((le_max_left M 0).trans (by linarith))
    let S : Submodule ℝ H :=
      { carrier := {g : H | Tendsto (fun n ↦ ⟪f n, g⟫_ℝ) atTop (𝓝 0)}
        zero_mem' := by simp
        add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
          rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
          have hadd := h₁.add h₂
          rw [add_zero] at hadd
          exact hadd.congr fun n ↦ (inner_add_right _ _ _).symm
        smul_mem' := fun c {g} hg ↦ by
          rw [Set.mem_ofPred_eq] at hg ⊢
          have hsmul := hg.const_mul c
          rw [mul_zero] at hsmul
          exact hsmul.congr fun n ↦ (inner_smul_right _ _ _).symm }
    have hS_closed : IsClosed (S : Set H) := by
      refine isClosed_of_closure_subset fun g hg ↦ ?_
      change Tendsto (fun n ↦ ⟪f n, g⟫_ℝ) atTop (𝓝 0)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hδ : 0 < ε / (2 * B) := div_pos hε (by positivity)
      obtain ⟨h, hhS, hdist⟩ := Metric.mem_closure_iff.mp hg (ε / (2 * B)) hδ
      rw [dist_eq_norm] at hdist
      have hh_lim : ∀ᶠ n in atTop, dist ⟪f n, h⟫_ℝ 0 < ε / 2 :=
        Metric.tendsto_nhds.mp hhS (ε / 2) (half_pos hε)
      filter_upwards [hh_lim] with n hn
      rw [Real.dist_eq, sub_zero] at hn ⊢
      have hsplit : ⟪f n, g⟫_ℝ = ⟪f n, g - h⟫_ℝ + ⟪f n, h⟫_ℝ := by
        rw [← inner_add_right, sub_add_cancel]
      have hterm1 : |⟪f n, g - h⟫_ℝ| < ε / 2 := calc
        |⟪f n, g - h⟫_ℝ| ≤ ‖f n‖ * ‖g - h‖ := abs_real_inner_le_norm _ _
        _ ≤ B * ‖g - h‖ := mul_le_mul_of_nonneg_right (hfB n) (norm_nonneg _)
        _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hdist hB_pos
        _ = ε / 2 := by field_simp
      calc
        |⟪f n, g⟫_ℝ| = |⟪f n, g - h⟫_ℝ + ⟪f n, h⟫_ℝ| := by rw [hsplit]
        _ ≤ |⟪f n, g - h⟫_ℝ| + |⟪f n, h⟫_ℝ| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hterm1 hn
        _ = ε := add_halves ε
    have hspan_le : Submodule.span ℝ {RKHS.kerFun H s v | (s : Ω) (v : ℝ)} ≤ S := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, v, rfl⟩
      have h1 : RKHS.kerFun H s 1 ∈ S :=
        (hpt s).congr fun n ↦ (inner_kerFun_one (f n) s).symm
      have hv : RKHS.kerFun H s v = v • RKHS.kerFun H s 1 := by
        simpa using (RKHS.kerFun H s).map_smul v (1 : ℝ)
      rw [SetLike.mem_coe, hv]
      exact S.smul_mem v h1
    have htop : (⊤ : Submodule ℝ H) ≤ S := by
      rw [← RKHS.kerFun_dense H, ← hS_closed.submodule_topologicalClosure_eq]
      exact Submodule.topologicalClosure_mono hspan_le
    intro g
    exact htop Submodule.mem_top

end WeakZero

/-! ### 2. Diagonal Kernel Trace and Hilbert–Schmidt Characterization -/

section HilbertSchmidt

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℝ H Ω ℝ]

omit [MeasurableSpace Ω] [CompleteSpace H] [RKHS ℝ H Ω ℝ] in
private lemma countable_of_orthonormal {ι : Type*} {v : ι → H} (hv : Orthonormal ℝ v) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  rw [dist_eq_norm]
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v i - v j‖ ^ 2 := by
    rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  have hnorm : 1 ≤ ‖v i - v j‖ := by
    nlinarith [norm_nonneg (v i - v j)]
  linarith

omit [MeasurableSpace Ω] [SeparableSpace H] in
private lemma hasSum_sq_hilbertBasis_eq_scalarKernel_diag {ι : Type*} (b : HilbertBasis ι ℝ H)
    (t : Ω) : HasSum (fun i : ι ↦ (b i t) ^ 2) (scalarKernel H t t) := by
  have h := b.hasSum_inner_mul_inner (RKHS.kerFun H t 1) (RKHS.kerFun H t 1)
  rw [real_inner_self_eq_norm_sq, norm_kerFun_one_sq] at h
  refine h.congr_fun fun i ↦ ?_
  rw [real_inner_comm (b i) (RKHS.kerFun H t 1), inner_kerFun_one, sq]

omit [MeasurableSpace Ω] [SeparableSpace H] in
private lemma ofReal_scalarKernel_diag_eq_tsum {ι : Type*} (b : HilbertBasis ι ℝ H) (t : Ω) :
    ENNReal.ofReal (scalarKernel H t t) = ∑' i : ι, ENNReal.ofReal ((b i t) ^ 2) := by
  have h := hasSum_sq_hilbertBasis_eq_scalarKernel_diag b t
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ sq_nonneg (b i t)) h.summable]

omit [SeparableSpace H] in
private lemma enorm_sq_rkhsToL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) :
    ‖rkhsToL2CLM hL2 f‖ₑ ^ 2 = ∫⁻ t, ENNReal.ofReal ((f t) ^ 2) ∂μ := by
  have hnorm_sq : ‖rkhsToL2CLM hL2 f‖ ^ 2 = ∫ t, (f t) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rkhsToL2CLM hL2 f] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, sq]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm_sq,
    ofReal_integral_eq_lintegral_ofReal (hL2 f).integrable_sq
      (Eventually.of_forall fun t ↦ sq_nonneg (f t))]

private lemma hilbertSchmidtEnergy_rkhsToL2CLM_eq_lintegral {ι : Type*} (b : HilbertBasis ι ℝ H)
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    (rkhsToL2CLM hL2).hilbertSchmidtEnergy b =
      ∫⁻ t, ENNReal.ofReal (scalarKernel H t t) ∂μ := by
  have : Countable ι := countable_of_orthonormal b.orthonormal
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [enorm_sq_rkhsToL2CLM hL2]
  rw [← MeasureTheory.lintegral_tsum fun i ↦
    (((hL2 (b i)).aestronglyMeasurable.aemeasurable).pow_const 2).ennreal_ofReal]
  refine lintegral_congr fun t ↦ ?_
  exact (ofReal_scalarKernel_diag_eq_tsum b t).symm

/-- For a separable scalar reproducing kernel Hilbert space `H` continuously embedded into
$L^2(\Omega, \mu)$, the diagonal `t ↦ scalarKernel H t t` is `μ`-almost-everywhere strongly
measurable. -/
theorem aeStronglyMeasurable_scalarKernel_diag (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    AEStronglyMeasurable (fun t : Ω ↦ scalarKernel H t t) μ := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable ι := countable_of_orthonormal b.orthonormal
  have hmeas_ofReal : AEMeasurable (fun t : Ω ↦ ENNReal.ofReal (scalarKernel H t t)) μ := by
    have heq : (fun t : Ω ↦ ENNReal.ofReal (scalarKernel H t t)) =
        fun t : Ω ↦ ∑' i : ι, ENNReal.ofReal ((b i t) ^ 2) :=
      funext (ofReal_scalarKernel_diag_eq_tsum b)
    rw [heq]
    exact AEMeasurable.tsum fun i ↦
      (((hL2 (b i)).aestronglyMeasurable.aemeasurable).pow_const 2).ennreal_ofReal
  have hmeas : AEMeasurable (fun t : Ω ↦ scalarKernel H t t) μ := by
    have heq : (fun t : Ω ↦ scalarKernel H t t) =
        fun t : Ω ↦ (ENNReal.ofReal (scalarKernel H t t)).toReal :=
      funext fun t ↦ (ENNReal.toReal_ofReal (scalarKernel_diag_nonneg t)).symm
    rw [heq]
    exact ENNReal.measurable_toReal.comp_aemeasurable hmeas_ofReal
  exact hmeas.aestronglyMeasurable

/-- **Hilbert–Schmidt characterization of the $L^2$ identity embedding**: for a separable scalar
reproducing kernel Hilbert space `H` embedded into $L^2(\Omega, \mu)$, the diagonal
`t ↦ scalarKernel H t t` is `μ`-integrable if and only if `rkhsToL2CLM hL2` belongs to the
Hilbert–Schmidt operator ideal. -/
theorem integrable_scalarKernel_diag_iff_mem_hilbertSchmidt (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    Integrable (fun t : Ω ↦ scalarKernel H t t) μ ↔
      rkhsToL2CLM hL2 ∈
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H
          (Lp ℝ 2 μ)).finiteSubmodule := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
    hilbertSchmidtEnergy_rkhsToL2CLM_eq_lintegral b hL2, Integrable,
    and_iff_right (aeStronglyMeasurable_scalarKernel_diag hL2),
    hasFiniteIntegral_iff_ofReal (Eventually.of_forall (scalarKernel_diag_nonneg (H := H))),
    lt_top_iff_ne_top]

/-- When the diagonal `t ↦ scalarKernel H t t` of a separable scalar reproducing kernel Hilbert
space `H` is `μ`-integrable, the squared Hilbert–Schmidt norm of `rkhsToL2CLM hL2` equals the
diagonal integral `∫ t, scalarKernel H t t ∂μ`. -/
theorem hilbertSchmidtNorm_sq_rkhsToL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hint : Integrable (fun t : Ω ↦ scalarKernel H t t) μ) :
    (rkhsToL2CLM hL2).hilbertSchmidtNorm ^ 2 = ∫ t, scalarKernel H t t ∂μ := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  rw [(rkhsToL2CLM hL2).sq_hilbertSchmidtNorm b,
    hilbertSchmidtEnergy_rkhsToL2CLM_eq_lintegral b hL2,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (scalarKernel_diag_nonneg (H := H))),
    ENNReal.toReal_ofReal (integral_nonneg (scalarKernel_diag_nonneg (H := H)))]

/-- For a separable scalar reproducing kernel Hilbert space `H` embedded into $L^2(\Omega, \mu)$,
`μ`-integrability of the diagonal `t ↦ scalarKernel H t t` implies that `rkhsToL2CLM hL2` is a
compact operator. -/
theorem isCompactOperator_rkhsToL2CLM_of_integrable_scalarKernel_diag
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hint : Integrable (fun t : Ω ↦ scalarKernel H t t) μ) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  have hmem := (integrable_scalarKernel_diag_iff_mem_hilbertSchmidt hL2).mp hint
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b] at hmem
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top hmem

end HilbertSchmidt

/-! ### 3. Main Characterization of Compact RKHS-to-$L^2$ Embeddings -/

section MainCharacterization

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private lemma tendsto_zero_iff_norm_sq_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} :
    Tendsto u atTop (𝓝 0) ↔ Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h).pow 2
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖u n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- The integral operator `rkhsIntegralOpHH hL2 : H →L[ℝ] H` is compact if and only if the
identity embedding `rkhsToL2CLM hL2 : H →L[ℝ] Lp ℝ 2 μ` is compact. -/
theorem isCompactOperator_rkhsIntegralOpHH_iff (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    IsCompactOperator ⇑(rkhsIntegralOpHH hL2) ↔ IsCompactOperator ⇑(rkhsToL2CLM hL2) := by
  rw [rkhsIntegralOpHH_eq_adjoint_comp, isCompactOperator_adjoint_comp_self_iff]

/-- The integral operator `rkhsIntegralOpHL2 hL2 : H →L[ℝ] Lp ℝ 2 μ` is compact if and only if
the identity embedding `rkhsToL2CLM hL2 : H →L[ℝ] Lp ℝ 2 μ` is compact. -/
theorem isCompactOperator_rkhsIntegralOpHL2_iff (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    IsCompactOperator ⇑(rkhsIntegralOpHL2 hL2) ↔ IsCompactOperator ⇑(rkhsToL2CLM hL2) := by
  rw [rkhsIntegralOpHL2_eq_comp_adjoint_comp,
    isCompactOperator_self_comp_adjoint_comp_self_iff]

/-- The integral operator `rkhsIntegralOpL2L2 hL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` is compact if and
only if the identity embedding `rkhsToL2CLM hL2 : H →L[ℝ] Lp ℝ 2 μ` is compact. -/
theorem isCompactOperator_rkhsIntegralOpL2L2_iff (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    IsCompactOperator ⇑(rkhsIntegralOpL2L2 hL2) ↔ IsCompactOperator ⇑(rkhsToL2CLM hL2) := by
  rw [rkhsIntegralOpL2L2_eq_comp_adjoint,
    isCompactOperator_self_comp_adjoint_iff]

/-- **Kernel sequential characterization of compact RKHS embeddings into $L^2(\Omega, \mu)$**:
`rkhsToL2CLM hL2` is compact if and only if for every norm-bounded sequence `f : ℕ → H`
converging pointwise to `0` on `Ω`, the iterated squared integral
`∫ s, (∫ t, scalarKernel H s t * f n t ∂μ) ^ 2 ∂μ` tends to `0` as `n → ∞`. -/
theorem isCompactOperator_rkhsToL2CLM_iff_forall_bounded_tendsto_zero
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2) ↔
      ∀ f : ℕ → H, IsBounded (range f) →
        (∀ t : Ω, Tendsto (fun n ↦ f n t) atTop (𝓝 0)) →
        Tendsto (fun n ↦ ∫ s, (∫ t, scalarKernel H s t * f n t ∂μ) ^ 2 ∂μ) atTop (𝓝 0) := by
  rw [← isCompactOperator_rkhsIntegralOpHL2_iff hL2,
    isCompactOperator_iff_forall_tendstoWeakZero]
  refine forall_congr' fun f ↦ ?_
  rw [tendstoWeakZero_rkhs_iff, tendsto_zero_iff_norm_sq_tendsto_zero, and_imp]
  simp_rw [norm_sq_rkhsIntegralOpHL2 hL2]

/-- **Seven-way characterization of compact RKHS-to-$L^2$ embeddings**: compactness of the
identity embedding `rkhsToL2CLM hL2`, compactness of all (or any one) of the three integral
operators `rkhsIntegralOpHH hL2`, `rkhsIntegralOpHL2 hL2`, and `rkhsIntegralOpL2L2 hL2`, and
vanishing of `∫ s, (∫ t, scalarKernel H s t * f n t ∂μ) ^ 2 ∂μ` along all norm-bounded pointwise
null sequences in `H` are equivalent. -/
theorem isCompactOperator_rkhsToL2CLM_tfae (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    List.TFAE
      [IsCompactOperator ⇑(rkhsToL2CLM hL2),
       IsCompactOperator ⇑(rkhsIntegralOpHH hL2) ∧
         IsCompactOperator ⇑(rkhsIntegralOpHL2 hL2) ∧
         IsCompactOperator ⇑(rkhsIntegralOpL2L2 hL2),
       IsCompactOperator ⇑(rkhsIntegralOpHH hL2) ∨
         IsCompactOperator ⇑(rkhsIntegralOpHL2 hL2) ∨
         IsCompactOperator ⇑(rkhsIntegralOpL2L2 hL2),
       IsCompactOperator ⇑(rkhsIntegralOpHH hL2),
       IsCompactOperator ⇑(rkhsIntegralOpHL2 hL2),
       IsCompactOperator ⇑(rkhsIntegralOpL2L2 hL2),
       ∀ f : ℕ → H, IsBounded (range f) →
         (∀ t : Ω, Tendsto (fun n ↦ f n t) atTop (𝓝 0)) →
         Tendsto (fun n ↦ ∫ s, (∫ t, scalarKernel H s t * f n t ∂μ) ^ 2 ∂μ) atTop (𝓝 0)] := by
  tfae_have 1 ↔ 4 := (isCompactOperator_rkhsIntegralOpHH_iff hL2).symm
  tfae_have 1 ↔ 5 := (isCompactOperator_rkhsIntegralOpHL2_iff hL2).symm
  tfae_have 1 ↔ 6 := (isCompactOperator_rkhsIntegralOpL2L2_iff hL2).symm
  tfae_have 1 → 2 := fun h1 ↦
    ⟨(isCompactOperator_rkhsIntegralOpHH_iff hL2).mpr h1,
     (isCompactOperator_rkhsIntegralOpHL2_iff hL2).mpr h1,
     (isCompactOperator_rkhsIntegralOpL2L2_iff hL2).mpr h1⟩
  tfae_have 2 → 3 := fun h2 ↦ Or.inl h2.1
  tfae_have 3 → 1
  | Or.inl h4 => (isCompactOperator_rkhsIntegralOpHH_iff hL2).mp h4
  | Or.inr (Or.inl h5) => (isCompactOperator_rkhsIntegralOpHL2_iff hL2).mp h5
  | Or.inr (Or.inr h6) => (isCompactOperator_rkhsIntegralOpL2L2_iff hL2).mp h6
  tfae_have 1 ↔ 7 := isCompactOperator_rkhsToL2CLM_iff_forall_bounded_tendsto_zero hL2
  tfae_finish

end MainCharacterization

section MainCharacterizationKolmogorov

/-- **Seven-way characterization of compact embeddings for Kolmogorov realizations**: for any
positive-semidefinite kernel `k : Ω → Ω → ℝ` whose Kolmogorov reproducing kernel Hilbert space
`hk.KolmogorovSpace` embeds into $L^2(\Omega, \mu)$, compactness of `rkhsToL2CLM hL2`,
compactness of all or any one of `rkhsIntegralOpHH hL2`, `rkhsIntegralOpHL2 hL2`, and
`rkhsIntegralOpL2L2 hL2`, and vanishing of `∫ s, (∫ t, k s t * f n t ∂μ) ^ 2 ∂μ` along all
norm-bounded pointwise null sequences in `hk.KolmogorovSpace` are equivalent. -/
theorem isCompactOperator_kolmogorov_rkhsToL2CLM_tfae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k)
    (hL2 : ∀ f : hk.KolmogorovSpace, MemLp (⇑f) 2 μ) :
    List.TFAE
      [IsCompactOperator ⇑(rkhsToL2CLM hL2),
       IsCompactOperator ⇑(rkhsIntegralOpHH hL2) ∧
         IsCompactOperator ⇑(rkhsIntegralOpHL2 hL2) ∧
         IsCompactOperator ⇑(rkhsIntegralOpL2L2 hL2),
       IsCompactOperator ⇑(rkhsIntegralOpHH hL2) ∨
         IsCompactOperator ⇑(rkhsIntegralOpHL2 hL2) ∨
         IsCompactOperator ⇑(rkhsIntegralOpL2L2 hL2),
       IsCompactOperator ⇑(rkhsIntegralOpHH hL2),
       IsCompactOperator ⇑(rkhsIntegralOpHL2 hL2),
       IsCompactOperator ⇑(rkhsIntegralOpL2L2 hL2),
       ∀ f : ℕ → hk.KolmogorovSpace, IsBounded (range f) →
         (∀ t : Ω, Tendsto (fun n ↦ f n t) atTop (𝓝 0)) →
         Tendsto (fun n ↦ ∫ s, (∫ t, k s t * f n t ∂μ) ^ 2 ∂μ) atTop (𝓝 0)] := by
  have h := isCompactOperator_rkhsToL2CLM_tfae (H := hk.KolmogorovSpace) hL2
  simpa only [scalarKernel_kolmogorovSpace] using h

end MainCharacterizationKolmogorov

/-! ### 4. Product $L^2(\Omega \times \Omega, \mu \otimes \mu)$ Sufficiency Corollary -/

section ProductL2

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- If `H` embeds into $L^2(\Omega, \mu)$ for a $\sigma$-finite measure `μ` and the kernel
`(s, t) ↦ scalarKernel H s t` belongs to $L^2(\Omega \times \Omega, \mu \otimes \mu)$, then the
integral operator `rkhsIntegralOpL2L2 hL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` is compact. -/
theorem isCompactOperator_rkhsIntegralOpL2L2_of_memLp_prod (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hk2 : MemLp (fun p : Ω × Ω ↦ scalarKernel H p.1 p.2) 2 (μ.prod μ)) :
    IsCompactOperator ⇑(rkhsIntegralOpL2L2 hL2) := by
  rw [isCompactOperator_iff_forall_tendstoWeakZero]
  intro g hg
  rw [tendsto_zero_iff_norm_sq_tendsto_zero]
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_of_tendstoWeakZero hg)
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hgM : ∀ n, ‖g n‖ ≤ M := fun n ↦ (hM₀ _ (mem_range_self n)).trans (le_max_left M₀ 0)
  let K : Ω → Lp ℝ 2 μ := fun s ↦
    (memLp_scalarKernel_left hL2 s).toLp (fun t ↦ scalarKernel H s t)
  let h : ℕ → Ω → ℝ := fun n s ↦ ∫ t, scalarKernel H s t * g n t ∂μ
  have hh_inner : ∀ (n : ℕ) (s : Ω), h n s = ⟪g n, K s⟫_ℝ := fun n s ↦ by
    rw [real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_scalarKernel_left hL2 s).coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  have hK_norm_sq : ∀ s : Ω, ‖K s‖ ^ 2 = ∫ t, ‖(scalarKernel H s t) ^ 2‖ ∂μ := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_scalarKernel_left hL2 s).coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, ← sq, Real.norm_of_nonneg (sq_nonneg _)]
  have hK_int : Integrable (fun s : Ω ↦ M ^ 2 * ‖K s‖ ^ 2) μ := by
    have hslice : Integrable (fun s : Ω ↦ ∫ t, ‖(scalarKernel H s t) ^ 2‖ ∂μ) μ :=
      (hk2.integrable_sq).integral_norm_prod_left
    exact (hslice.congr (Eventually.of_forall fun s ↦ (hK_norm_sq s).symm)).const_mul (M ^ 2)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (fun s ↦ (h n s) ^ 2) μ := fun n ↦
    ((Lp.memLp (rkhsIntegralOpL2L2 hL2 (g n))).ae_eq
      (coeFn_rkhsIntegralOpL2L2 hL2 (g n))).integrable_sq.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ s ∂μ, ‖(h n s) ^ 2‖ ≤ M ^ 2 * ‖K s‖ ^ 2 := fun n ↦
    Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, hh_inner]
      have habs : |⟪g n, K s⟫_ℝ| ≤ M * ‖K s‖ := calc
        |⟪g n, K s⟫_ℝ| ≤ ‖g n‖ * ‖K s‖ := abs_real_inner_le_norm _ _
        _ ≤ M * ‖K s‖ := mul_le_mul_of_nonneg_right (hgM n) (norm_nonneg _)
      calc
        |⟪g n, K s⟫_ℝ| ^ 2 ≤ (M * ‖K s‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = M ^ 2 * ‖K s‖ ^ 2 := mul_pow _ _ 2
  have hF_lim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ (h n s) ^ 2) atTop (𝓝 0) :=
    Eventually.of_forall fun s ↦ by
      have hw := (tendstoWeakZero_iff_forall_inner g).mp hg (K s)
      have hlin : Tendsto (fun n ↦ h n s) atTop (𝓝 0) :=
        hw.congr fun n ↦ (hh_inner n s).symm
      simpa using hlin.pow 2
  have hdom := tendsto_integral_of_dominated_convergence (fun s ↦ M ^ 2 * ‖K s‖ ^ 2)
    hF_meas hK_int hF_bound hF_lim
  rw [integral_zero] at hdom
  refine hdom.congr fun n ↦ ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine (integral_congr_ae ?_).symm
  filter_upwards [coeFn_rkhsIntegralOpL2L2 hL2 (g n)] with s hs
  rw [hs, RCLike.inner_apply, conj_trivial, sq]

/-- **Product-$L^2$ sufficiency for compact RKHS embeddings**: if `H` embeds into
$L^2(\Omega, \mu)$ for a $\sigma$-finite measure `μ` and `(s, t) ↦ scalarKernel H s t` belongs to
$L^2(\Omega \times \Omega, \mu \otimes \mu)$, then the identity embedding `rkhsToL2CLM hL2` is
compact. -/
theorem isCompactOperator_rkhsToL2CLM_of_memLp_prod (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hk2 : MemLp (fun p : Ω × Ω ↦ scalarKernel H p.1 p.2) 2 (μ.prod μ)) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2) :=
  (isCompactOperator_rkhsIntegralOpL2L2_iff hL2).mp
    (isCompactOperator_rkhsIntegralOpL2L2_of_memLp_prod hL2 hk2)

end ProductL2

section ProductL2Kolmogorov

/-- **Product-$L^2$ sufficiency for Kolmogorov realizations**: if `k : Ω → Ω → ℝ` is positive
semidefinite, its Kolmogorov space `hk.KolmogorovSpace` embeds into $L^2(\Omega, \mu)$ for a
$\sigma$-finite measure `μ`, and `(s, t) ↦ k s t` belongs to
$L^2(\Omega \times \Omega, \mu \otimes \mu)$, then `rkhsToL2CLM hL2` is compact. -/
theorem isCompactOperator_kolmogorov_of_memLp_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k)
    (hL2 : ∀ f : hk.KolmogorovSpace, MemLp (⇑f) 2 μ)
    (hk2 : MemLp (fun p : Ω × Ω ↦ k p.1 p.2) 2 (μ.prod μ)) :
    IsCompactOperator ⇑(rkhsToL2CLM hL2) := by
  refine isCompactOperator_rkhsToL2CLM_of_memLp_prod (H := hk.KolmogorovSpace) hL2 ?_
  have heq : (fun p : Ω × Ω ↦ scalarKernel hk.KolmogorovSpace p.1 p.2) =
      fun p : Ω × Ω ↦ k p.1 p.2 :=
    funext fun p ↦ scalarKernel_kolmogorovSpace hk p.1 p.2
  rwa [heq]

end ProductL2Kolmogorov

end Papers.arxiv_2206_07432

end
