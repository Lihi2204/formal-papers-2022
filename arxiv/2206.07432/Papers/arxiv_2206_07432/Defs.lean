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

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import PaperLib.Analysis.PositiveDefinite.KernelTensorPower
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Scalar Reproducing Kernels, $L^2$ Embeddings, Integral Operators, and Infinite-Variate Spaces

Foundational carriers, operators, and reproducing-kernel identities for scalar reproducing kernel
Hilbert spaces continuously embedded into $L^2(\Omega, \mu)$ and weighted infinite-variate tensor
sums on countable product domains:

1. **Scalar reproducing kernel interface**: extraction of the real-valued kernel
   `scalarKernel H s t = RKHS.kernel H s t 1` on `[RKHS ℝ H Ω ℝ]`, symmetry, diagonal
   nonnegativity, Cauchy–Schwarz bound, reproducing inner-product formula, positive
   semidefiniteness, and Kolmogorov realization recovery (`scalarKernel_kolmogorovSpace`).
2. **Closed-graph $L^2$ identity embedding**: construction of the continuous linear embedding
   `rkhsToL2CLM` from pointwise $L^2$ membership `∀ f : H, MemLp (⇑f) 2 μ` via the closed
   graph theorem, and equivalence between `L²` membership of all elements of `H` and existence of
   an almost-everywhere identity continuous linear operator `H →L[ℝ] Lp ℝ 2 μ`
   (`forall_memLp_iff_exists_clm_ae_eq`).
3. **Kernel integral operators**: Bochner-integral definitions of the operators
   `rkhsIntegralOpHH : H →L[ℝ] H`, `rkhsIntegralOpHL2 : H →L[ℝ] Lp ℝ 2 μ`, and
   `rkhsIntegralOpL2L2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` acting by
   `s ↦ ∫ t, scalarKernel H s t * f t ∂μ`, squared $L^2$-norm integral identity for
   `rkhsIntegralOpHL2`, and operator factorizations `S^* ∘ S`, `S ∘ S^* ∘ S`, and `S ∘ S^*` in
   terms of `S = rkhsToL2CLM hL2`.
4. **Infinite-variate weighted tensor-sum RKHS and ANOVA condition**: coordinate-subset product
   kernels `subsetKernel` and spaces `SubsetSpace`, active weight subsets `activeSubsets`, the
   summability domain `infiniteDomain` and its measurability (`measurableSet_infiniteDomain`),
   the weighted infinite-variate kernel `infiniteKernel` and Kolmogorov space
   `InfiniteVariateSpace`, the countable product probability measure `infiniteProductMeasure` and
   induced subtype finite measure `infiniteDomainMeasure`, and the zero-mean predicate
   `IsAnovaKernel`.

## Main declarations

* `scalarKernel`, `kerFun_one_apply`, `scalarKernel_symm`, `scalarKernel_diag_nonneg`,
  `norm_kerFun_one_sq`, `abs_scalarKernel_le_sqrt`, `inner_kerFun_one`, `posSemidef_scalarKernel`,
  `scalarKernel_kolmogorovSpace`.
* `rkhsToL2CLM`, `rkhsToL2CLM_apply_eq_toLp`, `coeFn_rkhsToL2CLM`,
  `forall_memLp_iff_exists_clm_ae_eq`.
* `memLp_scalarKernel_left`, `integrable_scalarKernel_mul_lp`, `integrable_scalarKernel_mul_rkhs`,
  `adjoint_rkhsToL2CLM_apply`, `rkhsIntegralOpHH`, `rkhsIntegralOpHL2`, `rkhsIntegralOpL2L2`,
  `rkhsIntegralOpHH_apply`, `coeFn_rkhsIntegralOpHL2`, `coeFn_rkhsIntegralOpL2L2`,
  `integrable_sq_integral_scalarKernel_mul`, `norm_sq_rkhsIntegralOpHL2`,
  `rkhsIntegralOpHH_eq_adjoint_comp`, `rkhsIntegralOpHL2_eq_comp_adjoint_comp`,
  `rkhsIntegralOpL2L2_eq_comp_adjoint`.
* `subsetKernel`, `posSemidef_subsetKernel`, `SubsetSpace`, `scalarKernel_subsetSpace`,
  `activeSubsets`, `infiniteDomain`, `measurableSet_infiniteDomain`, `infiniteKernel`,
  `summable_infiniteKernel_term`, `posSemidef_infiniteKernel`, `InfiniteVariateSpace`,
  `scalarKernel_infiniteVariateSpace`, `infiniteProductMeasure`, `infiniteDomainMeasure`,
  `isFiniteMeasure_infiniteDomainMeasure`, `IsAnovaKernel`,
  `isAnovaKernel_iff_forall_scalarKernel_integral_eq_zero`, `eq_zero_of_const_of_isAnovaKernel`.

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 1, `\label{contEmb}` (lines 153–158): `scalarKernel`, `rkhsToL2CLM`,
    `forall_memLp_iff_exists_clm_ae_eq`.
  - Section 1.1, `\label{integralOperator}` and operator factorizations (lines 196–201, 253–254,
    285–288): `rkhsIntegralOpHH`, `rkhsIntegralOpHL2`, `rkhsIntegralOpL2L2`,
    `norm_sq_rkhsIntegralOpHL2`, `rkhsIntegralOpHH_eq_adjoint_comp`,
    `rkhsIntegralOpHL2_eq_comp_adjoint_comp`, `rkhsIntegralOpL2L2_eq_comp_adjoint`.
  - Section 2, `\label{InfDim}`, `\label{InfDimKernel}`, `\label{InfDimEmb}` (lines 553–588):
    `subsetKernel`, `SubsetSpace`, `activeSubsets`, `infiniteDomain`, `infiniteKernel`,
    `InfiniteVariateSpace`, `infiniteProductMeasure`, `infiniteDomainMeasure`, `IsAnovaKernel`.
-/

public section

namespace Papers.arxiv_2206_07432

open Filter MeasureTheory RKHS
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Scalar Reproducing Kernel API -/

section ScalarKernel

/-- The real-valued reproducing kernel `(s, t) ↦ RKHS.kernel H s t 1` of a scalar reproducing
kernel Hilbert space `H` of functions `Ω → ℝ`. -/
noncomputable def scalarKernel (H : Type*) {Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (s t : Ω) : ℝ :=
  RKHS.kernel H s t 1

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

/-- Explicit unfolding equation for `scalarKernel`. -/
theorem scalarKernel_def (s t : Ω) : scalarKernel H s t = RKHS.kernel H s t 1 := by
  rfl

/-- Evaluating the reproducing kernel vector `RKHS.kerFun H t 1` at `s` yields
`scalarKernel H s t`. -/
theorem kerFun_one_apply (t s : Ω) : RKHS.kerFun H t 1 s = scalarKernel H s t :=
  RKHS.kerFun_apply H t 1 s

/-- **Reproducing property** for scalar reproducing kernel Hilbert spaces: the inner product of
`f : H` with `RKHS.kerFun H s 1` evaluates `f` at `s`. -/
theorem inner_kerFun_one (f : H) (s : Ω) : ⟪f, RKHS.kerFun H s 1⟫_ℝ = f s := by
  rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]

private lemma inner_kerFun_one_kerFun_one (s t : Ω) :
    ⟪RKHS.kerFun H t 1, RKHS.kerFun H s 1⟫_ℝ = scalarKernel H s t := by
  rw [inner_kerFun_one, kerFun_one_apply]

/-- Symmetry of the scalar reproducing kernel: `scalarKernel H s t = scalarKernel H t s`. -/
theorem scalarKernel_symm (s t : Ω) : scalarKernel H s t = scalarKernel H t s := by
  rw [← inner_kerFun_one_kerFun_one, real_inner_comm, inner_kerFun_one_kerFun_one]

/-- Squared norm of the canonical kernel section `RKHS.kerFun H s 1`:
`‖RKHS.kerFun H s 1‖ ^ 2 = scalarKernel H s s`. -/
theorem norm_kerFun_one_sq (s : Ω) : ‖RKHS.kerFun H s 1‖ ^ 2 = scalarKernel H s s := by
  rw [← real_inner_self_eq_norm_sq, inner_kerFun_one_kerFun_one]

/-- Diagonal nonnegativity of the scalar reproducing kernel: `0 ≤ scalarKernel H s s`. -/
theorem scalarKernel_diag_nonneg (s : Ω) : 0 ≤ scalarKernel H s s := by
  rw [← norm_kerFun_one_sq]
  exact sq_nonneg _

/-- Cauchy–Schwarz inequality for the scalar reproducing kernel:
`|scalarKernel H s t| ≤ √(scalarKernel H s s) * √(scalarKernel H t t)`. -/
theorem abs_scalarKernel_le_sqrt (s t : Ω) :
    |scalarKernel H s t| ≤
      Real.sqrt (scalarKernel H s s) * Real.sqrt (scalarKernel H t t) := by
  rw [← inner_kerFun_one_kerFun_one, ← norm_kerFun_one_sq, ← norm_kerFun_one_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]
  exact abs_real_inner_le_norm _ _

/-- Positive semidefiniteness of the scalar reproducing kernel `scalarKernel H`. -/
theorem posSemidef_scalarKernel : Matrix.PosSemidef (scalarKernel H) :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H) (K := scalarKernel H)
    fun _ _ ↦ rfl).1

end ScalarKernel

section ScalarKernelKolmogorov

/-- The scalar reproducing kernel of the canonical Kolmogorov realization `hk.KolmogorovSpace`
recovers the original positive-semidefinite kernel `k`. -/
@[simp]
theorem scalarKernel_kolmogorovSpace {Ω : Type*} {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k)
    (s t : Ω) : scalarKernel hk.KolmogorovSpace s t = k s t := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  rw [scalarKernel_def, RKHS.OfKernel.kernel_ofKernel]
  exact (TauCeti.positiveDefiniteKernelOperator_apply k s t 1).trans (mul_one _)

end ScalarKernelKolmogorov

/-! ### 2. Closed-Graph $L^2(\Omega, \mu)$ Identity Embedding -/

section L2Embedding

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private lemma isClosed_graph_toLp_of_tendsto_pointwise {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] [AddCommMonoid E] [Module ℝ E]
    {F : E → Ω → ℝ} (hF : ∀ e, MemLp (F e) 2 μ)
    {L : E →ₗ[ℝ] Lp ℝ 2 μ} (hL : ∀ e, L e = (hF e).toLp (F e))
    (hpt : ∀ (v : ℕ → E) (e : E), Tendsto v atTop (𝓝 e) →
      ∀ s : Ω, Tendsto (fun k ↦ F (v k) s) atTop (𝓝 (F e s))) :
    IsClosed (L.graph : Set (E × Lp ℝ 2 μ)) := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hu2).exists_seq_tendsto_ae
  have hu_ae : ∀ᵐ s ∂μ, ∀ k : ℕ, ((u (ns k)).2 : Ω → ℝ) s = F (u (ns k)).1 s := by
    rw [ae_all_iff]
    intro k
    have hk : (u (ns k)).2 = (hF (u (ns k)).1).toLp (F (u (ns k)).1) :=
      (hu (ns k)).trans (hL (u (ns k)).1)
    rw [hk]
    exact (hF (u (ns k)).1).coeFn_toLp
  have hsub : Tendsto (fun k ↦ (u (ns k)).1) atTop (𝓝 p.1) :=
    hu1.comp hns_mono.tendsto_atTop
  rw [hL p.1]
  refine Lp.ext ?_
  filter_upwards [hns_ae, hu_ae, (hF p.1).coeFn_toLp] with s hlim2 heq hp1
  have hlim1 : Tendsto (fun k ↦ ((u (ns k)).2 : Ω → ℝ) s) atTop (𝓝 (F p.1 s)) :=
    (hpt _ p.1 hsub s).congr fun k ↦ (heq k).symm
  rw [hp1]
  exact tendsto_nhds_unique hlim2 hlim1

private noncomputable def rkhsToL2LinearMap (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    H →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (hL2 f).toLp (⇑f)
  map_add' f₁ f₂ := by
    refine Lp.ext ?_
    filter_upwards [(hL2 (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add ((hL2 f₁).toLp ⇑f₁)
      ((hL2 f₂).toLp ⇑f₂), (hL2 f₁).coeFn_toLp, (hL2 f₂).coeFn_toLp] with t h12 hadd h1 h2
    rw [h12, RKHS.coe_add, Pi.add_apply, hadd, Pi.add_apply, h1, h2]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(hL2 (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hL2 f).toLp ⇑f),
      (hL2 f).coeFn_toLp] with t hcf hsmul hf
    rw [hcf, RKHS.coe_smul, Pi.smul_apply, RingHom.id_apply, hsmul, Pi.smul_apply, hf]

/-- The canonical continuous linear identity embedding `S : H →L[ℝ] Lp ℝ 2 μ` sending each
`f : H` to its $L^2(\Omega, \mu)$ equivalence class `(hL2 f).toLp (⇑f)`, with continuity
established by the closed graph theorem. -/
noncomputable def rkhsToL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) : H →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.ofIsClosedGraph
    (isClosed_graph_toLp_of_tendsto_pointwise (L := rkhsToL2LinearMap hL2) hL2 (fun _ ↦ rfl)
      fun _ e hv s ↦ ((RKHS.continuous_eval_const s).tendsto e).comp hv)

/-- Applying `rkhsToL2CLM hL2` to `f : H` produces `(hL2 f).toLp (⇑f)`. -/
theorem rkhsToL2CLM_apply_eq_toLp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) :
    rkhsToL2CLM hL2 f = (hL2 f).toLp (⇑f) := by
  rfl

/-- `rkhsToL2CLM hL2 f` agrees `μ`-almost everywhere with the underlying function `⇑f`. -/
theorem coeFn_rkhsToL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) :
    (rkhsToL2CLM hL2 f : Ω → ℝ) =ᵐ[μ] ⇑f :=
  (hL2 f).coeFn_toLp

/-- Every function in `H` belongs to `MemLp · 2 μ` if and only if there exists a continuous linear
operator `S : H →L[ℝ] Lp ℝ 2 μ` such that `S f` agrees `μ`-almost everywhere with `⇑f` for every
`f : H`. -/
theorem forall_memLp_iff_exists_clm_ae_eq :
    (∀ f : H, MemLp (⇑f) 2 μ) ↔
      ∃ S : H →L[ℝ] Lp ℝ 2 μ, ∀ f : H, (S f : Ω → ℝ) =ᵐ[μ] ⇑f :=
  ⟨fun hL2 ↦ ⟨rkhsToL2CLM hL2, coeFn_rkhsToL2CLM hL2⟩,
    fun ⟨S, hS⟩ f ↦ (Lp.memLp (S f)).ae_eq (hS f)⟩

/-! ### 3. Integral Operators $T_{H,H}$, $T_{H,L^2}$, and $T_{L^2,L^2}$ -/

/-- When `H` embeds into $L^2(\Omega, \mu)$, every kernel section `t ↦ scalarKernel H s t`
belongs to `MemLp · 2 μ`. -/
theorem memLp_scalarKernel_left (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (s : Ω) :
    MemLp (fun t ↦ scalarKernel H s t) 2 μ := by
  have hfun : (fun t ↦ scalarKernel H s t) = ⇑(RKHS.kerFun H s 1) := by
    ext t
    rw [kerFun_one_apply, scalarKernel_symm]
  rw [hfun]
  exact hL2 (RKHS.kerFun H s 1)

/-- For any `s : Ω` and `g : Lp ℝ 2 μ`, `t ↦ scalarKernel H s t * g t` is `μ`-integrable. -/
theorem integrable_scalarKernel_mul_lp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (s : Ω)
    (g : Lp ℝ 2 μ) : Integrable (fun t ↦ scalarKernel H s t * g t) μ :=
  (memLp_scalarKernel_left hL2 s).integrable_mul (Lp.memLp g)

/-- For any `s : Ω` and `f : H`, `t ↦ scalarKernel H s t * f t` is `μ`-integrable. -/
theorem integrable_scalarKernel_mul_rkhs (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (s : Ω) (f : H) :
    Integrable (fun t ↦ scalarKernel H s t * f t) μ :=
  (memLp_scalarKernel_left hL2 s).integrable_mul (hL2 f)

/-- Pointwise evaluation formula for the Hilbert adjoint `(rkhsToL2CLM hL2).adjoint`:
`((rkhsToL2CLM hL2).adjoint g) s = ∫ t, scalarKernel H s t * g t ∂μ`. -/
theorem adjoint_rkhsToL2CLM_apply (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (g : Lp ℝ 2 μ) (s : Ω) :
    (rkhsToL2CLM hL2).adjoint g s = ∫ t, scalarKernel H s t * g t ∂μ := by
  rw [← inner_kerFun_one ((rkhsToL2CLM hL2).adjoint g) s,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rkhsToL2CLM hL2 (RKHS.kerFun H s 1)] with t ht
  rw [ht, kerFun_one_apply, scalarKernel_symm, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma abs_integral_scalarKernel_mul_le (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (s : Ω)
    {φ : Ω → ℝ} {u : Lp ℝ 2 μ} (hφ : (u : Ω → ℝ) =ᵐ[μ] φ) :
    |∫ t, scalarKernel H s t * φ t ∂μ| ≤
      ‖(memLp_scalarKernel_left hL2 s).toLp (fun t ↦ scalarKernel H s t)‖ * ‖u‖ := by
  let ks : Lp ℝ 2 μ := (memLp_scalarKernel_left hL2 s).toLp (fun t ↦ scalarKernel H s t)
  have hint : ∫ t, scalarKernel H s t * φ t ∂μ = ⟪ks, u⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_scalarKernel_left hL2 s).coeFn_toLp, hφ] with t hks hu
    rw [hks, hu, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint]
  exact abs_real_inner_le_norm ks u

private lemma tendsto_integral_scalarKernel_mul_rkhs (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    {v : ℕ → H} {f : H} (hv : Tendsto v atTop (𝓝 f)) (s : Ω) :
    Tendsto (fun k ↦ ∫ t, scalarKernel H s t * v k t ∂μ) atTop
      (𝓝 (∫ t, scalarKernel H s t * f t ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := ‖(memLp_scalarKernel_left hL2 s).toLp (fun t ↦ scalarKernel H s t)‖
  have hnorm : Tendsto (fun k ↦ C * ‖rkhsToL2CLM hL2 (v k - f)‖) atTop (𝓝 0) := by
    simpa using (((rkhsToL2CLM hL2).continuous.tendsto 0).comp
      (tendsto_sub_nhds_zero_iff.mpr hv)).norm.const_mul C
  filter_upwards [hnorm.eventually (gt_mem_nhds hε)] with k hk
  have hdiff : (∫ t, scalarKernel H s t * v k t ∂μ) -
      (∫ t, scalarKernel H s t * f t ∂μ) =
      ∫ t, scalarKernel H s t * (v k - f) t ∂μ := by
    rw [← integral_sub (integrable_scalarKernel_mul_rkhs hL2 s (v k))
      (integrable_scalarKernel_mul_rkhs hL2 s f)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [RKHS.coe_sub, Pi.sub_apply, mul_sub]
  rw [Real.dist_eq, hdiff]
  exact (abs_integral_scalarKernel_mul_le hL2 s
    (coeFn_rkhsToL2CLM hL2 (v k - f))).trans_lt hk

private lemma tendsto_integral_scalarKernel_mul_lp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    {v : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} (hv : Tendsto v atTop (𝓝 g)) (s : Ω) :
    Tendsto (fun k ↦ ∫ t, scalarKernel H s t * v k t ∂μ) atTop
      (𝓝 (∫ t, scalarKernel H s t * g t ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := ‖(memLp_scalarKernel_left hL2 s).toLp (fun t ↦ scalarKernel H s t)‖
  have hnorm : Tendsto (fun k ↦ C * ‖v k - g‖) atTop (𝓝 0) := by
    simpa using (tendsto_sub_nhds_zero_iff.mpr hv).norm.const_mul C
  filter_upwards [hnorm.eventually (gt_mem_nhds hε)] with k hk
  have hdiff : (∫ t, scalarKernel H s t * v k t ∂μ) -
      (∫ t, scalarKernel H s t * g t ∂μ) =
      ∫ t, scalarKernel H s t * ((v k - g : Lp ℝ 2 μ) t) ∂μ := by
    rw [← integral_sub (integrable_scalarKernel_mul_lp hL2 s (v k))
      (integrable_scalarKernel_mul_lp hL2 s g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v k) g] with t ht
    rw [ht, Pi.sub_apply, mul_sub]
  rw [Real.dist_eq, hdiff]
  exact (abs_integral_scalarKernel_mul_le hL2 s EventuallyEq.rfl).trans_lt hk

private lemma exists_rkhs_coe_eq_integral_scalarKernel_mul (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (f : H) : ∃ h : H, ∀ s : Ω, h s = ∫ t, scalarKernel H s t * f t ∂μ := by
  refine ⟨(rkhsToL2CLM hL2).adjoint (rkhsToL2CLM hL2 f), fun s ↦ ?_⟩
  rw [adjoint_rkhsToL2CLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rkhsToL2CLM hL2 f] with t ht
  rw [ht]

private noncomputable def rkhsIntegralOpHHFun (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) : H :=
  (exists_rkhs_coe_eq_integral_scalarKernel_mul hL2 f).choose

private lemma rkhsIntegralOpHHFun_apply (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) (s : Ω) :
    rkhsIntegralOpHHFun hL2 f s = ∫ t, scalarKernel H s t * f t ∂μ :=
  (exists_rkhs_coe_eq_integral_scalarKernel_mul hL2 f).choose_spec s

private noncomputable def rkhsIntegralOpHHLinearMap (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    H →ₗ[ℝ] H where
  toFun := rkhsIntegralOpHHFun hL2
  map_add' f₁ f₂ := RKHS.ext fun s ↦ by
    rw [RKHS.coe_add, Pi.add_apply, rkhsIntegralOpHHFun_apply, rkhsIntegralOpHHFun_apply,
      rkhsIntegralOpHHFun_apply, ← integral_add (integrable_scalarKernel_mul_rkhs hL2 s f₁)
        (integrable_scalarKernel_mul_rkhs hL2 s f₂)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [RKHS.coe_add, Pi.add_apply, mul_add]
  map_smul' c f := RKHS.ext fun s ↦ by
    rw [RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      rkhsIntegralOpHHFun_apply, rkhsIntegralOpHHFun_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private lemma isClosed_graph_rkhsIntegralOpHHLinearMap (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    IsClosed ((rkhsIntegralOpHHLinearMap hL2).graph : Set (H × H)) := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  refine RKHS.ext fun s ↦ ?_
  have hlim_lhs : Tendsto (fun n ↦ (u n).2 s) atTop (𝓝 (p.2 s)) :=
    ((RKHS.continuous_eval_const s).tendsto p.2).comp hu2
  have hlim_rhs : Tendsto (fun n ↦ (u n).2 s) atTop
      (𝓝 ((rkhsIntegralOpHHLinearMap hL2 p.1) s)) := by
    have hp1 : (rkhsIntegralOpHHLinearMap hL2 p.1) s =
        ∫ t, scalarKernel H s t * p.1 t ∂μ :=
      rkhsIntegralOpHHFun_apply hL2 p.1 s
    rw [hp1]
    exact (tendsto_integral_scalarKernel_mul_rkhs hL2 hu1 s).congr fun n ↦ by
      have hun : (u n).2 = rkhsIntegralOpHHLinearMap hL2 (u n).1 := hu n
      rw [hun]
      exact (rkhsIntegralOpHHFun_apply hL2 (u n).1 s).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- The integral operator $T_{H,H} : H \to H$ defined directly via the Bochner integral formula
`(rkhsIntegralOpHH hL2 f) s = ∫ t, scalarKernel H s t * f t ∂μ`. -/
noncomputable def rkhsIntegralOpHH (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) : H →L[ℝ] H :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_rkhsIntegralOpHHLinearMap hL2)

/-- Pointwise integral action of `rkhsIntegralOpHH`:
`rkhsIntegralOpHH hL2 f s = ∫ t, scalarKernel H s t * f t ∂μ`. -/
@[simp, grind =]
theorem rkhsIntegralOpHH_apply (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) (s : Ω) :
    rkhsIntegralOpHH hL2 f s = ∫ t, scalarKernel H s t * f t ∂μ :=
  rkhsIntegralOpHHFun_apply hL2 f s

private lemma memLp_integral_scalarKernel_mul_rkhs (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) :
    MemLp (fun s ↦ ∫ t, scalarKernel H s t * f t ∂μ) 2 μ := by
  have hfun : (fun s ↦ ∫ t, scalarKernel H s t * f t ∂μ) = ⇑(rkhsIntegralOpHH hL2 f) :=
    funext fun s ↦ (rkhsIntegralOpHH_apply hL2 f s).symm
  rw [hfun]
  exact hL2 (rkhsIntegralOpHH hL2 f)

private lemma memLp_integral_scalarKernel_mul_lp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (g : Lp ℝ 2 μ) : MemLp (fun s ↦ ∫ t, scalarKernel H s t * g t ∂μ) 2 μ := by
  have hfun : (fun s ↦ ∫ t, scalarKernel H s t * g t ∂μ) =
      ⇑((rkhsToL2CLM hL2).adjoint g) :=
    funext fun s ↦ (adjoint_rkhsToL2CLM_apply hL2 g s).symm
  rw [hfun]
  exact hL2 ((rkhsToL2CLM hL2).adjoint g)

private noncomputable def rkhsIntegralOpHL2LinearMap (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    H →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_integral_scalarKernel_mul_rkhs hL2 f).toLp
    (fun s ↦ ∫ t, scalarKernel H s t * f t ∂μ)
  map_add' f₁ f₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_integral_scalarKernel_mul_rkhs hL2 (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_integral_scalarKernel_mul_rkhs hL2 f₁).toLp _)
        ((memLp_integral_scalarKernel_mul_rkhs hL2 f₂).toLp _),
      (memLp_integral_scalarKernel_mul_rkhs hL2 f₁).coeFn_toLp,
      (memLp_integral_scalarKernel_mul_rkhs hL2 f₂).coeFn_toLp] with s h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2, ← integral_add
      (integrable_scalarKernel_mul_rkhs hL2 s f₁) (integrable_scalarKernel_mul_rkhs hL2 s f₂)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [RKHS.coe_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_integral_scalarKernel_mul_rkhs hL2 (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_integral_scalarKernel_mul_rkhs hL2 f).toLp _),
      (memLp_integral_scalarKernel_mul_rkhs hL2 f).coeFn_toLp] with s hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private lemma isClosed_graph_rkhsIntegralOpHL2LinearMap (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    IsClosed ((rkhsIntegralOpHL2LinearMap hL2).graph : Set (H × Lp ℝ 2 μ)) :=
  isClosed_graph_toLp_of_tendsto_pointwise (memLp_integral_scalarKernel_mul_rkhs hL2)
    (fun _ ↦ rfl) fun _ _ hv s ↦ tendsto_integral_scalarKernel_mul_rkhs hL2 hv s

/-- The integral operator $T_{H,L^2} : H \to L^2(\Omega, \mu)$ defined directly as the $L^2$
class of the Bochner integral `s ↦ ∫ t, scalarKernel H s t * f t ∂μ`. -/
noncomputable def rkhsIntegralOpHL2 (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) : H →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_rkhsIntegralOpHL2LinearMap hL2)

/-- `rkhsIntegralOpHL2 hL2 f` agrees `μ`-almost everywhere with
`s ↦ ∫ t, scalarKernel H s t * f t ∂μ`. -/
theorem coeFn_rkhsIntegralOpHL2 (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) :
    (rkhsIntegralOpHL2 hL2 f : Ω → ℝ) =ᵐ[μ] fun s ↦ ∫ t, scalarKernel H s t * f t ∂μ :=
  (memLp_integral_scalarKernel_mul_rkhs hL2 f).coeFn_toLp

private noncomputable def rkhsIntegralOpL2L2LinearMap (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun g := (memLp_integral_scalarKernel_mul_lp hL2 g).toLp
    (fun s ↦ ∫ t, scalarKernel H s t * g t ∂μ)
  map_add' g₁ g₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_integral_scalarKernel_mul_lp hL2 (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_integral_scalarKernel_mul_lp hL2 g₁).toLp _)
        ((memLp_integral_scalarKernel_mul_lp hL2 g₂).toLp _),
      (memLp_integral_scalarKernel_mul_lp hL2 g₁).coeFn_toLp,
      (memLp_integral_scalarKernel_mul_lp hL2 g₂).coeFn_toLp] with s h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2, ← integral_add
      (integrable_scalarKernel_mul_lp hL2 s g₁) (integrable_scalarKernel_mul_lp hL2 s g₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with t ht
    rw [ht, Pi.add_apply, mul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_integral_scalarKernel_mul_lp hL2 (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_integral_scalarKernel_mul_lp hL2 g).toLp _),
      (memLp_integral_scalarKernel_mul_lp hL2 g).coeFn_toLp] with s hcg hsmul hg
    rw [hcg, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hg, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private lemma isClosed_graph_rkhsIntegralOpL2L2LinearMap (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    IsClosed ((rkhsIntegralOpL2L2LinearMap hL2).graph : Set (Lp ℝ 2 μ × Lp ℝ 2 μ)) :=
  isClosed_graph_toLp_of_tendsto_pointwise (memLp_integral_scalarKernel_mul_lp hL2)
    (fun _ ↦ rfl) fun _ _ hv s ↦ tendsto_integral_scalarKernel_mul_lp hL2 hv s

/-- The integral operator $T_{L^2,L^2} : L^2(\Omega, \mu) \to L^2(\Omega, \mu)$ defined directly
as the $L^2$ class of the Bochner integral `s ↦ ∫ t, scalarKernel H s t * g t ∂μ`. -/
noncomputable def rkhsIntegralOpL2L2 (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_rkhsIntegralOpL2L2LinearMap hL2)

/-- `rkhsIntegralOpL2L2 hL2 g` agrees `μ`-almost everywhere with
`s ↦ ∫ t, scalarKernel H s t * g t ∂μ`. -/
theorem coeFn_rkhsIntegralOpL2L2 (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (g : Lp ℝ 2 μ) :
    (rkhsIntegralOpL2L2 hL2 g : Ω → ℝ) =ᵐ[μ] fun s ↦ ∫ t, scalarKernel H s t * g t ∂μ :=
  (memLp_integral_scalarKernel_mul_lp hL2 g).coeFn_toLp

/-- For every `f : H`, the squared integral `s ↦ (∫ t, scalarKernel H s t * f t ∂μ) ^ 2` is
`μ`-integrable. -/
theorem integrable_sq_integral_scalarKernel_mul (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) :
    Integrable (fun s ↦ (∫ t, scalarKernel H s t * f t ∂μ) ^ 2) μ :=
  (memLp_integral_scalarKernel_mul_rkhs hL2 f).integrable_sq

/-- Squared $L^2$-norm formula for `rkhsIntegralOpHL2`:
`‖rkhsIntegralOpHL2 hL2 f‖ ^ 2 = ∫ s, (∫ t, scalarKernel H s t * f t ∂μ) ^ 2 ∂μ`. -/
theorem norm_sq_rkhsIntegralOpHL2 (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (f : H) :
    ‖rkhsIntegralOpHL2 hL2 f‖ ^ 2 = ∫ s, (∫ t, scalarKernel H s t * f t ∂μ) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rkhsIntegralOpHL2 hL2 f] with s hs
  rw [hs, RCLike.inner_apply, conj_trivial, sq]

/-- Operator factorization `T_{H,H} = S^* ∘ S` in terms of `S = rkhsToL2CLM hL2`. -/
theorem rkhsIntegralOpHH_eq_adjoint_comp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    rkhsIntegralOpHH hL2 = (rkhsToL2CLM hL2).adjoint ∘L rkhsToL2CLM hL2 := by
  ext f s
  rw [rkhsIntegralOpHH_apply, ContinuousLinearMap.comp_apply, adjoint_rkhsToL2CLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rkhsToL2CLM hL2 f] with t ht
  rw [ht]

/-- Operator factorization `T_{H,L²} = S ∘ S^* ∘ S` in terms of `S = rkhsToL2CLM hL2`. -/
theorem rkhsIntegralOpHL2_eq_comp_adjoint_comp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    rkhsIntegralOpHL2 hL2 =
      rkhsToL2CLM hL2 ∘L (rkhsToL2CLM hL2).adjoint ∘L rkhsToL2CLM hL2 := by
  ext f : 1
  refine Lp.ext ?_
  have hhh : rkhsIntegralOpHH hL2 f =
      ((rkhsToL2CLM hL2).adjoint ∘L rkhsToL2CLM hL2) f := by
    rw [rkhsIntegralOpHH_eq_adjoint_comp]
  filter_upwards [coeFn_rkhsIntegralOpHL2 hL2 f,
    coeFn_rkhsToL2CLM hL2 (((rkhsToL2CLM hL2).adjoint ∘L rkhsToL2CLM hL2) f)] with s hs1 hs2
  rw [hs1, ContinuousLinearMap.comp_apply, hs2, ← hhh, rkhsIntegralOpHH_apply]

/-- Operator factorization `T_{L²,L²} = S ∘ S^*` in terms of `S = rkhsToL2CLM hL2`. -/
theorem rkhsIntegralOpL2L2_eq_comp_adjoint (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    rkhsIntegralOpL2L2 hL2 = rkhsToL2CLM hL2 ∘L (rkhsToL2CLM hL2).adjoint := by
  ext g : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_rkhsIntegralOpL2L2 hL2 g,
    coeFn_rkhsToL2CLM hL2 ((rkhsToL2CLM hL2).adjoint g)] with s hs1 hs2
  rw [hs1, ContinuousLinearMap.comp_apply, hs2, adjoint_rkhsToL2CLM_apply]

end L2Embedding

/-! ### 4. Infinite-Variate Function Approximation Carriers and ANOVA Kernels -/

section InfiniteVariate

variable {Ω : Type*}

/-- Coordinate-subset product kernel `k_u(x, y) = ∏ j ∈ u, k (x j) (y j)` on sequence space
`ℕ → Ω` for a finite coordinate set `u : Finset ℕ`. -/
noncomputable def subsetKernel (k : Ω → Ω → ℝ) (u : Finset ℕ) (x y : ℕ → Ω) : ℝ :=
  ∏ j ∈ u, k (x j) (y j)

/-- Explicit unfolding equation for `subsetKernel`. -/
theorem subsetKernel_def (k : Ω → Ω → ℝ) (u : Finset ℕ) (x y : ℕ → Ω) :
    subsetKernel k u x y = ∏ j ∈ u, k (x j) (y j) := by
  rfl

/-- For the empty coordinate subset `∅`, `subsetKernel k ∅ x y = 1`. -/
@[simp, grind =]
theorem subsetKernel_empty (k : Ω → Ω → ℝ) (x y : ℕ → Ω) : subsetKernel k ∅ x y = 1 :=
  Finset.prod_empty

/-- Inserting a fresh coordinate `j ∉ u` multiplies `subsetKernel k u x y` by `k (x j) (y j)`. -/
theorem subsetKernel_insert {k : Ω → Ω → ℝ} {j : ℕ} {u : Finset ℕ} (hj : j ∉ u)
    (x y : ℕ → Ω) :
    subsetKernel k (insert j u) x y = k (x j) (y j) * subsetKernel k u x y :=
  Finset.prod_insert hj

/-- Symmetry of `subsetKernel k u` for a positive-semidefinite univariate kernel `k`. -/
theorem subsetKernel_symm {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k) (u : Finset ℕ)
    (x y : ℕ → Ω) : subsetKernel k u x y = subsetKernel k u y x := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa using hk.isHermitian.apply (y j) (x j)

/-- Diagonal nonnegativity of `subsetKernel k u` for a positive-semidefinite univariate kernel
`k`. -/
theorem subsetKernel_diag_nonneg {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k) (u : Finset ℕ)
    (x : ℕ → Ω) : 0 ≤ subsetKernel k u x x :=
  Finset.prod_nonneg fun _ _ ↦ hk.diag_nonneg

/-- For every positive-semidefinite univariate kernel `k : Ω → Ω → ℝ` and finite coordinate set
`u : Finset ℕ`, the coordinate-subset product kernel `subsetKernel k u` is positive
semidefinite. -/
theorem posSemidef_subsetKernel {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k) (u : Finset ℕ) :
    Matrix.PosSemidef (subsetKernel k u) := by
  let e : Fin u.card ≃ u := (Finset.equivFin u).symm
  let F := FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω)
    (fun _ : Fin u.card ↦ hk.KolmogorovSpace)
  let φ : (ℕ → Ω) → (Fin u.card → Ω) := fun x i ↦ x (e i)
  refine (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := PullbackSpace F φ)
    (K := subsetKernel k u) fun x y ↦ ?_).1
  rw [kernel_pullbackSpace, kernel_finTensorProdSpace]
  have hfactor : ∀ i : Fin u.card,
      kernel hk.KolmogorovSpace (x (e i)) (y (e i)) 1 = k (x (e i)) (y (e i)) :=
    fun i ↦ scalarKernel_kolmogorovSpace hk (x (e i)) (y (e i))
  simp_rw [φ, hfactor]
  rw [subsetKernel_def, ← Finset.prod_attach u, ← Finset.univ_eq_attach]
  exact Fintype.prod_equiv e (fun i ↦ k (x (e i)) (y (e i))) (fun j ↦ k (x j.1) (y j.1))
    fun _ ↦ rfl

/-- Cauchy–Schwarz inequality for `subsetKernel k u`:
`|subsetKernel k u x y| ≤ √(subsetKernel k u x x) * √(subsetKernel k u y y)`. -/
theorem abs_subsetKernel_le_sqrt {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k) (u : Finset ℕ)
    (x y : ℕ → Ω) :
    |subsetKernel k u x y| ≤
      Real.sqrt (subsetKernel k u x x) * Real.sqrt (subsetKernel k u y y) := by
  have hsq : subsetKernel k u x y ^ 2 ≤ subsetKernel k u x x * subsetKernel k u y y := by
    simpa [RCLike.normSq_eq_def', sq] using (posSemidef_subsetKernel hk u).normSq_le x y
  rw [← Real.sqrt_mul (subsetKernel_diag_nonneg hk u x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Reproducing kernel Hilbert space $H_u = H(k_u)$ on `ℕ → Ω` associated with a finite
coordinate subset `u : Finset ℕ`. -/
noncomputable abbrev SubsetSpace {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k) (u : Finset ℕ) :=
  (posSemidef_subsetKernel hk u).KolmogorovSpace

/-- Scalar reproducing kernel of `SubsetSpace hk u`. -/
@[simp high]
theorem scalarKernel_subsetSpace {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k) (u : Finset ℕ)
    (x y : ℕ → Ω) : scalarKernel (SubsetSpace hk u) x y = subsetKernel k u x y :=
  scalarKernel_kolmogorovSpace (posSemidef_subsetKernel hk u) x y

/-- Active coordinate subsets $\mathcal{U}_\gamma = \{u \in \mathcal{U} : \gamma_u > 0\}$ for a
weight family `γ : Finset ℕ → ℝ`. -/
def activeSubsets (γ : Finset ℕ → ℝ) : Set (Finset ℕ) :=
  {u : Finset ℕ | 0 < γ u}

/-- Explicit unfolding equation for `activeSubsets`. -/
theorem activeSubsets_def (γ : Finset ℕ → ℝ) :
    activeSubsets γ = {u : Finset ℕ | 0 < γ u} := by
  rfl

/-- Membership characterization for `activeSubsets`. -/
@[simp, grind =]
theorem mem_activeSubsets_iff {γ : Finset ℕ → ℝ} {u : Finset ℕ} :
    u ∈ activeSubsets γ ↔ 0 < γ u :=
  Iff.rfl

/-- Infinite-variate domain $\mathcal{X} \subset \Omega^{\mathbb{N}}$ of sequences `x` for which
the weighted diagonal series $\sum_{u \in \mathcal{U}_\gamma} \gamma_u k_u(x, x)$ is summable. -/
def infiniteDomain (k : Ω → Ω → ℝ) (γ : Finset ℕ → ℝ) : Set (ℕ → Ω) :=
  {x : ℕ → Ω | Summable (fun u : activeSubsets γ ↦ γ u.1 * subsetKernel k u.1 x x)}

/-- Explicit unfolding equation for `infiniteDomain`. -/
theorem infiniteDomain_def (k : Ω → Ω → ℝ) (γ : Finset ℕ → ℝ) :
    infiniteDomain k γ =
      {x : ℕ → Ω | Summable (fun u : activeSubsets γ ↦ γ u.1 * subsetKernel k u.1 x x)} := by
  rfl

/-- Membership characterization for `infiniteDomain`. -/
@[simp, grind =]
theorem mem_infiniteDomain_iff {k : Ω → Ω → ℝ} {γ : Finset ℕ → ℝ} {x : ℕ → Ω} :
    x ∈ infiniteDomain k γ ↔
      Summable (fun u : activeSubsets γ ↦ γ u.1 * subsetKernel k u.1 x x) :=
  Iff.rfl

/-- When `k` is positive semidefinite and its diagonal `t ↦ k t t` is measurable, the domain
`infiniteDomain k γ` is a measurable subset of the countable product space `ℕ → Ω`. -/
theorem measurableSet_infiniteDomain [MeasurableSpace Ω] {k : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef k) (hk_meas : Measurable (fun t : Ω ↦ k t t))
    (γ : Finset ℕ → ℝ) : MeasurableSet (infiniteDomain k γ) := by
  let F : (ℕ → Ω) → ℝ≥0∞ := fun x ↦
    ∑' u : activeSubsets γ, ENNReal.ofReal (γ u.1 * subsetKernel k u.1 x x)
  have hF_meas : Measurable F := by
    refine Measurable.tsum fun u ↦ ENNReal.measurable_ofReal.comp ?_
    refine measurable_const.mul ?_
    exact u.1.measurable_prod fun j _ ↦ hk_meas.comp (measurable_pi_apply j)
  have heq : infiniteDomain k γ = F ⁻¹' ({⊤} : Set ℝ≥0∞)ᶜ := by
    ext x
    rw [mem_infiniteDomain_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    have hnn : ∀ u : activeSubsets γ, 0 ≤ γ u.1 * subsetKernel k u.1 x x := fun u ↦
      mul_nonneg u.2.le (subsetKernel_diag_nonneg hk u.1 x)
    refine ⟨fun hsum ↦ ?_, fun hne ↦ ?_⟩
    · dsimp only [F]
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
      exact ENNReal.ofReal_ne_top
    · exact (ENNReal.summable_toReal hne).congr fun u ↦ ENNReal.toReal_ofReal (hnn u)
  rw [heq]
  exact hF_meas (measurableSet_singleton ⊤).compl

/-- Weighted infinite-variate reproducing kernel
$K_\gamma(x, y) = \sum_{u \in \mathcal{U}_\gamma} \gamma_u k_u(x, y)$ on `infiniteDomain k γ`. -/
noncomputable def infiniteKernel (k : Ω → Ω → ℝ) (γ : Finset ℕ → ℝ)
    (x y : infiniteDomain k γ) : ℝ :=
  ∑' u : activeSubsets γ, γ u.1 * subsetKernel k u.1 x.1 y.1

/-- Explicit unfolding equation for `infiniteKernel`. -/
theorem infiniteKernel_def (k : Ω → Ω → ℝ) (γ : Finset ℕ → ℝ) (x y : infiniteDomain k γ) :
    infiniteKernel k γ x y = ∑' u : activeSubsets γ, γ u.1 * subsetKernel k u.1 x.1 y.1 := by
  rfl

/-- Absolute summability of the series defining `infiniteKernel k γ x y` for any
`x, y : infiniteDomain k γ` when `k` is positive semidefinite. -/
theorem summable_infiniteKernel_term {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k)
    (γ : Finset ℕ → ℝ) (x y : infiniteDomain k γ) :
    Summable (fun u : activeSubsets γ ↦ γ u.1 * subsetKernel k u.1 x.1 y.1) := by
  refine Summable.of_norm_bounded ((x.2.add y.2).div_const 2) fun u ↦ ?_
  have hγ : 0 ≤ γ u.1 := u.2.le
  have hxx : 0 ≤ subsetKernel k u.1 x.1 x.1 := subsetKernel_diag_nonneg hk u.1 x.1
  have hyy : 0 ≤ subsetKernel k u.1 y.1 y.1 := subsetKernel_diag_nonneg hk u.1 y.1
  have hcs : subsetKernel k u.1 x.1 y.1 ^ 2 ≤
      subsetKernel k u.1 x.1 x.1 * subsetKernel k u.1 y.1 y.1 := by
    simpa [RCLike.normSq_eq_def', sq] using (posSemidef_subsetKernel hk u.1).normSq_le x.1 y.1
  let A := γ u.1 * subsetKernel k u.1 x.1 x.1
  let B := γ u.1 * subsetKernel k u.1 y.1 y.1
  have hA : 0 ≤ A := mul_nonneg hγ hxx
  have hB : 0 ≤ B := mul_nonneg hγ hyy
  have hsq : ‖γ u.1 * subsetKernel k u.1 x.1 y.1‖ ^ 2 ≤ ((A + B) / 2) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    calc γ u.1 ^ 2 * subsetKernel k u.1 x.1 y.1 ^ 2
        ≤ γ u.1 ^ 2 * (subsetKernel k u.1 x.1 x.1 * subsetKernel k u.1 y.1 y.1) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = A * B := by dsimp [A, B]; ring
      _ ≤ ((A + B) / 2) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Positive semidefiniteness of the weighted infinite-variate kernel `infiniteKernel k γ` on
`infiniteDomain k γ` for a positive-semidefinite univariate kernel `k`. -/
theorem posSemidef_infiniteKernel {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k)
    (γ : Finset ℕ → ℝ) : Matrix.PosSemidef (infiniteKernel k γ) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun x y ↦ ?_, fun {ι} _ v c ↦ ?_⟩
  · rw [star_trivial, infiniteKernel_def, infiniteKernel_def]
    refine tsum_congr fun u ↦ ?_
    rw [subsetKernel_symm hk u.1 x.1 y.1]
  · have hterm_sum (i j : ι) :
        Summable (fun u : activeSubsets γ ↦
          star (c i) * (γ u.1 * subsetKernel k u.1 (v i).1 (v j).1) * c j) := by
      have hs := ((summable_infiniteKernel_term hk γ (v i) (v j)).mul_left (star (c i))).mul_right
        (c j)
      exact hs.congr fun _ ↦ rfl
    have hinner_eq (i : ι) :
        (∑ j : ι, star (c i) * infiniteKernel k γ (v i) (v j) * c j) =
          ∑' u : activeSubsets γ,
            ∑ j : ι, star (c i) * (γ u.1 * subsetKernel k u.1 (v i).1 (v j).1) * c j := by
      rw [Summable.tsum_finsetSum fun j _ ↦ hterm_sum i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [infiniteKernel_def, ← tsum_mul_left, ← tsum_mul_right]
    simp_rw [hinner_eq]
    rw [← Summable.tsum_finsetSum fun i _ ↦
      summable_sum fun j _ ↦ hterm_sum i j]
    refine tsum_nonneg fun u ↦ ?_
    have hquad := (TauCeti.posSemidef_iff_finite_sum.mp (posSemidef_subsetKernel hk u.1)).2
      (fun i ↦ (v i).1) c
    have hpull : (∑ i : ι, ∑ j : ι,
        star (c i) * (γ u.1 * subsetKernel k u.1 (v i).1 (v j).1) * c j) =
        γ u.1 * ∑ i : ι, ∑ j : ι, star (c i) * subsetKernel k u.1 (v i).1 (v j).1 * c j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hpull]
    exact mul_nonneg u.2.le hquad

/-- Reproducing kernel Hilbert space $H_\gamma = H(K_\gamma)$ on `infiniteDomain k γ`. -/
noncomputable abbrev InfiniteVariateSpace {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k)
    (γ : Finset ℕ → ℝ) :=
  (posSemidef_infiniteKernel hk γ).KolmogorovSpace

/-- Scalar reproducing kernel of `InfiniteVariateSpace hk γ`. -/
@[simp high]
theorem scalarKernel_infiniteVariateSpace {k : Ω → Ω → ℝ} (hk : Matrix.PosSemidef k)
    (γ : Finset ℕ → ℝ) (x y : infiniteDomain k γ) :
    scalarKernel (InfiniteVariateSpace hk γ) x y = infiniteKernel k γ x y :=
  scalarKernel_kolmogorovSpace (posSemidef_infiniteKernel hk γ) x y

/-- Countable product measure $\mu^{\mathbb{N}}$ on `ℕ → Ω` associated with a univariate
measure `μ`. -/
noncomputable def infiniteProductMeasure [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (ℕ → Ω) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ)

/-- Explicit unfolding equation for `infiniteProductMeasure`. -/
theorem infiniteProductMeasure_def [MeasurableSpace Ω] (μ : Measure Ω) :
    infiniteProductMeasure μ = Measure.infinitePi (fun _ : ℕ ↦ μ) := by
  rfl

/-- `infiniteProductMeasure μ` is a probability measure whenever `μ` is a probability
measure. -/
instance instIsProbabilityMeasureInfiniteProductMeasure [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (infiniteProductMeasure μ) := by
  rw [infiniteProductMeasure_def]
  infer_instance

/-- Subtype measure on `infiniteDomain k γ` induced by pulling back the countable product
measure `infiniteProductMeasure μ` along `Subtype.val`. -/
noncomputable def infiniteDomainMeasure [MeasurableSpace Ω] (k : Ω → Ω → ℝ) (γ : Finset ℕ → ℝ)
    (μ : Measure Ω) : Measure (infiniteDomain k γ) :=
  Measure.comap Subtype.val (infiniteProductMeasure μ)

/-- Explicit unfolding equation for `infiniteDomainMeasure`. -/
theorem infiniteDomainMeasure_def [MeasurableSpace Ω] (k : Ω → Ω → ℝ) (γ : Finset ℕ → ℝ)
    (μ : Measure Ω) :
    infiniteDomainMeasure k γ μ = Measure.comap Subtype.val (infiniteProductMeasure μ) := by
  rfl

/-- The subtype measure `infiniteDomainMeasure k γ μ` is a finite measure whenever `μ` is a
probability measure. -/
instance isFiniteMeasure_infiniteDomainMeasure [MeasurableSpace Ω] (k : Ω → Ω → ℝ)
    (γ : Finset ℕ → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (infiniteDomainMeasure k γ μ) := by
  rw [infiniteDomainMeasure_def]
  infer_instance

end InfiniteVariate

section AnovaKernel

/-- The **ANOVA (zero-mean) kernel condition** on a scalar reproducing kernel Hilbert space `H`
with respect to a measure `μ` on `Ω`: every function `f : H` is `μ`-integrable and has integral
zero (`∫ t, f t ∂μ = 0`). -/
def IsAnovaKernel {Ω : Type*} [MeasurableSpace Ω] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ] (μ : Measure Ω) : Prop :=
  ∀ f : H, Integrable (⇑f) μ ∧ ∫ t, f t ∂μ = 0

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H Ω ℝ]

/-- Explicit unfolding equation for `IsAnovaKernel`. -/
theorem isAnovaKernel_def (μ : Measure Ω) :
    IsAnovaKernel H μ = (∀ f : H, Integrable (⇑f) μ ∧ ∫ t, f t ∂μ = 0) := by
  rfl

/-- Equivalence characterization for `IsAnovaKernel`. -/
@[simp, grind =]
theorem isAnovaKernel_iff {μ : Measure Ω} :
    IsAnovaKernel H μ ↔ ∀ f : H, Integrable (⇑f) μ ∧ ∫ t, f t ∂μ = 0 :=
  Iff.rfl

variable [CompleteSpace H] in
/-- For a finite measure `μ` such that `H` embeds into $L^2(\Omega, \mu)$, `IsAnovaKernel H μ`
holds if and only if every kernel section has zero `μ`-integral
(`∀ s : Ω, ∫ t, scalarKernel H s t ∂μ = 0`). -/
theorem isAnovaKernel_iff_forall_scalarKernel_integral_eq_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) :
    IsAnovaKernel H μ ↔ ∀ s : Ω, ∫ t, scalarKernel H s t ∂μ = 0 := by
  constructor
  · intro hA s
    have hfun : (fun t ↦ scalarKernel H s t) = ⇑(RKHS.kerFun H s 1) := by
      ext t
      rw [kerFun_one_apply, scalarKernel_symm]
    rw [hfun]
    exact (hA (RKHS.kerFun H s 1)).2
  · intro hk0 f
    refine ⟨(hL2 f).integrable one_le_two, ?_⟩
    let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    have hadj : (rkhsToL2CLM hL2).adjoint oneLp = 0 := RKHS.ext fun s ↦ by
      rw [RKHS.coe_zero, Pi.zero_apply, adjoint_rkhsToL2CLM_apply]
      have hint : (∫ t, scalarKernel H s t * oneLp t ∂μ) = ∫ t, scalarKernel H s t ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with t ht
        rw [ht, mul_one]
      rw [hint, hk0 s]
    have hinner : ⟪rkhsToL2CLM hL2 f, oneLp⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]
    have hval : ⟪rkhsToL2CLM hL2 f, oneLp⟫_ℝ = ∫ t, f t ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_rkhsToL2CLM hL2 f, (memLp_const (1 : ℝ)).coeFn_toLp] with t hf h1
      rw [hf, h1, RCLike.inner_apply, conj_trivial, one_mul]
    exact hval.symm.trans hinner

/-- Under a probability measure `μ`, if `IsAnovaKernel H μ` holds, then the only constant
function in `H` is `0`. -/
theorem eq_zero_of_const_of_isAnovaKernel {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsAnovaKernel H μ) {f : H} {c : ℝ} (hf : ∀ t : Ω, f t = c) : f = 0 := by
  have hint := (hA f).2
  have hconst : (∫ t, f t ∂μ) = c := by
    have hfun : (⇑f : Ω → ℝ) = fun _ ↦ c := funext hf
    rw [hfun, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hc : c = 0 := hconst.symm.trans hint
  exact RKHS.ext fun t ↦ by rw [hf t, hc, RKHS.coe_zero, Pi.zero_apply]

end AnovaKernel

end Papers.arxiv_2206_07432

end
