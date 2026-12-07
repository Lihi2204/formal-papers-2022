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
public import Papers.arxiv_2206_07432.SubsetEmbedding

import Papers.arxiv_2206_07432.CompactOperator

/-!
# Compact Embeddings of Infinite-Variate Reproducing Kernel Hilbert Spaces in $L^2$

Orthogonal direct-sum decomposition of the weighted infinite-variate reproducing kernel Hilbert
space $H_\gamma = H(K_\gamma) = \bigoplus_{u \in \mathcal{U}_\gamma} H_u$, identification of
$L^2(\mathcal{X}, \mu^{\mathbb{N}})$ on the full-measure summability domain $\mathcal{X}$, and
complete characterization of compactness of the infinite-variate identity embedding
$S_\gamma : H_\gamma \to L^2(\mathcal{X}, \mu^{\mathbb{N}})$ (Theorem `InfDimThm` of
`arXiv:2206.07432v1`):

1. **Weighted orthogonal direct-sum embedding**: `HDirectSum`, `directSumToInfiniteL2CLM`,
   exact squared $L^2$-norm expansion (`norm_sq_directSumToInfiniteL2CLM`), injectivity
   (`injective_directSumToInfiniteL2CLM`), and almost-everywhere series representation
   (`coeFn_directSumToInfiniteL2CLM`).
2. **Isometric equivalence
   $H_\gamma \simeqₗᵢ[\mathbb{R}] \bigoplus_{u \in \mathcal{U}_\gamma} H_u$**:
   `infiniteVariateEquivLpDirectSum` and exact weighted norm decomposition
   (`norm_sq_infiniteVariateSpace`).
3. **Domain $L^2(\mathcal{X}, \mu^{\mathbb{N}})$ embedding**: `lpInfiniteProdEquivDomain`,
   `infiniteVariateToDomainL2CLM`, and almost-everywhere identity evaluation
   (`coeFn_infiniteVariateToDomainL2CLM`).
4. **Infinite-variate compactness characterization (Theorem `InfDimThm`)**: equivalence between
   compactness of $S_\gamma$ and $\lim_{u \in \mathcal{U}_\gamma} \gamma_u \lVert S \rVert^{2|u|}
   = 0$ along `Filter.cofinite`
   (`isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_cofinite`), convergence to `0` along
   any enumeration of $\mathcal{U}_\gamma$
   (`isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_atTop_enum`), and vanishing of
   $\limsup_{j \to \infty} \gamma_{u_j} \lVert S \rVert^{2|u_j|} = 0$
   (`isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_eq_zero`,
   `isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_bijOn_eq_zero`).

## Main declarations

* `HDirectSum`, `directSumToInfiniteL2CLM`, `directSumToInfiniteL2CLM_single`,
  `norm_sq_directSumToInfiniteL2CLM`, `injective_directSumToInfiniteL2CLM`,
  `coeFn_directSumToInfiniteL2CLM`
* `infiniteVariateEquivLpDirectSum`, `infiniteVariateSpace_apply_eq_tsum`,
  `norm_sq_infiniteVariateSpace`
* `lpInfiniteProdEquivDomain`, `infiniteVariateToDomainL2CLM`,
  `coeFn_infiniteVariateToDomainL2CLM`
* `isCompactOperator_directSumToInfiniteL2CLM_iff_tendsto_cofinite`,
  `isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_cofinite`,
  `isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_atTop_enum`,
  `isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_eq_zero`,
  `isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_bijOn_eq_zero`

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 2, Eqs. (4)–(5) (lines 553–588):
    `HDirectSum`, `infiniteVariateEquivLpDirectSum`, `norm_sq_infiniteVariateSpace`,
    `lpInfiniteProdEquivDomain`, `infiniteVariateToDomainL2CLM`,
    `coeFn_infiniteVariateToDomainL2CLM`.
  - Section 2, Theorem 2.1 (lines 593–636):
    `isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_cofinite`,
    `isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_atTop_enum`,
    `isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_eq_zero`,
    `isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_bijOn_eq_zero`.

## Formalization notes

* In Section 2, the ANOVA zero-mean condition
  $\int_\Omega k(s, t) \, d\mu(t) = 0$ (which ensures $L^2$-orthogonality of $H_u$ and $H_v$ for
  $u \neq v$) was placed inside `\begin{comment}...\end{comment}` in the source TeX, and full
  $\mu^{\mathbb{N}}$-measure of the summability domain $\mathcal{X}$ is used implicitly when
  identifying $\lVert e_j \rVert_{L^2(\mathcal{X}, \mu^{\mathbb{N}})}$ with the product-$L^2$ norm
  on line 603; both hypotheses (`IsAnovaKernel H μ` and
  `∀ᵐ x ∂(infiniteProductMeasure μ), x ∈ infiniteDomain (scalarKernel H) γ`) are stated
  explicitly here.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07432

open Bornology ContinuousLinearMap Filter MeasureTheory RKHS Set TopologicalSpace UniformSpace
open scoped ENNReal InnerProductSpace Topology lp

/-! ### 1. Hilbert-Space Orthogonal Series Helpers -/

section OrthogonalSeries

private lemma norm_sum_sq_of_pairwise_orthogonal {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
    have hinner : ⟪v a, ∑ i ∈ s, v i⟫_ℝ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth (ne_of_mem_of_not_mem hi ha).symm
    rw [hinner]
    ring

private lemma hasSum_of_pairwise_orthogonal_summable_norm_sq {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {v : ι → E}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (hsum : Summable fun i ↦ ‖v i‖ ^ 2) :
    Summable v := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hsum) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hsq_nonneg : 0 ≤ ∑ i ∈ t, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlt : ‖∑ i ∈ t, v i‖ ^ 2 < ε ^ 2 := by
    rw [norm_sum_sq_of_pairwise_orthogonal horth]
    have habs := hs₀ t ht
    rwa [Real.norm_of_nonneg hsq_nonneg] at habs
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt

private lemma norm_sq_tsum_of_pairwise_orthogonal {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {v : ι → E}
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (hsum : Summable fun i ↦ ‖v i‖ ^ 2) :
    ‖∑' i : ι, v i‖ ^ 2 = ∑' i : ι, ‖v i‖ ^ 2 := by
  have hv : Summable v := hasSum_of_pairwise_orthogonal_summable_norm_sq horth hsum
  have hlim1 : Tendsto (fun s : Finset ι ↦ ‖∑ i ∈ s, v i‖ ^ 2) atTop
      (𝓝 (‖∑' i : ι, v i‖ ^ 2)) :=
    (hv.hasSum.norm.pow 2)
  have hlim2 : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖v i‖ ^ 2) atTop
      (𝓝 (∑' i : ι, ‖v i‖ ^ 2)) :=
    hsum.hasSum
  have heq : (fun s : Finset ι ↦ ‖∑ i ∈ s, v i‖ ^ 2) = fun s : Finset ι ↦ ∑ i ∈ s, ‖v i‖ ^ 2 :=
    funext (norm_sum_sq_of_pairwise_orthogonal horth)
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end OrthogonalSeries

/-! ### 2. Orthogonal Direct Sum $H_\oplus = \bigoplus_{u \in \mathcal{U}_\gamma} H_u$ -/

/-- Orthogonal direct-sum Hilbert space $\bigoplus_{u \in \mathcal{U}_\gamma} H_u$ realized as
weighted `ℓ²` over `activeSubsets γ`. -/
noncomputable abbrev HDirectSum (γ : Finset ℕ → ℝ) (H : Type*) {Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] :=
  lp (fun u : activeSubsets γ ↦ SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) 2

section DirectSumEmbedding

variable {Ω H : Type*} [Nonempty Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private noncomputable def weightedSubsetOp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (γ : Finset ℕ → ℝ) (u : activeSubsets γ) :
    SubsetSpace (posSemidef_scalarKernel (H := H)) u.1 →L[ℝ]
      Lp ℝ 2 (infiniteProductMeasure μ) :=
  Real.sqrt (γ u.1) • subsetToInfiniteL2CLM hL2 u.1

private lemma norm_sq_weightedSubsetOp_le (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (γ : Finset ℕ → ℝ) (u : activeSubsets γ)
    (f : SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) :
    ‖weightedSubsetOp hL2 γ u f‖ ^ 2 ≤
      (γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)) * ‖f‖ ^ 2 := by
  have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
  rw [weightedSubsetOp, smul_apply, norm_smul, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hu.le]
  have hop : ‖subsetToInfiniteL2CLM hL2 u.1 f‖ ≤ ‖rkhsToL2CLM hL2‖ ^ u.1.card * ‖f‖ :=
    ((subsetToInfiniteL2CLM hL2 u.1).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_subsetToInfiniteL2CLM_le hL2 u.1) (norm_nonneg f))
  calc
    γ u.1 * ‖subsetToInfiniteL2CLM hL2 u.1 f‖ ^ 2
      ≤ γ u.1 * (‖rkhsToL2CLM hL2‖ ^ u.1.card * ‖f‖) ^ 2 := by gcongr
    _ = (γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)) * ‖f‖ ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm u.1.card 2, mul_assoc]

private lemma pairwise_orthogonal_weightedSubsetOp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ) (ξ : HDirectSum γ H) :
    Pairwise fun u v : activeSubsets γ ↦
      ⟪weightedSubsetOp hL2 γ u (ξ u), weightedSubsetOp hL2 γ v (ξ v)⟫_ℝ = 0 := by
  intro u v huv
  have hu1 : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  rw [weightedSubsetOp, weightedSubsetOp, smul_apply,
    smul_apply, real_inner_smul_left, real_inner_smul_right,
    inner_subsetToInfiniteL2CLM_eq_zero_of_ne hL2 hA hu1, mul_zero, mul_zero]

private lemma summable_norm_sq_weightedSubsetOp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (ξ : HDirectSum γ H) :
    Summable fun u : activeSubsets γ ↦ ‖weightedSubsetOp hL2 γ u (ξ u)‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hξ_sum : Summable fun u : activeSubsets γ ↦ ‖ξ u‖ ^ 2 := by
    have hlp := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun u ↦ ?_) (hξ_sum.mul_left M)
  have hu_le : γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card) ≤ M :=
    (hC (mem_range_self u)).trans (le_max_left C 0)
  exact (norm_sq_weightedSubsetOp_le hL2 γ u (ξ u)).trans
    (mul_le_mul_of_nonneg_right hu_le (sq_nonneg _))

private lemma summable_weightedSubsetOp (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (ξ : HDirectSum γ H) :
    Summable fun u : activeSubsets γ ↦ weightedSubsetOp hL2 γ u (ξ u) :=
  hasSum_of_pairwise_orthogonal_summable_norm_sq
    (pairwise_orthogonal_weightedSubsetOp hL2 hA γ ξ)
    (summable_norm_sq_weightedSubsetOp hL2 γ hbdd ξ)

/-- Canonical bounded linear embedding from the weighted orthogonal direct sum `HDirectSum γ H`
into `Lp ℝ 2 (infiniteProductMeasure μ)` sending `ξ` to
`∑' u : activeSubsets γ, √(γ u) • S_u (ξ u)`. -/
def directSumToInfiniteL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card))) :
    HDirectSum γ H →L[ℝ] Lp ℝ 2 (infiniteProductMeasure μ) := by
  let M : ℝ := max (Classical.choose hbdd) 0
  have hM : ∀ u : activeSubsets γ, γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card) ≤ M := fun u ↦
    (Classical.choose_spec hbdd (mem_range_self u)).trans (le_max_left _ 0)
  have hM_nonneg : 0 ≤ M := le_max_right _ 0
  refine LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∑' u : activeSubsets γ, weightedSubsetOp hL2 γ u (ξ u)
      map_add' := fun ξ₁ ξ₂ ↦ by
        have hterm :
            (fun u : activeSubsets γ ↦ weightedSubsetOp hL2 γ u ((ξ₁ + ξ₂) u)) =
              fun u : activeSubsets γ ↦
                weightedSubsetOp hL2 γ u (ξ₁ u) + weightedSubsetOp hL2 γ u (ξ₂ u) :=
          funext fun u ↦ by rw [lp.coeFn_add, Pi.add_apply, map_add]
        rw [hterm, Summable.tsum_add (summable_weightedSubsetOp hL2 hA γ hbdd ξ₁)
          (summable_weightedSubsetOp hL2 hA γ hbdd ξ₂)]
      map_smul' := fun c ξ ↦ by
        have hterm :
            (fun u : activeSubsets γ ↦ weightedSubsetOp hL2 γ u ((c • ξ) u)) =
              fun u : activeSubsets γ ↦ c • weightedSubsetOp hL2 γ u (ξ u) :=
          funext fun u ↦ by rw [lp.coeFn_smul, Pi.smul_apply, map_smul]
        rw [hterm, RingHom.id_apply, Summable.tsum_const_smul _
          (summable_weightedSubsetOp hL2 hA γ hbdd ξ)] }
    (Real.sqrt M) fun ξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hM_nonneg]
  change ‖∑' u : activeSubsets γ, weightedSubsetOp hL2 γ u (ξ u)‖ ^ 2 ≤ _
  rw [norm_sq_tsum_of_pairwise_orthogonal (pairwise_orthogonal_weightedSubsetOp hL2 hA γ ξ)
      (summable_norm_sq_weightedSubsetOp hL2 γ hbdd ξ)]
  have hξ_sum : Summable fun u : activeSubsets γ ↦ ‖ξ u‖ ^ 2 := by
    have hlp := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
  have hnorm_lp : ‖ξ‖ ^ 2 = ∑' u : activeSubsets γ, ‖ξ u‖ ^ 2 := by
    have hrpow := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ξ
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hrpow
  rw [hnorm_lp, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun u ↦ ?_)
    (summable_norm_sq_weightedSubsetOp hL2 γ hbdd ξ) (hξ_sum.mul_left M)
  exact (norm_sq_weightedSubsetOp_le hL2 γ u (ξ u)).trans
    (mul_le_mul_of_nonneg_right (hM u) (sq_nonneg _))

private lemma directSumToInfiniteL2CLM_apply (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (ξ : HDirectSum γ H) :
    directSumToInfiniteL2CLM hL2 hA γ hbdd ξ =
      ∑' u : activeSubsets γ, weightedSubsetOp hL2 γ u (ξ u) :=
  rfl

/-- Evaluation of `directSumToInfiniteL2CLM` on a coordinate basis element `lp.single 2 u f`. -/
@[simp]
theorem directSumToInfiniteL2CLM_single (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (u : activeSubsets γ) (f : SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) :
    directSumToInfiniteL2CLM hL2 hA γ hbdd (lp.single 2 u f) =
      Real.sqrt (γ u.1) • subsetToInfiniteL2CLM hL2 u.1 f := by
  rw [directSumToInfiniteL2CLM_apply, tsum_eq_single u]
  · rw [lp.single_apply, Pi.single_eq_same]
    rfl
  · intro v hvu
    rw [lp.single_apply, Pi.single_eq_of_ne hvu, map_zero]

/-- Exact squared $L^2$-norm formula for `directSumToInfiniteL2CLM`:
`‖directSumToInfiniteL2CLM ... ξ‖ ^ 2 = ∑' u, γ u * ‖subsetToInfiniteL2CLM hL2 u (ξ u)‖ ^ 2`. -/
theorem norm_sq_directSumToInfiniteL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (ξ : HDirectSum γ H) :
    ‖directSumToInfiniteL2CLM hL2 hA γ hbdd ξ‖ ^ 2 =
      ∑' u : activeSubsets γ, γ u.1 * ‖subsetToInfiniteL2CLM hL2 u.1 (ξ u)‖ ^ 2 := by
  rw [directSumToInfiniteL2CLM_apply,
    norm_sq_tsum_of_pairwise_orthogonal (pairwise_orthogonal_weightedSubsetOp hL2 hA γ ξ)
      (summable_norm_sq_weightedSubsetOp hL2 γ hbdd ξ)]
  refine tsum_congr fun u ↦ ?_
  have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
  rw [weightedSubsetOp, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hu.le]

/-- Injectivity of `directSumToInfiniteL2CLM` when `rkhsToL2CLM hL2` is injective. -/
theorem injective_directSumToInfiniteL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (hS_inj : Function.Injective (rkhsToL2CLM hL2))
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card))) :
    Function.Injective (directSumToInfiniteL2CLM hL2 hA γ hbdd) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hsum0 :
      (∑' u : activeSubsets γ, γ u.1 * ‖subsetToInfiniteL2CLM hL2 u.1 (ξ u)‖ ^ 2) = 0 := by
    rw [← norm_sq_directSumToInfiniteL2CLM hL2 hA γ hbdd ξ, hξ, norm_zero, sq, zero_mul]
  have hsumm :
      Summable fun u : activeSubsets γ ↦ γ u.1 * ‖subsetToInfiniteL2CLM hL2 u.1 (ξ u)‖ ^ 2 := by
    refine (summable_norm_sq_weightedSubsetOp hL2 γ hbdd ξ).congr fun u ↦ ?_
    have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
    rw [weightedSubsetOp, smul_apply, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hu.le]
  refine lp.ext (funext fun u ↦ ?_)
  have hu_nonneg : ∀ v : activeSubsets γ,
      0 ≤ γ v.1 * ‖subsetToInfiniteL2CLM hL2 v.1 (ξ v)‖ ^ 2 := fun v ↦
    mul_nonneg (mem_activeSubsets_iff.mp v.2).le (sq_nonneg _)
  have hu_le : γ u.1 * ‖subsetToInfiniteL2CLM hL2 u.1 (ξ u)‖ ^ 2 ≤ 0 :=
    hsum0 ▸ hsumm.le_tsum u fun v _ ↦ hu_nonneg v
  have hu0 : γ u.1 * ‖subsetToInfiniteL2CLM hL2 u.1 (ξ u)‖ ^ 2 = 0 :=
    le_antisymm hu_le (hu_nonneg u)
  rcases mul_eq_zero.mp hu0 with hγ0 | hnorm0
  · exact absurd hγ0 (mem_activeSubsets_iff.mp u.2).ne'
  · have hSu0 : subsetToInfiniteL2CLM hL2 u.1 (ξ u) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact (injective_iff_map_eq_zero _).mp (injective_subsetToInfiniteL2CLM hL2 hS_inj u.1)
      (ξ u) hSu0

omit [Nonempty Ω] [MeasurableSpace Ω] in
private lemma summable_sqrt_mul_eval_of_mem_infiniteDomain (γ : Finset ℕ → ℝ)
    (ξ : HDirectSum γ H) {z : ℕ → Ω} (hz : z ∈ infiniteDomain (scalarKernel H) γ) :
    Summable fun u : activeSubsets γ ↦ Real.sqrt (γ u.1) * (ξ u) z := by
  have hξ_sum : Summable fun u : activeSubsets γ ↦ ‖ξ u‖ ^ 2 := by
    have hlp := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
  rw [mem_infiniteDomain_iff] at hz
  refine Summable.of_norm_bounded ((hz.add hξ_sum).div_const 2) fun u ↦ ?_
  have heval_sq : ((ξ u) z) ^ 2 ≤ subsetKernel (scalarKernel H) u.1 z z * ‖ξ u‖ ^ 2 := by
    have h1 : |(ξ u) z| = |⟪ξ u, RKHS.kerFun
        (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) z 1⟫_ℝ| := by
      rw [inner_kerFun_one]
    have hker_sq :
        ‖RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) z 1‖ ^ 2 =
          subsetKernel (scalarKernel H) u.1 z z := by
      rw [norm_kerFun_one_sq, scalarKernel_subsetSpace]
    have hle : |(ξ u) z| ≤
        ‖ξ u‖ * ‖RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) z 1‖ :=
      h1 ▸ abs_real_inner_le_norm _ _
    calc
      ((ξ u) z) ^ 2 = |(ξ u) z| ^ 2 := (sq_abs _).symm
      _ ≤ (‖ξ u‖ * ‖RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) z 1‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = subsetKernel (scalarKernel H) u.1 z z * ‖ξ u‖ ^ 2 := by
        rw [mul_pow, hker_sq, mul_comm]
  have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
  let A := γ u.1 * subsetKernel (scalarKernel H) u.1 z z
  let B := ‖ξ u‖ ^ 2
  have hA : 0 ≤ A := mul_nonneg hu.le
    (subsetKernel_diag_nonneg (posSemidef_scalarKernel (H := H)) u.1 z)
  have hB : 0 ≤ B := sq_nonneg _
  have hsq : ‖Real.sqrt (γ u.1) * (ξ u) z‖ ^ 2 ≤ ((A + B) / 2) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hu.le]
    calc
      γ u.1 * ((ξ u) z) ^ 2 ≤ γ u.1 * (subsetKernel (scalarKernel H) u.1 z z * ‖ξ u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left heval_sq hu.le
      _ = A * B := by dsimp [A, B]; ring
      _ ≤ ((A + B) / 2) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Almost-everywhere series representation of `directSumToInfiniteL2CLM` on
`infiniteDomain (scalarKernel H) γ`. -/
theorem coeFn_directSumToInfiniteL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (ξ : HDirectSum γ H) :
    ∀ᵐ z ∂(infiniteProductMeasure μ),
      z ∈ infiniteDomain (scalarKernel H) γ →
        (directSumToInfiniteL2CLM hL2 hA γ hbdd ξ : (ℕ → Ω) → ℝ) z =
          ∑' u : activeSubsets γ, Real.sqrt (γ u.1) * (ξ u) z := by
  have : Countable (activeSubsets γ) := Subtype.countable
  have hsum := summable_weightedSubsetOp hL2 hA γ hbdd ξ
  by_cases hemp : IsEmpty (activeSubsets γ)
  · have hzero : directSumToInfiniteL2CLM hL2 hA γ hbdd ξ = 0 := by
      rw [directSumToInfiniteL2CLM_apply]
      simp
    filter_upwards [Lp.coeFn_zero ℝ 2 (infiniteProductMeasure μ)] with z hz _
    rw [hzero, hz, Pi.zero_apply]
    simp
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨f_surj, hf_surj⟩ := exists_surjective_nat (activeSubsets γ)
    let F : ℕ → Finset (activeSubsets γ) := fun n ↦ (Finset.range (n + 1)).image f_surj
    have hF_top : Tendsto F atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      have hex : ∀ u ∈ s, ∃ k : ℕ, f_surj k = u := fun u _ ↦ hf_surj u
      choose k hk using hex
      refine ⟨s.attach.sup (fun u ↦ k u.1 u.2), fun n hn u hu ↦ Finset.mem_image.mpr ?_⟩
      refine ⟨k u hu, Finset.mem_range.mpr ?_, hk u hu⟩
      have hle : k u hu ≤ s.attach.sup (fun v ↦ k v.1 v.2) :=
        Finset.le_sup (f := fun v : s ↦ k v.1 v.2) (Finset.mem_attach s ⟨u, hu⟩)
      omega
    have hlim_lp :
        Tendsto (fun n : ℕ ↦ ∑ u ∈ F n, weightedSubsetOp hL2 γ u (ξ u))
          atTop (𝓝 (directSumToInfiniteL2CLM hL2 hA γ hbdd ξ)) := by
      rw [directSumToInfiniteL2CLM_apply]
      exact hsum.hasSum.comp hF_top
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hlim_lp).exists_seq_tendsto_ae
    have hterm_ae :
        ∀ᵐ z ∂(infiniteProductMeasure μ), ∀ u : activeSubsets γ,
          (weightedSubsetOp hL2 γ u (ξ u) : (ℕ → Ω) → ℝ) z =
            Real.sqrt (γ u.1) * (ξ u) z := by
      rw [ae_all_iff]
      intro u
      filter_upwards [Lp.coeFn_smul (Real.sqrt (γ u.1)) (subsetToInfiniteL2CLM hL2 u.1 (ξ u)),
        coeFn_subsetToInfiniteL2CLM hL2 u.1 (ξ u)] with z hsmul hsub
      rw [weightedSubsetOp, smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsub]
    have hsum_ae :
        ∀ᵐ z ∂(infiniteProductMeasure μ), ∀ n : ℕ,
          ((∑ u ∈ F n, weightedSubsetOp hL2 γ u (ξ u) : Lp ℝ 2 (infiniteProductMeasure μ)) :
            (ℕ → Ω) → ℝ) z =
            ∑ u ∈ F n, Real.sqrt (γ u.1) * (ξ u) z := by
      rw [ae_all_iff]
      intro n
      have hfin :
          ∀ᵐ z ∂(infiniteProductMeasure μ),
            ((∑ u ∈ F n, weightedSubsetOp hL2 γ u (ξ u) : Lp ℝ 2 (infiniteProductMeasure μ)) :
              (ℕ → Ω) → ℝ) z =
              ∑ u ∈ F n, (weightedSubsetOp hL2 γ u (ξ u) : (ℕ → Ω) → ℝ) z := by
        induction F n using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 (infiniteProductMeasure μ)] with z hz
          rw [hz, Pi.zero_apply]
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (weightedSubsetOp hL2 γ a (ξ a))
            (∑ u ∈ s, weightedSubsetOp hL2 γ u (ξ u)), ih] with z hadd hs
          rw [hadd, Pi.add_apply, hs]
      filter_upwards [hfin, hterm_ae] with z hz1 hz2
      rw [hz1]
      exact Finset.sum_congr rfl fun u _ ↦ hz2 u
    filter_upwards [hns_ae, hsum_ae] with z hlim_z hsum_z hz_dom
    have hlim_rhs :
        Tendsto (fun k : ℕ ↦
            ((∑ u ∈ F (ns k), weightedSubsetOp hL2 γ u (ξ u) :
              Lp ℝ 2 (infiniteProductMeasure μ)) : (ℕ → Ω) → ℝ) z)
          atTop (𝓝 (∑' u : activeSubsets γ, Real.sqrt (γ u.1) * (ξ u) z)) := by
      have hts := ((summable_sqrt_mul_eval_of_mem_infiniteDomain γ ξ hz_dom).hasSum.comp
        (hF_top.comp hns_mono.tendsto_atTop))
      exact hts.congr fun k ↦ (hsum_z (ns k)).symm
    exact tendsto_nhds_unique hlim_z hlim_rhs

end DirectSumEmbedding

/-! ### 3. Isometric Equivalence $H_\gamma \simeqₗᵢ[\mathbb{R}] H_\oplus$ and $L^2(\mathcal{X})$ -/

section InfiniteVariateSpaceEquiv

variable {Ω H : Type*} [Nonempty Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private noncomputable def directSumFeature (γ : Finset ℕ → ℝ)
    (x : infiniteDomain (scalarKernel H) γ) : HDirectSum γ H :=
  ⟨fun u : activeSubsets γ ↦
      Real.sqrt (γ u.1) • RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) x.1 1,
    memℓp_gen (by
      have hsumm : Summable fun u : activeSubsets γ ↦
          γ u.1 * subsetKernel (scalarKernel H) u.1 x.1 x.1 :=
        mem_infiniteDomain_iff.mp x.2
      refine hsumm.congr fun u ↦ ?_
      have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg
        (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hu.le, norm_kerFun_one_sq,
        scalarKernel_subsetSpace])⟩

omit [Nonempty Ω] [MeasurableSpace Ω] in
private lemma inner_directSum_feature (γ : Finset ℕ → ℝ) (ξ : HDirectSum γ H)
    (x : infiniteDomain (scalarKernel H) γ) :
    ⟪ξ, directSumFeature γ x⟫_ℝ = ∑' u : activeSubsets γ, Real.sqrt (γ u.1) * (ξ u) x.1 := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun u ↦ ?_
  have h : (directSumFeature γ x) u =
      Real.sqrt (γ u.1) •
        RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) x.1 1 := rfl
  rw [h, real_inner_smul_right, inner_kerFun_one]

omit [Nonempty Ω] [MeasurableSpace Ω] in
private lemma inner_directSumFeature_self (γ : Finset ℕ → ℝ)
    (x y : infiniteDomain (scalarKernel H) γ) :
    ⟪directSumFeature γ x, directSumFeature γ y⟫_ℝ = infiniteKernel (scalarKernel H) γ x y := by
  rw [inner_directSum_feature, infiniteKernel_def]
  refine tsum_congr fun u ↦ ?_
  have h : (directSumFeature γ x) u =
      Real.sqrt (γ u.1) •
        RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u.1) x.1 1 := rfl
  have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
  rw [h, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, kerFun_one_apply, scalarKernel_subsetSpace,
    subsetKernel_symm (posSemidef_scalarKernel (H := H)) u.1 y.1 x.1, ← mul_assoc,
    Real.mul_self_sqrt hu.le]

private lemma dense_range_directSumFeature (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (hS_inj : Function.Injective (rkhsToL2CLM hL2))
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    (Submodule.span ℝ (range (directSumFeature (H := H) γ))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  by_contra hnot
  let K : Submodule ℝ (HDirectSum γ H) :=
    (Submodule.span ℝ (range (directSumFeature (H := H) γ))).topologicalClosure
  have hK_closed : IsClosed (K : Set (HDirectSum γ H)) := Submodule.isClosed_topologicalClosure _
  have hK_orth : Kᗮ ≠ ⊥ := by
    intro hbot
    have hK_top : K = ⊤ := by
      rw [← K.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
    have hnot' : ξ ∉ K := hnot
    rw [hK_top] at hnot'
    exact hnot' Submodule.mem_top
  obtain ⟨η, hη_mem, hη_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_orth
  have hη_zero_pt : ∀ x : infiniteDomain (scalarKernel H) γ, ⟪η, directSumFeature γ x⟫_ℝ = 0 := by
    intro x
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal K η).mp hη_mem (directSumFeature γ x)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self x)))
  have hLp_zero : directSumToInfiniteL2CLM hL2 hA γ hbdd η = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_directSumToInfiniteL2CLM hL2 hA γ hbdd η, hX_ae,
      Lp.coeFn_zero ℝ 2 (infiniteProductMeasure μ)] with z hz1 hz_dom hz0
    rw [hz1 hz_dom, hz0, Pi.zero_apply, ← inner_directSum_feature γ η ⟨z, hz_dom⟩,
      hη_zero_pt ⟨z, hz_dom⟩]
  exact hη_ne (injective_directSumToInfiniteL2CLM hL2 hA hS_inj γ hbdd
    (hLp_zero.trans (map_zero _).symm))

/-- Canonical linear isometric equivalence between the infinite-variate reproducing kernel Hilbert
space `InfiniteVariateSpace (posSemidef_scalarKernel) γ` and the weighted orthogonal direct sum
`HDirectSum γ H`. -/
def infiniteVariateEquivLpDirectSum (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (hS_inj : Function.Injective (rkhsToL2CLM hL2))
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ ≃ₗᵢ[ℝ] HDirectSum γ H := by
  let hk_inf := posSemidef_infiniteKernel (posSemidef_scalarKernel (H := H)) γ
  let ψ₁ : infiniteDomain (scalarKernel H) γ →
      InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ :=
    fun x ↦ RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1
  have hψ₁_inner : ∀ x y : infiniteDomain (scalarKernel H) γ,
      ⟪ψ₁ x, ψ₁ y⟫_ℝ = infiniteKernel (scalarKernel H) γ x y := by
    intro x y
    dsimp only [ψ₁]
    rw [inner_kerFun_one, kerFun_one_apply, scalarKernel_infiniteVariateSpace]
    simpa only [star_trivial] using hk_inf.isHermitian.apply x y
  have hψ₁_dense : (Submodule.span ℝ (range ψ₁)).topologicalClosure = ⊤ := by
    have hspan :
        Submodule.span ℝ {z | ∃ (x : infiniteDomain (scalarKernel H) γ) (v : ℝ),
          RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x v = z} =
          Submodule.span ℝ (range ψ₁) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, v, rfl⟩
        have hv :
            RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x v =
              v • ψ₁ x := by
          have hsmul := (RKHS.kerFun
            (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x).map_smul v (1 : ℝ)
          simpa [ψ₁] using hsmul
        rw [hv]
        exact Submodule.smul_mem _ v (Submodule.subset_span (mem_range_self x))
      · rintro _ ⟨x, rfl⟩
        exact Submodule.subset_span ⟨x, 1, rfl⟩
    have hdense := RKHS.kerFun_dense
      (H := InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ)
    rwa [hspan] at hdense
  exact (hk_inf.kolmogorovEquiv ψ₁ hψ₁_inner hψ₁_dense).symm.trans
    (hk_inf.kolmogorovEquiv (directSumFeature (H := H) γ)
      (inner_directSumFeature_self (H := H) γ)
      (dense_range_directSumFeature hL2 hA hS_inj γ hbdd hX_ae))

private lemma infiniteVariateEquivLpDirectSum_kerFun (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (hS_inj : Function.Injective (rkhsToL2CLM hL2))
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (x : infiniteDomain (scalarKernel H) γ) :
    infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae
        (RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) x 1) =
      directSumFeature (H := H) γ x := by
  let hk_inf := posSemidef_infiniteKernel (posSemidef_scalarKernel (H := H)) γ
  dsimp only [infiniteVariateEquivLpDirectSum, LinearIsometryEquiv.trans_apply]
  have h1 := hk_inf.kolmogorovEquiv_apply
    (fun y ↦ RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) y 1)
    (fun a b ↦ by
      rw [inner_kerFun_one, kerFun_one_apply, scalarKernel_infiniteVariateSpace]
      simpa only [star_trivial] using hk_inf.isHermitian.apply a b)
    (by
      have hspan :
          Submodule.span ℝ {z | ∃ (y : infiniteDomain (scalarKernel H) γ) (v : ℝ),
            RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) y v = z} =
            Submodule.span ℝ (range fun y ↦
              RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) y 1) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨y, v, rfl⟩
          have hv :
              RKHS.kerFun (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) y v =
                v • RKHS.kerFun
                  (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) y 1 := by
            simpa using (RKHS.kerFun
              (InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) y).map_smul v (1 : ℝ)
          rw [hv]
          exact Submodule.smul_mem _ v (Submodule.subset_span (mem_range_self y))
        · rintro _ ⟨y, rfl⟩
          exact Submodule.subset_span ⟨y, 1, rfl⟩
      have hdense := RKHS.kerFun_dense
        (H := InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ)
      rwa [hspan] at hdense) x
  have h2 := hk_inf.kolmogorovEquiv_apply
    (directSumFeature (H := H) γ)
    (inner_directSumFeature_self (H := H) γ)
    (dense_range_directSumFeature hL2 hA hS_inj γ hbdd hX_ae) x
  rw [← h1, LinearIsometryEquiv.symm_apply_apply, h2]

/-- Pointwise series expansion of any `f : InfiniteVariateSpace` on `infiniteDomain`:
`f x = ∑' u : activeSubsets γ, √(γ u) * (infiniteVariateEquivLpDirectSum ... f u) x.1`. -/
theorem infiniteVariateSpace_apply_eq_tsum (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (hS_inj : Function.Injective (rkhsToL2CLM hL2))
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ)
    (x : infiniteDomain (scalarKernel H) γ) :
    f x = ∑' u : activeSubsets γ,
      Real.sqrt (γ u.1) *
        (infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae f u) x.1 := by
  rw [← inner_kerFun_one f x,
    ← (infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae).inner_map_map,
    infiniteVariateEquivLpDirectSum_kerFun, inner_directSum_feature]

/-- Orthogonal direct-sum squared norm formula in `InfiniteVariateSpace`:
writing `f_u = √(γ u) • ξ_u ∈ H_u`, `‖f‖ ^ 2 = ∑' u : activeSubsets γ, (γ u)⁻¹ * ‖f_u‖ ^ 2`. -/
theorem norm_sq_infiniteVariateSpace (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (hS_inj : Function.Injective (rkhsToL2CLM hL2))
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) :
    ‖f‖ ^ 2 = ∑' u : activeSubsets γ,
      (γ u.1)⁻¹ *
        ‖Real.sqrt (γ u.1) •
          (infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae f u)‖ ^ 2 := by
  let ξ := infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae f
  have hnorm : ‖f‖ ^ 2 = ∑' u : activeSubsets γ, ‖ξ u‖ ^ 2 := by
    rw [← (infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae).norm_map f]
    have hrpow := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ξ
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hrpow
  rw [hnorm]
  refine tsum_congr fun u ↦ ?_
  dsimp only [ξ]
  have hu : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hu.le,
    inv_mul_cancel_left₀ hu.ne']

omit [Nonempty Ω] [IsProbabilityMeasure μ] in
private lemma nullMeasurableSet_infiniteDomain (γ : Finset ℕ → ℝ)
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    NullMeasurableSet (infiniteDomain (scalarKernel H) γ) (infiniteProductMeasure μ) :=
  NullMeasurableSet.of_compl (NullMeasurableSet.of_null (ae_iff.mp hX_ae))

omit [Nonempty Ω] [IsProbabilityMeasure μ] in
private lemma nullMeasurableSet_subtype_image (γ : Finset ℕ → ℝ)
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    {t : Set (infiniteDomain (scalarKernel H) γ)} (ht : MeasurableSet t) :
    NullMeasurableSet (Subtype.val '' t) (infiniteProductMeasure μ) := by
  obtain ⟨s, hs, rfl⟩ := ht
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact hs.nullMeasurableSet.inter (nullMeasurableSet_infiniteDomain (H := H) γ hX_ae)

omit [Nonempty Ω] [IsProbabilityMeasure μ] in
/-- When `infiniteDomain (scalarKernel H) γ` has full `infiniteProductMeasure μ`-measure, the
subtype coercion `Subtype.val : infiniteDomain (scalarKernel H) γ → (ℕ → Ω)` is measure-preserving
from `infiniteDomainMeasure (scalarKernel H) γ μ` to `infiniteProductMeasure μ`. -/
theorem measurePreserving_infiniteDomain_coe (γ : Finset ℕ → ℝ)
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    MeasurePreserving (Subtype.val : infiniteDomain (scalarKernel H) γ → (ℕ → Ω))
      (infiniteDomainMeasure (scalarKernel H) γ μ) (infiniteProductMeasure μ) := by
  refine ⟨measurable_subtype_coe, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_subtype_coe hs, infiniteDomainMeasure_def,
    Measure.comap_preimage Subtype.val (infiniteProductMeasure μ) Subtype.val_injective
      measurable_subtype_coe (fun _ ht ↦ nullMeasurableSet_subtype_image (H := H) γ hX_ae ht) hs,
    Subtype.range_coe, ← Measure.restrict_apply hs, Measure.restrict_eq_self_of_ae_mem hX_ae]

/-- Linear isometric equivalence between `Lp ℝ 2 (infiniteProductMeasure μ)` and
`Lp ℝ 2 (infiniteDomainMeasure (scalarKernel H) γ μ)` when `infiniteDomain (scalarKernel H) γ`
has full `infiniteProductMeasure μ`-measure. -/
def lpInfiniteProdEquivDomain (γ : Finset ℕ → ℝ)
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    Lp ℝ 2 (infiniteProductMeasure μ) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (infiniteDomainMeasure (scalarKernel H) γ μ) := by
  let hmp := measurePreserving_infiniteDomain_coe (H := H) γ hX_ae
  let L : Lp ℝ 2 (infiniteProductMeasure μ) →ₗᵢ[ℝ]
      Lp ℝ 2 (infiniteDomainMeasure (scalarKernel H) γ μ) :=
    Lp.compMeasurePreservingₗᵢ ℝ
      (Subtype.val : infiniteDomain (scalarKernel H) γ → (ℕ → Ω)) hmp
  refine LinearIsometryEquiv.ofSurjective L fun g ↦ ?_
  let g₀ : infiniteDomain (scalarKernel H) γ → ℝ := (Lp.aestronglyMeasurable g).mk (⇑g)
  have hg₀_sm : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hg₀_ae : (⇑g : infiniteDomain (scalarKernel H) γ → ℝ) =ᵐ[
      infiniteDomainMeasure (scalarKernel H) γ μ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  rcases hg₀_sm with ⟨fs, hfs⟩
  have hB : ∀ (n : ℕ) (a : ℝ), ∃ B : Set (ℕ → Ω), MeasurableSet B ∧
      Subtype.val ⁻¹' B = fs n ⁻¹' {a} := fun n a ↦
    (fs n).measurable (MeasurableSet.singleton a)
  let B : ℕ → ℝ → Set (ℕ → Ω) := fun n a ↦ (hB n a).choose
  have hB_meas : ∀ n a, MeasurableSet (B n a) := fun n a ↦ (hB n a).choose_spec.1
  have hB_pre : ∀ n a, Subtype.val ⁻¹' B n a = fs n ⁻¹' {a} :=
    fun n a ↦ (hB n a).choose_spec.2
  let T : ℕ → (ℕ → Ω) → ℝ := fun n z ↦
    ∑ a ∈ (fs n).range, (B n a).indicator (fun _ ↦ a) z
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦
    Finset.measurable_sum _ fun a _ ↦ measurable_const.indicator (hB_meas n a)
  have hT_eq : ∀ n (x : infiniteDomain (scalarKernel H) γ), T n x.1 = fs n x := by
    intro n x
    dsimp only [T]
    have hterm : ∀ a ∈ (fs n).range,
        (B n a).indicator (fun _ ↦ a) x.1 = if a = fs n x then a else 0 := by
      intro a _
      by_cases hx : x.1 ∈ B n a
      · have hx' : x ∈ fs n ⁻¹' {a} := hB_pre n a ▸ hx
        have ha : a = fs n x := hx'.symm
        rw [Set.indicator_of_mem hx]
        simp [ha]
      · have hx' : x ∉ fs n ⁻¹' {a} := by rwa [← hB_pre n a]
        have ha : a ≠ fs n x := fun h ↦ hx' h.symm
        rw [Set.indicator_of_notMem hx]
        simp [ha]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [SimpleFunc.mem_range.mpr ⟨x, rfl⟩]
  let gExt : (ℕ → Ω) → ℝ := fun z ↦
    (Filter.liminf (fun n ↦ ((T n z : ℝ) : EReal)) atTop).toReal
  have hgExt_meas : Measurable gExt :=
    (Measurable.liminf fun n ↦ (hT_meas n).coe_real_ereal).ereal_toReal
  have hgExt_coe : ∀ x : infiniteDomain (scalarKernel H) γ, gExt x.1 = g₀ x := by
    intro x
    have htend : Tendsto (fun n ↦ ((T n x.1 : ℝ) : EReal)) atTop (𝓝 ((g₀ x : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto (g₀ x)).comp (by simpa only [hT_eq] using hfs x)
    simp only [gExt, htend.liminf_eq, EReal.toReal_coe]
  have hgExt_sm : AEStronglyMeasurable gExt (infiniteProductMeasure μ) :=
    hgExt_meas.stronglyMeasurable.aestronglyMeasurable
  have hgExt_mem : MemLp gExt 2 (infiniteProductMeasure μ) := by
    have hmap_sm : AEStronglyMeasurable gExt
        (Measure.map (Subtype.val : infiniteDomain (scalarKernel H) γ → (ℕ → Ω))
          (infiniteDomainMeasure (scalarKernel H) γ μ)) :=
      hmp.map_eq.symm ▸ hgExt_sm
    rw [MemLp, ← hmp.map_eq, eLpNorm_map_measure hmap_sm measurable_subtype_coe.aemeasurable]
    have hcomp_ae : gExt ∘ Subtype.val =ᵐ[infiniteDomainMeasure (scalarKernel H) γ μ] ⇑g :=
      EventuallyEq.trans (Eventually.of_forall hgExt_coe) hg₀_ae.symm
    rw [eLpNorm_congr_ae hcomp_ae]
    exact (Lp.memLp g).eLpNorm_lt_top
  refine ⟨hgExt_mem.toLp gExt, Lp.ext ?_⟩
  have h1 := Lp.coeFn_compMeasurePreserving (hgExt_mem.toLp gExt) hmp
  have h2 := hmp.quasiMeasurePreserving.ae hgExt_mem.coeFn_toLp
  filter_upwards [h1, h2, hg₀_ae] with x hx1 hx2 hx3
  have hL_eq : L (hgExt_mem.toLp gExt) =
      Lp.compMeasurePreserving Subtype.val hmp (hgExt_mem.toLp gExt) := rfl
  rw [hL_eq, hx1, Function.comp_apply, hx2, hgExt_coe, ← hx3]

omit [Nonempty Ω] [IsProbabilityMeasure μ] in
/-- Explicit action of `lpInfiniteProdEquivDomain` as `Lp.compMeasurePreserving Subtype.val`. -/
theorem lpInfiniteProdEquivDomain_apply (γ : Finset ℕ → ℝ)
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (y : Lp ℝ 2 (infiniteProductMeasure μ)) :
    lpInfiniteProdEquivDomain γ hX_ae y =
      Lp.compMeasurePreserving Subtype.val
        (measurePreserving_infiniteDomain_coe (H := H) γ hX_ae) y := by
  rfl

/-- Canonical continuous linear identity embedding
$S_\gamma : H_\gamma \to L^2(\mathcal{X}, \mu^{\mathbb{N}})$ sending `f : InfiniteVariateSpace`
to its $L^2(\mathcal{X}, \mu^{\mathbb{N}})$ equivalence class on `infiniteDomain`. -/
def infiniteVariateToDomainL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (hS_inj : Function.Injective (rkhsToL2CLM hL2))
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ →L[ℝ]
      Lp ℝ 2 (infiniteDomainMeasure (scalarKernel H) γ μ) :=
  (lpInfiniteProdEquivDomain γ hX_ae).toLinearIsometry.toContinuousLinearMap ∘L
    directSumToInfiniteL2CLM hL2 hA γ hbdd ∘L
    (infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae
      ).toLinearIsometry.toContinuousLinearMap

/-- `infiniteVariateToDomainL2CLM ... f` agrees `infiniteDomainMeasure`-almost everywhere with
the underlying function `⇑f` on `infiniteDomain (scalarKernel H) γ`. -/
theorem coeFn_infiniteVariateToDomainL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (hS_inj : Function.Injective (rkhsToL2CLM hL2))
    (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (f : InfiniteVariateSpace (posSemidef_scalarKernel (H := H)) γ) :
    (infiniteVariateToDomainL2CLM hL2 hA hS_inj γ hbdd hX_ae f :
      infiniteDomain (scalarKernel H) γ → ℝ) =ᵐ[
        infiniteDomainMeasure (scalarKernel H) γ μ] ⇑f := by
  let hmp := measurePreserving_infiniteDomain_coe (H := H) γ hX_ae
  let ξ := infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae f
  have h1 := Lp.coeFn_compMeasurePreserving
    (directSumToInfiniteL2CLM hL2 hA γ hbdd ξ) hmp
  have h2 := hmp.quasiMeasurePreserving.ae
    (coeFn_directSumToInfiniteL2CLM hL2 hA γ hbdd ξ)
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [infiniteVariateToDomainL2CLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [lpInfiniteProdEquivDomain_apply, hx1, Function.comp_apply, hx2 x.2,
    infiniteVariateSpace_apply_eq_tsum hL2 hA hS_inj γ hbdd hX_ae f x]

end InfiniteVariateSpaceEquiv
/-! ### 4. Main Characterization of Compact Infinite-Variate Embeddings (Theorem `InfDimThm`) -/

section MainInfiniteTheorem

variable {Ω H : Type*} [Nonempty Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private noncomputable def coordProjCLM (γ : Finset ℕ → ℝ) (u : activeSubsets γ) :
    HDirectSum γ H →L[ℝ] SubsetSpace (posSemidef_scalarKernel (H := H)) u.1 :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ξ u
      map_add' := fun ξ₁ ξ₂ ↦ by rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c ξ ↦ by simp [lp.coeFn_smul] }
    1 fun ξ ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) ξ u

private noncomputable def finiteTruncDirectSumCLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (γ : Finset ℕ → ℝ) (F : Finset (activeSubsets γ)) :
    HDirectSum γ H →L[ℝ] Lp ℝ 2 (infiniteProductMeasure μ) :=
  ∑ u ∈ F, weightedSubsetOp hL2 γ u ∘L coordProjCLM γ u

private lemma isCompactOperator_finiteTruncDirectSumCLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (F : Finset (activeSubsets γ)) :
    IsCompactOperator ⇑(finiteTruncDirectSumCLM hL2 γ F) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp [finiteTruncDirectSumCLM, isCompactOperator_zero]
  | @insert u s hu ih =>
    rw [finiteTruncDirectSumCLM, Finset.sum_insert hu]
    have hcomp_u : IsCompactOperator ⇑(weightedSubsetOp hL2 γ u ∘L coordProjCLM γ u) := by
      rw [weightedSubsetOp, ContinuousLinearMap.smul_comp]
      exact ((isCompactOperator_subsetToInfiniteL2CLM hL2 hS u.1).comp_clm
        (coordProjCLM γ u)).smul (Real.sqrt (γ u.1))
    exact hcomp_u.add ih

private lemma diff_directSumToInfiniteL2CLM_finiteTrunc (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (F : Finset (activeSubsets γ)) (ξ : HDirectSum γ H) :
    (directSumToInfiniteL2CLM hL2 hA γ hbdd - finiteTruncDirectSumCLM hL2 γ F) ξ =
      ∑' u : activeSubsets γ,
        if u ∈ F then (0 : Lp ℝ 2 (infiniteProductMeasure μ))
        else weightedSubsetOp hL2 γ u (ξ u) := by
  have hsum := summable_weightedSubsetOp hL2 hA γ hbdd ξ
  rw [sub_apply, directSumToInfiniteL2CLM_apply]
  have h2 : finiteTruncDirectSumCLM hL2 γ F ξ =
      ∑ u ∈ F, weightedSubsetOp hL2 γ u (ξ u) :=
    sum_apply _ _ _
  rw [h2, ← hsum.sum_add_tsum_compl (s := F), add_sub_cancel_left]
  have hind := tsum_subtype (Fᶜ : Set (activeSubsets γ))
    fun u ↦ weightedSubsetOp hL2 γ u (ξ u)
  rw [hind]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : u ∈ F
  · simp [hu]
  · simp [hu]

private lemma norm_sub_finiteTruncDirectSumCLM_le (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (F : Finset (activeSubsets γ)) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ u : activeSubsets γ, u ∉ F → γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card) ≤ δ) :
    ‖directSumToInfiniteL2CLM hL2 hA γ hbdd - finiteTruncDirectSumCLM hL2 γ F‖ ≤
      Real.sqrt δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg δ) fun ξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hδ_nonneg, diff_directSumToInfiniteL2CLM_finiteTrunc]
  let w : activeSubsets γ → Lp ℝ 2 (infiniteProductMeasure μ) := fun u ↦
    if u ∈ F then 0 else weightedSubsetOp hL2 γ u (ξ u)
  have horth : Pairwise fun u v : activeSubsets γ ↦ ⟪w u, w v⟫_ℝ = 0 := by
    intro u v huv
    dsimp only [w]
    split_ifs with hu hv hv
    · simp
    · simp
    · simp
    · exact pairwise_orthogonal_weightedSubsetOp hL2 hA γ ξ huv
  have hsum_w : Summable fun u : activeSubsets γ ↦ ‖w u‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun u ↦ ?_)
      (summable_norm_sq_weightedSubsetOp hL2 γ hbdd ξ)
    dsimp only [w]
    split_ifs
    · simp
    · exact le_rfl
  rw [norm_sq_tsum_of_pairwise_orthogonal horth hsum_w]
  have hξ_sum : Summable fun u : activeSubsets γ ↦ ‖ξ u‖ ^ 2 := by
    have hlp := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
  have hnorm_lp : ‖ξ‖ ^ 2 = ∑' u : activeSubsets γ, ‖ξ u‖ ^ 2 := by
    have hrpow := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ξ
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hrpow
  rw [hnorm_lp, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun u ↦ ?_) hsum_w (hξ_sum.mul_left δ)
  dsimp only [w]
  split_ifs with hu
  · simp [mul_nonneg hδ_nonneg (sq_nonneg _)]
  · exact (norm_sq_weightedSubsetOp_le hL2 γ u (ξ u)).trans
      (mul_le_mul_of_nonneg_right (hδ u hu) (sq_nonneg _))

/-- **Cofinite compactness criterion for `directSumToInfiniteL2CLM`**: when the univariate
embedding `rkhsToL2CLM hL2` is compact, `directSumToInfiniteL2CLM` is compact if and only if
`u ↦ γ u * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card)` tends to `0` along `Filter.cofinite` on
`activeSubsets γ`. -/
theorem isCompactOperator_directSumToInfiniteL2CLM_iff_tendsto_cofinite
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card))) :
    IsCompactOperator ⇑(directSumToInfiniteL2CLM hL2 hA γ hbdd) ↔
      Tendsto (fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card))
        Filter.cofinite (𝓝 0) := by
  constructor
  · intro hcpt
    by_contra hnot
    have hnot' :
        ¬ ∀ ε > 0,
          {u : activeSubsets γ |
            ¬ dist (γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)) 0 < ε}.Finite := by
      simpa only [Metric.tendsto_nhds, Filter.Eventually, mem_cofinite, Set.compl_ofPred] using hnot
    push Not at hnot'
    obtain ⟨ε, hε, hinf⟩ := hnot'
    let U₀ : Set (activeSubsets γ) :=
      {u : activeSubsets γ | ε ≤ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)}
    have hU₀ : U₀.Infinite := hinf.mono fun u hu ↦ by
      have hu_pos : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
      have hnonneg : 0 ≤ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card) :=
        mul_nonneg hu_pos.le (pow_nonneg (norm_nonneg _) _)
      rwa [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hu
    let ψ : ℕ ↪ U₀ := Set.Infinite.natEmbedding U₀ hU₀
    let u : ℕ → activeSubsets γ := fun n ↦ (ψ n).1
    have hu_inj : Function.Injective u := Subtype.val_injective.comp ψ.injective
    have hex_vec : ∀ n : ℕ,
        ∃ f : SubsetSpace (posSemidef_scalarKernel (H := H)) (u n).1,
          ‖f‖ = 1 ∧ (1 / 2 : ℝ) * ‖rkhsToL2CLM hL2‖ ^ (2 * (u n).1.card) <
            ‖subsetToInfiniteL2CLM hL2 (u n).1 f‖ ^ 2 := by
      intro n
      refine exists_norm_sq_subsetToInfiniteL2CLM_gt hL2 (u n).1 ?_
      by_cases hcard : (u n).1 = ∅
      · exact Or.inr hcard
      · refine Or.inl ?_
        have hge : ε ≤ γ (u n).1 * ‖rkhsToL2CLM hL2‖ ^ (2 * (u n).1.card) := (ψ n).2
        by_contra hnorm0
        have h0 : ‖rkhsToL2CLM hL2‖ = 0 := le_antisymm (not_lt.mp hnorm0) (norm_nonneg _)
        have hexp0 : 2 * (u n).1.card ≠ 0 := by
          intro h0'
          exact hcard (Finset.card_eq_zero.mp (by omega))
        rw [h0, zero_pow hexp0, mul_zero] at hge
        linarith
    choose f hf_norm hf_gt using hex_vec
    let e : ℕ → HDirectSum γ H := fun n ↦ lp.single 2 (u n) (f n)
    have he_ortho : Orthonormal ℝ e := by
      refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
      · dsimp only [e]
        rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), hf_norm n]
      · dsimp only [e]
        rw [lp.inner_single_left, lp.single_apply,
          Pi.single_eq_of_ne (hu_inj.ne hmn), inner_zero_right]
    have hlim : Tendsto (fun n ↦ directSumToInfiniteL2CLM hL2 hA γ hbdd (e n)) atTop (𝓝 0) :=
      (isCompactOperator_iff_forall_tendstoWeakZero.mp hcpt) e
        (tendstoWeakZero_of_orthonormal he_ortho)
    have hsq_lim :
        Tendsto (fun n ↦ ‖directSumToInfiniteL2CLM hL2 hA γ hbdd (e n)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hlim).pow 2
    obtain ⟨n, hn⟩ := (hsq_lim.eventually (gt_mem_nhds (half_pos hε))).exists
    have hge : (1 / 2 : ℝ) * ε < ‖directSumToInfiniteL2CLM hL2 hA γ hbdd (e n)‖ ^ 2 := by
      dsimp only [e]
      have hun_pos : 0 < γ (u n).1 := mem_activeSubsets_iff.mp (u n).2
      rw [directSumToInfiniteL2CLM_single, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hun_pos.le]
      calc
        (1 / 2 : ℝ) * ε ≤ (1 / 2 : ℝ) * (γ (u n).1 * ‖rkhsToL2CLM hL2‖ ^ (2 * (u n).1.card)) :=
          mul_le_mul_of_nonneg_left (ψ n).2 (by norm_num)
        _ = γ (u n).1 * ((1 / 2 : ℝ) * ‖rkhsToL2CLM hL2‖ ^ (2 * (u n).1.card)) := by ring
        _ < γ (u n).1 * ‖subsetToInfiniteL2CLM hL2 (u n).1 (f n)‖ ^ 2 :=
          mul_lt_mul_of_pos_left (hf_gt n) hun_pos
    linarith
  · intro htend
    have hex_F : ∀ n : ℕ, ∃ F : Finset (activeSubsets γ),
        ∀ u : activeSubsets γ, u ∉ F →
          γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card) ≤ (1 / (n + 1 : ℝ)) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < (1 / (n + 1 : ℝ)) ^ 2 := by positivity
      have hev := Metric.tendsto_nhds.mp htend ((1 / (n + 1 : ℝ)) ^ 2) hpos
      rw [Filter.Eventually, mem_cofinite] at hev
      refine ⟨hev.toFinset, fun u hu ↦ ?_⟩
      have hu_pos : 0 < γ u.1 := mem_activeSubsets_iff.mp u.2
      have hmem : u ∉ {x : activeSubsets γ |
          dist (γ x.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * x.1.card)) 0 < (1 / (n + 1 : ℝ)) ^ 2}ᶜ := by
        simpa using hu
      rw [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hu_pos.le (pow_nonneg (norm_nonneg _) _))] at hmem
      exact hmem.le
    choose F hF using hex_F
    have hlim :
        Tendsto (fun n : ℕ ↦ finiteTruncDirectSumCLM hL2 γ (F n))
          atTop (𝓝 (directSumToInfiniteL2CLM hL2 hA γ hbdd)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n : ℕ,
          ‖finiteTruncDirectSumCLM hL2 γ (F n) - directSumToInfiniteL2CLM hL2 hA γ hbdd‖ ≤
            1 / (n + 1 : ℝ) := by
        intro n
        rw [norm_sub_rev]
        have hle := norm_sub_finiteTruncDirectSumCLM_le hL2 hA γ hbdd (F n) (by positivity) (hF n)
        rwa [Real.sqrt_sq (by positivity)] at hle
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact isCompactOperator_of_tendsto hlim
      (Eventually.of_forall fun n ↦ isCompactOperator_finiteTruncDirectSumCLM hL2 hS γ (F n))

private lemma isCompactOperator_conj_linearIsometryEquiv {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (eDom : E₁ ≃ₗᵢ[ℝ] E₂) (eCod : F₂ ≃ₗᵢ[ℝ] F₁) (T : E₂ →L[ℝ] F₂) :
    IsCompactOperator ⇑(eCod.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      eDom.toLinearIsometry.toContinuousLinearMap) ↔ IsCompactOperator ⇑T := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (h.comp_clm eDom.toLinearIsometry.toContinuousLinearMap).clm_comp
      eCod.toLinearIsometry.toContinuousLinearMap⟩
  have heq :
      T = eCod.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (eCod.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          eDom.toLinearIsometry.toContinuousLinearMap) ∘L
        eDom.symm.toLinearIsometry.toContinuousLinearMap := by
    ext x
    simp
  rw [heq]
  exact (h.comp_clm eDom.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
    eCod.symm.toLinearIsometry.toContinuousLinearMap

/-- **Cofinite compactness criterion for the infinite-variate embedding $S_\gamma$**:
`infiniteVariateToDomainL2CLM` is compact if and only if
`u ↦ γ u * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card)` tends to `0` along `Filter.cofinite`. -/
theorem isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_cofinite
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2))
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ) :
    IsCompactOperator
        ⇑(infiniteVariateToDomainL2CLM hL2 hA hS_inj γ hbdd hX_ae) ↔
      Tendsto (fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card))
        Filter.cofinite (𝓝 0) := by
  rw [infiniteVariateToDomainL2CLM,
    isCompactOperator_conj_linearIsometryEquiv
      (infiniteVariateEquivLpDirectSum hL2 hA hS_inj γ hbdd hX_ae)
      (lpInfiniteProdEquivDomain γ hX_ae)]
  exact isCompactOperator_directSumToInfiniteL2CLM_iff_tendsto_cofinite hL2 hA hS γ hbdd

/-- **Sequential compactness criterion for $S_\gamma$ along an enumeration of
$\mathcal{U}_\gamma$**: for any bijection `e : ℕ ≃ activeSubsets γ`,
`infiniteVariateToDomainL2CLM` is compact if and only if
`γ (e j) * ‖rkhsToL2CLM hL2‖ ^ (2 * (e j).card) → 0` as `j → ∞`. -/
theorem isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_atTop_enum
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2))
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (e : ℕ ≃ activeSubsets γ) :
    IsCompactOperator
        ⇑(infiniteVariateToDomainL2CLM hL2 hA hS_inj γ hbdd hX_ae) ↔
      Tendsto (fun j : ℕ ↦ γ (e j).1 * ‖rkhsToL2CLM hL2‖ ^ (2 * (e j).1.card))
        atTop (𝓝 0) := by
  rw [isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_cofinite
    hL2 hA hS hS_inj γ hbdd hX_ae, ← Nat.cofinite_eq_atTop]
  have hmap : Filter.map e Filter.cofinite = Filter.cofinite := by
    ext s
    simp only [mem_map, mem_cofinite, ← preimage_compl]
    exact ⟨fun hs ↦ by simpa [preimage_preimage] using hs.preimage e.symm.injective.injOn,
      fun hs ↦ hs.preimage e.injective.injOn⟩
  rw [← hmap, tendsto_map'_iff]
  rfl

private lemma tendsto_atTop_zero_iff_limsup_eq_zero {a : ℕ → ℝ} (ha_nonneg : ∀ j : ℕ, 0 ≤ a j)
    (ha_bdd : BddAbove (range a)) :
    Tendsto a atTop (𝓝 0) ↔ Filter.limsup a atTop = 0 := by
  obtain ⟨M, hM⟩ := ha_bdd
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop a :=
    show ∃ b : ℝ, ∀ᶠ j in atTop, a j ≤ b from ⟨M, Eventually.of_forall fun j ↦ hM ⟨j, rfl⟩⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop a :=
    show ∃ b : ℝ, ∀ᶠ j in atTop, b ≤ a j from ⟨0, Eventually.of_forall ha_nonneg⟩
  refine ⟨fun h ↦ h.limsup_eq, fun hsup ↦ ?_⟩
  have hle : Filter.liminf a atTop ≤ Filter.limsup a atTop :=
    Filter.liminf_le_limsup hbdd_above hbdd_below
  have hge : 0 ≤ Filter.liminf a atTop :=
    Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := M)
      fun j : ℕ ↦ hM (⟨j, rfl⟩ : a j ∈ range a)) (Eventually.of_forall ha_nonneg)
  have hinf0 : Filter.liminf a atTop = 0 := le_antisymm (hsup ▸ hle) hge
  exact tendsto_of_liminf_eq_limsup hinf0 hsup hbdd_above hbdd_below

/-- **Main infinite-variate compactness theorem (Theorem `InfDimThm` of `arXiv:2206.07432v1`)**:
when the univariate embedding `rkhsToL2CLM hL2` is compact, for any enumeration
`e : ℕ ≃ activeSubsets γ` of $\mathcal{U}_\gamma$, the infinite-variate embedding
$S_\gamma : H_\gamma \to L^2(\mathcal{X}, \mu^{\mathbb{N}})$ (`infiniteVariateToDomainL2CLM`) is
compact if and only if
`Filter.limsup (fun j ↦ γ (e j) * ‖rkhsToL2CLM hL2‖ ^ (2 * (e j).card)) atTop = 0`. -/
theorem isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_eq_zero
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2))
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    (e : ℕ ≃ activeSubsets γ) :
    IsCompactOperator
        ⇑(infiniteVariateToDomainL2CLM hL2 hA hS_inj γ hbdd hX_ae) ↔
      Filter.limsup (fun j : ℕ ↦ γ (e j).1 * ‖rkhsToL2CLM hL2‖ ^ (2 * (e j).1.card))
        atTop = 0 := by
  rw [isCompactOperator_infiniteVariateToDomainL2CLM_iff_tendsto_atTop_enum
    hL2 hA hS hS_inj γ hbdd hX_ae e]
  refine tendsto_atTop_zero_iff_limsup_eq_zero
    (fun j ↦ by
      have hej : 0 < γ (e j).1 := mem_activeSubsets_iff.mp (e j).2
      exact mul_nonneg hej.le (pow_nonneg (norm_nonneg _) _)) ?_
  obtain ⟨C, hC⟩ := hbdd
  exact ⟨C, by rintro _ ⟨j, rfl⟩; exact hC (mem_range_self (e j))⟩

/-- Sequence-indexed formulation of Theorem `InfDimThm` for any enumeration `u : ℕ → Finset ℕ`
bijecting `Set.univ` onto `activeSubsets γ`. -/
theorem isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_bijOn_eq_zero
    (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (hA : IsAnovaKernel H μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2))
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (γ : Finset ℕ → ℝ)
    (hbdd : BddAbove (range fun u : activeSubsets γ ↦ γ u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
    (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure μ), z ∈ infiniteDomain (scalarKernel H) γ)
    {u : ℕ → Finset ℕ} (hu : BijOn u univ (activeSubsets γ)) :
    IsCompactOperator
        ⇑(infiniteVariateToDomainL2CLM hL2 hA hS_inj γ hbdd hX_ae) ↔
      Filter.limsup (fun j : ℕ ↦ γ (u j) * ‖rkhsToL2CLM hL2‖ ^ (2 * (u j).card))
        atTop = 0 := by
  let e : ℕ ≃ activeSubsets γ :=
    (Equiv.ofBijective (fun j : ℕ ↦ (⟨u j, hu.mapsTo (mem_univ j)⟩ : activeSubsets γ))
      ⟨fun i j hij ↦ hu.injOn (mem_univ i) (mem_univ j) (congrArg Subtype.val hij),
       fun v ↦ by
         obtain ⟨j, -, hj⟩ := hu.surjOn v.2
         exact ⟨j, Subtype.ext hj⟩⟩)
  exact isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_eq_zero
    hL2 hA hS hS_inj γ hbdd hX_ae e

end MainInfiniteTheorem

end Papers.arxiv_2206_07432

end
