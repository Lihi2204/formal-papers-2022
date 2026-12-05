module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04321.ToeplitzCalkinSymbol
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.CStarAlgebra.Calkin
import PaperLib.Analysis.OperatorIdeal.Calkin
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Short Exact Sequence for Toeplitz $C^*$-Algebras on Generalized Bergman Spaces

Establishes the boundary essential-norm lower bound, compactness of Toeplitz operators with
boundary-vanishing symbols, the structure theorem $\mathcal{T}_\alpha = \{T_{\varphi, \alpha} +
K\}$, the quotient isomorphism $\mathcal{T}_\alpha / \mathscr{K}(\mathcal{H}_\alpha)
\simeq_{\star} C(S^{2d-1}, \mathbb{C})$, and the positive linear radial splitting for all
$d \ge 1$ and $\alpha \ge d$.

## Main declarations

* `Papers.«arxiv-2211.04321».norm_restrictToUnitSphere_le_norm_add_compact`: boundary essential
  norm lower bound $\lVert \varphi|_{S^{2d-1}} \rVert_\infty \le \lVert T_{\varphi, \alpha} + K
  \rVert$.
* `Papers.«arxiv-2211.04321».isCompactOperator_toeplitzOp_of_eqOn_unitSphere_zero`: compactness
  of $T_{\varphi, \alpha}$ when $\varphi|_{S^{2d-1}} = 0$.
* `Papers.«arxiv-2211.04321».toeplitzQuotientHom`, `ker_toeplitzQuotientHom_iff`,
  `toeplitzQuotientHom_surjective`, `toeplitzQuotientEquiv`, `mem_toeplitzAlgebra_iff`,
  `toeplitzExactSequence_nat`: Theorem 2.1 (`\label{2}`) and `\eqref{11}` for all real
  $\alpha \ge d$ and integer $n \ge d$.
* `Papers.«arxiv-2211.04321».toeplitzRadialSplitting`: concrete unital positive linear splitting
  of `toeplitzQuotientHom`.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`):
* Theorem `\label{2}` and `\eqref{11}` (`main.tex:119--123`), together with Remark 4.3
  (`main.tex:178`) for real $\alpha \ge d$.
* Positive linear splitting $\sigma$ (`main.tex:130`).

## Formalization notes

None. All declarations in this module depend only on standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex ContinuousLinearMap Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology

/-! ### 1. Boundary Essential Norm Lower Bound and Compactness of Vanishing Symbols -/

private lemma mem_unitBall_smul_sphere {d : ℕ} (ζ : unitSphere d) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r • (ζ : EuclideanSpace ℂ (Fin d)) ∈ unitBall d := by
  rw [mem_unitBall_iff, norm_smul, Real.norm_of_nonneg hr.1.le, mem_unitSphere_iff.mp ζ.2, mul_one]
  exact hr.2

private noncomputable def normalizedKernelVec {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (ζ : unitSphere d) (r : ℝ) : weightedBergmanSpace d α :=
  if hr : r ∈ Set.Ioo (0 : ℝ) 1 then
    (‖weightedBergmanKernelVec hd hdα (mem_unitBall_smul_sphere ζ hr)‖⁻¹ : ℂ) •
      weightedBergmanKernelVec hd hdα (mem_unitBall_smul_sphere ζ hr)
  else 0

private lemma norm_normalizedKernelVec {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (ζ : unitSphere d) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖normalizedKernelVec hd hdα ζ r‖ = 1 := by
  simp only [normalizedKernelVec, hr, ↓reduceDIte]
  have hr2 : 0 < 1 - ‖r • (ζ : EuclideanSpace ℂ (Fin d))‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le, mem_unitSphere_iff.mp ζ.2, mul_one]
    nlinarith [hr.1, hr.2]
  have hpos : 0 < ‖weightedBergmanKernelVec hd hdα (mem_unitBall_smul_sphere ζ hr)‖ := by
    rw [norm_weightedBergmanKernelVec hd hdα (mem_unitBall_smul_sphere ζ hr)]
    exact Real.rpow_pos_of_pos hr2 _
  rw [norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma norm_normalizedKernelVec_le_one {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (ζ : unitSphere d) (r : ℝ) :
    ‖normalizedKernelVec hd hdα ζ r‖ ≤ 1 := by
  by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
  · exact (norm_normalizedKernelVec hd hdα ζ hr).le
  · simp [normalizedKernelVec, hr]

private lemma tendsto_inner_normalizedKernelVec_basis_zero {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (ζ : unitSphere d) (k : Fin d → ℕ) :
    Tendsto (fun r ↦ ‖⟪bergmanHilbertBasis hd hdα k, normalizedKernelVec hd hdα ζ r⟫_ℂ‖)
      (𝓝[<] 1) (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα_pos : 0 < (α + 1) / 2 := by linarith
  let f : ℝ → ℝ := fun r ↦
    (1 - r ^ 2) ^ ((α + 1) / 2) *
      ((monomialNorm d α k)⁻¹ * ‖monomial d k (r • (ζ : EuclideanSpace ℂ (Fin d)))‖)
  have hf_cont : Continuous f := by
    refine (Continuous.rpow_const (continuous_const.sub (continuous_pow 2))
      (fun _ ↦ Or.inr hα_pos.le)).mul (continuous_const.mul (continuous_norm.comp ?_))
    rw [show (fun r : ℝ ↦ monomial d k (r • (ζ : EuclideanSpace ℂ (Fin d)))) =
        fun r : ℝ ↦ ∏ i : Fin d, ((r : ℂ) * (ζ : EuclideanSpace ℂ (Fin d)) i) ^ k i by
      ext r; simp [monomial_apply]]
    exact continuous_finsetProd Finset.univ fun i _ ↦
      ((Complex.continuous_ofReal.mul continuous_const).pow (k i))
  have hf_lim : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    have hf1 : f 1 = 0 := by simp [f, Real.zero_rpow hα_pos.ne']
    rw [← hf1]
    exact hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hf_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hw := mem_unitBall_smul_sphere ζ hr
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hkn : ‖weightedBergmanKernelVec hd hdα hw‖ = (1 - r ^ 2) ^ (-((α + 1) / 2)) := by
    rw [norm_weightedBergmanKernelVec hd hdα hw, norm_smul, Real.norm_of_nonneg hr.1.le,
      mem_unitSphere_iff.mp ζ.2, mul_one, neg_div]
  have hinv : ‖weightedBergmanKernelVec hd hdα hw‖⁻¹ = (1 - r ^ 2) ^ ((α + 1) / 2) := by
    rw [hkn, ← Real.rpow_neg h1r.le, neg_neg]
  simp only [normalizedKernelVec, hr, ↓reduceDIte]
  rw [inner_smul_right, norm_mul, ← Complex.ofReal_inv,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hinv,
    ← norm_inner_symm, inner_weightedBergmanKernelVec hd hdα hw, bergmanHilbertBasis_apply,
    bergmanRep_bergmanMonomial hd (by linarith) k hw, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (monomialNorm_pos (by linarith) k).le)]

private lemma tendsto_inner_normalizedKernelVec_zero {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (ζ : unitSphere d) (v : weightedBergmanSpace d α) :
    Tendsto (fun r ↦ ‖⟪v, normalizedKernelVec hd hdα ζ r⟫_ℂ‖) (𝓝[<] 1) (𝓝 0) := by
  let b := bergmanHilbertBasis hd hdα
  rw [Metric.tendsto_nhds]
  intro η hη
  have htend := b.hasSum_repr v
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at htend
  obtain ⟨s, hs⟩ := htend (η / 2) (by positivity)
  have hv_approx : ‖v - ∑ k ∈ s, b.repr v k • b k‖ < η / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hs s Finset.Subset.rfl
  have hsum_tend :
      Tendsto (fun r ↦ ∑ k ∈ s, ‖b.repr v k‖ * ‖⟪b k, normalizedKernelVec hd hdα ζ r⟫_ℂ‖)
        (𝓝[<] 1) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ s, 0 by simp]
    exact tendsto_finsetSum s fun k _ ↦ by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_inner_normalizedKernelVec_basis_zero hd hdα ζ k)
  filter_upwards [hsum_tend.eventually (Iio_mem_nhds (half_pos hη))] with r hr_sum
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let v_s : weightedBergmanSpace d α := ∑ k ∈ s, b.repr v k • b k
  have h1 : ‖⟪v - v_s, normalizedKernelVec hd hdα ζ r⟫_ℂ‖ < η / 2 :=
    (norm_inner_le_norm _ _).trans_lt (by
      calc ‖v - v_s‖ * ‖normalizedKernelVec hd hdα ζ r‖
          ≤ ‖v - v_s‖ * 1 := mul_le_mul_of_nonneg_left
            (norm_normalizedKernelVec_le_one hd hdα ζ r) (norm_nonneg _)
        _ < η / 2 := by simpa only [mul_one] using hv_approx)
  have h2 : ‖⟪v_s, normalizedKernelVec hd hdα ζ r⟫_ℂ‖ < η / 2 := by
    calc ‖⟪v_s, normalizedKernelVec hd hdα ζ r⟫_ℂ‖
        = ‖∑ k ∈ s, starRingEnd ℂ (b.repr v k) * ⟪b k, normalizedKernelVec hd hdα ζ r⟫_ℂ‖ := by
          dsimp only [v_s]; rw [sum_inner]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ inner_smul_left _ _ _
      _ ≤ ∑ k ∈ s, ‖starRingEnd ℂ (b.repr v k) * ⟪b k, normalizedKernelVec hd hdα ζ r⟫_ℂ‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ s, ‖b.repr v k‖ * ‖⟪b k, normalizedKernelVec hd hdα ζ r⟫_ℂ‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, RCLike.norm_conj]
      _ < η / 2 := hr_sum
  calc ‖⟪v, normalizedKernelVec hd hdα ζ r⟫_ℂ‖
      = ‖⟪v - v_s, normalizedKernelVec hd hdα ζ r⟫_ℂ +
          ⟪v_s, normalizedKernelVec hd hdα ζ r⟫_ℂ‖ := by
        rw [← inner_add_left, sub_add_cancel]
    _ ≤ ‖⟪v - v_s, normalizedKernelVec hd hdα ζ r⟫_ℂ‖ +
        ‖⟪v_s, normalizedKernelVec hd hdα ζ r⟫_ℂ‖ := norm_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

private lemma tendsto_compact_normalizedKernelVec_zero {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (ζ : unitSphere d)
    {K : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α} (hK : IsCompactOperator K) :
    Tendsto (fun r ↦ ‖K (normalizedKernelVec hd hdα ζ r)‖) (𝓝[<] 1) (𝓝 0) := by
  let b := bergmanHilbertBasis hd hdα
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨s, hs⟩ := exists_finset_proj_sub_mul_lt b hK (half_pos hη)
  have htail := hs s Finset.Subset.rfl
  let P_s : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α :=
    ∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)
  have hsum_tend : Tendsto
      (fun r ↦ ∑ k ∈ s, ‖⟪(star K) (b k), normalizedKernelVec hd hdα ζ r⟫_ℂ‖)
      (𝓝[<] 1) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ s, 0 by simp]
    exact tendsto_finsetSum s fun k _ ↦
      tendsto_inner_normalizedKernelVec_zero hd hdα ζ ((star K) (b k))
  filter_upwards [hsum_tend.eventually (Iio_mem_nhds (half_pos hη))] with r hr_sum
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖(1 - P_s) (K (normalizedKernelVec hd hdα ζ r))‖ < η / 2 := by
    rw [← mul_apply_eq_comp]
    calc ‖((1 - P_s) * K) (normalizedKernelVec hd hdα ζ r)‖
        ≤ ‖(1 - P_s) * K‖ * ‖normalizedKernelVec hd hdα ζ r‖ := le_opNorm _ _
      _ ≤ ‖(1 - P_s) * K‖ * 1 := mul_le_mul_of_nonneg_left
          (norm_normalizedKernelVec_le_one hd hdα ζ r) (norm_nonneg _)
      _ < η / 2 := by simpa only [mul_one] using htail
  have h2 : ‖P_s (K (normalizedKernelVec hd hdα ζ r))‖ < η / 2 := by
    calc ‖P_s (K (normalizedKernelVec hd hdα ζ r))‖
        = ‖∑ k ∈ s, ⟪(star K) (b k), normalizedKernelVec hd hdα ζ r⟫_ℂ • b k‖ := by
          dsimp only [P_s]; rw [sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [InnerProductSpace.rankOne_apply, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
      _ ≤ ∑ k ∈ s, ‖⟪(star K) (b k), normalizedKernelVec hd hdα ζ r⟫_ℂ • b k‖ := norm_sum_le _ _
      _ = ∑ k ∈ s, ‖⟪(star K) (b k), normalizedKernelVec hd hdα ζ r⟫_ℂ‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, b.orthonormal.1 k, mul_one]
      _ < η / 2 := hr_sum
  calc ‖K (normalizedKernelVec hd hdα ζ r)‖
      = ‖(1 - P_s) (K (normalizedKernelVec hd hdα ζ r)) +
          P_s (K (normalizedKernelVec hd hdα ζ r))‖ := by
        rw [sub_apply, one_apply_eq_self, sub_add_cancel]
    _ ≤ ‖(1 - P_s) (K (normalizedKernelVec hd hdα ζ r))‖ +
        ‖P_s (K (normalizedKernelVec hd hdα ζ r))‖ := norm_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

private lemma norm_kernel_lower_of_dist_ge {d : ℕ} (ζ : unitSphere d)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) {δ r : ℝ} (hδ : 0 < δ)
    (hdz : δ ≤ ‖z - ζ.1‖) (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1) :
    δ ^ 2 / 4 ≤ ‖1 - ⟪r • ζ.1, z⟫_ℂ‖ := by
  have hζ1 : ‖ζ.1‖ = 1 := mem_unitSphere_iff.mp ζ.2
  have hz1 : ‖z‖ ≤ 1 := (mem_unitBall_iff.mp hz).le
  have hdist_sq : δ ^ 2 ≤ ‖z - ζ.1‖ ^ 2 := pow_le_pow_left₀ hδ.le hdz 2
  have hre_symm : (⟪z, ζ.1⟫_ℂ).re = (⟪ζ.1, z⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hpol : ‖z - ζ.1‖ ^ 2 = ‖z‖ ^ 2 - 2 * (⟪ζ.1, z⟫_ℂ).re + ‖ζ.1‖ ^ 2 := by
    simpa only [RCLike.re_to_complex, hre_symm] using norm_sub_sq (𝕜 := ℂ) z ζ.1
  have hre_ge : δ ^ 2 / 2 ≤ 1 - (⟪ζ.1, z⟫_ℂ).re := by
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [hζ1, one_pow] at hpol
    linarith [hpol]
  have hr_ge : δ ^ 2 / 4 ≤ 1 - r * (⟪ζ.1, z⟫_ℂ).re := by
    have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have h2 : δ ^ 2 / 4 ≤ r * (δ ^ 2 / 2) := by nlinarith [sq_nonneg δ]
    have h3 : r * (δ ^ 2 / 2) ≤ r * (1 - (⟪ζ.1, z⟫_ℂ).re) :=
      mul_le_mul_of_nonneg_left hre_ge (by linarith)
    linarith
  have hinner : (1 - ⟪r • ζ.1, z⟫_ℂ).re = 1 - r * (⟪ζ.1, z⟫_ℂ).re := by
    rw [← algebraMap_smul ℂ r ζ.1, Complex.coe_algebraMap, inner_smul_left, Complex.conj_ofReal,
      Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  exact hr_ge.trans (hinner ▸ Complex.re_le_norm _)

private lemma eventually_norm_toeplitzOp_normalizedKernelVec_lt {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (ζ : unitSphere d) {ψ : C(closedUnitBall d, ℂ)}
    (hψ0 : ψ (unitSphereToClosedBall ζ) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[<] 1, ‖toeplitzOp hd hdα ψ (normalizedKernelVec hd hdα ζ r)‖ < ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα1_pos : 0 < α + 1 := by linarith
  have hcont : ContinuousAt ψ (unitSphereToClosedBall ζ) := ψ.continuous.continuousAt
  obtain ⟨δ, hδ, hδ_ψ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let C_δ : ℝ := ‖ψ‖ ^ 2 * ((δ ^ 2 / 4) ^ (-(2 * (α + 1))))
  have hC_tend : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) * C_δ) (𝓝[<] 1) (𝓝 0) := by
    have hcont_r : Continuous (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) * C_δ) :=
      (Continuous.rpow_const (continuous_const.sub (continuous_pow 2))
        (fun _ ↦ Or.inr hα1_pos.le)).mul continuous_const
    have h1 : (1 - (1 : ℝ) ^ 2) ^ (α + 1) * C_δ = 0 := by simp [Real.zero_rpow hα1_pos.ne']
    rw [← h1]
    exact hcont_r.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprob : IsProbabilityMeasure (weightedBergmanMeasure d α) :=
    isProbabilityMeasure_weightedBergmanMeasure hd hdα
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    hC_tend.eventually (Iio_mem_nhds (by positivity : 0 < ε ^ 2 / 2))] with r hr hC_lt
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  let u := normalizedKernelVec hd hdα ζ r
  let uL : Lp ℂ 2 (weightedBergmanMeasure d α) := u
  have hu_norm : ‖u‖ = 1 := norm_normalizedKernelVec hd hdα ζ hr01
  have hproj_le : ‖toeplitzOp hd hdα ψ u‖ ≤ ‖bergmanMulCLM d α ψ uL‖ := by
    rw [toeplitzOp_apply]
    calc ‖bergmanProjection hd hdα (bergmanMulCLM d α ψ uL)‖
        ≤ ‖bergmanProjection hd hdα‖ * ‖bergmanMulCLM d α ψ uL‖ := le_opNorm _ _
      _ ≤ 1 * ‖bergmanMulCLM d α ψ uL‖ :=
          mul_le_mul_of_nonneg_right (norm_bergmanProjection_le hd hdα) (norm_nonneg _)
      _ = ‖bergmanMulCLM d α ψ uL‖ := one_mul _
  have hw := mem_unitBall_smul_sphere ζ hr01
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr01.1, hr01.2]
  have hinv_norm : (‖weightedBergmanKernelVec hd hdα hw‖⁻¹ : ℝ) ^ 2 = (1 - r ^ 2) ^ (α + 1) := by
    rw [norm_weightedBergmanKernelVec hd hdα hw, norm_smul, Real.norm_of_nonneg hr01.1.le,
      mem_unitSphere_iff.mp ζ.2, mul_one, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul h1r.le]
    rw [show (-(α + 1) / 2 : ℝ) * (2 : ℕ) = -(α + 1) by push_cast; ring,
      ← Real.rpow_neg h1r.le, neg_neg]
  let Cr : ℝ := (1 - r ^ 2) ^ (α + 1) * C_δ
  have hCr_nn : 0 ≤ Cr := mul_nonneg (Real.rpow_nonneg h1r.le _)
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
  have hker_pt : ∀ z ∈ unitBall d,
      ‖closedUnitBallExtend ψ z * bergmanRep u z‖ ^ 2 ≤
        (ε / 2) ^ 2 * ‖bergmanRep u z‖ ^ 2 + Cr := fun z hz ↦ by
    have hψz : closedUnitBallExtend ψ z = ψ ⟨z, unitBall_subset_closedUnitBall d hz⟩ :=
      closedUnitBallExtend_of_mem_unitBall ψ hz
    rw [hψz, norm_mul, mul_pow]
    by_cases hdz : ‖z - ζ.1‖ < δ
    · have hψ_lt : ‖ψ ⟨z, unitBall_subset_closedUnitBall d hz⟩‖ < ε / 2 := by
        have hd_lt : dist (⟨z, unitBall_subset_closedUnitBall d hz⟩ : closedUnitBall d)
            (unitSphereToClosedBall ζ) < δ := by
          simpa [Subtype.dist_eq, dist_eq_norm, coe_unitSphereToClosedBall] using hdz
        simpa [dist_eq_norm, hψ0] using hδ_ψ hd_lt
      have hψ_sq : ‖ψ ⟨z, unitBall_subset_closedUnitBall d hz⟩‖ ^ 2 ≤ (ε / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hψ_lt.le 2
      exact (mul_le_mul_of_nonneg_right hψ_sq (sq_nonneg _)).trans (le_add_of_nonneg_right hCr_nn)
    · have hdz_ge : δ ≤ ‖z - ζ.1‖ := not_lt.mp hdz
      have hden_ge : δ ^ 2 / 4 ≤ ‖1 - ⟪r • ζ.1, z⟫_ℂ‖ :=
        norm_kernel_lower_of_dist_ge ζ hz hδ hdz_ge hr.1.le hr.2.le
      have hu_rep : ‖bergmanRep u z‖ ^ 2 =
          (1 - r ^ 2) ^ (α + 1) * ‖weightedBergmanKernel d α z (r • ζ.1)‖ ^ 2 := by
        simp only [u, normalizedKernelVec, hr01, ↓reduceDIte]
        rw [bergmanRep_smul (by linarith),
          bergmanRep_weightedBergmanKernelVec hd hdα hw hz, norm_mul, ← Complex.ofReal_inv,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow,
          hinv_norm]
      have hker_norm : ‖weightedBergmanKernel d α z (r • ζ.1)‖ ^ 2 =
          ‖1 - ⟪r • ζ.1, z⟫_ℂ‖ ^ (-(2 * (α + 1))) := by
        have hne := one_sub_inner_ne_zero hz hw
        rw [weightedBergmanKernel_apply,
          show -(α + 1 : ℂ) = ((-(α + 1) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_of_ne_zero hne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          Real.exp_zero, div_one, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      have hpow_le : ‖1 - ⟪r • ζ.1, z⟫_ℂ‖ ^ (-(2 * (α + 1))) ≤
          (δ ^ 2 / 4) ^ (-(2 * (α + 1))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hden_ge (by linarith)
      have h1 : ‖ψ ⟨z, unitBall_subset_closedUnitBall d hz⟩‖ ^ 2 ≤ ‖ψ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ψ.norm_coe_le_norm _) 2
      have h2 : ‖bergmanRep u z‖ ^ 2 ≤
          (1 - r ^ 2) ^ (α + 1) * (δ ^ 2 / 4) ^ (-(2 * (α + 1))) := by
        rw [hu_rep, hker_norm]
        exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg h1r.le _)
      have hmul_le : ‖ψ ⟨z, unitBall_subset_closedUnitBall d hz⟩‖ ^ 2 * ‖bergmanRep u z‖ ^ 2 ≤
          Cr := by
        dsimp only [Cr, C_δ]
        calc ‖ψ ⟨z, unitBall_subset_closedUnitBall d hz⟩‖ ^ 2 * ‖bergmanRep u z‖ ^ 2
            ≤ ‖ψ‖ ^ 2 * ((1 - r ^ 2) ^ (α + 1) * (δ ^ 2 / 4) ^ (-(2 * (α + 1)))) :=
              mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
          _ = (1 - r ^ 2) ^ (α + 1) * (‖ψ‖ ^ 2 * (δ ^ 2 / 4) ^ (-(2 * (α + 1)))) := by ring
      exact hmul_le.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hnorm_mul_sq : ‖bergmanMulCLM d α ψ uL‖ ^ 2 =
      ∫ z, ‖closedUnitBallExtend ψ z * bergmanRep u z‖ ^ 2 ∂weightedBergmanMeasure d α := by
    have hinner := L2.inner_def (𝕜 := ℂ) (bergmanMulCLM d α ψ uL) (bergmanMulCLM d α ψ uL)
    have hre : (⟪bergmanMulCLM d α ψ uL, bergmanMulCLM d α ψ uL⟫_ℂ).re =
        ‖bergmanMulCLM d α ψ uL‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [← hre, hinner, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (bergmanMulCLM d α ψ uL) (bergmanMulCLM d α ψ uL))]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bergmanMulCLM d α ψ u, coeFn_ae_eq_bergmanRep u] with z h1 h2
    rw [h1, h2, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint_u : Integrable (fun z ↦ ‖bergmanRep u z‖ ^ 2) (weightedBergmanMeasure d α) := by
    have hlu := L2.integrable_inner (𝕜 := ℂ) uL uL
    refine (Complex.reCLM.integrable_comp hlu).congr ?_
    filter_upwards [coeFn_ae_eq_bergmanRep u] with z hz
    rw [hz, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hu_int : ∫ z, ‖bergmanRep u z‖ ^ 2 ∂weightedBergmanMeasure d α = 1 := by
    have hinner := inner_weightedBergmanSpace_eq_integral u u
    have hre : (⟪u, u⟫_ℂ).re = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hu_norm]
    have hint_rep : Integrable (fun z ↦ starRingEnd ℂ (bergmanRep u z) * bergmanRep u z)
        (weightedBergmanMeasure d α) := by
      have hlu := L2.integrable_inner (𝕜 := ℂ) uL uL
      refine hlu.congr ?_
      filter_upwards [coeFn_ae_eq_bergmanRep u] with z hz
      rw [hz, RCLike.inner_apply, mul_comm]
    rw [← hre, hinner, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_rep]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint_l : Integrable (fun z ↦ ‖closedUnitBallExtend ψ z * bergmanRep u z‖ ^ 2)
      (weightedBergmanMeasure d α) := by
    have hlu := L2.integrable_inner (𝕜 := ℂ) (bergmanMulCLM d α ψ uL) (bergmanMulCLM d α ψ uL)
    refine (Complex.reCLM.integrable_comp hlu).congr ?_
    filter_upwards [coeFn_bergmanMulCLM d α ψ u, coeFn_ae_eq_bergmanRep u] with z h1 h2
    rw [h1, h2, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq_lt : ‖toeplitzOp hd hdα ψ u‖ ^ 2 < ε ^ 2 := by
    calc ‖toeplitzOp hd hdα ψ u‖ ^ 2
        ≤ ‖bergmanMulCLM d α ψ uL‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
      _ = ∫ z, ‖closedUnitBallExtend ψ z * bergmanRep u z‖ ^ 2 ∂weightedBergmanMeasure d α :=
          hnorm_mul_sq
      _ ≤ ∫ z, ((ε / 2) ^ 2 * ‖bergmanRep u z‖ ^ 2 + Cr) ∂weightedBergmanMeasure d α := by
          refine integral_mono_ae hint_l
            ((hint_u.const_mul _).add (integrable_const Cr)) ?_
          filter_upwards [ae_mem_unitBall_weightedBergmanMeasure d α] with z hz
          exact hker_pt z hz
      _ = (ε / 2) ^ 2 * (∫ z, ‖bergmanRep u z‖ ^ 2 ∂weightedBergmanMeasure d α) + Cr := by
          rw [integral_add (hint_u.const_mul _) (integrable_const Cr), integral_const_mul,
            integral_const]
          simp [Measure.real]
      _ = (ε / 2) ^ 2 + Cr := by rw [hu_int, mul_one]
      _ < ε ^ 2 / 4 + ε ^ 2 / 2 := add_lt_add_of_le_of_lt (le_of_eq (by ring)) hC_lt
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

/-- Boundary norm estimate (`main.tex:122`): for $\varphi \in C(\overline{B}^{2d}, \mathbb{C})$ and
compact $K \in \mathscr{K}(\mathcal{H}_\alpha)$,
$\lVert \varphi|_{S^{2d-1}} \rVert_\infty \le \lVert T_{\varphi, \alpha} + K \rVert$. -/
theorem norm_restrictToUnitSphere_le_norm_add_compact {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (φ : C(closedUnitBall d, ℂ))
    {K : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α} (hK : IsCompactOperator K) :
    ‖restrictToUnitSphere d φ‖ ≤ ‖toeplitzOp hd hdα φ + K‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro ζ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ψ : C(closedUnitBall d, ℂ) := φ - φ (unitSphereToClosedBall ζ) • (1 : C(closedUnitBall d, ℂ))
  have hψ0 : ψ (unitSphereToClosedBall ζ) = 0 := by simp [ψ]
  have h1 := eventually_norm_toeplitzOp_normalizedKernelVec_lt hd hdα ζ hψ0 (half_pos hε)
  have h2 := (tendsto_compact_normalizedKernelVec_zero hd hdα ζ hK).eventually
    (Iio_mem_nhds (half_pos hε))
  have h01 : ∀ᶠ r in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, hr01, hrψ, hrK⟩ := (h01.and (h1.and h2)).exists
  let u := normalizedKernelVec hd hdα ζ r
  have hu : ‖u‖ = 1 := norm_normalizedKernelVec hd hdα ζ hr01
  have hscalar : φ (unitSphereToClosedBall ζ) • u =
      (toeplitzOp hd hdα φ + K) u - toeplitzOp hd hdα ψ u - K u := by
    have hTψ : toeplitzOp hd hdα ψ =
        toeplitzOp hd hdα φ - φ (unitSphereToClosedBall ζ) • (1 : _ →L[ℂ] _) := by
      dsimp only [ψ]
      rw [toeplitzOp_sub, toeplitzOp_smul, toeplitzOp_one]
    rw [add_apply, hTψ, sub_apply, smul_apply, one_apply_eq_self]
    abel
  have hnorm_φ : ‖φ (unitSphereToClosedBall ζ)‖ = ‖φ (unitSphereToClosedBall ζ) • u‖ := by
    rw [norm_smul, hu, mul_one]
  calc ‖restrictToUnitSphere d φ ζ‖
      = ‖φ (unitSphereToClosedBall ζ)‖ := by rw [restrictToUnitSphere_apply]
    _ = ‖φ (unitSphereToClosedBall ζ) • u‖ := hnorm_φ
    _ ≤ ‖(toeplitzOp hd hdα φ + K) u‖ + ‖toeplitzOp hd hdα ψ u‖ + ‖K u‖ := by
        rw [hscalar]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖toeplitzOp hd hdα φ + K‖ * ‖u‖ + ε / 2 + ε / 2 :=
        add_le_add (add_le_add (le_opNorm _ _) hrψ.le) hrK.le
    _ = ‖toeplitzOp hd hdα φ + K‖ + ε := by rw [hu, mul_one, add_assoc, add_halves]

private lemma enorm_sq_bergmanRep_sum_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {r₁ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) :
    ∑' k : Fin d → ℕ, ∫⁻ z, ‖bergmanRep (bergmanHilbertBasis hd hdα k) z‖ₑ ^ (2 : ℝ)
      ∂((weightedBergmanMeasure d α).restrict {z : EuclideanSpace ℂ (Fin d) | ‖z‖ ≤ r₁}) ≤
      ENNReal.ofReal ((1 - r₁ ^ 2) ^ (-(α + 1))) := by
  let b := bergmanHilbertBasis hd hdα
  let S_r : Set (EuclideanSpace ℂ (Fin d)) := {z | ‖z‖ ≤ r₁}
  have hS_meas : MeasurableSet S_r := measurableSet_le measurable_norm measurable_const
  let μ₀ := (weightedBergmanMeasure d α).restrict S_r
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr_pos : 0 < 1 - r₁ ^ 2 := by nlinarith
  have hm : ∀ k : Fin d → ℕ, AEMeasurable (fun z ↦ ‖bergmanRep (b k) z‖ₑ ^ (2 : ℝ)) μ₀ :=
    fun k ↦ ((memLp_bergmanRep (b k)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).eNorm.pow_const _
  rw [← lintegral_tsum hm]
  have hpt : ∀ z ∈ S_r,
      ∑' k : Fin d → ℕ, ‖bergmanRep (b k) z‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((1 - r₁ ^ 2) ^ (-(α + 1))) := fun z hz ↦ by
    have hz_ball : z ∈ unitBall d := mem_unitBall_iff.mpr ((hz : ‖z‖ ≤ r₁).trans_lt hr₁1)
    have hd_sub : (d : ℝ) - 1 < α := by linarith
    have hhas := hasSum_bergmanMonomial_conj_mul hd hd_sub hz_ball hz_ball
    have hreal_has : HasSum (fun k ↦ ‖bergmanRep (b k) z‖ ^ 2) ((1 - ‖z‖ ^ 2) ^ (-(α + 1))) := by
      have hre := Complex.reCLM.hasSum hhas
      have heq_f : (fun k ↦ (starRingEnd ℂ (bergmanRep (bergmanMonomial hd hd_sub k) z) *
          bergmanRep (bergmanMonomial hd hd_sub k) z).re) =
          fun k ↦ ‖bergmanRep (b k) z‖ ^ 2 := by
        ext k
        dsimp only [b]
        simp [bergmanHilbertBasis_apply, Complex.conj_mul', ← Complex.ofReal_pow]
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_unitBall_iff.mp hz_ball, norm_nonneg z]
      have heq_s : (weightedBergmanKernel d α z z).re = (1 - ‖z‖ ^ 2) ^ (-(α + 1)) := by
        rw [weightedBergmanKernel_apply,
          show ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) by simp [inner_self_eq_norm_sq_to_K],
          show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          show -(α + 1 : ℂ) = ((-(α + 1) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow h1z.le, Complex.ofReal_re]
      simpa only [Function.comp_def, Complex.reCLM_apply, heq_f, heq_s] using hre
    have henn_has : HasSum (fun k ↦ ENNReal.ofReal (‖bergmanRep (b k) z‖ ^ 2))
        (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(α + 1)))) := by
      rw [HasSum]
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_has).congr fun s ↦ ?_
      dsimp only [Function.comp_def]
      exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _
    have hterm_eq : (fun k ↦ ‖bergmanRep (b k) z‖ₑ ^ (2 : ℝ)) =
        fun k ↦ ENNReal.ofReal (‖bergmanRep (b k) z‖ ^ 2) := by
      ext k
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hsum_eq : ∑' k, ‖bergmanRep (b k) z‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(α + 1))) := by
      rw [hterm_eq]; exact henn_has.tsum_eq
    rw [hsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow_of_nonpos hr_pos
      (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) 1) (by linarith)
  calc ∫⁻ z, ∑' k, ‖bergmanRep (b k) z‖ₑ ^ (2 : ℝ) ∂μ₀
      ≤ ∫⁻ _z, ENNReal.ofReal ((1 - r₁ ^ 2) ^ (-(α + 1))) ∂μ₀ :=
        setLIntegral_mono_ae' hS_meas (Eventually.of_forall hpt)
    _ = ENNReal.ofReal ((1 - r₁ ^ 2) ^ (-(α + 1))) * μ₀ univ := lintegral_const _
    _ ≤ ENNReal.ofReal ((1 - r₁ ^ 2) ^ (-(α + 1))) * 1 := by
        gcongr
        have hprob : IsProbabilityMeasure (weightedBergmanMeasure d α) :=
          isProbabilityMeasure_weightedBergmanMeasure hd hdα
        calc μ₀ univ = weightedBergmanMeasure d α S_r := Measure.restrict_apply_univ S_r
          _ ≤ weightedBergmanMeasure d α univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
    _ = ENNReal.ofReal ((1 - r₁ ^ 2) ^ (-(α + 1))) := mul_one _

private lemma summable_norm_sq_indicator_basis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {r₁ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) :
    let S_r : Set (EuclideanSpace ℂ (Fin d)) := {z | ‖z‖ ≤ r₁}
    let hS_meas : MeasurableSet S_r := measurableSet_le measurable_norm measurable_const
    let gk : (Fin d → ℕ) → Lp ℂ 2 (weightedBergmanMeasure d α) := fun k ↦
      ((memLp_bergmanRep (bergmanHilbertBasis hd hdα k)).indicator
        hS_meas.nullMeasurableSet).toLp
        (S_r.indicator (bergmanRep (bergmanHilbertBasis hd hdα k)))
    Summable (fun k ↦ ‖gk k‖ ^ 2) := by
  intro S_r hS_meas gk
  let b := bergmanHilbertBasis hd hdα
  let μ₀ := (weightedBergmanMeasure d α).restrict S_r
  have hbound := enorm_sq_bergmanRep_sum_le hd hdα hr₁0 hr₁1
  have hgk_norm_sq (k : Fin d → ℕ) :
      ENNReal.ofReal (‖gk k‖ ^ 2) = ∫⁻ z, ‖bergmanRep (b k) z‖ₑ ^ (2 : ℝ) ∂μ₀ := by
    have hmem : MemLp (S_r.indicator (bergmanRep (b k))) 2 (weightedBergmanMeasure d α) :=
      (memLp_bergmanRep (b k)).indicator hS_meas.nullMeasurableSet
    have he := hmem.coeFn_toLp
    have hnorm : ‖gk k‖ =
        (eLpNorm (S_r.indicator (bergmanRep (b k))) 2 (weightedBergmanMeasure d α)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae he]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmem.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at hnorm
    have hint_eq : ∫⁻ z, ‖S_r.indicator (bergmanRep (b k)) z‖ₑ ^ (2 : ℝ)
        ∂weightedBergmanMeasure d α = ∫⁻ z, ‖bergmanRep (b k) z‖ₑ ^ (2 : ℝ) ∂μ₀ := by
      rw [← lintegral_indicator hS_meas]
      congr 1; ext z; by_cases hz : z ∈ S_r <;> simp [hz]
    rw [hnorm, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← hint_eq,
      ENNReal.ofReal_toReal]
    rw [hint_eq]
    exact ((le_trans (le_tsum _ k) hbound).trans_lt ENNReal.ofReal_lt_top).ne
  have htsum_ne_top : ∑' k, ENNReal.ofReal (‖gk k‖ ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (1 - r₁ ^ 2) ^ (-(α + 1)))) ?_
    calc ∑' k, ENNReal.ofReal (‖gk k‖ ^ 2)
        = ∑' k, ∫⁻ z, ‖bergmanRep (b k) z‖ₑ ^ (2 : ℝ) ∂μ₀ := tsum_congr hgk_norm_sq
      _ ≤ ENNReal.ofReal ((1 - r₁ ^ 2) ^ (-(α + 1))) := hbound
  exact (ENNReal.summable_toReal htsum_ne_top).congr fun k ↦
    ENNReal.toReal_ofReal (sq_nonneg _)

private lemma exists_finset_tail_sum_lt {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hf : Summable f)
    (hf0 : ∀ k, 0 ≤ f k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ι, (∑' k, if k ∈ s then 0 else f k) < δ := by
  have hhas := hf.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
  obtain ⟨s, hs⟩ := hhas δ hδ
  refine ⟨s, ?_⟩
  have h1 : Summable (fun k ↦ if k ∈ s then f k else 0) :=
    hf.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [hf0 k])
      (fun k ↦ by split_ifs <;> simp [hf0 k])
  have h2 : Summable (fun k ↦ if k ∈ s then 0 else f k) :=
    hf.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [hf0 k])
      (fun k ↦ by split_ifs <;> simp [hf0 k])
  have hadd := h1.tsum_add h2
  have heq1 : (fun k ↦ (if k ∈ s then f k else 0) + (if k ∈ s then 0 else f k)) = f := by
    ext k; split_ifs <;> ring
  have heq2 : ∑' k, (if k ∈ s then f k else 0) = ∑ k ∈ s, f k := by
    rw [tsum_eq_sum (s := s) fun k hk ↦ by simp [hk]]
    exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
  rw [heq1, heq2] at hadd
  have hsub : (∑' k, if k ∈ s then 0 else f k) = (∑' k, f k) - ∑ k ∈ s, f k := by linarith
  have hdist : ‖(∑' k, f k) - ∑ k ∈ s, f k‖ < δ := by
    simpa only [dist_eq_norm, norm_sub_rev] using hs s Finset.Subset.rfl
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hf.sum_le_tsum s fun _ _ ↦ hf0 _))] at hdist
  linarith

private lemma opNorm_toeplitzOp_sub_proj_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {φ : C(closedUnitBall d, ℂ)} {r₁ : ℝ}
    (hsupp : ∀ z : closedUnitBall d, r₁ ≤ ‖(z : EuclideanSpace ℂ (Fin d))‖ → φ z = 0)
    (s : Finset (Fin d → ℕ)) {ε : ℝ} (hε : 0 < ε)
    (hs_tail : (∑' k, if k ∈ s then 0 else
      ‖((memLp_bergmanRep (bergmanHilbertBasis hd hdα k)).indicator
        (measurableSet_le measurable_norm measurable_const).nullMeasurableSet).toLp
        ({z : EuclideanSpace ℂ (Fin d) | ‖z‖ ≤ r₁}.indicator
          (bergmanRep (bergmanHilbertBasis hd hdα k)))‖ ^ 2) ≤
      (ε / 2) ^ 2 / (‖φ‖ ^ 2 + 1))
    (hsum_gk : Summable (fun k ↦
      ‖((memLp_bergmanRep (bergmanHilbertBasis hd hdα k)).indicator
        (measurableSet_le measurable_norm measurable_const).nullMeasurableSet).toLp
        ({z : EuclideanSpace ℂ (Fin d) | ‖z‖ ≤ r₁}.indicator
          (bergmanRep (bergmanHilbertBasis hd hdα k)))‖ ^ 2)) :
    ‖toeplitzOp hd hdα φ -
        (∑ k ∈ s, InnerProductSpace.rankOne ℂ
          (bergmanHilbertBasis hd hdα k) (bergmanHilbertBasis hd hdα k)) *
          toeplitzOp hd hdα φ‖ ≤ ε / 2 := by
  let b := bergmanHilbertBasis hd hdα
  let S_r : Set (EuclideanSpace ℂ (Fin d)) := {z | ‖z‖ ≤ r₁}
  have hS_meas : MeasurableSet S_r := measurableSet_le measurable_norm measurable_const
  let gk : (Fin d → ℕ) → Lp ℂ 2 (weightedBergmanMeasure d α) := fun k ↦
    ((memLp_bergmanRep (b k)).indicator hS_meas.nullMeasurableSet).toLp
      (S_r.indicator (bergmanRep (b k)))
  let P_s : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α :=
    ∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)
  let R : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α := P_s * toeplitzOp hd hdα φ
  refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u ↦ ?_
  let uL : Lp ℂ 2 (weightedBergmanMeasure d α) := u
  have hinner_eq (k : Fin d → ℕ) :
      ⟪b k, toeplitzOp hd hdα φ u⟫_ℂ =
        ⟪gk k, bergmanMulCLM d α φ uL⟫_ℂ := by
    rw [inner_toeplitzOp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((memLp_bergmanRep (b k)).indicator hS_meas.nullMeasurableSet).coeFn_toLp,
      coeFn_bergmanMulCLM d α φ u, coeFn_ae_eq_bergmanRep u] with z hgk hmul hu
    rw [hgk, hmul, hu, RCLike.inner_apply, mul_comm]
    by_cases hz : z ∈ S_r
    · simp [hz]
    · have hφ0 : closedUnitBallExtend φ z = 0 := by
        by_cases hball : z ∈ closedUnitBall d
        · rw [closedUnitBallExtend_of_mem φ hball]
          exact hsupp ⟨z, hball⟩ (not_le.mp hz).le
        · exact closedUnitBallExtend_of_notMem φ hball
      simp [hz, hφ0]
  have hRu : R u = ∑ j ∈ s, ⟪b j, toeplitzOp hd hdα φ u⟫_ℂ • b j := by
    dsimp only [R, P_s]
    rw [mul_apply_eq_comp, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ InnerProductSpace.rankOne_apply _ _ _
  have hterm_le (k : Fin d → ℕ) :
      ‖⟪b k, (toeplitzOp hd hdα φ - R) u⟫_ℂ‖ ^ 2 ≤
        (if k ∈ s then 0 else ‖gk k‖ ^ 2) * ((‖φ‖ ^ 2 + 1) * ‖u‖ ^ 2) := by
    by_cases hks : k ∈ s
    · simp only [hks, ↓reduceIte, zero_mul]
      rw [sub_apply, hRu, inner_sub_right, inner_sum,
        Finset.sum_eq_single k (fun j _ hjk ↦ by rw [inner_smul_right, b.orthonormal.2 hjk.symm,
          mul_zero]) (fun hnk ↦ absurd hks hnk),
        inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
      simp
    · simp only [hks, ↓reduceIte]
      rw [sub_apply, hRu, inner_sub_right, inner_sum,
        Finset.sum_eq_zero fun j hj ↦ by
          rw [inner_smul_right, b.orthonormal.2 (ne_of_mem_of_not_mem hj hks).symm, mul_zero],
        sub_zero, hinner_eq k]
      have hcs : ‖⟪gk k, bergmanMulCLM d α φ uL⟫_ℂ‖ ≤ ‖gk k‖ * (‖φ‖ * ‖u‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((le_opNorm (bergmanMulCLM d α φ) uL).trans
            (mul_le_mul_of_nonneg_right (norm_bergmanMulCLM_le d α φ) (norm_nonneg _)))
          (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      calc ‖⟪gk k, bergmanMulCLM d α φ uL⟫_ℂ‖ ^ 2
          ≤ (‖gk k‖ * (‖φ‖ * ‖u‖)) ^ 2 := hsq
        _ = ‖gk k‖ ^ 2 * (‖φ‖ ^ 2 * ‖u‖ ^ 2) := by ring
        _ ≤ ‖gk k‖ ^ 2 * ((‖φ‖ ^ 2 + 1) * ‖u‖ ^ 2) := by gcongr; linarith
  have hparseval : ∑' k, ‖⟪b k, (toeplitzOp hd hdα φ - R) u⟫_ℂ‖ ^ 2 =
      ‖(toeplitzOp hd hdα φ - R) u‖ ^ 2 := by
    let v := (toeplitzOp hd hdα φ - R) u
    have hre := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v v)
    have heq_f : (fun k ↦ (⟪v, b k⟫_ℂ * ⟪b k, v⟫_ℂ).re) = fun k ↦ ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
      ext k
      rw [← inner_conj_symm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have heq_v : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    simpa only [Function.comp_def, Complex.reCLM_apply, heq_f, heq_v] using hre.tsum_eq
  have hsum_le : ∑' k, ‖⟪b k, (toeplitzOp hd hdα φ - R) u⟫_ℂ‖ ^ 2 ≤
      (∑' k, if k ∈ s then 0 else ‖gk k‖ ^ 2) * ((‖φ‖ ^ 2 + 1) * ‖u‖ ^ 2) := by
    have hsub_sum : Summable (fun k ↦ if k ∈ s then 0 else ‖gk k‖ ^ 2) :=
      hsum_gk.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    have hhas := hsub_sum.hasSum.mul_right ((‖φ‖ ^ 2 + 1) * ‖u‖ ^ 2)
    rw [← hhas.tsum_eq]
    refine Summable.tsum_le_tsum hterm_le ?_ hhas.summable
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le hhas.summable
  have hsq_u : ‖(toeplitzOp hd hdα φ - R) u‖ ^ 2 ≤ (ε / 2 * ‖u‖) ^ 2 := by
    rw [← hparseval]
    calc ∑' k, ‖⟪b k, (toeplitzOp hd hdα φ - R) u⟫_ℂ‖ ^ 2
        ≤ (∑' k, if k ∈ s then 0 else ‖gk k‖ ^ 2) * ((‖φ‖ ^ 2 + 1) * ‖u‖ ^ 2) := hsum_le
      _ ≤ ((ε / 2) ^ 2 / (‖φ‖ ^ 2 + 1)) * ((‖φ‖ ^ 2 + 1) * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hs_tail (by positivity)
      _ = (ε / 2 * ‖u‖) ^ 2 := by
          have hne : ‖φ‖ ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hne]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (half_pos hε).le (norm_nonneg u))).mp hsq_u

private lemma isCompactOperator_toeplitzOp_of_support_ball {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {φ : C(closedUnitBall d, ℂ)} {r₁ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hsupp : ∀ z : closedUnitBall d, r₁ ≤ ‖(z : EuclideanSpace ℂ (Fin d))‖ → φ z = 0) :
    IsCompactOperator (toeplitzOp hd hdα φ) := by
  let b := bergmanHilbertBasis hd hdα
  have hsum_gk := summable_norm_sq_indicator_basis hd hdα hr₁0 hr₁1
  rw [← mem_compactTwoSidedIdeal_iff, ← SetLike.mem_coe,
    ← (instIsClosedCompactTwoSidedIdeal (𝕜 := ℂ) (E := weightedBergmanSpace d α)).closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs_tail⟩ := exists_finset_tail_sum_lt hsum_gk (fun _ ↦ sq_nonneg _)
    (by positivity : 0 < (ε / 2) ^ 2 / (‖φ‖ ^ 2 + 1))
  let P_s : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α :=
    ∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)
  let R : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α := P_s * toeplitzOp hd hdα φ
  have hR_mem : R ∈ (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α) :
      Set (weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α)) := by
    refine (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).mul_mem_right _
      (toeplitzOp hd hdα φ) ?_
    change P_s ∈ (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toSubmodule
    have : Nontrivial (weightedBergmanSpace d α) :=
      ⟨⟨b 0, 0, fun h ↦ by simpa [h] using (b.orthonormal.1 0).symm⟩⟩
    exact Submodule.sum_mem _ fun k _ ↦
      rankOne_mem_of_ne_bot (compactTwoSidedIdeal_ne_bot) (b k) (b k)
  refine ⟨R, hR_mem, ?_⟩
  rw [dist_eq_norm]
  exact (opNorm_toeplitzOp_sub_proj_le hd hdα hsupp s hε hs_tail.le hsum_gk).trans_lt
    (half_lt_self hε)

/-- Compactness of Toeplitz operators with boundary-vanishing symbols (`main.tex:122`): if
$\varphi|_{S^{2d-1}} = 0$, then $T_{\varphi, \alpha} \in \mathscr{K}(\mathcal{H}_\alpha)$. -/
theorem isCompactOperator_toeplitzOp_of_eqOn_unitSphere_zero {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {φ : C(closedUnitBall d, ℂ)} (hφ : restrictToUnitSphere d φ = 0) :
    IsCompactOperator (toeplitzOp hd hdα φ) := by
  rw [← mem_compactTwoSidedIdeal_iff, ← SetLike.mem_coe,
    ← (instIsClosedCompactTwoSidedIdeal (𝕜 := ℂ) (E := weightedBergmanSpace d α)).closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  let Kset : Set (closedUnitBall d) := {z : closedUnitBall d | ε / 2 ≤ ‖φ z‖}
  have hK_closed : IsClosed Kset := isClosed_le continuous_const (continuous_norm.comp φ.continuous)
  have hK_compact : IsCompact Kset := hK_closed.isCompact
  obtain ⟨r₀, hr₀0, hr₀1, hr₀_bound⟩ : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧
      ∀ z : closedUnitBall d, r₀ ≤ ‖(z : EuclideanSpace ℂ (Fin d))‖ → ‖φ z‖ < ε / 2 := by
    by_cases hne : Kset.Nonempty
    · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
        hK_compact.exists_isMaxOn hne (continuous_norm.comp continuous_subtype_val).continuousOn
      have hz₀_lt : ‖(z₀ : EuclideanSpace ℂ (Fin d))‖ < 1 := by
        refine lt_of_le_of_ne (mem_closedUnitBall_iff.mp z₀.2) fun h1 ↦ ?_
        have hz₀_sph : (z₀ : EuclideanSpace ℂ (Fin d)) ∈ unitSphere d := mem_unitSphere_iff.mpr h1
        have h0 : φ z₀ = 0 := by
          have := congrArg (fun f : C(unitSphere d, ℂ) ↦ f ⟨z₀.1, hz₀_sph⟩) hφ
          have hsub : unitSphereToClosedBall ⟨z₀.1, hz₀_sph⟩ = z₀ :=
            Subtype.ext (coe_unitSphereToClosedBall _)
          simpa [restrictToUnitSphere_apply, hsub] using this
        have hle : ε / 2 ≤ 0 := by simpa [Kset, h0] using hz₀_mem
        linarith
      refine ⟨(‖(z₀ : EuclideanSpace ℂ (Fin d))‖ + 1) / 2,
        by positivity, by linarith, fun z hz ↦ ?_⟩
      by_contra hnot
      have hzK : z ∈ Kset := not_lt.mp hnot
      have hmax : ‖(z : EuclideanSpace ℂ (Fin d))‖ ≤ ‖(z₀ : EuclideanSpace ℂ (Fin d))‖ :=
        hz₀_max hzK
      linarith
    · refine ⟨1 / 2, by positivity, by norm_num, fun z _ ↦ ?_⟩
      by_contra hnot
      exact hne ⟨z, not_lt.mp hnot⟩
  set r₁ : ℝ := (r₀ + 1) / 2
  have hr₀r₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁0 : 0 ≤ r₁ := by dsimp [r₁]; linarith
  have hr₁1 : r₁ < 1 := by dsimp [r₁]; linarith
  let η : ℝ → ℝ := fun t ↦ max 0 (min 1 ((r₁ - t) / (r₁ - r₀)))
  have hη_cont : Continuous η :=
    continuous_const.max (continuous_const.min
      ((continuous_const.sub continuous_id).div_const _))
  have hη01 (t : ℝ) : η t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hη_left {t : ℝ} (ht : t ≤ r₀) : η t = 1 := by
    have h1 : 1 ≤ (r₁ - t) / (r₁ - r₀) := (one_le_div (by linarith)).mpr (by linarith)
    simp [η, min_eq_left h1]
  have hη_right {t : ℝ} (ht : r₁ ≤ t) : η t = 0 := by
    have h0 : (r₁ - t) / (r₁ - r₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hm : min 1 ((r₁ - t) / (r₁ - r₀)) ≤ 0 := (min_le_right _ _).trans h0
    simp [η, hm]
  let φ₀ : C(closedUnitBall d, ℂ) :=
    ⟨fun z ↦ (η ‖(z : EuclideanSpace ℂ (Fin d))‖ : ℂ) * φ z,
      (Complex.continuous_ofReal.comp (hη_cont.comp
        (continuous_norm.comp continuous_subtype_val))).mul φ.continuous⟩
  have hφ₀_compact : IsCompactOperator (toeplitzOp hd hdα φ₀) :=
    isCompactOperator_toeplitzOp_of_support_ball hd hdα hr₁0 hr₁1 fun z hz ↦ by
      simp [φ₀, hη_right hz]
  have hdiff_norm : ‖φ - φ₀‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]
    intro z
    have heq : (φ - φ₀) z = ((1 - η ‖(z : EuclideanSpace ℂ (Fin d))‖ : ℝ) : ℂ) * φ z := by
      dsimp [φ₀]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real]
    have hηb := hη01 ‖(z : EuclideanSpace ℂ (Fin d))‖
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hηb.2)]
    by_cases hz : ‖(z : EuclideanSpace ℂ (Fin d))‖ ≤ r₀
    · simp [hη_left hz, (half_pos hε).le]
    · have h1 : 1 - η ‖(z : EuclideanSpace ℂ (Fin d))‖ ≤ 1 := by linarith [hηb.1]
      have h2 := hr₀_bound z (not_le.mp hz).le
      calc (1 - η ‖(z : EuclideanSpace ℂ (Fin d))‖) * ‖φ z‖
          ≤ 1 * (ε / 2) := mul_le_mul h1 h2.le (norm_nonneg _) zero_le_one
        _ = ε / 2 := one_mul _
  refine ⟨toeplitzOp hd hdα φ₀, mem_compactTwoSidedIdeal_iff.mpr hφ₀_compact, ?_⟩
  rw [dist_eq_norm, ← toeplitzOp_sub]
  exact (norm_toeplitzOp_le hd hdα (φ - φ₀)).trans_lt (hdiff_norm.trans_lt (half_lt_self hε))

/-! ### 2. Short Exact Sequence, Structure Theorem, and Positive Splitting (`main.tex:119--130`) -/

private lemma ker_toeplitzBallCalkinHom_eq {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    TwoSidedIdeal.ker (toeplitzBallCalkinHom hd hdα) =
      TwoSidedIdeal.ker (restrictToUnitSphere d) := by
  ext φ
  rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker, toeplitzBallCalkinHom_apply,
    calkinMk_eq_zero_iff]
  constructor
  · intro hcomp
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    have hle := norm_restrictToUnitSphere_le_norm_add_compact hd hdα φ
      (K := -toeplitzOp hd hdα φ) hcomp.neg
    simpa only [add_neg_cancel, norm_zero] using hle
  · exact isCompactOperator_toeplitzOp_of_eqOn_unitSphere_zero hd hdα

private lemma toeplitzBallCalkinHom_eq_iff_restrict_eq {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {φ₁ φ₂ : C(closedUnitBall d, ℂ)} :
    toeplitzBallCalkinHom hd hdα φ₁ = toeplitzBallCalkinHom hd hdα φ₂ ↔
      restrictToUnitSphere d φ₁ = restrictToUnitSphere d φ₂ := by
  rw [← sub_eq_zero, ← sub_eq_zero (b := restrictToUnitSphere d φ₂), ← map_sub, ← map_sub,
    ← TwoSidedIdeal.mem_ker, ← TwoSidedIdeal.mem_ker, ker_toeplitzBallCalkinHom_eq hd hdα]

private lemma starAlgHom_preimage_range_closed {A B C : Type*} [CStarAlgebra A]
    [CStarAlgebra B] [CStarAlgebra C] (q : B →⋆ₐ[ℂ] C) (hq : Continuous q)
    (f : A →⋆ₐ[ℂ] C) (S : StarSubalgebra ℂ B) (G : Set B)
    (hS : S ≤ (StarAlgebra.adjoin ℂ G).topologicalClosure)
    (hG : ∀ g ∈ G, q g ∈ Set.range f) {b : B} (hb : b ∈ S) :
    q b ∈ Set.range f := by
  have hR_closed : IsClosed (Set.range f) := f.isClosed_setRange
  let P : StarSubalgebra ℂ B :=
    { carrier := q ⁻¹' Set.range f
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
        exact ⟨a₁ * a₂, by rw [map_mul, ha₁, ha₂, map_mul]⟩
      one_mem' := ⟨1, by rw [map_one, map_one]⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
        exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero, map_zero]⟩
      algebraMap_mem' := fun c ↦
        ⟨algebraMap ℂ A c, by
          change f (algebraMap ℂ A c) = q (algebraMap ℂ B c)
          rw [AlgHomClass.commutes, AlgHomClass.commutes]⟩
      star_mem' := by
        rintro _ ⟨a, ha⟩
        exact ⟨star a, by rw [map_star, ha, map_star]⟩ }
  have hP_closed : IsClosed (P : Set B) := hR_closed.preimage hq
  have hadj : StarAlgebra.adjoin ℂ G ≤ P := by
    rw [StarAlgebra.adjoin_le_iff]
    exact hG
  exact (hS.trans (StarSubalgebra.topologicalClosure_minimal hadj hP_closed)) hb

private lemma calkinStarAlgHom_mem_setRange_toeplitzBallCalkinHom {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α}
    (hT : T ∈ toeplitzAlgebra hd hdα) :
    calkinStarAlgHom (weightedBergmanSpace d α) T ∈ Set.range (toeplitzBallCalkinHom hd hdα) := by
  refine starAlgHom_preimage_range_closed (calkinStarAlgHom (weightedBergmanSpace d α))
    (continuous_calkinStarAlgHom _) (toeplitzBallCalkinHom hd hdα) (toeplitzAlgebra hd hdα)
    (Set.range (toeplitzOp hd hdα)) (le_of_eq (toeplitzAlgebra_def hd hdα)) ?_ hT
  rintro _ ⟨φ, rfl⟩
  exact ⟨φ, toeplitzBallCalkinHom_eq_calkinStarAlgHom hd hdα φ⟩

private noncomputable def factorQuotientStarAlgHom {A B C D : Type*} [Semiring A]
    [Algebra ℂ A] [Star A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [Semiring C] [Algebra ℂ C] [Star C] [Semiring D] [Algebra ℂ D] [Star D]
    (q : B →⋆ₐ[ℂ] C) (f : A →⋆ₐ[ℂ] C) (r : A →⋆ₐ[ℂ] D) (S : StarSubalgebra ℂ B)
    (hr : ∀ a₁ a₂, f a₁ = f a₂ → r a₁ = r a₂)
    (hmem : ∀ b ∈ S, q b ∈ Set.range f) :
    S →⋆ₐ[ℂ] D where
  toFun b := r (hmem b.1 b.2).choose
  map_one' := by
    have h1 := (hmem (1 : S).1 (1 : S).2).choose_spec
    have h1eq : (1 : S).1 = (1 : B) := rfl
    have heq : f (hmem (1 : S).1 (1 : S).2).choose = f 1 := by
      rw [h1, h1eq, map_one, map_one]
    rw [hr _ _ heq, map_one]
  map_mul' b₁ b₂ := by
    have hb12 := (hmem (b₁ * b₂).1 (b₁ * b₂).2).choose_spec
    have hb1 := (hmem b₁.1 b₁.2).choose_spec
    have hb2 := (hmem b₂.1 b₂.2).choose_spec
    have hmuleq : (b₁ * b₂).1 = b₁.1 * b₂.1 := rfl
    have heq : f (hmem (b₁ * b₂).1 (b₁ * b₂).2).choose =
        f ((hmem b₁.1 b₁.2).choose * (hmem b₂.1 b₂.2).choose) := by
      rw [hb12, hmuleq, map_mul q b₁.1 b₂.1, map_mul f, hb1, hb2]
    rw [hr _ _ heq, map_mul]
  map_zero' := by
    have h0 := (hmem (0 : S).1 (0 : S).2).choose_spec
    have h0eq : (0 : S).1 = (0 : B) := rfl
    have heq : f (hmem (0 : S).1 (0 : S).2).choose = f 0 := by
      rw [h0, h0eq, map_zero, map_zero]
    rw [hr _ _ heq, map_zero]
  map_add' b₁ b₂ := by
    have hb12 := (hmem (b₁ + b₂).1 (b₁ + b₂).2).choose_spec
    have hb1 := (hmem b₁.1 b₁.2).choose_spec
    have hb2 := (hmem b₂.1 b₂.2).choose_spec
    have haddeq : (b₁ + b₂).1 = b₁.1 + b₂.1 := rfl
    have heq : f (hmem (b₁ + b₂).1 (b₁ + b₂).2).choose =
        f ((hmem b₁.1 b₁.2).choose + (hmem b₂.1 b₂.2).choose) := by
      rw [hb12, haddeq, map_add q b₁.1 b₂.1, map_add f, hb1, hb2]
    rw [hr _ _ heq, map_add]
  commutes' c := by
    have hc := (hmem (algebraMap ℂ S c).1 (algebraMap ℂ S c).2).choose_spec
    have hceq : (algebraMap ℂ S c).1 = algebraMap ℂ B c := rfl
    have heq : f (hmem (algebraMap ℂ S c).1 (algebraMap ℂ S c).2).choose =
        f (algebraMap ℂ A c) := by
      rw [hc, hceq, AlgHomClass.commutes, AlgHomClass.commutes]
    rw [hr _ _ heq, AlgHomClass.commutes]
  map_star' b := by
    have hbs := (hmem (star b).1 (star b).2).choose_spec
    have hb := (hmem b.1 b.2).choose_spec
    have hstareq : (star b).1 = star b.1 := rfl
    have heq : f (hmem (star b).1 (star b).2).choose =
        f (star (hmem b.1 b.2).choose) := by
      rw [hbs, hstareq, map_star q b.1, map_star f, hb]
    rw [hr _ _ heq, map_star]

private lemma factorQuotientStarAlgHom_eq {A B C D : Type*} [Semiring A] [Algebra ℂ A]
    [Star A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Semiring C] [Algebra ℂ C]
    [Star C] [Semiring D] [Algebra ℂ D] [Star D] (q : B →⋆ₐ[ℂ] C)
    (f : A →⋆ₐ[ℂ] C) (r : A →⋆ₐ[ℂ] D) (S : StarSubalgebra ℂ B)
    (hr : ∀ a₁ a₂, f a₁ = f a₂ → r a₁ = r a₂)
    (hmem : ∀ b ∈ S, q b ∈ Set.range f) (b : S) {a : A} (ha : f a = q b.1) :
    factorQuotientStarAlgHom q f r S hr hmem b = r a :=
  hr _ _ ((hmem b.1 b.2).choose_spec.trans ha.symm)

/-- Quotient $*$-homomorphism $\pi_\alpha : \mathcal{T}_\alpha \to_{\star} C(S^{2d-1}, \mathbb{C})$
mapping $T_{\varphi, \alpha} + K \mapsto \varphi|_{S^{2d-1}}$ (`main.tex:119--123`). -/
def toeplitzQuotientHom {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    toeplitzAlgebra hd hdα →⋆ₐ[ℂ] C(unitSphere d, ℂ) :=
  factorQuotientStarAlgHom (calkinStarAlgHom (weightedBergmanSpace d α))
    (toeplitzBallCalkinHom hd hdα) (restrictToUnitSphere d) (toeplitzAlgebra hd hdα)
    (fun _ _ h ↦ (toeplitzBallCalkinHom_eq_iff_restrict_eq hd hdα).mp h)
    (fun _ hb ↦ calkinStarAlgHom_mem_setRange_toeplitzBallCalkinHom hd hdα hb)

theorem toeplitzQuotientHom_eq_restrict {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : toeplitzAlgebra hd hdα) {φ : C(closedUnitBall d, ℂ)}
    (hφ : toeplitzBallCalkinHom hd hdα φ = calkinMk ℂ (weightedBergmanSpace d α) T.1) :
    toeplitzQuotientHom hd hdα T = restrictToUnitSphere d φ :=
  factorQuotientStarAlgHom_eq _ _ _ _ _ _ T (hφ.trans (calkinStarAlgHom_apply T.1).symm)

@[simp, grind =]
theorem toeplitzQuotientHom_toeplitzOp {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) :
    toeplitzQuotientHom hd hdα
        ⟨toeplitzOp hd hdα φ, toeplitzOp_mem_toeplitzAlgebra hd hdα φ⟩ =
      restrictToUnitSphere d φ :=
  toeplitzQuotientHom_eq_restrict hd hdα _ (toeplitzBallCalkinHom_apply hd hdα φ)

/-- Exactness at $\mathcal{T}_\alpha$: $\ker \pi_\alpha = \mathscr{K}(\mathcal{H}_\alpha)$. -/
theorem ker_toeplitzQuotientHom_iff {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : toeplitzAlgebra hd hdα) :
    toeplitzQuotientHom hd hdα T = 0 ↔
      IsCompactOperator (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) := by
  obtain ⟨φ, hφ⟩ := calkinStarAlgHom_mem_setRange_toeplitzBallCalkinHom hd hdα T.2
  rw [toeplitzQuotientHom_eq_restrict hd hdα T (hφ.trans (calkinStarAlgHom_apply T.1))]
  rw [← calkinMk_eq_zero_iff, ← calkinStarAlgHom_apply, ← hφ]
  rw [← TwoSidedIdeal.mem_ker, ← TwoSidedIdeal.mem_ker, ker_toeplitzBallCalkinHom_eq hd hdα]

theorem toeplitzQuotientHom_surjective {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    Function.Surjective (toeplitzQuotientHom hd hdα) := fun f ↦
  ⟨⟨toeplitzOp hd hdα (sphereRadialExtend hd f), toeplitzOp_mem_toeplitzAlgebra hd hdα _⟩, by
    simp⟩

/-- Quotient $C^*$-isomorphism $\mathcal{T}_\alpha / \mathscr{K}(\mathcal{H}_\alpha)
\simeq_{\star} C(S^{2d-1}, \mathbb{C})$ (`main.tex:120, 178`). -/
def toeplitzQuotientEquiv {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (toeplitzAlgebra hd hdα) ⧸ TwoSidedIdeal.ker (toeplitzQuotientHom hd hdα) ≃⋆ₐ[ℂ]
      C(unitSphere d, ℂ) :=
  StarAlgHom.quotientKerEquivOfSurjective (toeplitzQuotientHom_surjective hd hdα)

/-- Additive decomposition (`main.tex:119`):
$\mathcal{T}_\alpha = \{T_{\varphi, \alpha} + K : \varphi \in C(\overline{B}^{2d}),\,
K \in \mathscr{K}(\mathcal{H}_\alpha)\}$. -/
theorem mem_toeplitzAlgebra_iff {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :
    T ∈ toeplitzAlgebra hd hdα ↔
      ∃ (φ : C(closedUnitBall d, ℂ))
        (K : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α),
        IsCompactOperator K ∧ T = toeplitzOp hd hdα φ + K := by
  constructor
  · intro hT
    let φ := sphereRadialExtend hd (toeplitzQuotientHom hd hdα ⟨T, hT⟩)
    let K := T - toeplitzOp hd hdα φ
    refine ⟨φ, K, ?_, by dsimp [K]; abel⟩
    have hK_mem : K ∈ toeplitzAlgebra hd hdα :=
      sub_mem hT (toeplitzOp_mem_toeplitzAlgebra hd hdα φ)
    rw [← ker_toeplitzQuotientHom_iff hd hdα ⟨K, hK_mem⟩]
    change toeplitzQuotientHom hd hdα
        (⟨T, hT⟩ - ⟨toeplitzOp hd hdα φ, toeplitzOp_mem_toeplitzAlgebra hd hdα φ⟩) = 0
    rw [map_sub, toeplitzQuotientHom_toeplitzOp, restrictToUnitSphere_sphereRadialExtend, sub_self]
  · rintro ⟨φ, K, hK, rfl⟩
    exact add_mem (toeplitzOp_mem_toeplitzAlgebra hd hdα φ)
      (mem_toeplitzAlgebra_of_isCompactOperator hd hdα hK)

/-- Concrete unital positive linear splitting $\sigma_{\mathrm{rad}} :
C(S^{2d-1}, \mathbb{C}) \to_{\mathrm{p}} \mathcal{T}_\alpha$ given by
$f \mapsto T_{\mathrm{rad}(f), \alpha}$ (`main.tex:130`). -/
def toeplitzRadialSplitting {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    C(unitSphere d, ℂ) →ₚ[ℂ] toeplitzAlgebra hd hdα where
  toFun f :=
    ⟨toeplitzOp hd hdα (sphereRadialExtend hd f), toeplitzOp_mem_toeplitzAlgebra hd hdα _⟩
  map_add' f g := by ext1; simp [map_add, toeplitzOp_add]
  map_smul' c f := by ext1; simp [map_smul, toeplitzOp_smul]
  monotone' f g hfg := by
    refine (NonUnitalStarAlgHom.map_le_map_iff (toeplitzAlgebra hd hdα).subtype
      Subtype.coe_injective).mp ?_
    rw [← sub_nonneg]
    change 0 ≤ toeplitzOp hd hdα (sphereRadialExtend hd g) -
      toeplitzOp hd hdα (sphereRadialExtend hd f)
    rw [← toeplitzOp_sub, ← map_sub]
    have h0 : (0 : C(closedUnitBall d, ℂ)) ≤ sphereRadialExtend hd (g - f) := by
      simpa using (sphereRadialExtend hd).monotone (sub_nonneg.mpr hfg)
    exact toeplitzOp_nonneg hd hdα h0

@[simp, grind =]
theorem toeplitzRadialSplitting_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (f : C(unitSphere d, ℂ)) :
    (toeplitzRadialSplitting hd hdα f : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) =
      toeplitzOp hd hdα (sphereRadialExtend hd f) := by rfl

@[simp, grind =]
theorem toeplitzRadialSplitting_one {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    toeplitzRadialSplitting hd hdα (1 : C(unitSphere d, ℂ)) = 1 := by
  ext1; simp [toeplitzOp_one]

@[simp, grind =]
theorem toeplitzRadialSplitting_star {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (f : C(unitSphere d, ℂ)) :
    toeplitzRadialSplitting hd hdα (star f) = star (toeplitzRadialSplitting hd hdα f) := by
  ext1; simp [star_toeplitzOp]

@[simp, grind =]
theorem toeplitzQuotientHom_toeplitzRadialSplitting {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (f : C(unitSphere d, ℂ)) :
    toeplitzQuotientHom hd hdα (toeplitzRadialSplitting hd hdα f) = f := by
  have heq : toeplitzRadialSplitting hd hdα f =
      ⟨toeplitzOp hd hdα (sphereRadialExtend hd f), toeplitzOp_mem_toeplitzAlgebra hd hdα _⟩ :=
    rfl
  rw [heq, toeplitzQuotientHom_toeplitzOp, restrictToUnitSphere_sphereRadialExtend]

theorem norm_toeplitzRadialSplitting_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (f : C(unitSphere d, ℂ)) :
    ‖toeplitzRadialSplitting hd hdα f‖ ≤ ‖f‖ :=
  (norm_toeplitzOp_le hd hdα (sphereRadialExtend hd f)).trans (norm_sphereRadialExtend_le hd f)

/-- Real-weight short exact sequence theorem (`main.tex:119--123, 178`): for $\alpha \ge d \ge 1$,
$\mathcal{T}_\alpha$ contains $\mathscr{K}(\mathcal{H}_\alpha)$, equals
$\{T_{\varphi, \alpha} + K\}$, sits in the short exact sequence
$0 \to \mathscr{K}(\mathcal{H}_\alpha) \to \mathcal{T}_\alpha \xrightarrow{\pi_\alpha}
C(S^{2d-1}, \mathbb{C}) \to 0$, and induces $\mathcal{T}_\alpha / \mathscr{K}(\mathcal{H}_\alpha)
\simeq_{\star} C(S^{2d-1}, \mathbb{C})$. -/
theorem toeplitzExactSequence {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (∀ K : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α,
        IsCompactOperator K → K ∈ toeplitzAlgebra hd hdα) ∧
      (∀ T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α,
        T ∈ toeplitzAlgebra hd hdα ↔
          ∃ (φ : C(closedUnitBall d, ℂ))
            (K : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α),
            IsCompactOperator K ∧ T = toeplitzOp hd hdα φ + K) ∧
      (∀ T : toeplitzAlgebra hd hdα,
        toeplitzQuotientHom hd hdα T = 0 ↔
          IsCompactOperator (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α)) ∧
      Function.Surjective (toeplitzQuotientHom hd hdα) ∧
      Nonempty (((toeplitzAlgebra hd hdα) ⧸
        TwoSidedIdeal.ker (toeplitzQuotientHom hd hdα)) ≃⋆ₐ[ℂ] C(unitSphere d, ℂ)) :=
  ⟨fun _ hK ↦ mem_toeplitzAlgebra_of_isCompactOperator hd hdα hK,
    mem_toeplitzAlgebra_iff hd hdα,
    ker_toeplitzQuotientHom_iff hd hdα,
    toeplitzQuotientHom_surjective hd hdα,
    ⟨toeplitzQuotientEquiv hd hdα⟩⟩

/-- Integer-weight Theorem 2.1 (`\label{2}` and `\eqref{11}`, `main.tex:119--123`): for all
$n \ge d \ge 1$, $\mathcal{T}_n$ satisfies the short exact sequence and quotient isomorphism. -/
theorem toeplitzExactSequence_nat {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    (∀ K : weightedBergmanSpace d (n : ℝ) →L[ℂ] weightedBergmanSpace d (n : ℝ),
        IsCompactOperator K → K ∈ toeplitzAlgebra hd (Nat.cast_le.mpr hdn)) ∧
      (∀ T : weightedBergmanSpace d (n : ℝ) →L[ℂ] weightedBergmanSpace d (n : ℝ),
        T ∈ toeplitzAlgebra hd (Nat.cast_le.mpr hdn) ↔
          ∃ (φ : C(closedUnitBall d, ℂ))
            (K : weightedBergmanSpace d (n : ℝ) →L[ℂ] weightedBergmanSpace d (n : ℝ)),
            IsCompactOperator K ∧ T = toeplitzOp hd (Nat.cast_le.mpr hdn) φ + K) ∧
      (∀ T : toeplitzAlgebra hd (Nat.cast_le.mpr hdn),
        toeplitzQuotientHom hd (Nat.cast_le.mpr hdn) T = 0 ↔
          IsCompactOperator (T : weightedBergmanSpace d (n : ℝ) →L[ℂ]
            weightedBergmanSpace d (n : ℝ))) ∧
      Function.Surjective (toeplitzQuotientHom hd (Nat.cast_le.mpr hdn)) ∧
      (let hdn' : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn
      Nonempty (((toeplitzAlgebra hd hdn') ⧸
        TwoSidedIdeal.ker (toeplitzQuotientHom hd hdn')) ≃⋆ₐ[ℂ] C(unitSphere d, ℂ))) :=
  toeplitzExactSequence hd (Nat.cast_le.mpr hdn)

end Papers.arxiv_2211_04321
