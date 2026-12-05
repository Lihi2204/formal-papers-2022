module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Rahm, "Sampling The Lowest Eigenfunction
   to Recover the Potential in a One-Dimensional Schrödinger Equation", arXiv:2202.08191 (v1,
   2022-02-16), https://arxiv.org/abs/2202.08191. Original paper copyright (c) 2022 Rob Rahm,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (CC BY 4.0 Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2202_08191.BasisSelection
public import Papers.arxiv_2202_08191.FrechetAndAsymptotics
public import Papers.arxiv_2202_08191.JacobianMatrix
public import Papers.arxiv_2202_08191.SchrodingerIVP
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Ring.StableSequence

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Projection Identification, Conditioning, and SVD Regularization

Formalizes the functional-analytic and numerical linear algebra foundations needed for the
quasi-Newton potential recovery algorithm in Rob Rahm's `arXiv:2202.08191v1` (`2022-02-16`):

* Identification of `orthoProj s φ` with Mathlib's canonical `Submodule.starProjection`, plus
  a step-potential counterexample refuting the unqualified `L²([0, 1]) → C²([0, 1])` codomain
  statement on line 356 of the source preprint.
* Orthogonal invariance of the Euclidean $L^2$ operator norm, identification of
  `TauCeti.conditionNumber A` with the ratio `σ_max / σ_min` of largest to smallest singular
  values, and inverse vector stability bounds.
* Singular-value thresholding `svdThreshold` and its exact Moore–Penrose pseudoinverse
  `svdThresholdPinv`, proving Penrose equivalence with `Matrix.pinv` and
  `LinearMap.moorePenroseInverse`, truncation error `‖A - svdThreshold D τ‖ ≤ τ`, and exact
  preservation of the `2 × 2` free Jacobian at `λ = π²` under the Appendix cutoff `10⁻⁶`.

## Main declarations

* `Papers.arxiv_2202_08191.orthoProj_eq_starProjection`,
  `Papers.arxiv_2202_08191.exists_not_contDiffOn_two_schrodingerY2`.
* `Papers.arxiv_2202_08191.l2_opNorm_orthogonal_mul`,
  `Papers.arxiv_2202_08191.l2_opNorm_mul_orthogonal`,
  `Papers.arxiv_2202_08191.tauCeti_conditionNumber_eq_div_singularValues`,
  `Papers.arxiv_2202_08191.norm_euclidean_mulVec_inv_le`,
  `Papers.arxiv_2202_08191.norm_euclidean_le_opNorm_inv_mulVec`.
* `Papers.arxiv_2202_08191.svdThreshold`, `Papers.arxiv_2202_08191.svdThresholdPinv`,
  `Papers.arxiv_2202_08191.isMoorePenroseInverse_svdThreshold`,
  `Papers.arxiv_2202_08191.svdThresholdPinv_eq_pinv`,
  `Papers.arxiv_2202_08191.svdThresholdPinv_toEuclideanLin_eq_moorePenroseInverse`,
  `Papers.arxiv_2202_08191.l2_opNorm_sub_svdThreshold_le`,
  `Papers.arxiv_2202_08191.exists_svdThreshold_pi_sq_fin_two`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.08191v1`, 2022-02-16):
* Section 3.1 (`line 356`): `exists_not_contDiffOn_two_schrodingerY2`.
* Section 3.2 (`lines 632–636, 650–661, 668–683`): `orthoProj_eq_starProjection`,
  `tauCeti_conditionNumber_eq_div_singularValues`, `norm_euclidean_le_opNorm_inv_mulVec`.
* Section 4 (`lines 966–973`): `svdThreshold`, `svdThresholdPinv`, `svdThresholdPinv_eq_pinv`,
  and `exists_svdThreshold_pi_sq_fin_two`.

## Formalization Notes

1. Section 3.1 (`line 356`): declares `T : L²([0, 1]) → C²([0, 1])` by `Tq(x) = y₂(x, λ, q)`.
   While `q ∈ C([0, 1])` guarantees `y₂ ∈ C²([0, 1])`, a general `q ∈ L²([0, 1])` yields only a
   Carathéodory `H²([0, 1]) ⊂ C¹([0, 1])` solution; `q = 1_{(1/2, 1]}` at `λ = 0` produces `y₂'`
   non-differentiable at `1 / 2` (`exists_not_contDiffOn_two_schrodingerY2`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology InnerProductSpace

namespace Papers.arxiv_2202_08191

/-! ### 1. Canonical Projection Identification and $L^2 \to C^2$ Regularity Erratum -/

section ProjectionAndRegularity

/-- `orthoProj s φ q` coincides with Mathlib's canonical `Submodule.starProjection` onto the
finite-dimensional span of `φ '' s`. -/
theorem orthoProj_eq_starProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) {φ : ι → H} (hφ : Orthonormal ℝ φ) (q : H)
    [(Submodule.span ℝ (φ '' (s : Set ι))).HasOrthogonalProjection] :
    orthoProj s φ q = (Submodule.span ℝ (φ '' (s : Set ι))).starProjection q := by
  let K : Submodule ℝ H := Submodule.span ℝ (φ '' (s : Set ι))
  have hmem : orthoProj s φ q ∈ K :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
  have horth : ∀ w ∈ K, ⟪q - orthoProj s φ q, w⟫_ℝ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, hi, rfl⟩
      exact inner_sub_orthoProj_eq_zero_of_mem hφ q hi
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm

/-- For an orthonormal family `φ`, `orthoProj s φ` is a Hilbert contraction (`‖orthoProj s φ q‖ ≤
‖q‖`). -/
theorem norm_orthoProj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) {φ : ι → H} (hφ : Orthonormal ℝ φ) (q : H) :
    ‖orthoProj s φ q‖ ≤ ‖q‖ := by
  have hpy := norm_sub_orthoProj_sq_add_norm_orthoProj_sq (s := s) hφ q
  have hnn : 0 ≤ ‖q - orthoProj s φ q‖ ^ 2 := sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **Step-potential $L^2 \not\to C^2$ regularity counterexample**: for the discontinuous step
potential `q = 1_{(1/2, 1]} ∈ L²([0, 1])` at `λ = 0`, the fundamental solution `y₂(·, 0, q)` fails
to belong to `C²([0, 1])`. -/
theorem exists_not_contDiffOn_two_schrodingerY2 :
    ∃ q : L2Unit ℝ, ¬ ContDiffOn ℝ 2 (schrodingerY2 q 0) (Set.Icc 0 1) := by
  let qFun : ℝ → ℝ := Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (fun _ ↦ 1)
  have hq_meas : Measurable qFun := measurable_const.indicator measurableSet_Ioc
  have hq_mem : MemLp qFun 2 unitIntervalMeasure :=
    MemLp.of_bound hq_meas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ by
      dsimp only [qFun]
      by_cases ht : t ∈ Set.Ioc (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_mem ht]; norm_num
      · rw [Set.indicator_of_notMem ht]; norm_num)
  let q : L2Unit ℝ := hq_mem.toLp qFun
  have hq_ae : (⇑q : ℝ → ℝ) =ᵐ[unitIntervalMeasure] qFun := hq_mem.coeFn_toLp
  refine ⟨q, fun hcd ↦ ?_⟩
  let y : ℝ → ℝ := schrodingerY2 q 0
  let y' : ℝ → ℝ := schrodingerY2Deriv q 0
  have hy_eq : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ), y x = x := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hsub := schrodingerY2_sub_eq_integral q (0 : L2Unit ℝ) 0 hx01
    have hzero : ∫ t in (0 : ℝ)..x,
        (schrodingerY1 (0 : L2Unit ℝ) 0 t * schrodingerY2 (0 : L2Unit ℝ) 0 x -
          schrodingerY1 (0 : L2Unit ℝ) 0 x * schrodingerY2 (0 : L2Unit ℝ) 0 t) *
          y t * (q t - (0 : L2Unit ℝ) t) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      have hq_res : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), q t = qFun t := hq_ae
      have h0_res : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), (0 : L2Unit ℝ) t = 0 :=
        MeasureTheory.Lp.coeFn_zero ℝ 2 unitIntervalMeasure
      rw [ae_restrict_iff' measurableSet_Icc] at hq_res h0_res
      filter_upwards [hq_res, h0_res] with t htq ht0 htmem
      rw [Set.uIoc_of_le hx.1] at htmem
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨htmem.1.le, htmem.2.trans hx01.2⟩
      have hqt_not : t ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun hmem ↦ by linarith [hmem.1, htmem.2, hx.2]
      have hqt_val : q t = 0 := by
        rw [htq ht01]
        exact Set.indicator_of_notMem hqt_not _
      rw [hqt_val, ht0 ht01, sub_zero, mul_zero]
    rw [hzero, sub_eq_zero] at hsub
    exact hsub.trans (schrodingerY2_zero_zero hx01)
  have hy'_left : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ), y' t = 1 := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have heq := schrodingerSolDeriv_eq_add_intervalIntegral q 0 0 1 t ht01
    change y' t = 1 + ∫ s in (0 : ℝ)..t, (q s - 0) * y s at heq
    have hzero : ∫ s in (0 : ℝ)..t, (q s - 0) * y s = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      have hq_res : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) 1), q s = qFun s := hq_ae
      rw [ae_restrict_iff' measurableSet_Icc] at hq_res
      filter_upwards [hq_res] with s hsq hsmem
      rw [Set.uIoc_of_le ht.1] at hsmem
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hsmem.1.le, hsmem.2.trans ht01.2⟩
      have hsn : s ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun hmem ↦ by linarith [hmem.1, hsmem.2, ht.2]
      rw [hsq hs01]
      dsimp only [qFun]
      rw [Set.indicator_of_notMem hsn, sub_zero, zero_mul]
    rw [heq, hzero, add_zero]
  have hy_cont : ContinuousOn y (Set.Icc 0 1) := continuousOn_schrodingerSol q 0 0 1
  have hy_half : y (1 / 2) = 1 / 2 := hy_eq (1 / 2) ⟨by norm_num, le_rfl⟩
  have hy_nhds : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] (1 / 2 : ℝ), 1 / 4 ≤ y t :=
    (hy_cont (1 / 2) ⟨by norm_num, by norm_num⟩).tendsto.eventually
      (Ici_mem_nhds (by linarith [hy_half] : (1 / 4 : ℝ) < y (1 / 2)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hy_nhds
  let δ := min δ₀ (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hderiv_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv y t = y' t := fun t ht ↦ by
    have hd := hasDerivWithinAt_schrodingerSol q 0 0 1 t (Set.Ioo_subset_Icc_self ht)
    exact (hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
  have hdiff_deriv : DifferentiableAt ℝ (deriv y) (1 / 2) := by
    have hcd1 : ContDiffOn ℝ 1 (derivWithin y (Set.Icc 0 1)) (Set.Icc 0 1) := by
      have hcd2 := hcd
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)] at hcd2
      exact hcd2.2.2
    have hd_within : DifferentiableWithinAt ℝ (derivWithin y (Set.Icc 0 1)) (Set.Icc 0 1) (1 / 2) :=
      hcd1.differentiableOn (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hd_at : DifferentiableAt ℝ (derivWithin y (Set.Icc 0 1)) (1 / 2) :=
      hd_within.differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num))
    refine hd_at.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    rw [hderiv_eq t ht]
    dsimp only [y, y']
    rw [schrodingerY2_def, schrodingerY2Deriv_def,
      derivWithin_schrodingerSol q 0 0 1 (Set.Ioo_subset_Icc_self ht)]
  have hy'_diff : DifferentiableAt ℝ y' (1 / 2) := by
    refine hdiff_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    exact (hderiv_eq t ht).symm
  have hleft_slope : deriv y' (1 / 2) = 0 := by
    have hhas := hy'_diff.hasDerivAt
    have hlim : Tendsto (fun t ↦ (y' t - y' (1 / 2)) / (t - 1 / 2)) (𝓝[<] (1 / 2 : ℝ))
        (𝓝 (deriv y' (1 / 2))) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
        (nhdsWithin_mono (1 / 2 : ℝ) (s := Set.Iio (1 / 2 : ℝ)) fun _ hx ↦ ne_of_lt hx)
      rwa [slope_fun_def_field] at hs
    have hev_zero : (fun t ↦ (y' t - y' (1 / 2)) / (t - 1 / 2)) =ᶠ[𝓝[<] (1 / 2 : ℝ)] 0 := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [hy'_left t ⟨ht.1.le, ht.2.le⟩, hy'_left (1 / 2) ⟨by norm_num, le_rfl⟩, sub_self,
        zero_div, Pi.zero_apply]
    exact tendsto_nhds_unique (hlim.congr' hev_zero) tendsto_const_nhds
  have hright_ge : 1 / 4 ≤ deriv y' (1 / 2) := by
    have hhas := hy'_diff.hasDerivAt
    have hlim : Tendsto (fun t ↦ (y' t - y' (1 / 2)) / (t - 1 / 2)) (𝓝[>] (1 / 2 : ℝ))
        (𝓝 (deriv y' (1 / 2))) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
        (nhdsWithin_mono (1 / 2 : ℝ) (s := Set.Ioi (1 / 2 : ℝ)) fun _ hx ↦ ne_of_gt hx)
      rwa [slope_fun_def_field] at hs
    have hev_ge : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), 1 / 4 ≤ (y' t - y' (1 / 2)) / (t - 1 / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 / 2 + δ by linarith)] with t ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1], by linarith [ht.2, min_le_right δ₀ (1 / 2 : ℝ)]⟩
      have hy'_t := schrodingerSolDeriv_eq_add_intervalIntegral q 0 0 1 t ht01
      have hy'_h := schrodingerSolDeriv_eq_add_intervalIntegral q 0 0 1 (1 / 2)
        ⟨by norm_num, by norm_num⟩
      change y' t = 1 + ∫ s in (0 : ℝ)..t, (q s - 0) * y s at hy'_t
      change y' (1 / 2) = 1 + ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (q s - 0) * y s at hy'_h
      have hint_all : IntervalIntegrable (fun s ↦ (q s - 0) * y s) volume 0 1 := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
        rcases isSchrodingerIVPSolOn_schrodingerY2 q 0 with ⟨_, _, _, hint, _, _, _, _⟩
        exact hint
      have h1 : IntervalIntegrable (fun s ↦ (q s - 0) * y s) volume 0 (1 / 2) :=
        hint_all.mono_set (by
          rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Set.Icc_subset_Icc_right (by norm_num))
      have h2 : IntervalIntegrable (fun s ↦ (q s - 0) * y s) volume (1 / 2) t :=
        hint_all.mono_set (by
          rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ht.1.le]
          exact Set.Icc_subset_Icc (by norm_num) ht01.2)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hsub_int : y' t - y' (1 / 2) = ∫ s in (1 / 2 : ℝ)..t, (q s - 0) * y s := by
        linarith
      have hlb : (1 / 4 : ℝ) * (t - 1 / 2) ≤ ∫ s in (1 / 2 : ℝ)..t, (q s - 0) * y s := by
        have hint_sub : IntervalIntegrable (fun s ↦ (q s - 0) * y s) volume (1 / 2) t := h2
        have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume (1 / 2) t :=
          intervalIntegrable_const
        have hae_ge : ∀ᵐ s ∂volume, s ∈ Set.Icc (1 / 2) t → (1 / 4 : ℝ) ≤ (q s - 0) * y s := by
          have hq_res : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) 1), q s = qFun s := hq_ae
          rw [ae_restrict_iff' measurableSet_Icc] at hq_res
          have hne_half : ∀ᵐ s ∂volume, s ≠ (1 / 2 : ℝ) := by
            rw [ae_iff]; simp
          filter_upwards [hq_res, hne_half] with s hsq hne hsmem
          have hgt : 1 / 2 < s := lt_of_le_of_ne hsmem.1 hne.symm
          have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hsmem.1], hsmem.2.trans ht01.2⟩
          have hs_ioc : s ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨hgt, hsmem.2.trans ht01.2⟩
          have hqs : q s = 1 := by rw [hsq hs01]; exact Set.indicator_of_mem hs_ioc _
          have hdist : dist s (1 / 2) < δ₀ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
            linarith [hsmem.2, ht.2, min_le_left δ₀ (1 / 2 : ℝ)]
          have hys := hδ₀ ⟨Metric.mem_ball.mpr hdist, hs01⟩
          rw [hqs, sub_zero, one_mul]
          exact hys
        calc (1 / 4 : ℝ) * (t - 1 / 2) = ∫ _ in (1 / 2 : ℝ)..t, (1 / 4 : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ s in (1 / 2 : ℝ)..t, (q s - 0) * y s :=
              intervalIntegral.integral_mono_ae_restrict ht.1.le hint_c hint_sub
                ((ae_restrict_iff' measurableSet_Icc).mpr hae_ge)
      rw [hsub_int]
      exact (le_div_iff₀ (sub_pos.mpr ht.1)).mpr hlb
    exact ge_of_tendsto hlim hev_ge
  linarith

end ProjectionAndRegularity

/-! ### 2. Euclidean Operator Norm Invariance and Singular-Value Condition Number -/

section Conditioning

open scoped Matrix.Norms.L2Operator

/-- Left multiplication by an orthogonal matrix preserves the Euclidean $L^2$ operator norm. -/
theorem l2_opNorm_orthogonal_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖U * A‖ = ‖A‖ := by
  have hUgram : Uᴴ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hgram : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUgram,
      Matrix.one_mul]
  have hsq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) hgram
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self,
    ← sq, ← sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Right multiplication by an orthogonal matrix preserves the Euclidean $L^2$ operator norm. -/
theorem l2_opNorm_mul_orthogonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖A * V‖ = ‖A‖ := by
  have hVt : Vᴴ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mem_orthogonalGroup_iff,
      Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  rw [← Matrix.l2_opNorm_conjTranspose (A * V), Matrix.conjTranspose_mul,
    l2_opNorm_orthogonal_mul hVt Aᴴ, Matrix.l2_opNorm_conjTranspose]

/-- Every orthogonal matrix in nonzero dimension has Euclidean operator norm `1`. -/
theorem l2_opNorm_orthogonal_eq_one {n : ℕ} (hn : 0 < n) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖U‖ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le) ?_
    simpa only [norm_one] using norm_le_pi_norm (fun _ : Fin n ↦ (1 : ℝ)) ⟨0, hn⟩
  simpa only [Matrix.mul_one, h1] using l2_opNorm_orthogonal_mul hU (1 : Matrix (Fin n) (Fin n) ℝ)

/-- In nonzero dimension, the identity matrix has Euclidean operator norm `1`. -/
theorem l2_opNorm_one_eq {n : ℕ} (hn : 0 < n) : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 :=
  l2_opNorm_orthogonal_eq_one hn (OneMemClass.one_mem _)

private lemma fullSVD_sigmaMatrix_eq_diagonal {n : ℕ} (D : Matrix.FullSVD n n) :
    D.sigmaMatrix = Matrix.diagonal (D.s ∘ Fin.cast (min_self n).symm) := by
  ext i j
  rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [dite_eq_left rfl, ite_eq_left rfl]
    exact congrArg D.s (Fin.ext rfl)
  · have hne : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
    rw [dite_eq_right hne, ite_eq_right h]

private lemma fullSVD_inv_eq_of_isUnit {n : ℕ} {D : Matrix.FullSVD n n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD A) (hA : IsUnit A) :
    (∀ i : Fin (min n n), 0 < D.s i) ∧
      A⁻¹ = D.V * Matrix.diagonal (fun i : Fin n ↦ (D.s (Fin.cast (min_self n).symm i))⁻¹) *
        D.Uᵀ := by
  rcases hD with ⟨hU, hV, hs_nn, _, hAe⟩
  let s' : Fin n → ℝ := D.s ∘ Fin.cast (min_self n).symm
  have hsig : D.sigmaMatrix = Matrix.diagonal s' := fullSVD_sigmaMatrix_eq_diagonal D
  have hAeq : A = D.U * Matrix.diagonal s' * D.Vᵀ := by
    rw [hAe, Matrix.FullSVD.eval_def, hsig]
  have hU_mul : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  have hV_tmul : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hdetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hdet_prod : A.det = D.U.det * (∏ i : Fin n, s' i) * D.Vᵀ.det := by
    rw [hAeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hs'_ne : ∀ i : Fin n, s' i ≠ 0 := fun i hi ↦ hdetA <| by
    rw [hdet_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul]
  have hs_pos : ∀ i : Fin (min n n), 0 < D.s i := fun i ↦ by
    have h0 := hs'_ne (Fin.cast (min_self n) i)
    have hnn := hs_nn i
    have heq : s' (Fin.cast (min_self n) i) = D.s i := by simp [s']
    rw [heq] at h0
    exact lt_of_le_of_ne hnn h0.symm
  let B : Matrix (Fin n) (Fin n) ℝ := D.V * Matrix.diagonal (fun i ↦ (s' i)⁻¹) * D.Uᵀ
  have hdiag_mul : Matrix.diagonal s' * Matrix.diagonal (fun i ↦ (s' i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (hs'_ne i)]
    · simp [h]
  have hAB : A * B = 1 := by
    calc A * B
      _ = D.U * Matrix.diagonal s' * (D.Vᵀ * D.V) * Matrix.diagonal (fun i ↦ (s' i)⁻¹) * D.Uᵀ := by
          simp only [hAeq, B, Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal s' * Matrix.diagonal (fun i ↦ (s' i)⁻¹)) * D.Uᵀ := by
          rw [hV_tmul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * D.Uᵀ := by rw [hdiag_mul, Matrix.mul_one]
      _ = 1 := hU_mul
  exact ⟨hs_pos, Matrix.inv_eq_right_inv hAB⟩

/-- For an invertible `n × n` real matrix `A` (`n > 0`) and any ordered thin SVD `D`,
`TauCeti.conditionNumber A` equals the ratio `D.s 0 / D.s (n - 1)` of largest to smallest
singular values. -/
theorem tauCeti_conditionNumber_eq_div_singularValues {n : ℕ} (hn : 0 < n)
    {D : Matrix.CompactSVD n n (min n n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsOrderedThinSVD A) (hA : IsUnit A) :
    TauCeti.conditionNumber A =
      D.s ⟨0, lt_min hn hn⟩ / D.s ⟨n - 1, lt_min (Nat.sub_lt hn zero_lt_one)
        (Nat.sub_lt hn zero_lt_one)⟩ := by
  let F := Matrix.canonicalFullSVD A
  have hF : F.IsFullSVD A := Matrix.isFullSVD_canonicalFullSVD A
  have hs_eq : D.s = F.s := hD.singularValues_unique hF.toOrderedThinSVD
  have hF_inv := fullSVD_inv_eq_of_isUnit hF hA
  have hU := hF.1
  have hV := hF.2.1
  have hs_nn := hF.2.2.1
  have hanti := hF.2.2.2.1
  have hAe := hF.2.2.2.2
  have hUt : F.Uᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hVt : F.Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  let s' : Fin n → ℝ := F.s ∘ Fin.cast (min_self n).symm
  have hnormA : ‖A‖ = F.s ⟨0, lt_min hn hn⟩ := by
    rw [hAe, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal F,
      l2_opNorm_mul_orthogonal _ hVt, l2_opNorm_orthogonal_mul hU, Matrix.l2_opNorm_diagonal]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h0_le : ∀ i : Fin n, ‖s' i‖ ≤ s' ⟨0, hn⟩ := fun i ↦ by
      dsimp only [s']
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hs_nn _)]
      exact hanti (show (Fin.cast (min_self n).symm ⟨0, hn⟩ : Fin (min n n)) ≤
        Fin.cast (min_self n).symm i from Nat.zero_le _)
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hs_nn _)).mpr h0_le) ?_
    have hpt := norm_le_pi_norm s' ⟨0, hn⟩
    have hcast0 : Fin.cast (min_self n).symm ⟨0, hn⟩ = ⟨0, lt_min hn hn⟩ := Fin.ext rfl
    dsimp only [s', Function.comp_apply] at hpt
    rw [hcast0, Real.norm_eq_abs, abs_of_nonneg (hs_nn _)] at hpt
    exact hpt
  have hnormAinv : ‖A⁻¹‖ = (F.s ⟨n - 1, lt_min (Nat.sub_lt hn zero_lt_one)
      (Nat.sub_lt hn zero_lt_one)⟩)⁻¹ := by
    rw [hF_inv.2, l2_opNorm_mul_orthogonal _ hUt, l2_opNorm_orthogonal_mul hV,
      Matrix.l2_opNorm_diagonal]
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have : Nonempty (Fin n) := ⟨ilast⟩
    have hinv_pos : ∀ i : Fin n, 0 < (s' i)⁻¹ := fun i ↦ inv_pos.mpr (hF_inv.1 _)
    have hlast_le : ∀ i : Fin n, ‖(s' i)⁻¹‖ ≤ (s' ilast)⁻¹ := fun i ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hinv_pos i)]
      have hle : (Fin.cast (min_self n).symm i : Fin (min n n)) ≤
          Fin.cast (min_self n).symm ilast := by
        change i.1 ≤ n - 1
        omega
      exact (inv_anti₀ (hF_inv.1 _) (hanti hle))
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hinv_pos ilast).le).mpr hlast_le) ?_
    have hpt := norm_le_pi_norm (fun i ↦ (s' i)⁻¹) ilast
    have hcast1 : Fin.cast (min_self n).symm ilast =
        ⟨n - 1, lt_min (Nat.sub_lt hn zero_lt_one) (Nat.sub_lt hn zero_lt_one)⟩ := Fin.ext rfl
    dsimp only [s', Function.comp_apply] at hpt
    rw [hcast1, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hF_inv.1 _))] at hpt
    exact hpt
  have hring_inv : Ring.inverse A = A⁻¹ := by
    calc Ring.inverse A = (A⁻¹ * A) * Ring.inverse A := by
          rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]
      _ = A⁻¹ * (A * Ring.inverse A) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [Ring.mul_inverse_cancel A hA, Matrix.mul_one]
  rw [TauCeti.conditionNumber_def, hring_inv, hnormA, hnormAinv, hs_eq, div_eq_mul_inv]

/-- Euclidean norm bound for the inverse action `A⁻¹ *ᵥ v` in terms of `‖A⁻¹‖`. -/
theorem norm_euclidean_mulVec_inv_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A⁻¹ *ᵥ v)‖ ≤
      ‖A⁻¹‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ :=
  A⁻¹.l2_opNorm_mulVec ((EuclideanSpace.equiv (Fin n) ℝ).symm v)

/-- Coercive Euclidean stability bound `‖w‖₂ ≤ ‖A⁻¹‖ * ‖A *ᵥ w‖₂` for any invertible square
matrix `A`. -/
theorem norm_euclidean_le_opNorm_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (w : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ ≤
      ‖A⁻¹‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ w)‖ := by
  have hw : w = A⁻¹ *ᵥ (A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.one_mulVec]
  conv_lhs => rw [hw]
  exact norm_euclidean_mulVec_inv_le A (A *ᵥ w)

end Conditioning

/-! ### 3. SVD Thresholding and Moore–Penrose Pseudoinverse -/

section SVDThresholding

open scoped Matrix.Norms.L2Operator

/-- Full SVD obtained by zeroing singular values of magnitude strictly below `cutoff`
(matching `d(abs(d) < CUT_OFF) = 0` in the Appendix `inverse_full` routine). -/
noncomputable def thresholdFullSVD {m n : ℕ} (D : Matrix.FullSVD m n) (cutoff : ℝ) :
    Matrix.FullSVD m n :=
  ⟨D.U, fun k ↦ if |D.s k| < cutoff then 0 else D.s k, D.V⟩

/-- Reconstructed matrix `U * S_cutoff * Vᵀ` after singular-value thresholding at `cutoff`. -/
noncomputable def svdThreshold {m n : ℕ} (D : Matrix.FullSVD m n) (cutoff : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (thresholdFullSVD D cutoff).eval

/-- Definitional expansion of `svdThreshold`. -/
theorem svdThreshold_def {m n : ℕ} (D : Matrix.FullSVD m n) (cutoff : ℝ) :
    svdThreshold D cutoff = (thresholdFullSVD D cutoff).eval := rfl

/-- Explicit SVD Moore–Penrose pseudoinverse `V * S_cutoff⁺ * Uᵀ` of `svdThreshold D cutoff`. -/
noncomputable def svdThresholdPinv {m n : ℕ} (D : Matrix.FullSVD m n) (cutoff : ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  D.V *
    (⟨D.V, fun k ↦
        let sk := D.s (Fin.cast (min_comm n m) k)
        if |sk| < cutoff ∨ sk = 0 then 0 else sk⁻¹,
      D.U⟩ : Matrix.FullSVD n m).sigmaMatrix *
    D.Uᵀ

/-- Definitional expansion of `svdThresholdPinv`. -/
theorem svdThresholdPinv_def {m n : ℕ} (D : Matrix.FullSVD m n) (cutoff : ℝ) :
    svdThresholdPinv D cutoff =
      D.V *
        (⟨D.V, fun k ↦
            let sk := D.s (Fin.cast (min_comm n m) k)
            if |sk| < cutoff ∨ sk = 0 then 0 else sk⁻¹,
          D.U⟩ : Matrix.FullSVD n m).sigmaMatrix *
        D.Uᵀ := rfl

/-- When `D` is a full SVD of `A` and every singular value satisfies `cutoff ≤ D.s k`, SVD
thresholding returns `A` unchanged. -/
theorem svdThreshold_eq_self_of_le {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {cutoff : ℝ}
    (hle : ∀ k : Fin (min m n), cutoff ≤ D.s k) :
    svdThreshold D cutoff = A := by
  have hs : (thresholdFullSVD D cutoff).s = D.s := by
    funext k
    change (if |D.s k| < cutoff then 0 else D.s k) = D.s k
    rw [abs_of_nonneg (hD.2.2.1 k), ite_eq_right (not_lt.mpr (hle k))]
  have hsig : (thresholdFullSVD D cutoff).sigmaMatrix = D.sigmaMatrix := by
    ext i j
    simp only [Matrix.FullSVD.sigmaMatrix_apply, hs]
  rw [svdThreshold_def, Matrix.FullSVD.eval_def, hsig]
  change D.U * D.sigmaMatrix * D.Vᵀ = A
  exact hD.2.2.2.2.symm

private lemma svd_sigmaMatrix_mul_apply {m n : ℕ} (D₁ : Matrix.FullSVD m n)
    (D₂ : Matrix.FullSVD n m) (i i' : Fin m) :
    (D₁.sigmaMatrix * D₂.sigmaMatrix) i i' =
      if i = i' then
        if h : i.1 < n then
          D₁.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h⟩⟩ * D₂.s ⟨i.1, Nat.lt_min.2 ⟨h, i.2⟩⟩
        else 0
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hii' hi
  · subst hii'
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp only [Matrix.FullSVD.sigmaMatrix_apply, ↓reduceDIte]
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun heq ↦ hji (Fin.ext heq.symm)
      rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.1 ≠ j.1 := fun heq ↦ hi (heq ▸ j.2)
    rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_right hne, zero_mul]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i.1 = j.1
    · have hji' : j.1 ≠ i'.1 := fun heq ↦ hii' (Fin.ext (hij.trans heq))
      rw [Matrix.FullSVD.sigmaMatrix_apply (D := D₂), dite_eq_right hji', mul_zero]
    · rw [Matrix.FullSVD.sigmaMatrix_apply (D := D₁), dite_eq_right hij, zero_mul]

private lemma isHermitian_svd_sigmaMatrix_mul {m n : ℕ} (D₁ : Matrix.FullSVD m n)
    (D₂ : Matrix.FullSVD n m) :
    (D₁.sigmaMatrix * D₂.sigmaMatrix).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i i' ↦ ?_
  simp only [star_trivial, svd_sigmaMatrix_mul_apply]
  by_cases h : i' = i
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The thresholded SVD matrix and `svdThresholdPinv D cutoff` satisfy all four Penrose equations
for any full SVD `D` of `A`. -/
theorem isMoorePenroseInverse_svdThreshold {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (cutoff : ℝ) :
    Matrix.IsMoorePenroseInverse (svdThreshold D cutoff) (svdThresholdPinv D cutoff) := by
  rcases hD with ⟨hU, hV, _, _, _⟩
  let Dthr : Matrix.FullSVD m n := thresholdFullSVD D cutoff
  let Dinv : Matrix.FullSVD n m :=
    ⟨D.V, fun k ↦
      let sk := D.s (Fin.cast (min_comm n m) k)
      if |sk| < cutoff ∨ sk = 0 then 0 else sk⁻¹, D.U⟩
  let S : Matrix (Fin m) (Fin n) ℝ := Dthr.sigmaMatrix
  let T : Matrix (Fin n) (Fin m) ℝ := Dinv.sigmaMatrix
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hSTS : S * T * S = S := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [S, T, svd_sigmaMatrix_mul_apply, ↓reduceIte, Matrix.FullSVD.sigmaMatrix_apply]
      by_cases hij : i.1 = j.1
      · rw [dite_eq_left hij, dite_eq_left (hij ▸ j.2)]
        have hk : (⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ : Fin (min m n)) =
            ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ := rfl
        let sk := D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩
        change (if |sk| < cutoff then 0 else sk) *
            (if |sk| < cutoff ∨ sk = 0 then 0 else sk⁻¹) *
            (if |sk| < cutoff then 0 else sk) =
          if |sk| < cutoff then 0 else sk
        by_cases hlt : |sk| < cutoff
        · simp [hlt]
        · by_cases hz : sk = 0
          · simp [hz]
          · simp only [hlt, hz, or_self, ↓reduceIte]
            rw [mul_inv_cancel₀ hz, one_mul]
      · rw [dite_eq_right hij, mul_zero]
    · intro k _ hki
      rw [svd_sigmaMatrix_mul_apply, ite_eq_right hki.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTST : T * S * T = T := by
    ext j i
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [S, T, svd_sigmaMatrix_mul_apply, ↓reduceIte, Matrix.FullSVD.sigmaMatrix_apply]
      by_cases hji : j.1 = i.1
      · rw [dite_eq_left hji, dite_eq_left (hji ▸ i.2)]
        let sk := D.s ⟨j.1, Nat.lt_min.2 ⟨hji ▸ i.2, j.2⟩⟩
        change (if |sk| < cutoff ∨ sk = 0 then 0 else sk⁻¹) *
            (if |sk| < cutoff then 0 else sk) *
            (if |sk| < cutoff ∨ sk = 0 then 0 else sk⁻¹) =
          if |sk| < cutoff ∨ sk = 0 then 0 else sk⁻¹
        by_cases hlt : |sk| < cutoff
        · simp [hlt]
        · by_cases hz : sk = 0
          · simp [hz]
          · simp only [hlt, hz, or_self, ↓reduceIte]
            rw [inv_mul_cancel₀ hz, one_mul]
      · rw [dite_eq_right hji, mul_zero]
    · intro k _ hkj
      rw [svd_sigmaMatrix_mul_apply, ite_eq_right hkj.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hST_herm : (S * T).IsHermitian := isHermitian_svd_sigmaMatrix_mul Dthr Dinv
  have hTS_herm : (T * S).IsHermitian := isHermitian_svd_sigmaMatrix_mul Dinv Dthr
  have hC : svdThreshold D cutoff = D.U * S * D.Vᵀ := rfl
  have hG : svdThresholdPinv D cutoff = D.V * T * D.Uᵀ := rfl
  have hCG : (D.U * S * D.Vᵀ) * (D.V * T * D.Uᵀ) = D.U * (S * T) * D.Uᵀ := by
    calc (D.U * S * D.Vᵀ) * (D.V * T * D.Uᵀ)
      _ = D.U * S * (D.Vᵀ * D.V) * T * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (S * T) * D.Uᵀ := by rw [hVgram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGC : (D.V * T * D.Uᵀ) * (D.U * S * D.Vᵀ) = D.V * (T * S) * D.Vᵀ := by
    calc (D.V * T * D.Uᵀ) * (D.U * S * D.Vᵀ)
      _ = D.V * T * (D.Uᵀ * D.U) * S * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * (T * S) * D.Vᵀ := by rw [hUgram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Matrix.isMoorePenroseInverse_iff, hC, hG]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (D.U * S * D.Vᵀ) * (D.V * T * D.Uᵀ) * (D.U * S * D.Vᵀ)
      _ = D.U * (S * T) * (D.Uᵀ * D.U) * S * D.Vᵀ := by rw [hCG]; simp only [Matrix.mul_assoc]
      _ = D.U * (S * T * S) * D.Vᵀ := by rw [hUgram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * S * D.Vᵀ := by rw [hSTS]
  · calc (D.V * T * D.Uᵀ) * (D.U * S * D.Vᵀ) * (D.V * T * D.Uᵀ)
      _ = D.V * (T * S) * (D.Vᵀ * D.V) * T * D.Uᵀ := by rw [hGC]; simp only [Matrix.mul_assoc]
      _ = D.V * (T * S * T) * D.Uᵀ := by rw [hVgram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * T * D.Uᵀ := by rw [hTST]
  · rw [hCG, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial D.Uᵀ, Matrix.transpose_transpose,
      Matrix.conjTranspose_eq_transpose_of_trivial D.U, hST_herm.eq]
    simp only [Matrix.mul_assoc]
  · rw [hGC, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial D.Vᵀ, Matrix.transpose_transpose,
      Matrix.conjTranspose_eq_transpose_of_trivial D.V, hTS_herm.eq]
    simp only [Matrix.mul_assoc]

/-- `svdThresholdPinv D cutoff` equals `Matrix.pinv (svdThreshold D cutoff)`. -/
theorem svdThresholdPinv_eq_pinv {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (cutoff : ℝ) :
    svdThresholdPinv D cutoff = (svdThreshold D cutoff).pinv :=
  (isMoorePenroseInverse_svdThreshold hD cutoff).eq_pinv

/-- On Euclidean space, `svdThresholdPinv D cutoff` equals `LinearMap.moorePenroseInverse`
of `svdThreshold D cutoff`. -/
theorem svdThresholdPinv_toEuclideanLin_eq_moorePenroseInverse {m n : ℕ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (cutoff : ℝ) :
    (svdThresholdPinv D cutoff).toEuclideanLin =
      (svdThreshold D cutoff).toEuclideanLin.moorePenroseInverse := by
  have hmp := Matrix.isMoorePenroseInverse_iff.mp (isMoorePenroseInverse_svdThreshold hD cutoff)
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
    (Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose hmp.1 hmp.2.1 hmp.2.2.1
      hmp.2.2.2)

/-- Euclidean operator-norm error of singular-value thresholding: `‖A - svdThreshold D cutoff‖ ≤
cutoff` for `cutoff ≥ 0`. -/
theorem l2_opNorm_sub_svdThreshold_le {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {cutoff : ℝ} (hcut : 0 ≤ cutoff) :
    ‖A - svdThreshold D cutoff‖ ≤ cutoff := by
  have hU := hD.1
  have hV := hD.2.1
  have hs_nn := hD.2.2.1
  have hAe := hD.2.2.2.2
  have hVt : D.Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  let E := D.sigmaMatrix - (thresholdFullSVD D cutoff).sigmaMatrix
  have hdiff : A - svdThreshold D cutoff = D.U * E * D.Vᵀ := by
    rw [hAe, Matrix.FullSVD.eval_def, svdThreshold_def, Matrix.FullSVD.eval_def]
    have hUeq : (thresholdFullSVD D cutoff).U = D.U := rfl
    have hVeq : (thresholdFullSVD D cutoff).V = D.V := rfl
    rw [hUeq, hVeq]
    simp only [E, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff, l2_opNorm_mul_orthogonal _ hVt, l2_opNorm_orthogonal_mul hU, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hcut fun x ↦ ?_
  rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  have hEx : ∀ i : Fin m, (E *ᵥ x.ofLp) i =
      if hi : i.1 < n then E i ⟨i.1, hi⟩ * x.ofLp ⟨i.1, hi⟩ else 0 := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    split_ifs with hi
    · refine Finset.sum_eq_single (⟨i.1, hi⟩ : Fin n) ?_ ?_
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun heq ↦ hji (Fin.ext heq.symm)
        simp [E, Matrix.FullSVD.sigmaMatrix_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.1 ≠ j.1 := fun heq ↦ hi (heq ▸ j.2)
      simp [E, Matrix.FullSVD.sigmaMatrix_apply, hne]
  have hE_diag : ∀ (i : Fin m) (hi : i.1 < n), |E i ⟨i.1, hi⟩| ≤ cutoff := fun i hi ↦ by
    have hk_lt : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hi⟩
    simp only [E, thresholdFullSVD, Matrix.sub_apply, Matrix.FullSVD.sigmaMatrix_apply,
      ↓reduceDIte]
    rw [abs_of_nonneg (hs_nn _)]
    by_cases hlt : D.s ⟨i.1, hk_lt⟩ < cutoff
    · simp only [hlt, ↓reduceIte, sub_zero, abs_of_nonneg (hs_nn _)]
      exact hlt.le
    · simp only [hlt, ↓reduceIte, sub_self, abs_zero]
      exact hcut
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcut (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  calc ∑ i : Fin m, ‖((WithLp.toLp 2 (E *ᵥ x.ofLp)) : EuclideanSpace ℝ (Fin m)) i‖ ^ 2
    _ = ∑ i : Fin m, (E *ᵥ x.ofLp) i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
    _ = ∑ i : Fin m, if hi : i.1 < n then E i ⟨i.1, hi⟩ ^ 2 * (x.ofLp ⟨i.1, hi⟩) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hEx i]
        split_ifs <;> ring
    _ ≤ ∑ i : Fin m, if hi : i.1 < n then cutoff ^ 2 * (x.ofLp ⟨i.1, hi⟩) ^ 2 else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (E i ⟨i.1, hi⟩)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hE_diag i hi) 2
        · exact le_rfl
    _ ≤ ∑ j : Fin n, cutoff ^ 2 * ‖x.ofLp j‖ ^ 2 := by
        have hle_ind : ∑ i : Fin m,
            (if hi : i.1 < n then cutoff ^ 2 * (x.ofLp ⟨i.1, hi⟩) ^ 2 else 0) =
            ∑ k : Fin (min m n), cutoff ^ 2 * (x.ofLp (Fin.castLE (min_le_right m n) k)) ^ 2 := by
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin m ↦ i.1 < n)
            (Finset.subset_univ _)]
          · refine Finset.sum_bij
              (fun i hi ↦
                (⟨i.1, Nat.lt_min.2 ⟨i.2, (Finset.mem_filter.mp hi).2⟩⟩ : Fin (min m n)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun k _ ↦ ⟨Fin.castLE (min_le_left m n) k,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le k.2 (min_le_right m n)⟩,
                Fin.ext rfl⟩)
              (fun i hi ↦ by
                have hin : i.1 < n := (Finset.mem_filter.mp hi).2
                simp [hin])
          · intro i _ hi
            have hin : ¬ i.1 < n := by simpa using hi
            simp [hin]
        rw [hle_ind]
        calc ∑ k : Fin (min m n), cutoff ^ 2 * (x.ofLp (Fin.castLE (min_le_right m n) k)) ^ 2
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), cutoff ^ 2 * ‖x.ofLp j‖ ^ 2 := by
              refine Finset.sum_bij (fun k _ ↦ Fin.castLE (min_le_right m n) k)
                (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  lt_of_lt_of_le k.2 (min_le_left m n)⟩)
                (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun j hj ↦ ⟨⟨j.1, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hj).2, j.2⟩⟩,
                  Finset.mem_univ _, Fin.ext rfl⟩)
                (fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs])
          _ ≤ ∑ j : Fin n, cutoff ^ 2 * ‖x.ofLp j‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity

/-- Concrete SVD preservation on the paper's `2 × 2` free Jacobian at `λ = π²`,
`X = ![1/2, 1]`, and `evenCosineMode`: every singular value exceeds `10⁻⁶`, so
`svdThreshold D (10⁻⁶) = J` and `svdThresholdPinv D (10⁻⁶) = J⁻¹`. -/
theorem exists_svdThreshold_pi_sq_fin_two :
    let J := freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val)
    let cutoff : ℝ := 1 / 10 ^ 6
    ∀ D : Matrix.FullSVD 2 2, D.IsFullSVD J →
      (∀ k : Fin (min 2 2), cutoff ≤ D.s k) ∧
        svdThreshold D cutoff = J ∧
        svdThresholdPinv D cutoff = J⁻¹ := by
  intro J cutoff D hD
  have hunit : IsUnit J := isUnit_freeJacobian_pi_sq_evenCosineMode.1
  have hinv_eq : J⁻¹ = Matrix.of ![![2 * Real.pi ^ 3, 0],
      ![2 * Real.sqrt 2 * Real.pi ^ 3, -(2 * Real.sqrt 2 * Real.pi ^ 2)]] := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [J]
    rw [freeJacobian_pi_sq_evenCosineMode_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        ↓reduceIte, one_ne_zero]
    · field_simp [Real.pi_ne_zero]; ring
    · norm_num
    · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [Real.pi_ne_zero, h2ne]
      rw [h2]; ring
    · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [Real.pi_ne_zero, h2ne]
      rw [h2]; ring
  have hF_inv := fullSVD_inv_eq_of_isUnit hD hunit
  have hnorm_inv : ‖J⁻¹‖ ≤ 10 ^ 4 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
    have hentry_le : ∀ i j : Fin 2, |J⁻¹ i j| ≤ 260 := fun i j ↦ by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
      have hsq2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hpi3 : Real.pi ^ 3 ≤ 64 :=
        (pow_le_pow_left₀ hpi_nn hpi4.le 3).trans (by norm_num)
      have hpi2 : Real.pi ^ 2 ≤ 16 :=
        (pow_le_pow_left₀ hpi_nn hpi4.le 2).trans (by norm_num)
      rw [hinv_eq]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · rw [abs_of_nonneg (by positivity)]
        linarith
      · norm_num
      · rw [abs_of_nonneg (by positivity)]
        have hmul : 2 * Real.sqrt 2 * Real.pi ^ 3 ≤ 2 * 2 * 64 :=
          mul_le_mul (by linarith) hpi3 (by positivity) (by positivity)
        linarith
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        have hmul : 2 * Real.sqrt 2 * Real.pi ^ 2 ≤ 2 * 2 * 16 :=
          mul_le_mul (by linarith) hpi2 (by positivity) (by positivity)
        linarith
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    have hrow (i : Fin 2) :
        ((J⁻¹ *ᵥ x.ofLp) i) ^ 2 ≤ 2 * 260 ^ 2 * ∑ j : Fin 2, ‖x.ofLp j‖ ^ 2 := by
      have hcs : ((J⁻¹ *ᵥ x.ofLp) i) ^ 2 = (∑ j : Fin 2, J⁻¹ i j * x.ofLp j) ^ 2 := by
        simp [Matrix.mulVec, dotProduct]
      rw [hcs]
      have hsq_eq : ∑ j : Fin 2, (x.ofLp j) ^ 2 = ∑ j : Fin 2, ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      calc (∑ j : Fin 2, J⁻¹ i j * x.ofLp j) ^ 2
        _ ≤ (∑ j : Fin 2, (J⁻¹ i j) ^ 2) * ∑ j : Fin 2, (x.ofLp j) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ J⁻¹ i j) (fun j ↦ x.ofLp j)
        _ = (∑ j : Fin 2, (J⁻¹ i j) ^ 2) * ∑ j : Fin 2, ‖x.ofLp j‖ ^ 2 := by rw [hsq_eq]
        _ ≤ (2 * 260 ^ 2) * ∑ j : Fin 2, ‖x.ofLp j‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            rw [Fin.sum_univ_two]
            have ha0 : (J⁻¹ i 0) ^ 2 ≤ 260 ^ 2 := by
              rw [← sq_abs (J⁻¹ i 0)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hentry_le i 0) 2
            have ha1 : (J⁻¹ i 1) ^ 2 ≤ 260 ^ 2 := by
              rw [← sq_abs (J⁻¹ i 1)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hentry_le i 1) 2
            linarith
    calc ∑ i : Fin 2, ‖((WithLp.toLp 2 (J⁻¹ *ᵥ x.ofLp)) : EuclideanSpace ℝ (Fin 2)).ofLp i‖ ^ 2
      _ = ∑ i : Fin 2, (J⁻¹ *ᵥ x.ofLp) i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i : Fin 2, (2 * 260 ^ 2 * ∑ j : Fin 2, ‖x.ofLp j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = 4 * 260 ^ 2 * ∑ j : Fin 2, ‖x.ofLp j‖ ^ 2 := by
          rw [Fin.sum_univ_two]; ring
      _ ≤ ∑ j : Fin 2, (10 ^ 4 : ℝ) ^ 2 * ‖x.ofLp j‖ ^ 2 := by
          rw [← Finset.mul_sum]
          gcongr
          norm_num
  have hcond_bd : (D.s ⟨1, by decide⟩)⁻¹ ≤ ‖J⁻¹‖ := by
    have hdiag : (D.s ⟨1, by decide⟩)⁻¹ ≤ ‖J⁻¹‖ := by
      have hU := hD.1
      have hV := hD.2.1
      have hUt : D.Uᵀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
        exact (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hU
      let s' : Fin 2 → ℝ := D.s ∘ Fin.cast (min_self 2).symm
      rw [hF_inv.2, l2_opNorm_mul_orthogonal _ hUt, l2_opNorm_orthogonal_mul hV,
        Matrix.l2_opNorm_diagonal]
      have hpt := norm_le_pi_norm (fun i ↦ (s' i)⁻¹) ⟨1, by decide⟩
      have hcast1 : Fin.cast (min_self 2).symm ⟨1, by decide⟩ = (⟨1, by decide⟩ : Fin (min 2 2)) :=
        Fin.ext rfl
      dsimp only [s', Function.comp_apply] at hpt
      rw [hcast1, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hF_inv.1 _))] at hpt
      exact hpt
    exact hdiag
  have hs1_ge : cutoff ≤ D.s ⟨1, by decide⟩ := by
    have hinv_le : (D.s ⟨1, by decide⟩)⁻¹ ≤ 10 ^ 4 := hcond_bd.trans hnorm_inv
    have hs1_pos : 0 < D.s ⟨1, by decide⟩ := hF_inv.1 _
    have hinv_ge : (10 ^ 4 : ℝ)⁻¹ ≤ D.s ⟨1, by decide⟩ := by
      rw [inv_le_comm₀ (by norm_num) hs1_pos]
      exact hinv_le
    exact (by norm_num [cutoff] : cutoff ≤ (10 ^ 4 : ℝ)⁻¹).trans hinv_ge
  have hle : ∀ k : Fin (min 2 2), cutoff ≤ D.s k := fun k ↦ by
    have hanti := hD.2.2.2.1 (show k ≤ ⟨1, by decide⟩ by fin_cases k <;> decide)
    exact hs1_ge.trans hanti
  have hthresh : svdThreshold D cutoff = J := svdThreshold_eq_self_of_le hD hle
  have hpinv : svdThresholdPinv D cutoff = J⁻¹ := by
    rw [svdThresholdPinv_eq_pinv hD cutoff, hthresh, Matrix.IsUnit.pinv_eq_inv hunit]
  exact ⟨hle, hthresh, hpinv⟩

end SVDThresholding

end Papers.arxiv_2202_08191

end
