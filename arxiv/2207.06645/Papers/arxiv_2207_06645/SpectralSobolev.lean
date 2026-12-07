module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v3, https://arxiv.org/abs/2207.06645v3, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.PeterWeyl
public import Papers.arxiv_2207_06645.SpectralLaplacian

/-!
# Dual $\ell^\infty(\widehat{G})$ and Spectral Sobolev Spaces $H_{\mathcal{L}}^s(G)$

This module formalizes the dual $\ell^\infty(\widehat{G})$ space (`\eqref{eql}`), the
Hausdorff–Young inequality (`\eqref{eq30}`), and the spectral Sobolev Hilbert/Banach spaces
$H_{\mathcal{L}}^s(G)$ (`\eqref{sob}`) with fractional operator $(-\mathcal{L})^{s/2}$ used in
`arXiv:2207.06645`.

## Main declarations

* `dualLInfNorm`, `MemDualLInf`, `hilbertSchmidtNorm_fourierOp_le`, `memDualLInf_fourierOp`,
  `dualLInfNorm_fourierOp_le`: dual $\ell^\infty(\widehat{G})$ norm and Hausdorff–Young bound.
* `MemSpectralSobolev`, `spectralHomogeneousNorm`, `spectralSobolevNorm`, `SpectralSobolevH`,
  `SpectralSobolevH.fractionalLaplacianSqrt`, `SpectralSobolevH.fractionalLaplacianSqrtCLM`,
  `SpectralSobolevH.ofFourierSynthesis`, `SpectralSobolevH.tendsto_ofFourierSynthesis_truncation`:
  spectral Sobolev spaces $H_{\mathcal{L}}^s(G)$, fractional operator $(-\mathcal{L})^{s/2}$,
  completeness, and smooth Fourier truncation density.

## Source correspondence

* Section 1.2 (`\eqref{sob}`): definition of $H_{\mathcal{L}}^s(G)$ and its norm.
* Section 2 (`\label{sec2}`, `\eqref{eql}`, `\eqref{eq30}`): Plancherel identity for
  $(-\mathcal{L})^{s/2}$, dual $\ell^\infty(\widehat{G})$ norm, and Hausdorff–Young inequality.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2207_06645

/-! ### 1. Dual $\ell^\infty(\widehat{G})$ Norm and Hausdorff–Young Inequality -/

section DualLInf

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The $\ell^\infty(\widehat{G})$ norm (`\eqref{eql}`):
$$\|H\|_{\ell^\infty(\widehat{G})} := \sup_{i \in \iota} d_i^{-1/2} \|H(i)\|_{\mathrm{HS}}.$$ -/
noncomputable def dualLInfNorm {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (H : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) : ℝ :=
  ⨆ i : ι, ((models i).dim : ℝ) ^ (-(1 / 2 : ℝ)) * (H i).hilbertSchmidtNorm

lemma dualLInfNorm_def {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (H : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    dualLInfNorm models H =
      ⨆ i : ι, ((models i).dim : ℝ) ^ (-(1 / 2 : ℝ)) * (H i).hilbertSchmidtNorm := rfl

/-- Membership predicate $H \in \ell^\infty(\widehat{G})$ (`\eqref{eql}`). -/
def MemDualLInf {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (H : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) : Prop :=
  BddAbove (Set.range fun i : ι ↦
    ((models i).dim : ℝ) ^ (-(1 / 2 : ℝ)) * (H i).hilbertSchmidtNorm)

theorem dualLInfNorm_nonneg {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (H : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    0 ≤ dualLInfNorm models H :=
  Real.iSup_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (H i).hilbertSchmidtNorm_nonneg

theorem le_dualLInfNorm {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    {H : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hH : MemDualLInf models H) (i : ι) :
    ((models i).dim : ℝ) ^ (-(1 / 2 : ℝ)) * (H i).hilbertSchmidtNorm ≤ dualLInfNorm models H :=
  le_ciSup hH i

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma sq_hilbertSchmidtNorm_eq_sum_basis {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    T.hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d, ‖⟪e j, T (e k)⟫_ℂ‖ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm e.toHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq e e,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_comm]
  rfl

/-- Entrywise Hilbert–Schmidt Hausdorff–Young bound at a single irreducible representation:
$$\|\widehat{f}(m)\|_{\mathrm{HS}} \le \sqrt{d_m} \, \|f\|_{L^1(G)}.$$ -/
theorem hilbertSchmidtNorm_fourierOp_le (m : TauCeti.IrrepModel ℂ G)
    {f : G → ℂ} (hf : Integrable f (TauCeti.haarProb G)) :
    (m.fourierOp f).hilbertSchmidtNorm ≤
      Real.sqrt m.dim * ∫ x, ‖f x‖ ∂TauCeti.haarProb G := by
  let e := m.basis
  set S : ℝ := (m.fourierOp f).hilbertSchmidtNorm
  have hS_nn : 0 ≤ S := (m.fourierOp f).hilbertSchmidtNorm_nonneg
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]
    exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  · let c : Fin m.dim → Fin m.dim → ℂ := fun j k ↦ ⟪e j, m.fourierOp f (e k)⟫_ℂ
    have hS_sq : S ^ 2 = ∑ j : Fin m.dim, ∑ k : Fin m.dim, ‖c j k‖ ^ 2 :=
      sq_hilbertSchmidtNorm_eq_sum_basis e (m.fourierOp f)
    let w : Fin m.dim → Fin m.dim → ℂ := fun j k ↦
      ((S⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (c j k)
    have hw_sq : ∑ j : Fin m.dim, ∑ k : Fin m.dim, ‖w j k‖ ^ 2 = 1 := by
      have hterm : ∀ j k : Fin m.dim, ‖w j k‖ ^ 2 = (S⁻¹) ^ 2 * ‖c j k‖ ^ 2 := fun j k ↦ by
        simp [w, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum, ← hS_sq]
      rw [← mul_pow, inv_mul_cancel₀ hS_pos.ne', one_pow]
    have hpair : ∑ j : Fin m.dim, ∑ k : Fin m.dim, w j k * c j k = (S : ℂ) := by
      have hterm : ∀ j k : Fin m.dim, w j k * c j k =
          ((S⁻¹ : ℝ) : ℂ) * ((‖c j k‖ ^ 2 : ℝ) : ℂ) := fun j k ↦ by
        dsimp only [w]
        rw [mul_assoc, Complex.conj_mul']
        push_cast
        rfl
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_cast : (∑ j : Fin m.dim, ∑ k : Fin m.dim, ((‖c j k‖ ^ 2 : ℝ) : ℂ)) =
          ((S ^ 2 : ℝ) : ℂ) := by
        rw [hS_sq]
        push_cast
        rfl
      rw [hsum_cast]
      have hreal : (S⁻¹ * S ^ 2 : ℝ) = S := by field_simp [hS_pos.ne']
      exact_mod_cast hreal
    have h_int_repr : (S : ℂ) = ∫ x : G,
        f x * (∑ j : Fin m.dim, ∑ k : Fin m.dim, w j k * ⟪m.rep x (e j), e k⟫_ℂ)
        ∂TauCeti.haarProb G := by
      rw [← hpair]
      have hint_jk : ∀ j k : Fin m.dim,
          Integrable (fun x : G ↦ w j k * (f x * ⟪m.rep x (e j), e k⟫_ℂ)) (TauCeti.haarProb G) :=
        fun j k ↦ by
          have hmc : Continuous fun x : G ↦ ⟪m.rep x (e j), e k⟫_ℂ :=
            (m.continuous_rep.clm_apply continuous_const).inner continuous_const
          refine ((hf.norm.const_mul (‖w j k‖ * (‖e j‖ * ‖e k‖))).mono'
            (aestronglyMeasurable_const.mul (hf.aestronglyMeasurable.mul hmc.aestronglyMeasurable))
            (Eventually.of_forall fun x ↦ ?_))
          have hinner_le : ‖⟪m.rep x (e j), e k⟫_ℂ‖ ≤ ‖e j‖ * ‖e k‖ := by
            calc ‖⟪m.rep x (e j), e k⟫_ℂ‖ ≤ ‖m.rep x (e j)‖ * ‖e k‖ := norm_inner_le_norm _ _
              _ = ‖e j‖ * ‖e k‖ := by rw [m.isUnitary.norm_map]
          have hmul1 : ‖w j k * (f x * ⟪m.rep x (e j), e k⟫_ℂ)‖ =
              ‖w j k‖ * (‖f x‖ * ‖⟪m.rep x (e j), e k⟫_ℂ‖) := by
            simp only [norm_mul]
          calc ‖w j k * (f x * ⟪m.rep x (e j), e k⟫_ℂ)‖
              = ‖w j k‖ * (‖f x‖ * ‖⟪m.rep x (e j), e k⟫_ℂ‖) := hmul1
            _ ≤ ‖w j k‖ * (‖f x‖ * (‖e j‖ * ‖e k‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner_le (norm_nonneg _))
                  (norm_nonneg _)
            _ = ‖w j k‖ * (‖e j‖ * ‖e k‖) * ‖f x‖ := by ring
      have hfn : (fun x : G ↦
          f x * (∑ j : Fin m.dim, ∑ k : Fin m.dim, w j k * ⟪m.rep x (e j), e k⟫_ℂ)) =
          fun x : G ↦ ∑ j : Fin m.dim, ∑ k : Fin m.dim,
            w j k * (f x * ⟪m.rep x (e j), e k⟫_ℂ) := by
        ext x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfn, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, ← m.inner_fourierOp_right hf (e j) (e k)]
    have h_kernel_bound : ∀ x : G,
        ‖∑ j : Fin m.dim, ∑ k : Fin m.dim, w j k * ⟪m.rep x (e j), e k⟫_ℂ‖ ≤
          Real.sqrt m.dim := fun x ↦ by
      have hsq_le :
          ‖∑ j : Fin m.dim, ∑ k : Fin m.dim, w j k * ⟪m.rep x (e j), e k⟫_ℂ‖ ^ 2 ≤
            (m.dim : ℝ) := by
        calc ‖∑ j : Fin m.dim, ∑ k : Fin m.dim, w j k * ⟪m.rep x (e j), e k⟫_ℂ‖ ^ 2
            ≤ (∑ j : Fin m.dim, ‖∑ k : Fin m.dim, w j k * ⟪m.rep x (e j), e k⟫_ℂ‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (∑ j : Fin m.dim, ∑ k : Fin m.dim, ‖w j k‖ * ‖⟪m.rep x (e j), e k⟫_ℂ‖) ^ 2 := by
              refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_ 2
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le)
          _ = (∑ p : Fin m.dim × Fin m.dim,
                ‖w p.1 p.2‖ * ‖⟪m.rep x (e p.1), e p.2⟫_ℂ‖) ^ 2 := by
              rw [Fintype.sum_prod_type]
          _ ≤ (∑ p : Fin m.dim × Fin m.dim, ‖w p.1 p.2‖ ^ 2) *
                (∑ p : Fin m.dim × Fin m.dim, ‖⟪m.rep x (e p.1), e p.2⟫_ℂ‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = 1 * (∑ j : Fin m.dim, ∑ k : Fin m.dim, ‖⟪m.rep x (e j), e k⟫_ℂ‖ ^ 2) := by
              rw [Fintype.sum_prod_type, hw_sq, Fintype.sum_prod_type]
          _ = ∑ j : Fin m.dim, ‖m.rep x (e j)‖ ^ 2 := by
              rw [one_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hparseval := e.sum_sq_norm_inner_right (m.rep x (e j))
              have hsymm : ∀ k : Fin m.dim,
                  ‖⟪m.rep x (e j), e k⟫_ℂ‖ ^ 2 = ‖⟪e k, m.rep x (e j)⟫_ℂ‖ ^ 2 := fun k ↦ by
                rw [← inner_conj_symm (e k) (m.rep x (e j)), RCLike.norm_conj]
              simp_rw [hsymm]
              exact hparseval
          _ = (m.dim : ℝ) := by
              simp [m.isUnitary.norm_map, e.orthonormal.1]
      exact Real.le_sqrt_of_sq_le hsq_le
    calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
      _ = ‖∫ x : G, f x * (∑ j : Fin m.dim, ∑ k : Fin m.dim,
            w j k * ⟪m.rep x (e j), e k⟫_ℂ) ∂TauCeti.haarProb G‖ := by rw [← h_int_repr]
      _ ≤ ∫ x : G, ‖f x * (∑ j : Fin m.dim, ∑ k : Fin m.dim,
            w j k * ⟪m.rep x (e j), e k⟫_ℂ)‖ ∂TauCeti.haarProb G :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : G, Real.sqrt m.dim * ‖f x‖ ∂TauCeti.haarProb G := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hf.norm.const_mul _) (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (h_kernel_bound x) (norm_nonneg _)
      _ = Real.sqrt m.dim * ∫ x, ‖f x‖ ∂TauCeti.haarProb G := integral_const_mul _ _

/-- **Hausdorff–Young inequality (`\eqref{eq30}`)**: for any $f \in L^1(G)$,
$\widehat{f} \in \ell^\infty(\widehat{G})$ and $\|\widehat{f}\|_{\ell^\infty(\widehat{G})} \le
\|f\|_{L^1(G)}$. -/
theorem memDualLInf_fourierOp {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    {f : G → ℂ} (hf : Integrable f (TauCeti.haarProb G)) :
    MemDualLInf models (fun i ↦ (models i).fourierOp f) := by
  refine ⟨∫ x, ‖f x‖ ∂TauCeti.haarProb G, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  have hd_pos : (0 : ℝ) < ((models i).dim : ℝ) := Nat.cast_pos.mpr (models i).dim_pos
  have hpow : ((models i).dim : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (models i).dim)⁻¹ := by
    rw [Real.rpow_neg hd_pos.le, Real.sqrt_eq_rpow]
  rw [hpow]
  calc (Real.sqrt (models i).dim)⁻¹ * ((models i).fourierOp f).hilbertSchmidtNorm
      ≤ (Real.sqrt (models i).dim)⁻¹ *
          (Real.sqrt (models i).dim * ∫ x, ‖f x‖ ∂TauCeti.haarProb G) :=
        mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_fourierOp_le (models i) hf)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ∫ x, ‖f x‖ ∂TauCeti.haarProb G := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne', one_mul]

/-- **Hausdorff–Young norm bound (`\eqref{eq30}`)**:
$$\|\widehat{f}\|_{\ell^\infty(\widehat{G})} \le \|f\|_{L^1(G)}.$$ -/
theorem dualLInfNorm_fourierOp_le {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {f : G → ℂ} (hf : Integrable f (TauCeti.haarProb G)) :
    dualLInfNorm models (fun i ↦ (models i).fourierOp f) ≤
      ∫ x, ‖f x‖ ∂TauCeti.haarProb G := by
  have : Nonempty ι := h.nonempty
  obtain ⟨B, hB⟩ := memDualLInf_fourierOp models hf
  -- Use the explicit L¹ upper bound proved in `memDualLInf_fourierOp`.
  refine ciSup_le fun i ↦ ?_
  have hd_pos : (0 : ℝ) < ((models i).dim : ℝ) := Nat.cast_pos.mpr (models i).dim_pos
  have hpow : ((models i).dim : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (models i).dim)⁻¹ := by
    rw [Real.rpow_neg hd_pos.le, Real.sqrt_eq_rpow]
  rw [hpow]
  calc (Real.sqrt (models i).dim)⁻¹ * ((models i).fourierOp f).hilbertSchmidtNorm
      ≤ (Real.sqrt (models i).dim)⁻¹ *
          (Real.sqrt (models i).dim * ∫ x, ‖f x‖ ∂TauCeti.haarProb G) :=
        mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_fourierOp_le (models i) hf)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ∫ x, ‖f x‖ ∂TauCeti.haarProb G := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne', one_mul]

end DualLInf

/-! ### 2. Spectral Sobolev Spaces $H_{\mathcal{L}}^s(G)$ and Fractional Laplacian -/

section SpectralSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- Summability condition defining $f \in H_{\mathcal{L}}^s(G)$ (`\eqref{sob}`):
$$\sum_{i \in \iota} d_i (\lambda_i^2)^s \|\widehat{f}(i)\|_{\mathrm{HS}}^2 < +\infty.$$ -/
def MemSpectralSobolev (_hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) : Prop :=
  Summable fun i : ι ↦ ((models i).dim : ℝ) *
    (laplaceEigenvalue (I := I) (models i)) ^ s *
    ((models i).fourierOp f).hilbertSchmidtNorm ^ 2

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] in
lemma memSpectralSobolev_def (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    MemSpectralSobolev hbi models s f =
      Summable fun i : ι ↦ ((models i).dim : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ s *
        ((models i).fourierOp f).hilbertSchmidtNorm ^ 2 := rfl

/-- Homogeneous spectral Sobolev seminorm $\|(-\mathcal{L})^{s/2} f\|_{L^2(G)}$ (`\eqref{sob}`). -/
noncomputable def spectralHomogeneousNorm (_hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) : ℝ :=
  Real.sqrt (∑' i : ι, ((models i).dim : ℝ) *
    (laplaceEigenvalue (I := I) (models i)) ^ s *
    ((models i).fourierOp f).hilbertSchmidtNorm ^ 2)

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] in
lemma spectralHomogeneousNorm_def (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    spectralHomogeneousNorm hbi models s f =
      Real.sqrt (∑' i : ι, ((models i).dim : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ s *
        ((models i).fourierOp f).hilbertSchmidtNorm ^ 2) := rfl

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] in
theorem spectralHomogeneousNorm_nonneg (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    0 ≤ spectralHomogeneousNorm hbi models s f :=
  Real.sqrt_nonneg _

theorem spectralHomogeneousNorm_sq [I.Boundaryless]
    (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    spectralHomogeneousNorm hbi models s f ^ 2 =
      ∑' i : ι, ((models i).dim : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ s *
        ((models i).fourierOp f).hilbertSchmidtNorm ^ 2 := by
  rw [spectralHomogeneousNorm_def, Real.sq_sqrt]
  refine tsum_nonneg fun i ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)) (sq_nonneg _)

/-- Inhomogeneous spectral Sobolev norm (`\eqref{sob}`):
$$\|f\|_{H_{\mathcal{L}}^s(G)} := \|f\|_{L^2(G)} + \|(-\mathcal{L})^{s/2} f\|_{L^2(G)}.$$ -/
noncomputable def spectralSobolevNorm (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) : ℝ :=
  ‖f‖ + spectralHomogeneousNorm hbi models s f

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] in
lemma spectralSobolevNorm_def (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    spectralSobolevNorm hbi models s f =
      ‖f‖ + spectralHomogeneousNorm hbi models s f := rfl

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] in
theorem spectralSobolevNorm_nonneg (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    0 ≤ spectralSobolevNorm hbi models s f :=
  add_nonneg (norm_nonneg f) (spectralHomogeneousNorm_nonneg hbi models s f)

section HilbertStructure

variable [I.Boundaryless]

/-- Peter–Weyl isometric isomorphism between $L^2(G)$ and the weighted $\ell^2$ space of
representation matrices. -/
noncomputable def traceEquiv {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) :
    Lp ℂ 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ]
      lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 :=
  (TauCeti.invLpₗᵢ ℂ).trans (TauCeti.peterWeylTraceEquiv h)

private lemma norm_sq_traceEquiv_fiber {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (f : Lp ℂ 2 (TauCeti.haarProb G)) (i : ι) :
    ‖traceEquiv h f i‖ ^ 2 =
      ((models i).dim : ℝ) * ((models i).fourierOp f).hilbertSchmidtNorm ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    sq_hilbertSchmidtNorm_eq_sum_basis (models i).basis ((models i).fourierOp f),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖(traceEquiv h f i).ofLp (j, k)‖ ^ 2 = _
  have heq := TauCeti.peterWeylTraceEquiv_invLp_apply_eq_fourierOp h f i j k
  change (traceEquiv h f i).ofLp (j, k) = _ at heq
  rw [heq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Weighted Peter–Weyl trace sequence in $\ell^2$ representing $(-\mathcal{L})^{s/2} f$. -/
noncomputable def weightedTraceVec (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (s : ℝ)
    {f : Lp ℂ 2 (TauCeti.haarProb G)} (hf : MemSpectralSobolev hbi models s f) :
    lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 :=
  ⟨fun i ↦ (((laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ) • traceEquiv h f i, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine hf.congr fun i ↦ ?_
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _),
      mul_pow, ← Real.rpow_natCast (laplaceEigenvalue (I := I) (models i) ^ (s / 2)) 2,
      ← Real.rpow_mul (laplaceEigenvalue_nonneg hbi _),
      norm_sq_traceEquiv_fiber h f i]
    have hexp : s / 2 * (2 : ℕ) = s := by norm_num
    rw [hexp]
    ring⟩

private lemma norm_weightedTraceVec (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (s : ℝ)
    {f : Lp ℂ 2 (TauCeti.haarProb G)} (hf : MemSpectralSobolev hbi models s f) :
    ‖weightedTraceVec hbi h s hf‖ = spectralHomogeneousNorm hbi models s f := by
  have hsq : ‖weightedTraceVec hbi h s hf‖ ^ 2 = spectralHomogeneousNorm hbi models s f ^ 2 := by
    have ht := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (weightedTraceVec hbi h s hf)).tsum_eq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ht
    rw [← ht, spectralHomogeneousNorm_sq hbi models s f]
    refine tsum_congr fun i ↦ ?_
    change ‖(((laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ) •
      traceEquiv h f i‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _),
      mul_pow, ← Real.rpow_natCast (laplaceEigenvalue (I := I) (models i) ^ (s / 2)) 2,
      ← Real.rpow_mul (laplaceEigenvalue_nonneg hbi _),
      norm_sq_traceEquiv_fiber h f i]
    have hexp : s / 2 * (2 : ℕ) = s := by norm_num
    rw [hexp]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (spectralHomogeneousNorm_nonneg hbi models s f)).mp hsq

/-- Skeleton-independent weighted Fourier matrix sequence in $\ell^2$ used to establish the
Banach space structure on $H_{\mathcal{L}}^s(G)$ for arbitrary `models`. -/
private noncomputable def weightedFourierVec (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G} (s : ℝ)
    {f : Lp ℂ 2 (TauCeti.haarProb G)} (hf : MemSpectralSobolev hbi models s f) :
    lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 :=
  ⟨fun i ↦ WithLp.toLp 2 fun p : Fin (models i).dim × Fin (models i).dim ↦
      (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
        ⟪(models i).basis p.1, (models i).fourierOp f ((models i).basis p.2)⟫_ℂ, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine hf.congr fun i ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      sq_hilbertSchmidtNorm_eq_sum_basis (models i).basis ((models i).fourierOp f),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WithLp.ofLp_toLp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)),
      mul_pow, mul_pow,
      ← Real.rpow_natCast (((models i).dim : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_natCast (laplaceEigenvalue (I := I) (models i) ^ (s / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (laplaceEigenvalue_nonneg hbi _)]
    have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    have h2 : s / 2 * (2 : ℕ) = s := by norm_num
    rw [h1, h2, Real.rpow_one]⟩

private lemma norm_weightedFourierVec (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G} (s : ℝ)
    {f : Lp ℂ 2 (TauCeti.haarProb G)} (hf : MemSpectralSobolev hbi models s f) :
    ‖weightedFourierVec hbi s hf‖ = spectralHomogeneousNorm hbi models s f := by
  have hsq : ‖weightedFourierVec hbi s hf‖ ^ 2 = spectralHomogeneousNorm hbi models s f ^ 2 := by
    have ht := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (weightedFourierVec hbi s hf)).tsum_eq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ht
    rw [← ht, spectralHomogeneousNorm_sq hbi models s f]
    refine tsum_congr fun i ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      sq_hilbertSchmidtNorm_eq_sum_basis (models i).basis ((models i).fourierOp f),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖(WithLp.toLp 2 fun p : Fin (models i).dim × Fin (models i).dim ↦
      (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
        ⟪(models i).basis p.1, (models i).fourierOp f ((models i).basis p.2)⟫_ℂ).ofLp
      (j, k)‖ ^ 2 = _
    rw [WithLp.ofLp_toLp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)),
      mul_pow, mul_pow,
      ← Real.rpow_natCast (((models i).dim : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_natCast (laplaceEigenvalue (I := I) (models i) ^ (s / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (laplaceEigenvalue_nonneg hbi _)]
    have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    have h2 : s / 2 * (2 : ℕ) = s := by norm_num
    rw [h1, h2, Real.rpow_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (spectralHomogeneousNorm_nonneg hbi models s f)).mp hsq

private lemma hilbertSchmidtNorm_add_le_of_basis {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (S T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  let u : EuclideanSpace ℂ (Fin d × Fin d) :=
    WithLp.toLp 2 fun p : Fin d × Fin d ↦ ⟪e p.1, S (e p.2)⟫_ℂ
  let v : EuclideanSpace ℂ (Fin d × Fin d) :=
    WithLp.toLp 2 fun p : Fin d × Fin d ↦ ⟪e p.1, T (e p.2)⟫_ℂ
  have hu : ‖u‖ = S.hilbertSchmidtNorm := by
    refine (sq_eq_sq₀ (norm_nonneg _) S.hilbertSchmidtNorm_nonneg).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sq_hilbertSchmidtNorm_eq_sum_basis e S]
  have hv : ‖v‖ = T.hilbertSchmidtNorm := by
    refine (sq_eq_sq₀ (norm_nonneg _) T.hilbertSchmidtNorm_nonneg).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sq_hilbertSchmidtNorm_eq_sum_basis e T]
  have huv : ‖u + v‖ = (S + T).hilbertSchmidtNorm := by
    refine (sq_eq_sq₀ (norm_nonneg _) (S + T).hilbertSchmidtNorm_nonneg).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      sq_hilbertSchmidtNorm_eq_sum_basis e (S + T)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hadd : (u + v).ofLp (j, k) = ⟪e j, (S + T) (e k)⟫_ℂ := by
      change ⟪e j, S (e k)⟫_ℂ + ⟪e j, T (e k)⟫_ℂ = ⟪e j, (S + T) (e k)⟫_ℂ
      rw [add_apply, inner_add_right]
    rw [hadd]
  rw [← hu, ← hv, ← huv]
  exact norm_add_le u v

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] [I.Boundaryless] in
/-- Membership `MemSpectralSobolev` is closed under addition, scalar multiplication, and zero. -/
theorem memSpectralSobolev_zero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ) :
    MemSpectralSobolev hbi models s 0 := by
  have h0 : ∀ i : ι, ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
      ((models i).fourierOp (0 : Lp ℂ 2 (TauCeti.haarProb G))).hilbertSchmidtNorm ^ 2 = 0 := by
    intro i
    rw [(models i).fourierOp_congr_ae (Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G)),
      (models i).fourierOp_zero, ContinuousLinearMap.hilbertSchmidtNorm_zero]
    simp
  simp only [MemSpectralSobolev, h0]
  exact summable_zero

theorem memSpectralSobolev_add (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    {f g : Lp ℂ 2 (TauCeti.haarProb G)}
    (hf : MemSpectralSobolev hbi models s f) (hg : MemSpectralSobolev hbi models s g) :
    MemSpectralSobolev hbi models s (f + g) := by
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)) (sq_nonneg _))
    (fun i ↦ ?_) ((hf.add hg).mul_left 2)
  have hfour :=
    ((models i).fourierOp_congr_ae (Lp.coeFn_add f g)).trans
      ((models i).fourierOp_add ((Lp.memLp f).integrable one_le_two)
        ((Lp.memLp g).integrable one_le_two))
  have hnorm_le : ((models i).fourierOp ↑↑(f + g)).hilbertSchmidtNorm ≤
      ((models i).fourierOp f).hilbertSchmidtNorm +
        ((models i).fourierOp g).hilbertSchmidtNorm := by
    rw [hfour]
    exact hilbertSchmidtNorm_add_le_of_basis (models i).basis _ _
  have hsq : ((models i).fourierOp ↑↑(f + g)).hilbertSchmidtNorm ^ 2 ≤
      2 * (((models i).fourierOp f).hilbertSchmidtNorm ^ 2 +
        ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by
    calc ((models i).fourierOp ↑↑(f + g)).hilbertSchmidtNorm ^ 2
        ≤ (((models i).fourierOp f).hilbertSchmidtNorm +
            ((models i).fourierOp g).hilbertSchmidtNorm) ^ 2 :=
          pow_le_pow_left₀ ((models i).fourierOp ↑↑(f + g)).hilbertSchmidtNorm_nonneg hnorm_le 2
      _ ≤ 2 * (((models i).fourierOp f).hilbertSchmidtNorm ^ 2 +
            ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by
          nlinarith [sq_nonneg (((models i).fourierOp f).hilbertSchmidtNorm -
            ((models i).fourierOp g).hilbertSchmidtNorm)]
  calc ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
        ((models i).fourierOp ↑↑(f + g)).hilbertSchmidtNorm ^ 2
      ≤ ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
          (2 * (((models i).fourierOp f).hilbertSchmidtNorm ^ 2 +
            ((models i).fourierOp g).hilbertSchmidtNorm ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (Nat.cast_nonneg _)
          (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _))
    _ = 2 * (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
          ((models i).fourierOp f).hilbertSchmidtNorm ^ 2 +
        ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
          ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by ring

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] [I.Boundaryless] in
theorem memSpectralSobolev_smul (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ) (c : ℂ)
    {f : Lp ℂ 2 (TauCeti.haarProb G)} (hf : MemSpectralSobolev hbi models s f) :
    MemSpectralSobolev hbi models s (c • f) := by
  refine (hf.mul_left (‖c‖ ^ 2)).congr fun i ↦ ?_
  have hfour :=
    ((models i).fourierOp_congr_ae (Lp.coeFn_smul c f)).trans ((models i).fourierOp_smul c f)
  change ‖c‖ ^ 2 * _ = ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
    ((models i).fourierOp ↑↑(c • f)).hilbertSchmidtNorm ^ 2
  rw [hfour, ContinuousLinearMap.hilbertSchmidtNorm_smul]
  ring

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] [I.Boundaryless] in
theorem memSpectralSobolev_neg (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ)
    {f : Lp ℂ 2 (TauCeti.haarProb G)} (hf : MemSpectralSobolev hbi models s f) :
    MemSpectralSobolev hbi models s (-f) := by
  simpa using memSpectralSobolev_smul hbi models s (-1 : ℂ) hf

/-- The spectral Sobolev space $H_{\mathcal{L}}^s(G)$ (`\eqref{sob}`) as a normed vector space
with norm $\|u\|_{H_{\mathcal{L}}^s(G)} = \|u\|_{L^2(G)} + \|(-\mathcal{L})^{s/2} u\|_{L^2(G)}$. -/
@[ext]
structure SpectralSobolevH (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (s : ℝ) where
  /-- Underlying element of $L^2(G)$. -/
  val : Lp ℂ 2 (TauCeti.haarProb G)
  /-- Finite $H_{\mathcal{L}}^s(G)$ energy condition. -/
  prop : MemSpectralSobolev hbi models s val

namespace SpectralSobolevH

variable {hbi : IsBiInvariantMetric I G} {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
  {s : ℝ}

noncomputable instance : Zero (SpectralSobolevH hbi models s) :=
  ⟨⟨0, memSpectralSobolev_zero hbi models s⟩⟩

noncomputable instance : Add (SpectralSobolevH hbi models s) :=
  ⟨fun u v ↦ ⟨u.val + v.val, memSpectralSobolev_add hbi models s u.prop v.prop⟩⟩

noncomputable instance : Neg (SpectralSobolevH hbi models s) :=
  ⟨fun u ↦ ⟨-u.val, memSpectralSobolev_neg hbi models s u.prop⟩⟩

noncomputable instance : Sub (SpectralSobolevH hbi models s) :=
  ⟨fun u v ↦ ⟨u.val - v.val, by
    rw [sub_eq_add_neg]
    exact memSpectralSobolev_add hbi models s u.prop (memSpectralSobolev_neg hbi models s v.prop)⟩⟩

noncomputable instance : SMul ℂ (SpectralSobolevH hbi models s) :=
  ⟨fun c u ↦ ⟨c • u.val, memSpectralSobolev_smul hbi models s c u.prop⟩⟩

private lemma real_smul_lp_eq_complex_smul (r : ℝ) (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    (r : ℂ) • f = r • f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (r : ℂ) f, Lp.coeFn_smul r f] with x hx1 hx2
  rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

noncomputable instance : SMul ℝ (SpectralSobolevH hbi models s) :=
  ⟨fun r u ↦ ⟨r • u.val, by
    rw [← real_smul_lp_eq_complex_smul]
    exact memSpectralSobolev_smul hbi models s (r : ℂ) u.prop⟩⟩

noncomputable instance : AddCommGroup (SpectralSobolevH hbi models s) where
  add_assoc a b c := SpectralSobolevH.ext (add_assoc a.val b.val c.val)
  zero_add a := SpectralSobolevH.ext (zero_add a.val)
  add_zero a := SpectralSobolevH.ext (add_zero a.val)
  nsmul n a := (n : ℂ) • a
  nsmul_zero a := SpectralSobolevH.ext (by change ((0 : ℕ) : ℂ) • a.val = 0; simp)
  nsmul_succ n a := SpectralSobolevH.ext (by
    change ((n + 1 : ℕ) : ℂ) • a.val = ((n : ℕ) : ℂ) • a.val + a.val
    push_cast
    rw [add_smul, one_smul])
  zsmul z a := (z : ℂ) • a
  zsmul_zero' a := SpectralSobolevH.ext (by change ((0 : ℤ) : ℂ) • a.val = 0; simp)
  zsmul_succ' n a := SpectralSobolevH.ext (by
    change (((n + 1 : ℕ) : ℤ) : ℂ) • a.val = (((n : ℕ) : ℤ) : ℂ) • a.val + a.val
    push_cast
    rw [add_smul, one_smul])
  zsmul_neg' n a := SpectralSobolevH.ext (by
    change ((Int.negSucc n : ℤ) : ℂ) • a.val = -((((n + 1 : ℕ) : ℤ) : ℂ) • a.val)
    push_cast
    rw [neg_smul])
  neg_add_cancel a := SpectralSobolevH.ext (neg_add_cancel a.val)
  add_comm a b := SpectralSobolevH.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := SpectralSobolevH.ext (sub_eq_add_neg a.val b.val)

noncomputable instance : Module ℂ (SpectralSobolevH hbi models s) where
  one_smul a := SpectralSobolevH.ext (one_smul ℂ a.val)
  mul_smul c d a := SpectralSobolevH.ext (mul_smul c d a.val)
  smul_zero c := SpectralSobolevH.ext (smul_zero c)
  smul_add c a b := SpectralSobolevH.ext (smul_add c a.val b.val)
  add_smul c d a := SpectralSobolevH.ext (add_smul c d a.val)
  zero_smul a := SpectralSobolevH.ext (zero_smul ℂ a.val)

noncomputable instance : Module ℝ (SpectralSobolevH hbi models s) where
  one_smul a := SpectralSobolevH.ext (one_smul ℝ a.val)
  mul_smul c d a := SpectralSobolevH.ext (mul_smul c d a.val)
  smul_zero c := SpectralSobolevH.ext (smul_zero c)
  smul_add c a b := SpectralSobolevH.ext (smul_add c a.val b.val)
  add_smul c d a := SpectralSobolevH.ext (add_smul c d a.val)
  zero_smul a := SpectralSobolevH.ext (zero_smul ℝ a.val)

noncomputable instance : Norm (SpectralSobolevH hbi models s) :=
  ⟨fun u ↦ spectralSobolevNorm hbi models s u.val⟩

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] [I.Boundaryless] in
lemma norm_def (u : SpectralSobolevH hbi models s) :
    ‖u‖ = spectralSobolevNorm hbi models s u.val := rfl

/-- `NormedSpace.Core ℂ` structure on $H_{\mathcal{L}}^s(G)$. -/
theorem normedCore : NormedSpace.Core ℂ (SpectralSobolevH hbi models s) where
  norm_nonneg u := spectralSobolevNorm_nonneg hbi models s u.val
  norm_smul c u := by
    rw [norm_def, spectralSobolevNorm_def, norm_def, spectralSobolevNorm_def,
      ← norm_weightedFourierVec hbi s (c • u).prop,
      ← norm_weightedFourierVec hbi s u.prop]
    have hcval : (c • u).val = c • u.val := rfl
    have hwt : weightedFourierVec hbi s (c • u).prop =
        c • weightedFourierVec hbi s u.prop := by
      apply lp.ext
      ext i : 1
      apply PiLp.ext
      intro p
      change (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
          ⟪(models i).basis p.1, (models i).fourierOp (c • u).val ((models i).basis p.2)⟫_ℂ =
        c • (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ) *
          ⟪(models i).basis p.1, (models i).fourierOp u.val ((models i).basis p.2)⟫_ℂ)
      have hfour : (models i).fourierOp (c • u).val = c • (models i).fourierOp u.val := by
        rw [hcval]
        exact ((models i).fourierOp_congr_ae (Lp.coeFn_smul c u.val)).trans
          ((models i).fourierOp_smul c u.val)
      rw [hfour, smul_apply, inner_smul_right, smul_eq_mul]
      ring
    rw [hwt]
    change ‖c • u.val‖ + ‖c • weightedFourierVec hbi s u.prop‖ =
      ‖c‖ * (‖u.val‖ + ‖weightedFourierVec hbi s u.prop‖)
    rw [norm_smul, norm_smul, mul_add]
  norm_triangle u v := by
    rw [norm_def, spectralSobolevNorm_def, norm_def, spectralSobolevNorm_def,
      norm_def, spectralSobolevNorm_def]
    have hadd_val : (u + v).val = u.val + v.val := rfl
    have hwt : weightedFourierVec hbi s (u + v).prop =
        weightedFourierVec hbi s u.prop + weightedFourierVec hbi s v.prop := by
      apply lp.ext
      ext i : 1
      apply PiLp.ext
      intro p
      change (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
          ⟪(models i).basis p.1, (models i).fourierOp (u + v).val ((models i).basis p.2)⟫_ℂ =
        (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
          ⟪(models i).basis p.1, (models i).fourierOp u.val ((models i).basis p.2)⟫_ℂ +
        (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
          ⟪(models i).basis p.1, (models i).fourierOp v.val ((models i).basis p.2)⟫_ℂ
      have hfour : (models i).fourierOp (u + v).val =
          (models i).fourierOp u.val + (models i).fourierOp v.val := by
        rw [hadd_val]
        exact ((models i).fourierOp_congr_ae (Lp.coeFn_add u.val v.val)).trans
          ((models i).fourierOp_add ((Lp.memLp u.val).integrable one_le_two)
            ((Lp.memLp v.val).integrable one_le_two))
      rw [hfour, add_apply, inner_add_right, mul_add]
    have hhom : spectralHomogeneousNorm hbi models s (u + v).val ≤
        spectralHomogeneousNorm hbi models s u.val +
          spectralHomogeneousNorm hbi models s v.val := by
      rw [← norm_weightedFourierVec hbi s (u + v).prop,
        ← norm_weightedFourierVec hbi s u.prop,
        ← norm_weightedFourierVec hbi s v.prop, hwt]
      exact norm_add_le _ _
    rw [hadd_val] at hhom ⊢
    linarith [norm_add_le u.val v.val]
  norm_eq_zero_iff u := by
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rw [norm_def, spectralSobolevNorm_def] at hu
      have hval0 : ‖u.val‖ = 0 := by
        linarith [norm_nonneg u.val, spectralHomogeneousNorm_nonneg hbi models s u.val]
      exact SpectralSobolevH.ext (norm_eq_zero.mp hval0)
    · rw [hu, norm_def, spectralSobolevNorm_def]
      have hz : ((0 : SpectralSobolevH hbi models s)).val = 0 := rfl
      rw [hz, norm_zero, spectralHomogeneousNorm_def]
      have h0 : ∀ i : ι, ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ s *
          ((models i).fourierOp (0 : Lp ℂ 2 (TauCeti.haarProb G))).hilbertSchmidtNorm ^ 2 = 0 := by
        intro i
        rw [(models i).fourierOp_congr_ae (Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G)),
          (models i).fourierOp_zero, ContinuousLinearMap.hilbertSchmidtNorm_zero]
        simp
      simp_rw [h0]
      simp

noncomputable instance : NormedAddCommGroup (SpectralSobolevH hbi models s) :=
  NormedAddCommGroup.ofCore normedCore

noncomputable instance : NormedSpace ℂ (SpectralSobolevH hbi models s) :=
  NormedSpace.ofCore normedCore

noncomputable instance : NormedSpace ℝ (SpectralSobolevH hbi models s) where
  norm_smul_le r u := by
    have hr : (r • u : SpectralSobolevH hbi models s) = (r : ℂ) • u :=
      SpectralSobolevH.ext (real_smul_lp_eq_complex_smul r u.val).symm
    rw [hr, norm_smul, Complex.norm_real]

private lemma tendsto_inner_fourierOp_of_tendsto_Lp
    (m : TauCeti.IrrepModel ℂ G) (j k : Fin m.dim)
    {f : ℕ → Lp ℂ 2 (TauCeti.haarProb G)} {f₀ : Lp ℂ 2 (TauCeti.haarProb G)}
    (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n ↦ ⟪m.basis j, m.fourierOp (f n) (m.basis k)⟫_ℂ) atTop
      (𝓝 ⟪m.basis j, m.fourierOp f₀ (m.basis k)⟫_ℂ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using hf.const_mul (Real.sqrt m.dim))
  have hsub : m.fourierOp (f n) - m.fourierOp f₀ = m.fourierOp (↑↑(f n) - ↑↑f₀) :=
    ((m.fourierOp_sub ((Lp.memLp (f n)).integrable one_le_two)
      ((Lp.memLp f₀).integrable one_le_two)).symm)
  have h1 : ⟪m.basis j, m.fourierOp (f n) (m.basis k)⟫_ℂ -
      ⟪m.basis j, m.fourierOp f₀ (m.basis k)⟫_ℂ =
      ⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k)⟫_ℂ := by
    rw [← inner_sub_right, ← sub_apply, hsub,
      m.fourierOp_congr_ae (Lp.coeFn_sub (f n) f₀).symm]
  rw [h1]
  have h_inner_hs : ‖⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k)⟫_ℂ‖ ≤
      (m.fourierOp ↑↑(f n - f₀)).hilbertSchmidtNorm := by
    have hsq : ‖⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k)⟫_ℂ‖ ^ 2 ≤
        (m.fourierOp ↑↑(f n - f₀)).hilbertSchmidtNorm ^ 2 := by
      rw [sq_hilbertSchmidtNorm_eq_sum_basis m.basis]
      have hk_le : ‖⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k)⟫_ℂ‖ ^ 2 ≤
          ∑ k' : Fin m.dim, ‖⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k')⟫_ℂ‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun k' : Fin m.dim ↦
            ‖⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k')⟫_ℂ‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have hj_le :
          (∑ k' : Fin m.dim, ‖⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k')⟫_ℂ‖ ^ 2) ≤
          ∑ j' : Fin m.dim, ∑ k' : Fin m.dim,
            ‖⟪m.basis j', m.fourierOp ↑↑(f n - f₀) (m.basis k')⟫_ℂ‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun j' : Fin m.dim ↦ ∑ k' : Fin m.dim,
            ‖⟪m.basis j', m.fourierOp ↑↑(f n - f₀) (m.basis k')⟫_ℂ‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact hk_le.trans hj_le
    nlinarith [norm_nonneg ⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k)⟫_ℂ,
      (m.fourierOp ↑↑(f n - f₀)).hilbertSchmidtNorm_nonneg]
  have h_l1_l2 : ∫ x, ‖(f n - f₀) x‖ ∂TauCeti.haarProb G ≤ ‖f n - f₀‖ := by
    have hlp1 : eLpNorm (f n - f₀) 1 (TauCeti.haarProb G) ≤
        eLpNorm (f n - f₀) 2 (TauCeti.haarProb G) :=
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (f n - f₀))] at hlp1
    rw [Lp.norm_def, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (f n - f₀))]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top (f n - f₀)).ne hlp1
  calc ‖⟪m.basis j, m.fourierOp ↑↑(f n - f₀) (m.basis k)⟫_ℂ‖
      ≤ (m.fourierOp ↑↑(f n - f₀)).hilbertSchmidtNorm := h_inner_hs
    _ ≤ Real.sqrt m.dim * ∫ x, ‖(f n - f₀) x‖ ∂TauCeti.haarProb G :=
        hilbertSchmidtNorm_fourierOp_le m ((Lp.memLp (f n - f₀)).integrable one_le_two)
    _ ≤ Real.sqrt m.dim * ‖f n - f₀‖ :=
        mul_le_mul_of_nonneg_left h_l1_l2 (Real.sqrt_nonneg _)

/-- Completeness (Banach space structure) of $H_{\mathcal{L}}^s(G)$. -/
instance : CompleteSpace (SpectralSobolevH hbi models s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_val : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : ‖(u m).val - (u n).val‖ ≤ ‖u m - u n‖ := by
      rw [norm_def, spectralSobolevNorm_def]
      exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models s _)
    simp only [dist_eq_norm] at hN ⊢
    exact hle.trans_lt (hN m hm n hn)
  have hu_wt : CauchySeq (fun n ↦ weightedFourierVec hbi s (u n).prop) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff : weightedFourierVec hbi s (u m).prop - weightedFourierVec hbi s (u n).prop =
        weightedFourierVec hbi s (u m - u n).prop := by
      apply lp.ext
      ext i : 1
      apply PiLp.ext
      intro p
      change (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
          ⟪(models i).basis p.1, (models i).fourierOp (u m).val ((models i).basis p.2)⟫_ℂ -
        (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
          ⟪(models i).basis p.1, (models i).fourierOp (u n).val ((models i).basis p.2)⟫_ℂ =
        (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
          ⟪(models i).basis p.1, (models i).fourierOp (u m - u n).val ((models i).basis p.2)⟫_ℂ
      have hsub : (u m - u n).val = (u m).val - (u n).val := rfl
      have hfour : (models i).fourierOp (u m - u n).val =
          (models i).fourierOp (u m).val - (models i).fourierOp (u n).val := by
        rw [hsub]
        exact ((models i).fourierOp_congr_ae (Lp.coeFn_sub (u m).val (u n).val)).trans
          ((models i).fourierOp_sub ((Lp.memLp (u m).val).integrable one_le_two)
            ((Lp.memLp (u n).val).integrable one_le_two))
      rw [hfour, sub_apply, inner_sub_right, mul_sub]
    simp only [dist_eq_norm] at hN ⊢
    rw [hdiff, norm_weightedFourierVec]
    have hle : spectralHomogeneousNorm hbi models s (u m - u n).val ≤ ‖u m - u n‖ := by
      rw [norm_def, spectralSobolevNorm_def]
      exact le_add_of_nonneg_left (norm_nonneg _)
    exact hle.trans_lt (hN m hm n hn)
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hu_val
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hu_wt
  have hw_eq : ∀ (i : ι) (p : Fin (models i).dim × Fin (models i).dim),
      (w i).ofLp p = (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
        ⟪(models i).basis p.1, (models i).fourierOp f ((models i).basis p.2)⟫_ℂ := by
    intro i p
    have heval : Continuous (fun v : EuclideanSpace ℂ
        (Fin (models i).dim × Fin (models i).dim) ↦ v.ofLp p) :=
      PiLp.continuous_apply 2 _ p
    have hw_i : Tendsto (fun n ↦ weightedFourierVec hbi s (u n).prop i) atTop (𝓝 (w i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hw ⊢
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ lp.norm_apply_le_norm (by norm_num) (weightedFourierVec hbi s (u n).prop - w) i)
        hw
    have h1 : Tendsto (fun n ↦ (weightedFourierVec hbi s (u n).prop i).ofLp p) atTop
        (𝓝 ((w i).ofLp p)) :=
      heval.continuousAt.tendsto.comp hw_i
    have h2 : Tendsto (fun n ↦ (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
        ⟪(models i).basis p.1, (models i).fourierOp (u n).val ((models i).basis p.2)⟫_ℂ) atTop
        (𝓝 ((((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
          ⟪(models i).basis p.1, (models i).fourierOp f ((models i).basis p.2)⟫_ℂ)) :=
      tendsto_const_nhds.mul (tendsto_inner_fourierOp_of_tendsto_Lp (models i) p.1 p.2 hf)
    exact tendsto_nhds_unique h1 h2
  have hf_mem : MemSpectralSobolev hbi models s f := by
    have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp w)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hmem
    refine hmem.congr fun i ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      sq_hilbertSchmidtNorm_eq_sum_basis (models i).basis ((models i).fourierOp f),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hw_eq i (j, k), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (laplaceEigenvalue_nonneg hbi _) _)),
      mul_pow, mul_pow,
      ← Real.rpow_natCast (((models i).dim : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_natCast (laplaceEigenvalue (I := I) (models i) ^ (s / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (laplaceEigenvalue_nonneg hbi _)]
    have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    have h2 : s / 2 * (2 : ℕ) = s := by norm_num
    rw [h1, h2, Real.rpow_one]
  let u₀ : SpectralSobolevH hbi models s := ⟨f, hf_mem⟩
  refine ⟨u₀, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_eq : ∀ n, ‖u n - u₀‖ =
      ‖(u n).val - f‖ + ‖weightedFourierVec hbi s (u n).prop - w‖ := by
    intro n
    rw [norm_def, spectralSobolevNorm_def, ← norm_weightedFourierVec hbi s (u n - u₀).prop]
    congr 2
    apply lp.ext
    ext i : 1
    apply PiLp.ext
    intro p
    change (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
        ⟪(models i).basis p.1, (models i).fourierOp (u n - u₀).val ((models i).basis p.2)⟫_ℂ =
      (((((models i).dim : ℝ) ^ (1 / 2 : ℝ) *
        (laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ)) *
        ⟪(models i).basis p.1, (models i).fourierOp (u n).val ((models i).basis p.2)⟫_ℂ -
      (w i).ofLp p
    rw [hw_eq i p]
    have hsub : (u n - u₀).val = (u n).val - f := rfl
    have hfour : (models i).fourierOp (u n - u₀).val =
        (models i).fourierOp (u n).val - (models i).fourierOp f := by
      rw [hsub]
      exact ((models i).fourierOp_congr_ae (Lp.coeFn_sub (u n).val f)).trans
        ((models i).fourierOp_sub ((Lp.memLp (u n).val).integrable one_le_two)
          ((Lp.memLp f).integrable one_le_two))
    rw [hfour, sub_apply, inner_sub_right, mul_sub]
  simp_rw [h_eq]
  rw [← zero_add (0 : ℝ)]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hf).add (tendsto_iff_norm_sub_tendsto_zero.mp hw)

/-- The fractional Laplace–Beltrami operator $(-\mathcal{L})^{s/2} : H_{\mathcal{L}}^s(G) \to
L^2(G)$. -/
noncomputable def fractionalLaplacianSqrt (h : TauCeti.IsIrrepSkeleton models)
    (u : SpectralSobolevH hbi models s) : Lp ℂ 2 (TauCeti.haarProb G) :=
  (traceEquiv h).symm (weightedTraceVec hbi h s u.prop)

theorem norm_fractionalLaplacianSqrt (h : TauCeti.IsIrrepSkeleton models)
    (u : SpectralSobolevH hbi models s) :
    ‖fractionalLaplacianSqrt h u‖ = spectralHomogeneousNorm hbi models s u.val := by
  rw [fractionalLaplacianSqrt, LinearIsometryEquiv.norm_map, norm_weightedTraceVec]

theorem norm_eq_norm_val_add_norm_fractionalLaplacianSqrt (h : TauCeti.IsIrrepSkeleton models)
    (u : SpectralSobolevH hbi models s) :
    ‖u‖ = ‖u.val‖ + ‖fractionalLaplacianSqrt h u‖ := by
  rw [norm_def, spectralSobolevNorm_def, norm_fractionalLaplacianSqrt]

theorem fourierOp_fractionalLaplacianSqrt (h : TauCeti.IsIrrepSkeleton models)
    (u : SpectralSobolevH hbi models s) (i : ι) :
    (models i).fourierOp (fractionalLaplacianSqrt h u) =
      (((laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ) •
        (models i).fourierOp u.val := by
  have hd : (0 : ℝ) < (models i).dim := Nat.cast_pos.mpr (models i).dim_pos
  have hsqrt_ne : (Real.sqrt (models i).dim : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
  have hw := (models i).basis.sum_repr w
  have hv := (models i).basis.sum_repr v
  rw [← hw, ← hv]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  apply mul_left_cancel₀ hsqrt_ne
  have h1 := TauCeti.peterWeylTraceEquiv_invLp_apply_eq_fourierOp h
    (fractionalLaplacianSqrt h u) i j k
  have h2 := TauCeti.peterWeylTraceEquiv_invLp_apply_eq_fourierOp h u.val i j k
  change (traceEquiv h (fractionalLaplacianSqrt h u) i).ofLp (j, k) = _ at h1
  change (traceEquiv h u.val i).ofLp (j, k) = _ at h2
  rw [mul_left_comm, ← h1]
  have htr : traceEquiv h (fractionalLaplacianSqrt h u) i =
      weightedTraceVec hbi h s u.prop i := by
    simp [fractionalLaplacianSqrt]
  rw [htr]
  change (starRingEnd ℂ (((models i).basis.repr w).ofLp j)) *
      ((((laplaceEigenvalue (I := I) (models i)) ^ (s / 2) : ℝ) : ℂ) *
        (traceEquiv h u.val i).ofLp (j, k)) = _
  rw [h2]
  ring

theorem fractionalLaplacianSqrt_add (h : TauCeti.IsIrrepSkeleton models)
    (u v : SpectralSobolevH hbi models s) :
    fractionalLaplacianSqrt h (u + v) =
      fractionalLaplacianSqrt h u + fractionalLaplacianSqrt h v := by
  refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
  have hfour_lhs := fourierOp_fractionalLaplacianSqrt h (u + v) i
  have hfour_rhs :=
    ((models i).fourierOp_congr_ae
      (Lp.coeFn_add (fractionalLaplacianSqrt h u) (fractionalLaplacianSqrt h v))).trans
      ((models i).fourierOp_add
        ((Lp.memLp (fractionalLaplacianSqrt h u)).integrable one_le_two)
        ((Lp.memLp (fractionalLaplacianSqrt h v)).integrable one_le_two))
  have hsub : (u + v).val = u.val + v.val := rfl
  have hfour_uv : (models i).fourierOp (u + v).val =
      (models i).fourierOp u.val + (models i).fourierOp v.val := by
    rw [hsub]
    exact ((models i).fourierOp_congr_ae (Lp.coeFn_add u.val v.val)).trans
      ((models i).fourierOp_add ((Lp.memLp u.val).integrable one_le_two)
        ((Lp.memLp v.val).integrable one_le_two))
  rw [hfour_lhs, hfour_rhs, fourierOp_fractionalLaplacianSqrt, fourierOp_fractionalLaplacianSqrt,
    hfour_uv, smul_add]

theorem fractionalLaplacianSqrt_smul (h : TauCeti.IsIrrepSkeleton models)
    (c : ℂ) (u : SpectralSobolevH hbi models s) :
    fractionalLaplacianSqrt h (c • u) = c • fractionalLaplacianSqrt h u := by
  refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
  have hfour_rhs :=
    ((models i).fourierOp_congr_ae (Lp.coeFn_smul c (fractionalLaplacianSqrt h u))).trans
      ((models i).fourierOp_smul c (fractionalLaplacianSqrt h u))
  have hc : (c • u).val = c • u.val := rfl
  have hfour_cu : (models i).fourierOp (c • u).val = c • (models i).fourierOp u.val := by
    rw [hc]
    exact ((models i).fourierOp_congr_ae (Lp.coeFn_smul c u.val)).trans
      ((models i).fourierOp_smul c u.val)
  rw [fourierOp_fractionalLaplacianSqrt, hfour_rhs, fourierOp_fractionalLaplacianSqrt,
    hfour_cu, smul_comm]

theorem fractionalLaplacianSqrt_sub (h : TauCeti.IsIrrepSkeleton models)
    (u v : SpectralSobolevH hbi models s) :
    fractionalLaplacianSqrt h (u - v) =
      fractionalLaplacianSqrt h u - fractionalLaplacianSqrt h v := by
  have hsub : u - v = u + (-1 : ℂ) • v := by
    apply SpectralSobolevH.ext
    change u.val - v.val = u.val + (-1 : ℂ) • v.val
    simp [sub_eq_add_neg]
  rw [hsub, fractionalLaplacianSqrt_add, fractionalLaplacianSqrt_smul]
  simp [sub_eq_add_neg]

/-- Continuous linear map $(-\mathcal{L})^{s/2} : H_{\mathcal{L}}^s(G) \to L^2(G)$. -/
noncomputable def fractionalLaplacianSqrtCLM (h : TauCeti.IsIrrepSkeleton models) :
    SpectralSobolevH hbi models s →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  LinearMap.mkContinuous
    { toFun := fun u : SpectralSobolevH hbi models s ↦ fractionalLaplacianSqrt h u
      map_add' := fractionalLaplacianSqrt_add h
      map_smul' := fractionalLaplacianSqrt_smul h }
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_eq_norm_val_add_norm_fractionalLaplacianSqrt]
      exact le_add_of_nonneg_left (norm_nonneg _)

/-- Canonical bounded inclusion $H_{\mathcal{L}}^s(G) \hookrightarrow L^2(G)$. -/
noncomputable def valCLM :
    SpectralSobolevH hbi models s →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  LinearMap.mkContinuous
    { toFun := fun u : SpectralSobolevH hbi models s ↦ u.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_def, spectralSobolevNorm_def]
      exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models s u.val)

/-- Finite-support Fourier synthesis defines an element of $H_{\mathcal{L}}^s(G)$ for any $s$. -/
noncomputable def ofFourierSynthesis (h : TauCeti.IsIrrepSkeleton models)
    (S : Finset ι)
    (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    SpectralSobolevH hbi models s where
  val := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (TauCeti.fourierSynthesis models S F)
  prop := by
    classical
    refine (hasSum_sum_of_ne_finset_zero (s := S) fun i hi ↦ ?_).summable
    rw [(models i).fourierOp_congr_ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) _),
      TauCeti.fourierOp_fourierSynthesis h S F i, ite_eq_right_iff.mpr fun hmem ↦ (hi hmem).elim,
      ContinuousLinearMap.hilbertSchmidtNorm_zero]
    simp

omit [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)] [I.Boundaryless] in
@[simp]
theorem val_ofFourierSynthesis (h : TauCeti.IsIrrepSkeleton models)
    (S : Finset ι)
    (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    (ofFourierSynthesis (hbi := hbi) (s := s) h S F).val =
      ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (TauCeti.fourierSynthesis models S F) := rfl

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]
  [I.Boundaryless] in
/-- Smoothness of `TauCeti.fourierSynthesis models S F` on the Lie group $G$. -/
theorem contMDiff_fourierSynthesis (S : Finset ι)
    (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (TauCeti.fourierSynthesis models S F) := by
  have hfun : (TauCeti.fourierSynthesis models S F : G → ℂ) =
      fun x ↦ ∑ i ∈ S, ((models i).dim : ℂ) •
        ∑ k : Fin (models i).dim,
          starRingEnd ℂ
            ⟪(models i).rep x (F i ((models i).basis k)), (models i).basis k⟫_ℂ := by
    ext x
    rw [TauCeti.fourierSynthesis_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [LinearMap.trace_eq_sum_inner _ (models i).basis]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ⟪(models i).basis k, (models i).rep x (F i ((models i).basis k))⟫_ℂ = _
    rw [inner_conj_symm]
  rw [hfun]
  refine ContMDiff.sum fun i _ ↦ ?_
  have hsmul : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ ((models i).dim : ℂ) • z) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ ((models i).dim : ℂ)).restrictScalars ℝ).contDiff.contMDiff
  exact hsmul.comp
    (ContMDiff.sum fun k _ ↦
      Complex.conjCLE.contDiff.contMDiff.comp
        (IrrepModel.contMDiff_matrixCoeff (models i)
          (F i ((models i).basis k)) ((models i).basis k)))

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]
  [I.Boundaryless] in
private lemma tsum_ite_mem_eq_tsum_compl [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) :
    (∑' i : ι, if i ∈ S then (0 : ℝ) else a i) = ∑' i : {i : ι // i ∉ S}, a i.1 := by
  have hinj : Function.Injective (Subtype.val : {i : ι // i ∉ S} → ι) := Subtype.val_injective
  refine ((hinj.tsum_eq (f := fun i : ι ↦ if i ∈ S then (0 : ℝ) else a i) ?_).symm).trans ?_
  · intro i hi
    have hnot : i ∉ S := fun hmem ↦ hi (by simp [hmem])
    exact ⟨⟨i, hnot⟩, rfl⟩
  · exact tsum_congr fun i ↦ ite_eq_right (fun h ↦ (i.2 h).elim)

/-- Smooth finite Fourier truncations converge to $u$ in $H_{\mathcal{L}}^s(G)$. -/
theorem tendsto_ofFourierSynthesis_truncation (h : TauCeti.IsIrrepSkeleton models)
    (u : SpectralSobolevH hbi models s) :
    Tendsto (fun S : Finset ι ↦
      ofFourierSynthesis (hbi := hbi) (s := s) h S (fun i ↦ (models i).fourierOp u.val))
      atTop (𝓝 u) := by
  classical
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let a₀ : ι → ℝ := fun i ↦ ((models i).dim : ℝ) *
    ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2
  let a₁ : ι → ℝ := fun i ↦ ((models i).dim : ℝ) *
    (laplaceEigenvalue (I := I) (models i)) ^ s *
    ((models i).fourierOp u.val).hilbertSchmidtNorm ^ 2
  have ha₀ : Summable a₀ := TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h u.val
  have ha₁ : Summable a₁ := u.prop
  have htail₀ : Tendsto (fun S : Finset ι ↦ ∑' i : {i : ι // i ∉ S}, a₀ i.1) atTop (𝓝 0) :=
    tendsto_tsum_compl_atTop_zero a₀
  have htail₁ : Tendsto (fun S : Finset ι ↦ ∑' i : {i : ι // i ∉ S}, a₁ i.1) atTop (𝓝 0) :=
    tendsto_tsum_compl_atTop_zero a₁
  have hnorm_eq : ∀ S : Finset ι,
      ‖ofFourierSynthesis (hbi := hbi) (s := s) h S (fun i ↦ (models i).fourierOp u.val) - u‖ =
        Real.sqrt (∑' i : {i : ι // i ∉ S}, a₀ i.1) +
          Real.sqrt (∑' i : {i : ι // i ∉ S}, a₁ i.1) := by
    intro S
    let dS := ofFourierSynthesis (hbi := hbi) (s := s) h S (fun i ↦ (models i).fourierOp u.val) - u
    have hfour_dS : ∀ i : ι, (models i).fourierOp dS.val =
        if i ∈ S then 0 else -((models i).fourierOp u.val) := by
      intro i
      have hdval : dS.val =
          (ofFourierSynthesis (hbi := hbi) (s := s) h S
            (fun j ↦ (models j).fourierOp u.val)).val - u.val := rfl
      have hsub : (models i).fourierOp dS.val =
          (models i).fourierOp (ofFourierSynthesis (hbi := hbi) (s := s) h S
            (fun j ↦ (models j).fourierOp u.val)).val - (models i).fourierOp u.val := by
        rw [hdval]
        exact ((models i).fourierOp_congr_ae (Lp.coeFn_sub _ _)).trans
          ((models i).fourierOp_sub ((Lp.memLp _).integrable one_le_two)
            ((Lp.memLp _).integrable one_le_two))
      dsimp only [ofFourierSynthesis] at hsub
      rw [hsub, (models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) _),
        TauCeti.fourierOp_fourierSynthesis h]
      by_cases hi : i ∈ S <;> simp [hi]
    rw [norm_def, spectralSobolevNorm_def]
    congr 1
    · have hsq : ‖dS.val‖ ^ 2 = ∑' i : {i : ι // i ∉ S}, a₀ i.1 := by
        rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h dS.val]
        have hterm : ∀ i : ι, ((models i).dim : ℝ) *
            ((models i).fourierOp dS.val).hilbertSchmidtNorm ^ 2 =
            if i ∈ S then 0 else a₀ i := fun i ↦ by
          rw [hfour_dS i]
          by_cases hi : i ∈ S
          · simp [hi]
          · have hneg : (-((models i).fourierOp u.val)).hilbertSchmidtNorm =
                ((models i).fourierOp u.val).hilbertSchmidtNorm := by
              have h1 : -((models i).fourierOp u.val) =
                  (-1 : ℂ) • ((models i).fourierOp u.val) := by
                simp
              rw [h1, ContinuousLinearMap.hilbertSchmidtNorm_smul]
              simp
            simp [hi, a₀, hneg]
        exact (tsum_congr hterm).trans (tsum_ite_mem_eq_tsum_compl S a₀)
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (hsq.trans (Real.sq_sqrt (tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _)
          (sq_nonneg _))).symm)
    · rw [spectralHomogeneousNorm_def]
      congr 1
      have hterm : ∀ i : ι, ((models i).dim : ℝ) *
          (laplaceEigenvalue (I := I) (models i)) ^ s *
          ((models i).fourierOp dS.val).hilbertSchmidtNorm ^ 2 =
          if i ∈ S then 0 else a₁ i := fun i ↦ by
        rw [hfour_dS i]
        by_cases hi : i ∈ S
        · simp [hi]
        · have hneg : (-((models i).fourierOp u.val)).hilbertSchmidtNorm =
              ((models i).fourierOp u.val).hilbertSchmidtNorm := by
            have h1 : -((models i).fourierOp u.val) =
                (-1 : ℂ) • ((models i).fourierOp u.val) := by
              simp
            rw [h1, ContinuousLinearMap.hilbertSchmidtNorm_smul]
            simp
          simp [hi, a₁, hneg]
      exact (tsum_congr hterm).trans (tsum_ite_mem_eq_tsum_compl S a₁)
  simp_rw [hnorm_eq]
  have hsqrt₀ : Tendsto (fun S : Finset ι ↦
      Real.sqrt (∑' i : {i : ι // i ∉ S}, a₀ i.1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp htail₀
  have hsqrt₁ : Tendsto (fun S : Finset ι ↦
      Real.sqrt (∑' i : {i : ι // i ∉ S}, a₁ i.1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp htail₁
  rw [← zero_add (0 : ℝ)]
  exact hsqrt₀.add hsqrt₁

end SpectralSobolevH

end HilbertStructure

end SpectralSobolev

end Papers.arxiv_2207_06645
