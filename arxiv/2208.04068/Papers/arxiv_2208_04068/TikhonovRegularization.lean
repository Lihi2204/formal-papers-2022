module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Stotsky, "Systematic Review of Newton-Schulz Iterations with Unified
   Factorizations : Integration in the Richardson Method and Application to Robust Failure
   Detection in Electrical Networks", arXiv:2208.04068 (2022-08-08),
   https://arxiv.org/abs/2208.04068. Copyright (c) 2022 Alexander Stotsky, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2208_04068.HarmonicInformation
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import PaperLib.Probability.Queueing.HypoexponentialRate

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# SPD Preconditioning and Tikhonov Regularization Conditioning

Formalization of Section 5.3 and Figure 1 of
Alexander Stotsky, *Systematic Review of Newton-Schulz Iterations with Unified Factorizations :
Integration in the Richardson Method and Application to Robust Failure Detection in Electrical
Networks* (`arXiv:2208.04068 (2022-08-08)`):

1. **Diagonal SPD Richardson preconditioning**:
   scale factor `Papers.arxiv_2208_04068.alphaPrecond` (`α = ‖A‖_∞ / 2 + ε`), spectral inclusion
   of eigenvalues in `(0, ‖A‖_∞] ⊆ (0, 2 α)`, and strict spectral-radius and Euclidean operator
   norm contraction `Papers.arxiv_2208_04068.spectralRadius_one_sub_inv_alphaPrecond_lt_one`.
2. **Tikhonov regularized information matrix**:
   `Papers.arxiv_2208_04068.regInfoMatrix` (`β • 1 + Aᵀ * A`), symmetry and positive definiteness
   for every `β > 0` even when `A` is rank-deficient (`posDef_regInfoMatrix`), solution
   equivalence with `Matrix.tikhonovMatrix` (`regInfoMatrix_mulVec_eq_iff_tikhonov`), variational
   optimality (`isLeast_tikhonovObjective_of_regInfoMatrix_mulVec_eq`), and zero-damping limit to
   `A.pinv` as `β → 0⁺` (`tendsto_regInfoMatrix_sol_nhdsWithin_zero`).
3. **Exact spectral conditioning and Figure 1 blow-up asymptotics**:
   exact extreme eigenvalues (`minEigenvalue_regInfoMatrix`, `maxEigenvalue_regInfoMatrix`),
   exact conditioning `1 + λ_max(Aᵀ * A) / β`
   (`spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit`), monotonicity in `β`, condition-number
   blow-up `→ ∞` as `β → 0⁺` (`tendsto_l2CondNumber_regInfoMatrix_atTop`), preconditioned
   spectral-radius limit `→ 1` (`tendsto_spectralRadius_precond_regInfoMatrix_nhds_one`), and a
   concrete `Fin 10` harmonic witness (`posDef_harmonicInfoMatrix_fin_ten_witness`).

## Main declarations

- `Papers.arxiv_2208_04068.alphaPrecond`,
  `Papers.arxiv_2208_04068.alphaPrecond_def`,
  `Papers.arxiv_2208_04068.alphaPrecond_zero`,
  `Papers.arxiv_2208_04068.alphaPrecond_pos`,
  `Papers.arxiv_2208_04068.mem_Ioc_linftyOpNorm_of_mem_spectrum`,
  `Papers.arxiv_2208_04068.spectralRadius_one_sub_inv_alphaPrecond_lt_one`.
- `Papers.arxiv_2208_04068.regInfoMatrix`,
  `Papers.arxiv_2208_04068.regInfoMatrix_def`,
  `Papers.arxiv_2208_04068.regInfoMatrix_zero_param`,
  `Papers.arxiv_2208_04068.regInfoMatrix_zero_matrix`,
  `Papers.arxiv_2208_04068.isSymm_regInfoMatrix`,
  `Papers.arxiv_2208_04068.posDef_regInfoMatrix`,
  `Papers.arxiv_2208_04068.regInfoMatrix_mulVec_eq_iff_tikhonov`,
  `Papers.arxiv_2208_04068.isLeast_tikhonovObjective_of_regInfoMatrix_mulVec_eq`,
  `Papers.arxiv_2208_04068.tendsto_regInfoMatrix_sol_nhdsWithin_zero`.
- `Papers.arxiv_2208_04068.isSymm_transpose_mul_self_rect`,
  `Papers.arxiv_2208_04068.minEigenvalue_regInfoMatrix`,
  `Papers.arxiv_2208_04068.maxEigenvalue_regInfoMatrix`,
  `Papers.arxiv_2208_04068.spectralCond_eq_l2CondNumber`,
  `Papers.arxiv_2208_04068.spectralCond_regInfoMatrix_of_not_isUnit`,
  `Papers.arxiv_2208_04068.spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit`,
  `Papers.arxiv_2208_04068.spectralCond_regInfoMatrix_anti_of_not_isUnit`,
  `Papers.arxiv_2208_04068.spectralCond_regInfoMatrix_strictAnti_of_not_isUnit`,
  `Papers.arxiv_2208_04068.tendsto_l2CondNumber_regInfoMatrix_atTop`,
  `Papers.arxiv_2208_04068.tendsto_spectralCond_regInfoMatrix_atTop`,
  `Papers.arxiv_2208_04068.tendsto_spectralRadius_precond_regInfoMatrix_nhds_one`,
  `Papers.arxiv_2208_04068.posDef_harmonicInfoMatrix_fin_ten_witness`.

## Source correspondence

- `Review_Stotsky_1.tex` (`arXiv:2208.04068 (2022-08-08)`):
  - Section 5.3 & Figure 1 (, , , lines 542–546, 628–660):
    `Papers.arxiv_2208_04068.alphaPrecond`,
    `Papers.arxiv_2208_04068.spectralRadius_one_sub_inv_alphaPrecond_lt_one`,
    `Papers.arxiv_2208_04068.regInfoMatrix`,
    `Papers.arxiv_2208_04068.posDef_regInfoMatrix`,
    `Papers.arxiv_2208_04068.regInfoMatrix_mulVec_eq_iff_tikhonov`,
    `Papers.arxiv_2208_04068.isLeast_tikhonovObjective_of_regInfoMatrix_mulVec_eq`,
    `Papers.arxiv_2208_04068.tendsto_regInfoMatrix_sol_nhdsWithin_zero`,
    `Papers.arxiv_2208_04068.minEigenvalue_regInfoMatrix`,
    `Papers.arxiv_2208_04068.maxEigenvalue_regInfoMatrix`,
    `Papers.arxiv_2208_04068.spectralCond_regInfoMatrix_of_not_isUnit`,
    `Papers.arxiv_2208_04068.spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit`,
    `Papers.arxiv_2208_04068.spectralCond_regInfoMatrix_anti_of_not_isUnit`,
    `Papers.arxiv_2208_04068.spectralCond_regInfoMatrix_strictAnti_of_not_isUnit`,
    `Papers.arxiv_2208_04068.tendsto_l2CondNumber_regInfoMatrix_atTop`,
    `Papers.arxiv_2208_04068.tendsto_spectralCond_regInfoMatrix_atTop`,
    `Papers.arxiv_2208_04068.tendsto_spectralRadius_precond_regInfoMatrix_nhds_one`,
    `Papers.arxiv_2208_04068.posDef_harmonicInfoMatrix_fin_ten_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped MatrixOrder Topology

namespace Papers.arxiv_2208_04068

/-! ### Section 5.3: SPD Preconditioning and Tikhonov Regularized Conditioning -/

section PreconditioningAndTikhonov

open scoped Matrix.Norms.L2Operator

/-- Preconditioning scale factor `α = ‖A‖_∞ / 2 + ε` (`S⁻¹ = α⁻¹ • 1`). -/
noncomputable def alphaPrecond {n : Type*} [Fintype n] (A : Matrix n n ℝ) (ε : ℝ) : ℝ :=
  A.linftyOpNorm / 2 + ε

/-- Definitional expansion of `alphaPrecond`. -/
theorem alphaPrecond_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (ε : ℝ) :
    alphaPrecond A ε = A.linftyOpNorm / 2 + ε :=
  rfl

/-- For the zero matrix, `alphaPrecond 0 ε = ε`. -/
@[simp, grind =]
theorem alphaPrecond_zero {n : Type*} [Fintype n] (ε : ℝ) :
    alphaPrecond (0 : Matrix n n ℝ) ε = ε := by
  have h0 : (0 : Matrix n n ℝ).linftyOpNorm = 0 := by
    rw [linftyOpNorm_def]
    simp
  rw [alphaPrecond_def, h0, zero_div, zero_add]

/-- Positivity of `alphaPrecond A ε` for `0 < ε`. -/
theorem alphaPrecond_pos {n : Type*} [Fintype n] (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < alphaPrecond A ε := by
  rw [alphaPrecond_def]
  linarith [A.linftyOpNorm_nonneg]

private lemma abs_eigenvalue_le_linftyOpNorm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) :
    |μ| ≤ A.linftyOpNorm := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have _ : Nonempty n := ⟨i₀⟩
  obtain ⟨i, -, hi_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ |v k|)
  have hvi_pos : 0 < |v i| :=
    (abs_pos.mpr hi₀).trans_le (hi_sup ▸ Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ i₀))
  have hrow : |μ| * |v i| ≤ (∑ j : n, |A i j|) * |v i| := by
    calc |μ| * |v i| = |μ * v i| := (abs_mul μ (v i)).symm
      _ = |(A *ᵥ v) i| := by rw [hAv, Pi.smul_apply, smul_eq_mul]
      _ = |∑ j : n, A i j * v j| := rfl
      _ ≤ ∑ j : n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, |A i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : n, |A i j| * |v i| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (hi_sup ▸ Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : n, |A i j|) * |v i| := (Finset.sum_mul Finset.univ _ _).symm
  have hrow_le : |μ| ≤ ∑ j : n, |A i j| := le_of_mul_le_mul_right hrow hvi_pos
  have hsum_eq : (∑ j : n, |A i j|) = ↑(∑ j : n, ‖A i j‖₊) := by
    simp [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  rw [linftyOpNorm_def]
  exact hrow_le.trans (hsum_eq ▸ NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun k : n ↦ ∑ j : n, ‖A k j‖₊) (Finset.mem_univ i)))

/-- Every real eigenvalue of a positive definite matrix `A` lies in `(0, A.linftyOpNorm]`. -/
theorem mem_Ioc_linftyOpNorm_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    μ ∈ Set.Ioc 0 A.linftyOpNorm := by
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hμ_pos : 0 < μ := by
    have hv_dot : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv
    have hpos : 0 < v ⬝ᵥ (A *ᵥ v) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
    rw [hAv, dotProduct_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_left hpos hv_dot.le
  exact ⟨hμ_pos, (le_abs_self μ).trans (abs_eigenvalue_le_linftyOpNorm hv hAv)⟩

/-- **SPD Richardson preconditioning convergence**: if `A.PosDef` and `0 < ε`, then
`0 < alphaPrecond A ε`, every real eigenvalue of `A` lies in `(0, A.linftyOpNorm]` and hence in
`(0, 2 * alphaPrecond A ε)`, `spectralRadius ℂ ((1 - (alphaPrecond A ε)⁻¹ • A).map
Complex.ofRealHom) < 1`, and in Euclidean operator norm `‖1 - (alphaPrecond A ε)⁻¹ • A‖ < 1`. -/
theorem spectralRadius_one_sub_inv_alphaPrecond_lt_one {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) :
    0 < alphaPrecond A ε ∧
      (∀ μ ∈ spectrum ℝ A, μ ∈ Set.Ioc 0 A.linftyOpNorm ∧
        μ ∈ Set.Ioo 0 (2 * alphaPrecond A ε)) ∧
      spectralRadius ℂ ((1 - (alphaPrecond A ε)⁻¹ • A).map Complex.ofRealHom) < 1 ∧
      ‖(1 : Matrix n n ℝ) - (alphaPrecond A ε)⁻¹ • A‖ < 1 := by
  have hα_pos : 0 < alphaPrecond A ε := alphaPrecond_pos A hε
  have h2α : A.linftyOpNorm < 2 * alphaPrecond A ε := by
    rw [alphaPrecond_def]; linarith
  have hspec : ∀ μ ∈ spectrum ℝ A, μ ∈ Set.Ioc 0 A.linftyOpNorm ∧
      μ ∈ Set.Ioo 0 (2 * alphaPrecond A ε) := fun μ hμ ↦
    let h := mem_Ioc_linftyOpNorm_of_mem_spectrum hA hμ
    ⟨h, ⟨h.1, h.2.trans_lt h2α⟩⟩
  refine ⟨hα_pos, hspec, ?_, ?_⟩
  · rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
    intro ν v hv hTv
    have hmap : ((1 - (alphaPrecond A ε)⁻¹ • A).map Complex.ofRealHom) =
        (1 : Matrix n n ℂ) - (((alphaPrecond A ε)⁻¹ : ℝ) : ℂ) • (A.map Complex.ofReal) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hmap, sub_mulVec, one_mulVec, smul_mulVec] at hTv
    have hAv : (A.map Complex.ofReal) *ᵥ v =
        ((((alphaPrecond A ε : ℝ) : ℂ)) * (1 - ν)) • v := by
      have h1 : (((alphaPrecond A ε)⁻¹ : ℝ) : ℂ) • ((A.map Complex.ofReal) *ᵥ v) =
          (1 - ν) • v := by
        ext i
        have hi := congr_fun hTv i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination -hi
      have h2 := congrArg (((alphaPrecond A ε : ℝ) : ℂ) • ·) h1
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hα_pos.ne', Complex.ofReal_one,
        one_smul, smul_smul] at h2
      exact h2
    have hdot_lhs : star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v) = (complexQuadForm A v : ℂ) :=
      hA.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal v
    have hdot_rhs : star v ⬝ᵥ ((((alphaPrecond A ε : ℝ) : ℂ) * (1 - ν)) • v) =
        (((alphaPrecond A ε : ℝ) : ℂ) * (1 - ν)) * (complexNormSq v : ℂ) := by
      rw [dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_ofReal_complexNormSq, mul_comm]
    have hnorm_pos : 0 < complexNormSq v := complexNormSq_pos_iff.mpr hv
    have hnorm_ne : (complexNormSq v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    have hlam_eq : (((alphaPrecond A ε : ℝ) : ℂ) * (1 - ν)) =
        (complexRayleighQuotient A v : ℂ) := by
      have hcm := (congrArg (star v ⬝ᵥ ·) hAv).symm.trans hdot_lhs
      rw [hdot_rhs] at hcm
      have hdiv := congrArg (· * (complexNormSq v : ℂ)⁻¹) hcm
      rw [mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one, ← div_eq_mul_inv, ← Complex.ofReal_div,
        ← complexRayleighQuotient_def] at hdiv
      exact hdiv
    set r : ℝ := complexRayleighQuotient A v
    have hν_eq : ν = ((1 - (alphaPrecond A ε)⁻¹ * r : ℝ) : ℂ) := by
      have h1ν : 1 - ν = (((alphaPrecond A ε)⁻¹ * r : ℝ) : ℂ) := by
        have hm := congrArg ((((alphaPrecond A ε)⁻¹ : ℝ) : ℂ) * ·) hlam_eq
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hα_pos.ne', Complex.ofReal_one,
          one_mul] at hm
        simpa [Complex.ofReal_mul] using hm
      have hν' := congrArg (1 - ·) h1ν
      simpa only [sub_sub_cancel, Complex.ofReal_sub, Complex.ofReal_one] using hν'
    rcases isEmpty_or_nonempty n with hEmpty | hNonempty
    · exact False.elim (hv (Subsingleton.elim v 0))
    · have hr_icc : r ∈ Set.Icc hA.isHermitian.isSymm.minEigenvalue
          hA.isHermitian.isSymm.maxEigenvalue :=
        hA.isHermitian.isSymm.complexRayleighQuotient_mem_Icc hv
      have hr_pos : 0 < r := hA.complexRayleighQuotient_pos hv
      obtain ⟨w, hw1, hAw⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
      have hw_ne : w ≠ 0 := fun hw0 ↦ by simp [hw0] at hw1
      have hmax_mem : hA.isHermitian.isSymm.maxEigenvalue ∈ spectrum ℝ A :=
        mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw_ne, hAw⟩
      have hmax_lt : hA.isHermitian.isSymm.maxEigenvalue < 2 * alphaPrecond A ε :=
        (hspec _ hmax_mem).2.2
      have hr_lt : r < 2 * alphaPrecond A ε := hr_icc.2.trans_lt hmax_lt
      have hmul_pos : 0 < (alphaPrecond A ε)⁻¹ * r := mul_pos (inv_pos.mpr hα_pos) hr_pos
      have hmul_lt : (alphaPrecond A ε)⁻¹ * r < 2 := by
        rwa [inv_mul_lt_iff₀ hα_pos, mul_comm]
      rw [hν_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
  · rcases isEmpty_or_nonempty n with hEmpty | hNonempty
    · rw [Subsingleton.elim ((1 : Matrix n n ℝ) - (alphaPrecond A ε)⁻¹ • A) 0, norm_zero]
      exact zero_lt_one
    · obtain ⟨v, hv1, hAv⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
      have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hv1
      have hmin_mem : hA.isHermitian.isSymm.minEigenvalue ∈ spectrum ℝ A :=
        mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hAv⟩
      have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
      have hL_le : hA.isHermitian.isSymm.minEigenvalue ≤ A.linftyOpNorm :=
        (hspec _ hmin_mem).1.2
      have hL_pos : 0 < A.linftyOpNorm := hmin_pos.trans_le hL_le
      have hspec_sub : spectrum ℝ A ⊆ Set.Icc hA.isHermitian.isSymm.minEigenvalue A.linftyOpNorm :=
        fun μ hμ ↦ by
        obtain ⟨u, hu, hAu⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
        exact ⟨(hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hu hAu).1,
          (hspec μ hμ).1.2⟩
      have hω_mem : (alphaPrecond A ε)⁻¹ ∈ Set.Ioo 0 (2 / A.linftyOpNorm) := by
        refine ⟨inv_pos.mpr hα_pos, ?_⟩
        rw [inv_eq_one_div, div_lt_div_iff₀ hα_pos hL_pos, one_mul, alphaPrecond_def]
        linarith
      simpa using (hA.l2_opNorm_one_sub_smul_lt_one hmin_pos hL_le hspec_sub hω_mem).2.2

/-- Tikhonov regularized information matrix `β • 1 + Aᵀ * A`. -/
def regInfoMatrix {l n : Type*} [Fintype l] [DecidableEq n] (A : Matrix l n ℝ) (β : ℝ) :
    Matrix n n ℝ :=
  β • 1 + Aᵀ * A

/-- Definitional expansion of `regInfoMatrix`. -/
theorem regInfoMatrix_def {l n : Type*} [Fintype l] [DecidableEq n] (A : Matrix l n ℝ) (β : ℝ) :
    regInfoMatrix A β = β • 1 + Aᵀ * A :=
  rfl

/-- At `β = 0`, `regInfoMatrix` reduces to `Aᵀ * A`. -/
@[simp, grind =]
theorem regInfoMatrix_zero_param {l n : Type*} [Fintype l] [DecidableEq n] (A : Matrix l n ℝ) :
    regInfoMatrix A 0 = Aᵀ * A := by
  simp [regInfoMatrix_def]

/-- For `A = 0`, `regInfoMatrix 0 β = β • 1`. -/
@[simp, grind =]
theorem regInfoMatrix_zero_matrix {l n : Type*} [Fintype l] [DecidableEq n] (β : ℝ) :
    regInfoMatrix (0 : Matrix l n ℝ) β = β • 1 := by
  simp [regInfoMatrix_def]

/-- `regInfoMatrix A β` is symmetric. -/
theorem isSymm_regInfoMatrix {l n : Type*} [Fintype l] [DecidableEq n] (A : Matrix l n ℝ)
    (β : ℝ) : (regInfoMatrix A β).IsSymm := by
  rw [regInfoMatrix_def, IsSymm, transpose_add, transpose_smul, transpose_one, transpose_mul,
    transpose_transpose]

/-- For `0 < β`, `regInfoMatrix A β` is symmetric positive definite for any `A` (even when
`A` is rank-deficient). -/
theorem posDef_regInfoMatrix {l n : Type*} [Fintype l] [Finite n] [DecidableEq n]
    (A : Matrix l n ℝ) {β : ℝ} (hβ : 0 < β) : (regInfoMatrix A β).PosDef := by
  have _ := Fintype.ofFinite n
  rw [regInfoMatrix_def]
  exact ((PosDef.one (n := n) (R := ℝ)).smul hβ).add_posSemidef
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self A)

/-- Solution equivalence between the regularized normal system `regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b`
and `Matrix.tikhonovMatrix`: for `0 < β`, `regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b ↔
θ = A.tikhonovMatrix β *ᵥ b`. -/
theorem regInfoMatrix_mulVec_eq_iff_tikhonov {l n : Type*} [Fintype l] [Fintype n] [DecidableEq n]
    (A : Matrix l n ℝ) {β : ℝ} (hβ : 0 < β) (θ : n → ℝ) (b : l → ℝ) :
    regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b ↔ θ = A.tikhonovMatrix β *ᵥ b := by
  have hunit : IsUnit (regInfoMatrix A β).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_regInfoMatrix A hβ).isUnit
  have hreg : regInfoMatrix A β = Aᵀ * A + β • 1 := by
    rw [regInfoMatrix_def, add_comm]
  have hunit' : IsUnit (Aᵀ * A + β • 1).det := by rwa [← hreg]
  rw [tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg ((regInfoMatrix A β)⁻¹ *ᵥ ·) h
    rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec] at hmul
    rw [hmul, hreg, mulVec_mulVec]
  · rw [h, mulVec_mulVec, hreg, ← Matrix.mul_assoc, mul_nonsing_inv _ hunit', Matrix.one_mul]

/-- Variational characterization of the regularized normal system: for `0 < β`, any solution to
`regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b` coincides with `(A.tikhonovMatrix β).toEuclideanLin
(WithLp.toLp 2 b)` and is the global minimizer of `A.tikhonovObjective (WithLp.toLp 2 b) β`. -/
theorem isLeast_tikhonovObjective_of_regInfoMatrix_mulVec_eq {l n : Type*} [Fintype l]
    [DecidableEq l] [Fintype n] [DecidableEq n] (A : Matrix l n ℝ) {β : ℝ} (hβ : 0 < β)
    {θ : n → ℝ} {b : l → ℝ} (hsol : regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b) :
    WithLp.toLp 2 θ = (A.tikhonovMatrix β).toEuclideanLin (WithLp.toLp 2 b) ∧
      IsLeast (Set.range (A.tikhonovObjective (WithLp.toLp 2 b) β))
        (A.tikhonovObjective (WithLp.toLp 2 b) β (WithLp.toLp 2 θ)) := by
  have hθ : WithLp.toLp 2 θ = (A.tikhonovMatrix β).toEuclideanLin (WithLp.toLp 2 b) := by
    apply WithLp.ofLp_injective 2
    exact (regInfoMatrix_mulVec_eq_iff_tikhonov A hβ θ b).mp hsol
  exact ⟨hθ, by rw [hθ]; exact isLeast_tikhonovObjective A (WithLp.toLp 2 b) hβ⟩

/-- Zero-damping limit of regularized normal solutions: if `θ_reg β` solves
`regInfoMatrix A β *ᵥ θ_reg β = Aᵀ *ᵥ b` for every `β > 0`, then `WithLp.toLp 2 (θ_reg β)`
converges to the minimum-norm least-squares solution `A.pinv.toEuclideanLin (WithLp.toLp 2 b)`
as `β → 0⁺`. -/
theorem tendsto_regInfoMatrix_sol_nhdsWithin_zero {l n : Type*} [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] (A : Matrix l n ℝ) (b : l → ℝ) (θ_reg : ℝ → n → ℝ)
    (hsol : ∀ β : ℝ, 0 < β → regInfoMatrix A β *ᵥ θ_reg β = Aᵀ *ᵥ b) :
    Tendsto (fun β : ℝ ↦ WithLp.toLp 2 (θ_reg β)) (𝓝[>] 0)
      (𝓝 (A.pinv.toEuclideanLin (WithLp.toLp 2 b))) := by
  refine (tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero A (WithLp.toLp 2 b)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact ((isLeast_tikhonovObjective_of_regInfoMatrix_mulVec_eq A
    (Set.mem_Ioi.mp hβ) (hsol β (Set.mem_Ioi.mp hβ))).1).symm

/-- Symmetry of the rectangular Gram matrix `Aᵀ * A`. -/
theorem isSymm_transpose_mul_self_rect {l n : Type*} [Fintype l] (A : Matrix l n ℝ) :
    (Aᵀ * A).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma posSemidef_transpose_mul_self {l n : Type*} [Fintype l] [Finite n]
    (A : Matrix l n ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

private lemma isSymm_smul_one_add {n : Type*} [DecidableEq n] (β : ℝ) {S : Matrix n n ℝ}
    (hS : S.IsSymm) : (β • (1 : Matrix n n ℝ) + S).IsSymm :=
  (isSymm_one.smul β).add hS

private lemma minEigenvalue_smul_one_add {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (β : ℝ) {S : Matrix n n ℝ} (hS : S.IsSymm) :
    (isSymm_smul_one_add β hS).minEigenvalue = β + hS.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_minEigenvalue
    have h := (isSymm_smul_one_add β hS).minEigenvalue_mul_dotProduct_le v
    rw [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h
    exact h
  · refine (isSymm_smul_one_add β hS).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      add_mul]
    linarith [hS.minEigenvalue_mul_dotProduct_le c]

private lemma maxEigenvalue_smul_one_add {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (β : ℝ) {S : Matrix n n ℝ} (hS : S.IsSymm) :
    (isSymm_smul_one_add β hS).maxEigenvalue = β + hS.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine (isSymm_smul_one_add β hS).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      add_mul]
    linarith [hS.dotProduct_mulVec_le_maxEigenvalue_mul c]
  · obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_maxEigenvalue
    have h := (isSymm_smul_one_add β hS).dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h
    exact h

/-- Exact smallest eigenvalue of `regInfoMatrix A β`:
`λ_min(β • 1 + Aᵀ * A) = β + λ_min(Aᵀ * A)`. -/
theorem minEigenvalue_regInfoMatrix {l n : Type*} [Fintype l] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix l n ℝ) (β : ℝ) :
    (isSymm_regInfoMatrix A β).minEigenvalue =
      β + (isSymm_transpose_mul_self_rect A).minEigenvalue :=
  minEigenvalue_smul_one_add β (isSymm_transpose_mul_self_rect A)

/-- Exact largest eigenvalue of `regInfoMatrix A β`:
`λ_max(β • 1 + Aᵀ * A) = β + λ_max(Aᵀ * A)`. -/
theorem maxEigenvalue_regInfoMatrix {l n : Type*} [Fintype l] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix l n ℝ) (β : ℝ) :
    (isSymm_regInfoMatrix A β).maxEigenvalue =
      β + (isSymm_transpose_mul_self_rect A).maxEigenvalue :=
  maxEigenvalue_smul_one_add β (isSymm_transpose_mul_self_rect A)

/-- Bridge between `Matrix.PosDef.spectralCond` and `Matrix.l2CondNumber` on a nonempty finite
index type. -/
theorem spectralCond_eq_l2CondNumber {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.spectralCond = A.l2CondNumber := by
  have hS := hA.isHermitian.isSymm
  obtain ⟨v_min, hv_min1, hv_min_eig⟩ := hS.exists_unit_eigenvector_minEigenvalue
  have hv_min_ne : v_min ≠ 0 := fun h0 ↦ by simp [h0] at hv_min1
  obtain ⟨v_max, hv_max1, hv_max_eig⟩ := hS.exists_unit_eigenvector_maxEigenvalue
  have hv_max_ne : v_max ≠ 0 := fun h0 ↦ by simp [h0] at hv_max1
  have hmin_least : IsLeast (spectrum ℝ A) hS.minEigenvalue :=
    ⟨mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v_min, hv_min_ne, hv_min_eig⟩, fun x hx ↦ by
      obtain ⟨w, hw, hAw⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hx
      exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hw hAw).1⟩
  have hmax_greatest : IsGreatest (spectrum ℝ A) hS.maxEigenvalue :=
    ⟨mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v_max, hv_max_ne, hv_max_eig⟩, fun x hx ↦ by
      obtain ⟨w, hw, hAw⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hx
      exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hw hAw).2⟩
  rw [PosDef.spectralCond_def,
    hA.l2CondNumber_eq_div_of_isLeast_isGreatest hmin_least hmax_greatest]

private lemma minEigenvalue_transpose_mul_self_eq_zero_of_not_isUnit {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) :
    (isSymm_transpose_mul_self_rect A).minEigenvalue = 0 := by
  have hdet0 : A.det = 0 := by
    by_contra hne
    exact hA (Ne.isUnit hne)
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
  have heig : (Aᵀ * A) *ᵥ v = (0 : ℝ) • v := by
    rw [← mulVec_mulVec, hAv, mulVec_zero, zero_smul]
  have hle : (isSymm_transpose_mul_self_rect A).minEigenvalue ≤ 0 :=
    ((isSymm_transpose_mul_self_rect A).eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  have hge : 0 ≤ (isSymm_transpose_mul_self_rect A).minEigenvalue :=
    (posSemidef_transpose_mul_self A).minEigenvalue_nonneg
  exact le_antisymm hle hge

private lemma maxEigenvalue_transpose_mul_self_pos_of_ne_zero {l n : Type*} [Fintype l]
    [Fintype n] {A : Matrix l n ℝ} (hA : A ≠ 0) :
    0 < (isSymm_transpose_mul_self_rect A).maxEigenvalue := by
  classical
  have hentry : ∃ (i : l) (j : n), A i j ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hA (ext fun i j ↦ h0 i j)
  obtain ⟨i, j, hij⟩ := hentry
  let e : n → ℝ := Pi.single j 1
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hquad : e ⬝ᵥ ((Aᵀ * A) *ᵥ e) = ∑ k : l, A k j ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hAe : A *ᵥ e = fun k ↦ A k j := by
      ext k
      simp [e, mulVec, dotProduct, Pi.single_apply]
    rw [hAe, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ (sq (A k j)).symm
  have hpos : 0 < ∑ k : l, A k j ^ 2 :=
    lt_of_lt_of_le (sq_pos_iff.mpr hij)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (A k j)) (Finset.mem_univ i))
  have hle := (isSymm_transpose_mul_self_rect A).dotProduct_mulVec_le_maxEigenvalue_mul e
  rw [hquad, hee, mul_one] at hle
  exact hpos.trans_le hle

private lemma nonempty_of_not_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) : Nonempty n := by
  by_contra hEmpty
  have _ : IsEmpty n := not_nonempty_iff.mp hEmpty
  have hdet1 : A.det = 1 := Matrix.det_isEmpty
  exact hA (hdet1 ▸ isUnit_one)

/-- Exact spectral condition number of `regInfoMatrix A β` when `A` is singular
(`¬ IsUnit A.det`): `(posDef_regInfoMatrix A hβ).spectralCond =
(β + (isSymm_transpose_mul_self_rect A).maxEigenvalue) / β`. -/
theorem spectralCond_regInfoMatrix_of_not_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) {β : ℝ} (hβ : 0 < β) :
    (posDef_regInfoMatrix A hβ).spectralCond =
      (β + (isSymm_transpose_mul_self_rect A).maxEigenvalue) / β := by
  have _ : Nonempty n := nonempty_of_not_isUnit_det hA
  have hmin0 : (isSymm_transpose_mul_self_rect A).minEigenvalue = 0 :=
    minEigenvalue_transpose_mul_self_eq_zero_of_not_isUnit hA
  rw [PosDef.spectralCond_def]
  have hmax : (posDef_regInfoMatrix A hβ).isHermitian.isSymm.maxEigenvalue =
      β + (isSymm_transpose_mul_self_rect A).maxEigenvalue :=
    maxEigenvalue_regInfoMatrix A β
  have hmin : (posDef_regInfoMatrix A hβ).isHermitian.isSymm.minEigenvalue = β := by
    simpa [hmin0] using minEigenvalue_regInfoMatrix A β
  rw [hmax, hmin]

/-- Exact `1 + λ_max(Aᵀ * A) / β` formula for the spectral condition number of
`regInfoMatrix A β` when `A` is singular (`¬ IsUnit A.det`). -/
theorem spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) {β : ℝ} (hβ : 0 < β) :
    (posDef_regInfoMatrix A hβ).spectralCond =
      1 + (isSymm_transpose_mul_self_rect A).maxEigenvalue / β := by
  rw [spectralCond_regInfoMatrix_of_not_isUnit hA hβ, add_div, div_self hβ.ne']

/-- Antitonicity of `spectralCond` in `β > 0` for singular `A`: larger regularization
decreases (non-strictly) the condition number of `regInfoMatrix A β`. -/
theorem spectralCond_regInfoMatrix_anti_of_not_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hle : β₁ ≤ β₂) :
    (posDef_regInfoMatrix A (hβ₁.trans_le hle)).spectralCond ≤
      (posDef_regInfoMatrix A hβ₁).spectralCond := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hle
  rw [spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit hA hβ₂,
    spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit hA hβ₁]
  have hmax_nn : 0 ≤ (isSymm_transpose_mul_self_rect A).maxEigenvalue :=
    (posSemidef_transpose_mul_self A).maxEigenvalue_nonneg
  gcongr

/-- Strict antitonicity of `spectralCond` in `β > 0` for nonzero singular `A`. -/
theorem spectralCond_regInfoMatrix_strictAnti_of_not_isUnit {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) (hAne : A ≠ 0)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hlt : β₁ < β₂) :
    (posDef_regInfoMatrix A (hβ₁.trans hlt)).spectralCond <
      (posDef_regInfoMatrix A hβ₁).spectralCond := by
  have hβ₂ : 0 < β₂ := hβ₁.trans hlt
  rw [spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit hA hβ₂,
    spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit hA hβ₁]
  have hmax_pos : 0 < (isSymm_transpose_mul_self_rect A).maxEigenvalue :=
    maxEigenvalue_transpose_mul_self_pos_of_ne_zero hAne
  gcongr

/-- **Conditioning blow-up (`l2CondNumber` form)**: if `A : Matrix n n ℝ` is singular
(`¬ IsUnit A.det`) and nonzero, then `(regInfoMatrix A β).l2CondNumber → ∞` as `β → 0⁺`. -/
theorem tendsto_l2CondNumber_regInfoMatrix_atTop {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) (hAne : A ≠ 0) :
    Tendsto (fun β : ℝ ↦ (regInfoMatrix A β).l2CondNumber) (𝓝[>] 0) atTop := by
  have _ : Nonempty n := nonempty_of_not_isUnit_det hA
  set M : ℝ := (isSymm_transpose_mul_self_rect A).maxEigenvalue
  have hM_pos : 0 < M := maxEigenvalue_transpose_mul_self_pos_of_ne_zero hAne
  have hform : Tendsto (fun β : ℝ ↦ 1 + M / β) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun β : ℝ ↦ β⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hdiv : Tendsto (fun β : ℝ ↦ M / β) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hM_pos
    exact tendsto_const_nhds.add_atTop hdiv
  refine hform.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ_pos : 0 < β := Set.mem_Ioi.mp hβ
  rw [← spectralCond_eq_l2CondNumber (posDef_regInfoMatrix A hβ_pos),
    spectralCond_regInfoMatrix_eq_one_add_of_not_isUnit hA hβ_pos]

/-- **Conditioning blow-up (`PosDef.spectralCond` form)**: if `A : Matrix n n ℝ` is
singular (`¬ IsUnit A.det`) and nonzero, then `(posDef_regInfoMatrix A hβ).spectralCond → ∞` as
`β → 0⁺`. -/
theorem tendsto_spectralCond_regInfoMatrix_atTop {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) (hAne : A ≠ 0) :
    Tendsto (fun β : ℝ ↦ if hβ : 0 < β then (posDef_regInfoMatrix A hβ).spectralCond else 0)
      (𝓝[>] 0) atTop := by
  have _ : Nonempty n := nonempty_of_not_isUnit_det hA
  refine (tendsto_l2CondNumber_regInfoMatrix_atTop hA hAne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ_pos : 0 < β := Set.mem_Ioi.mp hβ
  simp only [hβ_pos, ↓reduceDIte]
  rw [spectralCond_eq_l2CondNumber (posDef_regInfoMatrix A hβ_pos)]

/-- **Preconditioned spectral radius limit**: if `A : Matrix n n ℝ` is singular
(`¬ IsUnit A.det`) and `0 < ε`, then the spectral radius of
`1 - (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • regInfoMatrix A β` converges to `1` as `β → 0⁺`. -/
theorem tendsto_spectralRadius_precond_regInfoMatrix_nhds_one {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : ¬ IsUnit A.det) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun β : ℝ ↦
        (spectralRadius ℂ
          ((1 - (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • regInfoMatrix A β).map
            Complex.ofRealHom)).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  have _ : Nonempty n := nonempty_of_not_isUnit_det hA
  have hmin0 : (isSymm_transpose_mul_self_rect A).minEigenvalue = 0 :=
    minEigenvalue_transpose_mul_self_eq_zero_of_not_isUnit hA
  have hlo : Tendsto (fun β : ℝ ↦ 1 - β / ε) (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun β : ℝ ↦ 1 - β / ε) (𝓝 0) (𝓝 (1 - 0 / ε)) :=
      tendsto_const_nhds.sub (tendsto_id.div_const ε)
    rw [zero_div, sub_zero] at hsub
    exact hsub.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ_pos : 0 < β := Set.mem_Ioi.mp hβ
    set R := regInfoMatrix A β
    set α := alphaPrecond R ε
    have hα_ge : ε ≤ α := by
      dsimp [α]
      rw [alphaPrecond_def]
      linarith [R.linftyOpNorm_nonneg]
    have hα_pos : 0 < α := hε.trans_le hα_ge
    have hmin_R : (isSymm_regInfoMatrix A β).minEigenvalue = β := by
      simpa [hmin0] using minEigenvalue_regInfoMatrix A β
    obtain ⟨v, hv1, hRv⟩ := (isSymm_regInfoMatrix A β).exists_unit_eigenvector_minEigenvalue
    rw [hmin_R] at hRv
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    set μ_real : ℝ := 1 - α⁻¹ * β
    have heig_real : (1 - α⁻¹ • R) *ᵥ v = μ_real • v := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, hRv, smul_smul, sub_smul, one_smul]
    let vC : n → ℂ := Complex.ofRealHom ∘ v
    have hvC_ne : vC ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      exact Function.ne_iff.mpr ⟨i₀, by simpa [vC] using Complex.ofReal_ne_zero.mpr hi₀⟩
    have heig_C : ((1 - α⁻¹ • R).map Complex.ofRealHom) *ᵥ vC = (μ_real : ℂ) • vC := by
      ext i
      have hi := congr_fun heig_real i
      have hmap : (((1 - α⁻¹ • R).map Complex.ofRealHom) *ᵥ vC) i =
          (((1 - α⁻¹ • R) *ᵥ v) i : ℂ) := by
        simpa [vC] using (Complex.ofRealHom.map_mulVec (1 - α⁻¹ • R) v i).symm
      rw [hmap, hi]
      simp [vC]
    have hmem : (μ_real : ℂ) ∈ spectrum ℂ ((1 - α⁻¹ • R).map Complex.ofRealHom) :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vC, hvC_ne, heig_C⟩
    have hspec_le : (‖(μ_real : ℂ)‖₊ : ENNReal) ≤
        spectralRadius ℂ ((1 - α⁻¹ • R).map Complex.ofRealHom) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ _) ↦ (‖k‖₊ : ENNReal)) (μ_real : ℂ) hmem
    have hrho_lt : spectralRadius ℂ ((1 - α⁻¹ • R).map Complex.ofRealHom) < 1 :=
      (spectralRadius_one_sub_inv_alphaPrecond_lt_one (posDef_regInfoMatrix A hβ_pos) hε).2.2.1
    have hne_top : spectralRadius ℂ ((1 - α⁻¹ • R).map Complex.ofRealHom) ≠ ⊤ :=
      (hrho_lt.trans ENNReal.one_lt_top).ne
    have hle_toReal : ‖(μ_real : ℂ)‖ ≤
        (spectralRadius ℂ ((1 - α⁻¹ • R).map Complex.ofRealHom)).toReal := by
      have h1 := ENNReal.toReal_mono hne_top hspec_le
      simpa using h1
    have hμ_le_abs : μ_real ≤ ‖(μ_real : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self μ_real
    have hdiv_le : α⁻¹ * β ≤ β / ε := by
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hβ_pos.le hε hα_ge
    have h1_le : 1 - β / ε ≤ μ_real := by
      dsimp [μ_real]
      linarith
    exact h1_le.trans (hμ_le_abs.trans hle_toReal)
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ_pos : 0 < β := Set.mem_Ioi.mp hβ
    have hrho_lt : spectralRadius ℂ
        ((1 - (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • regInfoMatrix A β).map
          Complex.ofRealHom) < 1 :=
      (spectralRadius_one_sub_inv_alphaPrecond_lt_one (posDef_regInfoMatrix A hβ_pos) hε).2.2.1
    exact (ENNReal.toReal_lt_of_lt_ofReal (by simpa using hrho_lt)).le

/-- **Concrete `Fin 10` harmonic-regressor witness**: with `m = 5`
harmonics (`2 * m = 10`), `q₀ = π / 10`, and moving window `s = k = 10`, the harmonic information
matrix `H = harmonicInfoMatrix (π / 10) 5 10 10` is `PosDef`, zeroing 1-based columns 3, 4, 5
(`{2, 3, 4} : Finset (Fin 10)`) yields a rank-`7` singular matrix `Z`, and `regInfoMatrix Z β` is
`PosDef` for every `β > 0` with preconditioned spectral radius `< 1` converging to `1` as
`β → 0⁺`. -/
theorem posDef_harmonicInfoMatrix_fin_ten_witness :
    let H : Matrix (Fin 10) (Fin 10) ℝ := harmonicInfoMatrix (Real.pi / 10) 5 10 10
    let Z : Matrix (Fin 10) (Fin 10) ℝ := zeroCols H {2, 3, 4}
    H.PosDef ∧ Z.rank = 7 ∧ ¬ IsUnit Z.det ∧
      (∀ {β : ℝ}, 0 < β → (regInfoMatrix Z β).PosDef) ∧
      (∀ {β ε : ℝ}, 0 < β → 0 < ε →
        spectralRadius ℂ
          ((1 - (alphaPrecond (regInfoMatrix Z β) ε)⁻¹ • regInfoMatrix Z β).map
            Complex.ofRealHom) < 1) ∧
      (∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun β : ℝ ↦
            (spectralRadius ℂ
              ((1 - (alphaPrecond (regInfoMatrix Z β) ε)⁻¹ • regInfoMatrix Z β).map
                Complex.ofRealHom)).toReal)
          (𝓝[>] 0) (𝓝 1)) := by
  dsimp only
  set H : Matrix (Fin 10) (Fin 10) ℝ := harmonicInfoMatrix (Real.pi / 10) 5 10 10
  set Z : Matrix (Fin 10) (Fin 10) ℝ := zeroCols H {2, 3, 4}
  have hH_pd : H.PosDef := by
    have hq₀ : 0 < Real.pi / 10 := by positivity
    have hpi : ((5 : ℕ) : ℝ) * (Real.pi / 10) < Real.pi := by
      push_cast
      linarith [Real.pi_pos]
    exact posDef_harmonicInfoMatrix_of_mul_lt_pi (m := 5) (k := 10) (s := 10)
      (by decide) (by decide) (by decide) hq₀ hpi
  have hZ_rank : Z.rank = 7 :=
    (rank_zeroCols_fin_ten_cols_three_four_five H 0).2.1 hH_pd
  have hZ_not_unit : ¬ IsUnit Z.det := fun hu ↦ by
    have h10 : Z.rank = 10 := by
      simpa using rank_of_isUnit Z ((Z.isUnit_iff_isUnit_det).mpr hu)
    omega
  refine ⟨hH_pd, hZ_rank, hZ_not_unit, fun hβ ↦ posDef_regInfoMatrix Z hβ,
    fun hβ hε ↦
      (spectralRadius_one_sub_inv_alphaPrecond_lt_one (posDef_regInfoMatrix Z hβ) hε).2.2.1,
    fun hε ↦ tendsto_spectralRadius_precond_regInfoMatrix_nhds_one hZ_not_unit hε⟩

end PreconditioningAndTikhonov

end Papers.arxiv_2208_04068
