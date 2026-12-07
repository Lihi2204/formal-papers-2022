module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rogozin, Demyan Yarmoshik, Ksenia
   Kopylova, Alexander Gasnikov, "Decentralized Strongly-Convex Optimization with Affine
   Constraints: Primal and Dual Approaches", arXiv:2207.04555, https://arxiv.org/abs/2207.04555,
   DOI: https://doi.org/10.1007/978-3-031-22990-9_7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Extremal Singular Values and Kronecker Sum Spectra

Extremal eigenvalues, positive spectral condition numbers, extremal singular values, Rayleigh
sandwich inequalities, and the Kronecker sum spectral theorem (`arXiv:2207.04555`, Lemma 1,
`main.tex:90–110`) together with explicit counterexamples showing the necessity of symmetric
positive semidefiniteness and nonzero matrices.

## Main declarations

* `Papers.arxiv_2207_04555.isSymm_gram`, `Papers.arxiv_2207_04555.symmMaxEig`,
  `Papers.arxiv_2207_04555.symmMinPosEig`, `Papers.arxiv_2207_04555.symmPosCond`,
  `Papers.arxiv_2207_04555.singularMax`, `Papers.arxiv_2207_04555.singularMin`,
  `Papers.arxiv_2207_04555.singularMinPos`.
* `Papers.arxiv_2207_04555.symmMaxEig_pos_of_ne_zero`,
  `Papers.arxiv_2207_04555.symmMinPosEig_pos_of_ne_zero`,
  `Papers.arxiv_2207_04555.symmMinPosEig_le_symmMaxEig`,
  `Papers.arxiv_2207_04555.one_le_symmPosCond_of_ne_zero`.
* `Papers.arxiv_2207_04555.norm_toEuclideanLin_sq_le_symmMaxEig_sq`,
  `Papers.arxiv_2207_04555.symmMinPosEig_sq_mul_norm_sq_le_of_mem_range`,
  `Papers.arxiv_2207_04555.norm_toEuclideanLin_sq_le_gram_symmMaxEig`,
  `Papers.arxiv_2207_04555.gram_symmMinPosEig_mul_norm_sq_le_of_mem_range`,
  `Papers.arxiv_2207_04555.singularMax_posSemidef_eq_symmMaxEig`,
  `Papers.arxiv_2207_04555.singularMinPos_posSemidef_eq_symmMinPosEig`,
  `Papers.arxiv_2207_04555.singularMin_eq_zero_iff_exists_ker`.
* `Papers.arxiv_2207_04555.kronecker_sum_symmMaxEig_eq`,
  `Papers.arxiv_2207_04555.kronecker_sum_symmMinPosEig_eq`,
  `Papers.arxiv_2207_04555.kronecker_sum_singularMax_eq`,
  `Papers.arxiv_2207_04555.kronecker_sum_singularMinPos_eq`,
  `Papers.arxiv_2207_04555.kronecker_lemma_counterexample_nonsymm`,
  `Papers.arxiv_2207_04555.kronecker_lemma_counterexample_indef`.

## Source correspondence

* `main.tex` (Section 2, Lemma 1, lines 85–110).

## Formalization Notes

* Lemma 1 (`main.tex:90–96`) omits the hypothesis that `P` and `Q` are nonzero symmetric positive
  semidefinite matrices (`P, Q ≠ 0` ensures nonempty dimensions and nonempty positive spectra so
  `σ_min^+` is well-defined). Counterexamples with `σ_min(P) = σ_min(Q) = 0` are formalized in
  `kronecker_lemma_counterexample_nonsymm` and `kronecker_lemma_counterexample_indef`; the
  repaired theorem for nonzero symmetric PSD matrices is proved in `kronecker_sum_symmMaxEig_eq`,
  `kronecker_sum_symmMinPosEig_eq`, `kronecker_sum_singularMax_eq`, and
  `kronecker_sum_singularMinPos_eq`, with `singularMin_eq_zero_iff_exists_ker` connecting
  `σ_min(S) = 0` to nontrivial kernels.
-/

public section

open Matrix Set
open scoped InnerProductSpace Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_04555

/-! ### 1. Extremal Eigenvalues, Singular Values, and Positive Spectral Condition Number -/

/-- Symmetry of the Gram matrix `Mᵀ * M`. -/
theorem isSymm_gram {m n : Type*} [Fintype m] (M : Matrix m n ℝ) :
    (Mᵀ * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma posSemidef_gram {m n : Type*} [Fintype m] [Finite n]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_gram M, fun x ↦ ?_⟩
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma ofLp_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin]

private lemma maxEigenvalue_le_of_forall_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x)) : hA.maxEigenvalue ≤ c := by
  obtain ⟨i, hi⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi]
  let v := hA.eigenvectorBasis i
  have hv1 : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hnorm := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one i)
    rw [one_pow, EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, Real.norm_eq_abs, sq] using hnorm
  have heig : v.ofLp ⬝ᵥ A *ᵥ v.ofLp = hA.eigenvalues i := by
    have h1 := hA.mulVec_eigenvectorBasis i
    rw [h1, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have hcv := hc v.ofLp
  rw [heig, hv1, mul_one] at hcv
  exact hcv

section SpectralDefs

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Maximal eigenvalue `\lambda_{\max}(S)` of a real symmetric matrix `S` (`0` when `IsEmpty n`). -/
noncomputable def symmMaxEig (S : Matrix n n ℝ) (hS : S.IsSymm) : ℝ := by
  classical
  exact if h : Nonempty n then
    @IsHermitian.maxEigenvalue ℝ n _ _ ‹DecidableEq n› h S (isHermitian_iff_isSymm.mpr hS)
  else 0

theorem symmMaxEig_of_nonempty [h : Nonempty n] (S : Matrix n n ℝ) (hS : S.IsSymm) :
    symmMaxEig S hS = (isHermitian_iff_isSymm.mpr hS).maxEigenvalue := by
  simp [symmMaxEig, h]

theorem symmMaxEig_of_isEmpty [h : IsEmpty n] (S : Matrix n n ℝ) (hS : S.IsSymm) :
    symmMaxEig S hS = 0 := by
  simp [symmMaxEig, not_nonempty_iff.mpr h]

/-- Minimal positive eigenvalue `\lambda_{\min}^+(S)` of a real symmetric matrix `S`
(`0` when `S` has no strictly positive eigenvalue). -/
noncomputable def symmMinPosEig (S : Matrix n n ℝ) (hS : S.IsSymm) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ i : n, (isHermitian_iff_isSymm.mpr hS).eigenvalues i = r}

theorem symmMinPosEig_def (S : Matrix n n ℝ) (hS : S.IsSymm) :
    symmMinPosEig S hS =
      sInf {r : ℝ | 0 < r ∧ ∃ i : n, (isHermitian_iff_isSymm.mpr hS).eigenvalues i = r} := by rfl

/-- Positive spectral condition number `\chi(S) = \lambda_{\max}(S) / \lambda_{\min}^+(S)`. -/
noncomputable def symmPosCond (S : Matrix n n ℝ) (hS : S.IsSymm) : ℝ :=
  symmMaxEig S hS / symmMinPosEig S hS

theorem symmPosCond_def (S : Matrix n n ℝ) (hS : S.IsSymm) :
    symmPosCond S hS = symmMaxEig S hS / symmMinPosEig S hS := by rfl

/-- Maximal singular value `\sigma_{\max}(M) = \sqrt{\lambda_{\max}(M^\top M)}`. -/
noncomputable def singularMax (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (symmMaxEig (Mᵀ * M) (isSymm_gram M))

theorem singularMax_def (M : Matrix m n ℝ) :
    singularMax M = Real.sqrt (symmMaxEig (Mᵀ * M) (isSymm_gram M)) := by rfl

/-- Minimal singular value `\sigma_{\min}(M) = \sqrt{\lambda_{\min}(M^\top M)}`. -/
noncomputable def singularMin (M : Matrix m n ℝ) : ℝ := by
  classical
  exact if h : Nonempty n then
    Real.sqrt (@IsHermitian.minEigenvalue ℝ n _ _ ‹DecidableEq n› h (Mᵀ * M)
      (isHermitian_iff_isSymm.mpr (isSymm_gram M)))
  else 0

theorem singularMin_of_nonempty [h : Nonempty n] (M : Matrix m n ℝ) :
    singularMin M =
      Real.sqrt ((isHermitian_iff_isSymm.mpr (isSymm_gram M)).minEigenvalue) := by
  simp [singularMin, h]

/-- Minimal nonzero singular value `\sigma_{\min}^+(M) = \sqrt{\lambda_{\min}^+(M^\top M)}`. -/
noncomputable def singularMinPos (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (symmMinPosEig (Mᵀ * M) (isSymm_gram M))

theorem singularMinPos_def (M : Matrix m n ℝ) :
    singularMinPos M = Real.sqrt (symmMinPosEig (Mᵀ * M) (isSymm_gram M)) := by rfl

end SpectralDefs

/-! ### 2. Rayleigh Bounds and Spectral Inequalities -/

private lemma nonempty_of_ne_zero {n : Type*} {S : Matrix n n ℝ} (hS0 : S ≠ 0) : Nonempty n := by
  by_contra h
  have _ : IsEmpty n := not_nonempty_iff.mp h
  exact hS0 (Subsingleton.elim _ _)

section SpectralProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_pos_eigenvalue_of_posSemidef_ne_zero {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (hS0 : S ≠ 0) :
    ∃ i : n, 0 < (isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).eigenvalues i := by
  by_contra hall
  push Not at hall
  have hH := isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm
  have h0 : hH.eigenvalues = 0 := funext fun i ↦
    le_antisymm (hall i) (hH.posSemidef_iff_eigenvalues_nonneg.mp hS i)
  exact hS0 (hH.eigenvalues_eq_zero_iff.mp h0)

private lemma exists_min_pos_eigenvalue {S : Matrix n n ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    ∃ i : n, 0 < (isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).eigenvalues i ∧
      symmMinPosEig S hS.isHermitian.isSymm =
        (isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).eigenvalues i := by
  classical
  have hH := isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm
  obtain ⟨i₀, hi₀⟩ := exists_pos_eigenvalue_of_posSemidef_ne_zero hS hS0
  let s : Finset ℝ := Finset.univ.image hH.eigenvalues |>.filter (0 < ·)
  have hs_ne : s.Nonempty := ⟨hH.eigenvalues i₀, Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩, hi₀⟩⟩
  have hset_eq : {r : ℝ | 0 < r ∧ ∃ i : n, hH.eigenvalues i = r} = (s : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, s, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    tauto
  have hmem := Finset.min'_mem s hs_ne
  obtain ⟨hi_mem, hpos⟩ := Finset.mem_filter.mp hmem
  obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hi_mem
  refine ⟨i, hi_eq ▸ hpos, ?_⟩
  rw [symmMinPosEig_def, hset_eq, hi_eq]
  exact le_antisymm
    (csInf_le ⟨0, fun _ h ↦ (Finset.mem_filter.mp h).2.le⟩ (hi_eq ▸ hmem))
    (le_csInf hs_ne fun r hr ↦ hi_eq ▸ Finset.min'_le s r hr)

/-- For a nonzero symmetric PSD matrix `S`, `0 < symmMaxEig S hS`. -/
theorem symmMaxEig_pos_of_ne_zero {S : Matrix n n ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    0 < symmMaxEig S hS.isHermitian.isSymm := by
  have _ : Nonempty n := nonempty_of_ne_zero hS0
  rw [symmMaxEig_of_nonempty]
  obtain ⟨i, hi⟩ := exists_pos_eigenvalue_of_posSemidef_ne_zero hS hS0
  exact hi.trans_le
    ((isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).eigenvalues_le_maxEigenvalue i)

/-- For a nonzero symmetric PSD matrix `S`, `0 < symmMinPosEig S hS`. -/
theorem symmMinPosEig_pos_of_ne_zero {S : Matrix n n ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    0 < symmMinPosEig S hS.isHermitian.isSymm := by
  obtain ⟨_, hpos, heq⟩ := exists_min_pos_eigenvalue hS hS0
  rwa [heq]

/-- `symmMinPosEig S hS ≤ symmMaxEig S hS` for any symmetric PSD matrix `S`. -/
theorem symmMinPosEig_le_symmMaxEig {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    symmMinPosEig S hS.isHermitian.isSymm ≤ symmMaxEig S hS.isHermitian.isSymm := by
  by_cases hS0 : S = 0
  · subst hS0
    have hemp : {r : ℝ | 0 < r ∧ ∃ i : n,
        (isHermitian_iff_isSymm.mpr
          (isSymm_zero : (0 : Matrix n n ℝ).IsSymm)).eigenvalues i = r} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hr i hi
      have h0 := (isHermitian_iff_isSymm.mpr
        (isSymm_zero : (0 : Matrix n n ℝ).IsSymm)).eigenvalues_eq_zero_iff.mpr rfl
      rw [congrFun h0 i, Pi.zero_apply] at hi
      exact hr.ne hi
    rw [symmMinPosEig_def, hemp, Real.sInf_empty]
    by_cases hne : Nonempty n
    · have _ : Nonempty n := hne
      rw [symmMaxEig_of_nonempty]
      exact IsHermitian.maxEigenvalue_zero.ge
    · have _ : IsEmpty n := not_nonempty_iff.mp hne
      rw [symmMaxEig_of_isEmpty]
  · have _ : Nonempty n := nonempty_of_ne_zero hS0
    obtain ⟨i, hi⟩ := exists_pos_eigenvalue_of_posSemidef_ne_zero hS hS0
    rw [symmMinPosEig_def, symmMaxEig_of_nonempty]
    have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∃ j : n,
        (isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).eigenvalues j = r} :=
      ⟨0, fun _ h ↦ h.1.le⟩
    exact (csInf_le hbdd ⟨hi, i, rfl⟩).trans
      ((isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).eigenvalues_le_maxEigenvalue i)

/-- For a nonzero symmetric PSD matrix `S`, `1 ≤ symmPosCond S hS`. -/
theorem one_le_symmPosCond_of_ne_zero {S : Matrix n n ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    1 ≤ symmPosCond S hS.isHermitian.isSymm := by
  rw [symmPosCond_def]
  exact (one_le_div (symmMinPosEig_pos_of_ne_zero hS hS0)).2 (symmMinPosEig_le_symmMaxEig hS)

/-- Upper Rayleigh norm bound `‖S.toEuclideanLin x‖ ^ 2 ≤ symmMaxEig S ^ 2 * ‖x‖ ^ 2`
for PSD `S`. -/
theorem norm_toEuclideanLin_sq_le_symmMaxEig_sq {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ n) :
    ‖S.toEuclideanLin x‖ ^ 2 ≤ symmMaxEig S hS.isHermitian.isSymm ^ 2 * ‖x‖ ^ 2 := by
  by_cases hne : Nonempty n
  · have _ : Nonempty n := hne
    have hnorm : ‖S.toEuclideanLin x‖ ≤ ‖S‖ * ‖x‖ :=
      S.toEuclideanLin.toContinuousLinearMap.le_opNorm x
    rw [hS.l2_opNorm_eq_maxEigenvalue] at hnorm
    rw [symmMaxEig_of_nonempty]
    have hmax : 0 ≤ (isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).maxEigenvalue := by
      have h0 :=
        (isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).posSemidef_iff_minEigenvalue_nonneg.mp hS
      exact h0.trans
        (isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).minEigenvalue_le_maxEigenvalue
    nlinarith [norm_nonneg (S.toEuclideanLin x), norm_nonneg x]
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    have hx0 : x = 0 := Subsingleton.elim _ _
    simp [hx0]

private lemma eig_repr_toEuclideanLin {S : Matrix n n ℝ} (hS : S.IsSymm)
    (z : EuclideanSpace ℝ n) (i : n) :
    let hH := isHermitian_iff_isSymm.mpr hS
    hH.eigenvectorBasis.repr (S.toEuclideanLin z) i =
      hH.eigenvalues i * hH.eigenvectorBasis.repr z i := by
  intro hH
  let b := hH.eigenvectorBasis
  have hsym : LinearMap.IsSymmetric S.toEuclideanLin := isSymmetric_toEuclideanLin_iff.mpr hS
  calc b.repr (S.toEuclideanLin z) i = ⟪b i, S.toEuclideanLin z⟫_ℝ := b.repr_apply_apply _ i
    _ = ⟪S.toEuclideanLin (b i), z⟫_ℝ := (hsym (b i) z).symm
    _ = ⟪hH.eigenvalues i • b i, z⟫_ℝ := by
        congr 1; ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j
    _ = hH.eigenvalues i * ⟪b i, z⟫_ℝ := real_inner_smul_left _ _ _
    _ = hH.eigenvalues i * b.repr z i := by rw [b.repr_apply_apply]

/-- Lower spectral bound on `LinearMap.range S.toEuclideanLin`: for PSD `S` and
`y ∈ LinearMap.range S.toEuclideanLin`,
`symmMinPosEig S ^ 2 * ‖y‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2`. -/
theorem symmMinPosEig_sq_mul_norm_sq_le_of_mem_range {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {y : EuclideanSpace ℝ n} (hy : y ∈ LinearMap.range S.toEuclideanLin) :
    symmMinPosEig S hS.isHermitian.isSymm ^ 2 * ‖y‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2 := by
  by_cases hS0 : S = 0
  · subst hS0
    obtain ⟨x, rfl⟩ := hy
    simp
  · obtain ⟨x, rfl⟩ := hy
    have hH := isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm
    let b := hH.eigenvectorBasis
    have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∃ j : n, hH.eigenvalues j = r} :=
      ⟨0, fun _ h ↦ h.1.le⟩
    have hmin_nn : 0 ≤ symmMinPosEig S hS.isHermitian.isSymm :=
      (symmMinPosEig_pos_of_ne_zero hS hS0).le
    have hnorm_y : ‖S.toEuclideanLin x‖ ^ 2 = ∑ i : n, (hH.eigenvalues i * b.repr x i) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eig_repr_toEuclideanLin hS.isHermitian.isSymm x i, Real.norm_eq_abs, sq_abs]
    have hnorm_Sy : ‖S.toEuclideanLin (S.toEuclideanLin x)‖ ^ 2 =
        ∑ i : n, (hH.eigenvalues i * (hH.eigenvalues i * b.repr x i)) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eig_repr_toEuclideanLin hS.isHermitian.isSymm _ i,
        eig_repr_toEuclideanLin hS.isHermitian.isSymm x i, Real.norm_eq_abs, sq_abs]
    rw [hnorm_y, hnorm_Sy, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heig_nn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hS i
    rcases eq_or_lt_of_le heig_nn with h0 | hpos
    · simp [← h0]
    · have hle : symmMinPosEig S hS.isHermitian.isSymm ≤ hH.eigenvalues i :=
        csInf_le hbdd ⟨hpos, i, rfl⟩
      have hsq : symmMinPosEig S hS.isHermitian.isSymm ^ 2 ≤ hH.eigenvalues i ^ 2 := by nlinarith
      calc symmMinPosEig S hS.isHermitian.isSymm ^ 2 * (hH.eigenvalues i * b.repr x i) ^ 2
          ≤ hH.eigenvalues i ^ 2 * (hH.eigenvalues i * b.repr x i) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (hH.eigenvalues i * (hH.eigenvalues i * b.repr x i)) ^ 2 := by ring

/-- Upper norm bound `‖M.toEuclideanLin x‖ ^ 2 ≤ symmMaxEig (Mᵀ * M) * ‖x‖ ^ 2`. -/
theorem norm_toEuclideanLin_sq_le_gram_symmMaxEig {m : Type*} [Fintype m] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    ‖M.toEuclideanLin x‖ ^ 2 ≤
      symmMaxEig (Mᵀ * M) (isSymm_gram M) * ‖x‖ ^ 2 := by
  by_cases hne : Nonempty n
  · have _ : Nonempty n := hne
    have h1 : ‖M.toEuclideanLin x‖ ^ 2 = ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial,
        ofLp_toEuclideanLin_apply, ofLp_toEuclideanLin_apply, ← mulVec_mulVec, dotProduct_mulVec,
        ← transpose_transpose M, vecMul_transpose, transpose_transpose]
    have h2 := (isHermitian_iff_isSymm.mpr
      (isSymm_gram M)).re_inner_le_maxEigenvalue_mul_norm_sq x
    rw [RCLike.re_to_real] at h2
    rw [symmMaxEig_of_nonempty]
    linarith
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    have hx0 : x = 0 := Subsingleton.elim _ _
    simp [hx0]

/-- Lower range bound `symmMinPosEig (Mᵀ * M) * ‖y‖ ^ 2 ≤ ‖Mᵀ.toEuclideanLin y‖ ^ 2`
for `y ∈ LinearMap.range M.toEuclideanLin`. -/
theorem gram_symmMinPosEig_mul_norm_sq_le_of_mem_range {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m n ℝ) {y : EuclideanSpace ℝ m} (hy : y ∈ LinearMap.range M.toEuclideanLin) :
    symmMinPosEig (Mᵀ * M) (isSymm_gram M) * ‖y‖ ^ 2 ≤
      ‖Mᵀ.toEuclideanLin y‖ ^ 2 := by
  have hG : (Mᵀ * M).PosSemidef := posSemidef_gram M
  obtain ⟨x, rfl⟩ := hy
  have hy_norm : ‖M.toEuclideanLin x‖ ^ 2 = ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial,
      ofLp_toEuclideanLin_apply, ofLp_toEuclideanLin_apply, ← mulVec_mulVec, dotProduct_mulVec,
      ← transpose_transpose M, vecMul_transpose, transpose_transpose]
  have hMTy_norm : ‖Mᵀ.toEuclideanLin (M.toEuclideanLin x)‖ ^ 2 =
      ‖(Mᵀ * M).toEuclideanLin x‖ ^ 2 := by
    congr 2; ext i; simp [mulVec_mulVec]
  have hH := isHermitian_iff_isSymm.mpr (isSymm_gram M)
  let b := hH.eigenvectorBasis
  have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∃ j : n, hH.eigenvalues j = r} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have hquad : ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ = ∑ i : n, hH.eigenvalues i * b.repr x i ^ 2 := by
    rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eig_repr_toEuclideanLin (isSymm_gram M) x i]
    ring
  have hsq : ‖(Mᵀ * M).toEuclideanLin x‖ ^ 2 = ∑ i : n, hH.eigenvalues i ^ 2 * b.repr x i ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eig_repr_toEuclideanLin (isSymm_gram M) x i, Real.norm_eq_abs, sq_abs]
    ring
  rw [hy_norm, hMTy_norm, hquad, hsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig_nn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hG i
  rcases eq_or_lt_of_le heig_nn with h0 | hpos
  · simp [← h0]
  · have hle : symmMinPosEig (Mᵀ * M) (isSymm_gram M) ≤ hH.eigenvalues i :=
      csInf_le hbdd ⟨hpos, i, rfl⟩
    have hnonneg : 0 ≤ hH.eigenvalues i * b.repr x i ^ 2 :=
      mul_nonneg heig_nn (sq_nonneg (b.repr x i))
    nlinarith

/-- For a symmetric PSD matrix `S`, `singularMax S = symmMaxEig S hS`. -/
theorem singularMax_posSemidef_eq_symmMaxEig {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    singularMax S = symmMaxEig S hS.isHermitian.isSymm := by
  by_cases hne : Nonempty n
  · have _ : Nonempty n := hne
    have hS2 : (Sᵀ * S).PosSemidef := posSemidef_gram S
    have hnormS : ‖S‖ = symmMaxEig S hS.isHermitian.isSymm := by
      rw [hS.l2_opNorm_eq_maxEigenvalue, symmMaxEig_of_nonempty]
    have hnormS2 : ‖Sᵀ * S‖ = symmMaxEig (Sᵀ * S) (isSymm_gram S) := by
      rw [hS2.l2_opNorm_eq_maxEigenvalue, symmMaxEig_of_nonempty]
    have hCstar : ‖Sᵀ * S‖ = ‖S‖ ^ 2 := by
      have h := CStarRing.norm_star_mul_self (x := S)
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← sq] at h
      exact h
    unfold singularMax
    rw [← hnormS2, hCstar, hnormS]
    exact Real.sqrt_sq (by rw [← hnormS]; exact norm_nonneg S)
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    unfold singularMax
    rw [symmMaxEig_of_isEmpty, symmMaxEig_of_isEmpty, Real.sqrt_zero]

end SpectralProperties

/-! ### 3. Kronecker Sum Spectrum (Lemma 1) and Source Discrepancy Counterexamples -/

section KroneckerSum

private lemma mem_range_eigenvalues_iff {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (r : ℝ) :
    (∃ i : n, (isHermitian_iff_isSymm.mpr hS).eigenvalues i = r) ↔
      ∃ v : EuclideanSpace ℝ n, ‖v‖ = 1 ∧ S.toEuclideanLin v = r • v := by
  let hH := isHermitian_iff_isSymm.mpr hS
  let b := hH.eigenvectorBasis
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨b i, b.norm_eq_one i, ?_⟩
    ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j
  · rintro ⟨v, hv1, heig⟩
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    obtain ⟨i, hi⟩ : ∃ i : n, b.repr v i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0; apply b.repr.injective; ext i; simp [hall i]
    refine ⟨i, ?_⟩
    have hsym : LinearMap.IsSymmetric S.toEuclideanLin := isSymmetric_toEuclideanLin_iff.mpr hS
    have h1 : ⟪b i, S.toEuclideanLin v⟫_ℝ = r * b.repr v i := by
      rw [heig, real_inner_smul_right, b.repr_apply_apply]
    have h2 : ⟪b i, S.toEuclideanLin v⟫_ℝ = hH.eigenvalues i * b.repr v i := by
      calc ⟪b i, S.toEuclideanLin v⟫_ℝ = ⟪S.toEuclideanLin (b i), v⟫_ℝ := (hsym (b i) v).symm
        _ = ⟪hH.eigenvalues i • b i, v⟫_ℝ := by
            congr 1; ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j
        _ = hH.eigenvalues i * b.repr v i := by
            rw [real_inner_smul_left, b.repr_apply_apply]
    exact mul_right_cancel₀ hi (h2.symm.trans h1)

/-- Symmetry of the Kronecker sum `P ⊗ₖ 1 + 1 ⊗ₖ Q`. -/
theorem isSymm_kronecker_sum {m n : Type*} [DecidableEq m] [DecidableEq n]
    {P : Matrix m m ℝ} {Q : Matrix n n ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm) :
    (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q).IsSymm := by
  rw [IsSymm, transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
    transpose_one, transpose_one, hP, hQ]

private lemma posSemidef_kronecker_sum {m n : Type*} [Finite m] [Finite n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q).PosSemidef := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_kronecker_sum hP.isHermitian.isSymm hQ.isHermitian.isSymm, fun x ↦ ?_⟩
  simp only [star_trivial, add_mulVec, dotProduct_add]
  have h1 : 0 ≤ dotProduct x ((P ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ x) := by
    simp only [dotProduct, mulVec, kronecker_apply, Fintype.sum_prod_type]
    have hre : (∑ i : m, ∑ j : n, x (i, j) *
        ∑ i' : m, ∑ j' : n, P i i' * (1 : Matrix n n ℝ) j j' * x (i', j')) =
        ∑ j : n, dotProduct (fun i : m ↦ x (i, j)) (P *ᵥ fun i : m ↦ x (i, j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct, mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hre]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (fun i : m ↦ x (i, j))
  have h2 : 0 ≤ dotProduct x (((1 : Matrix m m ℝ) ⊗ₖ Q) *ᵥ x) := by
    simp only [dotProduct, mulVec, kronecker_apply, Fintype.sum_prod_type]
    have hre : (∑ i : m, ∑ j : n, x (i, j) *
        ∑ i' : m, ∑ j' : n, (1 : Matrix m m ℝ) i i' * Q j j' * x (i', j')) =
        ∑ i : m, dotProduct (fun j : n ↦ x (i, j)) (Q *ᵥ fun j : n ↦ x (i, j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct, mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hre]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (fun j : n ↦ x (i, j))
  linarith

private def kronVec {m n : Type*}
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) : EuclideanSpace ℝ (m × n) :=
  WithLp.toLp 2 fun p : m × n ↦ u.ofLp p.1 * v.ofLp p.2

private lemma inner_kronVec {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : EuclideanSpace ℝ m) (v₁ v₂ : EuclideanSpace ℝ n) :
    ⟪kronVec u₁ v₁, kronVec u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  simp only [kronVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_kronVec {m n : Type*} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ‖kronVec u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖kronVec u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_kronVec, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).1 hsq

private lemma kronVec_smul_left {m n : Type*}
    (c : ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    kronVec (c • u) v = c • kronVec u v := by
  ext ⟨i, j⟩; simp [kronVec, mul_assoc]

private lemma kronVec_smul_right {m n : Type*}
    (u : EuclideanSpace ℝ m) (c : ℝ) (v : EuclideanSpace ℝ n) :
    kronVec u (c • v) = c • kronVec u v := by
  ext ⟨i, j⟩; simp [kronVec]; ring

private lemma kronVec_parseval {m n : Type*} [Fintype m] [Fintype n]
    (bP : OrthonormalBasis m ℝ (EuclideanSpace ℝ m))
    (bQ : OrthonormalBasis n ℝ (EuclideanSpace ℝ n))
    (z : EuclideanSpace ℝ (m × n)) :
    ∑ p : m × n, ⟪kronVec (bP p.1) (bQ p.2), z⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
  have hinner : ∀ (r : m) (s : n),
      ⟪kronVec (bP r) (bQ s), z⟫_ℝ =
        bP.repr (WithLp.toLp 2 fun i : m ↦
          bQ.repr (WithLp.toLp 2 fun j : n ↦ z.ofLp (i, j)) s) r := by
    intro r s
    simp only [kronVec, OrthonormalBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Fintype.sum_prod_type]
  calc ∑ r : m, ∑ s : n, ⟪kronVec (bP r) (bQ s), z⟫_ℝ ^ 2
      = ∑ s : n, ∑ r : m, (bP.repr (WithLp.toLp 2 fun i : m ↦
          bQ.repr (WithLp.toLp 2 fun j : n ↦ z.ofLp (i, j)) s) r) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hinner]
    _ = ∑ s : n, ∑ i : m,
          (bQ.repr (WithLp.toLp 2 fun j : n ↦ z.ofLp (i, j)) s) ^ 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hn := congrArg (· ^ 2)
          (bP.repr.norm_map (WithLp.toLp 2 fun i : m ↦
            bQ.repr (WithLp.toLp 2 fun j : n ↦ z.ofLp (i, j)) s))
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hn
        exact hn
    _ = ∑ i : m, ∑ s : n,
          (bQ.repr (WithLp.toLp 2 fun j : n ↦ z.ofLp (i, j)) s) ^ 2 := Finset.sum_comm
    _ = ∑ i : m, ∑ j : n, z.ofLp (i, j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hn := congrArg (· ^ 2)
          (bQ.repr.norm_map (WithLp.toLp 2 fun j : n ↦ z.ofLp (i, j)))
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hn
        exact hn
    _ = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]

private lemma kronVec_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (bP : OrthonormalBasis m ℝ (EuclideanSpace ℝ m))
    (bQ : OrthonormalBasis n ℝ (EuclideanSpace ℝ n))
    (z : EuclideanSpace ℝ (m × n)) :
    (∀ p : m × n, ⟪kronVec (bP p.1) (bQ p.2), z⟫_ℝ = 0) ↔ z = 0 := by
  refine ⟨fun hall ↦ ?_, fun hz p ↦ by simp [hz]⟩
  have hnorm : ‖z‖ ^ 2 = 0 := by
    rw [← kronVec_parseval bP bQ z]
    simp [hall]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)

private lemma kronecker_sum_toEuclideanLin_kronVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m m ℝ) (Q : Matrix n n ℝ)
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q).toEuclideanLin (kronVec u v) =
      kronVec (P.toEuclideanLin u) v + kronVec u (Q.toEuclideanLin v) := by
  ext ⟨i, j⟩
  rw [ofLp_toEuclideanLin_apply, WithLp.ofLp_add]
  simp only [Pi.add_apply, mulVec, dotProduct, Matrix.add_apply, kroneckerMap_apply, kronVec,
    ofLp_toEuclideanLin_apply, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ i' : m, ∑ j' : n,
      P i i' * (1 : Matrix n n ℝ) j j' * (u.ofLp i' * v.ofLp j') =
      (∑ i' : m, P i i' * u.ofLp i') * v.ofLp j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : ∑ i' : m, ∑ j' : n,
      (1 : Matrix m m ℝ) i i' * Q j j' * (u.ofLp i' * v.ofLp j') =
      u.ofLp i * ∑ j' : n, Q j j' * v.ofLp j' := by
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply, ↓reduceIte, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ by ring
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2]

private lemma kronecker_sum_inner_kronVec_eigenvector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (z : EuclideanSpace ℝ (m × n)) (p : m × n) :
    let hHP := isHermitian_iff_isSymm.mpr hP
    let hHQ := isHermitian_iff_isSymm.mpr hQ
    let K := P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q
    ⟪kronVec (hHP.eigenvectorBasis p.1) (hHQ.eigenvectorBasis p.2), K.toEuclideanLin z⟫_ℝ =
      (hHP.eigenvalues p.1 + hHQ.eigenvalues p.2) *
        ⟪kronVec (hHP.eigenvectorBasis p.1) (hHQ.eigenvectorBasis p.2), z⟫_ℝ := by
  intro hHP hHQ K
  have hsym : LinearMap.IsSymmetric K.toEuclideanLin :=
    isSymmetric_toEuclideanLin_iff.mpr (isSymm_kronecker_sum hP hQ)
  have hu : P.toEuclideanLin (hHP.eigenvectorBasis p.1) =
      hHP.eigenvalues p.1 • hHP.eigenvectorBasis p.1 := by
    ext i; exact congrFun (hHP.mulVec_eigenvectorBasis p.1) i
  have hv : Q.toEuclideanLin (hHQ.eigenvectorBasis p.2) =
      hHQ.eigenvalues p.2 • hHQ.eigenvectorBasis p.2 := by
    ext j; exact congrFun (hHQ.mulVec_eigenvectorBasis p.2) j
  have hKv : K.toEuclideanLin (kronVec (hHP.eigenvectorBasis p.1) (hHQ.eigenvectorBasis p.2)) =
      (hHP.eigenvalues p.1 + hHQ.eigenvalues p.2) •
        kronVec (hHP.eigenvectorBasis p.1) (hHQ.eigenvectorBasis p.2) := by
    rw [kronecker_sum_toEuclideanLin_kronVec, hu, hv, kronVec_smul_left, kronVec_smul_right,
      ← add_smul]
  calc ⟪kronVec (hHP.eigenvectorBasis p.1) (hHQ.eigenvectorBasis p.2), K.toEuclideanLin z⟫_ℝ
      = ⟪K.toEuclideanLin (kronVec (hHP.eigenvectorBasis p.1) (hHQ.eigenvectorBasis p.2)), z⟫_ℝ :=
          (hsym _ z).symm
    _ = ⟪(hHP.eigenvalues p.1 + hHQ.eigenvalues p.2) •
          kronVec (hHP.eigenvectorBasis p.1) (hHQ.eigenvectorBasis p.2), z⟫_ℝ := by rw [hKv]
    _ = (hHP.eigenvalues p.1 + hHQ.eigenvalues p.2) *
          ⟪kronVec (hHP.eigenvectorBasis p.1) (hHQ.eigenvectorBasis p.2), z⟫_ℝ :=
          real_inner_smul_left _ _ _

private lemma kronecker_sum_eigenvalue_of_eigenvectors {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) {α β : ℝ}
    (hα : ∃ i : m, (isHermitian_iff_isSymm.mpr hP).eigenvalues i = α)
    (hβ : ∃ j : n, (isHermitian_iff_isSymm.mpr hQ).eigenvalues j = β) :
    ∃ p : m × n,
      (isHermitian_iff_isSymm.mpr (isSymm_kronecker_sum hP hQ)).eigenvalues p = α + β := by
  obtain ⟨u, hu1, hu⟩ := (mem_range_eigenvalues_iff hP α).1 hα
  obtain ⟨v, hv1, hv⟩ := (mem_range_eigenvalues_iff hQ β).1 hβ
  refine (mem_range_eigenvalues_iff (isSymm_kronecker_sum hP hQ) (α + β)).2
    ⟨kronVec u v, ?_, ?_⟩
  · rw [norm_kronVec, hu1, hv1, mul_one]
  · rw [kronecker_sum_toEuclideanLin_kronVec, hu, hv, kronVec_smul_left, kronVec_smul_right,
      ← add_smul]

/-- **Repaired Lemma 1 (maximal eigenvalue of Kronecker sum)**: for nonzero symmetric PSD matrices
`P : Matrix m m ℝ` and `Q : Matrix n n ℝ`,
`symmMaxEig (P ⊗ₖ 1 + 1 ⊗ₖ Q) = symmMaxEig P + symmMaxEig Q`. -/
theorem kronecker_sum_symmMaxEig_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) :
    symmMaxEig (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q)
      (isSymm_kronecker_sum hP.isHermitian.isSymm hQ.isHermitian.isSymm) =
      symmMaxEig P hP.isHermitian.isSymm + symmMaxEig Q hQ.isHermitian.isSymm := by
  have _ : Nonempty m := nonempty_of_ne_zero hP0
  have _ : Nonempty n := nonempty_of_ne_zero hQ0
  let K := P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q
  have hKsym : K.IsSymm := isSymm_kronecker_sum hP.isHermitian.isSymm hQ.isHermitian.isSymm
  have hHP := isHermitian_iff_isSymm.mpr hP.isHermitian.isSymm
  have hHQ := isHermitian_iff_isSymm.mpr hQ.isHermitian.isSymm
  have hHK := isHermitian_iff_isSymm.mpr hKsym
  refine le_antisymm ?_ ?_
  · rw [symmMaxEig_of_nonempty, symmMaxEig_of_nonempty, symmMaxEig_of_nonempty]
    refine maxEigenvalue_le_of_forall_dotProduct_le hHK fun x ↦ ?_
    let bP := hHP.eigenvectorBasis
    let bQ := hHQ.eigenvectorBasis
    let vx := WithLp.toLp 2 x
    have hquad : dotProduct x (K *ᵥ x) =
        ∑ p : m × n, (hHP.eigenvalues p.1 + hHQ.eigenvalues p.2) *
          ⟪kronVec (bP p.1) (bQ p.2), vx⟫_ℝ ^ 2 := by
      have hKv : dotProduct x (K *ᵥ x) = ⟪vx, K.toEuclideanLin vx⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin_apply,
          dotProduct_comm]
      have hlin : ∀ z : EuclideanSpace ℝ (m × n),
          ⟪vx, z⟫_ℝ = ∑ p : m × n,
            ⟪kronVec (bP p.1) (bQ p.2), vx⟫_ℝ * ⟪kronVec (bP p.1) (bQ p.2), z⟫_ℝ := by
        intro z
        have hp1 := kronVec_parseval bP bQ (vx + z)
        have hp2 := kronVec_parseval bP bQ vx
        have hp3 := kronVec_parseval bP bQ z
        rw [norm_add_sq_real] at hp1
        simp only [inner_add_right, add_sq, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum] at hp1
        linarith
      rw [hKv, hlin (K.toEuclideanLin vx)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [kronecker_sum_inner_kronVec_eigenvector hP.isHermitian.isSymm hQ.isHermitian.isSymm vx p]
      ring
    have hnorm : dotProduct x x =
        ∑ p : m × n, ⟪kronVec (bP p.1) (bQ p.2), vx⟫_ℝ ^ 2 := by
      have h1 : dotProduct x x = ‖vx‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [h1, ← kronVec_parseval bP bQ vx]
    rw [hquad, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hle : hHP.eigenvalues p.1 + hHQ.eigenvalues p.2 ≤ hHP.maxEigenvalue + hHQ.maxEigenvalue :=
      add_le_add (hHP.eigenvalues_le_maxEigenvalue p.1) (hHQ.eigenvalues_le_maxEigenvalue p.2)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · obtain ⟨i, hi⟩ := hHP.isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨j, hj⟩ := hHQ.isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨p, hp⟩ := kronecker_sum_eigenvalue_of_eigenvectors hP.isHermitian.isSymm
      hQ.isHermitian.isSymm ⟨i, hi⟩ ⟨j, hj⟩
    rw [symmMaxEig_of_nonempty, symmMaxEig_of_nonempty, symmMaxEig_of_nonempty]
    exact hp.symm.trans_le (hHK.eigenvalues_le_maxEigenvalue p)

/-- **Repaired Lemma 1 (minimal positive eigenvalue of Kronecker sum)**: for nonzero symmetric PSD
matrices `P : Matrix m m ℝ` and `Q : Matrix n n ℝ` with nontrivial kernels (`∃ u ≠ 0, P u = 0`
and `∃ v ≠ 0, Q v = 0`),
`symmMinPosEig (P ⊗ₖ 1 + 1 ⊗ₖ Q) = min (symmMinPosEig P) (symmMinPosEig Q)`. -/
theorem kronecker_sum_symmMinPosEig_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPker : ∃ u : EuclideanSpace ℝ m, u ≠ 0 ∧ P.toEuclideanLin u = 0)
    (hQker : ∃ v : EuclideanSpace ℝ n, v ≠ 0 ∧ Q.toEuclideanLin v = 0) :
    symmMinPosEig (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q)
      (isSymm_kronecker_sum hP.isHermitian.isSymm hQ.isHermitian.isSymm) =
      min (symmMinPosEig P hP.isHermitian.isSymm) (symmMinPosEig Q hQ.isHermitian.isSymm) := by
  have _ : Nonempty m := nonempty_of_ne_zero hP0
  have _ : Nonempty n := nonempty_of_ne_zero hQ0
  let K := P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q
  have hKsym : K.IsSymm := isSymm_kronecker_sum hP.isHermitian.isSymm hQ.isHermitian.isSymm
  have hKpsd : K.PosSemidef := posSemidef_kronecker_sum hP hQ
  have hHP := isHermitian_iff_isSymm.mpr hP.isHermitian.isSymm
  have hHQ := isHermitian_iff_isSymm.mpr hQ.isHermitian.isSymm
  have hHK := isHermitian_iff_isSymm.mpr hKsym
  have hK0 : K ≠ 0 := by
    intro h0
    have hmax : symmMaxEig K hKsym =
        symmMaxEig P hP.isHermitian.isSymm + symmMaxEig Q hQ.isHermitian.isSymm :=
      kronecker_sum_symmMaxEig_eq hP hQ hP0 hQ0
    have hpos : 0 < symmMaxEig P hP.isHermitian.isSymm + symmMaxEig Q hQ.isHermitian.isSymm :=
      add_pos (symmMaxEig_pos_of_ne_zero hP hP0) (symmMaxEig_pos_of_ne_zero hQ hQ0)
    simp only [h0] at hmax
    rw [symmMaxEig_of_nonempty] at hmax
    have h0' : (isHermitian_iff_isSymm.mpr
        (isSymm_zero : (0 : Matrix (m × n) (m × n) ℝ).IsSymm)).maxEigenvalue = 0 :=
      IsHermitian.maxEigenvalue_zero
    linarith
  have hbddP : BddBelow {r : ℝ | 0 < r ∧ ∃ i : m, hHP.eigenvalues i = r} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have hbddQ : BddBelow {r : ℝ | 0 < r ∧ ∃ j : n, hHQ.eigenvalues j = r} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have hbddK : BddBelow {r : ℝ | 0 < r ∧ ∃ p : m × n, hHK.eigenvalues p = r} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have h0P : ∃ i₀ : m, hHP.eigenvalues i₀ = 0 := by
    obtain ⟨u, hu0, hu⟩ := hPker
    refine (mem_range_eigenvalues_iff hP.isHermitian.isSymm 0).2 ⟨‖u‖⁻¹ • u, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    · rw [map_smul, hu, smul_zero, zero_smul]
  have h0Q : ∃ j₀ : n, hHQ.eigenvalues j₀ = 0 := by
    obtain ⟨v, hv0, hv⟩ := hQker
    refine (mem_range_eigenvalues_iff hQ.isHermitian.isSymm 0).2 ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    · rw [map_smul, hv, smul_zero, zero_smul]
  refine le_antisymm ?_ ?_
  · obtain ⟨i_min, hi_pos, hi_eq⟩ := exists_min_pos_eigenvalue hP hP0
    obtain ⟨j_min, hj_pos, hj_eq⟩ := exists_min_pos_eigenvalue hQ hQ0
    obtain ⟨i₀, hi₀⟩ := h0P
    obtain ⟨j₀, hj₀⟩ := h0Q
    obtain ⟨p1, hp1⟩ := kronecker_sum_eigenvalue_of_eigenvectors hP.isHermitian.isSymm
      hQ.isHermitian.isSymm ⟨i_min, rfl⟩ ⟨j₀, hj₀⟩
    obtain ⟨p2, hp2⟩ := kronecker_sum_eigenvalue_of_eigenvectors hP.isHermitian.isSymm
      hQ.isHermitian.isSymm ⟨i₀, hi₀⟩ ⟨j_min, rfl⟩
    rw [add_zero] at hp1
    rw [zero_add] at hp2
    rw [hi_eq, hj_eq]
    exact le_min
      (csInf_le hbddK ⟨hi_pos, p1, hp1⟩)
      (csInf_le hbddK ⟨hj_pos, p2, hp2⟩)
  · obtain ⟨p, hp_pos, hp_eq⟩ := exists_min_pos_eigenvalue hKpsd hK0
    rw [hp_eq]
    obtain ⟨w, hw1, hw⟩ := (mem_range_eigenvalues_iff hKsym (hHK.eigenvalues p)).1 ⟨p, rfl⟩
    let bP := hHP.eigenvectorBasis
    let bQ := hHQ.eigenvectorBasis
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    obtain ⟨q, hq⟩ : ∃ q : m × n, ⟪kronVec (bP q.1) (bQ q.2), w⟫_ℝ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw0 ((kronVec_eq_zero_iff bP bQ w).1 hall)
    have hr_eig : hHK.eigenvalues p = hHP.eigenvalues q.1 + hHQ.eigenvalues q.2 := by
      have h1 : ⟪kronVec (bP q.1) (bQ q.2), K.toEuclideanLin w⟫_ℝ =
          hHK.eigenvalues p * ⟪kronVec (bP q.1) (bQ q.2), w⟫_ℝ := by
        rw [hw, real_inner_smul_right]
      have h2 := kronecker_sum_inner_kronVec_eigenvector hP.isHermitian.isSymm
        hQ.isHermitian.isSymm w q
      exact mul_right_cancel₀ hq (h1.symm.trans h2)
    have hα_nn : 0 ≤ hHP.eigenvalues q.1 := hHP.posSemidef_iff_eigenvalues_nonneg.mp hP q.1
    have hβ_nn : 0 ≤ hHQ.eigenvalues q.2 := hHQ.posSemidef_iff_eigenvalues_nonneg.mp hQ q.2
    rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
    · have hβpos : 0 < hHQ.eigenvalues q.2 := by linarith
      exact (min_le_right _ _).trans ((csInf_le hbddQ ⟨hβpos, q.2, rfl⟩).trans (by linarith))
    · exact (min_le_left _ _).trans ((csInf_le hbddP ⟨hαpos, q.1, rfl⟩).trans (by linarith))

/-- For a symmetric PSD matrix `S`, `singularMinPos S = symmMinPosEig S hS`. -/
theorem singularMinPos_posSemidef_eq_symmMinPosEig {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    singularMinPos S = symmMinPosEig S hS.isHermitian.isSymm := by
  by_cases hS0 : S = 0
  · subst hS0
    unfold singularMinPos
    have h0 : symmMinPosEig (0 : Matrix n n ℝ) isSymm_zero = 0 := by
      have hemp : {r : ℝ | 0 < r ∧ ∃ i : n,
          (isHermitian_iff_isSymm.mpr
            (isSymm_zero : (0 : Matrix n n ℝ).IsSymm)).eigenvalues i = r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
        intro hr i hi
        have he := (isHermitian_iff_isSymm.mpr
          (isSymm_zero : (0 : Matrix n n ℝ).IsSymm)).eigenvalues_eq_zero_iff.mpr rfl
        rw [congrFun he i, Pi.zero_apply] at hi
        exact hr.ne hi
      rw [symmMinPosEig_def, hemp, Real.sInf_empty]
    have h0g : symmMinPosEig ((0 : Matrix n n ℝ)ᵀ * 0) (isSymm_gram 0) = 0 := by
      simpa only [transpose_zero, zero_mul] using h0
    rw [h0g, h0, Real.sqrt_zero]
  · have hS2 : (Sᵀ * S).PosSemidef := posSemidef_gram S
    have hS2_eq : Sᵀ * S = S * S := by rw [hS.isHermitian.isSymm.eq]
    have hS2_0 : Sᵀ * S ≠ 0 := by
      intro h0
      have hCstar : ‖Sᵀ * S‖ = ‖S‖ ^ 2 := by
        have h := CStarRing.norm_star_mul_self (x := S)
        rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← sq] at h
      rw [h0, norm_zero] at hCstar
      exact hS0 (norm_eq_zero.1 (sq_eq_zero_iff.1 hCstar.symm))
    have hmin_pos : 0 < symmMinPosEig S hS.isHermitian.isSymm :=
      symmMinPosEig_pos_of_ne_zero hS hS0
    have hmin2_pos : 0 < symmMinPosEig (Sᵀ * S) (isSymm_gram S) :=
      symmMinPosEig_pos_of_ne_zero hS2 hS2_0
    have hsq_eq : symmMinPosEig (Sᵀ * S) (isSymm_gram S) =
        symmMinPosEig S hS.isHermitian.isSymm ^ 2 := by
      have hH := isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm
      have hH2 := isHermitian_iff_isSymm.mpr (isSymm_gram S)
      have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∃ i : n, hH.eigenvalues i = r} :=
        ⟨0, fun _ h ↦ h.1.le⟩
      have hbdd2 : BddBelow {r : ℝ | 0 < r ∧ ∃ i : n, hH2.eigenvalues i = r} :=
        ⟨0, fun _ h ↦ h.1.le⟩
      refine le_antisymm ?_ ?_
      · obtain ⟨i_min, hi_pos, hi_eq⟩ := exists_min_pos_eigenvalue hS hS0
        have heig2 : ∃ j : n, hH2.eigenvalues j = hH.eigenvalues i_min ^ 2 := by
          refine (mem_range_eigenvalues_iff (isSymm_gram S) (hH.eigenvalues i_min ^ 2)).2
            ⟨hH.eigenvectorBasis i_min, hH.eigenvectorBasis.norm_eq_one i_min, ?_⟩
          have hv : S.toEuclideanLin (hH.eigenvectorBasis i_min) =
              hH.eigenvalues i_min • hH.eigenvectorBasis i_min := by
            ext k; exact congrFun (hH.mulVec_eigenvectorBasis i_min) k
          ext k
          have h1 := congrFun (congrArg WithLp.ofLp hv) k
          simp only [ofLp_toEuclideanLin_apply, hS2_eq, ← mulVec_mulVec, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul] at h1 ⊢
          rw [hH.mulVec_eigenvectorBasis i_min, mulVec_smul, Pi.smul_apply, smul_eq_mul, h1]
          ring
        obtain ⟨j, hj⟩ := heig2
        rw [hi_eq]
        exact csInf_le hbdd2 ⟨sq_pos_of_pos hi_pos, j, hj⟩
      · obtain ⟨j_min, hj_pos, hj_eq⟩ := exists_min_pos_eigenvalue hS2 hS2_0
        rw [hj_eq]
        obtain ⟨v, hv1, hv⟩ := (mem_range_eigenvalues_iff (isSymm_gram S)
          (hH2.eigenvalues j_min)).1 ⟨j_min, rfl⟩
        let b := hH.eigenvectorBasis
        have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
        obtain ⟨i, hi⟩ : ∃ i : n, b.repr v i ≠ 0 := by
          by_contra hall; push Not at hall
          apply hv0; apply b.repr.injective; ext i; simp [hall i]
        have h1 : ⟪b i, (Sᵀ * S).toEuclideanLin v⟫_ℝ = hH2.eigenvalues j_min * b.repr v i := by
          rw [hv, real_inner_smul_right, b.repr_apply_apply]
        have h2 : ⟪b i, (Sᵀ * S).toEuclideanLin v⟫_ℝ =
            hH.eigenvalues i ^ 2 * b.repr v i := by
          have hSS : (Sᵀ * S).toEuclideanLin v = S.toEuclideanLin (S.toEuclideanLin v) := by
            ext k; simp [hS2_eq, mulVec_mulVec]
          rw [hSS, ← b.repr_apply_apply, eig_repr_toEuclideanLin hS.isHermitian.isSymm _ i,
            eig_repr_toEuclideanLin hS.isHermitian.isSymm v i]; ring
        have heig_eq : hH2.eigenvalues j_min = hH.eigenvalues i ^ 2 :=
          mul_right_cancel₀ hi (h1.symm.trans h2)
        have heig_nn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hS i
        have heig_pos : 0 < hH.eigenvalues i := by
          rcases eq_or_lt_of_le heig_nn with h0 | hp
          · rw [← h0, zero_pow two_ne_zero] at heig_eq; linarith
          · exact hp
        have hle : symmMinPosEig S hS.isHermitian.isSymm ≤ hH.eigenvalues i :=
          csInf_le hbdd ⟨heig_pos, i, rfl⟩
        rw [heig_eq]
        nlinarith
    unfold singularMinPos
    rw [hsq_eq, Real.sqrt_sq hmin_pos.le]

/-- **Repaired Lemma 1 (maximal singular value of Kronecker sum)**: for nonzero symmetric PSD
matrices `P` and `Q`, `singularMax (P ⊗ₖ 1 + 1 ⊗ₖ Q) = singularMax P + singularMax Q`. -/
theorem kronecker_sum_singularMax_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) :
    singularMax (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q) =
      singularMax P + singularMax Q := by
  have hKpsd : (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q).PosSemidef :=
    posSemidef_kronecker_sum hP hQ
  rw [singularMax_posSemidef_eq_symmMaxEig hKpsd, singularMax_posSemidef_eq_symmMaxEig hP,
    singularMax_posSemidef_eq_symmMaxEig hQ, kronecker_sum_symmMaxEig_eq hP hQ hP0 hQ0]

/-- **Repaired Lemma 1 (minimal nonzero singular value of Kronecker sum)**: for nonzero symmetric
PSD matrices `P` and `Q` with nontrivial kernels,
`singularMinPos (P ⊗ₖ 1 + 1 ⊗ₖ Q) = min (singularMinPos P) (singularMinPos Q)`. -/
theorem kronecker_sum_singularMinPos_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPker : ∃ u : EuclideanSpace ℝ m, u ≠ 0 ∧ P.toEuclideanLin u = 0)
    (hQker : ∃ v : EuclideanSpace ℝ n, v ≠ 0 ∧ Q.toEuclideanLin v = 0) :
    singularMinPos (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q) =
      min (singularMinPos P) (singularMinPos Q) := by
  have hKpsd : (P ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ Q).PosSemidef :=
    posSemidef_kronecker_sum hP hQ
  rw [singularMinPos_posSemidef_eq_symmMinPosEig hKpsd,
    singularMinPos_posSemidef_eq_symmMinPosEig hP,
    singularMinPos_posSemidef_eq_symmMinPosEig hQ,
    kronecker_sum_symmMinPosEig_eq hP hQ hP0 hQ0 hPker hQker]

/-- **Source Discrepancy Counterexample 1 (non-symmetric matrices)**: for the `2 × 2` real matrices
`P = diag(1, 0)` and `Q = [[0, 1], [0, 0]]`, both have `singularMin P = singularMin Q = 0`,
`singularMax P = singularMax Q = 1`, and `singularMinPos P = singularMinPos Q = 1`, yet
`singularMax (P ⊗ₖ 1 + 1 ⊗ₖ Q) ≠ singularMax P + singularMax Q`. -/
theorem kronecker_lemma_counterexample_nonsymm :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
    singularMin P = 0 ∧ singularMin Q = 0 ∧
      singularMax P = 1 ∧ singularMax Q = 1 ∧
      singularMinPos P = 1 ∧ singularMinPos Q = 1 ∧
      singularMax (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Q) ≠
        singularMax P + singularMax Q := by
  intro P Q
  have hPTP : Pᵀ * P = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
  have hQTQ : Qᵀ * Q = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply]
  have hP_psd : P.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P], fun x ↦ ?_⟩
    simp [P, dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0)]
  have hQ_psd : (Qᵀ * Q).PosSemidef := posSemidef_gram Q
  have hQTQ0 : Qᵀ * Q ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 1) 1; rw [hQTQ] at this; simp at this
  have hP_max : symmMaxEig P hP_psd.isHermitian.isSymm = 1 := by
    rw [symmMaxEig_of_nonempty]
    refine le_antisymm ?_ ?_
    · refine maxEigenvalue_le_of_forall_dotProduct_le
        (isHermitian_iff_isSymm.mpr hP_psd.isHermitian.isSymm) fun x ↦ ?_
      simp [P, dotProduct, mulVec, Fin.sum_univ_two]; nlinarith [sq_nonneg (x 1)]
    · have h := (isHermitian_iff_isSymm.mpr
        hP_psd.isHermitian.isSymm).dotProduct_le_maxEigenvalue_mul ![1, 0]
      simpa [P, dotProduct, mulVec, Fin.sum_univ_two] using h
  have hP_smax : singularMax P = 1 := by
    rw [singularMax_posSemidef_eq_symmMaxEig hP_psd, hP_max]
  have hQ_smax : singularMax Q = 1 := by
    unfold singularMax
    have hmax : symmMaxEig (Qᵀ * Q) (isSymm_gram Q) = 1 := by
      rw [symmMaxEig_of_nonempty]
      refine le_antisymm ?_ ?_
      · refine maxEigenvalue_le_of_forall_dotProduct_le
          (isHermitian_iff_isSymm.mpr (isSymm_gram Q)) fun x ↦ ?_
        have hdot : dotProduct x ((Qᵀ * Q) *ᵥ x) = x 1 ^ 2 := by
          simp [Q, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring
        have hnorm : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 := by
          simp [dotProduct, Fin.sum_univ_two]; ring
        rw [hdot, hnorm]; nlinarith [sq_nonneg (x 0)]
      · have h := (isHermitian_iff_isSymm.mpr
          (isSymm_gram Q)).dotProduct_le_maxEigenvalue_mul ![0, 1]
        have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (Qᵀ * Q) *ᵥ ![0, 1] = 1 := by
          simp [Q, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
        have hnorm : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by
          simp [dotProduct, Fin.sum_univ_two]
        rw [hdot, hnorm, mul_one] at h; exact h
    rw [hmax, Real.sqrt_one]
  have hP_smin : singularMin P = 0 := by
    rw [singularMin_of_nonempty]
    have hle : (isHermitian_iff_isSymm.mpr (isSymm_gram P)).minEigenvalue ≤ 0 := by
      have h := (isHermitian_iff_isSymm.mpr
        (isSymm_gram P)).minEigenvalue_mul_dotProduct_le ![0, 1]
      have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (Pᵀ * P) *ᵥ ![0, 1] = 0 := by
        simp [P, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      have hnorm : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by
        simp [dotProduct, Fin.sum_univ_two]
      rw [hdot, hnorm, mul_one] at h; exact h
    have hge : 0 ≤ (isHermitian_iff_isSymm.mpr (isSymm_gram P)).minEigenvalue :=
      (isHermitian_iff_isSymm.mpr (isSymm_gram P)).posSemidef_iff_minEigenvalue_nonneg.mp
        (posSemidef_gram P)
    rw [le_antisymm hle hge, Real.sqrt_zero]
  have hQ_smin : singularMin Q = 0 := by
    rw [singularMin_of_nonempty]
    have hle : (isHermitian_iff_isSymm.mpr (isSymm_gram Q)).minEigenvalue ≤ 0 := by
      have h := (isHermitian_iff_isSymm.mpr
        (isSymm_gram Q)).minEigenvalue_mul_dotProduct_le ![1, 0]
      have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (Qᵀ * Q) *ᵥ ![1, 0] = 0 := by
        simp [Q, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      have hnorm : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
        simp [dotProduct, Fin.sum_univ_two]
      rw [hdot, hnorm, mul_one] at h; exact h
    have hge : 0 ≤ (isHermitian_iff_isSymm.mpr (isSymm_gram Q)).minEigenvalue :=
      (isHermitian_iff_isSymm.mpr (isSymm_gram Q)).posSemidef_iff_minEigenvalue_nonneg.mp
        hQ_psd
    rw [le_antisymm hle hge, Real.sqrt_zero]
  have hP_sminpos : singularMinPos P = 1 := by
    unfold singularMinPos
    have h1 : symmMinPosEig (Pᵀ * P) (isSymm_gram P) = 1 := by
      refine le_antisymm ?_ ?_
      · have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∃ i : Fin 2,
            (isHermitian_iff_isSymm.mpr (isSymm_gram P)).eigenvalues i = r} :=
          ⟨0, fun _ h ↦ h.1.le⟩
        obtain ⟨i, hi⟩ := (mem_range_eigenvalues_iff (isSymm_gram P) 1).2
          ⟨WithLp.toLp 2 ![1, 0], by
            have h2 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
            nlinarith [norm_nonneg (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))], by
            ext k; fin_cases k <;>
              simp [hPTP, mulVec, dotProduct, Fin.sum_univ_two]⟩
        exact csInf_le hbdd ⟨zero_lt_one, i, hi⟩
      · have hneP : {r : ℝ | 0 < r ∧ ∃ i : Fin 2,
            (isHermitian_iff_isSymm.mpr (isSymm_gram P)).eigenvalues i = r}.Nonempty := by
          obtain ⟨i, hi⟩ := (mem_range_eigenvalues_iff (isSymm_gram P) 1).2
            ⟨WithLp.toLp 2 ![1, 0], by
              have h2 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
              nlinarith [norm_nonneg (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))], by
              ext k; fin_cases k <;>
                simp [hPTP, mulVec, dotProduct, Fin.sum_univ_two]⟩
          exact ⟨1, zero_lt_one, i, hi⟩
        refine le_csInf hneP ?_
        rintro r ⟨hr_pos, i, hi⟩
        obtain ⟨v, hv1, hv⟩ := (mem_range_eigenvalues_iff (isSymm_gram P) r).1 ⟨i, hi⟩
        have hv0 : v.ofLp 0 = r * v.ofLp 0 := by
          have := congrFun (congrArg WithLp.ofLp hv) 0
          simpa [ofLp_toEuclideanLin_apply, hPTP, mulVec, dotProduct, Fin.sum_univ_two] using this
        have hv1' : 0 = r * v.ofLp 1 := by
          have := congrFun (congrArg WithLp.ofLp hv) 1
          simpa [ofLp_toEuclideanLin_apply, hPTP, mulVec, dotProduct, Fin.sum_univ_two] using this
        have hv1_zero : v.ofLp 1 = 0 := (mul_eq_zero.mp hv1'.symm).resolve_left hr_pos.ne'
        have hv0_ne : v.ofLp 0 ≠ 0 := by
          intro h0
          have hnorm := congrArg (· ^ 2) hv1
          rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, hv1_zero] at hnorm
          norm_num at hnorm
        exact (mul_left_injective₀ hv0_ne (by linarith : r * v.ofLp 0 = 1 * v.ofLp 0)).ge
    rw [h1, Real.sqrt_one]
  have hQ_sminpos : singularMinPos Q = 1 := by
    unfold singularMinPos
    have h1 : symmMinPosEig (Qᵀ * Q) (isSymm_gram Q) = 1 := by
      refine le_antisymm ?_ ?_
      · have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∃ i : Fin 2,
            (isHermitian_iff_isSymm.mpr (isSymm_gram Q)).eigenvalues i = r} :=
          ⟨0, fun _ h ↦ h.1.le⟩
        obtain ⟨i, hi⟩ := (mem_range_eigenvalues_iff (isSymm_gram Q) 1).2
          ⟨WithLp.toLp 2 ![0, 1], by
            have h2 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
            nlinarith [norm_nonneg (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))], by
            ext k; fin_cases k <;>
              simp [hQTQ, mulVec, dotProduct, Fin.sum_univ_two]⟩
        exact csInf_le hbdd ⟨zero_lt_one, i, hi⟩
      · have hneQ : {r : ℝ | 0 < r ∧ ∃ i : Fin 2,
            (isHermitian_iff_isSymm.mpr (isSymm_gram Q)).eigenvalues i = r}.Nonempty := by
          obtain ⟨i, hi⟩ := (mem_range_eigenvalues_iff (isSymm_gram Q) 1).2
            ⟨WithLp.toLp 2 ![0, 1], by
              have h2 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
              nlinarith [norm_nonneg (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))], by
              ext k; fin_cases k <;>
                simp [hQTQ, mulVec, dotProduct, Fin.sum_univ_two]⟩
          exact ⟨1, zero_lt_one, i, hi⟩
        refine le_csInf hneQ ?_
        rintro r ⟨hr_pos, i, hi⟩
        obtain ⟨v, hv1, hv⟩ := (mem_range_eigenvalues_iff (isSymm_gram Q) r).1 ⟨i, hi⟩
        have hv0' : 0 = r * v.ofLp 0 := by
          have := congrFun (congrArg WithLp.ofLp hv) 0
          simpa [ofLp_toEuclideanLin_apply, hQTQ, mulVec, dotProduct, Fin.sum_univ_two] using this
        have hv1' : v.ofLp 1 = r * v.ofLp 1 := by
          have := congrFun (congrArg WithLp.ofLp hv) 1
          simpa [ofLp_toEuclideanLin_apply, hQTQ, mulVec, dotProduct, Fin.sum_univ_two] using this
        have hv0_zero : v.ofLp 0 = 0 := (mul_eq_zero.mp hv0'.symm).resolve_left hr_pos.ne'
        have hv1_ne : v.ofLp 1 ≠ 0 := by
          intro h0
          have hnorm := congrArg (· ^ 2) hv1
          rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0_zero, h0] at hnorm
          norm_num at hnorm
        exact (mul_left_injective₀ hv1_ne (by linarith : r * v.ofLp 1 = 1 * v.ofLp 1)).ge
    rw [h1, Real.sqrt_one]
  refine ⟨hP_smin, hQ_smin, hP_smax, hQ_smax, hP_sminpos, hQ_sminpos, ?_⟩
  rw [hP_smax, hQ_smax]
  intro heq
  let K := P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Q
  have hKmax : symmMaxEig (Kᵀ * K) (isSymm_gram K) = 4 := by
    have hnn : 0 ≤ symmMaxEig (Kᵀ * K) (isSymm_gram K) := by
      have hKpsd : (Kᵀ * K).PosSemidef := posSemidef_gram K
      by_cases hK0 : Kᵀ * K = 0
      · rw [symmMaxEig_of_nonempty]
        have hcongr : (isHermitian_iff_isSymm.mpr (isSymm_gram K)).maxEigenvalue =
            (isHermitian_iff_isSymm.mpr (isSymm_zero :
              (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ).IsSymm)).maxEigenvalue := by
          simp only [hK0]
        rw [hcongr]; exact IsHermitian.maxEigenvalue_zero.ge
      · exact (symmMaxEig_pos_of_ne_zero hKpsd hK0).le
    unfold singularMax at heq
    have h2 : Real.sqrt (symmMaxEig (Kᵀ * K) (isSymm_gram K)) = 2 := by
      linarith
    nlinarith [Real.sq_sqrt hnn]
  have h_le_three : symmMaxEig (Kᵀ * K) (isSymm_gram K) ≤ 3 := by
    rw [symmMaxEig_of_nonempty]
    refine maxEigenvalue_le_of_forall_dotProduct_le
      (isHermitian_iff_isSymm.mpr (isSymm_gram K)) fun x ↦ ?_
    have hexp : dotProduct x ((Kᵀ * K) *ᵥ x) =
        (x (0, 0) + x (0, 1)) ^ 2 + x (0, 1) ^ 2 + x (1, 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hKTK : ∀ a b : Fin 2 × Fin 2, (Kᵀ * K) a b =
          if a = (0, 0) ∧ b = (0, 0) then 1
          else if a = (0, 0) ∧ b = (0, 1) then 1
          else if a = (0, 1) ∧ b = (0, 0) then 1
          else if a = (0, 1) ∧ b = (0, 1) then 2
          else if a = (1, 1) ∧ b = (1, 1) then 1
          else 0 := by
        intro ⟨a1, a2⟩ ⟨b1, b2⟩
        fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
          simp [K, P, Q, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
      simp only [hKTK]; norm_num; ring
    have hnorm : dotProduct x x =
        x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hexp, hnorm]
    nlinarith [sq_nonneg (x (0, 0) - x (0, 1)), sq_nonneg (x (1, 0)), sq_nonneg (x (1, 1))]
  linarith

/-- **Source Discrepancy Counterexample 2 (symmetric indefinite matrices)**: for `P = diag(1,
0)` and
`Q = diag(-1, 0)`, both are symmetric with `singularMin P = singularMin Q = 0` and
`singularMax P = singularMax Q = 1`, yet `singularMax (P ⊗ₖ 1 + 1 ⊗ₖ Q) = 1 ≠ 2`. -/
theorem kronecker_lemma_counterexample_indef :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
    P.IsSymm ∧ Q.IsSymm ∧
      singularMin P = 0 ∧ singularMin Q = 0 ∧
      singularMax P = 1 ∧ singularMax Q = 1 ∧
      singularMax (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Q) ≠
        singularMax P + singularMax Q := by
  intro P Q
  have hPTP : Pᵀ * P = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
  have hQTQ : Qᵀ * Q = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply]
  have hP_symm : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hQ_symm : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hP_smax : singularMax P = 1 := by
    unfold singularMax
    have h1 : symmMaxEig (Pᵀ * P) (isSymm_gram P) = 1 := by
      rw [symmMaxEig_of_nonempty]
      refine le_antisymm ?_ ?_
      · refine maxEigenvalue_le_of_forall_dotProduct_le
          (isHermitian_iff_isSymm.mpr (isSymm_gram P)) fun x ↦ ?_
        have hdot : dotProduct x ((Pᵀ * P) *ᵥ x) = x 0 ^ 2 := by
          simp [P, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring
        have hnorm : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 := by
          simp [dotProduct, Fin.sum_univ_two]; ring
        rw [hdot, hnorm]; nlinarith [sq_nonneg (x 1)]
      · have h := (isHermitian_iff_isSymm.mpr
          (isSymm_gram P)).dotProduct_le_maxEigenvalue_mul ![1, 0]
        have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (Pᵀ * P) *ᵥ ![1, 0] = 1 := by
          simp [P, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
        have hnorm : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
          simp [dotProduct, Fin.sum_univ_two]
        rw [hdot, hnorm, mul_one] at h; exact h
    rw [h1, Real.sqrt_one]
  have hQ_smax : singularMax Q = 1 := by
    unfold singularMax
    rw [symmMaxEig_of_nonempty]
    have h1 : symmMaxEig (Pᵀ * P) (isSymm_gram P) = 1 := by
      have hsq1 : Real.sqrt (symmMaxEig (Pᵀ * P) (isSymm_gram P)) = 1 := hP_smax
      have hnn : 0 ≤ symmMaxEig (Pᵀ * P) (isSymm_gram P) :=
        (symmMaxEig_pos_of_ne_zero (posSemidef_gram P)
          (by rw [hPTP]; intro h; have := congrFun (congrFun h 0) 0; simp at this)).le
      have hsq := Real.sq_sqrt hnn
      rw [hsq1] at hsq
      linarith
    rw [symmMaxEig_of_nonempty] at h1
    have hcongr : (isHermitian_iff_isSymm.mpr (isSymm_gram Q)).maxEigenvalue =
        (isHermitian_iff_isSymm.mpr (isSymm_gram P)).maxEigenvalue := by
      simp only [hQTQ, hPTP]
    rw [hcongr, h1, Real.sqrt_one]
  have hP_smin : singularMin P = 0 := by
    rw [singularMin_of_nonempty]
    have hle : (isHermitian_iff_isSymm.mpr (isSymm_gram P)).minEigenvalue ≤ 0 := by
      have h := (isHermitian_iff_isSymm.mpr
        (isSymm_gram P)).minEigenvalue_mul_dotProduct_le ![0, 1]
      have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (Pᵀ * P) *ᵥ ![0, 1] = 0 := by
        simp [P, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      have hnorm : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by
        simp [dotProduct, Fin.sum_univ_two]
      rw [hdot, hnorm, mul_one] at h; exact h
    have hge : 0 ≤ (isHermitian_iff_isSymm.mpr (isSymm_gram P)).minEigenvalue :=
      (isHermitian_iff_isSymm.mpr (isSymm_gram P)).posSemidef_iff_minEigenvalue_nonneg.mp
        (posSemidef_gram P)
    rw [le_antisymm hle hge, Real.sqrt_zero]
  have hQ_smin : singularMin Q = 0 := by
    rw [singularMin_of_nonempty]
    have hcongr : (isHermitian_iff_isSymm.mpr (isSymm_gram Q)).minEigenvalue =
        (isHermitian_iff_isSymm.mpr (isSymm_gram P)).minEigenvalue := by
      simp only [hQTQ, hPTP]
    rw [hcongr]
    have h := hP_smin; rw [singularMin_of_nonempty] at h; exact h
  refine ⟨hP_symm, hQ_symm, hP_smin, hQ_smin, hP_smax, hQ_smax, ?_⟩
  rw [hP_smax, hQ_smax]
  intro heq
  let K := P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Q
  have hKmax : symmMaxEig (Kᵀ * K) (isSymm_gram K) = 4 := by
    have hnn : 0 ≤ symmMaxEig (Kᵀ * K) (isSymm_gram K) := by
      have hKpsd : (Kᵀ * K).PosSemidef := posSemidef_gram K
      by_cases hK0 : Kᵀ * K = 0
      · rw [symmMaxEig_of_nonempty]
        have hcongr : (isHermitian_iff_isSymm.mpr (isSymm_gram K)).maxEigenvalue =
            (isHermitian_iff_isSymm.mpr (isSymm_zero :
              (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ).IsSymm)).maxEigenvalue := by
          simp only [hK0]
        rw [hcongr]; exact IsHermitian.maxEigenvalue_zero.ge
      · exact (symmMaxEig_pos_of_ne_zero hKpsd hK0).le
    unfold singularMax at heq
    have h2 : Real.sqrt (symmMaxEig (Kᵀ * K) (isSymm_gram K)) = 2 := by
      linarith
    nlinarith [Real.sq_sqrt hnn]
  have h_le_one : symmMaxEig (Kᵀ * K) (isSymm_gram K) ≤ 1 := by
    rw [symmMaxEig_of_nonempty]
    refine maxEigenvalue_le_of_forall_dotProduct_le
      (isHermitian_iff_isSymm.mpr (isSymm_gram K)) fun x ↦ ?_
    have hexp : dotProduct x ((Kᵀ * K) *ᵥ x) = x (0, 1) ^ 2 + x (1, 0) ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hKTK : ∀ a b : Fin 2 × Fin 2, (Kᵀ * K) a b =
          if a = (0, 1) ∧ b = (0, 1) then 1
          else if a = (1, 0) ∧ b = (1, 0) then 1
          else 0 := by
        intro ⟨a1, a2⟩ ⟨b1, b2⟩
        fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
          simp [K, P, Q, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [hKTK]; norm_num; ring
    have hnorm : dotProduct x x =
        x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hexp, hnorm]
    nlinarith [sq_nonneg (x (0, 0)), sq_nonneg (x (1, 1))]
  linarith

/-- For a real symmetric PSD matrix `S` on a nonempty index type, `singularMin S = 0` iff `S`
has a nontrivial kernel. -/
theorem singularMin_eq_zero_iff_exists_ker {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S : Matrix n n ℝ} (_hS : S.PosSemidef) :
    singularMin S = 0 ↔ ∃ u : EuclideanSpace ℝ n, u ≠ 0 ∧ S.toEuclideanLin u = 0 := by
  have hGpsd : (Sᵀ * S).PosSemidef := posSemidef_gram S
  let hHG : (Sᵀ * S).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_gram S)
  have hmin_nn : 0 ≤ hHG.minEigenvalue := hHG.posSemidef_iff_minEigenvalue_nonneg.mp hGpsd
  rw [singularMin_of_nonempty S, Real.sqrt_eq_zero hmin_nn]
  constructor
  · intro hmin0
    obtain ⟨i, hi⟩ := hHG.isLeast_range_eigenvalues_minEigenvalue.1
    have heig0 : hHG.eigenvalues i = 0 := hi.trans hmin0
    let u : EuclideanSpace ℝ n := hHG.eigenvectorBasis i
    refine ⟨u, hHG.eigenvectorBasis.orthonormal.ne_zero i, ?_⟩
    have hGu : (Sᵀ * S).toEuclideanLin u = 0 := by
      ext j
      have hmul := hHG.mulVec_eigenvectorBasis i
      rw [heig0, zero_smul] at hmul
      simpa [ofLp_toEuclideanLin_apply] using congrFun hmul j
    have hnorm : ‖S.toEuclideanLin u‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : n, ‖(S.toEuclideanLin u).ofLp j‖ ^ 2
          = (S *ᵥ u.ofLp) ⬝ᵥ (S *ᵥ u.ofLp) := by
              simp only [ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
              simp only [dotProduct, sq]
        _ = dotProduct u.ofLp ((Sᵀ * S) *ᵥ u.ofLp) := by
              symm
              rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        _ = ⟪u, (Sᵀ * S).toEuclideanLin u⟫_ℝ := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin_apply,
                star_trivial, dotProduct_comm]
        _ = 0 := by rw [hGu, inner_zero_right]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)
  · rintro ⟨u, hu0, hSu⟩
    have hGu : (Sᵀ * S).toEuclideanLin u = 0 := by
      ext j
      have hSu_mv : S *ᵥ u.ofLp = 0 := by
        ext k; simpa [ofLp_toEuclideanLin_apply] using congrFun (congrArg WithLp.ofLp hSu) k
      rw [ofLp_toEuclideanLin_apply, ← mulVec_mulVec, hSu_mv, mulVec_zero, PiLp.zero_apply,
        Pi.zero_apply]
    have hinner : ⟪u, (Sᵀ * S).toEuclideanLin u⟫_ℝ = 0 := by rw [hGu, inner_zero_right]
    have hdot : dotProduct u.ofLp ((Sᵀ * S) *ᵥ u.ofLp) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin_apply, star_trivial,
        dotProduct_comm] at hinner
      exact hinner
    have hle : hHG.minEigenvalue * (u.ofLp ⬝ᵥ u.ofLp) ≤ 0 := by
      have h1 := hHG.minEigenvalue_mul_dotProduct_le u.ofLp
      linarith
    have hu_pos : 0 < u.ofLp ⬝ᵥ u.ofLp := by
      have hsq : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      rw [← hsq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu0)
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hu_pos) hmin_nn

end KroneckerSum

end Papers.arxiv_2207_04555

end
